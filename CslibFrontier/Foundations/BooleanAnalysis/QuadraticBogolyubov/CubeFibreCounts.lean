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

/-- Cancellation of duplicate summands in `𝔽₂ⁿ`. -/
private theorem vec_add_cancel (a b : Fin n → ZMod 2) : a + b + b = a :=
  funext fun i => by simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- `Ψ` maps `K(W)` into `Ω(W)` whenever `0 ∈ W` (using Lemma D.7). -/
theorem cubeParamMap_mem_cubes (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {t : (Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2)}
    (ht : t ∈ W.sextupleSet) :
    cubeParamMap t ∈ W.cubes := by
  rcases t with ⟨x, y, z⟩
  rcases (mem_sextupleSet W x y z).mp ht with ⟨hx, hy, hz, hxy, hxz, hyz⟩
  have hcor : ∀ i j k : Fin 2, x i + y j + z k ∈ W.carrier := fun i j k =>
    mem_carrier_sum_three_of_bilin W h0 (hx i) (hy j) (hz k) (hxy i j) (hxz i k) (hyz j k)
  have h1 (a b c d : Fin n → ZMod 2) : a + b + c + (d + a) = d + b + c := by
    rw [show a + b + c + (d + a) = d + b + c + a + a by abel, vec_add_cancel]
  have h2 (a b c d : Fin n → ZMod 2) : a + b + c + (d + b) = a + d + c := by
    rw [show a + b + c + (d + b) = a + d + c + b + b by abel, vec_add_cancel]
  have h3 (a b c d : Fin n → ZMod 2) : a + b + c + (d + c) = a + b + d := by
    rw [show a + b + c + (d + c) = a + b + d + c + c by abel, vec_add_cancel]
  simp only [mem_cubes, cubeParamMap, h1, h2, h3]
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
theorem badCubes_subset (W : QuadraticVariety n) : W.badCubes ⊆ W.cubes :=
  open Classical in
  Finset.filter_subset _ _

/-- When `0 ∈ W`, every point of `W.carrier` lies in the linear direction subspace `W.dir`. -/
private theorem mem_dir_of_mem_carrier (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {y : Fin n → ZMod 2} (hy : y ∈ W.carrier) : y ∈ W.dir := by
  have horig : W.origin ∈ W.dir := by simpa using ((mem_carrier W 0).mp h0).left
  simpa only [vec_add_cancel] using W.dir.add_mem ((mem_carrier W y).mp hy).left horig

/-- When `0 ∈ W`, any step `s` between two points `y, y + s ∈ W` lies in `W.dir`. -/
private theorem step_mem_dir (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {y s : Fin n → ZMod 2} (hy : y ∈ W.carrier) (hys : y + s ∈ W.carrier) : s ∈ W.dir := by
  have h := W.dir.add_mem (W.mem_dir_of_mem_carrier h0 hys) (W.mem_dir_of_mem_carrier h0 hy)
  rwa [show y + s + y = s + y + y by abel, vec_add_cancel] at h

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
  simp only [cubeParamMap, GowersCube3.mk.injEq] at hΨ
  rcases hΨ with ⟨hr, hs1, hs2, hs3⟩
  have ez : z₁ 0 = z₂ 0 := add_left_cancel (hx ▸ hy ▸ hr)
  have ex1 : x₁ 1 = x₂ 1 := add_right_cancel (hx ▸ hs1)
  have ey1 : y₁ 1 = y₂ 1 := add_right_cancel (hy ▸ hs2)
  have ez1 : z₁ 1 = z₂ 1 := add_right_cancel (ez ▸ hs3)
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
  simp_rw [expect_zmod2SignC_block_system, hP, Fintype.expect_eq_sum_div_card,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_fin, card_submodule_zmod2]
  push_cast
  rfl

/-- Linear functional `v ↦ ∑ i, ∑ k, μ i k * B_{q_k}(u i, v)` on `W.dir`. -/
private def polarLinForm (W : QuadraticVariety n) (μ : Fin 4 → Fin W.quadCount → ZMod 2)
    (u : Fin 4 → Fin n → ZMod 2) : W.dir →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ i : Fin 4, ∑ k : Fin W.quadCount, μ i k * quadPolarForm (W.quads k) (u i) v.val
  map_add' v₁ v₂ := by
    simp only [Submodule.coe_add, quadPolarForm_add_right (W.quads_deg _), mul_add,
      Finset.sum_add_distrib]
  map_smul' c v := by
    rcases ZMod.eq_zero_or_one c with rfl | rfl
    · have hz0 : ∀ k w, quadPolarForm (W.quads k) w 0 = 0 := fun k w =>
        (quadPolarForm_symm _ _ _).trans
          (isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin (W.quads_deg k)) w)
      simp [hz0]
    · simp

/-- Polar linear-form map on `(W.dir)⁴` induced by a coefficient matrix
`μ : Fin 4 → Fin W.quadCount → ZMod 2`. -/
private def polarQuadMap (W : QuadraticVariety n) (μ : Fin 4 → Fin W.quadCount → ZMod 2) :
    (Fin 4 → W.dir) →ₗ[ZMod 2] (W.dir →ₗ[ZMod 2] ZMod 2) where
  toFun x := W.polarLinForm μ (fun i => (x i).val)
  map_add' x₁ x₂ := LinearMap.ext fun v => by
    simp only [polarLinForm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      Submodule.coe_add, quadPolarForm_add_left (W.quads_deg _), mul_add, Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun v => by
    rcases ZMod.eq_zero_or_one c with rfl | rfl
    · simp [polarLinForm, isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin (W.quads_deg _))]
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
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, μ i₀ ≠ 0 := Function.ne_iff.mp hμ
  let ψ : W.dir →ₗ[ZMod 2] (W.dir →ₗ[ZMod 2] ZMod 2) :=
    φ.comp (LinearMap.single (R := ZMod 2) (φ := fun _ : Fin 4 => W.dir) i₀)
  have hψ_apply (u v : W.dir) :
      ψ u v = quadPolarForm (fun z => ∑ k, μ i₀ k * W.quads k z) u.val v.val := by
    rw [quadPolarForm_linComb]
    change ∑ i : Fin 4, ∑ k, μ i k * quadPolarForm (W.quads k)
      ((Pi.single i₀ u : Fin 4 → W.dir) i).val v.val = _
    refine (Finset.sum_eq_single i₀ (fun i _ hne => ?_) (by simp)).trans (by simp)
    simp [hne, isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin (W.quads_deg _))]
  have hψ_ker : Module.finrank (ZMod 2) (LinearMap.ker ψ) =
      Module.finrank (ZMod 2) (quadRadicalOn W.dir (fun z => ∑ k, μ i₀ k * W.quads k z)
        (boolAlgDeg_linComb_le_two W.quads W.quads_deg (μ i₀))) :=
    ({ toFun := fun u => ⟨u.val.val, mem_quadRadicalOn.mpr ⟨u.val.property, fun v hv => by
          simpa only [hψ_apply, LinearMap.zero_apply] using
            DFunLike.congr_fun (LinearMap.mem_ker.mp u.property) ⟨v, hv⟩⟩⟩
       invFun := fun u => ⟨⟨u.val, (mem_quadRadicalOn.mp u.property).1⟩,
         LinearMap.mem_ker.mpr (LinearMap.ext fun v =>
           (hψ_apply _ v).trans ((mem_quadRadicalOn.mp u.property).2 v.val v.property))⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : LinearMap.ker ψ ≃ₗ[ZMod 2] _).finrank_eq
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange_le := Submodule.finrank_mono (LinearMap.range_comp_le_range
    (LinearMap.single (R := ZMod 2) (φ := fun _ : Fin 4 => W.dir) i₀) φ)
  have hrank := hr (μ i₀) hi₀
  rw [quadRankOn_eq_sub] at hrank
  have hdim4 : Module.finrank (ZMod 2) (Fin 4 → W.dir) = 4 * Module.finrank (ZMod 2) W.dir := by
    simp [Module.finrank_pi_fintype, Fintype.card_fin]
  have hker_eq : (univ.filter fun x : Fin 4 → W.dir => ∀ v : W.dir,
      ∑ i : Fin 4, ∑ k : Fin W.quadCount,
        μ i k * quadPolarForm (W.quads k) (x i).val v.val = 0).card =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr
      { toFun := fun x => ⟨x.val, LinearMap.mem_ker.mpr (LinearMap.ext x.property)⟩
        invFun := fun x => ⟨x.val, fun v => DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) v⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (card_submodule_zmod2 (V := LinearMap.ker φ))
  rw [hker_eq, Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  norm_cast
  rw [← pow_add, ← pow_mul, mul_comm _ 4]
  dsimp only [ψ] at hrn_ψ hψ_ker
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Bound on `|Ω_bad|` (Eq. (2829) of Lemma D.11):
`|Ω_bad| ≤ 2 ^ (4 d₂) * |W.dir|⁴ * 2 ^ (-r)` whenever `0 ∈ W` and `W.RankAtLeast r`. -/
theorem card_badCubes_le (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier) {r : ℕ}
    (hr : W.RankAtLeast r) :
    (W.badCubes.card : ℝ) ≤
      (2 : ℝ) ^ (4 * W.quadCount) * ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) *
        (2 : ℝ) ^ (-(r : ℝ)) := by
  classical
  let kerSet : (Fin 4 → Fin W.quadCount → ZMod 2) → Finset (Fin 4 → W.dir) := fun μ =>
    univ.filter fun x => ∀ v : W.dir,
      ∑ i : Fin 4, ∑ k : Fin W.quadCount, μ i k * quadPolarForm (W.quads k) (x i).val v.val = 0
  have hbad_le : W.badCubes.card ≤
      ((univ.erase (0 : Fin 4 → Fin W.quadCount → ZMod 2)).biUnion kerSet).card := by
    refine Finset.card_le_card_of_injOn
      (fun c i =>
        if hc : c ∈ W.cubes then
          have hc' := (mem_cubes W c).mp hc
          match i with
          | 0 => ⟨c.root, W.mem_dir_of_mem_carrier h0 hc'.1⟩
          | 1 => ⟨c.step1, W.step_mem_dir h0 hc'.1 hc'.2.1⟩
          | 2 => ⟨c.step2, W.step_mem_dir h0 hc'.1 hc'.2.2.1⟩
          | 3 => ⟨c.step3, W.step_mem_dir h0 hc'.1 hc'.2.2.2.1⟩
        else 0)
      (fun c hc => by
        rcases mem_filter.mp hc with ⟨hc_cubes, μ, hμ, hdep⟩
        refine mem_biUnion.mpr ⟨μ, mem_erase.mpr ⟨hμ, mem_univ _⟩,
          mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩⟩
        rw [Fin.sum_univ_four]
        simpa [hc_cubes] using hdep v.val v.property)
      (fun c₁ hc₁ c₂ hc₂ heq => by
        have hi (i : Fin 4) := congrArg Subtype.val (congrFun heq i)
        simp only [(mem_filter.mp hc₁).1, (mem_filter.mp hc₂).1, dite_true] at hi
        cases c₁
        cases c₂
        exact congr (congr (congr (congrArg GowersCube3.mk (hi 0)) (hi 1)) (hi 2)) (hi 3))
  calc (W.badCubes.card : ℝ)
      ≤ ∑ μ ∈ univ.erase (0 : Fin 4 → Fin W.quadCount → ZMod 2), ((kerSet μ).card : ℝ) := by
        exact_mod_cast hbad_le.trans Finset.card_biUnion_le
    _ ≤ ∑ _μ : Fin 4 → Fin W.quadCount → ZMod 2,
          ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) * (2 : ℝ) ^ (-(r : ℝ)) :=
        (Finset.sum_le_sum fun μ hμ => W.card_polarQuadKer_le hr μ (mem_erase.mp hμ).1).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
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
  fin_cases i <;> fin_cases j <;>
    simp [ha, hb, hs, ht, W.dir.add_mem, quadPolarForm_add_left (W.quads_deg _),
      quadPolarForm_add_right (W.quads_deg _), hab, hat, hsb, hst]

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
  have hh1_dir : c.step1 ∈ W.dir := W.step_mem_dir h0 hu hu1
  have hh2_dir : c.step2 ∈ W.dir := W.step_mem_dir h0 hu hu2
  have hh3_dir : c.step3 ∈ W.dir := W.step_mem_dir h0 hu hu3
  have hz_dir : z ∈ W.dir := W.dir.add_mem (W.dir.add_mem hu_dir x.property) y.property
  have hq_u : ∀ k, W.quads k c.root + W.rhs k = 0 := (W.mem_carrier_iff_quads h0 hu_dir).mp hu
  have hz0 : ∀ k, W.quads k z + W.rhs k = 0 := fun k => by
    have hcz : c.root = x.val + y.val + z := by
      rw [show x.val + y.val + (c.root + x.val + y.val) =
            c.root + x.val + x.val + y.val + y.val by abel, vec_add_cancel, vec_add_cancel]
    have h3 : quadPolarForm (W.quads k) c.root (x.val + y.val) = 0 := by
      rw [hcz, quadPolarForm_add_left (W.quads_deg k), quadPolarForm_self, zero_add,
        quadPolarForm_add_right (W.quads_deg k), quadPolarForm_symm, bxz k,
        quadPolarForm_symm, byz k, add_zero]
    rw [show z = c.root + (x.val + y.val) from add_assoc _ _ _,
      quad_add_eq (W.quads k) c.root _, quad_add_eq (W.quads k) x.val y.val,
      h3, h0'.2 k, bxy k]
    linear_combination hq_u k + hx0 k + hy0 k
  have hshift_W {a b d s : Fin n → ZMod 2} (ha : a ∈ W.dir) (hs : s ∈ W.dir)
      (haW : ∀ k, W.quads k a + W.rhs k = 0) (hus : c.root + s ∈ W.carrier)
      (hsum : c.root + a = b + d)
      (hbs : ∀ k, quadPolarForm (W.quads k) b s = 0)
      (hds : ∀ k, quadPolarForm (W.quads k) d s = 0) : a + s ∈ W.carrier :=
    (W.mem_carrier_iff_quads h0 (W.dir.add_mem ha hs)).mpr fun k => by
      have hus' := (W.mem_carrier_iff_quads h0 (W.dir.add_mem hu_dir hs)).mp hus k
      have hpol : quadPolarForm (W.quads k) (c.root + a) s = 0 := by
        rw [hsum, quadPolarForm_add_left (W.quads_deg k), hbs k, hds k, add_zero]
      rw [quad_add_eq (W.quads k) c.root s, h0'.2 k] at hus'
      rw [quad_add_eq (W.quads k) a s, h0'.2 k]
      rw [quadPolarForm_add_left (W.quads_deg k)] at hpol
      linear_combination hus' + haW k - hq_u k + hpol -
        quadPolarForm (W.quads k) c.root s * (by decide : (2 : ZMod 2) = 0)
  have hsymm {u v : Fin n → ZMod 2} (h : ∀ k, quadPolarForm (W.quads k) u v = 0) :
      ∀ k, quadPolarForm (W.quads k) v u = 0 := fun k => (quadPolarForm_symm _ _ _).trans (h k)
  have hx1W := hshift_W x.property hh1_dir hx0 hu1
    (by rw [show y.val + (c.root + x.val + y.val) = c.root + x.val + y.val + y.val by abel,
      vec_add_cancel]) (hsymm bh1y) (hsymm bh1z)
  have hy1W := hshift_W y.property hh2_dir hy0 hu2
    (by rw [show x.val + (c.root + x.val + y.val) = c.root + y.val + x.val + x.val by abel,
      vec_add_cancel]) bxh2 (hsymm bh2z)
  have hz1W := hshift_W hz_dir hh3_dir hz0 hu3
    (by rw [show c.root + (c.root + x.val + y.val) = x.val + y.val + c.root + c.root by abel,
      vec_add_cancel]) bxh3 byh3
  rcases (mem_cubes_iff_seven_eqs W h0
      ![⟨c.root, hu_dir⟩, ⟨c.step1, hh1_dir⟩, ⟨c.step2, hh2_dir⟩, ⟨c.step3, hh3_dir⟩]).mp hc with
    ⟨_, _, _, _, b12, b13, b23⟩
  rw [mem_sextupleSet]
  refine ⟨fun i => match i with | 0 => (W.mem_carrier_iff_quads h0 x.property).mpr hx0 | 1 => hx1W,
    fun j => match j with | 0 => (W.mem_carrier_iff_quads h0 y.property).mpr hy0 | 1 => hy1W,
    fun l => match l with | 0 => (W.mem_carrier_iff_quads h0 hz_dir).mpr hz0 | 1 => hz1W,
    mem_bilinVariety_shift_pair W x.property y.property hh1_dir hh2_dir bxy bxh2 bh1y b12,
    mem_bilinVariety_shift_pair W x.property hz_dir hh1_dir hh3_dir bxz bxh3 bh1z b13,
    mem_bilinVariety_shift_pair W y.property hz_dir hh2_dir hh3_dir byz byh3 bh2z b23⟩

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
    have hb : ∀ {u v}, (u, v) ∈ W.bilinVariety → ∀ k, quadPolarForm (W.quads k) u v = 0 :=
      fun h => ((mem_bilinVariety W _ _).mp h).2.2
    have hL : ∀ {a b d}, (a, d) ∈ W.bilinVariety → (a + b, d) ∈ W.bilinVariety →
        ∀ k, quadPolarForm (W.quads k) b d = 0 := fun h1 h2 k => by
      simpa only [quadPolarForm_add_left (W.quads_deg k), hb h1 k, zero_add] using hb h2 k
    have hR : ∀ {a b d}, (a, b) ∈ W.bilinVariety → (a, b + d) ∈ W.bilinVariety →
        ∀ k, quadPolarForm (W.quads k) a d = 0 := fun h1 h2 k => by
      simpa only [quadPolarForm_add_right (W.quads_deg k), hb h1 k, zero_add] using hb h2 k
    exact ⟨(W.mem_carrier_iff_quads h0 x.property).mp (hx 0),
      (W.mem_carrier_iff_quads h0 y.property).mp (hy 0),
      hb (hxy 0 0), hb (hxz 0 0), hb (hyz 0 0),
      hL (hxy 0 0) (hxy 1 0), hL (hxz 0 0) (hxz 1 0), hR (hxy 0 0) (hxy 0 1),
      hL (hyz 0 0) (hyz 1 0), hR (hxz 0 0) (hxz 0 1), hR (hyz 0 0) (hyz 0 1)⟩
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
      have hts := (mem_sextupleSet W x y z).mp (mem_filter.mp ht).1
      exact ![⟨x 0, W.mem_dir_of_mem_carrier h0 (hts.1 0)⟩,
        ⟨y 0, W.mem_dir_of_mem_carrier h0 (hts.2.1 0)⟩])
    (fun t ht => by
      rcases t with ⟨x, y, z⟩
      rcases mem_filter.mp ht with ⟨hts, rfl⟩
      have hz0 : x 0 + y 0 + z 0 + x 0 + y 0 = z 0 := by
        rw [show x 0 + y 0 + z 0 + x 0 + y 0 = z 0 + x 0 + x 0 + y 0 + y 0 by abel,
          vec_add_cancel, vec_add_cancel]
      have hteq : (![x 0, x 0 + (x 1 + x 0)], ![y 0, y 0 + (y 1 + y 0)],
          ![x 0 + y 0 + z 0 + x 0 + y 0, x 0 + y 0 + z 0 + x 0 + y 0 + (z 1 + z 0)]) =
          (x, y, z) :=
        Prod.ext (funext fun i => by fin_cases i <;> simp [add_comm (x 0), vec_add_cancel])
          (Prod.ext (funext fun i => by fin_cases i <;> simp [add_comm (y 0), vec_add_cancel])
            (funext fun i => by fin_cases i <;> simp [hz0, add_comm (z 0), vec_add_cancel]))
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, cubeParamMap, hteq] using hts)
    (fun t₁ ht₁ t₂ ht₂ h =>
      eq_of_cubeParamMap_eq (congrArg Subtype.val (congrFun h 0))
        (congrArg Subtype.val (congrFun h 1))
        ((mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm))
    (fun xy hxy => ⟨(![(xy 0).val, (xy 0).val + c.step1], ![(xy 1).val, (xy 1).val + c.step2],
        ![c.root + (xy 0).val + (xy 1).val, c.root + (xy 0).val + (xy 1).val + c.step3]),
      mem_filter.mpr ⟨(mem_filter.mp hxy).2, by
        rcases c with ⟨u, h1, h2, h3⟩
        simp only [cubeParamMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        congr 1
        · rw [show (xy 0).val + (xy 1).val + (u + (xy 0).val + (xy 1).val) =
              u + (xy 0).val + (xy 0).val + (xy 1).val + (xy 1).val by abel,
            vec_add_cancel, vec_add_cancel]
        · rw [add_comm (xy 0).val, vec_add_cancel]
        · rw [add_comm (xy 1).val, vec_add_cancel]
        · rw [add_comm (u + (xy 0).val + (xy 1).val), vec_add_cancel]⟩,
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
  let u : Fin 4 → Fin n → ZMod 2
    | 0 => c.root | 1 => c.step1 | 2 => c.step2 | 3 => c.step3
  let μx : Fin 4 → Fin W.quadCount → ZMod 2
    | 0 => α 3 | 1 => α 6 | 2 => α 7 + α 8 | 3 => α 9
  let μy : Fin 4 → Fin W.quadCount → ZMod 2
    | 0 => α 4 | 1 => α 5 + α 6 | 2 => α 8 | 3 => α 10
  let L : (Fin 2 → W.dir) →ₗ[ZMod 2] ZMod 2 :=
    (W.polarLinForm μx u).comp (LinearMap.proj 0) + (W.polarLinForm μy u).comp (LinearMap.proj 1)
  let c0 : ZMod 2 :=
    (∑ k, α 0 k * W.rhs k) + (∑ k, α 1 k * W.rhs k) +
    (∑ k, α 6 k * quadPolarForm (W.quads k) c.step1 c.root) +
    (∑ k, α 8 k * quadPolarForm (W.quads k) c.step2 c.root)
  refine ⟨L, c0, fun v => ?_, fun v => ?_, fun xy => ?_⟩
  · simp only [L, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, add_zero]
    simp [polarLinForm, u, μx, Fin.sum_univ_four]
  · simp only [L, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_add]
    simp [polarLinForm, u, μy, Fin.sum_univ_four]
  have h11 (f : Fin 11 → ZMod 2) : (∑ a : Fin 11, f a) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
    simp [Fin.sum_univ_succ]
    ring
  simp only [h11, fibreEqs, quadPolarForm_add_right (W.quads_deg _), quadPolarForm_self,
    quadPolarForm_symm (W.quads _) (xy 0).val c.root,
    quadPolarForm_symm (W.quads _) (xy 1).val c.root,
    quadPolarForm_symm (W.quads _) (xy 1).val (xy 0).val,
    quadPolarForm_symm (W.quads _) (xy 0).val c.step2,
    quadPolarForm_symm (W.quads _) (xy 0).val c.step3,
    quadPolarForm_symm (W.quads _) (xy 1).val c.step3,
    blockQuadPoly, Fin.sum_univ_two, Fin.sum_univ_four,
    show (univ.filter fun j : Fin 2 => (0 : Fin 2) < j) = {1} by decide,
    show (univ.filter fun j : Fin 2 => (1 : Fin 2) < j) = ∅ by decide,
    Finset.sum_singleton, Finset.sum_empty, add_zero,
    cDiag, cOff, L, polarLinForm, u, μx, μy, c0, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk,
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
  obtain ⟨L, c0, hLx, hLy, hPeq⟩ := fibreEqs_linComb_eq_blockQuadPoly W c α
  by_cases hnz : (∃ i, (![α 0, α 1] : Fin 2 → Fin W.quadCount → ZMod 2) i ≠ 0) ∨
      (∃ i j : Fin 2, i < j ∧ (if i = 0 ∧ j = 1 then α 2 + α 3 + α 4 else 0) ≠ 0)
  · simpa only [hPeq] using norm_expect_block_quad_phase_le W.dir W.quads W.quads_deg hr
      ![α 0, α 1] (fun i j => if i = 0 ∧ j = 1 then α 2 + α 3 + α 4 else 0) hnz L c0
  · push Not at hnz
    have hα0 : α 0 = 0 := hnz.1 0
    have hα1 : α 1 = 0 := hnz.1 1
    have hα234 : α 2 + α 3 + α 4 = 0 := by simpa using hnz.2 0 1 (by decide)
    have hblk0 : ∀ xy : Fin 2 → W.dir,
        blockQuadPoly W.dir W.quads ![α 0, α 1]
          (fun i j => if i = 0 ∧ j = 1 then α 2 + α 3 + α 4 else 0) xy = 0 := fun xy => by
      simp [blockQuadPoly, hα0, hα1, hα234]
    have hL_nz : L ≠ 0 := by
      intro hL0
      have hdep (μ : Fin 4 → Fin W.quadCount → ZMod 2)
          (h : ∀ v ∈ W.dir,
            (∑ k, μ 0 k * quadPolarForm (W.quads k) c.root v) +
            (∑ k, μ 1 k * quadPolarForm (W.quads k) c.step1 v) +
            (∑ k, μ 2 k * quadPolarForm (W.quads k) c.step2 v) +
            (∑ k, μ 3 k * quadPolarForm (W.quads k) c.step3 v) = 0) : μ = 0 :=
        by_contra fun hne => hgood (mem_filter.mpr ⟨hc, μ, hne, h⟩)
      have hμx := hdep ![α 3, α 6, α 7 + α 8, α 9] fun v hv => by
        simpa [hLx ⟨v, hv⟩] using DFunLike.congr_fun hL0 ![⟨v, hv⟩, 0]
      have hμy := hdep ![α 4, α 5 + α 6, α 8, α 10] fun v hv => by
        simpa [hLy ⟨v, hv⟩] using DFunLike.congr_fun hL0 ![0, ⟨v, hv⟩]
      have hx0 : α 3 = 0 := congrFun hμx 0
      have hx1 : α 6 = 0 := congrFun hμx 1
      have hy0 : α 4 = 0 := congrFun hμy 0
      have hy2 : α 8 = 0 := congrFun hμy 2
      exact hα (funext fun a => match a with
        | 0 => hα0 | 1 => hα1 | 3 => hx0 | 4 => hy0 | 6 => hx1 | 8 => hy2
        | 9 => congrFun hμx 3 | 10 => congrFun hμy 3
        | 2 => by simpa [hx0, hy0] using hα234
        | 5 => by simpa [hx1] using (congrFun hμy 1 : α 5 + α 6 = 0)
        | 7 => by simpa [hy2] using (congrFun hμx 2 : α 7 + α 8 = 0))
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
  have hcard : ((Fintype.card (Fin 11 → Fin W.quadCount → ZMod 2) : ℂ))⁻¹ =
      (((2 : ℝ) ^ (-(11 * (W.quadCount : ℝ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm W.quadCount 11,
      Real.rpow_neg (by positivity), Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_pow, card_fibre_div_eq_expect W h0 hc, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, ← Finset.add_sum_erase _ _ (mem_univ 0), ← hcard,
    show (𝔼 xy : Fin 2 → W.dir, zmod2SignC (∑ a : Fin 11, ∑ k : Fin W.quadCount,
      (0 : Fin 11 → Fin W.quadCount → ZMod 2) a k * fibreEqs W c xy a k)) = 1 by simp,
    mul_add, mul_one, add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun α hα =>
    W.norm_expect_fibreEqs_le hr hc hgood α (mem_erase.mp hα).1).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]))) (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
  rw [inv_mul_le_one₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast Finset.card_erase_le (s := (univ : Finset (Fin 11 → Fin W.quadCount → ZMod 2)))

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

/-- Generic moment estimate for a graph of `e` distinct bilinear edge constraints on `m` points
of `W.carrier`: the normalized count on `(W.dir)^m` is within `2 ^ (-r / 2)` of
`2 ^ (-(m + e) d₂)`. -/
private theorem card_graph_bilin_sub_le {n r m e : ℕ} (W : QuadraticVariety n) [Fintype W.dir]
    (h0 : 0 ∈ W.carrier) (hr : W.RankAtLeast r)
    (edges : Fin e → Fin m × Fin m)
    (hlt : ∀ p, (edges p).1 < (edges p).2)
    (hinj : Function.Injective edges) :
    |((univ.filter fun x : Fin m → W.dir =>
        (∀ i, (x i).val ∈ W.carrier) ∧
        (∀ p, ((x (edges p).1).val, (x (edges p).2).val) ∈ W.bilinVariety)).card : ℝ) /
      ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ m) -
      (2 : ℝ) ^ (-(((m + e : ℕ) : ℝ) * (W.quadCount : ℝ)))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let eqs : (Fin m → W.dir) → Fin (m + e) → Fin W.quadCount → ZMod 2 := fun x =>
    Fin.addCases (fun i k => W.quads k (x i).val + W.rhs k)
      (fun p k => quadPolarForm (W.quads k) (x (edges p).1).val (x (edges p).2).val)
  let P : (Fin (m + e) → Fin W.quadCount → ZMod 2) → (Fin m → W.dir) → ZMod 2 := fun c x =>
    ∑ a : Fin (m + e), ∑ k : Fin W.quadCount, c a k * eqs x a k
  have hchar := QuadraticVariety.card_filter_dir_div_eq_expect W eqs
    (fun x => (∀ i, (x i).val ∈ W.carrier) ∧
      (∀ p, ((x (edges p).1).val, (x (edges p).2).val) ∈ W.bilinVariety))
    (fun x => by
      simp only [Fin.forall_fin_add, eqs, Fin.addCases_left, Fin.addCases_right,
        W.mem_carrier_iff_quads h0 (x _).property, QuadraticVariety.mem_bilinVariety,
        (x _).property, true_and])
  have hsys := QuadraticVariety.norm_expect_block_system_sub_le (s := m + e) (m := m) W hr P
    (fun _ => by simp [P]) (fun c hc => by
      let cDiag : Fin m → Fin W.quadCount → ZMod 2 := fun i => c (Fin.castAdd e i)
      let cOff : Fin m → Fin m → Fin W.quadCount → ZMod 2 := fun i j k =>
        ∑ p : Fin e, if edges p = (i, j) then c (Fin.natAdd m p) k else 0
      refine ⟨cDiag, cOff, 0, ∑ i : Fin m, ∑ k : Fin W.quadCount, cDiag i k * W.rhs k, ?_,
        fun x => ?_⟩
      · obtain ⟨a, ha⟩ := Function.ne_iff.mp hc
        refine Fin.addCases (fun i hi => Or.inl ⟨i, hi⟩) (fun p hp =>
          Or.inr ⟨(edges p).1, (edges p).2, hlt p, ?_⟩) a ha
        rwa [show cOff (edges p).1 (edges p).2 = c (Fin.natAdd m p) from funext fun k =>
          (Finset.sum_eq_single p
            (fun q _ hq => ite_eq_right fun h => hq (hinj (by simpa using h)))
            (by simp)).trans (by simp)]
      · have hoff : (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j), ∑ k,
              cOff i j k * quadPolarForm (W.quads k) (x i).val (x j).val) =
            ∑ p : Fin e, ∑ k, c (Fin.natAdd m p) k *
              quadPolarForm (W.quads k) (x (edges p).1).val (x (edges p).2).val := by
          simp_rw [cOff, Finset.sum_mul, ite_mul, zero_mul,
            Finset.sum_comm (s := (univ : Finset (Fin W.quadCount))),
            Finset.sum_comm (s := univ.filter _), Finset.sum_comm (s := (univ : Finset (Fin m)))]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single (edges p).1 (fun i _ hi => Finset.sum_eq_zero fun j _ => by
                simp [Prod.ext_iff, hi.symm]) (by simp),
              Finset.sum_eq_single (edges p).2 (fun j _ hj => by simp [Prod.ext_iff, hj.symm])
                (by simp [hlt p])]
          simp
        simp only [P, Fin.sum_univ_add, eqs, Fin.addCases_left, Fin.addCases_right,
          blockQuadPoly, cDiag, mul_add, Finset.sum_add_distrib, LinearMap.zero_apply, add_zero,
          ← hoff]
        ring)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_pow, hchar]
  simpa [P] using hsys

/-- Moment count `M₁₃` of Eq. (2896): `|{(a, c₀, c₁) ∈ W³ : (a, c₀), (a, c₁) ∈ B(W)}| / |V|³`
is within `2 ^ (-r / 2)` of `2 ^ (-5 d₂)`. -/
theorem card_moment13_sub_le {n r : ℕ} (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (hr : W.RankAtLeast r) :
    |(((univ : Finset (W.carrier × W.carrier × W.carrier)).filter fun (a, c₀, c₁) =>
        (a.val, c₀.val) ∈ W.bilinVariety ∧ (a.val, c₁.val) ∈ W.bilinVariety).card : ℝ) /
      ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 3) -
      (2 : ℝ) ^ (-(5 * (W.quadCount : ℝ)))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let edges : Fin 2 → Fin 3 × Fin 3 := ![(0, 1), (0, 2)]
  refine (congrArg (fun k : ℕ => |(k : ℝ) / _ - _| ≤ _) ?_).mpr (by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
      card_graph_bilin_sub_le W h0 hr edges (by decide) (by decide))
  exact Finset.card_bij
    (fun t _ => ![⟨t.1.val, W.mem_dir_of_mem_carrier h0 t.1.property⟩,
      ⟨t.2.1.val, W.mem_dir_of_mem_carrier h0 t.2.1.property⟩,
      ⟨t.2.2.val, W.mem_dir_of_mem_carrier h0 t.2.2.property⟩])
    (fun t ht => mem_filter.mpr ⟨mem_univ _,
      fun i => match i with | 0 => t.1.property | 1 => t.2.1.property | 2 => t.2.2.property,
      fun p => match p with | 0 => (mem_filter.mp ht).2.1 | 1 => (mem_filter.mp ht).2.2⟩)
    (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg (fun f => (f 0).val) h))
      (Prod.ext (Subtype.ext (congrArg (fun f => (f 1).val) h))
        (Subtype.ext (congrArg (fun f => (f 2).val) h))))
    (fun x hx => ⟨(⟨(x 0).val, (mem_filter.mp hx).2.1 0⟩, ⟨(x 1).val, (mem_filter.mp hx).2.1 1⟩,
        ⟨(x 2).val, (mem_filter.mp hx).2.1 2⟩),
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2 0, (mem_filter.mp hx).2.2 1⟩,
      funext fun i => by fin_cases i <;> rfl⟩)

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
  let edges : Fin 4 → Fin 4 × Fin 4 := ![(0, 2), (0, 3), (1, 2), (1, 3)]
  refine (congrArg (fun k : ℕ => |(k : ℝ) / _ - _| ≤ _) ?_).mpr (by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
      card_graph_bilin_sub_le W h0 hr edges (by decide) (by decide))
  exact Finset.card_bij
    (fun t _ => ![⟨t.1.1.val, W.mem_dir_of_mem_carrier h0 t.1.1.property⟩,
      ⟨t.1.2.val, W.mem_dir_of_mem_carrier h0 t.1.2.property⟩,
      ⟨t.2.1.val, W.mem_dir_of_mem_carrier h0 t.2.1.property⟩,
      ⟨t.2.2.val, W.mem_dir_of_mem_carrier h0 t.2.2.property⟩])
    (fun t ht => mem_filter.mpr ⟨mem_univ _,
      fun i => match i with
        | 0 => t.1.1.property | 1 => t.1.2.property | 2 => t.2.1.property | 3 => t.2.2.property,
      fun p => match p with
        | 0 => (mem_filter.mp ht).2.1 | 1 => (mem_filter.mp ht).2.2.1
        | 2 => (mem_filter.mp ht).2.2.2.1 | 3 => (mem_filter.mp ht).2.2.2.2⟩)
    (fun _ _ _ _ h => Prod.ext
      (Prod.ext (Subtype.ext (congrArg (fun f => (f 0).val) h))
        (Subtype.ext (congrArg (fun f => (f 1).val) h)))
      (Prod.ext (Subtype.ext (congrArg (fun f => (f 2).val) h))
        (Subtype.ext (congrArg (fun f => (f 3).val) h))))
    (fun x hx => ⟨((⟨(x 0).val, (mem_filter.mp hx).2.1 0⟩, ⟨(x 1).val, (mem_filter.mp hx).2.1 1⟩),
        (⟨(x 2).val, (mem_filter.mp hx).2.1 2⟩, ⟨(x 3).val, (mem_filter.mp hx).2.1 3⟩)),
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2 0, (mem_filter.mp hx).2.2 1,
        (mem_filter.mp hx).2.2 2, (mem_filter.mp hx).2.2 3⟩,
      funext fun i => by fin_cases i <;> rfl⟩)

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
  let cubeProd (c : QuadraticVariety.GowersCube3 n) : ℂ :=
    f c.root * conj (f (c.root + c.step1)) * conj (f (c.root + c.step2)) *
      f (c.root + c.step1 + c.step2) * conj (f (c.root + c.step3)) *
      f (c.root + c.step1 + c.step3) * f (c.root + c.step2 + c.step3) *
      conj (f (c.root + c.step1 + c.step2 + c.step3))
  have hpow := gowersNorm_pow_two_pow 3 (fun x => f x * indicatorC W.carrier x)
  rw [show (2 : ℕ) ^ 3 = 8 by decide] at hpow
  rw [localGowersU3, div_pow, gowersNorm_three_indicator_pow_eight W, hpow,
    div_mul_eq_mul_div, div_eq_iff (by positivity), ← mul_div_assoc,
    mul_comm _ (W.cubes.card : ℝ), mul_div_assoc, gowersNormPow_eq 3]
  have hcard : ((Fintype.card (Fin n → ZMod 2) : ℂ) ^ (3 + 1)) =
      (((2 : ℝ) ^ (4 * n) : ℝ) : ℂ) := by
    simp [← pow_mul, mul_comm]
  rw [hcard, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_eq :
      (∑ h : Fin 3 → (Fin n → ZMod 2), ∑ u : Fin n → ZMod 2,
        iterMulDeriv h (fun x => f x * indicatorC W.carrier x) u) =
      conj (∑ c ∈ W.cubes, cubeProd c) := by
    rw [map_sum]
    have hpt (h : Fin 3 → (Fin n → ZMod 2)) (u : Fin n → ZMod 2) :
        iterMulDeriv h (fun x => f x * indicatorC W.carrier x) u =
        if (⟨u, h 0, h 1, h 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes then
          conj (cubeProd ⟨u, h 0, h 1, h 2⟩)
        else 0 := by
      have hconj_ind : ∀ z, conj (indicatorC W.carrier z) = indicatorC W.carrier z := fun z => by
        unfold indicatorC
        split_ifs <;> simp
      simp only [iterMulDeriv_succ, iterMulDeriv_zero, mulDeriv_apply, map_mul, hconj_ind,
        show (Fin.succ (0 : Fin 2)) = (1 : Fin 3) from rfl,
        show (Fin.succ (0 : Fin 1)).succ = (2 : Fin 3) from rfl]
      by_cases hc : (⟨u, h 0, h 1, h 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes
      · rw [ite_eq_left hc]
        rcases (QuadraticVariety.mem_cubes W _).mp hc with
          ⟨h000, h100, h010, h001, h110, h101, h011, h111⟩
        simp only [cubeProd, indicatorC, h000, h100, h010, h001, h110, h101, h011, h111, ite_true,
          mul_one, map_mul, Complex.conj_conj]
        ring
      · rw [ite_eq_right hc]
        simp only [QuadraticVariety.mem_cubes, not_and_or] at hc
        rcases hc with h | h | h | h | h | h | h | h <;> simp [indicatorC, h]
    simp_rw [hpt]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 0, p.1 1, p.1 2⟩)
      (fun c => (![c.step1, c.step2, c.step3], c.root))
      (fun _ hp => (mem_filter.mp hp).2)
      (fun _ hc => mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩)
      (fun p _ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hsum_eq, RCLike.norm_conj]
  ring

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
  simp only [norm_mul, RCLike.norm_conj]
  iterate 7 refine (mul_le_mul ?_ (hf _ ‹_›) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact hf _ h000

/-- `1`-bounded functions have `localGowersU3 W f ≤ 1`. -/
theorem localGowersU3_le_one {n : ℕ} (W : QuadraticVariety n) {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x ∈ W.carrier, ‖f x‖ ≤ 1) :
    localGowersU3 W f ≤ 1 := by
  by_cases hΩ : 0 < W.cubes.card
  · have hsum_le : localGowersU3 W f ^ 8 * (W.cubes.card : ℝ) ≤ 1 ^ 8 * (W.cubes.card : ℝ) := by
      rw [localGowersU3_pow_eight_mul_cubes W f hΩ, one_pow, one_mul]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c hc =>
        norm_cube_prod_le_one W hf hc).trans (by simp))
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) zero_le_one
      (le_of_mul_le_mul_right hsum_le (Nat.cast_pos.mpr hΩ))
  · have h8 := gowersNorm_three_indicator_pow_eight W
    rw [Nat.eq_zero_of_not_pos hΩ, Nat.cast_zero, zero_div] at h8
    rw [localGowersU3, eq_zero_of_pow_eq_zero h8, div_zero]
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
