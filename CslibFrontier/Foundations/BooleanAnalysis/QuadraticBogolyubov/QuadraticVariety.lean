/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.GowersNorm
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.SumRing
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Varieties, Rank, Block Exponential Sums, and Cube Counts over `𝔽₂ⁿ`

This module provides the foundational algebraic and analytic machinery for quadratic varieties
over `𝔽₂ⁿ = Fin n → ZMod 2`, built atop `Cslib.BooleanAnalysis.DicksonBent` (`boolAlgDeg`,
`quadPolarForm`, `IsAltSymBilin`, `zmod2Sign`) and `Cslib.Fourier` (`iterAddDeriv`, `gowersNorm`,
`gowersNormPow`), formalizing Section 3 and Appendix D.1 of Castro-Silva,
Golovnev, Gur, and Wolf (Dec 2026), *A Quadratic Bogolyubov Theorem and Quantum Worst-Case to
Average-Case Reductions* (ECCC TR26-360 / arXiv:2612.09000).

## Main definitions

* `Cslib.BooleanAnalysis.QuadraticBogolyubov.zmod2SignC`: complex additive character
  `(-1) ^ a` on `ZMod 2`.
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.quadRadicalOn`, `quadRankOn`: restricted symplectic
  radical and bilinear rank of a quadratic function on a subspace `V ≤ 𝔽₂ⁿ`.
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety`: a quadratic variety
  `W = {x ∈ origin + dir | ∀ j, quads j x = rhs j}` of complexity `(linCodim, quadCount)`.
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety.RankAtLeast`: uniform rank lower
  bound `rk(W) ≥ r` over all nonzero `𝔽₂`-linear combinations of defining quadratics.
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety.bilinVariety`, `cubes`: associated
  bilinear variety `B(W)` and Gowers 3-cube set `Ω(W)`.
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.localGowersU3`: relative Gowers `U³` norm
  `‖f‖_{U³(W)} = ‖f · 1_W‖_{U³} / ‖1_W‖_{U³}`.
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.puncturedCubeExpect`: the 7-point multilinear
  average `Λ(f₁, …, f₇)`.

## Main results

* `quad_seven_point_recovery`, `iterAddDeriv_three_eq_zero_of_boolAlgDeg_le_two`: vanishing of
  third discrete derivatives and seven-point simultaneous local correction for all quadratics.
* `exists_quadLift_of_isAltSymBilinOn`: canonical quadratic lift of an alternating bilinear form
  on a subspace `V`, invariant on cosets of its radical.
* `norm_expect_quad_phase_le` (Fact D.2 / `fct:expsum`): exponential-sum bound `≤ 2 ^ (-r / 2)`
  for high-rank quadratic phases on any subspace `V`.
* `norm_expect_block_quad_phase_le` (Lemma D.5 / `lem:blockrank`): rank inheritance and
  exponential-sum bound `≤ 2 ^ (-r / 2)` for block quadratic maps on `V ^ m`.
* `QuadraticVariety.mem_carrier_eighth_corner` (Lemma D.6 / `lem:quadrel`) and
  `QuadraticVariety.mem_carrier_cube_iff_bilin` (Lemma D.7 / `lem:indprod`).
* `QuadraticVariety.mem_cubes`: eight-corner Gowers cube membership.

## References

* D. Castro-Silva, A. Golovnev, T. Gur, and J. Wolf, *A Quadratic Bogolyubov Theorem and Quantum
  Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000 (Dec 2026), §3, §4,
  and Appendix D.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

/-! ### Complex `ZMod 2` character algebra -/

/-- Complex signed character `(-1) ^ a` (`1` for `0`, `-1` for `1`) of `a : ZMod 2`, lifting
`Cslib.BooleanAnalysis.DicksonBent.zmod2Sign`. -/
@[expose] def zmod2SignC (a : ZMod 2) : ℂ :=
  (zmod2Sign a : ℂ)

/-- Value of `zmod2SignC` at `0`. -/
@[simp, scoped grind =]
theorem zmod2SignC_zero : zmod2SignC 0 = 1 := by
  simp [zmod2SignC, zmod2Sign_zero]

/-- Value of `zmod2SignC` at `1`. -/
@[simp, scoped grind =]
theorem zmod2SignC_one : zmod2SignC 1 = -1 := by
  simp [zmod2SignC, zmod2Sign_one]

/-- Multiplicativity of `zmod2SignC` with respect to addition in `ZMod 2`. -/
@[simp, scoped grind =]
theorem zmod2SignC_add (a b : ZMod 2) :
    zmod2SignC (a + b) = zmod2SignC a * zmod2SignC b := by
  simp only [zmod2SignC, zmod2Sign_add, Int.cast_mul]

/-- `zmod2SignC` is self-inverse under squaring. -/
@[simp, scoped grind =]
theorem zmod2SignC_sq (a : ZMod 2) : zmod2SignC a ^ 2 = 1 := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp

/-- `zmod2SignC` is real-valued, hence fixed by complex conjugation. -/
@[simp, scoped grind =]
theorem zmod2SignC_conj (a : ZMod 2) : conj (zmod2SignC a) = zmod2SignC a := by
  simp [zmod2SignC]

/-- `zmod2SignC` has unit complex norm. -/
@[simp, scoped grind =]
theorem norm_zmod2SignC (a : ZMod 2) : ‖zmod2SignC a‖ = 1 := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp

/-- `zmod2SignC` turns finite sums into finite products. -/
theorem zmod2SignC_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    zmod2SignC (∑ i ∈ s, g i) = ∏ i ∈ s, zmod2SignC (g i) := by
  simp only [zmod2SignC, zmod2Sign_sum, Int.cast_prod]

/-- Single-bit character orthogonality over `ZMod 2`. -/
private theorem expect_zmod2SignC_mul (a : ZMod 2) :
    (𝔼 c : ZMod 2, zmod2SignC (c * a)) = if a = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card,
    Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) fun x => by
      rcases ZMod.eq_zero_or_one x with rfl | rfl <;> simp]
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp

/-- Character orthogonality over `Fin d → ZMod 2`: the expectation of `(-1) ^ (∑ j, c j * v j)`
detects `∀ j, v j = 0`. -/
theorem expect_zmod2SignC_linComb {d : ℕ} (v : Fin d → ZMod 2) :
    (𝔼 c : Fin d → ZMod 2, zmod2SignC (∑ j : Fin d, c j * v j)) =
      if ∀ j, v j = 0 then 1 else 0 := by
  have hprod : (𝔼 c : Fin d → ZMod 2, zmod2SignC (∑ j : Fin d, c j * v j)) =
      ∏ j : Fin d, 𝔼 b : ZMod 2, zmod2SignC (b * v j) := by
    simp only [Fintype.expect_eq_sum_div_card, zmod2SignC_sum, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      Fintype.prod_sum]
  rw [hprod]
  simp_rw [expect_zmod2SignC_mul]
  by_cases hv : ∀ j, v j = 0
  · simp [hv]
  · rw [ite_eq_right hv]
    obtain ⟨j₀, hj₀⟩ := not_forall.1 hv
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Character orthogonality for an `𝔽₂`-linear functional on a finite vector space `V`
(nonzero case). -/
theorem expect_zmod2SignC_linearMap_of_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : V →ₗ[ZMod 2] ZMod 2} (h0 : ℓ ≠ 0) :
    (𝔼 x : V, zmod2SignC (ℓ x)) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : V, ℓ v ≠ 0 :=
    by_contra fun h => h0 (LinearMap.ext fun x => not_not.1 (not_exists.1 h x))
  have hshift := (Fintype.expect_equiv (Equiv.addRight v)
    (fun x : V => zmod2SignC (ℓ (x + v))) (fun x : V => zmod2SignC (ℓ x)) fun _ => rfl).symm
  simp_rw [map_add, ZMod.eq_one_of_ne_zero hv, zmod2SignC_add, zmod2SignC_one, mul_neg_one,
    Fintype.expect_eq_sum_div_card, Finset.sum_neg_distrib, neg_div] at hshift
  have h2 : (2 : ℂ) * (𝔼 x : V, zmod2SignC (ℓ x)) = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    linear_combination hshift
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Character orthogonality for an `𝔽₂`-linear functional on a finite vector space `V`. -/
theorem expect_zmod2SignC_linearMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (ℓ : V →ₗ[ZMod 2] ZMod 2) [Decidable (ℓ = 0)] :
    (𝔼 x : V, zmod2SignC (ℓ x)) = if ℓ = 0 then 1 else 0 := by
  by_cases h0 : ℓ = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    exact expect_zmod2SignC_linearMap_of_ne_zero h0

/-! ### Quadratic polynomials, discrete derivatives, and 7-point local correction -/

/-- Characteristic-2 addition expansion for any Boolean function via its polar form:
`q (u + v) = q u + q v + q 0 + quadPolarForm q u v`. -/
theorem quad_add_eq {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (u v : Fin n → ZMod 2) :
    q (u + v) = q u + q v + q 0 + quadPolarForm q u v := by
  unfold quadPolarForm
  linear_combination -(CharTwo.add_self_eq_zero (q u) + CharTwo.add_self_eq_zero (q v) +
    CharTwo.add_self_eq_zero (q 0))

/-- Translating a function preserves `boolAlgDeg` bounds. -/
theorem boolAlgDeg_translate_le {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (t : Fin n → ZMod 2) :
    boolAlgDeg (fun x => q (x + t)) ≤ boolAlgDeg q := by
  simpa using boolAlgDeg_affine_le q LinearMap.id t

/-- Translating a quadratic function preserves its polar bilinear form (Eq. (2) of TR26-360). -/
theorem quadPolarForm_translate {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2} (hq : boolAlgDeg q ≤ 2)
    (t u v : Fin n → ZMod 2) :
    quadPolarForm (fun x => q (x + t)) u v = quadPolarForm q u v := by
  unfold quadPolarForm
  dsimp only
  rw [zero_add, quad_add_eq q (u + v) t, quad_add_eq q u t, quad_add_eq q v t, quad_add_eq q u v,
    quadPolarForm_add_left hq u v t]
  linear_combination (2 * q t + q 0 + quadPolarForm q u t + quadPolarForm q v t) *
    (by decide : (2 : ZMod 2) = 0)

/-- Shifted second discrete derivative of a quadratic function equals `quadPolarForm q u v`
independently of the basepoint `x` (Eq. (2) of TR26-360). -/
theorem quad_second_deriv_eq_polar {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2}
    (hq : boolAlgDeg q ≤ 2) (x u v : Fin n → ZMod 2) :
    q (x + u + v) + q (x + u) + q (x + v) + q x = quadPolarForm q u v := by
  simpa only [quadPolarForm, zero_add, show u + v + x = x + u + v by abel,
    show u + x = x + u by abel, show v + x = x + v by abel] using quadPolarForm_translate hq x u v

/-- **Vanishing of third discrete derivatives for quadratic polynomials over `𝔽₂ⁿ`**:
for every `q` with `boolAlgDeg q ≤ 2` and all `x, h₁, h₂, h₃`, the sum of `q` over the eight
corners of the 3-dimensional Gowers cube vanishes. -/
theorem quad_cube_sum_eq_zero {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2} (hq : boolAlgDeg q ≤ 2)
    (x h₁ h₂ h₃ : Fin n → ZMod 2) :
    q x + q (x + h₁) + q (x + h₂) + q (x + h₃) +
      q (x + h₁ + h₂) + q (x + h₁ + h₃) + q (x + h₂ + h₃) + q (x + h₁ + h₂ + h₃) = 0 := by
  have hB := quad_second_deriv_eq_polar hq (x + h₃) h₁ h₂
  rw [show x + h₃ + h₁ = x + h₁ + h₃ by abel, show x + h₃ + h₂ = x + h₂ + h₃ by abel,
    show x + h₁ + h₃ + h₂ = x + h₁ + h₂ + h₃ by abel] at hB
  linear_combination CharTwo.add_eq_zero.2 ((quad_second_deriv_eq_polar hq x h₁ h₂).trans hB.symm)

/-- The 3-fold iterated forward difference `Cslib.Fourier.iterAddDeriv` vanishes identically on
every quadratic polynomial over `𝔽₂ⁿ`. -/
theorem iterAddDeriv_three_eq_zero_of_boolAlgDeg_le_two {n : ℕ}
    {q : (Fin n → ZMod 2) → ZMod 2} (hq : boolAlgDeg q ≤ 2)
    (h : Fin 3 → (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    iterAddDeriv h q x = 0 := by
  simp only [iterAddDeriv_succ, iterAddDeriv_zero, fwdDiff, sub_eq_add_neg, CharTwo.neg_eq,
    show (Fin.succ (0 : Fin 2)) = (1 : Fin 3) from rfl,
    show (Fin.succ (0 : Fin 1)).succ = (2 : Fin 3) from rfl]
  linear_combination quad_cube_sum_eq_zero hq x (h 0) (h 1) (h 2)

/-- **Seven-point local correction identity for quadratic polynomials** (Eq. (1) of TR26-360):
for every quadratic `q : 𝔽₂ⁿ → 𝔽₂` and every cube `(x, h₁, h₂, h₃)`, `q(x)` is the sum of `q` at
the seven remaining vertices of the cube. -/
theorem quad_seven_point_recovery {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2}
    (hq : boolAlgDeg q ≤ 2) (x h₁ h₂ h₃ : Fin n → ZMod 2) :
    q x = q (x + h₁) + q (x + h₂) + q (x + h₃) +
      q (x + h₁ + h₂) + q (x + h₁ + h₃) + q (x + h₂ + h₃) + q (x + h₁ + h₂ + h₃) :=
  CharTwo.add_eq_zero.1 (by linear_combination quad_cube_sum_eq_zero hq x h₁ h₂ h₃)

/-- Three of the seven cube vertices already sum to `x`, showing `x ∈ A + A + A`. -/
theorem cube_three_vertices_sum {n : ℕ} (x h₁ h₂ : Fin n → ZMod 2) :
    (x + h₁) + (x + h₂) + (x + h₁ + h₂) = x :=
  funext fun i => by
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (x i) + CharTwo.add_self_eq_zero (h₁ i) +
      CharTwo.add_self_eq_zero (h₂ i)

/-- Every `𝔽₂`-linear combination of quadratic functions has algebraic degree at most `2`. -/
theorem boolAlgDeg_linComb_le_two {n d : ℕ}
    (qs : Fin d → (Fin n → ZMod 2) → ZMod 2) (hqs : ∀ j, boolAlgDeg (qs j) ≤ 2)
    (c : Fin d → ZMod 2) :
    boolAlgDeg (fun x => ∑ j : Fin d, c j * qs j x) ≤ 2 :=
  boolAlgDeg_sum_le univ _ fun j _ => (boolAlgDeg_const_mul_le _ _).trans (hqs j)

/-- Polar form of a linear combination is the corresponding linear combination of polar forms. -/
theorem quadPolarForm_linComb {n d : ℕ}
    (qs : Fin d → (Fin n → ZMod 2) → ZMod 2) (c : Fin d → ZMod 2) (u v : Fin n → ZMod 2) :
    quadPolarForm (fun x => ∑ j : Fin d, c j * qs j x) u v =
      ∑ j : Fin d, c j * quadPolarForm (qs j) u v := by
  sum_ring [quadPolarForm]

/-! ### Restricted symplectic radical, bilinear rank, and canonical quadratic lifts -/

/-- The restricted symplectic radical `{u ∈ V | ∀ v ∈ V, quadPolarForm q u v = 0}` of a quadratic
function `q` on a subspace `V ≤ 𝔽₂ⁿ`. -/
def quadRadicalOn {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (q : (Fin n → ZMod 2) → ZMod 2) (hq : boolAlgDeg q ≤ 2) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {u | u ∈ V ∧ ∀ v ∈ V, quadPolarForm q u v = 0}
  zero_mem' := ⟨V.zero_mem, fun v _ => isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin hq) v⟩
  add_mem' {u₁ u₂} hu₁ hu₂ :=
    ⟨V.add_mem hu₁.left hu₂.left, fun v hv => by
      rw [quadPolarForm_add_left hq, hu₁.right v hv, hu₂.right v hv, add_zero]⟩
  smul_mem' c {u} hu :=
    ⟨V.smul_mem c hu.left, fun v hv => by
      rw [quadPolarForm_smul_left, hu.right v hv, mul_zero]⟩

/-- Membership characterization for `quadRadicalOn`. -/
@[simp, scoped grind =]
theorem mem_quadRadicalOn {n : ℕ} {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {q : (Fin n → ZMod 2) → ZMod 2} {hq : boolAlgDeg q ≤ 2} {u : Fin n → ZMod 2} :
    u ∈ quadRadicalOn V q hq ↔ u ∈ V ∧ ∀ v ∈ V, quadPolarForm q u v = 0 := by
  rfl

/-- The restricted radical is contained in `V`. -/
theorem quadRadicalOn_le {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (q : (Fin n → ZMod 2) → ZMod 2) (hq : boolAlgDeg q ≤ 2) :
    quadRadicalOn V q hq ≤ V := by
  intro _ hu
  exact hu.left

/-- The rank `rk_V(q) = dim(V) - dim(rad_V(B_q))` of a quadratic function `q` on a subspace `V`
(Definition 3.1 of TR26-360). -/
noncomputable def quadRankOn {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (q : (Fin n → ZMod 2) → ZMod 2) (hq : boolAlgDeg q ≤ 2) : ℕ :=
  Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) (quadRadicalOn V q hq)

/-- Defining equation of `quadRankOn`. -/
theorem quadRankOn_eq_sub {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (q : (Fin n → ZMod 2) → ZMod 2) (hq : boolAlgDeg q ≤ 2) :
    quadRankOn V q hq =
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) (quadRadicalOn V q hq) := by
  rfl

/-- `quadRankOn V q hq + finrank (quadRadicalOn V q hq) = finrank V`. -/
theorem quadRankOn_add_finrank_radical {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (q : (Fin n → ZMod 2) → ZMod 2) (hq : boolAlgDeg q ≤ 2) :
    quadRankOn V q hq + Module.finrank (ZMod 2) (quadRadicalOn V q hq) =
      Module.finrank (ZMod 2) V := by
  have hle : Module.finrank (ZMod 2) (quadRadicalOn V q hq) ≤ Module.finrank (ZMod 2) V :=
    Submodule.finrank_mono (quadRadicalOn_le V q hq)
  unfold quadRankOn
  omega

/-- The restricted bilinear rank is bounded above by `finrank V`. -/
theorem quadRankOn_le_finrank {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (q : (Fin n → ZMod 2) → ZMod 2) (hq : boolAlgDeg q ≤ 2) :
    quadRankOn V q hq ≤ Module.finrank (ZMod 2) V := by
  exact Nat.sub_le _ _

scoped grind_pattern quadRankOn_le_finrank => quadRankOn V q hq

/-- Translating a quadratic function preserves its restricted radical on any subspace `V`. -/
private theorem quadRadicalOn_translate {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    {q : (Fin n → ZMod 2) → ZMod 2} (hq : boolAlgDeg q ≤ 2) (t : Fin n → ZMod 2) :
    quadRadicalOn V (fun x => q (x + t)) ((boolAlgDeg_translate_le q t).trans hq) =
      quadRadicalOn V q hq := by
  ext u
  simp only [mem_quadRadicalOn, quadPolarForm_translate hq]

/-- Translating a quadratic function preserves its bilinear rank on any subspace `V`. -/
@[simp]
theorem quadRankOn_translate {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    {q : (Fin n → ZMod 2) → ZMod 2} (hq : boolAlgDeg q ≤ 2) (t : Fin n → ZMod 2) :
    quadRankOn V (fun x => q (x + t)) ((boolAlgDeg_translate_le q t).trans hq) =
      quadRankOn V q hq := by
  unfold quadRankOn
  rw [quadRadicalOn_translate]

/-- Predicate characterizing an alternating symmetric `𝔽₂`-bilinear form on a subspace `V ≤ 𝔽₂ⁿ`. -/
structure IsAltSymBilinOn {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) : Prop where
  /-- Additivity in the second argument on `V`. -/
  add_right : ∀ u ∈ V, ∀ v₁ ∈ V, ∀ v₂ ∈ V, B u (v₁ + v₂) = B u v₁ + B u v₂
  /-- Symmetry on `V`. -/
  symm : ∀ u ∈ V, ∀ v ∈ V, B u v = B v u
  /-- Vanishing on the diagonal of `V`. -/
  self_zero : ∀ u ∈ V, B u u = 0

/-- Vanishing on `0` in the second argument for `IsAltSymBilinOn`. -/
private theorem IsAltSymBilinOn.zero_right {n : ℕ} {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilinOn V B)
    {u : Fin n → ZMod 2} (hu : u ∈ V) : B u 0 = 0 := by
  simpa [CharTwo.add_self_eq_zero] using hB.add_right u hu 0 V.zero_mem 0 V.zero_mem

/-- Radical of an alternating bilinear form restricted to a subspace `V ≤ 𝔽₂ⁿ`. -/
private def bilinRadicalOn {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilinOn V B) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {u | u ∈ V ∧ ∀ v ∈ V, B u v = 0}
  zero_mem' := ⟨V.zero_mem, fun v hv => (hB.symm 0 V.zero_mem v hv).trans (hB.zero_right hv)⟩
  add_mem' {u₁ u₂} hu₁ hu₂ := ⟨V.add_mem hu₁.1 hu₂.1, fun v hv => by
    rw [hB.symm _ (V.add_mem hu₁.1 hu₂.1) v hv, hB.add_right v hv u₁ hu₁.1 u₂ hu₂.1,
      hB.symm v hv u₁ hu₁.1, hB.symm v hv u₂ hu₂.1, hu₁.2 v hv, hu₂.2 v hv, add_zero]⟩
  smul_mem' c {u} hu := ⟨V.smul_mem c hu.1, fun v hv => by
    rcases ZMod.eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, hB.symm 0 V.zero_mem v hv, hB.zero_right hv]
    · simpa using hu.2 v hv⟩

/-- Additivity in the first argument for `IsAltSymBilinOn`. -/
private theorem IsAltSymBilinOn.add_left {n : ℕ} {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilinOn V B)
    {u₁ u₂ v : Fin n → ZMod 2} (hu₁ : u₁ ∈ V) (hu₂ : u₂ ∈ V) (hv : v ∈ V) :
    B (u₁ + u₂) v = B u₁ v + B u₂ v := by
  rw [hB.symm _ (V.add_mem hu₁ hu₂) v hv, hB.add_right v hv u₁ hu₁ u₂ hu₂,
    hB.symm v hv u₁ hu₁, hB.symm v hv u₂ hu₂]

/-- Scalar-multiplication linearity in the second argument for `IsAltSymBilinOn`. -/
private theorem IsAltSymBilinOn.smul_right {n : ℕ} {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilinOn V B)
    (c : ZMod 2) {u v : Fin n → ZMod 2} (hu : u ∈ V) :
    B u (c • v) = c * B u v := by
  rcases ZMod.eq_zero_or_one c with rfl | rfl <;> simp [hB.zero_right hu]

/-- Scalar-multiplication linearity in the first argument for `IsAltSymBilinOn`. -/
private theorem IsAltSymBilinOn.smul_left {n : ℕ} {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilinOn V B)
    (c : ZMod 2) {u v : Fin n → ZMod 2} (hu : u ∈ V) (hv : v ∈ V) :
    B (c • u) v = c * B u v := by
  rw [hB.symm _ (V.smul_mem c hu) v hv, hB.smul_right c hv, hB.symm v hv u hu]

/-- Linear expansion in the first argument for `IsAltSymBilinOn`. -/
private theorem IsAltSymBilinOn.sum_left {n : ℕ} {ι : Type*}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilinOn V B)
    (s : Finset ι) (g : ι → Fin n → ZMod 2) (hg : ∀ i ∈ s, g i ∈ V)
    {v : Fin n → ZMod 2} (hv : v ∈ V) :
    B (∑ i ∈ s, g i) v = ∑ i ∈ s, B (g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bilinRadicalOn V hB).zero_mem.2 v hv
  | @insert a s ha ih =>
    have hgs : ∀ i ∈ s, g i ∈ V := fun i hi => hg i (mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hB.add_left (hg a (mem_insert_self a s)) (V.sum_mem hgs) hv, ih hgs]

/-- Linear expansion in the second argument for `IsAltSymBilinOn`. -/
private theorem IsAltSymBilinOn.sum_right {n : ℕ} {ι : Type*}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilinOn V B)
    {u : Fin n → ZMod 2} (hu : u ∈ V) (s : Finset ι) (g : ι → Fin n → ZMod 2)
    (hg : ∀ i ∈ s, g i ∈ V) :
    B u (∑ i ∈ s, g i) = ∑ i ∈ s, B u (g i) := by
  rw [hB.symm u hu _ (V.sum_mem hg), hB.sum_left s g hg hu]
  exact Finset.sum_congr rfl fun i hi => hB.symm _ (hg i hi) u hu

/-- Every `𝔽₂`-linear functional `ℓ : 𝔽₂ⁿ →ₗ 𝔽₂` has algebraic degree at most `1`. -/
theorem boolAlgDeg_linearMap_le_one {n : ℕ} (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    boolAlgDeg (fun x => ℓ x) ≤ 1 := by
  let α : Fin n → ZMod 2 := fun i => ℓ (Pi.single i 1)
  have hfun : (fun x : Fin n → ZMod 2 => ℓ x) = fun x => dotProduct x α := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, α]
  exact hfun ▸ boolAlgDeg_dotProduct_le_one α

/-- Upper-triangular bilinear-pair expansion for an alternating form `B` in a finite family of
vectors `b : Fin r → V`: `B (∑ aᵢ bᵢ) (∑ cⱼ bⱼ) = ∑_{i < j} B(bᵢ, bⱼ) (aᵢ cⱼ + cᵢ aⱼ)`. -/
private theorem IsAltSymBilinOn.eval_sum_eq_upperTriangular {n r : ℕ}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilinOn V B)
    (b : Fin r → Fin n → ZMod 2) (hb : ∀ i, b i ∈ V) (a c : Fin r → ZMod 2) :
    B (∑ i : Fin r, a i • b i) (∑ j : Fin r, c j • b j) =
      ∑ i : Fin r, ∑ j ∈ univ.filter (fun j : Fin r => i < j),
        B (b i) (b j) * (a i * c j + c i * a j) := by
  rw [hB.sum_left univ _ (fun i _ => V.smul_mem _ (hb i))
    (V.sum_mem fun j _ => V.smul_mem _ (hb j))]
  have hexp (i : Fin r) : B (a i • b i) (∑ j : Fin r, c j • b j) =
      (∑ j : Fin r, if i < j then B (b i) (b j) * (a i * c j) else 0) +
      (∑ j : Fin r, if j < i then B (b i) (b j) * (a i * c j) else 0) := by
    rw [hB.sum_right (V.smul_mem _ (hb i)) univ _ (fun j _ => V.smul_mem _ (hb j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB.smul_left _ (hb i) (V.smul_mem _ (hb j)), hB.smul_right _ (hb i)]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.not_gt, ↓reduceIte, add_zero]
      ring
    · simp [hB.self_zero _ (hb i)]
    · simp only [h, h.not_gt, ↓reduceIte, zero_add]
      ring
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := univ) (t := univ)
    (f := fun i j => if j < i then B (b i) (b j) * (a i * c j) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    split_ifs
    · rw [hB.symm _ (hb j) _ (hb i)]
      ring
    · simp

/-- **Canonical upper-triangular quadratic lift on a subspace `V`** (used in Lemma 4.6
`lem:regularisation` and in the `U³` integration step): every alternating symmetric bilinear
form `B` on `V ≤ 𝔽₂ⁿ` lifts to a global quadratic polynomial `q : 𝔽₂ⁿ → 𝔽₂` (`boolAlgDeg q ≤ 2`)
with `q 0 = 0`, `quadPolarForm q = B` on `V × V`, and `q (x + k) = q x` for every `x : 𝔽₂ⁿ` and
every `k ∈ V` in the radical of `B` on `V`. -/
theorem exists_quadLift_of_isAltSymBilinOn {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilinOn V B) :
    ∃ q : (Fin n → ZMod 2) → ZMod 2,
      boolAlgDeg q ≤ 2 ∧
      q 0 = 0 ∧
      (∀ u ∈ V, ∀ v ∈ V, quadPolarForm q u v = B u v) ∧
      (∀ x : Fin n → ZMod 2, ∀ k ∈ V, (∀ v ∈ V, B k v = 0) → q (x + k) = q x) := by
  classical
  let K := bilinRadicalOn V hB
  have hKV : K ≤ V := fun _ hu => hu.1
  obtain ⟨Usub, hUcomp⟩ := Submodule.exists_isCompl (K.comap V.subtype)
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := Usub.map V.subtype
  have hUV : U ≤ V := fun _ ⟨u, _, h⟩ => h ▸ u.property
  have hKU_disj : Disjoint K U := Submodule.disjoint_def.2 fun x hxK hxU => by
    rcases hxU with ⟨u, huU, rfl⟩
    simp [Submodule.disjoint_def.1 hUcomp.disjoint u hxK huU]
  have hKU_sup : K ⊔ U = V := le_antisymm (sup_le hKV hUV) fun x hxV => by
    rcases Submodule.mem_sup.1 (hUcomp.sup_eq_top ▸ Submodule.mem_top :
        (⟨x, hxV⟩ : V) ∈ K.comap V.subtype ⊔ Usub) with ⟨k, hk, u, hu, hku⟩
    exact (by simpa using congrArg Subtype.val hku : k.val + u.val = x) ▸
      Submodule.add_mem_sup hk ⟨u, hu, rfl⟩
  obtain ⟨Vcomp, hVcomp⟩ := Submodule.exists_isCompl V
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := K ⊔ Vcomp
  have hWcomp : IsCompl U W := ⟨Submodule.disjoint_def.2 fun x hxU hxW => by
    rcases Submodule.mem_sup.1 hxW with ⟨k, hk, c, hc, rfl⟩
    have hc0 : c = 0 := Submodule.disjoint_def.1 hVcomp.disjoint c
      (by simpa using V.sub_mem (hUV hxU) (hKV hk)) hc
    subst hc0
    rw [add_zero] at hxU ⊢
    exact Submodule.disjoint_def.1 hKU_disj k hk hxU, by
    rw [codisjoint_iff, show U ⊔ (K ⊔ Vcomp) = (K ⊔ U) ⊔ Vcomp by rw [sup_comm K U, sup_assoc],
      hKU_sup, hVcomp.sup_eq_top]⟩
  let π : (Fin n → ZMod 2) →ₗ[ZMod 2] U := Submodule.projectionOnto U W hWcomp
  have hπ_K : ∀ k ∈ K, π k = 0 := fun k hk =>
    Submodule.projectionOnto_apply_right hWcomp ⟨k, Submodule.mem_sup_left hk⟩
  let b : Basis (Fin (Module.finrank (ZMod 2) U)) (ZMod 2) U := Module.finBasis (ZMod 2) U
  let coord := fun i => (b.coord i).comp π
  let q : (Fin n → ZMod 2) → ZMod 2 := fun x =>
    ∑ i, ∑ j ∈ univ.filter (i < ·), B (b i).val (b j).val * (coord i x * coord j x)
  refine ⟨q, boolAlgDeg_sum_le univ _ fun i _ => boolAlgDeg_sum_le _ _ fun j _ =>
      (boolAlgDeg_const_mul_le _ _).trans ((boolAlgDeg_mul_le _ _).trans
        (Nat.add_le_add (boolAlgDeg_linearMap_le_one (coord i))
          (boolAlgDeg_linearMap_le_one (coord j)))), by simp [q], fun u hu v hv => ?_,
    fun x k hkV hkB => by
      simp only [q, coord, LinearMap.comp_apply, map_add, hπ_K k ⟨hkV, hkB⟩, add_zero]⟩
  have hpair (x₁ x₂ y₁ y₂ : ZMod 2) :
      (x₁ + y₁) * (x₂ + y₂) + x₁ * x₂ + y₁ * y₂ = x₁ * y₂ + y₁ * x₂ := by
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
  have hpol : quadPolarForm q u v = ∑ i, ∑ j ∈ univ.filter (i < ·),
      B (b i).val (b j).val * (coord i u * coord j v + coord i v * coord j u) := by
    simp only [quadPolarForm, q, map_add, map_zero, mul_zero, sum_const_zero, add_zero,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [← mul_add, ← mul_add, hpair]
  have hdecomp (w : Fin n → ZMod 2) (hw : w ∈ V) : w - (π w).val ∈ K := by
    rcases Submodule.mem_sup.1 (hKU_sup.symm ▸ hw) with ⟨kw, hkw, uw, huw, rfl⟩
    have hπw : π (kw + uw) = ⟨uw, huw⟩ := by
      rw [map_add, hπ_K kw hkw, zero_add]
      exact Submodule.projectionOnto_apply_left hWcomp ⟨uw, huw⟩
    simpa [hπw] using hkw
  have hBu : B u v = B (π u).val (π v).val := by
    have h1 := hdecomp u hu
    have h2 := hdecomp v hv
    conv_lhs => rw [show u = (u - (π u).val) + (π u).val by abel]
    rw [hB.add_left (hKV h1) (hUV (π u).property) hv, h1.2 v hv, zero_add]
    conv_lhs => rw [show v = (v - (π v).val) + (π v).val by abel]
    rw [hB.add_right _ (hUV (π u).property) _ (hKV h2) _ (hUV (π v).property),
      hB.symm _ (hUV (π u).property) _ (hKV h2), h2.2 _ (hUV (π u).property), zero_add]
  have hrep (w : Fin n → ZMod 2) : (π w).val = ∑ i, coord i w • (b i).val := by
    simpa only [Submodule.coe_sum, SetLike.val_smul, coord, LinearMap.comp_apply,
      Basis.coord_apply] using congrArg Subtype.val (b.sum_repr (π w)).symm
  rw [hpol, hBu, hrep u, hrep v]
  exact (hB.eval_sum_eq_upperTriangular (fun i => (b i).val) (fun i => hUV (b i).property)
    (fun i => coord i u) (fun j => coord j v)).symm

/-! ### Exponential sum bounds (Fact D.2 & Lemma D.5 of TR26-360) -/

/-- Cardinality of a finite `𝔽₂`-subspace as `2 ^ finrank`. -/
theorem card_submodule_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := V)

/-- Generic Weyl-differencing exponential-sum bound on any finite `𝔽₂`-vector space `W`:
if `P (x + h) + P x = P h + P 0 + B h x` for a bilinear adjoint `B : W →ₗ W →ₗ 𝔽₂` of
codimension at least `r`, then `‖𝔼_{x ∈ W} (-1) ^ P(x)‖ ≤ 2 ^ (-r / 2)`. -/
private theorem norm_expect_quad_phase_le_of_bilin {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] (P : W → ZMod 2)
    (B : W →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2))
    (hdiff : ∀ x h : W, P (x + h) + P x = P h + P 0 + B h x)
    {r : ℕ} (hcodim : r ≤ Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) (LinearMap.ker B)) :
    ‖𝔼 x : W, zmod2SignC (P x)‖ ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  set S : ℂ := 𝔼 x : W, zmod2SignC (P x)
  have hsq_eq : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      𝔼 h : W, zmod2SignC (P h + P 0) * (𝔼 x : W, zmod2SignC (B h x)) := by
    have hconj : conj S = 𝔼 x : W, zmod2SignC (P x) := by
      simp only [S, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast, zmod2SignC_conj]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj]
    simp only [S]
    rw [Finset.expect_mul]
    simp_rw [Finset.mul_expect, fun x : W => (Fintype.expect_equiv (Equiv.addLeft x)
      (fun h : W => zmod2SignC (P (x + h)) * zmod2SignC (P x))
      (fun y : W => zmod2SignC (P x) * zmod2SignC (P y)) fun _ => mul_comm _ _).symm]
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun x _ => by
      rw [← zmod2SignC_add, ← zmod2SignC_add, hdiff x h]
  have hnorm : ‖S‖ ^ 2 ≤ (Fintype.card (LinearMap.ker B) : ℝ) / (Fintype.card W : ℝ) := by
    have hle : ‖S‖ ^ 2 ≤ 𝔼 h : W, ‖if B h = 0 then (1 : ℂ) else 0‖ := by
      rw [← Real.norm_of_nonneg (sq_nonneg ‖S‖), ← Complex.norm_real, hsq_eq]
      exact (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun h _ => by
        rw [norm_mul, norm_zmod2SignC, one_mul, expect_zmod2SignC_linearMap (B h)])
    refine hle.trans_eq ?_
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    rw [show Fintype.card (LinearMap.ker B) = (univ.filter (· ∈ LinearMap.ker B)).card from
      Fintype.card_subtype _, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun h _ => by
      simp only [LinearMap.mem_ker]
      split_ifs <;> simp
  have hsq_le : ‖S‖ ^ 2 ≤ ((2 : ℝ) ^ (-(r : ℝ) / 2)) ^ 2 := by
    conv_rhs =>
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show -(r : ℝ) / 2 * (2 : ℕ) = -(r : ℝ) by
        norm_num]
    refine hnorm.trans ?_
    rw [card_submodule_zmod2 (V := LinearMap.ker B), card_submodule_zmod2 (V := W)]
    push_cast
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_le_iff₀ (by positivity)]
    have hle_ker : Module.finrank (ZMod 2) (LinearMap.ker B) + r ≤ Module.finrank (ZMod 2) W := by
      have := Submodule.finrank_le (LinearMap.ker B)
      omega
    calc (2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker B)
        = ((2 : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ (Module.finrank (ZMod 2) (LinearMap.ker B) + r) := by
          rw [pow_add, mul_comm ((2 : ℝ) ^ _), ← mul_assoc, inv_mul_cancel₀ (by positivity),
            one_mul]
      _ ≤ ((2 : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ Module.finrank (ZMod 2) W :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hle_ker) (by positivity)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le

/-- **Fact D.2 (`fct:expsum`) of TR26-360**: high-rank quadratic exponential sums on any
subspace `V ≤ 𝔽₂ⁿ` are small:
`‖𝔼_{x ∈ V} (-1) ^ (q(x) + ℓ(x))‖ ≤ 2 ^ (-rk_V(q) / 2)`. -/
theorem norm_expect_quad_phase_le {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype V]
    {q : (Fin n → ZMod 2) → ZMod 2} (hq : boolAlgDeg q ≤ 2)
    (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ‖𝔼 x : V, zmod2SignC (q x.val + ℓ x.val)‖ ≤ (2 : ℝ) ^ (-(quadRankOn V q hq : ℝ) / 2) := by
  let B : V →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun h =>
        { toFun := fun x => quadPolarForm q x.val h.val
          map_add' := fun x y => quadPolarForm_add_left hq x.val y.val h.val
          map_smul' := fun c x => by simpa using quadPolarForm_smul_left q c x.val h.val }
      map_add' := fun h₁ h₂ => LinearMap.ext fun x => quadPolarForm_add_right hq x.val h₁.val h₂.val
      map_smul' := fun c h => LinearMap.ext fun x => by
        simpa [quadPolarForm_symm] using quadPolarForm_smul_left q c h.val x.val }
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker B) =
      Module.finrank (ZMod 2) (quadRadicalOn V q hq) :=
    ({ toFun := fun u => ⟨u.val.val, u.val.property, fun v hv => by
          simpa [B, quadPolarForm_symm] using
            DFunLike.congr_fun (LinearMap.mem_ker.1 u.property) ⟨v, hv⟩⟩
       invFun := fun u => ⟨⟨u.val, u.property.1⟩, LinearMap.mem_ker.2 (LinearMap.ext fun x => by
         simpa [B, quadPolarForm_symm] using u.property.2 x.val x.property)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : LinearMap.ker B ≃ₗ[ZMod 2] quadRadicalOn V q hq).finrank_eq
  refine norm_expect_quad_phase_le_of_bilin (fun x : V => q x.val + ℓ x.val) B
    (fun x h => ?_) (by rw [hker_eq, quadRankOn])
  change q (x.val + h.val) + ℓ (x.val + h.val) + (q x.val + ℓ x.val) =
    q h.val + ℓ h.val + (q 0 + ℓ 0) + quadPolarForm q x.val h.val
  rw [quad_add_eq q x.val h.val, map_add, map_zero]
  linear_combination CharTwo.add_self_eq_zero (q x.val) + CharTwo.add_self_eq_zero (ℓ x.val)

/-- Block quadratic polynomial `P(x) = ∑ᵢ q_{cDiag i}(xᵢ) + ∑_{i < j} B_{cOff i j}(xᵢ, xⱼ)`
on `Fin m → V`. -/
@[expose] def blockQuadPoly {n d m : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (qs : Fin d → (Fin n → ZMod 2) → ZMod 2)
    (cDiag : Fin m → Fin d → ZMod 2) (cOff : Fin m → Fin m → Fin d → ZMod 2)
    (x : Fin m → V) : ZMod 2 :=
  (∑ i : Fin m, ∑ k : Fin d, cDiag i k * qs k (x i).val) +
  (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
    ∑ k : Fin d, cOff i j k * quadPolarForm (qs k) (x i).val (x j).val)

/-- Associated bilinear form `B_P(x, h) = P(x + h) + P(x) + P(h) + P(0)` of `blockQuadPoly`. -/
private def blockQuadBilin {n d m : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (qs : Fin d → (Fin n → ZMod 2) → ZMod 2)
    (cDiag : Fin m → Fin d → ZMod 2) (cOff : Fin m → Fin m → Fin d → ZMod 2)
    (x h : Fin m → V) : ZMod 2 :=
  (∑ i : Fin m, ∑ k : Fin d, cDiag i k * quadPolarForm (qs k) (x i).val (h i).val) +
  (∑ i : Fin m, ∑ j ∈ univ.filter (fun j : Fin m => i < j),
    ∑ k : Fin d, cOff i j k *
      (quadPolarForm (qs k) (x i).val (h j).val + quadPolarForm (qs k) (h i).val (x j).val))

private theorem quadPolarForm_zero_left' {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2}
    (hq : boolAlgDeg q ≤ 2) (w : Fin n → ZMod 2) : quadPolarForm q 0 w = 0 :=
  isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin hq) w

private theorem quadPolarForm_zero_right' {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2}
    (hq : boolAlgDeg q ≤ 2) (w : Fin n → ZMod 2) : quadPolarForm q w 0 = 0 :=
  (quadPolarForm_symm q w 0).trans (quadPolarForm_zero_left' hq w)

/-- Polar addition identity for `blockQuadPoly`. -/
private theorem blockQuadPoly_add {n d m : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (qs : Fin d → (Fin n → ZMod 2) → ZMod 2) (hqs : ∀ k, boolAlgDeg (qs k) ≤ 2)
    (cDiag : Fin m → Fin d → ZMod 2) (cOff : Fin m → Fin m → Fin d → ZMod 2)
    (x h : Fin m → V) :
    blockQuadPoly V qs cDiag cOff (x + h) + blockQuadPoly V qs cDiag cOff x =
      blockQuadPoly V qs cDiag cOff h + blockQuadPoly V qs cDiag cOff 0 +
        blockQuadBilin V qs cDiag cOff x h := by
  have hdiag (i : Fin m) (k : Fin d) :
      qs k ((x + h) i).val + qs k (x i).val =
        qs k (h i).val + qs k 0 + quadPolarForm (qs k) (x i).val (h i).val := by
    change qs k ((x i).val + (h i).val) + qs k (x i).val = _
    rw [quad_add_eq (qs k) (x i).val (h i).val]
    linear_combination CharTwo.add_self_eq_zero (qs k (x i).val)
  have hoff (i j : Fin m) (k : Fin d) :
      quadPolarForm (qs k) ((x + h) i).val ((x + h) j).val +
        quadPolarForm (qs k) (x i).val (x j).val =
        quadPolarForm (qs k) (h i).val (h j).val +
          (quadPolarForm (qs k) (x i).val (h j).val +
            quadPolarForm (qs k) (h i).val (x j).val) := by
    change quadPolarForm (qs k) ((x i).val + (h i).val) ((x j).val + (h j).val) + _ = _
    rw [quadPolarForm_add_left (hqs k), quadPolarForm_add_right (hqs k),
      quadPolarForm_add_right (hqs k)]
    linear_combination CharTwo.add_self_eq_zero (quadPolarForm (qs k) (x i).val (x j).val)
  have hsum1 :
      (∑ i : Fin m, ∑ k : Fin d, cDiag i k * qs k ((x + h) i).val) +
        (∑ i : Fin m, ∑ k : Fin d, cDiag i k * qs k (x i).val) =
      (∑ i : Fin m, ∑ k : Fin d, cDiag i k * qs k (h i).val) +
        (∑ i : Fin m, ∑ k : Fin d, cDiag i k * qs k 0) +
        (∑ i : Fin m, ∑ k : Fin d, cDiag i k * quadPolarForm (qs k) (x i).val (h i).val) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add, hdiag]
  have hsum2 :
      (∑ i : Fin m, ∑ j ∈ univ.filter (i < ·),
          ∑ k : Fin d, cOff i j k * quadPolarForm (qs k) ((x + h) i).val ((x + h) j).val) +
        (∑ i : Fin m, ∑ j ∈ univ.filter (i < ·),
          ∑ k : Fin d, cOff i j k * quadPolarForm (qs k) (x i).val (x j).val) =
      (∑ i : Fin m, ∑ j ∈ univ.filter (i < ·),
          ∑ k : Fin d, cOff i j k * quadPolarForm (qs k) (h i).val (h j).val) +
        (∑ i : Fin m, ∑ j ∈ univ.filter (i < ·),
          ∑ k : Fin d, cOff i j k *
            (quadPolarForm (qs k) (x i).val (h j).val +
              quadPolarForm (qs k) (h i).val (x j).val)) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add, hoff]
  simp only [blockQuadPoly, blockQuadBilin, Pi.zero_apply, ZeroMemClass.coe_zero,
    quadPolarForm_zero_left' (hqs _), mul_zero, sum_const_zero, add_zero]
  linear_combination hsum1 + hsum2

/-- Bilinear adjoint linear map `h ↦ (x ↦ blockQuadBilin V qs cDiag cOff x h)`. -/
private def blockQuadBilinMap {n d m : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (qs : Fin d → (Fin n → ZMod 2) → ZMod 2) (hqs : ∀ k, boolAlgDeg (qs k) ≤ 2)
    (cDiag : Fin m → Fin d → ZMod 2) (cOff : Fin m → Fin m → Fin d → ZMod 2) :
    (Fin m → V) →ₗ[ZMod 2] ((Fin m → V) →ₗ[ZMod 2] ZMod 2) where
  toFun h :=
    { toFun := fun x => blockQuadBilin V qs cDiag cOff x h
      map_add' := fun x₁ x₂ => by
        simp only [blockQuadBilin, Pi.add_apply, Submodule.coe_add,
          quadPolarForm_add_left (hqs _), quadPolarForm_add_right (hqs _),
          mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        rcases ZMod.eq_zero_or_one c with rfl | rfl <;>
          simp [blockQuadBilin, quadPolarForm_zero_left' (hqs _),
            quadPolarForm_zero_right' (hqs _)] }
  map_add' h₁ h₂ := LinearMap.ext fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, blockQuadBilin, Pi.add_apply,
      Submodule.coe_add, quadPolarForm_add_right (hqs _), quadPolarForm_add_left (hqs _),
      mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c h := LinearMap.ext fun x => by
    rcases ZMod.eq_zero_or_one c with rfl | rfl <;>
      simp [blockQuadBilin, quadPolarForm_zero_left' (hqs _), quadPolarForm_zero_right' (hqs _)]

/-- Extracting a nonzero single-block evaluation of `blockQuadBilinMap` from a nonzero block
coefficient. -/
private theorem exists_nonzero_block_eval {n d m : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (qs : Fin d → (Fin n → ZMod 2) → ZMod 2) (hqs : ∀ k, boolAlgDeg (qs k) ≤ 2)
    (cDiag : Fin m → Fin d → ZMod 2) (cOff : Fin m → Fin m → Fin d → ZMod 2)
    (hnonzero : (∃ i, cDiag i ≠ 0) ∨ (∃ i j, i < j ∧ cOff i j ≠ 0)) :
    ∃ (i₀ j₀ : Fin m) (μ : Fin d → ZMod 2), μ ≠ 0 ∧
      ∀ (u y : V), blockQuadBilinMap V qs hqs cDiag cOff (Pi.single i₀ u) (Pi.single j₀ y) =
        quadPolarForm (fun z => ∑ k, μ k * qs k z) y.val u.val := by
  have hz0 := fun k => quadPolarForm_zero_left' (hqs k)
  have hz0r := fun k => quadPolarForm_zero_right' (hqs k)
  rcases hnonzero with ⟨i₀, hi₀⟩ | ⟨i₀, j₀, hij, hij_ne⟩
  · refine ⟨i₀, i₀, cDiag i₀, hi₀, fun u y => ?_⟩
    change blockQuadBilin V qs cDiag cOff (Pi.single i₀ y) (Pi.single i₀ u) = _
    rw [quadPolarForm_linComb, blockQuadBilin]
    simp only [Pi.single_apply]
    have hdiag : (∑ i : Fin m, ∑ k : Fin d, cDiag i k * quadPolarForm (qs k)
        (if i = i₀ then y else 0 : V).val (if i = i₀ then u else 0 : V).val) =
        ∑ k : Fin d, cDiag i₀ k * quadPolarForm (qs k) y.val u.val :=
      Finset.sum_eq_single i₀ (fun i _ hne => by simp [hne, hz0]) (by simp) |>.trans (by simp)
    have hoff : (∑ i : Fin m, ∑ j ∈ univ.filter (i < ·), ∑ k : Fin d, cOff i j k *
        (quadPolarForm (qs k) (if i = i₀ then y else 0 : V).val (if j = i₀ then u else 0 : V).val +
         quadPolarForm (qs k) (if i = i₀ then u else 0 : V).val
           (if j = i₀ then y else 0 : V).val)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => by
        by_cases hi : i = i₀
        · subst hi
          simp [(mem_filter.1 hj).2.ne', hz0r]
        · simp [hi, hz0]
    rw [hdiag, hoff, add_zero]
  · refine ⟨j₀, i₀, cOff i₀ j₀, hij_ne, fun u y => ?_⟩
    change blockQuadBilin V qs cDiag cOff (Pi.single i₀ y) (Pi.single j₀ u) = _
    rw [quadPolarForm_linComb, blockQuadBilin]
    simp only [Pi.single_apply]
    have hdiag : (∑ i : Fin m, ∑ k : Fin d, cDiag i k * quadPolarForm (qs k)
        (if i = i₀ then y else 0 : V).val (if i = j₀ then u else 0 : V).val) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
        by_cases hi : i = i₀
        · subst hi
          simp [hij.ne, hz0r]
        · simp [hi, hz0]
    have hoff : (∑ i : Fin m, ∑ j ∈ univ.filter (i < ·), ∑ k : Fin d, cOff i j k *
        (quadPolarForm (qs k) (if i = i₀ then y else 0 : V).val (if j = j₀ then u else 0 : V).val +
         quadPolarForm (qs k) (if i = j₀ then u else 0 : V).val
           (if j = i₀ then y else 0 : V).val)) =
        ∑ k : Fin d, cOff i₀ j₀ k * quadPolarForm (qs k) y.val u.val := by
      rw [Finset.sum_eq_single i₀ _ (by simp), Finset.sum_eq_single j₀ _ (by simp [hij])]
      · exact Finset.sum_congr rfl fun k _ => by simp [hij.ne, hij.ne', hz0]
      · exact fun j hj hjne => Finset.sum_eq_zero fun k _ => by
          simp [hjne, hij.ne, (mem_filter.1 hj).2.ne', hz0r]
      · exact fun i _ hine => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => by
          have hlt := (mem_filter.1 hj).2
          by_cases hj' : j = i₀
          · subst hj'
            simp [hine, show i ≠ j₀ by omega, hz0]
          · simp [hine, hj', hz0, hz0r]
    rw [hdiag, zero_add, hoff]

/-- Rank inheritance for `blockQuadBilinMap`: a nonzero block forces `codim(ker BpLin) ≥ r`. -/
private theorem codim_ker_blockQuadBilinMap_ge {n d m r : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (qs : Fin d → (Fin n → ZMod 2) → ZMod 2) (hqs : ∀ k, boolAlgDeg (qs k) ≤ 2)
    (hrank : ∀ c : Fin d → ZMod 2, c ≠ 0 →
      r ≤ quadRankOn V (fun x => ∑ k, c k * qs k x) (boolAlgDeg_linComb_le_two qs hqs c))
    (cDiag : Fin m → Fin d → ZMod 2) (cOff : Fin m → Fin m → Fin d → ZMod 2)
    (hnonzero : (∃ i, cDiag i ≠ 0) ∨ (∃ i j, i < j ∧ cOff i j ≠ 0)) :
    r ≤ Module.finrank (ZMod 2) (Fin m → V) -
      Module.finrank (ZMod 2) (LinearMap.ker (blockQuadBilinMap V qs hqs cDiag cOff)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨i₀, j₀, μ, hμ, hblock_eq⟩ := exists_nonzero_block_eval V qs hqs cDiag cOff hnonzero
  let BpLin := blockQuadBilinMap V qs hqs cDiag cOff
  let φ : (Fin m → V) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun h => (BpLin h).comp (LinearMap.single (R := ZMod 2) (φ := fun _ : Fin m => V) j₀)
      map_add' := fun _ _ => LinearMap.ext fun y => by simp
      map_smul' := fun _ _ => LinearMap.ext fun y => by simp }
  let ψ : V →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    φ.comp (LinearMap.single (R := ZMod 2) (φ := fun _ : Fin m => V) i₀)
  have hker_le : LinearMap.ker BpLin ≤ LinearMap.ker φ := fun h hh =>
    LinearMap.mem_ker.2 (LinearMap.ext fun y => by simp [φ, LinearMap.mem_ker.1 hh])
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  let qμ := fun z => ∑ k, μ k * qs k z
  let hqμ := boolAlgDeg_linComb_le_two qs hqs μ
  have hker_ψ : Module.finrank (ZMod 2) (LinearMap.ker ψ) =
      Module.finrank (ZMod 2) (quadRadicalOn V qμ hqμ) :=
    ({ toFun := fun u => ⟨u.val.val, u.val.property, fun v hv => by
          have h0 := DFunLike.congr_fun (LinearMap.mem_ker.1 u.property) ⟨v, hv⟩
          change BpLin (Pi.single i₀ u.val) (Pi.single j₀ ⟨v, hv⟩) = 0 at h0
          rwa [hblock_eq, quadPolarForm_symm] at h0⟩
       invFun := fun u => ⟨⟨u.val, u.property.1⟩, LinearMap.mem_ker.2 (LinearMap.ext fun y => by
         change BpLin (Pi.single i₀ ⟨u.val, u.property.1⟩) (Pi.single j₀ y) = 0
         rw [hblock_eq, quadPolarForm_symm]
         exact u.property.2 y.val y.property)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : LinearMap.ker ψ ≃ₗ[ZMod 2] quadRadicalOn V qμ hqμ).finrank_eq
  have h1 := hrank μ hμ
  unfold quadRankOn at h1
  have h2 := Submodule.finrank_mono (LinearMap.range_comp_le_range
    (LinearMap.single (R := ZMod 2) (φ := fun _ : Fin m => V) i₀) φ)
  have h3 := Submodule.finrank_mono hker_le
  dsimp only [qμ, hqμ, ψ] at hker_ψ hrn_ψ
  dsimp only [BpLin] at h3
  omega

/-- **Lemma D.5 (`lem:blockrank`) of TR26-360 — Exponential sum bound for block quadratic maps**:
if `qs : Fin d → (𝔽₂ⁿ → 𝔽₂)` has uniform rank `≥ r` on `V` and at least one block `cDiag i` or
`cOff i j` (`i < j`) is nonzero, then the block quadratic exponential sum on `Fin m → V` has norm
at most `2 ^ (-r / 2)`. -/
theorem norm_expect_block_quad_phase_le {n d m r : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype V]
    (qs : Fin d → (Fin n → ZMod 2) → ZMod 2) (hqs : ∀ k, boolAlgDeg (qs k) ≤ 2)
    (hrank : ∀ c : Fin d → ZMod 2, c ≠ 0 →
      r ≤ quadRankOn V (fun x => ∑ k, c k * qs k x) (boolAlgDeg_linComb_le_two qs hqs c))
    (cDiag : Fin m → Fin d → ZMod 2) (cOff : Fin m → Fin m → Fin d → ZMod 2)
    (hnonzero : (∃ i, cDiag i ≠ 0) ∨ (∃ i j, i < j ∧ cOff i j ≠ 0))
    (L : (Fin m → V) →ₗ[ZMod 2] ZMod 2) (c0 : ZMod 2) :
    ‖𝔼 x : Fin m → V, zmod2SignC (blockQuadPoly V qs cDiag cOff x + L x + c0)‖ ≤
      (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  refine norm_expect_quad_phase_le_of_bilin
    (fun x : Fin m → V => blockQuadPoly V qs cDiag cOff x + L x + c0)
    (blockQuadBilinMap V qs hqs cDiag cOff) (fun x h => ?_)
    (codim_ker_blockQuadBilinMap_ge V qs hqs hrank cDiag cOff hnonzero)
  change blockQuadPoly V qs cDiag cOff (x + h) + L (x + h) + c0 +
      (blockQuadPoly V qs cDiag cOff x + L x + c0) =
    blockQuadPoly V qs cDiag cOff h + L h + c0 +
      (blockQuadPoly V qs cDiag cOff 0 + L 0 + c0) + blockQuadBilin V qs cDiag cOff x h
  rw [map_add, map_zero]
  linear_combination blockQuadPoly_add V qs hqs cDiag cOff x h +
    CharTwo.add_self_eq_zero (L x)

/-! ### Quadratic varieties, bilinear varieties, cubes, and local `U³` norm -/

/-- A quadratic variety `W = {x ∈ origin + dir | ∀ j, quads j x = rhs j}` over `𝔽₂ⁿ`
(Section 3 of TR26-360). Its linear codimension is `n - dim(dir)` and its quadratic complexity
is `quadCount`. -/
structure QuadraticVariety (n : ℕ) where
  /-- Basepoint of the ambient affine subspace `origin + dir`. -/
  origin : Fin n → ZMod 2
  /-- Linear direction subspace `V₀` of the ambient affine subspace. -/
  dir : Submodule (ZMod 2) (Fin n → ZMod 2)
  /-- Number `d₂` of defining quadratic equations. -/
  quadCount : ℕ
  /-- Defining quadratic polynomials `q_j : 𝔽₂ⁿ → 𝔽₂`. -/
  quads : Fin quadCount → (Fin n → ZMod 2) → ZMod 2
  /-- Every defining polynomial has algebraic degree at most `2`. -/
  quads_deg : ∀ j, boolAlgDeg (quads j) ≤ 2
  /-- Target values `b_j ∈ 𝔽₂` of the quadratic equations. -/
  rhs : Fin quadCount → ZMod 2

namespace QuadraticVariety

variable {n : ℕ}

/-- Linear codimension `d₁ = n - dim(dir)` of the ambient affine subspace. -/
noncomputable def linCodim (W : QuadraticVariety n) : ℕ :=
  n - Module.finrank (ZMod 2) W.dir

/-- Defining equation of `W.linCodim`. -/
@[simp, scoped grind =]
theorem linCodim_eq (W : QuadraticVariety n) :
    W.linCodim = n - Module.finrank (ZMod 2) W.dir := by
  rfl

/-- Total complexity `d₁ + d₂` of a quadratic variety. -/
noncomputable def complexity (W : QuadraticVariety n) : ℕ :=
  W.linCodim + W.quadCount

/-- Defining equation of `W.complexity`. -/
@[simp, scoped grind =]
theorem complexity_eq (W : QuadraticVariety n) :
    W.complexity = W.linCodim + W.quadCount := by
  rfl

/-- Ambient affine subspace `origin + dir` as a `Finset`. -/
noncomputable def ambient (W : QuadraticVariety n) : Finset (Fin n → ZMod 2) :=
  open Classical in
  univ.filter fun x => x + W.origin ∈ W.dir

/-- Carrier `W = {x ∈ origin + dir | ∀ j, quads j x = rhs j}` as a `Finset`. -/
noncomputable def carrier (W : QuadraticVariety n) : Finset (Fin n → ZMod 2) :=
  open Classical in
  univ.filter fun x => x + W.origin ∈ W.dir ∧ ∀ j, W.quads j x = W.rhs j

/-- Membership characterization for `W.ambient`. -/
@[simp, scoped grind =]
theorem mem_ambient (W : QuadraticVariety n) (x : Fin n → ZMod 2) :
    x ∈ W.ambient ↔ x + W.origin ∈ W.dir := by
  classical
  simp [ambient]

/-- Membership characterization for `W.carrier`. -/
@[simp, scoped grind =]
theorem mem_carrier (W : QuadraticVariety n) (x : Fin n → ZMod 2) :
    x ∈ W.carrier ↔ x + W.origin ∈ W.dir ∧ ∀ j, W.quads j x = W.rhs j := by
  classical
  simp [carrier]

/-- Cardinality of the ambient affine subspace is `2 ^ (dim W.dir)`. -/
theorem card_ambient (W : QuadraticVariety n) :
    W.ambient.card = 2 ^ Module.finrank (ZMod 2) W.dir := by
  classical
  have hinv (x : Fin n → ZMod 2) : x + W.origin + W.origin = x :=
    funext fun _ => by simp [add_assoc, CharTwo.add_self_eq_zero]
  rw [← card_submodule_eq_pow_finrank W.dir]
  exact Finset.card_nbij' (· + W.origin) (· + W.origin)
    (fun _ hx => mem_filter.2 ⟨mem_univ _, (mem_ambient W _).1 hx⟩)
    (fun _ hu => (mem_ambient W _).2 (hinv _ ▸ (mem_filter.1 hu).2))
    (fun _ _ => hinv _) (fun _ _ => hinv _)

/-- `W.linCodim + finrank W.dir = n`. -/
theorem linCodim_add_finrank (W : QuadraticVariety n) :
    W.linCodim + Module.finrank (ZMod 2) W.dir = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : Module.finrank (ZMod 2) W.dir ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le W.dir
  unfold linCodim
  omega

/-- A quadratic variety has rank at least `r` (`rk(W) ≥ r`, Definition 3.1 of TR26-360) if every
nonzero `𝔽₂`-linear combination of its defining quadratics has rank at least `r` on `W.dir`. -/
@[expose] def RankAtLeast (W : QuadraticVariety n) (r : ℕ) : Prop :=
  ∀ c : Fin W.quadCount → ZMod 2, c ≠ 0 →
    r ≤ quadRankOn W.dir (fun x => ∑ j, c j * W.quads j x)
      (boolAlgDeg_linComb_le_two W.quads W.quads_deg c)

/-- Monotonicity of `RankAtLeast` in `r`. -/
theorem RankAtLeast.mono {W : QuadraticVariety n} {r₁ r₂ : ℕ}
    (h : W.RankAtLeast r₂) (hle : r₁ ≤ r₂) : W.RankAtLeast r₁ :=
  fun c hc => le_trans hle (h c hc)

/-- A variety with zero quadratic equations has rank at least any `r`. -/
theorem rankAtLeast_of_quadCount_zero {W : QuadraticVariety n} (h0 : W.quadCount = 0) (r : ℕ) :
    W.RankAtLeast r := by
  intro c hc
  exact absurd (funext fun j => Fin.elim0 (h0 ▸ j)) hc

/-- Translating a quadratic variety by `x₀` yields `x₀ + W` (Claim 3.2 of TR26-360). -/
@[expose] def translate (W : QuadraticVariety n) (x₀ : Fin n → ZMod 2) : QuadraticVariety n where
  origin := W.origin + x₀
  dir := W.dir
  quadCount := W.quadCount
  quads j x := W.quads j (x + x₀)
  quads_deg j := (boolAlgDeg_translate_le (W.quads j) x₀).trans (W.quads_deg j)
  rhs := W.rhs

/-- Carrier of `W.translate x₀` is `{x | x + x₀ ∈ W.carrier}`. -/
@[scoped grind =]
theorem mem_carrier_translate (W : QuadraticVariety n) (x₀ x : Fin n → ZMod 2) :
    x ∈ (W.translate x₀).carrier ↔ x + x₀ ∈ W.carrier := by
  simp only [mem_carrier, translate]
  have heq : x + (W.origin + x₀) = x + x₀ + W.origin := by abel
  rw [heq]

/-- Translation preserves `quadCount`. -/
@[simp, scoped grind =]
theorem translate_quadCount (W : QuadraticVariety n) (x₀ : Fin n → ZMod 2) :
    (W.translate x₀).quadCount = W.quadCount := rfl

/-- Translation preserves `RankAtLeast r`. -/
theorem rankAtLeast_translate_iff (W : QuadraticVariety n) (x₀ : Fin n → ZMod 2) (r : ℕ) :
    (W.translate x₀).RankAtLeast r ↔ W.RankAtLeast r := by
  unfold RankAtLeast
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  have htr := quadRankOn_translate W.dir (boolAlgDeg_linComb_le_two W.quads W.quads_deg c) x₀
  exact Iff.of_eq (congrArg (r ≤ ·) htr)

/-- Associated bilinear variety `B(W) = {(x, y) ∈ dir × dir | ∀ j, B_{q_j}(x, y) = 0}`
(Eq. (15) of TR26-360). -/
noncomputable def bilinVariety (W : QuadraticVariety n) :
    Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  open Classical in
  univ.filter fun p => p.fst ∈ W.dir ∧ p.snd ∈ W.dir ∧
    ∀ j, quadPolarForm (W.quads j) p.fst p.snd = 0

/-- Membership characterization for `W.bilinVariety`. -/
@[simp, scoped grind =]
theorem mem_bilinVariety (W : QuadraticVariety n) (x y : Fin n → ZMod 2) :
    (x, y) ∈ W.bilinVariety ↔
      x ∈ W.dir ∧ y ∈ W.dir ∧ ∀ j, quadPolarForm (W.quads j) x y = 0 := by
  classical
  simp [bilinVariety]

/-- **Lemma D.6 (`lem:quadrel`) of TR26-360 — Completion of 3-dimensional Gowers cubes**:
if seven corners of a 3-cube lie in `W`, then so does the eighth corner `u + x₁ + x₂ + x₃`. -/
theorem mem_carrier_eighth_corner (W : QuadraticVariety n) {u x₁ x₂ x₃ : Fin n → ZMod 2}
    (h000 : u ∈ W.carrier) (h100 : u + x₁ ∈ W.carrier) (h010 : u + x₂ ∈ W.carrier)
    (h001 : u + x₃ ∈ W.carrier) (h110 : u + x₁ + x₂ ∈ W.carrier)
    (h101 : u + x₁ + x₃ ∈ W.carrier) (h011 : u + x₂ + x₃ ∈ W.carrier) :
    u + x₁ + x₂ + x₃ ∈ W.carrier := by
  rw [mem_carrier] at *
  refine ⟨?_, fun j => ?_⟩
  · have h1 : x₁ ∈ W.dir := by
      have h := W.dir.add_mem h100.1 h000.1
      rwa [show u + x₁ + W.origin + (u + W.origin) = x₁ from funext fun i => by
        simp only [Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (u i) +
          CharTwo.add_self_eq_zero (W.origin i)] at h
    rw [show u + x₁ + x₂ + x₃ + W.origin = (u + x₂ + x₃ + W.origin) + x₁ by abel]
    exact W.dir.add_mem h011.1 h1
  · have hrec := quad_cube_sum_eq_zero (W.quads_deg j) u x₁ x₂ x₃
    rw [h000.2 j, h100.2 j, h010.2 j, h001.2 j, h110.2 j, h101.2 j, h011.2 j] at hrec
    linear_combination hrec - 4 * CharTwo.add_self_eq_zero (W.rhs j)

/-- **Lemma D.7 (`lem:indprod`, part 1) of TR26-360 — Characterizing rooted Gowers cubes**:
when `0 ∈ W`, `x₁, x₂, x₃, x₁ + x₂, x₁ + x₃, x₂ + x₃ ∈ W` holds iff `x₁, x₂, x₃ ∈ W` and all
pairwise combinations `(x₁, x₂), (x₁, x₃), (x₂, x₃)` lie in `B(W)`. -/
theorem mem_carrier_cube_iff_bilin (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (x₁ x₂ x₃ : Fin n → ZMod 2) :
    (x₁ ∈ W.carrier ∧ x₂ ∈ W.carrier ∧ x₃ ∈ W.carrier ∧
      x₁ + x₂ ∈ W.carrier ∧ x₁ + x₃ ∈ W.carrier ∧ x₂ + x₃ ∈ W.carrier) ↔
    (x₁ ∈ W.carrier ∧ x₂ ∈ W.carrier ∧ x₃ ∈ W.carrier ∧
      (x₁, x₂) ∈ W.bilinVariety ∧ (x₁, x₃) ∈ W.bilinVariety ∧ (x₂, x₃) ∈ W.bilinVariety) := by
  rw [mem_carrier] at h0
  have horig : W.origin ∈ W.dir := by simpa using h0.1
  have hmem_dir (x : Fin n → ZMod 2) (hx : x ∈ W.carrier) : x ∈ W.dir := by
    have h := W.dir.add_mem ((mem_carrier W x).1 hx).1 horig
    rwa [show x + W.origin + W.origin = x from
      funext fun _ => by simp [add_assoc, CharTwo.add_self_eq_zero]] at h
  have hpair (x y : Fin n → ZMod 2) (hx : x ∈ W.carrier) (hy : y ∈ W.carrier) :
      x + y ∈ W.carrier ↔ (x, y) ∈ W.bilinVariety := by
    rw [mem_carrier, mem_bilinVariety]
    refine ⟨fun ⟨_, hqxy⟩ => ⟨hmem_dir x hx, hmem_dir y hy, fun j => ?_⟩,
      fun ⟨hxd, hyd, hB⟩ => ⟨W.dir.add_mem (W.dir.add_mem hxd hyd) horig, fun j => ?_⟩⟩
    · unfold quadPolarForm
      rw [hqxy j, ((mem_carrier W x).1 hx).2 j, ((mem_carrier W y).1 hy).2 j, h0.2 j]
      linear_combination 2 * CharTwo.add_self_eq_zero (W.rhs j)
    · rw [quad_add_eq (W.quads j) x y, ((mem_carrier W x).1 hx).2 j, ((mem_carrier W y).1 hy).2 j,
        h0.2 j, hB j, add_zero]
      linear_combination CharTwo.add_self_eq_zero (W.rhs j)
  exact ⟨fun ⟨h1, h2, h3, h12, h13, h23⟩ =>
      ⟨h1, h2, h3, (hpair x₁ x₂ h1 h2).1 h12, (hpair x₁ x₃ h1 h3).1 h13, (hpair x₂ x₃ h2 h3).1 h23⟩,
    fun ⟨h1, h2, h3, b12, b13, b23⟩ =>
      ⟨h1, h2, h3, (hpair x₁ x₂ h1 h2).2 b12, (hpair x₁ x₃ h1 h3).2 b13, (hpair x₂ x₃ h2 h3).2 b23⟩⟩

/-- **Lemma D.7 (`lem:indprod`, part 2) of TR26-360**: if `0 ∈ W`, `x, y, z ∈ W`, and
`(x, y), (x, z), (y, z) ∈ B(W)`, then `x + y + z ∈ W`. -/
theorem mem_carrier_sum_three_of_bilin (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {x y z : Fin n → ZMod 2} (hx : x ∈ W.carrier) (hy : y ∈ W.carrier) (hz : z ∈ W.carrier)
    (hxy : (x, y) ∈ W.bilinVariety) (hxz : (x, z) ∈ W.bilinVariety)
    (hyz : (y, z) ∈ W.bilinVariety) :
    x + y + z ∈ W.carrier := by
  rcases (mem_carrier_cube_iff_bilin W h0 x y z).mpr ⟨hx, hy, hz, hxy, hxz, hyz⟩ with
    ⟨_, _, _, hxy', hxz', hyz'⟩
  have h8 := mem_carrier_eighth_corner W h0 (by simpa using hx) (by simpa using hy)
    (by simpa using hz) (by simpa using hxy') (by simpa using hxz') (by simpa using hyz')
  simpa using h8

/-- A Gowers 3-cube `(u, h₁, h₂, h₃)` in `𝔽₂ⁿ`. -/
structure GowersCube3 (n : ℕ) where
  /-- Root vertex `u`. -/
  root : Fin n → ZMod 2
  /-- First step vector `h₁`. -/
  step1 : Fin n → ZMod 2
  /-- Second step vector `h₂`. -/
  step2 : Fin n → ZMod 2
  /-- Third step vector `h₃`. -/
  step3 : Fin n → ZMod 2
deriving DecidableEq

/-- `Fintype` instance on `GowersCube3 n` via equivalence with `Fin 4 → (Fin n → ZMod 2)`. -/
noncomputable instance instFintypeGowersCube3 (n : ℕ) : Fintype (GowersCube3 n) :=
  Fintype.ofEquiv (Fin 4 → (Fin n → ZMod 2))
    { toFun := fun t => ⟨t 0, t 1, t 2, t 3⟩
      invFun := fun c => ![c.root, c.step1, c.step2, c.step3]
      left_inv := fun t => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }

/-- Set `Ω(W)` of all Gowers 3-cubes whose eight corners lie in `W` (Appendix D.1 of TR26-360). -/
noncomputable def cubes (W : QuadraticVariety n) : Finset (GowersCube3 n) :=
  open Classical in
  univ.filter fun c =>
    c.root ∈ W.carrier ∧
    c.root + c.step1 ∈ W.carrier ∧
    c.root + c.step2 ∈ W.carrier ∧
    c.root + c.step3 ∈ W.carrier ∧
    c.root + c.step1 + c.step2 ∈ W.carrier ∧
    c.root + c.step1 + c.step3 ∈ W.carrier ∧
    c.root + c.step2 + c.step3 ∈ W.carrier ∧
    c.root + c.step1 + c.step2 + c.step3 ∈ W.carrier

/-- Membership characterization for `W.cubes`. -/
@[simp, scoped grind =]
theorem mem_cubes (W : QuadraticVariety n) (c : GowersCube3 n) :
    c ∈ W.cubes ↔
      c.root ∈ W.carrier ∧
      c.root + c.step1 ∈ W.carrier ∧
      c.root + c.step2 ∈ W.carrier ∧
      c.root + c.step3 ∈ W.carrier ∧
      c.root + c.step1 + c.step2 ∈ W.carrier ∧
      c.root + c.step1 + c.step3 ∈ W.carrier ∧
      c.root + c.step2 + c.step3 ∈ W.carrier ∧
      c.root + c.step1 + c.step2 + c.step3 ∈ W.carrier := by
  classical
  simp [cubes]


end QuadraticVariety

/-! ### Indicator, local Gowers `U³` norm, and punctured-cube operator `Λ` -/

/-- Indicator function `1_S : 𝔽₂ⁿ → ℂ` of a finite subset `S`. -/
@[expose] def indicatorC {n : ℕ} (S : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : ℂ :=
  if x ∈ S then 1 else 0

/-- Relative / local Gowers `U³` norm `‖f‖_{U³(W)} = ‖f · 1_W‖_{U³} / ‖1_W‖_{U³}`
(Definition 3.4 of TR26-360). -/
@[expose] noncomputable def localGowersU3 {n : ℕ} (W : QuadraticVariety n)
    (f : (Fin n → ZMod 2) → ℂ) : ℝ :=
  gowersNorm 3 (fun x => f x * indicatorC W.carrier x) /
    gowersNorm 3 (indicatorC W.carrier)

/-- Nonnegativity of `localGowersU3`. -/
theorem localGowersU3_nonneg {n : ℕ} (W : QuadraticVariety n) (f : (Fin n → ZMod 2) → ℂ) :
    0 ≤ localGowersU3 W f :=
  div_nonneg (gowersNorm_nonneg 3 _) (gowersNorm_nonneg 3 _)

scoped grind_pattern localGowersU3_nonneg => localGowersU3 W f

/-- The 7-point multilinear punctured-cube operator `Λ(f₁, …, f₇)` over `𝔽₂ⁿ` (§4 of TR26-360):
`𝔼_{x₁, x₂, x₃ ∈ 𝔽₂ⁿ} f₁(x₁) f₂(x₂) f₃(x₃) f₄(x₁+x₂) f₅(x₁+x₃) f₆(x₂+x₃) f₇(x₁+x₂+x₃)`. -/
@[expose] noncomputable def puncturedCubeExpect {n : ℕ}
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → ZMod 2) → ℂ) : ℂ :=
  𝔼 x : Fin 3 → (Fin n → ZMod 2),
    f₁ (x 0) * f₂ (x 1) * f₃ (x 2) *
      f₄ (x 0 + x 1) * f₅ (x 0 + x 2) * f₆ (x 1 + x 2) * f₇ (x 0 + x 1 + x 2)

/-- Diagonal 7-point operator `Λ(f) := Λ(f, f, f, f, f, f, f)`. -/
@[expose] noncomputable def puncturedCubeExpectDiag {n : ℕ} (f : (Fin n → ZMod 2) → ℂ) : ℂ :=
  puncturedCubeExpect f f f f f f f

end Cslib.BooleanAnalysis.QuadraticBogolyubov
