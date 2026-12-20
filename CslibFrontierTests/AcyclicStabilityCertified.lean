/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of explicit decay bounds for cascades of certified stages)

import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
import CslibFrontier.Algorithms.LinearAlgebra.RatLTIInterconnection
import CslibFrontier.Foundations.Analysis.ODE.AcyclicStabilityStages
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit decay bounds for cascades of certified stages

Each stage gets its own decay certificate (`DecayCert`, by `decide +kernel`); the composite gets
none. `DecayInequalities.norm_le_of_le_sq` turns each certificate into the stage hypothesis
`‖x t‖ ≤ m exp (-α t) ‖x 0‖` with rational `m` and `α`, and the cascade theorems give an explicit
numeric bound for the composite.

* **Two stages.** The RC section `ẋ = -1000 x + 1000 u` (`P = 1`, `α = 1000`, so `m = 1`) drives
  the unity-gain Sallen–Key low-pass with poles `-5000 ± 5000 i`. Its certificate has
  `P = !![1, 1/2; 1/2, 1/2]` with `Aᵀ P + P A = -10000 P` exactly (the rate `5000` is attained),
  `3/16 ≤ P ≤ 4/3`, so `m = √(64/9) = 8/3`. The coupling `B₂ C₁ = (5000, 0)ᵀ` has Frobenius norm
  `5000`. The cascade `rc.series sk` on `Fin 3` satisfies
  `‖x t‖ ≤ (11/3 + 40000/3 t) exp (-1000 t) ‖x 0‖` and `‖x t‖ ≤ 14 exp (-500 t) ‖x 0‖`.
* **Three stages.** A second RC section (`τ = 1/2000 s`) is driven by the Sallen–Key output, with
  coupling `(0, 2000)`. With `γ = 1000`, `δ = 250` and `c = 1/675 ≥ 1/(250 e)`, the cascade
  `(rc.series sk).series rc2` on `Fin 4` satisfies `‖x t‖ ≤ 94 exp (-500 t) ‖x 0‖`
  (`Cslib.ForMathlib.Matrix.norm_le_of_sigma_stages`; the constant
  `Cslib.ForMathlib.Matrix.cascadeConst` is `205166/2187 ≈ 93.8`, computed in `ℚ`).

Each `decide +kernel` check below takes at most about 40 ms (single-threaded profile: the
Sallen–Key certificate 38 ms, the coupling check of the chain 41 ms, the others 5–24 ms).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AcyclicStabilityCertified

open Set Matrix Cslib.LinearAlgebra Mathlib.Tactic.Matrix
open Cslib.ForMathlib.Matrix (cascadeConst cascadeConst_map norm_le_of_sigma_stages
  norm_le_of_submatrix_equiv)

/-- The `1 × 1` witness of the zero matrix. -/
def zero₁ : LDLCert := ⟨[[1]], [0]⟩

/-- The `2 × 2` witness of the zero matrix. -/
def zero₂ : LDLCert := ⟨[[1], [0, 1]], [0, 0]⟩

/-! ### The stages and their certificates -/

/-- The RC section, `τ = 1/1000 s`: `ẋ = -1000 x + 1000 u`, `y = x`. -/
def rc : RatLTI 1 1 1 := ⟨[[-1000]], [[1000]], [[1]], [[0]]⟩

/-- `P = 1`, `α = 1000`, `lo = hi = 1`, `γ = 1`, `β = 10⁶`: every residual is `0`. -/
def rcDecay : DecayCert := ⟨⟨1000, 1, 1, 1, 1000000⟩, [[1]], zero₁, zero₁, zero₁, zero₁, zero₁⟩

theorem rcDecay_ok : rcDecay.check rc = true := by decide +kernel

/-- The Sallen–Key low-pass with `R₁ = R₂ = 10 kΩ`, `C₁ = 20 nF`, `C₂ = 10 nF`; states `v_C1`,
`v_C2`, output `v_C2`. -/
def sk : RatLTI 2 1 1 := ⟨[[-10000, -5000], [10000, 0]], [[5000], [0]], [[0, 1]], [[0]]⟩

/-- `P = T⁻ᵀ T⁻¹` for the real Jordan basis `T = !![-1, 1; 2, 0]`, so that
`Aᵀ P + P A + 2 · 5000 P = 0`; `3/16 ≤ P ≤ 4/3`, `Cᵀ C ≤ 4 P`, `Bᵀ P B = 25 · 10⁶`. -/
def skDecay : DecayCert :=
  ⟨⟨5000, 3/16, 4/3, 4, 25000000⟩, [[1, 1/2], [1/2, 1/2]], zero₂,
    ⟨[[1], [8/13, 1]], [13/16, 1/208]⟩, ⟨[[1], [-3/2, 1]], [1/3, 1/12]⟩,
    ⟨[[1], [1/2, 1]], [4, 0]⟩, zero₁⟩

theorem skDecay_ok : skDecay.check sk = true := by decide +kernel

/-- The second RC section, `τ = 1/2000 s`. -/
def rc2 : RatLTI 1 1 1 := ⟨[[-2000]], [[2000]], [[1]], [[0]]⟩

/-- `P = 1`, `α = 2000`, `lo = hi = 1`, `γ = 1`, `β = 4 · 10⁶`. -/
def rc2Decay : DecayCert :=
  ⟨⟨2000, 1, 1, 1, 4000000⟩, [[1]], zero₁, zero₁, zero₁, zero₁, zero₁⟩

theorem rc2Decay_ok : rc2Decay.check rc2 = true := by decide +kernel

/-! ### The stage hypotheses, from the certificates -/

theorem rc_bound (x : ℝ → EuclideanSpace ℝ (Fin 1))
    (hx : (toEuclideanCLM (𝕜 := ℝ) rc.toSystem.A).IsTrajectoryOn x (Ici 0)) (t : ℝ)
    (ht : t ≥ 0) : ‖x t‖ ≤ 1 * Real.exp (-(1000 * t)) * ‖x 0‖ := by
  have h := DecayCert.decayInequalities rcDecay_ok
  rw [show rcDecay.toDecayConstants = ⟨1000, 1, 1, 1, 1000000⟩ from rfl] at h
  have := h.norm_le_of_le_sq (M := 1) zero_le_one (by norm_num) x hx t ht
  norm_num at this ⊢
  exact this

theorem sk_bound (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (hx : (toEuclideanCLM (𝕜 := ℝ) sk.toSystem.A).IsTrajectoryOn x (Ici 0)) (t : ℝ)
    (ht : t ≥ 0) : ‖x t‖ ≤ 8 / 3 * Real.exp (-(5000 * t)) * ‖x 0‖ := by
  have h := DecayCert.decayInequalities skDecay_ok
  rw [show skDecay.toDecayConstants = ⟨5000, 3/16, 4/3, 4, 25000000⟩ from rfl] at h
  -- `hi / lo = 64/9 = (8/3) ^ 2`.
  have := h.norm_le_of_le_sq (M := 8 / 3) (by norm_num) (by norm_num) x hx t ht
  norm_num at this ⊢
  exact this

theorem rc2_bound (x : ℝ → EuclideanSpace ℝ (Fin 1))
    (hx : (toEuclideanCLM (𝕜 := ℝ) rc2.toSystem.A).IsTrajectoryOn x (Ici 0)) (t : ℝ)
    (ht : t ≥ 0) : ‖x t‖ ≤ 1 * Real.exp (-(2000 * t)) * ‖x 0‖ := by
  have h := DecayCert.decayInequalities rc2Decay_ok
  rw [show rc2Decay.toDecayConstants = ⟨2000, 1, 1, 1, 4000000⟩ from rfl] at h
  have := h.norm_le_of_le_sq (M := 1) zero_le_one (by norm_num) x hx t ht
  norm_num at this ⊢
  exact this

/-! ### Two stages: the RC section driving the Sallen–Key stage -/

/-- The cascade, computed on rows. -/
def filter : RatLTI 3 1 1 := rc.series sk

/-- The coupling `B₂ C₁ = (5000, 0)ᵀ` has Frobenius norm `5000`. -/
theorem filter_coupling :
    ∑ i, ∑ j, (sk.toSystem.B * rc.toSystem.C) i j ^ 2 ≤ (5000 : ℝ) ^ 2 := by
  simp [RatLTI.toSystem, sk, rc, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **The cascade at the rate of the slower stage**, with the factor `t`:
`‖x t‖ ≤ (11/3 + 40000/3 t) exp (-1000 t) ‖x 0‖`. -/
theorem filter_norm_le_mul (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (hx : (toEuclideanCLM (𝕜 := ℝ) filter.toSystem.A).IsTrajectoryOn x (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : ‖x t‖ ≤ (11 / 3 + 40000 / 3 * t) * Real.exp (-(1000 * t)) * ‖x 0‖ := by
  rw [filter, RatLTI.toSystem_series, Cslib.ForMathlib.LTISystem.reindexState_A] at hx
  have h := norm_le_of_submatrix_equiv finSumFinEquiv.symm
    (Cslib.ForMathlib.LTISystem.norm_le_series zero_le_one (by norm_num) (by norm_num)
      filter_coupling rc_bound sk_bound) x hx t ht
  rw [show min (1000 : ℝ) 5000 = 1000 by norm_num] at h
  convert h using 3
  ring

/-- **The cascade at the rate `500`**: `‖x t‖ ≤ 14 exp (-500 t) ‖x 0‖`, from the constant
`11/3 + 80/(3 e) ≈ 13.48`. -/
theorem filter_norm_le (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (hx : (toEuclideanCLM (𝕜 := ℝ) filter.toSystem.A).IsTrajectoryOn x (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : ‖x t‖ ≤ 14 * Real.exp (-(500 * t)) * ‖x 0‖ := by
  rw [filter, RatLTI.toSystem_series, Cslib.ForMathlib.LTISystem.reindexState_A] at hx
  have h := norm_le_of_submatrix_equiv finSumFinEquiv.symm
    (Cslib.ForMathlib.LTISystem.norm_le_series_of_lt (α := 500) zero_le_one (by norm_num)
      (by norm_num) filter_coupling rc_bound sk_bound (by norm_num)) x hx t ht
  rw [show min (1000 : ℝ) 5000 = 1000 by norm_num] at h
  refine h.trans ?_
  have he := Real.exp_one_gt_d9
  have hc : 1 + 8 / 3 + 1 * (8 / 3) * 5000 / (Real.exp 1 * (1000 - 500)) ≤ (14 : ℝ) := by
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have h80 : 80 / (3 * Real.exp 1) ≤ 31 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have : 1 + 8 / 3 + 1 * (8 / 3) * 5000 / (Real.exp 1 * (1000 - 500)) =
        11 / 3 + 80 / (3 * Real.exp 1) := by
      field_simp
      ring
    linarith
  gcongr

/-! ### Three stages -/

/-- The three-stage cascade `rc → sk → rc2`, computed on rows. -/
def chain : RatLTI (1 + 2 + 1) 1 1 := (rc.series sk).series rc2

/-- The stage sizes. -/
def d : Fin 3 → ℕ := ![1, 2, 1]

/-- The states of the stages, listed in order. -/
def e : (Σ a : Fin 3, Fin (d a)) ≃ Fin (1 + 2 + 1) := finSigmaFinEquiv.trans (finCongr rfl)

/-- The state matrix of the chain on the stages' own states. -/
noncomputable def chainA : Matrix (Σ a : Fin 3, Fin (d a)) (Σ a : Fin 3, Fin (d a)) ℝ :=
  chain.toSystem.A.submatrix e e

/-- Later stages do not act on earlier ones. -/
theorem chain_lower : ∀ i j : Σ a : Fin 3, Fin (d a), i.1 < j.1 →
    ofLists (1 + 2 + 1) (1 + 2 + 1) chain.A (e i) (e j) = 0 := by
  decide +kernel

/-- The diagonal blocks are the stages. (The checks are stated with `List.all`: the
`Decidable` instance for `∀ i : Fin 1` is not found through the sizes `Fin (d 0)`.) -/
theorem chain_block₀ : (List.finRange 1).all (fun i => (List.finRange 1).all fun j =>
    ofLists (1 + 2 + 1) (1 + 2 + 1) chain.A (e ⟨0, i⟩) (e ⟨0, j⟩) == ofLists 1 1 rc.A i j) =
      true := by
  decide +kernel

theorem chain_block₁ : (List.finRange 2).all (fun i => (List.finRange 2).all fun j =>
    ofLists (1 + 2 + 1) (1 + 2 + 1) chain.A (e ⟨1, i⟩) (e ⟨1, j⟩) == ofLists 2 2 sk.A i j) =
      true := by
  decide +kernel

theorem chain_block₂ : (List.finRange 1).all (fun i => (List.finRange 1).all fun j =>
    ofLists (1 + 2 + 1) (1 + 2 + 1) chain.A (e ⟨2, i⟩) (e ⟨2, j⟩) == ofLists 1 1 rc2.A i j) =
      true := by
  decide +kernel

/-- The decay constants of the stages. -/
def Mq (a : ℕ) : ℚ := [1, 8 / 3, 1].getD a 0

/-- The Frobenius bounds of the couplings into the stages. -/
def kq (a : ℕ) : ℚ := [0, 5000, 2000].getD a 0

/-- The couplings into each stage, with rational entries. -/
theorem chain_coupling : ∀ a : Fin 3, ∑ i : Fin (d a), ∑ j : {j : Σ a, Fin (d a) // j.1 < a},
    ofLists (1 + 2 + 1) (1 + 2 + 1) chain.A (e ⟨a, i⟩) (e j.val) ^ 2 ≤ kq a ^ 2 := by
  decide +kernel

/-- The constant `cascadeConst Mq kq (1/675) 2 = 205166/2187 ≈ 93.8`. -/
theorem chain_const : cascadeConst Mq kq (1 / 675) 2 ≤ 94 := by decide +kernel

/-- A stage bound transported to a matrix with the same entries, as read from a block check. -/
private theorem bound_congr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {f g : Fin n → Fin n → ℚ}
    (hA : ∀ i j, A i j = (f i j : ℝ)) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, B i j = (g i j : ℝ))
    (hfg : (List.finRange n).all (fun i => (List.finRange n).all fun j => f i j == g i j) = true)
    {M α : ℝ}
    (h : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), (toEuclideanCLM (𝕜 := ℝ) B).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ (Fin n), (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖ := by
  simp only [List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq] at hfg
  have hAB : A = B := by ext i j; rw [hA, hB, hfg]
  exact hAB ▸ h

/-- **The three-stage cascade decays at the rate `500`**: `‖x t‖ ≤ 94 exp (-500 t) ‖x 0‖`,
from the three stage certificates and the coupling bounds only. -/
theorem chain_norm_le (x : ℝ → EuclideanSpace ℝ (Fin (1 + 2 + 1)))
    (hx : (toEuclideanCLM (𝕜 := ℝ) chain.toSystem.A).IsTrajectoryOn x (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : ‖x t‖ ≤ 94 * Real.exp (-(500 * t)) * ‖x 0‖ := by
  have hS : ∀ a : Fin 3, ∀ x : ℝ → EuclideanSpace ℝ (Fin (d a)),
      (toEuclideanCLM (𝕜 := ℝ) (chainA.submatrix (Sigma.mk (β := fun a => Fin (d a)) a)
        (Sigma.mk (β := fun a => Fin (d a)) a))).IsTrajectoryOn x
        (Ici 0) → ∀ t ≥ 0, ‖x t‖ ≤ (Mq a : ℝ) *
          Real.exp (-(([1000, 5000, 2000].getD a 0 : ℝ) * t)) * ‖x 0‖ := by
    intro a
    match a with
    | ⟨0, _⟩ =>
      refine bound_congr (B := rc.toSystem.A) ?_ ?_ chain_block₀
        (by simpa [Mq] using rc_bound) <;> intros <;> rfl
    | ⟨1, _⟩ =>
      refine bound_congr (B := sk.toSystem.A) ?_ ?_ chain_block₁
        (by simpa [Mq] using sk_bound) <;> intros <;> rfl
    | ⟨2, _⟩ =>
      refine bound_congr (B := rc2.toSystem.A) ?_ ?_ chain_block₂
        (by simpa [Mq] using rc2_bound) <;> intros <;> rfl
  have hK : ∀ a : Fin 3, ∑ i : Fin (d a), ∑ j : {j : Σ a, Fin (d a) // j.1 < a},
      chainA ⟨a, i⟩ j ^ 2 ≤ (kq a : ℝ) ^ 2 := fun a => by
    have := chain_coupling a
    simp only [chainA, RatLTI.toSystem, submatrix_apply, map_apply]
    exact_mod_cast this
  have hA : ∀ i j : Σ a : Fin 3, Fin (d a), i.1 < j.1 → chainA i j = 0 := fun i j h => by
    simp [chainA, RatLTI.toSystem, chain_lower i j h]
  have hc : 1 ≤ Real.exp 1 * 250 * ((1 / 675 : ℚ) : ℝ) := by
    have := Real.exp_one_gt_d9
    push_cast
    nlinarith
  have h := norm_le_of_sigma_stages (N := 2) hA (M := fun a => (Mq a : ℝ))
    (α := fun a => ([1000, 5000, 2000].getD a 0 : ℝ))
    (k := fun a => (kq a : ℝ)) (γ := 1000) (δ := 250)
    (fun a => by fin_cases a <;> norm_num [Mq])
    (fun a => by fin_cases a <;> norm_num [kq]) ?_ (by norm_num) hc
    hK hS
  · have hx' : (toEuclideanCLM (𝕜 := ℝ) (chainA.submatrix e.symm e.symm)).IsTrajectoryOn x
        (Ici 0) := by
      convert hx using 3
      ext i j
      simp [chainA]
    refine (norm_le_of_submatrix_equiv e.symm h x hx' t ht).trans ?_
    have hC : cascadeConst (fun a => (Mq a : ℝ)) (fun a => (kq a : ℝ)) ((1 / 675 : ℚ) : ℝ) 2 ≤
        94 := by
      have := cascadeConst_map (Rat.castHom ℝ) Mq kq (1 / 675) 2
      simp only [Rat.coe_castHom] at this
      rw [← this]
      exact_mod_cast chain_const
    have hr : (1000 : ℝ) - ((2 : ℕ) : ℝ) * 250 = 500 := by norm_num
    rw [hr]
    gcongr
  · intro a
    fin_cases a <;> norm_num

end CslibFrontierTests.AcyclicStabilityCertified
