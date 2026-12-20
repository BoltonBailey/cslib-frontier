/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of stability of acyclic interconnections)

import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
import CslibFrontier.Algorithms.LinearAlgebra.RatLTIInterconnection
import CslibFrontier.Foundations.Analysis.ODE.AcyclicStability
import CslibFrontier.Foundations.Analysis.ODE.LinearLyapunov
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Tests for stability of acyclic interconnections

* **An RC low-pass driving a Sallen–Key stage.** The RC section `ẋ = -1000 x + 1000 u` and the
  unity-gain Sallen–Key low-pass `H = 5 · 10⁷ / (s² + 10⁴ s + 5 · 10⁷)` of the frequency-certificate
  tests, buffered so that the second does not load the first. Each stage gets its own Lyapunov
  certificate (`LyapunovCert`, by `decide +kernel`); the cascade, computed on rows by
  `RatLTI.series`, is internally stable (hence exponentially stable) with no certificate of its
  own, through `RatLTI.toSystem_series` and `Cslib.ForMathlib.LTISystem.isHurwitz_series_A_iff`.
* **Its decay rate.** Shifted certificates put the spectrum of the RC stage in `re μ < -999` and
  that of the Sallen–Key stage in `re μ < -4999` (the eigenvalues are `-1000` and
  `-5000 ± 5000 i`), so the cascade decays at the rate `999`: `‖x t‖ ≤ M exp (-999 t) ‖x 0‖`.
  The RC certificate is rejected at the shift `-1000`, where `A + 1000` is `0`.
* **The rate of the slower stage is not attained in general.** Two copies of the lag
  `ẋ = -x + u`, `y = x` each decay at the rate `1` with constant `1`, but their cascade has the
  trajectory `(exp (-t), t exp (-t))`, so no bound `M exp (-t)` holds for it. This is why
  `Cslib.ForMathlib.LTISystem.exists_norm_le_series` asks for a rate strictly below the slower one.
* **A network that is not a cascade.** Three one-state stages with the edges `0 → 1`, `1 → 2`
  and `0 → 2`: the state matrix is block triangular for `toDual ∘ stage` (and not for `stage`),
  so it is Hurwitz and decays at the rate `9/10` from its diagonal entries `-1`, `-2`, `-3`
  (`Cslib.ForMathlib.Matrix.BlockTriangular.isHurwitz_iff`,
  `Cslib.ForMathlib.Matrix.BlockTriangular.exists_norm_le`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LTIAcyclicStability

open Set Matrix Cslib.LinearAlgebra Mathlib.Tactic.Matrix
open Cslib.ForMathlib.Matrix (IsHurwitz spectrum_submatrix_equiv)
open Cslib.ForMathlib.LTISystem (series)

/-! ### RC low-pass driving a Sallen–Key stage -/

/-- The RC section, `τ = 1/1000 s`: `ẋ = -1000 x + 1000 u`, `y = x`. -/
def rc : RatLTI 1 1 1 := ⟨[[-1000]], [[1000]], [[1]], [[0]]⟩

/-- The Sallen–Key low-pass with `R₁ = R₂ = 10 kΩ`, `C₁ = 20 nF`, `C₂ = 10 nF`; states `v_C1`,
`v_C2`, output `v_C2`. -/
def sk : RatLTI 2 1 1 := ⟨[[-10000, -5000], [10000, 0]], [[5000], [0]], [[0, 1]], [[0]]⟩

/-- The RC section driving the Sallen–Key stage. -/
def filter : RatLTI 3 1 1 := rc.series sk

/-- The coupling `B₂ C₁ = (5000, 0)` enters below the diagonal blocks. -/
example : filter.A = [[-1000, 0, 0], [5000, -10000, -5000], [0, 10000, 0]] := by decide +kernel

/-- The RC stage: `P = 1`, `-(Aᵀ P + P A) = 2000`. -/
theorem rcCert_ok : (⟨⟨[[1]], [1]⟩, ⟨[[1]], [2000]⟩⟩ : LyapunovCert).check 1 rc.A [[1]] = true := by
  decide +kernel

/-- The Sallen–Key stage: `P` solves `Aᵀ P + P A = -1`. -/
theorem skCert_ok : (⟨⟨[[1], [2/3, 1]], [3/20000, 13/120000]⟩, ⟨[[1], [0, 1]], [1, 1]⟩⟩ :
    LyapunovCert).check 2 sk.A [[3/20000, 1/10000], [1/10000, 7/40000]] = true := by
  decide +kernel

theorem isHurwitz_rc : IsHurwitz rc.toSystem.A :=
  isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check rcCert_ok)

theorem isHurwitz_sk : IsHurwitz sk.toSystem.A :=
  isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check skCert_ok)

/-- **The cascade is internally stable**, from the two stage certificates only. -/
theorem isHurwitz_filter : IsHurwitz filter.toSystem.A := by
  rw [filter, RatLTI.toSystem_series, Cslib.ForMathlib.LTISystem.isHurwitz_reindexState_A_iff,
    Cslib.ForMathlib.LTISystem.isHurwitz_series_A_iff]
  exact ⟨isHurwitz_rc, isHurwitz_sk⟩

/-! ### The decay rate of the cascade -/

/-- The RC stage shifted by `999`: `A + 999 = -1`. -/
theorem rcShift_ok : (⟨⟨[[1]], [1]⟩, ⟨[[1]], [2]⟩⟩ : LyapunovCert).check 1
    (shiftRows 1 (-999) rc.A) [[1]] = true := by
  decide +kernel

/-- No certificate with `P = 1` at the shift `1000`, where `A + 1000 = 0`. -/
example : (⟨⟨[[1]], [1]⟩, ⟨[[1]], [2]⟩⟩ : LyapunovCert).check 1
    (shiftRows 1 (-1000) rc.A) [[1]] = false := by
  decide +kernel

/-- The Sallen–Key stage shifted by `4999`: `P` solves `(A + 4999)ᵀ P + P (A + 4999) = -1`. -/
theorem skShift_ok : (⟨⟨[[1], [37502500/74995001, 1]], [74995001/50000002, 56250001/149990002]⟩,
    ⟨[[1], [0, 1]], [1, 1]⟩⟩ : LyapunovCert).check 2 (shiftRows 2 (-4999) sk.A)
    [[74995001/50000002, 18751250/25000001], [18751250/25000001, 37505001/50000002]] = true := by
  decide +kernel

/-- **The cascade decays at the rate `999`**, from the two shifted stage certificates. -/
theorem filter_decay : ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ (Fin 3),
    (toEuclideanCLM (𝕜 := ℝ) filter.toSystem.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(999 * t)) * ‖x 0‖ := by
  refine exists_norm_le_of_forall_re_lt fun μ hμ => ?_
  rw [filter, RatLTI.toSystem_series, Cslib.ForMathlib.LTISystem.reindexState_A, ← submatrix_map,
    spectrum_submatrix_equiv, Cslib.ForMathlib.LTISystem.mem_spectrum_series_A_iff] at hμ
  rcases hμ with hμ | hμ
  · have := LyapunovCert.re_lt_of_check_shiftRows rcShift_ok μ hμ
    push_cast at this
    exact this
  · have := LyapunovCert.re_lt_of_check_shiftRows skShift_ok μ hμ
    push_cast at this
    linarith

/-! ### Equal rates: the sharpness example -/

/-- The lag `ẋ = -x + u`, `y = x`. -/
noncomputable def lag : LTISystem (Fin 1) (Fin 1) (Fin 1) := ⟨-1, 1, 1, 0⟩

/-- **The lag decays at the rate `1`**, with constant `1`. -/
theorem lag_decay (x : ℝ → EuclideanSpace ℝ (Fin 1))
    (hx : (toEuclideanCLM (𝕜 := ℝ) lag.A).IsTrajectoryOn x (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ 1 * Real.exp (-(1 * t)) * ‖x 0‖ := by
  have hA : toEuclideanCLM (𝕜 := ℝ) lag.A = -1 := by simp [lag]
  rw [hA] at hx
  let E := EuclideanSpace ℝ (Fin 1)
  have hL : ContinuousLinearMap.adjoint (-1 : E →L[ℝ] E) * 1 + 1 * (-1 : E →L[ℝ] E) =
      (-2 : ℝ) • (1 : E →L[ℝ] E) := by
    rw [map_neg, ContinuousLinearMap.adjoint_one, mul_one, one_mul]
    module
  have hK : ∀ y : E, inner ℝ y ((ContinuousLinearMap.adjoint (-1 : E →L[ℝ] E) * 1 +
      1 * (-1 : E →L[ℝ] E)) y) ≤ -2 * inner ℝ y ((1 : E →L[ℝ] E) y) := fun y => by
    rw [hL]
    simp [inner_smul_right]
  have h := hx.inner_apply_le_exp_mul hK ht
  simp only [one_apply_eq_self, real_inner_self_eq_norm_sq] at h
  have h' : ‖x t‖ ^ 2 ≤ (Real.exp (-t) * ‖x 0‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    convert h using 3
    push_cast
    ring
  simpa using (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h'

/-- **The cascade of two lags does not decay at the rate `1`.** -/
theorem not_lag_series_decay : ¬ ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
    (toEuclideanCLM (𝕜 := ℝ) (series lag lag).A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(1 * t)) * ‖x 0‖ := by
  rintro ⟨M, hM⟩
  let y : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t =>
    Sum.elim (fun _ => Real.exp (-t)) (fun _ => t * Real.exp (-t))
  have hy : (toEuclideanCLM (𝕜 := ℝ) (series lag lag).A).IsTrajectoryOn
      (fun t => WithLp.toLp 2 (y t)) (Ici 0) := by
    refine isTrajectoryOn_toEuclideanCLM_iff.2 fun t _ => ?_
    have h₁ : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h₂ : HasDerivAt (fun t => t * Real.exp (-t)) (Real.exp (-t) + -(t * Real.exp (-t))) t := by
      convert (hasDerivAt_id' t).mul h₁ using 1
      ring
    refine (hasDerivAt_pi.2 fun i => ?_).hasDerivWithinAt
    rcases i with i | i <;> fin_cases i
    · simpa [y, lag, series, mulVec, dotProduct] using h₁
    · simpa [y, lag, series, mulVec, dotProduct, add_comm] using h₂
  set t := |M| + 1
  have h := hM _ hy t (by positivity)
  have h0 : ‖WithLp.toLp 2 (y 0)‖ = 1 := by
    simp [y, EuclideanSpace.norm_eq]
  have hc : t * Real.exp (-t) ≤ ‖WithLp.toLp 2 (y t)‖ := by
    have := PiLp.norm_apply_le (WithLp.toLp 2 (y t)) (Sum.inr 0)
    simpa [y, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t)] using this
  rw [h0, mul_one, one_mul] at h
  have := hc.trans h
  have hpos := Real.exp_pos (-t)
  have : t ≤ M := le_of_mul_le_mul_right this hpos
  linarith [le_abs_self M]

/-! ### Explicit constants -/

/-- The coupling `B₂ C₁ = 1` of the cascade of two lags has Frobenius norm `1`. -/
theorem lag_coupling : ∑ i, ∑ j, (lag.B * lag.C) i j ^ 2 ≤ (1 : ℝ) ^ 2 := by
  simp [lag]

/-- **The explicit bound at the equal rate**: `‖x t‖ ≤ (2 + t) exp (-t) ‖x 0‖` for the cascade
of two lags, with `M₁ = M₂ = k = 1`. -/
theorem lag_series_norm_le (x : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (hx : (toEuclideanCLM (𝕜 := ℝ) (series lag lag).A).IsTrajectoryOn x (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : ‖x t‖ ≤ (2 + t) * Real.exp (-t) * ‖x 0‖ := by
  have h := Cslib.ForMathlib.LTISystem.norm_le_series zero_le_one zero_le_one zero_le_one
    lag_coupling (fun x hx _ ht => lag_decay x hx ht) (fun x hx _ ht => lag_decay x hx ht) x hx t ht
  convert h using 3 <;> norm_num

/-- **The explicit bound at the rate `1 / 2`**: `‖x t‖ ≤ (2 + 2 / e) exp (-t / 2) ‖x 0‖`. -/
theorem lag_series_norm_le_half (x : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (hx : (toEuclideanCLM (𝕜 := ℝ) (series lag lag).A).IsTrajectoryOn x (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : ‖x t‖ ≤ (2 + 2 / Real.exp 1) * Real.exp (-(t / 2)) * ‖x 0‖ := by
  have h := Cslib.ForMathlib.LTISystem.norm_le_series_of_lt (α := 1 / 2) zero_le_one zero_le_one
    zero_le_one lag_coupling (fun x hx _ ht => lag_decay x hx ht)
    (fun x hx _ ht => lag_decay x hx ht) (by norm_num) x hx t ht
  rw [min_self] at h
  convert h using 3
  · field_simp
    ring
  · ring_nf

/-! ### A network that is not a cascade -/

/-- Three one-state stages: stage `0` drives stages `1` and `2`, and stage `1` drives stage `2`
(the edge `0 → 2` bypasses stage `1`, so this is not a cascade). -/
noncomputable def net : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 2, -2, 0; 3, 4, -3]

/-- The stage map: state `i` is stage `i`. -/
def stage : Fin 3 → ℕ := fun i => i

/-- Signals flow up `stage`, so the network is block triangular for `toDual ∘ stage`. -/
theorem net_blockTriangular : net.BlockTriangular (OrderDual.toDual ∘ stage) := by
  intro i j h
  change (i : ℕ) < j at h
  fin_cases i <;> fin_cases j <;> simp_all [net]

/-- The unreversed stage map fails: stage `0` drives stage `1`. -/
theorem net_not_blockTriangular : ¬ net.BlockTriangular stage := fun h => by
  have := h (i := 1) (j := 0) (by decide)
  simp [net] at this

/-- Each stage has one state. -/
instance (a : ℕᵒᵈ) : Subsingleton {i : Fin 3 // (OrderDual.toDual ∘ stage) i = a} :=
  ⟨fun i j => Subtype.ext <| Fin.val_injective (i.property.trans j.property.symm)⟩

/-- Every eigenvalue of every stage has real part at most `-1`. -/
theorem net_stage_re_le (a : ℕᵒᵈ) :
    ∀ μ ∈ spectrum ℂ ((net.toSquareBlock (OrderDual.toDual ∘ stage) a).map (algebraMap ℝ ℂ)),
      μ.re ≤ -1 := by
  intro μ hμ
  rcases isEmpty_or_nonempty {i : Fin 3 // (OrderDual.toDual ∘ stage) i = a} with he | ⟨⟨i⟩⟩
  · rw [spectrum.of_subsingleton] at hμ
    exact absurd hμ (Set.notMem_empty _)
  · have : Unique {i : Fin 3 // (OrderDual.toDual ∘ stage) i = a} := uniqueOfSubsingleton i
    have hA : (net.toSquareBlock (OrderDual.toDual ∘ stage) a).map (algebraMap ℝ ℂ) =
        algebraMap ℂ _ ((net i i : ℝ) : ℂ) := by
      ext j k
      rw [Subsingleton.elim j i, Subsingleton.elim k i]
      simp [algebraMap_eq_diagonal, toSquareBlock_def]
    rw [hA, spectrum.scalar_eq, Set.mem_singleton_iff] at hμ
    subst hμ
    obtain ⟨i, -⟩ := i
    fin_cases i <;> norm_num [net]

/-- **The network is Hurwitz**, stage by stage
(`Cslib.ForMathlib.Matrix.BlockTriangular.isHurwitz_iff`). -/
theorem isHurwitz_net : IsHurwitz net :=
  (Cslib.ForMathlib.Matrix.BlockTriangular.isHurwitz_iff net_blockTriangular).2 fun a μ hμ =>
    (net_stage_re_le a μ hμ).trans_lt (by norm_num)

/-- **The network decays at the rate `9/10`**
(`Cslib.ForMathlib.Matrix.BlockTriangular.exists_norm_le`). -/
theorem net_decay : ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ (Fin 3),
    (toEuclideanCLM (𝕜 := ℝ) net).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(9 / 10 * t)) * ‖x 0‖ :=
  Cslib.ForMathlib.Matrix.BlockTriangular.exists_norm_le net_blockTriangular fun a μ hμ =>
    (net_stage_re_le a μ hμ).trans_lt (by norm_num)

end CslibFrontierTests.LTIAcyclicStability
