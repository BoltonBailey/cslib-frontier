/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/AcyclicStability.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Hurwitz
public import CslibFrontier.Foundations.Analysis.ODE.Interconnection
public import Mathlib.LinearAlgebra.Matrix.Block
import CslibFrontier.Foundations.Analysis.ODE.VariationOfConstants
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.Instances.Matrix

/-!
# Acyclic interconnections preserve stability

When stage 1 drives stage 2 and stage 2 cannot act back on stage 1, the state matrix of the
combination is block lower triangular, `[[A₁, 0], [C, A₂]]`, whatever the coupling `C`. Its
characteristic polynomial is the product of those of the blocks
(`Matrix.charpoly_fromBlocks_zero₁₂`), so its spectrum is the union of the blocks' spectra
(`Cslib.ForMathlib.Matrix.spectrum_fromBlocks_zero₁₂`). With
`Matrix.isHurwitz_iff_isExponentiallyStable`, a cascade (`Cslib.ForMathlib.LTISystem.series`) or a
parallel connection (`Cslib.ForMathlib.LTISystem.parallel`) is exponentially stable exactly when
both parts are (`Cslib.ForMathlib.LTISystem.isHurwitz_series_A_iff`,
`Cslib.ForMathlib.LTISystem.isExponentiallyStable_series_iff`, and the parallel forms), for every
coupling: each stage is certified once, and no certificate for the composite is needed.

## Finite acyclic networks

A finite acyclic network of stages is described by its state matrix `A` on the combined state `ι`
and a **stage map** `b : ι → α` into a linear order, a topological order of the network: a state
of stage `b j` may drive a state of stage `b i` only if `b j ≤ b i`, so signals flow up `b`. This
is exactly `Matrix.BlockTriangular Aᵀ b`, or `Matrix.BlockTriangular A (toDual ∘ b)`: signals flow
down the dual order `toDual ∘ b`. Since the order is arbitrary, we state the results for
`A.BlockTriangular b` and any linear order. The linear coupling between stages (the matrices
`Bⱼ Kⱼᵢ Cᵢ`, including the paths through direct feedthroughs) only fills the off-diagonal blocks,
and the diagonal blocks `A.toSquareBlock b a` are the stages' own state matrices. The network is
Hurwitz iff every stage is (`Cslib.ForMathlib.Matrix.BlockTriangular.isHurwitz_iff`): the
characteristic polynomial is the product of the blocks' (`Matrix.BlockTriangular.charpoly`, proved
in Mathlib by induction on the stages in the topological order, splitting off the last stage).

This representation needs no new data structure: every realization of a network of stages with
linear couplings, however it was assembled, has this form, and the hypothesis is a decidable
property of `A` and `b`. Cascades and parallel connections, and their nestings, are the special
case of two blocks.

## Decay rates

If every eigenvalue of `A` has real part below `-α`, then `ẋ = A x` decays at the rate `α`:
`‖x t‖ ≤ M exp (-α t) ‖x 0‖` for some `M` and all trajectories
(`Matrix.exists_norm_le_of_forall_re_lt` in `Hurwitz.lean`), by stability of the shifted matrix
`A + α • 1` (`Matrix.isHurwitz_sub_smul_one_iff`). For a cascade of stages decaying at the rates
`α₁` and `α₂`, every eigenvalue of `Aᵢ` has `re μ ≤ -αᵢ` (`Matrix.re_le_of_forall_norm_le`), so the
cascade decays at **every rate `α < min α₁ α₂`**
(`Cslib.ForMathlib.Matrix.BlockTriangular.exists_norm_le` for networks; for two blocks
`Cslib.ForMathlib.LTISystem.exists_norm_le_series` follows from the explicit constant below).

## Explicit constants

For two blocks the constant is explicit. Write `β = min α₁ α₂` and bound the coupling `K` of the
cascade (`B₂ C₁`) by its Frobenius norm, `∑ i j, K i j ^ 2 ≤ k ^ 2`, which bounds its Euclidean
operator norm and is checked entrywise. By variation of constants
(`ContinuousLinearMap.eqOn_exp_smul_apply_add_integral_Ici`),
`x₂ t = exp (t A₂) x₂ 0 + ∫ s in 0..t, exp ((t - s) A₂) (K x₁ s)`, so

`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k t) exp (-β t) ‖x 0‖`  (`Cslib.ForMathlib.LTISystem.norm_le_series`),

and with `t exp (-β t) ≤ exp (-α t) / (e (β - α))`, for every `α < β`,

`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k / (e (β - α))) exp (-α t) ‖x 0‖`
(`Cslib.ForMathlib.LTISystem.norm_le_series_of_lt`).

The rate `β` itself holds only with the factor `t`: for two equal stages the cascade may have a
Jordan block and the trajectory `t exp (-β t)`, which no bound `M exp (-β t)` covers (see the
tests). A parallel connection has no coupling and loses nothing:
`‖x t‖ ≤ max M₁ M₂ exp (-β t) ‖x 0‖` (`Cslib.ForMathlib.LTISystem.norm_le_parallel`).

## Unstable stages

Instability passes the other way. The flow of a cascade contains the flows of its stages: its
first part is stage 1's flow (`Cslib.ForMathlib.Matrix.exp_smul_fromBlocks_zero₁₂_mulVec_comp_inl`),
and the states `(0, x₂)` are invariant, with stage 2's flow on them
(`Cslib.ForMathlib.Matrix.exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero`). So each stage's
trajectory is bounded by a trajectory of the cascade from an initial state of the same norm
(`Cslib.ForMathlib.Matrix.norm_exp_smul_mulVec_le_fromBlocks_zero₁₂`,
`Cslib.ForMathlib.Matrix.norm_exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero`), and a Lyapunov
stable or asymptotically stable cascade has stages of the same kind
(`Cslib.ForMathlib.Matrix.isLyapunovStable_of_fromBlocks_zero₁₂`,
`Cslib.ForMathlib.Matrix.isAsymptoticallyStable_of_fromBlocks_zero₁₂`, and for
`Cslib.ForMathlib.LTISystem.series` `Cslib.ForMathlib.LTISystem.isLyapunovStable_of_series`,
`Cslib.ForMathlib.LTISystem.isAsymptoticallyStable_of_series`). So an unstable stage in either
position makes the cascade unstable. The converse fails for Lyapunov stability: two integrators,
each Lyapunov stable, make the double integrator. The certificate-level forms are in
`CslibFrontier.Algorithms.LinearAlgebra.CascadeInstability`.

## Main results

* `Cslib.ForMathlib.Matrix.spectrum_fromBlocks_zero₁₂`,
  `Cslib.ForMathlib.Matrix.spectrum_fromBlocks_zero₂₁`,
  `Cslib.ForMathlib.Matrix.BlockTriangular.mem_spectrum_iff`,
  `Cslib.ForMathlib.Matrix.spectrum_submatrix_equiv`: the spectrum of a block triangular or
  relabelled matrix, and `Cslib.ForMathlib.LTISystem.mem_spectrum_series_A_iff`.
* `Cslib.ForMathlib.Matrix.isHurwitz_fromBlocks_zero₁₂_iff`,
  `Cslib.ForMathlib.Matrix.isHurwitz_fromBlocks_zero₂₁_iff`,
  `Cslib.ForMathlib.Matrix.BlockTriangular.isHurwitz_iff`,
  `Cslib.ForMathlib.Matrix.isHurwitz_submatrix_equiv_iff`.
* `Cslib.ForMathlib.LTISystem.isHurwitz_series_A_iff`,
  `Cslib.ForMathlib.LTISystem.isHurwitz_parallel_A_iff`,
  `Cslib.ForMathlib.LTISystem.isHurwitz_reindexState_A_iff`.
* `Cslib.ForMathlib.LTISystem.isExponentiallyStable_series_iff`,
  `Cslib.ForMathlib.LTISystem.isExponentiallyStable_parallel_iff`.
* `Cslib.ForMathlib.LTISystem.exists_norm_le_series`,
  `Cslib.ForMathlib.Matrix.BlockTriangular.exists_norm_le`: the decay rates.
* `Cslib.ForMathlib.Matrix.norm_le_of_fromBlocks_zero₁₂`,
  `Cslib.ForMathlib.Matrix.norm_le_of_fromBlocks_zero₁₂_of_lt`,
  `Cslib.ForMathlib.Matrix.norm_le_of_fromBlocks_diagonal`,
  `Cslib.ForMathlib.LTISystem.norm_le_series`,
  `Cslib.ForMathlib.LTISystem.norm_le_series_of_lt`,
  `Cslib.ForMathlib.LTISystem.norm_le_parallel`: explicit constants, with
  `Cslib.ForMathlib.Matrix.norm_toLp_mulVec_le_of_sum_sq_le` for the coupling.
* `Cslib.ForMathlib.Matrix.isLyapunovStable_of_fromBlocks_zero₁₂`,
  `Cslib.ForMathlib.Matrix.isAsymptoticallyStable_of_fromBlocks_zero₁₂`,
  `Cslib.ForMathlib.LTISystem.isLyapunovStable_of_series`,
  `Cslib.ForMathlib.LTISystem.isAsymptoticallyStable_of_series`: the stages of a stable cascade are
  stable.
-/

public section

open Set Matrix NormedSpace
open Cslib.ForMathlib.Matrix (IsHurwitz)

namespace Cslib.ForMathlib.Matrix

/-! ### Spectra of block triangular matrices -/

section Spectrum

variable {K : Type*} [Field K] {m n ι α : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- The spectrum of a block lower triangular matrix is the union of the spectra of its diagonal
blocks. -/
theorem spectrum_fromBlocks_zero₁₂ (A : Matrix m m K) (C : Matrix n m K) (D : Matrix n n K) :
    spectrum K (fromBlocks A 0 C D) = spectrum K A ∪ spectrum K D := by
  ext μ
  simp only [Set.mem_union, mem_spectrum_iff_isRoot_charpoly, charpoly_fromBlocks_zero₁₂,
    Polynomial.root_mul]

/-- The spectrum of a block upper triangular matrix is the union of the spectra of its diagonal
blocks. -/
theorem spectrum_fromBlocks_zero₂₁ (A : Matrix m m K) (B : Matrix m n K) (D : Matrix n n K) :
    spectrum K (fromBlocks A B 0 D) = spectrum K A ∪ spectrum K D := by
  ext μ
  simp only [Set.mem_union, mem_spectrum_iff_isRoot_charpoly, charpoly_fromBlocks_zero₂₁,
    Polynomial.root_mul]

/-- **The spectrum of a block triangular matrix** is the union of the spectra of its diagonal
blocks `A.toSquareBlock b a`. -/
theorem BlockTriangular.mem_spectrum_iff [LinearOrder α] {b : ι → α} {A : Matrix ι ι K}
    (h : A.BlockTriangular b) {μ : K} :
    μ ∈ spectrum K A ↔ ∃ a, μ ∈ spectrum K (A.toSquareBlock b a) := by
  simp only [mem_spectrum_iff_isRoot_charpoly, h.charpoly_eq, Polynomial.isRoot_prod]
  refine ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ?_, ha⟩⟩
  by_contra hmem
  have : IsEmpty {i // b i = a} :=
    ⟨fun i => hmem <| Finset.mem_image.2 ⟨i, Finset.mem_univ _, i.property⟩⟩
  simp [charpoly_isEmpty] at ha

/-- Relabelling the rows and columns of a matrix by the same equivalence preserves the
spectrum. -/
theorem spectrum_submatrix_equiv (A : Matrix m m K) (e : n ≃ m) :
    spectrum K (A.submatrix e e) = spectrum K A := by
  ext μ
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    show A.submatrix e e = reindex e.symm e.symm A from rfl, charpoly_reindex]

end Spectrum

/-! ### Hurwitz matrices -/

section Hurwitz

variable {m n ι α : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype ι]
  [DecidableEq ι]

/-- `μ` is an eigenvalue over `ℂ` of the real block matrix `[[A, 0], [C, D]]` iff it is one of
`A` or of `D`. -/
private theorem mem_spectrum_map_fromBlocks_zero₁₂_iff (A : Matrix m m ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) {μ : ℂ} :
    μ ∈ spectrum ℂ ((fromBlocks A 0 C D).map (algebraMap ℝ ℂ)) ↔
      μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ∨ μ ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), spectrum_fromBlocks_zero₁₂, Set.mem_union]

/-- `μ` is an eigenvalue over `ℂ` of the real block matrix `[[A, B], [0, D]]` iff it is one of
`A` or of `D`. -/
private theorem mem_spectrum_map_fromBlocks_zero₂₁_iff (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) {μ : ℂ} :
    μ ∈ spectrum ℂ ((fromBlocks A B 0 D).map (algebraMap ℝ ℂ)) ↔
      μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ∨ μ ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), spectrum_fromBlocks_zero₂₁, Set.mem_union]

/-- **A block lower triangular matrix is Hurwitz iff its diagonal blocks are**, whatever the
off-diagonal block. -/
theorem isHurwitz_fromBlocks_zero₁₂_iff {A : Matrix m m ℝ} {C : Matrix n m ℝ}
    {D : Matrix n n ℝ} : IsHurwitz (fromBlocks A 0 C D) ↔ IsHurwitz A ∧ IsHurwitz D := by
  simp only [IsHurwitz, mem_spectrum_map_fromBlocks_zero₁₂_iff, or_imp, forall_and]

/-- **A block upper triangular matrix is Hurwitz iff its diagonal blocks are**, whatever the
off-diagonal block. -/
theorem isHurwitz_fromBlocks_zero₂₁_iff {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} : IsHurwitz (fromBlocks A B 0 D) ↔ IsHurwitz A ∧ IsHurwitz D := by
  simp only [IsHurwitz, mem_spectrum_map_fromBlocks_zero₂₁_iff, or_imp, forall_and]

/-- Relabelling the state of `ẋ = A x` by an equivalence preserves the Hurwitz property. -/
theorem isHurwitz_submatrix_equiv_iff {A : Matrix m m ℝ} (e : n ≃ m) :
    IsHurwitz (A.submatrix e e) ↔ IsHurwitz A := by
  simp only [IsHurwitz, ← submatrix_map, spectrum_submatrix_equiv]

/-- `μ` is an eigenvalue over `ℂ` of a real block triangular matrix iff it is one of a diagonal
block. -/
private theorem BlockTriangular.mem_spectrum_map_iff [LinearOrder α] {b : ι → α}
    {A : Matrix ι ι ℝ} (h : A.BlockTriangular b) {μ : ℂ} :
    μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      ∃ a, μ ∈ spectrum ℂ ((A.toSquareBlock b a).map (algebraMap ℝ ℂ)) :=
  BlockTriangular.mem_spectrum_iff (h.map (algebraMap ℝ ℂ))

/-- **A finite acyclic network is Hurwitz iff every stage is.** If the state matrix is block
triangular for the stage map `b`, a topological order of the stages, it is Hurwitz iff every
diagonal block, the state matrix of one stage, is Hurwitz; the coupling between stages does not
matter. -/
theorem BlockTriangular.isHurwitz_iff [LinearOrder α] {b : ι → α} {A : Matrix ι ι ℝ}
    (h : A.BlockTriangular b) : IsHurwitz A ↔ ∀ a, IsHurwitz (A.toSquareBlock b a) := by
  simp only [IsHurwitz, BlockTriangular.mem_spectrum_map_iff h]
  exact ⟨fun H a μ hμ => H μ ⟨a, hμ⟩, fun H μ ⟨a, hμ⟩ => H a μ hμ⟩

/-- **The decay rate of a finite acyclic network.** If the state matrix is block triangular for
the stage map `b` and every eigenvalue of every stage has real part less than `-r`, the network
decays at the rate `r`: `‖x t‖ ≤ M exp (-r t) ‖x 0‖` for some `M`. -/
theorem BlockTriangular.exists_norm_le [LinearOrder α] {b : ι → α} {A : Matrix ι ι ℝ}
    (h : A.BlockTriangular b) {r : ℝ}
    (hr : ∀ a, ∀ μ ∈ spectrum ℂ ((A.toSquareBlock b a).map (algebraMap ℝ ℂ)), μ.re < -r) :
    ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ ι,
      (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(r * t)) * ‖x 0‖ :=
  exists_norm_le_of_forall_re_lt fun μ hμ =>
    let ⟨a, ha⟩ := (BlockTriangular.mem_spectrum_map_iff h).1 hμ
    hr a μ ha

end Hurwitz

/-! ### Explicit decay bounds for two blocks -/

section Explicit

variable {m n n₁ n₂ : Type*} [Fintype m] [Fintype n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂]

/-- **A Frobenius bound is a Euclidean gain bound.** If `∑ i j, K i j ^ 2 ≤ k ^ 2` with `0 ≤ k`,
then `‖K v‖ ≤ k ‖v‖` in the Euclidean norms. -/
theorem norm_toLp_mulVec_le_of_sum_sq_le (K : Matrix m n ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, K i j ^ 2 ≤ k ^ 2) (v : n → ℝ) :
    ‖WithLp.toLp 2 (K *ᵥ v)‖ ≤ k * ‖WithLp.toLp 2 v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, (K *ᵥ v) i ^ 2 ≤ ∑ i, (∑ j, K i j ^ 2) * ∑ j, v j ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ j, K i j ^ 2) * ∑ j, v j ^ 2 := by rw [Finset.sum_mul]
    _ ≤ k ^ 2 * ∑ j, v j ^ 2 := by gcongr

omit [DecidableEq n₁] [DecidableEq n₂] in
/-- The squared Euclidean norm of a state on `n₁ ⊕ n₂` is the sum of those of its two parts. -/
private theorem norm_toLp_sq_sum (y : n₁ ⊕ n₂ → ℝ) :
    ‖WithLp.toLp 2 y‖ ^ 2 =
      ‖WithLp.toLp 2 (y ∘ Sum.inl)‖ ^ 2 + ‖WithLp.toLp 2 (y ∘ Sum.inr)‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]

omit [DecidableEq n₁] [DecidableEq n₂] in
/-- The two parts of a solution of `ẏ = [[A₁, 0], [K, A₂]] y`: `ẏ₁ = A₁ y₁` and
`ẏ₂ = A₂ y₂ + K y₁`. -/
private theorem hasDerivWithinAt_fromBlocks_zero₁₂ {A₁ : Matrix n₁ n₁ ℝ}
    {K : Matrix n₂ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {y : ℝ → n₁ ⊕ n₂ → ℝ}
    (hy : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt y (fromBlocks A₁ 0 K A₂ *ᵥ y τ) (Ici 0) τ) :
    (∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => y τ ∘ Sum.inl) (A₁ *ᵥ (y τ ∘ Sum.inl))
      (Ici 0) τ) ∧
    ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => y τ ∘ Sum.inr)
      (A₂ *ᵥ (y τ ∘ Sum.inr) + K *ᵥ (y τ ∘ Sum.inl)) (Ici 0) τ :=
  ⟨fun τ hτ => hasDerivWithinAt_pi.2 fun i => by
      simpa [fromBlocks_mulVec] using hasDerivWithinAt_pi.1 (hy τ hτ) (Sum.inl i),
    fun τ hτ => hasDerivWithinAt_pi.2 fun i => by
      simpa [fromBlocks_mulVec, add_comm] using hasDerivWithinAt_pi.1 (hy τ hτ) (Sum.inr i)⟩

/-- `t exp (-β t) ≤ exp (-α t) / (e (β - α))` for `α < β`: from `u ≤ exp (u - 1)` at
`u = (β - α) t`. -/
private theorem mul_exp_neg_le {α β : ℝ} (h : α < β) (t : ℝ) :
    t * Real.exp (-(β * t)) ≤ Real.exp (-(α * t)) / (Real.exp 1 * (β - α)) := by
  rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) (sub_pos.2 h))]
  have h1 := Real.add_one_le_exp ((β - α) * t - 1)
  have h2 : Real.exp ((β - α) * t - 1) * (Real.exp 1 * Real.exp (-(β * t))) =
      Real.exp (-(α * t)) := by real_log
  calc t * Real.exp (-(β * t)) * (Real.exp 1 * (β - α)) =
        ((β - α) * t - 1 + 1) * (Real.exp 1 * Real.exp (-(β * t))) := by ring
    _ ≤ Real.exp ((β - α) * t - 1) * (Real.exp 1 * Real.exp (-(β * t))) := by gcongr
    _ = Real.exp (-(α * t)) := h2

/-- **An explicit decay bound for a block lower triangular system.** If `ẋ₁ = A₁ x₁` and
`ẋ₂ = A₂ x₂` decay as `‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖`, and the coupling `K` has Frobenius norm
at most `k` (`∑ i j, K i j ^ 2 ≤ k ^ 2`), then every trajectory of `[[A₁, 0], [K, A₂]]` has
`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k t) exp (-β t) ‖x 0‖` with `β = min α₁ α₂`.

By variation of constants, `x₂ t = exp (t A₂) x₂ 0 + ∫ s in 0..t, exp ((t - s) A₂) (K x₁ s)`,
and the integrand is at most `M₁ M₂ k exp (-β t) ‖x₁ 0‖`. The factor `t` is needed when
`α₁ = α₂`. -/
theorem norm_le_of_fromBlocks_zero₁₂ {A₁ : Matrix n₁ n₁ ℝ} {K : Matrix n₂ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {M₁ M₂ α₁ α₂ k : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, K i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) A₁).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) A₂).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    {x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)}
    (hx : (toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 K A₂)).IsTrajectoryOn x (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k * t) * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ := by
  set β := min α₁ α₂
  obtain ⟨y, rfl⟩ : ∃ y : ℝ → n₁ ⊕ n₂ → ℝ, x = fun τ => WithLp.toLp 2 (y τ) :=
    ⟨fun τ => (x τ).ofLp, by funext τ; simp⟩
  have hy := isTrajectoryOn_toEuclideanCLM_iff.1 hx
  obtain ⟨hy₁, hy₂⟩ := hasDerivWithinAt_fromBlocks_zero₁₂ hy
  dsimp only
  set u₀ := ‖WithLp.toLp 2 (y 0 ∘ Sum.inl)‖
  have hd₁ (τ : ℝ) (hτ : 0 ≤ τ) :
      ‖WithLp.toLp 2 (y τ ∘ Sum.inl)‖ ≤ M₁ * Real.exp (-(α₁ * τ)) * u₀ :=
    h₁ (fun τ => WithLp.toLp 2 (y τ ∘ Sum.inl)) (isTrajectoryOn_toEuclideanCLM_iff.2 hy₁) τ hτ
  -- The flow of the second stage.
  set A := toEuclideanCLM (𝕜 := ℝ) A₂
  have hE (τ : ℝ) (hτ : 0 ≤ τ) (v : EuclideanSpace ℝ n₂) :
      ‖NormedSpace.exp (τ • A) v‖ ≤ M₂ * Real.exp (-(α₂ * τ)) * ‖v‖ := by
    simpa using h₂ _ (ContinuousLinearMap.isTrajectoryOn_exp_smul_apply A v _) τ hτ
  -- The second stage is forced by `f = K x₁`.
  set f : ℝ → EuclideanSpace ℝ n₂ := fun τ => WithLp.toLp 2 (K *ᵥ (y τ ∘ Sum.inl))
  have hc : Continuous fun w : n₁ ⊕ n₂ → ℝ => WithLp.toLp 2 (K *ᵥ (w ∘ Sum.inl)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec
      (continuous_pi fun i => continuous_apply (Sum.inl i)))
  have hf : ContinuousOn f (Ici 0) :=
    hc.comp_continuousOn fun τ hτ => (hy τ hτ).continuousWithinAt
  have hx₂ : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => WithLp.toLp 2 (y τ ∘ Sum.inr))
      (A (WithLp.toLp 2 (y τ ∘ Sum.inr)) + f τ) (Ici 0) τ := fun τ hτ => by
    have := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (E := fun _ : n₂ => ℝ) _).comp_hasDerivWithinAt τ
      (hy₂ τ hτ)
    simpa [A, f, toEuclideanCLM_toLp, Function.comp_def] using this
  have hvc := ContinuousLinearMap.eqOn_exp_smul_apply_add_integral_Ici hf hx₂
    (show t ∈ Ici 0 from ht)
  simp only at hvc
  have hint : ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (f s)‖ ≤
      M₁ * M₂ * k * Real.exp (-(β * t)) * u₀ * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le ht] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
    have hfs : ‖f s‖ ≤ k * (M₁ * Real.exp (-(α₁ * s)) * u₀) :=
      (norm_toLp_mulVec_le_of_sum_sq_le K hk hK _).trans (by gcongr; exact hd₁ s hs0)
    have hexp : Real.exp (-(α₂ * (t - s))) * Real.exp (-(α₁ * s)) ≤ Real.exp (-(β * t)) := by
      real_log [mul_nonneg (sub_nonneg.2 (min_le_right α₁ α₂)) hts,
        mul_nonneg (sub_nonneg.2 (min_le_left α₁ α₂)) hs0]
    calc ‖NormedSpace.exp ((t - s) • A) (f s)‖ ≤ M₂ * Real.exp (-(α₂ * (t - s))) * ‖f s‖ :=
          hE _ hts _
      _ ≤ M₂ * Real.exp (-(α₂ * (t - s))) * (k * (M₁ * Real.exp (-(α₁ * s)) * u₀)) := by
          gcongr
      _ = M₁ * M₂ * k * u₀ * (Real.exp (-(α₂ * (t - s))) * Real.exp (-(α₁ * s))) := by ring
      _ ≤ M₁ * M₂ * k * u₀ * Real.exp (-(β * t)) := by gcongr
      _ = M₁ * M₂ * k * Real.exp (-(β * t)) * u₀ := by ring
  rw [sub_zero, abs_of_nonneg ht] at hint
  have hd₂ : ‖WithLp.toLp 2 (y t ∘ Sum.inr)‖ ≤
      M₂ * Real.exp (-(α₂ * t)) * ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖ +
        M₁ * M₂ * k * Real.exp (-(β * t)) * u₀ * t := by
    rw [hvc]
    exact (norm_add_le _ _).trans (add_le_add (hE t ht _) hint)
  -- Combine the two parts.
  have hsq := norm_toLp_sq_sum (y t)
  have hsq₀ := norm_toLp_sq_sum (y 0)
  have hn₁ : u₀ ≤ ‖WithLp.toLp 2 (y 0)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      nlinarith [sq_nonneg ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖])
  have hn₂ : ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖ ≤ ‖WithLp.toLp 2 (y 0)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg u₀])
  have hsplit : ‖WithLp.toLp 2 (y t)‖ ≤
      ‖WithLp.toLp 2 (y t ∘ Sum.inl)‖ + ‖WithLp.toLp 2 (y t ∘ Sum.inr)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by
      nlinarith [mul_nonneg (norm_nonneg (WithLp.toLp 2 (y t ∘ Sum.inl)))
        (norm_nonneg (WithLp.toLp 2 (y t ∘ Sum.inr)))])
  have he₁ : Real.exp (-(α₁ * t)) ≤ Real.exp (-(β * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left α₁ α₂) ht))
  have he₂ : Real.exp (-(α₂ * t)) ≤ Real.exp (-(β * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right α₁ α₂) ht))
  set w := ‖WithLp.toLp 2 (y 0)‖
  calc ‖WithLp.toLp 2 (y t)‖ ≤ M₁ * Real.exp (-(α₁ * t)) * u₀ +
        (M₂ * Real.exp (-(α₂ * t)) * ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖ +
          M₁ * M₂ * k * Real.exp (-(β * t)) * u₀ * t) := hsplit.trans (add_le_add (hd₁ t ht) hd₂)
    _ ≤ M₁ * Real.exp (-(β * t)) * w +
        (M₂ * Real.exp (-(β * t)) * w + M₁ * M₂ * k * Real.exp (-(β * t)) * w * t) := by gcongr
    _ = (M₁ + M₂ + M₁ * M₂ * k * t) * Real.exp (-(β * t)) * w := by ring

/-- **An explicit decay bound at a lower rate.** Under the hypotheses of
`Matrix.norm_le_of_fromBlocks_zero₁₂`, for `α < β = min α₁ α₂`, every trajectory of
`[[A₁, 0], [K, A₂]]` has `‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k / (e (β - α))) exp (-α t) ‖x 0‖`, from
`t exp (-β t) ≤ exp (-α t) / (e (β - α))`. -/
theorem norm_le_of_fromBlocks_zero₁₂_of_lt {A₁ : Matrix n₁ n₁ ℝ} {K : Matrix n₂ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {M₁ M₂ α₁ α₂ α k : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, K i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) A₁).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) A₂).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (hα : α < min α₁ α₂) {x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)}
    (hx : (toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 K A₂)).IsTrajectoryOn x (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k / (Real.exp 1 * (min α₁ α₂ - α))) *
      Real.exp (-(α * t)) * ‖x 0‖ := by
  have h := norm_le_of_fromBlocks_zero₁₂ hM₁ hM₂ hk hK h₁ h₂ hx ht
  have h1 : Real.exp (-(min α₁ α₂ * t)) ≤ Real.exp (-(α * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hα.le ht))
  have h2 := mul_exp_neg_le hα t
  calc ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k * t) * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ := h
    _ = (M₁ + M₂) * ‖x 0‖ * Real.exp (-(min α₁ α₂ * t)) +
        M₁ * M₂ * k * ‖x 0‖ * (t * Real.exp (-(min α₁ α₂ * t))) := by ring
    _ ≤ (M₁ + M₂) * ‖x 0‖ * Real.exp (-(α * t)) +
        M₁ * M₂ * k * ‖x 0‖ * (Real.exp (-(α * t)) / (Real.exp 1 * (min α₁ α₂ - α))) := by
      gcongr
    _ = _ := by ring

/-- **An explicit decay bound for a block diagonal system.** If `ẋ₁ = A₁ x₁` and `ẋ₂ = A₂ x₂`
decay as `‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖`, every trajectory of `[[A₁, 0], [0, A₂]]` has
`‖x t‖ ≤ max M₁ M₂ exp (-min α₁ α₂ t) ‖x 0‖`: no loss in the rate or the constant. (If
`max M₁ M₂ < 0`, the hypotheses force every trajectory to be `0`.) -/
theorem norm_le_of_fromBlocks_diagonal {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {M₁ M₂ α₁ α₂ : ℝ}
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) A₁).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) A₂).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    {x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)}
    (hx : (toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 0 A₂)).IsTrajectoryOn x (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ := by
  obtain ⟨y, rfl⟩ : ∃ y : ℝ → n₁ ⊕ n₂ → ℝ, x = fun τ => WithLp.toLp 2 (y τ) :=
    ⟨fun τ => (x τ).ofLp, by funext τ; simp⟩
  obtain ⟨hy₁, hy₂⟩ := hasDerivWithinAt_fromBlocks_zero₁₂ (isTrajectoryOn_toEuclideanCLM_iff.1 hx)
  simp only [zero_mulVec, add_zero] at hy₂
  dsimp only
  have hd₁ := h₁ _ (isTrajectoryOn_toEuclideanCLM_iff.2 hy₁) t ht
  have hd₂ := h₂ _ (isTrajectoryOn_toEuclideanCLM_iff.2 hy₂) t ht
  have hsq := norm_toLp_sq_sum (y t)
  have hsq₀ := norm_toLp_sq_sum (y 0)
  rcases le_or_gt 0 (max M₁ M₂) with hM | hM
  · have hm : 0 ≤ max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) := by positivity
    replace hd₁ : ‖WithLp.toLp 2 (y t ∘ Sum.inl)‖ ≤
        max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) * ‖WithLp.toLp 2 (y 0 ∘ Sum.inl)‖ :=
      hd₁.trans (by gcongr; exacts [le_max_left _ _, min_le_left _ _])
    replace hd₂ : ‖WithLp.toLp 2 (y t ∘ Sum.inr)‖ ≤
        max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) * ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖ :=
      hd₂.trans (by gcongr; exacts [le_max_right _ _, min_le_right _ _])
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).1 ?_
    have := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).2 hd₁
    have := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).2 hd₂
    rw [mul_pow] at *
    nlinarith
  · -- Then `M₁, M₂ < 0`, and the hypotheses force the trajectory to vanish.
    have hz {c u v : ℝ} (hc : c < 0) (h : u ≤ c * v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        u = 0 ∧ v = 0 :=
      ⟨by nlinarith, by nlinarith⟩
    obtain ⟨h₁t, h₁0⟩ := hz (mul_neg_of_neg_of_pos ((le_max_left _ _).trans_lt hM)
      (Real.exp_pos _)) hd₁ (norm_nonneg _) (norm_nonneg _)
    obtain ⟨h₂t, h₂0⟩ := hz (mul_neg_of_neg_of_pos ((le_max_right _ _).trans_lt hM)
      (Real.exp_pos _)) hd₂ (norm_nonneg _) (norm_nonneg _)
    have ht0 : ‖WithLp.toLp 2 (y t)‖ = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by rw [hsq, h₁t, h₂t]; norm_num)
    have h00 : ‖WithLp.toLp 2 (y 0)‖ = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by rw [hsq₀, h₁0, h₂0]; norm_num)
    rw [ht0, h00, mul_zero]

end Explicit

/-! ### The stages of a cascade inside its flow -/

section Stages

variable {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- **The first stage runs on its own.** The first part of the flow of `[[A₁, 0], [K, A₂]]` is
the flow of `A₁` on the first part of the initial state: stage 1 does not see stage 2. -/
theorem exp_smul_fromBlocks_zero₁₂_mulVec_comp_inl (A₁ : Matrix n₁ n₁ ℝ) (K : Matrix n₂ n₁ ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (t : ℝ) (x : n₁ ⊕ n₂ → ℝ) :
    (exp (t • fromBlocks A₁ 0 K A₂) *ᵥ x) ∘ Sum.inl = exp (t • A₁) *ᵥ (x ∘ Sum.inl) := by
  have h0 : A₁ * fromCols (1 : Matrix n₁ n₁ ℝ) (0 : Matrix n₁ n₂ ℝ) =
      fromCols 1 0 * fromBlocks A₁ 0 K A₂ := by
    rw [fromCols_mul_fromBlocks, mul_fromCols]
    simp
  have h : t • A₁ * fromCols (1 : Matrix n₁ n₁ ℝ) (0 : Matrix n₁ n₂ ℝ) =
      fromCols 1 0 * t • fromBlocks A₁ 0 K A₂ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, h0]
  have e := congrArg (· *ᵥ x) (exp_mul_of_mul_eq h)
  simp only [← mulVec_mulVec, fromCols_mulVec, one_mulVec, zero_mulVec, add_zero] at e
  exact e.symm

/-- **The states of the second stage are invariant.** The flow of `[[A₁, 0], [K, A₂]]` maps a
state `(0, x₂)` to `(0, exp (t A₂) x₂)`: started with stage 1 at rest, the cascade is stage 2. -/
theorem exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero (A₁ : Matrix n₁ n₁ ℝ)
    (K : Matrix n₂ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (t : ℝ) (x₂ : n₂ → ℝ) :
    exp (t • fromBlocks A₁ 0 K A₂) *ᵥ Sum.elim (0 : n₁ → ℝ) x₂ =
      Sum.elim (0 : n₁ → ℝ) (exp (t • A₂) *ᵥ x₂) := by
  have h0 : fromBlocks A₁ 0 K A₂ * fromRows (0 : Matrix n₁ n₂ ℝ) (1 : Matrix n₂ n₂ ℝ) =
      fromRows 0 1 * A₂ := by
    rw [fromBlocks_mul_fromRows]
    simp
  have e := exp_smul_mulVec_mulVec_of_mul_eq h0 t x₂
  simpa only [fromRows_mulVec, zero_mulVec, one_mulVec] using e

omit [DecidableEq n₁] [DecidableEq n₂] in
private theorem norm_toLp_sumElim_sq (a : n₁ → ℝ) (b : n₂ → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim a b)‖ ^ 2 = ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 b‖ ^ 2 := by
  simpa only [Sum.elim_comp_inl, Sum.elim_comp_inr] using norm_toLp_sq_sum (Sum.elim a b)

/-- **Stage 1 bounds the cascade from below.** In the Euclidean norm, the trajectory of
`[[A₁, 0], [K, A₂]]` from `(x₁, x₂)` is at least as large as that of `A₁` from `x₁`. -/
theorem norm_exp_smul_mulVec_le_fromBlocks_zero₁₂ (A₁ : Matrix n₁ n₁ ℝ) (K : Matrix n₂ n₁ ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (t : ℝ) (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) :
    ‖WithLp.toLp 2 (exp (t • A₁) *ᵥ x₁)‖ ≤
      ‖WithLp.toLp 2 (exp (t • fromBlocks A₁ 0 K A₂) *ᵥ Sum.elim x₁ x₂)‖ := by
  have h := norm_toLp_sq_sum (exp (t • fromBlocks A₁ 0 K A₂) *ᵥ Sum.elim x₁ x₂)
  rw [exp_smul_fromBlocks_zero₁₂_mulVec_comp_inl, Sum.elim_comp_inl] at h
  have h2 := sq_nonneg ‖WithLp.toLp 2 ((exp (t • fromBlocks A₁ 0 K A₂) *ᵥ Sum.elim x₁ x₂) ∘
    Sum.inr)‖
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

omit [DecidableEq n₁] [DecidableEq n₂] in
private theorem norm_toLp_sumElim_zero_left (b : n₂ → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim (0 : n₁ → ℝ) b)‖ = ‖WithLp.toLp 2 b‖ := by
  have h := norm_toLp_sumElim_sq (0 : n₁ → ℝ) b
  rw [WithLp.toLp_zero, norm_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using h)

/-- **The cascade from `(0, x₂)` is stage 2.** In the Euclidean norm, the trajectory of
`[[A₁, 0], [K, A₂]]` from `(0, x₂)` has the size of that of `A₂` from `x₂`. -/
theorem norm_exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero (A₁ : Matrix n₁ n₁ ℝ)
    (K : Matrix n₂ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (t : ℝ) (x₂ : n₂ → ℝ) :
    ‖WithLp.toLp 2 (exp (t • fromBlocks A₁ 0 K A₂) *ᵥ Sum.elim (0 : n₁ → ℝ) x₂)‖ =
      ‖WithLp.toLp 2 (exp (t • A₂) *ᵥ x₂)‖ := by
  rw [exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero, norm_toLp_sumElim_zero_left]

omit [DecidableEq n₁] [DecidableEq n₂] in
private theorem norm_toLp_sumElim_zero_right (a : n₁ → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim a (0 : n₂ → ℝ))‖ = ‖WithLp.toLp 2 a‖ := by
  have h := norm_toLp_sumElim_sq a (0 : n₂ → ℝ)
  rw [WithLp.toLp_zero, norm_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using h)

/-- A flow `exp (t B)` dominated by a flow `exp (t A)` from initial states of the same norm
inherits Lyapunov stability and asymptotic stability from it. -/
private theorem stable_of_exp_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →L[ℝ] E} {B : F →L[ℝ] F}
    (h : ∀ y : F, ∃ z : E, ‖z‖ = ‖y‖ ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • B) y‖ ≤ ‖exp (t • A) z‖) :
    (A.IsLyapunovStable → B.IsLyapunovStable) ∧
      (A.IsAsymptoticallyStable → B.IsAsymptoticallyStable) := by
  have hL : A.IsLyapunovStable → B.IsLyapunovStable := fun hA ε hε => by
    obtain ⟨δ, hδ, hA⟩ := hA ε hε
    refine ⟨δ, hδ, fun y hy hy0 t ht => ?_⟩
    obtain ⟨z, hz, hle⟩ := h (y 0)
    rw [hy.eqOn_exp_smul_apply_Ici ht]
    exact (hle t ht).trans_lt (hA _ (A.isTrajectoryOn_exp_smul_apply z _)
      (by simpa [hz] using hy0) t ht)
  refine ⟨hL, fun hA => ⟨hL hA.1, ?_⟩⟩
  obtain ⟨δ, hδ, hA'⟩ := hA.2
  refine ⟨δ, hδ, fun y hy hy0 => ?_⟩
  obtain ⟨z, hz, hle⟩ := h (y 0)
  have hz' := hA' _ (A.isTrajectoryOn_exp_smul_apply z _)
    (by simpa [hz] using hy0)
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 hz')
  filter_upwards [Filter.eventually_ge_atTop 0] with t ht
  rw [hy.eqOn_exp_smul_apply_Ici ht]
  exact hle t ht

private theorem norm_exp_smul_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) (y : EuclideanSpace ℝ n) :
    ‖exp (t • toEuclideanCLM (𝕜 := ℝ) A) y‖ = ‖WithLp.toLp 2 (exp (t • A) *ᵥ y.ofLp)‖ := by
  rw [← ofLp_exp_smul_toEuclideanCLM_apply]

/-- The flow of each stage of `[[A₁, 0], [K, A₂]]` is dominated by the flow of the whole from an
initial state of the same norm: `(x₁, 0)` for stage 1 and `(0, x₂)` for stage 2. -/
private theorem stages_exp_le (A₁ : Matrix n₁ n₁ ℝ) (K : Matrix n₂ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) :
    (∀ y : EuclideanSpace ℝ n₁, ∃ z : EuclideanSpace ℝ (n₁ ⊕ n₂), ‖z‖ = ‖y‖ ∧ ∀ t : ℝ, 0 ≤ t →
      ‖exp (t • toEuclideanCLM (𝕜 := ℝ) A₁) y‖ ≤
        ‖exp (t • toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 K A₂)) z‖) ∧
    ∀ y : EuclideanSpace ℝ n₂, ∃ z : EuclideanSpace ℝ (n₁ ⊕ n₂), ‖z‖ = ‖y‖ ∧ ∀ t : ℝ, 0 ≤ t →
      ‖exp (t • toEuclideanCLM (𝕜 := ℝ) A₂) y‖ ≤
        ‖exp (t • toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 K A₂)) z‖ := by
  refine ⟨fun y => ⟨WithLp.toLp 2 (Sum.elim y.ofLp 0), ?_, fun t _ => ?_⟩,
    fun y => ⟨WithLp.toLp 2 (Sum.elim (0 : n₁ → ℝ) y.ofLp), ?_, fun t _ => ?_⟩⟩
  · rw [norm_toLp_sumElim_zero_right, WithLp.toLp_ofLp]
  · rw [norm_exp_smul_toEuclideanCLM, norm_exp_smul_toEuclideanCLM, WithLp.ofLp_toLp]
    exact norm_exp_smul_mulVec_le_fromBlocks_zero₁₂ A₁ K A₂ t _ _
  · rw [norm_toLp_sumElim_zero_left, WithLp.toLp_ofLp]
  · rw [norm_exp_smul_toEuclideanCLM, norm_exp_smul_toEuclideanCLM, WithLp.ofLp_toLp,
      norm_exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero]

/-- **The stages of a stable cascade are stable.** If `ẋ = [[A₁, 0], [K, A₂]] x` is Lyapunov
stable, so are `ẋ₁ = A₁ x₁` and `ẋ₂ = A₂ x₂`, for every coupling `K`. The converse fails: two
integrators in cascade make the double integrator. -/
theorem isLyapunovStable_of_fromBlocks_zero₁₂ {A₁ : Matrix n₁ n₁ ℝ} {K : Matrix n₂ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ}
    (h : (toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 K A₂)).IsLyapunovStable) :
    (toEuclideanCLM (𝕜 := ℝ) A₁).IsLyapunovStable ∧
      (toEuclideanCLM (𝕜 := ℝ) A₂).IsLyapunovStable :=
  ⟨(stable_of_exp_le (stages_exp_le A₁ K A₂).1).1 h,
    (stable_of_exp_le (stages_exp_le A₁ K A₂).2).1 h⟩

/-- **The stages of an asymptotically stable cascade are asymptotically stable**, for every
coupling `K`. -/
theorem isAsymptoticallyStable_of_fromBlocks_zero₁₂ {A₁ : Matrix n₁ n₁ ℝ}
    {K : Matrix n₂ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (h : (toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 K A₂)).IsAsymptoticallyStable) :
    (toEuclideanCLM (𝕜 := ℝ) A₁).IsAsymptoticallyStable ∧
      (toEuclideanCLM (𝕜 := ℝ) A₂).IsAsymptoticallyStable :=
  ⟨(stable_of_exp_le (stages_exp_le A₁ K A₂).1).2 h,
    (stable_of_exp_le (stages_exp_le A₁ K A₂).2).2 h⟩

end Stages

end Cslib.ForMathlib.Matrix

namespace Cslib.ForMathlib.LTISystem

open Cslib.ForMathlib.Matrix (mem_spectrum_map_fromBlocks_zero₁₂_iff
  isHurwitz_fromBlocks_zero₁₂_iff isHurwitz_submatrix_equiv_iff
  isLyapunovStable_of_fromBlocks_zero₁₂ isAsymptoticallyStable_of_fromBlocks_zero₁₂
  norm_le_of_fromBlocks_zero₁₂ norm_le_of_fromBlocks_zero₁₂_of_lt norm_le_of_fromBlocks_diagonal)

variable {n₁ n₂ n m p q : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-! ### Cascades and parallel connections -/

/-- The eigenvalues of a cascade are those of its two stages. -/
theorem mem_spectrum_series_A_iff [Fintype p] (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p q)
    {μ : ℂ} :
    μ ∈ spectrum ℂ ((series S₁ S₂).A.map (algebraMap ℝ ℂ)) ↔
      μ ∈ spectrum ℂ (S₁.A.map (algebraMap ℝ ℂ)) ∨ μ ∈ spectrum ℂ (S₂.A.map (algebraMap ℝ ℂ)) :=
  mem_spectrum_map_fromBlocks_zero₁₂_iff _ _ _

/-- **A cascade is internally stable iff both stages are**, for every coupling. -/
theorem isHurwitz_series_A_iff [Fintype p] (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p q) :
    IsHurwitz (series S₁ S₂).A ↔ IsHurwitz S₁.A ∧ IsHurwitz S₂.A :=
  isHurwitz_fromBlocks_zero₁₂_iff

/-- **A parallel connection is internally stable iff both branches are.** -/
theorem isHurwitz_parallel_A_iff (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p) :
    IsHurwitz (parallel S₁ S₂).A ↔ IsHurwitz S₁.A ∧ IsHurwitz S₂.A :=
  isHurwitz_fromBlocks_zero₁₂_iff

/-- Relabelling the state preserves internal stability. -/
theorem isHurwitz_reindexState_A_iff [Fintype n] [DecidableEq n] (e : n₁ ≃ n)
    (S : LTISystem n₁ m p) : IsHurwitz (reindexState e S).A ↔ IsHurwitz S.A :=
  isHurwitz_submatrix_equiv_iff e.symm

/-- **A cascade is exponentially stable iff both stages are**, for every coupling, in the
Euclidean norm of the combined state. -/
theorem isExponentiallyStable_series_iff [Fintype p] (S₁ : LTISystem n₁ m p)
    (S₂ : LTISystem n₂ p q) :
    (toEuclideanCLM (𝕜 := ℝ) (series S₁ S₂).A).IsExponentiallyStable ↔
      (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsExponentiallyStable ∧
        (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsExponentiallyStable := by
  simp only [← isHurwitz_iff_isExponentiallyStable, isHurwitz_series_A_iff]

/-- **A parallel connection is exponentially stable iff both branches are.** -/
theorem isExponentiallyStable_parallel_iff (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p) :
    (toEuclideanCLM (𝕜 := ℝ) (parallel S₁ S₂).A).IsExponentiallyStable ↔
      (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsExponentiallyStable ∧
        (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsExponentiallyStable := by
  simp only [← isHurwitz_iff_isExponentiallyStable, isHurwitz_parallel_A_iff]

/-- **The stages of a Lyapunov stable cascade are Lyapunov stable**, for every coupling. By
contraposition, an unstable stage in either position makes the cascade unstable. For stage 1 the
cascade's trajectory from `(x₁, 0)` contains the stage's; for stage 2 the states `(0, x₂)` are
invariant and the cascade's trajectory from them is the stage's
(`Cslib.ForMathlib.Matrix.exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero`). The converse fails:
two integrators make the double integrator. -/
theorem isLyapunovStable_of_series [Fintype p] {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p q}
    (h : (toEuclideanCLM (𝕜 := ℝ) (series S₁ S₂).A).IsLyapunovStable) :
    (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsLyapunovStable ∧
      (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsLyapunovStable :=
  isLyapunovStable_of_fromBlocks_zero₁₂ h

/-- **The stages of an asymptotically stable cascade are asymptotically stable**, for every
coupling. -/
theorem isAsymptoticallyStable_of_series [Fintype p] {S₁ : LTISystem n₁ m p}
    {S₂ : LTISystem n₂ p q}
    (h : (toEuclideanCLM (𝕜 := ℝ) (series S₁ S₂).A).IsAsymptoticallyStable) :
    (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsAsymptoticallyStable ∧
      (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsAsymptoticallyStable :=
  isAsymptoticallyStable_of_fromBlocks_zero₁₂ h

/-! ### Decay rates -/

/-- A decay bound with constant `M` also holds with `|M|`. -/
private theorem decay_abs {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {M α : ℝ}
    (h : ∀ x : ℝ → EuclideanSpace ℝ n, (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ n, (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ |M| * Real.exp (-(α * t)) * ‖x 0‖ :=
  fun x hx t ht => (h x hx t ht).trans (by gcongr; exact le_abs_self M)

/-- **An explicit decay bound for a cascade.** If the stages decay as
`‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖` with `Mᵢ ≥ 0`, and the coupling `K = B₂ C₁` has Frobenius norm
at most `k` (`∑ i j, K i j ^ 2 ≤ k ^ 2`, a bound on its Euclidean operator norm that is
checked entrywise), then every trajectory of the cascade has
`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k t) exp (-β t) ‖x 0‖` with `β = min α₁ α₂`.

The proof is by variation of constants on the second stage, which is driven by `K x₁`
(`Cslib.ForMathlib.Matrix.norm_le_of_fromBlocks_zero₁₂`). The factor `t` cannot be dropped for
equal rates. -/
theorem norm_le_series [Fintype p] {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p q}
    {M₁ M₂ α₁ α₂ k : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, (S₂.B * S₁.C) i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (series S₁ S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k * t) * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ :=
  fun _ hx _ ht => norm_le_of_fromBlocks_zero₁₂ hM₁ hM₂ hk hK h₁ h₂ hx ht

/-- **An explicit decay bound for a cascade at a lower rate.** Under the hypotheses of
`Cslib.ForMathlib.LTISystem.norm_le_series`, for every `α < β = min α₁ α₂` every trajectory of the
cascade has `‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k / (e (β - α))) exp (-α t) ‖x 0‖`, by
`t exp (-β t) ≤ exp (-α t) / (e (β - α))`. -/
theorem norm_le_series_of_lt [Fintype p] {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p q}
    {M₁ M₂ α₁ α₂ α k : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, (S₂.B * S₁.C) i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (hα : α < min α₁ α₂) :
    ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (series S₁ S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k / (Real.exp 1 * (min α₁ α₂ - α))) *
          Real.exp (-(α * t)) * ‖x 0‖ :=
  fun _ hx _ ht => norm_le_of_fromBlocks_zero₁₂_of_lt hM₁ hM₂ hk hK h₁ h₂ hα hx ht

/-- **An explicit decay bound for a parallel connection.** If the branches decay as
`‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖`, the parallel connection has
`‖x t‖ ≤ max M₁ M₂ exp (-min α₁ α₂ t) ‖x 0‖`, at the rate `min α₁ α₂` itself. -/
theorem norm_le_parallel {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ m p} {M₁ M₂ α₁ α₂ : ℝ}
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (parallel S₁ S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ :=
  fun _ hx _ ht => norm_le_of_fromBlocks_diagonal h₁ h₂ hx ht

/-- **The decay rate of a cascade.** If the stages decay at the rates `α₁` and `α₂`,
`‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖`, the cascade decays at every rate `α < min α₁ α₂`, for every
coupling: `‖x t‖ ≤ M exp (-α t) ‖x 0‖` for some `M`.
`Cslib.ForMathlib.LTISystem.norm_le_series_of_lt` gives `M`, and
`Cslib.ForMathlib.LTISystem.norm_le_series` the bound at the rate `min α₁ α₂` itself, with a
constant `M₁ + M₂ + M₁ M₂ k t` growing linearly in `t`; for equal rates that growth cannot be
dropped. -/
theorem exists_norm_le_series [Fintype p] {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p q}
    {M₁ M₂ α₁ α₂ α : ℝ}
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (hα : α < min α₁ α₂) :
    ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (series S₁ S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖ :=
  ⟨_, norm_le_series_of_lt (abs_nonneg M₁) (abs_nonneg M₂) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by positivity)).ge (decay_abs h₁) (decay_abs h₂) hα⟩

end Cslib.ForMathlib.LTISystem
