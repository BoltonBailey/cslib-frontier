/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict

/-!
# Quantum Random Oracle Model (QROM): Oracle Algorithms and Subset Projections

This module builds the foundational Quantum Random Oracle Model (QROM) layer on top of
`CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery` and
`CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary`: sequential unitary quantum
oracle algorithms and subset query-magnitude projections with one-step oracle disturbance bounds.

**Model scope:** `QuantumOracleAlg` models purely unitary sequential single-query oracle algorithms
`U_q O_H ⋯ U_1 O_H U_0 init` with a fixed query count `queries`, table-independent linear
isometries `unitary`, and a single final measurement after `U_q` (no intermediate measurements,
parallel query rounds, or quantum advice).

## Main definitions

* `Cslib.Crypto.QROM.QuantumOracleAlg`, `Cslib.Crypto.QROM.QuantumOracleAlg.runAt`,
  `Cslib.Crypto.QROM.QuantumOracleAlg.run`: sequential `q`-query unitary quantum oracle algorithm
  structure and execution.
* `Cslib.Crypto.QROM.setQueryProj`, `Cslib.Crypto.QROM.complQueryProj`: orthogonal projections onto
  query indices inside and outside a subset `S : Finset ι`.
* `Cslib.Crypto.QROM.pushState`: zero-padded basis pushforward along an injection `f : α → β`.

## Main results

* `Cslib.Crypto.QROM.valueOracle_addStep_ket`: basis-state action of `valueOracle addStep`.
* `Cslib.Crypto.QROM.norm_sq_setQueryProj`,
  `Cslib.Crypto.QROM.norm_sq_setQueryProj_add_complQueryProj`,
  `Cslib.Crypto.QROM.valueOracle_complQueryProj_eq`,
  `Cslib.Crypto.QROM.norm_valueOracle_sub_le_of_agree_compl`: Parseval identities, complement
  invariance, and sharp one-step oracle disturbance `‖O_G ψ - O_H ψ‖ ≤ 2 * ‖P_S ψ‖`.
* `Cslib.Crypto.QROM.piLpCongrLeft_pushState`, `Cslib.Crypto.QROM.measureProb_pushState`,
  `Cslib.Crypto.QROM.norm_pushState`: permutation transport, Born-probability preservation, and
  norm preservation for `pushState`.

## References

* [A. Ambainis, M. Hamburg, D. Unruh,
  *Quantum Security Proofs Using Semi-classical Oracles*][AHU2019],
  CRYPTO 2019 (`ePrint 2018/904`).
* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani,
  *Strengths and Weaknesses of Quantum Computing*][BBBV1997],
  SIAM J. Comput. 26(5):1510–1523, 1997.
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib.Quantum

/-! ### Quantum oracle algorithms -/

/-- A sequential `queries`-query unitary quantum oracle algorithm over query domain `ι`, response
register `V`, and workspace `W`, acting on `ValueState ι V W = EuclideanSpace ℂ (ι × V × W)`
without intermediate measurements or parallel query rounds. -/
structure QuantumOracleAlg (ι V W : Type*) [Fintype ι] [Fintype V] [Fintype W] where
  /-- Number of sequential coherent oracle queries made by the algorithm. -/
  queries : ℕ
  /-- Initial quantum state before `unitary 0`. -/
  init : ValueState ι V W
  /-- Inter-query table-independent linear isometries `U_0, ..., U_q`. -/
  unitary : ℕ → (ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)

/-- Execute a `QuantumOracleAlg` for `t` queries against a fixed oracle table `H : ι → α`. -/
@[expose] noncomputable def QuantumOracleAlg.runAt {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) : ValueState ι V W :=
  runValue step A.unitary A.init H t

/-- Final state of `A` after all `A.queries` oracle calls to `H`. -/
@[expose] noncomputable def QuantumOracleAlg.run {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) : ValueState ι V W :=
  A.runAt step H A.queries

/-- Executing a `QuantumOracleAlg` preserves norms. -/
theorem QuantumOracleAlg.norm_runAt {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) :
    ‖A.runAt step H t‖ = ‖A.init‖ :=
  norm_runValue step A.unitary A.init H t

/-- Final state norm equals initial state norm. -/
theorem QuantumOracleAlg.norm_run {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) :
    ‖A.run step H‖ = ‖A.init‖ :=
  A.norm_runAt step H A.queries

/-- Action of `valueOracle addStep H` on a computational basis state `ket (i₀, v₀, w₀)`. -/
theorem valueOracle_addStep_ket {ι V W : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    [AddGroup V] (H : ι → V) (i₀ : ι) (v₀ : V) (w₀ : W) :
    valueOracle addStep H (ket (i₀, v₀, w₀)) = ket (i₀, v₀ + H i₀, w₀) := by
  ext ⟨i, v, w⟩
  by_cases hi : i = i₀ <;>
    simp [valueOracle_apply, addStep_apply, ket_apply, hi, sub_eq_iff_eq_add]

/-! ### Subset query-magnitude projections and disturbance bounds -/

section SubsetProjections

variable {ι V W α : Type*} [DecidableEq ι]

/-- Orthogonal projection of `ψ : ValueState ι V W` onto query indices `i ∈ S`. -/
@[expose] noncomputable def setQueryProj (S : Finset ι) :
    ValueState ι V W →ₗ[ℂ] ValueState ι V W :=
  projOutcomes (fun p : ι × V × W => p.1 ∈ S)

/-- Orthogonal projection of `ψ : ValueState ι V W` onto query indices `i ∉ S`. -/
@[expose] noncomputable def complQueryProj (S : Finset ι) :
    ValueState ι V W →ₗ[ℂ] ValueState ι V W :=
  projOutcomes (fun p : ι × V × W => p.1 ∉ S)

/-- Coordinate evaluation of `setQueryProj S`. -/
@[simp] theorem setQueryProj_apply (S : Finset ι) (ψ : ValueState ι V W) (p : ι × V × W) :
    (setQueryProj S ψ).ofLp p = if p.1 ∈ S then ψ.ofLp p else 0 :=
  rfl

/-- Coordinate evaluation of `complQueryProj S`. -/
@[simp] theorem complQueryProj_apply (S : Finset ι) (ψ : ValueState ι V W) (p : ι × V × W) :
    (complQueryProj S ψ).ofLp p = if p.1 ∉ S then ψ.ofLp p else 0 :=
  rfl

/-- `setQueryProj S` and `complQueryProj S` form a complementary decomposition of the identity. -/
theorem setQueryProj_add_complQueryProj (S : Finset ι) (ψ : ValueState ι V W) :
    setQueryProj S ψ + complQueryProj S ψ = ψ :=
  projOutcomes_add_projOutcomes_not (fun p : ι × V × W => p.1 ∈ S) ψ

variable [Fintype ι] [Fintype V] [Fintype W]

/-- The squared norm of `setQueryProj S ψ` is the sum of squared query-slice norms on `S`. -/
theorem norm_sq_setQueryProj (S : Finset ι) (ψ : ValueState ι V W) :
    ‖setQueryProj S ψ‖ ^ 2 = ∑ i ∈ S, ‖querySlice i ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ← sum_subset (subset_univ S)]
  · exact sum_congr rfl fun i hi => by simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hi]
  · exact fun i _ hi => by simp [hi]

/-- The squared norm of `setQueryProj S ψ` equals the measurement probability of querying `S`. -/
theorem norm_sq_setQueryProj_eq_measureProb (S : Finset ι) (ψ : ValueState ι V W) :
    ‖setQueryProj S ψ‖ ^ 2 = measureProb ψ (univ.filter fun p : ι × V × W => p.1 ∈ S) :=
  norm_projOutcomes_sq (fun p : ι × V × W => p.1 ∈ S) ψ

/-- Pythagorean decomposition of `‖ψ‖²` into `setQueryProj S ψ` and `complQueryProj S ψ`. -/
theorem norm_sq_setQueryProj_add_complQueryProj (S : Finset ι) (ψ : ValueState ι V W) :
    ‖setQueryProj S ψ‖ ^ 2 + ‖complQueryProj S ψ‖ ^ 2 = ‖ψ‖ ^ 2 :=
  norm_projOutcomes_sq_add_not (fun p : ι × V × W => p.1 ∈ S) ψ

/-- If `G` and `H` agree outside `S`, then `O_G` and `O_H` agree identically on
`complQueryProj S`. -/
theorem valueOracle_complQueryProj_eq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (ψ : ValueState ι V W) :
    valueOracle step G (complQueryProj S ψ) = valueOracle step H (complQueryProj S ψ) := by
  ext ⟨i, v, w⟩
  by_cases hi : i ∈ S
  · simp [valueOracle_apply, hi, show (WithLp.toLp 2 fun _ : V => (0 : ℂ)) = 0 from rfl]
  · simp only [valueOracle_apply, hagree i hi]

/-- **Sharp one-step oracle disturbance on a subset `S`**: if `G` and `H` agree outside `S`, then
`‖O_G ψ - O_H ψ‖ ≤ 2 * ‖setQueryProj S ψ‖`. -/
theorem norm_valueOracle_sub_le_of_agree_compl
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (ψ : ValueState ι V W) :
    ‖valueOracle step G ψ - valueOracle step H ψ‖ ≤ 2 * ‖setQueryProj S ψ‖ := by
  conv_lhs =>
    rw [← setQueryProj_add_complQueryProj S ψ, map_add, map_add,
      valueOracle_complQueryProj_eq step hagree ψ, add_sub_add_right_eq_sub]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [(valueOracle step G).norm_map, (valueOracle step H).norm_map, two_mul]

end SubsetProjections

/-! ### Basis-embedding state pushforward -/

section PushState

/-- Zero-padded basis pushforward of a quantum state `ψ : EuclideanSpace ℂ α` along `f : α → β`. -/
@[expose] noncomputable def pushState {α β : Type*} (f : α → β) (ψ : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β :=
  WithLp.toLp 2 (Function.extend f ψ.ofLp 0)

/-- Coordinate evaluation of `pushState f ψ` on the image of an injection `f`. -/
theorem pushState_apply_eq {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (ψ : EuclideanSpace ℂ α) (a : α) :
    (pushState f ψ).ofLp (f a) = ψ.ofLp a :=
  hf.extend_apply ψ.ofLp 0 a

/-- Coordinate evaluation of `pushState f ψ` outside the image of `f`. -/
theorem pushState_apply_of_not_mem {α β : Type*} {f : α → β}
    (ψ : EuclideanSpace ℂ α) {b : β} (hb : ∀ a, f a ≠ b) :
    (pushState f ψ).ofLp b = 0 :=
  Function.extend_apply' ψ.ofLp (0 : β → ℂ) b (fun ⟨a, ha⟩ => hb a ha)

/-- Permuting coordinates via `piLpCongrLeft` composes with `pushState`. -/
theorem piLpCongrLeft_pushState {α β γ : Type*} [Fintype β] [Fintype γ]
    (φ : β ≃ γ) {f : α → β} (hf : Function.Injective f) (ψ : EuclideanSpace ℂ α) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ φ (pushState f ψ) = pushState (φ ∘ f) ψ := by
  ext c
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  by_cases hc : ∃ a, φ (f a) = c
  · obtain ⟨a, rfl⟩ := hc
    rw [Equiv.symm_apply_apply, pushState_apply_eq hf]
    exact (pushState_apply_eq (φ.injective.comp hf) ψ a).symm
  · rw [pushState_apply_of_not_mem _ fun a h => hc ⟨a, by rw [h, Equiv.apply_symm_apply]⟩,
      pushState_apply_of_not_mem (f := φ ∘ f) _ fun a h => hc ⟨a, h⟩]

/-- Born probability under an injective `pushState f` equals the pullback Born probability
on `α`. -/
theorem measureProb_pushState {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (ψ : EuclideanSpace ℂ α)
    (P : β → Prop) [DecidablePred P] :
    measureProb (pushState f ψ) (univ.filter P) =
      measureProb ψ (univ.filter fun a => P (f a)) := by
  classical
  rw [measureProb, measureProb, sum_filter, sum_filter,
    ← sum_subset (subset_univ (univ.image f)), sum_image fun _ _ _ _ h => hf h]
  · exact sum_congr rfl fun a _ => by rw [pushState_apply_eq hf]
  · exact fun b _ hb => by
      simp [pushState_apply_of_not_mem ψ fun a ha => hb (mem_image.mpr ⟨a, mem_univ _, ha⟩)]

/-- Injecting a state via `pushState` preserves its norm. -/
theorem norm_pushState {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (ψ : EuclideanSpace ℂ α) :
    ‖pushState f ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simpa only [filter_true, measureProb_univ] using measureProb_pushState hf ψ (fun _ => True)

end PushState

end Cslib.Crypto.QROM
