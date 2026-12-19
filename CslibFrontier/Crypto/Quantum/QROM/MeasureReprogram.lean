/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.QuantumOracle
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measure-and-Reprogram Lemma in the Quantum Random Oracle Model

This module formalizes the **Measure-and-Reprogram** bound of Don, Fehr, Majenz, and Schaffner
([DFMS2019], CRYPTO 2019, locator not verified) in the sequential unitary `QuantumOracleAlg` model
(`CslibFrontier/Crypto/Quantum/QROM/QuantumOracle.lean`) over any finite query domain `ι`,
response register `V`, workspace `W`, and nonempty finite oracle alphabet `α`:

1. **Suffix execution (`runFrom`)** and **single-query reprogramming branches (`mrBranchBefore`,
   `mrBranchAfter`)**: execute the remaining oracle steps after projecting onto `{x₀}` at query `t`,
   reprogramming either before or after query `t`.
2. **Exact telescoping identity (`dfms19_telescope_runAt`, `dfms19_telescope`)**: decomposes
   `A.run step (Function.update H x₀ Θ)` as `A.run step H` plus the `q` reprogram-before-`t`
   branches minus the `q` reprogram-after-`t` branches via `valueOracle_complQueryProj_eq`.
3. **Algebraic measure-and-reprogram branch average (`mrSimProb`) and pointwise bound
   (`dfms19_pointwise_le`)**: bounds `Pr[A^{H'} ∈ mrAcc x₀ Θ]` by `(2q + 1)² * mrSimProb ... H Θ x₀`
   via the triangle inequality and Cauchy–Schwarz across the `2q + 1` simulation branches.
4. **Measure-and-reprogram expectation bound (`dfms19_measure_and_reprogram`)**: using coordinate
   resampling (`Fintype.expect_expect_update`), bounds the expected real-QROM winning probability
   by `(2q + 1)²` times the expected algebraic branch average summed over `x₀ : ι`.
5. **Single-round Fiat–Shamir soundness corollary (`dfms19_fiat_shamir_soundness`)**: proves
   **non-adaptive false-statement soundness** `(2q + 1)² * ε` from statistical challenge soundness
   `∀ x₀, Pr_Θ[∃ z, pred x₀ Θ z = true] ≤ ε` (not adaptive multi-round online extraction).

**Model scope:** Inherits the purely unitary sequential single-query oracle model of
`QuantumOracleAlg` (no parallel query rounds, intermediate measurements, or quantum advice), with
a single final classical readout `(outX, outZ)` after query `A.queries`. The quantity `mrSimProb`
is formalized as an algebraic average of branch acceptance probabilities across the `2q + 1`
reprogramming branches rather than a packaged two-stage interactive quantum simulator.

## Main definitions

* `Cslib.Crypto.QROM.runFrom`: suffix execution of `k` oracle steps from query index `t`.
* `Cslib.Crypto.QROM.mrAcc`: acceptance outcomes matching readout `x₀` and predicate `pred x₀ Θ`.
* `Cslib.Crypto.QROM.mrBranchBefore`, `Cslib.Crypto.QROM.mrBranchAfter`: the two single-query
  measurement-and-reprogramming branches at step `t`.
* `Cslib.Crypto.QROM.mrSimProb`: algebraic average of acceptance probabilities over the `2q + 1`
  reprogramming branches.

## Main results

* `Cslib.Crypto.QROM.dfms19_telescope_runAt`, `Cslib.Crypto.QROM.dfms19_telescope`: exact
  state-vector telescoping identity for single-point oracle reprogramming.
* `Cslib.Crypto.QROM.dfms19_pointwise_le`: pointwise `(2q + 1)²` Cauchy–Schwarz bound on the
  reprogrammed oracle execution.
* `Cslib.Crypto.QROM.sum_mrSimProb_le_norm_sq`: upper bound `∑ x₀, mrSimProb ... ≤ ‖A.init‖²`.
* `Cslib.Crypto.QROM.dfms19_measure_and_reprogram`: expected measure-and-reprogram bound
  ([DFMS2019], locator not verified).
* `Cslib.Crypto.QROM.dfms19_fiat_shamir_soundness`: non-adaptive single-round Fiat–Shamir QROM
  false-statement soundness corollary for subnormalized `‖A.init‖ ≤ 1`.

## References

* [J. Don, S. Fehr, C. Majenz, C. Schaffner,
  *Security of the Fiat–Shamir Transformation in the Quantum Random-Oracle Model*][DFMS2019],
  CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Suffix execution (`runFrom`) -/

section RunFrom

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Execute `k` oracle steps of `A` against oracle `H` starting from query index `t`, applying
`A.unitary (t + 1) ∘ O_H`, ..., `A.unitary (t + k) ∘ O_H` to the intermediate state `ψ`. -/
@[expose] noncomputable def runFrom
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) :
    ℕ → ValueState ι V W → ValueState ι V W
  | 0, ψ => ψ
  | k + 1, ψ => A.unitary (t + k + 1) (valueOracle step H (runFrom step A H t k ψ))

/-- Executing zero suffix steps returns the input state unchanged. -/
@[simp] theorem runFrom_zero
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) (ψ : ValueState ι V W) :
    runFrom step A H t 0 ψ = ψ :=
  rfl

/-- `runFrom` preserves Euclidean norms. -/
theorem norm_runFrom
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t k : ℕ) (ψ : ValueState ι V W) :
    ‖runFrom step A H t k ψ‖ = ‖ψ‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runFrom, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, ih]

end RunFrom

/-! ### Measure-and-Reprogram Branches and Exact Telescoping Identity -/

section Telescope

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Reprogram-before-`t` simulator branch: runs `A` against `H` up to query `t`, projects onto
query `x₀`, answers query `t` with the reprogrammed oracle `Function.update H x₀ Θ`, and runs the
remaining suffix against `Function.update H x₀ Θ`. -/
@[expose] noncomputable def mrBranchBefore
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) (t : ℕ) :
    ValueState ι V W :=
  runFrom step A (Function.update H x₀ Θ) (t + 1) (A.queries - (t + 1))
    (A.unitary (t + 1)
      (valueOracle step (Function.update H x₀ Θ) (setQueryProj {x₀} (A.runAt step H t))))

/-- Reprogram-after-`t` simulator branch: runs `A` against `H` up to query `t`, projects onto
query `x₀`, answers query `t` with `H`, and runs the remaining suffix against
`Function.update H x₀ Θ`. -/
@[expose] noncomputable def mrBranchAfter
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) (t : ℕ) :
    ValueState ι V W :=
  runFrom step A (Function.update H x₀ Θ) (t + 1) (A.queries - (t + 1))
    (A.unitary (t + 1)
      (valueOracle step H (setQueryProj {x₀} (A.runAt step H t))))

/-- **Step-`k` DFMS19 Telescoping Identity**: decomposes `A.runAt step (Function.update H x₀ Θ) k`
into `A.runAt step H k` plus the difference of the `k` reprogram-before and reprogram-after
projection branches on `{x₀}`. -/
theorem dfms19_telescope_runAt
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) (k : ℕ) :
    A.runAt step (Function.update H x₀ Θ) k =
      A.runAt step H k +
        ∑ t ∈ range k,
          runFrom step A (Function.update H x₀ Θ) (t + 1) (k - (t + 1))
            (A.unitary (t + 1) (valueOracle step (Function.update H x₀ Θ)
              (setQueryProj {x₀} (A.runAt step H t)))) -
        ∑ t ∈ range k,
          runFrom step A (Function.update H x₀ Θ) (t + 1) (k - (t + 1))
            (A.unitary (t + 1) (valueOracle step H
              (setQueryProj {x₀} (A.runAt step H t)))) := by
  let H' := Function.update H x₀ Θ
  let B : ℕ → ValueState ι V W := fun t =>
    A.unitary (t + 1) (valueOracle step H' (setQueryProj {x₀} (A.runAt step H t)))
  let C : ℕ → ValueState ι V W := fun t =>
    A.unitary (t + 1) (valueOracle step H (setQueryProj {x₀} (A.runAt step H t)))
  have hagree : ∀ i ∉ ({x₀} : Finset ι), H' i = H i :=
    fun i hi => Function.update_of_ne (by simpa only [mem_singleton] using hi) _ _
  change A.runAt step H' k =
    A.runAt step H k +
      ∑ t ∈ range k, runFrom step A H' (t + 1) (k - (t + 1)) (B t) -
      ∑ t ∈ range k, runFrom step A H' (t + 1) (k - (t + 1)) (C t)
  induction k with
  | zero =>
    simp only [QuantumOracleAlg.runAt, runValue, range_zero, sum_empty, add_zero, sub_zero]
  | succ k ih =>
    have hstep :
        A.unitary (k + 1) (valueOracle step H' (A.runAt step H k)) =
          A.runAt step H (k + 1) + (B k - C k) := by
      have hdiff : valueOracle step H' (A.runAt step H k) - valueOracle step H (A.runAt step H k) =
          valueOracle step H' (setQueryProj {x₀} (A.runAt step H k)) -
            valueOracle step H (setQueryProj {x₀} (A.runAt step H k)) := by
        conv_lhs =>
          rw [← setQueryProj_add_complQueryProj {x₀} (A.runAt step H k), map_add, map_add,
            valueOracle_complQueryProj_eq step hagree]
        abel
      have hsub := congrArg (A.unitary (k + 1)) hdiff
      rw [map_sub, map_sub] at hsub
      exact eq_add_of_sub_eq' hsub
    have hsum_step (f : ℕ → ValueState ι V W) :
        A.unitary (k + 1) (valueOracle step H'
            (∑ t ∈ range k, runFrom step A H' (t + 1) (k - (t + 1)) (f t))) =
          ∑ t ∈ range k, runFrom step A H' (t + 1) (k + 1 - (t + 1)) (f t) := by
      rw [map_sum, map_sum]
      refine sum_congr rfl fun t ht => ?_
      have hlt : t < k := mem_range.mp ht
      rw [show k + 1 - (t + 1) = k - (t + 1) + 1 by omega, runFrom,
        show t + 1 + (k - (t + 1)) + 1 = k + 1 by omega]
    change A.unitary (k + 1) (valueOracle step H' (A.runAt step H' k)) = _
    rw [ih, map_sub, map_add, map_sub, map_add, hstep, hsum_step B, hsum_step C,
      sum_range_succ, sum_range_succ]
    simp only [Nat.sub_self, runFrom_zero]
    abel

/-- **Exact DFMS19 Telescoping Identity**: rewriting the reprogrammed execution
`A.run step (Function.update H x₀ Θ)` in terms of `A.run step H` and the `2 * A.queries`
query-projection branches (`mrBranchBefore`, `mrBranchAfter`) on `{x₀}`. -/
theorem dfms19_telescope
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) :
    A.run step (Function.update H x₀ Θ) =
      A.run step H +
        ∑ t ∈ range A.queries, mrBranchBefore step A H x₀ Θ t -
        ∑ t ∈ range A.queries, mrBranchAfter step A H x₀ Θ t :=
  dfms19_telescope_runAt step A H x₀ Θ A.queries

end Telescope

/-! ### Algebraic Measure-and-Reprogram Branch Average and Pointwise Bound -/

section Simulator

variable {ι V W α Z : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Output acceptance event conditioned on reading out `x₀ : ι` via `outX` and satisfying
`pred x₀ Θ (outZ p) = true`. -/
@[expose] def mrAcc
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (x₀ : ι) (Θ : α) : Finset (ι × V × W) :=
  univ.filter fun p => outX p = x₀ ∧ pred x₀ Θ (outZ p) = true

/-- Algebraic measure-and-reprogram branch average `mrSimProb` at readout `x₀` and reprogrammed
value `Θ`: uniform average of `measureProb · (mrAcc outX outZ pred x₀ Θ)` across the
`2 * A.queries + 1` branches (`A.run step H` plus `mrBranchBefore` and `mrBranchAfter` for each
`t ∈ range A.queries`). This is an algebraic branch average rather than a packaged two-stage
interactive quantum simulator. -/
@[expose] noncomputable def mrSimProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (Θ : α) (x₀ : ι) : ℝ :=
  ((2 * A.queries + 1 : ℕ) : ℝ)⁻¹ *
    (measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ) +
      ∑ t ∈ range A.queries,
        measureProb (mrBranchBefore step A H x₀ Θ t) (mrAcc outX outZ pred x₀ Θ) +
      ∑ t ∈ range A.queries,
        measureProb (mrBranchAfter step A H x₀ Θ t) (mrAcc outX outZ pred x₀ Θ))

/-- `mrSimProb` is always nonnegative. -/
theorem mrSimProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (Θ : α) (x₀ : ι) :
    0 ≤ mrSimProb step A outX outZ pred H Θ x₀ := by
  unfold mrSimProb
  refine mul_nonneg (by positivity) ?_
  refine add_nonneg (add_nonneg (measureProb_nonneg _ _) ?_) ?_ <;>
    exact sum_nonneg fun _ _ => measureProb_nonneg _ _

private theorem dfms19_norm_restrict_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) (acc : Finset (ι × V × W)) :
    ‖restrictOutcomes acc (A.run step (Function.update H x₀ Θ))‖ ≤
      ‖restrictOutcomes acc (A.run step H)‖ +
        ∑ t ∈ range A.queries, ‖restrictOutcomes acc (mrBranchBefore step A H x₀ Θ t)‖ +
        ∑ t ∈ range A.queries, ‖restrictOutcomes acc (mrBranchAfter step A H x₀ Θ t)‖ := by
  rw [dfms19_telescope step A H x₀ Θ, map_sub, map_add, map_sum, map_sum]
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans ?_) (norm_sum_le _ _)
  exact add_le_add le_rfl (norm_sum_le _ _)

/-- **Pointwise DFMS19 Bound**: for every `H`, `x₀`, and `Θ`, the acceptance probability of
`A` with `H` reprogrammed at `x₀` to `Θ` is at most `(2 * A.queries + 1)²` times
`mrSimProb step A outX outZ pred H Θ x₀`. -/
theorem dfms19_pointwise_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (x₀ : ι) (Θ : α) :
    measureProb (A.run step (Function.update H x₀ Θ)) (mrAcc outX outZ pred x₀ Θ) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * mrSimProb step A outX outZ pred H Θ x₀ := by
  let q := A.queries
  let acc := mrAcc outX outZ pred x₀ Θ
  let R := restrictOutcomes acc
  let b : Unit ⊕ (Fin q ⊕ Fin q) → ℝ := fun
    | Sum.inl () => ‖R (A.run step H)‖
    | Sum.inr (Sum.inl t) => ‖R (mrBranchBefore step A H x₀ Θ (t : ℕ))‖
    | Sum.inr (Sum.inr t) => ‖R (mrBranchAfter step A H x₀ Θ (t : ℕ))‖
  have htri : ‖R (A.run step (Function.update H x₀ Θ))‖ ≤ ∑ i, b i := by
    have hsum_b :
        ∑ i, b i =
          ‖R (A.run step H)‖ +
            ∑ t ∈ range q, ‖R (mrBranchBefore step A H x₀ Θ t)‖ +
            ∑ t ∈ range q, ‖R (mrBranchAfter step A H x₀ Θ t)‖ := by
      simp only [b, Fintype.sum_sum_type, Fintype.sum_unique]
      rw [Fin.sum_univ_eq_sum_range (fun t => ‖R (mrBranchBefore step A H x₀ Θ t)‖) q,
        Fin.sum_univ_eq_sum_range (fun t => ‖R (mrBranchAfter step A H x₀ Θ t)‖) q, add_assoc]
    exact hsum_b ▸ dfms19_norm_restrict_le step A H x₀ Θ acc
  have hcard : (univ : Finset (Unit ⊕ (Fin q ⊕ Fin q))).card = 2 * q + 1 := by
    simp only [card_univ, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    ring
  have hsq_b :
      ∑ i, b i ^ 2 =
        measureProb (A.run step H) acc +
          ∑ t ∈ range q, measureProb (mrBranchBefore step A H x₀ Θ t) acc +
          ∑ t ∈ range q, measureProb (mrBranchAfter step A H x₀ Θ t) acc := by
    simp only [b, Fintype.sum_sum_type, Fintype.sum_unique]
    rw [Fin.sum_univ_eq_sum_range (fun t => ‖R (mrBranchBefore step A H x₀ Θ t)‖ ^ 2) q,
      Fin.sum_univ_eq_sum_range (fun t => ‖R (mrBranchAfter step A H x₀ Θ t)‖ ^ 2) q]
    simp only [norm_restrictOutcomes_sq, R, add_assoc]
  have hmul_sim :
      ((2 * q + 1 : ℕ) : ℝ) * mrSimProb step A outX outZ pred H Θ x₀ = ∑ i, b i ^ 2 := by
    rw [hsq_b, mrSimProb, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc
    measureProb (A.run step (Function.update H x₀ Θ)) acc
        = ‖R (A.run step (Function.update H x₀ Θ))‖ ^ 2 := (norm_restrictOutcomes_sq acc _).symm
    _ ≤ (∑ i, b i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ ((2 * q + 1 : ℕ) : ℝ) * ∑ i, b i ^ 2 := by
      simpa only [hcard] using sq_sum_le_card_mul_sum_sq (s := univ) (f := b)
    _ = ((2 * q + 1 : ℕ) : ℝ) ^ 2 * mrSimProb step A outX outZ pred H Θ x₀ := by
      rw [← hmul_sim, sq, mul_assoc]

end Simulator

/-! ### Expected Measure-and-Reprogram Bound and Non-Adaptive Fiat–Shamir Soundness -/

section MainTheorems

variable {ι V W α Z : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype α] [DecidableEq ι]

omit [Fintype α] in
/-- Decompose the acceptance probability of an `H`-dependent predicate by the output index
`x₀ = outX p` into the sum of `mrAcc` probabilities. -/
theorem measureProb_filter_pred_eq_sum
    (ψ : ValueState ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) :
    measureProb ψ (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) =
      ∑ x₀ : ι, measureProb ψ (mrAcc outX outZ pred x₀ (H x₀)) := by
  rw [measureProb, ← Finset.sum_fiberwise _ outX]
  refine sum_congr rfl fun x₀ _ => congrArg (measureProb ψ) ?_
  ext p
  simp only [mrAcc, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hp, hx⟩ => ⟨hx, hx ▸ hp⟩, fun ⟨hx, hp⟩ => ⟨hx.symm ▸ hp, hx⟩⟩

/-- **DFMS19 Measure-and-Reprogram Bound ([DFMS2019], locator not verified)**:
for any `q`-query quantum oracle algorithm `A`, output readouts `outX`, `outZ`, and classical
predicate `pred` over a nonempty finite oracle alphabet `α`, the expected acceptance probability
over a uniformly random oracle `H : ι → α` is at most `(2q + 1)²` times the expected sum over
`x₀ : ι` of the algebraic branch average `mrSimProb step A outX outZ pred H Θ x₀` for uniform
`(H, Θ) : (ι → α) × α`. -/
theorem dfms19_measure_and_reprogram [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) :
    (𝔼 H : ι → α,
      measureProb (A.run step H)
        (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
        (𝔼 hΘ : (ι → α) × α, ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀) := by
  simp_rw [measureProb_filter_pred_eq_sum]
  rw [Finset.expect_sum_comm]
  calc
    ∑ x₀ : ι, 𝔼 H : ι → α, measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀))
        = ∑ x₀ : ι, 𝔼 hΘ : (ι → α) × α,
            measureProb (A.run step (Function.update hΘ.1 x₀ hΘ.2))
              (mrAcc outX outZ pred x₀ hΘ.2) := by
          refine sum_congr rfl fun x₀ _ => ?_
          rw [← Fintype.expect_expect_update (fun H =>
            measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀))) x₀,
            Fintype.expect_prod_type]
          simp only [Function.update_self]
    _ ≤ ∑ x₀ : ι, 𝔼 hΘ : (ι → α) × α,
          ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
            mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀ :=
      sum_le_sum fun x₀ _ => expect_le_expect fun hΘ _ =>
        dfms19_pointwise_le step A outX outZ pred hΘ.1 x₀ hΘ.2
    _ = ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
          (𝔼 hΘ : (ι → α) × α, ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀) := by
      rw [← Finset.expect_sum_comm]
      simp_rw [← mul_sum, ← Finset.mul_expect]

omit [Fintype α] in
private noncomputable def dfms19Weight
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (H : ι → α) (x₀ : ι) : ℝ :=
  ((2 * A.queries + 1 : ℕ) : ℝ)⁻¹ *
    (measureProb (A.run step H) (univ.filter fun p => outX p = x₀) +
      2 * ∑ t ∈ range A.queries, ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2)

omit [Fintype α] in
private theorem dfms19Weight_sum_eq_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (H : ι → α) :
    ∑ x₀ : ι, dfms19Weight step A outX H x₀ = ‖A.init‖ ^ 2 := by
  have hrun : ∑ x₀ : ι, measureProb (A.run step H) (univ.filter fun p => outX p = x₀) =
      ‖A.init‖ ^ 2 := by
    simpa only [mrAcc, and_true, filter_true, measureProb_univ, A.norm_run] using
      (measureProb_filter_pred_eq_sum (A.run step H) outX (fun _ => ()) (fun _ _ _ => true) H).symm
  simp only [dfms19Weight, ← mul_sum, sum_add_distrib, hrun]
  rw [sum_comm]
  simp_rw [norm_sq_setQueryProj, sum_singleton, sum_sq_norm_querySlice, A.norm_runAt,
    sum_const, card_range, nsmul_eq_mul]
  have hcast : ‖A.init‖ ^ 2 + 2 * ((A.queries : ℝ) * ‖A.init‖ ^ 2) =
      ((2 * A.queries + 1 : ℕ) : ℝ) * ‖A.init‖ ^ 2 := by
    push_cast
    ring
  rw [hcast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

omit [Fintype α] in
private theorem dfms19_mrSimProb_le_bad_mul_weight
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (Θ : α) (x₀ : ι)
    [Decidable (∃ z : Z, pred x₀ Θ z = true)] :
    mrSimProb step A outX outZ pred H Θ x₀ ≤
      (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0) * dfms19Weight step A outX H x₀ := by
  by_cases h : ∃ z : Z, pred x₀ Θ z = true
  · simp only [h, ↓reduceIte, one_mul, mrSimProb, dfms19Weight]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbranch (f : ℕ → ValueState ι V W)
        (hn : ∀ t, ‖f t‖ = ‖setQueryProj {x₀} (A.runAt step H t)‖) :
        ∑ t ∈ range A.queries, measureProb (f t) (mrAcc outX outZ pred x₀ Θ) ≤
          ∑ t ∈ range A.queries, ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2 :=
      sum_le_sum fun t _ => (measureProb_mono _ (subset_univ _)).trans_eq (by
        rw [measureProb_univ, hn t])
    rw [add_assoc, two_mul]
    refine add_le_add (measureProb_mono _ fun p hp => by
      simp only [mrAcc, mem_filter, mem_univ, true_and] at hp ⊢
      exact hp.1) (add_le_add
        (hbranch _ fun _ => by
          simp only [mrBranchBefore, norm_runFrom, LinearIsometry.norm_map,
            LinearIsometryEquiv.norm_map])
        (hbranch _ fun _ => by
          simp only [mrBranchAfter, norm_runFrom, LinearIsometry.norm_map,
            LinearIsometryEquiv.norm_map]))
  · have hempty : mrAcc outX outZ pred x₀ Θ = ∅ := by
      ext p
      simp only [mrAcc, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      exact fun _ hp => h ⟨outZ p, hp⟩
    simp only [h, ↓reduceIte, zero_mul, mrSimProb, hempty, measureProb, sum_empty, sum_const_zero,
      add_zero, mul_zero, le_rfl]

omit [Fintype α] in
/-- The summed Measure-and-Reprogram branch average over all `x₀ : ι` is at most `‖A.init‖²`. -/
theorem sum_mrSimProb_le_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (Θ : α) :
    ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ ≤ ‖A.init‖ ^ 2 := by
  classical
  calc
    ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀
        ≤ ∑ x₀ : ι, dfms19Weight step A outX H x₀ :=
      sum_le_sum fun x₀ _ =>
        (dfms19_mrSimProb_le_bad_mul_weight step A outX outZ pred H Θ x₀).trans
          (mul_le_of_le_one_left
            (by
              unfold dfms19Weight
              exact mul_nonneg (by positivity) (add_nonneg (measureProb_nonneg _ _)
                (mul_nonneg zero_le_two (sum_nonneg fun _ _ => sq_nonneg _))))
            (by split_ifs <;> [exact le_rfl; exact zero_le_one]))
    _ = ‖A.init‖ ^ 2 := dfms19Weight_sum_eq_norm_sq step A outX H

/-- **Single-Round Fiat–Shamir QROM Soundness Corollary**:
for any `q`-query quantum algorithm `A` with subnormalized initial state (`‖A.init‖ ≤ 1`) over a
nonempty finite oracle alphabet `α`, if the classical predicate `pred` satisfies statistical
challenge soundness `∀ x₀ : ι, (𝔼 Θ : α, (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤ ε`
with `0 ≤ ε`, then `Pr_H[pred (outX p) (H (outX p)) (outZ p) = true] ≤ (2q + 1)² * ε`.

This theorem establishes **non-adaptive false-statement soundness** from challenge soundness
(e.g., bounding the cheating probability on a false statement in a single-round Fiat–Shamir
protocol where `x₀` is the first message, `H(x₀)` is the challenge, and `z` is the response); it
does not provide adaptive multi-round online witness extraction. -/
theorem dfms19_fiat_shamir_soundness [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) [∀ x₀ Θ, Decidable (∃ z : Z, pred x₀ Θ z = true)]
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsound : ∀ x₀ : ι,
      (𝔼 Θ : α, (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤ ε) :
    (𝔼 H : ι → α,
      measureProb (A.run step H)
        (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * ε := by
  have hsim_bound (H : ι → α) :
      (𝔼 Θ : α, ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀) ≤ ε := by
    have hw_nn (x₀ : ι) : 0 ≤ dfms19Weight step A outX H x₀ := by
      unfold dfms19Weight
      exact mul_nonneg (by positivity) (add_nonneg (measureProb_nonneg _ _)
        (mul_nonneg zero_le_two (sum_nonneg fun _ _ => sq_nonneg _)))
    calc
      (𝔼 Θ : α, ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀)
          = ∑ x₀ : ι, 𝔼 Θ : α, mrSimProb step A outX outZ pred H Θ x₀ :=
        Finset.expect_sum_comm _ _ _
      _ ≤ ∑ x₀ : ι, 𝔼 Θ : α,
            ((if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0) *
              dfms19Weight step A outX H x₀) :=
        sum_le_sum fun x₀ _ => expect_le_expect fun Θ _ =>
          dfms19_mrSimProb_le_bad_mul_weight step A outX outZ pred H Θ x₀
      _ = ∑ x₀ : ι,
            (𝔼 Θ : α, (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0)) *
              dfms19Weight step A outX H x₀ :=
        sum_congr rfl fun x₀ _ => by rw [Finset.expect_mul]
      _ ≤ ∑ x₀ : ι, ε * dfms19Weight step A outX H x₀ :=
        sum_le_sum fun x₀ _ => mul_le_mul_of_nonneg_right (hsound x₀) (hw_nn x₀)
      _ = ε * ‖A.init‖ ^ 2 := by rw [← mul_sum, dfms19Weight_sum_eq_norm_sq step A outX H]
      _ ≤ ε := mul_le_of_le_one_right hε (pow_le_one₀ (norm_nonneg _) hinit)
  refine (dfms19_measure_and_reprogram step A outX outZ pred).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Fintype.expect_prod_type]
  exact (expect_le_expect fun H _ => hsim_bound H).trans (by rw [Fintype.expect_const])

end MainTheorems

/-! ### Non-Degenerate Finite Witnesses -/

section Witness

-- Zero-query boundary witness: at `q = 0`, `(2q + 1)² = 1` and `LHS = RHS` identically.
private example (H : Fin 2 → Fin 2) (x₀ : Fin 2) (Θ : Fin 2) :
    let A : QuantumOracleAlg (Fin 2) (Fin 2) Unit :=
      { queries := 0, init := ket ((0 : Fin 2), (0 : Fin 2), ())
        unitary := fun _ => LinearIsometry.id }
    ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 = 1 ∧
      measureProb (A.run addStep (Function.update H x₀ Θ))
          (mrAcc Prod.fst (fun _ => ()) (fun _ y _ => decide (y = 1)) x₀ Θ) =
        ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
          mrSimProb addStep A Prod.fst (fun _ => ()) (fun _ y _ => decide (y = 1)) H Θ x₀ := by
  simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, mrSimProb, range_zero,
    sum_empty, add_zero, mul_zero, zero_add, Nat.cast_one, one_pow, inv_one, one_mul, and_self]

-- Concrete 1-query `addStep` non-vacuity witness on `ι = Fin 2`, `α = Fin 16`:
-- challenge soundness `ε = 1 / 16`, real acceptance `1 / 16 > 0`, DFMS19 bound `9 / 16 < 1`.
private example :
    ∃ (A : QuantumOracleAlg (Fin 2) (Fin 16) Unit)
      (outX : Fin 2 × Fin 16 × Unit → Fin 2)
      (outZ : Fin 2 × Fin 16 × Unit → Fin 16)
      (pred : Fin 2 → Fin 16 → Fin 16 → Bool),
      A.queries = 1 ∧ ‖A.init‖ = 1 ∧
        (∀ x₀ : Fin 2,
          (𝔼 Θ : Fin 16, (if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤
            (1 : ℝ) / 16) ∧
        0 < (𝔼 H : Fin 2 → Fin 16,
          measureProb (A.run addStep H)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) ∧
        (𝔼 H : Fin 2 → Fin 16,
          measureProb (A.run addStep H)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) ≤
          ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 16) ∧
        ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 16) < 1 := by
  let A : QuantumOracleAlg (Fin 2) (Fin 16) Unit :=
    { queries := 1
      init := ket ((0 : Fin 2), (0 : Fin 16), ())
      unitary := fun _ => LinearIsometry.id }
  let outX : Fin 2 × Fin 16 × Unit → Fin 2 := Prod.fst
  let outZ : Fin 2 × Fin 16 × Unit → Fin 16 := fun (_, v, _) => v
  let pred : Fin 2 → Fin 16 → Fin 16 → Bool := fun _ θ z => decide (z = 0 ∧ θ = 0)
  have hsound : ∀ x₀ : Fin 2,
      (𝔼 Θ : Fin 16, (if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤
        (1 : ℝ) / 16 := by
    intro x₀
    have hsimp (Θ : Fin 16) :
        (if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0) =
          if Θ = 0 then (1 : ℝ) else 0 := by
      have hiff : (∃ z : Fin 16, pred x₀ Θ z = true) ↔ Θ = 0 := by
        simp only [pred, decide_eq_true_eq, exists_and_right, exists_eq, true_and]
      simp only [hiff]
    simp_rw [hsimp, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_ofNat, le_refl]
  have hlhs_eq :
      (𝔼 H : Fin 2 → Fin 16,
        measureProb (A.run addStep H)
          (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) =
        (1 : ℝ) / 16 := by
    have hpt (H : Fin 2 → Fin 16) :
        measureProb (A.run addStep H)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) =
          if H 0 = 0 then (1 : ℝ) else 0 := by
      have hrun : A.run addStep H = ket ((0 : Fin 2), H 0, ()) := by
        change A.runAt addStep H 1 = _
        simp only [QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
          valueOracle_addStep_ket, zero_add]
      rw [hrun, measureProb_ket]
      simp only [outX, outZ, pred, mem_filter, mem_univ, true_and, decide_eq_true_eq, and_self]
    simp_rw [hpt, Fin.expect_univ_cons, Fin.cons_zero, Fintype.expect_const,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_ofNat]
  have hbound := dfms19_fiat_shamir_soundness addStep A (norm_ket _).le outX outZ pred
    (ε := (1 : ℝ) / 16) (by norm_num) hsound
  refine ⟨A, outX, outZ, pred, rfl, norm_ket _, hsound, ?_, hbound, ?_⟩
  · rw [hlhs_eq]
    norm_num
  · norm_num [A]

end Witness

end Cslib.Crypto.QROM
