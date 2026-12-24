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

/-!
# Measure-and-Reprogram Lemma in the Quantum Random Oracle Model

This module formalizes the **Measure-and-Reprogram** bound of Don, Fehr, Majenz, and Schaffner
([DFMS2019], CRYPTO 2019; `arXiv:1902.07556v4`, Sections 2.2-2.3 and 3.4) in the sequential unitary
`QuantumOracleAlg` model (`CslibFrontier/Crypto/Quantum/QROM/QuantumOracle.lean`) over any finite
query domain `ι`, response register `V`, workspace `W`, and nonempty finite oracle alphabet `α`:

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
  ([DFMS2019], `arXiv:1902.07556v4`, Section 2.2, Lemma 1, printed/PDF pp. 6–7, and Section 2.3,
  Theorem 2 and Footnote 13, printed/PDF p. 7).
* `Cslib.Crypto.QROM.dfms19_fiat_shamir_soundness`: non-adaptive single-round Fiat–Shamir QROM
  false-statement soundness corollary for subnormalized `‖A.init‖ ≤ 1`.

## References

* [J. Don, S. Fehr, C. Majenz, C. Schaffner,
  *Security of the Fiat-Shamir Transformation in the Quantum Random-Oracle Model*][DFMS2019],
  CRYPTO 2019, LNCS 11693, pp. 356-383 (verified in `arXiv:1902.07556v4`, Section 2.2, Lemma 1,
  printed/PDF pp. 6-7, Section 2.3, Theorem 2 and Footnote 13, printed/PDF p. 7, Section 3.3,
  Theorem 8, printed/PDF pp. 9-10, and Section 3.4, Corollary 13, printed/PDF p. 11; Footnote 13
  credits Don, Fehr, and Majenz, `[DFM20]` / IACR ePrint 2020/282, for removing the additive error
  term).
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
  | succ k ih => rw [runFrom, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, ih]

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
  have hstep (ψ : ValueState ι V W) : valueOracle step H' ψ = valueOracle step H ψ +
      valueOracle step H' (setQueryProj {x₀} ψ) - valueOracle step H (setQueryProj {x₀} ψ) :=
    eq_sub_of_add_eq <| by
      have hH (K : ι → α) := (congrArg (valueOracle step K)
        (setQueryProj_add_complQueryProj {x₀} ψ).symm).trans (map_add _ _ _)
      rw [hH H', hH H, valueOracle_complQueryProj_eq step fun i hi =>
        Function.update_of_ne (mt mem_singleton.mpr hi) _ _]
      abel
  induction k with
  | zero => simp only [QuantumOracleAlg.runAt, runValue, range_zero, sum_empty, add_zero, sub_zero]
  | succ k ih =>
    have hsum (f : ℕ → ValueState ι V W) : A.unitary (k + 1) (valueOracle step H'
        (∑ t ∈ range k, runFrom step A H' (t + 1) (k - (t + 1)) (f t))) =
        ∑ t ∈ range k, runFrom step A H' (t + 1) (k + 1 - (t + 1)) (f t) := by
      simp only [map_sum]
      exact sum_congr rfl fun t ht => by
        have := mem_range.mp ht
        rw [show k + 1 - (t + 1) = k - (t + 1) + 1 by omega, runFrom,
          show t + 1 + (k - (t + 1)) + 1 = k + 1 by omega]
    change A.unitary (k + 1) (valueOracle step H' (A.runAt step H' k)) = _
    rw [ih, map_sub, map_add, hstep, map_sub, map_add, map_sub, map_add, hsum, hsum,
      sum_range_succ, sum_range_succ]
    simp only [Nat.sub_self, runFrom_zero, QuantumOracleAlg.runAt, runValue]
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
    0 ≤ mrSimProb step A outX outZ pred H Θ x₀ :=
  mul_nonneg (by positivity) (add_nonneg (add_nonneg (measureProb_nonneg _ _)
    (sum_nonneg fun _ _ => measureProb_nonneg _ _)) (sum_nonneg fun _ _ => measureProb_nonneg _ _))

/-- **Pointwise DFMS19 Bound**: for every `H`, `x₀`, and `Θ`, the acceptance probability of
`A` with `H` reprogrammed at `x₀` to `Θ` is at most `(2 * A.queries + 1)²` times
`mrSimProb step A outX outZ pred H Θ x₀`. -/
theorem dfms19_pointwise_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (x₀ : ι) (Θ : α) :
    measureProb (A.run step (Function.update H x₀ Θ)) (mrAcc outX outZ pred x₀ Θ) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * mrSimProb step A outX outZ pred H Θ x₀ := by
  let R := restrictOutcomes (mrAcc outX outZ pred x₀ Θ)
  let b : Unit ⊕ (Fin A.queries ⊕ Fin A.queries) → ℝ := Sum.elim (fun _ => ‖R (A.run step H)‖)
    (Sum.elim (fun t => ‖R (mrBranchBefore step A H x₀ Θ t)‖)
      (fun t => ‖R (mrBranchAfter step A H x₀ Θ t)‖))
  have hsplit (g : ℝ → ℝ) : ∑ i, g (b i) = g ‖R (A.run step H)‖ +
      ∑ t ∈ range A.queries, g ‖R (mrBranchBefore step A H x₀ Θ t)‖ +
      ∑ t ∈ range A.queries, g ‖R (mrBranchAfter step A H x₀ Θ t)‖ := by
    simp only [b, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, add_assoc]
    rw [Fin.sum_univ_eq_sum_range (fun t => g ‖R (mrBranchBefore step A H x₀ Θ t)‖),
      Fin.sum_univ_eq_sum_range (fun t => g ‖R (mrBranchAfter step A H x₀ Θ t)‖)]
  rw [← norm_restrictOutcomes_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (by
    rw [hsplit (fun x => x), dfms19_telescope step A H x₀ Θ, map_sub, map_add, map_sum, map_sum]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl (norm_sum_le _ _))) (norm_sum_le _ _))) 2).trans <|
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := b)).trans_eq ?_
  simp only [card_univ, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, ← two_mul,
    add_comm 1, hsplit (· ^ 2), norm_restrictOutcomes_sq, R, mrSimProb, ← mul_assoc]
  rw [sq, mul_inv_cancel_right₀ (by positivity)]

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
  exact sum_congr rfl fun x₀ _ => congrArg (measureProb ψ) <| Finset.ext fun p => by
    simp only [mrAcc, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hp, hx⟩ => ⟨hx, hx ▸ hp⟩, fun ⟨hx, hp⟩ => ⟨hx.symm ▸ hp, hx⟩⟩

/-- **DFMS19 Measure-and-Reprogram Bound ([DFMS2019], `arXiv:1902.07556v4`, Section 2.2, Lemma 1,
printed/PDF pp. 6–7, and Section 2.3, Theorem 2 and Footnote 13, printed/PDF p. 7)**:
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
  simp only [measureProb_filter_pred_eq_sum, Finset.mul_expect, mul_sum]
  rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
  refine sum_le_sum fun x₀ _ => ?_
  rw [← Fintype.expect_expect_update (fun H =>
    measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀))) x₀, Fintype.expect_prod_type]
  exact expect_le_expect fun H _ => expect_le_expect fun Θ _ => by
    simpa only [Function.update_self] using dfms19_pointwise_le step A outX outZ pred H x₀ Θ

omit [Fintype α] in
private noncomputable def dfms19Weight
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (H : ι → α) (x₀ : ι) : ℝ :=
  ((2 * A.queries + 1 : ℕ) : ℝ)⁻¹ *
    (measureProb (A.run step H) (univ.filter fun p => outX p = x₀) +
      2 * ∑ t ∈ range A.queries, ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2)

omit [Fintype α] in
private theorem dfms19Weight_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (H : ι → α) (x₀ : ι) :
    0 ≤ dfms19Weight step A outX H x₀ :=
  mul_nonneg (by positivity) (add_nonneg (measureProb_nonneg _ _)
    (mul_nonneg zero_le_two (sum_nonneg fun _ _ => sq_nonneg _)))

omit [Fintype α] in
private theorem dfms19Weight_sum_eq_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (H : ι → α) :
    ∑ x₀ : ι, dfms19Weight step A outX H x₀ = ‖A.init‖ ^ 2 := by
  simp only [dfms19Weight, ← mul_sum, sum_add_distrib]
  rw [show ∑ x₀ : ι, measureProb (A.run step H) (univ.filter fun p => outX p = x₀) = ‖A.init‖ ^ 2
    by simpa only [mrAcc, and_true, filter_true, measureProb_univ, A.norm_run] using
      (measureProb_filter_pred_eq_sum (A.run step H) outX (fun _ => ()) (fun _ _ _ => true) H).symm,
    sum_comm]
  simp_rw [norm_sq_setQueryProj, sum_singleton, sum_sq_norm_querySlice, A.norm_runAt,
    sum_const, card_range, nsmul_eq_mul]
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity)]
  push_cast
  ring

omit [Fintype α] in
private theorem dfms19_mrSimProb_le_bad_mul_weight
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (Θ : α) (x₀ : ι)
    [Decidable (∃ z : Z, pred x₀ Θ z = true)] :
    mrSimProb step A outX outZ pred H Θ x₀ ≤
      (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0) * dfms19Weight step A outX H x₀ := by
  by_cases h : ∃ z : Z, pred x₀ Θ z = true
  · simp only [h, ↓reduceIte, one_mul, mrSimProb, dfms19Weight, add_assoc, two_mul]
    have hbr (K : ι → α) := sum_le_sum (s := range A.queries) fun t _ => (measureProb_mono
        (runFrom step A (Function.update H x₀ Θ) (t + 1) (A.queries - (t + 1)) (A.unitary (t + 1)
          (valueOracle step K (setQueryProj {x₀} (A.runAt step H t)))))
        (subset_univ (mrAcc outX outZ pred x₀ Θ))).trans_eq (by rw [measureProb_univ, norm_runFrom,
          LinearIsometry.norm_map, LinearIsometryEquiv.norm_map])
    exact mul_le_mul_of_nonneg_left (add_le_add
      (measureProb_mono _ fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩)
      (add_le_add (hbr _) (hbr _))) (by positivity)
  · simp only [h, ↓reduceIte, zero_mul, mrSimProb,
      (eq_empty_iff_forall_notMem (s := mrAcc outX outZ pred x₀ Θ)).mpr fun p hp =>
        h ⟨outZ p, (mem_filter.mp hp).2.2⟩,
      measureProb, sum_empty, sum_const_zero, add_zero, mul_zero, le_rfl]

omit [Fintype α] in
/-- The summed Measure-and-Reprogram branch average over all `x₀ : ι` is at most `‖A.init‖²`. -/
theorem sum_mrSimProb_le_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (Θ : α) :
    ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ ≤ ‖A.init‖ ^ 2 := by
  classical
  exact (sum_le_sum fun x₀ _ =>
    (dfms19_mrSimProb_le_bad_mul_weight step A outX outZ pred H Θ x₀).trans
      (mul_le_of_le_one_left (dfms19Weight_nonneg step A outX H x₀)
        (by split_ifs <;> [exact le_rfl; exact zero_le_one]))).trans_eq
    (dfms19Weight_sum_eq_norm_sq step A outX H)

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
  refine (dfms19_measure_and_reprogram step A outX outZ pred).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Fintype.expect_prod_type]
  refine (expect_le_expect fun H _ => ?_).trans_eq (Fintype.expect_const ε)
  rw [Finset.expect_sum_comm]
  exact ((sum_le_sum fun x₀ _ => ((expect_le_expect fun Θ _ =>
    dfms19_mrSimProb_le_bad_mul_weight step A outX outZ pred H Θ x₀).trans_eq
      (Finset.expect_mul ..).symm).trans (mul_le_mul_of_nonneg_right (hsound x₀)
        (dfms19Weight_nonneg ..))).trans_eq (by rw [← mul_sum, dfms19Weight_sum_eq_norm_sq])).trans
    (mul_le_of_le_one_right hε (pow_le_one₀ (norm_nonneg _) hinit))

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
