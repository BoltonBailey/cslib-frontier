/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.O2H
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Tactic.Positivity

/-!
# Online, Reply-Only-Adaptive Two-Stage and Multi-Proof QROM Reprogramming

This module formalizes `q₂`-independent online, non-query-adaptive two-stage and reply-only-adaptive
multi-proof Quantum Random Oracle Model (QROM) reprogramming bounds building on
`CslibFrontier.Crypto.Quantum.QROM.O2H` (motivated by Grilo, Hövelmanns, Hülsing, and Majenz,
*Tight Adaptive Reprogramming in the QROM*, ASIACRYPT 2021, together with the O2H and Fiat-Shamir
reprogramming techniques of [AHU2019], locator not verified, and [DFMS2019], `arXiv:1902.07556v4`,
Sections 2.2–2.3 and 3.3, printed/PDF pp. 5–8 and 9–10):

1. **Coherent stage execution (`runStage`) and association-list reprogramming (`reprogList`)**:
   runs a `QuantumOracleAlg` from an arbitrary incoming coherent state `ψ` (ignoring `A.init`) and
   composes key-value oracle updates with disjoint-key commutativity.
2. **`q₂`-independent online, non-query-adaptive two-stage QROM reprogramming
   (`qrom_twoStage_reprog_pointwise`, `qrom_twoStage_reprog_le`,
   `qrom_twoStage_salted_reprog_le`)**: switching a first-stage `q₁`-query quantum algorithm from
   `H` to an arbitrary reprogrammed oracle `H' ω` (fixed independently of any mid-circuit
   measurement of `A₁`'s queries to `H`, and agreeing outside a target set `S ω` of marginal hit
   probability `≤ δ`) before an arbitrary second-stage quantum algorithm `A₂^{H' ω}` shifts
   acceptance probability by at most `2 * q₁ * √δ`, independent of `A₂`'s query count. Note that
   this is the standard-O2H bound linear in `q₁` (valid for arbitrary fixed-`H` reprogramming
   `H' ω`), as distinct from Grilo et al.'s `√q₁` bound for uniform fresh reprogrammed outputs with
   a classically measured adaptive query prefix.
3. **Exact multi-point coordinate resampling (`expect_reprog_fin_swap`,
   `twoPhase_expect_resample`)**: resamples `m` distinct oracle inputs and two-phase `(1 + m)`-query
   salted round-tagged inputs (`FinMRQuery`) uniformly over `H : ι → α`.
4. **Sequential `Qp`-proof online, reply-only-adaptive QROM Fiat-Shamir reprogramming
   (`evalMultiReal_salt_hiding_le`, `evalMultiErase_eq_sim`, `qrom_multiProof_fs_reprog_le`)**:
   for any `Qp`-proof reply-only-adaptive coherent quantum adversary (`MultiStageQromAdv`, where
   each prover request `req` adapts only to prior classical `Option Prf` replies and never to
   mid-circuit measurements of prior QROM queries; in particular `req` is constant at `Qp = 1`)
   with total query budget `Qro`, switching from the real `Qp`-proof QROM game to the
   online-reprogrammed, abort-erasing hybrid shifts acceptance by at most
   `Qp * (Qp - 1) / |Salt| + 2 * Qp * Qro / √|Salt|` (independent of `m`), and exact HVZK
   substitutes any matching continuation-form simulator (`evalMultiErase_eq_sim`).

**Model scope:** Inherits the sequential unitary single-query `QuantumOracleAlg` model from
`CslibFrontier/Crypto/Quantum/QROM/QuantumOracle.lean` (no parallel query rounds, intermediate
measurements, or quantum advice), passing coherent quantum states between stages via `runStage`
(which ignores `A.init` and starts from the incoming coherent state `ψ`). Neither `(ν, π, S, H')`
in `qrom_twoStage_reprog_le` / `(π, H')` in `qrom_twoStage_salted_reprog_le` nor the prover request
`req` in `MultiStageQromAdv` depends on an intermediate quantum measurement of prior QROM queries
(`req` adapts only to classical proof replies from earlier stages, and is constant at `Qp = 1`).
Multi-proof reprogramming covers salted two-phase `(1 + m)`-query specifications
(`QromTwoPhaseSpec`) whose abort predicate is independent of the fresh salt.

## Main definitions

* `Cslib.Crypto.QROM.runStage`: coherent execution of a `QuantumOracleAlg` from an incoming state
  `ψ`, ignoring `A.init`.
* `Cslib.Crypto.QROM.reprogList`: oracle reprogramming along a list of `(input, output)` entries.
* `Cslib.Crypto.QROM.FinMRQuery`, `Cslib.Crypto.QROM.embSaltOf`: finite salt- and round-tagged
  query domain and partial salt projection on an embedded image.
* `Cslib.Crypto.QROM.twoPhaseRealEval`, `Cslib.Crypto.QROM.twoPhaseEntries`: evaluation and
  oracle-entry list of a salted two-phase `(1 + m)`-query Fiat-Shamir attempt.
* `Cslib.Crypto.QROM.QromTwoPhaseSpec`, `Cslib.Crypto.QROM.MultiStageQromAdv`,
  `Cslib.Crypto.QROM.MultiStageQueryBounded`: prover specification, sequential `k`-proof
  reply-only-adaptive coherent adversary (requests depend only on prior classical replies, not
  mid-circuit measurements of prior QROM queries; constant `req` at `k = 1`), and total
  superposition query budget.
* `Cslib.Crypto.QROM.evalMultiReal`, `Cslib.Crypto.QROM.evalMultiErase`,
  `Cslib.Crypto.QROM.evalMultiSim`: real, abort-erasing online-reprogrammed, and simulated
  `k`-proof QROM games.

## Main results

* `Cslib.Crypto.QROM.expect_norm_runStage_sub_le_of_salt`: expected `2 * q / √|Salt|` state
  disturbance for reprogramming confined to a random salt fiber.
* `Cslib.Crypto.QROM.qrom_twoStage_reprog_pointwise`,
  `Cslib.Crypto.QROM.qrom_twoStage_reprog_le`,
  `Cslib.Crypto.QROM.qrom_twoStage_salted_reprog_le`: `q₂`-independent online, non-query-adaptive
  two-stage QROM reprogramming bounds.
* `Cslib.Crypto.QROM.expect_reprog_fin_swap`, `Cslib.Crypto.QROM.twoPhase_expect_resample`:
  exact multi-point and salted two-phase coordinate-resampling identities.
* `Cslib.Crypto.QROM.evalMultiReal_salt_hiding_le`: multi-stage QROM salt-hiding bound on
  `evalMultiReal` for reply-only-adaptive adversaries.
* `Cslib.Crypto.QROM.evalMultiErase_eq_sim`: exact continuation-form HVZK substitution.
* `Cslib.Crypto.QROM.qrom_multiProof_fs_reprog_le`: sequential `Qp`-proof online,
  reply-only-adaptive QROM reprogramming bound `Qp * (Qp - 1) / |Salt| + 2 * Qp * Qro / √|Salt|`
  (non-query-adaptive; constant `req` at `Qp = 1`).

## References

* A. Grilo, K. Hövelmanns, A. Hülsing, and C. Majenz,
  *Tight Adaptive Reprogramming in the QROM*, ASIACRYPT 2021.
* [J. Don, S. Fehr, C. Majenz, and C. Schaffner,
  *Security of the Fiat–Shamir Transformation in the Quantum Random-Oracle Model*][DFMS2019],
  CRYPTO 2019, LNCS 11693, pp. 356–383 (verified in `arXiv:1902.07556v4`, Section 2.2, Lemma 1,
  printed/PDF pp. 6–7, Section 2.3, Theorem 2 and Footnote 13, printed/PDF p. 7, and Section 3.3,
  Theorem 8, printed/PDF pp. 9–10).
* [A. Ambainis, M. Hamburg, and D. Unruh,
  *Quantum Security Proofs Using Semi-classical Oracles*][AHU2019],
  CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Coherent Stage Execution and List Reprogramming -/

section Stage

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Execute `A` on an incoming coherent quantum state `ψ` against oracle `H`, ignoring `A.init`
(using only `A.queries` and `A.unitary`). -/
@[expose] noncomputable def runStage
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (ψ : ValueState ι V W) : ValueState ι V W :=
  runValue step A.unitary ψ H A.queries

/-- Running `runStage` from `A.init` equals `A.run`. -/
@[simp] theorem runStage_init
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) :
    runStage step A H A.init = A.run step H :=
  rfl

/-- `runStage` preserves Euclidean norm. -/
theorem norm_runStage (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (ψ : ValueState ι V W) :
    ‖runStage step A H ψ‖ = ‖ψ‖ :=
  norm_runValue step A.unitary ψ H A.queries

private theorem runValue_sub (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (H : ι → α)
    (ψ φ : ValueState ι V W) :
    ∀ k, runValue step U (ψ - φ) H k = runValue step U ψ H k - runValue step U φ H k
  | 0 => map_sub (U 0) ψ φ
  | k + 1 => by rw [runValue, runValue, runValue, runValue_sub step U H ψ φ k, map_sub, map_sub]

/-- `runStage` distributes over subtraction of quantum states. -/
theorem runStage_sub (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (ψ φ : ValueState ι V W) :
    runStage step A H (ψ - φ) = runStage step A H ψ - runStage step A H φ :=
  runValue_sub step A.unitary H ψ φ A.queries

/-- `runStage` preserves pairwise Euclidean distance between coherent states. -/
theorem norm_runStage_sub (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (ψ φ : ValueState ι V W) :
    ‖runStage step A H ψ - runStage step A H φ‖ = ‖ψ - φ‖ := by
  rw [← runStage_sub, norm_runStage]

end Stage

section ReprogList

variable {ι α : Type*} [DecidableEq ι]

/-- Reprogram oracle `H` along association list `es` (earlier entries take precedence). -/
@[expose] def reprogList (H : ι → α) : List (ι × α) → (ι → α)
  | [] => H
  | (k, v) :: tl => Function.update (reprogList H tl) k v

/-- `reprogList` over `es₁ ++ es₂` applies `es₂` first, then `es₁`. -/
theorem reprogList_append (H : ι → α) (es₁ es₂ : List (ι × α)) :
    reprogList H (es₁ ++ es₂) = reprogList (reprogList H es₂) es₁ :=
  match es₁ with
  | [] => rfl
  | (_, _) :: _ => by rw [List.cons_append, reprogList, reprogList, reprogList_append]

/-- Outside the keys of `es`, `reprogList H es` agrees with `H`. -/
theorem reprogList_of_not_mem (H : ι → α) (es : List (ι × α)) {i : ι}
    (h : ∀ e ∈ es, e.1 ≠ i) : reprogList H es i = H i :=
  match es with
  | [] => rfl
  | (k, _) :: tl => (Function.update_of_ne (h (k, _) List.mem_cons_self).symm _ _).trans
      (reprogList_of_not_mem H tl fun e he => h e (List.mem_cons_of_mem _ he))

/-- Pointwise congruence of `reprogList` in the base oracle. -/
theorem reprogList_congr_at {G H : ι → α} (es : List (ι × α)) {i : ι} (hi : G i = H i) :
    reprogList G es i = reprogList H es i :=
  match es with
  | [] => hi
  | (k, _) :: tl => if hki : i = k then
      by rw [hki, reprogList, reprogList, Function.update_self, Function.update_self]
    else by rw [reprogList, reprogList, Function.update_of_ne hki, Function.update_of_ne hki,
      reprogList_congr_at tl hi]

/-- Reprogramming along two lists with disjoint key sets commutes. -/
theorem reprogList_comm_of_disjoint (H : ι → α) (es₁ es₂ : List (ι × α))
    (hdisj : ∀ e₁ ∈ es₁, ∀ e₂ ∈ es₂, e₁.1 ≠ e₂.1) :
    reprogList (reprogList H es₁) es₂ = reprogList (reprogList H es₂) es₁ := by
  funext i
  by_cases h1 : ∃ e₁ ∈ es₁, e₁.1 = i
  · obtain ⟨e₁, he₁, rfl⟩ := h1
    have h2 : ∀ e₂ ∈ es₂, e₂.1 ≠ e₁.1 := fun e₂ he₂ heq => hdisj e₁ he₁ e₂ he₂ heq.symm
    rw [reprogList_of_not_mem _ es₂ h2,
      reprogList_congr_at es₁ (reprogList_of_not_mem H es₂ h2).symm]
  · have h1' : ∀ e₁ ∈ es₁, e₁.1 ≠ i := fun e₁ he₁ heq => h1 ⟨e₁, he₁, heq⟩
    rw [reprogList_of_not_mem _ es₁ h1', reprogList_congr_at es₂ (reprogList_of_not_mem H es₁ h1')]

end ReprogList

/-! ### Two-Stage Online (Non-Query-Adaptive) QROM Reprogramming -/

private theorem abs_expect_sub_le_expect_abs {β : Type*} [Fintype β] (f g : β → ℝ) :
    |(𝔼 b : β, f b) - (𝔼 b : β, g b)| ≤ 𝔼 b : β, |f b - g b| := by
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

private theorem abs_expect_swap_le {β γ : Type*} [Fintype β] [Fintype γ] [Nonempty γ]
    (f g : β → γ → ℝ) {B : ℝ} (h : ∀ c, |(𝔼 b, f b c) - (𝔼 b, g b c)| ≤ B) :
    |(𝔼 b, 𝔼 c, f b c) - (𝔼 b, 𝔼 c, g b c)| ≤ B := by
  rw [Finset.expect_comm (f := f), Finset.expect_comm (f := g)]
  exact abs_expect_sub_le _ _ h

private def saltFiber {ι Salt : Type*} [Fintype ι] [DecidableEq Salt]
    (saltOf : ι → Option Salt) (s : Salt) : Finset ι :=
  univ.filter fun i => saltOf i = some s

private theorem saltFiber_marginal_le {ι Salt : Type*} [Fintype ι] [DecidableEq ι] [Fintype Salt]
    [Nonempty Salt] [DecidableEq Salt] (saltOf : ι → Option Salt) (i : ι) :
    (∑ s : Salt, if i ∈ saltFiber saltOf s then
        (Cslib.Probability.PMF.uniformOfFintype Salt s).toReal else 0) ≤
      (Fintype.card Salt : ℝ)⁻¹ := by
  simp only [saltFiber, mem_filter, mem_univ, true_and,
    Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  cases saltOf i with
  | none => simp only [reduceCtorEq, ↓reduceIte, sum_const_zero, inv_nonneg, Nat.cast_nonneg]
  | some s₀ => simp only [Option.some.injEq, sum_ite_eq, mem_univ, ↓reduceIte, le_rfl]

/-- Expected state-distance bound for `runStage` when `G s` agrees with `H` outside salt `s`. -/
theorem expect_norm_runStage_sub_le_of_salt
    {ι V W α Salt : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype Salt] [Nonempty Salt]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (saltOf : ι → Option Salt) (A : QuantumOracleAlg ι V W)
    (H : ι → α) (G : Salt → ι → α) (ψ : ValueState ι V W) (hψ : ‖ψ‖ = 1)
    (hagree : ∀ s i, saltOf i ≠ some s → G s i = H i) :
    (𝔼 s : Salt, ‖runStage step A (G s) ψ - runStage step A H ψ‖) ≤
      2 * (A.queries : ℝ) / Real.sqrt (Fintype.card Salt) := by
  classical
  let A' : QuantumOracleAlg ι V W := ⟨A.queries, ψ, A.unitary⟩
  exact ((expect_le_expect fun s _ => o2h_deterministic_norm step A' (S := saltFiber saltOf s)
      fun i hi => hagree s i fun heq => hi (mem_filter.mpr ⟨mem_univ i, heq⟩)).trans_eq
    (Finset.mul_expect univ _ _).symm).trans <| (mul_le_mul_of_nonneg_left
    ((Fintype.expect_sqrt_le_sqrt_expect _ fun _ => extractProb_nonneg ..).trans
      (Real.sqrt_le_sqrt <| by
        simpa only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, ← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using
          expected_extractProb_le_of_marginal step A' hψ H
            (Cslib.Probability.PMF.uniformOfFintype Salt) (saltFiber saltOf)
            (saltFiber_marginal_le saltOf))) (by positivity)).trans_eq <|
    by rw [Real.sqrt_inv, div_eq_mul_inv]

/-- **Pointwise online, non-query-adaptive two-stage coherent-state QROM reprogramming bound**:
for fixed `(H, H', S)` (independent of any mid-circuit measurement of `A₁`'s queries to `H`) with
`H'` agreeing with `H` outside `S`, switching `A₁` from `H` to `H'` before `A₂^{H'}` shifts
acceptance by `≤ 2 * q₁ * √extractProb`. -/
theorem qrom_twoStage_reprog_pointwise
    {ι V W α : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A₁ A₂ : QuantumOracleAlg ι V W) (hinit : ‖A₁.init‖ = 1)
    {H H' : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, H' i = H i) (acc : Finset (ι × V × W)) :
    |measureProb (runStage step A₂ H' (A₁.run step H)) acc -
      measureProb (runStage step A₂ H' (A₁.run step H')) acc| ≤
      2 * (A₁.queries : ℝ) * Real.sqrt (extractProb step A₁ H S) := by
  exact (abs_measureProb_sub_le_norm_sub ((norm_runStage ..).trans ((A₁.norm_run ..).trans hinit))
    ((norm_runStage ..).trans ((A₁.norm_run ..).trans hinit)) acc).trans <|
    (norm_runStage_sub ..).trans_le <|
      (norm_sub_rev ..).trans_le (o2h_deterministic_norm step A₁ hagree)

/-- **Online, non-query-adaptive two-stage `q₂`-independent QROM reprogramming bound
(`2 * q₁ * √δ`, independent of `q₂`)**: the reprogramming distribution `(ν, π, H', S)` is fixed
before `A₁` runs and cannot depend on mid-circuit measurements of `A₁`'s QROM queries to `H`.
Gives `|Pr[A₂^{H'}(A₁^H, π) ∈ acc] - Pr[A₂^{H'}(A₁^{H'}, π) ∈ acc]| ≤ 2 * q₁ * √δ` for arbitrary
`H' ω` agreeing with `H` outside `S ω` (linear in `q₁`, via standard O2H). -/
theorem qrom_twoStage_reprog_le
    {Ω Prf ι V W α : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A₁ : QuantumOracleAlg ι V W) (hinit : ‖A₁.init‖ = 1)
    (A₂ : Prf → QuantumOracleAlg ι V W) (acc : Prf → Finset (ι × V × W))
    (H : ι → α) (ν : PMF Ω) (π : Ω → Prf) (H' : Ω → ι → α) (S : Ω → Finset ι)
    (hagree : ∀ ω ∈ ν.support, ∀ i ∉ S ω, H' ω i = H i) {δ : ℝ}
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ) :
    |(∑ ω, (ν ω).toReal *
        measureProb (runStage step (A₂ (π ω)) (H' ω) (A₁.run step H)) (acc (π ω))) -
      (∑ ω, (ν ω).toReal *
        measureProb (runStage step (A₂ (π ω)) (H' ω) (A₁.run step (H' ω))) (acc (π ω)))| ≤
      2 * (A₁.queries : ℝ) * Real.sqrt δ :=
  (abs_sum_pmf_sub_le_mul_sqrt ν _ _ (fun ω => extractProb step A₁ H (S ω))
    (2 * (A₁.queries : ℝ)) (by positivity) (fun _ => extractProb_nonneg ..) fun ω hmem =>
      qrom_twoStage_reprog_pointwise step A₁ (A₂ (π ω)) hinit (hagree ω hmem) (acc (π ω))).trans <|
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (expected_extractProb_le_of_marginal step A₁ hinit H ν S hmarg)) (by positivity)

/-- **Online, non-query-adaptive salted two-stage `q₂`-independent QROM reprogramming bound**:
the reprogramming `(π, H')` depends only on the fresh salt `s` and cannot depend on mid-circuit
measurements of `A₁`'s QROM queries to `H`. Gives `≤ 2 * q₁ / √|Salt|` over any nonempty finite
salt domain `Salt` for any reprogramming confined to salt fiber `s`. -/
theorem qrom_twoStage_salted_reprog_le
    {Salt Prf ι V W α : Type*} [Fintype Salt] [Nonempty Salt] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (saltOf : ι → Option Salt)
    (A₁ : QuantumOracleAlg ι V W) (hinit : ‖A₁.init‖ = 1)
    (A₂ : Prf → QuantumOracleAlg ι V W) (acc : Prf → Finset (ι × V × W))
    (H : ι → α) (π : Salt → Prf) (H' : Salt → ι → α)
    (hagree : ∀ s i, saltOf i ≠ some s → H' s i = H i) :
    |(𝔼 s : Salt,
        measureProb (runStage step (A₂ (π s)) (H' s) (A₁.run step H)) (acc (π s))) -
      (𝔼 s : Salt,
        measureProb (runStage step (A₂ (π s)) (H' s) (A₁.run step (H' s))) (acc (π s)))| ≤
      2 * (A₁.queries : ℝ) / Real.sqrt (Fintype.card Salt) :=
  (abs_expect_sub_le_expect_abs _ _).trans ((expect_le_expect fun s _ =>
    (abs_measureProb_sub_le_norm_sub ((norm_runStage ..).trans ((A₁.norm_run ..).trans hinit))
      ((norm_runStage ..).trans ((A₁.norm_run ..).trans hinit)) (acc (π s))).trans_eq
      (by rw [norm_runStage_sub, norm_sub_rev, runStage_init, runStage_init])).trans
    (expect_norm_runStage_sub_le_of_salt step saltOf A₁ H H' A₁.init hinit hagree))

/-! ### Finite Round-Tagged Queries and Exact Multi-Point Coordinate Resampling -/

/-- Finite salt- and round-tagged query domain for `μ`-round QROM Fiat–Shamir protocols. -/
structure FinMRQuery (Salt Payload : Type*) (μ : ℕ) where
  /-- Per-attempt fresh salt. -/
  salt : Salt
  /-- Bounded domain-separating round index `r < μ`. -/
  round : Fin μ
  /-- Round payload. -/
  payload : Payload
  deriving DecidableEq

/-- `Fintype` instance on `FinMRQuery`. -/
instance instFintypeFinMRQuery {Salt Payload : Type*} {μ : ℕ}
    [Fintype Salt] [Fintype Payload] : Fintype (FinMRQuery Salt Payload μ) :=
  Fintype.ofEquiv (Salt × Fin μ × Payload)
    { toFun := fun ⟨s, r, pl⟩ => ⟨s, r, pl⟩
      invFun := fun q => (q.salt, q.round, q.payload)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun q => by cases q; rfl }

/-- Partial salt projection recovering `some q.salt` on the image of `emb : FinMRQuery ↪ ι`. -/
@[expose] noncomputable def embSaltOf {Salt Payload ι : Type*} {μ : ℕ}
    (emb : FinMRQuery Salt Payload μ ↪ ι) (i : ι) : Option Salt :=
  Function.extend emb (fun q => some q.salt) (fun _ => none) i

/-- `embSaltOf emb (emb q) = some q.salt`. -/
theorem embSaltOf_apply {Salt Payload ι : Type*} {μ : ℕ}
    (emb : FinMRQuery Salt Payload μ ↪ ι) (q : FinMRQuery Salt Payload μ) :
    embSaltOf emb (emb q) = some q.salt :=
  emb.injective.extend_apply (fun q => some q.salt) (fun _ => none) q

private theorem expect_update_swap {ι α M : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [AddCommMonoid M] [Module ℚ≥0 M] (x₀ : ι) (F : α → (ι → α) → M) :
    (𝔼 H : ι → α, F (H x₀) H) = 𝔼 v : α, 𝔼 H : ι → α, F v (Function.update H x₀ v) := by
  rw [← Fintype.expect_expect_update (fun H => F (H x₀) H) x₀, Finset.expect_comm]
  simp only [Function.update_self]

/-- Multi-point exact coordinate resampling for `m` pairwise distinct query points `qs`. -/
theorem expect_reprog_fin_swap {ι α M : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [AddCommMonoid M] [Module ℚ≥0 M] :
    ∀ (m : ℕ) (qs : Fin m → ι) (_ : Function.Injective qs) (F : (Fin m → α) → (ι → α) → M),
      (𝔼 H : ι → α, F (fun k => H (qs k)) H) =
        𝔼 cs : Fin m → α, 𝔼 H : ι → α, F cs (reprogList H (List.ofFn fun k => (qs k, cs k)))
  | 0, _, _, F => by
    simp only [List.ofFn_zero, reprogList, Fintype.expect_unique]
    exact Finset.expect_congr rfl fun H _ => congrArg (F · H) (funext fun k => k.elim0)
  | m + 1, qs, hinj, F => by
    rcases isEmpty_or_nonempty α with hE | _
    · have : IsEmpty (ι → α) := ⟨fun f => hE.false (f (qs 0))⟩
      have : IsEmpty (Fin (m + 1) → α) := ⟨fun f => hE.false (f 0)⟩
      simp only [Finset.univ_eq_empty, expect_empty]
    rw [Finset.expect_congr rfl fun H _ => congrArg (F · H) (funext fun k => Fin.cases rfl
        (fun _ => rfl) k : (fun k => H (qs k)) = Fin.cons (H (qs 0)) fun k => H (qs k.succ)),
      expect_update_swap (qs 0) fun c0 H => F (Fin.cons c0 fun k => H (qs k.succ)) H,
      Fin.expect_univ_cons]
    refine Finset.expect_congr rfl fun c0 _ => ?_
    simp_rw [fun (H : ι → α) (k : Fin m) =>
      Function.update_of_ne (fun h => Fin.succ_ne_zero k (hinj h)) c0 H]
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, reprogList] using
      expect_reprog_fin_swap m (fun k => qs k.succ) (fun _ _ h => Fin.succ_injective m (hinj h))
        (fun cs' H => F (Fin.cons c0 cs') (Function.update H (qs 0) c0))

/-- Evaluate a salted two-phase `(1 + m)`-query FS prover against oracle `H`. -/
@[expose] def twoPhaseRealEval {Salt Payload ι α Prf : Type*} {m : ℕ}
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) (H : ι → α) (s : Salt)
    (q1 : Payload) (mkQ2 : α → Fin m → Payload) (out : α → (Fin m → α) → Option Prf) :
    Option Prf :=
  let c1 := H (emb ⟨s, Fin.last m, q1⟩)
  out c1 (fun k => H (emb ⟨s, k.castSucc, mkQ2 c1 k⟩))

/-- The `m + 1` embedded `(key, value)` entries of a two-phase salted FS attempt. -/
@[expose] def twoPhaseEntries {Salt Payload ι α : Type*} {m : ℕ}
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) (s : Salt)
    (q1 : Payload) (mkQ2 : α → Fin m → Payload) (c1 : α) (cs : Fin m → α) : List (ι × α) :=
  (List.ofFn fun k : Fin m => (emb ⟨s, k.castSucc, mkQ2 c1 k⟩, cs k)) ++
    [(emb ⟨s, Fin.last m, q1⟩, c1)]

/-- Every entry in `twoPhaseEntries` lies in salt fiber `some s`. -/
theorem twoPhaseEntries_salt {Salt Payload ι α : Type*} {m : ℕ}
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) (s : Salt) (q1 : Payload)
    (mkQ2 : α → Fin m → Payload) (c1 : α) (cs : Fin m → α) {e : ι × α}
    (he : e ∈ twoPhaseEntries emb s q1 mkQ2 c1 cs) : embSaltOf emb e.1 = some s := by
  simp only [twoPhaseEntries, List.mem_append, List.mem_ofFn, List.mem_singleton] at he
  rcases he with ⟨_, rfl⟩ | rfl <;> exact embSaltOf_apply emb _

/-- `twoPhaseRealEval` depends only on oracle values inside salt fiber `some s`. -/
theorem twoPhaseRealEval_congr_of_salt {Salt Payload ι α Prf : Type*} {m : ℕ}
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) {G H : ι → α} (s : Salt)
    (h : ∀ i, embSaltOf emb i = some s → G i = H i) (q1 : Payload)
    (mkQ2 : α → Fin m → Payload) (out : α → (Fin m → α) → Option Prf) :
    twoPhaseRealEval emb G s q1 mkQ2 out = twoPhaseRealEval emb H s q1 mkQ2 out := by
  dsimp only [twoPhaseRealEval]
  rw [h _ (embSaltOf_apply emb _)]
  exact congrArg _ (funext fun k => h _ (embSaltOf_apply emb _))

/-- **Exact two-phase coordinate resampling** over uniform `H` with overlay `ePre` avoiding `s`. -/
theorem twoPhase_expect_resample {Salt Payload ι α Prf M : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype α] [AddCommMonoid M] [Module ℚ≥0 M]
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) (ePre : List (ι × α)) (s : Salt)
    (hfresh : ∀ e ∈ ePre, embSaltOf emb e.1 ≠ some s) (q1 : Payload)
    (mkQ2 : α → Fin m → Payload) (out : α → (Fin m → α) → Option Prf)
    (F : Option Prf → (ι → α) → M) :
    (𝔼 H : ι → α, F (twoPhaseRealEval emb (reprogList H ePre) s q1 mkQ2 out) H) =
      𝔼 c1 : α, 𝔼 cs : Fin m → α, 𝔼 H : ι → α,
        F (out c1 cs) (reprogList H (twoPhaseEntries emb s q1 mkQ2 c1 cs)) := by
  rcases isEmpty_or_nonempty α with hE | _
  · have : IsEmpty (ι → α) := ⟨fun f => hE.false (f (emb ⟨s, Fin.last m, q1⟩))⟩
    simp only [Finset.univ_eq_empty, expect_empty]
  refine (Finset.expect_congr rfl fun H _ => congrArg (F · H) <| twoPhaseRealEval_congr_of_salt
      emb s (fun _ hi => reprogList_of_not_mem H ePre fun e he heq => hfresh e he (heq ▸ hi))
      q1 mkQ2 out).trans <|
    (expect_update_swap (emb ⟨s, Fin.last m, q1⟩)
      (fun c1 H => F (out c1 fun k => H (emb ⟨s, k.castSucc, mkQ2 c1 k⟩)) H)).trans <|
    Finset.expect_congr rfl fun c1 _ => ?_
  have hne (k : Fin m) : emb ⟨s, k.castSucc, mkQ2 c1 k⟩ ≠ emb ⟨s, Fin.last m, q1⟩ := fun h =>
    Fin.castSucc_ne_last k (congrArg FinMRQuery.round (emb.injective h))
  simp_rw [fun (H : ι → α) (k : Fin m) => Function.update_of_ne (hne k) c1 H]
  refine (expect_reprog_fin_swap m _ (fun _ _ h => Fin.castSucc_injective m
      (congrArg FinMRQuery.round (emb.injective h)))
    (fun cs H => F (out c1 cs) (Function.update H (emb ⟨s, Fin.last m, q1⟩) c1))).trans <|
    Finset.expect_congr rfl fun cs _ => Finset.expect_congr rfl fun H _ => congrArg _ <| by
      simpa only [twoPhaseEntries, reprogList_append, reprogList] using
        reprogList_comm_of_disjoint H _ [(emb ⟨s, Fin.last m, q1⟩, c1)] fun _ he₁ _ he₂ =>
          let ⟨k, hk⟩ := List.mem_ofFn.mp he₁
          hk ▸ List.mem_singleton.mp he₂ ▸ hne k

/-! ### Sequential `Qp`-Proof Online, Reply-Only-Adaptive QROM Fiat-Shamir Reprogramming -/

/-- Salted two-phase `(1 + m)`-query FS prover specification whose abort decision depends on
`(r, c1, cs)` (independent of the fresh salt `s`), attaching `s` on non-abort. -/
structure QromTwoPhaseSpec (Salt Payload α Prf : Type*) (m : ℕ) (Rand : Type*) where
  /-- Move-1 payload from prover randomness `r`. -/
  q1 : Rand → Payload
  /-- Move-3 payload for trial `k : Fin m`. -/
  mkQ2 : Rand → α → Fin m → Payload
  /-- Optional proof builder (`none` = abort; `some mkP` yields `mkP s` for salt `s`). -/
  out : Rand → α → (Fin m → α) → Option (Salt → Prf)

universe u₁ u₂ u₃ u₄ u₅ in
/-- Sequential `k`-proof online, reply-only-adaptive coherent quantum oracle adversary issuing proof
requests of type `Req`. Prover requests `req` and subsequent stages depend only on prior classical
`Option Prf` replies and never on mid-circuit measurements of prior QROM queries (in particular,
`req` is constant at `k = 1`, and each stage runs via `runStage` ignoring `stageAlg.init`). -/
inductive MultiStageQromAdv (ι : Type u₁) (V : Type u₂) (W : Type u₃)
    (Req : Type u₄) (Prf : Type u₅) [Fintype ι] [Fintype V] [Fintype W] :
    ℕ → Type (max u₁ u₂ u₃ u₄ u₅) where
  /-- Final post-proof quantum stage and acceptance event. -/
  | done (finalAlg : QuantumOracleAlg ι V W) (acc : Finset (ι × V × W)) :
      MultiStageQromAdv ι V W Req Prf 0
  /-- Run `stageAlg` via `runStage` (ignoring `stageAlg.init`), issue the static (non-`H`-adaptive)
  proof request `req`, and continue reply-adaptively with `next op`. -/
  | step {k : ℕ} (stageAlg : QuantumOracleAlg ι V W) (req : Req)
      (next : Option Prf → MultiStageQromAdv ι V W Req Prf k) :
      MultiStageQromAdv ι V W Req Prf (k + 1)

section MultiProof

variable {Salt Payload ι V W α Prf Req Rand : Type*} {m : ℕ}
variable [Fintype ι] [Fintype V] [Fintype W]

/-- Total superposition oracle-query budget `Q` across all stages of `MultiStageQromAdv`. -/
@[expose] def MultiStageQueryBounded : {k : ℕ} → MultiStageQromAdv ι V W Req Prf k → ℕ → Prop
  | 0, .done finalAlg _, Q => finalAlg.queries ≤ Q
  | _ + 1, .step stageAlg _ next, Q =>
    stageAlg.queries ≤ Q ∧ ∀ op, MultiStageQueryBounded (next op) (Q - stageAlg.queries)

/-- Real `k`-proof QROM game: all stages and all prover calls query the same oracle `H`. -/
@[expose] noncomputable def evalMultiReal [Fintype Salt] [Fintype Rand]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι)
    (prove : Req → QromTwoPhaseSpec Salt Payload α Prf m Rand) :
    {k : ℕ} → MultiStageQromAdv ι V W Req Prf k → (ι → α) → ValueState ι V W → ℝ
  | 0, .done finalAlg acc, H, ψ => measureProb (runStage step finalAlg H ψ) acc
  | _ + 1, .step stageAlg req next, H, ψ =>
    let sp := prove req
    let ψ' := runStage step stageAlg H ψ
    𝔼 s : Salt, 𝔼 r : Rand, evalMultiReal step emb prove
      (next (twoPhaseRealEval emb H s (sp.q1 r) (sp.mkQ2 r)
        (fun c1 cs => (sp.out r c1 cs).map (· s)))) H ψ'

/-- Online-reprogrammed, abort-erasing `k`-proof QROM hybrid game. -/
@[expose] noncomputable def evalMultiErase [DecidableEq ι] [Fintype Salt] [Fintype Rand] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι)
    (prove : Req → QromTwoPhaseSpec Salt Payload α Prf m Rand) :
    {k : ℕ} → MultiStageQromAdv ι V W Req Prf k → (ι → α) → ValueState ι V W → ℝ
  | 0, .done finalAlg acc, H, ψ => measureProb (runStage step finalAlg H ψ) acc
  | _ + 1, .step stageAlg req next, H, ψ =>
    let sp := prove req
    let ψ' := runStage step stageAlg H ψ
    𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
      match sp.out r c1 cs with
      | some mkP => evalMultiErase step emb prove (next (some (mkP s)))
          (reprogList H (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs)) ψ'
      | none => evalMultiErase step emb prove (next none) H ψ'

/-- Online-reprogrammed `k`-proof QROM game driven by a continuation-form simulator `simStep`. -/
@[expose] noncomputable def evalMultiSim [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (simStep : Req → (Option (List (ι × α) × Prf) → ℝ) → ℝ) :
    {k : ℕ} → MultiStageQromAdv ι V W Req Prf k → (ι → α) → ValueState ι V W → ℝ
  | 0, .done finalAlg acc, H, ψ => measureProb (runStage step finalAlg H ψ) acc
  | _ + 1, .step stageAlg req next, H, ψ =>
    let ψ' := runStage step stageAlg H ψ
    simStep req fun
      | some (es, p) => evalMultiSim step simStep (next (some p)) (reprogList H es) ψ'
      | none => evalMultiSim step simStep (next none) H ψ'

/-- Exact HVZK substitution: if `simStep req` matches the interactive expectation of `prove req`
on every request, then `evalMultiErase = evalMultiSim`. -/
theorem evalMultiErase_eq_sim [DecidableEq ι] [Fintype Salt] [Fintype Rand] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι)
    (prove : Req → QromTwoPhaseSpec Salt Payload α Prf m Rand)
    (simStep : Req → (Option (List (ι × α) × Prf) → ℝ) → ℝ)
    (hsim : ∀ req (g : Option (List (ι × α) × Prf) → ℝ),
      (𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
        g (((prove req).out r c1 cs).map fun mkP =>
          (twoPhaseEntries emb s ((prove req).q1 r) ((prove req).mkQ2 r) c1 cs, mkP s))) =
        simStep req g) :
    ∀ {k : ℕ} (A : MultiStageQromAdv ι V W Req Prf k) (H : ι → α) (ψ : ValueState ι V W),
      evalMultiErase step emb prove A H ψ = evalMultiSim step simStep A H ψ
  | 0, .done _ _, _, _ => rfl
  | _ + 1, .step _ req _, _, _ => by
    simp only [evalMultiErase, evalMultiSim, ← hsim req]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
      Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ => by
        cases (prove req).out _ _ _ <;>
          exact evalMultiErase_eq_sim step emb prove simStep hsim _ _ _

private theorem abs_expect_sub_le_salt_mem [Fintype Salt] (used : List Salt)
    {f g : Salt → ℝ} (heq : ∀ s ∉ used, f s = g s) (h1 : ∀ s ∈ used, |f s - g s| ≤ 1) :
    |(𝔼 s : Salt, f s) - (𝔼 s : Salt, g s)| ≤ (used.length : ℝ) / Fintype.card Salt := by
  classical
  refine (abs_expect_sub_le_expect_abs f g).trans
    ((expect_le_expect (g := fun s => if s ∈ used then (1 : ℝ) else 0) fun s _ =>
      if hs : s ∈ used then by simpa only [hs, ↓reduceIte] using h1 s hs
      else by simp only [hs, ↓reduceIte, heq s hs, sub_self, abs_zero, le_rfl]).trans ?_)
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card fun s hs =>
    List.mem_toFinset.mpr (mem_filter.mp hs).2).trans used.toFinset_card_le) (Nat.cast_nonneg _)

variable (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
variable (emb : FinMRQuery Salt Payload (m + 1) ↪ ι)
variable (prove : Req → QromTwoPhaseSpec Salt Payload α Prf m Rand)

private theorem expect_Icc_unit {β : Type*} [Fintype β] [Nonempty β] {f : β → ℝ}
    (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) : 0 ≤ (𝔼 b : β, f b) ∧ (𝔼 b : β, f b) ≤ 1 :=
  ⟨expect_nonneg fun b _ => (hf b).1,
    (expect_le_expect fun b _ => (hf b).2).trans_eq (Fintype.expect_const (1 : ℝ))⟩

private theorem evalMultiReal_Icc [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] :
    ∀ {k} (A : MultiStageQromAdv ι V W Req Prf k) H (ψ : ValueState ι V W), ‖ψ‖ = 1 →
      0 ≤ evalMultiReal step emb prove A H ψ ∧ evalMultiReal step emb prove A H ψ ≤ 1
  | 0, .done _ acc, _, _, hψ => ⟨measureProb_nonneg _ _, (measureProb_le_measureProb_univ _ acc
      ).trans_eq (by rw [measureProb_univ, norm_runStage, hψ, one_pow])⟩
  | _ + 1, .step sA _ _, H, ψ, hψ =>
    expect_Icc_unit fun _ => expect_Icc_unit fun _ =>
      evalMultiReal_Icc _ H _ ((norm_runStage step sA H ψ).trans hψ)

private theorem evalMultiReal_lip [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] :
    ∀ {k} (A : MultiStageQromAdv ι V W Req Prf k) H {u v : ValueState ι V W},
      ‖u‖ = 1 → ‖v‖ = 1 →
      |evalMultiReal step emb prove A H u - evalMultiReal step emb prove A H v| ≤ ‖u - v‖
  | 0, .done _ acc, _, _, _, hu, hv =>
    (abs_measureProb_sub_le_norm_sub ((norm_runStage ..).trans hu)
      ((norm_runStage ..).trans hv) acc).trans_eq (norm_runStage_sub ..)
  | _ + 1, .step _ _ _, H, _, _, hu, hv =>
    abs_expect_sub_le _ _ fun _ => abs_expect_sub_le _ _ fun _ =>
      (evalMultiReal_lip _ H ((norm_runStage ..).trans hu)
        ((norm_runStage ..).trans hv)).trans_eq (norm_runStage_sub ..)

private theorem abs_sub_le_one_of_Icc {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩

private theorem abs_sub_le_three {a b c d B₁ B₂ B₃ B : ℝ}
    (h1 : |a - b| ≤ B₁) (h2 : |b - c| ≤ B₂) (h3 : |c - d| ≤ B₃) (hB : B₁ + B₂ + B₃ = B) :
    |a - d| ≤ B := by
  linarith [abs_sub_le a b d, abs_sub_le b c d]

/-- **Multi-stage QROM salt-hiding bound**: reprogramming oracle `H` to `G s` inside a random
salt fiber `s` changes `evalMultiReal` for any reply-only-adaptive `k`-proof, `Q`-query adversary
(`MultiStageQromAdv`) by at most `k / |Salt| + 2 * Q / √|Salt|`. -/
theorem evalMultiReal_salt_hiding_le
    [Fintype Salt] [Nonempty Salt] [Fintype Rand]
    (H : ι → α) (G : Salt → ι → α) (hagree : ∀ s i, embSaltOf emb i ≠ some s → G s i = H i) :
    ∀ {k} (A : MultiStageQromAdv ι V W Req Prf k) {Q : ℕ} (_ : MultiStageQueryBounded A Q)
      (ψ : ValueState ι V W) (_ : ‖ψ‖ = 1),
      |(𝔼 s : Salt, evalMultiReal step emb prove A (G s) ψ) -
          evalMultiReal step emb prove A H ψ| ≤
        (k : ℝ) / Fintype.card Salt + 2 * (Q : ℝ) / Real.sqrt (Fintype.card Salt)
  | 0, .done fA acc, _, (hQ : fA.queries ≤ _), ψ, hψ => by
    simp only [evalMultiReal, Nat.cast_zero, zero_div, zero_add]
    rw [← Fintype.expect_const (ι := Salt) (measureProb (runStage step fA H ψ) acc)]
    exact (abs_expect_sub_le_expect_abs _ _).trans <| (expect_le_expect fun s _ =>
      abs_measureProb_sub_le_norm_sub ((norm_runStage ..).trans hψ)
        ((norm_runStage ..).trans hψ) acc).trans <|
      (expect_norm_runStage_sub_le_of_salt step _ fA H G ψ hψ hagree).trans (by gcongr)
  | k + 1, .step sA req next, Q, ⟨hqle, hqn⟩, ψ, hψ => by
    rcases isEmpty_or_nonempty Rand with _ | _
    · simp only [evalMultiReal, Finset.univ_eq_empty, expect_empty, Fintype.expect_const,
        sub_self, abs_zero]
      positivity
    simp only [evalMultiReal]
    let ψH := runStage step sA H ψ
    have hψH : ‖ψH‖ = 1 := (norm_runStage step sA H ψ).trans hψ
    let ev (K : ι → α) s' r := twoPhaseRealEval emb K s' ((prove req).q1 r) ((prove req).mkQ2 r)
      fun c1 cs => ((prove req).out r c1 cs).map (· s')
    refine abs_sub_le_three
      (b := 𝔼 s, 𝔼 s', 𝔼 r, evalMultiReal step emb prove (next (ev (G s) s' r)) (G s) ψH)
      (c := 𝔼 s, 𝔼 s', 𝔼 r, evalMultiReal step emb prove (next (ev H s' r)) (G s) ψH)
      (B₁ := 2 * (sA.queries : ℝ) / Real.sqrt (Fintype.card Salt))
      (B₂ := ((1 : ℕ) : ℝ) / Fintype.card Salt)
      (B₃ := (k : ℝ) / Fintype.card Salt +
        2 * ((Q - sA.queries : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt)) ?_ ?_ ?_ ?_
    · refine (abs_expect_sub_le_expect_abs _ _).trans ((expect_le_expect fun s _ => ?_).trans
        (expect_norm_runStage_sub_le_of_salt step (embSaltOf emb) sA H G ψ hψ hagree))
      exact abs_expect_sub_le _ _ fun _ => abs_expect_sub_le _ _ fun _ =>
        evalMultiReal_lip step emb prove _ (G s) ((norm_runStage ..).trans hψ) hψH
    · exact abs_expect_swap_le _ _ fun s' => abs_expect_swap_le _ _ fun r =>
        abs_expect_sub_le_salt_mem [s'] (fun s hs =>
          congrArg (fun op => evalMultiReal step emb prove (next op) (G s) ψH) <|
            twoPhaseRealEval_congr_of_salt emb s' (fun i hi => hagree s i fun heq =>
              hs (List.mem_singleton.mpr (Option.some.inj (hi.symm.trans heq)).symm)) _ _ _)
          fun s _ => abs_sub_le_one_of_Icc (evalMultiReal_Icc step emb prove _ (G s) ψH hψH)
            (evalMultiReal_Icc step emb prove _ (G s) ψH hψH)
    · rw [Finset.expect_comm]
      refine abs_expect_sub_le _ _ fun s' => ?_
      rw [Finset.expect_comm]
      exact abs_expect_sub_le _ _ fun r =>
        evalMultiReal_salt_hiding_le H G hagree (next (ev H s' r)) (hqn _) ψH hψH
    · rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hqle]
      ring

variable [DecidableEq ι]

private theorem multi_hop_resample
    [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] [Fintype α] [Nonempty α]
    (ePre : List (ι × α)) (used : List Salt)
    (hused : ∀ e ∈ ePre, ∃ u ∈ used, embSaltOf emb e.1 = some u)
    (ψ : (ι → α) → ValueState ι V W) (hψ : ∀ H, ‖ψ H‖ = 1) {k : ℕ}
    (sp : QromTwoPhaseSpec Salt Payload α Prf m Rand)
    (next : Option Prf → MultiStageQromAdv ι V W Req Prf k) :
    |(𝔼 H : ι → α, 𝔼 s : Salt, 𝔼 r : Rand,
        evalMultiReal step emb prove (next (twoPhaseRealEval emb (reprogList H ePre) s
          (sp.q1 r) (sp.mkQ2 r) (fun c1 cs => (sp.out r c1 cs).map (· s))))
          (reprogList H ePre) (ψ H)) -
      (𝔼 H : ι → α, 𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
        evalMultiReal step emb prove (next ((sp.out r c1 cs).map (· s)))
          (reprogList (reprogList H ePre) (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs))
          (ψ (reprogList H (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs))))| ≤
      (used.length : ℝ) / Fintype.card Salt := by
  rw [Finset.expect_comm (s := (univ : Finset (ι → α))),
    Finset.expect_comm (s := (univ : Finset (ι → α)))]
  refine abs_expect_sub_le_salt_mem used (fun s hs => ?_) (fun s _ =>
    abs_expect_swap_le _ _ fun r => abs_expect_sub_le _ _ fun H => abs_sub_le_one_of_Icc
      (evalMultiReal_Icc step emb prove _ _ (ψ H) (hψ H))
      (expect_Icc_unit fun _ => expect_Icc_unit fun _ =>
        evalMultiReal_Icc step emb prove _ _ _ (hψ _)))
  have hfr : ∀ e ∈ ePre, embSaltOf emb e.1 ≠ some s := fun e he heq =>
    let ⟨u, hu, hse⟩ := hused e he
    hs (Option.some.inj (hse.symm.trans heq) ▸ hu)
  rw [Finset.expect_comm, Finset.expect_comm (t := (univ : Finset Rand))]
  refine Finset.expect_congr rfl fun r _ => (twoPhase_expect_resample emb ePre s hfr (sp.q1 r)
    (sp.mkQ2 r) (fun c1 cs => (sp.out r c1 cs).map (· s))
    (fun op K => evalMultiReal step emb prove (next op) (reprogList K ePre) (ψ K))).trans ?_
  simp_rw [fun c1 cs (H : ι → α) => reprogList_comm_of_disjoint H
      (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs) ePre fun e₁ he₁ e₂ he₂ heq =>
        hfr e₂ he₂ (heq ▸ twoPhaseEntries_salt emb s _ _ c1 cs he₁),
    Finset.expect_comm (s := (univ : Finset (Fin m → α))) (t := (univ : Finset (ι → α))),
    Finset.expect_comm (s := (univ : Finset α)) (t := (univ : Finset (ι → α)))]

private theorem multi_hop_shift_and_erase
    [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] [Fintype α] [Nonempty α]
    (ePre : List (ι × α)) (ψ : (ι → α) → ValueState ι V W) (Qpre : ℕ)
    (hψ : ∀ H, ‖ψ H‖ = 1)
    (hlip : ∀ (H : ι → α) (G : Salt → ι → α),
      (∀ s i, embSaltOf emb i ≠ some s → G s i = H i) →
      (𝔼 s : Salt, ‖ψ (G s) - ψ H‖) ≤ 2 * (Qpre : ℝ) / Real.sqrt (Fintype.card Salt))
    {k Qpost : ℕ} (sp : QromTwoPhaseSpec Salt Payload α Prf m Rand)
    (next : Option Prf → MultiStageQromAdv ι V W Req Prf k)
    (hQpost : ∀ op, MultiStageQueryBounded (next op) Qpost) :
    |(𝔼 H : ι → α, 𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
        evalMultiReal step emb prove (next ((sp.out r c1 cs).map (· s)))
          (reprogList (reprogList H ePre) (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs))
          (ψ (reprogList H (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs)))) -
      (𝔼 H : ι → α, 𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
        match sp.out r c1 cs with
        | some mkP => evalMultiReal step emb prove (next (some (mkP s)))
            (reprogList (reprogList H ePre) (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs))
            (ψ H)
        | none => evalMultiReal step emb prove (next none) (reprogList H ePre) (ψ H))| ≤
      (k : ℝ) / Fintype.card Salt +
        2 * ((Qpre + Qpost : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt) := by
  let ent s r c1 cs := twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs
  refine abs_expect_sub_le _ _ fun H => abs_expect_swap_le _ _ fun r =>
    abs_expect_swap_le _ _ fun c1 => abs_expect_swap_le _ _ fun cs => ?_
  have hagr (K : ι → α) s i (hne : embSaltOf emb i ≠ some s) :=
    reprogList_of_not_mem K (ent s r c1 cs) (i := i) fun e he heq =>
      hne (heq ▸ twoPhaseEntries_salt emb s _ _ c1 cs he)
  refine ((abs_sub_le _ _ _).trans (add_le_add
    ((abs_expect_sub_le_expect_abs _ _).trans ((expect_le_expect fun s _ =>
      evalMultiReal_lip step emb prove _ (reprogList (reprogList H ePre) (ent s r c1 cs))
        (hψ _) (hψ _)).trans (hlip H _ (hagr H))))
    (show _ ≤ (k : ℝ) / Fintype.card Salt + 2 * (Qpost : ℝ) / Real.sqrt (Fintype.card Salt) by
      cases sp.out r c1 cs with
      | some _ =>
        simp only [ent, Option.map_some, sub_self, abs_zero]
        positivity
      | none =>
        simpa only [Option.map_none, Fintype.expect_const] using
          evalMultiReal_salt_hiding_le step emb prove (reprogList H ePre) _ (hagr _)
            (next none) (hQpost none) (ψ H) (hψ H)))).trans_eq ?_
  rw [Nat.cast_add, mul_add, add_div]
  ring

private theorem qrom_multiProof_aux
    [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] [Fintype α] [Nonempty α] :
    ∀ {k Q Qpre : ℕ} (A : MultiStageQromAdv ι V W Req Prf k) (_ : MultiStageQueryBounded A Q)
      (ψ : (ι → α) → ValueState ι V W) (_ : ∀ H, ‖ψ H‖ = 1)
      (_ : ∀ (H : ι → α) (G : Salt → ι → α),
        (∀ s i, embSaltOf emb i ≠ some s → G s i = H i) →
        (𝔼 s : Salt, ‖ψ (G s) - ψ H‖) ≤ 2 * (Qpre : ℝ) / Real.sqrt (Fintype.card Salt))
      (ePre : List (ι × α)) (used : List Salt)
      (_ : ∀ e ∈ ePre, ∃ u ∈ used, embSaltOf emb e.1 = some u),
      |(𝔼 H : ι → α, evalMultiReal step emb prove A (reprogList H ePre) (ψ H)) -
        (𝔼 H : ι → α, evalMultiErase step emb prove A (reprogList H ePre) (ψ H))| ≤
        (k : ℝ) * (((used.length + k - 1 : ℕ) : ℝ) / Fintype.card Salt +
          2 * ((Qpre + Q : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt))
  | 0, _, _, .done _ _, _, _, _, _, _, _, _ => by
    simp only [evalMultiReal, evalMultiErase, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_rfl]
  | k + 1, Q, Qpre, .step sA req next, ⟨hqle, hqn⟩, ψ, hψ, hlip, ePre, used, hused => by
    let ψ' (H : ι → α) := runStage step sA (reprogList H ePre) (ψ H)
    have hψ' (H : ι → α) : ‖ψ' H‖ = 1 := (norm_runStage step sA _ (ψ H)).trans (hψ H)
    have hlip' (H : ι → α) (G : Salt → ι → α)
        (hagr : ∀ s i, embSaltOf emb i ≠ some s → G s i = H i) : (𝔼 s : Salt, ‖ψ' (G s) - ψ' H‖) ≤
          2 * ((Qpre + sA.queries : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt) :=
      (expect_le_expect fun s _ => (norm_sub_le_norm_sub_add_norm_sub _
        (runStage step sA (reprogList (G s) ePre) (ψ H)) _).trans_eq (by rw [norm_runStage_sub])
      ).trans ((Finset.expect_add_distrib ..).trans_le ((add_le_add (hlip H G hagr)
        (expect_norm_runStage_sub_le_of_salt step (embSaltOf emb) sA (reprogList H ePre)
          (fun s => reprogList (G s) ePre) (ψ H) (hψ H)
          fun s i hi => reprogList_congr_at ePre (hagr s i hi))).trans_eq
        (by rw [Nat.cast_add, mul_add, add_div])))
    have hq : Qpre + sA.queries + (Q - sA.queries) = Qpre + Q := by omega
    have hlen : used.length + 1 + k - 1 = used.length + k := by omega
    simp only [evalMultiReal, evalMultiErase]
    refine abs_sub_le_three
      (B₃ := (k : ℝ) * (((used.length + k : ℕ) : ℝ) / Fintype.card Salt +
        2 * ((Qpre + Q : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt)))
      (multi_hop_resample step emb prove ePre used hused ψ' hψ' (prove req) next)
      (hq ▸ multi_hop_shift_and_erase step emb prove ePre ψ' (Qpre + sA.queries) hψ' hlip'
        (prove req) next hqn) ?_ ?_
    · refine abs_expect_swap_le _ _ fun s => abs_expect_swap_le _ _ fun r =>
        abs_expect_swap_le _ _ fun c1 => abs_expect_swap_le _ _ fun cs => ?_
      have ihStep (op : Option Prf) (eNew : List (ι × α))
          (hnew : ∀ e ∈ eNew, embSaltOf emb e.1 = some s) :=
        qrom_multiProof_aux (next op) (hqn op) ψ' hψ' hlip' (eNew ++ ePre) (s :: used) fun _ he =>
          (List.mem_append.mp he).elim (fun hl => ⟨s, List.mem_cons_self, hnew _ hl⟩)
            fun hr => (hused _ hr).imp fun _ ⟨hu, hs⟩ => ⟨List.mem_cons_of_mem s hu, hs⟩
      cases (prove req).out r c1 cs with
      | none =>
        simpa only [List.nil_append, List.length_cons, hlen, hq] using
          ihStep none [] fun _ h => nomatch h
      | some mkP =>
        simpa only [reprogList_append, List.length_cons, hlen, hq] using
          ihStep (some (mkP s)) _ fun _ => twoPhaseEntries_salt emb s _ _ c1 cs
    · rw [show used.length + (k + 1) - 1 = used.length + k by omega]
      push_cast
      rw [add_div (used.length : ℝ) (k : ℝ)]
      ring

/-- **Sequential `Qp`-proof online, reply-only-adaptive QROM Fiat-Shamir reprogramming theorem**
(with abort erasure and zero `m`-blowup): for any reply-only-adaptive `Qp`-proof coherent quantum
adversary `A : MultiStageQromAdv` making at most `Qro` total superposition queries across all
`Qp + 1` stages, where each prover request `req` depends only on prior classical `Option Prf`
replies and cannot depend on mid-circuit measurements of prior QROM queries (constant `req` at
`Qp = 1`),
`|Pr[evalMultiReal] - Pr[evalMultiErase]| ≤ Qp * (Qp - 1) / |Salt| + 2 * Qp * Qro / √|Salt|`. -/
theorem qrom_multiProof_fs_reprog_le
    [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Fintype α]
    {Qp Qro : ℕ} (A : MultiStageQromAdv ι V W Req Prf Qp) (hQ : MultiStageQueryBounded A Qro)
    (ψ₀ : ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1) :
    |(𝔼 H : ι → α, evalMultiReal step emb prove A H ψ₀) -
      (𝔼 H : ι → α, evalMultiErase step emb prove A H ψ₀)| ≤
      (Qp : ℝ) * ((Qp - 1 : ℕ) : ℝ) / Fintype.card Salt +
        2 * (Qp : ℝ) * (Qro : ℝ) / Real.sqrt (Fintype.card Salt) := by
  rcases isEmpty_or_nonempty Rand with _ | _
  · cases A
    · simp only [evalMultiReal, evalMultiErase, sub_self, abs_zero]
      positivity
    · simp only [evalMultiReal, evalMultiErase, Finset.univ_eq_empty, expect_empty,
        Fintype.expect_const, sub_self, abs_zero]
      positivity
  rcases isEmpty_or_nonempty α with hα | _
  · have : IsEmpty (ι → α) := ⟨fun f => hα.false (f (Classical.choice (by_contra fun h => by
      have : IsEmpty (ι × V × W) := ⟨fun p => h ⟨p.1⟩⟩
      simp only [Subsingleton.elim ψ₀ 0, norm_zero, zero_ne_one] at hψ₀)))⟩
    simp only [Finset.univ_eq_empty, expect_empty, sub_self, abs_zero]
    positivity
  exact (qrom_multiProof_aux step emb prove (Qpre := 0) A hQ (fun _ => ψ₀) (fun _ => hψ₀)
    (fun _ _ _ => by simp only [sub_self, norm_zero, Fintype.expect_const, Nat.cast_zero,
      mul_zero, zero_div, le_rfl]) [] [] fun _ h => nomatch h).trans_eq (by
    simp only [List.length_nil, Nat.zero_add]
    ring)

end MultiProof

/-! ### Concrete Non-Vacuity Witnesses (`0 < LHS ≤ RHS < 1`) -/

section NonVacuity

private noncomputable def boolXorStep :
    Bool → (EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool) :=
  permStep fun b =>
    { toFun := fun v => xor v b, invFun := fun v => xor v b
      left_inv := fun v => by cases b <;> cases v <;> rfl
      right_inv := fun v => by cases b <;> cases v <;> rfl }

private theorem oneQuery_xor_measureProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : ι) (G : ι → Bool) :
    measureProb (runStage boolXorStep
        ({ queries := 1, init := ket (x₀, false, ()), unitary := fun _ => LinearIsometry.id } :
          QuantumOracleAlg ι Bool Unit) G (ket (x₀, false, ()))) {(x₀, true, ())} =
      if G x₀ = true then (1 : ℝ) else 0 := by
  rw [measureProb, sum_singleton]
  change ‖(valueOracle boolXorStep G (ket (x₀, false, ()))).ofLp (x₀, true, ())‖ ^ 2 = _
  rw [valueOracle_apply, boolXorStep, permStep_apply, ket_apply]
  cases G x₀ <;> simp

-- Two-stage salted QROM witness (`Salt = Fin 16`, `q₁ = 1`):
-- `0 < 1/16 = LHS ≤ RHS = 1/2 < 1`.
private example :
    ∃ (A₁ : QuantumOracleAlg (Fin 16) Bool Unit)
      (A₂ : Unit → QuantumOracleAlg (Fin 16) Bool Unit)
      (acc : Unit → Finset (Fin 16 × Bool × Unit))
      (H : Fin 16 → Bool) (H' : Fin 16 → Fin 16 → Bool),
      A₁.queries = 1 ∧ ‖A₁.init‖ = 1 ∧
        (∀ s i, some i ≠ some s → H' s i = H i) ∧
        let lhs := |(𝔼 s : Fin 16,
            measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep H)) (acc ())) -
          (𝔼 s : Fin 16,
            measureProb (runStage boolXorStep (A₂ ()) (H' s)
              (A₁.run boolXorStep (H' s))) (acc ()))|
        let rhs := 2 * (A₁.queries : ℝ) / Real.sqrt (Fintype.card (Fin 16))
        lhs = (1 : ℝ) / 16 ∧ rhs = (1 : ℝ) / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let x₀ : Fin 16 := 0
  let A₁ : QuantumOracleAlg (Fin 16) Bool Unit :=
    { queries := 1, init := ket (x₀, false, ()), unitary := fun _ => LinearIsometry.id }
  let A₂ : Unit → QuantumOracleAlg (Fin 16) Bool Unit := fun _ =>
    { queries := 0, init := ket (x₀, false, ()), unitary := fun _ => LinearIsometry.id }
  let acc : Unit → Finset (Fin 16 × Bool × Unit) := fun _ => {(x₀, true, ())}
  let H : Fin 16 → Bool := fun _ => false
  let H' : Fin 16 → Fin 16 → Bool := fun s i => decide (i = s)
  have hagree : ∀ s i, some i ≠ some s → H' s i = H i := fun s i hne => by
    simp only [H', H, decide_eq_false_iff_not]
    exact fun h => hne (congrArg some h)
  have hrun0 (K : Fin 16 → Bool) (ψ : ValueState (Fin 16) Bool Unit) :
      runStage boolXorStep (A₂ ()) K ψ = ψ := rfl
  have hL : (𝔼 s : Fin 16,
      measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep H)) (acc ())) = 0 := by
    simp_rw [hrun0]
    have h0 : measureProb (A₁.run boolXorStep H) (acc ()) = 0 := by
      change measureProb (runStage boolXorStep A₁ H (ket (x₀, false, ()))) {(x₀, true, ())} = 0
      simpa only [H, Bool.false_eq_true, ↓reduceIte] using oneQuery_xor_measureProb x₀ H
    simp only [h0, Fintype.expect_const]
  have hR : (𝔼 s : Fin 16,
      measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep (H' s))) (acc ())) =
      (1 : ℝ) / 16 := by
    simp_rw [hrun0]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    rw [sum_eq_single x₀
      (fun s _ hs => by
        rw [← runStage_init, oneQuery_xor_measureProb x₀ (H' s)]
        simp only [H', decide_eq_true_eq, Ne.symm hs, ↓reduceIte])
      (fun h => absurd (mem_univ x₀) h)]
    rw [← runStage_init, oneQuery_xor_measureProb x₀ (H' x₀)]
    simp only [H', decide_true, ↓reduceIte]
    norm_num
  have hbound := qrom_twoStage_salted_reprog_le boolXorStep some A₁ (norm_ket _) A₂ acc H
    (fun _ => ()) H' hagree
  have hlhs : |(𝔼 s : Fin 16,
      measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep H)) (acc ())) -
    (𝔼 s : Fin 16,
      measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep (H' s))) (acc ()))| =
      (1 : ℝ) / 16 := by
    rw [hL, hR]
    norm_num
  have hrhs : 2 * (A₁.queries : ℝ) / Real.sqrt (Fintype.card (Fin 16)) = (1 : ℝ) / 2 := by
    dsimp only [A₁]
    rw [Fintype.card_fin, show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨A₁, A₂, acc, H, H', rfl, norm_ket _, hagree, hlhs, hrhs, hlhs ▸ by norm_num,
    hbound, hrhs ▸ by norm_num⟩

private theorem expect_bool_pair_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    (𝔼 H : ι → Bool, if H x = true ∧ H y = true then (1 : ℝ) else 0) =
      if x = y then (1 : ℝ) / 2 else (1 : ℝ) / 4 := by
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, expect_update_swap x fun b _ => if b = true ∧ b = true then (1 : ℝ) else 0]
    simp only [and_self, Fintype.expect_bool, Fintype.expect_const]
    norm_num
  · simp only [ite_eq_right hxy, Fintype.expect_apply_pair
      (fun a b => if a = true ∧ b = true then (1 : ℝ) else 0) hxy, Fintype.expect_bool]
    norm_num

-- Multi-proof online, reply-only-adaptive QROM FS witness (`Qp = 2`, `Qro = 1`, `|Salt| = 64`):
-- `0 < 1/256 = LHS ≤ RHS = 17/32 < 1`.
private example :
    let ι := FinMRQuery (Fin 64) Unit 1
    let emb : ι ↪ ι := Function.Embedding.refl ι
    let prove : Unit → QromTwoPhaseSpec (Fin 64) Unit Bool Bool 0 Unit := fun _ =>
      { q1 := fun _ => (), mkQ2 := fun _ _ k => k.elim0, out := fun _ c1 _ => some (fun _ => c1) }
    ∃ (A : MultiStageQromAdv ι Bool Unit Unit Bool 2) (ψ₀ : ValueState ι Bool Unit),
      MultiStageQueryBounded A 1 ∧ ‖ψ₀‖ = 1 ∧
        let lhs := |(𝔼 H : ι → Bool, evalMultiReal boolXorStep emb prove A H ψ₀) -
          (𝔼 H : ι → Bool, evalMultiErase boolXorStep emb prove A H ψ₀)|
        let rhs := (2 : ℝ) * ((2 - 1 : ℕ) : ℝ) / Fintype.card (Fin 64) +
          2 * (2 : ℝ) * (1 : ℝ) / Real.sqrt (Fintype.card (Fin 64))
        lhs = (1 : ℝ) / 256 ∧ rhs = (17 : ℝ) / 32 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let ι := FinMRQuery (Fin 64) Unit 1
  let emb : ι ↪ ι := Function.Embedding.refl ι
  let prove : Unit → QromTwoPhaseSpec (Fin 64) Unit Bool Bool 0 Unit := fun _ =>
    { q1 := fun _ => (), mkQ2 := fun _ _ k => k.elim0, out := fun _ c1 _ => some (fun _ => c1) }
  let x₀ : ι := ⟨0, 0, ()⟩
  let ψ₀ : ValueState ι Bool Unit := ket (x₀, false, ())
  let sA₀ : QuantumOracleAlg ι Bool Unit := ⟨1, ψ₀, fun _ => LinearIsometry.id⟩
  let idAlg : QuantumOracleAlg ι Bool Unit := ⟨0, ψ₀, fun _ => LinearIsometry.id⟩
  let A : MultiStageQromAdv ι Bool Unit Unit Bool 2 :=
    .step sA₀ () fun op₁ => .step idAlg () fun _ =>
      .done idAlg (if op₁ = some true then {(x₀, true, ())} else ∅)
  have hQ : MultiStageQueryBounded A 1 := ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩⟩
  have hid (K : ι → Bool) (ψ : ValueState ι Bool Unit) : runStage boolXorStep idAlg K ψ = ψ := rfl
  have hpt (H : ι → Bool) (b : Bool) :
      measureProb (runStage boolXorStep sA₀ H ψ₀) (if b = true then {(x₀, true, ())} else ∅) =
        if b = true ∧ H x₀ = true then (1 : ℝ) else 0 := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, measureProb, sum_empty]
    · simpa only [↓reduceIte, true_and] using oneQuery_xor_measureProb x₀ H
  have hreal : (𝔼 H : ι → Bool, evalMultiReal boolXorStep emb prove A H ψ₀) = (65 : ℝ) / 256 := by
    have hsimp (H : ι → Bool) : evalMultiReal boolXorStep emb prove A H ψ₀ =
        𝔼 s : Fin 64, if H ⟨s, 0, ()⟩ = true ∧ H x₀ = true then (1 : ℝ) else 0 := by
      simp only [evalMultiReal, A, prove, twoPhaseRealEval, emb, Fin.last_zero,
        Option.map_some, Option.some.injEq, Fintype.expect_unique, hid]
      exact Finset.expect_congr rfl fun s _ => by rw [Fintype.expect_const]; exact hpt H _
    simp_rw [hsimp]
    rw [Finset.expect_comm]
    simp_rw [expect_bool_pair_eq]
    rw [Fintype.expect_eq_sum_div_card, ← Finset.add_sum_erase _ _ (mem_univ (0 : Fin 64)),
      ite_eq_left_iff.mpr (fun h => absurd rfl h),
      sum_congr rfl (fun s hs => ite_eq_right_iff.mpr (fun h =>
        absurd (congrArg FinMRQuery.salt h) (mem_erase.mp hs).1)),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    norm_num
  have herase : (𝔼 H : ι → Bool, evalMultiErase boolXorStep emb prove A H ψ₀) = (1 : ℝ) / 4 := by
    have hsimp (H : ι → Bool) : evalMultiErase boolXorStep emb prove A H ψ₀ =
        𝔼 c1 : Bool, if c1 = true ∧ H x₀ = true then (1 : ℝ) else 0 := by
      simp only [evalMultiErase, A, prove, Fintype.expect_unique, Option.some.injEq, hid,
        Fintype.expect_const]
      exact Finset.expect_congr rfl fun c1 _ => hpt H c1
    simp_rw [hsimp]
    rw [Finset.expect_comm, Fintype.expect_bool]
    have hbit : (𝔼 H : ι → Bool, if H x₀ = true then (1 : ℝ) else 0) = (1 : ℝ) / 2 := by
      simpa only [and_self, ↓reduceIte] using expect_bool_pair_eq x₀ x₀
    simp only [true_and, Bool.false_eq_true, false_and, ↓reduceIte, Fintype.expect_const, hbit]
    norm_num
  have hrhs : (2 : ℝ) * ((2 - 1 : ℕ) : ℝ) / Fintype.card (Fin 64) +
      2 * (2 : ℝ) * (1 : ℝ) / Real.sqrt (Fintype.card (Fin 64)) = (17 : ℝ) / 32 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨A, ψ₀, hQ, norm_ket _, ?_, hrhs, ?_, ?_, hrhs ▸ by norm_num⟩
  · rw [hreal, herase]; norm_num
  · rw [hreal, herase]; norm_num
  · simpa only [Nat.cast_ofNat, Nat.cast_one] using
      qrom_multiProof_fs_reprog_le boolXorStep emb prove A hQ ψ₀ (norm_ket _)

-- Boundary witness: `runStage` ignores `A.init` (distinct initial states yield the same `runStage`
-- output from a shared incoming state `ψ`, while `A.run` differs).
private example :
    ∃ (A₁ A₂ : QuantumOracleAlg Bool Bool Unit) (H : Bool → Bool) (ψ : ValueState Bool Bool Unit),
      runStage boolXorStep A₁ H ψ = runStage boolXorStep A₂ H ψ ∧
        A₁.run boolXorStep H ≠ A₂.run boolXorStep H := by
  let A₁ : QuantumOracleAlg Bool Bool Unit :=
    ⟨0, ket (false, false, ()), fun _ => LinearIsometry.id⟩
  let A₂ : QuantumOracleAlg Bool Bool Unit :=
    ⟨0, ket (true, false, ()), fun _ => LinearIsometry.id⟩
  refine ⟨A₁, A₂, fun _ => false, ket (false, false, ()), rfl, fun h => ?_⟩
  have h0 := congrArg (fun v : ValueState Bool Bool Unit => v.ofLp (false, false, ())) h
  simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, A₁, A₂,
    LinearIsometry.id_apply, ket_apply, ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, false_and,
    one_ne_zero] at h0

-- Negative/positive boundary witness for reply-only adaptivity of `MultiStageQromAdv`:
-- Under a prover `prove req` that echoes `H ⟨0, 0, req⟩`,
-- (1) at `Qp = 1`, every adversary accepting iff the prover replies `some true` fails with
--     probability 1 (`evalMultiReal = 0`) on either `H_f` or `H_t`, regardless of `sA`'s QROM
--     queries, because `req : Bool` is fixed independently of `H`;
-- (2) at `Qp = 2`, a reply-adaptive adversary submitting `req₁ = false` and choosing `req₂` from
--     `op₁` achieves probability 1 on both `H_f` and `H_t`.
private example :
    let ι := FinMRQuery (Fin 1) Bool 1
    let emb : ι ↪ ι := Function.Embedding.refl ι
    let prove : Bool → QromTwoPhaseSpec (Fin 1) Bool Bool Bool 0 Unit := fun req =>
      { q1 := fun _ => req, mkQ2 := fun _ _ k => k.elim0, out := fun _ c1 _ => some (fun _ => c1) }
    let H_f : ι → Bool := fun q => !q.payload
    let H_t : ι → Bool := fun q => q.payload
    (∀ (sA fA : QuantumOracleAlg ι Bool Unit) (req : Bool) (ψ₀ : ValueState ι Bool Unit),
      let A : MultiStageQromAdv ι Bool Unit Bool Bool 1 :=
        .step sA req fun op => .done fA (if op = some true then univ else ∅)
      evalMultiReal boolXorStep emb prove A H_f ψ₀ = 0 ∨
        evalMultiReal boolXorStep emb prove A H_t ψ₀ = 0) ∧
    (∃ (A : MultiStageQromAdv ι Bool Unit Bool Bool 2) (ψ₀ : ValueState ι Bool Unit),
      ‖ψ₀‖ = 1 ∧
        evalMultiReal boolXorStep emb prove A H_f ψ₀ = 1 ∧
        evalMultiReal boolXorStep emb prove A H_t ψ₀ = 1) := by
  let ι := FinMRQuery (Fin 1) Bool 1
  let emb : ι ↪ ι := Function.Embedding.refl ι
  let prove : Bool → QromTwoPhaseSpec (Fin 1) Bool Bool Bool 0 Unit := fun req =>
    { q1 := fun _ => req, mkQ2 := fun _ _ k => k.elim0, out := fun _ c1 _ => some (fun _ => c1) }
  let H_f : ι → Bool := fun q => !q.payload
  let H_t : ι → Bool := fun q => q.payload
  refine ⟨fun sA fA req ψ₀ => ?_, ?_⟩
  · cases req
    · right
      simp only [evalMultiReal, twoPhaseRealEval, Function.Embedding.refl_apply,
        Option.map_some, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, measureProb, sum_empty,
        Fintype.expect_const]
    · left
      simp only [evalMultiReal, twoPhaseRealEval, Function.Embedding.refl_apply,
        Bool.not_true, Option.map_some, Option.some.injEq, Bool.false_eq_true, ↓reduceIte,
        measureProb, sum_empty, Fintype.expect_const]
  · let ψ₀ : ValueState ι Bool Unit := ket (⟨0, 0, false⟩, false, ())
    let idAlg : QuantumOracleAlg ι Bool Unit := ⟨0, ψ₀, fun _ => LinearIsometry.id⟩
    let A : MultiStageQromAdv ι Bool Unit Bool Bool 2 :=
      .step idAlg false fun op₁ =>
        .step idAlg (if op₁ = some true then false else true) fun op₂ =>
          .done idAlg (if op₂ = some true then univ else ∅)
    refine ⟨A, ψ₀, norm_ket _, ?_, ?_⟩
    · simp only [evalMultiReal, A, twoPhaseRealEval, Function.Embedding.refl_apply,
        Bool.not_false, Option.map_some, ↓reduceIte, Fintype.expect_unique, runStage, idAlg,
        runValue, LinearIsometry.id_apply, measureProb_univ, ψ₀, norm_ket, one_pow]
    · simp only [evalMultiReal, A, twoPhaseRealEval, Function.Embedding.refl_apply,
        Option.map_some, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, Fintype.expect_unique,
        runStage, idAlg, runValue, LinearIsometry.id_apply, measureProb_univ, ψ₀, norm_ket,
        one_pow]

end NonVacuity

end Cslib.Crypto.QROM
