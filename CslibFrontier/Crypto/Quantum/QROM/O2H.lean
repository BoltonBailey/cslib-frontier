/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.O2HCore
public import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Tactic.NormNum

/-!
# Target-Hiding Corollaries of One-Way to Hiding (O2H)

Building on `CslibFrontier.Crypto.Quantum.QROM.O2HCore`, this module derives independent-target
hiding bounds in the Quantum Random Oracle Model (QROM):

* **General marginal multi-target hiding (`o2h_multi_target_hiding`)**: for a fixed base oracle `H`
  and an independent target-set distribution `ν : PMF Ω` with `∀ i, Pr[i ∈ S] ≤ δ`, reprogramming
  `H` on `S` shifts any `q`-query algorithm's acceptance probability by at most `2 * q * √δ`.
* **Single-target uniform hiding (`o2h_single_target_hiding`)**: `2 * q / √|ι|`.
* **Domain-separated (salted) multi-target hiding (`o2h_salted_embedded_hiding`)**: for `τ`
  independent uniform secrets embedded via `emb : Fin τ × ι₀ ↪ ι` into a shared random oracle,
  simultaneously reprogramming all `τ` secret inputs changes a static `q`-query distinguisher's
  acceptance probability by at most `2 * q / √|ι₀|` (zero `√τ` loss).
* **Uniform random-oracle output hiding (`o2h_salted_ro_output_hiding`)**: averages over uniform
  `(H, s)` vs independent uniform `(H, y)` via an exact involutive reprogramming permutation,
  proving `|Pr[A(H(emb(·, s_·)))^H = 1] - Pr[A(y)^H = 1]| ≤ 2 * q / √|ι₀|` on a shared random
  oracle (static / non-adaptive reprogramming sub-step).

## Main results

* `Cslib.Crypto.QROM.expected_extractProb_le_of_marginal`: marginal upper bound on expected
  extraction probability.
* `Cslib.Crypto.QROM.o2h_multi_target_hiding`, `Cslib.Crypto.QROM.o2h_single_target_hiding`,
  `Cslib.Crypto.QROM.o2h_salted_embedded_hiding`, `Cslib.Crypto.QROM.o2h_salted_ro_output_hiding`:
  independent-target and uniform random-oracle output hiding bounds.

## References

* [A. Ambainis, M. Hamburg, D. Unruh,
  *Quantum Security Proofs Using Semi-classical Oracles*][AHU2019],
  CRYPTO 2019 (`ePrint 2018/904`; internal theorem/page locators not yet verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib.Quantum
open scoped BigOperators

section TargetHiding

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

private theorem sum_pi_eval_eq_inv {τ : ℕ} {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀] [DecidableEq ι₀]
    (j₀ : Fin τ) (x₀ : ι₀) :
    (∑ s : Fin τ → ι₀, if x₀ = s j₀ then (Fintype.card (Fin τ → ι₀) : ℝ)⁻¹ else 0) =
      (Fintype.card ι₀ : ℝ)⁻¹ := by
  have hmap := congrArg (fun p => p x₀)
    (Cslib.Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin τ => ι₀) j₀)
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply] at hmap
  ennreal_to_real at hmap
  rw [ENNReal.toReal_sum (fun _ _ => by
    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])] at hmap
  rw [← hmap]
  refine sum_congr rfl fun s _ => ?_
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply]
  ennreal_to_real

private theorem expected_extractProb_le_mul_norm_sq
    {Ω : Type*} [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α)
    (ν : PMF Ω) (S : Ω → Finset ι) {δ : ℝ}
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ) :
    ∑ ω : Ω, (ν ω).toReal * extractProb step A H (S ω) ≤ δ * ‖A.init‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · have hinit0 : A.init = 0 := by
      ext ⟨i, _, _⟩
      exact IsEmpty.elim' inferInstance i
    have hrun0 (t : ℕ) : A.runAt step H t = 0 :=
      norm_eq_zero.mp ((A.norm_runAt step H t).trans (by rw [hinit0, norm_zero]))
    have hex0 (ω : Ω) : extractProb step A H (S ω) = 0 := by
      unfold extractProb
      split_ifs
      · rfl
      · simp only [hrun0, map_zero, norm_zero, zero_pow two_ne_zero, sum_const_zero, mul_zero]
    simp only [hex0, mul_zero, sum_const_zero, hinit0, norm_zero, zero_pow two_ne_zero, le_rfl]
  · obtain ⟨i₀⟩ := hne
    have hδ : 0 ≤ δ :=
      (sum_nonneg fun ω _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]).trans
        (hmarg i₀)
    by_cases hq : A.queries = 0
    · simp only [extractProb, hq, ↓reduceIte, mul_zero, sum_const_zero]
      exact mul_nonneg hδ (sq_nonneg _)
    · have hqpos : (0 : ℝ) < A.queries := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
      have hstep (t : ℕ) :
          ∑ ω : Ω, (ν ω).toReal * ‖setQueryProj (S ω) (A.runAt step H t)‖ ^ 2 ≤
            δ * ‖A.init‖ ^ 2 := by
        simp_rw [norm_sq_setQueryProj, mul_sum]
        calc
          ∑ ω : Ω, ∑ i ∈ S ω, (ν ω).toReal * ‖querySlice i (A.runAt step H t)‖ ^ 2
              = ∑ ω : Ω, ∑ i : ι,
                  if i ∈ S ω then (ν ω).toReal * ‖querySlice i (A.runAt step H t)‖ ^ 2 else 0 := by
            refine sum_congr rfl fun ω _ => ?_
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]
          _ = ∑ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) *
                ‖querySlice i (A.runAt step H t)‖ ^ 2 := by
            rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun ω _ => by split_ifs <;> simp only [zero_mul]
          _ ≤ ∑ i : ι, δ * ‖querySlice i (A.runAt step H t)‖ ^ 2 :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmarg i) (sq_nonneg _)
          _ = δ * ‖A.init‖ ^ 2 := by
            rw [← mul_sum, sum_sq_norm_querySlice, A.norm_runAt]
      simp only [extractProb, hq, ↓reduceIte]
      have hswap :
          ∑ ω : Ω, (ν ω).toReal *
              ((A.queries : ℝ)⁻¹ *
                ∑ t ∈ range A.queries, ‖setQueryProj (S ω) (A.runAt step H t)‖ ^ 2) =
            (A.queries : ℝ)⁻¹ *
              ∑ t ∈ range A.queries,
                ∑ ω : Ω, (ν ω).toReal * ‖setQueryProj (S ω) (A.runAt step H t)‖ ^ 2 := by
        simp_rw [← mul_assoc, mul_comm _ (A.queries : ℝ)⁻¹, mul_assoc, ← mul_sum, mul_sum]
        rw [sum_comm]
      rw [hswap]
      calc
        (A.queries : ℝ)⁻¹ *
            ∑ t ∈ range A.queries,
              ∑ ω : Ω, (ν ω).toReal * ‖setQueryProj (S ω) (A.runAt step H t)‖ ^ 2
            ≤ (A.queries : ℝ)⁻¹ * ∑ _t ∈ range A.queries, (δ * ‖A.init‖ ^ 2) := by
          gcongr with t _
          exact hstep t
        _ = δ * ‖A.init‖ ^ 2 := by
          rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hqpos.ne', one_mul]

/-- Expected extraction probability over a target-set distribution `ν : PMF Ω` independent of the
fixed oracle `H` and algorithm `A`: if every input `i : ι` falls in `S ω` with probability at most
`δ`, then `E_ω[extractProb A H (S ω)] ≤ δ`. -/
theorem expected_extractProb_le_of_marginal
    {Ω : Type*} [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1) (H : ι → α)
    (ν : PMF Ω) (S : Ω → Finset ι) {δ : ℝ}
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ) :
    ∑ ω : Ω, (ν ω).toReal * extractProb step A H (S ω) ≤ δ := by
  simpa only [hinit, one_pow, mul_one] using
    expected_extractProb_le_mul_norm_sq step A H ν S hmarg

/-- **Multi-target O2H hiding bound**: for a fixed base oracle `H`, a target-set distribution
`ν : PMF Ω` independent of `(A, H)` with marginal hit probability `∀ i, Pr[i ∈ S] ≤ δ`, and any
reprogramming `G ω` agreeing with `H` outside `S ω`,
`|E_ω[Pr[A^{G ω} ∈ acc]] - Pr[A^H ∈ acc]| ≤ 2 * q * √δ` for subnormalized `‖A.init‖ ≤ 1`. -/
theorem o2h_multi_target_hiding
    {Ω : Type*} [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (ν : PMF Ω) (G : Ω → ι → α) (S : Ω → Finset ι)
    (hagree : ∀ ω ∈ ν.support, ∀ i ∉ S ω, G ω i = H i)
    {δ : ℝ}
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ)
    (acc : Finset (ι × V × W)) :
    |(∑ ω : Ω, (ν ω).toReal * measureProb (A.run step (G ω)) acc) -
      measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) * Real.sqrt δ := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · have hinit0 : A.init = 0 := by
      ext ⟨i, _, _⟩
      exact IsEmpty.elim' inferInstance i
    have hrun0 (K : ι → α) : A.run step K = 0 :=
      norm_eq_zero.mp ((A.norm_run step K).trans (by rw [hinit0, norm_zero]))
    simp only [hrun0, measureProb, WithLp.ofLp_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      sum_const_zero, mul_zero, sub_self, abs_zero]
    positivity
  · obtain ⟨i₀⟩ := hne
    have hδ : 0 ≤ δ :=
      (sum_nonneg fun ω _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]).trans
        (hmarg i₀)
    have hconst :
        measureProb (A.run step H) acc =
          ∑ ω : Ω, (ν ω).toReal * measureProb (A.run step H) acc := by
      rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [hconst]
    have hstd := o2h_standard step ν G (fun _ => H) S (fun _ => ()) (fun _ => A) (fun _ => acc)
      A.queries (fun _ _ => le_rfl) (fun _ _ => hinit) hagree
    refine hstd.trans ?_
    gcongr
    exact (expected_extractProb_le_mul_norm_sq step A H ν S hmarg).trans
      (mul_le_of_le_one_right hδ (pow_le_one₀ (norm_nonneg _) hinit))

/-- **Single-target uniform O2H hiding bound**: reprogramming `H` at a single uniformly random
secret `x* : ι` (independent of `H` and `A`) changes acceptance probability by at most
`2 * q / √|ι|` for subnormalized `‖A.init‖ ≤ 1`. -/
theorem o2h_single_target_hiding
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (v : ι → α) (acc : Finset (ι × V × W)) :
    |(∑ x : ι,
        ((Fintype.card ι : ℝ)⁻¹) *
          measureProb (A.run step (Function.update H x (v x))) acc) -
      measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) / Real.sqrt (Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hinit0 : A.init = 0 := by
      ext ⟨i, _, _⟩
      exact IsEmpty.elim' inferInstance i
    have hrun0 : A.run step H = 0 :=
      norm_eq_zero.mp ((A.norm_run step H).trans (by rw [hinit0, norm_zero]))
    simp only [hrun0, measureProb, WithLp.ofLp_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      sum_const_zero, Finset.univ_eq_empty, sum_empty, sub_self, abs_zero]
    positivity
  · let ν : PMF ι := Cslib.Probability.PMF.uniformOfFintype ι
    have hν (x : ι) : (ν x).toReal = (Fintype.card ι : ℝ)⁻¹ := by
      simp only [ν, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    have hmarg (i : ι) : (∑ x : ι, if i ∈ ({x} : Finset ι) then (ν x).toReal else 0) ≤
        (Fintype.card ι : ℝ)⁻¹ := by
      rw [sum_eq_single i
        (fun x _ hxi => by simp only [mem_singleton, Ne.symm hxi, ↓reduceIte])
        (fun h => absurd (mem_univ i) h)]
      simp only [mem_singleton, ↓reduceIte, hν, le_rfl]
    have hbound := o2h_multi_target_hiding step A hinit H ν
      (fun x => Function.update H x (v x)) (fun x => {x})
      (fun x _ i hi => Function.update_of_ne (fun h => hi (mem_singleton.mpr h)) _ _)
      hmarg acc
    simp_rw [hν] at hbound
    refine hbound.trans_eq ?_
    rw [Real.sqrt_inv, div_eq_mul_inv]

omit [DecidableEq ι] in
/-- **Shared-RO Domain-Separated (Salted) Multi-Target O2H Hiding (zero `√τ` loss)**:
given an injective domain-separation embedding `emb : Fin τ × ι₀ ↪ ι` into an arbitrary shared
random oracle domain `ι`, reprogramming a fixed oracle `H : ι → α` on the `τ` secret inputs
`{emb (j, s j) | j : Fin τ}` for independent uniform `s : Fin τ → ι₀` changes any static `q`-query
quantum distinguisher's acceptance probability by at most `2 * q / √|ι₀|` (zero `√τ` loss) for
subnormalized `‖A.init‖ ≤ 1`. -/
theorem o2h_salted_embedded_hiding
    {τ : ℕ} {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (G : (Fin τ → ι₀) → ι → α)
    (hagree : ∀ s : Fin τ → ι₀, ∀ i : ι, (∀ j : Fin τ, emb (j, s j) ≠ i) → G s i = H i)
    (acc : Finset (ι × V × W)) :
    |(∑ s : Fin τ → ι₀,
        ((Fintype.card (Fin τ → ι₀) : ℝ)⁻¹) * measureProb (A.run step (G s)) acc) -
      measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) / Real.sqrt (Fintype.card ι₀) := by
  classical
  let ν : PMF (Fin τ → ι₀) := Cslib.Probability.PMF.uniformOfFintype (Fin τ → ι₀)
  let S (s : Fin τ → ι₀) : Finset ι := univ.image fun j : Fin τ => emb (j, s j)
  have hν (s : Fin τ → ι₀) : (ν s).toReal = (Fintype.card (Fin τ → ι₀) : ℝ)⁻¹ := by
    simp only [ν, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hmarg (i : ι) :
      (∑ s : Fin τ → ι₀, if i ∈ S s then (ν s).toReal else 0) ≤ (Fintype.card ι₀ : ℝ)⁻¹ := by
    by_cases himg : ∃ p : Fin τ × ι₀, emb p = i
    · obtain ⟨⟨j₀, x₀⟩, rfl⟩ := himg
      have hmem (s : Fin τ → ι₀) : emb (j₀, x₀) ∈ S s ↔ x₀ = s j₀ := by
        simp only [S, mem_image, mem_univ, true_and, emb.injective.eq_iff, Prod.mk.injEq]
        exact ⟨fun ⟨j, hj, hx⟩ => by rw [← hj, hx], fun hx => ⟨j₀, rfl, hx.symm⟩⟩
      simp_rw [hmem, hν]
      exact (sum_pi_eval_eq_inv j₀ x₀).le
    · have hzero (s : Fin τ → ι₀) : i ∉ S s := fun hs => by
        simp only [S, mem_image, mem_univ, true_and] at hs
        obtain ⟨j, hj⟩ := hs
        exact himg ⟨(j, s j), hj⟩
      have hsum0 : (∑ s : Fin τ → ι₀, if i ∈ S s then (ν s).toReal else 0) = 0 :=
        sum_eq_zero fun s _ => by simp only [hzero s, ↓reduceIte]
      rw [hsum0]
      positivity
  have hbound := o2h_multi_target_hiding step A hinit H ν G S
    (fun s _ i hi => hagree s i fun j hj => hi (mem_image.mpr ⟨j, mem_univ _, hj⟩))
    hmarg acc
  simp_rw [hν] at hbound
  refine hbound.trans_eq ?_
  rw [Real.sqrt_inv, div_eq_mul_inv]

/-- Reprogram oracle `H` at the `τ` embedded salted inputs `emb (j, s j)` to values `y j`. -/
@[expose] noncomputable def reprogSaltedOracle {τ : ℕ} {ι₀ : Type*}
    (emb : Fin τ × ι₀ ↪ ι) (s : Fin τ → ι₀) (H : ι → α) (y : Fin τ → α) : ι → α :=
  Function.extend (fun j : Fin τ => emb (j, s j)) y H

omit [Fintype ι] [DecidableEq ι] in
/-- Evaluating `reprogSaltedOracle` at the `j`-th embedded salted input returns `y j`. -/
theorem reprogSaltedOracle_at {τ : ℕ} {ι₀ : Type*}
    (emb : Fin τ × ι₀ ↪ ι) (s : Fin τ → ι₀) (H : ι → α) (y : Fin τ → α) (j : Fin τ) :
    reprogSaltedOracle emb s H y (emb (j, s j)) = y j :=
  Function.Injective.extend_apply
    (fun _ _ h => congrArg Prod.fst (emb.injective h)) y H j

omit [Fintype ι] [DecidableEq ι] in
/-- Outside the `τ` embedded salted inputs, `reprogSaltedOracle` agrees with `H`. -/
theorem reprogSaltedOracle_of_ne {τ : ℕ} {ι₀ : Type*}
    (emb : Fin τ × ι₀ ↪ ι) (s : Fin τ → ι₀) (H : ι → α) (y : Fin τ → α) {i : ι}
    (hne : ∀ j : Fin τ, emb (j, s j) ≠ i) :
    reprogSaltedOracle emb s H y i = H i :=
  Function.extend_apply' y H i (fun ⟨j, hj⟩ => hne j hj)

omit [Fintype ι] [DecidableEq ι] in
/-- Simultaneous salted reprogramming and reading back the original `τ` values is an involution on
`(ι → α) × (Fin τ → α)`. -/
theorem reprogSalted_involutive {τ : ℕ} {ι₀ : Type*}
    (emb : Fin τ × ι₀ ↪ ι) (s : Fin τ → ι₀) :
    Function.Involutive
      (fun p : (ι → α) × (Fin τ → α) =>
        (reprogSaltedOracle emb s p.1 p.2, fun j => p.1 (emb (j, s j)))) := fun p => by
  refine Prod.ext (funext fun i => ?_) (funext fun j => reprogSaltedOracle_at emb s p.1 p.2 j)
  dsimp only
  by_cases hex : ∃ j : Fin τ, emb (j, s j) = i
  · obtain ⟨j, rfl⟩ := hex
    exact reprogSaltedOracle_at emb s _ _ j
  · have hne : ∀ j : Fin τ, emb (j, s j) ≠ i := fun j hj => hex ⟨j, hj⟩
    rw [reprogSaltedOracle_of_ne emb s _ _ hne, reprogSaltedOracle_of_ne emb s _ _ hne]

/-- Lift a uniform pointwise bound `|f b - g b| ≤ B` over a nonempty finite type `β` to
`|(𝔼 b, f b) - (𝔼 b, g b)| ≤ B`. -/
theorem abs_expect_sub_le {β : Type*} [Fintype β] [Nonempty β]
    (f g : β → ℝ) {B : ℝ} (h : ∀ b, |f b - g b| ≤ B) :
    |(𝔼 b : β, f b) - (𝔼 b : β, g b)| ≤ B := by
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ => h b)

/-- **Uniform Shared-RO Salted Output-Hiding Corollary**:
sampling a uniform random oracle `H : ι → α` and `τ` independent uniform secrets `s : Fin τ → ι₀`
embedded via `emb : Fin τ × ι₀ ↪ ι`, running a static `q`-query quantum distinguisher
`A (fun j => H (emb (j, s j)))` with oracle access to `H` is indistinguishable from giving `A`
fresh independent uniform outputs `y : Fin τ → α` with advantage at most `2 * q / √|ι₀|` (zero
`√τ` loss). -/
theorem o2h_salted_ro_output_hiding
    {τ : ℕ} {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀] [Fintype α] [Nonempty α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W) (acc : (Fin τ → α) → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ y : Fin τ → α, (A y).queries ≤ q)
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) :
    |(𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀,
        measureProb ((A (fun j => H (emb (j, s j)))).run step H)
          (acc (fun j => H (emb (j, s j))))) -
      (𝔼 H : ι → α, 𝔼 y : Fin τ → α, measureProb ((A y).run step H) (acc y))| ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card ι₀) := by
  classical
  let evalAt (H : ι → α) (y : Fin τ → α) : ℝ := measureProb ((A y).run step H) (acc y)
  have hswap (s : Fin τ → ι₀) :
      (𝔼 H : ι → α, evalAt H (fun j => H (emb (j, s j)))) =
        𝔼 H : ι → α, 𝔼 y : Fin τ → α, evalAt (reprogSaltedOracle emb s H y) y := by
    let e := Function.Involutive.toPerm _ (reprogSalted_involutive (α := α) emb s)
    calc
      (𝔼 H : ι → α, evalAt H (fun j => H (emb (j, s j))))
          = 𝔼 p : (ι → α) × (Fin τ → α), evalAt p.1 (fun j => p.1 (emb (j, s j))) :=
        (Fintype.expect_comp_fst (fun H => evalAt H (fun j => H (emb (j, s j))))).symm
      _ = 𝔼 p : (ι → α) × (Fin τ → α), evalAt (reprogSaltedOracle emb s p.1 p.2) p.2 := by
        refine (Fintype.expect_equiv e _ _ fun p => ?_).symm
        change evalAt (reprogSaltedOracle emb s p.1 p.2) p.2 =
          evalAt (e p).1 (fun j => (e p).1 (emb (j, s j)))
        have hy : (fun j => (e p).1 (emb (j, s j))) = p.2 :=
          funext fun j => reprogSaltedOracle_at emb s p.1 p.2 j
        rw [hy]
        rfl
      _ = 𝔼 H : ι → α, 𝔼 y : Fin τ → α, evalAt (reprogSaltedOracle emb s H y) y :=
        Fintype.expect_prod_type _
  have hreal_eq :
      (𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀, evalAt H (fun j => H (emb (j, s j)))) =
        𝔼 H : ι → α, 𝔼 y : Fin τ → α, 𝔼 s : Fin τ → ι₀,
          evalAt (reprogSaltedOracle emb s H y) y := by
    rw [Finset.expect_comm]
    simp_rw [hswap]
    rw [Finset.expect_comm]
    exact expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
  change |(𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀, evalAt H (fun j => H (emb (j, s j)))) -
      (𝔼 H : ι → α, 𝔼 y : Fin τ → α, evalAt H y)| ≤ _
  rw [hreal_eq]
  refine abs_expect_sub_le _ _ fun H => abs_expect_sub_le _ _ fun y => ?_
  have hsub := o2h_salted_embedded_hiding emb step (A y) (hinit y) H
    (fun s => reprogSaltedOracle emb s H y)
    (fun s i hne => reprogSaltedOracle_of_ne emb s H y hne) (acc y)
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
  have hqR : ((A y).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq y)
  exact hsub.trans (by gcongr)

end TargetHiding

/-! ### Concrete Non-Vacuity Witnesses (`0 < LHS ≤ RHS < 1`) -/

section NonVacuity

private theorem sqrt_sixteen : Real.sqrt (16 : ℝ) = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem oneQuery_bool_measureProb {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) (G : α → Bool) :
    measureProb
      (({ queries := 1
          init := ket (x₀, false, ())
          unitary := fun _ => LinearIsometry.id } :
          QuantumOracleAlg α Bool Unit).run addStep G)
      {(x₀, true, ())} = if G x₀ = true then (1 : ℝ) else 0 := by
  rw [measureProb, sum_singleton]
  change ‖(valueOracle addStep G (ket (x₀, false, ()))).ofLp (x₀, true, ())‖ ^ 2 = _
  rw [valueOracle_apply, addStep_apply, ket_apply]
  cases hG : G x₀
  · have htf : (true : Bool) - false = true := rfl
    rw [htf]
    simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_false, false_and,
      ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  · have htt : (true : Bool) - true = false := rfl
    rw [htt]
    simp only [↓reduceIte, norm_one, one_pow]

-- Single-target O2H witness (`N = 16`, `q = 1`): `0 < 1/16 = LHS ≤ RHS = 1/2 < 1`.
private example :
    ∃ (A : QuantumOracleAlg (Fin 16) Bool Unit) (H v : Fin 16 → Bool)
      (acc : Finset (Fin 16 × Bool × Unit)),
      A.queries = 1 ∧ ‖A.init‖ = 1 ∧
        let lhs := |(∑ x : Fin 16, ((16 : ℝ)⁻¹) *
            measureProb (A.run addStep (Function.update H x (v x))) acc) -
          measureProb (A.run addStep H) acc|
        let rhs := 2 * (A.queries : ℝ) / Real.sqrt (Fintype.card (Fin 16))
        lhs = (1 : ℝ) / 16 ∧ rhs = (1 : ℝ) / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let A : QuantumOracleAlg (Fin 16) Bool Unit :=
    { queries := 1, init := ket ((0 : Fin 16), false, ()), unitary := fun _ => LinearIsometry.id }
  let H : Fin 16 → Bool := fun _ => false
  let v : Fin 16 → Bool := fun _ => true
  let acc : Finset (Fin 16 × Bool × Unit) := {((0 : Fin 16), true, ())}
  have hH : measureProb (A.run addStep H) acc = 0 := by
    change measureProb _ {((0 : Fin 16), true, ())} = 0
    rw [oneQuery_bool_measureProb (0 : Fin 16) H]
    rfl
  have hsum :
      (∑ x : Fin 16, ((16 : ℝ)⁻¹) * measureProb (A.run addStep (Function.update H x (v x))) acc) =
        (1 : ℝ) / 16 := by
    rw [sum_eq_single (0 : Fin 16)
      (fun x _ hx => by
        rw [show measureProb (A.run addStep (Function.update H x (v x))) acc = _ from
          oneQuery_bool_measureProb (0 : Fin 16) (Function.update H x (v x)),
          Function.update_of_ne (Ne.symm hx)]
        simp only [H, Bool.false_eq_true, ↓reduceIte, mul_zero])
      (fun h => absurd (mem_univ (0 : Fin 16)) h)]
    rw [show measureProb (A.run addStep (Function.update H 0 (v 0))) acc = _ from
      oneQuery_bool_measureProb (0 : Fin 16) (Function.update H 0 (v 0)), Function.update_self]
    simp only [v, ↓reduceIte, mul_one, one_div]
  have hbound := o2h_single_target_hiding addStep A (norm_ket _).le H v acc
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hbound
  have hlhs : |(∑ x : Fin 16, ((16 : ℝ)⁻¹) *
      measureProb (A.run addStep (Function.update H x (v x))) acc) -
      measureProb (A.run addStep H) acc| = (1 : ℝ) / 16 := by
    rw [hsum, hH]
    norm_num
  have hrhs : 2 * (A.queries : ℝ) / Real.sqrt (Fintype.card (Fin 16)) = (1 : ℝ) / 2 := by
    dsimp only [A]
    rw [Fintype.card_fin]
    norm_num [sqrt_sixteen]
  refine ⟨A, H, v, acc, rfl, norm_ket _, hlhs, hrhs, hlhs ▸ by norm_num, ?_, hrhs ▸ by norm_num⟩
  dsimp only [A]
  rw [Fintype.card_fin]
  exact hbound

-- Salted multi-target O2H witness (`τ = 2`, `|ι₀| = 16`, `q = 1`): `0 < 1/16 ≤ 1/2 < 1`.
private example :
    ∃ (A : QuantumOracleAlg (Fin 2 × Fin 16) Bool Unit)
      (H : Fin 2 × Fin 16 → Bool)
      (G : (Fin 2 → Fin 16) → Fin 2 × Fin 16 → Bool)
      (acc : Finset ((Fin 2 × Fin 16) × Bool × Unit)),
      A.queries = 1 ∧ ‖A.init‖ = 1 ∧
        (∀ s p, (∀ j : Fin 2, (j, s j) ≠ p) → G s p = H p) ∧
        let lhs := |(∑ s : Fin 2 → Fin 16,
            ((Fintype.card (Fin 2 → Fin 16) : ℝ)⁻¹) * measureProb (A.run addStep (G s)) acc) -
          measureProb (A.run addStep H) acc|
        let rhs := 2 * (A.queries : ℝ) / Real.sqrt (Fintype.card (Fin 16))
        lhs = (1 : ℝ) / 16 ∧ rhs = (1 : ℝ) / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let A : QuantumOracleAlg (Fin 2 × Fin 16) Bool Unit :=
    { queries := 1
      init := ket (((0 : Fin 2), (0 : Fin 16)), false, ())
      unitary := fun _ => LinearIsometry.id }
  let H : Fin 2 × Fin 16 → Bool := fun _ => false
  let G : (Fin 2 → Fin 16) → Fin 2 × Fin 16 → Bool :=
    fun s p => decide (p.2 = s p.1)
  let acc : Finset ((Fin 2 × Fin 16) × Bool × Unit) :=
    {(((0 : Fin 2), (0 : Fin 16)), true, ())}
  have hagree : ∀ s p, (∀ j : Fin 2, (j, s j) ≠ p) → G s p = H p := fun s p hne => by
    have hneq : p.2 ≠ s p.1 := fun h => hne p.1 (Prod.ext rfl h.symm)
    simp only [G, H, decide_eq_false_iff_not, hneq, not_false_eq_true]
  have hH : measureProb (A.run addStep H) acc = 0 := by
    rw [show measureProb (A.run addStep H) acc = _ from
      oneQuery_bool_measureProb ((0 : Fin 2), (0 : Fin 16)) H]
    rfl
  have hsum :
      (∑ s : Fin 2 → Fin 16,
          ((Fintype.card (Fin 2 → Fin 16) : ℝ)⁻¹) * measureProb (A.run addStep (G s)) acc) =
        (1 : ℝ) / 16 := by
    have hpt (s : Fin 2 → Fin 16) :
        measureProb (A.run addStep (G s)) acc = if (0 : Fin 16) = s 0 then (1 : ℝ) else 0 := by
      rw [show measureProb (A.run addStep (G s)) acc = _ from
        oneQuery_bool_measureProb ((0 : Fin 2), (0 : Fin 16)) (G s)]
      by_cases hs : (0 : Fin 16) = s 0
      · simp only [G, hs, decide_true, ↓reduceIte]
      · simp only [G, hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp_rw [hpt, mul_ite, mul_one, mul_zero]
    rw [sum_pi_eval_eq_inv (0 : Fin 2) (0 : Fin 16), Fintype.card_fin]
    norm_num
  have hbound := o2h_salted_embedded_hiding (Function.Embedding.refl (Fin 2 × Fin 16))
    addStep A (norm_ket _).le H G hagree acc
  have hlhs : |(∑ s : Fin 2 → Fin 16,
      ((Fintype.card (Fin 2 → Fin 16) : ℝ)⁻¹) * measureProb (A.run addStep (G s)) acc) -
      measureProb (A.run addStep H) acc| = (1 : ℝ) / 16 := by
    rw [hsum, hH]
    norm_num
  have hrhs : 2 * (A.queries : ℝ) / Real.sqrt (Fintype.card (Fin 16)) = (1 : ℝ) / 2 := by
    dsimp only [A]
    rw [Fintype.card_fin]
    norm_num [sqrt_sixteen]
  exact ⟨A, H, G, acc, rfl, norm_ket _, hagree, hlhs, hrhs,
    hlhs ▸ by norm_num, hbound, hrhs ▸ by norm_num⟩

-- Semi-classical O2H witness (`N = 16`, `q = 1`, `S = {0}`): `0 < 1/16 ≤ 1/2 < 1`.
private example :
    ∃ (A : QuantumOracleAlg (Fin 16) Bool Unit) (G H : Fin 16 → Bool) (S : Finset (Fin 16))
      (acc : Finset (Fin 16 × Bool × Unit)),
      A.queries = 1 ∧ ‖A.init‖ = 1 ∧ (∀ i ∉ S, G i = H i) ∧
        let lhs := |measureProb (A.run addStep G) acc - measureProb (A.run addStep H) acc|
        let rhs := 2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb addStep A H S)
        lhs = (1 : ℝ) / 16 ∧ rhs = (1 : ℝ) / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let ψ0 : ValueState (Fin 16) Bool Unit :=
    WithLp.toLp 2 fun (_, y, _) => if y = false then (((1 : ℝ) / 4 : ℝ) : ℂ) else 0
  have hnorm0 : ‖ψ0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner (i : Fin 16) :
        ∑ vw : Bool × Unit, ‖ψ0.ofLp (i, vw)‖ ^ 2 = (1 : ℝ) / 16 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
      simp only [ψ0, Bool.true_eq_false, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_add,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  let A : QuantumOracleAlg (Fin 16) Bool Unit :=
    { queries := 1, init := ψ0, unitary := fun _ => LinearIsometry.id }
  let H : Fin 16 → Bool := fun _ => false
  let G : Fin 16 → Bool := Function.update H 0 true
  let S : Finset (Fin 16) := {0}
  let acc : Finset (Fin 16 × Bool × Unit) := {((0 : Fin 16), true, ())}
  have hagree : ∀ i ∉ S, G i = H i := fun i hi =>
    Function.update_of_ne (fun h => hi (mem_singleton.mpr h)) _ _
  have hH : measureProb (A.run addStep H) acc = 0 := by
    rw [measureProb, sum_singleton]
    change ‖(valueOracle addStep H ψ0).ofLp ((0 : Fin 16), true, ())‖ ^ 2 = 0
    rw [valueOracle_apply, addStep_apply, show (true : Bool) - H 0 = true from rfl]
    simp only [ψ0, Bool.true_eq_false, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  have hG : measureProb (A.run addStep G) acc = (1 : ℝ) / 16 := by
    rw [measureProb, sum_singleton]
    change ‖(valueOracle addStep G ψ0).ofLp ((0 : Fin 16), true, ())‖ ^ 2 = (1 : ℝ) / 16
    rw [valueOracle_apply, addStep_apply]
    have hsub : (true : Bool) - G 0 = false := by
      simp only [G, Function.update_self]
      rfl
    rw [hsub]
    simp only [ψ0, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hfind : semiClassicalFindProb addStep A H S = (1 : ℝ) / 16 := by
    simp only [semiClassicalFindProb, A, range_one, sum_singleton, runPunctured,
      LinearIsometry.id_apply, norm_sq_setQueryProj, S, sum_singleton]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    simp only [querySlice_apply, ψ0, Bool.true_eq_false, ↓reduceIte, norm_zero,
      zero_pow two_ne_zero, zero_add, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hbound := o2h_semiclassical_prob addStep A hnorm0.le hagree acc
  have hlhs : |measureProb (A.run addStep G) acc - measureProb (A.run addStep H) acc| =
      (1 : ℝ) / 16 := by
    rw [hG, hH]
    norm_num
  have hrhs : 2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb addStep A H S) =
      (1 : ℝ) / 2 := by
    rw [hfind]
    simp only [A]
    norm_num [sqrt_sixteen]
  exact ⟨A, G, H, S, acc, rfl, hnorm0, hagree, hlhs, hrhs,
    hlhs ▸ by norm_num, hbound, hrhs ▸ by norm_num⟩

end NonVacuity

end Cslib.Crypto.QROM
