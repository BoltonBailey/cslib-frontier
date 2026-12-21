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
import Mathlib.Algebra.Ring.BooleanRing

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
  have hmap := congrArg (fun p => (p x₀).toReal)
    (Cslib.Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin τ => ι₀) j₀)
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])] at hmap
  simpa [Cslib.Probability.PMF.uniformOfFintype_apply, apply_ite ENNReal.toReal] using hmap

omit [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] in
private theorem measureProb_of_isEmpty [IsEmpty ι]
    (ψ : ValueState ι V W) (acc : Finset (ι × V × W)) :
    measureProb ψ acc = 0 := by
  simp [measureProb, Finset.eq_empty_of_isEmpty acc]

private theorem expected_extractProb_le_mul_norm_sq
    {Ω : Type*} [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α)
    (ν : PMF Ω) (S : Ω → Finset ι) {δ : ℝ}
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ) :
    ∑ ω : Ω, (ν ω).toReal * extractProb step A H (S ω) ≤ δ * ‖A.init‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp [extractProb, ← measureProb_univ, measureProb_of_isEmpty]
  · have hδ : 0 ≤ δ := (sum_nonneg fun ω _ => by split_ifs <;> positivity).trans (hmarg i₀)
    by_cases hq : A.queries = 0
    · simp only [extractProb, hq, ↓reduceIte, mul_zero, sum_const_zero]
      positivity
    · simp_rw [extractProb, ite_eq_right hq, mul_left_comm _ (A.queries : ℝ)⁻¹, ← mul_sum,
        mul_sum (s := range A.queries)]
      rw [sum_comm]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => δ * ‖A.init‖ ^ 2) fun t _ => ?_)
        (by positivity)).trans_eq (by simp [Nat.cast_ne_zero (R := ℝ).mpr hq])
      rw [← A.norm_runAt step H t, ← sum_sq_norm_querySlice, mul_sum]
      refine ((sum_congr rfl fun ω _ => by
        rw [norm_sq_setQueryProj, mul_sum, ← univ_inter (S ω), ← sum_ite_mem]).trans
          sum_comm).trans_le
        (sum_le_sum fun i _ => by
          simpa only [sum_mul, ite_mul, zero_mul] using
            mul_le_mul_of_nonneg_right (hmarg i) (sq_nonneg _))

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
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp only [measureProb_of_isEmpty, mul_zero, sum_const_zero, sub_self, abs_zero]
    positivity
  · have hδ : 0 ≤ δ := (sum_nonneg fun ω _ => by split_ifs <;> positivity).trans (hmarg i₀)
    rw [show measureProb (A.run step H) acc = ∑ ω, (ν ω).toReal * measureProb (A.run step H) acc by
      rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]]
    refine (o2h_standard step ν G (fun _ => H) S (fun _ => ()) (fun _ => A) (fun _ => acc)
      A.queries (fun _ _ => le_rfl) (fun _ _ => hinit) hagree).trans ?_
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
  · simp only [measureProb_of_isEmpty, mul_zero, sum_const_zero, sub_self, abs_zero]
    positivity
  · simpa only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Real.sqrt_inv, div_eq_mul_inv] using
      o2h_multi_target_hiding step A hinit H (Cslib.Probability.PMF.uniformOfFintype ι)
        (fun x => Function.update H x (v x)) (fun x => {x})
        (fun x _ i hi => Function.update_of_ne (by simpa using hi) _ _)
        (δ := (Fintype.card ι : ℝ)⁻¹)
        (fun i => by simp [Cslib.Probability.PMF.uniformOfFintype_apply]) acc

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
  simpa only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Real.sqrt_inv, div_eq_mul_inv] using
    o2h_multi_target_hiding step A hinit H (Cslib.Probability.PMF.uniformOfFintype (Fin τ → ι₀)) G
      (fun s => univ.image fun j => emb (j, s j))
      (fun s _ i hi => hagree s i fun j hj => hi (mem_image.mpr ⟨j, mem_univ _, hj⟩))
      (δ := (Fintype.card ι₀ : ℝ)⁻¹) (fun i => by
        by_cases himg : ∃ p : Fin τ × ι₀, emb p = i
        · obtain ⟨⟨j₀, x₀⟩, rfl⟩ := himg
          have hmem (s : Fin τ → ι₀) :
              emb (j₀, x₀) ∈ univ.image (fun j => emb (j, s j)) ↔ x₀ = s j₀ := by
            simp only [mem_image, mem_univ, true_and, emb.injective.eq_iff, Prod.mk.injEq]
            exact ⟨fun ⟨_, hj, hx⟩ => hj ▸ hx.symm, fun hx => ⟨j₀, rfl, hx.symm⟩⟩
          simpa only [hmem, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast] using (sum_pi_eval_eq_inv j₀ x₀).le
        · rw [sum_eq_zero fun s _ => ite_eq_right fun hs =>
            (mem_image.mp hs).elim fun j ⟨_, hj⟩ => himg ⟨(j, s j), hj⟩]
          positivity) acc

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
        (reprogSaltedOracle emb s p.1 p.2, fun j => p.1 (emb (j, s j)))) := fun p =>
  Prod.ext (funext fun i => by
    by_cases hex : ∃ j : Fin τ, emb (j, s j) = i
    · obtain ⟨j, rfl⟩ := hex
      exact reprogSaltedOracle_at emb s _ _ j
    · exact (reprogSaltedOracle_of_ne emb s _ _ fun j hj => hex ⟨j, hj⟩).trans
        (reprogSaltedOracle_of_ne emb s _ _ fun j hj => hex ⟨j, hj⟩))
    (funext fun j => reprogSaltedOracle_at emb s p.1 p.2 j)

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
    rw [← Fintype.expect_comp_fst (β := Fin τ → α),
      ← Fintype.expect_prod_type (fun p : (ι → α) × (Fin τ → α) =>
        evalAt (reprogSaltedOracle emb s p.1 p.2) p.2)]
    exact (Fintype.expect_equiv e _ _ fun p => by simp [e, reprogSaltedOracle_at]).symm
  change |(𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀, evalAt H (fun j => H (emb (j, s j)))) -
      (𝔼 H : ι → α, 𝔼 y : Fin τ → α, evalAt H y)| ≤ _
  rw [Finset.expect_comm, expect_congr rfl fun s _ => hswap s, Finset.expect_comm,
    expect_congr rfl fun _ _ => Finset.expect_comm _ _ _]
  refine abs_expect_sub_le _ _ fun H => abs_expect_sub_le _ _ fun y => ?_
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
  exact (o2h_salted_embedded_hiding emb step (A y) (hinit y) H
    (fun s => reprogSaltedOracle emb s H y)
    (fun s i hne => reprogSaltedOracle_of_ne emb s H y hne) (acc y)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hq y)) (by norm_num))
      (Real.sqrt_nonneg _))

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
  cases G x₀ <;> simp [show (true : Bool) - false = true from rfl,
    show (0 : Bool) = false from rfl]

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
