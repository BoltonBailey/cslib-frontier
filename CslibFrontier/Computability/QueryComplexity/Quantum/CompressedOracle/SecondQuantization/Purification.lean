/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.CondensateSandwich
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.QuasiEvenBound
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.TableRegister
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bosonic Compressed-Oracle Purification and State-Level Sandwiching

This module develops intermediate purification and state-level sandwiching machinery for the
second-quantization compressed-oracle engine (`#18368`, Slice 1), formalizing steps after
Section 9 (Lemma 9.1 and Corollary 9.1) and Section 10 (Lemma 10.4 and Theorem 10.1) of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026].

## Main definitions

* `Cslib.Quantum.CompressedOracle.SecondQuantization.strongProb`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.strongWeightS`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.strongWeightU`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.strongWeight`: probabilities of the
  `Strong` classical oracle distribution `(S, U)` ([BostanciHaferkampNirkheZhandry2026],
  Definition 5.1).
* `Cslib.Quantum.CompressedOracle.SecondQuantization.classicalPhaseOracle`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.runQueryAlg`: `T`-query quantum algorithm
  execution against a phase oracle on `((Bool × BitString n) × W)`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonStepOp`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonOracle`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.sandwichedBosonOracle`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonPurifyV1`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonPhaseV2`: the controlled bosonic step
  operator, exact momentum-basis bosonic oracle `O`, `(R, r)`-sandwiched bosonic oracle `O_{R, r}`,
  purifying isometry `V₁`, and phase oracle `V₂`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonInitState`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonPostQueryState`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.sandwichedPostQueryState`: initial and
  post-query states `|ψ_PQ⟩` and `|ψ_{R, r}⟩`.

## Main results

* `Cslib.Quantum.CompressedOracle.SecondQuantization.sum_strongWeight`: normalization
  `∑ s, ∑ u, strongWeight κ n ℓ s u = 1` of the `Strong` distribution.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonPurifyV1_conj_phaseV2_eq_bosonOracle`:
  intermediate step (after [BostanciHaferkampNirkheZhandry2026], Corollary 9.1) proving
  `V₁ᴴ V₂ V₁ = O`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.expected_succ_prob_eq_norm_sq`:
  intermediate step (after [BostanciHaferkampNirkheZhandry2026], Lemma 9.1) equating expected
  distinct-sampling success probability over `(S, U) ~ Strong` to the squared norm of `Π_succ` on
  `|ψ_PQ⟩`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.norm_bosonPostQueryState_sub_sandwiched_le`:
  intermediate step (after [BostanciHaferkampNirkheZhandry2026], Lemma 10.4 and Theorem 10.1)
  proving `‖|ψ_PQ⟩ - |ψ_{R, r}⟩‖ ≤ ι ‖ψ₀‖` via a `2^((n + 2) * T)` path union bound for general
  contraction step operators `stepU`.

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Sections 9 and 10
-/

public section

namespace Cslib.Quantum.CompressedOracle.SecondQuantization

open Matrix Finset Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
  Cslib.Quantum.CompressedOracle
open scoped BigOperators Kronecker

private theorem prodState_sub_right {α β : Type*} (u : EuclideanSpace ℂ α)
    (v₁ v₂ : EuclideanSpace ℂ β) :
    prodState u v₁ - prodState u v₂ = prodState u (v₁ - v₂) := by
  ext p
  simp [mul_sub]

/-- Action of a Kronecker-product matrix as a Euclidean linear map on a product state. -/
theorem kronecker_toEuclideanLin_prodState {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    (A ⊗ₖ B).toEuclideanLin (prodState u v) =
      prodState (A.toEuclideanLin u) (B.toEuclideanLin v) := by
  ext p
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, kronecker_mulVec_prodState, prodState_apply]

/-! ### Strong oracle distribution and generic `T`-query runner -/

section StrongDistribution

/-- Bernoulli probability `p_y^{(S)} = (1 / 2) exp(-κ γ_y^{(S)})` that `U(y) = 1` under the
`Strong` distribution ([BostanciHaferkampNirkheZhandry2026], Definition 5.1). -/
@[expose] noncomputable def strongProb (κ : ℝ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (y : BitString n) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-κ * gammaWeight n ℓ s y)

/-- Nonnegativity of `strongProb`. -/
theorem strongProb_nonneg (κ : ℝ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ) (y : BitString n) :
    0 ≤ strongProb κ n ℓ s y := by
  unfold strongProb
  positivity

private theorem strongProb_le_half {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (y : BitString n) :
    strongProb κ n ℓ s y ≤ 1 / 2 := by
  unfold strongProb
  have hexp : Real.exp (-κ * gammaWeight n ℓ s y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hκ (gammaWeight_nonneg n ℓ s y)])
  linarith

/-- Upper bound `strongProb κ n ℓ s y ≤ 1` for `0 ≤ κ`. -/
theorem strongProb_le_one {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (y : BitString n) :
    strongProb κ n ℓ s y ≤ 1 :=
  (strongProb_le_half hκ n ℓ s y).trans (by norm_num)

/-- Marginal probability of multiset `s : Sym (BitString n) ℓ` when `ℓ` strings are sampled
independently and uniformly from `BitString n`. -/
@[expose] noncomputable def strongWeightS (n ℓ : ℕ) (s : Sym (BitString n) ℓ) : ℝ :=
  ((symFiber s).card : ℝ) / ((2 : ℝ) ^ n) ^ ℓ

/-- Conditional probability of truth table `u : BitString n → Bool` given multiset `s`. -/
@[expose] noncomputable def strongWeightU (κ : ℝ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) : ℝ :=
  ∏ y : BitString n, if u y then strongProb κ n ℓ s y else 1 - strongProb κ n ℓ s y

/-- Joint probability mass `Pr_{(S, U) ~ Strong}[(S, U) = (s, u)]`. -/
@[expose] noncomputable def strongWeight (κ : ℝ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) : ℝ :=
  strongWeightS n ℓ s * strongWeightU κ n ℓ s u

/-- Nonnegativity of `strongWeightU` for `0 ≤ κ`. -/
theorem strongWeightU_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) :
    0 ≤ strongWeightU κ n ℓ s u := by
  refine Finset.prod_nonneg fun y _ => ?_
  split_ifs
  · exact strongProb_nonneg κ n ℓ s y
  · linarith [strongProb_le_one hκ n ℓ s y]

/-- Nonnegativity of `strongWeight` for `0 ≤ κ`. -/
theorem strongWeight_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) :
    0 ≤ strongWeight κ n ℓ s u :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (strongWeightU_nonneg hκ n ℓ s u)

/-- Marginal normalization: `∑ s, strongWeightS n ℓ s = 1`. -/
theorem sum_strongWeightS (n ℓ : ℕ) :
    ∑ s : Sym (BitString n) ℓ, strongWeightS n ℓ s = 1 := by
  simp only [strongWeightS, ← Finset.sum_div, ← Nat.cast_sum]
  have hfib : ∑ s : Sym (BitString n) ℓ, (symFiber s).card = (2 ^ n) ^ ℓ := by
    have hsf (s : Sym (BitString n) ℓ) :
        symFiber s = univ.filter fun a : Fin ℓ → BitString n => tupleToSym a = s := by
      ext a; simp [mem_symFiber]
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (univ : Finset (Fin ℓ → BitString n))) (t := (univ : Finset (Sym (BitString n) ℓ)))
      (f := tupleToSym) (fun _ _ => mem_univ _)
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    simp_rw [hsf]
    exact h.symm
  rw [hfib]
  push_cast
  exact div_self (by positivity)

/-- Conditional normalization: `∑ u, strongWeightU κ n ℓ s u = 1` for every `s`. -/
theorem sum_strongWeightU (κ : ℝ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ) :
    ∑ u : BitString n → Bool, strongWeightU κ n ℓ s u = 1 := by
  simp only [strongWeightU]
  rw [← Fintype.prod_sum (fun (y : BitString n) (b : Bool) =>
    if b then strongProb κ n ℓ s y else 1 - strongProb κ n ℓ s y)]
  exact Finset.prod_eq_one fun y _ => by simp

/-- Joint normalization: `∑ s, ∑ u, strongWeight κ n ℓ s u = 1`, verifying together with
`strongWeight_nonneg` that `strongWeight` is a probability distribution over `(S, U)`. -/
theorem sum_strongWeight (κ : ℝ) (n ℓ : ℕ) :
    ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool, strongWeight κ n ℓ s u = 1 := by
  simp only [strongWeight, ← Finset.mul_sum, sum_strongWeightU, mul_one, sum_strongWeightS]

/-- Classical phase oracle `|b, y, w⟩ ↦ (-1)^{b · U(y)} |b, y, w⟩` on
`((Bool × BitString n) × W)`. -/
@[expose] def classicalPhaseOracle {n : ℕ} {W : Type*} [DecidableEq W]
    (U : BitString n → Bool) :
    Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ :=
  diagonal fun ⟨⟨b, y⟩, _⟩ => if b && U y then (-1 : ℂ) else 1

/-- The phase-oracle diagonal matrix `classicalPhaseOracle F` is unitary. -/
theorem classicalPhaseOracle_mem_unitaryGroup {n : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (F : BitString n → Bool) :
    classicalPhaseOracle (W := W) F ∈ unitaryGroup ((Bool × BitString n) × W) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hconj : (classicalPhaseOracle (W := W) F)ᴴ = classicalPhaseOracle (W := W) F := by
    ext a b; simp only [conjTranspose_apply, classicalPhaseOracle, diagonal_apply]
    by_cases h : a = b
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have hsq : classicalPhaseOracle (W := W) F * classicalPhaseOracle (W := W) F = 1 := by
    ext a b
    simp only [classicalPhaseOracle, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst h; split_ifs <;> simp
    · simp [h]
  rw [hconj, hsq]

/-- Generic `T`-query algorithm runner applying `stepU t * O` sequentially for `t = 0, …, T - 1`. -/
@[expose] noncomputable def runQueryAlg {α : Type*} [Fintype α] [DecidableEq α] :
    (T : ℕ) → (Fin T → Matrix α α ℂ) → Matrix α α ℂ →
      EuclideanSpace ℂ α → EuclideanSpace ℂ α
  | 0, _, _, ψ => ψ
  | t + 1, stepU, O, ψ =>
    (stepU (Fin.last t) * O).toEuclideanLin (runQueryAlg t (fun i => stepU i.castSucc) O ψ)

private theorem runQueryAlg_smul {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (T : ℕ) (stepU : Fin T → Matrix α α ℂ) (O : Matrix α α ℂ)
      (c : ℂ) (ψ : EuclideanSpace ℂ α),
      runQueryAlg T stepU O (c • ψ) = c • runQueryAlg T stepU O ψ
  | 0, _, _, _, _ => rfl
  | t + 1, stepU, O, c, ψ => by
    simp only [runQueryAlg, runQueryAlg_smul t (fun i => stepU i.castSucc) O c ψ, map_smul]

private theorem runQueryAlg_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {V : Matrix α α ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) :
    ∀ (T : ℕ) (stepU : Fin T → Matrix α α ℂ) (O : Matrix α α ℂ),
      (∀ t : Fin T, V * stepU t = stepU t * V) →
      ∀ (ψ : EuclideanSpace ℂ α),
      runQueryAlg T stepU (Vᴴ * O * V) ψ =
        Vᴴ.toEuclideanLin (runQueryAlg T stepU O (V.toEuclideanLin ψ))
  | 0, _, _, _, ψ => by
    simp only [runQueryAlg, ← toEuclideanLin_mul_apply, hV1, Matrix.toLpLin_one,
      LinearMap.id_apply]
  | t + 1, stepU, O, hcomm, ψ => by
    have ih := runQueryAlg_conj_unitary hV1 hV2 t (fun i => stepU i.castSucc) O
      (fun i => hcomm i.castSucc) ψ
    simp only [runQueryAlg, ih, ← toEuclideanLin_mul_apply]
    have hV_comm : Vᴴ * stepU (Fin.last t) = stepU (Fin.last t) * Vᴴ := by
      calc Vᴴ * stepU (Fin.last t)
          = Vᴴ * (stepU (Fin.last t) * (V * Vᴴ)) := by rw [hV2, Matrix.mul_one]
        _ = Vᴴ * ((stepU (Fin.last t) * V) * Vᴴ) := by rw [Matrix.mul_assoc (stepU (Fin.last t))]
        _ = Vᴴ * ((V * stepU (Fin.last t)) * Vᴴ) := by rw [hcomm]
        _ = (Vᴴ * V) * stepU (Fin.last t) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = stepU (Fin.last t) * Vᴴ := by rw [hV1, Matrix.one_mul]
    congr 2
    calc stepU (Fin.last t) * (Vᴴ * O * V) * Vᴴ
        = (stepU (Fin.last t) * Vᴴ) * O * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * stepU (Fin.last t)) * O * 1 := by rw [hV_comm, hV2]
      _ = Vᴴ * (stepU (Fin.last t) * O) := by rw [Matrix.mul_one, Matrix.mul_assoc]

end StrongDistribution

/-! ### Single-qubit and table-register bosonic purification (Corollary 9.1 & Lemma 9.1) -/

section BosonicPurification

/-- Canonical `DecidableEq` instance for the 5-factor purified bosonic Hilbert space, avoiding
Lean's default `synthInstance.maxSize` cutoff on deeply nested `Prod` types. -/
instance instDecidableEqBosonPurified (n ℓ : ℕ) (W : Type*) [DecidableEq W] :
    DecidableEq ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) :=
  @instDecidableEqProd _ _
    (@instDecidableEqProd _ _ inferInstance inferInstance)
    inferInstance

/-- Split a sum over the 5-factor purified bosonic Hilbert space into `Alg`, `U`, and `S` without
expanding `Alg = (Bool × BitString n) × W`. -/
theorem sum_bosonPurified {n ℓ : ℕ} {W M : Type*} [Fintype W] [AddCommMonoid M]
    (f : (((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ → M) :
    ∑ p, f p = ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool,
      ∑ s : Sym (BitString n) ℓ, f ((a, u), s) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

private noncomputable def v1Qubit (p : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    if !a && !b then (Real.sqrt (1 - p) : ℂ)
    else if a && b then -(Real.sqrt (1 - p) : ℂ)
    else (Real.sqrt p : ℂ)

private theorem v1Qubit_isHermitian (p : ℝ) : (v1Qubit p).IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [v1Qubit]

private theorem v1Qubit_mul_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    v1Qubit p * v1Qubit p = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, v1Qubit, Matrix.of_apply, Matrix.one_apply,
      Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, mul_neg, neg_mul, neg_neg]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ 1 - p by linarith), Real.mul_self_sqrt hp0]
    push_cast; ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm (Real.sqrt (1 - p))]
    ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm (Real.sqrt (1 - p))]
    ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ 1 - p by linarith), Real.mul_self_sqrt hp0]
    push_cast; ring

private theorem v1Qubit_mul_pauliZ_mul_v1Qubit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    v1Qubit p * pauliZ * v1Qubit p =
      ((1 - 2 * p : ℝ) : ℂ) • pauliZ +
        ((2 * Real.sqrt (p * (1 - p)) : ℝ) : ℂ) • pauliX := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, v1Qubit, pauliZ_apply, pauliX_apply,
      Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Bool.not_false,
      Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, mul_zero, add_zero, zero_add, mul_one, mul_neg,
      neg_mul, neg_neg, neg_zero]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ 1 - p by linarith), Real.mul_self_sqrt hp0]
    push_cast; ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.sqrt_mul hp0, ← Real.sqrt_mul (show 0 ≤ 1 - p by linarith), mul_comm (1 - p) p]
    push_cast; ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (show 0 ≤ 1 - p by linarith), ← Real.sqrt_mul hp0, mul_comm (1 - p) p]
    push_cast; ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ 1 - p by linarith), Real.mul_self_sqrt hp0]
    push_cast; ring

/-- Single-entry table lift of a unitary qubit matrix is a contraction (`NormBound · 1`). -/
theorem normBound_tableOp_of_unitary {n : ℕ} (y : BitString n) {M : Matrix Bool Bool ℂ}
    (hM : M ∈ unitaryGroup Bool ℂ) :
    NormBound (tableOp (W := fun _ : BitString n => Bool) y M) 1 := by
  have hmem : tableOp (W := fun _ : BitString n => Bool) y M ∈
      unitaryGroup (BitString n → Bool) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, tableOp_eq_prodOp, conjTranspose_prodOp,
      prodOp_mul]
    have hfn : (fun z =>
        (Function.update (fun _ : BitString n => (1 : Matrix Bool Bool ℂ)) y M z)ᴴ *
        Function.update (fun _ : BitString n => (1 : Matrix Bool Bool ℂ)) y M z) =
        fun _ => (1 : Matrix Bool Bool ℂ) := by
      funext z
      by_cases h : z = y
      · subst h
        simpa [mem_unitaryGroup_iff', star_eq_conjTranspose] using hM
      · simp [h]
    rw [hfn, prodOp_one]
  exact normBound_of_mem_unitaryGroup hmem

private theorem v1ProdOp_isHermitian (κ : ℝ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ) :
    (prodOp (V := fun _ : BitString n => Bool)
      (fun y => v1Qubit (strongProb κ n ℓ s y))).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_prodOp]
  congr 1
  funext y
  exact (v1Qubit_isHermitian _).eq

private theorem v1ProdOp_mul_self {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ) :
    prodOp (V := fun _ : BitString n => Bool) (fun y => v1Qubit (strongProb κ n ℓ s y)) *
      prodOp (V := fun _ : BitString n => Bool) (fun y => v1Qubit (strongProb κ n ℓ s y)) = 1 := by
  rw [prodOp_mul,
    show (fun y => v1Qubit (strongProb κ n ℓ s y) * v1Qubit (strongProb κ n ℓ s y)) =
      fun _ => (1 : Matrix Bool Bool ℂ) from funext fun y =>
        v1Qubit_mul_self (strongProb_nonneg κ n ℓ s y) (strongProb_le_one hκ n ℓ s y),
    prodOp_one]

private theorem v1ProdOp_mul_tableOp_pauliZ_mul_v1ProdOp {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (y : BitString n) :
    prodOp (V := fun _ : BitString n => Bool) (fun z => v1Qubit (strongProb κ n ℓ s z)) *
        tableOp (W := fun _ : BitString n => Bool) y pauliZ *
        prodOp (V := fun _ : BitString n => Bool) (fun z => v1Qubit (strongProb κ n ℓ s z)) =
      (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ) •
          tableOp (W := fun _ : BitString n => Bool) y pauliZ +
        (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ) •
          tableOp (W := fun _ : BitString n => Bool) y pauliX := by
  have hfn : (fun z => v1Qubit (strongProb κ n ℓ s z) *
        Function.update (fun _ : BitString n => (1 : Matrix Bool Bool ℂ)) y pauliZ z *
        v1Qubit (strongProb κ n ℓ s z)) =
      Function.update (fun _ : BitString n => (1 : Matrix Bool Bool ℂ)) y
        (v1Qubit (strongProb κ n ℓ s y) * pauliZ * v1Qubit (strongProb κ n ℓ s y)) := by
    funext z
    by_cases h : z = y
    · subst h; simp
    · simp [h, v1Qubit_mul_self (strongProb_nonneg κ n ℓ s z) (strongProb_le_one hκ n ℓ s z)]
  conv_lhs => rw [tableOp_eq_prodOp, prodOp_mul, prodOp_mul, hfn, ← tableOp_eq_prodOp]
  rw [v1Qubit_mul_pauliZ_mul_v1Qubit (strongProb_nonneg κ n ℓ s y) (strongProb_le_one hκ n ℓ s y)]
  have he0 : 1 - 2 * strongProb κ n ℓ s y = krausEigFn κ false (gammaWeight n ℓ s y) := by
    simp only [strongProb, krausEigFn]; ring
  have he1 : 2 * Real.sqrt (strongProb κ n ℓ s y * (1 - strongProb κ n ℓ s y)) =
      krausEigFn κ true (gammaWeight n ℓ s y) := by
    have h2 : 2 * Real.sqrt (strongProb κ n ℓ s y * (1 - strongProb κ n ℓ s y)) =
        Real.sqrt ((2 : ℝ) ^ 2 * (strongProb κ n ℓ s y * (1 - strongProb κ n ℓ s y))) := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h2]; simp only [strongProb, krausEigFn]; congr 1; ring
  rw [he0, he1]
  ext u₁ u₂
  simp only [tableOp_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem v1ProdOp_toEuclideanLin_ket_false {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) :
    ((prodOp (V := fun _ : BitString n => Bool)
        (fun y => v1Qubit (strongProb κ n ℓ s y))).toEuclideanLin
      (ket (fun _ => false))).ofLp u =
      (Real.sqrt (strongWeightU κ n ℓ s u) : ℂ) := by
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, ket_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte, prodOp_apply, strongWeightU]
  have hterm (y : BitString n) :
      v1Qubit (strongProb κ n ℓ s y) (u y) false =
        (Real.sqrt (if u y then strongProb κ n ℓ s y else 1 - strongProb κ n ℓ s y) : ℂ) := by
    cases u y <;> simp [v1Qubit]
  simp_rw [hterm, ← Complex.ofReal_prod]
  congr 1
  have hnn : ∀ y ∈ (univ : Finset (BitString n)),
      0 ≤ (if u y then strongProb κ n ℓ s y else 1 - strongProb κ n ℓ s y) := fun y _ => by
    split_ifs
    · exact strongProb_nonneg κ n ℓ s y
    · linarith [strongProb_le_one hκ n ℓ s y]
  exact (Real.sqrt_prod univ hnn).symm

/-- Generic controlled bosonic oracle step on
`(((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ`
applying `Z_y ⊗ op0 y + X_y ⊗ op1 y` when `b = true` and `I` when `b = false`. -/
@[expose] noncomputable def bosonStepOp {n ℓ : ℕ} {W : Type*} [DecidableEq W]
    (op0 op1 : BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  Matrix.of fun ⟨⟨⟨⟨b₁, y₁⟩, w₁⟩, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩ =>
    if ((b₁, y₁), w₁) = a₂ then
      if b₁ then
        tableOp (W := fun _ : BitString n => Bool) y₁ pauliZ u₁ u₂ * op0 y₁ s₁ s₂ +
          tableOp (W := fun _ : BitString n => Bool) y₁ pauliX u₁ u₂ * op1 y₁ s₁ s₂
      else
        if u₁ = u₂ ∧ s₁ = s₂ then 1 else 0
    else 0

/-- Exact momentum-basis bosonic oracle `O` ([BostanciHaferkampNirkheZhandry2026], Eq. (2758)). -/
noncomputable def bosonOracle (n ℓ : ℕ) {W : Type*} [DecidableEq W] (κ : ℝ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  bosonStepOp (krausOp n ℓ κ false) (krausOp n ℓ κ true)

/-- Condensate-sandwiched bosonic oracle `O_{R, r}` replacing `e_x(G̃_y^2)` by
`Con_r e_x(Con_R G̃_y^2 Con_R) Con_r`. -/
noncomputable def sandwichedBosonOracle (n ℓ : ℕ) {W : Type*} [DecidableEq W]
    (κ : ℝ) (R r : ℕ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  bosonStepOp (sandwichedKrausOp n ℓ κ R r false) (sandwichedKrausOp n ℓ κ R r true)

/-- Definitional formula for `sandwichedBosonOracle`. -/
theorem sandwichedBosonOracle_eq (n ℓ : ℕ) {W : Type*} [DecidableEq W] (κ : ℝ) (R r : ℕ) :
    sandwichedBosonOracle n ℓ (W := W) κ R r =
      bosonStepOp (sandwichedKrausOp n ℓ κ R r false) (sandwichedKrausOp n ℓ κ R r true) := by rfl

private noncomputable def bosonPurifyV1Pos (n ℓ : ℕ) {W : Type*} [DecidableEq W] (κ : ℝ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  Matrix.of fun ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩ =>
    if a₁ = a₂ ∧ s₁ = s₂ then
      prodOp (V := fun _ : BitString n => Bool) (fun y => v1Qubit (strongProb κ n ℓ s₁ y)) u₁ u₂
    else 0

/-- Full momentum-to-position purifying unitary `V₁ = V₁_pos * (1 ⊗ U_H)`. -/
noncomputable def bosonPurifyV1 (n ℓ : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (κ : ℝ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  bosonPurifyV1Pos n ℓ (W := W) κ *
    ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ fockHadamard n ℓ)

/-- Purified classical phase oracle `V₂` applying `(-1)^{b · u(y)}`. -/
def bosonPhaseV2 (n ℓ : ℕ) {W : Type*} [DecidableEq W] :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  diagonal fun ⟨⟨⟨⟨b, y⟩, _⟩, u⟩, _⟩ => if b && u y then (-1 : ℂ) else 1

private theorem bosonPurifyV1Pos_isHermitian (n ℓ : ℕ) {W : Type*} [DecidableEq W] (κ : ℝ) :
    (bosonPurifyV1Pos n ℓ (W := W) κ).IsHermitian := by
  ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
  simp only [Matrix.conjTranspose_apply, bosonPurifyV1Pos, Matrix.of_apply]
  by_cases h : a₁ = a₂ ∧ s₁ = s₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have h1 := congrFun (congrFun (v1ProdOp_isHermitian κ n ℓ s₁).eq u₁) u₂
    simpa [Matrix.conjTranspose_apply] using h1
  · have h' : ¬(a₂ = a₁ ∧ s₂ = s₁) := fun ⟨ha, hs⟩ => h ⟨ha.symm, hs.symm⟩
    simp [h, h']

private theorem bosonPurifyV1Pos_mul_self {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ) {W : Type*} [Fintype W]
    [DecidableEq W] :
    bosonPurifyV1Pos n ℓ (W := W) κ * bosonPurifyV1Pos n ℓ (W := W) κ = 1 := by
  ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
  rw [Matrix.mul_apply, sum_bosonPurified]
  simp only [bosonPurifyV1Pos, Matrix.of_apply]
  by_cases h : a₁ = a₂ ∧ s₁ = s₂
  · rcases h with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single a₁]
    · have hinner (u : BitString n → Bool) :
          ∑ s : Sym (BitString n) ℓ,
            (if a₁ = a₁ ∧ s₁ = s then
                prodOp (V := fun _ : BitString n => Bool)
                  (fun y => v1Qubit (strongProb κ n ℓ s₁ y)) u₁ u
              else 0) *
            (if a₁ = a₁ ∧ s = s₁ then
                prodOp (V := fun _ : BitString n => Bool)
                  (fun y => v1Qubit (strongProb κ n ℓ s y)) u u₂
              else 0) =
            prodOp (V := fun _ : BitString n => Bool)
              (fun y => v1Qubit (strongProb κ n ℓ s₁ y)) u₁ u *
            prodOp (V := fun _ : BitString n => Bool)
              (fun y => v1Qubit (strongProb κ n ℓ s₁ y)) u u₂ := by
        rw [Finset.sum_eq_single s₁]
        · simp only [and_self, ↓reduceIte]
        · intro s _ hs
          rw [ite_eq_right (fun h => hs h.2.symm), zero_mul]
        · simp
      have hsum_u :
          ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ,
            (if a₁ = a₁ ∧ s₁ = s then
                prodOp (V := fun _ : BitString n => Bool)
                  (fun y => v1Qubit (strongProb κ n ℓ s₁ y)) u₁ u
              else 0) *
            (if a₁ = a₁ ∧ s = s₁ then
                prodOp (V := fun _ : BitString n => Bool)
                  (fun y => v1Qubit (strongProb κ n ℓ s y)) u u₂
              else 0) =
          ∑ u : BitString n → Bool,
            prodOp (V := fun _ : BitString n => Bool)
              (fun y => v1Qubit (strongProb κ n ℓ s₁ y)) u₁ u *
            prodOp (V := fun _ : BitString n => Bool)
              (fun y => v1Qubit (strongProb κ n ℓ s₁ y)) u u₂ :=
        Finset.sum_congr rfl fun u _ => hinner u
      rw [hsum_u]
      have h1 := congrFun (congrFun (v1ProdOp_mul_self hκ n ℓ s₁) u₁) u₂
      simp only [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [h1, Matrix.one_apply]
      by_cases hu : u₁ = u₂ <;> simp [hu]
    · intro a _ ha
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [ite_eq_right (fun h => ha h.1.symm), zero_mul]
    · simp
  · rw [Matrix.one_apply, ite_eq_right (fun heq => h ⟨congrArg (·.1.1) heq, congrArg (·.2) heq⟩)]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
      Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : a₁ = a ∧ s₁ = s
    · rcases h1 with ⟨rfl, rfl⟩
      simp [h]
    · simp [h1]

private theorem bosonPurifyV1_unitary {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ) {W : Type*} [Fintype W]
    [DecidableEq W] :
    (bosonPurifyV1 n ℓ (W := W) κ)ᴴ * bosonPurifyV1 n ℓ (W := W) κ = 1 ∧
    bosonPurifyV1 n ℓ (W := W) κ * (bosonPurifyV1 n ℓ (W := W) κ)ᴴ = 1 := by
  have hH_h : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
      fockHadamard n ℓ)ᴴ = 1 ⊗ₖ fockHadamard n ℓ := by
    rw [conjTranspose_kronecker, conjTranspose_one, (fockHadamard_isHermitian n ℓ).eq]
  have hH2 : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
      fockHadamard n ℓ) * (1 ⊗ₖ fockHadamard n ℓ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, fockHadamard_mul_self, one_kronecker_one]
  have hP_h := (bosonPurifyV1Pos_isHermitian n ℓ (W := W) κ).eq
  have hP2 := bosonPurifyV1Pos_mul_self hκ n ℓ (W := W)
  constructor
  · simp only [bosonPurifyV1, conjTranspose_mul, hH_h, hP_h, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (bosonPurifyV1Pos n ℓ κ) (bosonPurifyV1Pos n ℓ κ), hP2,
      Matrix.one_mul, hH2]
  · simp only [bosonPurifyV1, conjTranspose_mul, hH_h, hP_h, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 ⊗ₖ fockHadamard n ℓ) (1 ⊗ₖ fockHadamard n ℓ), hH2,
      Matrix.one_mul, hP2]

private theorem bosonPurifyV1Pos_conj_phaseV2 {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    {W : Type*} [Fintype W] [DecidableEq W] :
    bosonPurifyV1Pos n ℓ (W := W) κ * bosonPhaseV2 n ℓ * bosonPurifyV1Pos n ℓ κ =
      bosonStepOp
        (fun y => diagonal fun s => (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ))
        (fun y => diagonal fun s => (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ)) := by
  ext ⟨⟨⟨⟨b₁, y₁⟩, w₁⟩, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
  rw [Matrix.mul_apply, sum_bosonPurified]
  simp only [bosonPhaseV2, mul_diagonal, bosonPurifyV1Pos, bosonStepOp, Matrix.of_apply]
  by_cases ha : ((b₁, y₁), w₁) = a₂
  · subst ha
    rw [ite_eq_left rfl]
    by_cases hs : s₁ = s₂
    · subst hs
      rw [Finset.sum_eq_single ((b₁, y₁), w₁)]
      · set V1 := prodOp (V := fun _ : BitString n => Bool)
          (fun y => v1Qubit (strongProb κ n ℓ s₁ y))
        have hinner (u : BitString n → Bool) :
            ∑ s : Sym (BitString n) ℓ,
              (if ((b₁, y₁), w₁) = ((b₁, y₁), w₁) ∧ s₁ = s then V1 u₁ u else 0) *
              (if b₁ && u y₁ then (-1 : ℂ) else 1) *
              (if ((b₁, y₁), w₁) = ((b₁, y₁), w₁) ∧ s = s₁ then
                  prodOp (V := fun _ : BitString n => Bool)
                    (fun y => v1Qubit (strongProb κ n ℓ s y)) u u₂
                else 0) =
              V1 u₁ u * (if b₁ && u y₁ then (-1 : ℂ) else 1) * V1 u u₂ := by
          rw [Finset.sum_eq_single s₁]
          · simp only [and_self, ↓reduceIte, V1]
          · intro s _ hs
            rw [ite_eq_right (fun h => hs h.2.symm), zero_mul, zero_mul]
          · simp
        have hsum_u :
            ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ,
              (if ((b₁, y₁), w₁) = ((b₁, y₁), w₁) ∧ s₁ = s then V1 u₁ u else 0) *
              (if b₁ && u y₁ then (-1 : ℂ) else 1) *
              (if ((b₁, y₁), w₁) = ((b₁, y₁), w₁) ∧ s = s₁ then
                  prodOp (V := fun _ : BitString n => Bool)
                    (fun y => v1Qubit (strongProb κ n ℓ s y)) u u₂
                else 0) =
            ∑ u : BitString n → Bool,
              V1 u₁ u * (if b₁ && u y₁ then (-1 : ℂ) else 1) * V1 u u₂ :=
          Finset.sum_congr rfl fun u _ => hinner u
        rw [hsum_u]
        simp only [diagonal_apply_eq]
        cases b₁
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one]
          have h1 := congrFun (congrFun (v1ProdOp_mul_self hκ n ℓ s₁) u₁) u₂
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
          by_cases hu : u₁ = u₂ <;> simp [hu]
        · simp only [Bool.true_and, ↓reduceIte]
          have h1 := congrFun
            (congrFun (v1ProdOp_mul_tableOp_pauliZ_mul_v1ProdOp hκ n ℓ s₁ y₁) u₁) u₂
          have hZ_diag : tableOp (W := fun _ : BitString n => Bool) y₁ pauliZ =
              diagonal fun u : BitString n → Bool => if u y₁ then (-1 : ℂ) else 1 := by
            ext v₁ v₂
            simp only [tableOp_apply, pauliZ_apply, diagonal_apply]
            by_cases hEq : v₁ = v₂
            · subst hEq; simp
            · rw [ite_eq_right hEq]
              by_cases hu : Function.update v₁ y₁ (v₂ y₁) = v₂
              · have hne : v₁ y₁ ≠ v₂ y₁ := fun h =>
                  hEq (by rw [← hu, ← h, Function.update_eq_self])
                simp [hu, hne]
              · simp [hu]
          rw [hZ_diag] at h1
          rw [Matrix.mul_apply] at h1
          simp_rw [mul_diagonal] at h1
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1
          rw [← hZ_diag] at h1
          rw [h1]
          ring
      · intro a _ ha
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right (fun h => ha h.1.symm), zero_mul, zero_mul]
      · simp
    · have h0 : ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool,
          ∑ s : Sym (BitString n) ℓ,
          (if ((b₁, y₁), w₁) = a ∧ s₁ = s then
              prodOp (V := fun _ : BitString n => Bool)
                (fun y => v1Qubit (strongProb κ n ℓ s₁ y)) u₁ u
            else 0) *
            (if a.1.1 && u a.1.2 then (-1 : ℂ) else 1) *
            (if a = ((b₁, y₁), w₁) ∧ s = s₂ then
              prodOp (V := fun _ : BitString n => Bool)
                (fun y => v1Qubit (strongProb κ n ℓ s y)) u u₂
            else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun s _ => by
            by_cases h1 : ((b₁, y₁), w₁) = a ∧ s₁ = s
            · rcases h1 with ⟨rfl, rfl⟩
              simp [hs]
            · simp [h1]
      rw [h0]
      cases b₁ <;> simp [hs]
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
      Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : ((b₁, y₁), w₁) = a ∧ s₁ = s
    · rcases h1 with ⟨rfl, rfl⟩
      simp [ha]
    · simp [h1]

/-- Intermediate step (after [BostanciHaferkampNirkheZhandry2026], Corollary 9.1): conjugating
the classical phase oracle `V₂` by the bosonic purifying unitary `V₁` produces the exact
momentum-basis bosonic oracle `bosonOracle`. -/
theorem bosonPurifyV1_conj_phaseV2_eq_bosonOracle {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    {W : Type*} [Fintype W] [DecidableEq W] :
    (bosonPurifyV1 n ℓ (W := W) κ)ᴴ * bosonPhaseV2 n ℓ * bosonPurifyV1 n ℓ κ =
      bosonOracle n ℓ κ := by
  have hH_h : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
      fockHadamard n ℓ)ᴴ = 1 ⊗ₖ fockHadamard n ℓ := by
    rw [conjTranspose_kronecker, conjTranspose_one, (fockHadamard_isHermitian n ℓ).eq]
  have hconj_step :
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
          fockHadamard n ℓ) *
        bosonStepOp (W := W)
          (fun y => diagonal fun s => (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ))
          (fun y => diagonal fun s => (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ)) *
        (1 ⊗ₖ fockHadamard n ℓ) = bosonOracle n ℓ (W := W) κ := by
    ext ⟨⟨⟨⟨b₁, y₁⟩, w₁⟩, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
    rw [Matrix.mul_apply, sum_bosonPurified]
    have hmul_left (a : (Bool × BitString n) × W) (u : BitString n → Bool)
        (t₂ : Sym (BitString n) ℓ) :
        (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
            fockHadamard n ℓ) *
          bosonStepOp (W := W)
            (fun y => diagonal fun s => (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ))
            (fun y => diagonal fun s => (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ)))
          ((((b₁, y₁), w₁), u₁), s₁) ((a, u), t₂) =
        ∑ t₁ : Sym (BitString n) ℓ,
          fockHadamard n ℓ s₁ t₁ *
            bosonStepOp (W := W)
              (fun y => diagonal fun s => (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ))
              (fun y => diagonal fun s => (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ))
              ((((b₁, y₁), w₁), u₁), t₁) ((a, u), t₂) := by
      rw [Matrix.mul_apply, sum_bosonPurified]
      rw [Finset.sum_eq_single ((b₁, y₁), w₁)]
      · rw [Finset.sum_eq_single u₁]
        · refine Finset.sum_congr rfl fun t₁ _ => ?_
          simp [kroneckerMap_apply]
        · intro u' _ hu'
          exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu'.symm]
        · simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [kroneckerMap_apply, ha'.symm]
      · simp
    simp_rw [hmul_left]
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single u₂]
      · simp only [kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, bosonOracle,
          bosonStepOp, Matrix.of_apply]
        by_cases ha : ((b₁, y₁), w₁) = a₂
        · subst ha
          rw [ite_eq_left rfl]
          cases b₁
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hu : u₁ = u₂
            · subst hu
              simp only [true_and, mul_ite, mul_one, mul_zero]
              have hinner (t₂ : Sym (BitString n) ℓ) :
                  (∑ t₁ : Sym (BitString n) ℓ, if t₁ = t₂ then fockHadamard n ℓ s₁ t₁ else 0) =
                    fockHadamard n ℓ s₁ t₂ := by
                rw [Finset.sum_eq_single t₂]
                · simp
                · intro t₁ _ ht₁
                  simp [ht₁]
                · simp
              simp_rw [hinner]
              have h2 := congrFun (congrFun (fockHadamard_mul_self n ℓ) s₁) s₂
              simpa [Matrix.mul_apply, Matrix.one_apply] using h2
            · simp [hu]
          · simp only [↓reduceIte, krausOp_eq_conj_diagonal, Matrix.mul_apply, Finset.sum_mul,
              mul_add, add_mul, Finset.sum_add_distrib]
            congr 1 <;>
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t₁ _ => by ring
        · rw [ite_eq_right ha]
          refine Finset.sum_eq_zero fun t₂ _ => ?_
          simp [ha]
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu']
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [kroneckerMap_apply, ha']
    · simp
  calc (bosonPurifyV1 n ℓ (W := W) κ)ᴴ * bosonPhaseV2 n ℓ * bosonPurifyV1 n ℓ κ
      = (1 ⊗ₖ fockHadamard n ℓ) *
          (bosonPurifyV1Pos n ℓ κ * bosonPhaseV2 n ℓ * bosonPurifyV1Pos n ℓ κ) *
          (1 ⊗ₖ fockHadamard n ℓ) := by
        simp only [bosonPurifyV1, conjTranspose_mul, hH_h,
          (bosonPurifyV1Pos_isHermitian n ℓ κ).eq, Matrix.mul_assoc]
    _ = bosonOracle n ℓ κ := by rw [bosonPurifyV1Pos_conj_phaseV2 hκ n ℓ, hconj_step]

/-- The exact momentum-basis bosonic oracle `bosonOracle` is unitary, hence a contraction. -/
theorem normBound_bosonOracle {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ) :
    NormBound (bosonOracle n ℓ (W := W) κ) 1 := by
  rw [← bosonPurifyV1_conj_phaseV2_eq_bosonOracle hκ n ℓ]
  have hV := bosonPurifyV1_unitary hκ n ℓ (W := W)
  have hV_mem : bosonPurifyV1 n ℓ (W := W) κ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; exact hV.1
  have hVh_mem : (bosonPurifyV1 n ℓ (W := W) κ)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]; exact hV.2
  have hP_nb : NormBound (bosonPhaseV2 n ℓ (W := W)) 1 := by
    intro φ
    have hsq : ‖(bosonPhaseV2 n ℓ (W := W)).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun ⟨⟨⟨⟨b, y⟩, w⟩, u⟩, s⟩ _ => ?_
      simp only [bosonPhaseV2, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal]
      split_ifs <;> simp
    nlinarith [norm_nonneg ((bosonPhaseV2 n ℓ (W := W)).toEuclideanLin φ), norm_nonneg φ]
  simpa only [one_mul] using
    ((normBound_of_mem_unitaryGroup hVh_mem).mul hP_nb).mul (normBound_of_mem_unitaryGroup hV_mem)

/-- Initial bosonic oracle state `ψ₀ ⊗ |⊥⟩^{⊗ 2^n} ⊗ |ℓ, 0, …, 0⟩` in the momentum basis. -/
noncomputable def bosonInitState (n ℓ : ℕ) {W : Type*}
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) :=
  prodState (prodState ψ₀ (ket (fun _ : BitString n => false))) (ket (zeroModeSym n ℓ))

/-- Definitional formula for `bosonInitState`. -/
theorem bosonInitState_eq (n ℓ : ℕ) {W : Type*}
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    bosonInitState n ℓ ψ₀ =
      prodState (prodState ψ₀ (ket (fun _ : BitString n => false)))
        (ket (zeroModeSym n ℓ)) := by rfl

/-- Norm preservation of `bosonInitState`: `‖bosonInitState n ℓ ψ₀‖ = ‖ψ₀‖`. -/
theorem norm_bosonInitState (n ℓ : ℕ) {W : Type*} [Fintype W]
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ‖bosonInitState n ℓ ψ₀‖ = ‖ψ₀‖ := by
  simp only [bosonInitState, norm_prodState, norm_ket, mul_one]

/-- Momentum-basis post-query state `|ψ_PQ⟩` after `T` queries to `bosonOracle`. -/
noncomputable def bosonPostQueryState (n ℓ : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (κ : ℝ) (T : ℕ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) :=
  runQueryAlg T (fun t => (stepU t ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
      (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ))
    (bosonOracle n ℓ κ) (bosonInitState n ℓ ψ₀)

/-- Definitional formula for `bosonPostQueryState`. -/
theorem bosonPostQueryState_eq (n ℓ : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (κ : ℝ) (T : ℕ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    bosonPostQueryState n ℓ κ T stepU ψ₀ =
      runQueryAlg T
        (fun t => (stepU t ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ))
        (bosonOracle n ℓ κ) (bosonInitState n ℓ ψ₀) := by rfl

/-- Sandwiched post-query state `|ψ_{R, r}⟩` after `T` queries to `sandwichedBosonOracle R r`. -/
noncomputable def sandwichedPostQueryState (n ℓ : ℕ) {W : Type*} [Fintype W]
    [DecidableEq W] (κ : ℝ) (R r T : ℕ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) :=
  runQueryAlg T (fun t => (stepU t ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
      (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ))
    (sandwichedBosonOracle n ℓ κ R r) (bosonInitState n ℓ ψ₀)

/-- Definitional formula for `sandwichedPostQueryState`. -/
theorem sandwichedPostQueryState_eq (n ℓ : ℕ) {W : Type*} [Fintype W]
    [DecidableEq W] (κ : ℝ) (R r T : ℕ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    sandwichedPostQueryState n ℓ κ R r T stepU ψ₀ =
      runQueryAlg T
        (fun t => (stepU t ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ))
        (sandwichedBosonOracle n ℓ κ R r) (bosonInitState n ℓ ψ₀) := by rfl

private theorem bosonPurifyV1_comm_step {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W] (κ : ℝ)
    (A : Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ) :
    bosonPurifyV1 n ℓ κ *
        ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
      ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        bosonPurifyV1 n ℓ κ := by
  have h1 : bosonPurifyV1Pos n ℓ κ *
        ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
      ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        bosonPurifyV1Pos n ℓ κ := by
    ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_bosonPurified, sum_bosonPurified]
    simp only [bosonPurifyV1Pos, kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hs : s₁ = s₂
    · subst hs
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single u₂]
        · rw [Finset.sum_eq_single s₁]
          · symm
            rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single u₁]
              · rw [Finset.sum_eq_single s₁]
                · simp [mul_comm]
                · intro s _ hs; simp [hs.symm]
                · simp
              · intro u _ hu
                exact Finset.sum_eq_zero fun _ _ => by simp [hu.symm]
              · simp
            · intro a _ ha
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
            · simp
          · intro s _ hs; simp [hs.symm]
          · simp
        · intro u _ hu
          exact Finset.sum_eq_zero fun _ _ => by simp [hu]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha.symm]
      · simp
    · have hL : ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool,
          ∑ s : Sym (BitString n) ℓ,
          (if a₁ = a ∧ s₁ = s then
              prodOp (V := fun _ : BitString n => Bool)
                (fun y => v1Qubit (strongProb κ n ℓ s₁ y)) u₁ u
            else 0) *
            (A a a₂ * (if u = u₂ then 1 else 0) * (if s = s₂ then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun s _ => by
            by_cases h : a₁ = a ∧ s₁ = s
            · rcases h with ⟨rfl, rfl⟩; simp [hs]
            · simp [h]
      have hR : ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool,
          ∑ s : Sym (BitString n) ℓ,
          (A a₁ a * (if u₁ = u then 1 else 0) * (if s₁ = s then 1 else 0)) *
            (if a = a₂ ∧ s = s₂ then
              prodOp (V := fun _ : BitString n => Bool)
                (fun y => v1Qubit (strongProb κ n ℓ s y)) u u₂
            else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun s _ => by
            by_cases h : s₁ = s
            · subst h; simp [hs]
            · simp [h]
      rw [hL, hR]
  have h2 : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
        fockHadamard n ℓ) *
        ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
      ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        (1 ⊗ₖ fockHadamard n ℓ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  calc bosonPurifyV1 n ℓ κ * ((A ⊗ₖ 1) ⊗ₖ 1)
      = bosonPurifyV1Pos n ℓ κ * ((1 ⊗ₖ fockHadamard n ℓ) * ((A ⊗ₖ 1) ⊗ₖ 1)) := by
        simp only [bosonPurifyV1, Matrix.mul_assoc]
    _ = (bosonPurifyV1Pos n ℓ κ * ((A ⊗ₖ 1) ⊗ₖ 1)) * (1 ⊗ₖ fockHadamard n ℓ) := by
        rw [h2, Matrix.mul_assoc]
    _ = ((A ⊗ₖ 1) ⊗ₖ 1) * bosonPurifyV1 n ℓ κ := by
        rw [h1, bosonPurifyV1, Matrix.mul_assoc]

private theorem runQueryAlg_bosonPhaseV2_apply {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W] :
    ∀ (T : ℕ)
      (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
      (Φ : EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) ×
        Sym (BitString n) ℓ))
      (a : (Bool × BitString n) × W) (u : BitString n → Bool) (s : Sym (BitString n) ℓ),
      (runQueryAlg T (fun t => (stepU t ⊗ₖ 1) ⊗ₖ 1) (bosonPhaseV2 n ℓ) Φ).ofLp ((a, u), s) =
        (runQueryAlg T stepU (classicalPhaseOracle u)
          (WithLp.toLp 2 fun a' => Φ.ofLp ((a', u), s))).ofLp a
  | 0, _, _, _, _, _ => rfl
  | t + 1, stepU, Φ, a, u, s => by
    simp only [runQueryAlg, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [sum_bosonPurified]
    have hrow (a' : (Bool × BitString n) × W) (u' : BitString n → Bool) (s' : Sym (BitString n) ℓ) :
        (((stepU (Fin.last t) ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
          bosonPhaseV2 n ℓ (W := W)) ((a, u), s) ((a', u'), s') =
        if u = u' ∧ s = s' then (stepU (Fin.last t) * classicalPhaseOracle (W := W) u) a a'
        else 0 := by
      rcases a' with ⟨⟨b', y'⟩, w'⟩
      unfold bosonPhaseV2 classicalPhaseOracle
      rw [mul_diagonal, mul_diagonal]
      simp only [kroneckerMap_apply, Matrix.one_apply]
      by_cases hus : u = u' ∧ s = s'
      · rcases hus with ⟨rfl, rfl⟩
        simp
      · have hnot : ¬(u = u' ∧ s = s') := hus
        by_cases hu : u = u'
        · subst hu
          have hs : s ≠ s' := fun h => hnot ⟨rfl, h⟩
          simp [hs]
        · simp [hu]
    have hsum_eq :
        ∑ a' : (Bool × BitString n) × W, ∑ u' : BitString n → Bool, ∑ s' : Sym (BitString n) ℓ,
          (((stepU (Fin.last t) ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
              (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
            bosonPhaseV2 n ℓ (W := W)) ((a, u), s) ((a', u'), s') *
          (runQueryAlg t (fun i => ((stepU i.castSucc ⊗ₖ 1) ⊗ₖ 1)) (bosonPhaseV2 n ℓ) Φ).ofLp
            ((a', u'), s') =
        ∑ a' : (Bool × BitString n) × W, ∑ u' : BitString n → Bool, ∑ s' : Sym (BitString n) ℓ,
          (if u = u' ∧ s = s' then (stepU (Fin.last t) * classicalPhaseOracle (W := W) u) a a'
            else 0) *
          (runQueryAlg t (fun i => ((stepU i.castSucc ⊗ₖ 1) ⊗ₖ 1)) (bosonPhaseV2 n ℓ) Φ).ofLp
            ((a', u'), s') :=
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun u' _ =>
        Finset.sum_congr rfl fun s' _ => by rw [hrow a' u' s']
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single s]
      · simp only [and_self, ↓reduceIte]
        congr 1
        exact runQueryAlg_bosonPhaseV2_apply t (fun i => stepU i.castSucc) Φ a' u s
      · intro s' _ hs'
        rw [ite_eq_right (fun h => hs' h.2.symm), zero_mul]
      · simp
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (fun h => hu' h.1.symm), zero_mul]
    · simp

private theorem bosonPurifyV1_apply_initState {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
    (a : (Bool × BitString n) × W) (u : BitString n → Bool) (s : Sym (BitString n) ℓ) :
    ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀)).ofLp ((a, u), s) =
      (Real.sqrt (strongWeight κ n ℓ s u) : ℂ) * ψ₀.ofLp a := by
  rw [bosonPurifyV1, toEuclideanLin_mul_apply, bosonInitState, kronecker_toEuclideanLin_prodState,
    Matrix.toLpLin_one, LinearMap.id_apply]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  rw [sum_bosonPurified]
  simp only [bosonPurifyV1Pos, Matrix.of_apply, prodState_apply]
  rw [Finset.sum_eq_single a]
  · set V1 := prodOp (V := fun _ : BitString n => Bool) (fun y => v1Qubit (strongProb κ n ℓ s y))
    have hinner (u' : BitString n → Bool) :
        ∑ s' : Sym (BitString n) ℓ,
          (if a = a ∧ s = s' then V1 u u' else 0) *
            (ψ₀.ofLp a * (ket (fun _ => false)).ofLp u' *
              ((fockHadamard n ℓ).toEuclideanLin (ket (zeroModeSym n ℓ))).ofLp s') =
          V1 u u' * (ψ₀.ofLp a * (ket (fun _ => false)).ofLp u' *
            (initBosonState n ℓ).ofLp s) := by
      rw [Finset.sum_eq_single s]
      · simp [initBosonState]
      · intro s' _ hs'; simp [hs'.symm]
      · simp
    refine (Finset.sum_congr rfl fun u' _ => hinner u').trans ?_
    have hfactor : ∑ u' : BitString n → Bool,
        V1 u u' * (ψ₀.ofLp a * (ket (fun _ => false)).ofLp u' *
          (initBosonState n ℓ).ofLp s) =
        (V1.toEuclideanLin (ket (fun _ => false))).ofLp u *
          (initBosonState n ℓ).ofLp s * ψ₀.ofLp a := by
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u' _ => by ring
    rw [hfactor, v1ProdOp_toEuclideanLin_ket_false hκ n ℓ s u, initBosonState_apply,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (strongWeightU_nonneg hκ n ℓ s u),
      strongWeight, strongWeightS, mul_comm (strongWeightU κ n ℓ s u)]
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
  · simp

private theorem bosonPurifyV1Pos_comm_succProj {n ℓ v : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (κ : ℝ) (guesses : (Bool × BitString n) × W → Fin v → BitString n) :
    bosonPurifyV1Pos n ℓ κ *
        succProj n ℓ v (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) =>
          guesses au.1) =
      succProj n ℓ v (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) =>
          guesses au.1) *
        bosonPurifyV1Pos n ℓ κ := by
  ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_bosonPurified, sum_bosonPurified]
  simp only [succProj_eq, controlled, bosonPurifyV1Pos, Matrix.of_apply]
  by_cases h : a₁ = a₂ ∧ s₁ = s₂
  · rcases h with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single u₂]
      · rw [Finset.sum_eq_single s₁]
        · symm
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single u₁]
            · rw [Finset.sum_eq_single s₁]
              · simp [succProjAt, mul_comm]
              · intro s _ hs; simp [hs.symm]
              · simp
            · intro u _ hu
              exact Finset.sum_eq_zero fun _ _ => by simp [hu.symm]
            · simp
          · intro a _ ha
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
          · simp
        · intro s _ hs; simp [hs.symm]
        · simp
      · intro u _ hu
        exact Finset.sum_eq_zero fun _ _ => by simp [hu]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha.symm]
    · simp
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro a _
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : a = a₂ ∧ s = s₂
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases h2 : (a₁, u₁) = (a, u)
        · have ha : a₁ = a := congrArg Prod.fst h2
          have hs : s₁ ≠ s := fun hs => h ⟨ha, hs⟩
          simp [h2, hs]
        · simp [h2]
      · simp [h1]
    · intro a _
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : a₁ = a ∧ s₁ = s
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases h2 : (a₁, u) = (a₂, u₂)
        · have ha : a₁ = a₂ := congrArg Prod.fst h2
          have hs : s₁ ≠ s₂ := fun hs => h ⟨ha, hs⟩
          simp [h2, hs]
        · simp [h2]
      · simp [h1]

private theorem norm_sq_bosonPostQuery_succProj_eq {n ℓ v T : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
    (guesses : (Bool × BitString n) × W → Fin v → BitString n) :
    let P_pos := succProj n ℓ v
      (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1)
    let Ψ := runQueryAlg T (fun t => (stepU t ⊗ₖ 1) ⊗ₖ 1) (bosonPhaseV2 n ℓ)
      ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀))
    ‖(((1 ⊗ₖ fockHadamard n ℓ) * P_pos * (1 ⊗ₖ fockHadamard n ℓ)).toEuclideanLin
      (bosonPostQueryState n ℓ κ T stepU ψ₀))‖ ^ 2 =
      ‖P_pos.toEuclideanLin Ψ‖ ^ 2 := by
  intro P_pos Ψ
  have hV_u := bosonPurifyV1_unitary hκ n ℓ (W := W)
  have hPQ : bosonPostQueryState n ℓ κ T stepU ψ₀ = (bosonPurifyV1 n ℓ κ)ᴴ.toEuclideanLin Ψ := by
    unfold bosonPostQueryState
    rw [← bosonPurifyV1_conj_phaseV2_eq_bosonOracle hκ n ℓ]
    exact runQueryAlg_conj_unitary hV_u.1 hV_u.2 T _ (bosonPhaseV2 n ℓ)
      (fun t => bosonPurifyV1_comm_step κ (stepU t)) (bosonInitState n ℓ ψ₀)
  set H : Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
    (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ fockHadamard n ℓ
  have hH2 : H * H = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, fockHadamard_mul_self, one_kronecker_one]
  have hH_mem : H ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, (fockHadamard_isHermitian n ℓ).eq, hH2]
  have hPpos_mem : bosonPurifyV1Pos n ℓ (W := W) κ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, (bosonPurifyV1Pos_isHermitian n ℓ κ).eq,
      bosonPurifyV1Pos_mul_self hκ n ℓ]
  have hcomm_P := bosonPurifyV1Pos_comm_succProj (n := n) (ℓ := ℓ) κ guesses
  have hmat : bosonPurifyV1Pos n ℓ (W := W) κ * (P_pos * H) *
      (bosonPurifyV1 n ℓ (W := W) κ)ᴴ = P_pos := by
    rw [bosonPurifyV1, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      (fockHadamard_isHermitian n ℓ).eq, (bosonPurifyV1Pos_isHermitian n ℓ κ).eq,
      ← Matrix.mul_assoc (bosonPurifyV1Pos n ℓ κ) P_pos H, hcomm_P]
    calc P_pos * bosonPurifyV1Pos n ℓ κ * H * (H * bosonPurifyV1Pos n ℓ κ)
        = P_pos * (bosonPurifyV1Pos n ℓ κ * ((H * H) * bosonPurifyV1Pos n ℓ κ)) := by
          simp only [Matrix.mul_assoc]
      _ = P_pos := by
          rw [hH2, Matrix.one_mul, bosonPurifyV1Pos_mul_self hκ n ℓ, Matrix.mul_one]
  change ‖(H * P_pos * H).toEuclideanLin (bosonPostQueryState n ℓ κ T stepU ψ₀)‖ ^ 2 =
    ‖P_pos.toEuclideanLin Ψ‖ ^ 2
  rw [hPQ, Matrix.mul_assoc H, toEuclideanLin_mul_apply,
    norm_toEuclideanLin_of_mem_unitaryGroup hH_mem,
    ← norm_toEuclideanLin_of_mem_unitaryGroup hPpos_mem, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, hmat]

/-- Intermediate step (after [BostanciHaferkampNirkheZhandry2026], Lemma 9.1): the expected
probability over `(S, U) ~ Strong` that a `T`-query algorithm outputs `v` distinct elements of `S`
equals the squared norm of the momentum-basis success projector on `bosonPostQueryState`. -/
theorem expected_succ_prob_eq_norm_sq {n ℓ v T : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
    (guesses : (Bool × BitString n) × W → Fin v → BitString n) :
    ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        strongWeight κ n ℓ s u *
          ‖(succProjAt s guesses).toEuclideanLin
            (runQueryAlg T stepU (classicalPhaseOracle u) ψ₀)‖ ^ 2 =
      ‖(((1 ⊗ₖ fockHadamard n ℓ) *
          succProj n ℓ v (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) =>
            guesses au.1) *
          (1 ⊗ₖ fockHadamard n ℓ)).toEuclideanLin
          (bosonPostQueryState n ℓ κ T stepU ψ₀))‖ ^ 2 := by
  set P_pos := succProj n ℓ v
    (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1)
  set Ψ := runQueryAlg T (fun t => (stepU t ⊗ₖ 1) ⊗ₖ 1) (bosonPhaseV2 n ℓ)
    ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀))
  rw [norm_sq_bosonPostQuery_succProj_eq hκ stepU ψ₀ guesses]
  have hΨ_apply (a : (Bool × BitString n) × W) (u : BitString n → Bool) (s : Sym (BitString n) ℓ) :
      Ψ.ofLp ((a, u), s) =
        (Real.sqrt (strongWeight κ n ℓ s u) : ℂ) *
          (runQueryAlg T stepU (classicalPhaseOracle u) ψ₀).ofLp a := by
    rw [show Ψ = runQueryAlg T (fun t => (stepU t ⊗ₖ 1) ⊗ₖ 1) (bosonPhaseV2 n ℓ)
      ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀)) from rfl,
      runQueryAlg_bosonPhaseV2_apply]
    have hsmul : (WithLp.toLp 2 fun a' =>
        ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀)).ofLp ((a', u), s)) =
        (Real.sqrt (strongWeight κ n ℓ s u) : ℂ) • ψ₀ := by
      ext a'
      exact bosonPurifyV1_apply_initState hκ ψ₀ a' u s
    rw [hsmul, runQueryAlg_smul]
    rfl
  rw [EuclideanSpace.norm_sq_eq, sum_bosonPurified]
  have hswap :
      ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ,
        ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2 =
      ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool, ∑ a : (Bool × BitString n) × W,
        ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ u : BitString n → Bool, ∑ a : (Bool × BitString n) × W, ∑ s : Sym (BitString n) ℓ,
            ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2
        = ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ, ∑ a : (Bool × BitString n) × W,
            ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool, ∑ a : (Bool × BitString n) × W,
            ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2 := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hP_entry : (P_pos.toEuclideanLin Ψ).ofLp ((a, u), s) =
      if IsDistinctSample s (guesses a) then Ψ.ofLp ((a, u), s) else 0 := by
    simp only [P_pos, succProj_eq, controlled, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec,
      dotProduct]
    rw [sum_bosonPurified, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single s]
        · simp [succProjAt]
        · intro s' _ hs'
          simp [hs'.symm]
        · simp
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun _ _ => by simp [hu'.symm]
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
    · simp
  rw [hP_entry, hΨ_apply]
  simp only [succProjAt, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal]
  split_ifs
  · rw [one_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (strongWeight_nonneg hκ n ℓ s u)]
  · simp

end BosonicPurification

/-! ### Path expansion and Lemma 10.4 (State-level condensate sandwiching) -/

section StateSandwiching

private def queryProj {n : ℕ} {W : Type*} [DecidableEq W] (b : Bool) (y : BitString n) :
    Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ :=
  diagonal fun q => if q.1 = (b, y) then 1 else 0

private theorem normBound_queryProj {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (b : Bool) (y : BitString n) : NormBound (queryProj (W := W) b y) 1 :=
  normBound_diagonal_ite _

@[ext] private structure BosonBranch (n : ℕ) where
  active : Bool
  query : BitString n
  bit : Bool
  deriving DecidableEq

private def bosonBranchEquiv (n : ℕ) : BosonBranch n ≃ (Bool × BitString n) × Bool where
  toFun τ := ((τ.active, τ.query), τ.bit)
  invFun := fun ⟨⟨b, y⟩, x⟩ => ⟨b, y, x⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

private instance (n : ℕ) : Fintype (BosonBranch n) :=
  Fintype.ofEquiv ((Bool × BitString n) × Bool) (bosonBranchEquiv n).symm

private noncomputable def uBranchOp {n : ℕ} (τ : BosonBranch n) :
    Matrix (BitString n → Bool) (BitString n → Bool) ℂ :=
  if τ.active then
    if τ.bit then tableOp (W := fun _ : BitString n => Bool) τ.query pauliX
    else tableOp (W := fun _ : BitString n => Bool) τ.query pauliZ
  else if τ.bit then 0 else 1

private theorem normBound_uBranchOp {n : ℕ} (τ : BosonBranch n) :
    NormBound (uBranchOp τ) 1 := by
  unfold uBranchOp
  split_ifs
  · exact normBound_tableOp_of_unitary _ pauliX_mem_unitaryGroup
  · exact normBound_tableOp_of_unitary _ pauliZ_mem_unitaryGroup
  · exact normBound_zero zero_le_one
  · intro φ
    simp

private def sBranchOp {n ℓ : ℕ}
    (op : Bool → BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (τ : BosonBranch n) :
    Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  if τ.active then op τ.bit τ.query else 1

private theorem step_mul_bosonStepOp_eq_sum {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (U : Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (op : Bool → BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
        (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
      bosonStepOp (op false) (op true) =
      ∑ τ : BosonBranch n,
        ((U * queryProj τ.active τ.query) ⊗ₖ uBranchOp τ) ⊗ₖ sBranchOp op τ := by
  ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨⟨⟨b₂, y₂⟩, w₂⟩, u₂⟩, s₂⟩
  rw [Matrix.mul_apply, sum_bosonPurified]
  simp only [Matrix.sum_apply, kroneckerMap_apply, bosonStepOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((b₂, y₂), w₂)]
  · rw [Finset.sum_eq_single u₁]
    · rw [Finset.sum_eq_single s₁]
      · simp only [↓reduceIte, mul_one]
        refine Eq.trans ?_ (Fintype.sum_equiv (bosonBranchEquiv n)
          (fun c : BosonBranch n =>
            (U * queryProj (W := W) c.active c.query) a₁ ((b₂, y₂), w₂) *
              uBranchOp c u₁ u₂ * sBranchOp op c s₁ s₂)
          (fun p : (Bool × BitString n) × Bool =>
            (U * queryProj (W := W) p.1.1 p.1.2) a₁ ((b₂, y₂), w₂) *
              uBranchOp ⟨p.1.1, p.1.2, p.2⟩ u₁ u₂ *
              sBranchOp op ⟨p.1.1, p.1.2, p.2⟩ s₁ s₂)
          (fun _ => rfl)).symm
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (b₂, y₂)]
        · simp only [queryProj, mul_diagonal, ↓reduceIte, mul_one, Fintype.sum_bool, uBranchOp,
            sBranchOp]
          cases b₂
          · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.zero_apply, Matrix.one_apply,
              zero_mul, mul_zero, zero_add]
            by_cases hu : u₁ = u₂ <;> by_cases hs : s₁ = s₂ <;> simp [hu, hs]
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_add]
            ring
        · intro by' _ hne
          exact Finset.sum_eq_zero fun _ _ => by simp [queryProj, mul_diagonal, hne.symm]
        · simp
      · intro s _ hs
        simp [hs.symm]
      · simp
    · intro u _ hu
      exact Finset.sum_eq_zero fun _ _ => by simp [hu.symm]
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rcases a with ⟨⟨b, y⟩, w⟩
      simp [ha]
  · simp

private theorem runQueryAlg_bosonStepOp_eq_sum_paths {n ℓ : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W]
    (op : Bool → BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    ∀ (T : ℕ)
      (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
      (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
      (φU : EuclideanSpace ℂ (BitString n → Bool))
      (φS : EuclideanSpace ℂ (Sym (BitString n) ℓ)),
      runQueryAlg T (fun t => (stepU t ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ))
          ⊗ₖ (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ))
        (bosonStepOp (op false) (op true))
        (prodState (prodState ψ₀ φU) φS) =
        ∑ path : Fin T → BosonBranch n,
          prodState
            (prodState
              ((List.ofFn fun i : Fin T =>
                  stepU i.rev *
                    queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀)
              ((List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin φU))
            ((List.ofFn fun i : Fin T => sBranchOp op (path i.rev)).prod.toEuclideanLin φS)
  | 0, _, ψ₀, φU, φS => by
    simp only [runQueryAlg, List.ofFn_zero, List.prod_nil, Matrix.toLpLin_one,
      LinearMap.id_apply, Fintype.sum_unique]
  | t + 1, stepU, ψ₀, φU, φS => by
    have ih := runQueryAlg_bosonStepOp_eq_sum_paths op t (fun i => stepU i.castSucc) ψ₀ φU φS
    simp only [runQueryAlg, ih, step_mul_bosonStepOp_eq_sum, map_sum, LinearMap.sum_apply,
      kronecker_toEuclideanLin_prodState, ← toEuclideanLin_mul_apply]
    rw [Finset.sum_comm]
    let g : BosonBranch n × (Fin t → BosonBranch n) →
        EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) ×
          Sym (BitString n) ℓ) := fun pair =>
      prodState
        (prodState
          ((stepU (Fin.last t) * queryProj pair.1.active pair.1.query *
            (List.ofFn fun i : Fin t =>
              stepU i.rev.castSucc *
                queryProj (pair.2 i.rev).active (pair.2 i.rev).query).prod).toEuclideanLin ψ₀)
          ((uBranchOp pair.1 *
            (List.ofFn fun i : Fin t => uBranchOp (pair.2 i.rev)).prod).toEuclideanLin φU))
        ((sBranchOp op pair.1 *
          (List.ofFn fun i : Fin t => sBranchOp op (pair.2 i.rev)).prod).toEuclideanLin φS)
    refine (Fintype.sum_prod_type g).symm.trans ?_
    refine Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (t + 1) => BosonBranch n)
      g _ fun pair => ?_
    rcases pair with ⟨τ, p⟩
    have hrev0 : (Fin.snoc (α := fun _ => BosonBranch n) p τ) (Fin.rev 0) = τ := by
      simp [Fin.rev_zero]
    have hrev_succ (i : Fin t) :
        (Fin.snoc (α := fun _ => BosonBranch n) p τ) (Fin.rev i.succ) = p i.rev := by
      rw [Fin.rev_succ, Fin.snoc_castSucc]
    have hA : (List.ofFn fun i : Fin (t + 1) =>
          stepU i.rev * queryProj
            ((Fin.snoc (α := fun _ => BosonBranch n) p τ) i.rev).active
            ((Fin.snoc (α := fun _ => BosonBranch n) p τ) i.rev).query).prod =
        (stepU (Fin.last t) * queryProj τ.active τ.query) *
          (List.ofFn fun i : Fin t =>
            stepU i.rev.castSucc * queryProj (p i.rev).active (p i.rev).query).prod := by
      rw [List.ofFn_succ, List.prod_cons, hrev0, Fin.rev_zero]
      congr 3
      funext i
      rw [hrev_succ, Fin.rev_succ]
    have hU : (List.ofFn fun i : Fin (t + 1) =>
          uBranchOp ((Fin.snoc (α := fun _ => BosonBranch n) p τ) i.rev)).prod =
        uBranchOp τ * (List.ofFn fun i : Fin t => uBranchOp (p i.rev)).prod := by
      rw [List.ofFn_succ, List.prod_cons, hrev0]
      congr 3
      funext i
      rw [hrev_succ]
    have hS : (List.ofFn fun i : Fin (t + 1) =>
          sBranchOp op ((Fin.snoc (α := fun _ => BosonBranch n) p τ) i.rev)).prod =
        sBranchOp op τ * (List.ofFn fun i : Fin t => sBranchOp op (p i.rev)).prod := by
      rw [List.ofFn_succ, List.prod_cons, hrev0]
      congr 3
      funext i
      rw [hrev_succ]
    simp only [g, Fin.snocEquiv, Equiv.coe_fn_mk, hA, hU, hS]

private theorem listProd_sBranchOp_eq_filtered {n ℓ T : ℕ}
    (op : Bool → BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (path : Fin T → BosonBranch n) :
    (List.ofFn fun i : Fin T => sBranchOp op (path i.rev)).prod =
      (List.ofFn fun j : Fin ((List.finRange T).filter fun i => (path i.rev).active).length =>
        let idx := ((List.finRange T).filter fun i => (path i.rev).active)[j]
        op (path idx.rev).bit (path idx.rev).query).prod := by
  have hlist : ∀ L : List (Fin T),
      (L.map fun i => sBranchOp op (path i.rev)).prod =
        ((L.filter fun i => (path i.rev).active).map fun i =>
          op (path i.rev).bit (path i.rev).query).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      rw [List.map_cons, List.prod_cons, List.filter_cons, ih]
      unfold sBranchOp
      cases (path a.rev).active <;> simp
  rw [List.ofFn_eq_map, hlist (List.finRange T)]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

/-- Intermediate step (after [BostanciHaferkampNirkheZhandry2026], Lemma 10.4 and Theorem 10.1):
for any `T`-query algorithm with contraction step operators `stepU`, `0 ≤ κ ≤ 1`, `0 < ι ≤ 1`,
setting `ε = ι / 2^((n + 2) * T)`, if `r ≥ sandwichInnerRad T ε` and
`R ≥ sandwichOuterRad T r ε`, then `‖|ψ_PQ⟩ - |ψ_{R, r}⟩‖ ≤ ι * ‖ψ₀‖`.
Note: uses a `2^((n + 2) * T)` path union bound in `ε` and allows arbitrary contraction `stepU`
(with any pre-query unitary `U₀` folded into `ψ₀`). -/
theorem norm_bosonPostQueryState_sub_sandwiched_le {n ℓ T r R : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] {κ ι : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (hr : sandwichInnerRad T (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ r)
    (hR : sandwichOuterRad T r (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ R)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (hstepU : ∀ t : Fin T, NormBound (stepU t) 1)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ‖bosonPostQueryState n ℓ κ T stepU ψ₀ - sandwichedPostQueryState n ℓ κ R r T stepU ψ₀‖ ≤
      ι * ‖ψ₀‖ := by
  set ε : ℝ := ι / (2 : ℝ) ^ ((n + 2) * T)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hι1.trans (by exact_mod_cast Nat.one_le_two_pow)
  unfold bosonPostQueryState sandwichedPostQueryState bosonOracle sandwichedBosonOracle
    bosonInitState
  rw [runQueryAlg_bosonStepOp_eq_sum_paths (krausOp n ℓ κ),
    runQueryAlg_bosonStepOp_eq_sum_paths (sandwichedKrausOp n ℓ κ R r),
    ← Finset.sum_sub_distrib]
  have hcard : (univ : Finset (Fin T → BosonBranch n)).card = 2 ^ ((n + 2) * T) := by
    have hbc : Fintype.card (BosonBranch n) = 2 ^ (n + 2) := by
      rw [Fintype.card_congr (bosonBranchEquiv n)]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
      rw [pow_add]
      ring
    rw [card_univ, Fintype.card_fun, hbc, Fintype.card_fin, ← pow_mul]
  have hterm (path : Fin T → BosonBranch n) :
      ‖prodState
          (prodState
            ((List.ofFn fun i : Fin T =>
                stepU i.rev *
                  queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀)
            ((List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin
              (ket (fun _ : BitString n => false))))
          ((List.ofFn fun i : Fin T => sBranchOp (krausOp n ℓ κ) (path i.rev)).prod.toEuclideanLin
            (ket (zeroModeSym n ℓ))) -
        prodState
          (prodState
            ((List.ofFn fun i : Fin T =>
                stepU i.rev *
                  queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀)
            ((List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin
              (ket (fun _ : BitString n => false))))
          ((List.ofFn fun i : Fin T =>
              sBranchOp (sandwichedKrausOp n ℓ κ R r) (path i.rev)).prod.toEuclideanLin
            (ket (zeroModeSym n ℓ)))‖ ≤ ε * ‖ψ₀‖ := by
    rw [prodState_sub_right, norm_prodState, norm_prodState]
    have hA_le : ‖(List.ofFn fun i : Fin T =>
          stepU i.rev * queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀‖ ≤
        ‖ψ₀‖ := by
      simpa only [one_mul] using normBound_listProd_of_normBound_one
        (List.ofFn fun i : Fin T => stepU i.rev * queryProj (path i.rev).active (path i.rev).query)
        (fun M hM => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
          simpa only [one_mul] using (hstepU i.rev).mul (normBound_queryProj _ _)) ψ₀
    have hU_le : ‖(List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin
          (ket (fun _ : BitString n => false))‖ ≤ 1 := by
      have hb := normBound_listProd_of_normBound_one
        (List.ofFn fun i : Fin T => uBranchOp (path i.rev))
        (fun M hM => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
          exact normBound_uBranchOp _) (ket (fun _ : BitString n => false))
      simpa only [one_mul, norm_ket] using hb
    have hS_le :
        ‖(List.ofFn fun i : Fin T => sBranchOp (krausOp n ℓ κ) (path i.rev)).prod.toEuclideanLin
            (ket (zeroModeSym n ℓ)) -
          (List.ofFn fun i : Fin T =>
              sBranchOp (sandwichedKrausOp n ℓ κ R r) (path i.rev)).prod.toEuclideanLin
            (ket (zeroModeSym n ℓ))‖ ≤ ε := by
      rw [listProd_sBranchOp_eq_filtered (krausOp n ℓ κ),
        listProd_sBranchOp_eq_filtered (sandwichedKrausOp n ℓ κ R r),
        ← conProj_zero_toEuclideanLin_zeroModeSym (n := n) (ℓ := ℓ),
        ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← LinearMap.sub_apply,
        ← map_sub, ← Matrix.sub_mul]
      let active := (List.finRange T).filter fun i => (path i.rev).active
      have hlen : active.length ≤ T := (List.length_filter_le _ _).trans (by simp)
      have hr' : sandwichInnerRad active.length ε ≤ r := (sandwichInnerRad_mono_m hlen hε0).trans hr
      have hR' : sandwichOuterRad active.length r ε ≤ R :=
        (sandwichOuterRad_mono_m hlen r hε0).trans hR
      have hb := normBound_prod_krausOp_sub_sandwiched (n := n) (ℓ := ℓ) hκ0 hκ1 hε0 hε1 hr' hR'
        (fun j : Fin active.length => (path (active[j]).rev).bit)
        (fun j : Fin active.length => (path (active[j]).rev).query)
        (ket (zeroModeSym n ℓ))
      simpa only [norm_ket, mul_one] using hb
    have hAU : ‖(List.ofFn fun i : Fin T =>
          stepU i.rev * queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀‖ *
        ‖(List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin
          (ket (fun _ => false))‖ ≤ ‖ψ₀‖ :=
      (mul_le_mul hA_le hU_le (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    calc _ ≤ ‖ψ₀‖ * ε := mul_le_mul hAU hS_le (norm_nonneg _) (norm_nonneg _)
      _ = ε * ‖ψ₀‖ := mul_comm _ _
  calc ‖∑ path : Fin T → BosonBranch n, _‖
      ≤ ∑ path : Fin T → BosonBranch n, (ε * ‖ψ₀‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun path _ => hterm path)
    _ = ((2 : ℝ) ^ ((n + 2) * T)) * (ε * ‖ψ₀‖) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = ι * ‖ψ₀‖ := by
        simp only [ε]
        field_simp

end StateSandwiching

end Cslib.Quantum.CompressedOracle.SecondQuantization
