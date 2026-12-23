/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification
import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
import CslibFrontier.Computability.Complexity.Classes.QIP.IP
import CslibFrontier.Computability.Complexity.Classes.QIP.MatrixWeightsSDP
import CslibFrontier.Computability.Complexity.Classes.QIP.MMWUGapSolver
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization
import CslibFrontier.Computability.Complexity.Classes.QIP.PerfectCompleteness
import CslibFrontier.Computability.Complexity.Classes.QIP.Purification
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Exponential
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QIP Basic, Amplification, Parallelization, and Purification Concrete Tests

Consolidated concrete 2-qubit Hadamard-coin and swap verifier tests across QIP basic,
amplification, parallelization, and purification.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic

open Cslib Cslib.Quantum Matrix Finset
open scoped Kronecker

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using hc

/-- Single-qubit Hadamard unitary on `Bool`. -/
noncomputable def hadamardBoolU : unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun a b => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (if a && b then -1 else 1), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    have hs := inv_sqrt_two_mul_self
    cases a <;> cases b <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
        map_one, map_neg, mul_one, mul_neg]
    · rw [hs]; norm_num
    · ring
    · ring
    · rw [neg_mul, neg_neg, hs]; norm_num⟩

/-- Two-qubit `SWAP` unitary on `Bool × Bool`. -/
noncomputable def swapBoolU : unitaryGroup (Bool × Bool) ℂ :=
  ⟨Matrix.of fun x y => if x = y.swap then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (b, a)]
    · cases a <;> cases b <;> cases c <;> cases d <;> simp
    · intro ⟨x, y⟩ _ hne
      have hxy : ¬ (x = b ∧ y = a) := fun ⟨hx, hy⟩ => hne (by subst hx hy; rfl)
      simp [hxy]
    · simp⟩

/-- Single-qubit Pauli-`X` unitary on `Bool`. -/
noncomputable def pauliXU : unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun a b => if a = !b then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    cases a <;> cases b <;> simp [Matrix.mul_apply]⟩

/-- A non-degenerate `m`-message verifier on 2 qubits (`VReg = Bool`, `MReg = Bool`) that applies
`H ⊗ I` to its private qubit on the final turn and accepts iff `VReg = true`. -/
noncomputable def hadamardCoinVerifier (m : ℕ) : QIPVerifier m Bool Bool where
  v0 := false
  m0 := false
  acc := {true}
  step j := if j.val = m / 2 then kronUnitary hadamardBoolU 1 else 1

/-- A non-degenerate interactive `m`-message verifier on 2 qubits (`VReg = Bool`, `MReg = Bool`)
that applies `SWAP` on the final turn and accepts iff `VReg = true`. -/
noncomputable def swapVerifier (m : ℕ) : QIPVerifier m Bool Bool where
  v0 := false
  m0 := false
  acc := {true}
  step j := if j.val = m / 2 then swapBoolU else 1

private theorem unitaryEquiv_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (1 : unitaryGroup ι ℂ) ψ = ψ := by
  ext x
  rw [unitaryEquiv_apply]
  simp

private theorem unitaryRight_preserves_vreg_false {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    (U : unitaryGroup (Bool × PReg) ℂ) (ψ : EuclideanSpace ℂ ((Bool × Bool) × PReg))
    (hψ : ∀ b p, ψ.ofLp ((true, b), p) = 0) (b : Bool) (p : PReg) :
    (unitaryEquiv (unitaryRight U) ψ).ofLp ((true, b), p) = 0 := by
  simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe, Matrix.mulVec,
    dotProduct, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, kroneckerMap_apply,
    OneMemClass.coe_one, Matrix.one_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases x with ⟨⟨v', b'⟩, p'⟩
  cases v'
  · simp
  · simp [hψ b' p']

private theorem initVec_hadamardCoin_true {m : ℕ} {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    (P : UnitaryProver (hadamardCoinVerifier m) PReg) (b : Bool) (p : PReg) :
    P.initVec.ofLp ((true, b), p) = 0 := by
  unfold UnitaryProver.initVec
  split_ifs
  · simp [reindexVec_apply, prodState_apply, ket_apply, hadamardCoinVerifier]
  · simp [ket_apply, hadamardCoinVerifier]

private theorem stateAfter_hadamardCoin_true {m : ℕ} {PReg : Type*} [Fintype PReg]
    [DecidableEq PReg] (P : UnitaryProver (hadamardCoinVerifier m) PReg) :
    ∀ (t : ℕ) (ht : t < m / 2) (b : Bool) (p : PReg),
      (P.stateAfter t ht.le).ofLp ((true, b), p) = 0
  | 0, ht, b, p => by
      have hne : (0 : ℕ) ≠ m / 2 := Nat.ne_of_lt ht
      simp only [UnitaryProver.stateAfter, hadamardCoinVerifier, hne, ↓reduceIte, unitaryLeft_one,
        unitaryEquiv_one_eq]
      exact initVec_hadamardCoin_true P b p
  | t + 1, ht, b, p => by
      have hne : t + 1 ≠ m / 2 := Nat.ne_of_lt ht
      simp only [UnitaryProver.stateAfter, hadamardCoinVerifier, hne, ↓reduceIte, unitaryLeft_one,
        unitaryEquiv_one_eq]
      exact unitaryRight_preserves_vreg_false _ _
        (stateAfter_hadamardCoin_true P t (Nat.lt_of_succ_lt ht)) b p

private theorem acceptProbVec_hadamard_step {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    (φ : EuclideanSpace ℂ ((Bool × Bool) × PReg)) (hnorm : ‖φ‖ = 1)
    (hfalse : ∀ b p, φ.ofLp ((true, b), p) = 0) :
    acceptProbVec ({true} : Finset Bool)
      (unitaryEquiv (unitaryLeft (kronUnitary hadamardBoolU 1)) φ) = 1 / 2 := by
  have hentry : ∀ b p,
      (unitaryEquiv (unitaryLeft (kronUnitary hadamardBoolU 1)) φ).ofLp ((true, b), p) =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * φ.ofLp ((false, b), p) := by
    intro b p
    simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, Matrix.mulVec, dotProduct,
      kroneckerMap_apply, OneMemClass.coe_one, Matrix.one_apply, hadamardBoolU, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single false]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro p' _ hp'; simp [Ne.symm hp']
        · simp
      · intro b' _ hb'; refine Finset.sum_eq_zero fun p' _ => ?_; simp [Ne.symm hb']
      · simp
    · intro v' _ hv'
      cases v' with
      | false => exact absurd rfl hv'
      | true =>
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun p' _ => ?_
        simp [hfalse b' p']
    · simp
  unfold acceptProbVec measureProb
  have hfilt : (Finset.univ.filter fun x : (Bool × Bool) × PReg =>
      x.fst.fst ∈ ({true} : Finset Bool)) =
      Finset.univ.image fun bp : Bool × PReg => ((true, bp.1), bp.2) := by
    ext ⟨⟨v, b⟩, p⟩
    cases v <;> simp
  rw [hfilt, Finset.sum_image (by intro ⟨b₁, p₁⟩ _ ⟨b₂, p₂⟩ _ h; cases h; rfl)]
  have hterm : ∀ bp : Bool × PReg,
      ‖(unitaryEquiv (unitaryLeft (kronUnitary hadamardBoolU 1)) φ).ofLp ((true, bp.1), bp.2)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖φ.ofLp ((false, bp.1), bp.2)‖ ^ 2 := by
    intro ⟨b, p⟩
    rw [hentry b p, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ bp : Bool × PReg, ‖φ.ofLp ((false, bp.1), bp.2)‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    symm
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    have hzero : ∑ b : Bool, ∑ p : PReg, ‖φ.ofLp ((true, b), p)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun p _ => by simp [hfalse b p]
    rw [hzero, zero_add, Fintype.sum_prod_type]
  rw [hsum, hnorm, one_pow, mul_one]

/-- Every unitary prover against `hadamardCoinVerifier m` has acceptance probability `1 / 2`. -/
theorem acceptProb_hadamardCoinVerifier {m : ℕ} {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    (P : UnitaryProver (hadamardCoinVerifier m) PReg) :
    P.acceptProb = 1 / 2 := by
  unfold UnitaryProver.acceptProb UnitaryProver.finalState
  by_cases hdiv : m / 2 = 0
  · have hcast : P.stateAfter (m / 2) le_rfl = P.stateAfter 0 (Nat.zero_le _) := by
      congr 1
    rw [hcast]
    simp only [UnitaryProver.stateAfter, hadamardCoinVerifier, hdiv, ↓reduceIte]
    exact acceptProbVec_hadamard_step P.initVec P.norm_initVec (initVec_hadamardCoin_true P)
  · set k := m / 2 - 1
    have hk : k + 1 = m / 2 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hdiv)
    have hlt : k < m / 2 := by omega
    have hcast : P.stateAfter (m / 2) le_rfl = P.stateAfter (k + 1) hk.le := by
      congr 1
      exact hk.symm
    rw [hcast]
    simp only [UnitaryProver.stateAfter, hadamardCoinVerifier, hk, ↓reduceIte]
    refine acceptProbVec_hadamard_step _ ?_ ?_
    · rw [LinearIsometryEquiv.norm_map]
      exact P.norm_stateAfter k _
    · exact unitaryRight_preserves_vreg_false _ _ (stateAfter_hadamardCoin_true P k hlt)

/-- The optimal unitary value of `hadamardCoinVerifier m` is strictly intermediate: `1 / 2`. -/
theorem qipUnitaryValue_hadamardCoinVerifier (m : ℕ) :
    qipUnitaryValue (hadamardCoinVerifier m) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [qipUnitaryValue_le_iff]
    intro d P
    rw [acceptProb_hadamardCoinVerifier P]
  · have h := acceptProb_le_qipUnitaryValue (hadamardCoinVerifier m)
      (trivialUnitaryProver (hadamardCoinVerifier m))
    rwa [acceptProb_hadamardCoinVerifier] at h

/-- Honest interactive prover for `swapVerifier m` (`m ≥ 2`): applies Pauli `X` to `MReg` on the
last prover turn so `SWAP` places `|true⟩` into `VReg`. -/
noncomputable def honestSwapProver (m : ℕ) :
    UnitaryProver (swapVerifier m) (Fin 1) where
  p0 := 0
  initState := ket (false, (0 : Fin 1))
  norm_initState := norm_ket _
  turn j := if j.val + 1 = m / 2 then kronUnitary pauliXU 1 else 1

private theorem stateAfter_trivial_swapVerifier_lt (m : ℕ) :
    ∀ (t : ℕ) (ht : t < m / 2),
      (trivialUnitaryProver (swapVerifier m)).stateAfter t ht.le = ket ((false, false), (0 : Fin 1))
  | 0, ht => by
      have hne : (0 : ℕ) ≠ m / 2 := Nat.ne_of_lt ht
      simp only [UnitaryProver.stateAfter, swapVerifier, hne, ↓reduceIte, unitaryLeft_one,
        unitaryEquiv_one_eq]
      unfold UnitaryProver.initVec trivialUnitaryProver
      split_ifs
      · ext ⟨⟨v, b⟩, p⟩
        fin_cases p
        cases v <;> cases b <;>
          simp [reindexVec_apply, prodState_apply, ket_apply]
      · rfl
  | t + 1, ht => by
      have hne : t + 1 ≠ m / 2 := Nat.ne_of_lt ht
      rw [UnitaryProver.stateAfter, stateAfter_trivial_swapVerifier_lt m t (Nat.lt_of_succ_lt ht)]
      simp only [swapVerifier, hne, ↓reduceIte, trivialUnitaryProver, unitaryLeft_one,
        unitaryRight_one, unitaryEquiv_one_eq]

private theorem stateAfter_honestSwap_lt (m : ℕ) :
    ∀ (t : ℕ) (ht : t < m / 2),
      (honestSwapProver m).stateAfter t ht.le = ket ((false, false), (0 : Fin 1))
  | 0, ht => by
      have hne : (0 : ℕ) ≠ m / 2 := Nat.ne_of_lt ht
      simp only [UnitaryProver.stateAfter, swapVerifier, hne, ↓reduceIte, unitaryLeft_one,
        unitaryEquiv_one_eq]
      unfold UnitaryProver.initVec honestSwapProver
      split_ifs
      · ext ⟨⟨v, b⟩, p⟩
        fin_cases p
        cases v <;> cases b <;>
          simp [reindexVec_apply, prodState_apply, ket_apply]
      · rfl
  | t + 1, ht => by
      have hne : t + 1 ≠ m / 2 := Nat.ne_of_lt ht
      rw [UnitaryProver.stateAfter, stateAfter_honestSwap_lt m t (Nat.lt_of_succ_lt ht)]
      simp only [swapVerifier, hne, ↓reduceIte, honestSwapProver, unitaryLeft_one,
        unitaryRight_one, unitaryEquiv_one_eq]

private theorem unitaryEquiv_swap_ket (a b : Bool) :
    unitaryEquiv (unitaryLeft (τ := Fin 1) swapBoolU) (ket ((a, b), (0 : Fin 1))) =
      ket ((b, a), (0 : Fin 1)) := by
  ext ⟨⟨v, w⟩, p⟩
  fin_cases p
  simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, Matrix.mulVec, dotProduct,
    kroneckerMap_apply, OneMemClass.coe_one, Matrix.one_apply, swapBoolU, Matrix.of_apply,
    ket_apply]
  rw [Finset.sum_eq_single ((a, b), (0 : Fin 1))]
  · cases a <;> cases b <;> cases v <;> cases w <;> simp
  · intro x _ hx; simp [hx]
  · simp

private theorem unitaryEquiv_pauliX_ket :
    unitaryEquiv (unitaryRight (ι := Bool) (kronUnitary pauliXU (1 : unitaryGroup (Fin 1) ℂ)))
      (ket ((false, false), (0 : Fin 1))) = ket ((false, true), (0 : Fin 1)) := by
  ext ⟨⟨v, w⟩, p⟩
  fin_cases p
  simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe, Matrix.mulVec,
    dotProduct, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, kroneckerMap_apply,
    OneMemClass.coe_one, Matrix.one_apply, pauliXU, Matrix.of_apply, ket_apply]
  rw [Finset.sum_eq_single ((false, false), (0 : Fin 1))]
  · cases v <;> cases w <;> simp
  · intro x _ hx; simp [hx]
  · simp

/-- The trivial prover against `swapVerifier m` (`m ≥ 2`) achieves acceptance probability `0`. -/
theorem acceptProb_trivial_swapVerifier {m : ℕ} (hm : 2 ≤ m) :
    (trivialUnitaryProver (swapVerifier m)).acceptProb = 0 := by
  unfold UnitaryProver.acceptProb UnitaryProver.finalState
  have hpos : 0 < m / 2 := Nat.div_pos hm (by decide)
  set k := m / 2 - 1
  have hk : k + 1 = m / 2 := Nat.sub_add_cancel hpos
  have hcast : (trivialUnitaryProver (swapVerifier m)).stateAfter (m / 2) le_rfl =
      (trivialUnitaryProver (swapVerifier m)).stateAfter (k + 1) hk.le := by
    congr 1; exact hk.symm
  rw [hcast, UnitaryProver.stateAfter, stateAfter_trivial_swapVerifier_lt m k (by omega)]
  simp only [swapVerifier, hk, ↓reduceIte, trivialUnitaryProver, unitaryRight_one,
    unitaryEquiv_one_eq]
  rw [unitaryEquiv_swap_ket]
  unfold acceptProbVec measureProb
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx
  rcases x with ⟨⟨v, w⟩, p⟩
  subst hx
  simp [ket_apply]

/-- The interactive Pauli-`X` prover against `swapVerifier m` (`m ≥ 2`) achieves acceptance
probability `1`. -/
theorem acceptProb_honestSwapProver {m : ℕ} (hm : 2 ≤ m) :
    (honestSwapProver m).acceptProb = 1 := by
  unfold UnitaryProver.acceptProb UnitaryProver.finalState
  have hpos : 0 < m / 2 := Nat.div_pos hm (by decide)
  set k := m / 2 - 1
  have hk : k + 1 = m / 2 := Nat.sub_add_cancel hpos
  have hcast : (honestSwapProver m).stateAfter (m / 2) le_rfl =
      (honestSwapProver m).stateAfter (k + 1) hk.le := by
    congr 1; exact hk.symm
  rw [hcast, UnitaryProver.stateAfter, stateAfter_honestSwap_lt m k (by omega)]
  simp only [swapVerifier, hk, ↓reduceIte, honestSwapProver]
  rw [unitaryEquiv_pauliX_ket, unitaryEquiv_swap_ket]
  unfold acceptProbVec measureProb
  rw [Finset.sum_eq_single ((true, false), (0 : Fin 1))]
  · simp [ket_apply]
  · intro x _ hx; simp [ket_apply, hx]
  · simp

/-- The optimal unitary value of `swapVerifier m` (`m ≥ 2`) is `1`. -/
theorem qipUnitaryValue_swapVerifier {m : ℕ} (hm : 2 ≤ m) :
    qipUnitaryValue (swapVerifier m) = 1 :=
  le_antisymm (qipUnitaryValue_le_one _)
    (acceptProb_honestSwapProver hm ▸ acceptProb_le_qipUnitaryValue _ (honestSwapProver m))

/-- Non-degenerate 2-qubit `hadamardCoinVerifier 3`: intermediate optimal value `1 / 2 ∈ (0, 1)`,
matching both unitary and embedded CPTP channel prover evaluations. -/
example :
    (trivialUnitaryProver (hadamardCoinVerifier 3)).acceptProb = 1 / 2 ∧
    (trivialUnitaryProver (hadamardCoinVerifier 3)).toChannelProver.acceptProb = 1 / 2 ∧
    0 < qipUnitaryValue (hadamardCoinVerifier 3) ∧
    qipUnitaryValue (hadamardCoinVerifier 3) < 1 := by
  have hval := qipUnitaryValue_hadamardCoinVerifier 3
  have htriv := acceptProb_hadamardCoinVerifier (trivialUnitaryProver (hadamardCoinVerifier 3))
  refine ⟨htriv, ?_, by rw [hval]; norm_num, by rw [hval]; norm_num⟩
  rw [ChannelProver.acceptProb_toChannelProver, htriv]

/-- Non-degenerate 2-qubit interactive `swapVerifier 3`: trivial prover gets `0`, Pauli-`X` prover
gets `1`, and optimal unitary value is `1`. -/
example :
    (trivialUnitaryProver (swapVerifier 3)).acceptProb = 0 ∧
    (honestSwapProver 3).acceptProb = 1 ∧
    qipUnitaryValue (swapVerifier 3) = 1 :=
  ⟨acceptProb_trivial_swapVerifier (by decide),
    acceptProb_honestSwapProver (by decide),
    qipUnitaryValue_swapVerifier (by decide)⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Amplification

open Cslib Cslib.Quantum
open CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic

/-- Exact parallel-repetition value on the non-degenerate 2-qubit `hadamardCoinVerifier 3`:
3-fold parallel repetition drops the optimal value from `1 / 2` to `(1 / 2) ^ 3 = 1 / 8`. -/
example :
    (parallelRepeatProver (trivialUnitaryProver (hadamardCoinVerifier 3)) 3).acceptProb = 1 / 8 ∧
    qipUnitaryValue (parallelRepeatVerifier (hadamardCoinVerifier 3) 3) = 1 / 8 := by
  have htriv : (trivialUnitaryProver (hadamardCoinVerifier 3)).acceptProb = 1 / 2 :=
    acceptProb_hadamardCoinVerifier _
  have hrep : (parallelRepeatProver (trivialUnitaryProver (hadamardCoinVerifier 3)) 3).acceptProb =
      1 / 8 := by
    rw [acceptProb_parallelRepeatProver, htriv]
    norm_num
  have hle : qipUnitaryValue (parallelRepeatVerifier (hadamardCoinVerifier 3) 3) ≤ 1 / 8 := by
    have h := qip3_parallel_soundness (hadamardCoinVerifier 3) (s := 1 / 2) (by norm_num)
      (qipUnitaryValue_hadamardCoinVerifier 3).le 3
    exact h.trans (by norm_num)
  have hge : (1 / 8 : ℝ) ≤ qipUnitaryValue (parallelRepeatVerifier (hadamardCoinVerifier 3) 3) := by
    have h := qip3_parallel_completeness (P := trivialUnitaryProver (hadamardCoinVerifier 3))
      (c := 1 / 2) (by norm_num) htriv.ge 3
    exact (by norm_num : (1 / 8 : ℝ) ≤ (1 / 2) ^ 3).trans h
  exact ⟨hrep, le_antisymm hle hge⟩

/-- On the interactive 2-qubit `swapVerifier 3` (value `1`) and `hadamardCoinVerifier 3`
(value `1 / 2`), parallel repetition preserves perfect completeness and amplifies soundness from
`1 / 2` to `≤ 1 / 100`. -/
example :
    qipUnitaryValue (parallelRepeatVerifier (swapVerifier 3) 3) = 1 ∧
    ∃ k : ℕ,
      qipUnitaryValue (parallelRepeatVerifier (swapVerifier 3) k) = 1 ∧
      qipUnitaryValue (parallelRepeatVerifier (hadamardCoinVerifier 3) k) ≤ 1 / 100 := by
  have hperf : ∀ k : ℕ, qipUnitaryValue (parallelRepeatVerifier (swapVerifier 3) k) = 1 := fun k =>
    (qip3_parallel_perfect_completeness (P := honestSwapProver 3)
      (acceptProb_honestSwapProver (by decide)) k).2
  obtain ⟨k, hk⟩ := qip3_parallel_amplification_arbitrary (s := 1 / 2) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hperf 3, k,
    (hk (swapVerifier 3)).1 ⟨0, honestSwapProver 3, acceptProb_honestSwapProver (by decide)⟩,
    (hk (hadamardCoinVerifier 3)).2 (qipUnitaryValue_hadamardCoinVerifier 3).le⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Amplification

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Parallelization

open Cslib Cslib.Quantum
open CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic

/-- Concrete round-count arithmetic for `halveMessages`. -/
example : halveMessages 4 = 3 ∧ halveMessages 5 = 3 ∧ halveMessages 8 = 5 := by
  decide

/-- On the 4-message interactive 2-qubit `swapVerifier 4` (`qipUnitaryValue = 1`), both
one-step halving and full 3-message compression preserve perfect completeness `1`. -/
example :
    qipUnitaryValue (halveVerifier (swapVerifier 4) (by decide)) = 1 ∧
    qipUnitaryValue (compressToThreeVerifier (swapVerifier 4) (by decide)) = 1 := by
  have hu : qipUnitaryValue (swapVerifier 4) = 1 := qipUnitaryValue_swapVerifier (by decide)
  have hhalf : qipUnitaryValue (halveVerifier (swapVerifier 4) (by decide)) = 1 := by
    refine le_antisymm (qipUnitaryValue_le_one _) ?_
    obtain ⟨Q, hQ⟩ := halveVerifier_completeness (swapVerifier 4) (by decide)
      (honestSwapProver 4) (c := 1) (acceptProb_honestSwapProver (by decide)).ge
    have h1 : 1 ≤ Q.acceptProb := by linarith
    exact h1.trans (acceptProb_le_qipUnitaryValue _ Q)
  exact ⟨hhalf, (kitaevWatrous_m_to_three (swapVerifier 4) (by decide)).2.1 hu⟩

/-- On the 4-message 2-qubit `hadamardCoinVerifier 4` (intermediate value `1 / 2`), one-step
halving bounds soundness strictly below `1` via `(1 + √(1 / 2)) / 2`, and `compressToThreeVerifier`
achieves the explicit Kitaev–Watrous bound `31 / 32`. -/
example :
    qipUnitaryValue (halveVerifier (hadamardCoinVerifier 4) (by decide)) ≤
      (1 + Real.sqrt (1 / 2)) / 2 ∧
    qipUnitaryValue (halveVerifier (hadamardCoinVerifier 4) (by decide)) < 1 ∧
    qipUnitaryValue (compressToThreeVerifier (hadamardCoinVerifier 4) (by decide)) ≤
      31 / 32 := by
  have hle : qipUnitaryValue (hadamardCoinVerifier 4) ≤ 1 / 2 :=
    (qipUnitaryValue_hadamardCoinVerifier 4).le
  have hhalf : qipUnitaryValue (halveVerifier (hadamardCoinVerifier 4) (by decide)) ≤
      (1 + Real.sqrt (1 / 2)) / 2 :=
    halveVerifier_soundness (hadamardCoinVerifier 4) (by decide) hle
  have hsqrt : Real.sqrt (1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have hcomp : qipUnitaryValue (compressToThreeVerifier (hadamardCoinVerifier 4) (by decide)) ≤
      1 - (1 - 1 / 2) / (4 : ℝ) ^ 2 :=
    (kitaevWatrous_m_to_three (hadamardCoinVerifier 4) (by decide)).2.2 hle
  refine ⟨hhalf, hhalf.trans_lt (by linarith), hcomp.trans (by norm_num)⟩

/-- External-`module` register-type and `Fintype`/`DecidableEq` reduction checks under ordinary
imports (no `import all`), including the recursive `m = 4` and `m = 8` branches. -/
example :
    CompressedVReg Bool Bool 0 = Bool ∧
    CompressedMReg Bool Bool 0 = Bool ∧
    CompressedVReg Bool Bool 1 = Bool ∧
    CompressedMReg Bool Bool 1 = Bool ∧
    CompressedVReg Bool Bool 2 = (Bool × Bool) ∧
    CompressedVReg Bool Bool 3 = Bool ∧
    CompressedMReg Bool Bool 3 = Bool ∧
    CompressedVReg Bool Bool 4 = HalveVReg Bool ∧
    CompressedMReg Bool Bool 4 = HalveMReg Bool Bool ∧
    CompressedVReg Bool Bool 8 = HalveVReg (HalveVReg Bool) ∧
    CompressedMReg Bool Bool 8 = HalveMReg (HalveVReg Bool) (HalveMReg Bool Bool) ∧
    @Fintype.card (HalveVReg Bool) instFintypeHalveVReg = 16 ∧
    @Fintype.card (HalveMReg Bool Bool) instFintypeHalveMReg = 8 ∧
    @Fintype.card (CompressedVReg Bool Bool 2) instFintypeCompressedVReg = 4 ∧
    @Fintype.card (CompressedVReg Bool Bool 3) instFintypeCompressedVReg = 2 ∧
    @Fintype.card (CompressedMReg Bool Bool 3) instFintypeCompressedMReg = 2 ∧
    @Fintype.card (CompressedVReg Bool Bool 4) instFintypeCompressedVReg = 16 ∧
    @Fintype.card (CompressedMReg Bool Bool 4) instFintypeCompressedMReg = 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    @decide (((false, true, false, true) : HalveVReg Bool) = (false, false, false, true))
      (instDecidableEqHalveVReg _ _) = false ∧
    @decide (((false, true, false) : HalveMReg Bool Bool) = (false, true, false))
      (instDecidableEqHalveMReg _ _) = true ∧
    @decide ((true : CompressedVReg Bool Bool 3) = true)
      (instDecidableEqCompressedVReg (VReg := Bool) (MReg := Bool) (m := 3) _ _) = true ∧
    @decide ((false : CompressedMReg Bool Bool 3) = false)
      (instDecidableEqCompressedMReg (VReg := Bool) (MReg := Bool) (m := 3) _ _) = true ∧
    @decide (((false, true, false, true) : CompressedVReg Bool Bool 4) =
        (false, false, false, true))
      (instDecidableEqCompressedVReg (VReg := Bool) (MReg := Bool) (m := 4) _ _) = false ∧
    @decide (((false, true, false) : CompressedMReg Bool Bool 4) = (false, true, false))
      (instDecidableEqCompressedMReg (VReg := Bool) (MReg := Bool) (m := 4) _ _) = true ∧
    @decide (((false, true, false, (false, true, false, true)) : CompressedVReg Bool Bool 8) =
        (false, true, false, (false, false, false, true)))
      (instDecidableEqCompressedVReg (VReg := Bool) (MReg := Bool) (m := 8) _ _) = false ∧
    @decide (((false, (false, true, false, true), (false, true, false)) :
          CompressedMReg Bool Bool 8) =
        (false, (false, true, false, true), (false, true, false)))
      (instDecidableEqCompressedMReg (VReg := Bool) (MReg := Bool) (m := 8) _ _) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Public verifier-interface checks for `compressToThreeVerifier` on `m ∈ {1, 2, 3}` and
recursive halving on `m = 4` and `m = 8`, expressed strictly in terms of the input verifiers and
`halveVerifier`. -/
example (V₁ : QIPVerifier 1 Bool Bool) (V₂ : QIPVerifier 2 Bool Bool)
    (V₃ : QIPVerifier 3 Bool Bool) (V₄ : QIPVerifier 4 Bool Bool)
    (V₈ : QIPVerifier 8 Bool Bool) :
    (compressToThreeVerifier V₁ (by decide)).v0 = V₁.v0 ∧
    (compressToThreeVerifier V₁ (by decide)).step ⟨0, by decide⟩ = V₁.step ⟨0, by decide⟩ ∧
    (compressToThreeVerifier V₁ (by decide)).step ⟨1, by decide⟩ = 1 ∧
    (compressToThreeVerifier V₂ (by decide)).v0 = (V₂.v0, V₂.m0) ∧
    ((true, false) ∈ (compressToThreeVerifier V₂ (by decide)).acc ↔ true ∈ V₂.acc) ∧
    ((compressToThreeVerifier V₂ (by decide)).step ⟨0, by decide⟩ :
        Matrix (CompressedVReg Bool Bool 2 × CompressedMReg Bool Bool 2)
          (CompressedVReg Bool Bool 2 × CompressedMReg Bool Bool 2) ℂ)
        ((false, true), false) ((false, false), true) =
      (V₂.step ⟨0, by decide⟩ : Matrix _ _ ℂ) (false, false) (false, false) ∧
    compressToThreeVerifier V₃ (by decide) = V₃ ∧
    compressToThreeVerifier V₄ (by decide) = halveVerifier V₄ (by decide) ∧
    compressToThreeVerifier V₈ (by decide) =
      halveVerifier (halveVerifier V₈ (by decide)) (by decide) := by
  refine ⟨compressToThreeVerifier_one_v0 V₁ (by decide),
    compressToThreeVerifier_one_step V₁ (by decide) ⟨0, by decide⟩,
    compressToThreeVerifier_one_step V₁ (by decide) ⟨1, by decide⟩,
    compressToThreeVerifier_two_v0 V₂ (by decide),
    mem_compressToThreeVerifier_two_acc V₂ (by decide) true false,
    (compressToThreeVerifier_two_step_zero_apply V₂ (by decide)
      false true false false false true).trans (by simp),
    compressToThreeVerifier_three V₃ (by decide),
    (eq_of_heq (compressToThreeVerifier_heq_of_four_le V₄ (by decide))).trans
      (compressToThreeVerifier_three _ _), ?_⟩
  have h1 := eq_of_heq (compressToThreeVerifier_heq_of_four_le V₈ (by decide))
  have h2 := eq_of_heq
    (compressToThreeVerifier_heq_of_four_le (halveVerifier V₈ (by decide)) (by decide))
  exact h1.trans (h2.trans (compressToThreeVerifier_three _ _))

/-- Concrete `m = 4` compression-path fixture on `hadamardCoinVerifier 4`: checks initial
registers, accepting set, and both step-`0` and step-`1` unitary entries of
`compressToThreeVerifier` against one `halveVerifier` step (catching any replacement of the
recursive branch with an unrelated verifier). -/
example :
    let C := compressToThreeVerifier (hadamardCoinVerifier 4) (by decide)
    C.v0 = (false, false, false, false) ∧
    C.m0 = (false, false, false) ∧
    ((false, true, false, false) : CompressedVReg Bool Bool 4) ∈ C.acc ∧
    ((false, false, false, true) : CompressedVReg Bool Bool 4) ∉ C.acc ∧
    (C.step ⟨0, by decide⟩ :
        Matrix (CompressedVReg Bool Bool 4 × CompressedMReg Bool Bool 4)
          (CompressedVReg Bool Bool 4 × CompressedMReg Bool Bool 4) ℂ)
        ((true, false, false, false), (true, false, false))
        ((false, false, false, false), (false, false, false)) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ∧
    (C.step ⟨1, by decide⟩ :
        Matrix (CompressedVReg Bool Bool 4 × CompressedMReg Bool Bool 4)
          (CompressedVReg Bool Bool 4 × CompressedMReg Bool Bool 4) ℂ)
        ((true, true, false, true), (false, false, false))
        ((true, false, false, false), (false, false, false)) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ∧
    (C.step ⟨1, by decide⟩ :
        Matrix (CompressedVReg Bool Bool 4 × CompressedMReg Bool Bool 4)
          (CompressedVReg Bool Bool 4 × CompressedMReg Bool Bool 4) ℂ)
        ((false, true, false, false), (false, false, false))
        ((false, false, false, false), (false, false, false)) = 1 := by
  intro C
  have hC : C = halveVerifier (hadamardCoinVerifier 4) (by decide) :=
    (eq_of_heq (compressToThreeVerifier_heq_of_four_le (hadamardCoinVerifier 4) (by decide))).trans
      (compressToThreeVerifier_three _ _)
  rw [hC]
  refine ⟨halveVerifier_v0 (hadamardCoinVerifier 4) (by decide),
    halveVerifier_m0 (hadamardCoinVerifier 4) (by decide),
    (mem_halveVerifier_acc (hadamardCoinVerifier 4) (by decide) false true false false).mpr rfl,
    fun h => Bool.false_ne_true
      ((mem_halveVerifier_acc (hadamardCoinVerifier 4) (by decide) false false false true).mp h),
    ?_, ?_, ?_⟩
  · exact (halveVerifier_step_zero_apply (hadamardCoinVerifier 4) (by decide)
      true false false false true false false
      false false false false false false false).trans
      (by simp [Gate.hadamardMatrix, hadamardCoinVerifier])
  · exact (halveVerifier_step_succ_apply (hadamardCoinVerifier 4) (by decide)
      ⟨1, by decide⟩ (by decide)
      true true false true false false false
      true false false false false false false).trans
      (by simp [halveMessages, hadamardCoinVerifier, kronUnitary_coe, hadamardBoolU])
  · exact (halveVerifier_step_succ_apply (hadamardCoinVerifier 4) (by decide)
      ⟨1, by decide⟩ (by decide)
      false true false false false false false
      false false false false false false false).trans
      (by simp [hadamardCoinVerifier])

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Parallelization

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.PerfectCompleteness

open Cslib.Quantum
open CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic

/-- A 2-qubit `m`-message verifier accepting on the private outcomes in `S` with identity steps. -/
private noncomputable def constVerifier (m : ℕ) (S : Finset Bool) : QIPVerifier m Bool Bool where
  v0 := false
  m0 := false
  acc := S
  step _ := 1

private theorem acceptProb_constVerifier_empty {m : ℕ} {PReg : Type*} [Fintype PReg]
    [DecidableEq PReg] (P : UnitaryProver (constVerifier m ∅) PReg) : P.acceptProb = 0 := by
  simp [UnitaryProver.acceptProb, acceptProbVec, measureProb, constVerifier]

private theorem acceptProb_constVerifier_univ {m : ℕ} {PReg : Type*} [Fintype PReg]
    [DecidableEq PReg] (P : UnitaryProver (constVerifier m Finset.univ) PReg) :
    P.acceptProb = 1 := by
  have h := measureProb_univ P.finalState
  rw [show ‖P.finalState‖ = 1 from P.norm_stateAfter _ _, one_pow] at h
  simpa [UnitaryProver.acceptProb, acceptProbVec, constVerifier] using h

private theorem qipUnitaryValue_constVerifier_empty (m : ℕ) :
    qipUnitaryValue (constVerifier m ∅) = 0 :=
  le_antisymm ((qipUnitaryValue_le_iff _).mpr fun _ P => (acceptProb_constVerifier_empty P).le)
    (qipUnitaryValue_nonneg _)

/-- Boundary `m = 0` through `padZeroToTwo`, and tightness of the soundness bound at `b = 0`:
padding the always-rejecting `0`-message verifier and applying `toPerfectCompleteness` with
`a = 1 / 3` gives value exactly `1 - a = 2 / 3`. -/
example :
    qipUnitaryValue (toPerfectCompleteness (padZeroToTwo (constVerifier 0 ∅)) (1 / 3)
      (by norm_num) (by norm_num)) = 2 / 3 := by
  have hV : qipUnitaryValue (padZeroToTwo (constVerifier 0 ∅)) = 0 := by
    rw [qipUnitaryValue_padZeroToTwo, qipUnitaryValue_constVerifier_empty]
  refine le_antisymm ?_ ?_
  · have h := (toPerfectCompleteness_soundness _ (1 / 3) (by norm_num) (by norm_num) hV.le
      (by norm_num)).1
    rw [mul_zero, Real.sqrt_zero, zero_add, sub_zero, mul_one, Real.sq_sqrt (by norm_num)] at h
    linarith
  · obtain ⟨Q, hQ⟩ := toPerfectCompleteness_completeness _ (by norm_num) (1 / 3) (by norm_num)
      (by norm_num) (trivialUnitaryProver (padZeroToTwo (constVerifier 0 ∅))) zero_le_one le_rfl
    have hp : (trivialUnitaryProver (padZeroToTwo (constVerifier 0 ∅))).acceptProb = 0 :=
      le_antisymm (hV ▸ acceptProb_le_qipUnitaryValue _ _) (by
        unfold UnitaryProver.acceptProb acceptProbVec
        exact measureProb_nonneg _ _)
    rw [hp, one_mul, mul_zero, Real.sqrt_zero, zero_add, sub_zero, mul_one,
      Real.sq_sqrt (by norm_num)] at hQ
    linarith [acceptProb_le_qipUnitaryValue _ Q]

/-- Boundaries `a = 0` (with acceptance probability `0`) and `a = 1` (with acceptance probability
`1`), and dilution `a = 1 / 2 < 1` at `m = 1`: each admits a prover accepting with probability
exactly `1`. -/
example :
    (∃ Q : UnitaryProver (toPerfectCompleteness (constVerifier 1 ∅) 0 le_rfl zero_le_one) (Fin 1),
      Q.acceptProb = 1) ∧
    (∃ Q : UnitaryProver (toPerfectCompleteness (constVerifier 1 Finset.univ) 1 zero_le_one le_rfl)
      (Fin 1), Q.acceptProb = 1) ∧
    ∃ Q : UnitaryProver (toPerfectCompleteness (constVerifier 1 Finset.univ) (1 / 2)
      (by norm_num) (by norm_num)) (Fin 1), Q.acceptProb = 1 :=
  ⟨toPerfectCompleteness_perfect _ le_rfl 0 _ _ (trivialUnitaryProver _)
      (acceptProb_constVerifier_empty _).ge,
    toPerfectCompleteness_perfect _ le_rfl 1 _ _ (trivialUnitaryProver _)
      (acceptProb_constVerifier_univ _).ge,
    toPerfectCompleteness_perfect _ le_rfl _ _ _ (trivialUnitaryProver _) (by
      rw [acceptProb_constVerifier_univ]
      norm_num)⟩

/-- On the 2-qubit `hadamardCoinVerifier 3` (`qipUnitaryValue = 1 / 2`), `a = 1 / 2` yields perfect
completeness (`acceptProb = 1`), and `a = 3 / 4` gives value exactly
`(√(3 / 4 · 1 / 2) + √(1 / 4 · 1 / 2))²` (tightness at an intermediate value). -/
example :
    (∃ Q : UnitaryProver (toPerfectCompleteness (hadamardCoinVerifier 3) (1 / 2) (by norm_num)
      (by norm_num)) (Fin 1), Q.acceptProb = 1) ∧
    qipUnitaryValue (toPerfectCompleteness (hadamardCoinVerifier 3) (3 / 4) (by norm_num)
      (by norm_num)) =
      (Real.sqrt (3 / 4 * (1 / 2)) + Real.sqrt ((1 - 3 / 4) * (1 - 1 / 2))) ^ 2 := by
  refine ⟨toPerfectCompleteness_perfect _ (by decide) _ _ _ (trivialUnitaryProver _)
      (acceptProb_hadamardCoinVerifier _).ge, le_antisymm ?_ ?_⟩
  · exact (toPerfectCompleteness_soundness _ (3 / 4) (by norm_num) (by norm_num)
      (qipUnitaryValue_hadamardCoinVerifier 3).le (by norm_num)).1
  · obtain ⟨Q, hQ⟩ := toPerfectCompleteness_completeness _ (by decide) (3 / 4) (by norm_num)
      (by norm_num) (trivialUnitaryProver (hadamardCoinVerifier 3)) zero_le_one le_rfl
    rw [acceptProb_hadamardCoinVerifier, one_mul] at hQ
    exact hQ ▸ acceptProb_le_qipUnitaryValue _ Q

/-- Even `m = 2`: interactive `swapVerifier 2` (`qipUnitaryValue = 1`) achieves completeness `1`
under `a = 1 / 2`, while `constVerifier 2 ∅` has soundness at most `8 / 9` (`a = 2 / 3, b = 1 / 3`)
and `35 / 36` (`a = 1 / 2, b = 1 / 3`). -/
example :
    (∃ Q : UnitaryProver (toPerfectCompleteness (swapVerifier 2) (1 / 2) (by norm_num)
      (by norm_num)) (Fin 1), Q.acceptProb = 1) ∧
    qipUnitaryValue (toPerfectCompleteness (constVerifier 2 ∅) (2 / 3) (by norm_num)
      (by norm_num)) ≤ 8 / 9 ∧
    qipUnitaryValue (toPerfectCompleteness (constVerifier 2 ∅) (1 / 2) (by norm_num)
      (by norm_num)) ≤ 35 / 36 := by
  have hV : qipUnitaryValue (constVerifier 2 ∅) ≤ 1 / 3 := by
    rw [qipUnitaryValue_constVerifier_empty]
    norm_num
  refine ⟨toPerfectCompleteness_perfect _ (by decide) _ _ _ (honestSwapProver 2) (by
      rw [acceptProb_honestSwapProver (by decide)]
      norm_num),
    (toPerfectCompleteness_soundness _ _ _ _ hV (by norm_num)).2.trans (by norm_num),
    (toPerfectCompleteness_soundness _ _ _ _ hV (by norm_num)).2.trans (by norm_num)⟩

/-- End-to-end `3`-message reduction: `10` parallel repetitions drive soundness of the rejecting
`1`-message verifier at `a = 1` to at most `1 / 3`, while `swapVerifier 2` at `a = 1 / 2` keeps a
prover accepting with probability exactly `1`. -/
example :
    qipUnitaryValue (toThreeMessagePerfect (constVerifier 1 ∅) 1 zero_le_one le_rfl 10) ≤ 1 / 3 ∧
    ∃ (d : ℕ) (Q : UnitaryProver (toThreeMessagePerfect (swapVerifier 2) (1 / 2)
      (by norm_num) (by norm_num) 10) (Fin 10 → Fin (d + 1))), Q.acceptProb = 1 := by
  refine ⟨(toThreeMessagePerfect_soundness _ 1 _ _ 10
    (qipUnitaryValue_constVerifier_empty 1).le zero_le_one).trans (by norm_num), ?_⟩
  exact (toThreeMessagePerfect_completeness _ (by decide) _ _ _ 10).1
    ⟨0, honestSwapProver 2, by rw [acceptProb_honestSwapProver (by decide)]; norm_num⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.PerfectCompleteness

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Purification

open Cslib Cslib.Quantum Matrix
open CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic
open scoped Kronecker

/-- Non-unitary Stinespring dilation test on the 2-Kraus completely dephasing channel
(`K₀ = |0⟩⟨0|`, `K₁ = |1⟩⟨1|`): its dilated unitary maps `|+⟩⟨+|` (off-diagonal coherence
`1 / 2 ≠ 0`) to the maximally mixed state `(1 / 2) • I` (off-diagonal coherence `0`, diagonal
`1 / 2`). -/
example :
    let Φ : CPTPChannel Bool Bool :=
      { krausCount := 2
        kraus := fun k => Matrix.diagonal fun b => if b = (k.val == 1) then 1 else 0
        isTracePreserving := by
          ext a b
          simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
          cases a <;> cases b <;> simp }
    let plusState : EuclideanSpace ℂ Bool :=
      WithLp.equiv 2 (Bool → ℂ) |>.symm fun _ => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    Φ.krausCount = 2 ∧
    (pureState plusState) false true = (2 : ℂ)⁻¹ ∧
    ∃ U : unitaryGroup (Bool × Fin Φ.krausCount) ℂ,
      let ρ_out := partialTraceRight
        ((U : Matrix _ _ ℂ) *
          (pureState plusState ⊗ₖ pureState (ket (⟨0, Φ.krausCount_pos⟩ :
            Fin Φ.krausCount))) *
          (U : Matrix _ _ ℂ)ᴴ)
      ρ_out = Φ.apply (pureState plusState) ∧
      ρ_out false true = 0 ∧
      ρ_out false false = (2 : ℂ)⁻¹ ∧
      ρ_out true true = (2 : ℂ)⁻¹ := by
  intro Φ plusState
  have hs : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    have hr : ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using hc
  have hplus : ∀ a b : Bool, (pureState plusState) a b = (2 : ℂ)⁻¹ := by
    intro a b
    simp only [pureState_apply, plusState, WithLp.equiv_symm_apply, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, hs]
  obtain ⟨U, hU⟩ := stinespring_dilation Φ
  refine ⟨rfl, hplus false true, U, hU (pureState plusState), ?_, ?_, ?_⟩
  · rw [hU (pureState plusState)]
    simp [CPTPChannel.apply, Φ, Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply]
  · rw [hU (pureState plusState)]
    simp only [CPTPChannel.apply, Φ, Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fintype.sum_bool]
    simpa using hplus false false
  · rw [hU (pureState plusState)]
    simp only [CPTPChannel.apply, Φ, Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fintype.sum_bool]
    simpa using hplus true true

/-- On the non-degenerate 2-qubit `hadamardCoinVerifier 3` (intermediate optimal value `1 / 2`)
and interactive `swapVerifier 3` (optimal value `1`), general CPTP-channel value and
bounded-workspace unitary value agree with the unbounded unitary value. -/
example :
    qipChannelValue (hadamardCoinVerifier 3) = 1 / 2 ∧
    qipUnitaryValueBounded (hadamardCoinVerifier 3)
      (boundedProverDim (hadamardCoinVerifier 3)) = 1 / 2 ∧
    qipChannelValue (swapVerifier 3) = 1 ∧
    qipUnitaryValueBounded (swapVerifier 3) (boundedProverDim (swapVerifier 3)) = 1 := by
  have hH := qipUnitaryValue_hadamardCoinVerifier 3
  have hS := qipUnitaryValue_swapVerifier (m := 3) (by decide)
  refine ⟨by rw [qipValue_channel_eq_unitary, hH], ?_,
    by rw [qipValue_channel_eq_unitary, hS], ?_⟩
  · rw [← qipValue_channel_eq_unitary_bounded, qipValue_channel_eq_unitary, hH]
  · rw [← qipValue_channel_eq_unitary_bounded, qipValue_channel_eq_unitary, hS]

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Purification

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.MatrixWeightsSDP

open Cslib Cslib.Quantum Cslib.Matrix.MMWU Matrix
open CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic
open scoped Matrix.Norms.L2Operator ComplexOrder

private noncomputable def pertAcc (V : QIPVerifier 3 Bool Bool) (ε γ η : ℝ) :
    ℕ → Matrix (Bool × Bool) (Bool × Bool) ℂ × Matrix Bool Bool ℂ
  | 0 => (0, 0)
  | t + 1 =>
      let prev := pertAcc V ε γ η t
      let g := qip3OracleGain V γ
        (traceNormalize (NormedSpace.exp (ε • prev.1) +
          η • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)))
        (traceNormalize (NormedSpace.exp (ε • prev.2) + η • (1 : Matrix Bool Bool ℂ)))
      (prev.1 + g.1, prev.2 + g.2)

private noncomputable def pertW₁ (V : QIPVerifier 3 Bool Bool) (ε γ η : ℝ) (t : ℕ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  NormedSpace.exp (ε • (pertAcc V ε γ η t).1) + η • 1

private noncomputable def pertW₂ (V : QIPVerifier 3 Bool Bool) (ε γ η : ℝ) (t : ℕ) :
    Matrix Bool Bool ℂ :=
  NormedSpace.exp (ε • (pertAcc V ε γ η t).2) + η • 1

private theorem pertAcc_eq_sum (V : QIPVerifier 3 Bool Bool) (ε γ η : ℝ) (t : ℕ) :
    (pertAcc V ε γ η t).1 = ∑ u ∈ Finset.range t,
      (qip3OracleGain V γ (traceNormalize (pertW₁ V ε γ η u))
        (traceNormalize (pertW₂ V ε γ η u))).1 ∧
    (pertAcc V ε γ η t).2 = ∑ u ∈ Finset.range t,
      (qip3OracleGain V γ (traceNormalize (pertW₁ V ε γ η u))
        (traceNormalize (pertW₂ V ε γ η u))).2 := by
  induction t with
  | zero => simp [pertAcc]
  | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
      exact ⟨rfl, rfl⟩

private theorem pertAcc_isHermitian (V : QIPVerifier 3 Bool Bool) (ε γ η : ℝ) (t : ℕ) :
    (pertAcc V ε γ η t).1.IsHermitian ∧ (pertAcc V ε γ η t).2.IsHermitian := by
  induction t with
  | zero => exact ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩
  | succ t ih =>
      have hg := (qip3OracleGain_isHermitian_and_norm_le_one V γ
        (traceNormalize (pertW₁ V ε γ η t)) (traceNormalize (pertW₂ V ε γ η t))).1
      exact ⟨ih.1.add hg.1, ih.2.add hg.2⟩

private theorem pertW_isHermitian (V : QIPVerifier 3 Bool Bool) (ε γ η : ℝ) (t : ℕ) :
    (pertW₁ V ε γ η t).IsHermitian ∧ (pertW₂ V ε γ η t).IsHermitian := by
  have hacc := pertAcc_isHermitian V ε γ η t
  have h₁ : (ε • (pertAcc V ε γ η t).1).IsHermitian := by
    simpa only [IsHermitian, conjTranspose_smul, star_trivial] using congrArg (ε • ·) hacc.1.eq
  have h₂ : (ε • (pertAcc V ε γ η t).2).IsHermitian := by
    simpa only [IsHermitian, conjTranspose_smul, star_trivial] using congrArg (ε • ·) hacc.2.eq
  have h1s {κ : Type} [Fintype κ] [DecidableEq κ] :
      (η • (1 : Matrix κ κ ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
  exact ⟨h₁.posSemidef_exp.isHermitian.add h1s, h₂.posSemidef_exp.isHermitian.add h1s⟩

private theorem pertW_approx (V : QIPVerifier 3 Bool Bool) (ε γ : ℝ) {η : ℝ} (hη0 : 0 ≤ η)
    (t : ℕ) :
    ‖pertW₁ V ε γ η t - NormedSpace.exp (mmwuLogPotential ε
      (fun u => (qip3OracleGain V γ (traceNormalize (pertW₁ V ε γ η u))
        (traceNormalize (pertW₂ V ε γ η u))).1) t)‖ ≤ η ∧
    ‖pertW₂ V ε γ η t - NormedSpace.exp (mmwuLogPotential ε
      (fun u => (qip3OracleGain V γ (traceNormalize (pertW₁ V ε γ η u))
        (traceNormalize (pertW₂ V ε γ η u))).2) t)‖ ≤ η := by
  have hsum := pertAcc_eq_sum V ε γ η t
  have hlog₁ : mmwuLogPotential ε (fun u => (qip3OracleGain V γ
      (traceNormalize (pertW₁ V ε γ η u)) (traceNormalize (pertW₂ V ε γ η u))).1) t =
      ε • (pertAcc V ε γ η t).1 := by
    rw [mmwuLogPotential, ← hsum.1]
  have hlog₂ : mmwuLogPotential ε (fun u => (qip3OracleGain V γ
      (traceNormalize (pertW₁ V ε γ η u)) (traceNormalize (pertW₂ V ε γ η u))).2) t =
      ε • (pertAcc V ε γ η t).2 := by
    rw [mmwuLogPotential, ← hsum.2]
  rw [hlog₁, hlog₂, pertW₁, pertW₂, add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hη0]
  exact ⟨by simp, by simp⟩

/-- Concrete 2-dimensional exact MMWU SDP separation on `swapVerifier 3` (`qipUnitaryValue = 1`)
and `hadamardCoinVerifier 3` (`qipUnitaryValue = 1 / 2`) at promise `(c, s) = (3 / 4, 1 / 2)`. -/
example :
    ((∃ t < qip3MMWURounds Bool Bool (3 / 4) (1 / 2),
      qip3FeasibleCert (swapVerifier 3) (3 / 4) (1 / 2)
        (qip3ExactXi (swapVerifier 3) ((3 / 4 - 1 / 2) ^ 2 / 512) ((3 / 4 + 1 / 2) / 2) t)
        (qip3ExactSigma (swapVerifier 3) ((3 / 4 - 1 / 2) ^ 2 / 512) ((3 / 4 + 1 / 2) / 2) t)) ↔
      (3 / 4 : ℝ) ≤ qipUnitaryValue (swapVerifier 3)) ∧
    (∃ t < qip3MMWURounds Bool Bool (3 / 4) (1 / 2),
      qip3FeasibleCert (swapVerifier 3) (3 / 4) (1 / 2)
        (qip3ExactXi (swapVerifier 3) ((3 / 4 - 1 / 2) ^ 2 / 512) ((3 / 4 + 1 / 2) / 2) t)
        (qip3ExactSigma (swapVerifier 3) ((3 / 4 - 1 / 2) ^ 2 / 512)
          ((3 / 4 + 1 / 2) / 2) t)) ∧
    (∀ t,
      ¬ qip3FeasibleCert (hadamardCoinVerifier 3) (3 / 4) (1 / 2)
        (qip3ExactXi (hadamardCoinVerifier 3) ((3 / 4 - 1 / 2) ^ 2 / 512)
          ((3 / 4 + 1 / 2) / 2) t)
        (qip3ExactSigma (hadamardCoinVerifier 3) ((3 / 4 - 1 / 2) ^ 2 / 512)
          ((3 / 4 + 1 / 2) / 2) t)) := by
  have hS : (3 / 4 : ℝ) ≤ qipUnitaryValue (swapVerifier 3) := by
    rw [qipUnitaryValue_swapVerifier (m := 3) (by decide)]
    norm_num
  have hH : qipUnitaryValue (hadamardCoinVerifier 3) ≤ 1 / 2 :=
    (qipUnitaryValue_hadamardCoinVerifier 3).le
  exact ⟨qip3ExactMMWU_separates (swapVerifier 3) (by norm_num) (Or.inl hS),
    qip3ExactMMWU_complete (swapVerifier 3) (by norm_num) hS,
    qip3ExactMMWU_sound (hadamardCoinVerifier 3) (by norm_num) hH⟩

/-- Concrete 2-dimensional controlled-precision MMWU trajectory at nonzero error budget
`η = qip3MMWUTol Bool Bool (3 / 4) (1 / 2) > 0` (`W_t = exp(H_t) + η • 1`), witnessing joint
satisfiability and separation for `swapVerifier 3` and `hadamardCoinVerifier 3`. -/
example :
    let η := qip3MMWUTol Bool Bool (3 / 4) (1 / 2)
    let ε : ℝ := (3 / 4 - 1 / 2) ^ 2 / 512
    let γ : ℝ := (3 / 4 + 1 / 2) / 2
    0 < η ∧
    ((∃ t < qip3MMWURounds Bool Bool (3 / 4) (1 / 2),
      qip3FeasibleCert (swapVerifier 3) (3 / 4) (1 / 2)
        (traceNormalize (pertW₁ (swapVerifier 3) ε γ η t))
        (traceNormalize (pertW₂ (swapVerifier 3) ε γ η t))) ↔
      (3 / 4 : ℝ) ≤ qipUnitaryValue (swapVerifier 3)) ∧
    ((∀ t < qip3MMWURounds Bool Bool (3 / 4) (1 / 2),
      IsDensityMatrix (traceNormalize (pertW₁ (swapVerifier 3) ε γ η t)) ∧
      IsDensityMatrix (traceNormalize (pertW₂ (swapVerifier 3) ε γ η t))) ∧
      ∃ t < qip3MMWURounds Bool Bool (3 / 4) (1 / 2),
        qip3FeasibleCert (swapVerifier 3) (3 / 4) (1 / 2)
          (traceNormalize (pertW₁ (swapVerifier 3) ε γ η t))
          (traceNormalize (pertW₂ (swapVerifier 3) ε γ η t))) ∧
    (∀ t < qip3MMWURounds Bool Bool (3 / 4) (1 / 2),
      ¬ qip3FeasibleCert (hadamardCoinVerifier 3) (3 / 4) (1 / 2)
        (traceNormalize (pertW₁ (hadamardCoinVerifier 3) ε γ η t))
        (traceNormalize (pertW₂ (hadamardCoinVerifier 3) ε γ η t))) := by
  intro η ε γ
  have hη_pos : 0 < η := mul_pos (by norm_num) (Real.exp_pos _)
  have hS : (3 / 4 : ℝ) ≤ qipUnitaryValue (swapVerifier 3) := by
    rw [qipUnitaryValue_swapVerifier (m := 3) (by decide)]
    norm_num
  have hH : qipUnitaryValue (hadamardCoinVerifier 3) ≤ 1 / 2 :=
    (qipUnitaryValue_hadamardCoinVerifier 3).le
  refine ⟨hη_pos,
    qip3MMWU_separates (swapVerifier 3) (by norm_num) (Or.inl hS)
      (fun t _ => (pertW_isHermitian (swapVerifier 3) ε γ η t).1)
      (fun t _ => (pertW_isHermitian (swapVerifier 3) ε γ η t).2)
      le_rfl
      (fun t _ => (pertW_approx (swapVerifier 3) ε γ hη_pos.le t).1)
      (fun t _ => (pertW_approx (swapVerifier 3) ε γ hη_pos.le t).2),
    qip3MMWU_perturbed_complete (swapVerifier 3) (by norm_num)
      (fun t _ => (pertW_isHermitian (swapVerifier 3) ε γ η t).1)
      (fun t _ => (pertW_isHermitian (swapVerifier 3) ε γ η t).2)
      le_rfl
      (fun t _ => (pertW_approx (swapVerifier 3) ε γ hη_pos.le t).1)
      (fun t _ => (pertW_approx (swapVerifier 3) ε γ hη_pos.le t).2)
      hS,
    qip3MMWU_perturbed_sound (hadamardCoinVerifier 3) (by norm_num)
      (fun t _ => (pertW_isHermitian (hadamardCoinVerifier 3) ε γ η t).1)
      (fun t _ => (pertW_isHermitian (hadamardCoinVerifier 3) ε γ η t).2)
      le_rfl
      (fun t _ => (pertW_approx (hadamardCoinVerifier 3) ε γ hη_pos.le t).1)
      (fun t _ => (pertW_approx (hadamardCoinVerifier 3) ε γ hη_pos.le t).2)
      hH⟩

/-- Concrete 2-dimensional checks exercising primal SDP operators, adjoint trace duality,
prover-to-SDP equivalence, oracle norm/Hermitian bounds, and `qip3ExactAcc` on
`swapVerifier 3` and `hadamardCoinVerifier 3`. -/
example (P : UnitaryProver (swapVerifier 3) Unit) (σ : Matrix Bool Bool ℂ)
    {ξ : Matrix (Bool × Bool) (Bool × Bool) ℂ} (hξ : IsDensityMatrix ξ) (hσ : IsDensityMatrix σ)
    (hacc : (5 / 8 : ℝ) ≤ (qip3AcceptOp (swapVerifier 3) * ξ).trace.re)
    (htr : Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 (swapVerifier 3) σ) ≤
      (1 / 64 : ℝ)) :
    (qip3AcceptOp (swapVerifier 3)).IsHermitian ∧
    ‖qip3AcceptOp (swapVerifier 3)‖ ≤ 1 ∧
    (qip3InitChannelAdjoint (swapVerifier 3) (1 : Matrix Bool Bool ℂ)).IsHermitian ∧
    ‖qip3InitChannelAdjoint (swapVerifier 3) (1 : Matrix Bool Bool ℂ)‖ ≤
      ‖(1 : Matrix Bool Bool ℂ)‖ ∧
    (qip3InitChannelAdjoint (swapVerifier 3) (1 : Matrix Bool Bool ℂ) * σ).trace =
      ((1 : Matrix Bool Bool ℂ) * qip3Channel1 (swapVerifier 3) σ).trace ∧
    (((qip3OracleGain (swapVerifier 3) (5 / 8) ξ σ).1.IsHermitian ∧
      (qip3OracleGain (swapVerifier 3) (5 / 8) ξ σ).2.IsHermitian) ∧
      (‖(qip3OracleGain (swapVerifier 3) (5 / 8) ξ σ).1‖ ≤ 1 ∧
        ‖(qip3OracleGain (swapVerifier 3) (5 / 8) ξ σ).2‖ ≤ 1)) ∧
    qip3ExactAcc (swapVerifier 3) (1 / 256) (5 / 8) 0 = (0, 0) ∧
    (∃ (ξp : Matrix (Bool × Bool) (Bool × Bool) ℂ) (σp : Matrix Bool Bool ℂ),
      IsDensityMatrix ξp ∧ IsDensityMatrix σp ∧
        partialTraceRight ξp = qip3Channel1 (swapVerifier 3) σp ∧
        (qip3AcceptOp (swapVerifier 3) * ξp).trace.re = P.acceptProb) ∧
    (∃ P' : UnitaryProver (swapVerifier 3) (Bool × (Bool × Bool)),
      Real.sqrt (5 / 8 : ℝ) ≤ Real.sqrt P'.acceptProb + Real.sqrt (1 / 64 : ℝ)) ∧
    Real.sqrt (5 / 8 : ℝ) ≤
      Real.sqrt (qipUnitaryValue (swapVerifier 3)) + Real.sqrt (1 / 64 : ℝ) ∧
    (∀ (ξh : Matrix (Bool × Bool) (Bool × Bool) ℂ) (σh : Matrix Bool Bool ℂ),
      IsDensityMatrix ξh → IsDensityMatrix σh →
      (5 / 8 : ℝ) ≤ (qip3AcceptOp (hadamardCoinVerifier 3) * ξh).trace.re →
      (3 / 4 - 1 / 2 : ℝ) ^ 2 / 64 <
        Matrix.traceNorm (partialTraceRight ξh - qip3Channel1 (hadamardCoinVerifier 3) σh)) := by
  have hH : qipUnitaryValue (hadamardCoinVerifier 3) ≤ 1 / 2 :=
    (qipUnitaryValue_hadamardCoinVerifier 3).le
  refine ⟨isHermitian_qip3AcceptOp (swapVerifier 3),
    l2_opNorm_qip3AcceptOp_le_one (swapVerifier 3),
    isHermitian_qip3InitChannelAdjoint (swapVerifier 3) Matrix.isHermitian_one,
    l2_opNorm_qip3InitChannelAdjoint_le (swapVerifier 3) 1,
    trace_qip3InitChannelAdjoint_mul (swapVerifier 3) 1 σ,
    qip3OracleGain_isHermitian_and_norm_le_one (swapVerifier 3) (5 / 8) ξ σ, rfl,
    exists_feasible_of_prover (swapVerifier 3) P,
    exists_prover_of_nearFeasible (swapVerifier 3) hξ hσ hacc htr,
    sqrt_qipUnitaryValue_ge_of_nearFeasible (swapVerifier 3) hξ hσ hacc htr,
    fun ξh σh hξh hσh hacch => not_nearFeasible_of_qipUnitaryValue_le (hadamardCoinVerifier 3)
      (by norm_num) hH hξh hσh ((by norm_num : ((3 / 4 + 1 / 2) / 2 : ℝ) = 5 / 8) ▸ hacch)⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.MatrixWeightsSDP

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.IP

open Cslib.Complexity Cslib.Quantum Finset Turing.MultiTapeTM

/-- Concrete boundary check: on the empty game `[]` and empty input `[]`, `ofAMGame` attains exact
acceptance probability `1` for an always-accepting verifier and `0` (upper-bounded for every
prover workspace) for an always-rejecting verifier. -/
example :
    ∃ (F₁ F₀ : UniformCircuitFamily),
      let hg : ComputableInPolyTime (fun _ : ℕ => ([] : GameShape)) encUnary encGameShape :=
        ComputableInPolyTime.const []
      (∃ s : (UniformInteractiveVerifier.ofAMGame _ hg F₁).Strategy 0 0,
        (UniformInteractiveVerifier.ofAMGame _ hg F₁).acceptProb [] s = 1) ∧
      (∀ (p : ℕ) (s : (UniformInteractiveVerifier.ofAMGame _ hg F₀).Strategy 0 p),
        (UniformInteractiveVerifier.ofAMGame _ hg F₀).acceptProb [] s ≤ 0) := by
  have hV₁ : ComputableInPolyTime (fun _ : List Bool × List Bool => true)
      (encProd encBits encBits) encBool := ComputableInPolyTime.const true
  have hV₀ : ComputableInPolyTime (fun _ : List Bool × List Bool => false)
      (encProd encBits encBits) encBool := ComputableInPolyTime.const false
  obtain ⟨F₁, hF₁⟩ := exists_uniformCircuitFamily hV₁
  obtain ⟨F₀, hF₀⟩ := exists_uniformCircuitFamily hV₀
  refine ⟨F₁, F₀, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := UniformInteractiveVerifier.exists_strategy_ofAMGame
      (fun _ => ([] : GameShape)) (ComputableInPolyTime.const []) F₁ []
      (payoff := fun _ => 1) fun t _ => by
        have h := hF₁ ([], t)
        simpa [encProd, encBits] using h
    rw [GameShape.evalRat_nil, Rat.cast_one] at hs
    exact ⟨s, hs⟩
  · intro p s
    have hle := UniformInteractiveVerifier.acceptProb_ofAMGame_le
      (fun _ => ([] : GameShape)) (ComputableInPolyTime.const []) F₀ []
      (payoff := fun _ => 0) (fun t _ => by
        have h := hF₀ ([], t)
        simpa [encProd, encBits] using h.le) s
    rw [GameShape.evalRat_nil, Rat.cast_zero] at hle
    exact hle

/-- Concrete `AM` vs `MA` single-bit matching games on empty input: when Arthur sends a coin first
and Merlin echoes it (`[(.verifier, 1), (.prover, 1)]`), the honest prover achieves `1`; when
Merlin commits first (`[(.prover, 1), (.verifier, 1)]`), every quantum prover with arbitrary
private workspace `p` is bounded above by `1 / 2`, while the honest prover achieves `1 / 2`. -/
example :
    ∃ F : UniformCircuitFamily,
      let hgAM : ComputableInPolyTime (fun _ : ℕ => [(.verifier, 1), (.prover, 1)])
          encUnary encGameShape := ComputableInPolyTime.const _
      let hgMA : ComputableInPolyTime (fun _ : ℕ => [(.prover, 1), (.verifier, 1)])
          encUnary encGameShape := ComputableInPolyTime.const _
      (∃ s : (UniformInteractiveVerifier.ofAMGame _ hgAM F).Strategy 0 2,
        (UniformInteractiveVerifier.ofAMGame _ hgAM F).acceptProb [] s = 1) ∧
      (∀ (p : ℕ) (s : (UniformInteractiveVerifier.ofAMGame _ hgMA F).Strategy 0 p),
        (UniformInteractiveVerifier.ofAMGame _ hgMA F).acceptProb [] s ≤ (1 : ℝ) / 2) ∧
      (∃ s : (UniformInteractiveVerifier.ofAMGame _ hgMA F).Strategy 0 2,
        (UniformInteractiveVerifier.ofAMGame _ hgMA F).acceptProb [] s = (1 : ℝ) / 2) := by
  have hV : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.getD 0 false == p.2.getD 1 false)
      (encProd encBits encBits) encBool := by polytime
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily hV
  let pay : List Bool → ℚ := fun t => if t.getD 0 false == t.getD 1 false then 1 else 0
  have hpay (t : List Bool) : F.acceptProb (delimit [] ++ t) = (pay t : ℝ) := by
    have h := hF ([], t)
    change F.acceptProb (delimit [] ++ t) = _ at h
    rw [h]
    dsimp only [pay]
    split_ifs <;> simp
  have hsum1 (f : Bool → ℚ) : (∑ r : Fin 1 → Bool, f (r 0)) = f false + f true := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) (fun r => f (r 0)) f fun _ => rfl,
      Fintype.sum_bool, add_comm]
  have hvalAM : GameShape.evalRat true [(.verifier, 1), (.prover, 1)] pay = 1 := by
    simp only [GameShape.evalRat_verifier, GameShape.evalRat_prover_true, GameShape.evalRat_nil,
      List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, Fin.isValue, pow_one]
    have hinner (r : Fin 1 → Bool) :
        (univ.sup' univ_nonempty fun y : Fin 1 → Bool => pay [r 0, y 0]) = 1 := by
      refine le_antisymm (sup'_le _ _ fun y _ => by
        dsimp only [pay]
        split_ifs <;> norm_num) ?_
      exact le_sup'_of_le _ (mem_univ r) (by simp [pay])
    simp only [hinner]
    rw [hsum1 fun _ => 1]
    norm_num
  have hvalMA : GameShape.evalRat true [(.prover, 1), (.verifier, 1)] pay = 1 / 2 := by
    simp only [GameShape.evalRat_prover_true, GameShape.evalRat_verifier, GameShape.evalRat_nil,
      List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, Fin.isValue, pow_one]
    have hinner (y : Fin 1 → Bool) : (∑ r : Fin 1 → Bool, pay [y 0, r 0]) / 2 = 1 / 2 := by
      rw [hsum1 fun b => pay [y 0, b]]
      cases y 0 <;> norm_num [pay]
    simp only [hinner, sup'_const]
  refine ⟨F, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := UniformInteractiveVerifier.exists_strategy_ofAMGame _
      (ComputableInPolyTime.const _) F [] (payoff := pay) fun t _ => hpay t
    rw [hvalAM, Rat.cast_one] at hs
    exact ⟨s, hs⟩
  · intro p s
    have hle := UniformInteractiveVerifier.acceptProb_ofAMGame_le _
      (ComputableInPolyTime.const _) F [] (payoff := pay) (fun t _ => (hpay t).le) s
    rw [hvalMA, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hle
    exact hle
  · obtain ⟨s, hs⟩ := UniformInteractiveVerifier.exists_strategy_ofAMGame _
      (ComputableInPolyTime.const _) F [] (payoff := pay) fun t _ => hpay t
    rw [hvalMA, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hs
    exact ⟨s, hs⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.IP

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.MMWUGapSolver

open Cslib Cslib.Quantum Cslib.Matrix.MMWU Cslib.ForMathlib.Matrix Matrix
open CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

private noncomputable def pertSignSeq (ρ : ℝ) (A : Matrix Bool Bool ℂ) : ℕ → Matrix Bool Bool ℂ
  | 0 => A + ρ • 1
  | j + 1 => newtonSchulzStep (pertSignSeq ρ A j) + ρ • 1

private structure PertPolyAcc where
  sum₁ : Matrix (Bool × Bool) (Bool × Bool) ℂ
  sum₂ : Matrix Bool Bool ℂ

private noncomputable def pertPolyObs (V : QIPVerifier 3 Bool Bool) (ρ : ℝ) (m' : ℕ)
    (w₁ : Matrix (Bool × Bool) (Bool × Bool) ℂ) (w₂ : Matrix Bool Bool ℂ) :
    Matrix Bool Bool ℂ :=
  let Δ := partialTraceRight (traceNormalize w₁) - qip3Channel1 V (traceNormalize w₂)
  (1 + (5 ^ m' * ρ + (5 ^ m' - 1) / 4 * ρ))⁻¹ • pertSignSeq ρ ((2 : ℝ)⁻¹ • Δ) m'

open Classical in
private noncomputable def pertPolyAcc (V : QIPVerifier 3 Bool Bool) (c s ρ : ℝ) (m' K' : ℕ) :
    ℕ → PertPolyAcc
  | 0 => ⟨0, 0⟩
  | t + 1 =>
      let prev := pertPolyAcc V c s ρ m' K' t
      let ε := (c - s) ^ 2 / 2048
      let η := qip3GapExpTol Bool Bool c s
      let w₁ := expTrunc K' (ε • prev.sum₁) + (η / 2) • 1
      let w₂ := expTrunc K' (ε • prev.sum₂) + (η / 2) • 1
      let α := (qip3AcceptOp V * traceNormalize w₁).trace.re + (c - s) ^ 2 / 512
      if α < (c + s) / 2 + (c - s) ^ 2 / 256 then ⟨prev.sum₁ + qip3AcceptOp V, prev.sum₂⟩
      else
        let Y := pertPolyObs V ρ m' w₁ w₂
        ⟨prev.sum₁ + -(Y ⊗ₖ (1 : Matrix Bool Bool ℂ)), prev.sum₂ + qip3InitChannelAdjoint V Y⟩

private noncomputable def pertPolyTrace (V : QIPVerifier 3 Bool Bool) (c s ρ : ℝ)
    (m' K' : ℕ) : QIP3ApproxTrace Bool Bool where
  weight₁ t := expTrunc K' (((c - s) ^ 2 / 2048) • (pertPolyAcc V c s ρ m' K' t).sum₁) +
    (qip3GapExpTol Bool Bool c s / 2) • 1
  weight₂ t := expTrunc K' (((c - s) ^ 2 / 2048) • (pertPolyAcc V c s ρ m' K' t).sum₂) +
    (qip3GapExpTol Bool Bool c s / 2) • 1
  signObs t := pertPolyObs V ρ m'
    (expTrunc K' (((c - s) ^ 2 / 2048) • (pertPolyAcc V c s ρ m' K' t).sum₁) +
      (qip3GapExpTol Bool Bool c s / 2) • 1)
    (expTrunc K' (((c - s) ^ 2 / 2048) • (pertPolyAcc V c s ρ m' K' t).sum₂) +
      (qip3GapExpTol Bool Bool c s / 2) • 1)
  acceptEst t := (qip3AcceptOp V * traceNormalize
    (expTrunc K' (((c - s) ^ 2 / 2048) • (pertPolyAcc V c s ρ m' K' t).sum₁) +
      (qip3GapExpTol Bool Bool c s / 2) • 1)).trace.re + (c - s) ^ 2 / 512
  traceNormEst t :=
    let w₁ := expTrunc K' (((c - s) ^ 2 / 2048) • (pertPolyAcc V c s ρ m' K' t).sum₁) +
      (qip3GapExpTol Bool Bool c s / 2) • 1
    let w₂ := expTrunc K' (((c - s) ^ 2 / 2048) • (pertPolyAcc V c s ρ m' K' t).sum₂) +
      (qip3GapExpTol Bool Bool c s / 2) • 1
    let Δ := partialTraceRight (traceNormalize w₁) - qip3Channel1 V (traceNormalize w₂)
    (pertPolyObs V ρ m' w₁ w₂ * Δ).trace.re - (c - s) ^ 2 / 512

private theorem isHermitian_pertSignSeq (ρ : ℝ) {A : Matrix Bool Bool ℂ} (hA : A.IsHermitian) :
    ∀ j : ℕ, (pertSignSeq ρ A j).IsHermitian
  | 0 => hA.add (isHermitian_one.smul (IsSelfAdjoint.all ρ))
  | j + 1 =>
      (isHermitian_newtonSchulzSign 1 (isHermitian_pertSignSeq ρ hA j)).add
        (isHermitian_one.smul (IsSelfAdjoint.all ρ))

private theorem isHermitian_expTrunc_add_smul_one {κ : Type} [Fintype κ] [DecidableEq κ]
    (K' : ℕ) (ε δ : ℝ) {S : Matrix κ κ ℂ} (hS : S.IsHermitian) :
    (expTrunc K' (ε • S) + δ • (1 : Matrix κ κ ℂ)).IsHermitian :=
  (isHermitian_expTrunc K' (hS.smul (IsSelfAdjoint.all ε))).add
    (isHermitian_one.smul (IsSelfAdjoint.all δ))

private theorem isHermitian_scaled_diff (V : QIPVerifier 3 Bool Bool)
    {w₁ : Matrix (Bool × Bool) (Bool × Bool) ℂ} {w₂ : Matrix Bool Bool ℂ}
    (h₁ : w₁.IsHermitian) (h₂ : w₂.IsHermitian) :
    ((2 : ℝ)⁻¹ • (partialTraceRight (traceNormalize w₁) -
      qip3Channel1 V (traceNormalize w₂))).IsHermitian := by
  let V₀ : Matrix (Bool × Bool) (Bool × Bool) ℂ := V.step ⟨0, by decide⟩
  have hk : (pureState (ket V.v0) ⊗ₖ traceNormalize w₂).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, (posSemidef_pureState _).isHermitian.eq,
      (isHermitian_traceNormalize h₂).eq]
  have hch : (qip3Channel1 V (traceNormalize w₂)).IsHermitian := by
    refine isHermitian_partialTraceRight ?_
    change (V₀ * (pureState (ket V.v0) ⊗ₖ traceNormalize w₂) * V₀ᴴ)ᴴ =
      V₀ * (pureState (ket V.v0) ⊗ₖ traceNormalize w₂) * V₀ᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hk.eq, Matrix.mul_assoc]
  exact ((isHermitian_partialTraceRight (isHermitian_traceNormalize h₁)).sub hch).smul
    (IsSelfAdjoint.all _)

private theorem pertPolyAcc_eq_sum (V : QIPVerifier 3 Bool Bool) (c s ρ : ℝ) (m' K' t : ℕ) :
    (pertPolyAcc V c s ρ m' K' t).sum₁ =
        ∑ u ∈ Finset.range t, (pertPolyTrace V c s ρ m' K').gain₁ V c s u ∧
      (pertPolyAcc V c s ρ m' K' t).sum₂ =
        ∑ u ∈ Finset.range t, (pertPolyTrace V c s ρ m' K').gain₂ V c s u := by
  induction t with
  | zero => simp [pertPolyAcc]
  | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
      dsimp only [pertPolyAcc, QIP3ApproxTrace.gain₁, QIP3ApproxTrace.gain₂, pertPolyTrace]
      split_ifs <;> simp

private theorem pertPolyAcc_isHermitian (V : QIPVerifier 3 Bool Bool) (c s ρ : ℝ) (m' K' t : ℕ) :
    (pertPolyAcc V c s ρ m' K' t).sum₁.IsHermitian ∧
      (pertPolyAcc V c s ρ m' K' t).sum₂.IsHermitian := by
  induction t with
  | zero => exact ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩
  | succ t ih =>
      have hw₁ := isHermitian_expTrunc_add_smul_one K' ((c - s) ^ 2 / 2048)
        (qip3GapExpTol Bool Bool c s / 2) ih.1
      have hw₂ := isHermitian_expTrunc_add_smul_one K' ((c - s) ^ 2 / 2048)
        (qip3GapExpTol Bool Bool c s / 2) ih.2
      have hY : (pertPolyObs V ρ m' _ _).IsHermitian :=
        (isHermitian_pertSignSeq ρ (isHermitian_scaled_diff V hw₁ hw₂) m').smul
          (IsSelfAdjoint.all _)
      dsimp only [pertPolyAcc]
      split_ifs
      · exact ⟨ih.1.add (isHermitian_qip3AcceptOp V), ih.2⟩
      · refine ⟨ih.1.add (IsHermitian.neg ?_), ih.2.add (isHermitian_qip3InitChannelAdjoint V hY)⟩
        rw [IsHermitian, conjTranspose_kronecker, hY.eq, conjTranspose_one]

private theorem pertPolyTrace_isValid (V : QIPVerifier 3 Bool Bool) :
    let m' := qip3GapSignIters Bool (3 / 4) (1 / 2) + 7
    let K' := expTruncOrder
      ((3 / 4 - 1 / 2) ^ 2 / 2048 * qip3GapRounds Bool Bool (3 / 4) (1 / 2))
      (qip3GapExpTol Bool Bool (3 / 4) (1 / 2) / 2)
    let ρ : ℝ := (3 / 4 - 1 / 2) ^ 2 / (4096 * 5 ^ m')
    0 < ρ ∧ (pertPolyTrace V (3 / 4) (1 / 2) ρ m' K').IsValid V (3 / 4) (1 / 2) := by
  intro m' K' ρ
  have h5m : (1 : ℝ) ≤ 5 ^ m' := one_le_pow₀ (by norm_num)
  have hρ0 : 0 < ρ := by
    dsimp only [ρ]
    positivity
  have hη0 : 0 < qip3GapExpTol Bool Bool (3 / 4) (1 / 2) := by
    dsimp only [qip3GapExpTol]
    positivity
  have hK' : expTruncOrder
      ((3 / 4 - 1 / 2) ^ 2 / 2048 * qip3GapRounds Bool Bool (3 / 4) (1 / 2))
      (qip3GapExpTol Bool Bool (3 / 4) (1 / 2) / 2) = K' := rfl
  have hwh (t : ℕ) : ((pertPolyTrace V (3 / 4) (1 / 2) ρ m' K').weight₁ t).IsHermitian ∧
      ((pertPolyTrace V (3 / 4) (1 / 2) ρ m' K').weight₂ t).IsHermitian := by
    have hacc := pertPolyAcc_isHermitian V (3 / 4) (1 / 2) ρ m' K' t
    exact ⟨isHermitian_expTrunc_add_smul_one K' _ _ hacc.1,
      isHermitian_expTrunc_add_smul_one K' _ _ hacc.2⟩
  have hnorm_smul_one {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {r : ℝ} (hr : 0 ≤ r) :
      ‖r • (1 : Matrix κ κ ℂ)‖ ≤ r := by simp [norm_smul, abs_of_nonneg hr]
  refine ⟨hρ0, qip3ApproxTrace_isValid_of_perturbed V (pertPolyTrace V (3 / 4) (1 / 2) ρ m' K')
    (by norm_num) (fun t => pertSignSeq ρ ((2 : ℝ)⁻¹ •
      (partialTraceRight (traceNormalize ((pertPolyTrace V (3 / 4) (1 / 2) ρ m' K').weight₁ t)) -
        qip3Channel1 V (traceNormalize ((pertPolyTrace V (3 / 4) (1 / 2) ρ m' K').weight₂ t)))))
    (fun t _ => (hwh t).1) (fun t _ => (hwh t).2)
    (fun t _ => by
      dsimp only
      rw [hK', mmwuLogPotential, ← (pertPolyAcc_eq_sum V (3 / 4) (1 / 2) ρ m' K' t).1]
      dsimp only [pertPolyTrace]
      rw [add_sub_cancel_left]
      exact hnorm_smul_one (half_pos hη0).le)
    (fun t _ => by
      dsimp only
      rw [hK', mmwuLogPotential, ← (pertPolyAcc_eq_sum V (3 / 4) (1 / 2) ρ m' K' t).2]
      dsimp only [pertPolyTrace]
      rw [add_sub_cancel_left]
      exact hnorm_smul_one (half_pos hη0).le)
    (fun _ _ => by simpa only [pertSignSeq, add_sub_cancel_left] using hnorm_smul_one hρ0.le)
    (fun _ _ _ _ => by simpa only [pertSignSeq, add_sub_cancel_left] using hnorm_smul_one hρ0.le)
    (fun t _ => isHermitian_pertSignSeq ρ (isHermitian_scaled_diff V (hwh t).1 (hwh t).2) m')
    (fun _ _ => rfl)
    (by
      have h5p : (0 : ℝ) < 5 ^ m' := by positivity
      have hbd : 5 ^ m' * ρ + (5 ^ m' - 1) / 4 * ρ ≤ (3 / 4 - 1 / 2) ^ 2 / 2048 := by
        have h1 : 5 ^ m' * ρ + (5 ^ m' - 1) / 4 * ρ ≤ 2 * 5 ^ m' * ρ := by nlinarith
        refine h1.trans_eq ?_
        dsimp only [ρ]
        field_simp [h5p.ne']
        ring
      exact le_min (hbd.trans (by norm_num)) hbd)
    (fun _ _ => by
      dsimp only [pertPolyTrace]
      rw [add_sub_cancel_left]
      norm_num)
    (fun _ _ => by
      dsimp only [pertPolyTrace]
      rw [sub_sub_cancel_left, abs_neg]
      norm_num)⟩

/-- Concrete 2-dimensional matrix-polynomial MMWU separation and nonzero-perturbation witness on
`swapVerifier 3` and `hadamardCoinVerifier 3` at `(c, s) = (3 / 4, 1 / 2)`, together with
parameter-bound evaluations. -/
example :
    0 < qip3GapExpTol Bool Bool (3 / 4) (1 / 2) ∧
    (∃ t < qip3GapRounds Bool Bool (3 / 4) (1 / 2),
      (qip3PolyTrace (swapVerifier 3) (3 / 4) (1 / 2)).acceptsAt (3 / 4) (1 / 2) t) ∧
    (∀ t < qip3GapRounds Bool Bool (3 / 4) (1 / 2),
      ¬ (qip3PolyTrace (hadamardCoinVerifier 3) (3 / 4) (1 / 2)).acceptsAt (3 / 4) (1 / 2) t) ∧
    (qip3GapExpOrder Bool Bool (3 / 4) (1 / 2) : ℝ) ≤
      3072 * Real.log (Fintype.card Bool * Fintype.card Bool ^ 2) / (3 / 4 - 1 / 2) ^ 2 +
        4 * Real.log (1 / (3 / 4 - 1 / 2)) + 36 ∧
    (qip3GapSignIters Bool (3 / 4) (1 / 2) : ℝ) ≤
      5 * Real.log (Fintype.card Bool + 1 : ℝ) + 18 * Real.log (1 / (3 / 4 - 1 / 2)) + 92 ∧
    (let m' := qip3GapSignIters Bool (3 / 4) (1 / 2) + 7
     let K' := expTruncOrder
       ((3 / 4 - 1 / 2) ^ 2 / 2048 * qip3GapRounds Bool Bool (3 / 4) (1 / 2))
       (qip3GapExpTol Bool Bool (3 / 4) (1 / 2) / 2)
     let ρ : ℝ := (3 / 4 - 1 / 2) ^ 2 / (4096 * 5 ^ m')
     0 < ρ ∧
     (∃ t < qip3GapRounds Bool Bool (3 / 4) (1 / 2),
       (pertPolyTrace (swapVerifier 3) (3 / 4) (1 / 2) ρ m' K').acceptsAt (3 / 4) (1 / 2) t) ∧
     (∀ t < qip3GapRounds Bool Bool (3 / 4) (1 / 2),
       ¬ (pertPolyTrace (hadamardCoinVerifier 3) (3 / 4) (1 / 2) ρ m' K').acceptsAt
         (3 / 4) (1 / 2) t)) := by
  have hS : (3 / 4 : ℝ) ≤ qipUnitaryValue (swapVerifier 3) := by
    rw [qipUnitaryValue_swapVerifier (m := 3) (by decide)]
    norm_num
  have hH : qipUnitaryValue (hadamardCoinVerifier 3) ≤ 1 / 2 :=
    (qipUnitaryValue_hadamardCoinVerifier 3).le
  obtain ⟨hρ, hvS⟩ := pertPolyTrace_isValid (swapVerifier 3)
  obtain ⟨_, hvH⟩ := pertPolyTrace_isValid (hadamardCoinVerifier 3)
  exact ⟨mul_pos (by norm_num) (Real.exp_pos _),
    (qip3PolyMMWU_separates (swapVerifier 3) (by norm_num) (by norm_num) (Or.inl hS)).mpr hS,
    qip3ApproxTrace_sound (hadamardCoinVerifier 3) (by norm_num)
      (qip3PolyTrace_isValid _ (by norm_num)) hH,
    qip3GapExpOrder_le Bool Bool (by norm_num) (by norm_num),
    qip3GapSignIters_le Bool (by norm_num) (by norm_num),
    hρ,
    (qip3ApproxTrace_separates (swapVerifier 3) (by norm_num) (by norm_num) hvS
      (Or.inl hS)).mpr hS,
    qip3ApproxTrace_sound (hadamardCoinVerifier 3) (by norm_num) hvH hH⟩

/-- Boundary counterexample witnessing why `0 ≤ s` cannot be dropped from `qip3PolyMMWU_separates`:
at `(c, s) = (0, -1000)`, the threshold `(c + s) / 2 + (c - s)² / 256` exceeds `1`, so the
always-rejecting verifier has `0 ≤ qipUnitaryValue V` yet `qip3PolyTrace` never accepts. -/
example :
    let V : QIPVerifier 3 Bool Bool := ⟨false, false, ∅, fun _ => 1⟩
    (0 : ℝ) ≤ qipUnitaryValue V ∧
      ∀ t, ¬ (qip3PolyTrace V 0 (-1000)).acceptsAt 0 (-1000) t := by
  intro V
  refine ⟨qipUnitaryValue_nonneg V, fun t hacc => ?_⟩
  have hQ : qip3AcceptOp V = 0 := by
    ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    simp [qip3AcceptOp, qip3AccProj, projSubset, V]
  have h1 := hacc.1
  simp only [qip3PolyTrace_acceptEst, hQ, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re] at h1
  norm_num at h1

end CslibFrontierTests.Computability.Complexity.Classes.QIP.MMWUGapSolver
