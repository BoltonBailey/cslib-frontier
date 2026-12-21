/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
import CslibFrontier.Computability.Circuit.Quantum.Approximation
import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.StatePacking
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Covering numbers and ancilla approximation for quantum circuits

This module connects metric covering numbers (`Cslib.Metric.coveringNumber`) and circuit hybrid
approximation (`Cslib.Quantum.Circuit.norm_matrix_sub_matrix_le_mul`) to count and cover
`m`-qubit quantum circuits, and defines ancilla-assisted state preparation and unitary synthesis
with arbitrary ancilla count `a`.

## Main definitions

* `Cslib.Quantum.Circuit.HasMaxArity`: every placed gate in a circuit has arity at most `k`.
* `Cslib.Quantum.registerEquiv`: canonical split of `n + a` qubits into `n` system qubits and
  `a` ancilla qubits.
* `Cslib.Quantum.tensorState`: tensor product `ψ ⊗ φ` in `Qubits (n + a)`.
* `Cslib.Quantum.reducedOutputState`: reduced density matrix on the `n` output qubits obtained by
  tracing out the `a` ancillas from `C |0^{n+a}⟩`.
* `Cslib.Quantum.ApproximatesState`: ancilla-assisted state preparation within trace distance `ε`.
* `Cslib.Quantum.ApproximatesUnitary`: ancilla-assisted unitary synthesis within operator norm `ε`
  modulo an arbitrary global phase and constant unit ancilla state `junk`.

## Main results

* `Cslib.Quantum.approximatesState_of_norm_tensor_le`: pure-state approximation
  `‖C |0^{n+a}⟩ - z • (ψ ⊗ junk)‖ ≤ ε` implies trace-distance approximation `ApproximatesState`.
* `Cslib.Quantum.approximatesUnitary_zero_of_norm_sub_le`: without ancillas (`a = 0`),
  operator-norm approximation modulo global phase implies `ApproximatesUnitary`.
* `Cslib.Quantum.traceDistance_reducedOutputState_le`: `reducedOutputState` is `1`-Lipschitz in
  the circuit unitary's operator norm.
* `Cslib.Quantum.approximatesUnitary_of_close_matrix` and
  `Cslib.Quantum.exists_scalar_norm_sub_le_of_approximatesUnitary`: perturbation and
  ancilla-contraction separation bounds for `ApproximatesUnitary`.
* `Cslib.Quantum.exists_circuit_net_arity_le_two`: every continuous arity-`≤ 2` (`U(4)`) circuit
  of length `≤ s` on `m` qubits lies within `η` in operator norm of a finite net of cardinality at
  most `((m + 1) ^ 2 * (1 + 4 * s / η) ^ 32) ^ s`.
* `Cslib.Quantum.exists_circuits_finset_of_finite_basis`: the set of all `m`-qubit circuits of
  length `≤ s` over a finite gate set `B` of maximum arity `k` has cardinality at most
  `(B.card * (m + 1) ^ k + 1) ^ s`.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker

section AncillaDefinitions

/-- Every placed gate in the circuit `C` acts on at most `k` qubits. -/
@[expose] def Circuit.HasMaxArity {m : ℕ} (k : ℕ) (C : Circuit m) : Prop :=
  ∀ g ∈ C, g.arity ≤ k

/-- Canonical register split `(Fin (n + a) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool)` separating
the first `n` system qubits from the last `a` ancilla qubits. -/
@[expose] def registerEquiv (n a : ℕ) :
    (Fin (n + a) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool) where
  toFun x := (fun i => x (Fin.castAdd a i), fun j => x (Fin.natAdd n j))
  invFun p := Fin.addCases p.fst p.snd
  left_inv x := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]
  right_inv p := by
    apply Prod.ext <;> funext i
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]

/-- The tensor product `ψ ⊗ φ` of an `n`-qubit state and an `a`-qubit state in `Qubits (n + a)`. -/
@[expose] noncomputable def tensorState {n a : ℕ} (ψ : Qubits n) (φ : Qubits a) :
    Qubits (n + a) :=
  WithLp.toLp 2 fun x => ψ.ofLp (registerEquiv n a x).fst * φ.ofLp (registerEquiv n a x).snd

/-- The reduced density matrix on the first `n` qubits obtained by running `C` on `|0^{n+a}⟩` and
tracing out the `a` ancilla qubits. -/
@[expose] noncomputable def reducedOutputState (n a : ℕ) (C : Circuit (n + a)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  partialTraceRight
    ((pureState (C.run (fun _ => false))).submatrix
      (registerEquiv n a).symm (registerEquiv n a).symm)

/-- Circuit `C` on `n + a` qubits prepares the `n`-qubit pure state `ψ` within trace distance `ε`
after tracing out the `a` ancilla qubits. -/
@[expose] def ApproximatesState {n a : ℕ} (C : Circuit (n + a)) (ψ : Qubits n) (ε : ℝ) : Prop :=
  traceDistance (reducedOutputState n a C) (pureState ψ) ≤ ε

/-- Circuit `C` on `n + a` qubits synthesizes the `n`-qubit unitary `U` within operator-norm error
`ε` modulo a global phase `z ∈ S¹` and a constant unit ancilla output state `junk`. -/
@[expose] def ApproximatesUnitary {n a : ℕ} (C : Circuit (n + a)) (U : Gate n) (ε : ℝ) : Prop :=
  ∃ (junk : Qubits a) (z : ℂ), ‖junk‖ = 1 ∧ ‖z‖ = 1 ∧
    ∀ ψ : Qubits n,
      ‖C.eval (tensorState ψ (ket (fun _ : Fin a => false))) -
        z • tensorState (unitaryEquiv U ψ) junk‖ ≤ ε * ‖ψ‖

end AncillaDefinitions

section AncillaProperties

private noncomputable def splitVec {n a : ℕ} (Φ : Qubits (n + a)) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin a → Bool)) :=
  WithLp.toLp 2 fun p => Φ.ofLp ((registerEquiv n a).symm p)

private theorem norm_splitVec {n a : ℕ} (Φ : Qubits (n + a)) : ‖splitVec Φ‖ = ‖Φ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (registerEquiv n a).symm _ _ fun _ => rfl

private theorem pureState_splitVec {n a : ℕ} (Φ : Qubits (n + a)) :
    pureState (splitVec Φ) =
      (pureState Φ).submatrix (registerEquiv n a).symm (registerEquiv n a).symm := by
  ext p q
  simp only [pureState_apply, splitVec, Matrix.submatrix_apply]

private theorem pureState_splitVec_tensorState {n a : ℕ} (ψ : Qubits n) (φ : Qubits a) :
    pureState (splitVec (tensorState ψ φ)) = pureState ψ ⊗ₖ pureState φ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [pureState_apply, splitVec, tensorState, Equiv.apply_symm_apply, kroneckerMap_apply,
    star_mul']
  ring

private theorem norm_tensorState {n a : ℕ} (ψ : Qubits n) (φ : Qubits a) :
    ‖tensorState ψ φ‖ = ‖ψ‖ * ‖φ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 <| by
    rw [← norm_splitVec, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [splitVec, tensorState, Equiv.apply_symm_apply, norm_mul, mul_pow]

/-- Pure-state preparation `‖C |0^{n+a}⟩ - z • (ψ ⊗ junk)‖ ≤ ε` with arbitrary unit ancilla state
`junk` and global phase `z ∈ S¹` implies `ApproximatesState C ψ ε`. -/
theorem approximatesState_of_norm_tensor_le {n a : ℕ} {C : Circuit (n + a)} {ψ : Qubits n}
    {junk : Qubits a} {z : ℂ} {ε : ℝ} (hψ : ‖ψ‖ = 1) (hjunk : ‖junk‖ = 1) (hz : ‖z‖ = 1)
    (h : ‖C.run (fun _ => false) - z • tensorState ψ junk‖ ≤ ε) :
    ApproximatesState C ψ ε := by
  unfold ApproximatesState reducedOutputState
  rw [← pureState_splitVec, show pureState ψ =
    partialTraceRight (pureState (splitVec (tensorState ψ junk))) by
    rw [pureState_splitVec_tensorState, partialTraceRight_kronecker,
      (isDensityMatrix_pureState hjunk).trace_eq_one, one_smul]]
  refine (traceDistance_partialTraceRight_le _ _).trans <|
    (traceDistance_pureState_le_norm_sub_smul (by rw [norm_splitVec, Circuit.norm_run])
      (by rw [norm_splitVec, norm_tensorState, hψ, hjunk, mul_one]) hz).trans ?_
  rwa [show splitVec (C.run (fun _ => false)) - z • splitVec (tensorState ψ junk) =
    splitVec (C.run (fun _ => false) - z • tensorState ψ junk) from PiLp.ext fun _ => rfl,
    norm_splitVec]

/-- The reduced output state of a circuit on `n + a` qubits is `1`-Lipschitz in the circuit
unitary's operator norm. -/
theorem traceDistance_reducedOutputState_le (n a : ℕ) (C D : Circuit (n + a)) :
    traceDistance (reducedOutputState n a C) (reducedOutputState n a D) ≤
      ‖(C.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) - D.matrix‖ := by
  simp only [reducedOutputState, ← pureState_splitVec]
  refine (traceDistance_partialTraceRight_le _ _).trans <|
    (traceDistance_pureState_le_norm_sub_smul (by rw [norm_splitVec, Circuit.norm_run])
      (by rw [norm_splitVec, Circuit.norm_run]) norm_one).trans ?_
  rw [one_smul, show splitVec (C.run (fun _ => false)) - splitVec (D.run (fun _ => false)) =
    splitVec (C.run (fun _ => false) - D.run (fun _ => false)) from PiLp.ext fun _ => rfl,
    norm_splitVec]
  simpa only [Circuit.run, norm_ket, mul_one] using
    Circuit.norm_eval_sub_eval_le C D (ket (fun _ => false))

/-- Without ancillas (`a = 0`), operator-norm closeness modulo a global phase implies
`ApproximatesUnitary`. -/
theorem approximatesUnitary_zero_of_norm_sub_le {n : ℕ} {C : Circuit (n + 0)} {U : Gate n}
    {z : ℂ} {ε : ℝ} (hz : ‖z‖ = 1)
    (h : ‖(C.matrix : Matrix (Fin (n + 0) → Bool) (Fin (n + 0) → Bool) ℂ) -
        z • (U : Matrix _ _ ℂ)‖ ≤ ε) :
    ApproximatesUnitary (a := 0) C U ε := by
  refine ⟨ket (fun _ : Fin 0 => false), z, norm_ket _, hz, fun ψ => ?_⟩
  have htensor (φ : Qubits n) : tensorState φ (ket (fun _ : Fin 0 => false)) = φ := by
    ext x
    simp only [tensorState, ket_apply, Subsingleton.elim (registerEquiv n 0 x).snd (fun _ => false),
      ↓reduceIte, mul_one]
    rfl
  rw [htensor ψ, htensor (unitaryEquiv U ψ), show C.eval ψ - z • unitaryEquiv U ψ =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((C.matrix : Matrix (Fin (n + 0) → Bool) (Fin (n + 0) → Bool) ℂ) - z • (U : Matrix _ _ ℂ))
        ψ from PiLp.ext fun x => by
      change (C.eval ψ).ofLp x - z * (unitaryEquiv U ψ).ofLp x =
        (((C.matrix : Matrix _ _ ℂ) - z • (U : Matrix _ _ ℂ)) *ᵥ ψ.ofLp) x
      simp only [Circuit.eval, unitaryEquiv_apply, sub_mulVec, smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]]
  exact (ContinuousLinearMap.le_opNorm _ ψ).trans (mul_le_mul_of_nonneg_right h (norm_nonneg ψ))

/-- Replacing a circuit by an `η`-close circuit increases its unitary approximation error by at
most `η`. -/
theorem approximatesUnitary_of_close_matrix {n a : ℕ} {C D : Circuit (n + a)} {U : Gate n}
    {ε η : ℝ} (hC : ApproximatesUnitary C U ε)
    (hCD : ‖(C.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) - D.matrix‖ ≤ η) :
    ApproximatesUnitary D U (ε + η) := by
  obtain ⟨junk, z, hjunk, hz, happrox⟩ := hC
  refine ⟨junk, z, hjunk, hz, fun ψ => ?_⟩
  set Φ := tensorState ψ (ket (fun _ : Fin a => false))
  have h1 := (Circuit.norm_eval_sub_eval_le C D Φ).trans
    (mul_le_mul_of_nonneg_right hCD (norm_nonneg Φ))
  rw [norm_sub_rev, norm_tensorState, norm_ket, mul_one] at h1
  linarith [norm_sub_le_norm_sub_add_norm_sub (D.eval Φ) (C.eval Φ)
    (z • tensorState (unitaryEquiv U ψ) junk), happrox ψ]

/-- Contracting the ancilla register against `⟨junk|` is a linear contraction
`Qubits (n + a) → Qubits n`. -/
private noncomputable def contractAncilla {n a : ℕ} (junk : Qubits a) (Φ : Qubits (n + a)) :
    Qubits n :=
  WithLp.toLp 2 fun x =>
    ∑ y : Fin a → Bool, star (junk.ofLp y) * Φ.ofLp ((registerEquiv n a).symm (x, y))

private theorem norm_contractAncilla_le {n a : ℕ} {junk : Qubits a} (hjunk : ‖junk‖ = 1)
    (Φ : Qubits (n + a)) : ‖contractAncilla junk Φ‖ ≤ ‖Φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← norm_splitVec Φ, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  have hcs := (norm_sum_le Finset.univ fun y =>
      star (junk.ofLp y) * Φ.ofLp ((registerEquiv n a).symm (x, y))).trans <| by
    simp only [norm_mul, norm_star]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  rw [show ∑ y : Fin a → Bool, ‖junk.ofLp y‖ ^ 2 = 1 by
    rw [← EuclideanSpace.norm_sq_eq, hjunk, one_pow], Real.sqrt_one, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem contractAncilla_tensorState {n a : ℕ} (junk φ : Qubits a) (ψ : Qubits n) :
    contractAncilla junk (tensorState ψ φ) = inner ℂ junk φ • ψ := by
  ext x
  simp only [contractAncilla, tensorState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Equiv.apply_symm_apply, PiLp.inner_apply, RCLike.inner_apply', Complex.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem contractAncilla_sub_smul {n a : ℕ} (junk : Qubits a) (z₁ z₂ : ℂ)
    (Φ₁ Φ₂ : Qubits (n + a)) :
    contractAncilla junk (z₁ • Φ₁ - z₂ • Φ₂) =
      z₁ • contractAncilla junk Φ₁ - z₂ • contractAncilla junk Φ₂ := by
  ext x
  simp only [contractAncilla, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- If a single circuit `D` simultaneously approximates two `n`-qubit unitaries `U` and `V` (with
possibly different junk states and global phases) to errors `δ₁` and `δ₂`, then `U` and `V` are
within `δ₁ + δ₂` in operator norm up to a complex scalar `w : ℂ`. -/
theorem exists_scalar_norm_sub_le_of_approximatesUnitary {n a : ℕ} {D : Circuit (n + a)}
    {U V : Gate n} {δ₁ δ₂ : ℝ} (hU : ApproximatesUnitary D U δ₁)
    (hV : ApproximatesUnitary D V δ₂) :
    ∃ w : ℂ, ‖(U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
      w • (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ ≤ δ₁ + δ₂ := by
  obtain ⟨junkU, zU, hjU, hzU, happroxU⟩ := hU
  obtain ⟨junkV, zV, hjV, hzV, happroxV⟩ := hV
  let w : ℂ := zU⁻¹ * zV * inner ℂ junkU junkV
  refine ⟨w, ContinuousLinearMap.opNorm_le_bound (toEuclideanCLM (𝕜 := ℂ) (U.val - w • V.val))
    (add_nonneg ((norm_nonneg _).trans (by simpa [norm_ket] using happroxU (ket (fun _ => false))))
      ((norm_nonneg _).trans (by simpa [norm_ket] using happroxV (ket (fun _ => false)))))
    fun ψ => ?_⟩
  have hdiff : ‖zU • tensorState (unitaryEquiv U ψ) junkU -
      zV • tensorState (unitaryEquiv V ψ) junkV‖ ≤ (δ₁ + δ₂) * ‖ψ‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (zU • tensorState (unitaryEquiv U ψ) junkU)
      (D.eval (tensorState ψ (ket (fun _ : Fin a => false))))
      (zV • tensorState (unitaryEquiv V ψ) junkV)
    rw [norm_sub_rev _ (D.eval _)] at htri
    linarith [happroxU ψ, happroxV ψ]
  have hcontract := (norm_contractAncilla_le hjU _).trans hdiff
  rw [contractAncilla_sub_smul, contractAncilla_tensorState, contractAncilla_tensorState,
    inner_self_eq_norm_sq_to_K, hjU, RCLike.ofReal_one, one_pow, one_smul] at hcontract
  rw [show Matrix.toEuclideanCLM (𝕜 := ℂ) (U.val - w • V.val) ψ =
      zU⁻¹ • (zU • unitaryEquiv U ψ - zV • (inner ℂ junkU junkV • unitaryEquiv V ψ)) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (hzU ▸ one_ne_zero)), one_smul,
        smul_smul, smul_smul]
      ext x
      change ((U.val - w • V.val) *ᵥ ψ.ofLp) x =
        (unitaryEquiv U ψ).ofLp x - w * (unitaryEquiv V ψ).ofLp x
      simp only [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        unitaryEquiv_apply],
    norm_smul, norm_inv, hzU, inv_one, one_mul]
  exact hcontract

end AncillaProperties

section CircuitNetConstruction

private theorem exists_gate_internal_net (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset (Gate k),
      (T.card : ℝ) ≤ (1 + 4 / δ) ^ (2 * 4 ^ k) ∧
      ∀ U : Gate k, ∃ V ∈ T,
        ‖(U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) - V‖ ≤ δ := by
  classical
  let S : Set (Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := {M | M ∈ unitaryGroup (Fin k → Bool) ℂ}
  let B₁ : Set (Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := Metric.closedBall 0 1
  have hSsub : S ⊆ B₁ := fun M hM => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanCLM (𝕜 := ℂ) M) zero_le_one
      fun v => ((unitaryEquiv ⟨M, hM⟩).norm_map v).le.trans_eq (one_mul _).symm
  have hle : Cslib.Metric.internalCoveringNumber S δ ≤
      Cslib.Metric.internalCoveringNumber B₁ (δ / 2) :=
    (Cslib.Metric.internalCoveringNumber_le_coveringNumber_half S hδ.le).trans
      ((Cslib.Metric.coveringNumber_mono hSsub (δ / 2)).trans
        (Cslib.Metric.coveringNumber_le_internalCoveringNumber B₁ (δ / 2)))
  have hlt_ball : Cslib.Metric.internalCoveringNumber B₁ (δ / 2) < ⊤ :=
    (Cslib.Metric.internalCoveringNumber_le_packingNumber B₁ (half_pos hδ).le).trans_lt
      (Cslib.Metric.packingNumber_closedBall_lt_top 0 zero_le_one (half_pos hδ))
  obtain ⟨Tmat, hTcard, hTS, hTcov⟩ :=
    Cslib.Metric.exists_internalCover_of_lt_top (hle.trans_lt hlt_ball)
  have hvol := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le
    (0 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) zero_le_one (half_pos hδ)
  rw [show Module.finrank ℝ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 2 * 4 ^ k by
        simp only [Module.finrank_matrix, Complex.finrank_real_complex, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
        ring,
      show 1 + 2 * 1 / (δ / 2) = 1 + 4 / δ by ring] at hvol
  refine ⟨Tmat.attach.image fun M => ⟨M.val, hTS M.val M.property⟩,
    (Nat.cast_le.2 ((Finset.card_image_le.trans_eq Finset.card_attach).trans ?_)).trans hvol,
    fun U => ?_⟩
  · rw [← ENat.toNat_natCast Tmat.card, hTcard]
    exact ENat.toNat_le_toNat hle hlt_ball.ne
  · obtain ⟨M, hM, hdist⟩ := hTcov U.val U.property
    exact ⟨⟨M, hTS M hM⟩, Finset.mem_image.2 ⟨⟨M, hM⟩, Finset.mem_attach _ _, rfl⟩,
      by simpa only [dist_eq_norm] using hdist⟩

private theorem exists_placedGate_net_arity_le_two (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Finset (PlacedGate m),
      (G.card : ℝ) ≤ ((m + 1 : ℝ) ^ 2) * (1 + 4 / δ) ^ 32 ∧
      ∀ g : PlacedGate m, g.arity ≤ 2 →
        ∃ g' ∈ G,
          ‖(g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) - g'.matrix‖ ≤ δ := by
  classical
  have (k : ℕ) : Fintype (Fin k ↪ Fin m) := Fintype.ofFinite _
  choose T hTcard hTcov using fun k : Fin 3 => exists_gate_internal_net k.val hδ
  let mkPlaced (k : Fin 3) : Finset (PlacedGate m) :=
    (T k ×ˢ (Finset.univ : Finset (Fin k.val ↪ Fin m))).image fun p => ⟨k.val, p.1, p.2⟩
  refine ⟨Finset.univ.biUnion mkPlaced, ?_, fun ⟨arity, gate, wires⟩ hg => ?_⟩
  · have hmk (k : Fin 3) : ((mkPlaced k).card : ℝ) ≤ (m : ℝ) ^ k.val * (1 + 4 / δ) ^ 32 := by
      have hcard : (mkPlaced k).card ≤ (T k).card * m ^ k.val :=
        Finset.card_image_le.trans <| (Finset.card_product _ _).trans_le <| Nat.mul_le_mul_left _ <|
          (Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective).trans_eq (by simp)
      refine (Nat.cast_le.2 hcard).trans ?_
      rw [Nat.cast_mul, Nat.cast_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left ((hTcard k).trans
        (pow_le_pow_right₀ (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδ])
          (by fin_cases k <;> decide))) (by positivity)
    refine ((Nat.cast_le.2 Finset.card_biUnion_le).trans_eq (Nat.cast_sum ..)).trans <|
      (Finset.sum_le_sum fun k _ => hmk k).trans ?_
    rw [← Finset.sum_mul, Fin.sum_univ_three]
    gcongr
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · obtain ⟨V, hV, hdist⟩ := hTcov ⟨arity, Nat.lt_succ_of_le hg⟩ gate
    exact ⟨⟨arity, V, wires⟩, Finset.mem_biUnion.2 ⟨⟨arity, Nat.lt_succ_of_le hg⟩,
      Finset.mem_univ _, Finset.mem_image.2 ⟨(V, wires),
        Finset.mem_product.2 ⟨hV, Finset.mem_univ _⟩, rfl⟩⟩,
      le_trans (by simpa only [PlacedGate.matrix, one_smul] using
        norm_place_sub_smul_le wires gate V 1) hdist⟩

/-- A `0`-qubit identity gate on `m` qubits, used to pad shorter circuits to exact length `s`
without changing their unitary matrix. -/
private noncomputable def idPlacedGate (m : ℕ) : PlacedGate m :=
  ⟨0, 1, ⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩

private theorem exists_pad_circuit {m s : ℕ} (C : Circuit m) (hlen : C.length ≤ s)
    (harity : C.HasMaxArity 2) :
    ∃ C' : Circuit m, C'.length = s ∧ C'.HasMaxArity 2 ∧ C'.matrix = C.matrix := by
  refine ⟨C ++ List.replicate (s - C.length) (idPlacedGate m), by simp [hlen],
    fun g hg => (List.mem_append.1 hg).elim (harity g)
      fun hgR => by simp [List.eq_of_mem_replicate hgR, idPlacedGate], ?_⟩
  rw [Circuit.matrix_append]
  suffices ∀ k, Circuit.matrix (List.replicate k (idPlacedGate m)) = 1 by rw [this, one_mul]
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, Circuit.matrix_cons, ih, PlacedGate.matrix,
      idPlacedGate, map_one, mul_one]

/-- **Continuous arity-`≤ 2` (`U(4)`) circuit `η`-net upper bound**: for all `m s : ℕ` and
`η > 0`, there is a finite set `Net : Finset (Circuit m)` of cardinality at most
`((m + 1) ^ 2 * (1 + 4 * s / η) ^ 32) ^ s` covering every arity-`≤ 2` circuit of length `≤ s`
within operator norm `η`. -/
theorem exists_circuit_net_arity_le_two (m s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ Net : Finset (Circuit m),
      (Net.card : ℝ) ≤ (((m + 1 : ℝ) ^ 2) * (1 + 4 * (s : ℝ) / η) ^ 32) ^ s ∧
      ∀ C : Circuit m, C.length ≤ s → C.HasMaxArity 2 →
        ∃ D ∈ Net,
          ‖(C.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) - D.matrix‖ ≤ η := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨{[]}, by simp, fun C hlen _ =>
      ⟨[], Finset.mem_singleton_self _, by
        simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen), hη.le]⟩⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  obtain ⟨G, hGcard, hGcov⟩ := exists_placedGate_net_arity_le_two m (div_pos hη hs_pos)
  refine ⟨(Fintype.piFinset fun _ : Fin s => G).image List.ofFn, ?_, fun C hlen harity => ?_⟩
  · refine (Nat.cast_le.2 (Finset.card_image_le.trans_eq
      (show (Fintype.piFinset fun _ : Fin s => G).card = G.card ^ s by
        simp [Fintype.card_piFinset]))).trans ?_
    rw [Nat.cast_pow, show 4 * (s : ℝ) / η = 4 / (η / (s : ℝ)) by field_simp]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hGcard s
  · obtain ⟨C', hC'len, hC'arity, hC'mat⟩ := exists_pad_circuit C hlen harity
    choose f hfG hfdist using fun i : Fin s =>
      hGcov (C'[i.val]'(by omega)) (hC'arity _ (List.getElem_mem _))
    refine ⟨List.ofFn f, Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 hfG, rfl⟩, ?_⟩
    have hbound := Circuit.norm_matrix_sub_matrix_le_mul (C := C') (D := List.ofFn f) (ε := η / s)
      (by
        rw [show C' = (List.finRange s).map fun i => C'[i.val]'(by omega) from
            List.ext_getElem (by simp [hC'len]) fun _ _ _ => by simp,
          List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
          List.forall₂_same]
        exact fun i _ => hfdist i)
    rwa [hC'mat, hC'len, mul_div_cancel₀ _ hs_pos.ne'] at hbound

end CircuitNetConstruction

section FiniteBasisCounting

/-- **Finite gate-set circuit counting upper bound**: for any finite gate set `B` whose gates all
have arity at most `k_max`, all `m`-qubit circuits of length at most `s` over `B` lie in a finite
set of cardinality at most `(B.card * (m + 1) ^ k_max + 1) ^ s`. -/
theorem exists_circuits_finset_of_finite_basis (m s k_max : ℕ)
    (B : Finset (Σ k, Gate k)) (hB : ∀ bg ∈ B, bg.fst ≤ k_max) :
    ∃ Net : Finset (Circuit m),
      Net.card ≤ (B.card * (m + 1) ^ k_max + 1) ^ s ∧
      ∀ C : Circuit m, C.length ≤ s → C.IsOver (B : Set (Σ k, Gate k)) → C ∈ Net := by
  classical
  have (k : ℕ) : Fintype (Fin k ↪ Fin m) := Fintype.ofFinite _
  let G : Finset (PlacedGate m) :=
    B.biUnion fun bg => (Finset.univ : Finset (Fin bg.fst ↪ Fin m)).image (⟨bg.fst, bg.snd, ·⟩)
  have hGcard : G.card ≤ B.card * (m + 1) ^ k_max :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum (g := fun _ => (m + 1) ^ k_max) fun bg hbg =>
      (Finset.card_image_le.trans_eq Finset.card_univ).trans <|
        (Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective).trans <| by
          simpa using (Nat.pow_le_pow_left (Nat.le_succ m) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos m) (hB bg hbg))).trans_eq (by simp)
  refine ⟨(Finset.range (s + 1)).biUnion fun k =>
      (Fintype.piFinset fun _ : Fin k => G).image List.ofFn,
    Finset.card_biUnion_le.trans <|
      ((Finset.sum_le_sum fun k _ => Finset.card_image_le.trans_eq
        (by simp [Fintype.card_piFinset])).trans
        (Cslib.sum_range_pow_le_add_one_pow G.card s)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right hGcard 1) s), fun C hlen hover => ?_⟩
  refine Finset.mem_biUnion.2 ⟨C.length, Finset.mem_range.2 (Nat.lt_succ_of_le hlen),
    Finset.mem_image.2 ⟨fun i : Fin C.length => C[i.val], Fintype.mem_piFinset.2 fun i => ?_,
      List.ofFn_getElem⟩⟩
  exact Finset.mem_biUnion.2 ⟨⟨C[i.val].arity, C[i.val].gate⟩,
    Finset.mem_coe.1 (hover _ (List.getElem_mem _)),
    Finset.mem_image.2 ⟨C[i.val].wires, Finset.mem_univ _, rfl⟩⟩

end FiniteBasisCounting

end Cslib.Quantum
