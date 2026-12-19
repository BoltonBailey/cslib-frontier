/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.OracleTask
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.Purification
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiling Classical-Oracle Verifiers and Repeated Sampling (Section 6.1)

This module compiles any well-formed unitary-oracle quantum verifier running against the planted
classical oracle `languageUnitaryOracle (plantSU A₀ n S U)` into an alternating `(S, U)`
phase-oracle algorithm, and proves the single-round hybrid sampling lower bound (Lemma 6.1 /
`lem:repeated-sampler`) of [Bostanci, Haferkamp, Nirkhe, and
Zhandry][BostanciHaferkampNirkheZhandry2026], Section 6.

## Main results

* `Cslib.Complexity.ClassicalOracleQMA.compileCircuit_queries_eq` and
  `Cslib.Complexity.ClassicalOracleQMA.acceptProb_plantSU_eq_norm_sq_runSU`: exact compilation of
  any `UniformUnitaryOracleVerifierFamily` against `languageUnitaryOracle (plantSU A₀ n S U)` into
  an alternating `(T, T)`-query `(S, U)` phase-oracle execution with
  `T = codes.countP UnitaryOracleGateCode.isQuery`.
* `Cslib.Complexity.ClassicalOracleQMA.repeated_sampler_lower_bound`: single-round hybrid sampling
  bound `1 / (36 * T ^ 2) ≤ (1 / T) * ∑ j, ‖Γ_{S \ Δ} ψ_j‖ ^ 2`
  ([BostanciHaferkampNirkheZhandry2026], Lemma 6.1).

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Section 6
-/

public section

namespace Cslib.Complexity.ClassicalOracleQMA

open Finset Matrix Cslib.BitString Cslib.Quantum Cslib.Quantum.CompressedOracle
  Cslib.Quantum.CompressedOracle.SecondQuantization
open scoped BigOperators Kronecker ComplexOrder InnerProductSpace

/-! ### Permutation unitaries, register lifting, and single-qubit Hadamard conjugation -/

section LiftAndPerm

/-- Lifted Hilbert-space basis `(queryFlag, queryArg, circuitRegister)` for compiling a
classical-oracle circuit on `m` qubits into `n`-bit `(S, U)` phase queries. -/
abbrev SUState (n m : ℕ) := (Bool × BitString n) × (Fin m → Bool)

private theorem permMatrix_conj_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (hinv : σ.symm = σ) (d : α → ℂ) :
    σ.permMatrix ℂ * diagonal d * σ.permMatrix ℂ = diagonal (d ∘ σ) := by
  have hsq (a : α) : σ (σ a) = a := by
    have : σ (σ.symm a) = a := σ.apply_symm_apply a
    rwa [hinv] at this
  ext y x
  simp only [Matrix.mul_apply, diagonal_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (σ y)]
  · rw [Finset.sum_eq_single (σ y)]
    · by_cases h : y = x
      · subst h; simp [hsq y]
      · have hne : σ (σ y) ≠ x := by rwa [hsq y]
        simp [h, hne]
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

/-- Lift an operator on `Fin m → Bool` to `SUState n m` acting as the identity on the auxiliary
`(Bool × BitString n)` query register. -/
private def liftOp (n : ℕ) {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix (SUState n m) (SUState n m) ℂ :=
  (1 : Matrix (Bool × BitString n) (Bool × BitString n) ℂ) ⊗ₖ M

private theorem liftOp_one (n m : ℕ) :
    liftOp n (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = 1 := by
  ext ⟨q₁, z₁⟩ ⟨q₂, z₂⟩
  by_cases h1 : q₁ = q₂ <;> by_cases h2 : z₁ = z₂ <;>
    simp [liftOp, kroneckerMap_apply, Matrix.one_apply, h1, h2]

private theorem liftOp_mul (n : ℕ) {m : ℕ}
    (A B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    liftOp n A * liftOp n B = liftOp n (A * B) := by
  simp only [liftOp, ← mul_kronecker_mul, Matrix.one_mul]

private theorem liftOp_conjTranspose (n : ℕ) {m : ℕ}
    (M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (liftOp n M)ᴴ = liftOp n Mᴴ := by
  simp only [liftOp, conjTranspose_kronecker, conjTranspose_one]

private theorem liftOp_mem_unitaryGroup (n : ℕ) {m : ℕ}
    {U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin m → Bool) ℂ) :
    liftOp n U ∈ unitaryGroup (SUState n m) ℂ := by
  rw [mem_unitaryGroup_iff] at hU ⊢
  simp only [star_eq_conjTranspose, liftOp_conjTranspose, liftOp_mul]
  rw [show U * Uᴴ = 1 from hU, liftOp_one]

/-- Lift a unitary on `m` qubits to `unitaryGroup (SUState n m) ℂ`. -/
private noncomputable def liftUnitary (n : ℕ) {m : ℕ} (U : unitaryGroup (Fin m → Bool) ℂ) :
    unitaryGroup (SUState n m) ℂ :=
  ⟨liftOp n U.val, liftOp_mem_unitaryGroup n U.property⟩

/-- Embed an `m`-qubit state `ψ` into `EuclideanSpace ℂ (SUState n m)` with auxiliary register
initialized to `(false, 0)`. -/
@[expose] noncomputable def liftVec (n : ℕ) {m : ℕ} (ψ : Qubits m) :
    EuclideanSpace ℂ (SUState n m) :=
  WithLp.toLp 2 fun ⟨q, z⟩ => if q = (false, (0 : BitString n)) then ψ.ofLp z else 0

/-- Embedding a statevector via `liftVec` preserves Euclidean norm. -/
theorem norm_liftVec (n : ℕ) {m : ℕ} (ψ : Qubits m) : ‖liftVec n ψ‖ = ‖ψ‖ := by
  have hsq : ‖liftVec n ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (false, (0 : BitString n))]
    · simp [liftVec]
    · intro q _ hq
      exact Finset.sum_eq_zero fun z _ => by simp [liftVec, hq]
    · simp
  nlinarith [norm_nonneg (liftVec n ψ), norm_nonneg ψ]

private theorem liftOp_toEuclideanLin_liftVec (n : ℕ) {m : ℕ}
    (M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (ψ : Qubits m) :
    (liftOp n M).toEuclideanLin (liftVec n ψ) = liftVec n (M.toEuclideanLin ψ) := by
  ext ⟨q, z⟩
  simp only [Matrix.toLpLin_apply, liftOp, liftVec, mulVec, dotProduct, kroneckerMap_apply,
    Matrix.one_apply, WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
  · simp only [↓reduceIte, one_mul]
    by_cases hq : q = (false, (0 : BitString n)) <;> simp [hq]
  · intro q' _ hq'
    exact Finset.sum_eq_zero fun z' _ => by simp [Ne.symm hq']
  · simp

private theorem classicalPhaseOracle_toEuclideanLin_liftVec {n m : ℕ}
    (F : BitString n → Bool) (ψ : Qubits m) :
    (classicalPhaseOracle F).toEuclideanLin (liftVec n ψ) = liftVec n ψ := by
  ext ⟨q, z⟩
  simp only [Matrix.toLpLin_apply, classicalPhaseOracle, mulVec_diagonal, liftVec,
    WithLp.ofLp_toLp]
  by_cases hq : q = (false, (0 : BitString n))
  · subst hq; simp
  · simp [hq]

/-- Lifted accepting projector on `SUState n m` measuring qubit `0` of the circuit register. -/
def liftAccProj (n m : ℕ) : Matrix (SUState n m) (SUState n m) ℂ :=
  liftOp n (diagonal fun z => if z ∈ accepting m then (1 : ℂ) else 0)

private theorem norm_sq_liftAccProj_eq_measureProb (n m : ℕ)
    (v : EuclideanSpace ℂ (SUState n m)) :
    ‖(liftAccProj n m).toEuclideanLin v‖ ^ 2 = measureProb v (univ ×ˢ accepting m) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb]
  have hmul (x : SUState n m) :
      ((liftAccProj n m).toEuclideanLin v).ofLp x =
        if x.2 ∈ accepting m then v.ofLp x else 0 := by
    rcases x with ⟨q, z⟩
    simp only [liftAccProj, liftOp, Matrix.toLpLin_apply, mulVec, dotProduct, kroneckerMap_apply,
      Matrix.one_apply, diagonal_apply, WithLp.ofLp_toLp]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single z]
      · by_cases hz : z ∈ accepting m <;> simp [hz]
      · intro z' _ hz'; simp [Ne.symm hz']
      · simp
    · intro q' _ hq'
      exact Finset.sum_eq_zero fun z' _ => by simp [Ne.symm hq']
    · simp
  simp_rw [hmul]
  rw [← Finset.sum_subset (Finset.subset_univ (univ ×ˢ accepting m))]
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp [(Finset.mem_product.mp hx).2]
  · intro x _ hx
    have hnot : x.2 ∉ accepting m := fun hm => hx (Finset.mem_product.mpr ⟨mem_univ _, hm⟩)
    simp [hnot]

private theorem norm_sq_liftAccProj_liftVec (n : ℕ) {m : ℕ} (ψ : Qubits m) :
    ‖(liftAccProj n m).toEuclideanLin (liftVec n ψ)‖ ^ 2 = measureProb ψ (accepting m) := by
  rw [liftAccProj, liftOp_toEuclideanLin_liftVec, norm_liftVec, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.toLpLin_apply, mulVec_diagonal, measureProb]
  rw [← Finset.sum_subset (Finset.subset_univ (accepting m))]
  · refine Finset.sum_congr rfl fun z hz => by simp [hz]
  · intro z _ hz; simp [hz]

/-- Single-qubit Hadamard gate placed on wire `resp` of an `m`-qubit register. -/
private noncomputable def wireHadamard {m : ℕ} (resp : Fin m) :
    unitaryGroup (Fin m → Bool) ℂ :=
  PlacedGate.matrix ⟨1, Gate.hadamard, ⟨fun _ => resp, fun _ _ _ => Subsingleton.elim _ _⟩⟩

private theorem wireHadamard_apply {m : ℕ} (resp : Fin m) (a b : Fin m → Bool) :
    (wireHadamard resp : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) a b =
      if ∀ j, j ≠ resp → a j = b j then
        (if a resp && b resp then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
      else 0 := by
  rw [wireHadamard, PlacedGate.matrix_apply, Gate.hadamard_apply]
  refine if_congr ⟨fun h j hj => h j (fun ⟨_, hi⟩ => hj hi.symm),
    fun h j hj => h j (fun hEq => hj ⟨0, hEq.symm⟩)⟩ rfl rfl

private theorem wireHadamard_mul_self {m : ℕ} (resp : Fin m) :
    (wireHadamard resp : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
      (wireHadamard resp : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = 1 := by
  have h : wireHadamard resp * wireHadamard resp = 1 := by
    unfold wireHadamard PlacedGate.matrix
    rw [← map_mul, Gate.hadamard_mul_self, map_one]
  exact congrArg Subtype.val h

/-- Controlled-XOR permutation flipping wire `resp` by `f z`, when `f` is independent of
`z resp`. -/
private def xorWirePerm {m : ℕ} (resp : Fin m) (f : (Fin m → Bool) → Bool)
    (hf : ∀ z b, f (Function.update z resp b) = f z) : Equiv.Perm (Fin m → Bool) :=
  let step : (Fin m → Bool) → (Fin m → Bool) :=
    fun z => Function.update z resp (z resp ^^ f z)
  have hinv : Function.Involutive step := fun z => by
    funext j
    by_cases hj : j = resp
    · subst hj
      simp only [step, Function.update_self, hf]
      cases z j <;> cases f z <;> rfl
    · simp [step, Function.update_of_ne hj]
  ⟨step, step, hinv, hinv⟩

/-- Conjugating a controlled-XOR permutation on wire `resp` by `wireHadamard resp` produces the
corresponding diagonal phase matrix `(-1)^{z resp ∧ f z}`. -/
private theorem wireHadamard_conj_xorPerm {m : ℕ} (resp : Fin m) (f : (Fin m → Bool) → Bool)
    (hf : ∀ z b, f (Function.update z resp b) = f z) :
    (wireHadamard resp : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
      (xorWirePerm resp f hf).permMatrix ℂ *
      (wireHadamard resp : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
      diagonal fun z => if z resp && f z then (-1 : ℂ) else 1 := by
  let σ := xorWirePerm resp f hf
  let D : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
    diagonal fun z => if z resp && f z then (-1 : ℂ) else 1
  have hcomm : (wireHadamard resp : Matrix _ _ ℂ) * σ.permMatrix ℂ =
      D * (wireHadamard resp : Matrix _ _ ℂ) := by
    ext y x
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    rw [Finset.sum_eq_single (σ x)]
    · have hσx : σ (σ x) = x := σ.apply_symm_apply x
      rw [ite_eq_left hσx, mul_one, wireHadamard_apply, wireHadamard_apply]
      have hoff_iff : (∀ j, j ≠ resp → y j = σ x j) ↔ (∀ j, j ≠ resp → y j = x j) :=
        forall₂_congr fun j hj => by simp [σ, xorWirePerm, Function.update_of_ne hj]
      by_cases hoff : ∀ j, j ≠ resp → y j = x j
      · have hy_upd : y = Function.update x resp (y resp) := funext fun j => by
          by_cases hj : j = resp
          · subst hj; simp
          · simp [Function.update_of_ne hj, hoff j hj]
        have hfy : f y = f x := by rw [hy_upd, hf]
        rw [ite_eq_left (hoff_iff.mpr hoff), ite_eq_left hoff, hfy]
        simp only [σ, xorWirePerm, Equiv.coe_fn_mk, Function.update_self]
        cases y resp <;> cases x resp <;> cases f x <;> simp
      · rw [ite_eq_right (hoff_iff.not.mpr hoff), ite_eq_right hoff, mul_zero]
    · intro w _ hw
      have hne : σ w ≠ x := fun h => hw (by rw [← h]; exact (σ.apply_symm_apply w).symm)
      rw [ite_eq_right hne, mul_zero]
    · simp
  rw [hcomm, Matrix.mul_assoc, wireHadamard_mul_self, Matrix.mul_one]

end LiftAndPerm

/-! ### Compiling `UnitaryOracleCircuit` against `plantSU A₀ n S U` into `(S, U)` phase queries -/

section CircuitCompilation

/-- Optional control-qubit predicate of a `UnitaryOracleQueryCode`. -/
private def queryCtrlOk {m : ℕ} (q : UnitaryOracleQueryCode) (z : Fin m → Bool) : Bool :=
  match q.ctrl with
  | none => true
  | some c => readBit z c

private theorem queryCtrlOk_update_of_mem_wires {m : ℕ} (q : UnitaryOracleQueryCode)
    (hq : q.WellFormed m) (i : Fin q.wires.length) (z : Fin m → Bool) (b : Bool) :
    queryCtrlOk q (Function.update z (q.targetEmb hq i) b) = queryCtrlOk q z := by
  unfold queryCtrlOk
  cases hc : q.ctrl with
  | none => rfl
  | some c =>
    have hne : c ≠ (q.targetEmb hq i).val := fun hEq => (hq.2.2 c hc).2 (by
      rw [hEq]
      simp [UnitaryOracleQueryCode.targetEmb, wiresToEmb_apply_val])
    simp only [readBit_update, hne, ↓reduceIte]

private theorem queryGate_matrix_lt_two {m : ℕ} (A : Set (List Bool))
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) (hlt : q.wires.length < 2) :
    ((q.toPlacedGate (languageUnitaryOracle A) hq).matrix :
      Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = 1 := by
  rcases q with ⟨inv, ctrl, wires⟩
  have hcore : (bif inv then (languageUnitaryOracle A wires.length)⁻¹
      else languageUnitaryOracle A wires.length) = 1 := by
    rw [languageUnitaryOracle_inv, Bool.cond_self, languageUnitaryOracle_apply]
    match hlen : wires.length, hlt with
    | 0, _ => exact Gate.ofPerm_one 0
    | 1, _ => exact Gate.ofPerm_one 1
  ext y x
  rw [← PlacedGate.eval_ket_apply]
  unfold UnitaryOracleQueryCode.toPlacedGate
  dsimp only
  rw [hcore]
  cases ctrl with
  | none =>
    simp only [PlacedGate.eval, PlacedGate.matrix, map_one, unitaryEquiv_one,
      ket_apply, Matrix.one_apply]
  | some c =>
    have hdisj : ∀ i : Fin wires.length,
        (UnitaryOracleQueryCode.mk inv (some c) wires).targetEmb hq i ≠
          ⟨c, (hq.2.2 c rfl).1⟩ := fun i hi => (hq.2.2 c rfl).2 (by
      have := congrArg Fin.val hi
      simp only [UnitaryOracleQueryCode.targetEmb, wiresToEmb_apply_val] at this
      rw [← this]; exact List.getElem_mem i.isLt)
    have h0 : (UnitaryOracleQueryCode.mk inv (some c) wires).controlledEmb hq rfl 0 =
        ⟨c, (hq.2.2 c rfl).1⟩ := Fin.ext rfl
    have hsucc : ∀ i : Fin wires.length,
        (UnitaryOracleQueryCode.mk inv (some c) wires).controlledEmb hq rfl i.succ =
          (UnitaryOracleQueryCode.mk inv (some c) wires).targetEmb hq i := fun _ => Fin.ext rfl
    have h1 : (1 : Gate wires.length) = Gate.ofPerm (Equiv.refl _) := (Gate.ofPerm_one _).symm
    simp only [PlacedGate.eval, PlacedGate.matrix, h1]
    rw [eval_place_controlled_ofPerm_apply _ ⟨c, (hq.2.2 c rfl).1⟩ hdisj _ h0 hsucc]
    simp only [Equiv.refl_symm, Equiv.refl_apply,
      show (y ∘ ⇑((UnitaryOracleQueryCode.mk inv (some c) wires).targetEmb hq),
        (splitEquiv ((UnitaryOracleQueryCode.mk inv (some c) wires).targetEmb hq) y).2) =
        splitEquiv ((UnitaryOracleQueryCode.mk inv (some c) wires).targetEmb hq) y from rfl,
      Equiv.symm_apply_apply, ite_self, ket_apply, Matrix.one_apply]

/-- Controlled-XOR oracle bit `queryCtrlOk q z ∧ languageOracleBit A (Fin.init (z ∘ emb))` is
independent of the response wire `emb (Fin.last (a + 1))`. -/
private theorem queryOracleBit_indep_resp {m a : ℕ} (A : Set (List Bool))
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) (hlen : q.wires.length = a + 2)
    (z : Fin m → Bool) (b : Bool) :
    let emb : Fin (a + 2) ↪ Fin m :=
      (Fin.castOrderIso hlen).symm.toEquiv.toEmbedding.trans (q.targetEmb hq)
    let resp : Fin m := emb (Fin.last (a + 1))
    (queryCtrlOk q (Function.update z resp b) &&
      languageOracleBit A (Fin.init (Function.update z resp b ∘ emb))) =
      (queryCtrlOk q z && languageOracleBit A (Fin.init (z ∘ emb))) := by
  intro emb resp
  have hinit : Fin.init (Function.update z resp b ∘ emb) = Fin.init (z ∘ emb) := by
    funext i
    simp only [Fin.init, Function.comp_apply]
    exact Function.update_of_ne (emb.injective.ne (Fin.castSucc_ne_last i)) _ _
  have hctrl : queryCtrlOk q (Function.update z resp b) = queryCtrlOk q z :=
    queryCtrlOk_update_of_mem_wires q hq ((Fin.castOrderIso hlen).symm (Fin.last (a + 1))) z b
  rw [hinit, hctrl]

/-- Exact permutation-matrix form of a well-formed query gate of arity `a + 2` against
`languageUnitaryOracle A`. -/
private theorem queryGate_matrix_ge_two {m a : ℕ} (A : Set (List Bool))
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) (hlen : q.wires.length = a + 2) :
    let emb : Fin (a + 2) ↪ Fin m :=
      (Fin.castOrderIso hlen).symm.toEquiv.toEmbedding.trans (q.targetEmb hq)
    let resp : Fin m := emb (Fin.last (a + 1))
    let f : (Fin m → Bool) → Bool :=
      fun z => queryCtrlOk q z && languageOracleBit A (Fin.init (z ∘ emb))
    ((q.toPlacedGate (languageUnitaryOracle A) hq).matrix :
      Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
      (xorWirePerm resp f (queryOracleBit_indep_resp A q hq hlen)).permMatrix ℂ := by
  intro emb resp f
  rcases q with ⟨inv, ctrl, wires⟩
  let q : UnitaryOracleQueryCode := ⟨inv, ctrl, wires⟩
  let σ := xorWirePerm resp f (queryOracleBit_indep_resp A q hq hlen)
  have hcore : (bif inv then (languageUnitaryOracle A wires.length)⁻¹
      else languageUnitaryOracle A wires.length) =
      Gate.ofPerm (languageUnitaryPerm A wires.length) := by
    rw [languageUnitaryOracle_inv, Bool.cond_self, languageUnitaryOracle_apply]
  have hperm_act (z : Fin m → Bool) :
      (splitEquiv (q.targetEmb hq)).symm
        (languageUnitaryPerm A wires.length (z ∘ q.targetEmb hq),
          (splitEquiv (q.targetEmb hq) z).2) =
        Function.update z resp (z resp ^^ languageOracleBit A (Fin.init (z ∘ emb))) := by
    have hgen : ∀ (k : ℕ) (hk : k = a + 2) (e : Fin k ↪ Fin m),
        let e' : Fin (a + 2) ↪ Fin m := (Fin.castOrderIso hk).symm.toEquiv.toEmbedding.trans e
        (splitEquiv e).symm (languageUnitaryPerm A k (z ∘ e), (splitEquiv e z).2) =
          Function.update z (e' (Fin.last (a + 1)))
            (z (e' (Fin.last (a + 1))) ^^ languageOracleBit A (Fin.init (z ∘ e'))) := by
      rintro _ rfl e
      have he' : ((Fin.castOrderIso rfl).symm.toEquiv.toEmbedding.trans e) = e := by
        ext i; rfl
      rw [he']
      have hp : languageUnitaryPerm A (a + 2) (z ∘ e) =
          Function.update (z ∘ e) (Fin.last (a + 1))
            (z (e (Fin.last (a + 1))) ^^ languageOracleBit A (Fin.init (z ∘ e))) := rfl
      rw [hp, splitEquiv_symm_update]
    exact hgen wires.length hlen (q.targetEmb hq)
  ext y x
  rw [← PlacedGate.eval_ket_apply]
  unfold UnitaryOracleQueryCode.toPlacedGate
  dsimp only
  rw [hcore]
  cases ctrl with
  | none =>
    simp only [PlacedGate.eval_ofPerm_ket, hperm_act, ket_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    have hiff : y = σ x ↔ σ y = x := by
      have hsymm : σ.symm = σ := rfl
      simpa [hsymm] using Equiv.eq_symm_apply σ (x := x) (y := y)
    refine if_congr ?_ rfl rfl
    simpa [σ, xorWirePerm, f, queryCtrlOk] using hiff
  | some c =>
    have hdisj : ∀ i : Fin wires.length, q.targetEmb hq i ≠ ⟨c, (hq.2.2 c rfl).1⟩ := fun i hi =>
      (hq.2.2 c rfl).2 (by
        have := congrArg Fin.val hi
        simp only [UnitaryOracleQueryCode.targetEmb, wiresToEmb_apply_val] at this
        rw [← this]; exact List.getElem_mem i.isLt)
    have h0 : q.controlledEmb hq rfl 0 = ⟨c, (hq.2.2 c rfl).1⟩ := Fin.ext rfl
    have hsucc : ∀ i : Fin wires.length, q.controlledEmb hq rfl i.succ = q.targetEmb hq i :=
      fun _ => Fin.ext rfl
    simp only [PlacedGate.eval, PlacedGate.matrix]
    rw [eval_place_controlled_ofPerm_apply (q.targetEmb hq) ⟨c, (hq.2.2 c rfl).1⟩ hdisj
      (q.controlledEmb hq rfl) h0 hsucc]
    have hinv_perm : (languageUnitaryPerm A wires.length).symm =
        languageUnitaryPerm A wires.length := by
      cases hqlen : wires.length with
      | zero => rfl
      | succ k => cases k with | zero => rfl | succ a' => rfl
    rw [hinv_perm, hperm_act]
    have hσ_y : (if y ⟨c, (hq.2.2 c rfl).1⟩ = false then (ket x).ofLp y
        else (ket x).ofLp (Function.update y resp
          (y resp ^^ languageOracleBit A (Fin.init (y ∘ emb))))) = (ket x).ofLp (σ y) := by
      have hyc : y ⟨c, (hq.2.2 c rfl).1⟩ = readBit y c := (readBit_of_lt y (hq.2.2 c rfl).1).symm
      by_cases hcy : y ⟨c, (hq.2.2 c rfl).1⟩ = false
      · rw [ite_eq_left hcy]
        have hf_eq : f y = false := by simp [f, queryCtrlOk, ← hyc, hcy]
        simp [σ, xorWirePerm, hf_eq]
      · have hcyT : y ⟨c, (hq.2.2 c rfl).1⟩ = true := Bool.eq_true_of_not_eq_false hcy
        rw [ite_eq_right hcy]
        have hf_eq : f y = languageOracleBit A (Fin.init (y ∘ emb)) := by
          simp [f, queryCtrlOk, ← hyc, hcyT]
        simp [σ, xorWirePerm, hf_eq]
    rw [hσ_y, ket_apply]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    rfl

/-- Indicator of whether a decoded query word is a length-`(n + 1)` `S`-query `false :: x`. -/
private def queryTagS (n : ℕ) (w : Option (List Bool)) : Bool :=
  match w with
  | some (false :: t) => decide (t.length = n)
  | _ => false

/-- Extracted `n`-bit string `x` from a decoded `S`-query `false :: x` (or `0` otherwise). -/
private def queryArgS (n : ℕ) (w : Option (List Bool)) : BitString n :=
  match w with
  | some (false :: t) =>
    if h : t.length = n then fun i => t[i.val]'(by omega) else 0
  | _ => 0

/-- Indicator of whether a decoded query word is a length-`(n + 1)` `U`-query `true :: y`. -/
private def queryTagU (n : ℕ) (w : Option (List Bool)) : Bool :=
  match w with
  | some (true :: t) => decide (t.length = n)
  | _ => false

/-- Extracted `n`-bit string `y` from a decoded `U`-query `true :: y` (or `0` otherwise). -/
private def queryArgU (n : ℕ) (w : Option (List Bool)) : BitString n :=
  match w with
  | some (true :: t) =>
    if h : t.length = n then fun i => t[i.val]'(by omega) else 0
  | _ => 0

open Classical in
/-- Answer bit for decoded words of length `≠ n + 1` (depends only on `A₀`). -/
private noncomputable def queryOtherBit (A₀ : Set (List Bool)) (n : ℕ)
    (w : Option (List Bool)) : Bool :=
  match w with
  | some u => if u.length = n + 1 then false else decide (u ∈ A₀)
  | none => false

private theorem phase_plantSU_factor (A₀ : Set (List Bool)) (n : ℕ)
    (S U : BitString n → Bool) (ctrl : Bool) {a : ℕ} (q : Fin a → Bool) :
    let w := decodeQueryWord (List.ofFn q)
    (if ctrl && languageOracleBit (plantSU A₀ n S U) q then (-1 : ℂ) else 1) =
      (if ctrl && queryOtherBit A₀ n w then (-1 : ℂ) else 1) *
      (if ctrl && queryTagS n w && S (queryArgS n w) then (-1 : ℂ) else 1) *
      (if ctrl && queryTagU n w && U (queryArgU n w) then (-1 : ℂ) else 1) := by
  intro w
  classical
  cases hw : w with
  | none =>
    have hbit : languageOracleBit (plantSU A₀ n S U) q = false := by
      unfold languageOracleBit; rw [show decodeQueryWord (List.ofFn q) = none from hw]; rfl
    simp [hbit, queryOtherBit, queryTagS, queryTagU]
  | some u =>
    have hbit : languageOracleBit (plantSU A₀ n S U) q = decide (u ∈ plantSU A₀ n S U) := by
      unfold languageOracleBit; rw [show decodeQueryWord (List.ofFn q) = some u from hw]; rfl
    rw [hbit]
    cases u with
    | nil =>
      have hlen : ([] : List Bool).length ≠ n + 1 := by simp
      simp [queryOtherBit, queryTagS, queryTagU, mem_plantSU_of_length_ne hlen]
    | cons b t =>
      by_cases ht : t.length = n
      · have hlen : (b :: t).length = n + 1 := by simp [ht]
        have ht_eq : t = List.ofFn (fun i : Fin n => t[i.val]'(by omega)) :=
          List.ext_getElem (by simp [ht]) fun i h1 h2 => by simp
        cases b
        · have hmem : false :: t ∈ plantSU A₀ n S U ↔
              S (fun i => t[i.val]'(by omega)) = true := by
            conv_lhs => rw [ht_eq]
            exact false_cons_ofFn_mem_plantSU _
          simp only [queryOtherBit, hlen, ↓reduceIte, Bool.and_false, Bool.false_eq_true, one_mul,
            queryTagS, ht, decide_true, queryArgS, ↓reduceDIte, queryTagU]
          cases ctrl <;> simp [hmem]
        · have hmem : true :: t ∈ plantSU A₀ n S U ↔
              U (fun i => t[i.val]'(by omega)) = true := by
            conv_lhs => rw [ht_eq]
            exact true_cons_ofFn_mem_plantSU _
          simp only [queryOtherBit, hlen, ↓reduceIte, Bool.and_false, Bool.false_eq_true, one_mul,
            queryTagS, queryTagU, ht, decide_true, queryArgU, ↓reduceDIte]
          cases ctrl <;> simp [hmem]
      · have hlen : (b :: t).length ≠ n + 1 := by simp [ht]
        cases b <;>
          simp [queryOtherBit, queryTagS, queryTagU, ht, mem_plantSU_of_length_ne hlen]

/-- Pure basis-permutation involution on `SUState n m` XORing `(flag z, arg z)` into the auxiliary
`(Bool × BitString n)` query register. -/
private def encodeQueryPerm {n m : ℕ} (flag : (Fin m → Bool) → Bool)
    (arg : (Fin m → Bool) → BitString n) : Equiv.Perm (SUState n m) :=
  let step : SUState n m → SUState n m :=
    fun ⟨⟨b, x⟩, z⟩ => ((b ^^ flag z, x + if flag z then arg z else 0), z)
  have hinv : Function.Involutive step := fun ⟨⟨b, x⟩, z⟩ => by
    simp only [step, Prod.mk.injEq, and_true]
    refine ⟨by cases b <;> cases flag z <;> rfl, ?_⟩
    funext i
    simp only [Pi.add_apply]
    cases x i <;> cases (if flag z then arg z else 0) i <;> rfl
  ⟨step, step, hinv, hinv⟩

private theorem encodeQueryPerm_symm {n m : ℕ} (flag : (Fin m → Bool) → Bool)
    (arg : (Fin m → Bool) → BitString n) :
    (encodeQueryPerm flag arg).symm = encodeQueryPerm flag arg :=
  rfl

private theorem encodeQueryPerm_conj_phase_liftVec {n m : ℕ}
    (flag : (Fin m → Bool) → Bool) (arg : (Fin m → Bool) → BitString n)
    (F : BitString n → Bool) (ψ : Qubits m) :
    ((encodeQueryPerm flag arg).permMatrix ℂ * classicalPhaseOracle F *
      (encodeQueryPerm flag arg).permMatrix ℂ).toEuclideanLin (liftVec n ψ) =
      liftVec n ((diagonal fun z =>
        if flag z && F (arg z) then (-1 : ℂ) else 1).toEuclideanLin ψ) := by
  unfold classicalPhaseOracle
  rw [permMatrix_conj_diagonal (encodeQueryPerm_symm flag arg)]
  ext ⟨q, z⟩
  simp only [Matrix.toLpLin_apply, mulVec_diagonal, Function.comp_apply, liftVec,
    WithLp.ofLp_toLp]
  by_cases hq : q = (false, (0 : BitString n))
  · subst hq
    simp only [↓reduceIte, encodeQueryPerm, Equiv.coe_fn_mk, Bool.false_xor, zero_add]
    cases hf : flag z <;> simp
  · simp [hq]

/-- Compiled alternating `(S, U)` phase-oracle circuit on `SUState n m`. -/
structure CompiledSU (n m : ℕ) where
  /-- Number of `(S, U)` query rounds (`T`). -/
  queries : ℕ
  /-- Unitary applied immediately before the `j`-th `S`-query. -/
  preS : Fin queries → unitaryGroup (SUState n m) ℂ
  /-- Unitary applied between the `j`-th `S`-query and the `j`-th `U`-query. -/
  mid : Fin queries → unitaryGroup (SUState n m) ℂ
  /-- Final unitary applied after the last `U`-query. -/
  finalStep : unitaryGroup (SUState n m) ℂ

/-- Execute the first `t` alternating `(S, U)` query rounds (without `finalStep`). -/
@[expose] noncomputable def runSUBody {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W] :
    (T : ℕ) →
    (Fin T → unitaryGroup ((Bool × BitString n) × W) ℂ) →
    (Fin T → unitaryGroup ((Bool × BitString n) × W) ℂ) →
    (BitString n → Bool) → (BitString n → Bool) →
    EuclideanSpace ℂ ((Bool × BitString n) × W) → EuclideanSpace ℂ ((Bool × BitString n) × W)
  | 0, _, _, _, _, ψ => ψ
  | t + 1, preS, mid, S, U, ψ =>
    (classicalPhaseOracle U * (mid (Fin.last t)).val *
      classicalPhaseOracle S * (preS (Fin.last t)).val).toEuclideanLin
      (runSUBody t (fun i => preS i.castSucc) (fun i => mid i.castSucc) S U ψ)

/-- Full execution of a compiled `(S, U)` phase-oracle circuit. -/
noncomputable def runSU {n m : ℕ} (C : CompiledSU n m)
    (S U : BitString n → Bool) (ψ : EuclideanSpace ℂ (SUState n m)) :
    EuclideanSpace ℂ (SUState n m) :=
  C.finalStep.val.toEuclideanLin (runSUBody C.queries C.preS C.mid S U ψ)

/-- Compiled triple of unitaries `(preS, mid, postU)` reproducing one query gate as
`postU * O_U * mid * O_S * preS` on lifted states. -/
private structure QueryTriple (n m : ℕ) where
  preS : unitaryGroup (SUState n m) ℂ
  mid : unitaryGroup (SUState n m) ℂ
  postU : unitaryGroup (SUState n m) ℂ

/-- Compile one well-formed query gate `q` into a `QueryTriple`. -/
private noncomputable def compileQueryTriple (A₀ : Set (List Bool)) (n m : ℕ)
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) : QueryTriple n m :=
  if hlt : q.wires.length < 2 then
    ⟨1, 1, 1⟩
  else
    let a := q.wires.length - 2
    let hlen : q.wires.length = a + 2 := by omega
    let emb : Fin (a + 2) ↪ Fin m :=
      (Fin.castOrderIso hlen).symm.toEquiv.toEmbedding.trans (q.targetEmb hq)
    let resp : Fin m := emb (Fin.last (a + 1))
    let wOf : (Fin m → Bool) → Option (List Bool) :=
      fun z => decodeQueryWord (List.ofFn (Fin.init (z ∘ emb)))
    let flagS : (Fin m → Bool) → Bool := fun z => z resp && queryCtrlOk q z && queryTagS n (wOf z)
    let argS : (Fin m → Bool) → BitString n := fun z => queryArgS n (wOf z)
    let flagU : (Fin m → Bool) → Bool := fun z => z resp && queryCtrlOk q z && queryTagU n (wOf z)
    let argU : (Fin m → Bool) → BitString n := fun z => queryArgU n (wOf z)
    let dOther : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
      diagonal fun z =>
        if z resp && queryCtrlOk q z && queryOtherBit A₀ n (wOf z) then (-1 : ℂ) else 1
    have hdOther : dOther ∈ unitaryGroup (Fin m → Bool) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
      have hconj : dOtherᴴ = dOther := by
        ext y x; simp only [conjTranspose_apply, dOther, diagonal_apply]
        by_cases h : y = x
        · subst h; split_ifs <;> simp
        · simp [h, Ne.symm h]
      have hsq : dOther * dOther = 1 := by
        ext y x; simp only [dOther, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
        by_cases h : y = x
        · subst h; split_ifs <;> simp
        · simp [h]
      rw [hconj, hsq]
    have hpermU (σ : Equiv.Perm (SUState n m)) :
        σ.permMatrix ℂ ∈ unitaryGroup (SUState n m) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
        ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    let H := liftUnitary n (wireHadamard resp)
    let D := liftUnitary n ⟨dOther, hdOther⟩
    let CS : unitaryGroup (SUState n m) ℂ :=
      ⟨(encodeQueryPerm flagS argS).permMatrix ℂ, hpermU _⟩
    let CU : unitaryGroup (SUState n m) ℂ :=
      ⟨(encodeQueryPerm flagU argU).permMatrix ℂ, hpermU _⟩
    ⟨CS * H, CU * CS, H * D * CU⟩

/-- Specification of `compileQueryTriple`: the compiled triple reproduces `q` against
`languageUnitaryOracle (plantSU A₀ n S U)` on lifted states. -/
private theorem compileQueryTriple_spec (A₀ : Set (List Bool)) (n m : ℕ)
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) (S U : BitString n → Bool) (ψ : Qubits m) :
    let t := compileQueryTriple A₀ n m q hq
    (t.postU.val * classicalPhaseOracle U * t.mid.val * classicalPhaseOracle S *
        t.preS.val).toEuclideanLin (liftVec n ψ) =
      liftVec n ((q.toPlacedGate (languageUnitaryOracle (plantSU A₀ n S U)) hq).eval ψ) := by
  intro t
  by_cases hlt : q.wires.length < 2
  · have ht_eq : t = ⟨1, 1, 1⟩ := by simp [t, compileQueryTriple, hlt]
    have hmat := queryGate_matrix_lt_two (plantSU A₀ n S U) q hq hlt
    have hev : (q.toPlacedGate (languageUnitaryOracle (plantSU A₀ n S U)) hq).eval ψ = ψ := by
      ext z; simp [PlacedGate.eval, unitaryEquiv_apply, hmat]
    rw [hev, ht_eq]
    simp only [Submonoid.coe_one, Matrix.one_mul, Matrix.mul_one, toEuclideanLin_mul_apply,
      classicalPhaseOracle_toEuclideanLin_liftVec]
  · let a := q.wires.length - 2
    have hlen : q.wires.length = a + 2 := by omega
    let emb : Fin (a + 2) ↪ Fin m :=
      (Fin.castOrderIso hlen).symm.toEquiv.toEmbedding.trans (q.targetEmb hq)
    let resp : Fin m := emb (Fin.last (a + 1))
    let wOf : (Fin m → Bool) → Option (List Bool) :=
      fun z => decodeQueryWord (List.ofFn (Fin.init (z ∘ emb)))
    let flagS : (Fin m → Bool) → Bool := fun z => z resp && queryCtrlOk q z && queryTagS n (wOf z)
    let argS : (Fin m → Bool) → BitString n := fun z => queryArgS n (wOf z)
    let flagU : (Fin m → Bool) → Bool := fun z => z resp && queryCtrlOk q z && queryTagU n (wOf z)
    let argU : (Fin m → Bool) → BitString n := fun z => queryArgU n (wOf z)
    let dOther : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
      diagonal fun z =>
        if z resp && queryCtrlOk q z && queryOtherBit A₀ n (wOf z) then (-1 : ℂ) else 1
    let dS : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
      diagonal fun z => if flagS z && S (argS z) then (-1 : ℂ) else 1
    let dU : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
      diagonal fun z => if flagU z && U (argU z) then (-1 : ℂ) else 1
    have hfac :
        (wireHadamard resp : Matrix _ _ ℂ) * (dOther * dU * dS) *
          (wireHadamard resp : Matrix _ _ ℂ) =
        ((q.toPlacedGate (languageUnitaryOracle (plantSU A₀ n S U)) hq).matrix : Matrix _ _ ℂ) := by
      have hgm := queryGate_matrix_ge_two (plantSU A₀ n S U) q hq hlen
      have hconj := wireHadamard_conj_xorPerm resp
        (fun z => queryCtrlOk q z && languageOracleBit (plantSU A₀ n S U) (Fin.init (z ∘ emb)))
        (queryOracleBit_indep_resp (plantSU A₀ n S U) q hq hlen)
      have hdiag : dOther * dU * dS =
          diagonal fun z =>
            if z resp && (queryCtrlOk q z &&
              languageOracleBit (plantSU A₀ n S U) (Fin.init (z ∘ emb))) then (-1 : ℂ) else 1 := by
        ext y x
        simp only [dOther, dU, dS, diagonal_mul_diagonal, diagonal_apply]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte, flagS, flagU, argS, argU, wOf]
          have hpf := phase_plantSU_factor A₀ n S U (y resp && queryCtrlOk q y) (Fin.init (y ∘ emb))
          simp only [Bool.and_assoc] at hpf ⊢
          rw [hpf]; ring
        · simp [hyx]
      rw [hdiag, ← hconj, ← hgm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, wireHadamard_mul_self,
        Matrix.one_mul, Matrix.mul_assoc, wireHadamard_mul_self, Matrix.mul_one]
    have hstep :
        (t.postU.val * classicalPhaseOracle U * t.mid.val * classicalPhaseOracle S *
            t.preS.val).toEuclideanLin (liftVec n ψ) =
          liftVec n (((wireHadamard resp : Matrix _ _ ℂ) *
            (dOther * dU * dS) * (wireHadamard resp : Matrix _ _ ℂ)).toEuclideanLin ψ) := by
      simp only [t, compileQueryTriple, hlt, ↓reduceDIte, Submonoid.coe_mul, liftUnitary]
      have hreassoc :
          (liftOp n (wireHadamard resp).val * liftOp n dOther *
              (encodeQueryPerm flagU argU).permMatrix ℂ) *
            classicalPhaseOracle U *
            ((encodeQueryPerm flagU argU).permMatrix ℂ *
              (encodeQueryPerm flagS argS).permMatrix ℂ) *
            classicalPhaseOracle S *
            ((encodeQueryPerm flagS argS).permMatrix ℂ * liftOp n (wireHadamard resp).val) =
          liftOp n (wireHadamard resp).val * liftOp n dOther *
            ((encodeQueryPerm flagU argU).permMatrix ℂ * classicalPhaseOracle U *
              (encodeQueryPerm flagU argU).permMatrix ℂ) *
            ((encodeQueryPerm flagS argS).permMatrix ℂ * classicalPhaseOracle S *
              (encodeQueryPerm flagS argS).permMatrix ℂ) *
            liftOp n (wireHadamard resp).val := by simp only [Matrix.mul_assoc]
      rw [hreassoc, toEuclideanLin_mul_apply, liftOp_toEuclideanLin_liftVec,
        toEuclideanLin_mul_apply, encodeQueryPerm_conj_phase_liftVec,
        toEuclideanLin_mul_apply, encodeQueryPerm_conj_phase_liftVec,
        toEuclideanLin_mul_apply, liftOp_toEuclideanLin_liftVec, liftOp_toEuclideanLin_liftVec]
      simp only [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
      rfl
    rw [hstep, hfac]; rfl

/-- Append one instruction `g` to an accumulated `CompiledSU`. -/
private noncomputable def compileCircuitStep (A₀ : Set (List Bool)) (n m : ℕ)
    (acc : CompiledSU n m) (g : UnitaryOracleGateCode) : CompiledSU n m :=
  match g with
  | .gate c =>
    match c.toPlacedGate? m with
    | none => acc
    | some pg => { acc with finalStep := liftUnitary n pg.matrix * acc.finalStep }
  | .query q =>
    if hq : q.WellFormed m then
      let tr := compileQueryTriple A₀ n m q hq
      { queries := acc.queries + 1
        preS := Fin.snoc acc.preS (tr.preS * acc.finalStep)
        mid := Fin.snoc acc.mid tr.mid
        finalStep := tr.postU }
    else acc

/-- Compile an entire `UnitaryOracleCircuit` against `plantSU A₀ n S U` into an alternating
`(S, U)` phase-oracle circuit. -/
noncomputable def compileCircuit (A₀ : Set (List Bool)) (n m : ℕ)
    (codes : UnitaryOracleCircuit) : CompiledSU n m :=
  codes.foldl (compileCircuitStep A₀ n m)
    { queries := 0, preS := Fin.elim0, mid := Fin.elim0, finalStep := 1 }

private theorem compileCircuit_foldl_queries (A₀ : Set (List Bool)) (n m : ℕ)
    (codes : UnitaryOracleCircuit) (acc : CompiledSU n m)
    (hwf : ∀ g ∈ codes, g.WellFormed m) :
    (codes.foldl (compileCircuitStep A₀ n m) acc).queries =
      acc.queries + codes.countP UnitaryOracleGateCode.isQuery := by
  induction codes generalizing acc with
  | nil => simp
  | cons g gs ih =>
    have hg := hwf g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed m := fun g' h => hwf g' (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons, ih _ hgs, List.countP_cons]
    cases g with
    | gate c =>
      simp only [compileCircuitStep, UnitaryOracleGateCode.isQuery, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
      cases c.toPlacedGate? m <;> rfl
    | query q =>
      have hq : q.WellFormed m := hg
      simp only [compileCircuitStep, hq, ↓reduceDIte, UnitaryOracleGateCode.isQuery, ↓reduceIte]
      omega

/-- The compiled query count equals the number of query instructions in a well-formed circuit. -/
theorem compileCircuit_queries_eq (A₀ : Set (List Bool)) (n m : ℕ)
    (codes : UnitaryOracleCircuit) (hwf : ∀ g ∈ codes, g.WellFormed m) :
    (compileCircuit A₀ n m codes).queries = codes.countP UnitaryOracleGateCode.isQuery := by
  simpa [compileCircuit] using
    compileCircuit_foldl_queries A₀ n m codes
      { queries := 0, preS := Fin.elim0, mid := Fin.elim0, finalStep := 1 } hwf

private theorem runSU_compileCircuit_foldl (A₀ : Set (List Bool)) (n m : ℕ)
    (S U : BitString n → Bool) (codes : UnitaryOracleCircuit) (acc : CompiledSU n m)
    (hwf : ∀ g ∈ codes, g.WellFormed m) (ψ : Qubits m) :
    ∀ φ : Qubits m, runSU acc S U (liftVec n ψ) = liftVec n φ →
      runSU (codes.foldl (compileCircuitStep A₀ n m) acc) S U (liftVec n ψ) =
        liftVec n ((UnitaryOracleCircuit.toCircuit m (languageUnitaryOracle (plantSU A₀ n S U))
          codes).eval φ) := by
  induction codes generalizing acc with
  | nil =>
    intro φ hφ
    simpa [UnitaryOracleCircuit.toCircuit] using hφ
  | cons g gs ih =>
    intro φ hφ
    have hg := hwf g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed m := fun g' h => hwf g' (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons]
    cases g with
    | gate c =>
      simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
        UnitaryOracleGateCode.toPlacedGate?, compileCircuitStep]
      cases hpg : c.toPlacedGate? m with
      | none => exact ih acc hgs φ hφ
      | some pg =>
        simp only [Circuit.eval_cons]
        have hstep : runSU { acc with finalStep := liftUnitary n pg.matrix * acc.finalStep }
            S U (liftVec n ψ) = liftVec n (pg.eval φ) := by
          unfold runSU
          dsimp only
          rw [Submonoid.coe_mul, toEuclideanLin_mul_apply]
          change (liftOp n pg.matrix.val).toEuclideanLin (runSU acc S U (liftVec n ψ)) = _
          rw [hφ, liftOp_toEuclideanLin_liftVec]
          rfl
        exact ih _ hgs (pg.eval φ) hstep
    | query q =>
      have hq : q.WellFormed m := hg
      simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
        UnitaryOracleGateCode.toPlacedGate?, hq, ↓reduceDIte, Circuit.eval_cons,
        compileCircuitStep]
      let tr := compileQueryTriple A₀ n m q hq
      have hstep : runSU
          { queries := acc.queries + 1
            preS := Fin.snoc acc.preS (tr.preS * acc.finalStep)
            mid := Fin.snoc acc.mid tr.mid
            finalStep := tr.postU } S U (liftVec n ψ) =
          liftVec n ((q.toPlacedGate (languageUnitaryOracle (plantSU A₀ n S U)) hq).eval φ) := by
        unfold runSU runSUBody
        dsimp only
        have hsnoc_pre : (fun i : Fin acc.queries =>
            Fin.snoc (α := fun _ => unitaryGroup (SUState n m) ℂ) acc.preS
              (tr.preS * acc.finalStep) i.castSucc) = acc.preS := by
          funext i; exact Fin.snoc_castSucc (α := fun _ => unitaryGroup (SUState n m) ℂ) ..
        have hsnoc_mid : (fun i : Fin acc.queries =>
            Fin.snoc (α := fun _ => unitaryGroup (SUState n m) ℂ) acc.mid
              tr.mid i.castSucc) = acc.mid := by
          funext i; exact Fin.snoc_castSucc (α := fun _ => unitaryGroup (SUState n m) ℂ) ..
        rw [hsnoc_pre, hsnoc_mid, Fin.snoc_last, Fin.snoc_last]
        simp only [Submonoid.coe_mul, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc]
        rw [toEuclideanLin_mul_apply _ acc.finalStep.val]
        change _ = liftVec n _
        have hrun : acc.finalStep.val.toEuclideanLin
            (runSUBody acc.queries acc.preS acc.mid S U (liftVec n ψ)) = liftVec n φ := hφ
        rw [hrun]
        exact compileQueryTriple_spec A₀ n m q hq S U φ
      exact ih _ hgs _ hstep

/-- **Exact compilation theorem**: for any well-formed `UnitaryOracleCircuit`, executing
`compileCircuit A₀ n m codes` with phase oracles `(S, U)` reproduces the exact statevector of
`codes` against `languageUnitaryOracle (plantSU A₀ n S U)`. -/
private theorem runSU_compileCircuit (A₀ : Set (List Bool)) (n m : ℕ)
    (codes : UnitaryOracleCircuit) (hwf : ∀ g ∈ codes, g.WellFormed m)
    (S U : BitString n → Bool) (ψ : Qubits m) :
    runSU (compileCircuit A₀ n m codes) S U (liftVec n ψ) =
      liftVec n ((UnitaryOracleCircuit.toCircuit m (languageUnitaryOracle (plantSU A₀ n S U))
        codes).eval ψ) :=
  runSU_compileCircuit_foldl A₀ n m S U codes
    { queries := 0, preS := Fin.elim0, mid := Fin.elim0, finalStep := 1 }
    hwf ψ ψ (by simp [runSU, runSUBody])

/-- Exact acceptance probability in terms of `runSU`. -/
theorem acceptProb_plantSU_eq_norm_sq_runSU (V : UniformUnitaryOracleVerifierFamily)
    (A₀ : Set (List Bool)) (n : ℕ) (x : List Bool) (S U : BitString n → Bool)
    (w : Qubits (V.description x.length).witnessLength) :
    V.acceptProb (languageUnitaryOracle (plantSU A₀ n S U)) x w =
      ‖(liftAccProj n (V.description x.length).width).toEuclideanLin
        (runSU (compileCircuit A₀ n (V.description x.length).width
            (V.description x.length).instructions)
          S U (liftVec n (V.initialState x w)))‖ ^ 2 := by
  rw [runSU_compileCircuit A₀ n _ _ (V.wellFormed x.length).instructions S U,
    norm_sq_liftAccProj_liftVec]
  rfl

/-- A verifier making zero oracle queries at length `x.length` has acceptance probability
independent of `(S, U)`. -/
theorem acceptProb_plantSU_indep_of_queryCount_zero (V : UniformUnitaryOracleVerifierFamily)
    (A₀ : Set (List Bool)) (n : ℕ) (x : List Bool)
    (h0 : (V.description x.length).instructions.countP UnitaryOracleGateCode.isQuery = 0)
    (S₁ U₁ S₂ U₂ : BitString n → Bool)
    (w : Qubits (V.description x.length).witnessLength) :
    V.acceptProb (languageUnitaryOracle (plantSU A₀ n S₁ U₁)) x w =
      V.acceptProb (languageUnitaryOracle (plantSU A₀ n S₂ U₂)) x w := by
  have hno : ∀ g ∈ (V.description x.length).instructions,
      ∀ q, g = .query q → False := by
    intro g hg q hgq
    have hpos : 0 < (V.description x.length).instructions.countP UnitaryOracleGateCode.isQuery :=
      List.countP_pos_iff.mpr ⟨g, hg, by simp [hgq, UnitaryOracleGateCode.isQuery]⟩
    omega
  have hcirc :
      UnitaryOracleCircuit.toCircuit (V.description x.length).width
        (languageUnitaryOracle (plantSU A₀ n S₁ U₁)) (V.description x.length).instructions =
      UnitaryOracleCircuit.toCircuit (V.description x.length).width
        (languageUnitaryOracle (plantSU A₀ n S₂ U₂)) (V.description x.length).instructions :=
    UnitaryOracleCircuit.toCircuit_congr fun q hq => (hno (.query q) hq q rfl).elim
  simp only [UniformUnitaryOracleVerifierFamily.acceptProb, UniformUnitaryOracleVerifierFamily.run,
    hcirc]

end CircuitCompilation

/-! ### Lemma 6.1: Single-round hybrid sampling lower bound -/

section RepeatedSampler

/-- Diagonal projector `Γ_{S \ Δ}` onto active `S`-query basis states with `b = true`,
`S x = true`, and `Δ x = false`. -/
@[expose] def sDiffProj {n : ℕ} {W : Type*} [DecidableEq W]
    (S Δ : BitString n → Bool) :
    Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ :=
  diagonal fun ⟨⟨b, x⟩, _⟩ => if b && S x && !Δ x then 1 else 0

private theorem classicalPhaseOracle_sub_eq_sDiffProj {n : ℕ} {W : Type*}
    [DecidableEq W] {S Δ : BitString n → Bool} (hsub : ∀ x, Δ x = true → S x = true) :
    classicalPhaseOracle S - classicalPhaseOracle Δ =
      (-2 : ℂ) • sDiffProj (W := W) S Δ := by
  ext ⟨⟨b₁, x₁⟩, w₁⟩ ⟨⟨b₂, x₂⟩, w₂⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, classicalPhaseOracle, sDiffProj,
    diagonal_apply]
  by_cases heq : ((b₁, x₁), w₁) = ((b₂, x₂), w₂)
  · rw [ite_eq_left heq, ite_eq_left heq, ite_eq_left heq]
    cases b₁
    · simp
    · cases hΔ : Δ x₁
      · cases hS : S x₁
        · simp
        · simp; norm_num
      · simp [hsub x₁ hΔ]
  · simp [heq]

/-- State of `runSUBody` immediately before the `j`-th `S`-query under oracles `(Δ, U)`. -/
@[expose] noncomputable def preSState {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {T : ℕ} (preS mid : Fin T → unitaryGroup ((Bool × BitString n) × W) ℂ)
    (Δ U : BitString n → Bool) (ψ : EuclideanSpace ℂ ((Bool × BitString n) × W))
    (j : Fin T) : EuclideanSpace ℂ ((Bool × BitString n) × W) :=
  (preS j).val.toEuclideanLin
    (runSUBody j.val (fun i => preS (Fin.castLE j.isLt.le i))
      (fun i => mid (Fin.castLE j.isLt.le i)) Δ U ψ)

private theorem preSState_castSucc {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {t : ℕ} (preS mid : Fin (t + 1) → unitaryGroup ((Bool × BitString n) × W) ℂ)
    (Δ U : BitString n → Bool) (ψ : EuclideanSpace ℂ ((Bool × BitString n) × W)) (j : Fin t) :
    preSState (fun i : Fin t => preS i.castSucc) (fun i : Fin t => mid i.castSucc) Δ U ψ j =
      preSState preS mid Δ U ψ j.castSucc := by
  unfold preSState
  have h1 : (fun i : Fin j.val => preS (Fin.castLE j.isLt.le i).castSucc) =
      (fun i : Fin j.val => preS (Fin.castLE j.castSucc.isLt.le i)) :=
    funext fun i => congrArg preS (Fin.ext rfl)
  have h2 : (fun i : Fin j.val => mid (Fin.castLE j.isLt.le i).castSucc) =
      (fun i : Fin j.val => mid (Fin.castLE j.castSucc.isLt.le i)) :=
    funext fun i => congrArg mid (Fin.ext rfl)
  simp only [Fin.val_castSucc, h1, h2]

private theorem preSState_last {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {t : ℕ} (preS mid : Fin (t + 1) → unitaryGroup ((Bool × BitString n) × W) ℂ)
    (Δ U : BitString n → Bool) (ψ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    preSState preS mid Δ U ψ (Fin.last t) =
      (preS (Fin.last t)).val.toEuclideanLin
        (runSUBody t (fun i : Fin t => preS i.castSucc)
          (fun i : Fin t => mid i.castSucc) Δ U ψ) := by
  unfold preSState
  have h1 : (fun i : Fin t => preS (Fin.castLE (Fin.last t).isLt.le i)) =
      (fun i : Fin t => preS i.castSucc) := funext fun i => congrArg preS (Fin.ext rfl)
  have h2 : (fun i : Fin t => mid (Fin.castLE (Fin.last t).isLt.le i)) =
      (fun i : Fin t => mid i.castSucc) := funext fun i => congrArg mid (Fin.ext rfl)
  simp only [Fin.val_last, h1, h2]

/-- Hybrid telescoping bound for replacing oracle `S` by `Δ ⊆ S` inside `runSUBody`. -/
private theorem runSUBody_sub_norm_le {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (T : ℕ) (preS mid : Fin T → unitaryGroup ((Bool × BitString n) × W) ℂ)
    {S Δ : BitString n → Bool} (hsub : ∀ x, Δ x = true → S x = true)
    (U : BitString n → Bool) (ψ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ‖runSUBody T preS mid S U ψ - runSUBody T preS mid Δ U ψ‖ ≤
      2 * ∑ j : Fin T, ‖(sDiffProj S Δ).toEuclideanLin (preSState preS mid Δ U ψ j)‖ := by
  revert preS mid
  induction T with
  | zero => intro preS mid; simp [runSUBody]
  | succ t ih =>
    intro preS mid
    let preS' : Fin t → unitaryGroup ((Bool × BitString n) × W) ℂ := fun i => preS i.castSucc
    let mid' : Fin t → unitaryGroup ((Bool × BitString n) × W) ℂ := fun i => mid i.castSucc
    let aS := runSUBody t preS' mid' S U ψ
    let aΔ := runSUBody t preS' mid' Δ U ψ
    let L : Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ :=
      classicalPhaseOracle U * (mid (Fin.last t)).val
    have hL : L ∈ unitaryGroup ((Bool × BitString n) × W) ℂ :=
      Submonoid.mul_mem _ (classicalPhaseOracle_mem_unitaryGroup U) (mid (Fin.last t)).property
    have hsplit :
        runSUBody (t + 1) preS mid S U ψ - runSUBody (t + 1) preS mid Δ U ψ =
          (L * classicalPhaseOracle S * (preS (Fin.last t)).val).toEuclideanLin (aS - aΔ) +
          L.toEuclideanLin ((classicalPhaseOracle S - classicalPhaseOracle Δ).toEuclideanLin
            ((preS (Fin.last t)).val.toEuclideanLin aΔ)) := by
      have h1 : (L * classicalPhaseOracle S * (preS (Fin.last t)).val).toEuclideanLin (aS - aΔ) =
          runSUBody (t + 1) preS mid S U ψ -
          (L * classicalPhaseOracle S * (preS (Fin.last t)).val).toEuclideanLin aΔ := by
        rw [map_sub, runSUBody]
      have h2 : L.toEuclideanLin ((classicalPhaseOracle S - classicalPhaseOracle Δ).toEuclideanLin
            ((preS (Fin.last t)).val.toEuclideanLin aΔ)) =
          (L * classicalPhaseOracle S * (preS (Fin.last t)).val).toEuclideanLin aΔ -
          runSUBody (t + 1) preS mid Δ U ψ := by
        rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, map_sub]
        simp only [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc]
        rw [runSUBody]
      rw [h1, h2, sub_add_sub_cancel]
    have hU1 : L * classicalPhaseOracle S * (preS (Fin.last t)).val ∈
        unitaryGroup ((Bool × BitString n) × W) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hL (classicalPhaseOracle_mem_unitaryGroup S))
        (preS (Fin.last t)).property
    have hdiff_norm :
        ‖L.toEuclideanLin ((classicalPhaseOracle S - classicalPhaseOracle Δ).toEuclideanLin
          ((preS (Fin.last t)).val.toEuclideanLin aΔ))‖ =
        2 * ‖(sDiffProj S Δ).toEuclideanLin (preSState preS mid Δ U ψ (Fin.last t))‖ := by
      rw [norm_toEuclideanLin_of_mem_unitaryGroup hL, classicalPhaseOracle_sub_eq_sDiffProj hsub]
      have hsm : ((-2 : ℂ) • sDiffProj S Δ).toEuclideanLin
          ((preS (Fin.last t)).val.toEuclideanLin aΔ) =
          (-2 : ℂ) • (sDiffProj S Δ).toEuclideanLin
            ((preS (Fin.last t)).val.toEuclideanLin aΔ) := by
        ext i; simp [Matrix.toLpLin_apply, mulVec, dotProduct, Finset.mul_sum]
      rw [hsm, norm_smul, show ‖(-2 : ℂ)‖ = 2 by norm_num, preSState_last]
    have hih := ih preS' mid'
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_toEuclideanLin_of_mem_unitaryGroup hU1, hdiff_norm]
    refine (add_le_add hih le_rfl).trans ?_
    rw [Fin.sum_univ_castSucc, mul_add]
    exact le_of_eq (congrArg (· + _) (congrArg (2 * ·)
      (Finset.sum_congr rfl fun j _ => by rw [preSState_castSucc])))

private theorem norm_runSUBody {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W] :
    ∀ (T : ℕ) (preS mid : Fin T → unitaryGroup ((Bool × BitString n) × W) ℂ)
      (S U : BitString n → Bool) (ψ : EuclideanSpace ℂ ((Bool × BitString n) × W)),
      ‖runSUBody T preS mid S U ψ‖ = ‖ψ‖
  | 0, _, _, _, _, _ => rfl
  | t + 1, preS, mid, S, U, ψ => by
    have hU : classicalPhaseOracle U * (mid (Fin.last t)).val *
        classicalPhaseOracle S * (preS (Fin.last t)).val ∈
        unitaryGroup ((Bool × BitString n) × W) ℂ :=
      Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (Submonoid.mul_mem _ (classicalPhaseOracle_mem_unitaryGroup U)
            (mid (Fin.last t)).property)
          (classicalPhaseOracle_mem_unitaryGroup S))
        (preS (Fin.last t)).property
    rw [runSUBody, norm_toEuclideanLin_of_mem_unitaryGroup hU, norm_runSUBody t]

/-- **Lemma 6.1 (`lem:repeated-sampler`)**: if a `T`-query (`T ≥ 1`) `(S, U)` algorithm accepts
`(S, U)` with probability `≥ 2 / 3` and `(Δ, U)` (`Δ ⊆ S`) with probability `≤ 1 / 3` on a unit
state `ψ`, then the average squared query weight on `S \ Δ` during the `(Δ, U)` run is at least
`1 / (36 * T ^ 2)` ([BostanciHaferkampNirkheZhandry2026], Lemma 6.1). -/
theorem repeated_sampler_lower_bound {n m : ℕ} (C : CompiledSU n m) (hT : 1 ≤ C.queries)
    {S Δ : BitString n → Bool} (hsub : ∀ x, Δ x = true → S x = true)
    (U : BitString n → Bool) {ψ : EuclideanSpace ℂ (SUState n m)} (hψ : ‖ψ‖ = 1)
    (hyes : 2 / 3 ≤ ‖(liftAccProj n m).toEuclideanLin (runSU C S U ψ)‖ ^ 2)
    (hno : ‖(liftAccProj n m).toEuclideanLin (runSU C Δ U ψ)‖ ^ 2 ≤ 1 / 3) :
    1 / (36 * (C.queries : ℝ) ^ 2) ≤
      (1 / (C.queries : ℝ)) *
        ∑ j : Fin C.queries,
          ‖(sDiffProj S Δ).toEuclideanLin (preSState C.preS C.mid Δ U ψ j)‖ ^ 2 := by
  have hnormS : ‖runSU C S U ψ‖ = 1 := by
    rw [runSU, norm_toEuclideanLin_of_mem_unitaryGroup C.finalStep.property, norm_runSUBody, hψ]
  have hnormΔ : ‖runSU C Δ U ψ‖ = 1 := by
    rw [runSU, norm_toEuclideanLin_of_mem_unitaryGroup C.finalStep.property, norm_runSUBody, hψ]
  have hgap : (1 / 3 : ℝ) ≤ ‖runSU C S U ψ - runSU C Δ U ψ‖ := by
    have habs := abs_measureProb_sub_le_norm_sub hnormS hnormΔ (univ ×ˢ accepting m)
    rw [← norm_sq_liftAccProj_eq_measureProb, ← norm_sq_liftAccProj_eq_measureProb] at habs
    linarith [le_abs_self (‖(liftAccProj n m).toEuclideanLin (runSU C S U ψ)‖ ^ 2 -
      ‖(liftAccProj n m).toEuclideanLin (runSU C Δ U ψ)‖ ^ 2)]
  have hrun_diff : ‖runSU C S U ψ - runSU C Δ U ψ‖ =
      ‖runSUBody C.queries C.preS C.mid S U ψ - runSUBody C.queries C.preS C.mid Δ U ψ‖ := by
    rw [runSU, runSU, ← map_sub, norm_toEuclideanLin_of_mem_unitaryGroup C.finalStep.property]
  have htel := runSUBody_sub_norm_le C.queries C.preS C.mid hsub U ψ
  have hsum_ge : (1 / 6 : ℝ) ≤
      ∑ j : Fin C.queries, ‖(sDiffProj S Δ).toEuclideanLin (preSState C.preS C.mid Δ U ψ j)‖ := by
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin C.queries)))
    (f := fun j : Fin C.queries =>
      ‖(sDiffProj S Δ).toEuclideanLin (preSState C.preS C.mid Δ U ψ j)‖)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hsq : (1 / 36 : ℝ) ≤ (C.queries : ℝ) *
      ∑ j : Fin C.queries,
        ‖(sDiffProj S Δ).toEuclideanLin (preSState C.preS C.mid Δ U ψ j)‖ ^ 2 := by
    have h1 : (1 / 36 : ℝ) ≤
        (∑ j : Fin C.queries,
          ‖(sDiffProj S Δ).toEuclideanLin (preSState C.preS C.mid Δ U ψ j)‖) ^ 2 := by
      nlinarith
    exact h1.trans hcs
  have hTpos : (0 : ℝ) < (C.queries : ℝ) := by exact_mod_cast hT
  have hT2pos : (0 : ℝ) < 36 * (C.queries : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hT2pos]
  calc 1 = 36 * (1 / 36 : ℝ) := by norm_num
    _ ≤ 36 * ((C.queries : ℝ) *
          ∑ j : Fin C.queries,
            ‖(sDiffProj S Δ).toEuclideanLin (preSState C.preS C.mid Δ U ψ j)‖ ^ 2) := by
        linarith
    _ = (1 / (C.queries : ℝ)) *
          (∑ j : Fin C.queries,
            ‖(sDiffProj S Δ).toEuclideanLin (preSState C.preS C.mid Δ U ψ j)‖ ^ 2) *
          (36 * (C.queries : ℝ) ^ 2) := by field_simp

/-- Non-vacuity check: the empty circuit compiles to a `0`-query `CompiledSU` acting as the
identity on lifted vectors. -/
private example (A₀ : Set (List Bool)) (n m : ℕ) (S U : BitString n → Bool) (ψ : Qubits m) :
    (compileCircuit A₀ n m []).queries = 0 ∧
      runSU (compileCircuit A₀ n m []) S U (liftVec n ψ) = liftVec n ψ :=
  ⟨rfl, by simp [compileCircuit, runSU, runSUBody]⟩

end RepeatedSampler

end Cslib.Complexity.ClassicalOracleQMA
