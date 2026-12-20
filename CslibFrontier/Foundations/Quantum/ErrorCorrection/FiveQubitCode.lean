/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.QuantumSingleton
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.EastinKnill
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing

/-!
# Stabilizer codes and sharpness witnesses for QECC limits

This module builds the Hermitian `n`-qubit Pauli algebra atop `weylHeisenberg 2` from
`QuantumSingleton`, develops a general commuting-stabilizer projector framework (`stabProjector`),
and instantiates three concrete sharpness and non-vacuity witnesses for the Knill-Laflamme,
Quantum Singleton, Quantum Hamming, and differentiable Eastin-Knill theorems. We represent Pauli
labels on `Fin n → Fin 2 × Fin 2` (distinct from the `Fin n → Bool` / `ZMod 2` representation in
`StabilizerNullity`) so `hermPauliN` and `stabProjector` specialize `QuditOp n q` and
`weylHeisenbergN n 2` directly without index conversions.

1. **The `[[5, 1, 3]]` five-qubit perfect code** (`fiveQubitProjector`): simultaneously saturates
   both the Quantum Singleton bound (`2 = 2^(5 - 4)`) and the non-degenerate Quantum Hamming bound
   (`2 * (1 + 3 * 5) = 2^5`), and admits an explicit CPTP recovery channel for single-qubit
   depolarizing noise via `knillLaflamme_iff_exists_recovery`
   ([Nielsen and Chuang][NielsenChuang2010]).
2. **The `[[4, 2, 2]]` four-qubit error-detecting code** (`fourQubitProjector`): saturates the
   Quantum Singleton bound (`4 = 2^(4 - 2)`) and witnesses sharpness of the connected-subgroup
   Eastin-Knill no-go step via discrete transversal logical operators `fourQubitLogicalX`
   (`X ⊗ X ⊗ I ⊗ I`) and `fourQubitLogicalZ` (`Z ⊗ I ⊗ Z ⊗ I`) that act nontrivially on the code
   subspace and therefore lie outside
   `Subgroup.closure (connectedTransversalSet fourQubitProjector)`, contrasting with
   `eastin_knill_differentiable_transversal_of_id`.
3. **The `[[7, 1, 3]]` Steane CSS code** (`steaneProjector`, [Steane][Steane1996];
   [Calderbank and Shor][CalderbankShor1996]): a non-degenerate distance-3 code demonstrating strict
   satisfaction of both the Singleton (`2 < 8`) and Hamming (`44 < 128`) bounds.

## Main definitions

* `Cslib.Quantum.ErrorCorrection.hermPauli2`, `Cslib.Quantum.ErrorCorrection.hermPauliN`,
  `Cslib.Quantum.ErrorCorrection.sympInner`: single- and multi-qubit Hermitian Pauli matrices and
  their symplectic inner product modulo 2.
* `Cslib.Quantum.ErrorCorrection.stabProjector`: orthogonal projector onto the joint `+1`
  eigenspace of a family of commuting `n`-qubit Pauli generators.
* `Cslib.Quantum.ErrorCorrection.fiveQubitProjector`,
  `Cslib.Quantum.ErrorCorrection.fourQubitProjector`,
  `Cslib.Quantum.ErrorCorrection.steaneProjector`: concrete stabilizer code projectors.
* `Cslib.Quantum.ErrorCorrection.fourQubitLogicalX`,
  `Cslib.Quantum.ErrorCorrection.fourQubitLogicalZ`: anticommuting discrete transversal logical
  operators on `[[4, 2, 2]]`.

## Main results

* `Cslib.Quantum.ErrorCorrection.hasDistance_of_hermPauliN_sandwich_eq_zero`,
  `Cslib.Quantum.ErrorCorrection.isNonDegenerate_of_hermPauliN_sandwich_eq_zero`: Pauli
  vanishing criterion for distance and non-degeneracy.
* `Cslib.Quantum.ErrorCorrection.stabProjector_isCodeProjector`,
  `Cslib.Quantum.ErrorCorrection.stabProjector_codeDim_eq`,
  `Cslib.Quantum.ErrorCorrection.stabProjector_sandwich_eq_zero_of_anticomm`,
  `Cslib.Quantum.ErrorCorrection.stabProjector_trace_mul_eq_zero_of_not_in_span`: algebraic
  properties of general stabilizer projectors.
* `Cslib.Quantum.ErrorCorrection.fiveQubitProjector_saturates_singleton`,
  `Cslib.Quantum.ErrorCorrection.fiveQubitProjector_saturates_hamming`,
  `Cslib.Quantum.ErrorCorrection.fiveQubitProjector_singleQubit_recovery`: sharpness of Singleton
  and Hamming bounds and explicit single-qubit error recovery on `[[5, 1, 3]]`.
* `Cslib.Quantum.ErrorCorrection.fourQubitLogicalX_not_mem_connectedTransversalSubgroup`,
  `Cslib.Quantum.ErrorCorrection.fourQubitLogicalZ_not_mem_connectedTransversalSubgroup`:
  connected-subgroup Eastin-Knill sharpness on `[[4, 2, 2]]`.
* `Cslib.Quantum.ErrorCorrection.steaneProjector_singleton_and_hamming_strict`: non-vacuity and
  strict inequality on `[[7, 1, 3]]`.

## References

* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
* [A. M. Steane, *Multiple-particle interference and quantum error correction*][Steane1996]
* [A. R. Calderbank, P. W. Shor, *Good quantum error-correcting codes exist*][CalderbankShor1996]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum.ErrorCorrection

open Matrix Finset Cslib.Quantum

/-! ### Hermitian qubit Pauli algebra (`q = 2`) -/

section HermitianPauli

/-- Single-qubit Hermitian Pauli matrix indexed by `(a, b) : Fin 2 × Fin 2`:
`(0, 0) ↦ I`, `(1, 0) ↦ X`, `(0, 1) ↦ Z`, `(1, 1) ↦ Y = i X Z`. -/
@[expose] noncomputable def hermPauli2 (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 1 ∧ b = 1 then Complex.I • weylHeisenberg 2 a b else weylHeisenberg 2 a b

@[local simp]
private theorem hermPauli2_zero_zero : hermPauli2 0 0 = 1 := by
  simp only [hermPauli2, zero_ne_one, and_self, ite_false, weylHeisenberg_zero_zero]

@[local simp]
private theorem hermPauli2_one_zero : hermPauli2 1 0 = !![(0 : ℂ), 1; 1, 0] := by
  simp only [hermPauli2, zero_ne_one, and_false, ite_false, weylHeisenberg_q2_one_zero]

@[local simp]
private theorem hermPauli2_zero_one : hermPauli2 0 1 = !![(1 : ℂ), 0; 0, -1] := by
  simp only [hermPauli2, zero_ne_one, false_and, ite_false, weylHeisenberg_q2_zero_one]

@[local simp]
private theorem hermPauli2_one_one : hermPauli2 1 1 = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  simp only [hermPauli2, and_self, ite_true, weylHeisenberg_q2_one_one]
  ext x y
  fin_cases x <;> fin_cases y <;> simp

private theorem hermPauli2_isHermitian (a b : Fin 2) : (hermPauli2 a b).IsHermitian := by
  rw [IsHermitian]
  ext x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp

@[local simp]
private theorem hermPauli2_mul_self (a b : Fin 2) : hermPauli2 a b * hermPauli2 a b = 1 := by
  ext x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem hermPauli2_mem_unitaryGroup (a b : Fin 2) :
    hermPauli2 a b ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, (hermPauli2_isHermitian a b).eq]
  exact hermPauli2_mul_self a b

private theorem hermPauli2_trace (a b : Fin 2) :
    (hermPauli2 a b).trace = if a = 0 ∧ b = 0 then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [Matrix.trace, Fin.sum_univ_two]

private theorem hermPauli2_comm_or_anticomm (a₁ b₁ a₂ b₂ : Fin 2) :
    hermPauli2 a₁ b₁ * hermPauli2 a₂ b₂ =
      (if b₁ * a₂ + a₁ * b₂ = 0 then (1 : ℂ) else -1) • (hermPauli2 a₂ b₂ * hermPauli2 a₁ b₁) := by
  ext x y
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem hermPauli2_eq_phase_smul (a b : Fin 2) :
    hermPauli2 a b = (if a = 1 ∧ b = 1 then Complex.I else 1) • weylHeisenberg 2 a b := by
  unfold hermPauli2
  split_ifs <;> simp

private theorem hermPauli2_mul_eq_smul (a₁ b₁ a₂ b₂ : Fin 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      hermPauli2 a₁ b₁ * hermPauli2 a₂ b₂ = z • hermPauli2 (a₁ + a₂) (b₁ + b₂) := by
  let p (a b : Fin 2) : ℂ := if a = 1 ∧ b = 1 then Complex.I else 1
  have hp (a b : Fin 2) : ‖p a b‖ = 1 ∧ star (p a b) * p a b = 1 := by
    dsimp only [p]
    split_ifs <;> simp
  let e : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((b₁.val : ℂ) * (a₂.val : ℂ)) / ((2 : ℕ) : ℂ))
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [show 2 * Real.pi * Complex.I * ((b₁.val : ℂ) * (a₂.val : ℂ)) / ((2 : ℕ) : ℂ) =
      (((Real.pi * (b₁.val : ℝ) * (a₂.val : ℝ) : ℝ) : ℂ)) * Complex.I by
        push_cast
        ring]
    exact Complex.norm_exp_ofReal_mul_I _
  refine ⟨p a₁ b₁ * p a₂ b₂ * e * star (p (a₁ + a₂) (b₁ + b₂)),
    by simp only [norm_mul, norm_star, (hp _ _).1, he_norm, mul_one], ?_⟩
  rw [hermPauli2_eq_phase_smul, hermPauli2_eq_phase_smul, hermPauli2_eq_phase_smul,
    Matrix.smul_mul, Matrix.mul_smul, weylHeisenberg_mul, smul_smul, smul_smul, smul_smul]
  congr 1
  change p a₁ b₁ * p a₂ b₂ * e =
    p a₁ b₁ * p a₂ b₂ * e * star (p (a₁ + a₂) (b₁ + b₂)) * p (a₁ + a₂) (b₁ + b₂)
  rw [mul_assoc (_ * _ * e), (hp _ _).2, mul_one]

private theorem sum_hermPauli2_mul_entry (a b c d : Fin 2) :
    ∑ p : Fin 2 × Fin 2, hermPauli2 p.fst p.snd a b * hermPauli2 p.fst p.snd c d =
      if c = b ∧ d = a then (2 : ℂ) else 0 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> norm_num

/-- Multi-qubit Hermitian Pauli operator `⨂_{i : Fin n} hermPauli2 (σ i).fst (σ i).snd`. -/
@[expose] noncomputable def hermPauliN (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) : QuditOp n 2 :=
  transversalMatrix fun i => hermPauli2 (σ i).fst (σ i).snd

/-- Symplectic inner product modulo 2 on `n`-qubit Pauli labels. -/
@[expose] def sympInner {n : ℕ} (σ τ : Fin n → Fin 2 × Fin 2) : Fin 2 :=
  ∑ i : Fin n, ((σ i).snd * (τ i).fst + (σ i).fst * (τ i).snd)

private theorem hermPauliN_isHermitian (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    (hermPauliN n σ).IsHermitian := by
  simpa only [IsHermitian, hermPauliN, transversalMatrix_conjTranspose] using
    congrArg transversalMatrix (funext fun i => (hermPauli2_isHermitian (σ i).1 (σ i).2).eq)

private theorem hermPauliN_mul_self (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    hermPauliN n σ * hermPauliN n σ = 1 := by
  simp [hermPauliN, transversalMatrix_mul, transversalMatrix_one]

private theorem hermPauliN_mem_unitaryGroup (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    hermPauliN n σ ∈ unitaryGroup (QuditConfig n 2) ℂ :=
  transversalMatrix_mem_unitaryGroup fun i => hermPauli2_mem_unitaryGroup (σ i).fst (σ i).snd

private theorem hermPauliN_zero (n : ℕ) : hermPauliN n 0 = 1 := by
  simp [hermPauliN, transversalMatrix_one]

private theorem trace_transversalMatrix {n q : ℕ} (W : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (transversalMatrix W).trace = ∏ i : Fin n, (W i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, transversalMatrix]
  exact (Fintype.prod_sum fun i a => W i a a).symm

private theorem hermPauliN_trace (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    (hermPauliN n σ).trace = if σ = 0 then (2 ^ n : ℂ) else 0 := by
  rw [hermPauliN, trace_transversalMatrix]
  simp only [hermPauli2_trace]
  split_ifs with hσ
  · subst hσ
    simp [Finset.prod_const]
  · obtain ⟨i, hi⟩ := Decidable.not_forall.mp (mt funext hσ)
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [show ¬ ((σ i).1 = 0 ∧ (σ i).2 = 0) from fun ⟨h1, h2⟩ => hi (Prod.ext h1 h2)])

private theorem hermPauliN_eq_smul_weylHeisenbergN (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ hermPauliN n σ = z • weylHeisenbergN n 2 σ := by
  let p (i : Fin n) : ℂ := if (σ i).1 = 1 ∧ (σ i).2 = 1 then Complex.I else 1
  refine ⟨∏ i : Fin n, p i, ?_, ?_⟩
  · rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by
      dsimp only [p]
      split_ifs <;> simp
  · ext x y
    simp only [hermPauliN, weylHeisenbergN, transversalMatrix, Matrix.smul_apply, smul_eq_mul,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      congrFun (congrFun (hermPauli2_eq_phase_smul (σ i).1 (σ i).2) (x i)) (y i)

private theorem hermPauliN_mul_eq_smul (n : ℕ) (σ τ : Fin n → Fin 2 × Fin 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ hermPauliN n σ * hermPauliN n τ = z • hermPauliN n (σ + τ) := by
  choose zi hzi_norm hzi_eq using fun i => hermPauli2_mul_eq_smul (σ i).1 (σ i).2 (τ i).1 (τ i).2
  refine ⟨∏ i, zi i, by simpa only [norm_prod] using Finset.prod_eq_one fun i _ => hzi_norm i, ?_⟩
  rw [hermPauliN, hermPauliN, hermPauliN, transversalMatrix_mul]
  ext x y
  simp only [transversalMatrix, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => congrFun (congrFun (hzi_eq i) (x i)) (y i)

private theorem prod_sign_fin2 {α : Type*} (s : Finset α) (f : α → Fin 2) :
    ∏ i ∈ s, (if f i = 0 then (1 : ℂ) else -1) = if ∑ i ∈ s, f i = 0 then (1 : ℂ) else -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    generalize f a = u
    generalize ∑ i ∈ s, f i = v
    fin_cases u <;> fin_cases v <;> simp

private theorem hermPauliN_comm_or_anticomm (n : ℕ) (σ τ : Fin n → Fin 2 × Fin 2) :
    hermPauliN n σ * hermPauliN n τ =
      (if sympInner σ τ = 0 then (1 : ℂ) else -1) • (hermPauliN n τ * hermPauliN n σ) := by
  rw [hermPauliN, hermPauliN, transversalMatrix_mul, transversalMatrix_mul, sympInner,
    ← prod_sign_fin2]
  ext x y
  simp only [transversalMatrix, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    congrFun (congrFun (hermPauli2_comm_or_anticomm _ _ _ _) (x i)) (y i)

private theorem hermPauliN_comm_of_sympInner_eq_zero {n : ℕ} {σ τ : Fin n → Fin 2 × Fin 2}
    (h : sympInner σ τ = 0) :
    hermPauliN n σ * hermPauliN n τ = hermPauliN n τ * hermPauliN n σ := by
  simpa only [h, ite_true, one_smul] using hermPauliN_comm_or_anticomm n σ τ

private theorem hermPauliN_anticomm_of_sympInner_eq_one {n : ℕ} {σ τ : Fin n → Fin 2 × Fin 2}
    (h : sympInner σ τ = 1) :
    hermPauliN n σ * hermPauliN n τ = -(hermPauliN n τ * hermPauliN n σ) := by
  simpa only [h, one_ne_zero, ite_false, neg_smul, one_smul] using
    hermPauliN_comm_or_anticomm n σ τ

private def extendPauliLabel {n : ℕ} (S : Finset (Fin n)) (α : S → Fin 2 × Fin 2) :
    Fin n → Fin 2 × Fin 2 :=
  fun i => if h : i ∈ S then α ⟨i, h⟩ else (0, 0)

private noncomputable def subPauli {n : ℕ} (S : Finset (Fin n)) (α : S → Fin 2 × Fin 2) :
    Matrix (S → Fin 2) (S → Fin 2) ℂ :=
  fun u v => ∏ i : S, hermPauli2 (α i).fst (α i).snd (u i) (v i)

private theorem liftOp_subPauli {n : ℕ} (S : Finset (Fin n)) (α : S → Fin 2 × Fin 2) :
    liftOp S (subPauli S α) = hermPauliN n (extendPauliLabel S α) := by
  ext x y
  rw [liftOp_apply, hermPauliN, transversalMatrix, ← Finset.prod_mul_prod_compl S]
  have hout_eq : ∀ i ∈ Sᶜ,
      hermPauli2 (extendPauliLabel S α i).1 (extendPauliLabel S α i).2 (x i) (y i) =
        if x i = y i then 1 else 0 := fun i hi => by
    simp [extendPauliLabel, Finset.mem_compl.mp hi, Matrix.one_apply]
  rw [Finset.prod_congr rfl hout_eq]
  split_ifs with hout
  · have h1 : ∏ i ∈ Sᶜ, (if x i = y i then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hout i (Finset.mem_compl.mp hi)]
    rw [h1, mul_one, ← Finset.prod_attach S]
    exact Finset.prod_congr rfl fun i _ => by simp [extendPauliLabel, i.property]
  · push Not at hout
    obtain ⟨i, hi, hne⟩ := hout
    rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by simp [hne]), mul_zero]

/-- **Pauli expansion of `S`-supported operators**: every operator `liftOp S A` on `n` qubits is a
linear combination of Hermitian Paulis `hermPauliN n (extendPauliLabel S α)` supported on `S`. -/
private theorem liftOp_eq_sum_hermPauliN {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    ∃ c : (S → Fin 2 × Fin 2) → ℂ,
      liftOp S A = ∑ α : S → Fin 2 × Fin 2, c α • hermPauliN n (extendPauliLabel S α) := by
  have hA : A = ((2 : ℂ) ^ S.card)⁻¹ •
      ∑ α : S → Fin 2 × Fin 2, (subPauli S α * A).trace • subPauli S α := by
    ext u v
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
    have hswap :
        ∑ α : S → Fin 2 × Fin 2,
            (∑ w : S → Fin 2, ∑ w' : S → Fin 2, subPauli S α w w' * A w' w) * subPauli S α u v =
        ∑ w : S → Fin 2, ∑ w' : S → Fin 2, A w' w *
          ∑ α : S → Fin 2 × Fin 2, subPauli S α w w' * subPauli S α u v := by
      sum_ring
    have hinner (w w' : S → Fin 2) :
        ∑ α : S → Fin 2 × Fin 2, subPauli S α w w' * subPauli S α u v =
          if u = w' ∧ v = w then (2 : ℂ) ^ S.card else 0 := by
      simp only [subPauli, ← Finset.prod_mul_distrib]
      rw [(Fintype.prod_sum fun (i : S) (p : Fin 2 × Fin 2) =>
        hermPauli2 p.1 p.2 (w i) (w' i) * hermPauli2 p.1 p.2 (u i) (v i)).symm]
      simp only [sum_hermPauli2_mul_entry]
      split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩
        simp [Finset.prod_const]
      · have hex : ∃ i : S, ¬ (u i = w' i ∧ v i = w i) := by
          by_contra h
          push Not at h
          exact hcond ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp only [hswap, hinner, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
  refine ⟨fun α => ((2 : ℂ) ^ S.card)⁻¹ * (subPauli S α * A).trace, ?_⟩
  conv_lhs => rw [hA]
  rw [liftOp_smul, show liftOp S (∑ α, (subPauli S α * A).trace • subPauli S α) =
      ∑ α, liftOp S ((subPauli S α * A).trace • subPauli S α) from by
    ext x y
    simp only [Matrix.sum_apply, liftOp_apply]
    split_ifs <;> simp, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [liftOp_smul, liftOp_subPauli, smul_smul]

/-- **Pauli vanishing criterion for distance**: if `2 ≤ codeDim P` and every nontrivial `n`-qubit
Hermitian Pauli of weight `< d` satisfies `P * E * P = 0`, then `P` has distance at least `d`. -/
theorem hasDistance_of_hermPauliN_sandwich_eq_zero {n d : ℕ} {P : QuditOp n 2}
    (hP : IsCodeProjector P) (hdim : 2 ≤ codeDim P)
    (hvan : ∀ σ : Fin n → Fin 2 × Fin 2, σ ≠ 0 → errorWeight σ < d → P * hermPauliN n σ * P = 0) :
    HasDistance P d := by
  refine ⟨hP, hdim, fun S hS O hO => ?_⟩
  obtain ⟨A, rfl⟩ := hO
  obtain ⟨c, hA⟩ := liftOp_eq_sum_hermPauliN S A
  refine ⟨c 0, ?_⟩
  rw [hA, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single_of_mem (0 : S → Fin 2 × Fin 2)
    (Finset.mem_univ _)]
  · have h0 : extendPauliLabel S 0 = 0 := funext fun i => by simp [extendPauliLabel]
    rw [h0, hermPauliN_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.idempotent]
  · intro α _ hα0
    have hext_ne : extendPauliLabel S α ≠ 0 := fun h0 => hα0 <| funext fun i => by
      simpa only [extendPauliLabel, i.property, dite_true, Pi.zero_apply] using congrFun h0 i.val
    have hsupp : errorSupport (extendPauliLabel S α) ⊆ S := fun i hi => by
      by_contra hni
      exact (Finset.mem_filter.mp hi).2 (by simp [extendPauliLabel, hni])
    rw [Matrix.mul_smul, Matrix.smul_mul,
      hvan _ hext_ne (lt_of_le_of_lt (Finset.card_le_card hsupp) hS), smul_zero]

/-- **Pauli vanishing criterion for non-degeneracy**: if `2 ≤ codeDim P`, `1 ≤ d`, and every
nontrivial Hermitian Pauli of weight `< d` satisfies `P * E * P = 0`, then `P` is non-degenerate
with distance at least `d`. -/
theorem isNonDegenerate_of_hermPauliN_sandwich_eq_zero {n d : ℕ} {P : QuditOp n 2}
    (hP : IsCodeProjector P) (hdim : 2 ≤ codeDim P) (hd1 : 1 ≤ d)
    (hvan : ∀ σ : Fin n → Fin 2 × Fin 2, σ ≠ 0 → errorWeight σ < d → P * hermPauliN n σ * P = 0) :
    IsNonDegenerate P d := by
  refine isNonDegenerate_of_orthogonal (hasDistance_of_hermPauliN_sandwich_eq_zero hP hdim hvan)
    fun σ τ hσ hτ => ?_
  split_ifs with hστ
  · subst hστ
    have hUU : (weylHeisenbergN n 2 σ)ᴴ * weylHeisenbergN n 2 σ = 1 := by
      simpa only [star_eq_conjTranspose] using
        mem_unitaryGroup_iff'.mp (weylHeisenbergN_mem_unitaryGroup n 2 σ)
    rw [one_smul, Matrix.mul_assoc P (weylHeisenbergN n 2 σ)ᴴ, hUU, Matrix.mul_one, hP.idempotent]
  · obtain ⟨z₁, _, hprod⟩ := weylHeisenbergN_conjTranspose_mul (q := 2) σ τ
    let δ : Fin n → Fin 2 × Fin 2 := fun i => ((τ i).1 - (σ i).1, (τ i).2 - (σ i).2)
    have hδ_ne : δ ≠ 0 := fun h0 => hστ <| funext fun i => by
      have hi := congrFun h0 i
      simp only [δ, Pi.zero_apply, Prod.mk_eq_zero, sub_eq_zero] at hi
      exact Prod.ext hi.1.symm hi.2.symm
    have hδ_supp : errorSupport δ ⊆ errorSupport σ ∪ errorSupport τ := fun i hi => by
      simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hi ⊢
      by_contra hboth
      push Not at hboth
      exact hi (by simp [δ, hboth.1, hboth.2])
    obtain ⟨z₂, hz₂_norm, hz₂_eq⟩ := hermPauliN_eq_smul_weylHeisenbergN n δ
    have hweyl : weylHeisenbergN n 2 δ = star z₂ • hermPauliN n δ := by
      rw [hz₂_eq, smul_smul, Complex.star_def, Complex.conj_mul', hz₂_norm]
      norm_num
    rw [Matrix.mul_assoc P (weylHeisenbergN n 2 σ)ᴴ, hprod, hweyl, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      hvan δ hδ_ne (by finset_card [errorWeight]), smul_zero, zero_smul]

end HermitianPauli

/-! ### General commuting stabilizer projectors -/

section StabilizerProjector

variable {n m : ℕ}

/-- Linear combination `∑ j, s j • g j` of Pauli generator labels over `Fin 2`. -/
@[expose] def stabCombo (g : Fin m → (Fin n → Fin 2 × Fin 2)) (s : Fin m → Fin 2) :
    Fin n → Fin 2 × Fin 2 :=
  ∑ j : Fin m, fun i => (s j * (g j i).fst, s j * (g j i).snd)

/-- Product of the subset of stabilizer generators selected by `s : Fin m → Fin 2`. -/
private noncomputable def stabElem (g : Fin m → (Fin n → Fin 2 × Fin 2)) (s : Fin m → Fin 2) :
    QuditOp n 2 :=
  ((List.finRange m).map fun j => if s j = 1 then hermPauliN n (g j) else 1).prod

private noncomputable def stabProjList (g : Fin m → (Fin n → Fin 2 × Fin 2))
    (l : List (Fin m)) : QuditOp n 2 :=
  (l.map fun j => ((2 : ℂ)⁻¹) • (1 + hermPauliN n (g j))).prod

/-- Orthogonal projector `∏_{j=0}^{m-1} (1 + hermPauliN n (g j)) / 2` onto the joint `+1`
eigenspace of the Pauli generators `g`. -/
noncomputable def stabProjector (g : Fin m → (Fin n → Fin 2 × Fin 2)) : QuditOp n 2 :=
  stabProjList g (List.finRange m)

private theorem stabProjList_comm_of_comm (g : Fin m → (Fin n → Fin 2 × Fin 2))
    (l : List (Fin m)) {A : QuditOp n 2}
    (hA : ∀ j ∈ l, hermPauliN n (g j) * A = A * hermPauliN n (g j)) :
    stabProjList g l * A = A * stabProjList g l := by
  induction l with
  | nil => simp [stabProjList]
  | cons a t ih =>
    have ha := hA a (List.mem_cons_self ..)
    have ht := ih fun j hj => hA j (List.mem_cons_of_mem a hj)
    change (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t * A =
      A * ((((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t)
    rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, ha]

private theorem stabProjector_comm_hermPauliN {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    {σ : Fin n → Fin 2 × Fin 2} (h : ∀ j : Fin m, sympInner (g j) σ = 0) :
    stabProjector g * hermPauliN n σ = hermPauliN n σ * stabProjector g :=
  stabProjList_comm_of_comm g (List.finRange m) fun j _ =>
    hermPauliN_comm_of_sympInner_eq_zero (h j)

private theorem stabProjList_isCodeProjector (g : Fin m → (Fin n → Fin 2 × Fin 2))
    (hcomm : ∀ j k, sympInner (g j) (g k) = 0) (l : List (Fin m)) :
    IsCodeProjector (stabProjList g l) := by
  induction l with
  | nil => exact ⟨by simp [stabProjList, IsHermitian], by simp [stabProjList]⟩
  | cons a t ih =>
    have hga := stabProjList_comm_of_comm g t fun j _ =>
      hermPauliN_comm_of_sympInner_eq_zero (hcomm j a)
    change IsCodeProjector ((((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t)
    exact (IsCodeProjector.of_hermitian_involution (hermPauliN_isHermitian n (g a))
      (hermPauliN_mul_self n (g a))).mul_of_commute ih (by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one, hga])

/-- A family of pairwise commuting Pauli generators defines an orthogonal code projector. -/
theorem stabProjector_isCodeProjector {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    (hcomm : ∀ j k, sympInner (g j) (g k) = 0) :
    IsCodeProjector (stabProjector g) :=
  stabProjList_isCodeProjector g hcomm (List.finRange m)

private theorem stabProjList_mul_gen (g : Fin m → (Fin n → Fin 2 × Fin 2))
    (hcomm : ∀ j k, sympInner (g j) (g k) = 0) (l : List (Fin m)) {j : Fin m} (hj : j ∈ l) :
    stabProjList g l * hermPauliN n (g j) = stabProjList g l := by
  induction l with
  | nil => cases hj
  | cons a t ih =>
    change (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t * hermPauliN n (g j) =
      (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t
    rcases List.mem_cons.mp hj with rfl | hjt
    · rw [Matrix.mul_assoc, stabProjList_comm_of_comm g t fun k _ =>
        hermPauliN_comm_of_sympInner_eq_zero (hcomm k j), ← Matrix.mul_assoc,
        Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hermPauliN_mul_self, add_comm]
    · rw [Matrix.mul_assoc, ih hjt]

private theorem stabProjector_mul_gen {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    (hcomm : ∀ j k, sympInner (g j) (g k) = 0) (j : Fin m) :
    stabProjector g * hermPauliN n (g j) = stabProjector g :=
  stabProjList_mul_gen g hcomm (List.finRange m) (List.mem_finRange j)

private theorem gen_mul_stabProjector {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    (hcomm : ∀ j k, sympInner (g j) (g k) = 0) (j : Fin m) :
    hermPauliN n (g j) * stabProjector g = stabProjector g := by
  rw [← stabProjector_comm_hermPauliN (fun k => hcomm k j), stabProjector_mul_gen hcomm j]

/-- Any Pauli operator anticommuting with at least one generator `g j` vanishes when sandwiched by
`stabProjector g`. -/
theorem stabProjector_sandwich_eq_zero_of_anticomm {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    (hcomm : ∀ j k, sympInner (g j) (g k) = 0) {σ : Fin n → Fin 2 × Fin 2}
    (j : Fin m) (hanti : sympInner (g j) σ = 1) :
    stabProjector g * hermPauliN n σ * stabProjector g = 0 := by
  have hneg : stabProjector g * hermPauliN n σ * stabProjector g =
      -(stabProjector g * hermPauliN n σ * stabProjector g) := by
    calc stabProjector g * hermPauliN n σ * stabProjector g
        = stabProjector g * (hermPauliN n (g j) * hermPauliN n σ) * stabProjector g := by
            rw [← Matrix.mul_assoc, stabProjector_mul_gen hcomm j]
      _ = -(stabProjector g * hermPauliN n σ * (hermPauliN n (g j) * stabProjector g)) := by
            rw [hermPauliN_anticomm_of_sympInner_eq_one hanti]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(stabProjector g * hermPauliN n σ * stabProjector g) := by
            rw [gen_mul_stabProjector hcomm j]
  exact (smul_eq_zero.mp <| show (2 : ℂ) • (stabProjector g * hermPauliN n σ * stabProjector g) = 0
    by rw [two_smul, eq_neg_iff_add_eq_zero.mp hneg]).resolve_left two_ne_zero

private theorem stabElem_zero (g : Fin m → (Fin n → Fin 2 × Fin 2)) :
    stabElem g 0 = 1 := by
  simp only [stabElem, Pi.zero_apply, zero_ne_one, ite_false, List.map_const', List.prod_replicate,
    one_pow]

private theorem stabElem_eq_smul_hermPauliN :
    ∀ {m : ℕ} (g : Fin m → (Fin n → Fin 2 × Fin 2)) (s : Fin m → Fin 2),
      ∃ z : ℂ, ‖z‖ = 1 ∧ stabElem g s = z • hermPauliN n (stabCombo g s)
  | 0, g, s => ⟨1, by simp, by simp [stabElem, stabCombo, hermPauliN_zero]⟩
  | m + 1, g, s => by
    have hsplit : stabElem g s =
        (if s 0 = 1 then hermPauliN n (g 0) else 1) *
          stabElem (g ∘ Fin.succ) (s ∘ Fin.succ) := by
      simp only [stabElem, List.finRange_succ, List.map_cons, List.map_map, List.prod_cons]
      rfl
    have hcombo : stabCombo g s =
        (if s 0 = 1 then g 0 else 0) + stabCombo (g ∘ Fin.succ) (s ∘ Fin.succ) := by
      simp only [stabCombo, Fin.sum_univ_succ, Function.comp_apply]
      congr 1
      funext i
      generalize s 0 = b
      fin_cases b <;> simp
    obtain ⟨z₁, hz₁_norm, hz₁_eq⟩ := stabElem_eq_smul_hermPauliN (g ∘ Fin.succ) (s ∘ Fin.succ)
    rw [hsplit, hz₁_eq, hcombo]
    generalize s 0 = b
    match b with
    | 0 => exact ⟨z₁, hz₁_norm, by simp⟩
    | 1 =>
      obtain ⟨z₂, hz₂_norm, hz₂_eq⟩ :=
        hermPauliN_mul_eq_smul n (g 0) (stabCombo (g ∘ Fin.succ) (s ∘ Fin.succ))
      exact ⟨z₁ * z₂, by rw [norm_mul, hz₁_norm, hz₂_norm, mul_one],
        by simp only [ite_true, Matrix.mul_smul, hz₂_eq, smul_smul]⟩

private theorem stabProjector_eq_sum :
    ∀ {m : ℕ} (g : Fin m → (Fin n → Fin 2 × Fin 2)),
      stabProjector g = ((2 : ℂ) ^ m)⁻¹ • ∑ s : Fin m → Fin 2, stabElem g s
  | 0, g => by
    simp only [stabProjector, stabProjList, List.finRange_zero, List.map_nil, List.prod_nil,
      pow_zero, inv_one, one_smul, Fintype.sum_unique]
    exact ((congrArg (stabElem g) (Subsingleton.elim _ 0)).trans (stabElem_zero g)).symm
  | m + 1, g => by
    have hsplit : stabProjector g =
        (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g 0))) * stabProjector (g ∘ Fin.succ) := by
      simp only [stabProjector, stabProjList, List.finRange_succ, List.map_cons, List.map_map,
        List.prod_cons]
      rfl
    rw [hsplit, stabProjector_eq_sum (g ∘ Fin.succ), Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← mul_inv, ← pow_succ', Matrix.add_mul, Matrix.one_mul, Matrix.mul_sum]
    congr 1
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin 2) _ _ (fun _ => rfl),
      Fintype.sum_prod_type, Fin.sum_univ_two]
    have hcons (b : Fin 2) (s' : Fin m → Fin 2) :
        stabElem g (Fin.cons b s') =
          (if b = 1 then hermPauliN n (g 0) else 1) * stabElem (g ∘ Fin.succ) s' := by
      simp only [stabElem, List.finRange_succ, List.map_cons, List.map_map, List.prod_cons,
        Fin.cons_zero, Function.comp_def, Fin.cons_succ]
    simp [Fin.consEquiv, hcons]

private theorem stabProjector_trace_eq {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    (hindep : ∀ s : Fin m → Fin 2, stabCombo g s = 0 → s = 0) :
    (stabProjector g).trace = ((2 : ℂ) ^ m)⁻¹ * (2 : ℂ) ^ n := by
  rw [stabProjector_eq_sum, trace_smul, trace_sum, smul_eq_mul,
    Finset.sum_eq_single_of_mem (0 : Fin m → Fin 2) (Finset.mem_univ _)]
  · simp [stabElem_zero]
  · intro s _ hs0
    obtain ⟨z, _, hz⟩ := stabElem_eq_smul_hermPauliN g s
    simp [hz, hermPauliN_trace, show stabCombo g s ≠ 0 from fun h0 => hs0 (hindep s h0)]

/-- Exact code dimension for `m ≤ n` commuting independent `n`-qubit stabilizer generators:
`codeDim (stabProjector g) = 2 ^ (n - m)`. -/
theorem stabProjector_codeDim_eq {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    (hcomm : ∀ j k, sympInner (g j) (g k) = 0)
    (hindep : ∀ s : Fin m → Fin 2, stabCombo g s = 0 → s = 0)
    (hmn : m ≤ n) :
    codeDim (stabProjector g) = 2 ^ (n - m) := by
  refine Nat.cast_injective (R := ℂ) ?_
  rw [← (stabProjector_isCodeProjector hcomm).trace_eq_codeDim, stabProjector_trace_eq hindep,
    show (2 : ℂ) ^ n = (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le hmn],
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- If a Pauli label `σ` lies outside the `Fin 2`-span of the stabilizer generators `g`, then
`Tr(hermPauliN n σ * stabProjector g) = 0` (so `hermPauliN n σ` acts nontrivially on the code). -/
theorem stabProjector_trace_mul_eq_zero_of_not_in_span {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    {σ : Fin n → Fin 2 × Fin 2} (hnot : ∀ s : Fin m → Fin 2, stabCombo g s ≠ σ) :
    (hermPauliN n σ * stabProjector g).trace = 0 := by
  rw [stabProjector_eq_sum, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum, smul_eq_mul,
    Finset.sum_eq_zero, mul_zero]
  intro s _
  obtain ⟨z₁, _, hz₁⟩ := stabElem_eq_smul_hermPauliN g s
  obtain ⟨z₂, _, hz₂⟩ := hermPauliN_mul_eq_smul n σ (stabCombo g s)
  have hne : σ + stabCombo g s ≠ 0 := fun h0 => hnot s <| funext fun i => by
    have hi := congrFun h0 i
    have h2 : ∀ a b : Fin 2, a + b = 0 → b = a := by decide
    exact Prod.ext (h2 _ _ (congrArg Prod.fst hi)) (h2 _ _ (congrArg Prod.snd hi))
  simp [hz₁, hz₂, hermPauliN_trace, hne]

/-! ### Weight-1 and weight-2 classification lemmas for fast distance verification -/

private theorem errorSupport_nonempty {n : ℕ} {σ : Fin n → Fin 2 × Fin 2} (hσ : σ ≠ 0) :
    (errorSupport σ).Nonempty := by
  obtain ⟨i, hi⟩ := Decidable.not_forall.mp (mt funext hσ)
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private theorem exists_update_of_errorWeight_lt_two {n : ℕ} {σ : Fin n → Fin 2 × Fin 2}
    (hσ : σ ≠ 0) (hwt : errorWeight σ < 2) :
    ∃ (i : Fin n) (p : Fin 2 × Fin 2),
      p ≠ (0, 0) ∧ σ = Function.update (0 : Fin n → Fin 2 × Fin 2) i p := by
  have hcard : (errorSupport σ).card = 1 := by
    have hpos := Finset.card_pos.mpr (errorSupport_nonempty hσ)
    change (errorSupport σ).card < 2 at hwt
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hpi : σ i ≠ (0, 0) := (Finset.mem_filter.mp (show i ∈ errorSupport σ by simp [hi])).2
  refine ⟨i, σ i, hpi, funext fun j => ?_⟩
  by_cases hji : j = i
  · simp [hji]
  · have hj : j ∉ errorSupport σ := by simp [hi, hji]
    simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [Function.update_of_ne hji, hj]

private theorem exists_update_update_of_errorWeight_lt_three {n : ℕ} {σ : Fin n → Fin 2 × Fin 2}
    (hσ : σ ≠ 0) (hwt : errorWeight σ < 3) :
    ∃ (i j : Fin n) (p q : Fin 2 × Fin 2),
      p ≠ (0, 0) ∧ q ≠ (0, 0) ∧
      σ = Function.update (Function.update (0 : Fin n → Fin 2 × Fin 2) i p) j q := by
  have hpos := Finset.card_pos.mpr (errorSupport_nonempty hσ)
  change (errorSupport σ).card < 3 at hwt
  rcases (by omega : (errorSupport σ).card < 2 ∨ (errorSupport σ).card = 2) with h1 | h2
  · obtain ⟨i, p, hp, rfl⟩ := exists_update_of_errorWeight_lt_two hσ h1
    exact ⟨i, i, p, p, hp, hp, by simp⟩
  · obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp h2
    have hpi : σ i ≠ (0, 0) := (Finset.mem_filter.mp (show i ∈ errorSupport σ by simp [hpair])).2
    have hqj : σ j ≠ (0, 0) := (Finset.mem_filter.mp (show j ∈ errorSupport σ by simp [hpair])).2
    refine ⟨i, j, σ i, σ j, hpi, hqj, funext fun k => ?_⟩
    by_cases hkj : k = j
    · simp [hkj]
    · by_cases hki : k = i
      · simp [hki, hij]
      · have hk : k ∉ errorSupport σ := by simp [hpair, hki, hkj]
        simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        simp [Function.update_of_ne hkj, Function.update_of_ne hki, hk]

end StabilizerProjector

/-! ### Witness 1: The `[[5, 1, 3]]` five-qubit perfect code -/

section FiveQubitCode

/-- Stabilizer generators of the `[[5, 1, 3]]` five-qubit code: `XZZXI`, `IXZZX`, `XIXZZ`,
`ZXIXZ` ([Nielsen and Chuang][NielsenChuang2010]). -/
private def fiveQubitGens : Fin 4 → (Fin 5 → Fin 2 × Fin 2)
  | 0 => ![(1, 0), (0, 1), (0, 1), (1, 0), (0, 0)]
  | 1 => ![(0, 0), (1, 0), (0, 1), (0, 1), (1, 0)]
  | 2 => ![(1, 0), (0, 0), (1, 0), (0, 1), (0, 1)]
  | 3 => ![(0, 1), (1, 0), (0, 0), (1, 0), (0, 1)]

/-- Code projector of the `[[5, 1, 3]]` five-qubit perfect code. -/
noncomputable def fiveQubitProjector : QuditOp 5 2 :=
  stabProjector fiveQubitGens

private theorem fiveQubitGens_comm :
    ∀ j k : Fin 4, sympInner (fiveQubitGens j) (fiveQubitGens k) = 0 := by
  decide

private theorem fiveQubitGens_indep :
    ∀ s : Fin 4 → Fin 2, stabCombo fiveQubitGens s = 0 → s = 0 := by
  decide

private theorem fiveQubitGens_anticomm_wt2 :
    ∀ (i j : Fin 5) (p q : Fin 2 × Fin 2),
      p ≠ (0, 0) → q ≠ (0, 0) →
      ∃ k : Fin 4,
        sympInner (fiveQubitGens k) (Function.update (Function.update 0 i p) j q) = 1 := by
  decide

theorem fiveQubitProjector_isCodeProjector : IsCodeProjector fiveQubitProjector :=
  stabProjector_isCodeProjector fiveQubitGens_comm

theorem fiveQubitProjector_codeDim : codeDim fiveQubitProjector = 2 := by
  unfold fiveQubitProjector
  simpa using stabProjector_codeDim_eq fiveQubitGens_comm fiveQubitGens_indep (by omega)

private theorem fiveQubitProjector_hermPauliN_vanish (σ : Fin 5 → Fin 2 × Fin 2)
    (hσ : σ ≠ 0) (hwt : errorWeight σ < 3) :
    fiveQubitProjector * hermPauliN 5 σ * fiveQubitProjector = 0 := by
  obtain ⟨i, j, p, q, hp, hq, rfl⟩ := exists_update_update_of_errorWeight_lt_three hσ hwt
  obtain ⟨k, hk⟩ := fiveQubitGens_anticomm_wt2 i j p q hp hq
  exact stabProjector_sandwich_eq_zero_of_anticomm fiveQubitGens_comm k hk

theorem fiveQubitProjector_hasDistance : HasDistance fiveQubitProjector 3 :=
  hasDistance_of_hermPauliN_sandwich_eq_zero fiveQubitProjector_isCodeProjector
    (by rw [fiveQubitProjector_codeDim]) fiveQubitProjector_hermPauliN_vanish

theorem fiveQubitProjector_isNonDegenerate : IsNonDegenerate fiveQubitProjector 3 :=
  isNonDegenerate_of_hermPauliN_sandwich_eq_zero fiveQubitProjector_isCodeProjector
    (by rw [fiveQubitProjector_codeDim]) (by omega) fiveQubitProjector_hermPauliN_vanish

/-- The `[[5, 1, 3]]` code saturates `quantum_singleton_bound` with equality. -/
theorem fiveQubitProjector_saturates_singleton :
    codeDim fiveQubitProjector = 2 ^ (5 - 2 * (3 - 1)) := by
  rw [fiveQubitProjector_codeDim]
  norm_num

/-- The `[[5, 1, 3]]` code saturates `quantum_hamming_bound_nondegenerate` with equality. -/
theorem fiveQubitProjector_saturates_hamming :
    codeDim fiveQubitProjector *
      ∑ j ∈ Finset.range ((3 - 1) / 2 + 1), (2 ^ 2 - 1) ^ j * (5).choose j = 2 ^ 5 := by
  rw [fiveQubitProjector_codeDim]
  decide

/-- Single-qubit depolarizing Kraus family on site `i : Fin 5`:
`{(1/2) I, (1/2) X_i, (1/2) Z_i, (1/2) Y_i}`. -/
noncomputable def singleQubitDepolarizingKraus (i : Fin 5) : Fin 2 × Fin 2 → QuditOp 5 2 :=
  fun p => ((2 : ℂ)⁻¹) • oneLocalOp i (hermPauli2 p.fst p.snd)

theorem singleQubitDepolarizingKraus_isCPTP (i : Fin 5) :
    IsCPTP (singleQubitDepolarizingKraus i) := by
  rw [IsCPTP]
  have hterm (p : Fin 2 × Fin 2) :
      (singleQubitDepolarizingKraus i p)ᴴ * singleQubitDepolarizingKraus i p =
        ((4 : ℂ)⁻¹) • (1 : QuditOp 5 2) := by
    simp only [singleQubitDepolarizingKraus, conjTranspose_smul, oneLocalOp_conjTranspose,
      (hermPauli2_isHermitian p.1 p.2).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      oneLocalOp_mul, hermPauli2_mul_self, oneLocalOp_one]
    congr 1
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- Explicit CPTP error recovery on the `[[5, 1, 3]]` code for single-qubit depolarizing noise on
any physical qubit `i`, deduced directly via `knillLaflamme_iff_exists_recovery`. -/
theorem fiveQubitProjector_singleQubit_recovery (i : Fin 5) :
    ExistsRecoveryChannel fiveQubitProjector (singleQubitDepolarizingKraus i) :=
  (knillLaflamme_iff_exists_recovery fiveQubitProjector_isCodeProjector
    (singleQubitDepolarizingKraus_isCPTP i)).mp <|
    fiveQubitProjector_hasDistance.knillLaflamme_of_support_union_lt (fun _ => {i}) _
      (fun p => by
        obtain ⟨A, hA⟩ := oneLocalOp_isSupportedOn i (hermPauli2 p.1 p.2)
        exact ⟨_, by rw [singleQubitDepolarizingKraus, hA, liftOp_smul]⟩)
      (fun _ _ => by simp)

end FiveQubitCode

/-! ### Witness 2: The `[[4, 2, 2]]` four-qubit error-detecting code and Eastin-Knill sharpness -/

section FourQubitCode

private def fourQubitGens : Fin 2 → (Fin 4 → Fin 2 × Fin 2)
  | 0 => ![(1, 0), (1, 0), (1, 0), (1, 0)]
  | 1 => ![(0, 1), (0, 1), (0, 1), (0, 1)]

/-- Code projector of the `[[4, 2, 2]]` four-qubit error-detecting code. -/
noncomputable def fourQubitProjector : QuditOp 4 2 :=
  stabProjector fourQubitGens

private theorem fourQubitGens_comm :
    ∀ j k : Fin 2, sympInner (fourQubitGens j) (fourQubitGens k) = 0 := by
  decide

private theorem fourQubitGens_indep :
    ∀ s : Fin 2 → Fin 2, stabCombo fourQubitGens s = 0 → s = 0 := by
  decide

private theorem fourQubitGens_anticomm_wt1 :
    ∀ (i : Fin 4) (p : Fin 2 × Fin 2),
      p ≠ (0, 0) → ∃ k : Fin 2, sympInner (fourQubitGens k) (Function.update 0 i p) = 1 := by
  decide

theorem fourQubitProjector_isCodeProjector : IsCodeProjector fourQubitProjector :=
  stabProjector_isCodeProjector fourQubitGens_comm

theorem fourQubitProjector_codeDim : codeDim fourQubitProjector = 4 := by
  unfold fourQubitProjector
  simpa using stabProjector_codeDim_eq fourQubitGens_comm fourQubitGens_indep (by omega)

private theorem fourQubitProjector_ne_zero : fourQubitProjector ≠ 0 :=
  fourQubitProjector_isCodeProjector.ne_zero_iff_codeDim_pos.mpr
    (by rw [fourQubitProjector_codeDim]; omega)

theorem fourQubitProjector_hasDistance : HasDistance fourQubitProjector 2 := by
  refine hasDistance_of_hermPauliN_sandwich_eq_zero fourQubitProjector_isCodeProjector
    (by rw [fourQubitProjector_codeDim]; omega) fun σ hσ hwt => ?_
  obtain ⟨i, p, hp, rfl⟩ := exists_update_of_errorWeight_lt_two hσ hwt
  obtain ⟨k, hk⟩ := fourQubitGens_anticomm_wt1 i p hp
  exact stabProjector_sandwich_eq_zero_of_anticomm fourQubitGens_comm k hk

/-- The `[[4, 2, 2]]` code saturates `quantum_singleton_bound` with equality (`4 = 2^(4 - 2)`). -/
theorem fourQubitProjector_saturates_singleton :
    codeDim fourQubitProjector = 2 ^ (4 - 2 * (2 - 1)) := by
  rw [fourQubitProjector_codeDim]
  norm_num

private def fourQubitLogicalXLabel : Fin 4 → Fin 2 × Fin 2 :=
  ![(1, 0), (1, 0), (0, 0), (0, 0)]

private def fourQubitLogicalZLabel : Fin 4 → Fin 2 × Fin 2 :=
  ![(0, 1), (0, 0), (0, 1), (0, 0)]

/-- Discrete transversal logical `X` operator `X ⊗ X ⊗ I ⊗ I` on `[[4, 2, 2]]`. -/
noncomputable def fourQubitLogicalX : QuditOp 4 2 :=
  hermPauliN 4 fourQubitLogicalXLabel

/-- Discrete transversal logical `Z` operator `Z ⊗ I ⊗ Z ⊗ I` on `[[4, 2, 2]]`. -/
noncomputable def fourQubitLogicalZ : QuditOp 4 2 :=
  hermPauliN 4 fourQubitLogicalZLabel

theorem fourQubitLogicalX_mem_unitaryGroup :
    fourQubitLogicalX ∈ unitaryGroup (QuditConfig 4 2) ℂ :=
  hermPauliN_mem_unitaryGroup 4 fourQubitLogicalXLabel

theorem fourQubitLogicalZ_mem_unitaryGroup :
    fourQubitLogicalZ ∈ unitaryGroup (QuditConfig 4 2) ℂ :=
  hermPauliN_mem_unitaryGroup 4 fourQubitLogicalZLabel

theorem fourQubitLogicalX_preserves :
    fourQubitLogicalX * fourQubitProjector = fourQubitProjector * fourQubitLogicalX :=
  (stabProjector_comm_hermPauliN (by decide : ∀ j, sympInner (fourQubitGens j)
    fourQubitLogicalXLabel = 0)).symm

theorem fourQubitLogicalZ_preserves :
    fourQubitLogicalZ * fourQubitProjector = fourQubitProjector * fourQubitLogicalZ :=
  (stabProjector_comm_hermPauliN (by decide : ∀ j, sympInner (fourQubitGens j)
    fourQubitLogicalZLabel = 0)).symm

theorem fourQubitLogicalX_anticomm_logicalZ :
    fourQubitLogicalX * fourQubitLogicalZ = -(fourQubitLogicalZ * fourQubitLogicalX) :=
  hermPauliN_anticomm_of_sympInner_eq_one (by decide)

private theorem not_actsTriviallyOnCode_of_trace_eq_zero {ι : Type*} [Fintype ι]
    {P U : Matrix ι ι ℂ} (hP : IsCodeProjector P) (hP0 : P ≠ 0) (htr : (U * P).trace = 0) :
    ¬ ActsTriviallyOnCode P U := by
  classical
  rintro ⟨z, hz, hUP⟩
  have h1 : z * (codeDim P : ℂ) = 0 := by
    rw [← hP.trace_eq_codeDim, ← smul_eq_mul, ← Matrix.trace_smul, ← hUP, htr]
  exact mul_ne_zero (fun h => by simp [h] at hz)
    (Nat.cast_ne_zero.mpr (hP.ne_zero_iff_codeDim_pos.mp hP0).ne') h1

private theorem fourQubitLogicalX_not_actsTrivially :
    ¬ ActsTriviallyOnCode fourQubitProjector fourQubitLogicalX :=
  not_actsTriviallyOnCode_of_trace_eq_zero fourQubitProjector_isCodeProjector
    fourQubitProjector_ne_zero <| stabProjector_trace_mul_eq_zero_of_not_in_span
      (by decide : ∀ s : Fin 2 → Fin 2, stabCombo fourQubitGens s ≠ fourQubitLogicalXLabel)

private theorem fourQubitLogicalZ_not_actsTrivially :
    ¬ ActsTriviallyOnCode fourQubitProjector fourQubitLogicalZ :=
  not_actsTriviallyOnCode_of_trace_eq_zero fourQubitProjector_isCodeProjector
    fourQubitProjector_ne_zero <| stabProjector_trace_mul_eq_zero_of_not_in_span
      (by decide : ∀ s : Fin 2 → Fin 2, stabCombo fourQubitGens s ≠ fourQubitLogicalZLabel)

/-- **Eastin-Knill sharpness**: the discrete transversal logical `X` on `[[4, 2, 2]]` lies outside
the connected transversal subgroup `Subgroup.closure (connectedTransversalSet fourQubitProjector)`.
-/
theorem fourQubitLogicalX_not_mem_connectedTransversalSubgroup :
    (⟨fourQubitLogicalX, fourQubitLogicalX_mem_unitaryGroup⟩ :
      unitaryGroup (QuditConfig 4 2) ℂ) ∉
      Subgroup.closure (connectedTransversalSet fourQubitProjector) :=
  fun hmem => fourQubitLogicalX_not_actsTrivially
    (eastin_knill_connected_subgroup_trivial_projective
      fourQubitProjector_hasDistance (by omega) hmem)

/-- **Eastin-Knill sharpness**: the discrete transversal logical `Z` on `[[4, 2, 2]]` lies outside
the connected transversal subgroup `Subgroup.closure (connectedTransversalSet fourQubitProjector)`.
-/
theorem fourQubitLogicalZ_not_mem_connectedTransversalSubgroup :
    (⟨fourQubitLogicalZ, fourQubitLogicalZ_mem_unitaryGroup⟩ :
      unitaryGroup (QuditConfig 4 2) ℂ) ∉
      Subgroup.closure (connectedTransversalSet fourQubitProjector) :=
  fun hmem => fourQubitLogicalZ_not_actsTrivially
    (eastin_knill_connected_subgroup_trivial_projective
      fourQubitProjector_hasDistance (by omega) hmem)

end FourQubitCode

/-! ### Witness 3: The `[[7, 1, 3]]` Steane CSS code -/

section SteaneCode

private def steaneGens : Fin 6 → (Fin 7 → Fin 2 × Fin 2)
  | 0 => ![(1, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0)]
  | 1 => ![(0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (1, 0)]
  | 2 => ![(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)]
  | 3 => ![(0, 1), (0, 0), (0, 1), (0, 0), (0, 1), (0, 0), (0, 1)]
  | 4 => ![(0, 0), (0, 1), (0, 1), (0, 0), (0, 0), (0, 1), (0, 1)]
  | 5 => ![(0, 0), (0, 0), (0, 0), (0, 1), (0, 1), (0, 1), (0, 1)]

/-- Code projector of the `[[7, 1, 3]]` Steane CSS code. -/
noncomputable def steaneProjector : QuditOp 7 2 :=
  stabProjector steaneGens

private theorem steaneGens_comm :
    ∀ j k : Fin 6, sympInner (steaneGens j) (steaneGens k) = 0 := by
  decide

private theorem steaneGens_indep :
    ∀ s : Fin 6 → Fin 2, stabCombo steaneGens s = 0 → s = 0 := by
  decide

private theorem steaneGens_anticomm_wt2 :
    ∀ (i j : Fin 7) (p q : Fin 2 × Fin 2),
      p ≠ (0, 0) → q ≠ (0, 0) →
      ∃ k : Fin 6,
        sympInner (steaneGens k) (Function.update (Function.update 0 i p) j q) = 1 := by
  decide

theorem steaneProjector_isCodeProjector : IsCodeProjector steaneProjector :=
  stabProjector_isCodeProjector steaneGens_comm

theorem steaneProjector_codeDim : codeDim steaneProjector = 2 := by
  unfold steaneProjector
  simpa using stabProjector_codeDim_eq steaneGens_comm steaneGens_indep (by omega)

private theorem steaneProjector_hermPauliN_vanish (σ : Fin 7 → Fin 2 × Fin 2)
    (hσ : σ ≠ 0) (hwt : errorWeight σ < 3) :
    steaneProjector * hermPauliN 7 σ * steaneProjector = 0 := by
  obtain ⟨i, j, p, q, hp, hq, rfl⟩ := exists_update_update_of_errorWeight_lt_three hσ hwt
  obtain ⟨k, hk⟩ := steaneGens_anticomm_wt2 i j p q hp hq
  exact stabProjector_sandwich_eq_zero_of_anticomm steaneGens_comm k hk

theorem steaneProjector_hasDistance : HasDistance steaneProjector 3 :=
  hasDistance_of_hermPauliN_sandwich_eq_zero steaneProjector_isCodeProjector
    (by rw [steaneProjector_codeDim]) steaneProjector_hermPauliN_vanish

theorem steaneProjector_isNonDegenerate : IsNonDegenerate steaneProjector 3 :=
  isNonDegenerate_of_hermPauliN_sandwich_eq_zero steaneProjector_isCodeProjector
    (by rw [steaneProjector_codeDim]) (by omega) steaneProjector_hermPauliN_vanish

/-- Non-vacuity on a non-perfect CSS code: `[[7, 1, 3]]` satisfies both the Quantum Singleton bound
(`2 < 2^(7 - 4) = 8`) and the non-degenerate Quantum Hamming bound (`2 * 22 = 44 < 2^7 = 128`)
strictly. -/
theorem steaneProjector_singleton_and_hamming_strict :
    codeDim steaneProjector < 2 ^ (7 - 2 * (3 - 1)) ∧
    codeDim steaneProjector *
      ∑ j ∈ Finset.range ((3 - 1) / 2 + 1), (2 ^ 2 - 1) ^ j * (7).choose j < 2 ^ 7 := by
  rw [steaneProjector_codeDim]
  decide

end SteaneCode

end Cslib.Quantum.ErrorCorrection
