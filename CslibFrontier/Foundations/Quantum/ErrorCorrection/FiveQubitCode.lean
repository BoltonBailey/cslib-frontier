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
import Mathlib.Data.Fin.Tuple.Basic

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

private theorem hermPauli2_zero_zero : hermPauli2 0 0 = 1 := by
  simp only [hermPauli2, zero_ne_one, and_self, ite_false, weylHeisenberg_zero_zero]

private theorem hermPauli2_one_zero : hermPauli2 1 0 = !![(0 : ℂ), 1; 1, 0] := by
  simp only [hermPauli2, zero_ne_one, and_false, ite_false, weylHeisenberg_q2_one_zero]

private theorem hermPauli2_zero_one : hermPauli2 0 1 = !![(1 : ℂ), 0; 0, -1] := by
  simp only [hermPauli2, zero_ne_one, false_and, ite_false, weylHeisenberg_q2_zero_one]

private theorem hermPauli2_one_one : hermPauli2 1 1 = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  simp only [hermPauli2, and_self, ite_true, weylHeisenberg_q2_one_one]
  ext x y
  fin_cases x <;> fin_cases y <;> simp

private theorem hermPauli2_isHermitian (a b : Fin 2) : (hermPauli2 a b).IsHermitian := by
  rw [IsHermitian]
  ext x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    simp [hermPauli2_zero_zero, hermPauli2_zero_one, hermPauli2_one_zero, hermPauli2_one_one]

private theorem hermPauli2_mul_self (a b : Fin 2) : hermPauli2 a b * hermPauli2 a b = 1 := by
  match a, b with
  | 0, 0 => rw [hermPauli2_zero_zero, Matrix.one_mul]
  | 0, 1 => rw [hermPauli2_zero_one]; ext x y; fin_cases x <;> fin_cases y <;> simp
  | 1, 0 => rw [hermPauli2_one_zero]; ext x y; fin_cases x <;> fin_cases y <;> simp
  | 1, 1 =>
    rw [hermPauli2_one_one]
    ext x y
    fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem hermPauli2_mem_unitaryGroup (a b : Fin 2) :
    hermPauli2 a b ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, (hermPauli2_isHermitian a b).eq]
  exact hermPauli2_mul_self a b

private theorem hermPauli2_trace (a b : Fin 2) :
    (hermPauli2 a b).trace = if a = 0 ∧ b = 0 then 2 else 0 := by
  match a, b with
  | 0, 0 => rw [hermPauli2_zero_zero]; norm_num [Matrix.trace, Fin.sum_univ_two]
  | 0, 1 => rw [hermPauli2_zero_one]; simp [Matrix.trace, Fin.sum_univ_two]
  | 1, 0 => rw [hermPauli2_one_zero]; simp [Matrix.trace, Fin.sum_univ_two]
  | 1, 1 => rw [hermPauli2_one_one]; simp [Matrix.trace, Fin.sum_univ_two]

private theorem hermPauli2_comm_or_anticomm (a₁ b₁ a₂ b₂ : Fin 2) :
    hermPauli2 a₁ b₁ * hermPauli2 a₂ b₂ =
      (if b₁ * a₂ + a₁ * b₂ = 0 then (1 : ℂ) else -1) • (hermPauli2 a₂ b₂ * hermPauli2 a₁ b₁) := by
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    ext x y <;>
    fin_cases x <;> fin_cases y <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hermPauli2_zero_zero, hermPauli2_one_zero,
      hermPauli2_zero_one, hermPauli2_one_one]

private theorem hermPauli2_eq_phase_smul (a b : Fin 2) :
    hermPauli2 a b = (if a = 1 ∧ b = 1 then Complex.I else 1) • weylHeisenberg 2 a b := by
  unfold hermPauli2
  split_ifs <;> simp

private theorem hermPauli2_mul_eq_smul (a₁ b₁ a₂ b₂ : Fin 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      hermPauli2 a₁ b₁ * hermPauli2 a₂ b₂ = z • hermPauli2 (a₁ + a₂) (b₁ + b₂) := by
  let p : Fin 2 → Fin 2 → ℂ := fun a b => if a = 1 ∧ b = 1 then Complex.I else 1
  have hp_norm : ∀ a b, ‖p a b‖ = 1 := fun a b => by
    simp only [p]; split_ifs <;> simp
  have hp_star : ∀ a b, star (p a b) * p a b = 1 := fun a b => by
    simp only [p]; split_ifs <;> simp
  let e : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((b₁.val : ℂ) * (a₂.val : ℂ)) / (2 : ℂ))
  have he_norm : ‖e‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I * ((b₁.val : ℂ) * (a₂.val : ℂ)) / (2 : ℂ) =
        (((Real.pi * (b₁.val : ℝ) * (a₂.val : ℝ) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    dsimp only [e]
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  refine ⟨p a₁ b₁ * p a₂ b₂ * e * star (p (a₁ + a₂) (b₁ + b₂)), ?_, ?_⟩
  · simp only [norm_mul, norm_star, hp_norm, he_norm, mul_one]
  · rw [hermPauli2_eq_phase_smul a₁ b₁, hermPauli2_eq_phase_smul a₂ b₂,
      hermPauli2_eq_phase_smul (a₁ + a₂) (b₁ + b₂), Matrix.smul_mul, Matrix.mul_smul,
      weylHeisenberg_mul, smul_smul, smul_smul, smul_smul]
    congr 1
    have h2 : ((2 : ℕ) : ℂ) = (2 : ℂ) := by norm_num
    rw [h2]
    change (p a₁ b₁ * p a₂ b₂) * e =
      p a₁ b₁ * p a₂ b₂ * e * star (p (a₁ + a₂) (b₁ + b₂)) * p (a₁ + a₂) (b₁ + b₂)
    rw [mul_assoc (p a₁ b₁ * p a₂ b₂ * e), hp_star, mul_one]

private theorem sum_hermPauli2_mul_entry (a b c d : Fin 2) :
    ∑ p : Fin 2 × Fin 2, hermPauli2 p.fst p.snd a b * hermPauli2 p.fst p.snd c d =
      if c = b ∧ d = a then (2 : ℂ) else 0 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hermPauli2_zero_zero, hermPauli2_zero_one, hermPauli2_one_zero, hermPauli2_one_one]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> norm_num

/-- Multi-qubit Hermitian Pauli operator `⨂_{i : Fin n} hermPauli2 (σ i).fst (σ i).snd`. -/
@[expose] noncomputable def hermPauliN (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) : QuditOp n 2 :=
  transversalMatrix fun i => hermPauli2 (σ i).fst (σ i).snd

/-- Symplectic inner product modulo 2 on `n`-qubit Pauli labels. -/
@[expose] def sympInner {n : ℕ} (σ τ : Fin n → Fin 2 × Fin 2) : Fin 2 :=
  ∑ i : Fin n, ((σ i).snd * (τ i).fst + (σ i).fst * (τ i).snd)

private theorem hermPauliN_isHermitian (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    (hermPauliN n σ).IsHermitian := by
  rw [IsHermitian, hermPauliN, transversalMatrix_conjTranspose]
  congr 1
  funext i
  exact (hermPauli2_isHermitian (σ i).fst (σ i).snd).eq

private theorem hermPauliN_mul_self (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    hermPauliN n σ * hermPauliN n σ = 1 := by
  rw [hermPauliN, transversalMatrix_mul]
  have h1 : (fun i => hermPauli2 (σ i).fst (σ i).snd * hermPauli2 (σ i).fst (σ i).snd) =
      fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun i => hermPauli2_mul_self (σ i).fst (σ i).snd
  rw [h1, transversalMatrix_one]

private theorem hermPauliN_mem_unitaryGroup (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    hermPauliN n σ ∈ unitaryGroup (QuditConfig n 2) ℂ :=
  transversalMatrix_mem_unitaryGroup fun i => hermPauli2_mem_unitaryGroup (σ i).fst (σ i).snd

private theorem hermPauliN_zero (n : ℕ) : hermPauliN n 0 = 1 := by
  rw [hermPauliN]
  have h1 : (fun i : Fin n => hermPauli2 ((0 : Fin n → Fin 2 × Fin 2) i).fst
      ((0 : Fin n → Fin 2 × Fin 2) i).snd) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun _ => hermPauli2_zero_zero
  rw [h1, transversalMatrix_one]

private theorem trace_transversalMatrix {n q : ℕ} (W : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (transversalMatrix W).trace = ∏ i : Fin n, (W i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, transversalMatrix]
  exact (Fintype.prod_sum fun i a => W i a a).symm

private theorem hermPauliN_trace (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    (hermPauliN n σ).trace = if σ = 0 then (2 ^ n : ℂ) else 0 := by
  rw [hermPauliN, trace_transversalMatrix]
  simp_rw [hermPauli2_trace]
  by_cases hσ : σ = 0
  · subst hσ
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hσ, ite_false]
    have hex : ∃ i : Fin n, σ i ≠ (0, 0) := by
      by_contra h
      push Not at h
      exact hσ (funext h)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hnot : ¬ ((σ i).fst = 0 ∧ (σ i).snd = 0) := fun ⟨h1, h2⟩ =>
      hi (Prod.ext h1 h2)
    simp only [hnot, ite_false]

private theorem hermPauliN_eq_smul_weylHeisenbergN (n : ℕ) (σ : Fin n → Fin 2 × Fin 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ hermPauliN n σ = z • weylHeisenbergN n 2 σ := by
  let p : Fin n → ℂ := fun i => if (σ i).fst = 1 ∧ (σ i).snd = 1 then Complex.I else 1
  refine ⟨∏ i : Fin n, p i, ?_, ?_⟩
  · rw [norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [p]; split_ifs <;> simp
  · ext x y
    simp only [hermPauliN, weylHeisenbergN, transversalMatrix, Matrix.smul_apply, smul_eq_mul,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hermPauli2_eq_phase_smul]
    rfl

private theorem hermPauliN_mul_eq_smul (n : ℕ) (σ τ : Fin n → Fin 2 × Fin 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ hermPauliN n σ * hermPauliN n τ = z • hermPauliN n (σ + τ) := by
  have hsingle : ∀ i : Fin n, ∃ zi : ℂ, ‖zi‖ = 1 ∧
      hermPauli2 (σ i).fst (σ i).snd * hermPauli2 (τ i).fst (τ i).snd =
        zi • hermPauli2 ((σ + τ) i).fst ((σ + τ) i).snd :=
    fun i => hermPauli2_mul_eq_smul (σ i).fst (σ i).snd (τ i).fst (τ i).snd
  choose zi hzi_norm hzi_eq using hsingle
  refine ⟨∏ i : Fin n, zi i, ?_, ?_⟩
  · rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => hzi_norm i
  · rw [hermPauliN, hermPauliN, hermPauliN, transversalMatrix_mul]
    ext x y
    simp only [transversalMatrix, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hzi_eq i]
    rfl

private theorem prod_sign_fin2 {α : Type*} (s : Finset α) (f : α → Fin 2) :
    ∏ i ∈ s, (if f i = 0 then (1 : ℂ) else -1) = if ∑ i ∈ s, f i = 0 then (1 : ℂ) else -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    generalize hf : f a = u
    generalize hs : ∑ i ∈ s, f i = v
    fin_cases u <;> fin_cases v <;> simp

private theorem hermPauliN_comm_or_anticomm (n : ℕ) (σ τ : Fin n → Fin 2 × Fin 2) :
    hermPauliN n σ * hermPauliN n τ =
      (if sympInner σ τ = 0 then (1 : ℂ) else -1) • (hermPauliN n τ * hermPauliN n σ) := by
  rw [hermPauliN, hermPauliN, transversalMatrix_mul, transversalMatrix_mul]
  have hsign : (if sympInner σ τ = 0 then (1 : ℂ) else -1) =
      ∏ i : Fin n,
        (if (σ i).snd * (τ i).fst + (σ i).fst * (τ i).snd = 0 then (1 : ℂ) else -1) :=
    (prod_sign_fin2 Finset.univ fun i => (σ i).snd * (τ i).fst + (σ i).fst * (τ i).snd).symm
  rw [hsign]
  ext x y
  simp only [transversalMatrix, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hermPauli2_comm_or_anticomm]
  rfl

private theorem hermPauliN_comm_of_sympInner_eq_zero {n : ℕ} {σ τ : Fin n → Fin 2 × Fin 2}
    (h : sympInner σ τ = 0) :
    hermPauliN n σ * hermPauliN n τ = hermPauliN n τ * hermPauliN n σ := by
  rw [hermPauliN_comm_or_anticomm, h]
  simp

private theorem hermPauliN_anticomm_of_sympInner_eq_one {n : ℕ} {σ τ : Fin n → Fin 2 × Fin 2}
    (h : sympInner σ τ = 1) :
    hermPauliN n σ * hermPauliN n τ = -(hermPauliN n τ * hermPauliN n σ) := by
  rw [hermPauliN_comm_or_anticomm, h]
  simp

private def extendPauliLabel {n : ℕ} (S : Finset (Fin n)) (α : S → Fin 2 × Fin 2) :
    Fin n → Fin 2 × Fin 2 :=
  fun i => if h : i ∈ S then α ⟨i, h⟩ else (0, 0)

private noncomputable def subPauli {n : ℕ} (S : Finset (Fin n)) (α : S → Fin 2 × Fin 2) :
    Matrix (S → Fin 2) (S → Fin 2) ℂ :=
  fun u v => ∏ i : S, hermPauli2 (α i).fst (α i).snd (u i) (v i)

private theorem liftOp_subPauli {n : ℕ} (S : Finset (Fin n)) (α : S → Fin 2 × Fin 2) :
    liftOp S (subPauli S α) = hermPauliN n (extendPauliLabel S α) := by
  ext x y
  rw [liftOp_apply, hermPauliN, transversalMatrix]
  have hsplit :
      ∏ i : Fin n,
        hermPauli2 (extendPauliLabel S α i).fst (extendPauliLabel S α i).snd (x i) (y i) =
      (∏ i ∈ S,
        hermPauli2 (extendPauliLabel S α i).fst (extendPauliLabel S α i).snd (x i) (y i)) *
      (∏ i ∈ Sᶜ,
        hermPauli2 (extendPauliLabel S α i).fst (extendPauliLabel S α i).snd (x i) (y i)) :=
    (Finset.prod_mul_prod_compl S _).symm
  rw [hsplit]
  have hout_eq : ∀ i ∈ Sᶜ,
      hermPauli2 (extendPauliLabel S α i).fst (extendPauliLabel S α i).snd (x i) (y i) =
        if x i = y i then 1 else 0 := by
    intro i hi
    have hni : i ∉ S := Finset.mem_compl.mp hi
    simp only [extendPauliLabel, hni, dite_false, hermPauli2_zero_zero, Matrix.one_apply]
  rw [Finset.prod_congr rfl hout_eq]
  split_ifs with hout
  · have h1 : ∏ i ∈ Sᶜ, (if x i = y i then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hout i (Finset.mem_compl.mp hi)]
    rw [h1, mul_one, ← Finset.prod_attach S]
    simp only [subPauli]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [extendPauliLabel, i.property, dite_true]
  · push Not at hout
    obtain ⟨i, hi, hne⟩ := hout
    have h0 : ∏ j ∈ Sᶜ, (if x j = y j then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by simp [hne])
    rw [h0, mul_zero]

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
    rw [hswap]
    have hinner : ∀ w w' : S → Fin 2,
        ∑ α : S → Fin 2 × Fin 2, subPauli S α w w' * subPauli S α u v =
          if u = w' ∧ v = w then (2 : ℂ) ^ S.card else 0 := by
      intro w w'
      have hfactor :
          ∑ α : S → Fin 2 × Fin 2, subPauli S α w w' * subPauli S α u v =
          ∏ i : S, ∑ p : Fin 2 × Fin 2,
            hermPauli2 p.fst p.snd (w i) (w' i) * hermPauli2 p.fst p.snd (u i) (v i) := by
        simp only [subPauli]
        calc ∑ α : S → Fin 2 × Fin 2,
              (∏ i : S, hermPauli2 (α i).fst (α i).snd (w i) (w' i)) *
                (∏ i : S, hermPauli2 (α i).fst (α i).snd (u i) (v i))
            = ∑ α : S → Fin 2 × Fin 2, ∏ i : S,
                (hermPauli2 (α i).fst (α i).snd (w i) (w' i) *
                  hermPauli2 (α i).fst (α i).snd (u i) (v i)) :=
              Finset.sum_congr rfl fun α _ => (Finset.prod_mul_distrib).symm
          _ = ∏ i : S, ∑ p : Fin 2 × Fin 2,
                hermPauli2 p.fst p.snd (w i) (w' i) * hermPauli2 p.fst p.snd (u i) (v i) :=
              (Fintype.prod_sum fun (i : S) (p : Fin 2 × Fin 2) =>
                hermPauli2 p.fst p.snd (w i) (w' i) * hermPauli2 p.fst p.snd (u i) (v i)).symm
      rw [hfactor]
      simp_rw [sum_hermPauli2_mul_entry]
      by_cases hcond : u = w' ∧ v = w
      · rcases hcond with ⟨rfl, rfl⟩
        simp [Finset.prod_const]
      · simp only [hcond, ite_false]
        have hex : ∃ i : S, ¬ (u i = w' i ∧ v i = w i) := by
          by_contra h
          push Not at h
          exact hcond ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp_rw [hinner]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · simp only [and_self, ite_true]
        have hne : ((2 : ℂ) ^ S.card) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [← mul_assoc, mul_comm ((2 : ℂ) ^ S.card)⁻¹ (A u v), mul_assoc,
          inv_mul_cancel₀ hne, mul_one]
      · intro w' _ hw'u; simp [Ne.symm hw'u]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    · intro w _ hwv
      refine Finset.sum_eq_zero fun w' _ => ?_
      simp [Ne.symm hwv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  refine ⟨fun α => ((2 : ℂ) ^ S.card)⁻¹ * (subPauli S α * A).trace, ?_⟩
  conv_lhs => rw [hA]
  rw [liftOp_smul]
  have hlift_sum : ∀ (t : Finset (S → Fin 2 × Fin 2))
      (f : (S → Fin 2 × Fin 2) → Matrix (S → Fin 2) (S → Fin 2) ℂ),
      liftOp S (∑ α ∈ t, f α) = ∑ α ∈ t, liftOp S (f α) := by
    intro t f
    induction t using Finset.induction_on with
    | empty =>
      ext x y
      simp only [Finset.sum_empty, liftOp_apply, Matrix.zero_apply, ite_self]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, liftOp_add, ih]
  rw [hlift_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [liftOp_smul, liftOp_subPauli, smul_smul]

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
  rw [hA, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single (0 : S → Fin 2 × Fin 2)]
  · have h0 : extendPauliLabel S 0 = 0 := by
      funext i
      simp only [extendPauliLabel, Pi.zero_apply]
      split_ifs <;> rfl
    rw [h0, hermPauliN_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.idempotent]
  · intro α _ hα0
    have hext_ne : extendPauliLabel S α ≠ 0 := by
      intro h0
      apply hα0
      funext i
      have hi := congrFun h0 i.val
      simpa only [extendPauliLabel, i.property, dite_true, Pi.zero_apply] using hi
    have hsupp : errorSupport (extendPauliLabel S α) ⊆ S := by
      intro i hi
      simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hni
      apply hi
      simp only [extendPauliLabel, hni, dite_false]
    have hwt : errorWeight (extendPauliLabel S α) < d :=
      lt_of_le_of_lt (Finset.card_le_card hsupp) hS
    rw [Matrix.mul_smul, Matrix.smul_mul, hvan _ hext_ne hwt, smul_zero]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **Pauli vanishing criterion for non-degeneracy**: if `2 ≤ codeDim P`, `1 ≤ d`, and every
nontrivial Hermitian Pauli of weight `< d` satisfies `P * E * P = 0`, then `P` is non-degenerate
with distance at least `d`. -/
theorem isNonDegenerate_of_hermPauliN_sandwich_eq_zero {n d : ℕ} {P : QuditOp n 2}
    (hP : IsCodeProjector P) (hdim : 2 ≤ codeDim P) (hd1 : 1 ≤ d)
    (hvan : ∀ σ : Fin n → Fin 2 × Fin 2, σ ≠ 0 → errorWeight σ < d → P * hermPauliN n σ * P = 0) :
    IsNonDegenerate P d := by
  refine isNonDegenerate_of_orthogonal (hasDistance_of_hermPauliN_sandwich_eq_zero hP hdim hvan) ?_
  intro σ τ hσ hτ
  by_cases hστ : σ = τ
  · subst hστ
    simp only [ite_true, one_smul]
    have hUU : (weylHeisenbergN n 2 σ)ᴴ * weylHeisenbergN n 2 σ = 1 := by
      simpa only [star_eq_conjTranspose] using
        mem_unitaryGroup_iff'.mp (weylHeisenbergN_mem_unitaryGroup n 2 σ)
    rw [Matrix.mul_assoc P (weylHeisenbergN n 2 σ)ᴴ, hUU, Matrix.mul_one, hP.idempotent]
  · simp only [hστ, ite_false, zero_smul]
    obtain ⟨z₁, _, hprod⟩ := weylHeisenbergN_conjTranspose_mul (q := 2) σ τ
    let δ : Fin n → Fin 2 × Fin 2 := fun i => ((τ i).fst - (σ i).fst, (τ i).snd - (σ i).snd)
    have hδ_ne : δ ≠ 0 := by
      intro h0
      apply hστ
      funext i
      have hi := congrFun h0 i
      simp only [δ, Pi.zero_apply, Prod.mk_eq_zero, sub_eq_zero] at hi
      exact Prod.ext hi.1.symm hi.2.symm
    have hδ_supp : errorSupport δ ⊆ errorSupport σ ∪ errorSupport τ := by
      intro i hi
      simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hi ⊢
      by_contra hboth
      push Not at hboth
      apply hi
      simp only [δ, hboth.1, hboth.2, sub_self]
    have hδ_wt : errorWeight δ < d := by
      finset_card [errorWeight]
    obtain ⟨z₂, hz₂_norm, hz₂_eq⟩ := hermPauliN_eq_smul_weylHeisenbergN n δ
    have hzz : star z₂ * z₂ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hz₂_norm]; norm_num
    have hweyl_eq : weylHeisenbergN n 2 δ = star z₂ • hermPauliN n δ := by
      rw [hz₂_eq, smul_smul, hzz, one_smul]
    calc P * (weylHeisenbergN n 2 σ)ᴴ * weylHeisenbergN n 2 τ * P
        = P * ((weylHeisenbergN n 2 σ)ᴴ * weylHeisenbergN n 2 τ) * P := by
            simp only [Matrix.mul_assoc]
      _ = P * (z₁ • weylHeisenbergN n 2 δ) * P := by rw [hprod]
      _ = (z₁ * star z₂) • (P * hermPauliN n δ * P) := by
            rw [hweyl_eq, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
              smul_smul]
      _ = 0 := by rw [hvan δ hδ_ne hδ_wt, smul_zero]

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
    have ha : hermPauliN n (g a) * A = A * hermPauliN n (g a) := hA a (List.mem_cons_self ..)
    have ht : stabProjList g t * A = A * stabProjList g t :=
      ih fun j hj => hA j (List.mem_cons_of_mem a hj)
    have hfac : (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * A =
        A * (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, ha]
    change (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t * A =
      A * ((((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t)
    calc (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t * A
        = (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * (A * stabProjList g t) := by
            rw [Matrix.mul_assoc, ht]
      _ = (A * (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a)))) * stabProjList g t := by
            rw [← Matrix.mul_assoc, hfac]
      _ = A * ((((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t) := by
            rw [Matrix.mul_assoc]

private theorem stabProjector_comm_hermPauliN {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    {σ : Fin n → Fin 2 × Fin 2} (h : ∀ j : Fin m, sympInner (g j) σ = 0) :
    stabProjector g * hermPauliN n σ = hermPauliN n σ * stabProjector g :=
  stabProjList_comm_of_comm g (List.finRange m) fun j _ =>
    hermPauliN_comm_of_sympInner_eq_zero (h j)

private theorem stabProjList_isCodeProjector (g : Fin m → (Fin n → Fin 2 × Fin 2))
    (hcomm : ∀ j k, sympInner (g j) (g k) = 0) (l : List (Fin m)) :
    IsCodeProjector (stabProjList g l) := by
  induction l with
  | nil =>
    exact ⟨by simp [stabProjList, IsHermitian], by simp [stabProjList]⟩
  | cons a t ih =>
    have hfac : IsCodeProjector (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) :=
      IsCodeProjector.of_hermitian_involution (hermPauliN_isHermitian n (g a))
        (hermPauliN_mul_self n (g a))
    have hcomm_at : (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) * stabProjList g t =
        stabProjList g t * (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g a))) := by
      have hga : stabProjList g t * hermPauliN n (g a) =
          hermPauliN n (g a) * stabProjList g t :=
        stabProjList_comm_of_comm g t fun j _ => hermPauliN_comm_of_sympInner_eq_zero (hcomm j a)
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hga]
    exact hfac.mul_of_commute ih hcomm_at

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
    · have hcomm_t : stabProjList g t * hermPauliN n (g j) =
          hermPauliN n (g j) * stabProjList g t :=
        stabProjList_comm_of_comm g t fun k _ => hermPauliN_comm_of_sympInner_eq_zero (hcomm k j)
      have habsorb : (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g j))) * hermPauliN n (g j) =
          ((2 : ℂ)⁻¹) • (1 + hermPauliN n (g j)) := by
        rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hermPauliN_mul_self, add_comm]
      rw [Matrix.mul_assoc, hcomm_t, ← Matrix.mul_assoc, habsorb]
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
  let P := stabProjector g
  let G := hermPauliN n (g j)
  let E := hermPauliN n σ
  have hneg : P * E * P = -(P * E * P) := by
    calc P * E * P = (P * G) * E * P := by rw [stabProjector_mul_gen hcomm j]
      _ = P * (G * E) * P := by simp only [Matrix.mul_assoc]
      _ = P * (-(E * G)) * P := by rw [hermPauliN_anticomm_of_sympInner_eq_one hanti]
      _ = -(P * E * (G * P)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(P * E * P) := by rw [gen_mul_stabProjector hcomm j]
  ext x y
  have hxy := congrFun (congrFun hneg x) y
  simp only [Matrix.neg_apply, Matrix.zero_apply] at hxy ⊢
  linear_combination (2 : ℂ)⁻¹ * hxy

private theorem stabElem_zero (g : Fin m → (Fin n → Fin 2 × Fin 2)) :
    stabElem g 0 = 1 := by
  simp only [stabElem, Pi.zero_apply, zero_ne_one, ite_false]
  induction (List.finRange m) with
  | nil => rfl
  | cons _ _ _ => simp

private theorem stabElem_eq_smul_hermPauliN :
    ∀ {m : ℕ} (g : Fin m → (Fin n → Fin 2 × Fin 2)) (s : Fin m → Fin 2),
      ∃ z : ℂ, ‖z‖ = 1 ∧ stabElem g s = z • hermPauliN n (stabCombo g s)
  | 0, g, s => by
    refine ⟨1, by simp, ?_⟩
    simp only [stabElem, List.finRange_zero, List.map_nil, List.prod_nil, stabCombo,
      Finset.univ_eq_empty, Finset.sum_empty, hermPauliN_zero, one_smul]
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
      generalize hs0 : s 0 = b
      match b with
      | 0 => simp
      | 1 => simp
    obtain ⟨z₁, hz₁_norm, hz₁_eq⟩ := stabElem_eq_smul_hermPauliN (g ∘ Fin.succ) (s ∘ Fin.succ)
    rw [hsplit, hz₁_eq, hcombo]
    generalize hs0 : s 0 = b
    match b with
    | 0 =>
      refine ⟨z₁, hz₁_norm, ?_⟩
      simp
    | 1 =>
      obtain ⟨z₂, hz₂_norm, hz₂_eq⟩ :=
        hermPauliN_mul_eq_smul n (g 0) (stabCombo (g ∘ Fin.succ) (s ∘ Fin.succ))
      refine ⟨z₁ * z₂, by rw [norm_mul, hz₁_norm, hz₂_norm, mul_one], ?_⟩
      simp only [ite_true, Matrix.mul_smul, hz₂_eq, smul_smul]

private theorem stabProjector_eq_sum :
    ∀ {m : ℕ} (g : Fin m → (Fin n → Fin 2 × Fin 2)),
      stabProjector g = ((2 : ℂ) ^ m)⁻¹ • ∑ s : Fin m → Fin 2, stabElem g s
  | 0, g => by
    simp only [stabProjector, stabProjList, List.finRange_zero, List.map_nil, List.prod_nil,
      pow_zero, inv_one, one_smul]
    rw [Finset.sum_eq_single (0 : Fin 0 → Fin 2)]
    · exact (stabElem_zero g).symm
    · intro s _ hs; exact absurd (Subsingleton.elim s 0) hs
    · intro h0; exact absurd (Finset.mem_univ _) h0
  | m + 1, g => by
    have hsplit : stabProjector g =
        (((2 : ℂ)⁻¹) • (1 + hermPauliN n (g 0))) * stabProjector (g ∘ Fin.succ) := by
      simp only [stabProjector, stabProjList, List.finRange_succ, List.map_cons, List.map_map,
        List.prod_cons]
      rfl
    rw [hsplit, stabProjector_eq_sum (g ∘ Fin.succ)]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_sum]
    have hinv : (2 : ℂ)⁻¹ * ((2 : ℂ) ^ m)⁻¹ = ((2 : ℂ) ^ (m + 1))⁻¹ := by
      rw [pow_succ', mul_inv]
    rw [hinv]
    congr 1
    let e : (Fin 2 × (Fin m → Fin 2)) ≃ (Fin (m + 1) → Fin 2) :=
      (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2))
    rw [← Fintype.sum_equiv e (fun p => stabElem g (e p)) (fun s => stabElem g s) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1
    · refine Finset.sum_congr rfl fun s' _ => ?_
      have he0 : stabElem g (e (0, s')) = stabElem (g ∘ Fin.succ) s' := by
        simp only [stabElem, List.finRange_succ, List.map_cons, List.map_map, List.prod_cons]
        have h0 : e (0, s') 0 = 0 := by simp [e]
        have hsucc : ∀ j : Fin m, e (0, s') j.succ = s' j := fun j => by simp [e]
        simp only [h0, zero_ne_one, ite_false, Matrix.one_mul, Function.comp_def, hsucc]
      exact he0.symm
    · refine Finset.sum_congr rfl fun s' _ => ?_
      have he1 : stabElem g (e (1, s')) =
          hermPauliN n (g 0) * stabElem (g ∘ Fin.succ) s' := by
        simp only [stabElem, List.finRange_succ, List.map_cons, List.map_map, List.prod_cons]
        have h1 : e (1, s') 0 = 1 := by simp [e]
        have hsucc : ∀ j : Fin m, e (1, s') j.succ = s' j := fun j => by simp [e]
        simp only [h1, ite_true, Function.comp_def, hsucc]
      exact he1.symm

private theorem stabProjector_trace_eq {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    (hindep : ∀ s : Fin m → Fin 2, stabCombo g s = 0 → s = 0) :
    (stabProjector g).trace = ((2 : ℂ) ^ m)⁻¹ * (2 : ℂ) ^ n := by
  rw [stabProjector_eq_sum, trace_smul, trace_sum, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single (0 : Fin m → Fin 2)]
  · rw [stabElem_zero, trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  · intro s _ hs0
    obtain ⟨z, _, hz⟩ := stabElem_eq_smul_hermPauliN g s
    have hcombo_ne : stabCombo g s ≠ 0 := fun h0 => hs0 (hindep s h0)
    rw [hz, trace_smul, hermPauliN_trace, if_neg' hcombo_ne, smul_zero]
  · intro h0; exact absurd (Finset.mem_univ _) h0
where
  if_neg' {p : Prop} [Decidable p] (hp : ¬ p) (a b : ℂ) : (if p then a else b) = b := by
    simp only [hp, ite_false]

/-- Exact code dimension for `m ≤ n` commuting independent `n`-qubit stabilizer generators:
`codeDim (stabProjector g) = 2 ^ (n - m)`. -/
theorem stabProjector_codeDim_eq {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    (hcomm : ∀ j k, sympInner (g j) (g k) = 0)
    (hindep : ∀ s : Fin m → Fin 2, stabCombo g s = 0 → s = 0)
    (hmn : m ≤ n) :
    codeDim (stabProjector g) = 2 ^ (n - m) := by
  have htr : (codeDim (stabProjector g) : ℂ) = ((2 ^ (n - m) : ℕ) : ℂ) := by
    rw [← (stabProjector_isCodeProjector hcomm).trace_eq_codeDim, stabProjector_trace_eq hindep]
    have hsplit : (2 : ℂ) ^ n = (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    have hne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hsplit, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact Nat.cast_injective htr

/-- If a Pauli label `σ` lies outside the `Fin 2`-span of the stabilizer generators `g`, then
`Tr(hermPauliN n σ * stabProjector g) = 0` (so `hermPauliN n σ` acts nontrivially on the code). -/
theorem stabProjector_trace_mul_eq_zero_of_not_in_span {g : Fin m → (Fin n → Fin 2 × Fin 2)}
    {σ : Fin n → Fin 2 × Fin 2} (hnot : ∀ s : Fin m → Fin 2, stabCombo g s ≠ σ) :
    (hermPauliN n σ * stabProjector g).trace = 0 := by
  rw [stabProjector_eq_sum, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum, smul_eq_mul]
  have hsum : ∑ s : Fin m → Fin 2, (hermPauliN n σ * stabElem g s).trace = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    obtain ⟨z₁, _, hz₁⟩ := stabElem_eq_smul_hermPauliN g s
    obtain ⟨z₂, _, hz₂⟩ := hermPauliN_mul_eq_smul n σ (stabCombo g s)
    have hne : σ + stabCombo g s ≠ 0 := by
      intro h0
      apply hnot s
      funext i
      have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      have hfst : (σ i).fst + (stabCombo g s i).fst = 0 := congrArg Prod.fst hi
      have hsnd : (σ i).snd + (stabCombo g s i).snd = 0 := congrArg Prod.snd hi
      have hfin2 : ∀ a b : Fin 2, a + b = 0 → b = a := by decide
      exact Prod.ext (hfin2 _ _ hfst) (hfin2 _ _ hsnd)
    rw [hz₁, Matrix.mul_smul, hz₂, smul_smul, trace_smul, hermPauliN_trace]
    simp only [hne, ite_false, smul_zero]
  rw [hsum, mul_zero]

/-! ### Weight-1 and weight-2 classification lemmas for fast distance verification -/

private theorem exists_update_of_errorWeight_lt_two {n : ℕ} {σ : Fin n → Fin 2 × Fin 2}
    (hσ : σ ≠ 0) (hwt : errorWeight σ < 2) :
    ∃ (i : Fin n) (p : Fin 2 × Fin 2),
      p ≠ (0, 0) ∧ σ = Function.update (0 : Fin n → Fin 2 × Fin 2) i p := by
  have hne : (errorSupport σ).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hσ
    funext i
    have hi : i ∉ errorSupport σ := by rw [hempty]; exact Finset.notMem_empty i
    simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  obtain ⟨i, hi⟩ := hne
  have hcard : (errorSupport σ).card = 1 := by
    have hpos : 0 < (errorSupport σ).card := Finset.card_pos.mpr ⟨i, hi⟩
    change (errorSupport σ).card < 2 at hwt
    omega
  have hsing : errorSupport σ = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => by
    by_contra hji
    have hsub : ({i, j} : Finset (Fin n)) ⊆ errorSupport σ := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkj
      · exact hi
      · rw [Finset.mem_singleton.mp hkj]; exact hj
    have h2 : 2 ≤ (errorSupport σ).card := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hji)] at hc
      exact hc
    omega⟩
  have hpi : σ i ≠ (0, 0) := (Finset.mem_filter.mp hi).2
  refine ⟨i, σ i, hpi, ?_⟩
  funext j
  by_cases hji : j = i
  · subst hji; simp
  · have hj : j ∉ errorSupport σ := by rw [hsing]; simp [hji]
    simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [Function.update_of_ne hji, hj]

private theorem exists_update_update_of_errorWeight_lt_three {n : ℕ} {σ : Fin n → Fin 2 × Fin 2}
    (hσ : σ ≠ 0) (hwt : errorWeight σ < 3) :
    ∃ (i j : Fin n) (p q : Fin 2 × Fin 2),
      p ≠ (0, 0) ∧ q ≠ (0, 0) ∧
      σ = Function.update (Function.update (0 : Fin n → Fin 2 × Fin 2) i p) j q := by
  have hne : (errorSupport σ).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hσ
    funext i
    have hi : i ∉ errorSupport σ := hempty ▸ Finset.notMem_empty i
    change σ i = (0, 0)
    simpa [errorSupport] using hi
  obtain ⟨i, hi⟩ := hne
  have hpi : σ i ≠ (0, 0) := (Finset.mem_filter.mp hi).2
  by_cases herase : ((errorSupport σ).erase i).Nonempty
  · obtain ⟨j, hj⟩ := herase
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hj_mem : j ∈ errorSupport σ := (Finset.mem_erase.mp hj).2
    have hqj : σ j ≠ (0, 0) := (Finset.mem_filter.mp hj_mem).2
    have hpair : errorSupport σ = {i, j} := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hk => ?_, fun h => h.elim (· ▸ hi) (· ▸ hj_mem)⟩
      by_contra hkn
      push Not at hkn
      finset_card [errorWeight]
    refine ⟨i, j, σ i, σ j, hpi, hqj, funext fun k => ?_⟩
    by_cases hkj : k = j
    · subst hkj
      simp
    · by_cases hki : k = i
      · subst hki
        simp [Function.update_of_ne (Ne.symm hji)]
      · have hk : k ∉ errorSupport σ := by
          rw [hpair]
          simp [hki, hkj]
        simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        simp [Function.update_of_ne hkj, Function.update_of_ne hki, hk]
  · rw [Finset.not_nonempty_iff_eq_empty] at herase
    have hsing : errorSupport σ = {i} := by
      ext k
      simp only [Finset.mem_singleton]
      refine ⟨fun hk => ?_, fun h => h ▸ hi⟩
      by_contra hki
      exact Finset.notMem_empty k (herase ▸ Finset.mem_erase.mpr ⟨hki, hk⟩)
    refine ⟨i, i, σ i, σ i, hpi, hpi, funext fun k => ?_⟩
    by_cases hki : k = i
    · subst hki
      simp
    · have hk : k ∉ errorSupport σ := by
        rw [hsing]
        simp [hki]
      simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      simp [Function.update_of_ne hki, hk]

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
  have hterm : ∀ p : Fin 2 × Fin 2,
      (singleQubitDepolarizingKraus i p)ᴴ * singleQubitDepolarizingKraus i p =
        ((4 : ℂ)⁻¹) • (1 : QuditOp 5 2) := by
    intro p
    simp only [singleQubitDepolarizingKraus, conjTranspose_smul, oneLocalOp_conjTranspose,
      (hermPauli2_isHermitian p.fst p.snd).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      oneLocalOp_mul, hermPauli2_mul_self, oneLocalOp_one]
    congr 1
    norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ext x y
  simp only [nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- Explicit CPTP error recovery on the `[[5, 1, 3]]` code for single-qubit depolarizing noise on
any physical qubit `i`, deduced directly via `knillLaflamme_iff_exists_recovery`. -/
theorem fiveQubitProjector_singleQubit_recovery (i : Fin 5) :
    ExistsRecoveryChannel fiveQubitProjector (singleQubitDepolarizingKraus i) := by
  rw [← knillLaflamme_iff_exists_recovery fiveQubitProjector_isCodeProjector
    (singleQubitDepolarizingKraus_isCPTP i)]
  refine fiveQubitProjector_hasDistance.knillLaflamme_of_support_union_lt (fun _ => {i}) _ ?_ ?_
  · intro p
    obtain ⟨A, hA⟩ := oneLocalOp_isSupportedOn i (hermPauli2 p.fst p.snd)
    exact ⟨((2 : ℂ)⁻¹) • A, by rw [singleQubitDepolarizingKraus, hA, liftOp_smul]⟩
  · intro _ _; simp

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
  have hdim : 2 ≤ codeDim fourQubitProjector := by
    rw [fourQubitProjector_codeDim]
    omega
  refine hasDistance_of_hermPauliN_sandwich_eq_zero fourQubitProjector_isCodeProjector hdim ?_
  intro σ hσ hwt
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
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hdim0 : (codeDim P : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hP.ne_zero_iff_codeDim_pos.mp hP0))
  exact mul_ne_zero hz0 hdim0 h1

private theorem fourQubitLogicalX_not_actsTrivially :
    ¬ ActsTriviallyOnCode fourQubitProjector fourQubitLogicalX := by
  refine not_actsTriviallyOnCode_of_trace_eq_zero fourQubitProjector_isCodeProjector
    fourQubitProjector_ne_zero ?_
  exact stabProjector_trace_mul_eq_zero_of_not_in_span
    (by decide : ∀ s : Fin 2 → Fin 2, stabCombo fourQubitGens s ≠ fourQubitLogicalXLabel)

private theorem fourQubitLogicalZ_not_actsTrivially :
    ¬ ActsTriviallyOnCode fourQubitProjector fourQubitLogicalZ := by
  refine not_actsTriviallyOnCode_of_trace_eq_zero fourQubitProjector_isCodeProjector
    fourQubitProjector_ne_zero ?_
  exact stabProjector_trace_mul_eq_zero_of_not_in_span
    (by decide : ∀ s : Fin 2 → Fin 2, stabCombo fourQubitGens s ≠ fourQubitLogicalZLabel)

/-- **Eastin-Knill sharpness**: the discrete transversal logical `X` on `[[4, 2, 2]]` lies outside
the connected transversal subgroup `Subgroup.closure (connectedTransversalSet fourQubitProjector)`.
-/
theorem fourQubitLogicalX_not_mem_connectedTransversalSubgroup :
    (⟨fourQubitLogicalX, fourQubitLogicalX_mem_unitaryGroup⟩ :
      unitaryGroup (QuditConfig 4 2) ℂ) ∉
      Subgroup.closure (connectedTransversalSet fourQubitProjector) := by
  intro hmem
  exact fourQubitLogicalX_not_actsTrivially
    (eastin_knill_connected_subgroup_trivial_projective
      fourQubitProjector_hasDistance (by omega) hmem)

/-- **Eastin-Knill sharpness**: the discrete transversal logical `Z` on `[[4, 2, 2]]` lies outside
the connected transversal subgroup `Subgroup.closure (connectedTransversalSet fourQubitProjector)`.
-/
theorem fourQubitLogicalZ_not_mem_connectedTransversalSubgroup :
    (⟨fourQubitLogicalZ, fourQubitLogicalZ_mem_unitaryGroup⟩ :
      unitaryGroup (QuditConfig 4 2) ℂ) ∉
      Subgroup.closure (connectedTransversalSet fourQubitProjector) := by
  intro hmem
  exact fourQubitLogicalZ_not_actsTrivially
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
