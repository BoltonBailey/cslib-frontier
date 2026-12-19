/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerNullity.PauliAlgebra
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive Clifford + `T` circuits and stabilizer-nullity subadditivity

Clifford unitaries, single-qubit `T` gates, adaptive Clifford + `T` circuits with mid-circuit
Pauli measurements and classical feed-forward, ancilla partial trace, and stabilizer-nullity
subadditivity along every trajectory ([BeverlandCampbellHowardKliuchnikov2020]).

## Main definitions

* `Cslib.Quantum.IsCliffordUnitary`, `Cslib.Quantum.hermPauliOpUnitary`,
  `Cslib.Quantum.pauliXUnitary`, `Cslib.Quantum.tGateUnitary`
* `Cslib.Quantum.AdaptiveCliffordT`, `Cslib.Quantum.AdaptiveCliffordT.branches`,
  `Cslib.Quantum.AdaptiveCliffordT.outputDensityMatrix`,
  `Cslib.Quantum.AdaptiveCliffordT.outputSystemState`
* `Cslib.Quantum.partialTraceAnc`, `Cslib.Quantum.systemReducedState`

## Main results

* `Cslib.Quantum.isCliffordUnitary_one`, `Cslib.Quantum.isCliffordUnitary_mul`,
  `Cslib.Quantum.isCliffordUnitary_star`
* `Cslib.Quantum.stabilizerNullity_clifford_le`, `Cslib.Quantum.stabilizerNullity_adaptive_le`
* `Cslib.Quantum.isDensityMatrix_systemReducedState`,
  `Cslib.Quantum.AdaptiveCliffordT.isDensityMatrix_output`,
  `Cslib.Quantum.AdaptiveCliffordT.isDensityMatrix_outputSystemState`

## References

* [M. Beverland, E. Campbell, M. Howard, and V. Kliuchnikov, *Lower bounds on the non-Clifford
  resources for quantum computations*][BeverlandCampbellHowardKliuchnikov2020]
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped ComplexOrder

/-! ### Clifford unitaries and `T` gates -/

/-- A unitary `U` is **Clifford** if it maps every Hermitian Pauli operator to `± hermPauliOp q`. -/
@[expose] def IsCliffordUnitary {N : ℕ} (U : unitaryGroup (Fin N → Bool) ℂ) : Prop :=
  ∀ p : PauliVec N, ∃ (q : PauliVec N) (s : Bool),
    U.val * hermPauliOp p * U.valᴴ = (if s then (-1 : ℂ) else 1) • hermPauliOp q

private lemma unitary_conjTranspose_mul_self {N : ℕ} (U : unitaryGroup (Fin N → Bool) ℂ) :
    U.valᴴ * U.val = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property

private lemma unitary_conj_cancel {N : ℕ} (U : unitaryGroup (Fin N → Bool) ℂ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    U.valᴴ * (U.val * M * U.valᴴ) * U.val = M := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.mul_one,
    ← Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.one_mul]

/-- The identity matrix is a Clifford unitary. -/
theorem isCliffordUnitary_one (N : ℕ) : IsCliffordUnitary (1 : unitaryGroup (Fin N → Bool) ℂ) :=
  fun p => ⟨p, false, by simp⟩

/-- The product of two Clifford unitaries is a Clifford unitary. -/
theorem isCliffordUnitary_mul {N : ℕ} {U V : unitaryGroup (Fin N → Bool) ℂ}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) : IsCliffordUnitary (U * V) := by
  intro p
  obtain ⟨q₁, s₁, h1⟩ := hV p
  obtain ⟨q₂, s₂, h2⟩ := hU q₁
  refine ⟨q₂, xor s₁ s₂, ?_⟩
  change (U.val * V.val) * hermPauliOp p * (U.val * V.val)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hermPauliOp p), ← Matrix.mul_assoc V.val, ← Matrix.mul_assoc V.val, h1,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, h2, smul_smul]
  congr 1
  cases s₁ <;> cases s₂ <;> simp

private lemma isCliffordUnitary_conj_inj {N : ℕ} {U : unitaryGroup (Fin N → Bool) ℂ}
    (f : PauliVec N → PauliVec N) (s : PauliVec N → Bool)
    (hfs : ∀ p, U.val * hermPauliOp p * U.valᴴ =
      (if s p then (-1 : ℂ) else 1) • hermPauliOp (f p)) :
    Function.Injective f := fun p₁ p₂ hfeq => by
  have hmul := congrArg (fun M => U.valᴴ * M * U.val)
    (show U.val * hermPauliOp p₁ * U.valᴴ =
        ((if s p₁ then (-1 : ℂ) else 1) * (if s p₂ then (-1 : ℂ) else 1)) •
          (U.val * hermPauliOp p₂ * U.valᴴ) by
      rw [hfs p₁, hfeq, hfs p₂, smul_smul]
      congr 1
      cases s p₁ <;> cases s p₂ <;> norm_num)
  rw [Matrix.mul_smul, Matrix.smul_mul, unitary_conj_cancel, unitary_conj_cancel] at hmul
  exact hermPauliOp_eq_smul_iff hmul

/-- The adjoint (inverse) of a Clifford unitary is a Clifford unitary. -/
theorem isCliffordUnitary_star {N : ℕ} {U : unitaryGroup (Fin N → Bool) ℂ}
    (hU : IsCliffordUnitary U) : IsCliffordUnitary (star U) := by
  choose f s hfs using hU
  intro p
  obtain ⟨q, hfq⟩ := (Finite.injective_iff_surjective.mp (isCliffordUnitary_conj_inj f s hfs)) p
  refine ⟨q, s q, ?_⟩
  have hmul := congrArg (fun M => (if s q then (-1 : ℂ) else 1) • (U.valᴴ * M * U.val)) (hfs q)
  rw [hfq, unitary_conj_cancel, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    show (if s q then (-1 : ℂ) else 1) * (if s q then (-1 : ℂ) else 1) = 1 by
      cases s q <;> norm_num, one_smul] at hmul
  simpa only [show (star U).val = U.valᴴ from Matrix.star_eq_conjTranspose U.val,
    Matrix.conjTranspose_conjTranspose] using hmul.symm

/-- Every Hermitian Pauli operator `hermPauliOp p` belongs to the unitary group. -/
theorem hermPauliOp_mem_unitaryGroup {N : ℕ} (p : PauliVec N) :
    hermPauliOp p ∈ unitaryGroup (Fin N → Bool) ℂ :=
  (hermPauliOp_isHermitian p).mem_unitaryGroup_of_mul_self (hermPauliOp_mul_self p)

/-- A Hermitian Pauli operator `hermPauliOp p` bundled as a unitary matrix. -/
@[expose] noncomputable def hermPauliOpUnitary {N : ℕ} (p : PauliVec N) :
    unitaryGroup (Fin N → Bool) ℂ :=
  ⟨hermPauliOp p, hermPauliOp_mem_unitaryGroup p⟩

/-- Every Hermitian Pauli operator is a Clifford unitary. -/
theorem isCliffordUnitary_hermPauliOpUnitary {N : ℕ} (q : PauliVec N) :
    IsCliffordUnitary (hermPauliOpUnitary q) := by
  intro p
  refine ⟨p, decide (pauliSymp q p ≠ 0), ?_⟩
  change hermPauliOp q * hermPauliOp p * (hermPauliOp q)ᴴ = _
  rw [(hermPauliOp_isHermitian q).eq, hermPauliOp_mul_comm_iff q p, Matrix.smul_mul,
    Matrix.mul_assoc, hermPauliOp_mul_self, Matrix.mul_one]
  by_cases h : pauliSymp q p = 0 <;> simp [h]

/-- The `X`-type Pauli string `pauliXPow a` bundled as a unitary matrix. -/
@[expose] def pauliXUnitary {N : ℕ} (a : Fin N → Bool) : unitaryGroup (Fin N → Bool) ℂ :=
  ⟨pauliXPow a, pauliXPow_mem_unitaryGroup a⟩

/-- Every `X`-type Pauli string `pauliXUnitary a` is a Clifford unitary. -/
theorem isCliffordUnitary_pauliXUnitary {N : ℕ} (a : Fin N → Bool) :
    IsCliffordUnitary (pauliXUnitary a) := by
  rw [show pauliXUnitary a = hermPauliOpUnitary (toZModSpace (Fin N) a, 0) from
    Subtype.ext (hermPauliOp_of_X a).symm]
  exact isCliffordUnitary_hermPauliOpUnitary _

/-- Single-qubit `T` gate `diag(1, ζ₈)` on wire `q` of an `N`-qubit register. -/
@[expose] noncomputable def tGateUnitary {N : ℕ} (q : Fin N) : unitaryGroup (Fin N → Bool) ℂ :=
  tTwistUnitary {q}

/-! ### Adaptive Clifford + `T` circuits and ancilla partial trace -/

/-- An adaptive Clifford + `T` circuit on `N` qubits with at most `t` `T`-gates along every
measurement trajectory and arbitrary mid-circuit Pauli measurements with classical feed-forward. -/
inductive AdaptiveCliffordT (N : ℕ) : ℕ → Type where
  /-- Terminate and output the current state (consuming no further `T`-gates). -/
  | halt {t : ℕ} : AdaptiveCliffordT N t
  /-- Apply a Clifford unitary and continue. -/
  | clifford {t : ℕ} (U : unitaryGroup (Fin N → Bool) ℂ) (hU : IsCliffordUnitary U)
      (next : AdaptiveCliffordT N t) : AdaptiveCliffordT N t
  /-- Apply a single-qubit `T` gate on wire `q`, consuming one `T`-gate budget unit. -/
  | tGate {t : ℕ} (q : Fin N) (next : AdaptiveCliffordT N t) : AdaptiveCliffordT N (t + 1)
  /-- Projectively measure `hermPauliOp p` and branch adaptively on the `±1` outcome. -/
  | pauliMeas {t : ℕ} (p : PauliVec N)
      (onPos onNeg : AdaptiveCliffordT N t) : AdaptiveCliffordT N t

/-- Positive-probability measurement trajectories `(prob, ψ_out)` of an adaptive Clifford + `T`
circuit starting from input state `ψ`. -/
@[expose] noncomputable def AdaptiveCliffordT.branches {N : ℕ} :
    ∀ {t : ℕ}, AdaptiveCliffordT N t → Qubits N → List (ℝ × Qubits N)
  | _, .halt, ψ => [(1, ψ)]
  | _, .clifford U _ next, ψ => next.branches (unitaryEquiv U ψ)
  | _, .tGate q next, ψ => next.branches (unitaryEquiv (tGateUnitary q) ψ)
  | _, .pauliMeas p onPos onNeg, ψ =>
    let φPos : Qubits N := WithLp.toLp 2 (((1 / 2 : ℂ) • (1 + hermPauliOp p)) *ᵥ ψ.ofLp)
    let φNeg : Qubits N := WithLp.toLp 2 (((1 / 2 : ℂ) • (1 - hermPauliOp p)) *ᵥ ψ.ofLp)
    let pPos : ℝ := ‖φPos‖ ^ 2
    let pNeg : ℝ := ‖φNeg‖ ^ 2
    (if pPos = 0 then []
      else (onPos.branches (((‖φPos‖⁻¹ : ℝ) : ℂ) • φPos)).map fun b => (pPos * b.1, b.2)) ++
    (if pNeg = 0 then []
      else (onNeg.branches (((‖φNeg‖⁻¹ : ℝ) : ℂ) • φNeg)).map fun b => (pNeg * b.1, b.2))

/-- The output density matrix of an adaptive Clifford + `T` circuit started in `|0^N⟩`. -/
@[expose] noncomputable def AdaptiveCliffordT.outputDensityMatrix {N t : ℕ}
    (C : AdaptiveCliffordT N t) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((C.branches (ket (fun _ => false))).map fun b => (b.1 : ℂ) • pureState b.2).sum

/-- Partial trace over the `a` ancilla qubits of an `(n + a)`-qubit operator. -/
@[expose] def partialTraceAnc (n a : ℕ)
    (ρ : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun x y => ∑ z : Fin a → Bool, ρ (Fin.append x z) (Fin.append y z)

/-- The reduced `n`-qubit system density matrix `Tr_A(|ψ⟩⟨ψ|)` of a pure state on `n + a` qubits. -/
@[expose] noncomputable def systemReducedState (n a : ℕ) (ψ : Qubits (n + a)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  partialTraceAnc n a (pureState ψ)

/-- The reduced `n`-qubit system density matrix produced by an adaptive Clifford + `T` circuit
on `n` system qubits and `a` clean ancillas. -/
@[expose] noncomputable def AdaptiveCliffordT.outputSystemState (n a : ℕ) {t : ℕ}
    (C : AdaptiveCliffordT (n + a) t) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  partialTraceAnc n a C.outputDensityMatrix

private lemma isDensityMatrix_partialTraceAnc {n a : ℕ}
    {ρ : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (partialTraceAnc n a ρ) := by
  let e : (Fin n → Bool) × (Fin a → Bool) ≃ (Fin (n + a) → Bool) := Fin.appendEquiv n a
  have hρ' : IsDensityMatrix (ρ.submatrix e e) := by
    refine ⟨hρ.posSemidef.submatrix e, ?_⟩
    rw [Matrix.trace, ← hρ.trace_eq_one, Matrix.trace]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have htr : partialTraceAnc n a ρ = partialTraceRight (ρ.submatrix e e) := by
    ext x y
    simp only [partialTraceAnc, partialTraceRight_apply, Matrix.submatrix_apply, e]
    rfl
  rw [htr]
  exact hρ'.partialTraceRight

/-- For any unit state `ψ` on `n + a` qubits, `systemReducedState n a ψ` is a density matrix. -/
theorem isDensityMatrix_systemReducedState {n a : ℕ} {ψ : Qubits (n + a)}
    (hψ : ‖ψ‖ = 1) : IsDensityMatrix (systemReducedState n a ψ) :=
  isDensityMatrix_partialTraceAnc (isDensityMatrix_pureState hψ)

/-- Tracing out `0` ancilla qubits leaves an `(n + 0)`-qubit matrix unchanged. -/
theorem partialTraceAnc_zero (n : ℕ)
    (ρ : Matrix (Fin (n + 0) → Bool) (Fin (n + 0) → Bool) ℂ) :
    partialTraceAnc n 0 ρ = ρ := by
  have happ (x : Fin n → Bool) (z : Fin 0 → Bool) : Fin.append x z = x := by
    funext i
    simpa only [show Fin.castAdd 0 i = i from Fin.ext rfl] using Fin.append_left x z i
  ext x y
  rw [partialTraceAnc, Fintype.sum_unique, happ, happ]

/-! ### Stabilizer-nullity monotonicity and circuit soundness -/

private lemma stabilizerNullity_ket_zero (N : ℕ) :
    stabilizerNullity (ket (fun _ : Fin N => false)) = 0 := by
  have hne : ket (fun _ : Fin N => false) ≠ 0 :=
    norm_ne_zero_iff.mp (norm_ket (fun _ : Fin N => false) ▸ one_ne_zero)
  let emb : (Fin N → ZMod 2) →ₗ[ZMod 2] PauliVec N := LinearMap.inr (ZMod 2) _ _
  have hsub : LinearMap.range emb ≤ stabilizerSubspace (ket (fun _ : Fin N => false)) := by
    rintro _ ⟨b, rfl⟩
    refine (mem_stabilizerSubspace_iff hne _).mpr ⟨false, funext fun y => ?_⟩
    change (hermPauliOp (0, b) *ᵥ (ket (fun _ => false)).ofLp) y = _
    rw [StabilizerNullity.hermPauliOp_snd_mulVec]
    by_cases hy : y = fun _ => false
    · subst hy
      rw [show (toZModSpace (Fin N)).symm b ⬝ᵥ (fun _ => false) = false from dotProduct_zero _]
      simp [ket_apply, signVal]
    · simp [ket_apply, hy]
  have hle := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj (fun _ _ h => congrArg Prod.snd h),
    Module.finrank_pi, Fintype.card_fin] at hle
  unfold stabilizerNullity
  omega

/-- Clifford unitaries do not increase stabilizer nullity. -/
theorem stabilizerNullity_clifford_le {N : ℕ} {U : unitaryGroup (Fin N → Bool) ℂ}
    (hU : IsCliffordUnitary U) (ψ : Qubits N) :
    stabilizerNullity (unitaryEquiv U ψ) ≤ stabilizerNullity ψ := by
  by_cases hψ_ne : ψ = 0
  · subst hψ_ne
    simp
  have hUψ_ne : unitaryEquiv U ψ ≠ 0 := (unitaryEquiv U).map_eq_zero_iff.not.mpr hψ_ne
  choose f s hfs using hU
  have hf_mem : ∀ p ∈ stabilizerSubspace ψ, f p ∈ stabilizerSubspace (unitaryEquiv U ψ) := by
    intro p hp
    rcases (mem_stabilizerSubspace_iff hψ_ne p).mp hp with ⟨sp, hsp⟩
    have hact : (if s p then (-1 : ℂ) else 1) • (hermPauliOp (f p) *ᵥ (unitaryEquiv U ψ).ofLp) =
        (if sp then (-1 : ℂ) else 1) • (unitaryEquiv U ψ).ofLp := by
      rw [← Matrix.smul_mulVec, ← hfs p, unitaryEquiv_apply, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hsp, Matrix.mulVec_smul]
    have hact' := congrArg ((if s p then (-1 : ℂ) else 1) • ·) hact
    simp only [smul_smul] at hact'
    refine (mem_stabilizerSubspace_iff hUψ_ne _).mpr ⟨s p ^^ sp, ?_⟩
    cases hsp_val : s p <;> cases sp <;> rw [hsp_val] at hact' <;> simpa using hact'
  have hf_add (p₁ p₂ : PauliVec N) : f (p₁ + p₂) = f p₁ + f p₂ := by
    have hEq : (pauliMulPhase p₁ p₂ * (if s (p₁ + p₂) then (-1 : ℂ) else 1)) •
        hermPauliOp (f (p₁ + p₂)) =
        ((if s p₁ then (-1 : ℂ) else 1) * (if s p₂ then (-1 : ℂ) else 1) *
          pauliMulPhase (f p₁) (f p₂)) • hermPauliOp (f p₁ + f p₂) := by
      rw [← smul_smul, ← hfs (p₁ + p₂), ← Matrix.smul_mul, ← Matrix.mul_smul, ← hermPauliOp_mul,
        show U.val * (hermPauliOp p₁ * hermPauliOp p₂) * U.valᴴ =
          (U.val * hermPauliOp p₁ * U.valᴴ) * (U.val * hermPauliOp p₂ * U.valᴴ) by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, unitary_conjTranspose_mul_self,
            Matrix.one_mul],
        hfs p₁, hfs p₂, Matrix.smul_mul, Matrix.mul_smul, hermPauliOp_mul, smul_smul, smul_smul]
    have hden : pauliMulPhase p₁ p₂ * (if s (p₁ + p₂) then (-1 : ℂ) else 1) ≠ 0 :=
      mul_ne_zero (by rcases pauliMulPhase_mem p₁ p₂ with h | h | h | h <;> rw [h] <;>
        norm_num [Complex.I_ne_zero]) (by cases s (p₁ + p₂) <;> norm_num)
    exact hermPauliOp_eq_smul_iff (by
      rw [← inv_smul_smul₀ hden (hermPauliOp (f (p₁ + p₂))), hEq, smul_smul])
  let L : stabilizerSubspace ψ →ₗ[ZMod 2] stabilizerSubspace (unitaryEquiv U ψ) :=
    { toFun := fun x => ⟨f x.val, hf_mem x.val x.property⟩
      map_add' := fun x y => Subtype.ext (hf_add x.val y.val)
      map_smul' := fun r x => Subtype.ext (by
        rcases ZMod.eq_zero_or_one r with rfl | rfl
        · simpa only [RingHom.id_apply, zero_smul, ZeroMemClass.coe_zero, add_zero,
            pauliVec_add_self] using hf_add 0 0
        · simp only [RingHom.id_apply, one_smul]) }
  have hle : Module.finrank (ZMod 2) (stabilizerSubspace ψ) ≤
      Module.finrank (ZMod 2) (stabilizerSubspace (unitaryEquiv U ψ)) :=
    (LinearMap.finrank_range_of_inj (f := L) fun _ _ h =>
      Subtype.ext (isCliffordUnitary_conj_inj f s hfs (congrArg Subtype.val h))) ▸
      Submodule.finrank_le (LinearMap.range L)
  unfold stabilizerNullity
  omega

private lemma tGateUnitary_comm_of_symp_zero {N : ℕ} (q : Fin N) (p : PauliVec N)
    (hcomm : pauliSymp (0, Pi.single q 1) p = 0) :
    (tGateUnitary q).val * hermPauliOp p = hermPauliOp p * (tGateUnitary q).val := by
  have hxq : (toZModSpace (Fin N)).symm p.1 q = false := by
    have hp1 : p.1 q = 0 := by
      simpa only [StabilizerNullity.pauliSymp_eq_dotProduct, zero_dotProduct, single_dotProduct,
        zero_add, one_mul] using hcomm
    rw [toZModSpace_symm_apply, hp1]
    rfl
  ext y z
  dsimp only [tGateUnitary, tTwistUnitary, hermPauliOp]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, ← pauliString, pauliString_apply]
  congr 1
  split_ifs with h
  · subst h
    simp only [tTwistDiag, Finset.prod_singleton, Pi.add_apply, Bool.add_eq_xor, hxq,
      Bool.xor_false]
    ring
  · simp

private lemma stabilizerNullity_tGate_le {N : ℕ} (q : Fin N) (ψ : Qubits N) :
    stabilizerNullity (unitaryEquiv (tGateUnitary q) ψ) ≤ stabilizerNullity ψ + 1 := by
  by_cases hψ_ne : ψ = 0
  · subst hψ_ne
    simp
  have hTψ_ne : unitaryEquiv (tGateUnitary q) ψ ≠ 0 :=
    (unitaryEquiv (tGateUnitary q)).map_eq_zero_iff.not.mpr hψ_ne
  let φ := (pauliSympToDual N (0, Pi.single q 1)).comp (stabilizerSubspace ψ).subtype
  have hker_sub : (LinearMap.ker φ).map (stabilizerSubspace ψ).subtype ≤
      stabilizerSubspace (unitaryEquiv (tGateUnitary q) ψ) := by
    rintro p ⟨⟨p, hp⟩, hker, rfl⟩
    rcases (mem_stabilizerSubspace_iff hψ_ne p).mp hp with ⟨sp, hsp⟩
    refine (mem_stabilizerSubspace_iff hTψ_ne _).mpr ⟨sp, ?_⟩
    rw [Submodule.coe_subtype, unitaryEquiv_apply, Matrix.mulVec_mulVec,
      ← tGateUnitary_comm_of_symp_zero q p hker, ← Matrix.mulVec_mulVec, hsp, Matrix.mulVec_smul]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_self (ZMod 2))
  have hker_le := (Submodule.finrank_map_subtype_eq (stabilizerSubspace ψ) (LinearMap.ker φ)).symm ▸
    Submodule.finrank_mono hker_sub
  unfold stabilizerNullity
  omega

private lemma stabilizerNullity_pauliProj_le {N : ℕ} (p : PauliVec N) (b : Bool)
    {ψ : Qubits N} (hψ : ‖ψ‖ = 1)
    (hφ : WithLp.toLp 2 (((1 / 2 : ℂ) •
      (1 + (if b then (-1 : ℂ) else 1) • hermPauliOp p)) *ᵥ ψ.ofLp) ≠ 0) :
    let φ : Qubits N := WithLp.toLp 2
      (((1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • hermPauliOp p)) *ᵥ ψ.ofLp)
    stabilizerNullity (((‖φ‖⁻¹ : ℝ) : ℂ) • φ) ≤ stabilizerNullity ψ := by
  intro φ
  have hψ_ne : ψ ≠ 0 := norm_ne_zero_iff.mp (hψ ▸ one_ne_zero)
  set ψ' : Qubits N := ((‖φ‖⁻¹ : ℝ) : ℂ) • φ
  have hψ'_ne : ψ' ≠ 0 :=
    smul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hφ))) hφ
  set s : ℂ := if b then -1 else 1
  let projM : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (1 / 2 : ℂ) • (1 + s • hermPauliOp p)
  have hP_proj : hermPauliOp p * projM = s • projM := by
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hermPauliOp_mul_self,
      smul_add, smul_smul, smul_smul, smul_add, smul_smul, mul_comm (1 / 2 : ℂ) s, add_comm]
    congr 2
    cases b <;> norm_num [s]
  have hp_stab : p ∈ stabilizerSubspace ψ' := (mem_stabilizerSubspace_iff hψ'_ne _).mpr ⟨b, by
    change hermPauliOp p *ᵥ (((‖φ‖⁻¹ : ℝ) : ℂ) • (projM *ᵥ ψ.ofLp)) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP_proj, Matrix.smul_mulVec, smul_comm]
    rfl⟩
  let χ := (pauliSympToDual N p).comp (stabilizerSubspace ψ).subtype
  set K' := (LinearMap.ker χ).map (stabilizerSubspace ψ).subtype
  have hker_sub : K' ≤ stabilizerSubspace ψ' := by
    rintro q ⟨⟨q, hq⟩, hcomm, rfl⟩
    rcases (mem_stabilizerSubspace_iff hψ_ne q).mp hq with ⟨sq, hsq⟩
    have hQproj : hermPauliOp q * projM = projM * hermPauliOp q := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hermPauliOp_mul_comm_iff q p,
        pauliSymp_comm q p, ite_eq_left (show pauliSymp p q = 0 from hcomm), one_smul]
    exact (mem_stabilizerSubspace_iff hψ'_ne _).mpr ⟨sq, by
      change hermPauliOp q *ᵥ (((‖φ‖⁻¹ : ℝ) : ℂ) • (projM *ᵥ ψ.ofLp)) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQproj, ← Matrix.mulVec_mulVec, hsq,
        Matrix.mulVec_smul, smul_comm]
      rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker χ
  have hmap : Module.finrank (ZMod 2) K' = Module.finrank (ZMod 2) (LinearMap.ker χ) :=
    Submodule.finrank_map_subtype_eq (stabilizerSubspace ψ) (LinearMap.ker χ)
  unfold stabilizerNullity
  by_cases hrange : LinearMap.range χ = ⊥
  · have : Module.finrank (ZMod 2) (LinearMap.range χ) = 0 := hrange ▸ finrank_bot _ _
    have := Submodule.finrank_mono hker_sub
    omega
  · obtain ⟨_, ⟨⟨g, hg⟩, rfl⟩, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange
    have hp_not : p ∉ K' := fun ⟨⟨_, hpS⟩, _, hp_eq⟩ =>
      hg_ne (stabilizerSubspace_isotropic ψ p (hp_eq ▸ hpS) g hg)
    have : Module.finrank (ZMod 2) (LinearMap.range χ) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self (ZMod 2))
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq K' (Submodule.span (ZMod 2) {p})
    rw [(Submodule.disjoint_span_singleton.mpr fun hp => absurd hp hp_not).eq_bot, finrank_bot,
      add_zero, finrank_span_singleton fun (h0 : p = 0) => hp_not (h0 ▸ Submodule.zero_mem _)]
      at hsup
    have := Submodule.finrank_mono
      (sup_le hker_sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp_stab)))
    omega

private lemma pauliProj_norm_sq_sum {N : ℕ} (p : PauliVec N) (ψ : Qubits N) :
    ‖WithLp.toLp 2 (((1 / 2 : ℂ) • (1 + hermPauliOp p)) *ᵥ ψ.ofLp)‖ ^ 2 +
      ‖WithLp.toLp 2 (((1 / 2 : ℂ) • (1 - hermPauliOp p)) *ᵥ ψ.ofLp)‖ ^ 2 = ‖ψ‖ ^ 2 := by
  let P1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (1 / 2 : ℂ) • (1 + hermPauliOp p)
  let P2 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (1 / 2 : ℂ) • (1 - hermPauliOp p)
  set φPos : Qubits N := WithLp.toLp 2 (P1 *ᵥ ψ.ofLp)
  set φNeg : Qubits N := WithLp.toLp 2 (P2 *ᵥ ψ.ofLp)
  have hadd : φPos + φNeg = ψ := WithLp.ofLp_injective _ (by
    have h1 : P1 + P2 = 1 := by
      rw [← smul_add, show (1 + hermPauliOp p) + (1 - hermPauliOp p) =
          (2 : ℂ) • (1 : Matrix _ _ ℂ) by
        rw [two_smul]
        abel, smul_smul]
      norm_num
    change P1 *ᵥ ψ.ofLp + P2 *ᵥ ψ.ofLp = ψ.ofLp
    rw [← Matrix.add_mulVec, h1, Matrix.one_mulVec])
  have hP12 : P1 * P2 = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_sub, mul_sub, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, hermPauliOp_mul_self,
      show (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) - hermPauliOp p +
        (hermPauliOp p - 1) = 0 by abel, smul_zero]
  have horth : inner ℂ φPos φNeg = 0 := by
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply', ← Complex.star_def]
    change star (P1 *ᵥ ψ.ofLp) ⬝ᵥ (P2 *ᵥ ψ.ofLp) = 0
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      show P1ᴴ = P1 by simp [P1, (hermPauliOp_isHermitian p).eq], hP12,
      Matrix.zero_mulVec, dotProduct_zero]
  have hnorm_add := @norm_add_sq ℂ _ _ _ _ φPos φNeg
  rw [hadd, horth, map_zero, mul_zero, add_zero] at hnorm_add
  linarith

private lemma branches_invariants {N t : ℕ} (C : AdaptiveCliffordT N t) :
    ∀ {ψ : Qubits N}, ‖ψ‖ = 1 →
      ((C.branches ψ).map Prod.fst).sum = 1 ∧
      ∀ b ∈ C.branches ψ,
        0 < b.1 ∧ ‖b.2‖ = 1 ∧ stabilizerNullity b.2 ≤ stabilizerNullity ψ + t := by
  induction C with
  | halt =>
    intro ψ hψ
    exact ⟨by simp [AdaptiveCliffordT.branches], fun b hb => by
      simp only [AdaptiveCliffordT.branches, List.mem_singleton] at hb
      exact hb ▸ ⟨zero_lt_one, hψ, Nat.le_add_right _ _⟩⟩
  | clifford U hU next ih =>
    intro ψ hψ
    obtain ⟨hsum, hmem⟩ := ih (by rw [(unitaryEquiv U).norm_map, hψ])
    exact ⟨hsum, fun b hb => let ⟨hp, hn, hnu⟩ := hmem b hb
      ⟨hp, hn, hnu.trans (Nat.add_le_add_right (stabilizerNullity_clifford_le hU ψ) _)⟩⟩
  | tGate q next ih =>
    intro ψ hψ
    obtain ⟨hsum, hmem⟩ := ih (by rw [(unitaryEquiv (tGateUnitary q)).norm_map, hψ])
    have := stabilizerNullity_tGate_le q ψ
    exact ⟨hsum, fun b hb => let ⟨hp, hn, hnu⟩ := hmem b hb; ⟨hp, hn, by omega⟩⟩
  | @pauliMeas t' p onPos onNeg ihPos ihNeg =>
    intro ψ hψ
    let φ (b : Bool) : Qubits N := WithLp.toLp 2
      (((1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • hermPauliOp p)) *ᵥ ψ.ofLp)
    let step (b : Bool) (next : AdaptiveCliffordT N t') : List (ℝ × Qubits N) :=
      if ‖φ b‖ ^ 2 = 0 then []
      else (next.branches (((‖φ b‖⁻¹ : ℝ) : ℂ) • φ b)).map fun x => (‖φ b‖ ^ 2 * x.1, x.2)
    have hbranch (b : Bool) (next : AdaptiveCliffordT N t')
        (ih : ∀ {ψ' : Qubits N}, ‖ψ'‖ = 1 → ((next.branches ψ').map Prod.fst).sum = 1 ∧
          ∀ x ∈ next.branches ψ', 0 < x.1 ∧ ‖x.2‖ = 1 ∧
            stabilizerNullity x.2 ≤ stabilizerNullity ψ' + t') :
        ((step b next).map Prod.fst).sum = ‖φ b‖ ^ 2 ∧
        ∀ x ∈ step b next, 0 < x.1 ∧ ‖x.2‖ = 1 ∧
          stabilizerNullity x.2 ≤ stabilizerNullity ψ + t' := by
      dsimp only [step]
      split_ifs with h0
      · simp [h0]
      · have hφ_ne : φ b ≠ 0 := fun h => h0 (by rw [h, norm_zero, zero_pow two_ne_zero])
        obtain ⟨hs, hm⟩ := ih (ψ' := ((‖φ b‖⁻¹ : ℝ) : ℂ) • φ b) (by
          simpa only [Complex.coe_smul, RCLike.ofReal_real_eq_id, id_eq] using
            norm_smul_inv_norm (𝕜 := ℝ) hφ_ne)
        refine ⟨?_, fun x hx => ?_⟩
        · rw [List.map_map, show Prod.fst ∘ (fun x : ℝ × Qubits N => (‖φ b‖ ^ 2 * x.1, x.2)) =
            fun x => ‖φ b‖ ^ 2 * x.1 from rfl, List.sum_map_mul_left, hs, mul_one]
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          obtain ⟨hy1, hy2, hy3⟩ := hm y hy
          exact ⟨mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hφ_ne)) hy1, hy2,
            hy3.trans (Nat.add_le_add_right (stabilizerNullity_pauliProj_le p b hψ hφ_ne) t')⟩
    have hP := hbranch false onPos ihPos
    have hN := hbranch true onNeg ihNeg
    have hEq : (AdaptiveCliffordT.pauliMeas p onPos onNeg).branches ψ =
        step false onPos ++ step true onNeg := by
      simp [AdaptiveCliffordT.branches, step, φ, sub_eq_add_neg]
    have hsum_p : ‖φ false‖ ^ 2 + ‖φ true‖ ^ 2 = 1 := by
      simpa [φ, sub_eq_add_neg, hψ] using pauliProj_norm_sq_sum p ψ
    rw [hEq]
    refine ⟨by rw [List.map_append, List.sum_append, hP.1, hN.1, hsum_p], fun b hb => ?_⟩
    exact (List.mem_append.mp hb).elim (hP.2 b) (hN.2 b)

/-- Branch probabilities of an adaptive Clifford + `T` circuit started in `|0^N⟩` sum to `1`. -/
theorem StabilizerNullity.branches_sum_fst {N t : ℕ} (C : AdaptiveCliffordT N t) :
    ((C.branches (ket (fun _ => false))).map Prod.fst).sum = 1 :=
  (branches_invariants C (norm_ket (fun _ : Fin N => false))).1

/-- **Nullity Subadditivity Under Adaptive Clifford + `T` Circuits:**
Every positive-probability trajectory `(prob, ψ)` of an adaptive Clifford + `T` circuit with at
most `t` `T`-gates per path started from `|0^N⟩` outputs a unit state with
`stabilizerNullity ψ ≤ t`. -/
theorem stabilizerNullity_adaptive_le {N t : ℕ} (C : AdaptiveCliffordT N t) :
    ∀ b ∈ C.branches (ket (fun _ => false)),
      0 < b.1 ∧ ‖b.2‖ = 1 ∧ stabilizerNullity b.2 ≤ t := by
  intro b hb
  obtain ⟨hp, hn, hnu⟩ := (branches_invariants C (norm_ket (fun _ : Fin N => false))).2 b hb
  rw [stabilizerNullity_ket_zero] at hnu
  exact ⟨hp, hn, by omega⟩

/-- The output density matrix of any adaptive Clifford + `T` circuit is a valid density matrix. -/
theorem AdaptiveCliffordT.isDensityMatrix_output {N t : ℕ} (C : AdaptiveCliffordT N t) :
    IsDensityMatrix C.outputDensityMatrix := by
  have haux : ∀ l : List (ℝ × Qubits N), (∀ b ∈ l, 0 < b.1 ∧ ‖b.2‖ = 1) →
      (l.map fun b => (b.1 : ℂ) • pureState b.2).sum.PosSemidef ∧
      (l.map fun b => (b.1 : ℂ) • pureState b.2).sum.trace = ((l.map Prod.fst).sum : ℂ) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨by simp [Matrix.PosSemidef.zero], by simp⟩
    | cons a l ih =>
      intro hl
      obtain ⟨ha1, ha2⟩ := hl a List.mem_cons_self
      obtain ⟨hpsd, htr⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        trace_pureState, ha2, one_pow, Complex.ofReal_one, mul_one, htr, Complex.ofReal_add]
      exact ⟨(posSemidef_pureState a.2).smul (Complex.zero_le_real.mpr ha1.le) |>.add hpsd,
        trivial⟩
  obtain ⟨hpsd, htr⟩ := haux _ fun b hb =>
    let ⟨hp, hn, _⟩ := stabilizerNullity_adaptive_le C b hb
    ⟨hp, hn⟩
  exact ⟨hpsd, by rw [AdaptiveCliffordT.outputDensityMatrix, htr,
    StabilizerNullity.branches_sum_fst, Complex.ofReal_one]⟩

/-- The reduced `n`-qubit system state of an adaptive Clifford + `T` circuit is a density matrix. -/
theorem AdaptiveCliffordT.isDensityMatrix_outputSystemState {n a t : ℕ}
    (C : AdaptiveCliffordT (n + a) t) :
    IsDensityMatrix (C.outputSystemState n a) :=
  isDensityMatrix_partialTraceAnc C.isDensityMatrix_output

end Cslib.Quantum
