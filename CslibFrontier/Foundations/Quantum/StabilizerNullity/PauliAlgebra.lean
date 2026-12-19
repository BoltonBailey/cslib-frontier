/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Quantum.LocalHamiltonian
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Pauli algebra and stabilizer nullity

Hermitian unsigned `N`-qubit Pauli operators, the `𝔽₂`-symplectic form `pauliSymp`, exact
multiplication phase, unsigned stabilizer subspace, stabilizer nullity
([BeverlandCampbellHowardKliuchnikov2020]), and the isotropic centralizer dimension bound.

## Main definitions

* `Cslib.Quantum.PauliVec`, `Cslib.Quantum.pauliSymp`, `Cslib.Quantum.yCount`,
  `Cslib.Quantum.hermPauliOp`, `Cslib.Quantum.pauliMulPhase`, `Cslib.Quantum.pauliListProd`
* `Cslib.Quantum.IsPauliStabilizer`, `Cslib.Quantum.stabilizerSubspace`,
  `Cslib.Quantum.pauliSympToDual`, `Cslib.Quantum.stabilizerNullity`

## Main results

* `Cslib.Quantum.hermPauliOp_mul`, `Cslib.Quantum.hermPauliOp_mul_comm_iff`,
  `Cslib.Quantum.trace_hermPauliOp`, `Cslib.Quantum.hermPauliOp_eq_smul_iff`
* `Cslib.Quantum.stabilizerSubspace_zero`, `Cslib.Quantum.isotropic_finrank_le`,
  `Cslib.Quantum.isotropic_centralizer_dim_le`

## References

* [M. Beverland, E. Campbell, M. Howard, and V. Kliuchnikov, *Lower bounds on the non-Clifford
  resources for quantum computations*][BeverlandCampbellHowardKliuchnikov2020]
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString

/-! ### Symplectic Pauli vectors and symplectic form -/

/-- Symplectic representation `(x, z) ∈ (𝔽₂)^N × (𝔽₂)^N` of an unsigned `N`-qubit Pauli. -/
abbrev PauliVec (N : ℕ) := (Fin N → ZMod 2) × (Fin N → ZMod 2)

/-- The standard symplectic form `ω(p, q) = ∑ᵢ (p_X(i) q_Z(i) + p_Z(i) q_X(i))` on `PauliVec N`. -/
@[expose] def pauliSymp {N : ℕ} (p q : PauliVec N) : ZMod 2 :=
  ∑ i : Fin N, (p.1 i * q.2 i + p.2 i * q.1 i)

/-- Adding a symplectic Pauli vector to itself yields `0`. -/
theorem pauliVec_add_self {N : ℕ} (p : PauliVec N) : p + p = 0 :=
  Prod.ext (funext fun i => CharTwo.add_self_eq_zero (p.1 i))
    (funext fun i => CharTwo.add_self_eq_zero (p.2 i))

/-- Right cancellation in `PauliVec N` (`p + q + q = p`). -/
theorem pauliVec_add_cancel_right {N : ℕ} (p q : PauliVec N) : p + q + q = p := by
  rw [add_assoc, pauliVec_add_self, add_zero]

/-- Express `pauliSymp p q` as the sum of two `ZMod 2` dot products. -/
theorem StabilizerNullity.pauliSymp_eq_dotProduct {N : ℕ} (p q : PauliVec N) :
    pauliSymp p q = p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1 :=
  Finset.sum_add_distrib

/-- The symplectic form on `PauliVec N` is alternating: `pauliSymp p p = 0`. -/
theorem pauliSymp_self {N : ℕ} (p : PauliVec N) : pauliSymp p p = 0 := by
  rw [StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_comm p.2, CharTwo.add_self_eq_zero]

/-- Symmetry of the `𝔽₂`-symplectic form `pauliSymp`. -/
theorem pauliSymp_comm {N : ℕ} (p q : PauliVec N) : pauliSymp p q = pauliSymp q p := by
  rw [StabilizerNullity.pauliSymp_eq_dotProduct, StabilizerNullity.pauliSymp_eq_dotProduct,
    dotProduct_comm p.1, dotProduct_comm p.2, add_comm]

/-- Left additivity of `pauliSymp`. -/
theorem pauliSymp_add_left {N : ℕ} (p₁ p₂ q : PauliVec N) :
    pauliSymp (p₁ + p₂) q = pauliSymp p₁ q + pauliSymp p₂ q := by
  simp only [StabilizerNullity.pauliSymp_eq_dotProduct, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

/-- Right additivity of `pauliSymp`. -/
theorem pauliSymp_add_right {N : ℕ} (p q₁ q₂ : PauliVec N) :
    pauliSymp p (q₁ + q₂) = pauliSymp p q₁ + pauliSymp p q₂ := by
  rw [pauliSymp_comm, pauliSymp_add_left, pauliSymp_comm, pauliSymp_comm q₂]

/-- Left `ZMod 2`-linearity of `pauliSymp`. -/
theorem pauliSymp_smul_left {N : ℕ} (c : ZMod 2) (p q : PauliVec N) :
    pauliSymp (c • p) q = c * pauliSymp p q := by
  simp only [StabilizerNullity.pauliSymp_eq_dotProduct, Prod.smul_fst, Prod.smul_snd,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Right `ZMod 2`-linearity of `pauliSymp`. -/
theorem pauliSymp_smul_right {N : ℕ} (c : ZMod 2) (p q : PauliVec N) :
    pauliSymp p (c • q) = c * pauliSymp p q := by
  rw [pauliSymp_comm, pauliSymp_smul_left, pauliSymp_comm]

/-- `pauliSymp 0 q = 0`. -/
@[simp] theorem pauliSymp_zero_left {N : ℕ} (q : PauliVec N) : pauliSymp 0 q = 0 := by
  simp only [StabilizerNullity.pauliSymp_eq_dotProduct, Prod.fst_zero, Prod.snd_zero,
    zero_dotProduct, add_zero]

/-- `pauliSymp p 0 = 0`. -/
@[simp] theorem pauliSymp_zero_right {N : ℕ} (p : PauliVec N) : pauliSymp p 0 = 0 := by
  rw [pauliSymp_comm, pauliSymp_zero_left]

/-- The canonical `𝔽₂`-linear isomorphism `PauliVec N →ₗ[ZMod 2] Dual (PauliVec N)` induced by the
nondegenerate symplectic form `pauliSymp`. -/
@[expose] def pauliSympToDual (N : ℕ) :
    PauliVec N →ₗ[ZMod 2] Module.Dual (ZMod 2) (PauliVec N) where
  toFun p :=
    { toFun := fun q => pauliSymp p q
      map_add' := pauliSymp_add_right p
      map_smul' := fun c q => pauliSymp_smul_right c p q }
  map_add' p₁ p₂ := LinearMap.ext fun q => pauliSymp_add_left p₁ p₂ q
  map_smul' c p := LinearMap.ext fun q => pauliSymp_smul_left c p q

/-- Left-linearity of `pauliSymp` over finite sums. -/
theorem pauliSymp_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PauliVec N)
    (q : PauliVec N) : pauliSymp (∑ i ∈ s, f i) q = ∑ i ∈ s, pauliSymp (f i) q := by
  simpa only [pauliSympToDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply] using
    congrArg (fun φ : Module.Dual (ZMod 2) (PauliVec N) => φ q)
      (map_sum (pauliSympToDual N) f s)

/-- Nondegeneracy of the symplectic form `pauliSymp`: if `pauliSymp p q = 0` for all `q`, then
`p = 0`. -/
theorem pauliSymp_nondeg {N : ℕ} {p : PauliVec N}
    (h : ∀ q : PauliVec N, pauliSymp p q = 0) : p = 0 :=
  Prod.ext
    (funext fun i => by
      simpa only [StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_single, dotProduct_zero,
        add_zero, mul_one, Prod.fst_zero, Pi.zero_apply] using h (0, Pi.single i 1))
    (funext fun i => by
      simpa only [StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_single, dotProduct_zero,
        zero_add, mul_one, Prod.snd_zero, Pi.zero_apply] using h (Pi.single i 1, 0))

/-! ### Hermitian Pauli operators and multiplication phases -/

private lemma signVal_toZModSpace_symm_dot_eq_neg_one_pow {N : ℕ} (u v : Fin N → ZMod 2) :
    (signVal ((toZModSpace (Fin N)).symm u ⬝ᵥ (toZModSpace (Fin N)).symm v) : ℂ) =
      (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin N => u i = 1 ∧ v i = 1).card := by
  set a := (toZModSpace (Fin N)).symm u
  set b := (toZModSpace (Fin N)).symm v
  suffices ∀ s : Finset (Fin N),
      (signVal (∑ i ∈ s, a i * b i) : ℂ) =
        (-1 : ℂ) ^ (s.filter fun i : Fin N => u i = 1 ∧ v i = 1).card from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [signVal]
  | insert x s hx ih =>
    have hnx : x ∉ s.filter (fun i => u i = 1 ∧ v i = 1) := fun h => hx (Finset.mem_filter.mp h).1
    rw [Finset.sum_insert hx, Finset.filter_insert,
      show (signVal (a x * b x + ∑ i ∈ s, a i * b i) : ℂ) =
        (signVal (a x * b x) : ℂ) * (signVal (∑ i ∈ s, a i * b i) : ℂ) by
          exact_mod_cast signVal_xor _ _,
      ih, show a x = bitEquiv (u x) from toZModSpace_symm_apply u x,
      show b x = bitEquiv (v x) from toZModSpace_symm_apply v x]
    rcases ZMod.eq_zero_or_one (u x) with h1 | h1 <;>
      rcases ZMod.eq_zero_or_one (v x) with h2 | h2 <;>
      simp [h1, h2, hnx, pow_succ', bitEquiv, Bool.mul_eq_and, signVal]

/-- Number of qubit positions where `p` has a `Y` factor (`p.1 i = 1 ∧ p.2 i = 1`). -/
@[expose] def yCount {N : ℕ} (p : PauliVec N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => p.1 i = 1 ∧ p.2 i = 1).card

/-- The Hermitian `N`-qubit Pauli operator `i^{yCount p} X^{p_X} Z^{p_Z}`. -/
@[expose] noncomputable def hermPauliOp {N : ℕ} (p : PauliVec N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Complex.I ^ yCount p •
    (pauliXPow ((toZModSpace (Fin N)).symm p.1) * pauliZPow ((toZModSpace (Fin N)).symm p.2))

private lemma yCount_eq_zero {N : ℕ} {p : PauliVec N} (h : ∀ i, p.1 i = 0 ∨ p.2 i = 0) :
    yCount p = 0 :=
  Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun i _ => by
    rcases h i with hi | hi <;> simp [hi]

/-- The Hermitian Pauli operator for the zero symplectic vector is the identity matrix. -/
@[simp] theorem hermPauliOp_zero {N : ℕ} : hermPauliOp (0 : PauliVec N) = 1 := by
  rw [hermPauliOp, yCount_eq_zero (fun _ => Or.inl rfl), pow_zero, one_smul, Prod.fst_zero,
    Prod.snd_zero, map_zero, pauliXPow_zero, pauliZPow_zero, Matrix.mul_one]

theorem hermPauliOp_isHermitian {N : ℕ} (p : PauliVec N) : (hermPauliOp p).IsHermitian := by
  rw [IsHermitian, hermPauliOp, conjTranspose_smul, conjTranspose_mul,
    (pauliXPow_isHermitian _).eq, (pauliZPow_isHermitian _).eq, pauliZPow_mul_pauliXPow,
    signVal_toZModSpace_symm_dot_eq_neg_one_pow, smul_smul, star_pow, Complex.star_def,
    Complex.conj_I]
  change ((-Complex.I) ^ yCount p * (-1 : ℂ) ^ yCount p) • _ = _
  rw [← mul_pow, show (-Complex.I) * (-1 : ℂ) = Complex.I by ring]

/-- Exact complex phase `β(p, q) ∈ {±1, ±i}` satisfying
`hermPauliOp p * hermPauliOp q = pauliMulPhase p q • hermPauliOp (p + q)`. -/
@[expose] noncomputable def pauliMulPhase {N : ℕ} (p q : PauliVec N) : ℂ :=
  Complex.I ^ yCount p * Complex.I ^ yCount q *
    (signVal ((toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2) : ℂ) *
    (-Complex.I) ^ yCount (p + q)

/-- Exact multiplication law
`hermPauliOp p * hermPauliOp q = pauliMulPhase p q • hermPauliOp (p + q)`. -/
theorem hermPauliOp_mul {N : ℕ} (p q : PauliVec N) :
    hermPauliOp p * hermPauliOp q = pauliMulPhase p q • hermPauliOp (p + q) := by
  have hI : (-Complex.I) ^ yCount (p + q) * Complex.I ^ yCount (p + q) = 1 := by
    rw [← mul_pow]
    simp
  rw [hermPauliOp, hermPauliOp, hermPauliOp, pauliMulPhase, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow _), pauliZPow_mul_pauliXPow, Matrix.smul_mul,
    Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliXPow_mul, Matrix.mul_assoc,
    pauliZPow_mul, smul_smul, smul_smul, smul_smul, Prod.fst_add, Prod.snd_add, map_add, map_add]
  congr 1
  linear_combination -(Complex.I ^ yCount p * Complex.I ^ yCount q *
    (signVal ((toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2) : ℂ)) * hI

theorem hermPauliOp_mul_self {N : ℕ} (p : PauliVec N) : hermPauliOp p * hermPauliOp p = 1 := by
  rw [hermPauliOp_mul p p, pauliMulPhase, pauliVec_add_self, hermPauliOp_zero,
    yCount_eq_zero (p := 0) (fun _ => Or.inl rfl), pow_zero, mul_one,
    signVal_toZModSpace_symm_dot_eq_neg_one_pow]
  change (Complex.I ^ yCount p * Complex.I ^ yCount p * (-1 : ℂ) ^ yCount p) •
    (1 : Matrix _ _ ℂ) = 1
  rw [← mul_pow, ← mul_pow, Complex.I_mul_I]
  norm_num

/-- Commutation/anticommutation of `hermPauliOp p` and `hermPauliOp q` is governed by
`pauliSymp`. -/
theorem hermPauliOp_mul_comm_iff {N : ℕ} (p q : PauliVec N) :
    hermPauliOp p * hermPauliOp q =
      (if pauliSymp p q = 0 then (1 : ℂ) else -1) • (hermPauliOp q * hermPauliOp p) := by
  rw [hermPauliOp_mul p q, hermPauliOp_mul q p, pauliMulPhase, pauliMulPhase, add_comm q p,
    smul_smul]
  congr 1
  have hdot (u v : Fin N → ZMod 2) :
      (toZModSpace (Fin N)).symm u ⬝ᵥ (toZModSpace (Fin N)).symm v = bitEquiv (u ⬝ᵥ v) := by
    have h := congrArg bitEquiv
      (toZModSpace_dotProduct ((toZModSpace (Fin N)).symm u) ((toZModSpace (Fin N)).symm v))
    simpa only [LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] using h.symm
  have hsign : (signVal ((toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2) : ℂ) =
      (if pauliSymp p q = 0 then (1 : ℂ) else -1) *
        (signVal ((toZModSpace (Fin N)).symm p.1 ⬝ᵥ (toZModSpace (Fin N)).symm q.2) : ℂ) := by
    rw [hdot, hdot, StabilizerNullity.pauliSymp_eq_dotProduct, dotProduct_comm p.2]
    rcases ZMod.eq_zero_or_one (p.1 ⬝ᵥ q.2) with ha | ha <;>
      rcases ZMod.eq_zero_or_one (q.1 ⬝ᵥ p.2) with hb | hb <;>
      simp [ha, hb, CharTwo.add_self_eq_zero, bitEquiv, signVal]
  rw [hsign]
  ring

/-- Every Hermitian `N`-qubit Pauli operator is nonzero. -/
theorem hermPauliOp_ne_zero {N : ℕ} (p : PauliVec N) : hermPauliOp p ≠ 0 := fun h0 => by
  have hdiag := congrFun (congrFun (hermPauliOp_mul_self p) 0) 0
  simp [h0] at hdiag

/-- Scalar multiplication on `hermPauliOp p` is injective. -/
theorem smul_hermPauliOp_inj {N : ℕ} {p : PauliVec N} {c d : ℂ}
    (h : c • hermPauliOp p = d • hermPauliOp p) : c = d :=
  sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right
    (hermPauliOp_ne_zero p))

/-- Trace of `hermPauliOp p`: equals `2^N` for `p = 0` and `0` for `p ≠ 0`. -/
theorem trace_hermPauliOp {N : ℕ} (p : PauliVec N) :
    (hermPauliOp p).trace = if p = 0 then (2 ^ N : ℂ) else 0 := by
  by_cases hp : p = 0
  · subst hp
    simp [Matrix.trace_one]
  · rw [ite_eq_right hp]
    obtain ⟨q, hq⟩ : ∃ q : PauliVec N, pauliSymp p q ≠ 0 := by
      by_contra hall
      exact hp (pauliSymp_nondeg fun q => not_not.mp fun h => hall ⟨q, h⟩)
    have hneg := congrArg (fun M => (M * hermPauliOp q).trace)
      (by simpa only [ite_eq_right hq] using hermPauliOp_mul_comm_iff p q)
    rw [Matrix.mul_assoc, hermPauliOp_mul_self, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, neg_one_mul, Matrix.trace_mul_cycle, hermPauliOp_mul_self,
      Matrix.one_mul] at hneg
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * (hermPauliOp p).trace = 0)).resolve_left two_ne_zero

/-- `pauliMulPhase p q` always lies in `{1, -1, i, -i}`. -/
theorem pauliMulPhase_mem {N : ℕ} (p q : PauliVec N) :
    pauliMulPhase p q = 1 ∨ pauliMulPhase p q = -1 ∨ pauliMulPhase p q = Complex.I ∨
      pauliMulPhase p q = -Complex.I := by
  have hI (k : ℕ) : Complex.I ^ k = 1 ∨ Complex.I ^ k = -1 ∨ Complex.I ^ k = Complex.I ∨
      Complex.I ^ k = -Complex.I := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => rcases ih with h | h | h | h <;> simp [pow_succ, h]
  have hnegI : (-Complex.I) ^ yCount (p + q) = Complex.I ^ (3 * yCount (p + q)) := by
    rw [pow_mul, show Complex.I ^ 3 = -Complex.I by
      rw [pow_succ, Complex.I_sq]
      ring]
  rw [pauliMulPhase, hnegI]
  have hk := hI (yCount p + yCount q + 3 * yCount (p + q))
  rw [pow_add, pow_add] at hk
  cases (toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2 <;>
    rcases hk with h | h | h | h <;>
    simp [signVal, h]

/-- For commuting Paulis, `pauliMulPhase p q ∈ {1, -1}`. -/
theorem pauliMulPhase_eq_one_or_neg_one {N : ℕ} {p q : PauliVec N} (hcomm : pauliSymp p q = 0) :
    pauliMulPhase p q = 1 ∨ pauliMulPhase p q = -1 := by
  have hH : (hermPauliOp p * hermPauliOp q)ᴴ = hermPauliOp p * hermPauliOp q := by
    rw [conjTranspose_mul, (hermPauliOp_isHermitian p).eq, (hermPauliOp_isHermitian q).eq,
      hermPauliOp_mul_comm_iff q p, pauliSymp_comm, hcomm, ite_eq_left rfl, one_smul]
  rw [hermPauliOp_mul p q, conjTranspose_smul, (hermPauliOp_isHermitian (p + q)).eq] at hH
  have hsc : star (pauliMulPhase p q) = pauliMulPhase p q := smul_hermPauliOp_inj hH
  rcases pauliMulPhase_mem p q with h | h | h | h <;> simp [h, Complex.ext_iff] at hsc ⊢
  all_goals norm_num at hsc

/-- For commuting Paulis, `pauliMulPhase p q * pauliMulPhase p q = 1`. -/
theorem pauliMulPhase_mul_self {N : ℕ} {p q : PauliVec N} (hcomm : pauliSymp p q = 0) :
    pauliMulPhase p q * pauliMulPhase p q = 1 := by
  rcases pauliMulPhase_eq_one_or_neg_one hcomm with h | h <;> rw [h] <;> norm_num

/-- `pauliMulPhase 0 p = 1`. -/
@[simp] theorem pauliMulPhase_zero_left {N : ℕ} (p : PauliVec N) : pauliMulPhase 0 p = 1 :=
  smul_hermPauliOp_inj (p := 0 + p) (by
    rw [← hermPauliOp_mul, hermPauliOp_zero, Matrix.one_mul, zero_add, one_smul])

/-- `pauliMulPhase p 0 = 1`. -/
@[simp] theorem pauliMulPhase_zero_right {N : ℕ} (p : PauliVec N) : pauliMulPhase p 0 = 1 :=
  smul_hermPauliOp_inj (p := p + 0) (by
    rw [← hermPauliOp_mul, hermPauliOp_zero, Matrix.mul_one, add_zero, one_smul])

/-- `pauliMulPhase p p = 1`. -/
@[simp] theorem pauliMulPhase_self {N : ℕ} (p : PauliVec N) : pauliMulPhase p p = 1 :=
  smul_hermPauliOp_inj (p := p + p) (by
    rw [← hermPauliOp_mul, hermPauliOp_mul_self, pauliVec_add_self, hermPauliOp_zero, one_smul])

/-- Commutativity / anti-commutativity of `pauliMulPhase`. -/
theorem pauliMulPhase_comm {N : ℕ} (p q : PauliVec N) :
    pauliMulPhase p q = (if pauliSymp p q = 0 then (1 : ℂ) else -1) * pauliMulPhase q p :=
  smul_hermPauliOp_inj (p := p + q) (by
    rw [← hermPauliOp_mul, hermPauliOp_mul_comm_iff, hermPauliOp_mul, add_comm q p, smul_smul])

/-- Product of two Hermitian Paulis equals `c • hermPauliOp (p + q)` with `c ∈ {±1, ±i}`
(and `c ∈ {±1}` whenever `pauliSymp p q = 0`). -/
theorem hermPauliOp_mul_exists_phase {N : ℕ} (p q : PauliVec N) :
    ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      (pauliSymp p q = 0 → c = 1 ∨ c = -1) ∧
      hermPauliOp p * hermPauliOp q = c • hermPauliOp (p + q) :=
  ⟨pauliMulPhase p q, pauliMulPhase_mem p q, pauliMulPhase_eq_one_or_neg_one, hermPauliOp_mul p q⟩

/-- Ordered product `∏_{i ∈ l} (if a i then M i else 1)` in any monoid, selected by a Boolean mask
`a : ι → Bool`. -/
@[expose] def pauliListProd {α : Type*} [Monoid α] {ι : Type*} (M : ι → α) (a : ι → Bool) :
    List ι → α
  | [] => 1
  | i :: is => (if a i then M i else 1) * pauliListProd M a is

/-- If `K` commutes with `M i` for all `i ∈ l`, then `K` commutes with `pauliListProd M a l`. -/
theorem pauliListProd_comm {α : Type*} [Monoid α] {ι : Type*} {M : ι → α} {K : α}
    (a : ι → Bool) (l : List ι) (hcomm : ∀ i ∈ l, K * M i = M i * K) :
    K * pauliListProd M a l = pauliListProd M a l * K := by
  induction l with
  | nil => simp [pauliListProd]
  | cons i is ih =>
    simp only [pauliListProd, ← mul_assoc,
      show K * (if a i then M i else 1) = (if a i then M i else 1) * K by
        cases a i <;> simp [hcomm i List.mem_cons_self]]
    rw [mul_assoc, ih fun j hj => hcomm j (List.mem_cons_of_mem i hj), ← mul_assoc]

/-- Product law for generators that pairwise commute and square to `1` on `l`:
`pauliListProd M a l * pauliListProd M b l = pauliListProd M (fun i => xor (a i) (b i)) l`. -/
theorem pauliListProd_mul {α : Type*} [Monoid α] {ι : Type*} {M : ι → α}
    (a b : ι → Bool) (l : List ι)
    (hC : ∀ i ∈ l, ∀ j ∈ l, M i * M j = M j * M i) (hsq : ∀ i ∈ l, M i * M i = 1) :
    pauliListProd M a l * pauliListProd M b l =
      pauliListProd M (fun i => xor (a i) (b i)) l := by
  induction l with
  | nil => simp [pauliListProd]
  | cons i is ih =>
    simp only [pauliListProd]
    rw [mul_assoc, ← mul_assoc (pauliListProd M a is),
      (pauliListProd_comm a is fun j hj => by
        cases b i <;> simp [hC i List.mem_cons_self j (List.mem_cons_of_mem i hj)]).symm,
      mul_assoc, ← mul_assoc,
      show (if a i then M i else 1) * (if b i then M i else 1) =
        if xor (a i) (b i) then M i else 1 by
        cases a i <;> cases b i <;> simp [hsq i List.mem_cons_self],
      ih (fun j hj k hk => hC j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk))
        (fun j hj => hsq j (List.mem_cons_of_mem i hj))]

/-- Distinct Hermitian Pauli operators cannot be scalar multiples of one another. -/
theorem hermPauliOp_eq_smul_iff {N : ℕ} {p q : PauliVec N} {c : ℂ}
    (h : hermPauliOp p = c • hermPauliOp q) : p = q := by
  have hc : c ≠ 0 := fun h0 => hermPauliOp_ne_zero p (by rwa [h0, zero_smul] at h)
  have htr := congrArg (fun M => (hermPauliOp q * M).trace) h
  rw [hermPauliOp_mul, Matrix.mul_smul, hermPauliOp_mul_self, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, ← hermPauliOp_zero, trace_hermPauliOp (0 : PauliVec N),
    ite_eq_left rfl] at htr
  have hqp : q + p = 0 := by
    by_contra hne
    rw [trace_hermPauliOp, ite_eq_right hne, mul_zero] at htr
    exact mul_ne_zero hc (pow_ne_zero N two_ne_zero) htr.symm
  rw [← zero_add p, ← pauliVec_add_self q, add_assoc, hqp, add_zero]

/-- Bridge to `LocalHamiltonian.pauliXPow`. -/
theorem hermPauliOp_of_X {N : ℕ} (a : Fin N → Bool) :
    hermPauliOp (toZModSpace (Fin N) a, 0) = pauliXPow a := by
  rw [hermPauliOp, yCount_eq_zero (fun _ => Or.inr rfl), pow_zero, one_smul,
    LinearEquiv.symm_apply_apply, map_zero, pauliZPow_zero, Matrix.mul_one]

/-- Bridge to `LocalHamiltonian.pauliZPow`. -/
theorem hermPauliOp_of_Z {N : ℕ} (b : Fin N → Bool) :
    hermPauliOp (0, toZModSpace (Fin N) b) = pauliZPow b := by
  rw [hermPauliOp, yCount_eq_zero (fun _ => Or.inl rfl), pow_zero, one_smul,
    map_zero, LinearEquiv.symm_apply_apply, pauliXPow_zero, Matrix.one_mul]

/-- Entrywise action of a pure `Z`-type Hermitian Pauli `hermPauliOp (0, b)` on a state vector. -/
theorem StabilizerNullity.hermPauliOp_snd_mulVec {N : ℕ} (b : Fin N → ZMod 2)
    (v : (Fin N → Bool) → ℂ) (y : Fin N → Bool) :
    (hermPauliOp (0, b) *ᵥ v) y = (signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ y) : ℂ) * v y := by
  have hZ : hermPauliOp (0, b) = pauliZPow ((toZModSpace (Fin N)).symm b) := by
    simpa only [LinearEquiv.apply_symm_apply] using hermPauliOp_of_Z ((toZModSpace (Fin N)).symm b)
  rw [hZ, Matrix.mulVec, dotProduct, Finset.sum_eq_single y
    (fun z _ hz => by rw [pauliZPow_apply, ite_eq_right hz.symm, zero_mul])
    (fun h => absurd (Finset.mem_univ y) h), pauliZPow_apply, ite_eq_left rfl]

/-- Bridge to `LocalHamiltonian.pauliXWithY`. -/
theorem hermPauliOp_eq_pauliXWithY {N : ℕ} {a : Fin N → Bool} {v : Fin N} (hv : a v = true) :
    hermPauliOp (toZModSpace (Fin N) a, Pi.single v 1) = pauliXWithY a v := by
  have hfilt : (Finset.univ.filter fun i : Fin N =>
      toZModSpace (Fin N) a i = 1 ∧ (Pi.single v (1 : ZMod 2) : Fin N → ZMod 2) i = 1) = {v} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases h : i = v
    · subst h
      simp only [toZModSpace_apply, hv, bitEquiv_symm_true, Pi.single_eq_same, and_self]
    · simp [h]
  rw [hermPauliOp, show yCount (toZModSpace (Fin N) a, Pi.single v (1 : ZMod 2)) = 1 by
      rw [yCount, hfilt, Finset.card_singleton], pow_one, LinearEquiv.symm_apply_apply,
    ← bitEquiv_symm_true, ← toZModSpace_single, LinearEquiv.symm_apply_apply, pauliXWithY]

/-! ### Stabilizer subspace, symplectic duality, and nullity -/

/-- `IsPauliStabilizer ψ p` holds when `hermPauliOp p` fixes `ψ` up to sign `±1`. -/
@[expose] def IsPauliStabilizer {N : ℕ} (ψ : Qubits N) (p : PauliVec N) : Prop :=
  ∃ s : Bool, hermPauliOp p *ᵥ ψ.ofLp = (if s then (-1 : ℂ) else 1) • ψ.ofLp

private lemma isPauliStabilizer_symp_zero {N : ℕ} {ψ : Qubits N} (hψ : ψ ≠ 0)
    {p q : PauliVec N} (hp : IsPauliStabilizer ψ p) (hq : IsPauliStabilizer ψ q) :
    pauliSymp p q = 0 := by
  rcases hp with ⟨sp, hsp⟩
  rcases hq with ⟨sq, hsq⟩
  by_contra hne
  set c : ℂ := (if sp then (-1 : ℂ) else 1) * (if sq then (-1 : ℂ) else 1)
  have h1 : c • ψ.ofLp = -(c • ψ.ofLp) := by
    trans (hermPauliOp p * hermPauliOp q) *ᵥ ψ.ofLp
    · rw [← Matrix.mulVec_mulVec, hsq, Matrix.mulVec_smul, hsp, smul_smul, mul_comm]
    · rw [hermPauliOp_mul_comm_iff, ite_eq_right hne, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        hsp, Matrix.mulVec_smul, hsq, smul_smul, smul_smul, neg_one_mul, neg_mul, neg_smul]
  have hzero : ((2 : ℂ) * c) • ψ.ofLp = 0 := by
    rw [mul_smul, two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact hψ (WithLp.ofLp_injective _ ((smul_eq_zero.mp hzero).resolve_left
    (by cases sp <;> cases sq <;> norm_num [c])))

/-- The identity Pauli `0` stabilizes every `N`-qubit state `ψ`. -/
theorem isPauliStabilizer_zero {N : ℕ} (ψ : Qubits N) : IsPauliStabilizer ψ 0 :=
  ⟨false, by simp [hermPauliOp_zero]⟩

/-- Pauli stabilizers of a state `ψ` are closed under addition in `PauliVec N`. -/
theorem isPauliStabilizer_add {N : ℕ} {ψ : Qubits N} {p q : PauliVec N}
    (hp : IsPauliStabilizer ψ p) (hq : IsPauliStabilizer ψ q) : IsPauliStabilizer ψ (p + q) := by
  by_cases hψ : ψ = 0
  · subst hψ
    exact ⟨false, by simp [Matrix.mulVec_zero, smul_zero]⟩
  have hcomm := isPauliStabilizer_symp_zero hψ hp hq
  rcases hp with ⟨sp, hsp⟩
  rcases hq with ⟨sq, hsq⟩
  have hact := congrArg (pauliMulPhase p q • ·) (show pauliMulPhase p q •
      (hermPauliOp (p + q) *ᵥ ψ.ofLp) =
      ((if sp then (-1 : ℂ) else 1) * (if sq then (-1 : ℂ) else 1)) • ψ.ofLp by
    rw [← Matrix.smul_mulVec, ← hermPauliOp_mul, ← Matrix.mulVec_mulVec, hsq, Matrix.mulVec_smul,
      hsp, smul_smul, mul_comm])
  simp only [smul_smul, pauliMulPhase_mul_self hcomm, one_smul] at hact
  rcases pauliMulPhase_eq_one_or_neg_one hcomm with h | h <;> rw [h] at hact
  · exact ⟨sp ^^ sq, by cases sp <;> cases sq <;> simpa using hact⟩
  · exact ⟨!(sp ^^ sq), by cases sp <;> cases sq <;> simpa using hact⟩

/-- Pauli stabilizers of a state `ψ` are closed under `ZMod 2`-scalar multiplication. -/
theorem isPauliStabilizer_smul {N : ℕ} {ψ : Qubits N} (r : ZMod 2) {p : PauliVec N}
    (hp : IsPauliStabilizer ψ p) : IsPauliStabilizer ψ (r • p) := by
  rcases ZMod.eq_zero_or_one r with rfl | rfl
  · rw [zero_smul]
    exact isPauliStabilizer_zero ψ
  · rwa [one_smul]

/-- The unsigned stabilizer subspace `Stab(|ψ⟩) ≤ PauliVec N` (equal to `⊥` if `ψ = 0`). -/
@[expose] noncomputable def stabilizerSubspace {N : ℕ} (ψ : Qubits N) :
    Submodule (ZMod 2) (PauliVec N) :=
  if ψ = 0 then ⊥
  else
    { carrier := {p | IsPauliStabilizer ψ p}
      zero_mem' := isPauliStabilizer_zero ψ
      add_mem' := fun hp hq => isPauliStabilizer_add hp hq
      smul_mem' := fun r _ hp => isPauliStabilizer_smul r hp }

/-- For the zero vector `0 : Qubits N`, `stabilizerSubspace 0 = ⊥`. -/
@[simp] theorem stabilizerSubspace_zero {N : ℕ} :
    stabilizerSubspace (0 : Qubits N) = ⊥ :=
  ite_eq_left rfl

/-- For a nonzero state `ψ`, membership in `stabilizerSubspace ψ` is `IsPauliStabilizer ψ p`. -/
theorem mem_stabilizerSubspace_iff {N : ℕ} {ψ : Qubits N} (hψ : ψ ≠ 0) (p : PauliVec N) :
    p ∈ stabilizerSubspace ψ ↔ IsPauliStabilizer ψ p := by
  unfold stabilizerSubspace
  rw [ite_eq_right hψ]
  rfl

/-- The stabilizer subspace of any state is isotropic under `pauliSymp`. -/
theorem stabilizerSubspace_isotropic {N : ℕ} (ψ : Qubits N) :
    ∀ p ∈ stabilizerSubspace ψ, ∀ q ∈ stabilizerSubspace ψ, pauliSymp p q = 0 := by
  by_cases hψ : ψ = 0
  · subst hψ
    intro p hp q _
    simp only [stabilizerSubspace_zero, Submodule.mem_bot] at hp
    simp [hp]
  · exact fun p hp q hq => isPauliStabilizer_symp_zero hψ
      ((mem_stabilizerSubspace_iff hψ p).mp hp) ((mem_stabilizerSubspace_iff hψ q).mp hq)

/-- The symplectic Pauli space `PauliVec N` has `𝔽₂`-dimension `2 * N`. -/
theorem finrank_pauliVec (N : ℕ) : Module.finrank (ZMod 2) (PauliVec N) = 2 * N := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  ring

/-- `pauliSympToDual N` is bijective by nondegeneracy of `pauliSymp`. -/
theorem pauliSympToDual_bijective (N : ℕ) : Function.Bijective (pauliSympToDual N) :=
  have hinj : Function.Injective (pauliSympToDual N) :=
    LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun _ hp =>
      pauliSymp_nondeg fun q => congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp hp)) q
  ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
    hinj⟩

/-- Every isotropic subspace of `(PauliVec N, pauliSymp)` has `𝔽₂`-dimension at most `N`. -/
theorem isotropic_finrank_le {N : ℕ} (S : Submodule (ZMod 2) (PauliVec N))
    (hiso : ∀ p ∈ S, ∀ q ∈ S, pauliSymp p q = 0) :
    Module.finrank (ZMod 2) S ≤ N := by
  let Ψ : PauliVec N →ₗ[ZMod 2] Module.Dual (ZMod 2) S :=
    S.subtype.dualMap.comp (pauliSympToDual N)
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.dualMap_surjective_iff.mpr S.injective_subtype).comp (pauliSympToDual_bijective N).2
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, Subspace.dual_finrank_eq,
    finrank_pauliVec] at hrk
  have hle : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) (LinearMap.ker Ψ) :=
    Submodule.finrank_mono fun p hp =>
      LinearMap.mem_ker.mpr (LinearMap.ext fun ⟨q, hq⟩ => hiso p hp q hq)
  omega

/-- The stabilizer subspace has dimension at most `N`. -/
theorem finrank_stabilizerSubspace_le {N : ℕ} (ψ : Qubits N) :
    Module.finrank (ZMod 2) (stabilizerSubspace ψ) ≤ N :=
  isotropic_finrank_le (stabilizerSubspace ψ) (stabilizerSubspace_isotropic ψ)

/-- The **stabilizer nullity** `ν(|ψ⟩) = N - dim_{𝔽₂} Stab(|ψ⟩) ∈ {0, …, N}`
(Beverland-Campbell-Howard-Kliuchnikov 2020). -/
@[expose] noncomputable def stabilizerNullity {N : ℕ} (ψ : Qubits N) : ℕ :=
  N - Module.finrank (ZMod 2) (stabilizerSubspace ψ)

/-! ### Isotropic centralizer dimension bound -/

/-- **Isotropic Centralizer Dimension Bound:**
For `K` anticommuting pairs `(P₁ i, P₂ i)` in `PauliVec N` with `ω(P₁ i, P₁ j) = ω(P₁ i, P₂ j) = 0`
for `i ≠ j` (without requiring `ω(P₂ i, P₂ j) = 0`) and any isotropic subspace `S`, putting
`B = {i | ∀ q ∈ S, ω(q, P₁ i) = ω(q, P₂ i) = 0}`, we have `finrank S + B.card ≤ N`. -/
theorem isotropic_centralizer_dim_le {N K : ℕ}
    (P₁ P₂ : Fin K → PauliVec N)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (S : Submodule (ZMod 2) (PauliVec N))
    (hiso : ∀ p ∈ S, ∀ q ∈ S, pauliSymp p q = 0)
    (B : Finset (Fin K))
    (hB : ∀ i ∈ B, ∀ q ∈ S, pauliSymp q (P₁ i) = 0 ∧ pauliSymp q (P₂ i) = 0) :
    Module.finrank (ZMod 2) S + B.card ≤ N := by
  let f : {i : Fin K // i ∈ B} → PauliVec N := fun i => P₁ i.val
  let T : Submodule (ZMod 2) (PauliVec N) := Submodule.span (ZMod 2) (Set.range f)
  have hrel : ∀ s ∈ S, ∀ c : {i : Fin K // i ∈ B} → ZMod 2,
      s + ∑ i, c i • f i = 0 → ∀ i, c i = 0 := by
    intro s hs c hsum j
    have h0 : pauliSymp (s + ∑ i, c i • f i) (P₂ j.val) = 0 := by rw [hsum, pauliSymp_zero_left]
    rw [pauliSymp_add_left, (hB j.val j.property s hs).2, zero_add, pauliSymp_sum_left,
      Finset.sum_eq_single j] at h0
    · simpa only [f, pauliSymp_smul_left, hpair j.val, mul_one] using h0
    · intro i _ hij
      rw [pauliSymp_smul_left,
        (hcomm i.val j.val (fun h => hij (Subtype.ext h))).2, mul_zero]
    · exact fun hm => absurd (Finset.mem_univ j) hm
  have hli : LinearIndependent (ZMod 2) f :=
    Fintype.linearIndependent_iff.mpr fun c hc => hrel 0 S.zero_mem c (by rwa [zero_add])
  have hdisj : S ⊓ T = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hxS, hxT⟩ => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hxT
    have hc0 := hrel x hxS c (by rw [hc, pauliVec_add_self])
    rw [← hc]
    exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
  have hker (p : PauliVec N) (hpS : ∀ s ∈ S, pauliSymp p s = 0)
      (hpT : ∀ i : {i : Fin K // i ∈ B}, pauliSymp p (f i) = 0) :
      S ⊔ T ≤ LinearMap.ker (pauliSympToDual N p) :=
    sup_le hpS (Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hpT i)
  have hW_iso : ∀ p ∈ S ⊔ T, ∀ q ∈ S ⊔ T, pauliSymp p q = 0 := fun p hp q hq =>
    hker p
      (fun s hs =>
        pauliSymp_comm p s ▸ hker s (hiso s hs) (fun i => (hB i.val i.property s hs).1) hp)
      (fun i => pauliSymp_comm p (f i) ▸ hker (f i)
        (fun s hs => pauliSymp_comm (f i) s ▸ (hB i.val i.property s hs).1)
        (fun j => if h : i.val = j.val then by simpa [f, h] using pauliSymp_self (P₁ j.val)
          else (hcomm i.val j.val h).1)
        hp) hq
  have hdimW := isotropic_finrank_le (S ⊔ T) hW_iso
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [hdisj, finrank_bot, add_zero, finrank_span_eq_card hli, Fintype.card_coe] at hsup
  omega

end Cslib.Quantum
