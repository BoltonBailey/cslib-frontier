/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.CardFilter
import Mathlib.Tactic.Positivity

/-!
# Tensor-power diagonal phase layers and Walsh–Hadamard transforms of Hamming exponentials

For a finite qubit index set `K` and a complex scalar `c : ℂ`, the **phase Walsh–Hadamard sum**
`Cslib.Quantum.phaseWalshSum c z = ∑ x : K → Bool, c ^ hammingNorm x * (-1)^{z ⬝ᵥ x}` is the
unnormalized Walsh–Hadamard transform of the Hamming-weight exponential `x ↦ c ^ hammingNorm x` on
the Boolean cube `K → Bool` (consumed by `CslibFrontier.Algorithms.Quantum.PhaseInterference`).

Because both the Hamming weight and the binary inner product decompose additively across
coordinates, `phaseWalshSum c z` factors into a coordinatewise product
(`Cslib.Quantum.phaseWalshSum_eq_prod`) and evaluates in closed form as the binary MacWilliams
character factor `(1 + c) ^ (|K| - hammingNorm z) * (1 - c) ^ hammingNorm z`
(`Cslib.Quantum.phaseWalshSum_eq_pow_mul_pow`; [MacWilliams and Sloane, Chapter 5,
Section 2][MacWilliamsSloane1977], specializing the general finite-field character transform in
`CslibFrontier.Foundations.Data.Code.MacWilliams` to `K → Bool`). For the single-qubit Clifford
phase gate `S = diag(1, i)` (`c = Complex.I`; [Nielsen and Chuang,
Section 4.2][NielsenChuang2010]), `‖1 + i‖ = ‖1 - i‖ = √2`, so `x ↦ i ^ hammingNorm x` has a flat
Walsh–Hadamard spectrum: every coefficient has modulus `√(2 ^ |K|)`
(`Cslib.Quantum.norm_phaseWalshSum_I`), with explicit closed forms depending on the parity of `|K|`
(`Cslib.Quantum.phaseWalshSum_I_even`, `Cslib.Quantum.phaseWalshSum_I_odd`).

Lifting `diag(1, c)` to the `|K|`-qubit register gives the unitary tensor-power matrix
`Cslib.Quantum.phaseLayerMatrix` and the linear isometry `Cslib.Quantum.phaseLayer` (related by
`Cslib.Quantum.phaseLayer_ofLp_eq_mulVec` whenever `‖c‖ = 1`), and conjugating by
`Cslib.Quantum.hadamardTransform` ([de Wolf, Chapter 2][deWolf2019]) produces the linear isometry
`Cslib.Quantum.hadamardPhaseSandwich c hc = H^{⊗ K} D_c^{⊗ K} H^{⊗ K}` with transition amplitudes
`2^{-|K|} * phaseWalshSum c (y + z)` (`Cslib.Quantum.hadamardPhaseSandwich_ket_apply`) and uniform
measurement outcomes for `c = i`
(`Cslib.Quantum.measureProb_hadamardPhaseSandwich_I_ket_singleton`).

## Main definitions

* `Cslib.Quantum.phaseWalshSum`: unnormalized Walsh–Hadamard transform of `x ↦ c ^ hammingNorm x`.
* `Cslib.Quantum.phaseGateMatrix`, `Cslib.Quantum.phaseLayerMatrix`: single-qubit phase matrix
  `diag(1, c)` and its `|K|`-qubit tensor power `diag(1, c)^{⊗ K}`.
* `Cslib.Quantum.phaseLayer`: the `|K|`-qubit diagonal phase layer as a linear isometry.
* `Cslib.Quantum.hadamardPhaseSandwich`: the conjugated isometry `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}`.

## Main results

* `Cslib.Quantum.phaseWalshSum_eq_prod`, `Cslib.Quantum.phaseWalshSum_eq_pow_mul_pow`: coordinate
  factorization and binary MacWilliams closed form.
* `Cslib.Quantum.phaseWalshSum_I_eq`, `Cslib.Quantum.phaseWalshSum_I_even`,
  `Cslib.Quantum.phaseWalshSum_I_odd`, `Cslib.Quantum.norm_phaseWalshSum_I`: exact closed forms and
  flat Walsh–Hadamard spectrum `√(2 ^ |K|)` for `c = Complex.I`.
* `Cslib.Quantum.phaseGateMatrix_mem_unitaryGroup`,
  `Cslib.Quantum.phaseLayerMatrix_eq_tensorPower`,
  `Cslib.Quantum.phaseLayerMatrix_mem_unitaryGroup`, `Cslib.Quantum.phaseLayer_ofLp_eq_mulVec`,
  `Cslib.Quantum.phaseLayer_ket`: unitarity, tensor-power factorization, matrix-vector bridge, and
  basis action of `D_c^{⊗ K}`.
* `Cslib.Quantum.hadamardPhaseSandwich_ket_apply`,
  `Cslib.Quantum.hadamardPhaseSandwich_ket_apply_hammingDist`,
  `Cslib.Quantum.norm_hadamardPhaseSandwich_I_ket_apply`,
  `Cslib.Quantum.measureProb_hadamardPhaseSandwich_I_ket_singleton`: exact transition amplitudes,
  flat transition modulus, and uniform measurement distribution of `H^{⊗ K} S^{⊗ K} H^{⊗ K}`.

## References

* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting
  Codes*][MacWilliamsSloane1977]
* [M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information: 10th Anniversary
  Edition*][NielsenChuang2010]
-/

public section

namespace Cslib.Quantum

open Finset Matrix BitString

section Combinatorics

variable {K : Type*} [Fintype K]

/-! ### Coordinate factorizations on the Boolean cube -/

/-- The exponential `c ^ hammingNorm x` factors across coordinates as
`∏ i, if x i then c else 1`. -/
theorem pow_hammingNorm_eq_prod (c : ℂ) (x : K → Bool) :
    c ^ hammingNorm x = ∏ i : K, if x i then c else 1 := by
  simp [hammingNorm, Finset.prod_ite, Bool.zero_eq_false]

/-- The binary inner-product character `(-1)^{z ⬝ᵥ x}` factors across coordinates. -/
theorem signVal_dotProduct_eq_prod (z x : K → Bool) :
    ((signVal (z ⬝ᵥ x) : ℝ) : ℂ) =
      ∏ i : K, if x i then ((signVal (z i) : ℝ) : ℂ) else 1 := by
  rw [dotProduct, signVal_sum, Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => by change ((signVal (z i && x i) : ℝ) : ℂ) = _; cases x i <;> simp

end Combinatorics

/-! ### Phase Walsh–Hadamard sums -/

section PhaseWalsh

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The unnormalized Walsh–Hadamard transform of the Hamming-weight exponential
`x ↦ c ^ hammingNorm x` on `K → Bool`. -/
@[expose] noncomputable def phaseWalshSum (c : ℂ) (z : K → Bool) : ℂ :=
  ∑ x : K → Bool, c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ)

/-- **Coordinate factorization of `phaseWalshSum`**:
`∑ x, c ^ w(x) * (-1)^{z ⬝ᵥ x} = ∏ i, (1 + c * (-1)^{z i})`. -/
theorem phaseWalshSum_eq_prod (c : ℂ) (z : K → Bool) :
    phaseWalshSum c z = ∏ i : K, (1 + c * ((signVal (z i) : ℝ) : ℂ)) := by
  have hterm (x : K → Bool) : c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ) =
      ∏ i : K, if x i then c * ((signVal (z i) : ℝ) : ℂ) else 1 := by
    rw [pow_hammingNorm_eq_prod, signVal_dotProduct_eq_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by cases x i <;> simp
  simp only [phaseWalshSum, hterm]
  rw [← Fintype.prod_sum fun (i : K) (b : Bool) => if b then c * ((signVal (z i) : ℝ) : ℂ) else 1]
  exact prod_congr rfl fun i _ => by rw [Fintype.sum_bool]; simp [add_comm]

/-- **Closed form of `phaseWalshSum`** ([MacWilliams and Sloane, Chapter 5,
Section 2][MacWilliamsSloane1977]):
`∑ x, c ^ w(x) * (-1)^{z ⬝ᵥ x} = (1 + c) ^ (|K| - w(z)) * (1 - c) ^ w(z)`. -/
theorem phaseWalshSum_eq_pow_mul_pow (c : ℂ) (z : K → Bool) :
    phaseWalshSum c z =
      (1 + c) ^ (Fintype.card K - hammingNorm z) * (1 - c) ^ hammingNorm z := by
  rw [phaseWalshSum_eq_prod]
  have hcoord (i : K) :
      1 + c * ((signVal (z i) : ℝ) : ℂ) = if z i = true then 1 - c else 1 + c := by
    cases z i <;> simp [sub_eq_add_neg]
  simp_rw [hcoord, prod_ite, prod_const]
  have htrue : (univ.filter fun i : K => z i = true).card = hammingNorm z := weight_eq_hammingNorm z
  rw [card_filter_not, card_univ, htrue, mul_comm]

/-- Exact closed form of `phaseWalshSum` for the Clifford phase `c = Complex.I`:
`∑ x, i ^ w(x) * (-1)^{z ⬝ᵥ x} = (-1) ^ w(z) * i ^ w(z) * (1 + i) ^ |K|`. -/
theorem phaseWalshSum_I_eq (z : K → Bool) :
    phaseWalshSum Complex.I z =
      (-1 : ℂ) ^ hammingNorm z * Complex.I ^ hammingNorm z *
        (1 + Complex.I) ^ Fintype.card K := by
  rw [phaseWalshSum_eq_pow_mul_pow,
    show (1 : ℂ) - Complex.I = (-1 : ℂ) * Complex.I * (1 + Complex.I) by
      linear_combination Complex.I_sq, mul_pow, mul_pow]
  conv_rhs => rw [← Nat.sub_add_cancel (hammingNorm_le_card_fintype (x := z)), pow_add]
  ring

/-- **Even-dimension closed form** for `c = Complex.I`: when `|K| = 2 * m`,
`phaseWalshSum i z = (-1) ^ w(z) * i ^ (m + w(z)) * 2 ^ m`. -/
theorem phaseWalshSum_I_even {m : ℕ} (hcard : Fintype.card K = 2 * m) (z : K → Bool) :
    phaseWalshSum Complex.I z =
      (-1 : ℂ) ^ hammingNorm z * Complex.I ^ (m + hammingNorm z) * (2 : ℂ) ^ m := by
  rw [phaseWalshSum_I_eq, hcard, pow_mul,
    show ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I by linear_combination Complex.I_sq,
    mul_pow, pow_add]
  ring

/-- **Odd-dimension closed form** for `c = Complex.I`: when `|K| = 2 * m + 1`,
`phaseWalshSum i z = (-1) ^ w(z) * i ^ (m + w(z)) * 2 ^ m * (1 + i)`. -/
theorem phaseWalshSum_I_odd {m : ℕ} (hcard : Fintype.card K = 2 * m + 1) (z : K → Bool) :
    phaseWalshSum Complex.I z =
      (-1 : ℂ) ^ hammingNorm z * Complex.I ^ (m + hammingNorm z) * (2 : ℂ) ^ m *
        (1 + Complex.I) := by
  rw [phaseWalshSum_I_eq, hcard, pow_succ, pow_mul,
    show ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I by linear_combination Complex.I_sq,
    mul_pow, pow_add]
  ring

/-- **Flat Walsh–Hadamard spectrum of `x ↦ i ^ hammingNorm x`**: every Walsh–Hadamard coefficient
has constant modulus `√(2 ^ |K|)`. -/
theorem norm_phaseWalshSum_I (z : K → Bool) :
    ‖phaseWalshSum Complex.I z‖ = Real.sqrt ((2 : ℝ) ^ Fintype.card K) := by
  have h1pI : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have h1mI : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  rw [phaseWalshSum_eq_pow_mul_pow, norm_mul, norm_pow, norm_pow, h1pI, h1mI, ← pow_add,
    Nat.sub_add_cancel hammingNorm_le_card_fintype, eq_comm,
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (by positivity)]

/-! ### Diagonal phase layers -/

/-- The single-qubit diagonal phase gate matrix `diag(1, c)`. For `c = Complex.I` this is the
Clifford phase gate `S = diag(1, i)` ([Nielsen and Chuang, Section 4.2][NielsenChuang2010]). -/
@[expose] noncomputable def phaseGateMatrix (c : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then c else 1

@[simp] theorem phaseGateMatrix_apply (c : ℂ) (b₁ b₂ : Bool) :
    phaseGateMatrix c b₁ b₂ = if b₁ = b₂ then (if b₁ then c else 1) else 0 := by
  simp [phaseGateMatrix, Matrix.diagonal_apply]

/-- A single-qubit phase gate `diag(1, c)` is unitary whenever `‖c‖ = 1`. -/
theorem phaseGateMatrix_mem_unitaryGroup {c : ℂ} (hc : ‖c‖ = 1) :
    phaseGateMatrix c ∈ unitaryGroup Bool ℂ := by
  have hmul : c * (starRingEnd ℂ) c = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, phaseGateMatrix, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1 with b : 1
  cases b <;> simp [hmul]

/-- The `|K|`-qubit tensor-power diagonal phase matrix `diag(1, c)^{⊗ K}` acting as
`|x⟩ ↦ c ^ hammingNorm x |x⟩`. -/
@[expose] noncomputable def phaseLayerMatrix (c : ℂ) : Matrix (K → Bool) (K → Bool) ℂ :=
  Matrix.diagonal fun x => c ^ hammingNorm x

omit [DecidableEq K] in
@[simp] theorem phaseLayerMatrix_apply (c : ℂ) (y x : K → Bool) :
    phaseLayerMatrix c y x = if y = x then c ^ hammingNorm y else 0 := by
  simp [phaseLayerMatrix, Matrix.diagonal_apply]

omit [DecidableEq K] in
/-- The diagonal phase layer matrix is the tensor power `∏ i, phaseGateMatrix c (y i) (x i)`. -/
theorem phaseLayerMatrix_eq_tensorPower (c : ℂ) (y x : K → Bool) :
    phaseLayerMatrix c y x = ∏ i : K, phaseGateMatrix c (y i) (x i) := by
  by_cases hyx : y = x
  · subst hyx
    simpa only [phaseLayerMatrix_apply, phaseGateMatrix_apply, ↓reduceIte] using
      pow_hammingNorm_eq_prod c y
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
    rw [phaseLayerMatrix_apply, ite_eq_right hyx]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [phaseGateMatrix_apply, hi])).symm

/-- The `|K|`-qubit diagonal phase layer matrix is unitary whenever `‖c‖ = 1`. -/
theorem phaseLayerMatrix_mem_unitaryGroup {c : ℂ} (hc : ‖c‖ = 1) :
    phaseLayerMatrix c ∈ unitaryGroup (K → Bool) ℂ := by
  have hmul : c * star c = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, phaseLayerMatrix, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1 with x : 1
  simp only [Pi.star_apply, star_pow, ← mul_pow, hmul, one_pow]

omit [DecidableEq K] in
/-- The diagonal phase layer `(D_c^{⊗ K} ⊗ I)` on a split computational basis
`e : ι ≃ (K → Bool) × R`, multiplying `|x, r⟩` by `c ^ hammingNorm x` as a linear isometry
whenever `‖c‖ = 1`. -/
noncomputable def phaseLayerOn {ι R : Type*} [Fintype ι] (e : ι ≃ (K → Bool) × R)
    (c : ℂ) (hc : ‖c‖ = 1) : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun p => c ^ hammingNorm (e p).1 * ψ.ofLp p
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_pow, hc, one_pow, one_mul]

omit [DecidableEq K] in
@[simp] theorem phaseLayerOn_apply {ι R : Type*} [Fintype ι] (e : ι ≃ (K → Bool) × R)
    {c : ℂ} (hc : ‖c‖ = 1) (ψ : EuclideanSpace ℂ ι) (p : ι) :
    (phaseLayerOn e c hc ψ).ofLp p = c ^ hammingNorm (e p).1 * ψ.ofLp p := by
  rfl

/-- The `|K|`-qubit diagonal phase layer `D_c^{⊗ K}` on `EuclideanSpace ℂ (K → Bool)`. -/
@[expose] noncomputable def phaseLayer (c : ℂ) (hc : ‖c‖ = 1) :
    EuclideanSpace ℂ (K → Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (K → Bool) :=
  phaseLayerOn (Equiv.prodUnique (K → Bool) Unit).symm c hc

@[simp] theorem phaseLayer_apply {c : ℂ} (hc : ‖c‖ = 1)
    (ψ : EuclideanSpace ℂ (K → Bool)) (x : K → Bool) :
    (phaseLayer c hc ψ).ofLp x = c ^ hammingNorm x * ψ.ofLp x := by
  rfl

/-- The linear isometry `phaseLayer c hc` realizes multiplication by `phaseLayerMatrix c`. -/
theorem phaseLayer_ofLp_eq_mulVec {c : ℂ} (hc : ‖c‖ = 1)
    (ψ : EuclideanSpace ℂ (K → Bool)) :
    (phaseLayer c hc ψ).ofLp = phaseLayerMatrix c *ᵥ ψ.ofLp := by
  ext x
  simp [phaseLayerMatrix, mulVec_diagonal]

/-- Action of the diagonal phase layer on computational basis states:
`D_c^{⊗ K} |x⟩ = c ^ hammingNorm x |x⟩`. -/
theorem phaseLayer_ket {c : ℂ} (hc : ‖c‖ = 1) (x : K → Bool) :
    phaseLayer c hc (ket x) = c ^ hammingNorm x • ket x := by
  ext z; by_cases hzx : z = x <;> simp [hzx]

/-! ### The conjugated operator `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}` -/

/-- The conjugated operator `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}` on `EuclideanSpace ℂ (K → Bool)`,
built from `Cslib.Quantum.hadamardTransform` and `Cslib.Quantum.phaseLayer`. -/
@[expose] noncomputable def hadamardPhaseSandwich (c : ℂ) (hc : ‖c‖ = 1) :
    EuclideanSpace ℂ (K → Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (K → Bool) :=
  let H := hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm
  H.comp ((phaseLayer c hc).comp H)

/-- **Exact matrix entries of `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}`**:
`⟨z | H^{⊗ K} D_c^{⊗ K} H^{⊗ K} | y⟩ = 2^{-|K|} * phaseWalshSum c (y + z)`. -/
theorem hadamardPhaseSandwich_ket_apply {c : ℂ} (hc : ‖c‖ = 1) (y z : K → Bool) :
    (hadamardPhaseSandwich c hc (ket y)).ofLp z =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ * phaseWalshSum c (y + z) := by
  have h2 : (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ Fintype.card K)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  change (hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm
    (phaseLayer c hc
      (hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm (ket y)))).ofLp z = _
  rw [hadamardTransform_apply]
  simp only [phaseLayer_apply, hadamardTransform_ket, Equiv.prodUnique_symm_apply,
    Equiv.symm_symm, Equiv.prodUnique_apply, ↓reduceIte]
  rw [phaseWalshSum, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hsign : ((signVal (y ⬝ᵥ x) : ℝ) : ℂ) * ((signVal (x ⬝ᵥ z) : ℝ) : ℂ) =
      ((signVal ((y + z) ⬝ᵥ x) : ℝ) : ℂ) := by
    rw [dotProduct_comm x z, add_dotProduct]
    exact_mod_cast (signVal_xor _ _).symm
  rw [← h2, ← hsign]; ring

/-- Matrix entries of `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}` in terms of Hamming distance:
`⟨z | H^{⊗ K} D_c^{⊗ K} H^{⊗ K} | y⟩ = 2^{-|K|} * (1 + c)^{|K| - d(y, z)} * (1 - c)^{d(y, z)}`. -/
theorem hadamardPhaseSandwich_ket_apply_hammingDist {c : ℂ} (hc : ‖c‖ = 1) (y z : K → Bool) :
    (hadamardPhaseSandwich c hc (ket y)).ofLp z =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ *
        ((1 + c) ^ (Fintype.card K - hammingDist y z) * (1 - c) ^ hammingDist y z) := by
  rw [hadamardPhaseSandwich_ket_apply, phaseWalshSum_eq_pow_mul_pow,
    ← weight_eq_hammingNorm, ← hammingDist_eq_weight_add]

/-- **Flat transition magnitude of `H^{⊗ K} S^{⊗ K} H^{⊗ K}`**: every entry has modulus
`2^{-|K|/2}`. -/
theorem norm_hadamardPhaseSandwich_I_ket_apply (y z : K → Bool) :
    ‖(hadamardPhaseSandwich Complex.I Complex.norm_I (ket y)).ofLp z‖ =
      (Real.sqrt ((2 : ℝ) ^ Fintype.card K))⁻¹ := by
  rw [hadamardPhaseSandwich_ket_apply, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
    norm_phaseWalshSum_I]
  have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ Fintype.card K) := by positivity
  nth_rw 1 [← Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card K)]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- **Uniform measurement distribution of `H^{⊗ K} S^{⊗ K} H^{⊗ K} |y⟩`**: measuring any basis
state after applying `H^{⊗ K} S^{⊗ K} H^{⊗ K}` yields every outcome `z : K → Bool` with
probability `2^{-|K|}`. -/
theorem measureProb_hadamardPhaseSandwich_I_ket_singleton (y z : K → Bool) :
    measureProb (hadamardPhaseSandwich Complex.I Complex.norm_I (ket y)) {z} =
      ((2 : ℝ) ^ Fintype.card K)⁻¹ := by
  rw [measureProb, Finset.sum_singleton, norm_hadamardPhaseSandwich_I_ket_apply, inv_pow,
    Real.sq_sqrt (by positivity)]

end PhaseWalsh

end Cslib.Quantum
