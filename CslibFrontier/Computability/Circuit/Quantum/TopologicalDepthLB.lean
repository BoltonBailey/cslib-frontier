/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.LiebRobinson
public import CslibFrontier.Computability.Circuit.Quantum.LocalLightCone
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topological and correlation-based quantum state-preparation depth lower bounds

This module proves unconditional depth and continuous-time lower bounds for preparing long-range
correlated states and quantum error-correcting code states from arbitrary product states (with or
without distance-preserving product ancillas), building on the continuous-time Lieb-Robinson / BHV
machinery in `CslibFrontier.Foundations.Quantum.LiebRobinson` and the exact discrete causal light
cones in `CslibFrontier.Computability.Circuit.Quantum.LocalLightCone`.

## Main definitions

* `Cslib.Quantum.expectVal`, `Cslib.Quantum.connectedCorr`: pure-state expectation values
  `⟨ψ| A |ψ⟩` and connected two-point correlation functions
  `⟨ψ| A B |ψ⟩ - ⟨ψ| A |ψ⟩ ⟨ψ| B |ψ⟩`.
* `Cslib.Quantum.piProdState`: arbitrary unentangled product state `⨂_{i : Fin n} φ i` on `n`
  qudits or qubits (`Fin n → α`).
* `Cslib.Quantum.ghzState`: the `n`-qubit GHZ / cat state `(|0^n⟩ + |1^n⟩) / √2`.

## Main results

* `Cslib.Quantum.expectVal_mul_piProdState_of_disjoint`,
  `Cslib.Quantum.connectedCorr_piProdState_qubit_eq_zero`: product states have zero connected
  correlations between disjoint-support observables.
* `Cslib.Quantum.norm_connectedCorr_sub_le`,
  `Cslib.Quantum.norm_connectedCorr_sub_le_of_fidelity`: Lipschitz and fidelity stability of
  connected two-point correlations.
* `Cslib.Quantum.layeredLocalCircuit_depth_lb_of_connectedCorr`,
  `Cslib.Quantum.layeredLocalCircuit_ext_depth_lb_of_connectedCorr`: unconditional discrete depth
  lower bounds `L ≤ 2 r · depth` from long-range connected correlations, including approximate
  fidelity and arbitrary distance-preserving product ancillas.
* `Cslib.Quantum.ghz_depth_lower_bound`, `Cslib.Quantum.ghz_ext_depth_lower_bound`: unconditional
  fidelity-tolerant `n - 1 ≤ 2 r · depth` depth lower bounds for the infinite `n`-qubit 1D GHZ
  family on `SimpleGraph.pathGraph n` (`n ≥ 1`, with or without product ancillas).
* `Cslib.Quantum.code_state_prep_exists_ball_card_ge_distance`,
  `Cslib.Quantum.code_state_prep_degree_depth_lb`,
  `Cslib.Quantum.code_state_prep_pathGraph_depth_lb`,
  `Cslib.Quantum.code_state_bipartite_depth_lb`: unconditional ball-volume, bounded-degree, 1D
  linear, and bipartite depth lower bounds for preparing any code state of a distance-`d` QECC
  with `2 ≤ codeDim P`.
* `Cslib.Quantum.bhv_connectedCorr_le`, `Cslib.Quantum.bhv_state_prep_time_lower_bound`,
  `Cslib.Quantum.bhv_state_prep_time_linear_lb`, `Cslib.Quantum.bhv_ghz_time_lower_bound`:
  continuous-time correlation-decay and linear state-preparation time lower bounds for
  time-independent finite-range local Hermitian Hamiltonians `e^{-i t H}` starting from product
  states (`χ = 0`), specializing the unnumbered connected-correlation bound following Eq. (2) and
  the GHZ state-preparation application on pp. 2–3 of
  [Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006] (`arXiv:quant-ph/0603121v1`),
  which treats time-dependent local Hamiltonians `H(t)` and finite correlation length `χ`.

## References

* [S. Bravyi, M. B. Hastings, and F. Verstraete, *Lieb-Robinson bounds and the generation of
  correlations and topological quantum order*][BravyiHastingsVerstraete2006],
  Phys. Rev. Lett. 97 (2006), 050401 (`arXiv:quant-ph/0603121v1`, pp. 2–3).
* [E. H. Lieb and D. W. Robinson, *The finite group velocity of quantum spin
  systems*][LiebRobinson1972], Commun. Math. Phys. 28 (1972), 251-257.
* [B. Nachtergaele and R. Sims, *Lieb-Robinson bounds and the exponential clustering
  theorem*][NachtergaeleSims2006], Commun. Math. Phys. 265 (2006), 119-130.
-/

public section

namespace Cslib.Quantum

open Matrix Finset SimpleGraph Cslib.Quantum.ErrorCorrection
open scoped Matrix.Norms.L2Operator InnerProductSpace Kronecker

/-! ### Expectation values, connected correlations, product states, and stability -/

section Correlations

variable {ι : Type*} [Fintype ι]

/-- Pure-state expectation value `⟨ψ| A |ψ⟩ = star ψ ⬝ᵥ (A *ᵥ ψ)`.

Kept distinct from `Cslib.Quantum.AlgState.vector` (which bundles `‖ψ‖ = 1` and `[DecidableEq ι]`
into a positive linear functional on the `C*`-algebra module) so unnormalized vectors and algebraic
rewrites (`expectVal_mulVec`, `expectVal_eq_of_proj_sandwich_eq_smul`) need neither norm proofs nor
`DecidableEq` threading. -/
@[expose] noncomputable def expectVal (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) : ℂ :=
  star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp)

/-- Connected two-point correlation function `⟨ψ| A B |ψ⟩ - ⟨ψ| A |ψ⟩ ⟨ψ| B |ψ⟩`. -/
@[expose] noncomputable def connectedCorr (ψ : EuclideanSpace ℂ ι) (A B : Matrix ι ι ℂ) : ℂ :=
  expectVal ψ (A * B) - expectVal ψ A * expectVal ψ B

/-- Arbitrary `n`-site unentangled product state `⨂_{i : Fin n} φ i` on local basis `α`. -/
@[expose] noncomputable def piProdState {n : ℕ} {α : Type*}
    (φ : Fin n → EuclideanSpace ℂ α) : EuclideanSpace ℂ (Fin n → α) :=
  WithLp.toLp 2 fun x => ∏ i : Fin n, (φ i).ofLp (x i)

@[simp] theorem piProdState_apply {n : ℕ} {α : Type*}
    (φ : Fin n → EuclideanSpace ℂ α) (x : Fin n → α) :
    (piProdState φ).ofLp x = ∏ i : Fin n, (φ i).ofLp (x i) :=
  rfl

theorem norm_piProdState {n : ℕ} {α : Type*} [Fintype α]
    (φ : Fin n → EuclideanSpace ℂ α) :
    ‖piProdState φ‖ = ∏ i : Fin n, ‖φ i‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, piProdState_apply, norm_prod, ← Finset.prod_pow,
    Fintype.prod_sum]

theorem norm_piProdState_eq_one {n : ℕ} {α : Type*} [Fintype α]
    {φ : Fin n → EuclideanSpace ℂ α} (hφ : ∀ i, ‖φ i‖ = 1) :
    ‖piProdState φ‖ = 1 :=
  norm_piProdState φ ▸ Finset.prod_eq_one fun i _ => hφ i

theorem expectVal_eq_inner [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    expectVal ψ A = ⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ⟫_ℂ := by
  rw [expectVal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem expectVal_smul_unit {z : ℂ} (hz : ‖z‖ = 1) (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    expectVal (z • ψ) A = expectVal ψ A := by
  have hzz : star z * z = 1 := by simp [Complex.conj_mul', hz]
  simp only [expectVal, WithLp.ofLp_smul, star_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  linear_combination (star ψ.ofLp ⬝ᵥ A *ᵥ ψ.ofLp) * hzz

theorem connectedCorr_smul_unit {z : ℂ} (hz : ‖z‖ = 1) (ψ : EuclideanSpace ℂ ι)
    (A B : Matrix ι ι ℂ) :
    connectedCorr (z • ψ) A B = connectedCorr ψ A B := by
  simp only [connectedCorr, expectVal_smul_unit hz]

theorem expectVal_sub (ψ : EuclideanSpace ℂ ι) (A B : Matrix ι ι ℂ) :
    expectVal ψ (A - B) = expectVal ψ A - expectVal ψ B := by
  simp only [expectVal, Matrix.sub_mulVec, dotProduct_sub]

private theorem norm_inner_toEuclideanCLM_le [DecidableEq ι] (A : Matrix ι ι ℂ)
    (u v : EuclideanSpace ℂ ι) :
    ‖⟪u, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A v⟫_ℂ‖ ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  calc ‖⟪u, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A v⟫_ℂ‖
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖v‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by
        rw [show ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ = ‖A‖ from
          (Matrix.l2_opNorm_def A).symm]
        ring

theorem norm_expectVal_le [DecidableEq ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (A : Matrix ι ι ℂ) :
    ‖expectVal ψ A‖ ≤ ‖A‖ := by
  simpa only [expectVal_eq_inner, hψ, mul_one] using norm_inner_toEuclideanCLM_le A ψ ψ

private theorem norm_connectedCorr_le_two_mul [DecidableEq ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (A B : Matrix ι ι ℂ) :
    ‖connectedCorr ψ A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have h1 := (norm_expectVal_le hψ (A * B)).trans (Matrix.l2_opNorm_mul A B)
  have h2 : ‖expectVal ψ A‖ * ‖expectVal ψ B‖ ≤ ‖A‖ * ‖B‖ := by
    gcongr <;> exact norm_expectVal_le hψ _
  have h3 := norm_sub_le (expectVal ψ (A * B)) (expectVal ψ A * expectVal ψ B)
  rw [norm_mul] at h3
  rw [connectedCorr]
  linarith

theorem expectVal_mulVec (ψ : EuclideanSpace ℂ ι) (U A : Matrix ι ι ℂ) :
    expectVal (WithLp.toLp 2 (U *ᵥ ψ.ofLp)) A = expectVal ψ (Uᴴ * A * U) := by
  simp only [expectVal, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
  congr 1
  rw [← Matrix.conjTranspose_conjTranspose U, ← Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

theorem expectVal_unitary [DecidableEq ι] (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (A : Matrix ι ι ℂ) :
    expectVal (unitaryEquiv U ψ) A =
      expectVal ψ ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) :=
  expectVal_mulVec ψ (U : Matrix ι ι ℂ) A

theorem connectedCorr_unitary [DecidableEq ι] (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (A B : Matrix ι ι ℂ) :
    connectedCorr (unitaryEquiv U ψ) A B =
      connectedCorr ψ ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ))
        ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  have hprod : ((U : Matrix ι ι ℂ)ᴴ * A * U) * ((U : Matrix ι ι ℂ)ᴴ * B * U) =
      (U : Matrix ι ι ℂ)ᴴ * (A * B) * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ), hUU, Matrix.one_mul]
  simp only [connectedCorr, expectVal_unitary, ← hprod]

/-- Reindexing states and operators along an equivalence preserves expectation values. -/
theorem expectVal_reindexVec {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    expectVal (reindexVec e ψ) (A.submatrix e.symm e.symm) = expectVal ψ A := by
  simp only [expectVal, dotProduct, mulVec, Pi.star_apply, reindexVec_apply,
    Matrix.submatrix_apply]
  refine Fintype.sum_equiv e.symm _ _ fun x => ?_
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Reindexing states and operators along an equivalence preserves connected correlations. -/
theorem connectedCorr_reindexVec {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    (ψ : EuclideanSpace ℂ ι) (A B : Matrix ι ι ℂ) :
    connectedCorr (reindexVec e ψ) (A.submatrix e.symm e.symm) (B.submatrix e.symm e.symm) =
      connectedCorr ψ A B := by
  simp only [connectedCorr, Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm,
    expectVal_reindexVec]

/-- On a code state fixed by a code projector `P`, if `P * O * P = c • P` then `⟨η| O |η⟩ = c`. -/
theorem expectVal_eq_of_proj_sandwich_eq_smul {P O : Matrix ι ι ℂ} {c : ℂ}
    (hP : IsCodeProjector P) (hO : P * O * P = c • P)
    {η : EuclideanSpace ℂ ι} (hη : P *ᵥ η.ofLp = η.ofLp) (hη_norm : ‖η‖ = 1) :
    expectVal η O = c := by
  have hsand := expectVal_mulVec η P O
  rw [hP.conjTranspose_eq, hη, WithLp.toLp_ofLp, hO] at hsand
  simpa only [expectVal, Matrix.smul_mulVec, hη, dotProduct_smul, smul_eq_mul,
    star_dotProduct_self_eq_one hη_norm, mul_one] using hsand

/-- **Product-state correlation factorization (qudits)**: on any normalized product state,
expectation values of products of disjoint-support operators factorize. -/
theorem expectVal_mul_piProdState_of_disjoint {n q : ℕ}
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {S T : Finset (Fin n)} (hST : Disjoint S T)
    {A B : QuditOp n q} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) :
    expectVal (piProdState φ) (A * B) =
      expectVal (piProdState φ) A * expectVal (piProdState φ) B := by
  obtain ⟨A₀, rfl⟩ := hA
  obtain ⟨B₀, rfl⟩ := hB
  let e : QuditConfig n q ≃ (S → Fin q) × ({i : Fin n // i ∉ S} → Fin q) :=
    Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin q)
  let subProd {α : Type} [Fintype α] (f : α → Fin n) : EuclideanSpace ℂ (α → Fin q) :=
    WithLp.toLp 2 fun u => ∏ i : α, (φ (f i)).ofLp (u i)
  have hexp_one {α : Type} [Fintype α] [DecidableEq α] (f : α → Fin n) :
      expectVal (subProd f) 1 = 1 := by
    simp only [expectVal, subProd, Matrix.one_mulVec, dotProduct, Pi.star_apply, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun (i : α) (a : Fin q) => star ((φ (f i)).ofLp a) * (φ (f i)).ofLp a]
    exact Finset.prod_eq_one fun i _ => star_dotProduct_self_eq_one (hφ (f i))
  let ψ₁ : EuclideanSpace ℂ (S → Fin q) := subProd Subtype.val
  let ψ₂ : EuclideanSpace ℂ ({i : Fin n // i ∉ S} → Fin q) := subProd Subtype.val
  have hψ₁ : expectVal ψ₁ 1 = 1 := hexp_one _
  have hψ₂ : expectVal ψ₂ 1 = 1 := hexp_one _
  have hstate : reindexVec e (piProdState φ) = prodState ψ₁ ψ₂ := by
    ext ⟨u, v⟩
    simp only [reindexVec_apply, piProdState_apply, prodState_apply, ψ₁, ψ₂, subProd]
    rw [← (Equiv.sumCompl (· ∈ S)).prod_comp fun i => (φ i).ofLp (e.symm (u, v) i),
      Fintype.prod_sum_type]
    congr 1 <;> exact Finset.prod_congr (Finset.ext fun _ => by simp) fun i _ => by
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have hA_sub : (liftOp S A₀).submatrix e.symm e.symm = A₀ ⊗ₖ 1 := by
    ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    simp only [Matrix.submatrix_apply, liftOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      funext_iff, Subtype.forall, mul_ite, mul_one, mul_zero, e,
      Equiv.piEquivPiSubtypeProd_symm_apply]
    refine if_congr (forall₂_congr fun i hi => by simp only [hi, ↓reduceDIte]) ?_ rfl
    congr 1 <;> ext i <;> simp only [i.property, ↓reduceDIte]
  let B₂ : Matrix ({i : Fin n // i ∉ S} → Fin q) ({i : Fin n // i ∉ S} → Fin q) ℂ := fun u v =>
    if ∀ i : {i : Fin n // i ∉ S}, i.val ∉ T → u i = v i then
      B₀ (fun j => u ⟨j.val, Finset.disjoint_right.mp hST j.property⟩)
        (fun j => v ⟨j.val, Finset.disjoint_right.mp hST j.property⟩)
    else 0
  have hB_sub : (liftOp T B₀).submatrix e.symm e.symm = 1 ⊗ₖ B₂ := by
    ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    rw [Matrix.submatrix_apply, liftOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp only [B₂, funext_iff, Subtype.forall, ite_mul, one_mul, zero_mul, ← ite_and, e,
      Equiv.piEquivPiSubtypeProd_symm_apply]
    refine if_congr ?_ ?_ rfl
    · refine ⟨fun h => ⟨fun i hi => ?_, fun i hi hiT => ?_⟩, fun ⟨h1, h2⟩ i hiT => ?_⟩
      · simpa only [hi, ↓reduceDIte] using h i (Finset.disjoint_left.mp hST hi)
      · simpa only [hi, ↓reduceDIte] using h i hiT
      · by_cases hi : i ∈ S
        · simpa only [hi, ↓reduceDIte] using h1 i hi
        · simpa only [hi, ↓reduceDIte] using h2 i hi hiT
    · congr 1 <;> ext j <;> simp only [Finset.disjoint_right.mp hST j.property, ↓reduceDIte]
  have hkron (M : Matrix (S → Fin q) (S → Fin q) ℂ)
      (N : Matrix ({i : Fin n // i ∉ S} → Fin q) ({i : Fin n // i ∉ S} → Fin q) ℂ) :
      expectVal (prodState ψ₁ ψ₂) (M ⊗ₖ N) = expectVal ψ₁ M * expectVal ψ₂ N := by
    simp only [expectVal, kronecker_mulVec_prodState, dotProduct, prodState_apply, Pi.star_apply,
      star_mul', Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← expectVal_reindexVec e (piProdState φ) (liftOp S A₀ * liftOp T B₀),
    ← expectVal_reindexVec e (piProdState φ) (liftOp S A₀),
    ← expectVal_reindexVec e (piProdState φ) (liftOp T B₀),
    (Matrix.submatrix_mul_equiv (liftOp S A₀) (liftOp T B₀) e.symm e.symm e.symm).symm,
    hstate, hA_sub, hB_sub, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    hkron, hkron, hkron, hψ₁, hψ₂, mul_one, one_mul]

theorem connectedCorr_piProdState_eq_zero {n q : ℕ}
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {S T : Finset (Fin n)} (hST : Disjoint S T)
    {A B : QuditOp n q} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) :
    connectedCorr (piProdState φ) A B = 0 := by
  rw [connectedCorr, expectVal_mul_piProdState_of_disjoint hφ hST hA hB, sub_self]

private theorem reindexVec_qubitConfigEquiv_piProdState {n : ℕ}
    (φ : Fin n → EuclideanSpace ℂ Bool) :
    reindexVec (qubitConfigEquiv n) (piProdState φ) =
      piProdState (fun i => reindexVec finTwoEquiv.symm (φ i)) := by
  ext x
  simp only [reindexVec_apply, piProdState_apply, Equiv.symm_symm]
  rfl

/-- **Product-state correlation factorization (qubits)**: on any normalized qubit product state,
disjoint-support observables have zero connected correlation. -/
theorem connectedCorr_piProdState_qubit_eq_zero {n : ℕ}
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {S T : Finset (Fin n)} (hST : Disjoint S T)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn T B) :
    connectedCorr (piProdState φ) A B = 0 := by
  rw [← connectedCorr_reindexVec (qubitConfigEquiv n), reindexVec_qubitConfigEquiv_piProdState]
  exact connectedCorr_piProdState_eq_zero
    (fun i => by rw [LinearIsometryEquiv.norm_map, hφ i]) hST hA hB

/-- Lipschitz stability of pure-state expectation values on unit vectors:
`|⟨ψ| A |ψ⟩ - ⟨φ| A |φ⟩| ≤ 2 ‖A‖ ‖ψ - φ‖`. -/
theorem norm_expectVal_sub_le [DecidableEq ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (A : Matrix ι ι ℂ) :
    ‖expectVal ψ A - expectVal φ A‖ ≤ 2 * ‖A‖ * ‖ψ - φ‖ := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  have hsplit : expectVal ψ A - expectVal φ A = ⟪ψ - φ, T ψ⟫_ℂ + ⟪φ, T (ψ - φ)⟫_ℂ := by
    simp only [expectVal_eq_inner, T, inner_sub_left, map_sub, inner_sub_right]
    ring
  have h1 := norm_inner_toEuclideanCLM_le A (ψ - φ) ψ
  have h2 := norm_inner_toEuclideanCLM_le A φ (ψ - φ)
  rw [hψ, mul_one] at h1
  rw [hφ, mul_one] at h2
  rw [hsplit]
  linarith [norm_add_le ⟪ψ - φ, T ψ⟫_ℂ ⟪φ, T (ψ - φ)⟫_ℂ]

/-- Lipschitz stability of connected two-point correlations on unit vectors:
`|C_ψ(A, B) - C_φ(A, B)| ≤ 6 ‖A‖ ‖B‖ ‖ψ - φ‖`. -/
theorem norm_connectedCorr_sub_le [DecidableEq ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (A B : Matrix ι ι ℂ) :
    ‖connectedCorr ψ A B - connectedCorr φ A B‖ ≤ 6 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ := by
  have hsplit : connectedCorr ψ A B - connectedCorr φ A B =
      (expectVal ψ (A * B) - expectVal φ (A * B)) -
        ((expectVal ψ A - expectVal φ A) * expectVal ψ B +
          expectVal φ A * (expectVal ψ B - expectVal φ B)) := by
    simp only [connectedCorr]
    ring
  have hAB : ‖expectVal ψ (A * B) - expectVal φ (A * B)‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ :=
    (norm_expectVal_sub_le hψ hφ (A * B)).trans <| by
      nlinarith [Matrix.l2_opNorm_mul A B, norm_nonneg (ψ - φ)]
  have hA : ‖(expectVal ψ A - expectVal φ A) * expectVal ψ B‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ := by
    rw [norm_mul]
    nlinarith [norm_expectVal_sub_le hψ hφ A, norm_expectVal_le hψ B, norm_nonneg (expectVal ψ B),
      norm_nonneg (expectVal ψ A - expectVal φ A), norm_nonneg A, norm_nonneg (ψ - φ)]
  have hB : ‖expectVal φ A * (expectVal ψ B - expectVal φ B)‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ := by
    rw [norm_mul]
    nlinarith [norm_expectVal_le hφ A, norm_expectVal_sub_le hψ hφ B, norm_nonneg (expectVal φ A),
      norm_nonneg (expectVal ψ B - expectVal φ B), norm_nonneg A]
  rw [hsplit]
  exact (norm_sub_le _ _).trans <| (add_le_add le_rfl (norm_add_le _ _)).trans (by linarith)

/-- Fidelity stability of connected two-point correlations:
`1 - ε ≤ |⟨ψ, φ⟩|²` implies `|C_ψ(A, B) - C_φ(A, B)| ≤ 6 ‖A‖ ‖B‖ √(2 ε)`. -/
theorem norm_connectedCorr_sub_le_of_fidelity [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {ε : ℝ} (hfid : 1 - ε ≤ ‖⟪ψ, φ⟫_ℂ‖ ^ 2) (A B : Matrix ι ι ℂ) :
    ‖connectedCorr ψ A B - connectedCorr φ A B‖ ≤ 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) := by
  set a := ⟪ψ, φ⟫_ℂ
  let z : ℂ := if a = 0 then 1 else a / ‖a‖
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    split_ifs with ha
    · exact norm_one
    · simp [div_self (norm_ne_zero_iff.mpr ha)]
  have hre : (⟪z • ψ, φ⟫_ℂ).re = ‖a‖ := by
    rw [inner_smul_left]
    change (starRingEnd ℂ z * a).re = ‖a‖
    dsimp only [z]
    split_ifs with ha
    · simp [ha]
    · have hconj : starRingEnd ℂ (a / ‖a‖) * a = ‖a‖ := by
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq]
        exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))
      simpa only [Complex.ofReal_re] using congrArg Complex.re hconj
  have hdist : ‖z • ψ - φ‖ ≤ Real.sqrt (2 * ε) := by
    have ha1 : ‖a‖ ≤ 1 := by simpa only [hψ, hφ, mul_one] using norm_inner_le_norm ψ φ
    have hsq : ‖z • ψ - φ‖ ^ 2 = 2 - 2 * ‖a‖ := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hz, one_mul, hψ, hφ, RCLike.re_to_complex, hre]
      ring
    exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg a])
  rw [← connectedCorr_smul_unit hz]
  have hzψ : ‖z • ψ‖ = 1 := by rw [norm_smul, hz, hψ, mul_one]
  exact (norm_connectedCorr_sub_le hzψ hφ A B).trans (by gcongr)

end Correlations

/-! ### Discrete unconditional state-preparation depth lower bounds -/

section DiscreteDepthLB

variable {n : ℕ}

theorem expectVal_tensorExt_liftToExt {N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (ψ_sys : Qubits n)
    {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc : ‖ψ_anc‖ = 1) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    expectVal (tensorExt ext ψ_sys ψ_anc) (liftToExt ext A) = expectVal ψ_sys A := by
  rw [expectVal_eq_inner, expectVal_eq_inner,
    show Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A)
        (tensorExt ext ψ_sys ψ_anc) =
      tensorExt ext (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A ψ_sys) ψ_anc from
      WithLp.ofLp_injective 2 (liftToExt_mulVec_tensorExt ext A ψ_sys ψ_anc),
    tensorExt, tensorExt, LinearIsometryEquiv.inner_map_map, inner_prodState,
    inner_self_eq_norm_sq_to_K, hanc]
  simp only [one_pow, map_one, mul_one]

theorem connectedCorr_tensorExt_liftToExt {N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (ψ_sys : Qubits n)
    {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc : ‖ψ_anc‖ = 1) (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    connectedCorr (tensorExt ext ψ_sys ψ_anc) (liftToExt ext A) (liftToExt ext B) =
      connectedCorr ψ_sys A B := by
  simp only [connectedCorr, ← liftToExt_mul, expectVal_tensorExt_liftToExt ext ψ_sys hanc]

/-- **Zero connected correlations outside the causal light cone (arbitrary product states)**:
a layered `r`-local circuit `C` of depth `T` acting on any normalized product state
`piProdState φ` produces zero connected correlation between observables separated by graph
distance `> 2 r T` ([Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006]). -/
theorem connectedCorr_layeredLocalCircuit_eq_zero {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    connectedCorr (C.toCircuit.eval (piProdState φ)) A B = 0 := by
  rw [Circuit.eval, connectedCorr_unitary]
  obtain ⟨hdisj, hA', hB', -⟩ := layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt C hA hB hdist
  exact connectedCorr_piProdState_qubit_eq_zero hφ hdisj hA' hB'

/-- **Unconditional discrete depth lower bound from connected correlations (approximate fidelity)**:
preparing any unit state `ψ` up to fidelity `1 - ε` from an arbitrary product state via a layered
`r`-local circuit on `G` requires `L ≤ 2 r · C.depth` whenever `ψ` exhibits connected correlation
exceeding `6 ‖A‖ ‖B‖ √(2 ε)` between regions at distance at least `L`. -/
theorem layeredLocalCircuit_depth_lb_of_connectedCorr {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) {ε : ℝ}
    (hfid : 1 - ε ≤ ‖⟪C.toCircuit.eval (piProdState φ), ψ⟫_ℂ‖ ^ 2)
    (hcorr : 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) < ‖connectedCorr ψ A B‖) :
    L ≤ 2 * r * C.depth := by
  by_contra hlt
  push Not at hlt
  have hzero := connectedCorr_layeredLocalCircuit_eq_zero C hφ hA hB fun u hu v hv =>
    lt_of_lt_of_le (Nat.cast_lt.mpr hlt) ((le_setEdist_iff G X Y L).mp hL u hu v hv)
  have hstab := norm_connectedCorr_sub_le_of_fidelity
    (by rw [Circuit.norm_eval, norm_piProdState_eq_one hφ]) hψ hfid A B
  rw [hzero, zero_sub, norm_neg] at hstab
  linarith

/-- **Unconditional discrete depth lower bound with arbitrary product ancillas**: on any
distance-preserving graph extension `ext : DistancePreservingExt G N`, preparing a unit state `ψ`
up to fidelity `1 - ε` from any `N`-qubit product state requires `L ≤ 2 r · C.depth` whenever `ψ`
exhibits connected correlation exceeding `6 ‖A‖ ‖B‖ √(2 ε)` between lifted observables `A` (on `X`)
and `B` (on `Y`) separated by distance at least `L` in `G`. -/
theorem layeredLocalCircuit_ext_depth_lb_of_connectedCorr {N : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ}
    (ext : DistancePreservingExt G N) (C : LayeredLocalCircuit ext.graph r)
    {φ : Fin N → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    {ψ : Qubits N} (hψ : ‖ψ‖ = 1) {ε : ℝ}
    (hfid : 1 - ε ≤ ‖⟪C.toCircuit.eval (piProdState φ), ψ⟫_ℂ‖ ^ 2)
    (hcorr : 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) <
      ‖connectedCorr ψ (liftToExt ext A) (liftToExt ext B)‖) :
    L ≤ 2 * r * C.depth :=
  layeredLocalCircuit_depth_lb_of_connectedCorr C hφ
    ((le_setEdist_iff _ _ _ _).mpr fun u' hu' v' hv' => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hu'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
      exact ((le_setEdist_iff G X Y L).mp hL u hu v hv).trans (ext.edist_le u v))
    (liftToExt_qubitSupportedOn ext hA) (liftToExt_qubitSupportedOn ext hB) hψ hfid
    (by rwa [norm_liftToExt, norm_liftToExt])

end DiscreteDepthLB

/-! ### Application 1: Infinite `n`-qubit 1D GHZ / cat state family -/

section GHZFamily

/-- The `n`-qubit GHZ / cat state `(|0^n⟩ + |1^n⟩) / √2`. -/
@[expose] noncomputable def ghzState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun x =>
    if x = (fun _ => false) ∨ x = (fun _ => true) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

@[simp] theorem ghzState_apply (n : ℕ) (x : Fin n → Bool) :
    (ghzState n).ofLp x =
      if x = (fun _ => false) ∨ x = (fun _ => true) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
  rfl

private theorem sum_ghz_pair {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Bool) → α)
    (hf : ∀ x, x ≠ (fun _ => false) → x ≠ (fun _ => true) → f x = 0) :
    ∑ x : Fin n → Bool, f x = f (fun _ => false) + f (fun _ => true) := by
  rw [← Finset.sum_subset (Finset.subset_univ {(fun _ => false), (fun _ => true)}) fun x _ hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2,
    Finset.sum_pair fun h => Bool.false_ne_true (congrFun h ⟨0, hn⟩)]

theorem norm_ghzState {n : ℕ} (hn : 1 ≤ n) : ‖ghzState n‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, sum_ghz_pair hn _ fun x h0 h1 => by
    simp [not_or.mpr ⟨h0, h1⟩]]
  simp only [ghzState_apply, true_or, or_true, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem singleQubitOp_mulVec_apply {n : ℕ} (i : Fin n) (M : Matrix Bool Bool ℂ)
    (v : (Fin n → Bool) → ℂ) (y : Fin n → Bool) :
    (singleQubitOp i M *ᵥ v) y = ∑ b : Bool, M (y i) b * v (Function.update y i b) := by
  simp only [mulVec, dotProduct, singleQubitOp_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Function.update y i)))
    fun x _ hx => by
      have hne : ¬ ∀ j, j ≠ i → y j = x j := fun h => hx <| Finset.mem_image.mpr
        ⟨x i, Finset.mem_univ _, funext fun j => by by_cases hj : j = i <;> simp [hj, h]⟩
      rw [ite_eq_right hne, zero_mul],
    Finset.sum_image fun _ _ _ _ h => by simpa only [Function.update_self] using congrFun h i]
  exact Finset.sum_congr rfl fun b _ => by
    rw [ite_eq_left fun j hj => (Function.update_of_ne hj b y).symm, Function.update_self]

private theorem singleQubitOp_pauliZ_mulVec {n : ℕ} (i : Fin n) (v : (Fin n → Bool) → ℂ)
    (y : Fin n → Bool) :
    (singleQubitOp i pauliZ *ᵥ v) y = (if y i then -1 else 1) * v y := by
  rw [singleQubitOp_mulVec_apply, Fintype.sum_bool]
  cases h : y i <;> simp [pauliZ_apply, ← h]

private theorem singleQubitOp_mul {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    singleQubitOp i (A * B) = singleQubitOp i A * singleQubitOp i B := by
  rw [singleQubitOp, singleQubitOp, singleQubitOp,
    Matrix.submatrix_mul_equiv (oneLocalOp i _) (oneLocalOp i _)
      (qubitConfigEquiv n) (qubitConfigEquiv n) (qubitConfigEquiv n),
    oneLocalOp_mul, Matrix.submatrix_mul_equiv A B finTwoEquiv finTwoEquiv finTwoEquiv]

private theorem singleQubitOp_conjTranspose {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) :
    (singleQubitOp i A)ᴴ = singleQubitOp i Aᴴ := by
  rw [singleQubitOp, singleQubitOp, Matrix.conjTranspose_submatrix, oneLocalOp_conjTranspose,
    Matrix.conjTranspose_submatrix]

private theorem singleQubitOp_pauliZ_mem_unitary {n : ℕ} (i : Fin n) :
    singleQubitOp i pauliZ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, singleQubitOp_conjTranspose,
    pauliZ_isHermitian.eq, ← singleQubitOp_mul, pauliZ_mul_self, singleQubitOp,
    Matrix.submatrix_one_equiv finTwoEquiv, oneLocalOp_one,
    Matrix.submatrix_one_equiv (qubitConfigEquiv n)]

private theorem norm_singleQubitOp_pauliZ {n : ℕ} (i : Fin n) :
    ‖singleQubitOp i pauliZ‖ = 1 :=
  CStarRing.norm_of_mem_unitary (singleQubitOp_pauliZ_mem_unitary i)

/-- The `n`-qubit GHZ state (`n ≥ 1`) has unit connected `Z₀ Z_{n-1}` correlation between its
endpoints. -/
theorem connectedCorr_ghzState_pauliZ {n : ℕ} (hn : 1 ≤ n) :
    connectedCorr (ghzState n)
      (singleQubitOp ⟨0, by omega⟩ pauliZ) (singleQubitOp ⟨n - 1, by omega⟩ pauliZ) = 1 := by
  have hdiag (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (c : (Fin n → Bool) → ℂ)
      (hc : ∀ x, (M *ᵥ (ghzState n).ofLp) x = c x * (ghzState n).ofLp x) :
      expectVal (ghzState n) M = (c (fun _ => false) + c (fun _ => true)) / 2 := by
    simp only [expectVal, dotProduct, Pi.star_apply, hc]
    rw [sum_ghz_pair hn _ fun x h0 h1 => by simp [not_or.mpr ⟨h0, h1⟩]]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [ghzState_apply, true_or, or_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    linear_combination (c (fun _ => false) + c (fun _ => true)) * hsq
  have hmul : ∀ x, ((singleQubitOp ⟨0, by omega⟩ pauliZ * singleQubitOp ⟨n - 1, by omega⟩ pauliZ) *ᵥ
      (ghzState n).ofLp) x =
      ((if x ⟨0, by omega⟩ then -1 else 1) * (if x ⟨n - 1, by omega⟩ then -1 else 1)) *
        (ghzState n).ofLp x := fun x => by
    rw [← Matrix.mulVec_mulVec, singleQubitOp_pauliZ_mulVec, singleQubitOp_pauliZ_mulVec]
    ring
  rw [connectedCorr, hdiag _ _ hmul,
    hdiag _ _ (fun x => singleQubitOp_pauliZ_mulVec ⟨0, by omega⟩ _ x),
    hdiag _ _ (fun x => singleQubitOp_pauliZ_mulVec ⟨n - 1, by omega⟩ _ x)]
  norm_num

/-- **Unconditional linear depth lower bound for the infinite `n`-qubit 1D GHZ family**:
preparing `ghzState n` (`n ≥ 1`) up to fidelity `1 - ε` with `6 √(2 ε) < 1` (including exact
preparation at `ε = 0`) on `SimpleGraph.pathGraph n` from any product state requires
`n - 1 ≤ 2 r · C.depth`. -/
theorem ghz_depth_lower_bound {n r : ℕ} (hn : 1 ≤ n)
    (C : LayeredLocalCircuit (SimpleGraph.pathGraph n) r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {ε : ℝ} (hε_lt : 6 * Real.sqrt (2 * ε) < 1)
    (hfid : 1 - ε ≤ ‖⟪C.toCircuit.eval (piProdState φ), ghzState n⟫_ℂ‖ ^ 2) :
    n - 1 ≤ 2 * r * C.depth :=
  layeredLocalCircuit_depth_lb_of_connectedCorr C hφ
    (le_of_eq (setEdist_pathGraph_endpoints hn).symm)
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ) (norm_ghzState hn) hfid <| by
      simpa only [connectedCorr_ghzState_pauliZ hn, norm_one, norm_singleQubitOp_pauliZ,
        mul_one] using hε_lt

/-- **Unconditional linear depth lower bound for 1D GHZ with arbitrary product ancillas**:
on any distance-preserving extension `ext` of `SimpleGraph.pathGraph n` (`n ≥ 1`), preparing
`|GHZ_n⟩ ⊗ |ψ_anc⟩` up to fidelity `1 - ε` (`6 √(2 ε) < 1`, including exact preparation at `ε = 0`)
from any `N`-qubit product state requires `n - 1 ≤ 2 r · C.depth`. -/
theorem ghz_ext_depth_lower_bound {n N r : ℕ} (hn : 1 ≤ n)
    (ext : DistancePreservingExt (SimpleGraph.pathGraph n) N)
    (C : LayeredLocalCircuit ext.graph r)
    {φ : Fin N → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc : ‖ψ_anc‖ = 1)
    {ε : ℝ} (hε_lt : 6 * Real.sqrt (2 * ε) < 1)
    (hfid : 1 - ε ≤ ‖⟪C.toCircuit.eval (piProdState φ),
      tensorExt ext (ghzState n) ψ_anc⟫_ℂ‖ ^ 2) :
    n - 1 ≤ 2 * r * C.depth :=
  layeredLocalCircuit_ext_depth_lb_of_connectedCorr ext C hφ
    (le_of_eq (setEdist_pathGraph_endpoints hn).symm)
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ)
    (by rw [norm_tensorExt, norm_ghzState hn, hanc, mul_one]) hfid <| by
      simpa only [connectedCorr_tensorExt_liftToExt ext (ghzState n) hanc,
        connectedCorr_ghzState_pauliZ hn, norm_one, norm_singleQubitOp_pauliZ, mul_one] using hε_lt

end GHZFamily

/-! ### Application 2: Distance-`d` QECC state-preparation depth lower bounds -/

section QECDepthLB

private theorem hasDistance_detects_qubit {n d : ℕ} {P : QuditOp n 2} (hd : HasDistance P d)
    {S : Finset (Fin n)} (hSd : S.card < d)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : QubitSupportedOn S M)
    {ψ : Qubits n}
    (hψ_code : P *ᵥ (reindexVec (qubitConfigEquiv n) ψ).ofLp =
      (reindexVec (qubitConfigEquiv n) ψ).ofLp)
    (hψ_norm : ‖ψ‖ = 1) :
    P * qubitToQuditOp M * P = expectVal ψ M • P := by
  obtain ⟨c, hc⟩ := hd.detects S hSd (qubitToQuditOp M) hM
  have hev := expectVal_eq_of_proj_sandwich_eq_smul hd.projector hc hψ_code
    (by rw [LinearIsometryEquiv.norm_map, hψ_norm])
  rw [qubitToQuditOp, expectVal_reindexVec] at hev
  rwa [← hev] at hc

private theorem singleQubitOp_pureState_mulVec_piProdState {n : ℕ}
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1) (i : Fin n) :
    singleQubitOp i (pureState (φ i)) *ᵥ (piProdState φ).ofLp = (piProdState φ).ofLp := by
  ext y
  rw [singleQubitOp_mulVec_apply]
  have hterm (b : Bool) : (piProdState φ).ofLp (Function.update y i b) =
      (φ i).ofLp b * ∏ j ∈ Finset.univ.erase i, (φ j).ofLp (y j) := by
    rw [piProdState_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    exact congrArg _ <| Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [hterm, ← mul_assoc, ← Finset.sum_mul]
  change (pureState (φ i) *ᵥ (φ i).ofLp) (y i) * _ = _
  rw [pureState_mulVec, star_dotProduct_self_eq_one (hφ i), one_smul, piProdState_apply,
    Finset.mul_prod_erase Finset.univ (fun j => (φ j).ofLp (y j)) (Finset.mem_univ i)]

/-- Any `n`-qubit vector fixed by every single-site rank-1 projector `|φ_i⟩⟨φ_i|` of a normalized
product state is a scalar multiple of `piProdState φ`. -/
private theorem eq_smul_piProdState_of_forall_pureState_mulVec {n : ℕ}
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1) (w : Qubits n)
    (hw : ∀ i : Fin n, singleQubitOp i (pureState (φ i)) *ᵥ w.ofLp = w.ofLp) :
    w = (star (piProdState φ).ofLp ⬝ᵥ w.ofLp) • piProdState φ := by
  have hswap (i : Fin n) (z : Fin n → Bool) (b : Bool) :
      (φ i).ofLp (z i) * w.ofLp (Function.update z i b) = (φ i).ofLp b * w.ofLp z := by
    have h1 := congrFun (hw i) (Function.update z i b)
    have h2 := congrFun (hw i) z
    simp only [singleQubitOp_mulVec_apply, pureState_apply, Function.update_self,
      Function.update_idem, mul_assoc, ← Finset.mul_sum] at h1 h2
    rw [← h1, ← h2]
    ring
  have hcross (x y : Fin n → Bool) :
      (piProdState φ).ofLp x * w.ofLp y = (piProdState φ).ofLp y * w.ofLp x := by
    suffices ∀ S : Finset (Fin n),
        (∏ i ∈ S, (φ i).ofLp (x i)) * w.ofLp (fun j => if j ∈ S then y j else x j) =
          (∏ i ∈ S, (φ i).ofLp (y i)) * w.ofLp x by
      simpa only [Finset.mem_univ, ↓reduceIte, piProdState_apply] using this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have hsw := hswap i (fun j => if j ∈ S then y j else x j) (y i)
      rw [ite_eq_right hi] at hsw
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        show (fun j => if j ∈ insert i S then y j else x j) =
          Function.update (fun j => if j ∈ S then y j else x j) i (y i) from
          funext fun j => by by_cases hj : j = i <;> simp [hj]]
      linear_combination (∏ j ∈ S, (φ j).ofLp (x j)) * hsw + (φ i).ofLp (y i) * ih
  ext y
  have h1 : (star (piProdState φ).ofLp ⬝ᵥ (piProdState φ).ofLp) * w.ofLp y = w.ofLp y := by
    rw [star_dotProduct_self_eq_one (norm_piProdState_eq_one hφ), one_mul]
  rw [← h1]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by
    linear_combination star ((piProdState φ).ofLp x) * hcross x y

/-- **Unconditional ball-volume lower bound for preparing QECC states**: if a layered `r`-local
circuit `C` on `G` prepares any code state of a distance-`d` quantum error-correcting code `P`
with `2 ≤ codeDim P` from an arbitrary product state, then at least one site `i : Fin n` has its
`r · C.depth`-ball containing at least `d` vertices. -/
theorem code_state_prep_exists_ball_card_ge_distance {n r d : ℕ}
    {P : QuditOp n 2} (hd : HasDistance P d)
    {G : SimpleGraph (Fin n)} (C : LayeredLocalCircuit G r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    (hcode : P *ᵥ (reindexVec (qubitConfigEquiv n) (C.toCircuit.eval (piProdState φ))).ofLp =
      (reindexVec (qubitConfigEquiv n) (C.toCircuit.eval (piProdState φ))).ofLp) :
    ∃ i : Fin n, d ≤ (graphBall G {i} (r * C.depth)).card := by
  by_contra hlt
  push Not at hlt
  let e := reindexVec (qubitConfigEquiv n)
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := C.toCircuit.matrix
  have hU'U : Uᴴ * U = 1 := by
    simpa only [U, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp C.toCircuit.matrix.property
  let ψ : Qubits n := C.toCircuit.eval (piProdState φ)
  have hφ_norm : ‖piProdState φ‖ = 1 := norm_piProdState_eq_one hφ
  have hψ_norm : ‖ψ‖ = 1 := by rw [Circuit.norm_eval, hφ_norm]
  let T := e.symm.trans (unitaryEquiv C.toCircuit.matrix⁻¹)
  have hcode_fix (i : Fin n) (χ : EuclideanSpace ℂ (QuditConfig n 2)) (hχ : P *ᵥ χ.ofLp = χ.ofLp) :
      singleQubitOp i (pureState (φ i)) *ᵥ (T χ).ofLp = (T χ).ofLp := by
    let Pi_i := singleQubitOp i (pureState (φ i))
    let Q := U * Pi_i * Uᴴ
    have hPi := IsCodeProjector.of_pureState (hφ i)
    have hPi_proj : IsCodeProjector Pi_i :=
      ⟨by rw [IsHermitian, singleQubitOp_conjTranspose, hPi.conjTranspose_eq],
       by rw [← singleQubitOp_mul, hPi.idempotent]⟩
    have hc := hasDistance_detects_qubit hd (hlt i)
      (layeredLocalCircuit_forward_supportedOn C
        (qubitSupportedOn_singleQubitOp i (pureState (φ i))))
      hcode hψ_norm
    have hQψ : Q *ᵥ ψ.ofLp = ψ.ofLp := by
      change (U * Pi_i * Uᴴ) *ᵥ (U *ᵥ (piProdState φ).ofLp) = U *ᵥ (piProdState φ).ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU'U, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, singleQubitOp_pureState_mulVec_piProdState hφ i]
    rw [expectVal, hQψ, star_dotProduct_self_eq_one hψ_norm, one_smul] at hc
    have hQχ : Q *ᵥ (e.symm χ).ofLp = (e.symm χ).ofLp := by
      change (U * Pi_i * Uᴴ) *ᵥ (χ.ofLp ∘ qubitConfigEquiv n) = χ.ofLp ∘ qubitConfigEquiv n
      simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id, Equiv.symm_symm] using
        congrArg (· ∘ qubitConfigEquiv n) <| hd.projector.mulVec_eq_self_of_proj_sandwich
          ((hPi_proj.conj_unitary C.toCircuit.matrix.property).submatrix_equiv _) hc hχ
    change Pi_i *ᵥ (Uᴴ *ᵥ (e.symm χ).ofLp) = Uᴴ *ᵥ (e.symm χ).ofLp
    rw [Matrix.mulVec_mulVec,
      show Pi_i * Uᴴ = Uᴴ * Q by simp only [Q, ← Matrix.mul_assoc, hU'U, Matrix.one_mul],
      ← Matrix.mulVec_mulVec, hQχ]
  obtain ⟨v, horth, hv_code, -⟩ := hd.projector.exists_orthonormalBasis
  have hK := hd.nontrivial
  let c (k : Fin (codeDim P)) := star (piProdState φ).ofLp ⬝ᵥ (T (v k)).ofLp
  have hc (k) : T (v k) = c k • piProdState φ :=
    eq_smul_piProdState_of_forall_pureState_mulVec hφ _ fun i => hcode_fix i _ (hv_code k)
  have hnorm (k) : ‖c k‖ = 1 := by
    simpa only [hc k, norm_smul, hφ_norm, mul_one] using (T.norm_map (v k)).trans (horth.1 k)
  have hinner := (T.inner_map_map (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)).trans <|
    horth.2 (Fin.ne_of_val_ne Nat.zero_ne_one)
  rw [hc, hc, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ_norm] at hinner
  simpa only [one_pow, map_one, mul_one, norm_mul, RCLike.norm_conj, hnorm, norm_zero,
    one_ne_zero] using congrArg norm hinner

/-- **Bounded-degree logarithmic depth lower bound for distance-`d` QECC state preparation**:
on any graph of maximum degree at most `Δ`, preparing a code state of a distance-`d` QECC with
`2 ≤ codeDim P` from a product state requires `d ≤ (Δ + 1) ^ (r * C.depth)`. -/
theorem code_state_prep_degree_depth_lb {n r d Δ : ℕ}
    {P : QuditOp n 2} (hd : HasDistance P d)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (C : LayeredLocalCircuit G r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    (hcode : P *ᵥ (reindexVec (qubitConfigEquiv n) (C.toCircuit.eval (piProdState φ))).ofLp =
      (reindexVec (qubitConfigEquiv n) (C.toCircuit.eval (piProdState φ))).ofLp) :
    d ≤ (Δ + 1) ^ (r * C.depth) := by
  obtain ⟨i, hi⟩ := code_state_prep_exists_ball_card_ge_distance hd C hφ hcode
  simpa only [Finset.card_singleton, one_mul] using
    hi.trans (card_graphBall_le G hΔ {i} (r * C.depth))

/-- **Unconditional 1D linear depth lower bound for distance-`d` QECC state preparation**:
on `SimpleGraph.pathGraph n`, preparing any code state of a distance-`d` QECC with `2 ≤ codeDim P`
from an arbitrary product state requires `d - 1 ≤ 2 * r * C.depth`. -/
theorem code_state_prep_pathGraph_depth_lb {n r d : ℕ}
    {P : QuditOp n 2} (hd : HasDistance P d)
    (C : LayeredLocalCircuit (SimpleGraph.pathGraph n) r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    (hcode : P *ᵥ (reindexVec (qubitConfigEquiv n) (C.toCircuit.eval (piProdState φ))).ofLp =
      (reindexVec (qubitConfigEquiv n) (C.toCircuit.eval (piProdState φ))).ofLp) :
    d - 1 ≤ 2 * r * C.depth := by
  obtain ⟨i, hi⟩ := code_state_prep_exists_ball_card_ge_distance hd C hφ hcode
  have h1 := hi.trans (card_graphBall_pathGraph_singleton_le n i (r * C.depth))
  rw [← Nat.mul_assoc] at h1
  omega

/-- **Bipartite QECC state-preparation depth lower bound with arbitrary product ancillas**:
if a distance-`d` code `P` has two code states `ψ₁, ψ₂` distinguished by a bipartite observable
`A * B` with `QubitSupportedOn X A`, `QubitSupportedOn Y B`, `X.card < d`, `Y.card < d`, and
`(L : ℕ∞) ≤ setEdist G X Y`, then preparing `|ψ₁⟩ ⊗ |ψ_anc₁⟩` and `|ψ₂⟩ ⊗ |ψ_anc₂⟩` from product
states on any distance-preserving ancilla extension `ext` requires
`L ≤ 2 * r * max C₁.depth C₂.depth`. -/
theorem code_state_bipartite_depth_lb {n N r d L : ℕ}
    {P : QuditOp n 2} (hd : HasDistance P d)
    {G : SimpleGraph (Fin n)} (ext : DistancePreservingExt G N)
    (C₁ C₂ : LayeredLocalCircuit ext.graph r)
    {φ₁ φ₂ : Fin N → EuclideanSpace ℂ Bool} (hφ₁ : ∀ i, ‖φ₁ i‖ = 1) (hφ₂ : ∀ i, ‖φ₂ i‖ = 1)
    {ψ₁ ψ₂ : Qubits n}
    (hψ₁_code : P *ᵥ (reindexVec (qubitConfigEquiv n) ψ₁).ofLp =
      (reindexVec (qubitConfigEquiv n) ψ₁).ofLp)
    (hψ₂_code : P *ᵥ (reindexVec (qubitConfigEquiv n) ψ₂).ofLp =
      (reindexVec (qubitConfigEquiv n) ψ₂).ofLp)
    {ψ_anc₁ ψ_anc₂ : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc₁ : ‖ψ_anc₁‖ = 1) (hanc₂ : ‖ψ_anc₂‖ = 1)
    (hprep₁ : C₁.toCircuit.eval (piProdState φ₁) = tensorExt ext ψ₁ ψ_anc₁)
    (hprep₂ : C₂.toCircuit.eval (piProdState φ₂) = tensorExt ext ψ₂ ψ_anc₂)
    {X Y : Finset (Fin n)} (hXd : X.card < d) (hYd : Y.card < d)
    (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdiff : expectVal ψ₁ (A * B) ≠ expectVal ψ₂ (A * B)) :
    L ≤ 2 * r * max C₁.depth C₂.depth := by
  have hnorm_of_prep {C : LayeredLocalCircuit ext.graph r} {φ : Fin N → EuclideanSpace ℂ Bool}
      {ψ : Qubits n} {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
      (hφ : ∀ i, ‖φ i‖ = 1) (hanc : ‖ψ_anc‖ = 1)
      (hprep : C.toCircuit.eval (piProdState φ) = tensorExt ext ψ ψ_anc) : ‖ψ‖ = 1 := by
    simpa only [Circuit.norm_eval, norm_piProdState_eq_one hφ, norm_tensorExt, hanc, mul_one] using
      (congrArg norm hprep).symm
  have hψ₁_norm := hnorm_of_prep hφ₁ hanc₁ hprep₁
  have hψ₂_norm := hnorm_of_prep hφ₂ hanc₂ hprep₂
  have heq_of_lt {S : Finset (Fin n)} {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
      (hSd : S.card < d) (hM : QubitSupportedOn S M) : expectVal ψ₁ M = expectVal ψ₂ M := by
    have hc := hasDistance_detects_qubit hd hSd hM hψ₁_code hψ₁_norm
    simpa only [qubitToQuditOp, expectVal_reindexVec] using
      (expectVal_eq_of_proj_sandwich_eq_smul hd.projector hc hψ₂_code
        (by rw [LinearIsometryEquiv.norm_map, hψ₂_norm])).symm
  have hlb {C : LayeredLocalCircuit ext.graph r} {φ : Fin N → EuclideanSpace ℂ Bool}
      {ψ : Qubits n} {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
      (hφ : ∀ i, ‖φ i‖ = 1) (hψn : ‖ψ‖ = 1) (hanc : ‖ψ_anc‖ = 1)
      (hprep : C.toCircuit.eval (piProdState φ) = tensorExt ext ψ ψ_anc)
      (hcorr : connectedCorr ψ A B ≠ 0) : L ≤ 2 * r * C.depth := by
    have htnorm : ‖tensorExt ext ψ ψ_anc‖ = 1 := by rw [norm_tensorExt, hψn, hanc, mul_one]
    refine layeredLocalCircuit_ext_depth_lb_of_connectedCorr ext C hφ hL hA hB htnorm (ε := 0) ?_ ?_
    · rw [hprep, inner_self_eq_norm_sq_to_K, htnorm]
      norm_num
    · rw [connectedCorr_tensorExt_liftToExt ext ψ hanc, mul_zero, Real.sqrt_zero, mul_zero]
      exact norm_pos_iff.mpr hcorr
  by_cases h1 : connectedCorr ψ₁ A B ≠ 0
  · exact (hlb hφ₁ hψ₁_norm hanc₁ hprep₁ h1).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  · have h2 : connectedCorr ψ₂ A B ≠ 0 := fun h2 => by
      rw [not_not, connectedCorr, sub_eq_zero] at h1
      rw [connectedCorr, sub_eq_zero] at h2
      exact hdiff (by rw [h1, h2, heq_of_lt hXd hA, heq_of_lt hYd hB])
    exact (hlb hφ₂ hψ₂_norm hanc₂ hprep₂ h2).trans (Nat.mul_le_mul_left _ (le_max_right _ _))

end QECDepthLB

/-! ### Application 3: Continuous-time BHV (2006) lower bounds (time-independent, `χ = 0`) -/

section ContinuousTimeBHV

/-- **BHV (2006) exponential connected-correlation decay bound (time-independent, product-state
case)** ([Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006],
`arXiv:quant-ph/0603121v1`, pp. 2–3, unnumbered connected-correlation bound following Eq. (2)):
evolving a normalized product state (`χ = 0`) under a time-independent finite-range local Hermitian
Hamiltonian `H` (`e^{-i t H}`, specializing time-dependent `H(t)` and finite correlation length
`χ` in the paper) on a graph of maximum degree at most `Δ` for time `t` generates connected
correlations between regions `X, Y` at distance `L ≥ 1` bounded by
`2 ‖A‖ ‖B‖ (|X| + |Y|) exp(v_BHV |t| - μ ⌊(L - 1) / 2⌋)`. -/
theorem bhv_connectedCorr_le {n q Δ r N_site : ℕ} {J : ℝ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    {L : ℕ} (hL1 : 1 ≤ L) (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    ‖connectedCorr (WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (piProdState φ).ofLp)) A B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) *
        Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (((L - 1) / 2 : ℕ) : ℝ)) := by
  set ℓ : ℕ := (L - 1) / 2
  set ω : EuclideanSpace ℂ (QuditConfig n q) := piProdState φ
  have hω : ‖ω‖ = 1 := norm_piProdState_eq_one hφ
  set A_t := heisenbergEvol H.hamiltonian t A
  set B_t := heisenbergEvol H.hamiltonian t B
  set A_loc := heisenbergEvol (H.restrict (graphBall G X ℓ)).hamiltonian t A
  set B_loc := heisenbergEvol (H.restrict (graphBall G Y ℓ)).hamiltonian t B
  have hconj (M : QuditOp n q) :
      expectVal (WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ ω.ofLp)) M =
        expectVal ω (heisenbergEvol H.hamiltonian t M) := by
    rw [expectVal_mulVec, unitaryEvol_conjTranspose H.hamiltonian_isHermitian t, heisenbergEvol]
  have hloc_zero : connectedCorr ω A_loc B_loc = 0 :=
    connectedCorr_piProdState_eq_zero hφ
      (disjoint_graphBall_of_lt_setEdist G <|
        lt_of_lt_of_le (Nat.cast_lt.mpr (show ℓ + ℓ < L by omega)) hL)
      (heisenbergEvol_isSupportedOn (H.restrict_hamiltonian_isSupportedOn _)
        (isSupportedOn_mono (subset_graphBall G X ℓ) hA) t)
      (heisenbergEvol_isSupportedOn (H.restrict_hamiltonian_isSupportedOn _)
        (isSupportedOn_mono (subset_graphBall G Y ℓ) hB) t)
  have hsplit : connectedCorr (WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ ω.ofLp)) A B =
      connectedCorr ω (A_t - A_loc) B_t + connectedCorr ω A_loc (B_t - B_loc) := by
    simp only [connectedCorr, hconj, heisenbergEvol_mul, Matrix.sub_mul, Matrix.mul_sub,
      expectVal_sub] at hloc_zero ⊢
    linear_combination hloc_zero
  have h1 := norm_connectedCorr_le_two_mul hω (A_t - A_loc) B_t
  have h2 := norm_connectedCorr_le_two_mul hω A_loc (B_t - B_loc)
  rw [heisenbergEvol_norm H.hamiltonian_isHermitian] at h1
  rw [heisenbergEvol_norm (H.restrict _).hamiltonian_isHermitian] at h2
  have hA' := bhv_local_evolution_truncation hΔ H hA ℓ hμ t
  have hB' := bhv_local_evolution_truncation hΔ H hB ℓ hμ t
  rw [hsplit]
  nlinarith [norm_add_le (connectedCorr ω (A_t - A_loc) B_t) (connectedCorr ω A_loc (B_t - B_loc)),
    norm_nonneg A, norm_nonneg B]

/-- **BHV (2006) continuous-time state-preparation lower bound (time-independent, product-state
case)** ([Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006],
`arXiv:quant-ph/0603121v1`, pp. 2–3): preparing a target unit state `ψ_target` up to fidelity
`1 - ε` from a product state (`χ = 0`) under a time-independent finite-range local Hermitian
Hamiltonian `H` (`e^{-i t H}`) requires evolution time `|t|` bounded below logarithmically in the
support prefactor and linearly in the correlation separation `L`. -/
theorem bhv_state_prep_time_lower_bound {n q Δ r N_site : ℕ} {J : ℝ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    {L : ℕ} (hL1 : 1 ≤ L) (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (hv_pos : 0 < bhvVelocity Δ r J N_site μ)
    {ψ_target : EuclideanSpace ℂ (QuditConfig n q)} (hψ_norm : ‖ψ_target‖ = 1)
    {ε : ℝ}
    (hcorr_pos : 0 < ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε))
    {t : ℝ}
    (hfid : 1 - ε ≤
      ‖⟪WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (piProdState φ).ofLp), ψ_target⟫_ℂ‖ ^ 2) :
    (μ * (((L - 1) / 2 : ℕ) : ℝ) -
        Real.log (2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) /
          (‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε)))) /
      bhvVelocity Δ r J N_site μ ≤ |t| := by
  have hcorr_norm_pos : 0 < ‖connectedCorr ψ_target A B‖ := by
    have : 0 ≤ 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) := by positivity
    linarith
  have hXY_pos : 0 < X.card + Y.card := by
    by_contra h0
    obtain ⟨c, rfl⟩ :=
      isSupportedOn_empty_exists_smul (Finset.card_eq_zero.mp (show X.card = 0 by omega) ▸ hA)
    apply norm_pos_iff.mp hcorr_norm_pos
    simp only [connectedCorr, expectVal, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_one hψ_norm,
      mul_one, sub_self]
  let ψ_t : EuclideanSpace ℂ (QuditConfig n q) :=
    WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (piProdState φ).ofLp)
  have hψt_norm : ‖ψ_t‖ = 1 := by
    have heq : ψ_t = unitaryEquiv ⟨unitaryEvol H.hamiltonian t,
        unitaryEvol_mem_unitaryGroup H.hamiltonian_isHermitian t⟩ (piProdState φ) := by
      ext x
      rfl
    rw [heq, LinearIsometryEquiv.norm_map, norm_piProdState_eq_one hφ]
  have hstab := norm_connectedCorr_sub_le_of_fidelity hψt_norm hψ_norm hfid A B
  have hlb : ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) ≤
      ‖connectedCorr ψ_t A B‖ := by
    linarith [norm_sub_norm_le (connectedCorr ψ_target A B) (connectedCorr ψ_t A B),
      norm_sub_rev (connectedCorr ψ_t A B) (connectedCorr ψ_target A B)]
  set c : ℝ := ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε)
  set M : ℝ := 2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ))
  have hM_pos : 0 < M := mul_pos
    (lt_of_lt_of_le hcorr_norm_pos (norm_connectedCorr_le_two_mul hψ_norm A B))
    (by exact_mod_cast hXY_pos)
  have hdiv : c / M ≤ Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (((L - 1) / 2 : ℕ) : ℝ)) :=
    (div_le_iff₀ hM_pos).mpr
      (by linarith [hlb.trans (bhv_connectedCorr_le hΔ H hφ hA hB hL1 hL hμ t)])
  have hlog := Real.log_le_log (div_pos hcorr_pos hM_pos) hdiv
  rw [Real.log_exp, ← inv_div M c, Real.log_inv] at hlog
  rw [div_le_iff₀ hv_pos]
  linarith

/-- Explicit linear-in-`L` continuous-time state-preparation lower bound from
`bhv_state_prep_time_lower_bound` once the separation `L` exceeds the logarithmic threshold. -/
theorem bhv_state_prep_time_linear_lb {n q Δ r N_site : ℕ} {J : ℝ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    {L : ℕ} (hL1 : 1 ≤ L) (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (hv_pos : 0 < bhvVelocity Δ r J N_site μ)
    {ψ_target : EuclideanSpace ℂ (QuditConfig n q)} (hψ_norm : ‖ψ_target‖ = 1)
    {ε : ℝ}
    (hcorr_pos : 0 < ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε))
    (hthresh : Real.log (2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) /
        (‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε))) ≤
      (μ / 2) * (((L - 1) / 2 : ℕ) : ℝ))
    {t : ℝ}
    (hfid : 1 - ε ≤
      ‖⟪WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (piProdState φ).ofLp), ψ_target⟫_ℂ‖ ^ 2) :
    (μ / (2 * bhvVelocity Δ r J N_site μ)) * (((L - 1) / 2 : ℕ) : ℝ) ≤ |t| := by
  have hbase := bhv_state_prep_time_lower_bound hΔ H hφ hA hB
    hL1 hL hμ hv_pos hψ_norm hcorr_pos hfid
  rw [div_le_iff₀ hv_pos] at hbase
  rw [← div_div, div_mul_eq_mul_div, div_le_iff₀ hv_pos]
  linarith

/-- **BHV continuous-time state-preparation lower bound for the `n`-qubit 1D GHZ state
(time-independent, product-state case)** ([Bravyi, Hastings, and Verstraete]
[BravyiHastingsVerstraete2006], `arXiv:quant-ph/0603121v1`, p. 3): evolving any `n`-qubit product
state under a time-independent finite-range local Hermitian Hamiltonian `H` (`e^{-i t H}`) on
`SimpleGraph.pathGraph n` (`n ≥ 2`) to fidelity `1 - ε` (`6 √(2 ε) < 1`) with `ghzState n` requires
`(μ * ⌊(n - 2) / 2⌋ - log(4 / (1 - 6 √(2 ε)))) / v_BHV(2, r, J, N_site, μ) ≤ |t|`. -/
theorem bhv_ghz_time_lower_bound {n r N_site : ℕ} {J : ℝ} (hn : 2 ≤ n)
    (H : LocalInteraction (SimpleGraph.pathGraph n) 2 r J N_site)
    {φ : Fin n → EuclideanSpace ℂ (Fin 2)} (hφ : ∀ i, ‖φ i‖ = 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hv_pos : 0 < bhvVelocity 2 r J N_site μ)
    {ε : ℝ} (hε_lt : 6 * Real.sqrt (2 * ε) < 1)
    {t : ℝ}
    (hfid : 1 - ε ≤
      ‖⟪WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (piProdState φ).ofLp),
        reindexVec (qubitConfigEquiv n) (ghzState n)⟫_ℂ‖ ^ 2) :
    (μ * (((n - 2) / 2 : ℕ) : ℝ) - Real.log (4 / (1 - 6 * Real.sqrt (2 * ε)))) /
      bhvVelocity 2 r J N_site μ ≤ |t| := by
  classical
  have hn1 : 1 ≤ n := by omega
  let A : QuditOp n 2 := qubitToQuditOp (singleQubitOp ⟨0, by omega⟩ pauliZ)
  let B : QuditOp n 2 := qubitToQuditOp (singleQubitOp ⟨n - 1, by omega⟩ pauliZ)
  have hZ (i : Fin n) : ‖qubitToQuditOp (singleQubitOp i pauliZ)‖ = 1 :=
    CStarRing.norm_of_mem_unitary
      (Matrix.submatrix_equiv_mem_unitary.mpr (singleQubitOp_pauliZ_mem_unitary i))
  have hcorr : connectedCorr (reindexVec (qubitConfigEquiv n) (ghzState n)) A B = 1 := by
    dsimp only [A, B, qubitToQuditOp]
    rw [connectedCorr_reindexVec, connectedCorr_ghzState_pauliZ hn1]
  have hbase := bhv_state_prep_time_lower_bound (degree_pathGraph_le_two n) H hφ
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ)
    (by omega : 1 ≤ n - 1) (le_of_eq (setEdist_pathGraph_endpoints hn1).symm)
    hμ hv_pos (by rw [LinearIsometryEquiv.norm_map, norm_ghzState hn1])
    (by simpa only [hcorr, norm_one, A, B, hZ, mul_one] using sub_pos.mpr hε_lt) hfid
  rw [hcorr, norm_one, hZ ⟨0, by omega⟩, hZ ⟨n - 1, by omega⟩, Finset.card_singleton,
    Finset.card_singleton] at hbase
  simpa only [show n - 1 - 1 = n - 2 by omega,
    show 2 * (1 : ℝ) * 1 * ((1 : ℕ) + (1 : ℕ) : ℝ) = 4 by norm_num,
    show 1 - 6 * (1 : ℝ) * 1 * Real.sqrt (2 * ε) = 1 - 6 * Real.sqrt (2 * ε) by ring] using hbase

/-- Non-vacuity parameter-regime witness for `bhv_ghz_time_lower_bound`: on a connected
nearest-neighbor chain (`SimpleGraph.pathGraph 100`, `r = 1`, `N_site = 2`, `J = 1`, `μ = 1`,
`ε = 1 / 200`), the BHV velocity is strictly positive, the fidelity threshold `6 √(2 ε) < 1`
holds, and the explicit continuous-time lower bound is strictly positive. -/
private example :
    0 < bhvVelocity 2 1 1 2 1 ∧
    6 * Real.sqrt (2 * (1 / 200 : ℝ)) < 1 ∧
    0 < ((1 : ℝ) * (((100 - 2) / 2 : ℕ) : ℝ) -
          Real.log (4 / (1 - 6 * Real.sqrt (2 * (1 / 200 : ℝ))))) /
        bhvVelocity 2 1 1 2 1 := by
  have hv : 0 < bhvVelocity 2 1 1 2 1 := by
    unfold bhvVelocity lrVelocity
    positivity
  have hsqrt : Real.sqrt (2 * (1 / 200 : ℝ)) = 1 / 10 := by
    rw [show (2 : ℝ) * (1 / 200) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hv, ?_, div_pos ?_ hv⟩
  · rw [hsqrt]
    norm_num
  · have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    rw [hsqrt, show (4 : ℝ) / (1 - 6 * (1 / 10)) = 10 by norm_num]
    norm_num
    linarith

end ContinuousTimeBHV

end Cslib.Quantum
