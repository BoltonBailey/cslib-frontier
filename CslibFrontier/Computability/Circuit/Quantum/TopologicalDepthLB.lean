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
import Mathlib.Tactic.FieldSimp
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
open scoped Matrix.Norms.L2Operator InnerProductSpace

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
  have hsq : ‖piProdState φ‖ ^ 2 = (∏ i : Fin n, ‖φ i‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.prod_pow]
    calc ∑ x : Fin n → α, ‖∏ i : Fin n, (φ i).ofLp (x i)‖ ^ 2
        = ∑ x : Fin n → α, ∏ i : Fin n, ‖(φ i).ofLp (x i)‖ ^ 2 :=
          Finset.sum_congr rfl fun x _ => by rw [norm_prod, ← Finset.prod_pow]
      _ = ∏ i : Fin n, ∑ a : α, ‖(φ i).ofLp a‖ ^ 2 :=
          (Fintype.prod_sum (fun i a => ‖(φ i).ofLp a‖ ^ 2)).symm
      _ = ∏ i : Fin n, ‖φ i‖ ^ 2 :=
          Finset.prod_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (φ i)).symm
  have hnonneg : 0 ≤ ∏ i : Fin n, ‖φ i‖ := Finset.prod_nonneg fun i _ => norm_nonneg (φ i)
  nlinarith [norm_nonneg (piProdState φ)]

theorem norm_piProdState_eq_one {n : ℕ} {α : Type*} [Fintype α]
    {φ : Fin n → EuclideanSpace ℂ α} (hφ : ∀ i, ‖φ i‖ = 1) :
    ‖piProdState φ‖ = 1 := by
  rw [norm_piProdState]
  exact Finset.prod_eq_one fun i _ => hφ i

theorem expectVal_eq_inner [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    expectVal ψ A = ⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ⟫_ℂ := by
  rw [expectVal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem expectVal_smul_unit {z : ℂ} (hz : ‖z‖ = 1) (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    expectVal (z • ψ) A = expectVal ψ A := by
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]
    norm_num
  simp only [expectVal, WithLp.ofLp_smul, star_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, mul_comm z, hzz, one_mul]

theorem connectedCorr_smul_unit {z : ℂ} (hz : ‖z‖ = 1) (ψ : EuclideanSpace ℂ ι)
    (A B : Matrix ι ι ℂ) :
    connectedCorr (z • ψ) A B = connectedCorr ψ A B := by
  simp only [connectedCorr, expectVal_smul_unit hz]

theorem expectVal_sub (ψ : EuclideanSpace ℂ ι) (A B : Matrix ι ι ℂ) :
    expectVal ψ (A - B) = expectVal ψ A - expectVal ψ B := by
  simp only [expectVal, Matrix.sub_mulVec, dotProduct_sub]

theorem norm_expectVal_le [DecidableEq ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (A : Matrix ι ι ℂ) :
    ‖expectVal ψ A‖ ≤ ‖A‖ := by
  rw [expectVal_eq_inner]
  calc ‖⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ⟫_ℂ‖
      ≤ ‖ψ‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖A‖ := by
        rw [hψ, one_mul, mul_one]
        exact Matrix.l2_opNorm_def A

private theorem norm_connectedCorr_le_two_mul [DecidableEq ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (A B : Matrix ι ι ℂ) :
    ‖connectedCorr ψ A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc ‖expectVal ψ (A * B) - expectVal ψ A * expectVal ψ B‖
      ≤ ‖expectVal ψ (A * B)‖ + ‖expectVal ψ A * expectVal ψ B‖ := norm_sub_le _ _
    _ ≤ ‖A * B‖ + ‖expectVal ψ A‖ * ‖expectVal ψ B‖ := by
        rw [norm_mul]
        exact add_le_add (norm_expectVal_le hψ _) le_rfl
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ :=
        add_le_add (Matrix.l2_opNorm_mul A B)
          (mul_le_mul (norm_expectVal_le hψ A) (norm_expectVal_le hψ B)
            (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖A‖ * ‖B‖ := by ring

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
  have hprod : (U : Matrix ι ι ℂ)ᴴ * (A * B) * (U : Matrix ι ι ℂ) =
      ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) *
        ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) := by
    calc (U : Matrix ι ι ℂ)ᴴ * (A * B) * (U : Matrix ι ι ℂ)
        = (U : Matrix ι ι ℂ)ᴴ * A * (((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) *
            (B * (U : Matrix ι ι ℂ))) := by
          rw [hUU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  simp only [connectedCorr, expectVal_unitary, hprod]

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
  have hmul : (A * B).submatrix e.symm e.symm =
      A.submatrix e.symm e.symm * B.submatrix e.symm e.symm :=
    (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm
  simp only [connectedCorr, ← hmul, expectVal_reindexVec]

/-- On a code state fixed by a code projector `P`, if `P * O * P = c • P` then `⟨η| O |η⟩ = c`. -/
theorem expectVal_eq_of_proj_sandwich_eq_smul {P O : Matrix ι ι ℂ} {c : ℂ}
    (hP : IsCodeProjector P) (hO : P * O * P = c • P)
    {η : EuclideanSpace ℂ ι} (hη : P *ᵥ η.ofLp = η.ofLp) (hη_norm : ‖η‖ = 1) :
    expectVal η O = c := by
  have hsand : expectVal η (P * O * P) = expectVal η O := by
    calc expectVal η (P * O * P)
        = star η.ofLp ⬝ᵥ (P *ᵥ (O *ᵥ (P *ᵥ η.ofLp))) := by
          simp only [expectVal, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = (star η.ofLp ᵥ* Pᴴ) ⬝ᵥ (O *ᵥ η.ofLp) := by rw [hη, dotProduct_mulVec, hP.conjTranspose_eq]
      _ = star (P *ᵥ η.ofLp) ⬝ᵥ (O *ᵥ η.ofLp) := by rw [← Matrix.star_mulVec]
      _ = expectVal η O := by
          rw [hη]
          rfl
  rw [← hsand, hO]
  simp only [expectVal, Matrix.smul_mulVec, hη, dotProduct_smul, smul_eq_mul,
    star_dotProduct_self_eq_one hη_norm, mul_one]

/-- Expectation value of `liftOp S A₀` on a normalized product state depends only on `S`. -/
private theorem expectVal_liftOp_piProdState {n q : ℕ}
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    (S : Finset (Fin n)) (A₀ : Matrix (S → Fin q) (S → Fin q) ℂ) :
    expectVal (piProdState φ) (liftOp S A₀) =
      ∑ u : S → Fin q, ∑ v : S → Fin q,
        (∏ i : S, star ((φ i.val).ofLp (u i))) * A₀ u v * (∏ i : S, (φ i.val).ofLp (v i)) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Fin q)
  have hprod_split (x : QuditConfig n q) :
      (∏ i : Fin n, (φ i).ofLp (x i)) =
        (∏ i : S, (φ i.val).ofLp ((e x).fst i)) *
          (∏ i : {i : Fin n // i ∉ S}, (φ i.val).ofLp ((e x).snd i)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
    congr 1
    · exact Finset.prod_subtype (p := fun i : Fin n => i ∈ S) _
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
    · exact Finset.prod_subtype (p := fun i : Fin n => i ∉ S) _
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
  have hout_sum : ∑ r : {i : Fin n // i ∉ S} → Fin q,
      (∏ i : {i : Fin n // i ∉ S}, star ((φ i.val).ofLp (r i)) * (φ i.val).ofLp (r i)) = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i : Fin n // i ∉ S}) (a : Fin q) =>
      star ((φ i.val).ofLp a) * (φ i.val).ofLp a)]
    exact Finset.prod_eq_one fun i _ => star_dotProduct_self_eq_one (hφ i.val)
  simp only [expectVal, dotProduct, mulVec, Pi.star_apply, piProdState_apply, liftOp_apply]
  calc ∑ x : QuditConfig n q,
          star (∏ i : Fin n, (φ i).ofLp (x i)) * ∑ y : QuditConfig n q,
            (if ∀ i, i ∉ S → x i = y i then A₀ (fun i => x i.val) (fun i => y i.val) else 0) *
              (∏ i : Fin n, (φ i).ofLp (y i))
      = ∑ p : (S → Fin q) × ({i : Fin n // i ∉ S} → Fin q),
          star ((∏ i : S, (φ i.val).ofLp (p.fst i)) *
            (∏ i : {i : Fin n // i ∉ S}, (φ i.val).ofLp (p.snd i))) *
            ∑ q' : (S → Fin q) × ({i : Fin n // i ∉ S} → Fin q),
              (if p.snd = q'.snd then A₀ p.fst q'.fst else 0) *
                ((∏ i : S, (φ i.val).ofLp (q'.fst i)) *
                  (∏ i : {i : Fin n // i ∉ S}, (φ i.val).ofLp (q'.snd i))) := by
        refine Fintype.sum_equiv e _ _ fun x => ?_
        rw [hprod_split x]
        congr 1
        refine Fintype.sum_equiv e _ _ fun y => ?_
        rw [hprod_split y]
        have hiff : (∀ i, i ∉ S → x i = y i) ↔ (e x).snd = (e y).snd :=
          ⟨fun h => funext fun i => h i.val i.property, fun h i hi => congrFun h ⟨i, hi⟩⟩
        rw [if_congr hiff rfl rfl]
        rfl
    _ = ∑ r : {i : Fin n // i ∉ S} → Fin q,
          (∏ i : {i : Fin n // i ∉ S}, star ((φ i.val).ofLp (r i)) * (φ i.val).ofLp (r i)) *
            (∑ u : S → Fin q, ∑ v : S → Fin q,
              (∏ i : S, star ((φ i.val).ofLp (u i))) * A₀ u v *
                (∏ i : S, (φ i.val).ofLp (v i))) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single r]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [star_mul', star_prod, star_prod, Finset.prod_mul_distrib]
          ring
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun v _ => by rw [ite_eq_right hr'.symm, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ r) h
    _ = _ := by rw [← Finset.sum_mul, hout_sum, one_mul]

/-- **Product-state correlation factorization (qudits)**: on any normalized product state,
expectation values of products of disjoint-support operators factorize. -/
theorem expectVal_mul_piProdState_of_disjoint {n q : ℕ}
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {S T : Finset (Fin n)} (hST : Disjoint S T)
    {A B : QuditOp n q} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) :
    expectVal (piProdState φ) (A * B) =
      expectVal (piProdState φ) A * expectVal (piProdState φ) B := by
  classical
  obtain ⟨A₀, rfl⟩ := hA
  obtain ⟨B₀, rfl⟩ := hB
  let C₀ : Matrix ((S ∪ T : Finset (Fin n)) → Fin q) ((S ∪ T : Finset (Fin n)) → Fin q) ℂ :=
    fun u v =>
      A₀ (fun i => u ⟨i.val, Finset.mem_union_left T i.property⟩)
        (fun i => v ⟨i.val, Finset.mem_union_left T i.property⟩) *
      B₀ (fun i => u ⟨i.val, Finset.mem_union_right S i.property⟩)
        (fun i => v ⟨i.val, Finset.mem_union_right S i.property⟩)
  have hmul : liftOp S A₀ * liftOp T B₀ = liftOp (S ∪ T) C₀ := by
    ext x y
    rw [liftOp_mul_apply_of_disjoint hST A₀ B₀ x y, liftOp_apply]
  rw [hmul, expectVal_liftOp_piProdState hφ (S ∪ T) C₀,
    expectVal_liftOp_piProdState hφ S A₀, expectVal_liftOp_piProdState hφ T B₀]
  let eST : ((S ∪ T : Finset (Fin n)) → Fin q) ≃ (S → Fin q) × (T → Fin q) :=
    { toFun := fun u =>
        (fun i => u ⟨i.val, Finset.mem_union_left T i.property⟩,
         fun i => u ⟨i.val, Finset.mem_union_right S i.property⟩)
      invFun := fun p i =>
        if h : i.val ∈ S then p.fst ⟨i.val, h⟩
        else p.snd ⟨i.val, (Finset.mem_union.mp i.property).resolve_left h⟩
      left_inv := fun u => funext fun i => by by_cases h : i.val ∈ S <;> simp only [h, ↓reduceDIte]
      right_inv := fun p => by
        ext i
        · simp only [i.property, ↓reduceDIte]
        · simp only [Finset.disjoint_right.mp hST i.property, ↓reduceDIte] }
  have hprod_ST (g : Fin n → Fin q → ℂ) (u : (S ∪ T : Finset (Fin n)) → Fin q) :
      (∏ i : (S ∪ T : Finset (Fin n)), g i.val (u i)) =
        (∏ i : S, g i.val ((eST u).fst i)) * (∏ i : T, g i.val ((eST u).snd i)) := by
    let f : Fin n → ℂ := fun j => if h : j ∈ S ∪ T then g j (u ⟨j, h⟩) else 1
    have hsub (R : Finset (Fin n)) (hR : R ⊆ S ∪ T) :
        ∏ i : R, g i.val (u ⟨i.val, hR i.property⟩) = ∏ j ∈ R, f j := by
      rw [← Finset.prod_attach R f]
      exact Finset.prod_congr rfl fun i _ => by simp only [f, hR i.property, ↓reduceDIte]
    dsimp only [eST, Equiv.coe_fn_mk]
    rw [hsub (S ∪ T) Subset.rfl, hsub S Finset.subset_union_left, hsub T Finset.subset_union_right,
      Finset.prod_union hST]
  let fA (uS vS : S → Fin q) : ℂ :=
    (∏ i : S, star ((φ i.val).ofLp (uS i))) * A₀ uS vS * ∏ i : S, (φ i.val).ofLp (vS i)
  let fB (uT vT : T → Fin q) : ℂ :=
    (∏ i : T, star ((φ i.val).ofLp (uT i))) * B₀ uT vT * ∏ i : T, (φ i.val).ofLp (vT i)
  calc ∑ u : (S ∪ T : Finset (Fin n)) → Fin q, ∑ v : (S ∪ T : Finset (Fin n)) → Fin q,
          (∏ i : (S ∪ T : Finset (Fin n)), star ((φ i.val).ofLp (u i))) * C₀ u v *
            (∏ i : (S ∪ T : Finset (Fin n)), (φ i.val).ofLp (v i))
      = ∑ p : (S → Fin q) × (T → Fin q), ∑ q' : (S → Fin q) × (T → Fin q),
          fA p.fst q'.fst * fB p.snd q'.snd := by
        refine Fintype.sum_equiv eST _ _ fun u => Fintype.sum_equiv eST _ _ fun v => ?_
        rw [hprod_ST (fun j a => star ((φ j).ofLp a)) u, hprod_ST (fun j a => (φ j).ofLp a) v]
        dsimp only [C₀, eST, fA, fB, Equiv.coe_fn_mk]
        ring
    _ = (∑ uS, ∑ vS, fA uS vS) * (∑ uT, ∑ vT, fB uT vT) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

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
  have hT : ‖T‖ = ‖A‖ := Matrix.l2_opNorm_def A
  have hsplit : expectVal ψ A - expectVal φ A = ⟪ψ - φ, T ψ⟫_ℂ + ⟪φ, T (ψ - φ)⟫_ℂ := by
    rw [expectVal_eq_inner, expectVal_eq_inner, inner_sub_left, map_sub, inner_sub_right]
    ring
  have h1 : ‖⟪ψ - φ, T ψ⟫_ℂ‖ ≤ ‖A‖ * ‖ψ - φ‖ :=
    (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (T.le_opNorm ψ) (norm_nonneg _)).trans_eq (by
        rw [hT, hψ]
        ring)
  have h2 : ‖⟪φ, T (ψ - φ)⟫_ℂ‖ ≤ ‖A‖ * ‖ψ - φ‖ :=
    (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (T.le_opNorm (ψ - φ)) (norm_nonneg _)).trans_eq
        (by rw [hT, hφ, one_mul])
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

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
    (norm_expectVal_sub_le hψ hφ (A * B)).trans (by
      have := Matrix.l2_opNorm_mul A B
      have h1 : 2 * ‖A * B‖ * ‖ψ - φ‖ ≤ 2 * (‖A‖ * ‖B‖) * ‖ψ - φ‖ := by gcongr
      linarith)
  have hA : ‖(expectVal ψ A - expectVal φ A) * expectVal ψ B‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ := by
    rw [norm_mul]
    exact (mul_le_mul (norm_expectVal_sub_le hψ hφ A) (norm_expectVal_le hψ B)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hB : ‖expectVal φ A * (expectVal ψ B - expectVal φ B)‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ := by
    rw [norm_mul]
    exact (mul_le_mul (norm_expectVal_le hφ A) (norm_expectVal_sub_le hψ hφ B)
      (norm_nonneg _) (norm_nonneg A)).trans_eq (by ring)
  rw [hsplit]
  exact (norm_sub_le _ _).trans <| (add_le_add le_rfl (norm_add_le _ _)).trans (by linarith)

/-- High fidelity `1 - ε ≤ |⟨ψ, φ⟩|²` implies proximity up to a global unit phase:
`∃ z, ‖z‖ = 1 ∧ ‖z • ψ - φ‖ ≤ √(2 ε)`. -/
private theorem exists_unit_phase_norm_sub_le_of_fidelity
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {ε : ℝ} (hfid : 1 - ε ≤ ‖⟪ψ, φ⟫_ℂ‖ ^ 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ψ - φ‖ ≤ Real.sqrt (2 * ε) := by
  let a : ℂ := ⟪ψ, φ⟫_ℂ
  let z : ℂ := if a = 0 then 1 else a / (‖a‖ : ℂ)
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    split_ifs with ha
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a),
        div_self (norm_ne_zero_iff.mpr ha)]
  refine ⟨z, hz, ?_⟩
  have hre : (⟪z • ψ, φ⟫_ℂ).re = ‖a‖ := by
    rw [inner_smul_left]
    dsimp only [z]
    split_ifs with ha
    · simp only [map_one, one_mul]
      change a.re = ‖a‖
      rw [ha, Complex.zero_re, norm_zero]
    · have hconj : starRingEnd ℂ (a / (‖a‖ : ℂ)) * a = ((‖a‖ : ℝ) : ℂ) := by
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq]
        exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))
      change (starRingEnd ℂ (a / (‖a‖ : ℂ)) * a).re = ‖a‖
      rw [hconj, Complex.ofReal_re]
  have hnorm_sq : ‖z • ψ - φ‖ ^ 2 = 2 - 2 * ‖a‖ := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hz, one_mul, hψ, hφ, RCLike.re_to_complex, hre]
    ring
  have ha_le1 : ‖a‖ ≤ 1 := (norm_inner_le_norm ψ φ).trans_eq (by rw [hψ, hφ, mul_one])
  have hε : 0 ≤ ε := by nlinarith [norm_nonneg a]
  have hle : ‖z • ψ - φ‖ ^ 2 ≤ 2 * ε := by nlinarith [norm_nonneg a]
  have hsq : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
  nlinarith [norm_nonneg (z • ψ - φ), Real.sqrt_nonneg (2 * ε)]

/-- Fidelity stability of connected two-point correlations:
`1 - ε ≤ |⟨ψ, φ⟩|²` implies `|C_ψ(A, B) - C_φ(A, B)| ≤ 6 ‖A‖ ‖B‖ √(2 ε)`. -/
theorem norm_connectedCorr_sub_le_of_fidelity [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {ε : ℝ} (hfid : 1 - ε ≤ ‖⟪ψ, φ⟫_ℂ‖ ^ 2) (A B : Matrix ι ι ℂ) :
    ‖connectedCorr ψ A B - connectedCorr φ A B‖ ≤ 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) := by
  obtain ⟨z, hz, hdist⟩ := exists_unit_phase_norm_sub_le_of_fidelity hψ hφ hfid
  rw [← connectedCorr_smul_unit hz ψ A B]
  have hzψ : ‖z • ψ‖ = 1 := by rw [norm_smul, hz, hψ, mul_one]
  calc ‖connectedCorr (z • ψ) A B - connectedCorr φ A B‖
      ≤ 6 * ‖A‖ * ‖B‖ * ‖z • ψ - φ‖ := norm_connectedCorr_sub_le hzψ hφ A B
    _ ≤ 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) := by gcongr

end Correlations

/-! ### Discrete unconditional state-preparation depth lower bounds -/

section DiscreteDepthLB

variable {n : ℕ}

theorem expectVal_tensorExt_liftToExt {N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (ψ_sys : Qubits n)
    {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc : ‖ψ_anc‖ = 1) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    expectVal (tensorExt ext ψ_sys ψ_anc) (liftToExt ext A) = expectVal ψ_sys A := by
  rw [expectVal_eq_inner, expectVal_eq_inner]
  have hact : Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A)
      (tensorExt ext ψ_sys ψ_anc) =
      tensorExt ext (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A ψ_sys) ψ_anc :=
    WithLp.ofLp_injective 2 (liftToExt_mulVec_tensorExt ext A ψ_sys ψ_anc)
  rw [hact, tensorExt, tensorExt, LinearIsometryEquiv.inner_map_map, inner_prodState,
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
  have hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v := fun u hu v hv =>
    lt_of_lt_of_le (Nat.cast_lt.mpr hlt) ((le_setEdist_iff G X Y L).mp hL u hu v hv)
  have hzero := connectedCorr_layeredLocalCircuit_eq_zero C hφ hA hB hdist
  have hnorm_prep : ‖C.toCircuit.eval (piProdState φ)‖ = 1 := by
    rw [Circuit.norm_eval, norm_piProdState_eq_one hφ]
  have hstab := norm_connectedCorr_sub_le_of_fidelity hnorm_prep hψ hfid A B
  rw [hzero, zero_sub, norm_neg] at hstab
  linarith

private theorem le_setEdist_map_ext {N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) {X Y : Finset (Fin n)} {L : ℕ}
    (hL : (L : ℕ∞) ≤ setEdist G X Y) :
    (L : ℕ∞) ≤ setEdist ext.graph (X.map ext.emb) (Y.map ext.emb) := by
  rw [le_setEdist_iff]
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
  exact ((le_setEdist_iff G X Y L).mp hL u hu v hv).trans (ext.edist_le u v)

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
  layeredLocalCircuit_depth_lb_of_connectedCorr C hφ (le_setEdist_map_ext ext hL)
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
  have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) :=
    fun h => Bool.false_ne_true (congrFun h ⟨0, hn⟩)
  rw [← Finset.sum_subset (Finset.subset_univ {(fun _ => false), (fun _ => true)}) fun x _ hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hf x hx.1 hx.2,
    Finset.sum_pair hne]

theorem norm_ghzState {n : ℕ} (hn : 1 ≤ n) : ‖ghzState n‖ = 1 := by
  have hsq : ‖ghzState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_ghz_pair hn _ fun x h0 h1 => by
      rw [ghzState_apply, ite_eq_right (not_or.mpr ⟨h0, h1⟩), norm_zero, sq, mul_zero]]
    simp only [ghzState_apply, true_or, or_true, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg (ghzState n)]

private theorem singleQubitOp_mulVec_apply {n : ℕ} (i : Fin n) (M : Matrix Bool Bool ℂ)
    (v : (Fin n → Bool) → ℂ) (y : Fin n → Bool) :
    (singleQubitOp i M *ᵥ v) y = ∑ b : Bool, M (y i) b * v (Function.update y i b) := by
  simp only [mulVec, dotProduct, singleQubitOp_apply]
  have hemb_inj : Function.Injective (Function.update y i) := fun _ _ h => by
    simpa only [Function.update_self] using congrFun h i
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Function.update y i)))
      (fun x _ hxT => by
        have hne : ¬ ∀ j, j ≠ i → y j = x j := fun hx => hxT <| Finset.mem_image.mpr
          ⟨x i, Finset.mem_univ _, funext fun j => by
            by_cases hji : j = i
            · rw [hji, Function.update_self]
            · rw [Function.update_of_ne hji, hx j hji]⟩
        rw [ite_eq_right hne, zero_mul]),
    Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ite_eq_left (fun j hj => (Function.update_of_ne hj b y).symm), Function.update_self]

private theorem singleQubitOp_pauliZ_mulVec {n : ℕ} (i : Fin n) (v : (Fin n → Bool) → ℂ)
    (y : Fin n → Bool) :
    (singleQubitOp i pauliZ *ᵥ v) y = (if y i then -1 else 1) * v y := by
  rw [singleQubitOp_mulVec_apply, Fintype.sum_bool]
  cases h : y i <;> simp [pauliZ_apply, ← h]

private theorem singleQubitOp_one {n : ℕ} (i : Fin n) :
    singleQubitOp i (1 : Matrix Bool Bool ℂ) = 1 := by
  rw [singleQubitOp, Matrix.submatrix_one_equiv finTwoEquiv, oneLocalOp_one,
    Matrix.submatrix_one_equiv (qubitConfigEquiv n)]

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

private theorem norm_singleQubitOp_pauliZ {n : ℕ} (i : Fin n) :
    ‖singleQubitOp i pauliZ‖ = 1 := by
  refine CStarRing.norm_of_mem_unitary ?_
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, singleQubitOp_conjTranspose,
    pauliZ_isHermitian.eq, ← singleQubitOp_mul, pauliZ_mul_self, singleQubitOp_one]

private theorem expectVal_ghzState_singleQubitOp_pauliZ {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    expectVal (ghzState n) (singleQubitOp i pauliZ) = 0 := by
  simp only [expectVal, dotProduct, Pi.star_apply, singleQubitOp_pauliZ_mulVec]
  rw [sum_ghz_pair hn _ fun x h0 h1 => by
    rw [ghzState_apply, ite_eq_right (not_or.mpr ⟨h0, h1⟩), star_zero, zero_mul]]
  simp only [ghzState_apply, true_or, or_true, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem expectVal_ghzState_mul_singleQubitOp_pauliZ {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    expectVal (ghzState n) (singleQubitOp i pauliZ * singleQubitOp j pauliZ) = 1 := by
  simp only [expectVal, dotProduct, Pi.star_apply, ← Matrix.mulVec_mulVec,
    singleQubitOp_pauliZ_mulVec]
  rw [sum_ghz_pair hn _ fun x h0 h1 => by
    rw [ghzState_apply, ite_eq_right (not_or.mpr ⟨h0, h1⟩), star_zero, zero_mul]]
  simp only [ghzState_apply, true_or, or_true, ↓reduceIte, Bool.false_eq_true,
    Complex.star_def, Complex.conj_ofReal]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linear_combination 2 * hsq

/-- The `n`-qubit GHZ state (`n ≥ 1`) has unit connected `Z₀ Z_{n-1}` correlation between its
endpoints. -/
theorem connectedCorr_ghzState_pauliZ {n : ℕ} (hn : 1 ≤ n) :
    connectedCorr (ghzState n)
      (singleQubitOp ⟨0, by omega⟩ pauliZ) (singleQubitOp ⟨n - 1, by omega⟩ pauliZ) = 1 := by
  rw [connectedCorr, expectVal_ghzState_mul_singleQubitOp_pauliZ hn,
    expectVal_ghzState_singleQubitOp_pauliZ hn, expectVal_ghzState_singleQubitOp_pauliZ hn]
  ring

/-- **Unconditional linear depth lower bound for the infinite `n`-qubit 1D GHZ family**:
preparing `ghzState n` (`n ≥ 1`) up to fidelity `1 - ε` with `6 √(2 ε) < 1` (including exact
preparation at `ε = 0`) on `SimpleGraph.pathGraph n` from any product state requires
`n - 1 ≤ 2 r · C.depth`. -/
theorem ghz_depth_lower_bound {n r : ℕ} (hn : 1 ≤ n)
    (C : LayeredLocalCircuit (SimpleGraph.pathGraph n) r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {ε : ℝ} (hε_lt : 6 * Real.sqrt (2 * ε) < 1)
    (hfid : 1 - ε ≤ ‖⟪C.toCircuit.eval (piProdState φ), ghzState n⟫_ℂ‖ ^ 2) :
    n - 1 ≤ 2 * r * C.depth := by
  refine layeredLocalCircuit_depth_lb_of_connectedCorr C hφ
    (le_of_eq (setEdist_pathGraph_endpoints hn).symm)
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ)
    (norm_ghzState hn) hfid ?_
  rw [connectedCorr_ghzState_pauliZ hn, norm_one, norm_singleQubitOp_pauliZ,
    norm_singleQubitOp_pauliZ]
  linarith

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
    n - 1 ≤ 2 * r * C.depth := by
  have hnorm : ‖tensorExt ext (ghzState n) ψ_anc‖ = 1 := by
    rw [norm_tensorExt, norm_ghzState hn, hanc, mul_one]
  refine layeredLocalCircuit_ext_depth_lb_of_connectedCorr ext C hφ
    (le_of_eq (setEdist_pathGraph_endpoints hn).symm)
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ) hnorm hfid ?_
  rw [connectedCorr_tensorExt_liftToExt ext (ghzState n) hanc,
    connectedCorr_ghzState_pauliZ hn, norm_one, norm_singleQubitOp_pauliZ,
    norm_singleQubitOp_pauliZ]
  linarith

end GHZFamily

/-! ### Application 2: Distance-`d` QECC state-preparation depth lower bounds -/

section QECDepthLB

private theorem singleQubitOp_pureState_mulVec_piProdState {n : ℕ}
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1) (i : Fin n) :
    singleQubitOp i (pureState (φ i)) *ᵥ (piProdState φ).ofLp = (piProdState φ).ofLp := by
  ext y
  rw [singleQubitOp_mulVec_apply]
  have hterm (b : Bool) : (piProdState φ).ofLp (Function.update y i b) =
      (φ i).ofLp b * ∏ j ∈ Finset.univ.erase i, (φ j).ofLp (y j) := by
    rw [piProdState_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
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
    rw [singleQubitOp_mulVec_apply] at h1 h2
    simp only [pureState_apply, Function.update_self, Function.update_idem, mul_assoc,
      ← Finset.mul_sum] at h1 h2
    rw [← h1, ← h2]
    ring
  have hcross (x y : Fin n → Bool) :
      (piProdState φ).ofLp x * w.ofLp y = (piProdState φ).ofLp y * w.ofLp x := by
    have hrec : ∀ S : Finset (Fin n),
        (∏ i ∈ S, (φ i).ofLp (x i)) * w.ofLp (fun j => if j ∈ S then y j else x j) =
          (∏ i ∈ S, (φ i).ofLp (y i)) * w.ofLp x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        have hmix : (fun j => if j ∈ insert i S then y j else x j) =
            Function.update (fun j => if j ∈ S then y j else x j) i (y i) := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        have hsw := hswap i (fun j => if j ∈ S then y j else x j) (y i)
        rw [ite_eq_right hi] at hsw
        rw [Finset.prod_insert hi, Finset.prod_insert hi, hmix]
        linear_combination (∏ j ∈ S, (φ j).ofLp (x j)) * hsw + (φ i).ofLp (y i) * ih
    simpa only [Finset.mem_univ, ↓reduceIte, piProdState_apply] using hrec Finset.univ
  ext y
  calc w.ofLp y
      = (star (piProdState φ).ofLp ⬝ᵥ (piProdState φ).ofLp) * w.ofLp y := by
        rw [star_dotProduct_self_eq_one (norm_piProdState_eq_one hφ), one_mul]
    _ = ∑ x, star ((piProdState φ).ofLp x) * ((piProdState φ).ofLp y * w.ofLp x) := by
        rw [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Pi.star_apply, mul_assoc, hcross x y]
    _ = ((star (piProdState φ).ofLp ⬝ᵥ w.ofLp) • piProdState φ).ofLp y := by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring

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
  have hP := hd.projector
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
    obtain ⟨c, hc⟩ := hd.detects (graphBall G {i} (r * C.depth)) (hlt i) (qubitToQuditOp Q)
      (layeredLocalCircuit_forward_supportedOn C
        (qubitSupportedOn_singleQubitOp i (pureState (φ i))))
    have hQψ : Q *ᵥ ψ.ofLp = ψ.ofLp := by
      change (U * Pi_i * Uᴴ) *ᵥ (U *ᵥ (piProdState φ).ofLp) = U *ᵥ (piProdState φ).ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU'U, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, singleQubitOp_pureState_mulVec_piProdState hφ i]
    have hc1 : c = 1 := by
      have hev := expectVal_eq_of_proj_sandwich_eq_smul hP hc hcode
        (by rw [LinearIsometryEquiv.norm_map, hψ_norm])
      rw [qubitToQuditOp, expectVal_reindexVec, expectVal, hQψ,
        star_dotProduct_self_eq_one hψ_norm] at hev
      exact hev.symm
    rw [hc1, one_smul] at hc
    have hQχ : Q *ᵥ (e.symm χ).ofLp = (e.symm χ).ofLp := by
      have h := congrArg (· ∘ qubitConfigEquiv n) <| hP.mulVec_eq_self_of_proj_sandwich
        ((hPi_proj.conj_unitary C.toCircuit.matrix.property).submatrix_equiv _) hc hχ
      exact (by simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
        Equiv.symm_comp_self, Function.comp_id, Equiv.symm_symm] using h :
        Q *ᵥ (χ.ofLp ∘ qubitConfigEquiv n) = χ.ofLp ∘ qubitConfigEquiv n)
    change Pi_i *ᵥ (Uᴴ *ᵥ (e.symm χ).ofLp) = Uᴴ *ᵥ (e.symm χ).ofLp
    rw [Matrix.mulVec_mulVec,
      show Pi_i * Uᴴ = Uᴴ * Q by simp only [Q, ← Matrix.mul_assoc, hU'U, Matrix.one_mul],
      ← Matrix.mulVec_mulVec, hQχ]
  obtain ⟨v, horth, hv_code, -⟩ := hP.exists_orthonormalBasis
  have hK : 2 ≤ codeDim P := hd.nontrivial
  let c (k : Fin (codeDim P)) : ℂ := star (piProdState φ).ofLp ⬝ᵥ (T (v k)).ofLp
  have hc (k : Fin (codeDim P)) : T (v k) = c k • piProdState φ :=
    eq_smul_piProdState_of_forall_pureState_mulVec hφ (T (v k)) fun i =>
      hcode_fix i (v k) (hv_code k)
  have hnorm (k : Fin (codeDim P)) : ‖c k‖ = 1 := by
    simpa only [hc k, norm_smul, hφ_norm, mul_one] using (T.norm_map (v k)).trans (horth.1 k)
  have hinner0 : (starRingEnd ℂ) (c ⟨0, by omega⟩) * c ⟨1, by omega⟩ = 0 := by
    have h := (T.inner_map_map (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)).trans <|
      horth.2 (Fin.ne_of_val_ne Nat.zero_ne_one)
    rw [hc, hc, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ_norm] at h
    simpa only [one_pow, map_one, mul_one] using h
  simpa only [norm_mul, RCLike.norm_conj, hnorm, norm_zero, mul_one, one_ne_zero] using
    congrArg norm hinner0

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
  have hball := card_graphBall_le G hΔ {i} (r * C.depth)
  rw [Finset.card_singleton, one_mul] at hball
  exact hi.trans hball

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
  have hball := card_graphBall_pathGraph_singleton_le n i (r * C.depth)
  have hle : d ≤ 2 * r * C.depth + 1 := by
    have h1 : d ≤ 2 * (r * C.depth) + 1 := hi.trans hball
    rwa [← Nat.mul_assoc] at h1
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
    have h := congrArg norm hprep
    rw [Circuit.norm_eval, norm_piProdState_eq_one hφ, norm_tensorExt, hanc, mul_one] at h
    exact h.symm
  have hψ₁_norm : ‖ψ₁‖ = 1 := hnorm_of_prep hφ₁ hanc₁ hprep₁
  have hψ₂_norm : ‖ψ₂‖ = 1 := hnorm_of_prep hφ₂ hanc₂ hprep₂
  have heq_of_lt : ∀ {S : Finset (Fin n)} {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ},
      S.card < d → QubitSupportedOn S M → expectVal ψ₁ M = expectVal ψ₂ M := by
    intro S M hSd hM
    obtain ⟨c, hc⟩ := hd.detects S hSd (qubitToQuditOp M) hM
    have h1 := expectVal_eq_of_proj_sandwich_eq_smul hd.projector hc hψ₁_code
      (by rw [LinearIsometryEquiv.norm_map, hψ₁_norm])
    have h2 := expectVal_eq_of_proj_sandwich_eq_smul hd.projector hc hψ₂_code
      (by rw [LinearIsometryEquiv.norm_map, hψ₂_norm])
    rw [qubitToQuditOp, expectVal_reindexVec] at h1 h2
    exact h1.trans h2.symm
  have hAeq := heq_of_lt hXd hA
  have hBeq := heq_of_lt hYd hB
  have hlb_exact {C : LayeredLocalCircuit ext.graph r} {φ : Fin N → EuclideanSpace ℂ Bool}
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
  · exact (hlb_exact hφ₁ hψ₁_norm hanc₁ hprep₁ h1).trans
      (Nat.mul_le_mul_left (2 * r) (le_max_left _ _))
  · push Not at h1
    have h2 : connectedCorr ψ₂ A B ≠ 0 := by
      intro h2
      rw [connectedCorr, sub_eq_zero] at h1 h2
      exact hdiff (by rw [h1, h2, hAeq, hBeq])
    exact (hlb_exact hφ₂ hψ₂_norm hanc₂ hprep₂ h2).trans
      (Nat.mul_le_mul_left (2 * r) (le_max_right _ _))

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
  let ℓ : ℕ := (L - 1) / 2
  let ω : EuclideanSpace ℂ (QuditConfig n q) := piProdState φ
  have hω : ‖ω‖ = 1 := norm_piProdState_eq_one hφ
  let A_t : QuditOp n q := heisenbergEvol H.hamiltonian t A
  let B_t : QuditOp n q := heisenbergEvol H.hamiltonian t B
  let H_X := H.restrict (graphBall G X ℓ)
  let H_Y := H.restrict (graphBall G Y ℓ)
  let A_loc : QuditOp n q := heisenbergEvol H_X.hamiltonian t A
  let B_loc : QuditOp n q := heisenbergEvol H_Y.hamiltonian t B
  have hconj : ∀ M : QuditOp n q,
      expectVal (WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ ω.ofLp)) M =
        expectVal ω (heisenbergEvol H.hamiltonian t M) := fun M => by
    rw [expectVal_mulVec, unitaryEvol_conjTranspose H.hamiltonian_isHermitian t, heisenbergEvol]
  have hcorr_eq : connectedCorr (WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ ω.ofLp)) A B =
      connectedCorr ω A_t B_t := by
    simp only [connectedCorr, hconj, heisenbergEvol_mul, A_t, B_t]
  have hdisj : Disjoint (graphBall G X ℓ) (graphBall G Y ℓ) := by
    refine disjoint_graphBall_of_lt_setEdist G ?_
    have hlt : ℓ + ℓ < L := by
      dsimp only [ℓ]
      omega
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hL
  have hAloc_supp : IsSupportedOn (graphBall G X ℓ) A_loc :=
    heisenbergEvol_isSupportedOn (H.restrict_hamiltonian_isSupportedOn _)
      (isSupportedOn_mono (subset_graphBall G X ℓ) hA) t
  have hBloc_supp : IsSupportedOn (graphBall G Y ℓ) B_loc :=
    heisenbergEvol_isSupportedOn (H.restrict_hamiltonian_isSupportedOn _)
      (isSupportedOn_mono (subset_graphBall G Y ℓ) hB) t
  have hloc_zero : connectedCorr ω A_loc B_loc = 0 :=
    connectedCorr_piProdState_eq_zero hφ hdisj hAloc_supp hBloc_supp
  have hsplit : connectedCorr ω A_t B_t =
      connectedCorr ω (A_t - A_loc) B_t + connectedCorr ω A_loc (B_t - B_loc) := by
    have h0 := hloc_zero
    simp only [connectedCorr, Matrix.sub_mul, Matrix.mul_sub, expectVal_sub] at h0 ⊢
    linear_combination h0
  have hBt_norm : ‖B_t‖ = ‖B‖ := heisenbergEvol_norm H.hamiltonian_isHermitian t B
  have hAloc_norm : ‖A_loc‖ = ‖A‖ := heisenbergEvol_norm H_X.hamiltonian_isHermitian t A
  have htruncA := bhv_local_evolution_truncation hΔ H hA ℓ hμ t
  have htruncB := bhv_local_evolution_truncation hΔ H hB ℓ hμ t
  have hterm1 : ‖connectedCorr ω (A_t - A_loc) B_t‖ ≤ 2 * ‖A_t - A_loc‖ * ‖B‖ := by
    simpa only [hBt_norm] using norm_connectedCorr_le_two_mul hω (A_t - A_loc) B_t
  have hterm2 : ‖connectedCorr ω A_loc (B_t - B_loc)‖ ≤ 2 * ‖A‖ * ‖B_t - B_loc‖ := by
    simpa only [hAloc_norm] using norm_connectedCorr_le_two_mul hω A_loc (B_t - B_loc)
  rw [hcorr_eq, hsplit]
  calc ‖connectedCorr ω (A_t - A_loc) B_t + connectedCorr ω A_loc (B_t - B_loc)‖
      ≤ ‖connectedCorr ω (A_t - A_loc) B_t‖ + ‖connectedCorr ω A_loc (B_t - B_loc)‖ :=
        norm_add_le _ _
    _ ≤ 2 * ‖A_t - A_loc‖ * ‖B‖ + 2 * ‖A‖ * ‖B_t - B_loc‖ := add_le_add hterm1 hterm2
    _ ≤ 2 * (‖A‖ * (X.card : ℝ) * Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (ℓ : ℝ))) * ‖B‖ +
        2 * ‖A‖ *
          (‖B‖ * (Y.card : ℝ) * Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (ℓ : ℝ))) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htruncA (by norm_num))
            (norm_nonneg B))
          (mul_le_mul_of_nonneg_left htruncB (by positivity))
    _ = 2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) *
          Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (ℓ : ℝ)) := by ring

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
    have hnn : 0 ≤ 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) := by positivity
    linarith
  have hAB_pos : 0 < 2 * ‖A‖ * ‖B‖ :=
    lt_of_lt_of_le hcorr_norm_pos (norm_connectedCorr_le_two_mul hψ_norm A B)
  have hXY_pos : 0 < X.card + Y.card := by
    by_contra h0
    have hX : X = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hX] at hA
    obtain ⟨c, rfl⟩ := isSupportedOn_empty_exists_smul hA
    apply norm_pos_iff.mp hcorr_norm_pos
    have h1 : expectVal ψ_target (1 : QuditOp n q) = 1 := by
      simp only [expectVal, Matrix.one_mulVec]
      exact star_dotProduct_self_eq_one hψ_norm
    simp only [connectedCorr, expectVal, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    change c * expectVal ψ_target B - c * expectVal ψ_target 1 * expectVal ψ_target B = 0
    rw [h1, mul_one, sub_self]
  let ψ_t : EuclideanSpace ℂ (QuditConfig n q) :=
    WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (piProdState φ).ofLp)
  have hψt_norm : ‖ψ_t‖ = 1 := by
    let U : unitaryGroup (QuditConfig n q) ℂ :=
      ⟨unitaryEvol H.hamiltonian t, unitaryEvol_mem_unitaryGroup H.hamiltonian_isHermitian t⟩
    have heq : ψ_t = unitaryEquiv U (piProdState φ) := by
      ext x
      rfl
    rw [heq, LinearIsometryEquiv.norm_map, norm_piProdState_eq_one hφ]
  have hstab := norm_connectedCorr_sub_le_of_fidelity hψt_norm hψ_norm hfid A B
  have hlb : ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) ≤
      ‖connectedCorr ψ_t A B‖ := by
    have htri : ‖connectedCorr ψ_target A B‖ - ‖connectedCorr ψ_t A B‖ ≤
        ‖connectedCorr ψ_t A B - connectedCorr ψ_target A B‖ := by
      rw [norm_sub_rev]
      exact (abs_le.mp (abs_norm_sub_norm_le _ _)).2
    linarith
  have hub := bhv_connectedCorr_le hΔ H hφ hA hB hL1 hL hμ t
  set c : ℝ := ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε)
  set M : ℝ := 2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ))
  have hXY_real : (0 : ℝ) < (X.card : ℝ) + (Y.card : ℝ) := by exact_mod_cast hXY_pos
  have hM_pos : 0 < M := mul_pos hAB_pos hXY_real
  have hdiv : c / M ≤ Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (((L - 1) / 2 : ℕ) : ℝ)) :=
    (div_le_iff₀ hM_pos).mpr (by linarith [hlb.trans hub])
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
  have h1 : (μ / (2 * bhvVelocity Δ r J N_site μ)) * (((L - 1) / 2 : ℕ) : ℝ) ≤
      (μ * (((L - 1) / 2 : ℕ) : ℝ) -
        Real.log (2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) /
          (‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε)))) /
      bhvVelocity Δ r J N_site μ := by
    have hnum : (μ / 2) * (((L - 1) / 2 : ℕ) : ℝ) ≤
        μ * (((L - 1) / 2 : ℕ) : ℝ) -
          Real.log (2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) /
            (‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε))) := by linarith
    calc (μ / (2 * bhvVelocity Δ r J N_site μ)) * (((L - 1) / 2 : ℕ) : ℝ)
        = ((μ / 2) * (((L - 1) / 2 : ℕ) : ℝ)) / bhvVelocity Δ r J N_site μ := by
          field_simp [ne_of_gt hv_pos]
      _ ≤ _ := div_le_div_of_nonneg_right hnum (le_of_lt hv_pos)
  exact h1.trans hbase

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
  have hZ_norm (i : Fin n) : ‖qubitToQuditOp (singleQubitOp i pauliZ)‖ = 1 := by
    refine CStarRing.norm_of_mem_unitary ?_
    rw [qubitToQuditOp, Matrix.submatrix_equiv_mem_unitary, mem_unitaryGroup_iff',
      star_eq_conjTranspose, singleQubitOp_conjTranspose, pauliZ_isHermitian.eq,
      ← singleQubitOp_mul, pauliZ_mul_self, singleQubitOp_one]
  have hA_norm : ‖A‖ = 1 := hZ_norm ⟨0, by omega⟩
  have hB_norm : ‖B‖ = 1 := hZ_norm ⟨n - 1, by omega⟩
  have hcorr : connectedCorr (reindexVec (qubitConfigEquiv n) (ghzState n)) A B = 1 := by
    dsimp only [A, B, qubitToQuditOp]
    rw [connectedCorr_reindexVec, connectedCorr_ghzState_pauliZ hn1]
  have hbase := bhv_state_prep_time_lower_bound
    (degree_pathGraph_le_two n) H hφ
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ)
    (by omega : 1 ≤ n - 1) (le_of_eq (setEdist_pathGraph_endpoints hn1).symm)
    hμ hv_pos (by rw [LinearIsometryEquiv.norm_map, norm_ghzState hn1])
    (by rw [hcorr, norm_one, hA_norm, hB_norm]; linarith) hfid
  rw [hcorr, norm_one, hA_norm, hB_norm, Finset.card_singleton, Finset.card_singleton] at hbase
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hnum : 2 * (1 : ℝ) * 1 * ((1 : ℕ) + (1 : ℕ) : ℝ) = 4 := by norm_num
  have hden : 1 - 6 * (1 : ℝ) * 1 * Real.sqrt (2 * ε) = 1 - 6 * Real.sqrt (2 * ε) := by ring
  simpa only [hsub, hnum, hden] using hbase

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
  have hε_lt : 6 * Real.sqrt (2 * (1 / 200 : ℝ)) < 1 := by
    rw [hsqrt]
    norm_num
  have hlog : Real.log (4 / (1 - 6 * Real.sqrt (2 * (1 / 200 : ℝ)))) ≤ 9 := by
    rw [hsqrt, show (4 : ℝ) / (1 - 6 * (1 / 10)) = 10 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hnum : 0 < (1 : ℝ) * (((100 - 2) / 2 : ℕ) : ℝ) -
      Real.log (4 / (1 - 6 * Real.sqrt (2 * (1 / 200 : ℝ)))) := by
    norm_num at hlog ⊢
    linarith
  exact ⟨hv, hε_lt, div_pos hnum hv⟩

end ContinuousTimeBHV

end Cslib.Quantum
