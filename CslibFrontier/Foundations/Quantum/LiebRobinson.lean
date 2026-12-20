/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GraphBall
public import CslibFrontier.Foundations.Quantum.LocalSupport
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lieb-Robinson commutator bound and local-evolution truncation

This module formalizes continuous-time Heisenberg dynamics on finite-dimensional qudit spin
systems over a finite simple graph `G : SimpleGraph (Fin n)` of maximum degree at most `Δ`,
proving the exponential **Lieb-Robinson (1972) / Nachtergaele-Sims (2006)** commutator bound
and the **Bravyi-Hastings-Verstraete (2006)** local-evolution truncation bound.

Given a finite family of Hermitian local interaction terms `H : LocalInteraction G q r J N_site`
whose supports have graph diameter at most `r`, operator norm at most `J`, and at most `N_site`
terms touching any vertex, the Heisenberg time evolution `τ_t(A) = e^{i t H} A e^{-i t H}`
(`heisenbergEvol`) exhibits an effective light cone with velocity
`v_LR = 2 J (Δ + 1)^r N_site e^{μ r}` (`lrVelocity`):

1. **Lieb-Robinson commutator bound** (`lieb_robinson_commutator_bound`,
   `lieb_robinson_commutator_bound_right`): for observables `A` supported on `X` and `B`
   supported on `Y` at graph distance at least `L`,
   `‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ |X| exp(v_LR |t| - μ L)`.
2. **BHV local-evolution truncation** (`bhv_local_evolution_truncation`): restricting `H` to the
   closed graph ball `B(X, ℓ)` around `X` approximates `τ_t(A)` up to error
   `‖τ_t(A) - τ_t^{loc}(A)‖ ≤ ‖A‖ |X| exp(v_BHV |t| - μ ℓ)`, where
   `v_BHV = lrVelocity Δ r J N_site (μ + log(Δ + 1))` (`bhvVelocity`).

The differential estimates are proved directly from elementary real-analysis comparison lemmas
(`norm_sub_le_of_norm_hasDerivAt_le`, `vector_norm_le_of_deriv_le`) without Bochner integration.

## Main definitions

* `Cslib.Quantum.commutator`: matrix commutator `[A, B] = A * B - B * A`.
* `Cslib.Quantum.unitaryEvol`, `Cslib.Quantum.heisenbergEvol`: continuous-time unitary evolution
  `e^{-i t H}` and Heisenberg evolution `e^{i t H} A e^{-i t H}` on `QuditOp n q`.
* `Cslib.Quantum.LocalInteraction`: finite local Hermitian interaction on `G` with range `r`,
  strength `J`, and per-site incidence bound `N_site`, together with `.hamiltonian`, `.neg`,
  and `.restrict`.
* `Cslib.Quantum.lrVelocity`, `Cslib.Quantum.bhvVelocity`: Lieb-Robinson and BHV velocities.

## Main results

* `Cslib.Quantum.heisenbergEvol_isSupportedOn`: local Hamiltonians preserve operator support.
* `Cslib.Quantum.hasDerivAt_heisenbergEvol`: Heisenberg equation `d/dt τ_t(A) = i [H, τ_t(A)]`.
* `Cslib.Quantum.vector_norm_le_of_deriv_le`: finite-dimensional differential comparison lemma.
* `Cslib.Quantum.lieb_robinson_commutator_bound`,
  `Cslib.Quantum.lieb_robinson_commutator_bound_right`: exponential Lieb-Robinson commutator
  bounds ([Lieb and Robinson][LiebRobinson1972]; [Nachtergaele and Sims][NachtergaeleSims2006]).
* `Cslib.Quantum.bhv_local_evolution_truncation`: exponential local-evolution truncation bound
  ([Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006]).

## References

* [E. H. Lieb and D. W. Robinson, *The finite group velocity of quantum spin
  systems*][LiebRobinson1972], Commun. Math. Phys. 28 (1972), 251-257.
* [B. Nachtergaele and R. Sims, *Lieb-Robinson bounds and the exponential clustering
  theorem*][NachtergaeleSims2006], Commun. Math. Phys. 265 (2006), 119-130.
* [S. Bravyi, M. B. Hastings, and F. Verstraete, *Lieb-Robinson bounds and the generation of
  correlations and topological quantum order*][BravyiHastingsVerstraete2006],
  Phys. Rev. Lett. 97 (2006), 050401.
-/

public section

namespace Cslib.Quantum

open Matrix Finset SimpleGraph Cslib.Quantum.ErrorCorrection
open scoped Matrix.Norms.L2Operator

/-! ### Commutators, operator norm, and Heisenberg evolution -/

section OperatorSupport

variable {n q : ℕ}

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
@[expose] def commutator {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

theorem commutator_anticomm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    commutator A B = -commutator B A := by
  simp only [commutator, neg_sub]

theorem commutator_add_left {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℂ) :
    commutator (A + B) C = commutator A C + commutator B C := by
  simp only [commutator, Matrix.add_mul, Matrix.mul_add]
  abel

theorem commutator_sum_left {ι α : Type*} [Fintype ι] (s : Finset α)
    (A : α → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) :
    commutator (∑ a ∈ s, A a) B = ∑ a ∈ s, commutator (A a) B := by
  simp only [commutator, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib]

theorem commutator_sum_right {ι α : Type*} [Fintype ι] (s : Finset α)
    (A : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) :
    commutator A (∑ b ∈ s, B b) = ∑ b ∈ s, commutator A (B b) := by
  simp only [commutator, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib]

theorem commutator_jacobi {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℂ) :
    commutator (commutator A B) C =
      commutator A (commutator B C) - commutator B (commutator A C) := by
  simp only [commutator, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem commutator_eq_zero_of_isSupportedOn_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    {A B : QuditOp n q} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) :
    commutator A B = 0 :=
  sub_eq_zero.mpr (isSupportedOn_comm_of_disjoint hST hA hB)

/-- Auxiliary rational-scalar normed algebra structure on `Matrix ι ι ℂ` via `ℚ → ℂ`. -/
private noncomputable local instance instNormedAlgebraRatMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)

/-- Auxiliary real-scalar normed algebra structure on `Matrix ι ι ℂ` via `ℝ → ℂ`. -/
private noncomputable local instance instNormedAlgebraRealMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℝ ℂ (Matrix ι ι ℂ)

/-- `liftOp S` bundled as a `ℂ`-algebra homomorphism. -/
private def liftOpAlgHom (S : Finset (Fin n)) :
    Matrix (S → Fin q) (S → Fin q) ℂ →ₐ[ℂ] QuditOp n q where
  toFun := liftOp S
  map_one' := liftOp_one S
  map_mul' := fun A B => (liftOp_mul S A B).symm
  map_zero' := by ext x y; simp only [liftOp_apply, Matrix.zero_apply, ite_self]
  map_add' := liftOp_add S
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, liftOp_smul, liftOp_one]

/-- The matrix exponential preserves operator support. -/
theorem isSupportedOn_exp {S : Finset (Fin n)} {H : QuditOp n q}
    (hH : IsSupportedOn S H) :
    IsSupportedOn S (NormedSpace.exp H) := by
  obtain ⟨H₀, rfl⟩ := hH
  exact ⟨NormedSpace.exp H₀, (NormedSpace.map_exp (liftOpAlgHom (n := n) (q := q) S).toRingHom
    (liftOpAlgHom (n := n) (q := q) S).toLinearMap.continuous_of_finiteDimensional H₀).symm⟩

/-! ### Operator norm invariance and continuous-time Heisenberg evolution -/

section NormsAndEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left multiplication by a unitary matrix preserves the L2 operator norm. -/
theorem l2OpNorm_unitary_mul {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖U * A‖ = ‖A‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U * A‖ * ‖U * A‖ = ‖A‖ * ‖A‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul]
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

/-- Right multiplication by a unitary matrix preserves the L2 operator norm. -/
theorem l2OpNorm_mul_unitary {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖A * U‖ = ‖A‖ := by
  rw [← l2_opNorm_conjTranspose, conjTranspose_mul,
    l2OpNorm_unitary_mul (by simpa only [star_eq_conjTranspose] using Unitary.star_mem hU),
    l2_opNorm_conjTranspose]

/-- Conjugation by a unitary matrix preserves the L2 operator norm. -/
theorem l2OpNorm_conj_unitary {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖Uᴴ * A * U‖ = ‖A‖ := by
  rw [l2OpNorm_mul_unitary hU,
    l2OpNorm_unitary_mul (by simpa only [star_eq_conjTranspose] using Unitary.star_mem hU)]

/-- The L2 operator norm of a commutator satisfies `‖[A, B]‖ ≤ 2 ‖A‖ ‖B‖`. -/
theorem l2OpNorm_commutator_le (A B : Matrix ι ι ℂ) :
    ‖commutator A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  dsimp only [commutator]
  linarith [norm_sub_le (A * B) (B * A), l2_opNorm_mul A B, l2_opNorm_mul B A]

end NormsAndEvolution

/-- Continuous-time unitary evolution operator `U(t) = exp(-i t H)` generated by `H`. -/
@[expose] noncomputable def unitaryEvol (H : QuditOp n q) (t : ℝ) : QuditOp n q :=
  NormedSpace.exp (((-t : ℂ) * Complex.I) • H)

/-- Continuous-time Heisenberg evolution `τ_t(A) = e^{i t H} A e^{-i t H}`. -/
@[expose] noncomputable def heisenbergEvol (H : QuditOp n q) (t : ℝ) (A : QuditOp n q) :
    QuditOp n q :=
  unitaryEvol H (-t) * A * unitaryEvol H t

theorem unitaryEvol_zero (H : QuditOp n q) : unitaryEvol H 0 = 1 := by
  simp only [unitaryEvol, Complex.ofReal_zero, neg_zero, zero_mul, zero_smul, NormedSpace.exp_zero]

theorem unitaryEvol_add (H : QuditOp n q) (s t : ℝ) :
    unitaryEvol H (s + t) = unitaryEvol H s * unitaryEvol H t := by
  simp only [unitaryEvol]
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _), ← add_smul]
  congr 2
  push_cast
  ring

theorem unitaryEvol_neg_hamiltonian (H : QuditOp n q) (t : ℝ) :
    unitaryEvol (-H) t = unitaryEvol H (-t) := by
  simp only [unitaryEvol, smul_neg, ← neg_smul, Complex.ofReal_neg, neg_neg, neg_mul]

theorem unitaryEvol_conjTranspose {H : QuditOp n q} (hH : H.IsHermitian) (t : ℝ) :
    (unitaryEvol H t)ᴴ = unitaryEvol H (-t) := by
  rw [unitaryEvol, ← star_eq_conjTranspose, NormedSpace.star_exp, star_smul,
    star_eq_conjTranspose, hH.eq]
  simp only [unitaryEvol, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

theorem unitaryEvol_mem_unitaryGroup {H : QuditOp n q} (hH : H.IsHermitian) (t : ℝ) :
    unitaryEvol H t ∈ unitaryGroup (QuditConfig n q) ℂ :=
  NormedSpace.exp_mem_unitary_of_mem_skewAdjoint <| by
    rw [skewAdjoint.mem_iff, star_smul, star_eq_conjTranspose, hH.eq, ← neg_smul]
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, neg_mul, neg_neg]

theorem unitaryEvol_mul_comm (H : QuditOp n q) (t : ℝ) :
    H * unitaryEvol H t = unitaryEvol H t * H :=
  ((Commute.refl H).smul_right _).exp_right

theorem heisenbergEvol_zero (H A : QuditOp n q) : heisenbergEvol H 0 A = A := by
  simp only [heisenbergEvol, neg_zero, unitaryEvol_zero, Matrix.one_mul, Matrix.mul_one]

theorem heisenbergEvol_add (H : QuditOp n q) (s t : ℝ) (A : QuditOp n q) :
    heisenbergEvol H (s + t) A = heisenbergEvol H s (heisenbergEvol H t A) := by
  rw [heisenbergEvol, neg_add, unitaryEvol_add, add_comm s t, unitaryEvol_add]
  simp only [heisenbergEvol, Matrix.mul_assoc]

theorem heisenbergEvol_mul (H : QuditOp n q) (t : ℝ) (A B : QuditOp n q) :
    heisenbergEvol H t (A * B) = heisenbergEvol H t A * heisenbergEvol H t B := by
  simp only [heisenbergEvol, Matrix.mul_assoc, ← Matrix.mul_assoc (unitaryEvol H t),
    ← unitaryEvol_add, add_neg_cancel, unitaryEvol_zero, Matrix.one_mul]

theorem heisenbergEvol_sub (H : QuditOp n q) (t : ℝ) (A B : QuditOp n q) :
    heisenbergEvol H t (A - B) = heisenbergEvol H t A - heisenbergEvol H t B := by
  simp only [heisenbergEvol, Matrix.mul_sub, Matrix.sub_mul]

theorem heisenbergEvol_commutator (H : QuditOp n q) (t : ℝ) (A B : QuditOp n q) :
    heisenbergEvol H t (commutator A B) =
      commutator (heisenbergEvol H t A) (heisenbergEvol H t B) := by
  simp only [commutator, heisenbergEvol_sub, heisenbergEvol_mul]

theorem heisenbergEvol_norm {H : QuditOp n q} (hH : H.IsHermitian) (t : ℝ) (A : QuditOp n q) :
    ‖heisenbergEvol H t A‖ = ‖A‖ := by
  rw [heisenbergEvol, ← unitaryEvol_conjTranspose hH t]
  exact l2OpNorm_conj_unitary (unitaryEvol_mem_unitaryGroup hH t) A

private theorem l2OpNorm_conj_unitaryEvol {H : QuditOp n q} (hH : H.IsHermitian) (s : ℝ)
    (A : QuditOp n q) :
    ‖unitaryEvol H s * A * unitaryEvol H (-s)‖ = ‖A‖ := by
  simpa only [heisenbergEvol, neg_neg] using heisenbergEvol_norm hH (-s) A

theorem heisenbergEvol_isSupportedOn {S : Finset (Fin n)} {H A : QuditOp n q}
    (hH : IsSupportedOn S H) (hA : IsSupportedOn S A) (t : ℝ) :
    IsSupportedOn S (heisenbergEvol H t A) := by
  have hU (s : ℝ) : IsSupportedOn S (unitaryEvol H s) := isSupportedOn_exp (isSupportedOn_smul _ hH)
  simpa only [heisenbergEvol, Finset.union_self] using
    isSupportedOn_mul (isSupportedOn_mul (hU (-t)) hA) (hU t)

theorem heisenbergEvol_neg_hamiltonian (H : QuditOp n q) (t : ℝ) (A : QuditOp n q) :
    heisenbergEvol (-H) t A = heisenbergEvol H (-t) A := by
  simp only [heisenbergEvol, unitaryEvol_neg_hamiltonian, neg_neg]

/-- Derivative of `t ↦ unitaryEvol H t = exp(-i t H)` is `(-i) • (H * unitaryEvol H t)`. -/
theorem hasDerivAt_unitaryEvol (H : QuditOp n q) (t : ℝ) :
    HasDerivAt (fun s => unitaryEvol H s) ((-Complex.I) • (H * unitaryEvol H t)) t := by
  have hsmul (s : ℝ) : ((-s : ℂ) * Complex.I) • H = s • ((-Complex.I) • H) := by
    rw [← smul_assoc, Complex.real_smul, neg_mul, mul_neg]
  simpa only [unitaryEvol, hsmul, Matrix.smul_mul] using
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • H) t

/-- Derivative of `t ↦ unitaryEvol H (-t) = exp(i t H)` is `i • (H * unitaryEvol H (-t))`. -/
private theorem hasDerivAt_unitaryEvol_neg (H : QuditOp n q) (t : ℝ) :
    HasDerivAt (fun s => unitaryEvol H (-s)) (Complex.I • (H * unitaryEvol H (-t))) t := by
  simpa only [unitaryEvol_neg_hamiltonian, Matrix.neg_mul, smul_neg, neg_smul, neg_neg] using
    hasDerivAt_unitaryEvol (-H) t

/-- Heisenberg equation of motion: `d/dt τ_t(A) = i [H, τ_t(A)]`. -/
theorem hasDerivAt_heisenbergEvol (H A : QuditOp n q) (t : ℝ) :
    HasDerivAt (fun s => heisenbergEvol H s A)
      (Complex.I • commutator H (heisenbergEvol H t A)) t := by
  refine (((hasDerivAt_unitaryEvol_neg H t).mul_const A).fun_mul
    (hasDerivAt_unitaryEvol H t)).congr_deriv ?_
  rw [unitaryEvol_mul_comm H t]
  simp only [heisenbergEvol, commutator, Matrix.smul_mul, Matrix.mul_smul, neg_smul,
    Matrix.mul_neg, smul_sub, Matrix.mul_assoc]
  abel

end OperatorSupport

/-! ### Local Hamiltonians and Lieb-Robinson velocities -/

section LocalHamiltonians

variable {n q : ℕ}

/-- A finite local Hermitian Hamiltonian `H = ∑ k, term k` on an `n`-qudit system over a graph
`G : SimpleGraph (Fin n)` with interaction diameter at most `r`, interaction norm bound `J`, and
at most `N_site` terms touching any single site. -/
structure LocalInteraction (G : SimpleGraph (Fin n)) (q r : ℕ) (J : ℝ) (N_site : ℕ) where
  /-- Index type of interaction terms. -/
  ι : Type
  /-- Finiteness of the interaction index set. -/
  [fintype : Fintype ι]
  /-- Decidable equality on the interaction index set. -/
  [decEq : DecidableEq ι]
  /-- Support subset of each interaction term. -/
  supp : ι → Finset (Fin n)
  /-- Local Hermitian interaction operator for each term. -/
  term : ι → QuditOp n q
  /-- Nonnegativity of the interaction strength bound `J`. -/
  J_nonneg : 0 ≤ J
  /-- Every interaction term is Hermitian. -/
  isHermitian : ∀ k, (term k).IsHermitian
  /-- Every interaction term is supported on its declared support set. -/
  supported : ∀ k, IsSupportedOn (supp k) (term k)
  /-- Every interaction support has graph diameter at most `r`. -/
  diam_le : ∀ k, ∀ u ∈ supp k, ∀ v ∈ supp k, G.edist u v ≤ r
  /-- Every interaction term has L2 operator norm at most `J`. -/
  norm_le : ∀ k, ‖term k‖ ≤ J
  /-- Every vertex belongs to at most `N_site` interaction supports. -/
  site_card_le : ∀ x : Fin n, (Finset.univ.filter fun k => x ∈ supp k).card ≤ N_site

attribute [instance] LocalInteraction.fintype LocalInteraction.decEq

namespace LocalInteraction

variable {G : SimpleGraph (Fin n)} {r N_site : ℕ} {J : ℝ}

/-- The total Hamiltonian `∑ k, H.term k`. -/
@[expose] def hamiltonian (H : LocalInteraction G q r J N_site) : QuditOp n q :=
  ∑ k : H.ι, H.term k

theorem hamiltonian_isHermitian (H : LocalInteraction G q r J N_site) :
    H.hamiltonian.IsHermitian := by
  rw [IsHermitian, hamiltonian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ => (H.isHermitian k).eq

/-- Negating all interaction terms yields a `LocalInteraction` with the same parameters. -/
@[expose] def neg (H : LocalInteraction G q r J N_site) :
    LocalInteraction G q r J N_site where
  ι := H.ι
  fintype := H.fintype
  decEq := H.decEq
  supp := H.supp
  term := fun k => -H.term k
  J_nonneg := H.J_nonneg
  isHermitian := fun k => by
    rw [IsHermitian, conjTranspose_neg, (H.isHermitian k).eq]
  supported := fun k => isSupportedOn_neg (H.supported k)
  diam_le := H.diam_le
  norm_le := fun k => by rw [norm_neg]; exact H.norm_le k
  site_card_le := H.site_card_le

theorem neg_hamiltonian (H : LocalInteraction G q r J N_site) :
    H.neg.hamiltonian = -H.hamiltonian :=
  Finset.sum_neg_distrib (f := H.term)

/-- Restricting a local interaction to a subset `S ⊆ Fin n` retains only terms whose support is
contained in `S` and zeroes out all other terms. -/
@[expose] def restrict (H : LocalInteraction G q r J N_site) (S : Finset (Fin n)) :
    LocalInteraction G q r J N_site where
  ι := H.ι
  fintype := H.fintype
  decEq := H.decEq
  supp := H.supp
  term := fun k => if H.supp k ⊆ S then H.term k else 0
  J_nonneg := H.J_nonneg
  isHermitian := fun k => by
    split_ifs
    · exact H.isHermitian k
    · exact isHermitian_zero
  supported := fun k => by
    split_ifs
    · exact H.supported k
    · exact isSupportedOn_zero _
  diam_le := H.diam_le
  norm_le := fun k => by
    split_ifs
    · exact H.norm_le k
    · rw [norm_zero]; exact H.J_nonneg
  site_card_le := H.site_card_le

theorem restrict_hamiltonian_isSupportedOn (H : LocalInteraction G q r J N_site)
    (S : Finset (Fin n)) :
    IsSupportedOn S (H.restrict S).hamiltonian :=
  isSupportedOn_sum Finset.univ S _ fun k _ => by
    dsimp only [restrict]
    split_ifs with hk
    · exact isSupportedOn_mono hk (H.supported k)
    · exact isSupportedOn_zero S

theorem hamiltonian_sub_restrict (H : LocalInteraction G q r J N_site) (S : Finset (Fin n)) :
    H.hamiltonian - (H.restrict S).hamiltonian =
      ∑ k ∈ Finset.univ.filter (fun k => ¬ H.supp k ⊆ S), H.term k := by
  rw [show (H.restrict S).hamiltonian = ∑ k : H.ι, if H.supp k ⊆ S then H.term k else 0 from rfl,
    hamiltonian, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem neg_restrict_hamiltonian (H : LocalInteraction G q r J N_site) (S : Finset (Fin n)) :
    (H.neg.restrict S).hamiltonian = -(H.restrict S).hamiltonian := by
  simp only [hamiltonian, neg, restrict, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

end LocalInteraction

/-- Lieb-Robinson velocity `v_LR = 2 J (Δ + 1)^r N_site exp(μ r)` for exponential decay rate `μ`. -/
@[expose] noncomputable def lrVelocity (Δ r : ℕ) (J : ℝ) (N_site : ℕ) (μ : ℝ) : ℝ :=
  2 * J * ((Δ + 1 : ℝ) ^ r * (N_site : ℝ)) * Real.exp (μ * (r : ℝ))

theorem lrVelocity_nonneg (Δ r : ℕ) {J : ℝ} (hJ : 0 ≤ J) (N_site : ℕ) (μ : ℝ) :
    0 ≤ lrVelocity Δ r J N_site μ := by
  unfold lrVelocity
  positivity

/-- BHV truncation velocity `v_BHV = lrVelocity Δ r J N_site (μ + log(Δ + 1))`. -/
@[expose] noncomputable def bhvVelocity (Δ r : ℕ) (J : ℝ) (N_site : ℕ) (μ : ℝ) : ℝ :=
  lrVelocity Δ r J N_site (μ + Real.log (Δ + 1 : ℝ))

theorem bhvVelocity_nonneg (Δ r : ℕ) {J : ℝ} (hJ : 0 ≤ J) (N_site : ℕ) (μ : ℝ) :
    0 ≤ bhvVelocity Δ r J N_site μ :=
  lrVelocity_nonneg Δ r hJ N_site _

end LocalHamiltonians

/-! ### Elementary zero-integral differential comparison lemmas -/

section DifferentialComparison

open Filter Topology

/-- Finite-dimensional strict-crossing differential comparison lemma: if `‖F k 0‖ < w k 0` for all
`k` and at any point `s ∈ [0, t]` where `∀ j, ‖F j s‖ ≤ w j s` we have `‖F' k s‖ < w' k s`, then
`‖F k t‖ ≤ w k t` for all `k`. -/
private theorem forall_norm_le_of_crossing {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F F' : ι → ℝ → E} {w w' : ι → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hF : ∀ k, ∀ s ∈ Set.Icc 0 t, HasDerivAt (F k) (F' k s) s)
    (hw : ∀ k, ∀ s ∈ Set.Icc 0 t, HasDerivAt (w k) (w' k s) s)
    (h0 : ∀ k, ‖F k 0‖ < w k 0)
    (hcross : ∀ k, ∀ s ∈ Set.Icc 0 t, (∀ j, ‖F j s‖ ≤ w j s) → ‖F' k s‖ < w' k s) :
    ∀ k, ‖F k t‖ ≤ w k t := by
  let S : Set ℝ := {s ∈ Set.Icc 0 t | ∃ k, w k s ≤ ‖F k s‖}
  have hS_closed : IsClosed S := by
    rw [show S = ⋃ k : ι, Set.Icc 0 t ∩ (fun s => ‖F k s‖ - w k s) ⁻¹' Set.Ici 0 by
      ext s
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Ici, sub_nonneg, exists_and_left]]
    refine isClosed_iUnion_of_finite fun k =>
      ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc isClosed_Ici
    exact fun s hs =>
      ((hF k s hs).continuousAt.norm.sub (hw k s hs).continuousAt).continuousWithinAt
  intro k
  by_contra hgt
  obtain ⟨s₀, ⟨hs₀Icc, k₀, hk₀⟩, hs₀min⟩ :=
    (isCompact_Icc.of_isClosed_subset hS_closed fun _ hs => hs.1).exists_isMinOn
      ⟨t, ⟨ht, le_rfl⟩, k, le_of_lt (not_le.mp hgt)⟩ continuousOn_id
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀Icc.1 fun h0eq =>
    not_lt_of_ge (h0eq ▸ hk₀) (h0 k₀)
  have hlt_all : ∀ j, ∀ s ∈ Set.Ioo 0 s₀, ‖F j s‖ < w j s := fun j s hs =>
    lt_of_not_ge fun hge =>
      not_le_of_gt hs.2 (hs₀min ⟨⟨hs.1.le, hs.2.le.trans hs₀Icc.2⟩, j, hge⟩)
  have hle_all : ∀ j, ‖F j s₀‖ ≤ w j s₀ := fun j =>
    le_of_tendsto_of_tendsto (hF j s₀ hs₀Icc).continuousAt.norm.continuousWithinAt
      (hw j s₀ hs₀Icc).continuousAt.continuousWithinAt
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hs₀_pos) fun s hs => (hlt_all j s hs).le)
  have hslope_w := (hasDerivAt_iff_tendsto_slope.mp (hw k₀ s₀ hs₀Icc)).mono_left <|
    nhdsWithin_mono s₀ fun _ (hs : _ ∈ Set.Iio s₀) => ne_of_lt hs
  have hslope_F := (hasDerivAt_iff_tendsto_slope.mp (hF k₀ s₀ hs₀Icc)).norm.mono_left <|
    nhdsWithin_mono s₀ fun _ (hs : _ ∈ Set.Iio s₀) => ne_of_lt hs
  have hlim : w' k₀ s₀ ≤ ‖F' k₀ s₀‖ := by
    refine le_of_tendsto_of_tendsto hslope_w hslope_F ?_
    filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with s hs
    rw [slope_def_field, slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_neg (sub_neg.mpr hs.2), ← neg_div_neg_eq, neg_sub, neg_sub, norm_sub_rev,
      ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right
      (by linarith [norm_sub_norm_le (F k₀ s₀) (F k₀ s), hlt_all k₀ s hs]) (sub_pos.mpr hs.2).le
  exact not_lt_of_ge hlim (hcross k₀ s₀ hs₀Icc hle_all)

/-- One-dimensional differential norm comparison without Bochner integrals: if `F : ℝ → E` and
`g : ℝ → ℝ` are differentiable on `[0, t]` with `‖F' s‖ ≤ g' s`, then `‖F t - F 0‖ ≤ g t - g 0`. -/
theorem norm_sub_le_of_norm_hasDerivAt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → E} {g g' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF : ∀ s ∈ Set.Icc 0 t, HasDerivAt F (F' s) s)
    (hg : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (g' s) s)
    (hle : ∀ s ∈ Set.Icc 0 t, ‖F' s‖ ≤ g' s) :
    ‖F t - F 0‖ ≤ g t - g 0 := by
  suffices hε : ∀ ε > 0, ‖F t - F 0‖ ≤ g t - g 0 + ε * (t + 1) by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have ht1 : 0 < t + 1 := by linarith
    simpa only [div_mul_cancel₀ _ ht1.ne'] using hε (δ / (t + 1)) (div_pos hδ ht1)
  intro ε hε
  exact forall_norm_le_of_crossing (ι := Unit) (F := fun _ s => F s - F 0) (F' := fun _ => F')
    (w := fun _ s => g s - g 0 + ε * (s + 1)) (w' := fun _ s => g' s + ε) ht
    (fun _ s hs => (hF s hs).sub_const (F 0))
    (fun _ s hs => by
      simpa only [mul_one] using ((hg s hs).sub_const (g 0)).fun_add
        (((hasDerivAt_id' s).add_const 1).const_mul ε))
    (fun _ => by simp only [sub_self, norm_zero, zero_add, mul_one, hε])
    (fun _ s hs _ => by linarith [hle s hs]) ()

/-- Finite-dimensional vector differential comparison lemma without Bochner integrals: if a family
`F : ι → ℝ → E` satisfies `‖F'_k(s)‖ ≤ ∑ j, M k j * ‖F_j(s)‖` with `M k j ≥ 0` on `[0, t]`, and
a scalar supersolution `u : ι → ℝ → ℝ` satisfies `‖F_k(0)‖ ≤ u_k(0)` and
`∑ j, M k j * u_j(s) ≤ u'_k(s)` on `[0, t]`, then `‖F_k(t)‖ ≤ u_k(t)` for all `k`. -/
theorem vector_norm_le_of_deriv_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F F' : ι → ℝ → E} {u u' : ι → ℝ → ℝ} {M : ι → ι → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hM : ∀ k j, 0 ≤ M k j)
    (hF : ∀ k, ∀ s ∈ Set.Icc 0 t, HasDerivAt (F k) (F' k s) s)
    (hu : ∀ k, ∀ s ∈ Set.Icc 0 t, HasDerivAt (u k) (u' k s) s)
    (hF' : ∀ k, ∀ s ∈ Set.Icc 0 t, ‖F' k s‖ ≤ ∑ j, M k j * ‖F j s‖)
    (h0 : ∀ k, ‖F k 0‖ ≤ u k 0)
    (hu' : ∀ k, ∀ s ∈ Set.Icc 0 t, ∑ j, M k j * u j s ≤ u' k s) :
    ∀ k, ‖F k t‖ ≤ u k t := by
  let K : ℝ := (∑ k, ∑ j, M k j) + 1
  suffices hε : ∀ ε > 0, ∀ k, ‖F k t‖ ≤ u k t + ε * Real.exp (K * t) by
    intro k
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    simpa only [div_mul_cancel₀ _ (Real.exp_pos (K * t)).ne'] using
      hε (δ / Real.exp (K * t)) (div_pos hδ (Real.exp_pos _)) k
  intro ε hε
  refine forall_norm_le_of_crossing (F := F) (F' := F')
    (w := fun k s => u k s + ε * Real.exp (K * s))
    (w' := fun k s => u' k s + ε * (Real.exp (K * s) * K)) ht hF
    (fun k s hs => (hu k s hs).fun_add
      ((((hasDerivAt_id' s).const_mul K).congr_deriv (mul_one K)).exp.const_mul ε))
    (fun k => by
      simp only [mul_zero, Real.exp_zero, mul_one]
      linarith [h0 k])
    (fun k s hs hle => ?_)
  have hK_gt : ∑ j, M k j < K := by
    linarith [Finset.single_le_sum (f := fun k' => ∑ j, M k' j)
      (fun k' _ => Finset.sum_nonneg fun j _ => hM k' j) (Finset.mem_univ k)]
  have h1 : ‖F' k s‖ ≤ (∑ j, M k j * u j s) + (∑ j, M k j) * (ε * Real.exp (K * s)) := by
    simpa only [mul_add, Finset.sum_add_distrib, Finset.sum_mul] using
      (hF' k s hs).trans <| Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hle j) (hM k j)
  have h2 := mul_lt_mul_of_pos_right hK_gt (mul_pos hε (Real.exp_pos (K * s)))
  linarith [hu' k s hs]

end DifferentialComparison

/-! ### Lieb-Robinson commutator bound and BHV local-evolution truncation -/

section LiebRobinson

variable {n q : ℕ}

private theorem isHermitian_sum_terms {G : SimpleGraph (Fin n)} {r N_site : ℕ} {J : ℝ}
    (H : LocalInteraction G q r J N_site) (S : Finset H.ι) :
    (∑ j ∈ S, H.term j).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (H.isHermitian j).eq

private theorem hasDerivAt_const_mul_exp_sub (c v a s : ℝ) :
    HasDerivAt (fun x => c * Real.exp (v * x - a)) (c * Real.exp (v * s - a) * v) s := by
  simpa only [mul_one, mul_assoc] using
    ((((hasDerivAt_id' s).const_mul v).sub_const a).exp).const_mul c

/-- Interaction-picture derivative identity: for any observable `B` supported on `Y`, conjugating
`[τ_t(A), B]` by the unitary evolution generated by the terms disjoint from `Y` cancels those
terms from `d/dt [τ_t(A), B]`, leaving only the double commutators with terms intersecting `Y`. -/
private theorem hasDerivAt_interactionPicture_commutator
    {G : SimpleGraph (Fin n)} {r N_site : ℕ} {J : ℝ}
    (H : LocalInteraction G q r J N_site) (A B : QuditOp n q)
    {Y : Finset (Fin n)} (hB : IsSupportedOn Y B) (t : ℝ) :
    let Hout : QuditOp n q := ∑ j ∈ Finset.univ.filter (fun j => Disjoint (H.supp j) Y), H.term j
    let Hin : QuditOp n q := ∑ j ∈ Finset.univ.filter (fun j => ¬ Disjoint (H.supp j) Y), H.term j
    HasDerivAt
      (fun s => unitaryEvol Hout s * commutator (heisenbergEvol H.hamiltonian s A) B *
        unitaryEvol Hout (-s))
      (Complex.I • (unitaryEvol Hout t *
        commutator (commutator Hin (heisenbergEvol H.hamiltonian t A)) B *
        unitaryEvol Hout (-t)))
      t := by
  intro Hout Hin
  have hsplit : H.hamiltonian = Hout + Hin :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ H.term).symm
  have hHout_comm : commutator Hout B = 0 := by
    rw [commutator_sum_left]
    exact Finset.sum_eq_zero fun j hj =>
      commutator_eq_zero_of_isSupportedOn_disjoint (Finset.mem_filter.mp hj).2 (H.supported j) hB
  have hA := hasDerivAt_heisenbergEvol H.hamiltonian A t
  have hC : HasDerivAt (fun s => commutator (heisenbergEvol H.hamiltonian s A) B)
      (Complex.I •
        commutator (commutator H.hamiltonian (heisenbergEvol H.hamiltonian t A)) B) t := by
    refine ((hA.mul_const B).fun_sub (hA.const_mul B)).congr_deriv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    rfl
  refine (((hasDerivAt_unitaryEvol Hout t).fun_mul hC).fun_mul
    (hasDerivAt_unitaryEvol_neg Hout t)).congr_deriv ?_
  have hjac : commutator (commutator H.hamiltonian (heisenbergEvol H.hamiltonian t A)) B =
      commutator Hout (commutator (heisenbergEvol H.hamiltonian t A) B) +
        commutator (commutator Hin (heisenbergEvol H.hamiltonian t A)) B := by
    rw [hsplit, commutator_add_left, commutator_add_left, commutator_jacobi, hHout_comm]
    simp only [commutator, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  rw [hjac, unitaryEvol_mul_comm Hout t]
  simp only [commutator, Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_mul,
    smul_add, smul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]
  abel

private theorem norm_interPicComm_deriv_le
    {G : SimpleGraph (Fin n)} {r N_site : ℕ} {J : ℝ}
    (H : LocalInteraction G q r J N_site) (A B : QuditOp n q)
    (Y : Finset (Fin n)) (s : ℝ) :
    let Hout : QuditOp n q := ∑ j ∈ Finset.univ.filter (fun j => Disjoint (H.supp j) Y), H.term j
    let Hin : QuditOp n q := ∑ j ∈ Finset.univ.filter (fun j => ¬ Disjoint (H.supp j) Y), H.term j
    ‖Complex.I • (unitaryEvol Hout s *
        commutator (commutator Hin (heisenbergEvol H.hamiltonian s A)) B *
        unitaryEvol Hout (-s))‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j => ¬ Disjoint (H.supp j) Y),
        2 * ‖B‖ * ‖commutator (heisenbergEvol H.hamiltonian s A) (H.term j)‖ := by
  intro Hout Hin
  rw [norm_smul, Complex.norm_I, one_mul,
    l2OpNorm_conj_unitaryEvol (isHermitian_sum_terms H _) s]
  simp only [Hin, commutator_sum_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (l2OpNorm_commutator_le _ _).trans_eq ?_
  rw [commutator_anticomm (H.term j), norm_neg]
  ring

/-- Every nonempty interaction support has cardinality at most `(Δ + 1) ^ r`. -/
private theorem card_supp_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ r N_site : ℕ}
    {J : ℝ} (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {k : H.ι} (hk : (H.supp k).Nonempty) :
    (H.supp k).card ≤ (Δ + 1) ^ r := by
  classical
  obtain ⟨u, hu⟩ := hk
  exact (Finset.card_le_card fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, H.diam_le k u hu v hv⟩).trans
    (G.card_edist_le_le hΔ u r)

/-- At most `|Y| * N_site` interaction terms have support intersecting `Y`. -/
private theorem card_intersecting_le {G : SimpleGraph (Fin n)} {r N_site : ℕ} {J : ℝ}
    (H : LocalInteraction G q r J N_site) (Y : Finset (Fin n)) :
    (Finset.univ.filter (fun j : H.ι => ¬ Disjoint (H.supp j) Y)).card ≤ Y.card * N_site := by
  classical
  have hsub : Finset.univ.filter (fun j : H.ι => ¬ Disjoint (H.supp j) Y) ⊆
      Y.biUnion (fun x => Finset.univ.filter (fun j : H.ι => x ∈ H.supp j)) := fun j hj => by
    obtain ⟨x, hxJ, hxY⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
    exact Finset.mem_biUnion.mpr ⟨x, hxY, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxJ⟩⟩
  calc (Finset.univ.filter (fun j : H.ι => ¬ Disjoint (H.supp j) Y)).card
      ≤ ∑ x ∈ Y, (Finset.univ.filter (fun j : H.ι => x ∈ H.supp j)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ Y.card * N_site := by
        simpa only [Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun x _ => H.site_card_le x

/-- Truncated natural distance `min(setEdist G X Z, L)`. -/
private noncomputable def truncDist (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (L : ℕ) (Z : Finset (Fin n)) : ℕ :=
  (min (setEdist G X Z) L).toNat

private theorem natCast_truncDist (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (L : ℕ) (Z : Finset (Fin n)) :
    (truncDist G X L Z : ℕ∞) = min (setEdist G X Z) L :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top L) (min_le_right _ _))

private theorem truncDist_eq_zero_of_not_disjoint (G : SimpleGraph (Fin n))
    {X Z : Finset (Fin n)} (L : ℕ) (h : ¬ Disjoint X Z) :
    truncDist G X L Z = 0 := by
  simp only [truncDist, setEdist_eq_zero_of_not_disjoint G h, zero_le, min_eq_left, ENat.toNat_zero]

private theorem truncDist_eq_of_le_setEdist (G : SimpleGraph (Fin n)) {X Y : Finset (Fin n)}
    {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y) : truncDist G X L Y = L := by
  simp only [truncDist, min_eq_right hL, ENat.toNat_natCast]

/-- If `Z_j` and `Z_k` intersect and `Z_j` has diameter at most `r`, then
`truncDist G X L Z_k ≤ truncDist G X L Z_j + r`. -/
private theorem truncDist_triangle_of_not_disjoint (G : SimpleGraph (Fin n))
    (X : Finset (Fin n)) (L r : ℕ) {Z_j Z_k : Finset (Fin n)}
    (hjk : ¬ Disjoint Z_j Z_k) (hdiam : ∀ u ∈ Z_j, ∀ v ∈ Z_j, G.edist u v ≤ r) :
    truncDist G X L Z_k ≤ truncDist G X L Z_j + r := by
  obtain ⟨w, hwj, hwk⟩ := Finset.not_disjoint_iff.mp hjk
  have hedist : setEdist G X Z_k ≤ setEdist G X Z_j + r :=
    tsub_le_iff_right.mp <| (le_setEdist_iff G X Z_j _).mpr fun u hu v hv =>
      tsub_le_iff_right.mpr <|
        (setEdist_le_of_mem G hu hwk).trans <|
          G.edist_triangle.trans (add_le_add le_rfl (hdiam v hv w hwj))
  have hcast : (truncDist G X L Z_k : ℕ∞) ≤ (truncDist G X L Z_j : ℕ∞) + r := by
    rw [natCast_truncDist, natCast_truncDist]
    rcases le_total (setEdist G X Z_j) L with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans hedist
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans le_self_add
  exact_mod_cast hcast

private theorem exp_sub_truncDist_le (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (L : ℕ)
    {r N_site : ℕ} {J : ℝ} (H : LocalInteraction G q r J N_site)
    {j : H.ι} {Y : Finset (Fin n)} (hjk : ¬ Disjoint (H.supp j) Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) :
    Real.exp (x - μ * (truncDist G X L (H.supp j) : ℝ)) ≤
      Real.exp (μ * r) * Real.exp (x - μ * (truncDist G X L Y : ℝ)) := by
  have htri : (truncDist G X L Y : ℝ) ≤ (truncDist G X L (H.supp j) : ℝ) + r := by
    exact_mod_cast truncDist_triangle_of_not_disjoint G X L r hjk (H.diam_le j)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Duhamel interaction-picture derivative:
`d/ds τ_{t - s}^H (τ_s^K(A)) = i · τ_{t - s}^H ([K - H, τ_s^K(A)])`. -/
private theorem hasDerivAt_heisenbergEvol_comp (H K A : QuditOp n q) (t s : ℝ) :
    HasDerivAt (fun x => heisenbergEvol H (t - x) (heisenbergEvol K x A))
      (Complex.I • heisenbergEvol H (t - s)
        (commutator (K - H) (heisenbergEvol K s A))) s := by
  have hU1 : HasDerivAt (fun x => unitaryEvol H (x - t))
      ((-Complex.I) • (H * unitaryEvol H (s - t))) s := by
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_unitaryEvol H (s - t)).scomp s ((hasDerivAt_id' s).sub_const t)
  have hU2 : HasDerivAt (fun x => unitaryEvol H (t - x))
      (Complex.I • (H * unitaryEvol H (t - s))) s := by
    simpa only [Function.comp_def, neg_sub, one_smul] using
      (hasDerivAt_unitaryEvol_neg H (s - t)).scomp s ((hasDerivAt_id' s).sub_const t)
  have hF_eq : (fun x => heisenbergEvol H (t - x) (heisenbergEvol K x A)) = fun x =>
      unitaryEvol H (x - t) * heisenbergEvol K x A * unitaryEvol H (t - x) :=
    funext fun x => by simp only [heisenbergEvol, neg_sub]
  rw [hF_eq]
  refine ((hU1.fun_mul (hasDerivAt_heisenbergEvol K A s)).fun_mul hU2).congr_deriv ?_
  conv_rhs => rw [heisenbergEvol]
  rw [neg_sub, unitaryEvol_mul_comm H (s - t)]
  simp only [commutator, Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_mul,
    smul_sub, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Term-level Lieb-Robinson commutator bound for `t ≥ 0`:
`‖[τ_t(A), H_k]‖ ≤ 2 ‖A‖ J exp(v_LR t - μ d_X(k))`. -/
private theorem lieb_robinson_term_bound_nonneg {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Δ r N_site : ℕ} {J : ℝ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (H : LocalInteraction G q r J N_site) {X : Finset (Fin n)} {A : QuditOp n q}
    (hA : IsSupportedOn X A) (L : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ k : H.ι, ‖commutator (heisenbergEvol H.hamiltonian t A) (H.term k)‖ ≤
      2 * ‖A‖ * J *
        Real.exp (lrVelocity Δ r J N_site μ * t - μ * (truncDist G X L (H.supp k) : ℝ)) := by
  classical
  have hJ := H.J_nonneg
  let N (k : H.ι) : Finset H.ι := Finset.univ.filter fun j => ¬ Disjoint (H.supp j) (H.supp k)
  let Hout (k : H.ι) : QuditOp n q :=
    ∑ j ∈ Finset.univ.filter (fun j => Disjoint (H.supp j) (H.supp k)), H.term j
  let F (k : H.ι) (s : ℝ) : QuditOp n q :=
    unitaryEvol (Hout k) s * commutator (heisenbergEvol H.hamiltonian s A) (H.term k) *
      unitaryEvol (Hout k) (-s)
  have hF_norm (k : H.ι) (s : ℝ) :
      ‖F k s‖ = ‖commutator (heisenbergEvol H.hamiltonian s A) (H.term k)‖ :=
    l2OpNorm_conj_unitaryEvol (isHermitian_sum_terms H _) s _
  let M (k j : H.ι) : ℝ := if ¬ Disjoint (H.supp j) (H.supp k) then 2 * J else 0
  let v : ℝ := lrVelocity Δ r J N_site μ
  let u (k : H.ι) (s : ℝ) : ℝ :=
    2 * ‖A‖ * J * Real.exp (v * s - μ * (truncDist G X L (H.supp k) : ℝ))
  have hsumM (k : H.ι) (f : H.ι → ℝ) : ∑ j, M k j * f j = ∑ j ∈ N k, 2 * J * f j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [M]
    split_ifs <;> simp
  exact fun k => hF_norm k t ▸ vector_norm_le_of_deriv_le (u := u) (M := M) ht
    (fun k j => by dsimp only [M]; split_ifs <;> positivity)
    (fun k s _ => hasDerivAt_interactionPicture_commutator H A (H.term k) (H.supported k) s)
    (fun k s _ => hasDerivAt_const_mul_exp_sub _ v _ s)
    (fun k s _ => by
      rw [hsumM]
      refine (norm_interPicComm_deriv_le H A (H.term k) (H.supp k) s).trans
        (Finset.sum_le_sum fun j _ => ?_)
      have := H.norm_le k
      rw [← hF_norm j s]
      gcongr)
    (fun k => by
      rw [hF_norm k 0, heisenbergEvol_zero]
      by_cases hdisj : Disjoint X (H.supp k)
      · rw [commutator_eq_zero_of_isSupportedOn_disjoint hdisj hA (H.supported k), norm_zero]
        positivity
      · simp only [u, truncDist_eq_zero_of_not_disjoint G L hdisj, Nat.cast_zero, mul_zero,
          sub_zero, Real.exp_zero, mul_one]
        have := H.norm_le k
        exact (l2OpNorm_commutator_le A (H.term k)).trans (by gcongr))
    (fun k s _ => by
      rw [hsumM]
      by_cases hk_emp : H.supp k = ∅
      · dsimp only [N]
        rw [Finset.filter_eq_empty_iff.mpr fun j _ => by simp [hk_emp], Finset.sum_empty]
        exact mul_nonneg (by positivity) (lrVelocity_nonneg Δ r hJ N_site μ)
      · have hterm : ∀ j ∈ N k, 2 * J * u j s ≤ 2 * J * Real.exp (μ * r) * u k s := fun j hj => by
          have := exp_sub_truncDist_le G X L H (Finset.mem_filter.mp hj).2 hμ (v * s)
          dsimp only [u]
          rw [show 2 * J * Real.exp (μ * r) *
              (2 * ‖A‖ * J * Real.exp (v * s - μ * (truncDist G X L (H.supp k) : ℝ))) =
              2 * J * (2 * ‖A‖ * J *
                (Real.exp (μ * r) * Real.exp (v * s - μ * (truncDist G X L (H.supp k) : ℝ))))
            by ring]
          gcongr
        have hcard : ((N k).card : ℝ) ≤ (Δ + 1 : ℝ) ^ r * (N_site : ℝ) := by
          exact_mod_cast (card_intersecting_le H (H.supp k)).trans
            (Nat.mul_le_mul_right N_site
              (card_supp_le hΔ H (Finset.ne_empty_iff_nonempty.mp hk_emp)))
        calc ∑ j ∈ N k, 2 * J * u j s
            ≤ ((N k).card : ℝ) * (2 * J * Real.exp (μ * r) * u k s) := by
              simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
          _ ≤ ((Δ + 1 : ℝ) ^ r * (N_site : ℝ)) * (2 * J * Real.exp (μ * r) * u k s) := by gcongr
          _ = u k s * v := by dsimp only [v, lrVelocity]; ring) k

/-- Nonnegative-time right-cardinality Lieb-Robinson bound:
`‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ |Y| exp(v_LR t - μ L)` for `t ≥ 0`. -/
private theorem lieb_robinson_commutator_bound_right_nonneg
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ r N_site : ℕ} {J : ℝ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {X Y : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y) {μ : ℝ} (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖commutator (heisenbergEvol H.hamiltonian t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (lrVelocity Δ r J N_site μ * t - μ * (L : ℝ)) := by
  classical
  have hJ := H.J_nonneg
  by_cases hY : Y = ∅
  · subst hY
    obtain ⟨c, rfl⟩ := isSupportedOn_empty_exists_smul hB
    simp [commutator]
  · by_cases hL0 : L = 0
    · subst hL0
      have hYpos : (1 : ℝ) ≤ (Y.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hY)
      have hexp1 : 1 ≤ Real.exp (lrVelocity Δ r J N_site μ * t - μ * ((0 : ℕ) : ℝ)) := by
        simpa only [Nat.cast_zero, mul_zero, sub_zero] using
          Real.one_le_exp (mul_nonneg (lrVelocity_nonneg Δ r hJ N_site μ) ht)
      calc ‖commutator (heisenbergEvol H.hamiltonian t A) B‖
          ≤ 2 * ‖heisenbergEvol H.hamiltonian t A‖ * ‖B‖ := l2OpNorm_commutator_le _ _
        _ = 2 * ‖A‖ * ‖B‖ * 1 * 1 := by
            rw [heisenbergEvol_norm H.hamiltonian_isHermitian t A]
            ring
        _ ≤ _ := by gcongr
    · have hdisjXY : Disjoint X Y := disjoint_of_zero_lt_setEdist G <|
        lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_ne_zero hL0) hL
      let N : Finset H.ι := Finset.univ.filter fun j => ¬ Disjoint (H.supp j) Y
      let v : ℝ := lrVelocity Δ r J N_site μ
      let g (s : ℝ) : ℝ := 2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (v * s - μ * L)
      have hcomp := norm_sub_le_of_norm_hasDerivAt_le (g := g) (g' := fun s => g s * v) ht
        (fun s _ => hasDerivAt_interactionPicture_commutator H A B hB s)
        (fun s _ => hasDerivAt_const_mul_exp_sub _ v _ s)
        (fun s hs => by
          have hcard : (N.card : ℝ) ≤ (Y.card : ℝ) * (N_site : ℝ) := by
            exact_mod_cast card_intersecting_le H Y
          have hpow1 : (1 : ℝ) ≤ (Δ + 1 : ℝ) ^ r :=
            one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg Δ))
          have hterm : ∀ j ∈ N,
              2 * ‖B‖ * ‖commutator (heisenbergEvol H.hamiltonian s A) (H.term j)‖ ≤
                4 * ‖A‖ * ‖B‖ * J * Real.exp (μ * r) * Real.exp (v * s - μ * L) := fun j hj => by
            have htb := lieb_robinson_term_bound_nonneg hΔ H hA L hμ hs.1 j
            have hexp := exp_sub_truncDist_le G X L H (Finset.mem_filter.mp hj).2 hμ (v * s)
            rw [truncDist_eq_of_le_setEdist G hL] at hexp
            calc _ ≤ 2 * ‖B‖ * (2 * ‖A‖ * J *
                    (Real.exp (μ * r) * Real.exp (v * s - μ * L))) := by
                  gcongr
                  exact htb.trans (by gcongr)
              _ = _ := by ring
          calc _ ≤ (N.card : ℝ) *
                  (4 * ‖A‖ * ‖B‖ * J * Real.exp (μ * r) * Real.exp (v * s - μ * L)) :=
                (norm_interPicComm_deriv_le H A B Y s).trans <| by
                  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
            _ ≤ ((Y.card : ℝ) * (N_site : ℝ)) *
                  (4 * ‖A‖ * ‖B‖ * J * Real.exp (μ * r) * Real.exp (v * s - μ * L)) := by gcongr
            _ = g s * (2 * J * (1 * (N_site : ℝ)) * Real.exp (μ * r)) := by dsimp only [g]; ring
            _ ≤ g s * (2 * J * ((Δ + 1 : ℝ) ^ r * (N_site : ℝ)) * Real.exp (μ * r)) := by gcongr
            _ = g s * v := rfl)
      simp only [neg_zero, unitaryEvol_zero, Matrix.one_mul, Matrix.mul_one, heisenbergEvol_zero,
        commutator_eq_zero_of_isSupportedOn_disjoint hdisjXY hA hB, sub_zero,
        l2OpNorm_conj_unitaryEvol (isHermitian_sum_terms H _) t] at hcomp
      have hg0 : 0 ≤ g 0 := by dsimp only [g]; positivity
      linarith

/-- **Lieb-Robinson commutator bound (right-support cardinality form)**
([Lieb and Robinson][LiebRobinson1972]; [Nachtergaele and Sims][NachtergaeleSims2006]):
for a local Hamiltonian `H` on a graph of maximum degree at most `Δ`, observables `A` supported on
`X` and `B` supported on `Y` at distance at least `L`, decay rate `μ ≥ 0`, and any real time `t`,
`‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ |Y| exp(v_LR |t| - μ L)`. -/
theorem lieb_robinson_commutator_bound_right
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ r N_site : ℕ} {J : ℝ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {X Y : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y) {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    ‖commutator (heisenbergEvol H.hamiltonian t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (lrVelocity Δ r J N_site μ * |t| - μ * (L : ℝ)) := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using
      lieb_robinson_commutator_bound_right_nonneg hΔ H hA hB hL hμ ht
  · simpa only [abs_of_nonpos ht, H.neg_hamiltonian, heisenbergEvol_neg_hamiltonian, neg_neg] using
      lieb_robinson_commutator_bound_right_nonneg hΔ H.neg hA hB hL hμ (neg_nonneg.mpr ht)

/-- **Lieb-Robinson commutator bound** ([Lieb and Robinson][LiebRobinson1972];
[Nachtergaele and Sims][NachtergaeleSims2006]): for a local Hamiltonian `H` on a graph of maximum
degree at most `Δ`, observables `A` supported on `X` and `B` supported on `Y` at distance at least
`L`, decay rate `μ ≥ 0`, and any real time `t`,
`‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ |X| exp(v_LR |t| - μ L)`. -/
theorem lieb_robinson_commutator_bound
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ r N_site : ℕ} {J : ℝ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {X Y : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y) {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    ‖commutator (heisenbergEvol H.hamiltonian t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (X.card : ℝ) * Real.exp (lrVelocity Δ r J N_site μ * |t| - μ * (L : ℝ)) := by
  have hsymm : ‖commutator (heisenbergEvol H.hamiltonian t A) B‖ =
      ‖commutator (heisenbergEvol H.hamiltonian (-t) B) A‖ := by
    rw [← heisenbergEvol_norm H.hamiltonian_isHermitian (-t), heisenbergEvol_commutator,
      ← heisenbergEvol_add, neg_add_cancel, heisenbergEvol_zero, commutator_anticomm, norm_neg]
  rw [hsymm]
  simpa only [abs_neg, mul_right_comm _ ‖B‖ ‖A‖] using
    lieb_robinson_commutator_bound_right hΔ H hB hA (setEdist_comm G X Y ▸ hL) hμ (-t)

/-- Nonnegative-time BHV local-evolution truncation bound. -/
private theorem bhv_local_evolution_truncation_nonneg
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ r N_site : ℕ} {J : ℝ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {X : Finset (Fin n)} {A : QuditOp n q} (hA : IsSupportedOn X A)
    (ℓ : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖heisenbergEvol H.hamiltonian t A -
        heisenbergEvol (H.restrict (graphBall G X ℓ)).hamiltonian t A‖ ≤
      ‖A‖ * (X.card : ℝ) * Real.exp (bhvVelocity Δ r J N_site μ * t - μ * (ℓ : ℝ)) := by
  classical
  have hJ := H.J_nonneg
  let B := graphBall G X ℓ
  let Hloc := H.restrict B
  let μ' : ℝ := μ + Real.log (Δ + 1 : ℝ)
  have hΔpos : (0 : ℝ) < (Δ + 1 : ℝ) := by positivity
  have hμ' : 0 ≤ μ' := add_nonneg hμ (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg Δ)))
  let v' : ℝ := bhvVelocity Δ r J N_site μ
  let g (s : ℝ) : ℝ := ‖A‖ * (X.card : ℝ) * Real.exp (v' * s - μ * ℓ)
  have hcomp := norm_sub_le_of_norm_hasDerivAt_le (g := g) (g' := fun s => g s * v') ht
    (fun s _ => hasDerivAt_heisenbergEvol_comp H.hamiltonian Hloc.hamiltonian A t s)
    (fun s _ => hasDerivAt_const_mul_exp_sub _ v' _ s)
    (fun s hs => by
      have hcomm_eq : commutator (Hloc.hamiltonian - H.hamiltonian)
          (heisenbergEvol Hloc.hamiltonian s A) =
          commutator (heisenbergEvol Hloc.hamiltonian s A) (H.hamiltonian - Hloc.hamiltonian) := by
        simp only [commutator, Matrix.sub_mul, Matrix.mul_sub]
        abel
      rw [norm_smul, Complex.norm_I, one_mul,
        heisenbergEvol_norm H.hamiltonian_isHermitian (t - s), hcomm_eq,
        show H.hamiltonian - Hloc.hamiltonian =
          ∑ k ∈ Finset.univ.filter (fun k => ¬ H.supp k ⊆ B), H.term k from
            H.hamiltonian_sub_restrict B,
        commutator_sum_right]
      let bdry : Finset H.ι :=
        Finset.univ.filter fun k => ¬ H.supp k ⊆ B ∧ ¬ Disjoint (H.supp k) B
      have hbdry_sub : bdry ⊆ Finset.univ.filter fun k => ¬ H.supp k ⊆ B :=
        Finset.monotone_filter_right Finset.univ fun _ _ h => h.1
      rw [← Finset.sum_subset hbdry_sub
        (fun k hk hnot => commutator_eq_zero_of_isSupportedOn_disjoint
          (by_contra fun hnd => hnot <| show k ∈ bdry from Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2, hnd⟩).symm
          (heisenbergEvol_isSupportedOn (H.restrict_hamiltonian_isSupportedOn B)
            (isSupportedOn_mono (subset_graphBall G X ℓ) hA) s) (H.supported k))]
      let decay : ℝ := Real.exp (v' * s - μ' * ((ℓ + 1 - r : ℕ) : ℝ))
      have hterm : ∀ k ∈ bdry, ‖commutator (heisenbergEvol Hloc.hamiltonian s A) (H.term k)‖ ≤
          2 * ‖A‖ * J * (Δ + 1 : ℝ) ^ r * decay := fun k hk => by
        dsimp only [bdry] at hk
        have hnotB : ¬ H.supp k ⊆ B := (Finset.mem_filter.mp hk).2.1
        obtain ⟨v_out, hv_supp, _⟩ := Finset.not_subset.mp hnotB
        have hJk := H.norm_le k
        have hcard_k : ((H.supp k).card : ℝ) ≤ (Δ + 1 : ℝ) ^ r := by
          exact_mod_cast card_supp_le hΔ H ⟨v_out, hv_supp⟩
        refine (lieb_robinson_commutator_bound_right hΔ Hloc hA (H.supported k)
          (le_setEdist_of_not_subset_graphBall G hnotB (H.diam_le k)) hμ' s).trans ?_
        rw [abs_of_nonneg hs.1]
        dsimp only [decay, v', bhvVelocity, μ']
        gcongr
      have hcard_bdry : (bdry.card : ℝ) ≤ (X.card : ℝ) * (Δ + 1 : ℝ) ^ ℓ * (N_site : ℝ) := by
        have hsub : bdry ⊆ Finset.univ.filter fun k => ¬ Disjoint (H.supp k) B :=
          Finset.monotone_filter_right Finset.univ fun _ _ h => h.2
        exact_mod_cast (Finset.card_le_card hsub).trans <|
          (card_intersecting_le H B).trans <|
            Nat.mul_le_mul_right N_site (card_graphBall_le G hΔ X ℓ)
      have hexp_comb :
          (Δ + 1 : ℝ) ^ ℓ * decay ≤ Real.exp (μ' * r) * Real.exp (v' * s - μ * ℓ) := by
        dsimp only [decay]
        rw [← Real.exp_log hΔpos, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
        have hnat : (ℓ : ℝ) ≤ ((ℓ + 1 - r : ℕ) : ℝ) + r := by
          exact_mod_cast (by omega : ℓ ≤ (ℓ + 1 - r) + r)
        exact Real.exp_le_exp.mpr (by dsimp only [μ']; nlinarith)
      calc ‖∑ k ∈ bdry, commutator (heisenbergEvol Hloc.hamiltonian s A) (H.term k)‖
          ≤ (bdry.card : ℝ) * (2 * ‖A‖ * J * (Δ + 1 : ℝ) ^ r * decay) :=
            (norm_sum_le _ _).trans <| by
              simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
        _ ≤ ((X.card : ℝ) * (Δ + 1 : ℝ) ^ ℓ * (N_site : ℝ)) *
              (2 * ‖A‖ * J * (Δ + 1 : ℝ) ^ r * decay) := by gcongr
        _ = ‖A‖ * (X.card : ℝ) * (2 * J * (Δ + 1 : ℝ) ^ r * (N_site : ℝ)) *
              ((Δ + 1 : ℝ) ^ ℓ * decay) := by ring
        _ ≤ ‖A‖ * (X.card : ℝ) * (2 * J * (Δ + 1 : ℝ) ^ r * (N_site : ℝ)) *
              (Real.exp (μ' * r) * Real.exp (v' * s - μ * ℓ)) := by gcongr
        _ = g s * v' := by dsimp only [g, v', bhvVelocity, lrVelocity, μ']; ring)
  simp only [sub_zero, sub_self, heisenbergEvol_zero, norm_sub_rev] at hcomp
  linarith [show 0 ≤ g 0 by dsimp only [g]; positivity]

/-- **Bravyi-Hastings-Verstraete (2006) local-evolution truncation bound**
([Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006]): restricting a local
Hamiltonian `H` to the closed graph ball `graphBall G X ℓ` around the support `X` of `A`
approximates `heisenbergEvol H.hamiltonian t A` up to an error exponentially small in `ℓ`,
`‖τ_t(A) - τ_t^{loc}(A)‖ ≤ ‖A‖ |X| exp(v_BHV |t| - μ ℓ)`. -/
theorem bhv_local_evolution_truncation
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ r N_site : ℕ} {J : ℝ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {X : Finset (Fin n)} {A : QuditOp n q} (hA : IsSupportedOn X A)
    (ℓ : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    ‖heisenbergEvol H.hamiltonian t A -
        heisenbergEvol (H.restrict (graphBall G X ℓ)).hamiltonian t A‖ ≤
      ‖A‖ * (X.card : ℝ) * Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (ℓ : ℝ)) := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using
      bhv_local_evolution_truncation_nonneg hΔ H hA ℓ hμ ht
  · simpa only [abs_of_nonpos ht, H.neg_hamiltonian, H.neg_restrict_hamiltonian,
      heisenbergEvol_neg_hamiltonian, neg_neg] using
      bhv_local_evolution_truncation_nonneg hΔ H.neg hA ℓ hμ (neg_nonneg.mpr ht)

end LiebRobinson

end Cslib.Quantum
