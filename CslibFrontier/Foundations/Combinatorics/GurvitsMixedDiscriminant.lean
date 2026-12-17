/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.VanDerWaerdenSchrijver
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Combinatorics.Bregman
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gurvits's mixed discriminant theorem, operator Schrijver bounds, and Alexandrov–Fenchel

Building on the real-stable and H-stable polynomial capacity engine of
`CslibFrontier/Foundations/Combinatorics/VanDerWaerden.lean` and
`CslibFrontier/Foundations/Combinatorics/VanDerWaerdenSchrijver.lean`, and Brégman's upper bound in
`CslibFrontier/Foundations/Combinatorics/Bregman.lean`, this file develops the theory of mixed
discriminants, hyperbolic determinantal polynomials, sharp permanent bounds, and the
Alexandrov–Fenchel inequalities:

1. **Mixed discriminants, Panov–Bapat positivity, and Borcea–Brändén determinantal `H`-stability:**
   Defines `Matrix.detLinearForm` and `Matrix.mixedDiscriminant` over any commutative ring, proves
   the column-permutation expansion, `S_n`-symmetry, congruence covariance, diagonal permanent
   specialization, homogeneity, and the rank degree bound `degreeOf i ≤ (Q i).rank` over any
   integral domain, and for positive semidefinite real tuples establishes `IsNonnegPoly`,
   Borcea–Brändén `H`-stability when `(∑ j, Q j).PosDef`, and the Panov–Bapat linear-independence
   positivity characterization.
2. **POVM capacity inequality, Bapat's conjecture ([Gurvits2006]), and Friedland's `e^{-n}`
   bound ([Friedland1979]):**
   Proves the Parseval and weighted AM-GM determinant inequality
   `∏ j, (x j) ^ (Q j).trace ≤ (∑ j, x j • Q j).det` for positive semidefinite resolutions of the
   identity, deduces Bapat's conjecture `n! / n^n ≤ mixedDiscriminant Q` for doubly stochastic
   positive semidefinite tuples (with equality at `n⁻¹ • 1`), and derives Friedland's strict lower
   bounds `exp (-n) < mixedDiscriminant Q` and `exp (-n) < A.permanent` for `1 ≤ n`.
3. **Operator and real-sparse Schrijver bounds, Voorhoeve–Gurvits cubic lower bound, and the
   two-sided Schrijver–Brégman permanent pincer:** Establishes Gurvits's operator Schrijver bound
   and its `K_{k, k}`-exact tail refinement for rank-`≤ k` positive semidefinite tuples, lifts
   Schrijver's permanent theorem from `ℕ` to arbitrary nonnegative real matrices with column
   support `≤ k`, proves the division-free Voorhoeve–Gurvits cubic permanent lower bound
   `9 * 4 ^ (n - 2) ≤ 2 * 3 ^ (n - 2) * A.permanent` (`2 ≤ n`), and combines Schrijver and Brégman
   with explicit `k / e` base bounds and asymptotic ratio convergence to `1`.
4. **Alexandrov–Fenchel inequalities and mixed discriminant log-concavity:** Uses half-angle
   real-rootedness of homogeneous bivariate `H`-stable polynomials and iterated
   `sliceDeriv_isHStable` to prove Alexandrov's mixed discriminant inequality
   `D(Q, A, A) * D(Q, B, B) ≤ D(Q, A, B) ^ 2` for arbitrary symmetric (possibly indefinite) `A`
   and positive semidefinite `B, Q_r`, Egorychev's signed-column permanent Alexandrov–Fenchel
   inequality, and log-concavity of the two-matrix mixed discriminant sequence `(D_s)`
   (equivalently, ultra-log-concavity of the pencil polynomial coefficients
   `[t^s] det(B + t A) = (C(n, s) / n!) * D_s`).

## Main definitions

* `Matrix.detLinearForm`: the determinantal polynomial `det(∑ j, X j • Q j)` in `m` variables.
* `Matrix.mixedDiscriminant`: the mixed discriminant `[X₀ ⋯ X_{n-1}] det(∑ j, X j • Q j)`.
* `Matrix.IsDoublyStochasticPSD`: doubly stochastic positive semidefinite matrix tuples
  (`PosSemidef`, unit trace, and `∑ j, Q j = 1`).

## Main results

* `Matrix.mixedDiscriminant_eq_sum_perm`, `Matrix.mixedDiscriminant_perm`,
  `Matrix.mixedDiscriminant_const`, `Matrix.mixedDiscriminant_transpose_mul_mul`,
  `Matrix.mixedDiscriminant_diagonal`: algebraic identities and permanent specialization of the
  mixed discriminant over commutative rings.
* `Matrix.detLinearForm_isHomogeneous`, `Matrix.detLinearForm_degreeOf_le_rank`,
  `Matrix.detLinearForm_isNonnegPoly`, `Matrix.detLinearForm_isHStable`: homogeneity,
  rank degree bound over integral domains, Cauchy–Binet coefficient nonnegativity, and
  Borcea–Brändén `H`-stability.
* `Matrix.mixedDiscriminant_nonneg`, `Matrix.mixedDiscriminant_pos_iff_exists_linearIndependent`:
  nonnegativity and the Panov–Bapat linear-independence positivity criterion.
* `Matrix.prod_rpow_trace_le_det_sum_smul`, `Matrix.one_le_capacity_detLinearForm`:
  Parseval–AM-GM determinant inequality for positive semidefinite resolutions of the identity and
  unit capacity lower bound.
* `Matrix.gurvits_rank_mixedDiscriminant_lower_bound`,
  `Matrix.factorial_div_pow_le_mixedDiscriminant`, `Matrix.mixedDiscriminant_uniformPSD`:
  Gurvits's rank-refined bound and Bapat's conjecture `n! / n^n ≤ mixedDiscriminant Q`, with exact
  tightness at `n⁻¹ • 1`.
* `Matrix.exp_neg_lt_mixedDiscriminant`, `Matrix.exp_neg_lt_permanent`: Friedland's strict
  `exp (-n)` lower bounds (`1 ≤ n`).
* `Matrix.operator_schrijver_mixedDiscriminant_lower_bound`,
  `Matrix.sharp_operator_schrijver_mixedDiscriminant_lower_bound`: operator Schrijver theorem and
  sharp `K_{k, k}`-exact tail bound.
* `Matrix.schrijver_permanent_lower_bound_real_of_card_support_le`,
  `Matrix.sharp_schrijver_permanent_lower_bound_real`: real-weighted sparse Schrijver bounds.
* `Matrix.voorhoeve_gurvits_permanent_lower_bound_nat`: division-free Voorhoeve–Gurvits cubic
  permanent lower bound `9 * 4 ^ (n - 2) ≤ 2 * 3 ^ (n - 2) * A.permanent`.
* `Matrix.schrijver_bregman_permanent_pincer`, `Matrix.cubic_bipartite_permanent_pincer`,
  `Matrix.schrijver_bregman_base_sandwich`, `Matrix.tendsto_bregman_div_schrijver_base_one`:
  two-sided Schrijver–Brégman permanent pincers, explicit `k / e` base sandwich, and asymptotic
  base convergence.
* `Matrix.mixedDiscriminant_alexandrov_fenchel`, `Matrix.permanent_alexandrov_fenchel`,
  `Matrix.mixedDiscriminant_pair_logConcave`: Alexandrov's mixed discriminant inequality,
  Egorychev's signed permanent inequality, and log-concavity of the two-matrix mixed discriminant
  sequence `(D_s)` (equivalently, ultra-log-concavity of `[t^s] det(B + t A) = (C(n, s) / n!) *
  D_s`).

## References

* [R. B. Bapat, *Mixed discriminants of positive semidefinite matrices*][Bapat1989]
* [A. A. Panov, *On mixed discriminants connected with positive semidefinite quadratic
  forms*][Panov1985]
* [L. Gurvits, *The van der Waerden conjecture for mixed discriminants*][Gurvits2006]
* [L. Gurvits, *Van der Waerden/Schrijver-Valiant like conjectures and stable (aka hyperbolic)
  homogeneous polynomials: one theorem for all*][Gurvits2008]
* [J. Borcea and P. Brändén, *Applications of stable polynomials to mixed
  determinants*][BorceaBranden2008]
* [J. Borcea and P. Brändén, *The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving
  stability*][BorceaBranden2009]
* [M. Laurent and A. Schrijver, *On Leonid Gurvits's proof for permanents*][LaurentSchrijver2010]
* [A. Schrijver, *Counting 1-factors in regular bipartite graphs*][Schrijver1998]
* [M. Voorhoeve, *A lower bound for the permanents of certain (0,1)-matrices*][Voorhoeve1979]
* [S. Friedland, *A lower bound for the permanent of a doubly stochastic matrix*][Friedland1979]
* [L. M. Brégman, *Some properties of nonnegative matrices and their permanents*][Bregman1973]
* [A. D. Alexandrov, *To the theory of mixed volumes of convex bodies IV: Mixed discriminants and
  mixed volumes*][Alexandrov1938]
* [G. P. Egorychev, *The solution of van der Waerden's problem for permanents*][Egorychev1981]
-/

public section

namespace Matrix

open Finset MvPolynomial Cslib.VanDerWaerden

/-! ### Part 1: Mixed Discriminant over Commutative Rings -/

/-- Determinantal polynomial `det(∑ j : Fin m, X j • Q j)` in `m` variables. -/
@[expose] noncomputable def detLinearForm {R : Type*} [CommRing R] {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) R) : MvPolynomial (Fin m) R :=
  (∑ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) R) • (Q j).map MvPolynomial.C).det

/-- **Mixed discriminant** `D(Q₀, …, Q_{n-1}) := [X₀ ⋯ X_{n-1}] det(∑ j, X j • Q j)` (normalized
so `D(1, …, 1) = n!` and `D(diag A_{·,0}, …, diag A_{·,n-1}) = A.permanent`). -/
@[expose] noncomputable def mixedDiscriminant {R : Type*} [CommRing R] {n : ℕ}
    (Q : Fin n → Matrix (Fin n) (Fin n) R) : R :=
  (detLinearForm Q).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n => 1)

private theorem sum_single_apply_eq_card {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (j : β) :
    (∑ i : α, Finsupp.single (f i) (1 : ℕ)) j =
      (Finset.univ.filter fun i : α => f i = j).card := by
  rw [sum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

private theorem sum_single_eq_allOnes_iff_bijective {n : ℕ} (f : Fin n → Fin n) :
    (∑ k : Fin n, Finsupp.single (f k) 1 = Finsupp.equivFunOnFinite.symm fun _ : Fin n => 1) ↔
      Function.Bijective f := by
  constructor
  · intro heq
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨fun j => ?_, rfl⟩
    have hcard : (Finset.univ.filter fun k : Fin n => f k = j).card = 1 := by
      have := congrArg (fun g : Fin n →₀ ℕ => g j) heq
      rwa [sum_single_apply_eq_card] at this
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.zero_lt_one)
    exact ⟨k, (Finset.mem_filter.mp hk).right⟩
  · intro hbij
    ext j
    rw [sum_single_apply_eq_card]
    obtain ⟨k₀, hk₀⟩ := hbij.surjective j
    have hfilt : (Finset.univ.filter fun k : Fin n => f k = j) = {k₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk => hbij.injective (hk.trans hk₀.symm), fun hk => hk ▸ hk₀⟩
    rw [hfilt, Finset.card_singleton]
    rfl

private theorem detLinearForm_eq_sum_monomial {R : Type*} [CommRing R] {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) R) :
    detLinearForm Q =
      ∑ f : Fin n → Fin m,
        MvPolynomial.monomial (∑ k : Fin n, Finsupp.single (f k) 1)
          (Matrix.of fun i k : Fin n => Q (f k) i k).det := by
  unfold detLinearForm
  rw [Matrix.det_apply']
  have hentry : ∀ (π : Equiv.Perm (Fin n)) (k : Fin n),
      (∑ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) R) • (Q j).map MvPolynomial.C)
        (π k) k =
        ∑ j : Fin m, MvPolynomial.C (Q j (π k) k) * MvPolynomial.X j := by
    intro π k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]
  simp_rw [hentry, Fintype.prod_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (Equiv.Perm.sign π : MvPolynomial (Fin m) R) *
          ∏ k : Fin n, (MvPolynomial.C (Q (f k) (π k) k) * MvPolynomial.X (f k)) =
        MvPolynomial.monomial (∑ k : Fin n, Finsupp.single (f k) 1)
          ((Equiv.Perm.sign π : R) * ∏ k : Fin n, Q (f k) (π k) k) := by
    intro π
    have hsign : (Equiv.Perm.sign π : MvPolynomial (Fin m) R) =
        MvPolynomial.C (Equiv.Perm.sign π : R) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;> simp [hπ]
    rw [Finset.prod_mul_distrib, ← map_prod,
      show ∏ k : Fin n, (MvPolynomial.X (f k) : MvPolynomial (Fin m) R) =
        MvPolynomial.monomial (∑ k : Fin n, Finsupp.single (f k) 1) 1 from
        (MvPolynomial.monomial_sum_one Finset.univ (fun k => Finsupp.single (f k) 1)).symm,
      hsign, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hterm, ← map_sum]
  congr 1
  rw [Matrix.det_apply']
  rfl

/-- Column-permutation expansion of the mixed discriminant over any commutative ring. -/
theorem mixedDiscriminant_eq_sum_perm {R : Type*} [CommRing R] {n : ℕ}
    (Q : Fin n → Matrix (Fin n) (Fin n) R) :
    mixedDiscriminant Q =
      ∑ σ : Equiv.Perm (Fin n), (Matrix.of fun i k : Fin n => Q (σ k) i k).det := by
  unfold mixedDiscriminant
  rw [detLinearForm_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial,
    fun f => eq_comm.trans (sum_single_eq_allOnes_iff_bijective f)]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).right)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ _ f₂ _ heq
    funext k
    exact congrArg (fun σ : Equiv.Perm (Fin n) => σ k) heq
  · intro σ _
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext k; rfl⟩
  · intro _ _
    rfl

/-- Permutation symmetry of the mixed discriminant in its `n` matrix arguments. -/
theorem mixedDiscriminant_perm {R : Type*} [CommRing R] {n : ℕ}
    (Q : Fin n → Matrix (Fin n) (Fin n) R) (τ : Equiv.Perm (Fin n)) :
    mixedDiscriminant (Q ∘ τ) = mixedDiscriminant Q := by
  rw [mixedDiscriminant_eq_sum_perm, mixedDiscriminant_eq_sum_perm]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl

/-- The mixed discriminant of `n` copies of `M` equals `n! * M.det`. -/
theorem mixedDiscriminant_const {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    mixedDiscriminant (fun _ : Fin n => M) = n.factorial * M.det := by
  rw [mixedDiscriminant_eq_sum_perm]
  have hM : (Matrix.of fun i k : Fin n => M i k) = M := by ext i k; rfl
  simp only [hM, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- Congruence covariance `D(Pᵀ Q₀ P, …, Pᵀ Q_{n-1} P) = (det P)^2 * D(Q₀, …, Q_{n-1})`. -/
theorem mixedDiscriminant_transpose_mul_mul {R : Type*} [CommRing R] {n : ℕ}
    (Q : Fin n → Matrix (Fin n) (Fin n) R) (P : Matrix (Fin n) (Fin n) R) :
    mixedDiscriminant (fun j => P.transpose * Q j * P) = P.det ^ 2 * mixedDiscriminant Q := by
  unfold mixedDiscriminant detLinearForm
  set C_hom : R →+* MvPolynomial (Fin n) R := MvPolynomial.C
  have hmat :
      (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) •
          (P.transpose * Q j * P).map C_hom) =
        P.transpose.map C_hom *
          (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) • (Q j).map C_hom) *
          P.map C_hom := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_mul, Matrix.map_mul]
    refine Matrix.ext fun i k => ?_
    sum_ring [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  have hP_det : (P.map C_hom).det = C_hom P.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hPt_det : (P.transpose.map C_hom).det = C_hom P.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, hPt_det, hP_det]
  have hpoly : C_hom P.det *
      (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) • (Q j).map C_hom).det *
      C_hom P.det =
      MvPolynomial.C (P.det ^ 2) *
        (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) • (Q j).map C_hom).det := by
    simp only [C_hom, sq, map_mul]
    ring
  rw [hpoly, MvPolynomial.coeff_C_mul]

/-- **Diagonal specialization:** the mixed discriminant of the diagonal matrices formed from the
columns of `A` equals `A.permanent` over every commutative ring. -/
theorem mixedDiscriminant_diagonal {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    mixedDiscriminant (fun j : Fin n => Matrix.diagonal fun i : Fin n => A i j) = A.permanent := by
  rw [mixedDiscriminant_eq_sum_perm, ← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hdiag : (Matrix.of fun i k : Fin n => Matrix.diagonal (fun r : Fin n => A r (σ k)) i k) =
      Matrix.diagonal (fun k : Fin n => A k (σ k)) := by
    ext i k
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    split_ifs with hik
    · rw [hik]
    · rfl
  rw [hdiag, Matrix.det_diagonal]
  rfl

/-! ### Part 2: Cauchy–Binet Nonnegativity, Panov–Bapat Positivity, & Determinantal H-Stability -/

/-- `detLinearForm Q` is homogeneous of degree `n`. -/
theorem detLinearForm_isHomogeneous {R : Type*} [CommRing R] {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) R) : (detLinearForm Q).IsHomogeneous n := by
  rw [detLinearForm_eq_sum_monomial]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun f _ => ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [smul_eq_mul, mul_one, sum_single_apply_eq_card]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ, Fintype.card_fin] using hpart.symm

/-- Ordered-tuple Cauchy–Binet identity over any commutative ring:
`n! * det (L * R) = ∑ p : Fin n → ι, det (L_{·, p}) * det (R_{p, ·})`. -/
private theorem factorial_mul_det_mul_eq_sum {S : Type*} [CommRing S] {n : ℕ} {ι : Type*}
    [Fintype ι] (L : Matrix (Fin n) ι S) (R : Matrix ι (Fin n) S) :
    (n.factorial : S) * (L * R).det =
      ∑ p : Fin n → ι,
        (Matrix.of fun i k : Fin n => L i (p k)).det *
          (Matrix.of fun k i : Fin n => R (p k) i).det := by
  have hexp : (L * R).det =
      ∑ p : Fin n → ι, ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : S) * ∏ i : Fin n, L (σ i) (p i) * R (p i) i := by
    simp only [Matrix.det_apply', Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have htau : ∀ τ : Equiv.Perm (Fin n),
      (L * R).det =
        ∑ p : Fin n → ι, ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : S) * ∏ i : Fin n, L (σ i) (p (τ i)) * R (p (τ i)) i := by
    intro τ
    rw [hexp]
    exact Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl ι)) _ _ fun p => by
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply,
        Equiv.symm_apply_apply]
  have hsum_tau : ∑ _τ : Equiv.Perm (Fin n), (L * R).det = (n.factorial : S) * (L * R).det := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← hsum_tau]
  trans ∑ τ : Equiv.Perm (Fin n), ∑ p : Fin n → ι, ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : S) * ∏ i : Fin n, L (σ i) (p (τ i)) * R (p (τ i)) i
  · exact Finset.sum_congr rfl fun τ _ => htau τ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hinner : ∀ τ : Equiv.Perm (Fin n),
      (∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : S) * ∏ i : Fin n, L (σ i) (p (τ i)) * R (p (τ i)) i) =
        (∑ α : Equiv.Perm (Fin n), (Equiv.Perm.sign α : S) * ∏ k : Fin n, L (α k) (p k)) *
          ((Equiv.Perm.sign τ : S) * ∏ i : Fin n, R (p (τ i)) i) := by
    intro τ
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹)
      (fun σ => (Equiv.Perm.sign σ : S) * ∏ i : Fin n, L (σ i) (p (τ i)) * R (p (τ i)) i)
      (fun α => ((Equiv.Perm.sign α : S) * ∏ k : Fin n, L (α k) (p k)) *
        ((Equiv.Perm.sign τ : S) * ∏ i : Fin n, R (p (τ i)) i)) fun σ => ?_
    have hprod : (∏ i : Fin n, L (σ i) (p (τ i)) * R (p (τ i)) i) =
        (∏ k : Fin n, L ((σ * τ⁻¹) k) (p k)) * ∏ i : Fin n, R (p (τ i)) i := by
      rw [Finset.prod_mul_distrib]
      congr 1
      exact Fintype.prod_equiv τ _ _ fun i => by simp
    have hsign : (Equiv.Perm.sign σ : S) =
        (Equiv.Perm.sign (σ * τ⁻¹) : S) * (Equiv.Perm.sign τ : S) := by
      have hmul : σ * τ⁻¹ * τ = σ := by simp
      conv_lhs => rw [← hmul]
      rw [map_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (σ * τ⁻¹)) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
        simp [h1, h2]
    change (Equiv.Perm.sign σ : S) * ∏ i : Fin n, L (σ i) (p (τ i)) * R (p (τ i)) i =
      ((Equiv.Perm.sign (σ * τ⁻¹) : S) * ∏ k : Fin n, L ((σ * τ⁻¹) k) (p k)) *
        ((Equiv.Perm.sign τ : S) * ∏ i : Fin n, R (p (τ i)) i)
    rw [hprod, hsign]
    ring
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Matrix.det_apply', Matrix.det_apply']
  rfl

private noncomputable def psdFactor {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (h : Q.PosSemidef)
    (a i : Fin n) : ℝ :=
  Real.sqrt (h.isHermitian.eigenvalues a) *
    (h.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i a

private theorem psdFactor_sum_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (h : Q.PosSemidef)
    (i k : Fin n) :
    ∑ a : Fin n, psdFactor h a i * psdFactor h a k = Q i k := by
  have hspec := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i k) h.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hspec
  rw [hspec]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsingle : (∑ b : Fin n,
      (h.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i b *
        (if b = a then h.isHermitian.eigenvalues b else 0)) =
      (h.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i a *
        h.isHermitian.eigenvalues a := by
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
    · intro b _ hba
      rw [ite_eq_right hba, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hsingle]
  simp only [psdFactor, Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hsq : Real.sqrt (h.isHermitian.eigenvalues a) * Real.sqrt (h.isHermitian.eigenvalues a) =
      h.isHermitian.eigenvalues a := Real.mul_self_sqrt (h.eigenvalues_nonneg a)
  set ui : ℝ := ⇑(h.isHermitian.eigenvectorBasis a) i
  set uk : ℝ := ⇑(h.isHermitian.eigenvectorBasis a) k
  calc Real.sqrt (h.isHermitian.eigenvalues a) * ui *
          (Real.sqrt (h.isHermitian.eigenvalues a) * uk)
      = ui * (Real.sqrt (h.isHermitian.eigenvalues a) * Real.sqrt (h.isHermitian.eigenvalues a)) *
          uk := by ring
    _ = ui * h.isHermitian.eigenvalues a * uk := by rw [hsq]

private theorem factorial_mul_detLinearForm_eq_sum_sq {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ j, (Q j).PosSemidef) :
    MvPolynomial.C (n.factorial : ℝ) * detLinearForm Q =
      ∑ p : Fin n → Fin m × Fin n,
        MvPolynomial.monomial (∑ k : Fin n, Finsupp.single (p k).fst 1)
          ((Matrix.of fun i k : Fin n => psdFactor (hQ (p k).fst) (p k).snd i).det ^ 2) := by
  set C_hom : ℝ →+* MvPolynomial (Fin m) ℝ := MvPolynomial.C
  let L : Matrix (Fin n) (Fin m × Fin n) (MvPolynomial (Fin m) ℝ) :=
    Matrix.of fun i q =>
      C_hom (psdFactor (hQ q.fst) q.snd i) * MvPolynomial.X q.fst
  let R : Matrix (Fin m × Fin n) (Fin n) (MvPolynomial (Fin m) ℝ) :=
    Matrix.of fun q k => C_hom (psdFactor (hQ q.fst) q.snd k)
  have hLR : L * R =
      ∑ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℝ) • (Q j).map C_hom := by
    refine Matrix.ext fun i k => ?_
    sum_ring [L, R, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← psdFactor_sum_mul (hQ _), map_sum,
      map_mul]
  have hcb := factorial_mul_det_mul_eq_sum L R
  rw [hLR] at hcb
  change (n.factorial : MvPolynomial (Fin m) ℝ) * detLinearForm Q = _ at hcb
  have hcast : (n.factorial : MvPolynomial (Fin m) ℝ) = MvPolynomial.C (n.factorial : ℝ) :=
    (map_natCast C_hom n.factorial).symm
  rw [← hcast, hcb]
  refine Finset.sum_congr rfl fun p _ => ?_
  set M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i k : Fin n => psdFactor (hQ (p k).fst) (p k).snd i
  have hMdet : (M.map C_hom).det = C_hom M.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hLdet : (Matrix.of fun i k : Fin n => L i (p k)).det =
      C_hom M.det * ∏ k : Fin n, (MvPolynomial.X (p k).fst : MvPolynomial (Fin m) ℝ) := by
    have hcol : (Matrix.of fun i k : Fin n => L i (p k)) =
        Matrix.of fun i k : Fin n =>
          (MvPolynomial.X (p k).fst : MvPolynomial (Fin m) ℝ) * (M.map C_hom) i k :=
      Matrix.ext fun _ _ => mul_comm _ _
    rw [hcol, Matrix.det_mul_row, hMdet, mul_comm]
  have hRdet : (Matrix.of fun k i : Fin n => R (p k) i).det = C_hom M.det := by
    have htr : (Matrix.of fun k i : Fin n => R (p k) i) = (M.map C_hom).transpose :=
      Matrix.ext fun _ _ => rfl
    rw [htr, Matrix.det_transpose, hMdet]
  rw [hLdet, hRdet,
    show ∏ k : Fin n, (MvPolynomial.X (p k).fst : MvPolynomial (Fin m) ℝ) =
      MvPolynomial.monomial (∑ k : Fin n, Finsupp.single (p k).fst 1) 1 from
      (MvPolynomial.monomial_sum_one Finset.univ (fun k => Finsupp.single (p k).fst 1)).symm]
  simp only [C_hom]
  calc MvPolynomial.C M.det *
          MvPolynomial.monomial (∑ k : Fin n, Finsupp.single (p k).fst 1) 1 *
          MvPolynomial.C M.det
      = MvPolynomial.C (M.det ^ 2) *
          MvPolynomial.monomial (∑ k : Fin n, Finsupp.single (p k).fst 1) 1 := by
        rw [sq, map_mul]
        ring
    _ = MvPolynomial.monomial (∑ k : Fin n, Finsupp.single (p k).fst 1) (M.det ^ 2) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]

/-- Cauchy–Binet coefficient nonnegativity: if each `Q j` is positive semidefinite, every monomial
coefficient of `detLinearForm Q` is nonnegative. -/
theorem detLinearForm_isNonnegPoly {m n : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) : IsNonnegPoly (detLinearForm Q) := by
  intro d
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hcoeff := congrArg (fun q : MvPolynomial (Fin m) ℝ => q.coeff d)
    (factorial_mul_detLinearForm_eq_sum_sq hQ)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum] at hcoeff
  have hsum_nn : 0 ≤ (n.factorial : ℝ) * (detLinearForm Q).coeff d := by
    rw [hcoeff]
    refine Finset.sum_nonneg fun p _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact sq_nonneg _
    · exact le_refl 0
  exact nonneg_of_mul_nonneg_right hsum_nn hfac

/-- Individual variable degree bound: over any integral domain `R`, the degree of `X i` in
`detLinearForm Q` is at most `(Q i).rank`. -/
theorem detLinearForm_degreeOf_le_rank {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) R) (i : Fin m) :
    MvPolynomial.degreeOf i (detLinearForm Q) ≤ (Q i).rank := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun d hd => ?_
  have hd_ne : (detLinearForm Q).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [detLinearForm_eq_sum_monomial, MvPolynomial.coeff_sum] at hd_ne
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_ne
  rw [MvPolynomial.coeff_monomial] at hf
  split_ifs at hf with hfd
  · set S : Finset (Fin n) := Finset.univ.filter fun k : Fin n => f k = i
    have hdi : d i = S.card := by
      have := congrArg (fun g : Fin m →₀ ℕ => g i) hfd
      rwa [sum_single_apply_eq_card] at this
    let v : S → Submodule.span R (Set.range (Q i).col) :=
      fun k => ⟨(Q i).col k.val, Submodule.subset_span ⟨k.val, rfl⟩⟩
    have hv : LinearIndependent R v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      let w : Fin n → R := fun j => if hj : j ∈ S then c ⟨j, hj⟩ else 0
      have hMw : (Matrix.of fun r j : Fin n => Q (f j) r j) *ᵥ w = 0 := by
        ext r
        have hr := congrArg (fun u : Submodule.span R (Set.range (Q i).col) => u.val r) hc
        simp only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, Matrix.col_apply] at hr
        rw [Pi.zero_apply, ← hr, Matrix.mulVec, dotProduct,
          ← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
            simp only [w, dite_eq_right hj, mul_zero]),
          ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji : f j.val = i := (Finset.mem_filter.mp j.property).right
        simp only [w, dite_eq_left j.property, Matrix.of_apply, hji, mul_comm]
      have hw0 : w = 0 := Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hf) (hMw.trans (Matrix.mulVec_zero _).symm)
      simpa only [w, dite_eq_left k.property, Pi.zero_apply] using congrFun hw0 k.val
    have : Module.Finite R (Submodule.span R (Set.range (Q i).col)) :=
      Module.Finite.span_of_finite R (Set.finite_range (Q i).col)
    rw [hdi, ← Fintype.card_coe, ← Matrix.finrank_span_range_col]
    exact hv.fintype_card_le_finrank
  · exact absurd rfl hf

private theorem star_dotProduct_map_ofReal_mulVec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (w : Fin n → ℂ) :
    star w ⬝ᵥ (S.map Complex.ofRealHom *ᵥ w) =
      (((fun i => (w i).re) ⬝ᵥ (S *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ (S *ᵥ fun i => (w i).im) : ℝ) : ℂ) := by
  have hterm : ∀ i k : Fin n,
      (star (w i)) * ((S i k : ℂ) * w k) =
        (((w i).re * (S i k * (w k).re) + (w i).im * (S i k * (w k).im) : ℝ) : ℂ) +
          Complex.I * (((w i).re * S i k * (w k).im - (w i).im * S i k * (w k).re : ℝ) : ℂ) := by
    intro i k
    apply Complex.ext <;>
      simp only [RCLike.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] <;>
      ring
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofRealHom_eq_coe, Pi.star_apply,
    Finset.mul_sum, hterm]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, zero_mul, mul_zero, sub_zero, Finset.sum_add_distrib,
      Finset.sum_const_zero, add_zero]
  · simp only [Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, one_mul, mul_zero, zero_add,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hS.apply i k]
    ring

/-- **Determinantal `H`-stability** ([BorceaBranden2008]; [BorceaBranden2009]; [Gurvits2008]): if
each `Q j` is positive semidefinite and `∑ j, Q j` is positive definite, then `detLinearForm Q` is
`H`-stable. -/
theorem detLinearForm_isHStable {m n : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) (hsum : (∑ j, Q j).PosDef) :
    IsHStable (detLinearForm Q) := by
  intro z hz hzero
  unfold detLinearForm at hzero
  rw [MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom, RingHom.map_det] at hzero
  set Mz : Matrix (Fin n) (Fin n) ℂ :=
    (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) z).mapMatrix
      (∑ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℝ) • (Q j).map MvPolynomial.C)
  have hMz_eq : Mz = ∑ j : Fin m, z j • (Q j).map Complex.ofRealHom := by
    ext i k
    simp only [Mz, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      Complex.ofRealHom_eq_coe]
    rfl
  obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  set u : Fin n → ℝ := fun i => (w i).re
  set v : Fin n → ℝ := fun i => (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hboth
    exact hw (funext fun i => Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i))
  have hquad0 : ∑ j : Fin m, z j * (((u ⬝ᵥ (Q j *ᵥ u) + v ⬝ᵥ (Q j *ᵥ v) : ℝ)) : ℂ) = 0 := by
    rw [← dotProduct_zero (star w), ← hMw, hMz_eq, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_map_ofReal_mulVec (Matrix.isHermitian_iff_isSymm.mp (hQ j).isHermitian) w]
  have hre0 : ∑ j : Fin m, (z j).re * (u ⬝ᵥ (Q j *ᵥ u) + v ⬝ᵥ (Q j *ᵥ v)) = 0 := by
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.zero_re] using congrArg Complex.re hquad0
  have hall_zero : ∀ j : Fin m, u ⬝ᵥ (Q j *ᵥ u) + v ⬝ᵥ (Q j *ᵥ v) = 0 := by
    have hsum_eq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hz j).le
      (add_nonneg ((hQ j).dotProduct_mulVec_nonneg u) ((hQ j).dotProduct_mulVec_nonneg v))).mp hre0
    exact fun j => (mul_eq_zero.mp (hsum_eq j (Finset.mem_univ j))).resolve_left (hz j).ne'
  have htot : u ⬝ᵥ ((∑ j : Fin m, Q j) *ᵥ u) + v ⬝ᵥ ((∑ j : Fin m, Q j) *ᵥ v) = 0 := by
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec, dotProduct_sum, dotProduct_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => hall_zero j
  have hu_nn : 0 ≤ u ⬝ᵥ ((∑ j : Fin m, Q j) *ᵥ u) := hsum.posSemidef.dotProduct_mulVec_nonneg u
  have hv_nn : 0 ≤ v ⬝ᵥ ((∑ j : Fin m, Q j) *ᵥ v) := hsum.posSemidef.dotProduct_mulVec_nonneg v
  rcases huv_ne with hu_ne | hv_ne
  · linarith [show 0 < u ⬝ᵥ ((∑ j : Fin m, Q j) *ᵥ u) from hsum.dotProduct_mulVec_pos hu_ne]
  · linarith [show 0 < v ⬝ᵥ ((∑ j : Fin m, Q j) *ᵥ v) from hsum.dotProduct_mulVec_pos hv_ne]

/-- Nonnegativity of the mixed discriminant of positive semidefinite matrices. -/
theorem mixedDiscriminant_nonneg {n : ℕ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) : 0 ≤ mixedDiscriminant Q :=
  detLinearForm_isNonnegPoly hQ _

private theorem linearIndependent_iff_det_of_ne_zero {n : ℕ} (v : Fin n → Fin n → ℝ) :
    LinearIndependent ℝ v ↔ (Matrix.of fun i j : Fin n => v j i).det ≠ 0 := by
  set V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n => v j i
  have hmv : ∀ c : Fin n → ℝ, V *ᵥ c = ∑ j : Fin n, c j • v j := fun c => funext fun i => by
    simp only [V, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    Fintype.linearIndependent_iff]
  refine ⟨fun hli x y hxy => funext fun j => sub_eq_zero.mp
    (hli (x - y) (by rw [← hmv, Matrix.mulVec_sub, hxy, sub_self]) j),
    fun hinj c hc j =>
      congrFun (hinj (show V *ᵥ c = V *ᵥ 0 by rw [hmv c, hc, Matrix.mulVec_zero])) j⟩

private theorem psdFactor_mem_range_of_ne_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : Q.PosSemidef) {a : Fin n} (hne : psdFactor h a ≠ 0) :
    psdFactor h a ∈ LinearMap.range Q.mulVecLin := by
  have heig_ne : h.isHermitian.eigenvalues a ≠ 0 := by
    intro he0
    refine hne (funext fun i => ?_)
    simp only [psdFactor, he0, Real.sqrt_zero, zero_mul, Pi.zero_apply]
  have hcol : (fun i : Fin n => (h.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i a) =
      ⇑(h.isHermitian.eigenvectorBasis a) := rfl
  have hev := h.isHermitian.mulVec_eigenvectorBasis a
  rw [← hcol] at hev
  refine ⟨(Real.sqrt (h.isHermitian.eigenvalues a) / h.isHermitian.eigenvalues a) •
      fun i : Fin n => (h.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i a, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hev, smul_smul, div_mul_cancel₀ _ heig_ne]
  ext i
  rfl

/-- **Panov–Bapat mixed discriminant positivity criterion** ([Panov1985]; [Bapat1989]): for positive
semidefinite matrices `Q₀, …, Q_{n-1}`, `0 < mixedDiscriminant Q` if and only if one can select a
linearly independent system of representatives `v j ∈ LinearMap.range (Q j).mulVecLin`. -/
theorem mixedDiscriminant_pos_iff_exists_linearIndependent {n : ℕ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ j, (Q j).PosSemidef) :
    0 < mixedDiscriminant Q ↔
      ∃ v : Fin n → Fin n → ℝ,
        (∀ j, v j ∈ LinearMap.range (Q j).mulVecLin) ∧ LinearIndependent ℝ v := by
  have hfac_pos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set all1 : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin n => 1
  have hcoeff := congrArg (fun q : MvPolynomial (Fin n) ℝ => q.coeff all1)
    (factorial_mul_detLinearForm_eq_sum_sq hQ)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum] at hcoeff
  change (n.factorial : ℝ) * mixedDiscriminant Q = _ at hcoeff
  constructor
  · intro hpos
    have hmul_ne : (n.factorial : ℝ) * mixedDiscriminant Q ≠ 0 := (mul_pos hfac_pos hpos).ne'
    rw [hcoeff] at hmul_ne
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul_ne
    rw [MvPolynomial.coeff_monomial] at hp
    split_ifs at hp with hpd
    · have hbij : Function.Bijective (fun k : Fin n => (p k).fst) :=
        (sum_single_eq_allOnes_iff_bijective _).mp hpd.symm
      set σ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun k : Fin n => (p k).fst) hbij
      have hσ_fst : ∀ j : Fin n, (p (σ.symm j)).fst = j := fun j =>
        Equiv.ofBijective_apply_symm_apply _ hbij j
      set v : Fin n → Fin n → ℝ := fun j => psdFactor (hQ j) (p (σ.symm j)).snd
      set M₀ : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i k : Fin n => psdFactor (hQ (p k).fst) (p k).snd i
      have hp_det_ne : M₀.det ≠ 0 := fun h0 => hp (by rw [h0, zero_pow (by decide)])
      have htr : (Matrix.of fun i j : Fin n => v j i) = (M₀ᵀ.submatrix σ.symm id)ᵀ := by
        ext i j
        dsimp only [v, M₀, Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        rcases h : p (σ.symm j) with ⟨j', b⟩
        obtain rfl : j' = j := by simpa [h] using hσ_fst j
        rfl
      have hv_li : LinearIndependent ℝ v := (linearIndependent_iff_det_of_ne_zero v).mpr <| by
        rw [htr, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
        exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hp_det_ne
      exact ⟨v, fun j => psdFactor_mem_range_of_ne_zero (hQ j) (hv_li.ne_zero j), hv_li⟩
    · exact absurd rfl hp
  · rintro ⟨v, hrange, hv_li⟩
    choose w hw using hrange
    set B : Fin n → Matrix (Fin n) (Fin n) ℝ := fun j =>
      Matrix.of fun i a : Fin n => psdFactor (hQ j) a i
    set c : Fin n → Fin n → ℝ := fun j => (B j).transpose *ᵥ w j
    have hv_sum : ∀ j i : Fin n, v j i = ∑ a : Fin n, c j a * psdFactor (hQ j) a i := fun j i => by
      have hBB : B j * (B j).transpose = Q j := Matrix.ext fun r s => by
        simpa only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply] using
          psdFactor_sum_mul (hQ j) r s
      have hvj : v j = B j *ᵥ c j := by
        rw [← hw j, Matrix.mulVecLin_apply, ← hBB, Matrix.mulVec_mulVec]
      simpa only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using congrFun hvj i
    have hv_det_expand : (Matrix.of fun i j : Fin n => v j i).det =
        ∑ a : Fin n → Fin n, (∏ j : Fin n, c j (a j)) *
          (Matrix.of fun i j : Fin n => psdFactor (hQ j) (a j) i).det := by
      rw [Matrix.det_apply']
      simp_rw [Matrix.of_apply, hv_sum, Fintype.prod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.prod_mul_distrib, mul_left_comm _ (∏ j : Fin n, c j (a j)), ← Finset.mul_sum]
      rw [Matrix.det_apply']
      rfl
    have hv_det_ne := (linearIndependent_iff_det_of_ne_zero v).mp hv_li
    rw [hv_det_expand] at hv_det_ne
    obtain ⟨a, _, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv_det_ne
    have hsum_pos : 0 < (n.factorial : ℝ) * mixedDiscriminant Q := by
      rw [hcoeff]
      refine Finset.sum_pos' (fun _ _ => by
          rw [MvPolynomial.coeff_monomial]
          split_ifs <;> positivity)
        ⟨fun k => (k, a k), Finset.mem_univ _, ?_⟩
      have hall : (∑ k : Fin n, Finsupp.single k 1) = all1 :=
        (sum_single_eq_allOnes_iff_bijective id).mpr Function.bijective_id
      rw [MvPolynomial.coeff_monomial]
      dsimp only
      rw [ite_eq_left hall.symm]
      exact sq_pos_of_ne_zero (right_ne_zero_of_mul ha_ne)
    exact pos_of_mul_pos_right hsum_pos hfac_pos.le

/-! ### Part 3: POVM Capacity Inequality, Bapat's Conjecture (Gurvits 2006), & Friedland's Bound -/

/-- **Parseval–AM-GM POVM determinant inequality:** for every resolution of the identity
`∑ j, Q j = 1` into positive semidefinite matrices and all positive weights `x j > 0`,
`∏ j, (x j) ^ (Q j).trace ≤ (∑ j, x j • Q j).det`. -/
theorem prod_rpow_trace_le_det_sum_smul {m n : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) (hsum : ∑ j, Q j = 1)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    ∏ j : Fin m, (x j) ^ (Q j).trace ≤ (∑ j : Fin m, x j • Q j).det := by
  cases n with
  | zero =>
    have htr0 : ∀ j : Fin m, (Q j).trace = 0 := fun j => by simp [Matrix.trace]
    simp only [htr0, Real.rpow_zero, Finset.prod_const_one, Matrix.det_isEmpty, le_refl]
  | succ n =>
    set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := ∑ j : Fin m, x j • Q j
    have hA : A.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.posSemidef_sum Finset.univ fun j _ => (hQ j).smul (hx j).le).isHermitian
        fun v hv => ?_
      have hv1 : 0 < star v ⬝ᵥ ((∑ j, Q j) *ᵥ v) :=
        hsum.symm ▸ Matrix.PosDef.one.dotProduct_mulVec_pos hv
      rw [Matrix.sum_mulVec, dotProduct_sum] at hv1
      obtain ⟨j₀, _, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv1.ne'
      simp only [A, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hx j).le ((hQ j).dotProduct_mulVec_nonneg v))
        ⟨j₀, Finset.mem_univ j₀, mul_pos (hx j₀)
          (lt_of_le_of_ne ((hQ j₀).dotProduct_mulVec_nonneg v) hj₀_ne.symm)⟩
    set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    set e : Fin (n + 1) → Fin (n + 1) → ℝ := fun k i => U i k
    have hUU_left : U.transpose * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    have hUU_right : U * U.transpose = 1 := by
      simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    have he_norm : ∀ k : Fin (n + 1), e k ⬝ᵥ e k = 1 := fun k => by
      simpa only [e, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq]
        using congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => M k k) hUU_left
    set w : Fin (n + 1) → Fin m → ℝ := fun k j => e k ⬝ᵥ (Q j *ᵥ e k)
    have hw_sum : ∀ k : Fin (n + 1), ∑ j : Fin m, w k j = 1 := fun k => by
      simp only [w, ← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec, he_norm k]
    have hw_eig : ∀ k : Fin (n + 1), ∑ j : Fin m, w k j * x j = hA.isHermitian.eigenvalues k := by
      intro k
      have hdot : e k ⬝ᵥ (A *ᵥ e k) = hA.isHermitian.eigenvalues k := by
        rw [show A *ᵥ e k = hA.isHermitian.eigenvalues k • e k from
            hA.isHermitian.mulVec_eigenvectorBasis k,
          dotProduct_smul, smul_eq_mul, he_norm k, mul_one]
      rw [← hdot]
      simp only [A, w, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hw_tr : ∀ j : Fin m, ∑ k : Fin (n + 1), w k j = (Q j).trace := fun j => by
      have hdiag : ∀ k : Fin (n + 1), w k j = (U.transpose * Q j * U) k k := fun k => by
        sum_ring [w, e, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ k : Fin (n + 1), w k j
          = (U.transpose * Q j * U).trace := by simp only [Matrix.trace, Matrix.diag_apply, hdiag]
        _ = (Q j * (U * U.transpose)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm U.transpose (Q j * U), Matrix.mul_assoc]
        _ = (Q j).trace := by rw [hUU_right, Matrix.mul_one]
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    calc ∏ j : Fin m, (x j) ^ (Q j).trace
        = ∏ j : Fin m, ∏ k : Fin (n + 1), (x j) ^ w k j := Finset.prod_congr rfl fun j _ => by
            rw [← hw_tr j, Real.rpow_sum_of_pos (hx j)]
      _ = ∏ k : Fin (n + 1), ∏ j : Fin m, (x j) ^ w k j := Finset.prod_comm
      _ ≤ ∏ k : Fin (n + 1), hA.isHermitian.eigenvalues k :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ =>
            Real.rpow_nonneg (hx _).le _) fun k _ =>
              hw_eig k ▸ Real.geom_mean_le_arith_mean_weighted Finset.univ (w k) x
                (fun j _ => (hQ j).dotProduct_mulVec_nonneg (e k)) (hw_sum k) (fun j _ => (hx j).le)

/-- A tuple `Q : Fin n → Matrix (Fin n) (Fin n) ℝ` is *doubly stochastic positive semidefinite* if
each `Q j` is positive semidefinite of unit trace and `∑ j, Q j = 1`. -/
@[expose] def IsDoublyStochasticPSD {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ j, (Q j).PosSemidef) ∧ (∀ j, (Q j).trace = 1) ∧ ∑ j, Q j = 1

/-- Every doubly stochastic positive semidefinite tuple has determinantal capacity at least `1`. -/
theorem one_le_capacity_detLinearForm {n : ℕ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsDoublyStochasticPSD Q) : 1 ≤ (detLinearForm Q).capacity := by
  obtain ⟨hpsd, htr, hsum⟩ := hQ
  refine MvPolynomial.le_capacity_of_forall fun x hx => ?_
  rw [one_mul]
  have heval : MvPolynomial.eval x (detLinearForm Q) = (∑ j : Fin n, x j • Q j).det := by
    unfold detLinearForm
    rw [RingHom.map_det]
    congr 1
    ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [heval]
  calc ∏ j : Fin n, x j
      = ∏ j : Fin n, (x j) ^ (Q j).trace := by
        refine Finset.prod_congr rfl fun j _ => by rw [htr j, Real.rpow_one]
    _ ≤ (∑ j : Fin n, x j • Q j).det := prod_rpow_trace_le_det_sum_smul hpsd hsum hx

/-- **Gurvits's rank-refined mixed discriminant lower bound** [Gurvits2008]. -/
theorem gurvits_rank_mixedDiscriminant_lower_bound {n : ℕ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsDoublyStochasticPSD Q) :
    ∏ j : Fin n, gurvitsFactor (min (Q j).rank (n - j.val)) ≤ mixedDiscriminant Q := by
  obtain ⟨hpsd, htr, hsum⟩ := hQ
  have hcap : 1 ≤ (detLinearForm Q).capacity :=
    one_le_capacity_detLinearForm ⟨hpsd, htr, hsum⟩
  have hst : IsHStable (detLinearForm Q) :=
    detLinearForm_isHStable hpsd (hsum.symm ▸ Matrix.PosDef.one)
  have hdeg : ∀ j d, (detLinearForm Q).coeff d ≠ 0 → d j ≤ (Q j).rank := fun j d hd =>
    (MvPolynomial.le_degreeOf_of_mem_support j (MvPolynomial.mem_support_iff.mpr hd)).trans
      (detLinearForm_degreeOf_le_rank Q j)
  have hmaster := gurvits_capacity_lower_bound (detLinearForm Q) (fun j => (Q j).rank)
    (detLinearForm_isHomogeneous Q) (detLinearForm_isNonnegPoly hpsd) hst hdeg
  have hprod_nn : 0 ≤ ∏ j : Fin n, gurvitsFactor (min (Q j).rank (n - j.val)) :=
    Finset.prod_nonneg fun _ _ => (gurvitsFactor_pos _).le
  calc ∏ j : Fin n, gurvitsFactor (min (Q j).rank (n - j.val))
      = 1 * ∏ j : Fin n, gurvitsFactor (min (Q j).rank (n - j.val)) := (one_mul _).symm
    _ ≤ (detLinearForm Q).capacity *
          ∏ j : Fin n, gurvitsFactor (min (Q j).rank (n - j.val)) :=
        mul_le_mul_of_nonneg_right hcap hprod_nn
    _ ≤ mixedDiscriminant Q := hmaster

/-- **Bapat's conjecture / Gurvits's mixed discriminant theorem** ([Bapat1989]; [Gurvits2006];
[Gurvits2008]): every doubly stochastic positive semidefinite `n`-tuple satisfies
`(n.factorial : ℝ) / (n : ℝ) ^ n ≤ mixedDiscriminant Q`, generalizing Van der Waerden's theorem
from diagonal matrices to non-commuting positive semidefinite operators. -/
theorem factorial_div_pow_le_mixedDiscriminant {n : ℕ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsDoublyStochasticPSD Q) :
    (n.factorial : ℝ) / (n : ℝ) ^ n ≤ mixedDiscriminant Q := by
  have hgurv := gurvits_rank_mixedDiscriminant_lower_bound hQ
  have hrev : ∏ j : Fin n, gurvitsFactor (n - j.val) =
      ∏ j : Fin n, gurvitsFactor (j.val + 1) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  calc (n.factorial : ℝ) / (n : ℝ) ^ n
      = ∏ j : Fin n, gurvitsFactor (j.val + 1) := (prod_gurvitsFactor_eq_factorial_div_pow n).symm
    _ = ∏ j : Fin n, gurvitsFactor (n - j.val) := hrev.symm
    _ ≤ ∏ j : Fin n, gurvitsFactor (min (Q j).rank (n - j.val)) :=
        Finset.prod_le_prod₀ (fun _ _ => (gurvitsFactor_pos _).le) fun _ _ =>
          gurvitsFactor_anti (min_le_right _ _)
    _ ≤ mixedDiscriminant Q := hgurv

/-- Exact tightness of `factorial_div_pow_le_mixedDiscriminant` at `Q j = (n : ℝ)⁻¹ • 1`. -/
theorem mixedDiscriminant_uniformPSD (n : ℕ) :
    mixedDiscriminant (fun _ : Fin n => (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (n.factorial : ℝ) / (n : ℝ) ^ n := by
  rw [mixedDiscriminant_const, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
    inv_pow, div_eq_mul_inv]

private theorem exp_neg_lt_factorial_div_pow {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(n : ℝ)) < (n.factorial : ℝ) / (n : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := Real.sum_le_exp_of_nonneg hn_pos.le (n + 1)
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    rcases hi with rfl | rfl <;> omega
  have hpair : 1 + (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have hle : ∑ i ∈ ({0, n} : Finset ℕ), (n : ℝ) ^ i / (i.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
        div_nonneg (pow_nonneg hn_pos.le i) (Nat.cast_nonneg i.factorial)
    rw [Finset.sum_pair (by omega)] at hle
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle
    exact hle.trans hsum
  have hlt : (n : ℝ) ^ n / (n.factorial : ℝ) < Real.exp (n : ℝ) := by linarith
  have hratio_pos : 0 < (n : ℝ) ^ n / (n.factorial : ℝ) := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (n : ℝ))⁻¹
      < ((n : ℝ) ^ n / (n.factorial : ℝ))⁻¹ := inv_strictAnti₀ hratio_pos hlt
    _ = (n.factorial : ℝ) / (n : ℝ) ^ n := inv_div _ _

/-- **Friedland's strict `exp (-n)` lower bound** (`1 ≤ n`; [Friedland1979]) for doubly stochastic
mixed discriminants. -/
theorem exp_neg_lt_mixedDiscriminant {n : ℕ} (hn : 1 ≤ n) {Q : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsDoublyStochasticPSD Q) : Real.exp (-(n : ℝ)) < mixedDiscriminant Q :=
  (exp_neg_lt_factorial_div_pow hn).trans_le (factorial_div_pow_le_mixedDiscriminant hQ)

/-- **Friedland's strict `exp (-n)` permanent lower bound** (`1 ≤ n`; [Friedland1979]) for doubly
stochastic matrices. -/
theorem exp_neg_lt_permanent {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) : Real.exp (-(n : ℝ)) < A.permanent :=
  (exp_neg_lt_factorial_div_pow hn).trans_le
    (by simpa only [Fintype.card_fin] using Matrix.factorial_div_pow_le_permanent hA)

/-! ### Part 4: Operator & Real-Sparse Schrijver, Voorhoeve–Gurvits, & Schrijver–Brégman Pincer -/

private theorem mixedDiscriminant_smul {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (Q : Fin n → Matrix (Fin n) (Fin n) R) :
    mixedDiscriminant (fun j => c • Q j) = c ^ n * mixedDiscriminant Q := by
  rw [mixedDiscriminant_eq_sum_perm, mixedDiscriminant_eq_sum_perm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsmul : (Matrix.of fun i k : Fin n => (c • Q (σ k)) i k) =
      c • Matrix.of fun i k : Fin n => Q (σ k) i k := by
    ext i k
    rfl
  rw [hsmul, Matrix.det_smul, Fintype.card_fin]

private theorem operator_gurvits_rank_bound {n k : ℕ} (hk : 1 ≤ k)
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} (hpsd : ∀ j, (Q j).PosSemidef)
    (htr : ∀ j, (Q j).trace = (k : ℝ)) (hsum : ∑ j, Q j = (k : ℝ) • 1)
    (hrk : ∀ j, (Q j).rank ≤ k) :
    (k : ℝ) ^ n * ∏ j : Fin n, gurvitsFactor (min k (n - j.val)) ≤ mixedDiscriminant Q := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  set Q' : Fin n → Matrix (Fin n) (Fin n) ℝ := fun j => (k : ℝ)⁻¹ • Q j
  have hQ'_ds : IsDoublyStochasticPSD Q' := by
    refine ⟨fun j => (hpsd j).smul (by positivity), fun j => ?_, ?_⟩
    · simp only [Q', Matrix.trace_smul, htr j, smul_eq_mul, inv_mul_cancel₀ hk_pos.ne']
    · simp only [Q', ← Finset.smul_sum, hsum, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
  have hQ'_rk : ∀ j : Fin n, (Q' j).rank ≤ k := by
    intro j
    have hmul : Q' j = ((k : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Q j := by
      rw [smul_mul_assoc, Matrix.one_mul]
    exact (hmul ▸ Matrix.rank_mul_le_right _ _).trans (hrk j)
  have hQ_eq : Q = fun j => (k : ℝ) • Q' j := by
    ext j i r
    simp only [Q', Matrix.smul_apply, smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
  have hmd : mixedDiscriminant Q = (k : ℝ) ^ n * mixedDiscriminant Q' := by
    conv_lhs => rw [hQ_eq]
    exact mixedDiscriminant_smul (k : ℝ) Q'
  rw [hmd]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.prod_le_prod₀ (fun _ _ => (gurvitsFactor_pos _).le) fun j _ =>
    gurvitsFactor_anti (min_le_min_right _ (hQ'_rk j))).trans
    (gurvits_rank_mixedDiscriminant_lower_bound hQ'_ds)

/-- **Gurvits's operator Schrijver theorem** [Gurvits2008]: if each `Q j` is positive semidefinite
of trace `k` and rank `≤ k` (`2 ≤ k`) with `∑ j, Q j = k • 1`, then
`(((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ n ≤ mixedDiscriminant Q`. -/
theorem operator_schrijver_mixedDiscriminant_lower_bound {n k : ℕ} (hk : 2 ≤ k)
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} (hpsd : ∀ j, (Q j).PosSemidef)
    (htr : ∀ j, (Q j).trace = (k : ℝ)) (hsum : ∑ j, Q j = (k : ℝ) • 1)
    (hrk : ∀ j, (Q j).rank ≤ k) :
    (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ n ≤ mixedDiscriminant Q := by
  rw [← mul_gurvitsFactor_eq hk, mul_pow]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (operator_gurvits_rank_bound (by omega) hpsd htr hsum hrk)
  calc gurvitsFactor k ^ n
      = ∏ _j : Fin n, gurvitsFactor k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j : Fin n, gurvitsFactor (min k (n - j.val)) :=
        Finset.prod_le_prod₀ (fun _ _ => (gurvitsFactor_pos _).le) fun _ _ =>
          gurvitsFactor_anti (min_le_left _ _)

private theorem prod_gurvitsFactor_min_ge {n k m : ℕ} (hmk : m ≤ k) (hmn : m ≤ n) :
    gurvitsFactor k ^ (n - m) * ((m.factorial : ℝ) / (m : ℝ) ^ m) ≤
      ∏ j : Fin n, gurvitsFactor (min k (n - j.val)) := by
  let e : Fin (n - m) ⊕ Fin m ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hmn))
  rw [← Fintype.prod_equiv e (fun s => gurvitsFactor (min k (n - (e s).val)))
    (fun j => gurvitsFactor (min k (n - j.val))) (fun _ => rfl), Fintype.prod_sum_type]
  refine mul_le_mul ?_ (le_of_eq ?_) (by positivity)
    (Finset.prod_nonneg fun _ _ => (gurvitsFactor_pos _).le)
  · calc gurvitsFactor k ^ (n - m)
        = ∏ _i : Fin (n - m), gurvitsFactor k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin (n - m), gurvitsFactor (min k (n - (e (Sum.inl i)).val)) :=
          Finset.prod_le_prod₀ (fun _ _ => (gurvitsFactor_pos _).le) fun _ _ =>
            gurvitsFactor_anti (min_le_left _ _)
  · rw [← prod_gurvitsFactor_eq_factorial_div_pow m]
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    congr 1
    have he : (e (Sum.inr (Fin.revPerm i))).val = (n - m) + (m - (i.val + 1)) := by
      simp [e, Fin.revPerm_apply, Fin.val_rev]
    rw [he]
    omega

/-- **Sharp `K_{k, k}`-exact operator Schrijver bound** (`2 ≤ k ≤ n`): retains the exact final `k`
Gurvits factors `∏_{m=1}^k g(m) = k! / k^k`, strictly improving the uniform-factor bound for every
`2 ≤ k ≤ n` and attaining `k!` with equality at `n = k`. -/
theorem sharp_operator_schrijver_mixedDiscriminant_lower_bound {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} (hpsd : ∀ j, (Q j).PosSemidef)
    (htr : ∀ j, (Q j).trace = (k : ℝ)) (hsum : ∑ j, Q j = (k : ℝ) • 1)
    (hrk : ∀ j, (Q j).rank ≤ k) :
    (k.factorial : ℝ) * (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ (n - k) ≤
      mixedDiscriminant Q := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hpow : (k : ℝ) ^ n = (k : ℝ) ^ (n - k) * (k : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [← mul_gurvitsFactor_eq hk, mul_pow]
  calc (k.factorial : ℝ) * ((k : ℝ) ^ (n - k) * gurvitsFactor k ^ (n - k))
      = (k : ℝ) ^ n * (gurvitsFactor k ^ (n - k) * ((k.factorial : ℝ) / (k : ℝ) ^ k)) := by
        rw [hpow]
        field_simp
    _ ≤ (k : ℝ) ^ n * ∏ j : Fin n, gurvitsFactor (min k (n - j.val)) :=
        mul_le_mul_of_nonneg_left (prod_gurvitsFactor_min_ge le_rfl hkn) (by positivity)
    _ ≤ mixedDiscriminant Q := operator_gurvits_rank_bound (by omega) hpsd htr hsum hrk

private theorem sum_diagonal_col_eq_smul_one {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i, ∑ j, A i j = (k : ℝ)) :
    ∑ j : Fin n, Matrix.diagonal (fun i => A i j) = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i r
  simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs with hir
  · rw [hir, mul_one]
    exact hrow r
  · simp

private theorem rank_diagonal_col_le {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsupp : ∀ j, {i : Fin n | A i j ≠ 0}.ncard ≤ k) (j : Fin n) :
    (Matrix.diagonal (fun i => A i j)).rank ≤ k := by
  rw [← Matrix.eRank_toNat_eq_rank, Matrix.eRank_diagonal, ← Set.ncard_def]
  exact hsupp j

/-- **Real-weighted sparse Schrijver theorem** ([Gurvits2008]; [LaurentSchrijver2010]): lifts
`Matrix.schrijver_permanent_lower_bound` from integer matrices to arbitrary nonnegative real
matrices with row and column sums `k` and at most `k` nonzero entries per column. -/
theorem schrijver_permanent_lower_bound_real_of_card_support_le {n k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = (k : ℝ)) (hcol : ∀ j, ∑ i, A i j = (k : ℝ))
    (hsupp : ∀ j, {i : Fin n | A i j ≠ 0}.ncard ≤ k) :
    (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ n ≤ A.permanent := by
  rw [← mixedDiscriminant_diagonal A]
  exact operator_schrijver_mixedDiscriminant_lower_bound hk
    (fun j => Matrix.PosSemidef.diagonal fun i => hnn i j)
    (fun j => by rw [Matrix.trace_diagonal, hcol j])
    (sum_diagonal_col_eq_smul_one hrow) (rank_diagonal_col_le hsupp)

/-- **Sharp `K_{k, k}`-exact real-weighted sparse Schrijver bound** (`2 ≤ k ≤ n`). -/
theorem sharp_schrijver_permanent_lower_bound_real {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = (k : ℝ)) (hcol : ∀ j, ∑ i, A i j = (k : ℝ))
    (hsupp : ∀ j, {i : Fin n | A i j ≠ 0}.ncard ≤ k) :
    (k.factorial : ℝ) * (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ (n - k) ≤ A.permanent := by
  rw [← mixedDiscriminant_diagonal A]
  exact sharp_operator_schrijver_mixedDiscriminant_lower_bound hk hkn
    (fun j => Matrix.PosSemidef.diagonal fun i => hnn i j)
    (fun j => by rw [Matrix.trace_diagonal, hcol j])
    (sum_diagonal_col_eq_smul_one hrow) (rank_diagonal_col_le hsupp)

/-- **Division-free Voorhoeve–Gurvits cubic permanent lower bound** ([Voorhoeve1979];
[Gurvits2008]): for every `3`-regular nonnegative integer `n × n` matrix `A` (`2 ≤ n`),
`9 * 4 ^ (n - 2) ≤ 2 * 3 ^ (n - 2) * A.permanent` (equivalently `(81 / 32) * (4 / 3) ^ n =
6 * (4 / 3) ^ (n - 3) ≤ A.permanent`, attaining `⌈9 / 2⌉ = 5` at `n = 2` and `6` on `K_{3, 3}`). -/
theorem voorhoeve_gurvits_permanent_lower_bound_nat {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℕ} (hrow : ∀ i, ∑ j, A i j = 3) (hcol : ∀ j, ∑ i, A i j = 3) :
    9 * 4 ^ (n - 2) ≤ 2 * 3 ^ (n - 2) * A.permanent := by
  have hgurv := Matrix.gurvits_regular_permanent_lower_bound (k := 3) (by decide) hrow hcol
  have htail : (4 / 9 : ℝ) ^ (n - 2) * (1 / 2) ≤
      ∏ i : Fin n, gurvitsFactor (min 3 (n - i.val)) := by
    have h :=
      prod_gurvitsFactor_min_ge (n := n) (k := 3) (m := 2) (by decide) hn
    have hg3 : gurvitsFactor 3 = 4 / 9 := by
      unfold gurvitsFactor
      norm_num
    rwa [hg3, show ((2 : ℕ).factorial : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 2 by norm_num] at h
  have hpow3 : ((3 : ℕ) : ℝ) ^ n = (3 : ℝ) ^ (n - 2) * 9 := by
    rw [show n = (n - 2) + 2 by omega, pow_add]
    norm_num
  have hreal : (9 : ℝ) * (4 : ℝ) ^ (n - 2) ≤ 2 * (3 : ℝ) ^ (n - 2) * (A.permanent : ℝ) := by
    have h1 : (3 : ℝ) ^ (n - 2) * 9 * ((4 / 9 : ℝ) ^ (n - 2) * (1 / 2)) ≤ (A.permanent : ℝ) :=
      (mul_le_mul_of_nonneg_left htail (by positivity)).trans (hpow3 ▸ hgurv)
    have hcomb : (3 : ℝ) ^ (n - 2) * (3 : ℝ) ^ (n - 2) * (4 / 9 : ℝ) ^ (n - 2) =
        (4 : ℝ) ^ (n - 2) := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    calc (9 : ℝ) * (4 : ℝ) ^ (n - 2)
        = 2 * (3 : ℝ) ^ (n - 2) * ((3 : ℝ) ^ (n - 2) * 9 * ((4 / 9 : ℝ) ^ (n - 2) * (1 / 2))) := by
          rw [← hcomb]
          ring
      _ ≤ 2 * (3 : ℝ) ^ (n - 2) * (A.permanent : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  exact_mod_cast hreal

/-- **Division-free two-sided Schrijver–Brégman regular `0/1` permanent pincer** (combining
[Schrijver1998] and [Bregman1973]). -/
theorem schrijver_bregman_permanent_pincer {n k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℕ} (h01 : ∀ i j, A i j ≤ 1)
    (hrow : ∀ i, ∑ j, A i j = k) (hcol : ∀ j, ∑ i, A i j = k) :
    (k - 1) ^ ((k - 1) * k * n) ≤ k ^ ((k - 2) * k * n) * A.permanent ^ k ∧
      A.permanent ^ k ≤ k.factorial ^ n := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.2 (Nat.one_lt_cast.2 (by omega))
  refine ⟨?_, ?_⟩
  · have hsch := Matrix.schrijver_permanent_lower_bound hk hrow hcol
    have hpow := pow_le_pow_left₀ (by positivity) hsch k
    rw [← pow_mul, div_pow, div_le_iff₀ (by positivity), ← pow_mul, ← pow_mul] at hpow
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub (show 1 ≤ k by omega)
    rw [← hsub, show (k - 1) * (n * k) = (k - 1) * k * n by ring,
      show (k - 2) * (n * k) = (k - 2) * k * n by ring, mul_comm ((A.permanent : ℝ) ^ k)] at hpow
    exact_mod_cast hpow
  · have hbreg := Matrix.permanent_le_factorial_rpow_card_div h01 hrow
    rw [Fintype.card_fin] at hbreg
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hbreg k
    rw [← Real.rpow_natCast ((k.factorial : ℝ) ^ ((n : ℝ) / (k : ℝ))) k,
      ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hk_pos.ne', Real.rpow_natCast] at hpow
    exact_mod_cast hpow

/-- **Sharp cubic bipartite (`k = 3`) two-sided Voorhoeve–Gurvits–Brégman pincer** (`1 ≤ n`;
note `1 ≤ n` with `h01` and `hrow` automatically forces `3 ≤ n`, and both inequalities hold with
exact equality at `n = 3`, `A = K_{3, 3}`, `A.permanent = 6`). -/
theorem cubic_bipartite_permanent_pincer {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℕ} (h01 : ∀ i j, A i j ≤ 1)
    (hrow : ∀ i, ∑ j, A i j = 3) (hcol : ∀ j, ∑ i, A i j = 3) :
    9 * 4 ^ (n - 2) ≤ 2 * 3 ^ (n - 2) * A.permanent ∧ A.permanent ^ 3 ≤ 6 ^ n := by
  have hn3 : 3 ≤ n := by
    have hsum : ∑ j : Fin n, A ⟨0, by omega⟩ j ≤ ∑ _j : Fin n, 1 :=
      Finset.sum_le_sum fun j _ => h01 ⟨0, by omega⟩ j
    rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    exact hsum
  refine ⟨voorhoeve_gurvits_permanent_lower_bound_nat (by omega) hrow hcol, ?_⟩
  have hb := (schrijver_bregman_permanent_pincer (k := 3) (by decide) h01 hrow hcol).right
  simpa only [Nat.factorial] using hb

private theorem factorial_le_exp_mul_pow_div_exp :
    ∀ d : ℕ, ((d + 1).factorial : ℝ) ≤
      Real.exp 1 * ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / Real.exp 1) ^ (d + 1)
  | 0 => by
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
    exact le_of_eq (mul_div_cancel₀ _ (Real.exp_pos 1).ne').symm
  | d + 1 => by
    have ih := factorial_le_exp_mul_pow_div_exp d
    set a : ℝ := ((d + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have ha1 : ((d + 1 + 1 : ℕ) : ℝ) = a + 1 := by push_cast [a]; ring
    have hexp_le : (a / (a + 1)) ^ (d + 2) ≤ Real.exp (-1) := by
      have h1 : a / (a + 1) = -(1 / (a + 1)) + 1 := by field_simp; ring
      have h2 : a / (a + 1) ≤ Real.exp (-(1 / (a + 1))) := by
        rw [h1]
        exact Real.add_one_le_exp _
      calc (a / (a + 1)) ^ (d + 2)
          ≤ (Real.exp (-(1 / (a + 1)))) ^ (d + 2) :=
            pow_le_pow_left₀ (by positivity) h2 (d + 2)
        _ = Real.exp (-1) := by
            rw [← Real.exp_natCast_mul]
            congr 1
            have hd2 : ((d + 2 : ℕ) : ℝ) = a + 1 := by push_cast [a]; ring
            rw [hd2]
            field_simp
    have hpow_le : a ^ (d + 2) * Real.exp 1 ≤ (a + 1) ^ (d + 2) := by
      rw [div_pow, Real.exp_neg, div_le_iff₀ (by positivity)] at hexp_le
      have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos 1).le
      have hrhs : (Real.exp 1)⁻¹ * (a + 1) ^ (d + 2) * Real.exp 1 = (a + 1) ^ (d + 2) := by
        have hne := (Real.exp_pos 1).ne'
        field_simp
      linarith
    have hfac : ((d + 1 + 1).factorial : ℝ) = (a + 1) * ((d + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, ha1]
    rw [hfac, ha1]
    calc (a + 1) * ((d + 1).factorial : ℝ)
        ≤ (a + 1) * (Real.exp 1 * a * (a / Real.exp 1) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((a + 1) / (Real.exp 1) ^ (d + 1)) * (a ^ (d + 2) * Real.exp 1) := by
          rw [div_pow, pow_succ a (d + 1)]
          field_simp
      _ ≤ ((a + 1) / (Real.exp 1) ^ (d + 1)) * (a + 1) ^ (d + 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = Real.exp 1 * (a + 1) * ((a + 1) / Real.exp 1) ^ (d + 1 + 1) := by
          rw [show d + 1 + 1 = d + 2 from rfl, div_pow, pow_succ (Real.exp 1) (d + 1)]
          field_simp

/-- **Explicit `k / e` sandwich for Schrijver and Brégman per-vertex bases** (`2 ≤ k`). -/
theorem schrijver_bregman_base_sandwich {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) / Real.exp 1 < ((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2) ∧
      ((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2) ≤ (k.factorial : ℝ) ^ (1 / (k : ℝ)) ∧
      (k.factorial : ℝ) ^ (1 / (k : ℝ)) ≤
        ((k : ℝ) / Real.exp 1) * (Real.exp 1 * (k : ℝ)) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.2 (Nat.one_lt_cast.2 (by omega))
  refine ⟨?_, ?_, ?_⟩
  · have hlt1 : (k : ℝ) / (k - 1 : ℝ) < Real.exp (1 / (k - 1 : ℝ)) := by
      have h1 : (k : ℝ) / (k - 1 : ℝ) = 1 / (k - 1 : ℝ) + 1 := by field_simp; ring
      rw [h1]
      exact Real.add_one_lt_exp (by positivity)
    have hpow : ((k : ℝ) / (k - 1 : ℝ)) ^ (k - 1) < Real.exp 1 := by
      calc ((k : ℝ) / (k - 1 : ℝ)) ^ (k - 1)
          < (Real.exp (1 / (k - 1 : ℝ))) ^ (k - 1) :=
            pow_lt_pow_left₀ hlt1 (by positivity) (by omega)
        _ = Real.exp 1 := by
            rw [← Real.exp_natCast_mul]
            congr 1
            have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              simpa only [Nat.cast_one] using Nat.cast_sub (show 1 ≤ k by omega)
            rw [hcast]
            field_simp
    rw [div_pow, div_lt_iff₀ (by positivity)] at hpow
    have hexp : k - 1 = (k - 2) + 1 := by omega
    have hk_pow : (k : ℝ) ^ (k - 1) = (k : ℝ) ^ (k - 2) * (k : ℝ) := by
      rw [hexp, pow_succ]
    rw [hk_pow] at hpow
    rw [div_lt_div_iff₀ (Real.exp_pos 1) (by positivity)]
    linarith
  · let J : Matrix (Fin k) (Fin k) ℕ := Matrix.of fun _ _ => 1
    have hrow : ∀ i : Fin k, ∑ j : Fin k, J i j = k := fun _ => by simp [J]
    have hcol : ∀ j : Fin k, ∑ i : Fin k, J i j = k := fun _ => by simp [J]
    have hperm : J.permanent = k.factorial := by
      unfold Matrix.permanent
      simp [J, Fintype.card_perm]
    have hsch := Matrix.schrijver_permanent_lower_bound (n := k) hk hrow hcol
    rw [hperm] at hsch
    set L : ℝ := ((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)
    have hL_nn : 0 ≤ L := by positivity
    have hrpow := Real.rpow_le_rpow (pow_nonneg hL_nn k) hsch (by positivity : (0 : ℝ) ≤ 1 / k)
    rwa [← Real.rpow_natCast L k, ← Real.rpow_mul hL_nn, mul_one_div_cancel hk_pos.ne',
      Real.rpow_one] at hrpow
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, by omega⟩
    have hfac := factorial_le_exp_mul_pow_div_exp d
    set m : ℝ := ((d + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := hk_pos
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hfac
      (by positivity : (0 : ℝ) ≤ 1 / m)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (m / Real.exp 1) (d + 1),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne', Real.rpow_one,
      mul_comm ((Real.exp 1 * m) ^ _)] at hrpow
    exact hrpow

/-- The ratio of the Brégman upper base `(k!)^{1/k}` to the Schrijver lower base
`(k - 1)^{k - 1} / k^{k - 2}` converges to `1` as `k → ∞`. -/
theorem tendsto_bregman_div_schrijver_base_one :
    Filter.Tendsto
      (fun k : ℕ => ((k.factorial : ℝ) ^ (1 / (k : ℝ))) /
        (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)))
      Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ) + Real.log (k : ℝ) / (k : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hinv.add hlog
  have hexp : Filter.Tendsto
      (fun k : ℕ => Real.exp ((1 : ℝ) / (k : ℝ) + Real.log (k : ℝ) / (k : ℝ)))
      Filter.atTop (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hsum
    rwa [Real.exp_zero] at h
  have hupper : Filter.Tendsto
      (fun k : ℕ => (Real.exp 1 * (k : ℝ)) ^ (1 / (k : ℝ))) Filter.atTop (nhds 1) := by
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Real.rpow_def_of_pos (mul_pos (Real.exp_pos 1) hk_pos),
      Real.log_mul (Real.exp_pos 1).ne' hk_pos.ne', Real.log_exp]
    congr 1
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    obtain ⟨hlt, hmid, _⟩ := schrijver_bregman_base_sandwich hk
    have hL_pos : 0 < ((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2) :=
      lt_trans (by positivity) hlt
    exact (one_le_div hL_pos).mpr hmid
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    obtain ⟨hlt, _, hup⟩ := schrijver_bregman_base_sandwich hk
    have hke_pos : 0 < (k : ℝ) / Real.exp 1 := by positivity
    have hL_pos : 0 < ((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2) := lt_trans hke_pos hlt
    rw [div_le_iff₀ hL_pos]
    calc (k.factorial : ℝ) ^ (1 / (k : ℝ))
        ≤ ((k : ℝ) / Real.exp 1) * (Real.exp 1 * (k : ℝ)) ^ (1 / (k : ℝ)) := hup
      _ ≤ (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) *
            (Real.exp 1 * (k : ℝ)) ^ (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hlt.le (by positivity)
      _ = (Real.exp 1 * (k : ℝ)) ^ (1 / (k : ℝ)) *
            (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) := mul_comm _ _

/-! ### Part 5: Alexandrov–Fenchel Inequalities & Mixed Discriminant Log-Concavity -/

private theorem snoc_snoc_swap_last {α : Type*} {m : ℕ} (Q : Fin m → α) (A B : α)
    (j : Fin (m + 2)) :
    (Fin.snoc (Fin.snoc Q B) A : Fin (m + 2) → α) j =
      (Fin.snoc (Fin.snoc Q A) B : Fin (m + 2) → α)
        (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) j) := by
  refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) j
  · simp [Equiv.swap_apply_right]
  · simp [Equiv.swap_apply_left]
  · have hne0 : i.castSucc.castSucc ≠ (Fin.last m).castSucc := by
      intro h; exact absurd (Fin.castSucc_injective _ h) i.castSucc_lt_last.ne
    have hne1 : i.castSucc.castSucc ≠ Fin.last (m + 1) := (i.castSucc.castSucc_lt_last).ne
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    simp

private noncomputable def iterSliceDeriv : ∀ {m : ℕ},
    MvPolynomial (Fin (m + 2)) ℝ → MvPolynomial (Fin 2) ℝ
  | 0, p => p
  | m + 1, p => iterSliceDeriv (m := m) ((MvPolynomial.finSuccEquiv ℝ (m + 2) p).coeff 1)

private theorem iterSliceDeriv_zero : ∀ m : ℕ, iterSliceDeriv (m := m) 0 = 0
  | 0 => rfl
  | m + 1 => by
    simp only [iterSliceDeriv, map_zero, Polynomial.coeff_zero, iterSliceDeriv_zero m]

private theorem iterSliceDeriv_coeff : ∀ {m : ℕ} (p : MvPolynomial (Fin (m + 2)) ℝ)
    (d : Fin 2 →₀ ℕ),
    (iterSliceDeriv p).coeff d =
      p.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc (Fin.snoc (fun _ : Fin m => 1) (d 0)) (d 1)))
  | 0, p, d => by
    congr 1
    ext i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => j.elim0) i
    · simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.snoc_last]; rfl
    · simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.snoc_castSucc, Fin.snoc_last]; rfl
  | m + 1, p, d => by
    rw [iterSliceDeriv, iterSliceDeriv_coeff, MvPolynomial.finSuccEquiv_coeff_coeff]
    congr 1
    ext j
    simp only [Finsupp.cons, Finsupp.coe_equivFunOnFinite_symm]
    change Fin.cons (α := fun _ => ℕ) 1
      (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin m => 1) (d 0)) (d 1)) j =
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (m + 1) => 1) (d 0))
        (d 1) j
    rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons]
    have hones : Fin.cons (α := fun _ => ℕ) 1 (fun _ : Fin m => 1) = fun _ : Fin (m + 1) => 1 :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [hones]

private theorem iterSliceDeriv_isHomogeneous_and_isHStable :
    ∀ {m : ℕ} {p : MvPolynomial (Fin (m + 2)) ℝ},
      p.IsHomogeneous (m + 2) → IsNonnegPoly p → IsHStable p → iterSliceDeriv p ≠ 0 →
      (iterSliceDeriv p).IsHomogeneous 2 ∧ IsHStable (iterSliceDeriv p)
  | 0, _, hdeg, _, hp, _ => ⟨hdeg, hp⟩
  | m + 1, p, hdeg, hp_nn, hp, hne => by
    have hq_ne : (MvPolynomial.finSuccEquiv ℝ (m + 2) p).coeff 1 ≠ 0 :=
      fun h0 => hne (by rw [iterSliceDeriv, h0, iterSliceDeriv_zero])
    have hq_hom : ((MvPolynomial.finSuccEquiv ℝ (m + 2) p).coeff 1).IsHomogeneous (m + 2) := by
      intro d hd
      rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hd
      have hp_deg : Finsupp.weight (fun _ : Fin (m + 1 + 2) => 1) (d.cons 1) = m + 1 + 2 := hdeg hd
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Fin.sum_univ_succ] at hp_deg
      simp only [smul_eq_mul, mul_one, Finsupp.cons_zero, Finsupp.cons_succ] at hp_deg
      change Finsupp.weight (fun _ : Fin (m + 2) => 1) d = m + 2
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [smul_eq_mul, mul_one]
      omega
    have hq_nn : IsNonnegPoly ((MvPolynomial.finSuccEquiv ℝ (m + 2) p).coeff 1) := fun d => by
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      exact hp_nn (d.cons 1)
    have hq_st : IsHStable ((MvPolynomial.finSuccEquiv ℝ (m + 2) p).coeff 1) :=
      sliceDeriv_isHStable hdeg hp_nn hp hq_ne
    exact @iterSliceDeriv_isHomogeneous_and_isHStable m _ hq_hom hq_nn hq_st hne

private theorem bivariate_isHStable_discriminant {g : MvPolynomial (Fin 2) ℝ}
    (hg_hom : g.IsHomogeneous 2) (hg_st : IsHStable g) :
    4 * g.coeff (Finsupp.equivFunOnFinite.symm ![2, 0]) *
        g.coeff (Finsupp.equivFunOnFinite.symm ![0, 2]) ≤
      g.coeff (Finsupp.equivFunOnFinite.symm ![1, 1]) ^ 2 := by
  set d₂₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 0]
  set d₁₁ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1]
  set d₀₂ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2]
  by_contra! hlt
  have ha_ne : g.coeff d₂₀ ≠ 0 := fun h0 => by
    rw [h0] at hlt
    nlinarith only [hlt, sq_nonneg (g.coeff d₁₁)]
  wlog ha_pos : 0 < g.coeff d₂₀ generalizing g
  · have hneg (d : Fin 2 →₀ ℕ) : (-g).coeff d = -g.coeff d := (MvPolynomial.lcoeff ℝ d).map_neg g
    refine this hg_hom.neg (fun z hz h => hg_st z hz (by simpa using h)) ?_ ?_ ?_
    · rw [hneg, hneg, hneg]
      nlinarith only [hlt]
    · rw [hneg]
      exact neg_ne_zero.mpr ha_ne
    · rw [hneg, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt ha_pos) ha_ne
  set a : ℝ := g.coeff d₂₀
  set b : ℝ := g.coeff d₁₁
  set c : ℝ := g.coeff d₀₂
  have haeval : ∀ z : Fin 2 → ℂ,
      MvPolynomial.aeval z g =
        (a : ℂ) * z 0 ^ 2 + (b : ℂ) * z 0 * z 1 + (c : ℂ) * z 1 ^ 2 := fun z => by
    have hsub : g.support ⊆ {d₂₀, d₁₁, d₀₂} := fun d hd => by
      have hdeg : d 0 + d 1 = 2 := by
        have h := hg_hom (MvPolynomial.mem_support_iff.mp hd)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
          Fin.sum_univ_two] at h
        simpa only [smul_eq_mul, Pi.one_apply, mul_one] using h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hfin : ∀ k : ℕ, d 0 = k → d = Finsupp.equivFunOnFinite.symm ![k, 2 - k] := fun k hk => by
        ext i
        fin_cases i <;> simp <;> omega
      rcases (show d 0 = 2 ∨ d 0 = 1 ∨ d 0 = 0 by omega) with h | h | h
      · exact Or.inl (hfin 2 h)
      · exact Or.inr (Or.inl (hfin 1 h))
      · exact Or.inr (Or.inr (hfin 0 h))
    have hne : d₂₀ ≠ d₁₁ ∧ d₂₀ ≠ d₀₂ ∧ d₁₁ ≠ d₀₂ := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h <;>
        simp [d₂₀, d₁₁, d₀₂] at h0
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      Finset.sum_subset hsub (fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul]),
      Finset.sum_insert (by simp [hne.1, hne.2.1]), Finset.sum_pair hne.2.2]
    change (a : ℂ) * ∏ i : Fin 2, z i ^ d₂₀ i +
      ((b : ℂ) * ∏ i : Fin 2, z i ^ d₁₁ i + (c : ℂ) * ∏ i : Fin 2, z i ^ d₀₂ i) = _
    simp only [Fin.prod_univ_two, d₂₀, d₁₁, d₀₂, Finsupp.coe_equivFunOnFinite_symm,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_zero, pow_one,
      mul_one]
    ring
  have hdisc : 0 < 4 * a * c - b ^ 2 := by linarith only [hlt]
  set s : ℝ := Real.sqrt (4 * a * c - b ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = 4 * a * c - b ^ 2 := Real.sq_sqrt hdisc.le
  set w : ℂ := ⟨s, -(|b| + 1)⟩
  set r : ℂ := ⟨-b, s⟩
  set z₀ : ℂ := r * w
  set z₁ : ℂ := ((2 * a : ℝ) : ℂ) * w
  have hz₀_re : 0 < z₀.re := by
    simp only [z₀, r, w, Complex.mul_re]
    nlinarith only [hs_pos, le_abs_self b]
  have hz₁_re : 0 < z₁.re := by
    simp only [z₁, w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    positivity
  have hquad : (a : ℂ) * r ^ 2 + (b : ℂ) * r * ((2 * a : ℝ) : ℂ) +
      (c : ℂ) * ((2 * a : ℝ) : ℂ) ^ 2 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, r]
      linear_combination -a * hs_sq
    · simp only [sq, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, r]
      ring
  refine hg_st ![z₀, z₁] (Fin.forall_fin_two.mpr ⟨hz₀_re, hz₁_re⟩) ?_
  rw [haeval ![z₀, z₁]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, z₀, z₁]
  calc (a : ℂ) * (r * w) ^ 2 + (b : ℂ) * (r * w) * (((2 * a : ℝ) : ℂ) * w) +
        (c : ℂ) * (((2 * a : ℝ) : ℂ) * w) ^ 2
      = w ^ 2 * ((a : ℂ) * r ^ 2 + (b : ℂ) * r * ((2 * a : ℝ) : ℂ) +
          (c : ℂ) * ((2 * a : ℝ) : ℂ) ^ 2) := by ring
    _ = 0 := by rw [hquad, mul_zero]

/-- Repeating slot `j₀` in place of slot `j₁ ≠ j₀` doubles the `(2 at j₀, 0 at j₁, 1 elsewhere)`
monomial coefficient of `detLinearForm T`. -/
private theorem mixedDiscriminant_update_eq_two_mul_coeff {n : ℕ}
    (T : Fin n → Matrix (Fin n) (Fin n) ℝ) {j₀ j₁ : Fin n} (hj : j₀ ≠ j₁) :
    mixedDiscriminant (Function.update T j₁ (T j₀)) =
      2 * (detLinearForm T).coeff
        (Finsupp.equivFunOnFinite.symm fun j =>
          if j = j₀ then 2 else if j = j₁ then 0 else 1) := by
  set d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j =>
    if j = j₀ then 2 else if j = j₁ then 0 else 1
  set all1 : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  let φ : Fin n → MvPolynomial (Fin n) ℝ :=
    fun j => if j = j₀ then X j₀ + X j₁ else if j = j₁ then 0 else X j
  have hj₁ : j₁ ∈ univ.erase j₀ := mem_erase.mpr ⟨hj.symm, mem_univ j₁⟩
  have hR {j : Fin n} (h : j ∈ (univ.erase j₀).erase j₁) : j ≠ j₀ ∧ j ≠ j₁ :=
    ⟨(mem_erase.mp (mem_erase.mp h).2).1, (mem_erase.mp h).1⟩
  have heval : detLinearForm (Function.update T j₁ (T j₀)) =
      eval₂Hom C φ (detLinearForm T) := by
    rw [detLinearForm, detLinearForm, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun r s => ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C]
    rw [← add_sum_erase _ _ (mem_univ j₀), ← add_sum_erase _ _ hj₁,
      ← add_sum_erase _ _ (mem_univ j₀), ← add_sum_erase _ _ hj₁, ← add_assoc, ← add_assoc]
    exact congrArg₂ (· + ·) (by simp [φ, hj, hj.symm, add_mul])
      (sum_congr rfl fun j hj' => by simp [φ, (hR hj').1, (hR hj').2])
  have hterm (m : Fin n →₀ ℕ) : (∏ j : Fin n, φ j ^ m j).coeff all1 = if m = d then 2 else 0 := by
    rw [← mul_prod_erase _ _ (mem_univ j₀), ← mul_prod_erase _ _ hj₁]
    by_cases hm1 : m j₁ = 0
    · let s : ℕ → Fin n →₀ ℕ := fun k => Finsupp.equivFunOnFinite.symm fun j =>
        if j = j₀ then k else if j = j₁ then m j₀ - k else m j
      have hmon (k : ℕ) : (X j₀ : MvPolynomial (Fin n) ℝ) ^ k * X j₁ ^ (m j₀ - k) *
            ((m j₀).choose k : MvPolynomial (Fin n) ℝ) * ∏ j ∈ (univ.erase j₀).erase j₁, φ j ^ m j =
          monomial (s k) (((m j₀).choose k : ℕ) : ℝ) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          ← mul_prod_erase _ _ (mem_univ j₀), ← mul_prod_erase _ _ hj₁,
          show ∏ j ∈ (univ.erase j₀).erase j₁, X j ^ s k j =
              ∏ j ∈ (univ.erase j₀).erase j₁, φ j ^ m j from
            prod_congr rfl fun j hj' => by simp [s, φ, (hR hj').1, (hR hj').2],
          show s k j₀ = k by simp [s], show s k j₁ = m j₀ - k by simp [s, hj.symm], map_natCast]
        ring
      have hiff (k : ℕ) : s k = all1 ↔ m = d ∧ k = 1 :=
        ⟨fun h => by
          have h0 : k = 1 := by simpa [s, all1] using congrArg (· j₀) h
          have h1 : m j₀ - k = 1 := by simpa [s, all1, hj.symm] using congrArg (· j₁) h
          refine ⟨Finsupp.ext fun j => ?_, h0⟩
          by_cases hj0 : j = j₀
          · simp [d, hj0, show m j₀ = 2 by omega]
          · by_cases hj1 : j = j₁
            · simp [d, hj1, hj.symm, hm1]
            · simpa [s, all1, d, hj0, hj1] using congrArg (· j) h,
        fun ⟨hm, hk⟩ => Finsupp.ext fun j => by
          by_cases h0 : j = j₀ <;> by_cases h1 : j = j₁ <;> simp [s, all1, hm, hk, d, h0, h1]⟩
      rw [hm1, pow_zero, one_mul, show φ j₀ = X j₀ + X j₁ by simp [φ], add_pow, sum_mul, coeff_sum]
      simp_rw [hmon, coeff_monomial, fun k => eq_comm.trans (hiff k)]
      by_cases hmd : m = d
      · simp [hmd, show d j₀ = 2 by simp [d]]
      · simp [hmd]
    · simp [φ, hj.symm, zero_pow hm1, show m ≠ d from fun h => hm1 (by simp [h, d, hj.symm])]
  rw [mixedDiscriminant, heval, coe_eval₂Hom, eval₂_eq', coeff_sum]
  trans ∑ m ∈ (detLinearForm T).support, (detLinearForm T).coeff m * if m = d then 2 else 0
  · exact sum_congr rfl fun m _ => (coeff_C_mul ..).trans (congrArg _ (hterm m))
  simp_rw [mul_ite, mul_zero, sum_ite_eq']
  split_ifs with hd
  · exact mul_comm _ _
  · rw [notMem_support_iff.mp hd, mul_zero]

private theorem mixedDiscriminant_update_add_smul {R : Type*} [CommRing R] {n : ℕ}
    (Q : Fin n → Matrix (Fin n) (Fin n) R) (j₀ : Fin n)
    (X Y : Matrix (Fin n) (Fin n) R) (t : R) :
    mixedDiscriminant (Function.update Q j₀ (X + t • Y)) =
      mixedDiscriminant (Function.update Q j₀ X) +
        t * mixedDiscriminant (Function.update Q j₀ Y) := by
  simp only [mixedDiscriminant_eq_sum_perm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set k₀ : Fin n := σ.symm j₀
  set M₀ : Matrix (Fin n) (Fin n) R := Matrix.of fun i k : Fin n => Q (σ k) i k
  have hupd : ∀ Z : Matrix (Fin n) (Fin n) R,
      (Matrix.of fun i k : Fin n => Function.update Q j₀ Z (σ k) i k) =
        M₀.updateCol k₀ (fun i => Z i k₀) := by
    intro Z
    ext i k
    simp only [Matrix.of_apply, Matrix.updateCol_apply]
    by_cases hk : k = k₀
    · subst hk
      simp [k₀]
    · have hσk : σ k ≠ j₀ := fun h => hk (σ.injective (h.trans (σ.apply_symm_apply j₀).symm))
      rw [ite_eq_right hk, Function.update_of_ne hσk]
      rfl
  rw [hupd (X + t • Y), hupd X, hupd Y]
  have hcol_eq : (fun i : Fin n => (X + t • Y) i k₀) =
      (fun i : Fin n => X i k₀) + t • (fun i : Fin n => Y i k₀) := by
    ext i
    rfl
  rw [hcol_eq, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]

private theorem mixedDiscriminant_alexandrov_fenchel_posDef {m : ℕ}
    (Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hQ : ∀ r, (Q r).PosDef)
    {A B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    mixedDiscriminant (Fin.snoc (Fin.snoc Q A) A) *
        mixedDiscriminant (Fin.snoc (Fin.snoc Q B) B) ≤
      (mixedDiscriminant (Fin.snoc (Fin.snoc Q A) B)) ^ 2 := by
  set T : Fin (m + 2) → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Fin.snoc (Fin.snoc Q A) B
  have hT_pd : ∀ j : Fin (m + 2), (T j).PosDef :=
    Fin.lastCases (by simpa [T] using hB)
      (Fin.lastCases (by simpa [T] using hA) fun r => by simpa [T] using hQ r)
  have hT_psd : ∀ j : Fin (m + 2), (T j).PosSemidef := fun j => (hT_pd j).posSemidef
  have hT_sum_pd : (∑ j : Fin (m + 2), T j).PosDef :=
    Matrix.posDef_sum Finset.univ_nonempty fun j _ => hT_pd j
  have hmd_pos : 0 < mixedDiscriminant T := by
    rw [mixedDiscriminant_pos_iff_exists_linearIndependent hT_psd]
    refine ⟨fun j => Pi.single j 1, fun j => ?_, Pi.linearIndependent_single_one (Fin (m + 2)) ℝ⟩
    obtain ⟨U, hU⟩ := (hT_pd j).isUnit
    refine ⟨(↑U⁻¹ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) *ᵥ Pi.single j 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec]
  set p : MvPolynomial (Fin (m + 2)) ℝ := detLinearForm T
  set g : MvPolynomial (Fin 2) ℝ := iterSliceDeriv p
  set d₂₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 0]
  set d₁₁ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1]
  set d₀₂ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2]
  have hg₁₁ : g.coeff d₁₁ = mixedDiscriminant T := by
    rw [iterSliceDeriv_coeff]
    congr 2
    ext j
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun _ => ?_) j <;> simp [d₁₁]
  have hg_ne : g ≠ 0 := fun hg0 => hmd_pos.ne' (by rw [← hg₁₁, hg0]; simp)
  obtain ⟨hg_hom, hg_st⟩ := iterSliceDeriv_isHomogeneous_and_isHStable
    (detLinearForm_isHomogeneous T) (detLinearForm_isNonnegPoly hT_psd)
    (detLinearForm_isHStable hT_psd hT_sum_pd) hg_ne
  have hdisc := bivariate_isHStable_discriminant hg_hom hg_st
  change 4 * g.coeff d₂₀ * g.coeff d₀₂ ≤ g.coeff d₁₁ ^ 2 at hdisc
  have hTAA : Function.update T (Fin.last (m + 1)) (T (Fin.last m).castSucc) =
      Fin.snoc (Fin.snoc Q A) A := by
    rw [show T (Fin.last m).castSucc = A by simp [T], Fin.update_snoc_last]
  have hTBB : Function.update T (Fin.last m).castSucc (T (Fin.last (m + 1))) =
      Fin.snoc (Fin.snoc Q B) B := by
    rw [show T (Fin.last (m + 1)) = B by simp [T], ← Fin.snoc_update, Fin.update_snoc_last]
  have hne_i (i : Fin m) : i.castSucc.castSucc ≠ (Fin.last m).castSucc := fun h0 =>
    (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h0)
  have hg₂₀ : 2 * g.coeff d₂₀ = mixedDiscriminant (Fin.snoc (Fin.snoc Q A) A) := by
    rw [← hTAA, mixedDiscriminant_update_eq_two_mul_coeff T (Fin.castSucc_lt_last _).ne,
      iterSliceDeriv_coeff]
    congr 2
    ext j
    refine Fin.lastCases (by simp [d₂₀, (Fin.castSucc_lt_last _).ne'])
      (Fin.lastCases (by simp [d₂₀]) fun i =>
        by simp [d₂₀, (i.castSucc.castSucc_lt_last).ne, hne_i i]) j
  have hg₀₂ : 2 * g.coeff d₀₂ = mixedDiscriminant (Fin.snoc (Fin.snoc Q B) B) := by
    rw [← hTBB, mixedDiscriminant_update_eq_two_mul_coeff T (Fin.castSucc_lt_last _).ne',
      iterSliceDeriv_coeff]
    congr 2
    ext j
    refine Fin.lastCases (by simp [d₀₂])
      (Fin.lastCases (by simp [d₀₂, (Fin.castSucc_lt_last _).ne]) fun i =>
        by simp [d₀₂, (i.castSucc.castSucc_lt_last).ne, hne_i i]) j
  rw [← hg₂₀, ← hg₀₂, ← hg₁₁]
  have h4 : (2 * g.coeff d₂₀) * (2 * g.coeff d₀₂) = 4 * g.coeff d₂₀ * g.coeff d₀₂ := by ring
  linarith only [hdisc, h4]

/-- Shifting a real symmetric matrix by a large multiple of `B + ε • 1` (`B.PosSemidef`, `0 < ε`)
yields a positive definite matrix. -/
private theorem exists_add_smul_posDef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ (A + t • (B + ε • 1)).PosDef := by
  set S : ℝ := ∑ i : Fin n, ∑ k : Fin n, |A i k|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set t : ℝ := (S + 1) / ε
  have ht_pos : 0 < t := by positivity
  have hBε : (B + ε • 1).PosDef := Matrix.PosDef.posSemidef_add hB (Matrix.PosDef.one.smul hε)
  refine ⟨t, ht_pos, Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.isHermitian_iff_isSymm.mpr hA).add (hBε.smul ht_pos).isHermitian) fun v hv => ?_⟩
  have hv_sq : 0 < v ⬝ᵥ v := by
    simpa only [Matrix.one_mulVec, star_trivial] using Matrix.PosDef.one.dotProduct_mulVec_pos hv
  have hcoord : ∀ i k : Fin n, |v i| * |v k| ≤ v ⬝ᵥ v := fun i k => by
    have hle : ∀ r : Fin n, v r ^ 2 ≤ v ⬝ᵥ v := fun r => by
      simpa only [dotProduct, sq] using
        Finset.single_le_sum (f := fun x : Fin n => v x * v x)
          (fun x _ => mul_self_nonneg (v x)) (Finset.mem_univ r)
    nlinarith [hle i, hle k, sq_abs (v i), sq_abs (v k), sq_nonneg (|v i| - |v k|)]
  have hAv_ge : -(S * (v ⬝ᵥ v)) ≤ star v ⬝ᵥ (A *ᵥ v) := by
    refine neg_le_of_abs_le ?_
    rw [show S * (v ⬝ᵥ v) = ∑ i : Fin n, ∑ k : Fin n, |A i k| * (v ⬝ᵥ v) by
      simp only [S, Finset.sum_mul]]
    rw [show star v ⬝ᵥ (A *ᵥ v) = ∑ i : Fin n, ∑ k : Fin n, v i * (A i k * v k) by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul]
    calc |v i| * (|A i k| * |v k|) = |A i k| * (|v i| * |v k|) := by ring
      _ ≤ |A i k| * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left (hcoord i k) (abs_nonneg _)
  have hBε_ge : (S + 1) * (v ⬝ᵥ v) ≤ t * (star v ⬝ᵥ ((B + ε • 1) *ᵥ v)) := by
    have h1 : ε * (v ⬝ᵥ v) ≤ star v ⬝ᵥ ((B + ε • 1) *ᵥ v) := by
      have hb_nn := hB.dotProduct_mulVec_nonneg v
      simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, star_trivial, smul_eq_mul] at hb_nn ⊢
      linarith
    have hte : t * (ε * (v ⬝ᵥ v)) = (S + 1) * (v ⬝ᵥ v) := by simp only [t]; field_simp
    linarith [mul_le_mul_of_nonneg_left h1 ht_pos.le]
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

private theorem continuous_mixedDiscriminant_add_smul {n : ℕ}
    (M₀ M₁ : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun ε : ℝ => mixedDiscriminant (fun j => M₀ j + ε • M₁ j)) := by
  simp only [mixedDiscriminant_eq_sum_perm, Matrix.det_apply', Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_finsetProd _ fun _ _ =>
      continuous_const.add (continuous_id.mul continuous_const))

/-- **Alexandrov's mixed discriminant inequality** ([Alexandrov1938]; [Bapat1989]; [Gurvits2008]):
for every real symmetric (not necessarily positive semidefinite) matrix `A` and positive
semidefinite matrices `B` and `Q₀, …, Q_{m-1}`,
`D(Q, A, A) * D(Q, B, B) ≤ D(Q, A, B) ^ 2`. -/
theorem mixedDiscriminant_alexandrov_fenchel {m : ℕ}
    (Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hQ : ∀ r, (Q r).PosSemidef)
    {A B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hA : A.IsSymm) (hB : B.PosSemidef) :
    mixedDiscriminant (Fin.snoc (Fin.snoc Q A) A) *
        mixedDiscriminant (Fin.snoc (Fin.snoc Q B) B) ≤
      (mixedDiscriminant (Fin.snoc (Fin.snoc Q A) B)) ^ 2 := by
  have heps : ∀ ε : ℝ, 0 < ε →
      mixedDiscriminant (Fin.snoc (Fin.snoc (fun r => Q r + ε • 1) A) A) *
          mixedDiscriminant (Fin.snoc (Fin.snoc (fun r => Q r + ε • 1) (B + ε • 1)) (B + ε • 1)) ≤
        (mixedDiscriminant (Fin.snoc (Fin.snoc (fun r => Q r + ε • 1) A) (B + ε • 1))) ^ 2 := by
    intro ε hε
    set Qε : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := fun r => Q r + ε • 1
    set Bε : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := B + ε • 1
    have hQε : ∀ r : Fin m, (Qε r).PosDef := fun r =>
      Matrix.PosDef.posSemidef_add (hQ r) (Matrix.PosDef.one.smul hε)
    have hBε : Bε.PosDef := Matrix.PosDef.posSemidef_add hB (Matrix.PosDef.one.smul hε)
    obtain ⟨t, _, hA'_pd⟩ := exists_add_smul_posDef hA hB hε
    set A' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := A + t • Bε
    have hpd_ineq := mixedDiscriminant_alexandrov_fenchel_posDef Qε hQε hA'_pd hBε
    have hupd0 (X Y Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
        Function.update (Fin.snoc (Fin.snoc Qε X) Z : Fin (m + 2) → _) (Fin.last m).castSucc Y =
          Fin.snoc (Fin.snoc Qε Y) Z := by
      rw [← Fin.snoc_update, Fin.update_snoc_last]
    have hswap_AB : mixedDiscriminant (Fin.snoc (Fin.snoc Qε Bε) A) =
        mixedDiscriminant (Fin.snoc (Fin.snoc Qε A) Bε) := by
      rw [show Fin.snoc (Fin.snoc Qε Bε) A =
          Fin.snoc (Fin.snoc Qε A) Bε ∘ Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) from
        funext (snoc_snoc_swap_last Qε A Bε), mixedDiscriminant_perm]
    have hlin1 : mixedDiscriminant (Fin.snoc (Fin.snoc Qε A') Bε) =
        mixedDiscriminant (Fin.snoc (Fin.snoc Qε A) Bε) +
          t * mixedDiscriminant (Fin.snoc (Fin.snoc Qε Bε) Bε) := by
      have h := mixedDiscriminant_update_add_smul (Fin.snoc (Fin.snoc Qε A) Bε)
        (Fin.last m).castSucc A Bε t
      rwa [hupd0, hupd0, hupd0] at h
    have hlin2 : mixedDiscriminant (Fin.snoc (Fin.snoc Qε A') A') =
        mixedDiscriminant (Fin.snoc (Fin.snoc Qε A) A) +
          2 * t * mixedDiscriminant (Fin.snoc (Fin.snoc Qε A) Bε) +
          t ^ 2 * mixedDiscriminant (Fin.snoc (Fin.snoc Qε Bε) Bε) := by
      have h1 := mixedDiscriminant_update_add_smul (Fin.snoc (Fin.snoc Qε A) A')
        (Fin.last m).castSucc A Bε t
      have h2 := mixedDiscriminant_update_add_smul (Fin.snoc (Fin.snoc Qε A) A)
        (Fin.last (m + 1)) A Bε t
      have h3 := mixedDiscriminant_update_add_smul (Fin.snoc (Fin.snoc Qε Bε) A)
        (Fin.last (m + 1)) A Bε t
      rw [hupd0, hupd0, hupd0] at h1
      rw [Fin.update_snoc_last, Fin.update_snoc_last, Fin.update_snoc_last] at h2 h3
      rw [hswap_AB] at h3
      rw [h1, h2, h3]
      ring
    rw [hlin1, hlin2] at hpd_ineq
    nlinarith
  have hsplit : ∀ (ε : ℝ) (X₁ X₂ Y₁ Y₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ),
      (Fin.snoc (Fin.snoc (fun r => Q r + ε • 1) (X₁ + ε • Y₁)) (X₂ + ε • Y₂) :
          Fin (m + 2) → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) =
        fun j => (Fin.snoc (Fin.snoc Q X₁) X₂ : Fin (m + 2) → _) j +
          ε • (Fin.snoc (Fin.snoc (fun _ : Fin m => (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))
            Y₁) Y₂ : Fin (m + 2) → _) j :=
    fun ε X₁ X₂ Y₁ Y₂ => funext <|
      Fin.lastCases (by simp) (Fin.lastCases (by simp) fun _ => by simp)
  have hseq := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend (X₁ X₂ Y₁ Y₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
      Filter.Tendsto (fun k : ℕ =>
          mixedDiscriminant (Fin.snoc (Fin.snoc (fun r => Q r + ((1 : ℝ) / (k + 1)) • 1)
            (X₁ + ((1 : ℝ) / (k + 1)) • Y₁)) (X₂ + ((1 : ℝ) / (k + 1)) • Y₂)))
        Filter.atTop (nhds (mixedDiscriminant (Fin.snoc (Fin.snoc Q X₁) X₂))) := by
    simp_rw [hsplit]
    simpa only [Function.comp_def, zero_smul, add_zero] using
      ((continuous_mixedDiscriminant_add_smul (Fin.snoc (Fin.snoc Q X₁) X₂)
        (Fin.snoc (Fin.snoc (fun _ => 1) Y₁) Y₂)).tendsto 0).comp hseq
  have hlhs := (htend A A 0 0).mul (htend B B 1 1)
  have hrhs := (htend A B 0 1).pow 2
  simp only [smul_zero, add_zero] at hlhs hrhs
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.Eventually.of_forall fun _ => heps _ (by positivity))

/-- **Egorychev's Alexandrov–Fenchel inequality for permanents** [Egorychev1981]: for any
entrywise nonnegative first `m` columns `c`, any arbitrary signed real column `a`, and any
nonnegative column `b`, `perm(c, a, a) * perm(c, b, b) ≤ perm(c, a, b) ^ 2`. -/
theorem permanent_alexandrov_fenchel {m : ℕ}
    (c : Fin m → Fin (m + 2) → ℝ) (hc : ∀ r i, 0 ≤ c r i)
    (a : Fin (m + 2) → ℝ) {b : Fin (m + 2) → ℝ} (hb : ∀ i, 0 ≤ b i) :
    (Matrix.of fun i j =>
          (Fin.snoc (Fin.snoc c a) a : Fin (m + 2) → Fin (m + 2) → ℝ) j i).permanent *
        (Matrix.of fun i j =>
          (Fin.snoc (Fin.snoc c b) b : Fin (m + 2) → Fin (m + 2) → ℝ) j i).permanent ≤
      (Matrix.of fun i j =>
        (Fin.snoc (Fin.snoc c a) b : Fin (m + 2) → Fin (m + 2) → ℝ) j i).permanent ^ 2 := by
  set Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := fun r => Matrix.diagonal (c r)
  have hdiag_eq : ∀ x y : Fin (m + 2) → ℝ,
      (Fin.snoc (Fin.snoc Q (Matrix.diagonal x)) (Matrix.diagonal y) :
          Fin (m + 2) → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) =
        fun j => Matrix.diagonal (fun i =>
          Matrix.of (fun r s =>
            (Fin.snoc (Fin.snoc c x) y : Fin (m + 2) → Fin (m + 2) → ℝ) s r) i j) := by
    intro x y
    funext j
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun r => ?_) j <;> simp [Q]
  have haf := mixedDiscriminant_alexandrov_fenchel Q
    (fun r => Matrix.PosSemidef.diagonal (hc r))
    (Matrix.isSymm_diagonal a)
    (Matrix.PosSemidef.diagonal hb)
  rwa [hdiag_eq a a, hdiag_eq b b, hdiag_eq a b, mixedDiscriminant_diagonal,
    mixedDiscriminant_diagonal, mixedDiscriminant_diagonal] at haf

/-- **Log-concavity of two-matrix mixed discriminants:** for positive semidefinite `A, B` of size
`n × n` and `1 ≤ r`, `r + 1 ≤ n`, the two-matrix mixed discriminant sequence
`D_s := D(A^{[s]}, B^{[n - s]})` satisfies `D_{r - 1} * D_{r + 1} ≤ D_r ^ 2` (equivalently, the
pencil polynomial coefficients `[t^s] det(B + t A) = (C(n, s) / n!) * D_s` are
ultra-log-concave). -/
theorem mixedDiscriminant_pair_logConcave {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    mixedDiscriminant (fun j : Fin n => if j.val < r - 1 then A else B) *
        mixedDiscriminant (fun j : Fin n => if j.val < r + 1 then A else B) ≤
      (mixedDiscriminant (fun j : Fin n => if j.val < r then A else B)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  set Q : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    fun t => if t.val < r - 1 then A else B
  have hQ_psd : ∀ t : Fin m, (Q t).PosSemidef := fun t => by
    simp only [Q]
    split_ifs <;> assumption
  have haf := mixedDiscriminant_alexandrov_fenchel Q hQ_psd
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) hB
  have hcard_lt : ∀ {N : ℕ} (s : ℕ), s ≤ N →
      (Finset.univ.filter fun j : Fin N => j.val < s).card = s := fun {N} s hs => by
    have hfilt : (Finset.univ.filter fun j : Fin N => j.val < s) =
        Finset.univ.map (Fin.castLEEmb hs) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.isLt⟩
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsnoc : ∀ (p₀ p₁ : Bool),
      mixedDiscriminant (Fin.snoc (Fin.snoc Q (if p₀ then A else B)) (if p₁ then A else B)) =
        mixedDiscriminant (fun j : Fin (m + 2) =>
          if j.val < r - 1 + p₀.toNat + p₁.toNat then A else B) := by
    intro p₀ p₁
    let P : Fin (m + 2) → Prop :=
      fun j => j.val < r - 1 ∨ (j.val = m ∧ p₀ = true) ∨ (j.val = m + 1 ∧ p₁ = true)
    have heq : Fin.snoc (Fin.snoc Q (if p₀ then A else B)) (if p₁ then A else B) =
        fun j : Fin (m + 2) => if P j then A else B := funext <|
      Fin.lastCases (by simp [P, show ¬ m + 1 < r - 1 by omega])
        (Fin.lastCases (by simp [P, show ¬ m < r - 1 by omega]) fun i => by
          simp [P, Q, show i.val ≠ m by omega, show i.val ≠ m + 1 by omega])
    have hcardP : (Finset.univ.filter P).card = r - 1 + p₀.toNat + p₁.toNat := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hpre : ∑ i : Fin m, (if P i.castSucc.castSucc then 1 else 0) = r - 1 := by
        rw [← Finset.card_filter]
        convert hcard_lt (N := m) (r - 1) (by omega) using 2
        ext i
        simp [P, show i.val ≠ m by omega, show i.val ≠ m + 1 by omega]
      have hp0 : (if P (Fin.last m).castSucc then 1 else 0) = p₀.toNat := by
        cases p₀ <;> simp [P, show ¬ m < r - 1 by omega]
      have hp1 : (if P (Fin.last (m + 1)) then 1 else 0) = p₁.toNat := by
        cases p₁ <;> simp [P, show ¬ m + 1 < r - 1 by omega]
      rw [hpre, hp0, hp1]
    obtain ⟨τ, hτ_map⟩ := Equiv.Perm.exists_map_finset_eq
      (Finset.univ.filter fun j : Fin (m + 2) => j.val < r - 1 + p₀.toNat + p₁.toNat)
      (Finset.univ.filter P)
      ((hcard_lt _ (by cases p₀ <;> cases p₁ <;> simp <;> omega)).trans hcardP.symm)
    rw [heq, ← show (fun j : Fin (m + 2) => if P (τ j) then A else B) =
        fun j : Fin (m + 2) => if j.val < r - 1 + p₀.toNat + p₁.toNat then A else B from
      funext fun j => if_congr (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        (hτ_map ▸ Finset.mem_map' τ.toEmbedding : τ j ∈ Finset.univ.filter P ↔
          j ∈ Finset.univ.filter fun j : Fin (m + 2) => j.val < r - 1 + p₀.toNat + p₁.toNat))
        rfl rfl]
    exact (mixedDiscriminant_perm (fun j => if P j then A else B) τ).symm
  have hBB := hsnoc false false
  have hAB := hsnoc true false
  have hAA := hsnoc true true
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, add_zero,
    show r - 1 + 1 = r by omega] at hBB hAB hAA
  rw [hBB, hAB, hAA] at haf
  linarith only [haf]

end Matrix
