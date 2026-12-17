/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BranchEvaluation
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.Cartier
import Mathlib.Tactic.Ring

/-!
# Boundary matrices from the ambient Cartier rows

A matrix entry is a prime-field basis coordinate of the corresponding polynomial row.
Evaluating the test monomials on a local branch gives a common vector of traced residues.
The ambient-to-local adjunction formula and a simultaneous pole bound imply that the
matrices act on this vector by the boundary value of a regular sum. This is the conditional
matrix-action step. It does not assert that the vector is nonzero.

## Main definitions

* `testMonomial` indexes Laurent monomials with coefficients in a prime-field basis.
* `transition` is the matrix of a polynomial row in that basis.
* `transitionLinear` exhibits linearity over the prime field in the monomial coefficient.
* `residueVector` records traced residues at the branch.

## Main results

* `sum_transition_mulVec_of_adjunction` gives the matrix action under adjunction and pole bounds.
* `BranchEvaluation.adjunction_iterate` reduces iterated adjunction to the one-step law.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18,
  Lemma 18.1, matrix action][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow

open AddMonoidAlgebra
open scoped Matrix
open scoped LaurentSeries

variable {k κ ι β : Type*} [Field k] [Field κ] [Fintype ι] [DecidableEq ι] [Fintype β]
  {p : ℕ} [Algebra (ZMod p) k]
  (B : Module.Basis β (ZMod p) k)

/-- The two indices of a test are its ambient exponent and its scalar basis index. -/
abbrev Index (ι β : Type*) [Fintype ι] [DecidableEq ι] (H : ℕ) :=
  ↥(testBox (ι := ι) H) × β

/-- The ambient test monomial associated to an index. -/
@[expose] noncomputable def testMonomial {H : ℕ} (j : Index ι β H) :
    AddMonoidAlgebra k (Option ι → ℤ) :=
  single j.1.val (B j.2)

variable [ExpChar k p] [PerfectRing k p] (u : ℕ)

/-- A prime-field transition matrix, obtained directly from the ambient polynomial row. -/
@[expose] noncomputable def transition (H : ℕ) (a : k) (μ : Option ι → ℤ)
    (G : AddMonoidAlgebra k (Option ι → ℤ)) : Matrix (Index ι β H) (Index ι β H) (ZMod p) :=
  fun i j => B.repr ((row p u a (B i.2) μ i.1.val G).coeff j.1.val) j.2

/-- For fixed exponents the transition matrix depends linearly on the coefficient. -/
@[expose] noncomputable def transitionLinear (H : ℕ) (μ : Option ι → ℤ)
    (G : AddMonoidAlgebra k (Option ι → ℤ)) :
    k →ₗ[ZMod p] Matrix (Index ι β H) (Index ι β H) (ZMod p) where
  toFun a := transition B u H a μ G
  map_add' a b := by
    ext i j
    simp only [transition, Matrix.add_apply, coeff_row, add_mul, map_add, add_apply]
  map_smul' c a := by
    ext i j
    simp only [transition, Matrix.smul_apply, coeff_row, smul_mul_assoc, map_smul,
      smul_apply]
    rfl

omit [Fintype β] in
/-- A nonnegative integer path count weights the unit-coefficient transition by that count. -/
theorem transition_natCast (H : ℕ) (N : ℕ) (μ : Option ι → ℤ)
    (G : AddMonoidAlgebra k (Option ι → ℤ)) :
    transition B u H (N : k) μ G = (N : ZMod p) • transition B u H 1 μ G := by
  have h := map_natCast_smul (transitionLinear B u H μ G) (ZMod p) (ZMod p) N (1 : k)
  change transitionLinear B u H μ G (N : k) = (N : ZMod p) • transitionLinear B u H μ G 1
  simpa only [Algebra.smul_def (N : ZMod p) (1 : k), map_natCast, mul_one] using h

omit [ExpChar k p] [PerfectRing k p] in
/-- A polynomial supported in the box is the sum over the test indices of its prime-field
coordinates times the corresponding test monomial. -/
theorem sum_coordinates_testMonomial {H : ℕ} (V : AddMonoidAlgebra k (Option ι → ℤ))
    (hV : V.coeff.support ⊆ testBox H) :
    ∑ j : Index ι β H, B.repr (V.coeff j.1.val) j.2 • testMonomial B j = V := by
  classical
  have expand (n : Option ι → ℤ) :
      ∑ j, single n (B.repr (V.coeff n) j • B j) = single n (V.coeff n) := by
    change ∑ j, (singleAddHom n) (B.repr (V.coeff n) j • B j) = _
    rw [← map_sum, B.sum_repr]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [testMonomial, smul_single]
  simp_rw [expand]
  rw [Finset.sum_coe_sort _ (fun n => single n (V.coeff n))]
  exact (Finsupp.sum_of_support_subset _ hV _ (by simp)).symm.trans (sum_coeff_single V)

/-- Each polynomial row expands as a sum of its computed matrix entries times test monomials. -/
private theorem sum_transition_testMonomial (a : k) (μ : Option ι → ℤ)
    (G : AddMonoidAlgebra k (Option ι → ℤ)) (S L : ℕ)
    (hq : 2 ≤ p ^ u) (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S)
    (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ L) (i : Index ι β (4 * (L + S + 2))) :
    ∑ j, transition B u _ a μ G i j • testMonomial B j = row p u a (B i.2) μ i.1.val G := by
  apply sum_coordinates_testMonomial
  exact fun n hn => mem_testBox.mpr (row_support_inBox p u a (B i.2) μ i.1.val G S L hq hG hμ
    (mem_testBox.mp i.1.property) n hn)

variable [Algebra (ZMod p) κ] [ExpChar κ p] [PerfectRing κ p]

/-- The traced residues of the actual basis tests on a branch with differential `η₀`. -/
@[expose] noncomputable def residueVector {H : ℕ}
    (ev : AddMonoidAlgebra k (Option ι → ℤ) →+ κ⸨X⸩) (η₀ : κ⸨X⸩)
    (j : Index ι β H) : ZMod p :=
  LaurentSeries.tracedResidue p (ev (testMonomial B j) * η₀)

/-- Assuming the branch adjunction formula and its pole bound, the constructed ambient
matrices act on the evaluated residue vector by the boundary value of the total sum. -/
theorem sum_transition_mulVec_of_adjunction {α : Type*} (s : Finset α)
    (a : α → k) (μ : α → Option ι → ℤ) (G : AddMonoidAlgebra k (Option ι → ℤ)) (S L : ℕ)
    (e : BranchEvaluation k κ⸨X⸩ ι) (η₀ : κ⸨X⸩) (z : ZMod p)
    (hq : 2 ≤ p ^ u) (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S)
    (hμ : ∀ c ∈ s, ∀ i, 0 ≤ μ c i ∧ μ c i ≤ L)
    (hadj : ∀ P, Ordinary P → e.evaluate (extract p u (P * G ^ (p ^ u - 1))) * η₀ =
      LaurentSeries.cartier p u (e.evaluate P * η₀))
    (hpole : ∀ i : Index ι β (4 * (L + S + 2)),
      -(p ^ u : ℕ) ≤ (e.evaluate (testMonomial B i) * η₀).order)
    (hboundary : (1 : WithTop ℤ) ≤
      ((∑ c ∈ s, e.evaluate (single (μ c) (a c))) -
        HahnSeries.C (algebraMap (ZMod p) κ z)).orderTop) :
    (∑ c ∈ s, transition B u (4 * (L + S + 2)) (a c) (μ c) G) *ᵥ
      residueVector B e.evaluate η₀ = z • residueVector B e.evaluate η₀ := by
  refine LaurentSeries.mulVec_tracedResidue p u _ _ (fun i =>
    e.evaluate (testMonomial B i) * η₀) z ?_ hboundary hpole
  intro i
  simp only [Matrix.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  calc
    _ = e.evaluate (∑ j, transition B u _ (a c) (μ c) G i j • testMonomial B j) * η₀ := by
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective (transition B u _ (a c) (μ c) G i j)
      rw [← hn, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, smul_mul_assoc]
    _ = e.evaluate (row p u (a c) (B i.2) (μ c) i.1.val G) * η₀ := by
      rw [sum_transition_testMonomial B u _ _ _ S L hq hG (hμ c hc)]
    _ = _ := by
      have ht := ordinary_single (B i.2) (mem_testBox.mp i.1.property).1
      have ho : Ordinary G := fun m hm j => (hG m hm (some j)).1
      rw [row, e.evaluate_mul _ _ (ordinary_single _ (fun j => (hμ c hc (some j)).1))
        ((ht.mul (ho.pow _)).extract u), mul_assoc, hadj _ ht]
      rfl

omit [DecidableEq ι] [Algebra (ZMod p) k] [Algebra (ZMod p) κ] in
/-- One-step branch adjunction for ordinary polynomials implies the entire family of
Frobenius-power identities used by the transition matrices. -/
theorem BranchEvaluation.adjunction_iterate (e : BranchEvaluation k κ⸨X⸩ ι)
    (G : AddMonoidAlgebra k (Option ι → ℤ)) (hG : Ordinary G) (η : κ⸨X⸩)
    (h : ∀ F, Ordinary F → e.evaluate (extract p 1 (F * G ^ (p - 1))) * η =
      LaurentSeries.cartier p 1 (e.evaluate F * η)) (F : AddMonoidAlgebra k (Option ι → ℤ))
    (hF : Ordinary F) : e.evaluate (extract p u (F * G ^ (p ^ u - 1))) * η =
      LaurentSeries.cartier p u (e.evaluate F * η) := by
  induction u generalizing F with
  | zero =>
    have hzero : extract p 0 F = F := by
      ext m
      have hm : readExponent 1 m = m := by funext i; simp [readExponent]
      simp [hm]
    simp only [pow_zero, Nat.sub_self, mul_one, hzero, LaurentSeries.cartier_zero_apply]
  | succ u ih =>
    have hp := expChar_pos k p
    have hq := pow_pos hp u
    have hpow : p ^ (u + 1) - 1 = (p ^ u - 1) * p + (p - 1) := by
      rw [pow_succ]
      have he := Nat.sub_add_cancel (show 1 ≤ p ^ u by omega)
      have := congrArg (· * p) he
      simp only [add_mul, one_mul] at this
      omega
    let D := G ^ (p ^ u - 1)
    let V := F * G ^ (p - 1)
    have hv : Ordinary V := hF.mul (hG.pow _)
    rw [hpow, pow_add, pow_mul, show F * ((G ^ (p ^ u - 1)) ^ p * G ^ (p - 1)) =
      D ^ p * V by dsimp [D, V]; ring, extract_succ]
    have he := extract_pow_mul p 1 D V
    rw [pow_one] at he
    rw [he, mul_comm D, show D = G ^ (p ^ u - 1) from rfl, ih _ (hv.extract 1),
      LaurentSeries.cartier_succ, ← h F hF]

end Cslib.CartierRow
