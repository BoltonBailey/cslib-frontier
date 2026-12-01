/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Arithmetic.TwoCutCoherence.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Second-Derivative Transfer and Completeness for Quintic Forms

This module develops constant-coefficient directional derivatives on multivariate polynomials, the
three-group Leibniz identity and slice-rank transfer bound `C_1(∂_u^2 H) ≤ 3 r` for width-`r`
quintic two-cut representations, quadratic evaluation duality over infinite fields, and the exact
second-derivative completeness inequality `C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2` over
characteristic-zero fields. These second-derivative transfer and completeness bounds are
original to this formalization for homogeneous quintics over characteristic-zero fields.

## Main definitions

* `Cslib.Circuits.Arithmetic.dirDeriv`,
  `Cslib.Circuits.Arithmetic.dirDerivSq`: first- and second-order
  constant-coefficient directional derivatives.
* `Cslib.Circuits.Arithmetic.secondDerivSliceMax`: maximal second-derivative
  slice rank `Δ_2(f) = sup_u C_1(∂_u^2 f)` for quintic forms.
* `Cslib.Circuits.Arithmetic.quadEvalDual`: point-evaluation dual functional on
  a subspace of homogeneous quadrics.

## Main results

* `Cslib.Circuits.Arithmetic.three_group_leibniz_identity` &
  `Cslib.Circuits.Arithmetic.oneCutComplexity_dirDerivSq_le_three_mul`:
  three-group Leibniz identity and slice-rank transfer `C_1(∂_u^2 H) ≤ 3 r`.
* `Cslib.Circuits.Arithmetic.secondDerivSliceMax_le_three_mul_twoCutComplexity`
  (lower bound `Δ_2(f) ≤ 3 C_{1,3}(f)`).
* `Cslib.Circuits.Arithmetic.span_quadEvalDual_eq_top`: quadratic point
  evaluations span the dual of every finite-dimensional subspace of quadrics over an infinite
  field.
* `Cslib.Circuits.Arithmetic.twoCutComplexity_le_completeness_bound`:
  exact completeness upper bound `C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2` over any
  characteristic-zero field.
-/

public section

noncomputable section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open scoped BigOperators

/-! ### Directional derivatives, three-group Leibniz transfer, and completeness -/

section SecondDerivativeTheory

section DerivBasics

variable {σ F : Type*} [CommSemiring F]

/-- The constant-coefficient directional derivative `∂_u` along `u : σ → F`. -/
def dirDeriv (u : σ → F) : Derivation F (MvPolynomial σ F) (MvPolynomial σ F) :=
  MvPolynomial.mkDerivation F fun i ↦ C (u i)

@[simp]
theorem dirDeriv_X (u : σ → F) (i : σ) : dirDeriv u (X i) = C (u i) :=
  MvPolynomial.mkDerivation_X _ _ _

/-- `dirDeriv u` vanishes on constant polynomials. -/
theorem dirDeriv_C (u : σ → F) (a : F) : dirDeriv u (C a) = 0 :=
  Derivation.map_algebraMap (dirDeriv u) a

private lemma dirDeriv_eq_sum_vars (u : σ → F) (g : MvPolynomial σ F) :
    dirDeriv u g = ∑ i ∈ g.vars, C (u i) * pderiv i g := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, hp, hq]
    have h1 : ∑ i ∈ p.vars, C (u i) * pderiv i p =
        ∑ i ∈ (p + q).vars ∪ p.vars ∪ q.vars, C (u i) * pderiv i p := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hi))
        fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    have h2 : ∑ i ∈ q.vars, C (u i) * pderiv i q =
        ∑ i ∈ (p + q).vars ∪ p.vars ∪ q.vars, C (u i) * pderiv i q := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_union_right _ hi) fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    have h3 : ∑ i ∈ (p + q).vars, C (u i) * pderiv i (p + q) =
        ∑ i ∈ (p + q).vars ∪ p.vars ∪ q.vars, C (u i) * pderiv i (p + q) := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hi))
        fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, mul_add]
  | mul_X p j hp =>
    rw [Derivation.leibniz, dirDeriv_X, hp]
    have h1 : ∑ i ∈ p.vars, C (u i) * pderiv i p =
        ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * pderiv i p := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))
        fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    have h2 : ∑ i ∈ (p * X j).vars, C (u i) * pderiv i (p * X j) =
        ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * pderiv i (p * X j) := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hi))
        fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    rw [h1, h2]
    have hsplit : ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * pderiv i (p * X j) =
        (∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * pderiv i p) * X j +
          ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * (p * pderiv i (X j)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pderiv_mul]
      ring
    rw [hsplit]
    have hsingle : ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * (p * pderiv i (X j)) =
        p • C (u j) := by
      rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self, mul_one, smul_eq_mul, mul_comm]
      · intro i _ hij
        rw [pderiv_X_of_ne (Ne.symm hij), mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_insert_self j _) hj
    rw [hsingle]
    simp [smul_eq_mul, mul_comm, add_comm]

/-- `dirDeriv u` decreases homogeneity degree by `1`. -/
theorem isHomogeneous_dirDeriv {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (u : σ → F) :
    (dirDeriv u f).IsHomogeneous (d - 1) := by
  classical
  rw [dirDeriv_eq_sum_vars]
  exact IsHomogeneous.sum _ _ (d - 1) fun i _ ↦ (hf.pderiv).C_mul (u i)

/-- The square directional derivative `∂_u^2 f`. -/
def dirDerivSq (u : σ → F) (f : MvPolynomial σ F) : MvPolynomial σ F :=
  dirDeriv u (dirDeriv u f)

/-- Unfolding of `dirDerivSq` as the iterated directional derivative `∂_u (∂_u f)`. -/
theorem dirDerivSq_apply (u : σ → F) (f : MvPolynomial σ F) :
    dirDerivSq u f = dirDeriv u (dirDeriv u f) := by
  rfl

/-- `dirDerivSq u` decreases homogeneity degree by `2`. -/
theorem isHomogeneous_dirDerivSq {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (u : σ → F) :
    (dirDerivSq u f).IsHomogeneous (d - 2) := by
  simpa [dirDerivSq_apply, Nat.sub_sub] using isHomogeneous_dirDeriv (isHomogeneous_dirDeriv hf u) u

/-- `dirDerivSq u` vanishes on any homogeneous linear form. -/
theorem dirDerivSq_of_isHomogeneous_one {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 1) (u : σ → F) :
    dirDerivSq u f = 0 := by
  have h0 : (dirDeriv u f).IsHomogeneous 0 := isHomogeneous_dirDeriv hf u
  have htd : (dirDeriv u f).totalDegree = 0 := by
    rw [MvPolynomial.totalDegree_zero_iff_isHomogeneous]; exact h0
  rw [dirDerivSq_apply, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd, dirDeriv_C]

/-- Second-order Leibniz rule for `dirDerivSq`. -/
theorem dirDerivSq_mul (u : σ → F) (f g : MvPolynomial σ F) :
    dirDerivSq u (f * g) =
      dirDerivSq u f * g + 2 * (dirDeriv u f * dirDeriv u g) + f * dirDerivSq u g := by
  simp only [dirDerivSq_apply, Derivation.leibniz, map_add, smul_eq_mul]
  ring

/-- `dirDerivSq u` commutes with finite sums. -/
theorem dirDerivSq_sum {ι : Type*} (u : σ → F) (s : Finset ι) (f : ι → MvPolynomial σ F) :
    dirDerivSq u (∑ i ∈ s, f i) = ∑ i ∈ s, dirDerivSq u (f i) := by
  simp [dirDerivSq_apply, map_sum]

/-- For a homogeneous quadratic form `Q`, `∂_u^2 Q = 2 * C (eval u Q)`. -/
theorem dirDerivSq_quadratic_eq_two_mul_eval {Q : MvPolynomial σ F}
    (hQ : Q.IsHomogeneous 2) (u : σ → F) :
    dirDerivSq u Q = C (2 * eval u Q) := by
  classical
  rw [Q.as_sum, dirDerivSq_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m.degree = 2 := by
    rw [Finsupp.degree_apply]; exact (hQ.degree_eq_sum_deg_support hm).symm
  obtain ⟨m₁, hm₁le, hd1⟩ := Finsupp.exists_le_degree_eq m 1 (by omega)
  obtain ⟨m₂, hm12⟩ := le_iff_exists_add.mp hm₁le
  have hd2 : m₂.degree = 1 := by
    have := congrArg Finsupp.degree hm12
    rw [map_add, hd1, hdeg] at this
    omega
  obtain ⟨i, rfl⟩ := Finsupp.range_single_one.ge hd1
  obtain ⟨j, rfl⟩ := Finsupp.range_single_one.ge hd2
  have hmon : monomial m (Q.coeff m) = C (Q.coeff m) * (X i * X j) := by
    rw [hm12, X, X, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one]
  rw [hmon, dirDerivSq_apply, Derivation.leibniz, dirDeriv_C, smul_zero, add_zero]
  simp only [smul_eq_mul, Derivation.leibniz, dirDeriv_X, dirDeriv_C, map_add, map_mul,
    mul_zero, add_zero, zero_add, eval_C, eval_X, map_ofNat]
  ring

/-- The maximal second-derivative slice rank `Δ_2(f) = sup_{u : σ → F} C_1(∂_u^2 f)` for a quintic
form `f`. -/
def secondDerivSliceMax (f : MvPolynomial σ F) : ℕ :=
  sSup (Set.range fun u : σ → F ↦ oneCutComplexity 1 3 (dirDerivSq u f))

/-- For every direction `u`, `C_1(∂_u^2 f) ≤ Δ_2(f)` when `σ` is finite. -/
theorem oneCutComplexity_dirDerivSq_le_secondDerivSliceMax [Finite σ] {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 5) (u : σ → F) :
    oneCutComplexity 1 3 (dirDerivSq u f) ≤ secondDerivSliceMax f := by
  have := Fintype.ofFinite σ
  refine le_csSup ⟨Fintype.card σ, ?_⟩ ⟨u, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact oneCutComplexity_one_le_card (isHomogeneous_dirDerivSq hf v) (by omega)

/-- `Δ_2(f) ≤ B` iff `C_1(∂_u^2 f) ≤ B` for every direction `u`. -/
theorem secondDerivSliceMax_le_iff [Finite σ] {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 5) {B : ℕ} :
    secondDerivSliceMax f ≤ B ↔ ∀ u : σ → F, oneCutComplexity 1 3 (dirDerivSq u f) ≤ B := by
  constructor
  · intro h u
    exact (oneCutComplexity_dirDerivSq_le_secondDerivSliceMax hf u).trans h
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact h u

end DerivBasics

/-- Three-group Leibniz identity for a quintic two-cut representation
`H = ∑ i, ∑ j, p i * m i j * q j`. -/
theorem three_group_leibniz_identity {σ F : Type*} [CommSemiring F] {r : ℕ}
    (u : σ → F)
    (p : Fin r → MvPolynomial σ F)
    (m : Fin r → Fin r → MvPolynomial σ F)
    (q : Fin r → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous 1) :
    dirDerivSq u (∑ i, ∑ j, p i * m i j * q j) =
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) * q j)
      + (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
          dirDeriv u (q j))
      + (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) := by
  have hterm : ∀ i j : Fin r,
      dirDerivSq u (p i * m i j * q j) =
        (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j)) * q j +
        (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)) * dirDeriv u (q j) +
        p i * (m i j * dirDerivSq u (q j)) := by
    intro i j
    rw [dirDerivSq_mul, dirDerivSq_mul, Derivation.leibniz,
      dirDerivSq_of_isHomogeneous_one (hp i) u]
    ring
  calc
    dirDerivSq u (∑ i, ∑ j, p i * m i j * q j)
      = ∑ i, ∑ j, dirDerivSq u (p i * m i j * q j) := by simp_rw [dirDerivSq_sum]
    _ = ∑ i, ∑ j,
          ((2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j)) * q j +
           (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)) * dirDeriv u (q j) +
           p i * (m i j * dirDerivSq u (q j))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = (∑ i, ∑ j,
            (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j)) * q j) +
        (∑ i, ∑ j,
            (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)) * dirDeriv u (q j)) +
        (∑ i, ∑ j, p i * (m i j * dirDerivSq u (q j))) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) *
            q j) +
        (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
            dirDeriv u (q j)) +
        (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) := by
          congr 1
          · congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
          · refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm

/-- Every width-`r` two-cut representation of a quintic `H` at cuts `(1, 3)` satisfies
`C_1(∂_u^2 H) ≤ 3 r` for every direction `u`. -/
theorem oneCutComplexity_dirDerivSq_le_three_mul {σ F : Type*} [CommSemiring F]
    {H : MvPolynomial σ F} {r : ℕ} (u : σ → F) (hH : HasTwoCutWidth 1 3 5 H r) :
    oneCutComplexity 1 3 (dirDerivSq u H) ≤ 3 * r := by
  rw [hasTwoCutWidth_iff] at hH
  rcases hH with ⟨p, m, q, hp, hm, hq, rfl⟩
  rw [three_group_leibniz_identity u p m q hp]
  have h2c : (2 : MvPolynomial σ F).IsHomogeneous 0 := by
    rw [← map_ofNat C 2]
    exact isHomogeneous_C σ (2 : F)
  have h1 : HasOneCutWidth 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) *
        q j) r := by
    rw [hasOneCutWidth_iff]
    refine ⟨fun j ↦ ∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) +
        p i * dirDerivSq u (m i j)), q, ?_, hq, rfl⟩
    intro j
    refine IsHomogeneous.sum _ _ 1 fun i _ ↦ ?_
    have ht1 : (2 * dirDeriv u (p i) * dirDeriv u (m i j)).IsHomogeneous 1 := by
      simpa using
        (h2c.mul (isHomogeneous_dirDeriv (hp i) u)).mul (isHomogeneous_dirDeriv (hm i j) u)
    have ht2 : (p i * dirDerivSq u (m i j)).IsHomogeneous 1 := by
      simpa using (hp i).mul (isHomogeneous_dirDerivSq (hm i j) u)
    exact ht1.add ht2
  have h2 : HasOneCutWidth 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
        dirDeriv u (q j)) r := by
    rw [hasOneCutWidth_iff]
    refine ⟨fun j ↦ dirDeriv u (q j),
      fun j ↦ ∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)),
      fun j ↦ isHomogeneous_dirDeriv (hq j) u, ?_,
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩
    intro j
    refine IsHomogeneous.sum _ _ 2 fun i _ ↦ ?_
    have ht1 : (2 * dirDeriv u (p i) * m i j).IsHomogeneous 2 := by
      simpa using (h2c.mul (isHomogeneous_dirDeriv (hp i) u)).mul (hm i j)
    have ht2 : (2 * p i * dirDeriv u (m i j)).IsHomogeneous 2 := by
      simpa using (h2c.mul (hp i)).mul (isHomogeneous_dirDeriv (hm i j) u)
    exact ht1.add ht2
  have h3 : HasOneCutWidth 1 3 (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) r := by
    rw [hasOneCutWidth_iff]
    refine ⟨p, fun i ↦ ∑ j, m i j * dirDerivSq u (q j), hp, ?_, rfl⟩
    intro i
    refine IsHomogeneous.sum _ _ 2 fun j _ ↦ ?_
    simpa using (hm i j).mul (isHomogeneous_dirDerivSq (hq j) u)
  have htot := oneCutComplexity_le ((h1.add h2).add h3)
  omega

/-- Lower bound `Δ_2(f) ≤ 3 C_{1,3}(f)` for every quintic form `f` over a finite variable set. -/
theorem secondDerivSliceMax_le_three_mul_twoCutComplexity {σ F : Type*} [Finite σ] [CommSemiring F]
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous 5) :
    secondDerivSliceMax f ≤ 3 * twoCutComplexity 1 3 5 f := by
  rw [secondDerivSliceMax_le_iff hf]
  intro u
  exact oneCutComplexity_dirDerivSq_le_three_mul u
    (hasTwoCutWidth_twoCutComplexity hf (by omega) (by omega))

/-- Point evaluation functional `e_u : W →ₗ[F] F`, `e_u(Q) = Q(u)`, on a subspace `W ≤ R_2` of
homogeneous quadrics. -/
def quadEvalDual {σ F : Type*} [CommSemiring F]
    (W : Submodule F (MvPolynomial.homogeneousSubmodule σ F 2)) (u : σ → F) :
    Module.Dual F W where
  toFun Q := MvPolynomial.eval u Q.val.val
  map_add' Q₁ Q₂ := by simp
  map_smul' c Q := by simp

/-- Evaluation formula for `quadEvalDual`. -/
@[simp]
theorem quadEvalDual_apply {σ F : Type*} [CommSemiring F]
    (W : Submodule F (MvPolynomial.homogeneousSubmodule σ F 2)) (u : σ → F) (Q : W) :
    quadEvalDual W u Q = MvPolynomial.eval u Q.val.val := by
  rfl

/-- Over an infinite field, quadratic point evaluations span the dual `W^*` of every
finite-dimensional subspace `W ≤ R_2`. -/
theorem span_quadEvalDual_eq_top {σ F : Type*} [Field F] [Infinite F]
    (W : Submodule F (MvPolynomial.homogeneousSubmodule σ F 2)) [FiniteDimensional F W] :
    Submodule.span F (Set.range (quadEvalDual W)) = ⊤ := by
  have := Module.Free.of_basis (Module.Basis.ofVectorSpace F W)
  by_contra hne
  obtain ⟨Φ, hΦ_ne, hΦ_ker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
  let Q : W := (Module.evalEquiv F W).symm Φ
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hΦ_ne
    have h1 := congrArg (Module.evalEquiv F W) h0
    simpa [Q] using h1
  have hQ_eval : ∀ u : σ → F, MvPolynomial.eval u Q.val.val = 0 := by
    intro u
    have hmem : quadEvalDual W u ∈ Submodule.span F (Set.range (quadEvalDual W)) :=
      Submodule.subset_span ⟨u, rfl⟩
    have h0 : Φ (quadEvalDual W u) = 0 := by
      have hm : Φ (quadEvalDual W u) ∈
          Submodule.map Φ (Submodule.span F (Set.range (quadEvalDual W))) :=
        Submodule.mem_map_of_mem hmem
      rw [hΦ_ker] at hm
      exact hm
    have hev : (Module.evalEquiv F W Q) (quadEvalDual W u) = quadEvalDual W u Q := rfl
    rw [show Module.evalEquiv F W Q = Φ from (Module.evalEquiv F W).apply_symm_apply Φ] at hev
    simpa using hev.symm.trans h0
  have hQ0 : Q.val.val = 0 := MvPolynomial.funext fun u ↦ by rw [hQ_eval u, map_zero]
  exact hQ_ne (Subtype.ext (Subtype.ext hQ0))

/-- Second-derivative completeness upper bound for quintic forms over a characteristic-zero field:
`C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2`. -/
theorem twoCutComplexity_le_completeness_bound {σ F : Type*} [Finite σ] [Field F] [CharZero F]
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous 5) :
    twoCutComplexity 1 3 5 f ≤
      oneCutComplexity 3 5 f * secondDerivSliceMax f + 2 * (oneCutComplexity 3 5 f) ^ 2 := by
  classical
  have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F 2)
  set t := oneCutComplexity 3 5 f
  have hsym : oneCutComplexity 2 5 f = t := oneCutComplexity_symm (by omega)
  have hw2 : HasOneCutWidth 2 5 f t := by
    rw [← hsym]
    exact hasOneCutWidth_oneCutComplexity hf (by omega)
  obtain ⟨W, hWdim, hfW⟩ := hasOneCutWidth_iff_exists_subspace.mp hw2
  have := Module.Finite.of_injective W.subtype Subtype.val_injective
  have := Module.Free.of_basis (Module.Basis.ofVectorSpace F W)
  set s := Module.finrank F W
  have hspan := span_quadEvalDual_eq_top W
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent F (Set.range (quadEvalDual W))
  have hS_top : Submodule.span F S = ⊤ := hS_span.trans hspan
  let bS : Module.Basis S F (Module.Dual F W) :=
    Module.Basis.mk hS_li (by simpa [Subtype.range_coe_subtype] using hS_top.ge)
  have : Finite S := (IsNoetherian.finite_basis_index bS).to_subtype
  have : Fintype S := Fintype.ofFinite S
  have hcard_S : Fintype.card S = s := by
    have h1 := Module.finrank_eq_card_basis bS
    have h2 : Module.finrank F (Module.Dual F W) = Module.finrank F W :=
      (Module.Free.chooseBasis F W).toDualEquiv.symm.finrank_eq
    rw [h2] at h1
    exact h1.symm
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq hcard_S).symm
  choose u hu using fun j : Fin s ↦ hS_sub (eS j).property
  have h2ne : (2 : F) ≠ 0 := by norm_num
  let bDual0 : Module.Basis (Fin s) F (Module.Dual F W) := bS.reindex eS.symm
  have hbDual0_apply : ∀ j : Fin s, bDual0 j = quadEvalDual W (u j) := by
    intro j
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]
    exact (hu j).symm
  let bDual : Module.Basis (Fin s) F (Module.Dual F W) :=
    bDual0.unitsSMul (fun _ ↦ Units.mk0 (2 : F) h2ne)
  have hbDual_apply : ∀ (j : Fin s) (Q : W), bDual j Q = 2 * MvPolynomial.eval (u j) Q.val.val := by
    intro j Q
    simp [bDual, Module.Basis.unitsSMul_apply, hbDual0_apply]
  let bQ : Module.Basis (Fin s) F W := bDual.dualBasis.map (Module.evalEquiv F W).symm
  have hbQ_orth : ∀ i j : Fin s,
      dirDerivSq (u j) (bQ i).val.val = if i = j then 1 else 0 := by
    intro i j
    rw [dirDerivSq_quadratic_eq_two_mul_eval (bQ i).val.property (u j)]
    have hev : bDual j (bQ i) = if i = j then 1 else 0 := by
      have hmap : (Module.evalEquiv F W) (bQ i) = bDual.dualBasis i := by simp [bQ]
      have hval : bDual j (bQ i) = bDual.dualBasis i (bDual j) := by rw [← hmap]; rfl
      rw [hval, Module.Basis.dualBasis_apply_self]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hbDual_apply] at hev
    rw [hev]
    split_ifs <;> simp
  have hex_G : ∃ G : Fin s → MvPolynomial σ F,
      (∀ i, (G i).IsHomogeneous 3) ∧ f = ∑ i : Fin s, G i * (bQ i).val.val := by
    refine Submodule.span_induction (p := fun x _ ↦
        ∃ G : Fin s → MvPolynomial σ F,
          (∀ i, (G i).IsHomogeneous 3) ∧ x = ∑ i : Fin s, G i * (bQ i).val.val)
      ?_ ?_ ?_ ?_ (by rwa [oneCutEndpointSpan_eq_span] at hfW)
    · rintro _ ⟨q, hqW, g, rfl⟩
      let c := bQ.repr ⟨q, hqW⟩
      refine ⟨fun i ↦ C (c i) * g.val, fun i ↦ by
        simpa using (isHomogeneous_C σ (c i)).mul g.property, ?_⟩
      have hq_eq : q.val = ∑ i : Fin s, C (c i) * (bQ i).val.val := by
        have hsum := congrArg
          (fun w : W ↦ ((MvPolynomial.homogeneousSubmodule σ F 2).subtype.comp W.subtype) w)
          (bQ.sum_repr ⟨q, hqW⟩).symm
        simp only [map_sum, map_smul, LinearMap.comp_apply, Submodule.coe_subtype,
          smul_eq_C_mul] at hsum
        exact hsum
      rw [hq_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · exact ⟨fun _ ↦ 0, fun _ ↦ isHomogeneous_zero σ F 3, by simp⟩
    · rintro x y _ _ ⟨Gx, hGx, rfl⟩ ⟨Gy, hGy, rfl⟩
      refine ⟨fun i ↦ Gx i + Gy i, fun i ↦ (hGx i).add (hGy i), ?_⟩
      simp [add_mul, Finset.sum_add_distrib]
    · rintro a x _ ⟨Gx, hGx, rfl⟩
      refine ⟨fun i ↦ a • Gx i,
        fun i ↦ by dsimp only; rw [← MvPolynomial.C_mul']; exact (hGx i).C_mul a, ?_⟩
      simp [Finset.smul_sum]
  obtain ⟨G, hG, hfeq⟩ := hex_G
  have hG_bound : ∀ j : Fin s, oneCutComplexity 1 3 (G j) ≤ secondDerivSliceMax f + 2 * s := by
    intro j
    have hisol : dirDerivSq (u j) f =
        G j +
        ∑ i : Fin s, (2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).val.val +
          dirDerivSq (u j) (G i) * (bQ i).val.val) := by
      rw [hfeq, dirDerivSq_sum]
      calc
        ∑ i : Fin s, dirDerivSq (u j) (G i * (bQ i).val.val)
          = ∑ i : Fin s,
              (G i * (if i = j then 1 else 0) +
                (2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).val.val +
                  dirDerivSq (u j) (G i) * (bQ i).val.val)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [dirDerivSq_mul, hbQ_orth i j]
              ring
        _ = (∑ i : Fin s, G i * (if i = j then 1 else 0)) +
            ∑ i : Fin s, (2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).val.val +
              dirDerivSq (u j) (G i) * (bQ i).val.val) := Finset.sum_add_distrib
        _ = G j + ∑ i : Fin s, (2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).val.val +
              dirDerivSq (u j) (G i) * (bQ i).val.val) := by
              congr 1
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [hij]
              · intro h; exact absurd (Finset.mem_univ j) h
    have hGj_eq : G j =
        dirDerivSq (u j) f +
        (∑ i : Fin s, ((-2 : MvPolynomial σ F) * dirDeriv (u j) (bQ i).val.val) *
            dirDeriv (u j) (G i)) +
        (∑ i : Fin s, (-dirDerivSq (u j) (G i)) * (bQ i).val.val) := by
      rw [hisol]
      simp only [Finset.sum_add_distrib]
      have hneg1 : ∑ i : Fin s,
            ((-2 : MvPolynomial σ F) * dirDeriv (u j) (bQ i).val.val) * dirDeriv (u j) (G i) =
          -∑ i : Fin s, 2 * dirDeriv (u j) (G i) * dirDeriv (u j) (bQ i).val.val := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hneg2 : ∑ i : Fin s, (-dirDerivSq (u j) (G i)) * (bQ i).val.val =
          -∑ i : Fin s, dirDerivSq (u j) (G i) * (bQ i).val.val := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hneg1, hneg2]
      ring
    have hw_err1 : HasOneCutWidth 1 3
        (∑ i : Fin s, ((-2 : MvPolynomial σ F) * dirDeriv (u j) (bQ i).val.val) *
            dirDeriv (u j) (G i)) s := by
      rw [hasOneCutWidth_iff]
      refine ⟨fun i ↦ (-2 : MvPolynomial σ F) * dirDeriv (u j) (bQ i).val.val,
        fun i ↦ dirDeriv (u j) (G i), ?_, fun i ↦ isHomogeneous_dirDeriv (hG i) (u j), rfl⟩
      intro i
      have hneg2 : (-2 : MvPolynomial σ F).IsHomogeneous 0 := by
        rw [show (-2 : MvPolynomial σ F) = C (-2 : F) by rw [map_neg, map_ofNat]]
        exact isHomogeneous_C σ (-2 : F)
      simpa using hneg2.mul (isHomogeneous_dirDeriv (bQ i).val.property (u j))
    have hw_err2 : HasOneCutWidth 1 3
        (∑ i : Fin s, (-dirDerivSq (u j) (G i)) * (bQ i).val.val) s := by
      rw [hasOneCutWidth_iff]
      refine ⟨fun i ↦ -dirDerivSq (u j) (G i), fun i ↦ (bQ i).val.val, ?_, fun i ↦
        (bQ i).val.property, rfl⟩
      intro i
      dsimp only; rw [← neg_one_smul F, ← MvPolynomial.C_mul']
      exact (isHomogeneous_dirDerivSq (hG i) (u j)).C_mul (-1 : F)
    have hw_main : HasOneCutWidth 1 3 (dirDerivSq (u j) f) (secondDerivSliceMax f) :=
      (hasOneCutWidth_oneCutComplexity (isHomogeneous_dirDerivSq hf (u j)) (by omega)).mono
        (oneCutComplexity_dirDerivSq_le_secondDerivSliceMax hf (u j))
    rw [hGj_eq]
    have htot := oneCutComplexity_le ((hw_main.add hw_err1).add hw_err2)
    omega
  obtain ⟨sj, hsj_eq⟩ : ∃ sj : Fin s → ℕ, ∀ j, sj j = oneCutComplexity 1 3 (G j) :=
    ⟨fun j ↦ oneCutComplexity 1 3 (G j), fun _ ↦ rfl⟩
  have hG_decomp : ∀ j : Fin s, ∃ (ℓ A : Fin (sj j) → MvPolynomial σ F),
      (∀ h, (ℓ h).IsHomogeneous 1) ∧ (∀ h, (A h).IsHomogeneous 2) ∧
      G j = ∑ h, ℓ h * A h := fun j ↦ by
    rw [hsj_eq j]
    exact hasOneCutWidth_iff.mp (hasOneCutWidth_oneCutComplexity (hG j) (by omega))
  choose ℓ A hℓ hA hGeq using hG_decomp
  set rL := ∑ j : Fin s, sj j
  let eL : (Σ j : Fin s, Fin (sj j)) ≃ Fin rL := Fintype.equivFinOfCardEq (by simp [rL])
  let pL : Fin rL → MvPolynomial σ F := fun idx ↦ ℓ (eL.symm idx).1 (eL.symm idx).2
  let mL : Fin rL → Fin s → MvPolynomial σ F := fun idx j ↦
    if (eL.symm idx).1 = j then A (eL.symm idx).1 (eL.symm idx).2 else 0
  let qR : Fin s → MvPolynomial σ F := fun j ↦ (bQ j).val.val
  have hpL : ∀ idx, (pL idx).IsHomogeneous 1 := fun idx ↦ hℓ _ _
  have hmL : ∀ idx j, (mL idx j).IsHomogeneous (3 - 1) := by
    intro idx j
    dsimp only [mL]
    split_ifs
    · exact hA _ _
    · exact isHomogeneous_zero σ F 2
  have hqR : ∀ j, (qR j).IsHomogeneous (5 - 3) := fun j ↦ (bQ j).val.property
  have hf_rect : f = ∑ idx : Fin rL, ∑ j : Fin s, pL idx * mL idx j * qR j := by
    rw [hfeq]
    calc
      ∑ j : Fin s, G j * (bQ j).val.val
        = ∑ j : Fin s, ∑ h : Fin (sj j), ℓ j h * A j h * qR j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hGeq j, Finset.sum_mul]
      _ = ∑ x : (Σ j : Fin s, Fin (sj j)), ℓ x.1 x.2 * A x.1 x.2 * qR x.1 :=
            (Fintype.sum_sigma (fun x : Σ j : Fin s, Fin (sj j) ↦
              ℓ x.1 x.2 * A x.1 x.2 * qR x.1)).symm
      _ = ∑ idx : Fin rL, ℓ (eL.symm idx).1 (eL.symm idx).2 *
            A (eL.symm idx).1 (eL.symm idx).2 * qR (eL.symm idx).1 :=
            (Fintype.sum_equiv eL.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ idx : Fin rL, ∑ j : Fin s, pL idx * mL idx j * qR j := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            symm
            rw [Finset.sum_eq_single (eL.symm idx).1]
            · simp [pL, mL]
            · intro j _ hj; simp [mL, Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ _) h
  have hC13_le : twoCutComplexity 1 3 5 f ≤ max rL s := by
    rw [hf_rect]
    exact twoCutComplexity_le (hasTwoCutWidth_of_rect pL mL qR hpL hmL hqR)
  have hrL_le : rL ≤ t * secondDerivSliceMax f + 2 * t ^ 2 := by
    calc
      rL = ∑ j : Fin s, sj j := rfl
      _ ≤ ∑ _j : Fin s, (secondDerivSliceMax f + 2 * s) :=
            Finset.sum_le_sum fun j _ ↦ by rw [hsj_eq j]; exact hG_bound j
      _ = s * (secondDerivSliceMax f + 2 * s) := by simp
      _ ≤ t * (secondDerivSliceMax f + 2 * t) := by
            have : secondDerivSliceMax f + 2 * s ≤ secondDerivSliceMax f + 2 * t := by omega
            exact Nat.mul_le_mul hWdim this
      _ = t * secondDerivSliceMax f + 2 * t ^ 2 := by ring
  have hs_le : s ≤ t * secondDerivSliceMax f + 2 * t ^ 2 := by
    have ht2 : t ≤ 2 * t ^ 2 := by
      rcases Nat.eq_zero_or_pos t with ht0 | ht
      · rw [ht0]; simp
      · nlinarith
    omega
  exact hC13_le.trans (max_le hrL_le hs_le)

end SecondDerivativeTheory

end Cslib.Circuits.Arithmetic
