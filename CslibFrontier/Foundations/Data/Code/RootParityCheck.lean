/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.RootGenerator

/-!
# Parity checks from extension-field roots

For each prescribed root `x`, expand the entries of `(1, x, …, x ^ (n - 1))` in a basis
over the alphabet field. Stacking the resulting blocks gives `rootParityCheck`. For a
cyclic code with a separable generator, one root from each conjugacy class in a splitting
field suffices ([Roth2006], §8.3, pp. 249–250).
The same matrix construction works for arbitrary evaluation points.

## Main definitions

* `rootParityCheck` has one row per prescribed point and basis index.

## Main results

* `syndrome_rootParityCheck` identifies the syndrome blocks with polynomial evaluations.
* `parityCheckCode_rootParityCheck` identifies the kernel with the code of multiples
  of the product of distinct minimal polynomials.
* `rank_rootParityCheck` computes the rank even when the blocks contain redundant rows.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §§8.3–8.4, pp. 249–253][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial BerlekampMasseyBCHForney

variable {F E ι : Type*}

section Algebra

variable [CommSemiring F] [Semiring E] [Algebra F E] {n : ℕ}

/-- Expand the powers of each root into a block of rows, one row per coordinate of the
extension basis. Column `j` corresponds to the coefficient of `X ^ j`. -/
noncomputable def rootParityCheck (n : ℕ) (b : Module.Basis ι F E) (s : Finset E) :
    Matrix (s × ι) (Fin n) F :=
  Matrix.of fun ⟨x, i⟩ j => b.coord i (x.val ^ j.val)

/-- Column `j` in the block for `x` consists of the coordinates of `x ^ j`. -/
@[simp] theorem rootParityCheck_apply (b : Module.Basis ι F E) (s : Finset E)
    (x : s) (i : ι) (j : Fin n) :
    rootParityCheck n b s (x, i) j = b.coord i (x.val ^ j.val) := by
  rfl

end Algebra

section Syndrome

variable [CommRing F] [Semiring E] [Algebra F E] {n : ℕ}

/-- Each block of the syndrome lists the coordinates of the word evaluated at its root. -/
theorem syndrome_rootParityCheck (b : Module.Basis ι F E) (s : Finset E) (c : Fin n → F)
    (x : s) (i : ι) :
    syndrome (rootParityCheck n b s) c (x, i) = b.coord i (aeval x.val (wordToPolyF c)) := by
  simp only [syndrome_eq, Matrix.mulVec, dotProduct, rootParityCheck_apply,
    wordToPolyF, map_sum, aeval_monomial, ← Algebra.smul_def, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The expanded checks vanish precisely when the word polynomial vanishes on `s`. -/
theorem mem_parityCheckCode_rootParityCheck (b : Module.Basis ι F E) (s : Finset E)
    {c : Fin n → F} :
    c ∈ parityCheckCode (rootParityCheck n b s) ↔ ∀ x ∈ s, aeval x (wordToPolyF c) = 0 := by
  rw [mem_parityCheckCode, ← syndrome_eq, funext_iff]
  simp only [Prod.forall, syndrome_rootParityCheck, Module.Basis.coord_apply, Pi.zero_apply,
    b.ext_elem_iff, map_zero, zero_apply, Subtype.forall]

end Syndrome

variable [Field F] [Field E] [Algebra F E]

/-- The kernel is the code with generator the product of the distinct minimal polynomials
of the prescribed roots. In particular, adding conjugate points gives no new constraints. -/
theorem parityCheckCode_rootParityCheck (n : ℕ) (b : Module.Basis ι F E) (s : Finset E) :
    parityCheckCode (rootParityCheck n b s) = cyclicCodeOfGen n (rootGenerator F s) := by
  ext c
  rw [mem_parityCheckCode_rootParityCheck, mem_cyclicCodeOfGen_iff, rootGenerator_dvd_iff]

/-- The rank is the generator degree capped at the number of columns. For roots of
`X ^ n - 1` with `n > 0` the degree is already at most `n`, as in the rank calculation
for the BCH code in [Roth2006], Example 8.7, pp. 252–253. -/
theorem rank_rootParityCheck (n : ℕ) (b : Module.Basis ι F E) (s : Finset E)
    (hs : ∀ x ∈ s, IsIntegral F x) :
    (rootParityCheck n b s).rank = min n (rootGenerator F s).natDegree := by
  have hr := finrank_parityCheckCode_add_rank (rootParityCheck n b s)
  rw [parityCheckCode_rootParityCheck, finrank_cyclicCodeOfGen n _
    (rootGenerator_monic F s hs).ne_zero, Fintype.card_fin] at hr
  omega

-- Algebraicity matters for rank. A transcendental point gives a zero generator,
-- yet the one-column matrix has rank one.
private example (b : Module.Basis ι F E)
    {x : E} (hx : Transcendental F x) :
    rootGenerator F {x} = 0 ∧ (rootParityCheck 1 b {x}).rank = 1 := by
  have hg : rootGenerator F {x} = 0 := by
    by_contra h
    exact hx ⟨_, h, (rootGenerator_dvd_iff _ _).mp (dvd_refl _) x (Finset.mem_singleton_self x)⟩
  refine ⟨hg, ?_⟩
  have hz : parityCheckCode (rootParityCheck 1 b {x}) = ⊥ := by
    apply eq_bot_iff.mpr
    intro c hc
    rw [mem_parityCheckCode_rootParityCheck] at hc
    ext i
    simpa [wordToPolyF, Fin.sum_univ_one, Subsingleton.elim i 0] using hc x (by simp)
  have hr := finrank_parityCheckCode_add_rank (rootParityCheck 1 b {x})
  rw [hz] at hr
  simpa using hr

end Cslib.Code
