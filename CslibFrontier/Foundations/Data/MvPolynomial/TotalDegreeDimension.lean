/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Dimension of the total-degree filtration

Add a slack coordinate to count exponent vectors of total degree at most `N` as
multisets of cardinality `N`. This gives both the dimension of a filtered space
and an explicit indexing for the monomials in the degree bound for circuits.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.boundedExpEquivSym` indexes bounded exponent vectors by multisets.

## Main results

* `Cslib.ForMathlib.MvPolynomial.finrank_restrictTotalDegree` computes the rank over a commutative
  semiring satisfying the strong rank condition.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Module

variable (σ : Type*) [Fintype σ]

/-- The multiplicity of `none` fills the gap between the exponent sum and `N`.
Each `some i` has multiplicity equal to the exponent of `i`. -/
@[expose] noncomputable def boundedExpEquivSym (N : ℕ) :
    {f : σ → ℕ // ∑ i, f i ≤ N} ≃ Sym (Option σ) N :=
  letI := Classical.decEq σ
  Equiv.trans (β := {g : Option σ → ℕ // ∑ i, g i = N})
    { toFun := fun f => ⟨fun i => i.elim (N - ∑ j, f.val j) f.val, by
        rw [Fintype.sum_option]
        exact Nat.sub_add_cancel f.property⟩
      invFun := fun g => ⟨fun i => g.val (some i), by
        have hg := g.property
        rw [Fintype.sum_option] at hg
        change ∑ i, g.val (some i) ≤ N
        omega⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by
        apply Subtype.ext
        funext i
        cases i with
        | none =>
          have hg := g.property
          rw [Fintype.sum_option] at hg
          change N - ∑ j, g.val (some j) = g.val none
          omega
        | some => rfl }
    (Sym.equivNatSumOfFintype (Option σ) N).symm

/-- Counting multisets with a slack coordinate gives the number of bounded exponents. -/
theorem card_sym_option [DecidableEq σ] (N : ℕ) :
    Fintype.card (Sym (Option σ) N) = (N + Fintype.card σ).choose (Fintype.card σ) := by
  rw [Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card σ + 1 + N - 1 = N + Fintype.card σ by omega, Nat.choose_symm_add]

/-- Rank of the space of polynomials of total degree at most `N`. -/
theorem finrank_restrictTotalDegree (R : Type*) [CommSemiring R] [StrongRankCondition R] (N : ℕ) :
    finrank R (restrictTotalDegree σ R N) = (N + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport R _)]
  let e := (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).subtypeEquiv
    (p := fun f => (f.sum fun _ n => n) ≤ N) (q := fun f => ∑ i, f i ≤ N)
    (fun f => by simp [Finsupp.sum_fintype])
  change Nat.card {f : σ →₀ ℕ // (f.sum fun _ n => n) ≤ N} = _
  rw [Nat.card_congr (e.trans (boundedExpEquivSym σ N)), Nat.card_eq_fintype_card,
    card_sym_option]

end Cslib.ForMathlib.MvPolynomial
