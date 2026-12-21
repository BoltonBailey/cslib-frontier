/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.Line
public import CslibFrontier.Foundations.RingTheory.LaurentPolynomial.OrderSpan
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.AccProg
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The parts of low degree of an approximated polynomial

## Main results

* `orderGE_sum_coeff_sub`: if the coefficients of `p` agree with those of `f` up to `ε` and `f` has
  degree at most `d < n`, then at a point of the code the sum of the parts of degree below `n` of
  `p` along a line is the value of `f` up to `ε` (for Theorem N.5).

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Appendix N (Proposition N.4, Theorem N.5) of the paper; module `Nc.Acc.ApproxMain`
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Interpreter

open Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

section Values

open LaurentPolynomial Cslib.ForMathlib.LaurentPolynomial
open Cslib.ForMathlib.MvPolynomial (affineLineHom)

variable {A : Type} [CommRing A] {E : Type} [CommRing E] [Algebra A E]

/-- All coefficients are without terms below ε ^ r. -/
private def PolyOrderGE (r : ℤ) (P : Polynomial E[T;T⁻¹]) : Prop := ∀ i, OrderGE r (P.coeff i)

private theorem PolyOrderGE.mul {r s : ℤ} {P Q : Polynomial E[T;T⁻¹]} (hP : PolyOrderGE r P)
    (hQ : PolyOrderGE s Q) :
    PolyOrderGE (r + s) (P * Q) := by
  intro i
  rw [Polynomial.coeff_mul, ← Finset.sum_map_toList]
  refine OrderGE.list_sum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨ab, -, rfl⟩ := hx
  exact (hP _).mul (hQ _)

private theorem polyOrdGE_C {r : ℤ} {a : E[T;T⁻¹]} (h : OrderGE r a) : PolyOrderGE r
    (Polynomial.C a) := by
  intro i
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h
  · exact OrderGE.zero r

private theorem orderGE_one : OrderGE 0 (1 : E[T;T⁻¹]) := by
  simpa using OrderGE.of_algebraMap (E := E) (1 : E)

/-- **The parts of a small error stay small** at points whose coordinates have no poles. -/
private theorem orderGE_line_coeff {σ : Type} {u : σ → E[T;T⁻¹]} (hu : ∀ i, OrderGE 0 (u i))
    {r : MvPolynomial σ E[T;T⁻¹]} (hr : ∀ d, OrderGE 1 (r.coeff d)) (i : ℕ) :
    OrderGE 1 ((MvPolynomial.line u r).coeff i) := by
  classical
  have hpow : ∀ (l : σ) (k : ℕ), PolyOrderGE 0 ((Polynomial.C (u l) * Polynomial.X) ^ k) := by
    intro l k
    induction k with
    | zero => simpa using polyOrdGE_C (orderGE_one (E := E))
    | succ k ih =>
      rw [pow_succ]
      refine ih.mul (s := 0) fun j => ?_
      rw [Polynomial.coeff_C_mul_X]
      split_ifs
      · exact hu l
      · exact OrderGE.zero 0
  have hprod : ∀ d : σ →₀ ℕ,
      PolyOrderGE 0 (d.prod fun l k => (Polynomial.C (u l) * Polynomial.X) ^ k) := fun d =>
    Finset.prod_induction _ (PolyOrderGE 0) (fun P Q hP hQ => hP.mul hQ)
        (polyOrdGE_C orderGE_one) fun l _ => hpow l _
  rw [r.as_sum, map_sum, Polynomial.finsetSum_coeff, ← Finset.sum_map_toList]
  refine OrderGE.list_sum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨d, -, rfl⟩ := hx
  simp only [MvPolynomial.line, affineLineHom, Pi.zero_apply, map_zero, zero_add,
    MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  exact ((polyOrdGE_C (hr d)).mul (hprod d)) i

private theorem orderGE_codeB (N : ℕ) (w : List Bool)
    (q : Fin N × Option Bool) : OrderGE 0 (codeB E[T;T⁻¹] N w q) := by
  unfold codeB
  split_ifs
  · exact orderGE_one
  · exact OrderGE.zero 0

/-- **Paper: proof of Theorem N.5, the parts of an approximated polynomial approximate its value.**
-/
theorem orderGE_sum_coeff_sub {N d n : ℕ} {f : MvPolynomial (Fin N × Option Bool) E}
    {p : MvPolynomial (Fin N × Option Bool) E[T;T⁻¹]}
    (hp : ∀ e (i : ℤ), i ≤ 0 → (p.coeff e).coeff i = if i = 0 then f.coeff e else 0)
    (hd : f.totalDegree ≤ d) (hn : d < n) (w : List Bool) (a : A)
    (hval : MvPolynomial.eval (codeB E N w) f = algebraMap A E a) :
    OrderGE 1 (∑ i ∈ Finset.range n,
        (MvPolynomial.line (codeB E[T;T⁻¹] N w) p).coeff i - algebraMap A E[T;T⁻¹] a) := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = algebraMap E E[T;T⁻¹] := ⟨_, rfl⟩
  have hdiff : ∀ e, OrderGE 1 ((p - MvPolynomial.map φ f).coeff e) := by
    intro e i hi
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_map,
      AddMonoidAlgebra.coeff_sub, sub_apply, hp e i (by omega),
      hφ, coeff_algebraMap, Algebra.algebraMap_self_apply]
    exact sub_self _
  have hu : (codeB E[T;T⁻¹] N w) = φ ∘ codeB E N w := by
    funext q
    simp only [Function.comp_apply, codeB]
    split_ifs <;> simp
  have hf : ∑ i ∈ Finset.range n,
      (MvPolynomial.line (codeB E[T;T⁻¹] N w) (MvPolynomial.map φ f)).coeff i =
      algebraMap A E[T;T⁻¹] a := by
    rw [MvPolynomial.sum_coeff_line_eq_eval _ _
        ((Finset.sup_mono (MvPolynomial.support_map_subset φ f)).trans hd) hn, hu]
    have h1 : MvPolynomial.eval (φ ∘ codeB E N w) (MvPolynomial.map φ f) =
        φ (MvPolynomial.eval (codeB E N w) f) :=
      (MvPolynomial.map_eval φ (codeB E N w) f).symm
    rw [h1, hval, hφ, ← IsScalarTower.algebraMap_apply]
  rw [← hf, ← Finset.sum_sub_distrib, ← Finset.sum_map_toList]
  refine OrderGE.list_sum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  rw [← Polynomial.coeff_sub, ← map_sub]
  exact orderGE_line_coeff (orderGE_codeB N w) hdiff i

end Values

end Cslib.Circuits.Arithmetic.Separation.Interpreter
