/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BranchApproximation
import CslibFrontier.Foundations.RingTheory.LaurentSeries.CartierParameter

/-!
# A separating parameter for a nonsingular branch

Over a perfect field `k` of prime characteristic `p`, if the parameter differential vanished,
differentiating the equations would force every coordinate differential to vanish. This contradicts
the order-one term of a uniformizer in the coordinate field, as required in Section 17 of
[OpenAI2026HamiltonianPermanent].
-/

public section

open scoped LaurentSeries Matrix
open MvPolynomial Finset

namespace Cslib.CartierRow.BranchEvaluation

variable {k κ ι : Type*} [Field k] [Field κ] [Fintype ι]
  (e : BranchEvaluation k κ⸨X⸩ ι)

local notation "δ" => LaurentSeries.derivative (V := κ) κ

private theorem chain_of_parameter_zero
    (hc : ∀ a, δ (e.constants a) = 0) (ht : δ (e.parameter : κ⸨X⸩) = 0)
    (P : MvPolynomial (Option ι) k) :
    δ (eval₂Hom e.constants e.values P) =
      ∑ j, eval₂Hom e.constants e.values (pderiv (some j) P) * δ (e.coordinates j) := by
  classical
  let ev := eval₂Hom e.constants e.values
  have hX (i : Option ι) :
      δ (ev (X i)) = ∑ j, ev (pderiv (some j) (X i)) * δ (e.coordinates j) := by
    cases i with
    | none => simp [ev, values, ht, pderiv_X]
    | some i => simp [ev, values, pderiv_X, Pi.single_apply]
  induction P using MvPolynomial.induction_on with
  | C a => simp [hc]
  | add P Q hP hQ => simp only [map_add, add_mul, sum_add_distrib, hP, hQ]
  | mul_X P i hP =>
    change δ (ev (P * X i)) = ∑ j, ev _ * _
    simp only [map_mul, Cslib.ForMathlib.LaurentSeries.derivative_mul, Derivation.leibniz,
      smul_eq_mul, map_add, add_mul, sum_add_distrib]
    change δ (ev P) = _ at hP
    rw [hP, hX, sum_mul, mul_sum, add_comm]
    congr 1 <;> apply sum_congr rfl <;> intro j hj <;> ring

/-- Over a perfect field `k` of prime characteristic `p`, the distinguished parameter has nonzero
derivative if the coordinate field contains a uniformizer and the ordinary coordinate Jacobian is
nonsingular at a common zero. -/
theorem derivative_parameter_ne_zero [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP k p]
    [PerfectRing k p]
    (g : ι → MvPolynomial (Option ι) k)
    (hz : ∀ i, eval₂Hom e.constants e.values (g i) = 0)
    (hJ : eval₂Hom e.constants e.values (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0)
    (hs : ∃ s ∈ e.functionField, s.order = 1) :
    LaurentSeries.derivative κ (e.parameter : κ⸨X⸩) ≠ 0 := by
  classical
  let ev := eval₂Hom e.constants e.values
  intro ht
  have hc (a : k) : δ (e.constants a) = 0 := by
    obtain ⟨b, rfl⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p)).2 a
    rw [map_pow]
    by_cases hb : e.constants b = 0
    · simp [hb, (Fact.out : p.Prime).ne_zero]
    have h := Cslib.ForMathlib.LaurentSeries.derivative_zpow (e.constants b) hb (p : ℤ)
    rw [zpow_natCast, Int.cast_natCast] at h
    rw [h]
    have hp : (p : κ⸨X⸩) = 0 := by
      rw [← map_natCast e.constants, CharP.cast_eq_zero k p, map_zero]
    simp [hp]
  have hchain := e.chain_of_parameter_zero hc ht
  let M := (Matrix.of (fun i j => pderiv (some j) (g i))).map ev
  have hdet : M.det ≠ 0 := fun hh => hJ ((ev.map_det _).trans hh)
  have hdx : (fun j => δ (e.coordinates j)) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    funext i
    change ∑ j, ev (pderiv (some j) (g i)) * δ (e.coordinates j) = 0
    rw [← hchain, hz i, map_zero]
  have hev (P : MvPolynomial (Option ι) k) : δ (ev P) = 0 := by
    rw [hchain]
    simp only [show ∀ j, δ (e.coordinates j) = 0 from fun j => congrFun hdx j,
      mul_zero, sum_const_zero]
  obtain ⟨s, hsK, ho⟩ := hs
  have hn : s ≠ 0 := by rintro rfl; simp at ho
  obtain ⟨P, Q, hQ, he⟩ := e.exists_polynomial_fraction hsK
  have hzero : δ s = 0 := by
    change ev P / ev Q = s at he
    have h := congrArg (fun v : κ⸨X⸩ => δ v) ((div_eq_iff hQ).mp he)
    rw [hev, Cslib.ForMathlib.LaurentSeries.derivative_mul, hev, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hQ
  have hcoeff := congrArg (fun v : κ⸨X⸩ => v.coeff 0) hzero
  change (LaurentSeries.hasseDeriv κ 1 s).coeff 0 = _ at hcoeff
  have hsone : s.coeff 1 = 0 := by simpa [LaurentSeries.hasseDeriv_coeff] using hcoeff
  exact hn (HahnSeries.coeff_order_eq_zero.mp (by simpa only [ho] using hsone))

end Cslib.CartierRow.BranchEvaluation
