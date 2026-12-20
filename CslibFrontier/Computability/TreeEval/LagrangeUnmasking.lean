/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LowDegreeExtension
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.FieldTheory.Finite.UnitSum
import CslibFrontier.Tactic.NatDegree

/-!
# Interpolating a masked word at zero

This is the common algebraic step in catalytic tree evaluation and simultaneous tape
replay. Distinct nonzero nodes suffice, over any field. The vectors of masks need not be
random. The weights and proofs here were extracted from `CatalyticRegisterStep`.

## Main results

* `sum_lagrangeZeroWeight_eval_mul_add` removes a mask from a polynomial evaluation.
* `sum_lagrangeZeroWeight_lowDegreeExtension` recovers a table entry on the digit grid.
-/

public section

namespace Cslib.TreeEval

variable {K ι : Type*} [Field K]

/-- Lagrange interpolation weight at `0` for `m` distinct nonzero nodes `α : Fin m ↪ Kˣ`. -/
@[expose] noncomputable def lagrangeZeroWeight {m : ℕ} (α : Fin m ↪ Kˣ) (s : Fin m) : K :=
  (Lagrange.basis Finset.univ (fun j : Fin m => (α j : K)) s).eval 0

private theorem injOn_coe_units {m : ℕ} (α : Fin m ↪ Kˣ) :
    Set.InjOn (fun j : Fin m => (α j : K)) ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
  intro a _ b _ hab
  exact α.injective (Units.ext hab)

/-- Explicit product formula `∏_{j ≠ s} (-(α j)) / (α s - α j)` for `lagrangeZeroWeight`. -/
theorem lagrangeZeroWeight_eq_prod {m : ℕ} (α : Fin m ↪ Kˣ) (s : Fin m) :
    lagrangeZeroWeight α s =
      ∏ j ∈ (Finset.univ : Finset (Fin m)).erase s,
        (-(α j : K)) / ((α s : K) - (α j : K)) := by
  rw [lagrangeZeroWeight, Lagrange.eval_basis]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zero_sub]

/-- Every Lagrange weight at `0` is nonzero because `0` avoids all unit nodes `α j ∈ Kˣ`. -/
theorem lagrangeZeroWeight_ne_zero {m : ℕ} (α : Fin m ↪ Kˣ) (s : Fin m) :
    lagrangeZeroWeight α s ≠ 0 :=
  Lagrange.eval_basis_ne_zero (injOn_coe_units α) (Finset.mem_univ s) fun j _ _ =>
    (Units.ne_zero (α j)).symm

/-- For `m > 0`, the Lagrange weights at `0` sum to `1`. -/
theorem sum_lagrangeZeroWeight_eq_one {m : ℕ} (hm : 0 < m) (α : Fin m ↪ Kˣ) :
    ∑ s : Fin m, lagrangeZeroWeight α s = 1 := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  simp only [lagrangeZeroWeight]
  rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis (injOn_coe_units α) hs, Polynomial.eval_one]

/-- **Characteristic-free `(D + 1)`-point Lagrange unmasking.** Over any field `K` (finite or
infinite, of arbitrary characteristic), if `p` has total degree strictly below `m`, then weighting
the masked evaluations `p((α s) • τ + x)` along any `m` distinct unit nodes `α : Fin m ↪ Kˣ`
recovers `p(x)` in `m` evaluations, independent of `τ` and of the ambient field size. -/
theorem sum_lagrangeZeroWeight_eval_mul_add {m : ℕ} (α : Fin m ↪ Kˣ)
    {p : MvPolynomial ι K} (hp : p.totalDegree < m) (τ x : ι → K) :
    ∑ s : Fin m, lagrangeZeroWeight α s *
      MvPolynomial.eval (fun i => (α s : K) * τ i + x i) p =
      MvPolynomial.eval x p := by
  set g : Polynomial K := p.eval₂ Polynomial.C
    (fun i => Polynomial.C (τ i) * Polynomial.X + Polynomial.C (x i))
  have hg_eval (t : K) : g.eval t = MvPolynomial.eval (fun i => t * τ i + x i) p :=
    Cslib.ForMathlib.FiniteField.eval_eval₂_line p τ x t
  have hg_zero : g.eval 0 = MvPolynomial.eval x p := by
    rw [hg_eval 0]
    congr 2
    funext i
    rw [zero_mul, zero_add]
  have hg_deg : g.degree < (Finset.univ : Finset (Fin m)).card := by
    have := Cslib.ForMathlib.FiniteField.natDegree_eval₂_line_le p τ x
    nat_degree
  have hinterp := Lagrange.eval_eq_sum_eval_basis_mul_eval (injOn_coe_units α) hg_deg 0
  rw [hg_zero] at hinterp
  exact (Finset.sum_congr rfl fun s _ => by rw [lagrangeZeroWeight, hg_eval]).trans hinterp.symm

/-- Compressed `(D + 1)`-point unmasking for any low-degree extension over grid `H ^ n`. -/
theorem sum_lagrangeZeroWeight_lowDegreeExtension {H : Type*} [Fintype H] [DecidableEq H]
    {n m : ℕ} (α : Fin m ↪ Kˣ) (emb : H ↪ K) (f : (Fin n → H) → K)
    (hD : n * (Fintype.card H - 1) < m) (τ : Fin n → K) (a : Fin n → H) :
    ∑ s : Fin m, lagrangeZeroWeight α s *
      Code.lowDegreeExtension emb f (fun i => (α s : K) * τ i + emb (a i)) = f a := by
  obtain ⟨P, hPdeg, hPeval⟩ :=
    Code.mem_reedMuller.mp (Code.lowDegreeExtension_mem_reedMuller emb f)
  have h1 : ∀ s : Fin m,
      Code.lowDegreeExtension emb f (fun i => (α s : K) * τ i + emb (a i)) =
        MvPolynomial.eval (fun i => (α s : K) * τ i + emb (a i)) P :=
    fun s => congrFun hPeval.symm _
  have h0 : MvPolynomial.eval (fun i => emb (a i)) P =
      Code.lowDegreeExtension emb f (fun i => emb (a i)) :=
    congrFun hPeval _
  simp only [h1]
  rw [sum_lagrangeZeroWeight_eval_mul_add α (hPdeg.trans_lt hD), h0,
    Code.lowDegreeExtension_apply_embed]

end Cslib.TreeEval
