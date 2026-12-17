/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Symmetric Bivariate Polynomial Secret Sharing

This module formalizes algebraic and exact-`PMF` building blocks for symmetric bivariate
polynomials `F(X, Y) = ∑ i ≤ t, ∑ j ≤ t, a_{i, j} X^i Y^j` with `a_{i, j} = a_{j, i}` over a
field `F` as a step toward #5684 (background: [BenOrGoldwasserWigderson1988]; [Shamir1979]):

1. **Symmetric Bivariate Polynomials and Univariate Sub-Share Polynomials:**
   `SymBivarPoly F t` stores the symmetric `(t + 1) × (t + 1)` coefficient matrix, with evaluation
   `SymBivarPoly.eval`, symmetric evaluation `eval_symm`, univariate row sub-share polynomials
   `SymBivarPoly.rowPoly`, degree bound `natDegree_rowPoly_le`, secret `SymBivarPoly.secret`,
   restriction at `x = 0` to Shamir sharing polynomials (`rowPoly_zero_eq_sharingPolynomial`),
   and evaluation at `0` to standard Shamir shares (`rowPoly_eval_zero_eq_share`).
2. **Pairwise Consistency, Global Consistency, and Missing-Share Recovery:**
   - Any symmetric `P : SymBivarPoly F t` produces pairwise consistent row polynomials
     `(P.rowPoly x).eval y = (P.rowPoly y).eval x` (`pairwise_consistent`).
   - Conversely, on any set `H` of size at least `t + 1` with injective evaluation points `α`, any
     family of degree-`≤ t` univariate polynomials pairwise consistent on `H` uniquely determines a
     symmetric degree-`(t, t)` bivariate polynomial `P` whose row polynomials restrict to them on
     `H` (`existsUnique_of_pairwiseConsistent`).
   - For any party `k` (even `k ∉ H`), `P.rowPoly (α k)` is recovered by Lagrange interpolation from
     `{(α i, (f i).eval (α k)) : i ∈ H}` (`rowPoly_eq_lagrange_interpolate`), and its Shamir share
     at `0` is recovered by `Shamir.reconstruct` (`eval_zero_eq_reconstruct`).
3. **Exact `t`-Threshold Sub-Share Polynomial Privacy:**
   Over a finite field, sampling a uniform symmetric degree-`(t, t)` bivariate polynomial
   conditioned on `secret = s` (`SymBivarPoly.ofSecret`) induces a joint distribution on the entire
   univariate sub-share polynomials `{rowPoly (params.point i) : i ∈ T}` for any `|T| ≤ t` that is
   independent of `s` (`uniformOfFintype_map_rowPoly_eq`) and equal to the marginal of an
   unconditioned uniform symmetric polynomial (`uniformOfFintype_map_rowPoly_eq_unconditioned`).

## Scope

This module supplies only the offline symmetric-bivariate polynomial algebra and exact-`PMF`
sub-share coalition privacy building blocks toward #5684:

* Interactive Ben-Or–Goldwasser–Wigderson (BGW) verifiable secret sharing (VSS) protocol rounds
  (sharing, pairwise checks, complaint, qualification/disqualification, and broadcast rounds) and
  `n > 3t` malicious-security theorems remain out of scope here (#5684).
* General asymmetric bivariate polynomials (`F(X, Y)` without `a_{i, j} = a_{j, i}`) are out of
  scope here (`SymBivarPoly` enforces symmetry by construction).
* [BenOrGoldwasserWigderson1988] and [Shamir1979] are cited only as mathematical background; no
  primary-source theorem locators in [BenOrGoldwasserWigderson1988] are claimed or registered in
  `CslibFrontierResults/`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly`: symmetric degree-`(t, t)` bivariate
  polynomials over `F`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.eval`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.rowPoly`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.secret`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.rankOne`: evaluation, univariate
  sub-share polynomials, constant term, and rank-1 outer products `p(X) p(Y)`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.SymBivarIndex`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.SymBivarRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.ofSecret`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.vanishSym`: upper-triangular non-secret
  coefficients, bivariate sharing conditioned on a secret, and normalized row-vanishing symmetric
  polynomials.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.rowPoly_eval_zero_eq_share`:
  restriction to Shamir shares.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.existsUnique_of_pairwiseConsistent`:
  symmetric-bivariate global-consistency building block from pairwise consistent degree-`≤ t`
  polynomials on `|H| ≥ t + 1`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.rowPoly_eq_lagrange_interpolate`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.eval_zero_eq_reconstruct`: Lagrange
  recovery of any party's sub-share polynomial and Shamir share from `H`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.secret_vanishSym`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.rowPoly_vanishSym`: secret `1` and
  row-vanishing properties of `vanishSym` on coalitions of size at most `t`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.uniformOfFintype_map_rowPoly_eq`,
  `uniformOfFintype_map_rowPoly_eq_unconditioned`: exact `t`-threshold privacy of the sub-share
  polynomial view.

## References

* [M. Ben-Or, S. Goldwasser, A. Wigderson, *Completeness Theorems for Non-Cryptographic
  Fault-Tolerant Distributed Computation*][BenOrGoldwasserWigderson1988].
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Finset

/-- A symmetric bivariate polynomial of degree at most `(t, t)` over `F`, represented by a
symmetric `(t + 1) × (t + 1)` matrix of coefficients `coeff i j` for `∑ i, ∑ j, coeff i j X^i Y^j`.
-/
@[ext]
structure SymBivarPoly (F : Type*) (t : ℕ) where
  /-- Coefficient of `X^i * Y^j`. -/
  coeff : Fin (t + 1) → Fin (t + 1) → F
  /-- Symmetry of coefficients: `coeff i j = coeff j i`. -/
  symm : ∀ i j, coeff i j = coeff j i

namespace SymBivarPoly

section Algebra

variable {F : Type*} {t : ℕ}

/-- Direct `DecidableEq` on `SymBivarPoly` so concrete `decide` checks evaluate transparently. -/
instance [DecidableEq F] : DecidableEq (SymBivarPoly F t)
  | ⟨c₁, _⟩, ⟨c₂, _⟩ =>
    if hc : c₁ = c₂ then isTrue (by cases hc; rfl)
    else isFalse (fun h => hc (congrArg SymBivarPoly.coeff h))

instance [Zero F] : Zero (SymBivarPoly F t) where
  zero := ⟨fun _ _ => 0, fun _ _ => rfl⟩

@[simp] theorem coeff_zero [Zero F] (i j : Fin (t + 1)) :
    (0 : SymBivarPoly F t).coeff i j = 0 := rfl

instance [Zero F] : Inhabited (SymBivarPoly F t) := ⟨0⟩

instance [Add F] : Add (SymBivarPoly F t) where
  add P Q := ⟨fun i j => P.coeff i j + Q.coeff i j, fun i j => by rw [P.symm, Q.symm]⟩

@[simp] theorem coeff_add [Add F] (P Q : SymBivarPoly F t) (i j : Fin (t + 1)) :
    (P + Q).coeff i j = P.coeff i j + Q.coeff i j := rfl

instance [Neg F] : Neg (SymBivarPoly F t) where
  neg P := ⟨fun i j => -P.coeff i j, fun i j => by rw [P.symm]⟩

@[simp] theorem coeff_neg [Neg F] (P : SymBivarPoly F t) (i j : Fin (t + 1)) :
    (-P).coeff i j = -P.coeff i j := rfl

instance [Sub F] : Sub (SymBivarPoly F t) where
  sub P Q := ⟨fun i j => P.coeff i j - Q.coeff i j, fun i j => by rw [P.symm, Q.symm]⟩

@[simp] theorem coeff_sub [Sub F] (P Q : SymBivarPoly F t) (i j : Fin (t + 1)) :
    (P - Q).coeff i j = P.coeff i j - Q.coeff i j := rfl

instance [SMul F F] : SMul F (SymBivarPoly F t) where
  smul c P := ⟨fun i j => c • P.coeff i j, fun i j => by rw [P.symm]⟩

@[simp] theorem coeff_smul [SMul F F] (c : F) (P : SymBivarPoly F t) (i j : Fin (t + 1)) :
    (c • P).coeff i j = c • P.coeff i j := rfl

instance [AddCommGroup F] : AddCommGroup (SymBivarPoly F t) where
  add_assoc P Q R := by ext i j; exact add_assoc _ _ _
  zero_add P := by ext i j; exact zero_add _
  add_zero P := by ext i j; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel P := by ext i j; exact neg_add_cancel _
  add_comm P Q := by ext i j; exact add_comm _ _
  sub_eq_add_neg P Q := by ext i j; exact sub_eq_add_neg _ _

instance [CommRing F] : Module F (SymBivarPoly F t) where
  one_smul P := by ext i j; exact one_smul _ _
  mul_smul a b P := by ext i j; exact mul_smul _ _ _
  smul_zero a := by ext i j; exact smul_zero _
  smul_add a P Q := by ext i j; exact smul_add _ _ _
  add_smul a b P := by ext i j; exact add_smul _ _ _
  zero_smul P := by ext i j; exact zero_smul _ _

/-- Evaluate a symmetric bivariate polynomial at `(x, y)`. -/
@[expose] def eval [CommSemiring F] (P : SymBivarPoly F t) (x y : F) : F :=
  ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), P.coeff i j * x ^ i.val * y ^ j.val

/-- Symmetry of bivariate evaluation: `P.eval x y = P.eval y x`. -/
theorem eval_symm [CommSemiring F] (P : SymBivarPoly F t) (x y : F) :
    P.eval x y = P.eval y x := by
  unfold eval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [P.symm i j]
  ring

theorem eval_add [CommSemiring F] (P Q : SymBivarPoly F t) (x y : F) :
    (P + Q).eval x y = P.eval x y + Q.eval x y := by
  unfold eval
  simp only [coeff_add, add_mul, Finset.sum_add_distrib]

theorem eval_smul [CommSemiring F] (c : F) (P : SymBivarPoly F t) (x y : F) :
    (c • P).eval x y = c * P.eval x y := by
  unfold eval
  simp only [coeff_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Univariate row polynomial `Y ↦ P(x, Y)` of degree at most `t`. -/
noncomputable def rowPoly [CommSemiring F] (P : SymBivarPoly F t) (x : F) : _root_.Polynomial F :=
  ∑ j : Fin (t + 1),
    _root_.Polynomial.C (∑ i : Fin (t + 1), P.coeff i j * x ^ i.val) *
      _root_.Polynomial.X ^ j.val

theorem coeff_rowPoly [CommSemiring F] (P : SymBivarPoly F t) (x : F) (k : ℕ) :
    (P.rowPoly x).coeff k =
      if h : k < t + 1 then ∑ i : Fin (t + 1), P.coeff i ⟨k, h⟩ * x ^ i.val else 0 := by
  unfold rowPoly
  simp only [_root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
    _root_.Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      rw [ite_eq_right fun h => hj (Fin.ext h.symm)]
    · intro hk'
      exact absurd (Finset.mem_univ _) hk'
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp [(Nat.ne_of_lt (lt_of_lt_of_le j.isLt (not_lt.mp hk))).symm]

/-- Every row polynomial has natural degree at most `t`. -/
theorem natDegree_rowPoly_le [CommSemiring F] (P : SymBivarPoly F t) (x : F) :
    (P.rowPoly x).natDegree ≤ t := by
  refine _root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [coeff_rowPoly, dite_eq_right (not_lt.mpr hn)]

theorem degree_rowPoly_lt [CommSemiring F] (P : SymBivarPoly F t) (x : F) :
    (P.rowPoly x).degree < t + 1 :=
  _root_.Polynomial.degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (P.natDegree_rowPoly_le x)))

/-- Evaluating the row polynomial `P.rowPoly x` at `y` agrees with `P.eval x y`. -/
theorem eval_rowPoly [CommSemiring F] (P : SymBivarPoly F t) (x y : F) :
    (P.rowPoly x).eval y = P.eval x y := by
  unfold rowPoly eval
  simp only [_root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
    _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
    Finset.sum_mul]
  rw [Finset.sum_comm]

@[simp] theorem rowPoly_zero [CommSemiring F] (x : F) :
    (0 : SymBivarPoly F t).rowPoly x = 0 := by
  ext k
  rw [coeff_rowPoly, _root_.Polynomial.coeff_zero]
  split_ifs <;> simp

theorem rowPoly_add [CommSemiring F] (P Q : SymBivarPoly F t) (x : F) :
    (P + Q).rowPoly x = P.rowPoly x + Q.rowPoly x := by
  ext k
  simp only [_root_.Polynomial.coeff_add, coeff_rowPoly, coeff_add, add_mul, Finset.sum_add_distrib]
  split_ifs <;> simp

theorem rowPoly_smul [CommSemiring F] (c : F) (P : SymBivarPoly F t) (x : F) :
    (c • P).rowPoly x = c • P.rowPoly x := by
  ext k
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_rowPoly, coeff_smul, mul_assoc,
    ← Finset.mul_sum]
  split_ifs <;> simp

/-- Symmetric rank-1 bivariate polynomial `p(X) p(Y)` truncated to degree at most `t` in each
variable, with coefficient `p.coeff i * p.coeff j` at `(i, j)`. -/
noncomputable def rankOne [CommSemiring F] (p : _root_.Polynomial F) : SymBivarPoly F t where
  coeff i j := p.coeff i.val * p.coeff j.val
  symm _ _ := mul_comm _ _

@[simp] theorem coeff_rankOne [CommSemiring F] (p : _root_.Polynomial F) (i j : Fin (t + 1)) :
    (rankOne (t := t) p).coeff i j = p.coeff i.val * p.coeff j.val := by
  rfl

/-- For `p.natDegree ≤ t`, the row polynomial of `rankOne p` at `x` is `p.eval x • p`. -/
theorem rowPoly_rankOne [CommSemiring F] {p : _root_.Polynomial F} (hp : p.natDegree ≤ t)
    (x : F) :
    (rankOne (t := t) p).rowPoly x = p.eval x • p := by
  ext k
  rw [coeff_rowPoly, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  split_ifs with hk
  · simp only [coeff_rankOne]
    simp_rw [mul_right_comm _ (p.coeff k)]
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i),
      ← _root_.Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  · exact (mul_eq_zero_of_right _ (_root_.Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt hp (not_lt.mp hk)))).symm

/-- For `p.natDegree ≤ t`, evaluating `rankOne p` at `(x, y)` gives `p.eval x * p.eval y`. -/
theorem eval_rankOne [CommSemiring F] {p : _root_.Polynomial F} (hp : p.natDegree ≤ t)
    (x y : F) :
    (rankOne (t := t) p).eval x y = p.eval x * p.eval y := by
  rw [← eval_rowPoly, rowPoly_rankOne hp, _root_.Polynomial.eval_smul, smul_eq_mul]

/-- Every symmetric bivariate polynomial yields pairwise consistent sub-share polynomials. -/
theorem pairwise_consistent [CommSemiring F] (P : SymBivarPoly F t) (x y : F) :
    (P.rowPoly x).eval y = (P.rowPoly y).eval x := by
  rw [eval_rowPoly, eval_rowPoly, eval_symm]

/-- The secret stored in a symmetric bivariate polynomial is its constant term `coeff 0 0`. -/
@[expose] def secret (P : SymBivarPoly F t) : F :=
  P.coeff 0 0

@[simp] theorem secret_zero [Zero F] : (0 : SymBivarPoly F t).secret = 0 := by
  unfold secret; rfl

@[simp] theorem secret_add [Add F] (P Q : SymBivarPoly F t) :
    (P + Q).secret = P.secret + Q.secret := by
  unfold secret; rfl

@[simp] theorem secret_smul [SMul F F] (c : F) (P : SymBivarPoly F t) :
    (c • P).secret = c • P.secret := by
  unfold secret; rfl

/-- The secret equals evaluation at `(0, 0)`. -/
theorem secret_eq_eval_zero_zero [CommSemiring F] (P : SymBivarPoly F t) :
    P.secret = P.eval 0 0 := by
  unfold secret eval
  simp [Fin.sum_univ_succ]

/-- At `x = 0`, `P.rowPoly 0` is the Shamir sharing polynomial of `P.secret` with tail
`fun j => P.coeff 0 j.succ`. -/
theorem rowPoly_zero_eq_sharingPolynomial [Field F] (P : SymBivarPoly F t) :
    P.rowPoly 0 =
      Polynomial.sharingPolynomial P.secret
        (Polynomial.tailPolynomial t (fun j => P.coeff 0 j.succ)) := by
  have hsum0 : ∀ j : Fin (t + 1),
      ∑ i : Fin (t + 1), P.coeff i j * (0 : F) ^ i.val = P.coeff 0 j := fun j => by
    simp [Fin.sum_univ_succ]
  ext k
  rw [coeff_rowPoly]
  simp only [Polynomial.sharingPolynomial, _root_.Polynomial.coeff_add,
    mul_comm _root_.Polynomial.X]
  cases k with
  | zero => simp [hsum0, secret]
  | succ k' =>
    rw [_root_.Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero k'), zero_add,
      _root_.Polynomial.coeff_mul_X]
    split_ifs with hlt
    · rw [hsum0, Polynomial.tailPolynomial_coeff t _ ⟨k', Nat.lt_of_succ_lt_succ hlt⟩]; rfl
    · exact (_root_.Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.tailPolynomial_degree_lt t _).trans_le
          (WithBot.coe_le_coe.mpr (not_lt.mp fun h => hlt (Nat.succ_lt_succ h))))).symm

/-- Evaluating `P.rowPoly (params.point i)` at `0` equals party `i`'s Shamir share of `P.secret`
with tail randomness `fun j => P.coeff 0 j.succ`. -/
theorem rowPoly_eval_zero_eq_share {Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (P : SymBivarPoly F params.threshold) (i : Party) :
    (P.rowPoly (params.point i)).eval 0 =
      share params (fun j => P.coeff 0 j.succ) P.secret i := by
  rw [eval_rowPoly, eval_symm, ← eval_rowPoly, rowPoly_zero_eq_sharingPolynomial, share]

end Algebra

section Consistency

variable {F Party : Type*} [Field F]

private noncomputable def lagrangeLift [DecidableEq Party] (S : Finset Party) (α : Party → F)
    (f : Party → _root_.Polynomial F) (a b : Fin (S.card)) : F :=
  ∑ k ∈ S, (_root_.Lagrange.basis S α k).coeff a.val * (f k).coeff b.val

private theorem lagrangeLift_symm [DecidableEq Party] {t : ℕ} {S : Finset Party} {α : Party → F}
    (hα : Set.InjOn α ↑S) (hS : S.card = t + 1) {f : Party → _root_.Polynomial F}
    (hdeg : ∀ k ∈ S, (f k).natDegree ≤ t)
    (hcons : ∀ u ∈ S, ∀ v ∈ S, (f u).eval (α v) = (f v).eval (α u))
    (a b : Fin (S.card)) :
    lagrangeLift S α f a b = lagrangeLift S α f b a := by
  let Pb : _root_.Polynomial F :=
    _root_.Lagrange.interpolate S α (fun k => (f k).coeff b.val)
  let Qb : _root_.Polynomial F :=
    ∑ l ∈ S, _root_.Polynomial.C ((_root_.Lagrange.basis S α l).coeff b.val) * f l
  have hPb_deg : Pb.degree < S.card := _root_.Lagrange.degree_interpolate_lt _ hα
  have hQb_deg : Qb.degree < S.card := by nat_degree
  have hagree : ∀ u ∈ S, Pb.eval (α u) = Qb.eval (α u) := by
    intro u hu
    have hfu_deg : (f u).degree < S.card := by nat_degree
    have hpoly : f u = _root_.Lagrange.interpolate S α (fun l => (f l).eval (α u)) := by
      rw [_root_.Lagrange.eq_interpolate hα hfu_deg]
      exact _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun l hl => hcons u hu l hl
    rw [_root_.Lagrange.eval_interpolate_at_node _ hα hu]
    conv_lhs => rw [hpoly, _root_.Lagrange.interpolate_apply]
    simp only [Qb, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
      _root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hPQ : Pb = Qb := by
    rw [_root_.Lagrange.eq_interpolate hα hPb_deg, _root_.Lagrange.eq_interpolate hα hQb_deg]
    exact _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ hagree
  have hcoeff := congrArg (fun p : _root_.Polynomial F => p.coeff a.val) hPQ
  simp only [Pb, Qb, _root_.Lagrange.interpolate_apply, _root_.Polynomial.finsetSum_coeff,
    _root_.Polynomial.coeff_C_mul] at hcoeff
  simpa only [lagrangeLift, mul_comm] using hcoeff

/-- Algebraic symmetric-bivariate global-consistency building block toward #5684 (background:
[BenOrGoldwasserWigderson1988], not the full interactive BGW VSS theorem): given any subset `H` of
size at least `t + 1` with injective evaluation points `α` and univariate degree-`≤ t` polynomials
`f i` (`i ∈ H`) that are pairwise consistent on `H` (`(f i).eval (α j) = (f j).eval (α i)`),
there exists a unique symmetric degree-`(t, t)` bivariate polynomial `P` whose row polynomials
agree with `f` on all of `H`. -/
theorem existsUnique_of_pairwiseConsistent (t : ℕ) {H : Finset Party} {α : Party → F}
    (hα : Set.InjOn α ↑H) (hH : t + 1 ≤ H.card) (f : Party → _root_.Polynomial F)
    (hdeg : ∀ i ∈ H, (f i).natDegree ≤ t)
    (hcons : ∀ i ∈ H, ∀ j ∈ H, (f i).eval (α j) = (f j).eval (α i)) :
    ∃! P : SymBivarPoly F t, ∀ i ∈ H, P.rowPoly (α i) = f i := by
  classical
  obtain ⟨S, hSH, hS⟩ := Finset.exists_subset_card_eq hH
  have hαS : Set.InjOn α ↑S := hα.mono (Finset.coe_subset.mpr hSH)
  let e : Fin (t + 1) → Fin S.card := Fin.cast hS.symm
  let P : SymBivarPoly F t :=
    { coeff := fun a b => lagrangeLift S α f (e a) (e b)
      symm := fun a b => lagrangeLift_symm hαS hS (fun k hk => hdeg k (hSH hk))
        (fun u hu v hv => hcons u (hSH hu) v (hSH hv)) (e a) (e b) }
  have hP_S : ∀ u ∈ S, P.rowPoly (α u) = f u := by
    intro u hu
    ext m
    rw [coeff_rowPoly]
    split_ifs with hm
    · simp only [P, lagrangeLift, e, Fin.val_cast]
      simp_rw [Finset.sum_mul, mul_right_comm]
      rw [Finset.sum_comm]
      trans ∑ k ∈ S, (_root_.Lagrange.basis S α k).eval (α u) * (f k).coeff m
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hdegk : (_root_.Lagrange.basis S α k).natDegree < t + 1 := by
          rw [_root_.Lagrange.natDegree_basis hαS hk, hS]; exact Nat.lt_succ_self t
        rw [← Finset.sum_mul,
          Fin.sum_univ_eq_sum_range (fun a => (_root_.Lagrange.basis S α k).coeff a * _),
          ← _root_.Polynomial.eval_eq_sum_range' hdegk]
      · rw [Finset.sum_eq_single u]
        · rw [_root_.Lagrange.eval_basis_self hαS hu, one_mul]
        · intro k _ hku; rw [_root_.Lagrange.eval_basis_of_ne hku hu, zero_mul]
        · exact fun hu' => absurd hu hu'
    · exact (_root_.Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hdeg u (hSH hu)) (not_lt.mp hm))).symm
  have hP_H : ∀ i ∈ H, P.rowPoly (α i) = f i := by
    intro i hi
    have hpdeg : (P.rowPoly (α i)).degree < S.card := by
      rw [hS]; exact P.degree_rowPoly_lt (α i)
    have hfdeg : (f i).degree < S.card := by nat_degree
    rw [_root_.Lagrange.eq_interpolate hαS hpdeg, _root_.Lagrange.eq_interpolate hαS hfdeg]
    refine _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun u hu => ?_
    rw [P.pairwise_consistent, hP_S u hu, hcons u (hSH hu) i hi]
  refine ⟨P, hP_H, fun Q hQ => ?_⟩
  ext a b
  let Qa : _root_.Polynomial F :=
    ∑ i : Fin (t + 1), _root_.Polynomial.monomial i.val (Q.coeff i b)
  have hQa_deg : Qa.natDegree < S.card := by nat_degree
  have hQa_coeff : Q.coeff a b = Qa.coeff a.val := by
    simp only [Qa, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_monomial_apply,
      Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hQa_coeff, _root_.Lagrange.coeff_eq_sum_coeff_basis_smul_eval hαS hQa_deg a.val]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hev : Qa.eval (α k) = (f k).coeff b.val := by
    rw [← hQ k (hSH hk), coeff_rowPoly, dite_eq_left b.isLt]
    simp only [Qa, _root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_monomial]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, hev, e, Fin.val_cast]

/-- Missing-party sub-share recovery (building block toward #5684): for any `P : SymBivarPoly F t`
agreeing with `f` on `H` (`t + 1 ≤ H.card`), the full univariate sub-share polynomial
`P.rowPoly (α k)` of any party `k` (whether `k ∈ H` or `k ∉ H`) is uniquely recovered by Lagrange
interpolation from `{(α i, (f i).eval (α k)) : i ∈ H}`. -/
theorem rowPoly_eq_lagrange_interpolate [DecidableEq Party] {t : ℕ} (P : SymBivarPoly F t)
    {H : Finset Party} {α : Party → F} (hα : Set.InjOn α ↑H) (hH : t + 1 ≤ H.card)
    (f : Party → _root_.Polynomial F) (hfit : ∀ i ∈ H, P.rowPoly (α i) = f i) (k : Party) :
    P.rowPoly (α k) = _root_.Lagrange.interpolate H α (fun i => (f i).eval (α k)) := by
  have hdeg : (P.rowPoly (α k)).degree < H.card :=
    (P.degree_rowPoly_lt (α k)).trans_le (WithBot.coe_le_coe.mpr hH)
  rw [_root_.Lagrange.eq_interpolate hα hdeg]
  refine _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun i hi => ?_
  rw [P.pairwise_consistent, hfit i hi]

/-- Missing-party Shamir-share recovery (building block toward #5684): under the hypotheses of
`rowPoly_eq_lagrange_interpolate` with `H` authorized (`params.threshold + 1 ≤ H.card`), party
`k`'s Shamir share `P.eval 0 (params.point k)` equals `Shamir.reconstruct` applied to the
evaluation points `fun i : H => (f i).eval (params.point k)` (without dealer involvement). -/
theorem eval_zero_eq_reconstruct [Fintype Party] (params : Params F Party)
    (P : SymBivarPoly F params.threshold) {H : Finset Party} (hH : authorized params H)
    (f : Party → _root_.Polynomial F) (hfit : ∀ i ∈ H, P.rowPoly (params.point i) = f i)
    (k : Party) :
    P.eval 0 (params.point k) =
      reconstruct params H (fun i => (f i).eval (params.point k)) := by
  have hinj : Function.Injective (fun i : H => params.point i) := fun a b h =>
    Subtype.ext (params.point_injective h)
  have hcongr : (fun i : H => (f i).eval (params.point k)) =
      fun i : H => (P.rowPoly (params.point k)).eval (params.point i) := by
    ext i
    rw [P.pairwise_consistent, hfit i i.property]
  have hdeg : (P.rowPoly (params.point k)).degree < (Fintype.card H : WithBot ℕ) := by
    rw [Fintype.card_coe]
    exact (P.degree_rowPoly_lt (params.point k)).trans_le (WithBot.coe_le_coe.mpr hH)
  rw [eval_symm, ← eval_rowPoly,
    ← _root_.Polynomial.coeff_zero_eq_eval_zero, ← _root_.Polynomial.constantCoeff_apply,
    reconstruct, hcongr, Polynomial.reconstruct_eq_constantCoeff_of_eval_eq hinj hdeg]

end Consistency

section Privacy

/-- Upper-triangular non-secret coefficient indices `(fst, snd)` with `fst ≤ snd` and
`(fst, snd) ≠ (0, 0)`. -/
@[ext]
structure SymBivarIndex (t : ℕ) where
  /-- First polynomial degree index. -/
  fst : Fin (t + 1)
  /-- Second polynomial degree index (`fst ≤ snd`). -/
  snd : Fin (t + 1)
  /-- Upper-triangular constraint. -/
  le : fst ≤ snd
  /-- Excludes the secret entry `(0, 0)`. -/
  ne_zero : (fst, snd) ≠ (0, 0)
  deriving DecidableEq

instance (t : ℕ) : Fintype (SymBivarIndex t) :=
  Fintype.ofEquiv { p : Fin (t + 1) × Fin (t + 1) // p.fst ≤ p.snd ∧ p ≠ (0, 0) }
    { toFun := fun ⟨⟨i, j⟩, hle, hne⟩ => ⟨i, j, hle, hne⟩
      invFun := fun idx => ⟨(idx.fst, idx.snd), idx.le, idx.ne_zero⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun idx => by cases idx; rfl }

/-- Non-secret symmetric polynomial randomness: one field element per upper-triangular index
`SymBivarIndex t`. -/
abbrev SymBivarRandomness (F : Type*) (t : ℕ) := SymBivarIndex t → F

private def coeffOfSecret {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t)
    (i j : Fin (t + 1)) : F :=
  if h0 : (i, j) = (0, 0) then s
  else if hle : i ≤ j then r ⟨i, j, hle, h0⟩
  else r ⟨j, i, le_of_not_ge hle,
    fun h => h0 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩

private theorem coeffOfSecret_symm {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t)
    (i j : Fin (t + 1)) :
    coeffOfSecret s r i j = coeffOfSecret s r j i := by
  unfold coeffOfSecret
  by_cases h0 : (i, j) = (0, 0)
  · have h0' : (j, i) = (0, 0) := Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)
    simp only [h0, h0', ↓reduceDIte]
  · have h0' : (j, i) ≠ (0, 0) := fun h => h0 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    simp only [h0, h0', ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases hle : i ≤ j
      · have hjni : ¬ j ≤ i := not_le.mpr (lt_of_le_of_ne hle hij)
        simp only [hle, hjni, ↓reduceDIte]
      · have hjle : j ≤ i := le_of_not_ge hle
        simp only [hle, hjle, ↓reduceDIte]

/-- Construct the symmetric degree-`(t, t)` bivariate polynomial with secret `s` and
upper-triangular non-secret coefficients `r`. -/
def ofSecret {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t) : SymBivarPoly F t where
  coeff := coeffOfSecret s r
  symm := coeffOfSecret_symm s r

@[simp] theorem secret_ofSecret {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t) :
    (ofSecret s r).secret = s := by
  unfold ofSecret secret coeffOfSecret
  rfl

private theorem coeff_ofSecret_le {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t)
    (idx : SymBivarIndex t) :
    (ofSecret s r).coeff idx.fst idx.snd = r idx := by
  simp only [ofSecret, coeffOfSecret, dite_eq_right idx.ne_zero, dite_eq_left idx.le]

theorem ofSecret_add {F : Type*} [Add F] {t : ℕ} (s₁ s₂ : F)
    (r₁ r₂ : SymBivarRandomness F t) :
    ofSecret (s₁ + s₂) (r₁ + r₂) = ofSecret s₁ r₁ + ofSecret s₂ r₂ := by
  ext i j
  simp only [ofSecret, coeffOfSecret, coeff_add, Pi.add_apply]
  split_ifs <;> rfl

private theorem ofSecret_secret_coeff {F : Type*} {t : ℕ} (P : SymBivarPoly F t) :
    ofSecret P.secret (fun idx => P.coeff idx.fst idx.snd) = P := by
  ext i j
  simp only [ofSecret, coeffOfSecret, secret]
  split_ifs with h0 hle
  · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩; rfl
  · rfl
  · exact (P.symm i j).symm

private def equivProd (F : Type*) (t : ℕ) :
    SymBivarPoly F t ≃ F × SymBivarRandomness F t where
  toFun P := (P.secret, fun idx => P.coeff idx.fst idx.snd)
  invFun sr := ofSecret sr.fst sr.snd
  left_inv P := ofSecret_secret_coeff P
  right_inv sr := by
    ext
    · exact secret_ofSecret sr.fst sr.snd
    · exact coeff_ofSecret_le sr.fst sr.snd _

instance {F : Type*} [Fintype F] {t : ℕ} : Fintype (SymBivarPoly F t) :=
  Fintype.ofEquiv (F × SymBivarRandomness F t)
    { toFun := fun sr => ofSecret sr.fst sr.snd
      invFun := fun P => (P.secret, fun idx => P.coeff idx.fst idx.snd)
      left_inv := fun sr => by ext <;> simp [secret_ofSecret, coeff_ofSecret_le]
      right_inv := fun P => by exact ofSecret_secret_coeff P }

/-- Normalized symmetric degree-`(t, t)` bivariate polynomial vanishing on every row `i ∈ T`
whenever `T.card ≤ params.threshold` while having constant-term secret `1`. -/
noncomputable def vanishSym {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (T : Finset Party) :
    SymBivarPoly F params.threshold :=
  let v := _root_.Lagrange.nodal T params.point
  rankOne ((v.eval 0)⁻¹ • v)

/-- `vanishSym params T` has constant-term secret `1`. -/
theorem secret_vanishSym {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (T : Finset Party) :
    (vanishSym params T).secret = 1 := by
  have hv0 : (_root_.Lagrange.nodal T params.point).eval 0 ≠ 0 :=
    _root_.Lagrange.eval_nodal_not_at_node fun i _ => (params.point_nonzero i).symm
  rw [vanishSym, secret, coeff_rankOne, Fin.val_zero, _root_.Polynomial.coeff_zero_eq_eval_zero,
    _root_.Polynomial.eval_smul, smul_eq_mul, inv_mul_cancel₀ hv0, mul_one]

/-- Every party `i ∈ T` receives the zero row polynomial from `vanishSym params T` whenever
`T.card ≤ params.threshold`. -/
theorem rowPoly_vanishSym {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) {T : Finset Party} (hT : T.card ≤ params.threshold)
    {i : Party} (hi : i ∈ T) :
    (vanishSym params T).rowPoly (params.point i) = 0 := by
  have hdeg : (((_root_.Lagrange.nodal T params.point).eval 0)⁻¹ •
      _root_.Lagrange.nodal T params.point).natDegree ≤ params.threshold :=
    (_root_.Polynomial.natDegree_smul_le _ _).trans (_root_.Lagrange.natDegree_nodal.le.trans hT)
  rw [vanishSym, rowPoly_rankOne hdeg, _root_.Polynomial.eval_smul, smul_eq_mul,
    _root_.Lagrange.eval_nodal_at_node hi, mul_zero, zero_smul]

/-- Exact `t`-threshold sub-share polynomial invariance under `ofSecret` (building block toward
#5684): for any unauthorized coalition `T` (`T.card ≤ params.threshold`), sampling a uniform
symmetric degree-`(t, t)` bivariate polynomial conditioned on `secret = s` produces a joint
distribution on the entire univariate sub-share polynomials `{rowPoly (params.point i) : i ∈ T}`
that is independent of `s`. -/
theorem uniformOfFintype_map_rowPoly_eq {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] (params : Params F Party) (T : Finset Party)
    (hT : T.card ≤ params.threshold) (s₁ s₂ : F) :
    (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness F params.threshold)).map
        (fun r (i : T) => (ofSecret s₁ r).rowPoly (params.point i)) =
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness F params.threshold)).map
        (fun r (i : T) => (ofSecret s₂ r).rowPoly (params.point i)) := by
  let Δ : SymBivarPoly F params.threshold := (s₂ - s₁) • vanishSym params T
  let rΔ : SymBivarRandomness F params.threshold := fun idx => Δ.coeff idx.fst idx.snd
  have hshift :
      (fun r (i : T) => (ofSecret s₂ (r + rΔ)).rowPoly (params.point i)) =
        fun r (i : T) => (ofSecret s₁ r).rowPoly (params.point i) := by
    ext r i
    have hpoly : ofSecret s₂ (r + rΔ) = ofSecret s₁ r + Δ := by
      have hsec : s₂ = s₁ + (s₂ - s₁) := (add_sub_cancel s₁ s₂).symm
      have heq : ofSecret (s₂ - s₁) rΔ = Δ := by
        have hΔsec : Δ.secret = s₂ - s₁ := by
          simp only [Δ, secret_smul, secret_vanishSym, smul_eq_mul, mul_one]
        simpa only [← hΔsec] using ofSecret_secret_coeff Δ
      conv_lhs => rw [hsec, ofSecret_add, heq]
    rw [hpoly, rowPoly_add]
    simp only [Δ, rowPoly_smul, rowPoly_vanishSym params hT i.property, smul_zero, add_zero]
  rw [← hshift]
  relabel_uniform (Equiv.addRight rΔ)

/-- Unconditioned marginal equivalence for `ofSecret` on unauthorized coalitions (building block
toward #5684): for any `s : F` and `T` with `T.card ≤ params.threshold`, the sub-share polynomial
view when sharing `s` equals the marginal view of an unconditioned uniform
`SymBivarPoly F params.threshold`. -/
theorem uniformOfFintype_map_rowPoly_eq_unconditioned {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] (params : Params F Party) (T : Finset Party)
    (hT : T.card ≤ params.threshold) (s : F) :
    (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness F params.threshold)).map
        (fun r (i : T) => (ofSecret s r).rowPoly (params.point i)) =
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarPoly F params.threshold)).map
        (fun P (i : T) => P.rowPoly (params.point i)) := by
  trans (Cslib.Probability.PMF.uniformOfFintype F).bind fun s₀ =>
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness F params.threshold)).map
        (fun r (i : T) => (ofSecret s₀ r).rowPoly (params.point i))
  · drop_uniform ← with s₀
    exact (uniformOfFintype_map_rowPoly_eq params T hT s₀ s).symm
  · relabel_uniform (equivProd F params.threshold).symm

end Privacy

end SymBivarPoly

end Cslib.Crypto.Protocols.SecretSharing.Shamir
