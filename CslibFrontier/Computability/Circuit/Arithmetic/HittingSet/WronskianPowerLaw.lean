/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.Derivation.Wronskian
public import Mathlib.Algebra.Polynomial.Derivation
import CslibFrontier.Foundations.Algebra.LargeChar
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Foundations.Data.Polynomial.CoeffProd
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Degree-bounded polynomial Wronskians and Newman–Slater power-sum impossibility

Establishes the positive-characteristic degree-bounded Wronskian criterion and the
Newman–Slater Wronskian impossibility theorem [NewmanSlater1979] for vanishing `d`-th power sums of
univariate polynomials over an arbitrary field `F`:

1. **Degree-bounded Wronskian nonvanishing (`wronskian_ne_zero_of_natDegree_le`):** if
   `f : Fin m → F[X]` is `F`-linearly independent with `∀ j, (f j).natDegree ≤ N` and
   `ringChar F = 0 ∨ N < ringChar F`, then the classical Wronskian of `f` is nonzero. Column
   echelonization reduces to distinct degrees without changing the determinant, where the top
   coefficient factors as `(∏ leadingCoeff) * det (vandermonde d)`.
2. **Power-sum Wronskian divisibility and degree bounds (`pow_sub_dvd_iterate_derivative_pow`,
   `wronskian_powerOmit_dvd_wronskian_powerOmit`, `prod_pow_dvd_wronskian_powerOmit`,
   `natDegree_wronskian_powerOmit_add_le`):** over any commutative ring `F` (and commutative
   semiring for `pow_sub_dvd_iterate_derivative_pow`), for a vanishing sum
   `∑ j, C (c j) * (u j) ^ d = 0`, all omitted-index Wronskians divide one another, each is
   divisible by `(∏ i, u (b.succAbove i)) ^ (d - (m - 1))`, and its degree satisfies
   `(W a).natDegree + m * (m - 1) / 2 ≤ d * ∑ i, (u (a.succAbove i)).natDegree`.
3. **Newman–Slater impossibility (`newmanSlaterWronskian_impossible`):** following
   [NewmanSlater1979], global coprimality lifts per-omission divisibility via
   `UniqueFactorizationMonoid.normalizedFactors` multiplicity counts to
   `(∏ j, u j) ^ (d - (m - 1)) ∣ W a`, refuting `max 1 ((m + 1) * (m - 1)) ≤ d`.

## Main definitions

* `Cslib.Circuits.Arithmetic.powerOmit`: omitted-index family
  `i ↦ C (c (a.succAbove i)) * (u (a.succAbove i)) ^ d` in `F[X]`.

## Main results

* `Cslib.Circuits.Arithmetic.wronskian_ne_zero_of_natDegree_le`: Wronskian nonvanishing over
  characteristic `0` or characteristic exceeding the degree bound `N`.
* `Cslib.Circuits.Arithmetic.pow_sub_dvd_iterate_derivative_pow`: `p ^ (d - k) ∣ ∂^k (p ^ d)`.
* `Cslib.Circuits.Arithmetic.wronskian_powerOmit_dvd_wronskian_powerOmit`: omitted-index
  Wronskians of a vanishing power sum are associates.
* `Cslib.Circuits.Arithmetic.prod_pow_dvd_wronskian_powerOmit`: column-power divisibility of an
  omitted-index Wronskian.
* `Cslib.Circuits.Arithmetic.natDegree_wronskian_powerOmit_add_le`: Laplace row-degree upper bound
  on an omitted-index Wronskian.
* `Cslib.Circuits.Arithmetic.newmanSlaterWronskian_impossible`: no minimal globally coprime
  vanishing sum of `m + 1` non-all-constant `d`-th powers exists when
  `max 1 ((m + 1) * (m - 1)) ≤ d` and `ringChar F = 0 ∨ d * D < ringChar F` [NewmanSlater1979].

## References

* [D. J. Newman, M. Slater, *Waring's Problem for the Ring of Polynomials*][NewmanSlater1979]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset Matrix UniqueFactorizationMonoid Cslib.ForMathlib.Derivation
open scoped Polynomial

/-- Omitted-index family `i ↦ C (c (a.succAbove i)) * (u (a.succAbove i)) ^ d` in `F[X]`. -/
@[expose] noncomputable def powerOmit {F : Type*} [CommSemiring F] {m : ℕ} (d : ℕ)
    (c : Fin (m + 1) → F) (u : Fin (m + 1) → F[X]) (a : Fin (m + 1)) (i : Fin m) : F[X] :=
  Polynomial.C (c (a.succAbove i)) * (u (a.succAbove i)) ^ d

private lemma wronskian_term_coeff_top {F : Type*} [Field F] {m : ℕ}
    (e : Fin m → F[X]) (σ : Equiv.Perm (Fin m)) :
    (∏ j : Fin m, ((Polynomial.derivative' (R := F)).wronskianMatrix e) (σ j) j).coeff
        ((∑ j : Fin m, (e j).natDegree) - m * (m - 1) / 2) =
      (∏ j : Fin m, (e j).leadingCoeff) *
        ∏ j : Fin m, (((e j).natDegree).descFactorial (σ j : ℕ) : F) := by
  by_cases hall : ∀ j : Fin m, (σ j : ℕ) ≤ (e j).natDegree
  · have hM : (∑ j, (e j).natDegree) - m * (m - 1) / 2 = ∑ j, ((e j).natDegree - (σ j : ℕ)) :=
      Nat.sub_eq_of_eq_add <| by
        rw [← show ∑ j, (σ j : ℕ) = m * (m - 1) / 2 by
          rw [Equiv.sum_comp σ (fun i : Fin m => (i : ℕ)),
            Fin.sum_univ_eq_sum_range (fun x : ℕ => x), Finset.sum_range_id], ← sum_add_distrib]
        exact sum_congr rfl fun j _ => (Nat.sub_add_cancel (hall j)).symm
    rw [hM, Polynomial.coeff_prod_sum_of_natDegree_le univ
      (fun j => ((Polynomial.derivative' (R := F)).wronskianMatrix e) (σ j) j)
      (fun j => (e j).natDegree - (σ j : ℕ))
      (fun j _ => Polynomial.natDegree_iterate_derivative (e j) (σ j)), ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by
      simpa only [Derivation.wronskianMatrix, Matrix.of_apply, nsmul_eq_mul,
        Nat.sub_add_cancel (hall j), Polynomial.leadingCoeff,
        mul_comm (((e j).natDegree).descFactorial _ : F),
        show (⇑(Polynomial.derivative' (R := F))) = Polynomial.derivative from rfl] using
        Polynomial.coeff_iterate_derivative (k := (σ j : ℕ)) (e j) ((e j).natDegree - σ j)
  · obtain ⟨j₀, hj₀⟩ := not_forall.1 hall
    rw [prod_eq_zero (mem_univ j₀) (Polynomial.iterate_derivative_eq_zero (not_le.1 hj₀)),
      Polynomial.coeff_zero,
      prod_eq_zero (f := fun j => ((e j).natDegree.descFactorial (σ j) : F)) (mem_univ j₀)
        (by rw [Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 hj₀), Nat.cast_zero]), mul_zero]

private lemma wronskian_ne_zero_of_distinct_deg {F : Type*} [Field F] {m N : ℕ}
    (e : Fin m → F[X]) (he0 : ∀ j, e j ≠ 0) (hdegN : ∀ j, (e j).natDegree ≤ N)
    (hinj : Function.Injective fun j => (e j).natDegree)
    (hchar : ringChar F = 0 ∨ N < ringChar F) :
    wronskian (Polynomial.derivative' (R := F)) e ≠ 0 := by
  have hcoeff : (wronskian (Polynomial.derivative' (R := F)) e).coeff
      ((∑ j, (e j).natDegree) - m * (m - 1) / 2) = (∏ j, (e j).leadingCoeff) *
        (of fun i j : Fin m => (descPochhammer F (j : ℕ)).eval ((e i).natDegree : F)).det := by
    rw [wronskian, Matrix.det_apply', Polynomial.finsetSum_coeff, ← Matrix.det_transpose]
    simp_rw [Polynomial.coeff_intCast_mul, wronskian_term_coeff_top]
    sum_ring [Matrix.det_apply', Matrix.of_apply, Matrix.transpose_apply,
      descPochhammer_eval_eq_descFactorial]
  have hdet_ne :
      (of fun i j : Fin m => (descPochhammer F (j : ℕ)).eval ((e i).natDegree : F)).det ≠ 0 := by
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
      (fun j => by simp) (fun j => monic_descPochhammer F _), Matrix.det_vandermonde_ne_zero_iff]
    exact fun j k hjk => hinj (CharZeroOrGt.natCast_eq_imp_eq hchar (hdegN j) (hdegN k) hjk)
  exact fun hW0 => mul_ne_zero
    (prod_ne_zero_iff.2 fun j _ => Polynomial.leadingCoeff_ne_zero.2 (he0 j)) hdet_ne
    (by rw [← hcoeff, hW0, Polynomial.coeff_zero])

/-- Over any field `F`, an `F`-linearly independent family of polynomials of degree `≤ N` has
nonzero Wronskian whenever `ringChar F = 0 ∨ N < ringChar F`. -/
theorem wronskian_ne_zero_of_natDegree_le {F : Type*} [Field F] {m N : ℕ}
    (f : Fin m → F[X]) (hf : LinearIndependent F f) (hdeg : ∀ j, (f j).natDegree ≤ N)
    (hchar : ringChar F = 0 ∨ N < ringChar F) :
    wronskian (Polynomial.derivative' (R := F)) f ≠ 0 := by
  classical
  induction hS : ∑ j, (f j).natDegree using Nat.strong_induction_on generalizing f with
  | ind S ih =>
    by_cases hinj : Function.Injective fun j => (f j).natDegree
    · exact wronskian_ne_zero_of_distinct_deg f hf.ne_zero hdeg hinj hchar
    · obtain ⟨j, k, hdeq, hjk⟩ : ∃ j k, (f j).natDegree = (f k).natDegree ∧ j ≠ k := by
        simpa [Function.Injective] using hinj
      let c : F := (f k).leadingCoeff / (f j).leadingCoeff
      let f' : Fin m → F[X] := Function.update f k (f k - c • f j)
      have hli' : LinearIndependent F f' := Fintype.linearIndependent_iff.2 fun g hg => by
        have h0 := Fintype.linearIndependent_iff.1 hf
          (fun i => g i - if i = j then g k * c else 0) <| by
          rw [← hg, Finset.sum_apply_update_eq_add_sub_of_mem (mem_univ k) (fun i x => g i • x)]
          simp only [sub_smul, sum_sub_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ,
            ↓reduceIte, smul_sub, mul_smul]
          abel
        exact fun i => by simpa [show g k = 0 by simpa [hjk.symm] using h0 k] using h0 i
      have hfk : (f' k).natDegree < (f k).natDegree := lt_of_le_of_ne
        (by
          simpa only [f', Function.update_self] using (Polynomial.natDegree_sub_le _ _).trans
            (max_le le_rfl ((Polynomial.natDegree_smul_le _ _).trans hdeq.le)))
        fun heq => Polynomial.leadingCoeff_ne_zero.2 (hli'.ne_zero k) <| by
          rw [Polynomial.leadingCoeff, heq, show f' k = f k - c • f j from Function.update_self ..,
            Polynomial.coeff_sub, Polynomial.coeff_natDegree, ← hdeq]
          simp [Polynomial.smul_eq_C_mul, c,
            div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.2 (hf.ne_zero j))]
      have hW_eq : wronskian (Polynomial.derivative' (R := F)) f' =
          wronskian (Polynomial.derivative' (R := F)) f := by
        rw [wronskian, wronskian, ← Matrix.det_updateCol_add_smul_self
          ((Polynomial.derivative' (R := F)).wronskianMatrix f) hjk.symm (-Polynomial.C c)]
        refine congrArg Matrix.det <| Matrix.ext fun i l => ?_
        rcases eq_or_ne l k with rfl | hlk
        · simp only [Derivation.wronskianMatrix, Matrix.of_apply, Matrix.updateCol_self, f',
            Function.update_self, smul_eq_mul, ← pow_apply_eq_iterate, map_sub, map_smul,
            show (⇑(Polynomial.derivative' (R := F))) = Polynomial.derivative from rfl]
          rw [Polynomial.smul_eq_C_mul]
          ring
        · simp [Derivation.wronskianMatrix, f', hlk]
      exact hW_eq ▸ ih _ (hS ▸ sum_lt_sum
        (fun i _ => by rcases eq_or_ne i k with rfl | h <;> [exact hfk.le; simp [f', h]])
        ⟨k, mem_univ k, hfk⟩) f' hli' (fun i => by
        rcases eq_or_ne i k with rfl | h <;> [exact hfk.le.trans (hdeg i); simp [f', h, hdeg i]])
        rfl

/-- For every polynomial `p` and integers `k, d`, `p ^ (d - k)` divides the `k`-th derivative of
`p ^ d`. -/
theorem pow_sub_dvd_iterate_derivative_pow {F : Type*} [CommSemiring F] (p : F[X]) :
    ∀ k d : ℕ, p ^ (d - k) ∣ Polynomial.derivative^[k] (p ^ d)
  | 0, d => by simp
  | k + 1, d => by
    obtain ⟨q, hq⟩ := pow_sub_dvd_iterate_derivative_pow p k d
    rw [Function.iterate_succ_apply', hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
    exact dvd_add ⟨Polynomial.C ((d - k : ℕ) : F) * p.derivative * q, by rw [Nat.sub_sub]; ring⟩
      (dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.sub_le_sub_left (Nat.le_succ k) d)) _)

/-- In any vanishing power sum `∑ j, C (c j) * (u j) ^ d = 0`, all omitted-index Wronskians
divide one another (they agree up to sign). -/
theorem wronskian_powerOmit_dvd_wronskian_powerOmit {F : Type*} [CommRing F] {m d : ℕ}
    {c : Fin (m + 1) → F} {u : Fin (m + 1) → F[X]}
    (hsum : ∑ j, Polynomial.C (c j) * (u j) ^ d = 0) (a b : Fin (m + 1)) :
    wronskian (Polynomial.derivative' (R := F)) (powerOmit d c u b) ∣
      wronskian (Polynomial.derivative' (R := F)) (powerOmit d c u a) :=
  if hab : a = b then hab ▸ dvd_rfl else by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
    have hfa : Polynomial.C (c a) * (u a) ^ d =
        - ∑ l : Fin m, Polynomial.C (c (a.succAbove l)) * (u (a.succAbove l)) ^ d :=
      eq_neg_of_add_eq_zero_left
        (by rwa [← Fin.sum_univ_succAbove (fun j => Polynomial.C (c j) * (u j) ^ d) a])
    choose τ hτ using fun l : Fin m => Fin.exists_succAbove_eq
      (show Equiv.swap a b (a.succAbove l) ≠ b from by simp [Equiv.swap_apply_eq_iff])
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective τ <| Finite.injective_iff_bijective.1
      fun _ _ h => Fin.succAbove_right_injective <|
        (Equiv.swap a b).injective (by rw [← hτ, ← hτ, h])
    let Ma := (Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u a)
    let Mb := (Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u b)
    have hmat : Mb.submatrix id σ = Ma.updateCol k (fun i => ∑ l, (-1 : F[X]) • Ma i l) := by
      refine Matrix.ext fun i l => ?_
      rcases eq_or_ne l k with rfl | hl
      · simp [Ma, Mb, Derivation.wronskianMatrix, powerOmit,
          show b.succAbove (σ l) = a by simpa [σ, hk] using hτ l,
          show (⇑(Polynomial.derivative' (R := F))) = Polynomial.derivative from rfl,
          hfa, ← pow_apply_eq_iterate]
      · have hidx : b.succAbove (σ l) = a.succAbove l := by
          simpa [σ, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne a l)
            (fun h => hl (Fin.succAbove_right_injective (h.trans hk.symm)))] using hτ l
        simp [Ma, Mb, Derivation.wronskianMatrix, powerOmit, hl, hidx]
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_permute', Matrix.det_updateCol_sum] at hdet
    exact ⟨-((Equiv.Perm.sign σ : ℤ) : F[X]), by
      simpa [wronskian, Ma, Mb, mul_comm] using (congrArg (- ·) hdet).symm⟩

/-- Column-power divisibility: `(∏ i, u (b.succAbove i)) ^ (d - (m - 1))` divides the omitted-index
Wronskian `W b`. -/
theorem prod_pow_dvd_wronskian_powerOmit {F : Type*} [CommRing F] {m d : ℕ}
    (c : Fin (m + 1) → F) (u : Fin (m + 1) → F[X]) (b : Fin (m + 1)) :
    (∏ i : Fin m, u (b.succAbove i)) ^ (d - (m - 1)) ∣
      wronskian (Polynomial.derivative' (R := F)) (powerOmit d c u b) := by
  choose Q hQ using fun i j : Fin m =>
    show u (b.succAbove j) ^ (d - (m - 1)) ∣
        ((Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u b)) i j by
      change _ ∣ Polynomial.derivative^[i]
        (Polynomial.C (c (b.succAbove j)) * u (b.succAbove j) ^ d)
      rw [Polynomial.iterate_derivative_C_mul]
      exact dvd_mul_of_dvd_right
        ((pow_dvd_pow _ (by omega)).trans (pow_sub_dvd_iterate_derivative_pow _ i d)) _
  refine ⟨(Matrix.of Q).det, ?_⟩
  rw [wronskian, show (Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u b) =
      Matrix.of Q * Matrix.diagonal (fun j : Fin m => u (b.succAbove j) ^ (d - (m - 1))) from
    Matrix.ext fun i j => by simp [Matrix.mul_diagonal, hQ, mul_comm],
    Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow, mul_comm]

/-- Laplace row-degree upper bound on a nonzero omitted-index Wronskian. -/
theorem natDegree_wronskian_powerOmit_add_le {F : Type*} [CommRing F] {m d : ℕ}
    {c : Fin (m + 1) → F} {u : Fin (m + 1) → F[X]} (a : Fin (m + 1))
    (hWne : wronskian (Polynomial.derivative' (R := F)) (powerOmit d c u a) ≠ 0) :
    (wronskian (Polynomial.derivative' (R := F)) (powerOmit d c u a)).natDegree +
        m * (m - 1) / 2 ≤ d * ∑ j : Fin m, (u (a.succAbove j)).natDegree := by
  classical
  let M := (Polynomial.derivative' (R := F)).wronskianMatrix (powerOmit d c u a)
  let Pσ : Equiv.Perm (Fin m) → F[X] := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : F[X]) * ∏ j : Fin m, M (σ j) j
  have hWeq : wronskian (Polynomial.derivative' (R := F)) (powerOmit d c u a) = ∑ σ, Pσ σ :=
    Matrix.det_apply' M
  have hterm (σ : Equiv.Perm (Fin m)) (hne : Pσ σ ≠ 0) :
      (Pσ σ).natDegree + m * (m - 1) / 2 ≤ d * ∑ j : Fin m, (u (a.succAbove j)).natDegree := by
    have hdeg (j : Fin m) : (M (σ j) j).natDegree + σ j ≤ d * (u (a.succAbove j)).natDegree := by
      have h1 : (M (σ j) j).natDegree ≤ (powerOmit d c u a j).natDegree - (σ j : ℕ) :=
        Polynomial.natDegree_iterate_derivative _ _
      have h2 : (powerOmit d c u a j).natDegree ≤ d * (u (a.succAbove j)).natDegree :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_pow_le
      have h3 : (σ j : ℕ) ≤ (powerOmit d c u a j).natDegree := not_lt.1 fun hlt =>
        hne (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j)
          (Polynomial.iterate_derivative_eq_zero hlt)))
      omega
    have hPdeg : (Pσ σ).natDegree ≤ ∑ j, (M (σ j) j).natDegree :=
      Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_prod_le _ _)
    have hle := (sum_le_sum fun j (_ : j ∈ univ) => hdeg j).trans_eq (mul_sum univ _ _).symm
    rw [sum_add_distrib, Equiv.sum_comp σ (fun i : Fin m => (i : ℕ)),
      Fin.sum_univ_eq_sum_range (fun x : ℕ => x), Finset.sum_range_id] at hle
    omega
  obtain ⟨σ₀, -, hσ₀⟩ := exists_ne_zero_of_sum_ne_zero (hWeq ▸ hWne)
  have hsum_le := Polynomial.natDegree_sum_le_of_forall_le univ Pσ
    (n := d * ∑ j : Fin m, (u (a.succAbove j)).natDegree - m * (m - 1) / 2) fun σ _ =>
    if h : Pσ σ = 0 then by simp [h] else Nat.le_sub_of_add_le (hterm σ h)
  have := hterm σ₀ hσ₀
  rw [hWeq]
  omega

/-- **Newman–Slater Wronskian impossibility** [NewmanSlater1979]: global coprimality lifts
per-omission Wronskian divisibility via `normalizedFactors` multiplicity counts to
`(∏ j, u j) ^ (d - (m - 1)) ∣ W a`, refuting any minimal vanishing sum of `m + 1` non-all-constant
`d`-th powers when `max 1 ((m + 1) * (m - 1)) ≤ d` and `ringChar F = 0 ∨ d * D < ringChar F`. -/
theorem newmanSlaterWronskian_impossible {F : Type*} [Field F] {m d D : ℕ}
    {c : Fin (m + 1) → F} {u : Fin (m + 1) → F[X]} (hm : 1 ≤ m)
    (hd : max 1 ((m + 1) * (m - 1)) ≤ d)
    (hD : ∀ j, (u j).natDegree ≤ D) (hpos : ∃ a, 1 ≤ (u a).natDegree)
    (hcop : ∀ q : F[X], Irreducible q → ∃ b, ¬ q ∣ u b)
    (hchar : ringChar F = 0 ∨ d * D < ringChar F)
    (hsum : ∑ j, Polynomial.C (c j) * (u j) ^ d = 0)
    (hmin : ∀ a, LinearIndependent F (powerOmit d c u a)) : False := by
  classical
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hu0 : ∀ j : Fin (m + 1), u j ≠ 0 := fun j huj => by
    obtain ⟨a, haj⟩ := exists_ne j
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq haj.symm
    exact (hmin a).ne_zero i (by simp [powerOmit, hi, huj, zero_pow (by omega : d ≠ 0)])
  obtain ⟨a, -, ha_max⟩ := exists_max_image univ (fun j => (u j).natDegree) univ_nonempty
  set W : F[X] := wronskian (Polynomial.derivative' (R := F)) (powerOmit d c u a)
  have hW0 : W ≠ 0 := wronskian_ne_zero_of_natDegree_le (powerOmit d c u a) (hmin a)
    (fun i => (Polynomial.natDegree_C_mul_le _ _).trans <|
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left d (hD _))) hchar
  have hfull : (∏ j : Fin (m + 1), u j) ^ (d - (m - 1)) ∣ W := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ (prod_ne_zero_iff.2 fun j _ => hu0 j)) hW0, Multiset.le_iff_count]
    intro q
    by_cases hq : q ∈ normalizedFactors ((∏ j : Fin (m + 1), u j) ^ (d - (m - 1)))
    · obtain ⟨b, hb⟩ := hcop q (irreducible_of_normalized_factor q hq)
      have hp0 : (∏ i : Fin m, u (b.succAbove i)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hu0 _
      have hdiv := (prod_pow_dvd_wronskian_powerOmit c u b).trans
        (wronskian_powerOmit_dvd_wronskian_powerOmit hsum a b)
      simpa [Fin.prod_univ_succAbove u b, normalizedFactors_pow, normalizedFactors_mul (hu0 b) hp0,
        Multiset.count_eq_zero.2 fun hm' => hb (dvd_of_mem_normalizedFactors hm')] using
        Multiset.le_iff_count.1 ((dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ hp0) hW0).1 hdiv) q
    · exact (Multiset.count_eq_zero.2 hq).symm ▸ Nat.zero_le _
  have hlow : (d - (m - 1)) * ∑ j, (u j).natDegree ≤ W.natDegree := by
    simpa [Polynomial.natDegree_pow, Polynomial.natDegree_prod _ _ fun j _ => hu0 j] using
      Polynomial.natDegree_le_of_dvd hfull hW0
  have hsplit := (Fin.sum_univ_succAbove (fun j => (u j).natDegree) a).symm
  have hsum_le : ∑ j, (u j).natDegree ≤ (m + 1) * (u a).natDegree :=
    (sum_le_sum fun j _ => ha_max j (mem_univ j)).trans_eq (by simp)
  have ha_pos : 1 ≤ (u a).natDegree := hpos.elim fun a₀ ha₀ => ha₀.trans (ha_max a₀ (mem_univ a₀))
  have hup : W.natDegree + m * (m - 1) / 2 ≤ d * ∑ j : Fin m, (u (a.succAbove j)).natDegree :=
    natDegree_wronskian_powerOmit_add_le a hW0
  have hcancel : (d - (m - 1)) * ∑ j, (u j).natDegree + (m - 1) * ∑ j, (u j).natDegree =
      d * ∑ j, (u j).natDegree := by
    rw [← add_mul, Nat.sub_add_cancel (by nlinarith [le_max_right 1 ((m + 1) * (m - 1))])]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.sub_self, Nat.sub_zero, Nat.mul_zero, Nat.zero_div, add_zero] at hlow hup
    nlinarith
  · have htri : 1 ≤ m * (m - 1) / 2 :=
      Nat.div_pos (Nat.mul_le_mul (show 2 ≤ m by omega) (show 1 ≤ m - 1 by omega)) two_pos
    nlinarith [le_max_right 1 ((m + 1) * (m - 1))]

end Cslib.Circuits.Arithmetic
