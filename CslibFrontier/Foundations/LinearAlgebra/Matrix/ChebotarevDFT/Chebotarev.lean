/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Chebotarev's prime-DFT minor theorem

Purely algebraic formalization (without `Real` or `Complex`) of Chebotarev's theorem on the
nonsingularity of all minors of prime-order discrete Fourier transform matrices over fields of
characteristic zero, together with the composite singularity obstruction and characteristic-zero
total-regularity dichotomy.

## Main definitions

* `Cslib.ForMathlib.Matrix.rootDFTMatrix`: the `n × n` discrete Fourier transform matrix
  `(i, j) ↦ ζ ^ (i.val * j.val)`.
* `Cslib.ForMathlib.Matrix.shiftedDFTDetPoly`: the shifted-Taylor determinant polynomial
  `det ((1 + X) ^ (u a * v b))` in `ℤ[X]`.
* `Cslib.ForMathlib.Matrix.primeCyclotomicRat`: the `p`-th cyclotomic polynomial `∑ s < p, X ^ s` in
  `ℚ[X]`.

## Main results

* `Cslib.ForMathlib.Matrix.ringChar_ne_of_isPrimitiveRoot_prime`: a field with a primitive `p`-th
  root of unity for
  prime `p` has characteristic distinct from `p`.
* `Cslib.ForMathlib.Matrix.chebotarev_shifted_det_valuation`: shifted-Taylor generalized Vandermonde
  valuation of
  `det ((1 + X) ^ (u a * v b))` in `ℤ[X]`.
* `Cslib.ForMathlib.Matrix.irreducible_primeCyclotomicRat`: Eisenstein irreducibility of
  `primeCyclotomicRat p`
  over `ℚ` for every prime `p`.
* `Cslib.ForMathlib.Matrix.isTotallyRegular_rootDFTMatrix_of_prime`: Chebotarev's theorem over
  characteristic zero.
* `Cslib.ForMathlib.Matrix.not_isTotallyRegular_rootDFTMatrix_of_mul`: explicit singular `2 × 2`
  minor for every
  composite order `a * b` (`2 ≤ a, b`).
* `Cslib.ForMathlib.Matrix.isTotallyRegular_rootDFTMatrix_iff`: characteristic-zero total-regularity
  dichotomy
  (`n = 1 ∨ n.Prime`).

## Implementation notes

* The proof of `Cslib.ForMathlib.Matrix.isTotallyRegular_rootDFTMatrix_of_prime` follows Frenkel's
  shifted-Taylor
  method in `ℤ[X]`: expanding `det ((1 + X) ^ (u a * v b))` via falling-factorial polynomials
  shows vanishing below degree `k.choose 2` and identifies the leading coefficient (up to
  `∏ t < k, t!`) with the product of the `u`- and `v`-Vandermonde determinants. Evaluating at
  `τ = ζ - 1` and dividing by the Eisenstein-irreducible shifted cyclotomic polynomial forces `p`
  to divide that Vandermonde product, contradicting injectivity of `f` and `g` modulo `p`.
* Shared root-of-unity, orthogonality, and cyclotomic irreducibility lemmas used by sibling modules
  in `ChebotarevDFT/` are exposed here to avoid duplication across modules.

## References

* N. G. Chebotarev, 1926 (exact locator not verified offline).
* P. E. Frenkel, *Simple proof of Chebotarev's theorem on roots of unity*, Proc. Amer. Math. Soc.
  132(1):33–35, 2004 (exact locator not verified offline).
* T. Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett.
  12(1):121–127, 2005 (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped BigOperators

section Basic

variable {R : Type*} [CommRing R]

/-- The `n × n` discrete Fourier transform matrix `(i, j) ↦ ζ ^ (i.val * j.val)` over `R`. -/
@[expose] def rootDFTMatrix (R : Type*) [CommRing R] (n : ℕ) (ζ : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ζ ^ (i.val * j.val)

/-- Entry of `rootDFTMatrix` at `(i, j)`. -/
@[simp] theorem rootDFTMatrix_apply (n : ℕ) (ζ : R) (i j : Fin n) :
    rootDFTMatrix R n ζ i j = ζ ^ (i.val * j.val) := rfl

/-- A monic polynomial of positive degree over an integral domain is irreducible if it admits no
factorization into two positive-degree polynomials. -/
theorem irreducible_of_monic_no_nontrivial_factor [IsDomain R]
    {P : Polynomial R} (hmon : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hfac : ∀ A B : Polynomial R, P = A * B →
      A.leadingCoeff * B.leadingCoeff = 1 →
      1 ≤ A.natDegree → 1 ≤ B.natDegree → A.natDegree + B.natDegree = P.natDegree → False) :
    Irreducible P := by
  refine Irreducible.mk (fun hu => ?_) fun A B hAB => ?_
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hboth
  push Not at hboth
  have hA0 : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hmon.ne_zero)
  have hB0 : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hmon.ne_zero)
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hmon.leadingCoeff]
  have hdeg_ge : ∀ X Y : Polynomial R, ¬ IsUnit X → X.leadingCoeff * Y.leadingCoeff = 1 →
      1 ≤ X.natDegree := fun X Y hXu hXY => Nat.pos_of_ne_zero fun hd =>
    hXu (isUnit_iff_exists_inv.mpr ⟨Polynomial.C Y.leadingCoeff, by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, ← Polynomial.C.map_mul,
        show X.coeff 0 = X.leadingCoeff by rw [Polynomial.leadingCoeff, hd], hXY, map_one]⟩)
  exact hfac A B hAB hlc (hdeg_ge A B hboth.1 hlc)
    (hdeg_ge B A hboth.2 (mul_comm A.leadingCoeff B.leadingCoeff ▸ hlc))
    ((Polynomial.natDegree_mul hA0 hB0).symm.trans (congrArg Polynomial.natDegree hAB.symm))

/-- The `1 × 1` DFT matrix is totally regular over every nontrivial commutative ring. -/
theorem isTotallyRegular_rootDFTMatrix_one [Nontrivial R] (ζ : R) :
    (rootDFTMatrix R 1 ζ).IsTotallyRegular := by
  intro k f g hf _
  have hk : k ≤ 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp
  · rw [Matrix.det_unique]
    simp [Fin.eq_zero (f 0), Fin.eq_zero (g 0)]

/-- Over any commutative ring, `rootDFTMatrix R (a * b) ζ` (`2 ≤ a, b`, `ζ ^ (a * b) = 1`) has an
explicit singular `2 × 2` minor on rows `{0, a}` and columns `{0, b}`. -/
theorem not_isTotallyRegular_rootDFTMatrix_of_mul
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {ζ : R} (hζ : ζ ^ (a * b) = 1) :
    ¬ (rootDFTMatrix R (a * b) ζ).IsTotallyRegular := by
  intro hreg
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  have hinj : ∀ x : Fin (a * b), x.val ≠ 0 → Function.Injective ![⟨0, hab_pos⟩, x] :=
    fun x hx i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff]
  refine hreg 2 ![⟨0, hab_pos⟩, ⟨a, by nlinarith⟩] ![⟨0, hab_pos⟩, ⟨b, by nlinarith⟩]
    (hinj ⟨a, by nlinarith⟩ (by omega : (a : ℕ) ≠ 0))
    (hinj ⟨b, by nlinarith⟩ (by omega : (b : ℕ) ≠ 0)) ?_
  rw [Matrix.det_fin_two]
  simp [hζ]

end Basic

section FieldRoots

variable {K : Type*} [Field K]

/-- Any field containing a primitive `p`-th root of unity for prime `p` has characteristic
different from `p`. -/
theorem ringChar_ne_of_isPrimitiveRoot_prime {p : ℕ} (hp : p.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) : ringChar K ≠ p := by
  intro hc
  have hp0 : (p : K) = 0 := @CharP.cast_eq_zero K _ p (hc ▸ ringChar.charP K)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hexp : ζ ^ (m + 1) = (ζ - 1) ^ (m + 1) + 1 := by
    rw [← sub_add_cancel ζ 1, add_pow, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_eq_zero fun k hk => by
        obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero k)
          (Nat.succ_lt_succ (Finset.mem_range.mp hk))
        rw [hq, Nat.cast_mul, hp0, zero_mul, mul_zero]]
    simp [add_comm]
  rw [hζ.pow_eq_one] at hexp
  have hsub0 : (ζ - 1) ^ (m + 1) = 0 := by linear_combination -hexp
  exact hζ.sub_one_ne_zero hp.one_lt (eq_zero_of_pow_eq_zero hsub0)

/-- Character orthogonality for powers of a primitive `m`-th root of unity `ω`. -/
theorem sum_pow_inv_mul_pow_eq {m : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω m) {a b : ℕ} (ha : a < m) (hb : b < m) :
    ∑ j : Fin m, (ω⁻¹) ^ (a * j.val) * ω ^ (b * j.val) = if a = b then (m : K) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  split_ifs with hab
  · subst hab
    simp [hω0]
  · let η : K := (ω⁻¹) ^ a * ω ^ b
    have hηm : η ^ m = 1 := by
      dsimp only [η]
      rw [mul_pow, ← pow_mul, mul_comm a m, pow_mul, inv_pow, hω.pow_eq_one, inv_one,
        one_pow, one_mul, ← pow_mul, mul_comm b m, pow_mul, hω.pow_eq_one, one_pow]
    have hη_ne1 : η ≠ 1 := fun h1 => hab <| (hω.pow_inj hb ha <| by
      calc ω ^ b = ω ^ a * η := by
            dsimp only [η]
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω0, one_pow, one_mul]
        _ = ω ^ a := by rw [h1, mul_one]).symm
    rw [Fin.sum_univ_eq_sum_range (fun s => (ω⁻¹) ^ (a * s) * ω ^ (b * s)) m]
    simpa only [η, mul_pow, ← pow_mul] using
      (geom_sum_eq hη_ne1 m).trans (by rw [hηm, sub_self, zero_div])

end FieldRoots

section ShiftedValuation

private theorem coeff_prod_fin {k : ℕ} (g : Fin k → Polynomial ℤ) (m : ℕ) :
    (∏ a : Fin k, g a).coeff m =
      ∑ r ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (m + 1)).filter
        (fun r => ∑ a : Fin k, r a = m), ∏ a : Fin k, (g a).coeff (r a) := by
  induction k generalizing m with
  | zero =>
    rcases m with _ | m
    · rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · exact fun r _ hr => absurd (funext fun a => Fin.elim0 a) hr
      · exact fun h => absurd (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun a => Fin.elim0 a, by simp⟩) h
    · simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [ih, Finset.mul_sum]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => r 0) (t := Finset.range (m + 1))
      (fun r hr => (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr).1) 0)]
    refine Finset.sum_congr rfl fun r0 hr0 => ?_
    have hr0_le : r0 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
    refine Finset.sum_bij (fun r _ => fun i => r i.succ) ?_ ?_ ?_
      (fun r hr => by rw [Fin.prod_univ_succ, (Finset.mem_filter.mp hr).2])
    · intro r hr
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_succ]
        at hr ⊢
      refine ⟨fun i => ?_, by omega⟩
      have := Finset.single_le_sum (f := fun j : Fin k => r j.succ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      ext a
      exact Fin.cases ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
        (congrFun h) a
    · intro t ht
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ht
      refine ⟨Fin.cons r0 t, ?_, funext fun _ => rfl⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      refine ⟨⟨fun a => Fin.cases (by simp [hr0_le]) (fun i => ?_) a, by omega⟩, trivial⟩
      have := ht.1 i
      simp only [Fin.cons_succ]
      omega

private theorem det_sum_rows {k : ℕ} (t : Fin k → Finset ℕ) (c : Fin k → ℕ → Fin k → ℤ) :
    (Matrix.of fun a b : Fin k => ∑ s ∈ t a, c a s b).det =
      ∑ s ∈ Fintype.piFinset t, (Matrix.of fun a b : Fin k => c a (s a) b).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp_rw [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_univ_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.det_transpose (Matrix.of fun a b : Fin k => c a (s a) b), Matrix.det_apply]
  rfl

private theorem choose_two_le_sum_of_injective {k : ℕ} {s : Fin k → ℕ}
    (hs : Function.Injective s) :
    k.choose 2 ≤ ∑ a : Fin k, s a ∧
      (∑ a : Fin k, s a = k.choose 2 →
        ∃ π : Equiv.Perm (Fin k), ∀ a : Fin k, s a = (π a).val) := by
  let τ : Equiv.Perm (Fin k) := Tuple.sort s
  have hstrict : StrictMono (s ∘ τ) := (Tuple.monotone_sort s).strictMono_of_injective
    (hs.comp τ.injective)
  have hpt : ∀ t : Fin k, t.val ≤ s (τ t) := by
    rintro ⟨n, hn⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hn))
        (hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))))
  have hsum_fin : ∑ t : Fin k, t.val = k.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => t) k, Finset.sum_range_id, Nat.choose_two_right]
  have hsum_eq : ∑ t : Fin k, s (τ t) = ∑ a : Fin k, s a := Equiv.sum_comp τ s
  refine ⟨?_, fun heq => ⟨τ.symm, fun a => ?_⟩⟩
  · rw [← hsum_fin, ← hsum_eq]
    exact Finset.sum_le_sum fun t _ => hpt t
  have hall := (Finset.sum_eq_sum_iff_of_le fun t _ => hpt t).mp
    (hsum_fin.trans (heq.symm.trans hsum_eq.symm))
    (τ.symm a) (Finset.mem_univ _)
  simpa only [Equiv.apply_symm_apply] using hall.symm

private theorem factorial_mul_det_choose_eq {k : ℕ} (u v r : Fin k → ℕ) :
    (∏ a : Fin k, ((r a).factorial : ℤ)) *
        (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det =
      ∑ s ∈ Fintype.piFinset (fun a : Fin k => Finset.range (r a + 1)),
        (∏ a : Fin k, (descPochhammer ℤ (r a)).coeff (s a) * (u a : ℤ) ^ (s a)) *
          (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (s a)).det := by
  rw [← Matrix.det_mul_column]
  have hentry : (Matrix.of fun a b : Fin k =>
      ((r a).factorial : ℤ) * (Matrix.of fun a' b' : Fin k =>
        (((u a' * v b').choose (r a') : ℕ) : ℤ)) a b) =
      Matrix.of fun a b : Fin k => ∑ s ∈ Finset.range (r a + 1),
        ((descPochhammer ℤ (r a)).coeff s * (u a : ℤ) ^ s) * (v b : ℤ) ^ s := by
    ext a b
    simp only [Matrix.of_apply, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← descPochhammer_eval_eq_descFactorial,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (descPochhammer_natDegree ℤ (r a)).le)]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  rw [hentry, det_sum_rows]
  exact Finset.sum_congr rfl fun s _ => Matrix.det_mul_column
    (fun a : Fin k => (descPochhammer ℤ (r a)).coeff (s a) * (u a : ℤ) ^ (s a))
    (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (s a))

private theorem det_pow_eq_zero_of_le_choose_two {k : ℕ} (v : Fin k → ℕ) {r s : Fin k → ℕ}
    (hs : s ∈ Fintype.piFinset fun a : Fin k => Finset.range (r a + 1))
    (hr : ∑ a : Fin k, r a ≤ k.choose 2)
    (hne : ¬ (s = r ∧ ∃ π : Equiv.Perm (Fin k), r = fun a => (π a).val)) :
    (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (s a)).det = 0 := by
  by_cases hinj : Function.Injective s
  · exfalso
    have hs_pt : ∀ a ∈ (Finset.univ : Finset (Fin k)), s a ≤ r a := fun a _ =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hs a))
    obtain ⟨hch, hperm⟩ := choose_two_le_sum_of_injective hinj
    have hs_le : ∑ a : Fin k, s a ≤ ∑ a : Fin k, r a := Finset.sum_le_sum hs_pt
    have hs_sum : ∑ a : Fin k, s a = k.choose 2 := le_antisymm (hs_le.trans hr) hch
    have hsr : s = r := funext fun a =>
      (Finset.sum_eq_sum_iff_of_le hs_pt).mp
        (hs_sum.trans (le_antisymm hr (hch.trans hs_le)).symm) a (Finset.mem_univ a)
    obtain ⟨π, hπ⟩ := hperm hs_sum
    exact hne ⟨hsr, π, hsr ▸ funext hπ⟩
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a₁, a₂, heq, hne_a⟩ := hinj
    exact Matrix.det_zero_of_row_eq hne_a (funext fun b => by simp [heq])

private theorem det_choose_eq_zero_of_not_perm {k : ℕ} (u v r : Fin k → ℕ)
    (hr : ∑ a : Fin k, r a ≤ k.choose 2)
    (hnot : ¬ ∃ π : Equiv.Perm (Fin k), r = fun a => (π a).val) :
    (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det = 0 := by
  have hfac_ne : (∏ a : Fin k, ((r a).factorial : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine (mul_eq_zero.mp ?_).resolve_left hfac_ne
  rw [factorial_mul_det_choose_eq]
  exact Finset.sum_eq_zero fun s hs => by
    rw [det_pow_eq_zero_of_le_choose_two v hs hr (fun h => hnot h.2), mul_zero]

/-- The shifted-Taylor generalized Vandermonde determinant polynomial
`det ((1 + X) ^ (u a * v b))` in `ℤ[X]`. -/
noncomputable abbrev shiftedDFTDetPoly {k : ℕ} (u v : Fin k → ℕ) : Polynomial ℤ :=
  (Matrix.of fun a b : Fin k => (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b)).det

/-- Shifted-Taylor generalized Vandermonde valuation of `det ((1 + X) ^ (u a * v b))` in `ℤ[X]`
(after Frenkel, 2004; exact locator not verified offline). -/
theorem chebotarev_shifted_det_valuation {k : ℕ} (u v : Fin k → ℕ) :
    (∀ m < k.choose 2, (shiftedDFTDetPoly u v).coeff m = 0) ∧
      (∏ t : Fin k, (t.val.factorial : ℤ)) * (shiftedDFTDetPoly u v).coeff (k.choose 2) =
        (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((u b : ℤ) - (u a : ℤ))) *
          (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((v b : ℤ) - (v a : ℤ))) := by
  have hF_coeff : ∀ m : ℕ, (shiftedDFTDetPoly u v).coeff m =
      ∑ r ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (m + 1)).filter
        (fun r => ∑ a : Fin k, r a = m),
        (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det := fun m => by
    rw [shiftedDFTDetPoly, ← Matrix.det_transpose, Matrix.det_apply, Polynomial.finsetSum_coeff]
    simp only [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
      coeff_prod_fin, Finset.mul_sum, Matrix.transpose_apply, Matrix.of_apply,
      add_comm (1 : Polynomial ℤ) Polynomial.X, Polynomial.coeff_X_add_one_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]
  have hsum_fin : ∑ t : Fin k, t.val = k.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => t) k, Finset.sum_range_id, Nat.choose_two_right]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hF_coeff m]
    refine Finset.sum_eq_zero fun r hr =>
      det_choose_eq_zero_of_not_perm u v r ((Finset.mem_filter.mp hr).2 ▸ hm.le) fun ⟨π, hπ⟩ => ?_
    have := (Finset.mem_filter.mp hr).2.symm.trans
      (hπ ▸ (Equiv.sum_comp π Fin.val).trans hsum_fin)
    omega
  · let emb : Equiv.Perm (Fin k) → Fin k → ℕ := fun π a => (π a).val
    rw [hF_coeff (k.choose 2), Finset.mul_sum,
      ← Finset.sum_subset (s₁ := Finset.univ.image emb)
        (fun r hr => by
          obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hr
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le <|
              (Finset.single_le_sum (f := Fin.val) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ (π a))).trans_eq hsum_fin),
            (Equiv.sum_comp π Fin.val).trans hsum_fin⟩)
        (fun r hr hnot => by
          rw [det_choose_eq_zero_of_not_perm u v r (Finset.mem_filter.mp hr).2.le
            fun ⟨π, hπ⟩ => hnot (Finset.mem_image.mpr ⟨π, Finset.mem_univ π, hπ.symm⟩), mul_zero]),
      Finset.sum_image fun _ _ _ _ h => Equiv.ext fun a => Fin.ext (congrFun h a)]
    have hπ_term : ∀ π : Equiv.Perm (Fin k),
        (∏ t : Fin k, (t.val.factorial : ℤ)) *
          (Matrix.of fun a b : Fin k => (((u a * v b).choose (π a).val : ℕ) : ℤ)).det =
        (Equiv.Perm.sign π • ∏ a : Fin k, (u a : ℤ) ^ (π a).val) *
          (Matrix.vandermonde fun b : Fin k => (v b : ℤ)).det := fun π => by
      rw [← Equiv.prod_comp π (fun t : Fin k => (t.val.factorial : ℤ)),
        factorial_mul_det_choose_eq u v (emb π), Finset.sum_eq_single (emb π)]
      · have hmon : ∀ a : Fin k, (descPochhammer ℤ (π a).val).coeff (π a).val = 1 := fun a => by
          have hm : (descPochhammer ℤ (π a).val).leadingCoeff = 1 :=
            monic_descPochhammer ℤ (π a).val
          rwa [Polynomial.leadingCoeff, descPochhammer_natDegree] at hm
        have hmat : (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (π a).val) =
            ((Matrix.vandermonde fun b : Fin k => (v b : ℤ))ᵀ).submatrix π id := rfl
        rw [hmat, Matrix.det_permute, Matrix.det_transpose]
        simp only [emb, hmon, one_mul, Units.smul_def, zsmul_eq_mul]
        ring
      · intro s hs hs_ne
        rw [det_pow_eq_zero_of_le_choose_two v hs
          ((Equiv.sum_comp π Fin.val).trans hsum_fin).le (fun h => hs_ne h.1),
          mul_zero]
      · exact fun h => absurd (Fintype.mem_piFinset.mpr fun _ =>
          Finset.mem_range.mpr (Nat.lt_succ_self _)) h
    simp_rw [hπ_term, ← Finset.sum_mul]
    rw [← Matrix.det_vandermonde (fun a : Fin k => (u a : ℤ)),
      ← Matrix.det_vandermonde (fun b : Fin k => (v b : ℤ))]
    congr 1
    rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.vandermonde_apply]
    congr 1
    exact (Finset.prod_congr rfl fun a _ => by
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]).trans
      (Equiv.prod_comp σ.symm (fun t : Fin k => (u (σ t) : ℤ) ^ t.val))

end ShiftedValuation

section CyclotomicIrreducibility

private noncomputable def shiftedCyclotomicInt (p : ℕ) : Polynomial ℤ :=
  ∑ s ∈ Finset.range p, Polynomial.C ((p.choose (s + 1) : ℕ) : ℤ) * Polynomial.X ^ s

private theorem X_mul_shiftedCyclotomicInt (p : ℕ) :
    Polynomial.X * shiftedCyclotomicInt p = (1 + Polynomial.X : Polynomial ℤ) ^ p - 1 := by
  rw [add_comm (1 : Polynomial ℤ) Polynomial.X, add_pow, Finset.sum_range_succ']
  sum_ring [one_pow, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right,
    shiftedCyclotomicInt, Polynomial.C_eq_natCast, pow_succ']

private theorem shiftedCyclotomicInt_coeff {p : ℕ} (s : ℕ) :
    (shiftedCyclotomicInt p).coeff s = if s < p then ((p.choose (s + 1) : ℕ) : ℤ) else 0 := by
  rw [shiftedCyclotomicInt, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

private theorem shiftedCyclotomicInt_monic_and_deg {p : ℕ} (hp : 2 ≤ p) :
    (shiftedCyclotomicInt p).Monic ∧ (shiftedCyclotomicInt p).natDegree = p - 1 := by
  have htop : (shiftedCyclotomicInt p).coeff (p - 1) = 1 := by
    rw [shiftedCyclotomicInt_coeff]
    simp [show p - 1 < p by omega, show p - 1 + 1 = p by omega]
  have hdeg : (shiftedCyclotomicInt p).natDegree = p - 1 :=
    le_antisymm
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
        rw [shiftedCyclotomicInt_coeff]
        simp [show ¬ N < p by omega])
      (Polynomial.le_natDegree_of_ne_zero (htop.symm ▸ one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

private theorem coeff_zero_eq_zero_of_mul_eq_X_pow {R : Type*} [CommRing R] [IsDomain R]
    {P Q : Polynomial R} {n : ℕ} (hPQ : P * Q = Polynomial.X ^ n) (hQ0 : Q ≠ 0)
    (hQlt : Q.natDegree < n) : P.coeff 0 = 0 := by
  induction n generalizing Q with
  | zero => omega
  | succ n ih =>
    have h0 : P.coeff 0 * Q.coeff 0 = 0 := by
      simpa only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow, (Nat.succ_ne_zero n).symm,
        ↓reduceIte] using congrArg (fun f => f.coeff 0) hPQ
    rcases mul_eq_zero.mp h0 with hP0 | hQ0'
    · exact hP0
    · obtain ⟨Q', rfl⟩ := Polynomial.X_dvd_iff.mpr hQ0'
      have hQ'ne : Q' ≠ 0 := right_ne_zero_of_mul hQ0
      have hPQ' : P * Q' = Polynomial.X ^ n := mul_left_cancel₀ Polynomial.X_ne_zero <| by
        rw [← mul_left_comm, hPQ, pow_succ']
      rw [Polynomial.natDegree_X_mul hQ'ne] at hQlt
      exact ih hPQ' hQ'ne (by omega)

private theorem irreducible_shiftedCyclotomicRat {p : ℕ} (hp : p.Prime) :
    Irreducible ((shiftedCyclotomicInt p).map (Int.castRingHom ℚ)) := by
  have hp2_nat : 2 ≤ p := hp.two_le
  obtain ⟨hmon, hdeg⟩ := shiftedCyclotomicInt_monic_and_deg hp2_nat
  rw [← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
  refine irreducible_of_monic_no_nontrivial_factor hmon (by omega)
    fun A B hAB hlc hAdeg hBdeg hsum_deg => ?_
  rw [hdeg] at hsum_deg
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hEp_mod : (shiftedCyclotomicInt p).map φ = Polynomial.X ^ (p - 1) := by
    ext s
    rw [Polynomial.coeff_map, shiftedCyclotomicInt_coeff, Polynomial.coeff_X_pow]
    split_ifs with hlt heq heq
    · subst heq
      simp [show p - 1 + 1 = p by omega]
    · obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero s) (by omega)
      simp [φ, hq]
    · omega
    · simp
  have hprod_bar : A.map φ * B.map φ = Polynomial.X ^ (p - 1) := by
    rw [← Polynomial.map_mul, ← hAB, hEp_mod]
  have hlc_mod : φ A.leadingCoeff * φ B.leadingCoeff = 1 := by rw [← map_mul, hlc, map_one]
  have hAbar_deg := Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ
    (left_ne_zero_of_mul_eq_one hlc_mod)
  have hBbar_deg := Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ
    (right_ne_zero_of_mul_eq_one hlc_mod)
  have hAbar0 := coeff_zero_eq_zero_of_mul_eq_X_pow hprod_bar
    (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < (B.map φ).natDegree)) (by omega)
  have hBbar0 := coeff_zero_eq_zero_of_mul_eq_X_pow (mul_comm (A.map φ) (B.map φ) ▸ hprod_bar)
    (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < (A.map φ).natDegree)) (by omega)
  obtain ⟨cA, hcA⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A.coeff 0) p).mp
    (by simpa only [φ, Polynomial.coeff_map, Int.coe_castRingHom] using hAbar0)
  obtain ⟨cB, hcB⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (B.coeff 0) p).mp
    (by simpa only [φ, Polynomial.coeff_map, Int.coe_castRingHom] using hBbar0)
  have hprod0 : (p : ℤ) = (p : ℤ) * cA * ((p : ℤ) * cB) := by
    calc (p : ℤ) = (shiftedCyclotomicInt p).coeff 0 := by
          rw [shiftedCyclotomicInt_coeff]
          simp [hp.pos]
      _ = A.coeff 0 * B.coeff 0 := by rw [hAB, Polynomial.mul_coeff_zero]
      _ = (p : ℤ) * cA * ((p : ℤ) * cB) := by rw [hcA, hcB]
  have hp2 : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp2_nat
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨cA * cB, by nlinarith⟩
  omega

/-- The `p`-th cyclotomic polynomial `∑ s < p, X ^ s` over `ℚ`. -/
@[expose] noncomputable def primeCyclotomicRat (p : ℕ) : Polynomial ℚ :=
  ∑ s ∈ Finset.range p, Polynomial.X ^ s

private theorem primeCyclotomicRat_comp_one_add_X (p : ℕ) :
    (primeCyclotomicRat p).comp (1 + Polynomial.X) =
      (shiftedCyclotomicInt p).map (Int.castRingHom ℚ) := by
  have hmul1 : Polynomial.X * (primeCyclotomicRat p).comp (1 + Polynomial.X) =
      (1 + Polynomial.X : Polynomial ℚ) ^ p - 1 := by
    have h := congrArg (fun P : Polynomial ℚ => P.comp (1 + Polynomial.X))
      (mul_geom_sum (Polynomial.X : Polynomial ℚ) p)
    simpa only [primeCyclotomicRat, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, add_sub_cancel_left] using h
  have hmul2 : Polynomial.X * (shiftedCyclotomicInt p).map (Int.castRingHom ℚ) =
      (1 + Polynomial.X : Polynomial ℚ) ^ p - 1 := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (X_mul_shiftedCyclotomicInt p)
    simpa only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one] using h
  exact mul_left_cancel₀ Polynomial.X_ne_zero (hmul1.trans hmul2.symm)

/-- Irreducibility of `primeCyclotomicRat p = ∑ s < p, X ^ s` over `ℚ` for every prime `p`. -/
theorem irreducible_primeCyclotomicRat {p : ℕ} (hp : p.Prime) :
    Irreducible (primeCyclotomicRat p) := by
  let f : Polynomial ℚ →+* Polynomial ℚ := Polynomial.eval₂RingHom Polynomial.C (1 + Polynomial.X)
  let g : Polynomial ℚ →+* Polynomial ℚ := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1)
  have hgf : g.comp f = RingHom.id _ :=
    Polynomial.ringHom_ext (fun _ => by simp [f, g]) (by simp [f, g])
  have hfg : f.comp g = RingHom.id _ :=
    Polynomial.ringHom_ext (fun _ => by simp [f, g]) (by simp [f, g])
  let e : Polynomial ℚ ≃+* Polynomial ℚ :=
    { f with invFun := g, left_inv := RingHom.congr_fun hgf, right_inv := RingHom.congr_fun hfg }
  have hirr : Irreducible (e (primeCyclotomicRat p)) := by
    change Irreducible ((primeCyclotomicRat p).comp (1 + Polynomial.X))
    rw [primeCyclotomicRat_comp_one_add_X]
    exact irreducible_shiftedCyclotomicRat hp
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr

end CyclotomicIrreducibility

section CharZero

variable {K : Type*} [Field K] [CharZero K]

private theorem intCast_vandermonde_ne_zero_zmod {p k : ℕ} [Fact p.Prime]
    {f : Fin k → Fin p} (hf : Function.Injective f) :
    (Int.castRingHom (ZMod p))
      (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (((f b).val : ℤ) - ((f a).val : ℤ))) ≠ 0 := by
  simp only [map_prod, Finset.prod_ne_zero_iff, map_sub, Int.coe_castRingHom, Int.cast_natCast,
    sub_ne_zero]
  intro a _ b hb hcast
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (f b).isLt, ZMod.val_natCast_of_lt (f a).isLt] at hval
  exact (Finset.mem_Ioi.mp hb).ne' (hf (Fin.ext hval))

/-- **Chebotarev's theorem** (Chebotarev, 1926; Frenkel, 2004; Tao, 2005; exact locators not
verified offline): over every characteristic-zero field `K`, `rootDFTMatrix K p ζ` is totally
regular for every prime `p` and primitive `p`-th root of unity `ζ`. -/
theorem isTotallyRegular_rootDFTMatrix_of_prime
    {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (rootDFTMatrix K p ζ).IsTotallyRegular := by
  intro k f g hf hg hdet
  let u : Fin k → ℕ := fun a => (f a).val
  let v : Fin k → ℕ := fun b => (g b).val
  obtain ⟨hvan, hlead⟩ := chebotarev_shifted_det_valuation u v
  obtain ⟨Q, hFQ⟩ := Polynomial.X_pow_dvd_iff.mpr hvan
  have hQ0 : Q.coeff 0 = (shiftedDFTDetPoly u v).coeff (k.choose 2) := by
    simpa only [← hFQ, zero_add] using (Polynomial.coeff_X_pow_mul Q (k.choose 2) 0).symm
  let τ : K := ζ - 1
  have hτ0 : τ ≠ 0 := hζ.sub_one_ne_zero hp.one_lt
  let evZ : Polynomial ℤ →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) τ
  have hevF : evZ (shiftedDFTDetPoly u v) = ((rootDFTMatrix K p ζ).submatrix f g).det := by
    rw [shiftedDFTDetPoly, evZ.map_det]
    congr 1
    ext a b
    simp [evZ, τ, u, v, Polynomial.eval₂_pow]
  have hQτ : evZ Q = 0 := (mul_eq_zero.mp <| by
    simpa only [evZ, hdet, hFQ, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X] using hevF).resolve_left (pow_ne_zero _ hτ0)
  have hEτ : evZ (shiftedCyclotomicInt p) = 0 := (mul_eq_zero.mp <| by
    simpa only [evZ, map_mul, map_sub, map_pow, map_add, map_one, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, τ, add_sub_cancel, hζ.pow_eq_one, sub_self] using
      congrArg evZ (X_mul_shiftedCyclotomicInt p)).resolve_left hτ0
  have hdvdQ : (shiftedCyclotomicInt p).map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) := by
    by_contra hndvd
    obtain ⟨S, T, hST⟩ := (irreducible_shiftedCyclotomicRat hp).coprime_iff_not_dvd.mpr hndvd
    let evQ : Polynomial ℚ →+* K := Polynomial.eval₂RingHom (Rat.castHom K) τ
    have hcomp : ∀ P : Polynomial ℤ, evQ (P.map (Int.castRingHom ℚ)) = evZ P := fun P => by
      simp only [evQ, evZ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext fun _ => by simp
    have h1 := congrArg evQ hST
    simp only [map_add, map_mul, map_one, hcomp, hEτ, hQτ, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  obtain ⟨hmon, _⟩ := shiftedCyclotomicInt_monic_and_deg hp.two_le
  have hmodZ : Q %ₘ shiftedCyclotomicInt p = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective <| by
      rw [Polynomial.map_modByMonic _ hmon, Polynomial.map_zero]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map _)).mpr hdvdQ
  obtain ⟨R, hQR⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hmodZ
  have hp_dvd : (p : ℤ) ∣ (shiftedDFTDetPoly u v).coeff (k.choose 2) := by
    rw [← hQ0, hQR, Polynomial.mul_coeff_zero, shiftedCyclotomicInt_coeff]
    simp [hp.pos]
  have : Fact p.Prime := ⟨hp⟩
  have hzero_mod : (Int.castRingHom (ZMod p))
      ((∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((u b : ℤ) - (u a : ℤ))) *
        (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((v b : ℤ) - (v a : ℤ)))) = 0 := by
    rw [← hlead, map_mul, Int.coe_castRingHom,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd, mul_zero]
  rw [map_mul] at hzero_mod
  exact mul_ne_zero (intCast_vandermonde_ne_zero_zmod hf)
    (intCast_vandermonde_ne_zero_zmod hg) hzero_mod

/-- **Characteristic-zero total-regularity dichotomy for `rootDFTMatrix`:** for `1 ≤ n` and
`IsPrimitiveRoot ζ n` in `[Field K] [CharZero K]`, `rootDFTMatrix K n ζ` is totally regular if and
only if `n = 1 ∨ n.Prime`. -/
theorem isTotallyRegular_rootDFTMatrix_iff
    {n : ℕ} (hn : 1 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (rootDFTMatrix K n ζ).IsTotallyRegular ↔ n = 1 ∨ n.Prime := by
  refine ⟨fun hreg => ?_, fun h => h.elim (fun h1 => h1 ▸ isTotallyRegular_rootDFTMatrix_one ζ)
    fun hp => isTotallyRegular_rootDFTMatrix_of_prime hp hζ⟩
  by_contra hnot
  push Not at hnot
  let a := n.minFac
  have ha_prime : a.Prime := Nat.minFac_prime hnot.1
  have hab : a * (n / a) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hb2 : 2 ≤ n / a := by
    have hb_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn (Nat.minFac_dvd n)) ha_prime.pos
    by_contra hlt
    have : n / a = 1 := by omega
    rw [this, mul_one] at hab
    exact hnot.2 (hab ▸ ha_prime)
  exact not_isTotallyRegular_rootDFTMatrix_of_mul ha_prime.two_le hb2
    (hab.symm ▸ hζ.pow_eq_one) (hab.symm ▸ hreg)

end CharZero

end Cslib.ForMathlib.Matrix
