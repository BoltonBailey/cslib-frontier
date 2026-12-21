/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Ring

/-!
# Hilbert–Burch Determinantal Structure Theorem for Length-`1` Free Resolutions

Computable, purely algebraic formalization of D. Hilbert's (1890) and L. Burch's (1968) structure
theorem for ideals admitting a length-`1` free resolution `0 → R^n →^M R^{n+1} →^φ I → 0`,
unified with Mathlib's `nonZeroDivisors R`:

1. **Universal syzygy, adjugate identity, and injectivity**
   (`hilbertBurch_syzygy_adjugate_and_injective`): for every `(n + 1) × n` matrix `M` over any
   commutative ring `R`, `∑ i, d_i * M_{i, j} = 0`, `d_i • u ∈ range M` for every
   `u ∈ ker (hilbertBurchMap M 1)`, and `Matrix.mulVecLin M` is injective whenever
   `hilbertBurchIdeal M` contains an element of `nonZeroDivisors R`.
2. **Forward exactness** (`hilbertBurch_resolution_exact`): exactness of
   `0 → R^n →^M R^{n+1} →^{a d} a • I_n(M) → 0` for every `a ∈ nonZeroDivisors R`, under either a
   weak length-`2` regular sequence in `hilbertBurchIdeal M` (over any commutative ring) or coprime
   nonzero signed minors (over any UFD).
3. **Converse structure theorem (`∃!` up to unit)** (`hilbertBurch_converse_ufd_and_unitMinor`):
   over any UFD `R`, and over any commutative ring when `hilbertBurchIdeal M = ⊤`, every ideal `I`
   containing a non-zero-divisor with an exact length-`1` free resolution
   `0 → R^n →^M R^{n+1} →^φ I → 0` satisfies `φ = hilbertBurchMap M a` and
   `I = a • hilbertBurchIdeal M` for a unique-up-to-unit `a ∈ nonZeroDivisors R`.
4. **Affine twisted cubic and depth-`1` sharpness** (`hilbertBurch_twistedCubic_and_sharpness`):
   explicit `3 × 2` Hilbert–Burch resolution and vanishing-ideal identification for the affine
   twisted cubic over every commutative ring `R`, plus a depth-`1` non-exact sharpness witness over
   `ℤ[X₀, X₁]`.

## References

* D. Hilbert, *Ueber die Theorie der algebraischen Formen*, *Math. Ann.* 36 (1890), 473–534
* L. Burch, *On ideals of finite homological dimension in local rings*,
  *Proc. Cambridge Philos. Soc.* 64 (1968), 941–948
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.Homological.HilbertBurch

open scoped BigOperators Pointwise

universe u

/-- Computable `i`-th signed `n × n` minor `d_i = (-1)^i det(M_{delete row i})`. -/
@[expose] def hilbertBurchMinor {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (i : Fin (n + 1)) : R :=
  (-1 : R) ^ (i : ℕ) * (M.submatrix i.succAbove id).det

/-- Determinantal ideal `I_n(M) = Ideal.span {d_0, ..., d_n}`. -/
@[expose] def hilbertBurchIdeal {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) : Ideal R :=
  Ideal.span (Set.range (hilbertBurchMinor M))

/-- Computable scaled minor homomorphism `u ↦ ∑ i, (a * d_i) * u_i : (Fin (n + 1) → R) →ₗ[R] R`. -/
def hilbertBurchMap {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (a : R) : (Fin (n + 1) → R) →ₗ[R] R where
  toFun u := ∑ i : Fin (n + 1), (a * hilbertBurchMinor M i) * u i
  map_add' u₁ u₂ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

/-- Weak length-`2` regular sequence predicate on `(c₁, c₂)` in a commutative ring `R`
(intentionally allowing `Ideal.span {c₁, c₂} = ⊤` for unit/trivial-ring uniformity). -/
@[expose] def IsRegSeqTwo {R : Type u} [CommRing R] (c₁ c₂ : R) : Prop :=
  c₁ ∈ nonZeroDivisors R ∧
    Ideal.Quotient.mk (Ideal.span ({c₁} : Set R)) c₂ ∈
      nonZeroDivisors (R ⧸ Ideal.span ({c₁} : Set R))

section HilbertBurchPrivate

private theorem hilbertBurchMap_apply {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (a : R) (u : Fin (n + 1) → R) :
    hilbertBurchMap M a u = ∑ i : Fin (n + 1), (a * hilbertBurchMinor M i) * u i :=
  rfl

private theorem hilbertBurchMap_eq_mul {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (a : R) (u : Fin (n + 1) → R) :
    hilbertBurchMap M a u = a * hilbertBurchMap M 1 u := by
  simp only [hilbertBurchMap_apply, one_mul, Finset.mul_sum, mul_assoc]

private theorem hb_map_single {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (a : R) (j : Fin (n + 1)) :
    hilbertBurchMap M a (Pi.single j 1) = a * hilbertBurchMinor M j := by
  rw [hilbertBurchMap_apply, Fintype.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro k hkj
    rw [Pi.single_eq_of_ne hkj, mul_zero]

private theorem hilbertBurch_border_det {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R) :
    (Matrix.of fun i : Fin (n + 1) => Fin.cons (u i) (M i)).det =
      ∑ i : Fin (n + 1), hilbertBurchMinor M i * u i := by
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Matrix.of fun r => Fin.cons (u r) (M r)).submatrix i.succAbove Fin.succ =
    M.submatrix i.succAbove id from Matrix.ext fun _ _ => rfl, hilbertBurchMinor]
  exact mul_right_comm _ _ _

private theorem hilbertBurch_border_adjugate_zero {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R) (i : Fin (n + 1)) :
    (Matrix.of fun r : Fin (n + 1) => Fin.cons (u r) (M r)).adjugate 0 i =
      hilbertBurchMinor M i := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i, Fintype.sum_eq_single (0 : Fin (n + 1))]
  · have hsub : ((Matrix.of fun r => Fin.cons (u r) (M r)).updateRow i
        (Pi.single 0 1)).submatrix i.succAbove (Fin.succAbove 0) = M.submatrix i.succAbove id :=
      Matrix.ext fun k _ => by
        simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne i k),
          Fin.succAbove_zero, Matrix.of_apply, Fin.cons_succ, id_eq]
    simp only [Fin.val_zero, add_zero, Matrix.updateRow_self, Pi.single_eq_same, mul_one,
      hsub, hilbertBurchMinor]
  · intro j hj0
    simp only [Matrix.updateRow_self, Pi.single_eq_of_ne hj0, mul_zero, zero_mul]

private theorem ufd_dvd_of_dvd_mul_forall {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {n : ℕ} {d : Fin (n + 1) → R}
    (hcop : ∀ p : R, Irreducible p → ¬ ∀ i : Fin (n + 1), p ∣ d i) :
    ∀ (x : R), x ≠ 0 → ∀ (w : R), (∀ i : Fin (n + 1), x ∣ d i * w) → x ∣ w := by
  intro x
  induction x using (wellFounded_dvdNotUnit (α := R)).induction with
  | h x ih =>
    intro hx0 w hdiv
    by_cases hxu : IsUnit x
    · exact hxu.dvd
    · obtain ⟨p, hp, x', rfl⟩ := WfDvdMonoid.exists_irreducible_factor hxu hx0
      have hx'0 : x' ≠ 0 := right_ne_zero_of_mul hx0
      obtain ⟨i, hi⟩ := not_forall.mp (hcop p hp)
      have hpPrime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
      obtain ⟨w', rfl⟩ :=
        (hpPrime.dvd_or_dvd (dvd_trans (dvd_mul_right p x') (hdiv i))).resolve_left hi
      refine mul_dvd_mul_left p
        (ih x' ⟨hx'0, p, hp.not_isUnit, mul_comm p x'⟩ hx'0 w' fun j => ?_)
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa only [mul_left_comm] using hdiv j)

private theorem submatrix_det_smul_eq_zero_of_mulVec_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} {v : Fin n → R} (hMv : M.mulVec v = 0)
    (i : Fin (n + 1)) : (M.submatrix i.succAbove id).det • v = 0 := by
  let B := M.submatrix i.succAbove id
  have hBv : B.mulVec v = 0 := funext fun k => congrFun hMv (i.succAbove k)
  rw [← Matrix.one_mulVec v, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
    ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]

private theorem field_inj_iff_exists_minor_ne_zero {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin n) K) :
    Function.Injective (Matrix.mulVecLin A) ↔
      ∃ i : Fin (n + 1), (A.submatrix i.succAbove id).det ≠ 0 := by
  constructor
  · intro hinj
    have hex : ∃ i : Fin (n + 1), Pi.single i (1 : K) ∉ LinearMap.range (Matrix.mulVecLin A) := by
      by_contra hall
      push Not at hall
      choose c hc using hall
      let G : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i => Fin.cons 0 (A i)
      let H : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of (Fin.cons 0 fun k j => c j k)
      have hGH : G * H = 1 := Matrix.ext fun i j => by
        simp only [G, H, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cons_zero,
          Fin.cons_succ, Pi.zero_apply, mul_zero, zero_add]
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
          Matrix.one_apply] using congrFun (hc j) i
      have hG0 : G.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 fun _ => rfl
      exact one_ne_zero (by rw [← Matrix.det_one (n := Fin (n + 1)) (R := K), ← hGH,
        Matrix.det_mul, hG0, zero_mul])
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, fun hB0 => ?_⟩
    obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB0
    set c := A.mulVec v i
    have hAv : A.mulVec v = c • Pi.single i (1 : K) := funext fun r => by
      by_cases hri : r = i
      · subst hri
        simp only [c, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
        simp only [Pi.smul_apply, Pi.single_eq_of_ne (Fin.succAbove_ne i k), smul_eq_mul, mul_zero]
        exact congrFun hBv k
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hAv
      exact hv0 (hinj (hAv.trans (map_zero _).symm))
    · refine hi ⟨c⁻¹ • v, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hAv, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨i, hi⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdetv := submatrix_det_smul_eq_zero_of_mulVec_eq_zero hv i
    exact funext fun j => (mul_eq_zero.mp (congrFun hdetv j)).resolve_left hi

private theorem hb_syzygy {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (j : Fin n) :
    ∑ i : Fin (n + 1), hilbertBurchMinor M i * M i j = 0 := by
  rw [← hilbertBurch_border_det M (fun i => M i j)]
  exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm fun _ => rfl

private theorem hb_comp_zero {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (a : R) :
    (hilbertBurchMap M a).comp (Matrix.mulVecLin M) = 0 := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.zero_apply,
    hilbertBurchMap_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  calc
    ∑ i : Fin (n + 1), a * hilbertBurchMinor M i * (M i j * v j)
        = (a * v j) * ∑ i : Fin (n + 1), hilbertBurchMinor M i * M i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl
    _ = 0 := by rw [hb_syzygy M j, mul_zero]

private theorem hb_range {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (a : R) :
    LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M := by
  have hrange1 : hilbertBurchIdeal M ≤ LinearMap.range (hilbertBurchMap M 1) := by
    rw [hilbertBurchIdeal, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, by rw [hb_map_single, one_mul]⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨hilbertBurchMap M 1 u, ?_, (hilbertBurchMap_eq_mul M a u).symm⟩
    rw [hilbertBurchMap_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [one_mul, mul_comm]
    exact (hilbertBurchIdeal M).mul_mem_left (u i) (Ideal.subset_span ⟨i, rfl⟩)
  · intro x hx
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨u, hu⟩ := hrange1 hy
    exact ⟨u, by rw [hilbertBurchMap_eq_mul, hu, smul_eq_mul]⟩

private theorem hb_adjugate {R : Type u} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} {u : Fin (n + 1) → R}
    (hu : u ∈ LinearMap.ker (hilbertBurchMap M 1)) (i : Fin (n + 1)) :
    ∃ w : Fin n → R, hilbertBurchMinor M i • u = M.mulVec w := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun r => Fin.cons (u r) (M r)
  have hNdet : N.det = 0 := by
    rw [hilbertBurch_border_det]
    simpa only [LinearMap.mem_ker, hilbertBurchMap_apply, one_mul] using hu
  have hmul0 : N * N.adjugate = 0 := by rw [Matrix.mul_adjugate, hNdet, zero_smul]
  refine ⟨fun j => -(N.adjugate j.succ i), funext fun r => ?_⟩
  have hri : (N * N.adjugate) r i = 0 := by rw [hmul0, Matrix.zero_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, N, Matrix.of_apply, Fin.cons_zero,
    Fin.cons_succ] at hri
  rw [hilbertBurch_border_adjugate_zero M u i] at hri
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
  rw [mul_comm]
  exact eq_neg_of_add_eq_zero_left hri

private theorem hb_injective {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R)
    (hc : ∃ c : R, c ∈ hilbertBurchIdeal M ∧ c ∈ nonZeroDivisors R) :
    Function.Injective (Matrix.mulVecLin M) := by
  obtain ⟨c, hcMem, hcNzd⟩ := hc
  rw [injective_iff_map_eq_zero]
  intro v hMv
  have hle : hilbertBurchIdeal M ≤ LinearMap.ker (LinearMap.toSpanSingleton R _ v) := by
    rw [hilbertBurchIdeal, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      hilbertBurchMinor, mul_smul, submatrix_det_smul_eq_zero_of_mulVec_eq_zero hMv i,
      smul_zero]
  exact funext fun j => mem_nonZeroDivisors_iff_left.mp hcNzd _ (congrFun (hle hcMem) j)

end HilbertBurchPrivate

/-- **Hilbert–Burch Part 1 — Universal Syzygy, Adjugate Identity, and Injectivity:** for every
`(n + 1) × n` matrix `M` over any commutative ring `R`, `∑_i d_i * M_{i, j} = 0`,
`d_i • u ∈ range M` for `u ∈ ker (hilbertBurchMap M 1)`, and `M` is injective whenever
`hilbertBurchIdeal M` contains a non-zero-divisor. -/
theorem hilbertBurch_syzygy_adjugate_and_injective {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) :
    (∀ (a : R) (u : Fin (n + 1) → R),
      hilbertBurchMap M a u = ∑ i : Fin (n + 1), (a * hilbertBurchMinor M i) * u i) ∧
    (∀ j : Fin n, ∑ i : Fin (n + 1), hilbertBurchMinor M i * M i j = 0) ∧
    (∀ a : R, (hilbertBurchMap M a).comp (Matrix.mulVecLin M) = 0) ∧
    (∀ a : R, LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M) ∧
    (∀ u : Fin (n + 1) → R, u ∈ LinearMap.ker (hilbertBurchMap M 1) →
      ∀ i : Fin (n + 1), ∃ w : Fin n → R, hilbertBurchMinor M i • u = M.mulVec w) ∧
    ((∃ c : R, c ∈ hilbertBurchIdeal M ∧ c ∈ nonZeroDivisors R) →
      Function.Injective (Matrix.mulVecLin M)) :=
  ⟨fun _ _ => rfl, hb_syzygy M, hb_comp_zero M, hb_range M, fun _ => hb_adjugate, hb_injective M⟩

section ExactAndConversePrivate

private theorem hb_ker_eq_of_nzd {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) {a : R} (ha : a ∈ nonZeroDivisors R) :
    LinearMap.ker (hilbertBurchMap M a) = LinearMap.ker (hilbertBurchMap M 1) :=
  Submodule.ext fun u => by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hilbertBurchMap_eq_mul M a u]
    exact ⟨mem_nonZeroDivisors_iff_left.mp ha _, fun h => by rw [h, mul_zero]⟩

private theorem hb_exact_regSeq {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) {a : R} (ha : a ∈ nonZeroDivisors R)
    (hreg : ∃ c₁ c₂ : R, c₁ ∈ hilbertBurchIdeal M ∧ c₂ ∈ hilbertBurchIdeal M ∧
      IsRegSeqTwo c₁ c₂) :
    Function.Injective (Matrix.mulVecLin M) ∧
      LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
      LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hregTwo⟩ := hreg
  obtain ⟨hc₁Nzd, hc₂Reg⟩ := hregTwo
  have hinj := hb_injective M ⟨c₁, hc₁, hc₁Nzd⟩
  refine ⟨hinj, le_antisymm (fun _ ⟨v, hv⟩ => hv ▸ LinearMap.congr_fun (hb_comp_zero M a) v) ?_,
    hb_range M a⟩
  intro u hu
  rw [hb_ker_eq_of_nzd M ha] at hu
  have hJ : hilbertBurchIdeal M ≤
      (LinearMap.range (Matrix.mulVecLin M)).comap (LinearMap.toSpanSingleton R _ u) := by
    rw [hilbertBurchIdeal, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw⟩ := hb_adjugate hu i
    exact ⟨w, hw.symm⟩
  obtain ⟨v₁, hv₁⟩ := hJ hc₁
  obtain ⟨v₂, hv₂⟩ := hJ hc₂
  have hvEq : c₂ • v₁ = c₁ • v₂ := hinj <| by
    rw [map_smul, map_smul, hv₁, hv₂, LinearMap.toSpanSingleton_apply,
      LinearMap.toSpanSingleton_apply, smul_comm]
  have hdiv : ∀ j : Fin n, c₁ ∣ v₁ j := fun j => by
    have hmk0 : Ideal.Quotient.mk (Ideal.span ({c₁} : Set R)) c₂ *
        Ideal.Quotient.mk (Ideal.span ({c₁} : Set R)) (v₁ j) = 0 := by
      rw [← map_mul, show c₂ * v₁ j = c₁ * v₂ j from congrFun hvEq j,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨v₂ j, rfl⟩
    exact Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (mem_nonZeroDivisors_iff_left.mp hc₂Reg _ hmk0))
  choose z hz using hdiv
  have hcu : c₁ • Matrix.mulVecLin M z = c₁ • u := by
    rw [← map_smul, show c₁ • z = v₁ from funext fun j => (hz j).symm, hv₁,
      LinearMap.toSpanSingleton_apply]
  refine ⟨z, funext fun r => sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hc₁Nzd _ ?_)⟩
  rw [mul_sub, sub_eq_zero]
  exact congrFun hcu r

private theorem hb_exact_ufd {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin n) R} {a : R} (ha : a ∈ nonZeroDivisors R)
    (hex : ∃ i : Fin (n + 1), hilbertBurchMinor M i ≠ 0)
    (hcop : ∀ p : R, Irreducible p → ¬ ∀ i : Fin (n + 1), p ∣ hilbertBurchMinor M i) :
    Function.Injective (Matrix.mulVecLin M) ∧
      LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
      LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀Nzd := mem_nonZeroDivisors_of_ne_zero hi₀
  have hinj := hb_injective M ⟨hilbertBurchMinor M i₀, Ideal.subset_span ⟨i₀, rfl⟩, hi₀Nzd⟩
  refine ⟨hinj, le_antisymm (fun _ ⟨v, hv⟩ => hv ▸ LinearMap.congr_fun (hb_comp_zero M a) v) ?_,
    hb_range M a⟩
  intro u hu
  rw [hb_ker_eq_of_nzd M ha] at hu
  choose w hw using hb_adjugate hu
  have hdiv : ∀ j : Fin n, hilbertBurchMinor M i₀ ∣ w i₀ j := fun j =>
    ufd_dvd_of_dvd_mul_forall hcop (hilbertBurchMinor M i₀) hi₀ (w i₀ j)
      fun i => by
        have hvec : hilbertBurchMinor M i • w i₀ = hilbertBurchMinor M i₀ • w i := hinj <| by
          rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul,
            Matrix.mulVec_smul, ← hw i₀, ← hw i, smul_comm]
        exact ⟨w i j, congrFun hvec j⟩
  choose z hz using hdiv
  have hcu : hilbertBurchMinor M i₀ • M.mulVec z = hilbertBurchMinor M i₀ • u := by
    rw [← Matrix.mulVec_smul, show hilbertBurchMinor M i₀ • z = w i₀ from
      funext fun j => (hz j).symm, hw i₀]
  refine ⟨z, funext fun r => sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hi₀Nzd _ ?_)⟩
  rw [mul_sub, sub_eq_zero]
  exact congrFun hcu r

private theorem hb_cross_eq {R : Type u} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} {φ : (Fin (n + 1) → R) →ₗ[R] R}
    (hexact : LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker φ)
    (i j : Fin (n + 1)) :
    hilbertBurchMinor M i * φ (Pi.single j 1) = hilbertBurchMinor M j * φ (Pi.single i 1) := by
  let u := φ (Pi.single j 1) • Pi.single i (1 : R) - φ (Pi.single i 1) • Pi.single j (1 : R)
  have huKer : u ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self]
  obtain ⟨v, hv⟩ := hexact.symm ▸ huKer
  have hhb0 : hilbertBurchMap M 1 u = 0 := hv ▸ LinearMap.congr_fun (hb_comp_zero M 1) v
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb_map_single, hb_map_single,
    one_mul, one_mul, sub_eq_zero] at hhb0
  rw [mul_comm, hhb0, mul_comm]

private theorem hb_phi_eq_sum {R : Type u} [CommRing R] {n : ℕ}
    (φ : (Fin (n + 1) → R) →ₗ[R] R) (u : Fin (n + 1) → R) :
    φ u = ∑ i : Fin (n + 1), φ (Pi.single i 1) * u i := by
  have hu : u = ∑ i : Fin (n + 1), u i • Pi.single i (1 : R) := funext fun k => by
    rw [Finset.sum_apply, Fintype.sum_eq_single k]
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro i hik
      simp only [Pi.smul_apply, Pi.single_eq_of_ne hik.symm, smul_eq_mul, mul_zero]
  conv_lhs => rw [hu]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem hb_nzd_of_smul_ideal {R : Type u} [CommRing R] {I J : Ideal R} {a : R}
    (hI : ∃ c : R, c ∈ I ∧ c ∈ nonZeroDivisors R) (hI_eq : I = a • J) :
    a ∈ nonZeroDivisors R := by
  obtain ⟨c, hcI, hcNzd⟩ := hI
  rw [hI_eq, Submodule.mem_smul_pointwise_iff_exists] at hcI
  obtain ⟨y, _, hyc⟩ := hcI
  refine mem_nonZeroDivisors_iff_left.mpr fun x hax =>
    mem_nonZeroDivisors_iff_left.mp hcNzd _ ?_
  rw [← hyc, smul_eq_mul, mul_right_comm, hax, zero_mul]

private theorem exists_mulVec_eq_zero_of_fractionRing {A : Type u} [CommRing A] [IsDomain A]
    {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin n) A) {v : Fin n → FractionRing A}
    (hv : v ≠ 0) (hMv : (M.map (algebraMap A (FractionRing A))).mulVec v = 0) :
    ∃ w : Fin n → A, w ≠ 0 ∧ M.mulVec w = 0 := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) v
  choose w hw using hs
  have hw_ne : w ≠ 0 := fun hw0 => hv <| funext fun j => by
    have hvj : algebraMap A (FractionRing A) (s : A) * v j = 0 := by
      rw [← Algebra.smul_def, ← hw j, hw0, Pi.zero_apply, map_zero]
    exact (mul_eq_zero.mp hvj).resolve_left fun h0 =>
      nonZeroDivisors.ne_zero s.property
        (IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm))
  refine ⟨w, hw_ne, funext fun i => IsFractionRing.injective A (FractionRing A) ?_⟩
  rw [Pi.zero_apply, map_zero]
  calc
    algebraMap A (FractionRing A) ((M.mulVec w) i)
        = ∑ j : Fin n, algebraMap A (FractionRing A) (M i j) *
            algebraMap A (FractionRing A) (w j) := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    _ = (s : A) • ((M.map (algebraMap A (FractionRing A))).mulVec v) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw j, Algebra.smul_def, Algebra.smul_def]
      ring
    _ = 0 := by rw [hMv, Pi.zero_apply, smul_zero]

private theorem hb_exists_minor_ne_zero {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} (hinj : Function.Injective (Matrix.mulVecLin M)) :
    ∃ i : Fin (n + 1), hilbertBurchMinor M i ≠ 0 := by
  let MK := M.map (algebraMap R (FractionRing R))
  have hMKinj : Function.Injective (Matrix.mulVecLin MK) := by
    rw [injective_iff_map_eq_zero]
    intro v hMKv
    by_contra hv0
    obtain ⟨w, hw0, hMw⟩ := exists_mulVec_eq_zero_of_fractionRing M hv0 hMKv
    exact hw0 (hinj (hMw.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := (field_inj_iff_exists_minor_ne_zero MK).mp hMKinj
  refine ⟨i, fun h0 => hi ?_⟩
  have hdet0 : (M.submatrix i.succAbove id).det = 0 :=
    (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [show MK.submatrix i.succAbove id =
    (algebraMap R (FractionRing R)).mapMatrix (M.submatrix i.succAbove id) from rfl,
    ← RingHom.map_det, hdet0, map_zero]

private theorem hb_minors_coprime_of_exact {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin n) R}
    {φ : (Fin (n + 1) → R) →ₗ[R] R} (hinj : Function.Injective (Matrix.mulVecLin M))
    (hexact : LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker φ) :
    ∀ p : R, Irreducible p → ¬ ∀ i : Fin (n + 1), p ∣ hilbertBurchMinor M i := by
  intro p hp hall
  have hpPrime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  let P : Ideal R := Ideal.span ({p} : Set R)
  have : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hpPrime
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  let Mbar := M.map (Ideal.Quotient.mk P)
  let Mψ := Mbar.map (algebraMap (R ⧸ P) (FractionRing (R ⧸ P)))
  have hall0 : ∀ i : Fin (n + 1), (Mψ.submatrix i.succAbove id).det = 0 := fun i => by
    have hpd : p ∣ (M.submatrix i.succAbove id).det :=
      (hpPrime.dvd_or_dvd (hall i)).resolve_left fun hdvd =>
        hp.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_one.neg.pow _))
    have hmk0 : Ideal.Quotient.mk P (M.submatrix i.succAbove id).det = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hpd)
    rw [show Mψ.submatrix i.succAbove id =
      ((algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P)).mapMatrix
        (M.submatrix i.succAbove id) from rfl,
      ← RingHom.map_det, RingHom.comp_apply, hmk0, map_zero]
  have hnotInj : ¬ Function.Injective (Matrix.mulVecLin Mψ) :=
    fun h => ((field_inj_iff_exists_minor_ne_zero Mψ).mp h).elim fun i hi => hi (hall0 i)
  rw [injective_iff_map_eq_zero] at hnotInj
  push Not at hnotInj
  obtain ⟨vK, hMψv, hvK_ne⟩ := hnotInj
  obtain ⟨vBar, hvBar_ne, hMbarv⟩ := exists_mulVec_eq_zero_of_fractionRing Mbar hvK_ne hMψv
  choose v hv_mk using fun j => Ideal.Quotient.mk_surjective (I := P) (vBar j)
  have hMv_div : ∀ i : Fin (n + 1), p ∣ (M.mulVec v) i := fun i => by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    calc
      Ideal.Quotient.mk P ((M.mulVec v) i) = (Mbar.mulVec vBar) i := by
        simp only [Mbar, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hv_mk]
      _ = 0 := congrFun hMbarv i
  choose u hu using hMv_div
  have hMv_eq : M.mulVec v = p • u := funext hu
  have hφu : φ u = 0 := by
    have h0 : φ (M.mulVec v) = 0 := LinearMap.mem_ker.mp (hexact ▸ ⟨v, rfl⟩)
    rw [hMv_eq, map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hp.ne_zero
  obtain ⟨w, hw⟩ := hexact.symm ▸ LinearMap.mem_ker.mpr hφu
  have hv_eq : v = p • w := hinj (by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_smul, hMv_eq, show M.mulVec w = u from hw])
  refine hvBar_ne (funext fun j => ?_)
  rw [← hv_mk j, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨w j, congrFun hv_eq j⟩

private theorem hb_converse_ufd {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin n) R}
    {I : Ideal R} {φ : (Fin (n + 1) → R) →ₗ[R] R}
    (hI : ∃ c : R, c ∈ I ∧ c ∈ nonZeroDivisors R)
    (hinj : Function.Injective (Matrix.mulVecLin M))
    (hexact : LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker φ)
    (hsurj : LinearMap.range φ = I) :
    (∃ i : Fin (n + 1), hilbertBurchMinor M i ≠ 0) ∧
    (∀ p : R, Irreducible p → ¬ ∀ i : Fin (n + 1), p ∣ hilbertBurchMinor M i) ∧
    (∃! a : R, a ∈ nonZeroDivisors R ∧ φ = hilbertBurchMap M a) ∧
    (∃ a : R, a ∈ nonZeroDivisors R ∧ I = a • hilbertBurchIdeal M ∧
      ∀ b : R, I = b • hilbertBurchIdeal M → Associated a b) := by
  obtain ⟨i₀, hi₀⟩ := hb_exists_minor_ne_zero hinj
  have hcop := hb_minors_coprime_of_exact hinj hexact
  obtain ⟨a, haEq⟩ := ufd_dvd_of_dvd_mul_forall hcop
    (hilbertBurchMinor M i₀) hi₀ (φ (Pi.single i₀ 1)) fun i =>
      ⟨φ (Pi.single i 1), hb_cross_eq hexact i i₀⟩
  have hf_eq : ∀ i, φ (Pi.single i 1) = a * hilbertBurchMinor M i := fun i =>
    mul_left_cancel₀ hi₀ <| by
      rw [hb_cross_eq hexact i₀ i, haEq]
      ring
  have hφ_hb : φ = hilbertBurchMap M a := LinearMap.ext fun u => by
    rw [hb_phi_eq_sum φ u, hilbertBurchMap_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hf_eq i]
  have hI_eq : I = a • hilbertBurchIdeal M := by rw [← hsurj, hφ_hb, hb_range M a]
  have haNzd : a ∈ nonZeroDivisors R := hb_nzd_of_smul_ideal hI hI_eq
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero haNzd
  have huniq : ∃! a' : R, a' ∈ nonZeroDivisors R ∧ φ = hilbertBurchMap M a' := by
    refine ⟨a, ⟨haNzd, hφ_hb⟩, fun b ⟨_, hb⟩ => ?_⟩
    have h1 := LinearMap.congr_fun (hb.symm.trans hφ_hb) (Pi.single i₀ 1)
    rw [hb_map_single, hb_map_single] at h1
    exact mul_right_cancel₀ hi₀ h1
  have hassoc : ∀ b : R, I = b • hilbertBurchIdeal M → Associated a b := fun b hbI => by
    have hdvd_of : ∀ x y : R, x • hilbertBurchIdeal M = y • hilbertBurchIdeal M →
        ∀ i, x ∣ hilbertBurchMinor M i * y := fun x y hxy i => by
      have hmem : y * hilbertBurchMinor M i ∈ x • hilbertBurchIdeal M := by
        rw [hxy, Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨hilbertBurchMinor M i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
      rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
      obtain ⟨z, _, hz⟩ := hmem
      exact ⟨z, by rw [mul_comm, ← hz, smul_eq_mul]⟩
    have hba : b • hilbertBurchIdeal M = a • hilbertBurchIdeal M := hbI.symm.trans hI_eq
    have hbdvd := hdvd_of b a hba
    have hb0 : b ≠ 0 := fun hbzero => by
      obtain ⟨y, hy⟩ := hbdvd i₀
      rw [hbzero, zero_mul] at hy
      exact mul_ne_zero hi₀ ha0 hy
    exact associated_of_dvd_dvd
      (ufd_dvd_of_dvd_mul_forall hcop a ha0 b (hdvd_of a b hba.symm))
      (ufd_dvd_of_dvd_mul_forall hcop b hb0 a hbdvd)
  exact ⟨⟨i₀, hi₀⟩, hcop, huniq, ⟨a, haNzd, hI_eq, hassoc⟩⟩

private theorem hb_converse_unitMinor {R : Type u} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} {I : Ideal R} {φ : (Fin (n + 1) → R) →ₗ[R] R}
    (hI : ∃ c : R, c ∈ I ∧ c ∈ nonZeroDivisors R)
    (hexact : LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker φ)
    (hsurj : LinearMap.range φ = I) (hTop : hilbertBurchIdeal M = ⊤) :
    (∃! a : R, a ∈ nonZeroDivisors R ∧ φ = hilbertBurchMap M a) ∧
    (∃ a : R, a ∈ nonZeroDivisors R ∧ I = a • hilbertBurchIdeal M ∧
      ∀ b : R, I = b • hilbertBurchIdeal M → Associated a b) := by
  have h1mem : (1 : R) ∈ LinearMap.range (hilbertBurchMap M 1) := by
    rw [hb_range M 1, one_smul, hTop]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ := h1mem
  have hrsum : ∑ i : Fin (n + 1), hilbertBurchMinor M i * r i = 1 := by
    simpa only [hilbertBurchMap_apply, one_mul] using hr
  let a : R := ∑ i : Fin (n + 1), r i * φ (Pi.single i 1)
  have hf_eq : ∀ j : Fin (n + 1), a * hilbertBurchMinor M j = φ (Pi.single j 1) := fun j => by
    calc
      a * hilbertBurchMinor M j
          = ∑ i, r i * (hilbertBurchMinor M j * φ (Pi.single i 1)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ac_rfl
      _ = ∑ i, r i * (hilbertBurchMinor M i * φ (Pi.single j 1)) :=
        Finset.sum_congr rfl fun i _ => by rw [← hb_cross_eq hexact i j]
      _ = (∑ i, hilbertBurchMinor M i * r i) * φ (Pi.single j 1) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ac_rfl
      _ = φ (Pi.single j 1) := by rw [hrsum, one_mul]
  have hφ_hb : φ = hilbertBurchMap M a := LinearMap.ext fun u => by
    rw [hb_phi_eq_sum φ u, hilbertBurchMap_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← hf_eq i]
  have hI_eq : I = a • hilbertBurchIdeal M := by rw [← hsurj, hφ_hb, hb_range M a]
  have haNzd : a ∈ nonZeroDivisors R := hb_nzd_of_smul_ideal hI hI_eq
  have huniq : ∃! a' : R, a' ∈ nonZeroDivisors R ∧ φ = hilbertBurchMap M a' := by
    refine ⟨a, ⟨haNzd, hφ_hb⟩, fun b ⟨_, hb⟩ => ?_⟩
    have hbd : ∀ j, b * hilbertBurchMinor M j = a * hilbertBurchMinor M j := fun j => by
      have h1 := LinearMap.congr_fun (hb.symm.trans hφ_hb) (Pi.single j 1)
      rwa [hb_map_single, hb_map_single] at h1
    calc
      b = b * ∑ j, hilbertBurchMinor M j * r j := by rw [hrsum, mul_one]
      _ = ∑ j, (b * hilbertBurchMinor M j) * r j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = ∑ j, (a * hilbertBurchMinor M j) * r j :=
        Finset.sum_congr rfl fun j _ => by rw [hbd j]
      _ = a * ∑ j, hilbertBurchMinor M j * r j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ = a := by rw [hrsum, mul_one]
  have hassoc : ∀ b : R, I = b • hilbertBurchIdeal M → Associated a b := fun b hbI => by
    have hba : a • (⊤ : Ideal R) = b • (⊤ : Ideal R) := by rw [← hTop, ← hI_eq, hbI]
    have hmul_of : ∀ x y : R, x • (⊤ : Ideal R) = y • (⊤ : Ideal R) → ∃ u, y * u = x :=
      fun x y hxy => by
        have hmem : x ∈ y • (⊤ : Ideal R) := by
          rw [← hxy, Submodule.mem_smul_pointwise_iff_exists]
          exact ⟨1, Submodule.mem_top, mul_one x⟩
        rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
        obtain ⟨u, _, hu⟩ := hmem
        exact ⟨u, hu⟩
    obtain ⟨u, hu⟩ := hmul_of a b hba
    obtain ⟨v, hv⟩ := hmul_of b a hba.symm
    have hvu : v * u = 1 := sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp haNzd _ <| by
      calc
        a * (v * u - 1) = (a * v) * u - a := by ring
        _ = 0 := by rw [hv, hu, sub_self])
    exact ⟨Units.mkOfMulEqOne v u hvu, hv⟩
  exact ⟨huniq, ⟨a, haNzd, hI_eq, hassoc⟩⟩

end ExactAndConversePrivate

/-- **Hilbert–Burch Part 2 — Forward Exactness of `0 → R^n →^M R^{n+1} →^{a d} a • I → 0`:**
exactness holds for every `a ∈ nonZeroDivisors R` under either a weak length-`2` regular sequence
in `hilbertBurchIdeal M` (over any commutative ring `R`) or coprime nonzero signed minors (over any
UFD). -/
theorem hilbertBurch_resolution_exact {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) {a : R} (ha : a ∈ nonZeroDivisors R) :
    ((∃ c₁ c₂ : R, c₁ ∈ hilbertBurchIdeal M ∧ c₂ ∈ hilbertBurchIdeal M ∧ IsRegSeqTwo c₁ c₂) →
      Function.Injective (Matrix.mulVecLin M) ∧
        LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
        LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M) ∧
    (∀ [IsDomain R] [UniqueFactorizationMonoid R],
      (∃ i : Fin (n + 1), hilbertBurchMinor M i ≠ 0) →
      (∀ p : R, Irreducible p → ¬ ∀ i : Fin (n + 1), p ∣ hilbertBurchMinor M i) →
      Function.Injective (Matrix.mulVecLin M) ∧
        LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
        LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M) :=
  ⟨hb_exact_regSeq M ha, fun {_ _} hex hcop => hb_exact_ufd ha hex hcop⟩

/-- **Hilbert–Burch Part 3 — Converse Structure Theorem for Length-`1` Free Resolutions (`∃!` up
to Unit):** over any UFD `R`, and over any commutative ring when `hilbertBurchIdeal M = ⊤`
(unit-minor case), every ideal `I` containing a non-zero-divisor with an exact length-`1` free
resolution `0 → R^n →^M R^{n+1} →^φ I → 0` satisfies `φ = hilbertBurchMap M a` and
`I = a • hilbertBurchIdeal M` for a unique-up-to-unit `a ∈ nonZeroDivisors R`. -/
theorem hilbertBurch_converse_ufd_and_unitMinor {R : Type u} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} {I : Ideal R} {φ : (Fin (n + 1) → R) →ₗ[R] R}
    (hI : ∃ c : R, c ∈ I ∧ c ∈ nonZeroDivisors R)
    (hinj : Function.Injective (Matrix.mulVecLin M))
    (hexact : LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker φ)
    (hsurj : LinearMap.range φ = I) :
    (∀ [IsDomain R] [UniqueFactorizationMonoid R],
      (∃ i : Fin (n + 1), hilbertBurchMinor M i ≠ 0) ∧
      (∀ p : R, Irreducible p → ¬ ∀ i : Fin (n + 1), p ∣ hilbertBurchMinor M i) ∧
      (∃! a : R, a ∈ nonZeroDivisors R ∧ φ = hilbertBurchMap M a) ∧
      (∃ a : R, a ∈ nonZeroDivisors R ∧ I = a • hilbertBurchIdeal M ∧
        ∀ b : R, I = b • hilbertBurchIdeal M → Associated a b)) ∧
    (hilbertBurchIdeal M = ⊤ →
      (∃! a : R, a ∈ nonZeroDivisors R ∧ φ = hilbertBurchMap M a) ∧
      (∃ a : R, a ∈ nonZeroDivisors R ∧ I = a • hilbertBurchIdeal M ∧
        ∀ b : R, I = b • hilbertBurchIdeal M → Associated a b)) :=
  ⟨fun {_ _} => hb_converse_ufd hI hinj hexact hsurj,
   hb_converse_unitMinor hI hexact hsurj⟩

section TwistedCubicPrivate

private theorem algEquiv_poly_sub_C {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] Polynomial B) (c : B) :
    let g := e.symm (Polynomial.X - Polynomial.C c)
    g ∈ nonZeroDivisors A ∧
      ∀ p : A, Polynomial.eval c (e p) = 0 ↔ p ∈ Ideal.span ({g} : Set A) := by
  intro g
  have hge : e g = Polynomial.X - Polynomial.C c := e.apply_symm_apply _
  refine ⟨mem_nonZeroDivisors_iff_left.mpr fun p hp => e.injective ?_, fun p => ⟨fun hp0 => ?_, ?_⟩⟩
  · have hmul : (Polynomial.X - Polynomial.C c) * e p = 0 := by
      rw [← hge, ← map_mul, hp, map_zero]
    rw [map_zero]
    exact (Polynomial.monic_X_sub_C c).isRegular.left (hmul.trans (mul_zero _).symm)
  · have hmod := Polynomial.modByMonic_add_div (e p) (Polynomial.X - Polynomial.C c)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hp0, map_zero, zero_add] at hmod
    refine Ideal.mem_span_singleton.mpr ⟨e.symm (e p /ₘ (Polynomial.X - Polynomial.C c)),
      e.injective ?_⟩
    rw [map_mul, hge, e.apply_symm_apply, hmod]
  · intro hp
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, hge, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul]

private theorem tc_regSeq (R : Type u) [CommRing R] :
    IsRegSeqTwo
      (MvPolynomial.X (1 : Fin 3) - MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) R)
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2) := by
  let e₁ : MvPolynomial (Fin 3) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 3) 1)).trans (MvPolynomial.finSuccEquiv R 2)
  let e₂ : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 1) R) :=
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv R 1)
  have hx : e₁ (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    simpa [e₁] using MvPolynomial.finSuccEquiv_X_succ (R := R) (n := 2) (j := 0)
  have hy : e₁ (MvPolynomial.X 1) = Polynomial.X := by
    simpa [e₁] using MvPolynomial.finSuccEquiv_X_zero (R := R) (n := 2)
  have hz : e₁ (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := by
    simpa [e₁, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] using
      MvPolynomial.finSuccEquiv_X_succ (R := R) (n := 2) (j := 1)
  have h20 : e₂ (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    simpa [e₂] using MvPolynomial.finSuccEquiv_X_succ (R := R) (n := 1) (j := 0)
  have h21 : e₂ (MvPolynomial.X 1) = Polynomial.X := by
    simpa [e₂] using MvPolynomial.finSuccEquiv_X_zero (R := R) (n := 1)
  have hg1 : e₁.symm (Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 2) ^ 2)) =
      MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 := e₁.injective <| by
    rw [e₁.apply_symm_apply, map_sub, map_pow, map_pow, hy, hx]
  have hg2 : e₂.symm (Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 1) ^ 3)) =
      MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 := e₂.injective <| by
    rw [e₂.apply_symm_apply, map_sub, map_pow, map_pow, h21, h20]
  obtain ⟨hreg1, hker1⟩ := algEquiv_poly_sub_C e₁ (MvPolynomial.X (0 : Fin 2) ^ 2)
  have hreg2 := (algEquiv_poly_sub_C e₂ (MvPolynomial.X (0 : Fin 1) ^ 3)).left
  rw [hg1] at hreg1 hker1
  rw [hg2] at hreg2
  refine ⟨hreg1, mem_nonZeroDivisors_iff_left.mpr fun q hq => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← hker1, map_mul, Polynomial.eval_mul, map_sub,
    map_mul, hx, hy, hz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C] at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, ← hker1]
  refine mem_nonZeroDivisors_iff_left.mp hreg2 _ ?_
  rwa [show (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 :
      MvPolynomial (Fin 2) R) = -(MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3) by ring,
    neg_mul, neg_eq_zero] at hq

private theorem hilbertBurch_twistedCubic (R : Type u) [CommRing R] :
    let S := MvPolynomial (Fin 3) R
    let x : S := MvPolynomial.X 0
    let y : S := MvPolynomial.X 1
    let z : S := MvPolynomial.X 2
    let M : Matrix (Fin 3) (Fin 2) S := !![z, y; y, x; x, 1]
    hilbertBurchMinor M 0 = y - x ^ 2 ∧
      hilbertBurchMinor M 1 = x * y - z ∧
      hilbertBurchMinor M 2 = x * z - y ^ 2 ∧
      IsRegSeqTwo (y - x ^ 2) (x * y - z) ∧
      (∀ a : S, a ∈ nonZeroDivisors S →
        Function.Injective (Matrix.mulVecLin M) ∧
          LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
          LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M) ∧
      hilbertBurchIdeal M = RingHom.ker
        (MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ 3] :
          Fin 3 → Polynomial R)).toRingHom := by
  dsimp only
  let S := MvPolynomial (Fin 3) R
  let x : S := MvPolynomial.X 0
  let y : S := MvPolynomial.X 1
  let z : S := MvPolynomial.X 2
  let M : Matrix (Fin 3) (Fin 2) S := !![z, y; y, x; x, 1]
  let φ : S →ₐ[R] Polynomial R :=
    MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 3 → Polynomial R)
  have hd0 : hilbertBurchMinor M 0 = y - x ^ 2 := by
    simp [hilbertBurchMinor, Matrix.det_fin_two, M, sq]
  have hd1 : hilbertBurchMinor M 1 = x * y - z := by
    simp [hilbertBurchMinor, Matrix.det_fin_two, M, show (1 : Fin 3).succAbove 0 = 0 by decide,
      show (1 : Fin 3).succAbove 1 = 2 by decide, mul_comm]
  have hd2 : hilbertBurchMinor M 2 = x * z - y ^ 2 := by
    simp [hilbertBurchMinor, Matrix.det_fin_two, M, show (2 : Fin 3).succAbove 0 = 0 by decide,
      show (2 : Fin 3).succAbove 1 = 1 by decide, mul_comm, sq]
  have hreg2 := tc_regSeq R
  have hexactAll : ∀ a : S, a ∈ nonZeroDivisors S →
      Function.Injective (Matrix.mulVecLin M) ∧
        LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
        LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M := fun a ha =>
    hb_exact_regSeq M ha ⟨y - x ^ 2, x * y - z, hd0 ▸ Ideal.subset_span ⟨0, rfl⟩,
      hd1 ▸ Ideal.subset_span ⟨1, rfl⟩, hreg2⟩
  have hle : hilbertBurchIdeal M ≤ RingHom.ker φ.toRingHom := by
    rw [hilbertBurchIdeal, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    match i with
    | 0 => simp [φ, S, x, y, hd0]
    | 1 => simp [φ, S, x, y, z, hd1, pow_succ, mul_comm]
    | 2 => simp [φ, S, x, y, z, hd2, pow_succ, mul_assoc]
  have hge : RingHom.ker φ.toRingHom ≤ hilbertBurchIdeal M := by
    have hzx3 : z - x ^ 3 ∈ hilbertBurchIdeal M := by
      have hsub : z - x ^ 3 = x * hilbertBurchMinor M 0 - hilbertBurchMinor M 1 := by
        rw [hd0, hd1]
        ring
      exact hsub ▸ (hilbertBurchIdeal M).sub_mem
        ((hilbertBurchIdeal M).mul_mem_left x (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.subset_span ⟨1, rfl⟩)
    have hqeq : Ideal.Quotient.mkₐ R (hilbertBurchIdeal M) =
        (Ideal.Quotient.mkₐ R (hilbertBurchIdeal M)).comp ((Polynomial.aeval x).comp φ) :=
      MvPolynomial.algHom_ext fun i => match i with
        | 0 => by simp [φ, x]
        | 1 => by
          simpa [φ, -map_pow, Polynomial.aeval_X_pow, Ideal.Quotient.eq] using
            (hd0 ▸ Ideal.subset_span ⟨0, rfl⟩ : y - x ^ 2 ∈ hilbertBurchIdeal M)
        | 2 => by simpa [φ, -map_pow, Polynomial.aeval_X_pow, Ideal.Quotient.eq] using hzx3
    intro p hp
    have h := AlgHom.congr_fun hqeq p
    rw [AlgHom.comp_apply, AlgHom.comp_apply, show φ p = 0 from hp, map_zero, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  exact ⟨hd0, hd1, hd2, hreg2, hexactAll, le_antisymm hle hge⟩

private theorem hilbertBurch_depthOne_sharpness :
    let T := MvPolynomial (Fin 2) ℤ
    let Mbad : Matrix (Fin 2) (Fin 1) T :=
      !![MvPolynomial.X 0 ^ 2; MvPolynomial.X 0 * MvPolynomial.X 1]
    MvPolynomial.X 0 ^ 2 ∈ hilbertBurchIdeal Mbad ∧
      (MvPolynomial.X 0 ^ 2 : T) ∈ nonZeroDivisors T ∧
      Function.Injective (Matrix.mulVecLin Mbad) ∧
      ![MvPolynomial.X 0, MvPolynomial.X 1] ∈ LinearMap.ker (hilbertBurchMap Mbad 1) ∧
      ![MvPolynomial.X 0, MvPolynomial.X 1] ∉ LinearMap.range (Matrix.mulVecLin Mbad) := by
  dsimp only
  let T := MvPolynomial (Fin 2) ℤ
  let Mbad : Matrix (Fin 2) (Fin 1) T :=
    !![MvPolynomial.X 0 ^ 2; MvPolynomial.X 0 * MvPolynomial.X 1]
  have hd0 : hilbertBurchMinor Mbad 0 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    simp [hilbertBurchMinor, Mbad]
  have hd1 : hilbertBurchMinor Mbad 1 = -(MvPolynomial.X 0 ^ 2) := by
    simp [hilbertBurchMinor, Mbad, show (1 : Fin 2).succAbove 0 = 0 by decide]
  have hx0sq_mem : (MvPolynomial.X 0 ^ 2 : T) ∈ hilbertBurchIdeal Mbad := by
    rw [show (MvPolynomial.X 0 ^ 2 : T) = -(hilbertBurchMinor Mbad 1) by rw [hd1, neg_neg]]
    exact (hilbertBurchIdeal Mbad).neg_mem (Ideal.subset_span ⟨1, rfl⟩)
  have hx0sq_nzd : (MvPolynomial.X 0 ^ 2 : T) ∈ nonZeroDivisors T :=
    mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0))
  have hmemKer : ![MvPolynomial.X 0, MvPolynomial.X 1] ∈
      LinearMap.ker (hilbertBurchMap Mbad 1) := by
    rw [LinearMap.mem_ker, hilbertBurchMap_apply, Fin.sum_univ_two, hd0, hd1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnotRange : ![MvPolynomial.X 0, MvPolynomial.X 1] ∉
      LinearMap.range (Matrix.mulVecLin Mbad) := by
    rintro ⟨v, hv⟩
    have hrow0 := congrFun hv 0
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Mbad,
      Matrix.of_apply, Matrix.cons_val_zero] at hrow0
    have hev := congrArg (fun p : T =>
      (MvPolynomial.aeval (![Polynomial.X, 0] : Fin 2 → Polynomial ℤ) p).coeff 1) hrow0
    simp [Polynomial.coeff_X_pow_mul'] at hev
  exact ⟨hx0sq_mem, hx0sq_nzd, hb_injective Mbad ⟨MvPolynomial.X 0 ^ 2, hx0sq_mem, hx0sq_nzd⟩,
    hmemKer, hnotRange⟩

end TwistedCubicPrivate

/-- **Hilbert–Burch Part 4 — Concrete `3 × 2` Affine Twisted-Cubic Resolution and Depth-`1`
Sharpness.** -/
theorem hilbertBurch_twistedCubic_and_sharpness (R : Type u) [CommRing R] :
    (let S := MvPolynomial (Fin 3) R
     let x : S := MvPolynomial.X 0
     let y : S := MvPolynomial.X 1
     let z : S := MvPolynomial.X 2
     let M : Matrix (Fin 3) (Fin 2) S := !![z, y; y, x; x, 1]
     hilbertBurchMinor M 0 = y - x ^ 2 ∧
       hilbertBurchMinor M 1 = x * y - z ∧
       hilbertBurchMinor M 2 = x * z - y ^ 2 ∧
       IsRegSeqTwo (y - x ^ 2) (x * y - z) ∧
       (∀ a : S, a ∈ nonZeroDivisors S →
         Function.Injective (Matrix.mulVecLin M) ∧
           LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
           LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M) ∧
       hilbertBurchIdeal M = RingHom.ker
         (MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ 3] :
           Fin 3 → Polynomial R)).toRingHom) ∧
    (let T := MvPolynomial (Fin 2) ℤ
     let Mbad : Matrix (Fin 2) (Fin 1) T :=
       !![MvPolynomial.X 0 ^ 2; MvPolynomial.X 0 * MvPolynomial.X 1]
     MvPolynomial.X 0 ^ 2 ∈ hilbertBurchIdeal Mbad ∧
       (MvPolynomial.X 0 ^ 2 : T) ∈ nonZeroDivisors T ∧
       Function.Injective (Matrix.mulVecLin Mbad) ∧
       ![MvPolynomial.X 0, MvPolynomial.X 1] ∈ LinearMap.ker (hilbertBurchMap Mbad 1) ∧
       ![MvPolynomial.X 0, MvPolynomial.X 1] ∉ LinearMap.range (Matrix.mulVecLin Mbad)) :=
  ⟨hilbertBurch_twistedCubic R, hilbertBurch_depthOne_sharpness⟩

end Cslib.Algebra.Homological.HilbertBurch
