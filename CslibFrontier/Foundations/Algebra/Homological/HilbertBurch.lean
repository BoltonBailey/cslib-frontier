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

import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurComplement
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
    sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- Weak length-`2` regular sequence predicate on `(c₁, c₂)` in a commutative ring `R`
(intentionally allowing `Ideal.span {c₁, c₂} = ⊤` for unit/trivial-ring uniformity). -/
@[expose] def IsRegSeqTwo {R : Type u} [CommRing R] (c₁ c₂ : R) : Prop :=
  c₁ ∈ nonZeroDivisors R ∧
    Ideal.Quotient.mk (Ideal.span ({c₁} : Set R)) c₂ ∈
      nonZeroDivisors (R ⧸ Ideal.span ({c₁} : Set R))

section HilbertBurchPrivate

private theorem mem_nzd_mul_left_eq_zero {R : Type u} [CommRing R] {r x : R}
    (hr : r ∈ nonZeroDivisors R) (h : r * x = 0) : x = 0 :=
  mem_nonZeroDivisors_iff_right.mp hr x (mul_comm r x ▸ h)

private theorem hilbertBurch_border_det {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R) :
    (Matrix.of fun i : Fin (n + 1) => Fin.cons (u i) (M i)).det =
      ∑ i : Fin (n + 1), hilbertBurchMinor M i * u i := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i => Fin.cons (u i) (M i)
  rw [Matrix.det_succ_column_zero N]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : N.submatrix i.succAbove Fin.succ = M.submatrix i.succAbove id := by
    ext k j
    simp only [N, Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, id_eq]
  have hcol0 : N i 0 = u i := by simp only [N, Matrix.of_apply, Fin.cons_zero]
  rw [hsub, hcol0, hilbertBurchMinor]
  ring

private theorem hilbertBurch_border_adjugate_zero {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R) (i : Fin (n + 1)) :
    (Matrix.of fun r : Fin (n + 1) => Fin.cons (u r) (M r)).adjugate 0 i =
      hilbertBurchMinor M i := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun r => Fin.cons (u r) (M r)
  change N.adjugate 0 i = hilbertBurchMinor M i
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i, Finset.sum_eq_single (0 : Fin (n + 1))]
  · have hentry : (N.updateRow i (Pi.single 0 1)) i 0 = 1 := by
      rw [Matrix.updateRow_self, Pi.single_eq_same]
    have hsub : (N.updateRow i (Pi.single 0 1)).submatrix i.succAbove (Fin.succAbove 0) =
        M.submatrix i.succAbove id := by
      ext k j
      simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne i k),
        Fin.succAbove_zero, N, Matrix.of_apply, Fin.cons_succ, id_eq]
    rw [Fin.val_zero, add_zero, hentry, mul_one, hsub, hilbertBurchMinor]
  · intro j _ hj0
    rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj0, mul_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin (n + 1))) h0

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
    have hlt : DvdNotUnit x' (p * x') := ⟨hx'0, p, hp.not_isUnit, mul_comm p x'⟩
    have hnotall : ¬ ∀ i : Fin (n + 1), p ∣ d i := hcop p hp
    push Not at hnotall
    obtain ⟨i, hi⟩ := hnotall
    have hpPrime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    have hpdw : p ∣ d i * w := dvd_trans (dvd_mul_right p x') (hdiv i)
    obtain ⟨w', rfl⟩ := (hpPrime.dvd_or_dvd hpdw).resolve_left hi
    have hdiv' : ∀ j : Fin (n + 1), x' ∣ d j * w' := fun j => by
      have hj : p * x' ∣ p * (d j * w') := by simpa only [mul_left_comm] using hdiv j
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hj
    exact mul_dvd_mul_left p (ih x' hlt hx'0 w' hdiv')

private theorem submatrix_det_smul_eq_zero_of_mulVec_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} {v : Fin n → R} (hMv : M.mulVec v = 0)
    (i : Fin (n + 1)) : (M.submatrix i.succAbove id).det • v = 0 := by
  let B := M.submatrix i.succAbove id
  have hBv : B.mulVec v = 0 := by ext k; exact congrFun hMv (i.succAbove k)
  calc
    B.det • v = (B.det • (1 : Matrix (Fin n) (Fin n) R)).mulVec v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = (B.adjugate * B).mulVec v := by rw [Matrix.adjugate_mul]
    _ = B.adjugate.mulVec (B.mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hBv, Matrix.mulVec_zero]

private theorem exists_col0_ne_zero_of_inj {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 1)) K} (hinj : Function.Injective (Matrix.mulVecLin A)) :
    ∃ r₀ : Fin (n + 2), A r₀ 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : Matrix.mulVecLin A (Pi.single 0 (1 : K)) = Matrix.mulVecLin A 0 := by
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_zero, Pi.zero_apply]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [Pi.single_eq_same, hall r, zero_mul]
    · intro j _ hj0; rw [Pi.single_eq_of_ne hj0, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin (n + 1))) h0
  have h10 : (1 : K) = 0 := by
    simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun (hinj hzero) 0
  exact one_ne_zero h10

private theorem schurComplement_inj {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 1)) K} (hinj : Function.Injective (Matrix.mulVecLin A))
    {r₀ : Fin (n + 2)} (hr₀ : A r₀ 0 ≠ 0) :
    Function.Injective (Matrix.mulVecLin (fun (k : Fin (n + 1)) (j : Fin n) =>
      A (r₀.succAbove k) j.succ - A (r₀.succAbove k) 0 * (A r₀ 0)⁻¹ * A r₀ j.succ)) := by
  let B : Matrix (Fin (n + 1)) (Fin n) K := fun k j =>
    A (r₀.succAbove k) j.succ - A (r₀.succAbove k) 0 * (A r₀ 0)⁻¹ * A r₀ j.succ
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro w hw
  rw [Submodule.mem_bot]
  have hBw : B.mulVec w = 0 := LinearMap.mem_ker.mp hw
  let v₀ : K := -(A r₀ 0)⁻¹ * ∑ j : Fin n, A r₀ j.succ * w j
  let v : Fin (n + 1) → K := Fin.cons v₀ w
  have hAv : A.mulVec v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ,
      Pi.zero_apply]
    by_cases hrr0 : r = r₀
    · subst hrr0
      dsimp only [v₀]
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hr₀, neg_one_mul, neg_add_cancel]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hrr0
      have hBwk : (B.mulVec w) k = 0 := congrFun hBw k
      simp only [Matrix.mulVec, dotProduct, B] at hBwk
      have hexp : ∑ j : Fin n,
          (A (r₀.succAbove k) j.succ -
            A (r₀.succAbove k) 0 * (A r₀ 0)⁻¹ * A r₀ j.succ) * w j =
          (∑ j : Fin n, A (r₀.succAbove k) j.succ * w j) -
            A (r₀.succAbove k) 0 * (A r₀ 0)⁻¹ * ∑ j : Fin n, A r₀ j.succ * w j := by
        sum_ring
      rw [hexp] at hBwk
      dsimp only [v₀]
      calc
        A (r₀.succAbove k) 0 * (-(A r₀ 0)⁻¹ * ∑ j : Fin n, A r₀ j.succ * w j) +
            ∑ j : Fin n, A (r₀.succAbove k) j.succ * w j
            = (∑ j : Fin n, A (r₀.succAbove k) j.succ * w j) -
                A (r₀.succAbove k) 0 * (A r₀ 0)⁻¹ * ∑ j : Fin n, A r₀ j.succ * w j := by ring
        _ = 0 := hBwk
  have hv0 : v = 0 := hinj (by simpa only [Matrix.mulVecLin_apply, map_zero] using hAv)
  ext j
  simpa only [v, Fin.cons_succ, Pi.zero_apply] using congrFun hv0 j.succ

private theorem exists_rowPerm_succAbove {n : ℕ} {r₀ : Fin (n + 2)} {k₀ : Fin (n + 1)}
    {p : Fin (n + 1)} (hp : (r₀.succAbove k₀).succAbove p = r₀) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a : Fin n,
      r₀.succAbove (k₀.succAbove (σ a)) = (r₀.succAbove k₀).succAbove (Equiv.swap p 0 a.succ) := by
  let i₀ := r₀.succAbove k₀
  let f₁ : Fin n → Fin (n + 2) := fun a => i₀.succAbove (Equiv.swap p 0 a.succ)
  let f₂ : Fin n → Fin (n + 2) := fun a => r₀.succAbove (k₀.succAbove a)
  have hf1_ne_r0 : ∀ a : Fin n, f₁ a ≠ r₀ := fun a heq => by
    have h2 : Equiv.swap p 0 a.succ = p := Fin.succAbove_right_injective (heq.trans hp.symm)
    have h4 : a.succ = 0 := by
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_self] using congrArg (Equiv.swap p 0) h2
    exact Fin.succ_ne_zero a h4
  have hf1_in_f2 : ∀ a : Fin n, ∃ c : Fin n, f₂ c = f₁ a := by
    intro a
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (hf1_ne_r0 a)
    have hne : k ≠ k₀ := fun heq =>
      Fin.succAbove_ne i₀ _ (hk.symm.trans (congrArg r₀.succAbove heq))
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨c, hk⟩
  have hf1_inj : Function.Injective f₁ :=
    Fin.succAbove_right_injective.comp ((Equiv.swap p 0).injective.comp (Fin.succ_injective n))
  let permFun : Fin n → Fin n := fun a => Classical.choose (hf1_in_f2 a)
  have hspec : ∀ a, f₂ (permFun a) = f₁ a := fun a => Classical.choose_spec (hf1_in_f2 a)
  have hinj : Function.Injective permFun := fun a₁ a₂ heq =>
    hf1_inj ((hspec a₁).symm.trans ((congrArg f₂ heq).trans (hspec a₂)))
  exact ⟨Equiv.ofBijective permFun ((Finite.injective_iff_bijective).mp hinj), hspec⟩

private theorem field_inj_iff_exists_minor_ne_zero {K : Type u} [Field K] :
    ∀ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) K),
      Function.Injective (Matrix.mulVecLin A) ↔
        ∃ i : Fin (n + 1), (A.submatrix i.succAbove id).det ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro A
    refine ⟨fun _ => ⟨0, ?_⟩, fun _ _ _ _ => funext fun j => Fin.elim0 j⟩
    simp only [Matrix.det_isEmpty, ne_eq, one_ne_zero, not_false_eq_true]
  | succ n ih =>
    intro A
    constructor
    · intro hinj
      obtain ⟨r₀, hr₀⟩ := exists_col0_ne_zero_of_inj hinj
      let B : Matrix (Fin (n + 1)) (Fin n) K := fun k j =>
        A (r₀.succAbove k) j.succ - A (r₀.succAbove k) 0 * (A r₀ 0)⁻¹ * A r₀ j.succ
      obtain ⟨k₀, hk₀⟩ := (ih B).mp (schurComplement_inj hinj hr₀)
      obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne r₀ k₀).symm
      obtain ⟨σ, hσ⟩ := exists_rowPerm_succAbove hp
      let S := A.submatrix (r₀.succAbove k₀).succAbove id
      let S' := S.submatrix (Equiv.swap p 0) id
      have hS'00 : S' 0 0 = A r₀ 0 := by
        simp only [S', S, Matrix.submatrix_apply, Equiv.swap_apply_right, hp, id_eq]
      have hschur_eq : (Matrix.of fun (a b : Fin n) =>
          S' a.succ b.succ - S' a.succ 0 * (S' 0 0)⁻¹ * S' 0 b.succ) =
          (B.submatrix k₀.succAbove id).submatrix σ id := by
        ext a b
        have hS'0b : S' 0 b.succ = A r₀ b.succ := by
          simp only [S', S, Matrix.submatrix_apply, Equiv.swap_apply_right, hp, id_eq]
        simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
        rw [hS'00, hS'0b]
        simp only [S', S, B, Matrix.submatrix_apply, id_eq, hσ a]
      have hS'_ne : S'.det ≠ 0 := by
        rw [Matrix.det_eq_pivot_mul_schur S' (hS'00.symm ▸ hr₀), hschur_eq, hS'00,
          Matrix.det_permute]
        refine mul_ne_zero hr₀ (fun h0 => ?_)
        have hu : IsUnit ((Equiv.Perm.sign σ : ℤ) : K) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
          · rw [h1, Units.val_one, Int.cast_one]; exact isUnit_one
          · rw [hm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
            exact isUnit_one.neg
        exact hk₀ ((hu.mul_right_eq_zero).mp h0)
      refine ⟨r₀.succAbove k₀, fun hS0 => hS'_ne ?_⟩
      change (S.submatrix (Equiv.swap p 0) id).det = 0
      rw [Matrix.det_permute, hS0, mul_zero]
    · rintro ⟨i, hi⟩
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      have hdetv := submatrix_det_smul_eq_zero_of_mulVec_eq_zero (LinearMap.mem_ker.mp hv) i
      ext j
      have hj := congrFun hdetv j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left hi

private theorem hb_syzygy {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (j : Fin n) :
    ∑ i : Fin (n + 1), hilbertBurchMinor M i * M i j = 0 := by
  rw [← hilbertBurch_border_det M (fun i => M i j)]
  refine Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm fun k => ?_
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]

private theorem hb_comp_zero {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (a : R) :
    (hilbertBurchMap M a).comp (Matrix.mulVecLin M) = 0 := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.zero_apply]
  change ∑ i : Fin (n + 1), (a * hilbertBurchMinor M i) * (M.mulVec v) i = 0
  calc
    ∑ i : Fin (n + 1), (a * hilbertBurchMinor M i) * (∑ j : Fin n, M i j * v j)
        = ∑ j : Fin n, (a * v j) * ∑ i : Fin (n + 1), hilbertBurchMinor M i * M i j := by
      sum_ring
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hb_syzygy M j, mul_zero]

private theorem hb_range {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (a : R) :
    LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M := by
  have hrange1 : hilbertBurchIdeal M ≤ LinearMap.range (hilbertBurchMap M 1) := by
    rw [hilbertBurchIdeal, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    change ∑ k : Fin (n + 1),
        (1 * hilbertBurchMinor M k) * (Pi.single i (1 : R) : Fin (n + 1) → R) k =
      hilbertBurchMinor M i
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul, mul_one]
    · intro k _ hki; rw [Pi.single_eq_of_ne hki, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨∑ i : Fin (n + 1), u i * hilbertBurchMinor M i,
      Submodule.sum_mem _ fun i _ =>
        (hilbertBurchIdeal M).mul_mem_left (u i) (Ideal.subset_span ⟨i, rfl⟩), ?_⟩
    sum_ring [smul_eq_mul, hilbertBurchMap, LinearMap.coe_mk, AddHom.coe_mk]
  · intro x hx
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨u, hu⟩ := hrange1 hy
    refine ⟨u, ?_⟩
    change ∑ i : Fin (n + 1), (a * hilbertBurchMinor M i) * u i = a • y
    rw [smul_eq_mul, ← hu]
    change ∑ i : Fin (n + 1), (a * hilbertBurchMinor M i) * u i =
      a * ∑ i : Fin (n + 1), (1 * hilbertBurchMinor M i) * u i
    sum_ring

private theorem hb_adjugate {R : Type u} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} {u : Fin (n + 1) → R}
    (hu : u ∈ LinearMap.ker (hilbertBurchMap M 1)) (i : Fin (n + 1)) :
    ∃ w : Fin n → R, hilbertBurchMinor M i • u = M.mulVec w := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun r => Fin.cons (u r) (M r)
  have hNdet : N.det = 0 := by
    rw [hilbertBurch_border_det]
    have hker : hilbertBurchMap M 1 u = 0 := LinearMap.mem_ker.mp hu
    change ∑ k : Fin (n + 1), (1 * hilbertBurchMinor M k) * u k = 0 at hker
    simpa only [one_mul] using hker
  have hmul0 : N * N.adjugate = 0 := by rw [Matrix.mul_adjugate, hNdet, zero_smul]
  refine ⟨fun j => -(N.adjugate j.succ i), ?_⟩
  ext r
  have hri : (N * N.adjugate) r i = 0 := by rw [hmul0]; rfl
  simp only [Matrix.mul_apply, Fin.sum_univ_succ] at hri
  have hN0 : N r 0 = u r := by simp only [N, Matrix.of_apply, Fin.cons_zero]
  rw [hN0, hilbertBurch_border_adjugate_zero M u i] at hri
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin n, M r j * -(N.adjugate j.succ i) =
      -(∑ j : Fin n, N r j.succ * N.adjugate j.succ i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [N, Matrix.of_apply, Fin.cons_succ, mul_neg]
  rw [hsum, mul_comm]
  exact eq_neg_of_add_eq_zero_left hri

private theorem hb_injective {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R)
    (hc : ∃ c : R, c ∈ hilbertBurchIdeal M ∧ c ∈ nonZeroDivisors R) :
    Function.Injective (Matrix.mulVecLin M) := by
  obtain ⟨c, hcMem, hcNzd⟩ := hc
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have hMv : M.mulVec v = 0 := LinearMap.mem_ker.mp hv
  let ann : Ideal R :=
    { carrier := {x : R | x • v = 0}
      zero_mem' := by simp only [Set.mem_ofPred_eq, zero_smul]
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, add_smul] at hx hy ⊢
        rw [hx, hy, add_zero]
      smul_mem' := fun r {x} hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_smul] at hx ⊢
        rw [hx, smul_zero] }
  have hle : hilbertBurchIdeal M ≤ ann := by
    rw [hilbertBurchIdeal, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change hilbertBurchMinor M i • v = 0
    rw [hilbertBurchMinor, mul_smul,
      submatrix_det_smul_eq_zero_of_mulVec_eq_zero hMv i, smul_zero]
  have hcv : c • v = 0 := hle hcMem
  ext j
  have hj := congrFun hcv j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  exact mem_nzd_mul_left_eq_zero hcNzd hj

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
    LinearMap.ker (hilbertBurchMap M a) = LinearMap.ker (hilbertBurchMap M 1) := by
  ext u
  simp only [LinearMap.mem_ker]
  change (∑ i : Fin (n + 1), (a * hilbertBurchMinor M i) * u i = 0) ↔
    (∑ i : Fin (n + 1), (1 * hilbertBurchMinor M i) * u i = 0)
  have hfactor : ∑ i : Fin (n + 1), (a * hilbertBurchMinor M i) * u i =
      a * ∑ i : Fin (n + 1), (1 * hilbertBurchMinor M i) * u i := by
    sum_ring
  rw [hfactor]
  exact ⟨fun h => mem_nzd_mul_left_eq_zero ha h, fun h => by rw [h, mul_zero]⟩

private theorem hb_exact_regSeq {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) {a : R} (ha : a ∈ nonZeroDivisors R)
    (hreg : ∃ c₁ c₂ : R, c₁ ∈ hilbertBurchIdeal M ∧ c₂ ∈ hilbertBurchIdeal M ∧
      IsRegSeqTwo c₁ c₂) :
    Function.Injective (Matrix.mulVecLin M) ∧
      LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
      LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₁Nzd, hc₂Reg⟩ := hreg
  have hinj := hb_injective M ⟨c₁, hc₁, hc₁Nzd⟩
  refine ⟨hinj, le_antisymm (fun _ ⟨v, hv⟩ => hv ▸ LinearMap.congr_fun (hb_comp_zero M a) v) ?_,
    hb_range M a⟩
  intro u hu
  rw [hb_ker_eq_of_nzd M ha] at hu
  let J : Ideal R :=
    { carrier := {x : R | ∃ w : Fin n → R, x • u = M.mulVec w}
      zero_mem' := ⟨0, by rw [zero_smul, Matrix.mulVec_zero]⟩
      add_mem' := by
        rintro _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
        exact ⟨w₁ + w₂, by rw [add_smul, hw₁, hw₂, Matrix.mulVec_add]⟩
      smul_mem' := by
        rintro r _ ⟨w, hw⟩
        exact ⟨r • w, by rw [smul_eq_mul, mul_smul, hw, Matrix.mulVec_smul]⟩ }
  have hJ : hilbertBurchIdeal M ≤ J := by
    rw [hilbertBurchIdeal, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hb_adjugate hu i
  obtain ⟨v₁, hv₁⟩ := hJ hc₁
  obtain ⟨v₂, hv₂⟩ := hJ hc₂
  have hvEq : c₂ • v₁ = c₁ • v₂ := hinj <| by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← hv₁, ← hv₂, smul_comm]
  have hdiv : ∀ j : Fin n, ∃ z : R, c₁ * z = v₁ j := fun j => by
    have hj : c₂ * v₁ j = c₁ * v₂ j := congrFun hvEq j
    have hmk0 : Ideal.Quotient.mk (Ideal.span ({c₁} : Set R)) c₂ *
        Ideal.Quotient.mk (Ideal.span ({c₁} : Set R)) (v₁ j) = 0 := by
      rw [← map_mul, hj, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨v₂ j, rfl⟩
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (mem_nzd_mul_left_eq_zero hc₂Reg hmk0))
    exact ⟨z, hz.symm⟩
  let z : Fin n → R := fun j => Classical.choose (hdiv j)
  have hz : c₁ • z = v₁ := funext fun j => Classical.choose_spec (hdiv j)
  refine ⟨z, ?_⟩
  have hcu : c₁ • M.mulVec z = c₁ • u := by rw [← Matrix.mulVec_smul, hz, hv₁]
  ext r
  exact sub_eq_zero.mp (mem_nzd_mul_left_eq_zero hc₁Nzd
    (by rw [mul_sub]; exact sub_eq_zero.mpr (congrFun hcu r)))

private theorem hb_exact_ufd {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin n) R} {a : R} (ha : a ∈ nonZeroDivisors R)
    (hex : ∃ i : Fin (n + 1), hilbertBurchMinor M i ≠ 0)
    (hcop : ∀ p : R, Irreducible p → ¬ ∀ i : Fin (n + 1), p ∣ hilbertBurchMinor M i) :
    Function.Injective (Matrix.mulVecLin M) ∧
      LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
      LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀Nzd : hilbertBurchMinor M i₀ ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_ne_zero hi₀
  have hinj := hb_injective M ⟨hilbertBurchMinor M i₀, Ideal.subset_span ⟨i₀, rfl⟩, hi₀Nzd⟩
  refine ⟨hinj, le_antisymm (fun _ ⟨v, hv⟩ => hv ▸ LinearMap.congr_fun (hb_comp_zero M a) v) ?_,
    hb_range M a⟩
  intro u hu
  rw [hb_ker_eq_of_nzd M ha] at hu
  let w : Fin (n + 1) → (Fin n → R) := fun i => Classical.choose (hb_adjugate hu i)
  have hw : ∀ i, hilbertBurchMinor M i • u = M.mulVec (w i) :=
    fun i => Classical.choose_spec (hb_adjugate hu i)
  have hdiv : ∀ j : Fin n, hilbertBurchMinor M i₀ ∣ w i₀ j := fun j => by
    refine ufd_dvd_of_dvd_mul_forall hcop (hilbertBurchMinor M i₀) hi₀
      (w i₀ j) fun i => ?_
    have hvec : hilbertBurchMinor M i • w i₀ = hilbertBurchMinor M i₀ • w i := hinj <| by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_smul,
        ← hw i₀, ← hw i, smul_comm]
    exact ⟨w i j, by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hvec j⟩
  let z : Fin n → R := fun j => Classical.choose (hdiv j)
  have hz : hilbertBurchMinor M i₀ • z = w i₀ :=
    funext fun j => (Classical.choose_spec (hdiv j)).symm
  refine ⟨z, ?_⟩
  have hcu : hilbertBurchMinor M i₀ • M.mulVec z = hilbertBurchMinor M i₀ • u := by
    rw [← Matrix.mulVec_smul, hz, hw i₀]
  ext r
  exact sub_eq_zero.mp (mem_nzd_mul_left_eq_zero hi₀Nzd
    (by rw [mul_sub]; exact sub_eq_zero.mpr (congrFun hcu r)))

private theorem hb_cross_eq {R : Type u} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} {φ : (Fin (n + 1) → R) →ₗ[R] R}
    (hexact : LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker φ)
    (i j : Fin (n + 1)) :
    hilbertBurchMinor M i * φ (Pi.single j 1) = hilbertBurchMinor M j * φ (Pi.single i 1) := by
  let f : Fin (n + 1) → R := fun k => φ (Pi.single k 1)
  let u : Fin (n + 1) → R := f j • Pi.single i (1 : R) - f i • Pi.single j (1 : R)
  have huKer : u ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self]
  obtain ⟨v, hv⟩ := hexact.symm ▸ huKer
  have hhb0 : hilbertBurchMap M 1 u = 0 := hv ▸ LinearMap.congr_fun (hb_comp_zero M 1) v
  have hsingle : ∀ k : Fin (n + 1),
      hilbertBurchMap M 1 (Pi.single k 1) = hilbertBurchMinor M k := fun k => by
    change ∑ l : Fin (n + 1),
        (1 * hilbertBurchMinor M l) * (Pi.single k (1 : R) : Fin (n + 1) → R) l = _
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, one_mul, mul_one]
    · intro l _ hlk; rw [Pi.single_eq_of_ne hlk, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hsingle i, hsingle j,
    sub_eq_zero] at hhb0
  calc
    hilbertBurchMinor M i * f j = f j * hilbertBurchMinor M i := mul_comm _ _
    _ = f i * hilbertBurchMinor M j := hhb0
    _ = hilbertBurchMinor M j * f i := mul_comm _ _

private theorem hb_phi_eq_sum {R : Type u} [CommRing R] {n : ℕ}
    (φ : (Fin (n + 1) → R) →ₗ[R] R) (u : Fin (n + 1) → R) :
    φ u = ∑ i : Fin (n + 1), φ (Pi.single i 1) * u i := by
  have hu : u = ∑ i : Fin (n + 1), u i • Pi.single i (1 : R) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro i _ hik
      simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hik), smul_eq_mul, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hu]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem hb_nzd_of_smul_ideal {R : Type u} [CommRing R] {I J : Ideal R} {a : R}
    (hI : ∃ c : R, c ∈ I ∧ c ∈ nonZeroDivisors R) (hI_eq : I = a • J) :
    a ∈ nonZeroDivisors R := by
  obtain ⟨c, hcI, hcNzd⟩ := hI
  rw [hI_eq, Submodule.mem_smul_pointwise_iff_exists] at hcI
  obtain ⟨y, _, hyc⟩ := hcI
  rw [mem_nonZeroDivisors_iff_right]
  intro x hxa
  apply mem_nzd_mul_left_eq_zero hcNzd
  rw [← hyc, smul_eq_mul]
  calc
    a * y * x = y * (x * a) := by ring
    _ = 0 := by rw [hxa, mul_zero]

private theorem hb_exists_minor_ne_zero {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin n) R} (hinj : Function.Injective (Matrix.mulVecLin M)) :
    ∃ i : Fin (n + 1), hilbertBurchMinor M i ≠ 0 := by
  let K := FractionRing R
  let MK : Matrix (Fin (n + 1)) (Fin n) K := M.map (algebraMap R K)
  have hMKinj : Function.Injective (Matrix.mulVecLin MK) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have hMKv : MK.mulVec v = 0 := LinearMap.mem_ker.mp hv
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) v
    let w : Fin n → R := fun j => Classical.choose (hs j)
    have hw : ∀ j, algebraMap R K (w j) = (s : R) • v j := fun j => Classical.choose_spec (hs j)
    have hMw : M.mulVec w = 0 := by
      ext i
      apply IsFractionRing.injective R K
      rw [Pi.zero_apply, map_zero]
      calc
        algebraMap R K ((M.mulVec w) i)
            = ∑ j : Fin n, algebraMap R K (M i j) * algebraMap R K (w j) := by
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
        _ = (s : R) • (MK.mulVec v) i := by
          simp only [MK, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [hw j, Algebra.smul_def, Algebra.smul_def]; ring
        _ = 0 := by rw [hMKv, Pi.zero_apply, smul_zero]
    have hw0 : w = 0 := hinj (by simpa only [Matrix.mulVecLin_apply, map_zero] using hMw)
    ext j
    have hvj : (algebraMap R K (s : R)) * v j = 0 := by
      rw [← Algebra.smul_def, ← hw j, hw0, Pi.zero_apply, map_zero]
    exact (mul_eq_zero.mp hvj).resolve_left fun h0 =>
      nonZeroDivisors.ne_zero s.property (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := (field_inj_iff_exists_minor_ne_zero MK).mp hMKinj
  refine ⟨i, fun h0 => hi ?_⟩
  have hdet : (MK.submatrix i.succAbove id).det =
      algebraMap R K (M.submatrix i.succAbove id).det := by
    have hsub : MK.submatrix i.succAbove id =
        (algebraMap R K).mapMatrix (M.submatrix i.succAbove id) := by ext k j; rfl
    rw [hsub]
    exact (RingHom.map_det (algebraMap R K) (M.submatrix i.succAbove id)).symm
  have hdet0 : (M.submatrix i.succAbove id).det = 0 :=
    (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [hdet, hdet0, map_zero]

private theorem hb_minors_coprime_of_exact {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin n) R}
    {φ : (Fin (n + 1) → R) →ₗ[R] R} (hinj : Function.Injective (Matrix.mulVecLin M))
    (hexact : LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker φ) :
    ∀ p : R, Irreducible p → ¬ ∀ i : Fin (n + 1), p ∣ hilbertBurchMinor M i := by
  intro p hp hall
  have hpPrime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  let P : Ideal R := Ideal.span ({p} : Set R)
  have hPprime : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hpPrime
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  let Kp := FractionRing (R ⧸ P)
  let ψ : R →+* Kp := (algebraMap (R ⧸ P) Kp).comp (Ideal.Quotient.mk P)
  let Mψ : Matrix (Fin (n + 1)) (Fin n) Kp := M.map ψ
  have hall0 : ∀ i : Fin (n + 1), (Mψ.submatrix i.succAbove id).det = 0 := fun i => by
    have hsub : Mψ.submatrix i.succAbove id = ψ.mapMatrix (M.submatrix i.succAbove id) := by
      ext k j; rfl
    rw [hsub, ← RingHom.map_det]
    have hpd : p ∣ (M.submatrix i.succAbove id).det :=
      (hpPrime.dvd_or_dvd (hall i)).resolve_left fun hdvd =>
        hp.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_one.neg.pow _))
    have hmk0 : Ideal.Quotient.mk P (M.submatrix i.succAbove id).det = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hpd)
    simp only [ψ, RingHom.comp_apply, hmk0, map_zero]
  have hkerNe : ∃ v : Fin n → Kp, v ≠ 0 ∧ Mψ.mulVec v = 0 := by
    by_contra hall_v
    push Not at hall_v
    have hIψ : Function.Injective (Matrix.mulVecLin Mψ) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      by_contra hv0
      exact hall_v v hv0 (LinearMap.mem_ker.mp hv)
    obtain ⟨i, hi⟩ := (field_inj_iff_exists_minor_ne_zero Mψ).mp hIψ
    exact hi (hall0 i)
  obtain ⟨vK, hvK_ne, hMψv⟩ := hkerNe
  obtain ⟨s, hs⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (R ⧸ P)) vK
  let vBar : Fin n → (R ⧸ P) := fun j => Classical.choose (hs j)
  have hvBar : ∀ j, algebraMap (R ⧸ P) Kp (vBar j) = (s : R ⧸ P) • vK j :=
    fun j => Classical.choose_spec (hs j)
  have hvBar_ne : ∃ j : Fin n, vBar j ≠ 0 := by
    by_contra hall0'
    push Not at hall0'
    apply hvK_ne
    ext j
    have h0 : algebraMap (R ⧸ P) Kp (s : R ⧸ P) * vK j = 0 := by
      rw [← Algebra.smul_def, ← hvBar j, hall0' j, map_zero]
    exact (mul_eq_zero.mp h0).resolve_left fun h =>
      nonZeroDivisors.ne_zero s.property
        (IsFractionRing.injective (R ⧸ P) Kp (h.trans (map_zero _).symm))
  let v : Fin n → R := fun j => Classical.choose (Ideal.Quotient.mk_surjective (vBar j))
  have hv_mk : ∀ j, Ideal.Quotient.mk P (v j) = vBar j :=
    fun j => Classical.choose_spec (Ideal.Quotient.mk_surjective (vBar j))
  have hMv_div : ∀ i : Fin (n + 1), p ∣ (M.mulVec v) i := fun i => by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (R ⧸ P) Kp
    rw [map_zero]
    calc
      algebraMap (R ⧸ P) Kp (Ideal.Quotient.mk P ((M.mulVec v) i))
          = ∑ j : Fin n, ψ (M i j) * algebraMap (R ⧸ P) Kp (vBar j) := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hv_mk, ψ, RingHom.comp_apply]
      _ = (s : R ⧸ P) • (Mψ.mulVec vK) i := by
        simp only [Mψ, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [hvBar j, Algebra.smul_def, Algebra.smul_def]; ring
      _ = 0 := by rw [hMψv, Pi.zero_apply, smul_zero]
  let u : Fin (n + 1) → R := fun i => Classical.choose (hMv_div i)
  have hMv_eq : M.mulVec v = p • u := funext fun i => Classical.choose_spec (hMv_div i)
  have hφu : φ u = 0 := by
    have h0 : φ (M.mulVec v) = 0 := LinearMap.mem_ker.mp (hexact ▸ ⟨v, rfl⟩)
    rw [hMv_eq, map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hp.ne_zero
  have huRange : u ∈ LinearMap.range (Matrix.mulVecLin M) := hexact.symm ▸ hφu
  obtain ⟨w, hw⟩ := huRange
  have hv_eq : v = p • w := hinj <| by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, hMv_eq]
    rw [Matrix.mulVecLin_apply] at hw
    rw [hw]
  obtain ⟨j₀, hj₀⟩ := hvBar_ne
  exact hj₀ (by
    rw [← hv_mk j₀, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨w j₀, congrFun hv_eq j₀⟩)

private theorem hb_map_single {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin n) R) (a : R) (j : Fin (n + 1)) :
    hilbertBurchMap M a (Pi.single j 1) = a * hilbertBurchMinor M j := by
  change ∑ k : Fin (n + 1),
    (a * hilbertBurchMinor M k) * (Pi.single j (1 : R) : Fin (n + 1) → R) k = _
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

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
  have hf_eq : ∀ i, φ (Pi.single i 1) = a * hilbertBurchMinor M i := fun i => by
    refine mul_left_cancel₀ hi₀ ?_
    calc
      hilbertBurchMinor M i₀ * φ (Pi.single i 1)
          = hilbertBurchMinor M i * φ (Pi.single i₀ 1) := hb_cross_eq hexact i₀ i
      _ = hilbertBurchMinor M i * (hilbertBurchMinor M i₀ * a) := by rw [haEq]
      _ = hilbertBurchMinor M i₀ * (a * hilbertBurchMinor M i) := by ring
  have hφ_hb : φ = hilbertBurchMap M a := LinearMap.ext fun u => by
    rw [hb_phi_eq_sum φ u]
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
    have hba : b • hilbertBurchIdeal M = a • hilbertBurchIdeal M := hbI.symm.trans hI_eq
    have hbdvd : ∀ i, b ∣ hilbertBurchMinor M i * a := fun i => by
      have hmem : a * hilbertBurchMinor M i ∈ b • hilbertBurchIdeal M := by
        rw [hba, Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨hilbertBurchMinor M i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
      rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
      obtain ⟨y, _, hy⟩ := hmem
      exact ⟨y, by rw [mul_comm, ← hy, smul_eq_mul]⟩
    have hb0 : b ≠ 0 := fun hbzero => by
      obtain ⟨y, hy⟩ := hbdvd i₀
      rw [hbzero, zero_mul] at hy
      exact mul_ne_zero hi₀ ha0 hy
    have hadvd : ∀ i, a ∣ hilbertBurchMinor M i * b := fun i => by
      have hmem : b * hilbertBurchMinor M i ∈ a • hilbertBurchIdeal M := by
        rw [← hba, Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨hilbertBurchMinor M i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
      rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
      obtain ⟨y, _, hy⟩ := hmem
      exact ⟨y, by rw [mul_comm, ← hy, smul_eq_mul]⟩
    exact associated_of_dvd_dvd
      (ufd_dvd_of_dvd_mul_forall hcop a ha0 b hadvd)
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
    rw [hb_range M 1, one_smul, hTop]; exact Submodule.mem_top
  obtain ⟨r, hr⟩ := h1mem
  have hrsum : ∑ i : Fin (n + 1), hilbertBurchMinor M i * r i = 1 := by
    change ∑ i, (1 * hilbertBurchMinor M i) * r i = 1 at hr
    simpa only [one_mul] using hr
  let a : R := ∑ i : Fin (n + 1), r i * φ (Pi.single i 1)
  have hf_eq : ∀ j : Fin (n + 1), a * hilbertBurchMinor M j = φ (Pi.single j 1) := fun j => by
    calc
      a * hilbertBurchMinor M j
          = ∑ i, r i * (hilbertBurchMinor M j * φ (Pi.single i 1)) := by sum_ring [a]
      _ = ∑ i, r i * (hilbertBurchMinor M i * φ (Pi.single j 1)) :=
        Finset.sum_congr rfl fun i _ => by rw [← hb_cross_eq hexact i j]
      _ = (∑ i, hilbertBurchMinor M i * r i) * φ (Pi.single j 1) := by sum_ring
      _ = φ (Pi.single j 1) := by rw [hrsum, one_mul]
  have hφ_hb : φ = hilbertBurchMap M a := LinearMap.ext fun u => by
    rw [hb_phi_eq_sum φ u]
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
      _ = ∑ j, (b * hilbertBurchMinor M j) * r j := by sum_ring
      _ = ∑ j, (a * hilbertBurchMinor M j) * r j :=
        Finset.sum_congr rfl fun j _ => by rw [hbd j]
      _ = a * ∑ j, hilbertBurchMinor M j * r j := by sum_ring
      _ = a := by rw [hrsum, mul_one]
  have hassoc : ∀ b : R, I = b • hilbertBurchIdeal M → Associated a b := fun b hbI => by
    have hba : a • (⊤ : Ideal R) = b • (⊤ : Ideal R) := by rw [← hTop, ← hI_eq, hbI]
    have ha_in : a ∈ b • (⊤ : Ideal R) := by
      rw [← hba, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨1, Submodule.mem_top, by rw [smul_eq_mul, mul_one]⟩
    have hb_in : b ∈ a • (⊤ : Ideal R) := by
      rw [hba, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨1, Submodule.mem_top, by rw [smul_eq_mul, mul_one]⟩
    rw [Submodule.mem_smul_pointwise_iff_exists] at ha_in hb_in
    obtain ⟨u, _, hu⟩ := ha_in
    obtain ⟨v, _, hv⟩ := hb_in
    rw [smul_eq_mul] at hu hv
    have hvu : v * u = 1 := sub_eq_zero.mp (mem_nzd_mul_left_eq_zero haNzd <| by
      calc
        a * (v * u - 1) = (a * v) * u - a := by ring
        _ = b * u - a := by rw [hv]
        _ = 0 := by rw [hu, sub_self])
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

private theorem tcEquiv1_vars (R : Type u) [CommRing R] :
    let e₁ : MvPolynomial (Fin 3) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
      (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 3) 1)).trans (MvPolynomial.finSuccEquiv R 2)
    e₁ (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) ∧
      e₁ (MvPolynomial.X 1) = Polynomial.X ∧
      e₁ (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_left]
    exact MvPolynomial.finSuccEquiv_X_succ (j := 0)
  · rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_right]
    exact MvPolynomial.finSuccEquiv_X_zero
  · have hsw : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsw]
    exact MvPolynomial.finSuccEquiv_X_succ (j := 1)

private theorem tcEquiv2_vars (R : Type u) [CommRing R] :
    let e₂ : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 1) R) :=
      (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv R 1)
    e₂ (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) ∧
      e₂ (MvPolynomial.X 1) = Polynomial.X := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_left]
    exact MvPolynomial.finSuccEquiv_X_succ (j := 0)
  · rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_right]
    exact MvPolynomial.finSuccEquiv_X_zero

private theorem tc_div_y_sub_x2 {R : Type u} [CommRing R] (p : MvPolynomial (Fin 3) R) :
    let e₁ : MvPolynomial (Fin 3) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
      (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 3) 1)).trans (MvPolynomial.finSuccEquiv R 2)
    let ev₁ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] :
        Fin 3 → MvPolynomial (Fin 2) R)
    ∃ h : MvPolynomial (Fin 3) R,
      p = e₁.symm (Polynomial.C (ev₁ p)) + (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) * h := by
  dsimp only
  let e₁ : MvPolynomial (Fin 3) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 3) 1)).trans (MvPolynomial.finSuccEquiv R 2)
  let ev₁ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] :
      Fin 3 → MvPolynomial (Fin 2) R)
  obtain ⟨hx, hy, hz⟩ := tcEquiv1_vars R
  have hev : ∀ q : MvPolynomial (Fin 3) R,
      Polynomial.eval (MvPolynomial.X (0 : Fin 2) ^ 2) (e₁ q) = ev₁ q := by
    let evalHom : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
      { toRingHom :=
          (Polynomial.evalRingHom (MvPolynomial.X (0 : Fin 2) ^ 2)).comp e₁.toRingHom
        commutes' := fun r => by
          change Polynomial.eval _ (e₁ (algebraMap R _ r)) = algebraMap R _ r
          rw [e₁.commutes r]
          exact Polynomial.eval_C }
    have hEq : evalHom = ev₁ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · change Polynomial.eval _ (e₁ (MvPolynomial.X 0)) = ev₁ (MvPolynomial.X 0)
        dsimp only [ev₁]; rw [hx, Polynomial.eval_C, MvPolynomial.aeval_X]; rfl
      · change Polynomial.eval _ (e₁ (MvPolynomial.X 1)) = ev₁ (MvPolynomial.X 1)
        dsimp only [ev₁]; rw [hy, Polynomial.eval_X, MvPolynomial.aeval_X]; rfl
      · change Polynomial.eval _ (e₁ (MvPolynomial.X 2)) = ev₁ (MvPolynomial.X 2)
        dsimp only [ev₁]; rw [hz, Polynomial.eval_C, MvPolynomial.aeval_X]; rfl
    exact AlgHom.congr_fun hEq
  let f1 : Polynomial (MvPolynomial (Fin 2) R) := Polynomial.X - Polynomial.C (MvPolynomial.X 0 ^ 2)
  have hmod := Polynomial.modByMonic_add_div (e₁ p) f1
  have hrem : (e₁ p) %ₘ f1 = Polynomial.C (ev₁ p) :=
    (Polynomial.modByMonic_X_sub_C_eq_C_eval (e₁ p) _).trans (congrArg Polynomial.C (hev p))
  rw [hrem] at hmod
  refine ⟨e₁.symm ((e₁ p) /ₘ f1), e₁.injective ?_⟩
  have hd0 : e₁ (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) = f1 := by
    rw [map_sub, map_pow, hy, hx, ← map_pow]
  rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hd0]
  exact hmod.symm

private theorem tc_minors (R : Type u) [CommRing R] :
    let S := MvPolynomial (Fin 3) R
    let M : Matrix (Fin 3) (Fin 2) S :=
      !![MvPolynomial.X 2, MvPolynomial.X 1;
         MvPolynomial.X 1, MvPolynomial.X 0;
         MvPolynomial.X 0, 1]
    hilbertBurchMinor M 0 = MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 ∧
      hilbertBurchMinor M 1 = MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ∧
      hilbertBurchMinor M 2 = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hilbertBurchMinor, Matrix.det_fin_two]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, id_eq]
    rw [show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]; ring
  · rw [hilbertBurchMinor, Matrix.det_fin_two]
    simp only [Fin.val_one, pow_one, Matrix.submatrix_apply, id_eq]
    rw [show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]; ring
  · rw [hilbertBurchMinor, Matrix.det_fin_two]
    simp only [Fin.val_two, Matrix.submatrix_apply, id_eq]
    rw [show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private theorem tc_regSeq (R : Type u) [CommRing R] :
    IsRegSeqTwo
      (MvPolynomial.X (1 : Fin 3) - MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) R)
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2) := by
  let e₁ : MvPolynomial (Fin 3) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 3) 1)).trans (MvPolynomial.finSuccEquiv R 2)
  let ev₁ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] :
      Fin 3 → MvPolynomial (Fin 2) R)
  let e₂ : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 1) R) :=
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv R 1)
  obtain ⟨hx, hy, _⟩ := tcEquiv1_vars R
  obtain ⟨h20, h21⟩ := tcEquiv2_vars R
  have hMon1 : (Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) R)).Monic := Polynomial.monic_X_sub_C _
  have hreg1 : (MvPolynomial.X (1 : Fin 3) - MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) R) ∈
      nonZeroDivisors (MvPolynomial (Fin 3) R) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro p hp
    have hp' : e₁ (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) * e₁ p = 0 := by
      rw [← map_mul, mul_comm, hp, map_zero]
    rw [map_sub, map_pow, hy, hx, ← map_pow] at hp'
    have h0 : e₁ p = 0 := (hMon1.isRegular.left) (by simpa only [mul_zero] using hp')
    exact e₁.injective (h0.trans (map_zero _).symm)
  have hker_ev1 : ∀ p : MvPolynomial (Fin 3) R,
      ev₁ p = 0 ↔ p ∈ Ideal.span ({MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2} : Set _) := by
    intro p
    refine ⟨fun hp0 => ?_, fun hmem => ?_⟩
    · obtain ⟨h, hh⟩ := tc_div_y_sub_x2 p
      change p = e₁.symm (Polynomial.C (ev₁ p)) +
        (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) * h at hh
      rw [hp0, map_zero, map_zero, zero_add] at hh
      exact Ideal.mem_span_singleton.mpr ⟨h, hh⟩
    · obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hmem
      dsimp only [ev₁]
      rw [map_mul, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_mul]
  have hMon2 : (Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 1) ^ 3 :
      MvPolynomial (Fin 1) R)).Monic := Polynomial.monic_X_sub_C _
  have hreg_z : ∀ q : MvPolynomial (Fin 2) R,
      (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3) * q = 0 → q = 0 := fun q hq => by
    have hq' : e₂ (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3) * e₂ q = 0 := by
      rw [← map_mul, hq, map_zero]
    rw [map_sub, map_pow, h21, h20, ← map_pow] at hq'
    have h0 : e₂ q = 0 := (hMon2.isRegular.left) (by simpa only [mul_zero] using hq')
    exact e₂.injective (h0.trans (map_zero _).symm)
  refine ⟨hreg1, mem_nonZeroDivisors_iff_right.mpr fun q hq => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [mul_comm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← hker_ev1] at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, ← hker_ev1]
  dsimp only [ev₁] at hq ⊢
  rw [map_mul, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X] at hq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons] at hq
  apply hreg_z
  have h1 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 :
      MvPolynomial (Fin 2) R) = -(MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3) := by ring
  rw [h1, neg_mul, neg_eq_zero] at hq
  exact hq

private theorem tc_e1_C_eq {R : Type u} [CommRing R] (q : MvPolynomial (Fin 2) R) :
    ((MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 3) 1)).trans
      (MvPolynomial.finSuccEquiv R 2)).symm (Polynomial.C q) =
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 2] :
        Fin 2 → MvPolynomial (Fin 3) R) q := by
  let e₁ : MvPolynomial (Fin 3) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 3) 1)).trans (MvPolynomial.finSuccEquiv R 2)
  obtain ⟨hx, _, hz⟩ := tcEquiv1_vars R
  let inclC : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
    e₁.symm.toAlgHom.comp { toRingHom := Polynomial.C, commutes' := fun _ => rfl }
  have hhom : inclC = MvPolynomial.aeval
      (![MvPolynomial.X 0, MvPolynomial.X 2] : Fin 2 → MvPolynomial (Fin 3) R) :=
    MvPolynomial.algHom_ext fun i => e₁.injective <| by
      rw [MvPolynomial.aeval_X]
      fin_cases i
      · exact (AlgEquiv.apply_symm_apply e₁ _).trans hx.symm
      · exact (AlgEquiv.apply_symm_apply e₁ _).trans hz.symm
  exact AlgHom.congr_fun hhom q

private theorem tc_eval_e2_eq {R : Type u} [CommRing R] (q : MvPolynomial (Fin 2) R) :
    Polynomial.eval (MvPolynomial.X (0 : Fin 1) ^ 3)
      (((MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans
        (MvPolynomial.finSuccEquiv R 1)) q) =
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 ^ 3] :
        Fin 2 → MvPolynomial (Fin 1) R) q := by
  let e₂ : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 1) R) :=
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv R 1)
  obtain ⟨h20, h21⟩ := tcEquiv2_vars R
  let evalHom2 : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 1) R :=
    { toRingHom := (Polynomial.evalRingHom (MvPolynomial.X (0 : Fin 1) ^ 3)).comp e₂.toRingHom
      commutes' := fun r => by
        change Polynomial.eval _ (e₂ (algebraMap R _ r)) = algebraMap R _ r
        rw [e₂.commutes r]; exact Polynomial.eval_C }
  have hEq : evalHom2 = MvPolynomial.aeval
      (![MvPolynomial.X 0, MvPolynomial.X 0 ^ 3] : Fin 2 → MvPolynomial (Fin 1) R) :=
    MvPolynomial.algHom_ext fun i => by
      fin_cases i
      · change Polynomial.eval _ (e₂ (MvPolynomial.X 0)) = _
        rw [h20, Polynomial.eval_C, MvPolynomial.aeval_X]; rfl
      · change Polynomial.eval _ (e₂ (MvPolynomial.X 1)) = _
        rw [h21, Polynomial.eval_X, MvPolynomial.aeval_X]; rfl
  exact AlgHom.congr_fun hEq q

private theorem tc_toPoly_inj (R : Type u) [CommRing R] :
    Function.Injective (MvPolynomial.aeval (R := R) fun (_ : Fin 1) =>
      (Polynomial.X : Polynomial R)) := by
  let toPoly : MvPolynomial (Fin 1) R →ₐ[R] Polynomial R := MvPolynomial.aeval fun _ => Polynomial.X
  let fromPoly : Polynomial R →ₐ[R] MvPolynomial (Fin 1) R := Polynomial.aeval (MvPolynomial.X 0)
  have hcomp : fromPoly.comp toPoly = AlgHom.id R _ := MvPolynomial.algHom_ext fun i => by
    fin_cases i
    change fromPoly (toPoly (MvPolynomial.X 0)) = MvPolynomial.X 0
    dsimp only [toPoly, fromPoly]; rw [MvPolynomial.aeval_X, Polynomial.aeval_X]
  intro a b hab
  exact (AlgHom.congr_fun hcomp a).symm.trans
    ((congrArg fromPoly hab).trans (AlgHom.congr_fun hcomp b))

private theorem tc_ev_comp (R : Type u) [CommRing R] :
    (MvPolynomial.aeval (R := R) fun (_ : Fin 1) => (Polynomial.X : Polynomial R)).comp
      ((MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 ^ 3] :
          Fin 2 → MvPolynomial (Fin 1) R)).comp
        (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] :
          Fin 3 → MvPolynomial (Fin 2) R))) =
      MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ 3] :
        Fin 3 → Polynomial R) :=
  MvPolynomial.algHom_ext fun i => by
    fin_cases i <;>
      simp [AlgHom.comp_apply, MvPolynomial.aeval_X, map_pow]

private theorem tc_ker_le_ideal (R : Type u) [CommRing R] :
    let S := MvPolynomial (Fin 3) R
    let M : Matrix (Fin 3) (Fin 2) S :=
      !![MvPolynomial.X 2, MvPolynomial.X 1;
         MvPolynomial.X 1, MvPolynomial.X 0;
         MvPolynomial.X 0, 1]
    RingHom.ker (MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ 3] :
      Fin 3 → Polynomial R)).toRingHom ≤ hilbertBurchIdeal M := by
  dsimp only
  intro p hp
  obtain ⟨hd0, hd1, _⟩ := tc_minors R
  obtain ⟨h20, h21⟩ := tcEquiv2_vars R
  let S := MvPolynomial (Fin 3) R
  let x : S := MvPolynomial.X 0; let y : S := MvPolynomial.X 1; let z : S := MvPolynomial.X 2
  let M : Matrix (Fin 3) (Fin 2) S := !![z, y; y, x; x, 1]
  let ev₁ : S →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] :
      Fin 3 → MvPolynomial (Fin 2) R)
  let ev₂ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 1) R :=
    MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 ^ 3] : Fin 2 → MvPolynomial (Fin 1) R)
  let e₂ : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 1) R) :=
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv R 1)
  obtain ⟨h1, hh1⟩ := tc_div_y_sub_x2 p
  have hev2_p : ev₂ (ev₁ p) = 0 := tc_toPoly_inj R <| by
    have h := AlgHom.congr_fun (tc_ev_comp R) p
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
    rw [h, map_zero]
    exact RingHom.mem_ker.mp hp
  let q₂ := e₂ (ev₁ p)
  let f₂ : Polynomial (MvPolynomial (Fin 1) R) := Polynomial.X - Polynomial.C (MvPolynomial.X 0 ^ 3)
  have hmod₂ := Polynomial.modByMonic_add_div q₂ f₂
  rw [(Polynomial.modByMonic_X_sub_C_eq_C_eval q₂ _).trans
    (by rw [tc_eval_e2_eq (ev₁ p), hev2_p, map_zero]), zero_add] at hmod₂
  have hev1_div : ev₁ p = (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0 ^ 3) *
      e₂.symm (q₂ /ₘ f₂) := e₂.injective <| by
    rw [map_mul, map_sub, map_pow, h21, h20, ← map_pow, AlgEquiv.apply_symm_apply]; exact hmod₂.symm
  have hp_decomp : p = (z - x ^ 3) *
      MvPolynomial.aeval (![x, z] : Fin 2 → S) (e₂.symm (q₂ /ₘ f₂)) + (y - x ^ 2) * h1 := by
    calc
      p = MvPolynomial.aeval (![x, z] : Fin 2 → S) (ev₁ p) + (y - x ^ 2) * h1 := by
        rw [← tc_e1_C_eq (ev₁ p)]; exact hh1
      _ = (z - x ^ 3) * MvPolynomial.aeval (![x, z] : Fin 2 → S) (e₂.symm (q₂ /ₘ f₂)) +
            (y - x ^ 2) * h1 := by
          rw [hev1_div, map_mul, map_sub, map_pow]
          simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hzx3 : z - x ^ 3 ∈ hilbertBurchIdeal M := by
    rw [show z - x ^ 3 = x * hilbertBurchMinor M 0 - hilbertBurchMinor M 1 by rw [hd0, hd1]; ring]
    exact (hilbertBurchIdeal M).sub_mem
      ((hilbertBurchIdeal M).mul_mem_left x (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.subset_span ⟨1, rfl⟩)
  rw [hp_decomp]
  exact (hilbertBurchIdeal M).add_mem ((hilbertBurchIdeal M).mul_mem_right _ hzx3)
    ((hilbertBurchIdeal M).mul_mem_right _ (hd0 ▸ Ideal.subset_span ⟨0, rfl⟩))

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
  let x : S := MvPolynomial.X 0; let y : S := MvPolynomial.X 1; let z : S := MvPolynomial.X 2
  let M : Matrix (Fin 3) (Fin 2) S := !![z, y; y, x; x, 1]
  obtain ⟨hd0, hd1, hd2⟩ := tc_minors R
  have hreg2 := tc_regSeq R
  have hexactAll : ∀ a : S, a ∈ nonZeroDivisors S →
      Function.Injective (Matrix.mulVecLin M) ∧
        LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M a) ∧
        LinearMap.range (hilbertBurchMap M a) = a • hilbertBurchIdeal M := fun a ha =>
    hb_exact_regSeq M ha ⟨y - x ^ 2, x * y - z, hd0 ▸ Ideal.subset_span ⟨0, rfl⟩,
      hd1 ▸ Ideal.subset_span ⟨1, rfl⟩, hreg2⟩
  have hle : hilbertBurchIdeal M ≤ RingHom.ker
      (MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ 3] :
        Fin 3 → Polynomial R)).toRingHom := by
    rw [hilbertBurchIdeal, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    fin_cases i
    · change MvPolynomial.aeval _ (hilbertBurchMinor M 0) = 0
      rw [hd0, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    · change MvPolynomial.aeval _ (hilbertBurchMinor M 1) = 0
      rw [hd1, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons]; ring
    · change MvPolynomial.aeval _ (hilbertBurchMinor M 2) = 0
      rw [hd2, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons]; ring
  exact ⟨hd0, hd1, hd2, hreg2, hexactAll, le_antisymm hle (tc_ker_le_ideal R)⟩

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
    rw [hilbertBurchMinor, Matrix.det_fin_one]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, id_eq, Mbad]
    rw [show (0 : Fin 2).succAbove 0 = 1 by decide]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hd1 : hilbertBurchMinor Mbad 1 = -(MvPolynomial.X 0 ^ 2) := by
    rw [hilbertBurchMinor, Matrix.det_fin_one]
    simp only [Fin.val_one, pow_one, Matrix.submatrix_apply, id_eq, Mbad]
    rw [show (1 : Fin 2).succAbove 0 = 0 by decide]
    simp only [Matrix.of_apply, Matrix.cons_val_zero]; ring
  have hx0sq_mem : (MvPolynomial.X 0 ^ 2 : T) ∈ hilbertBurchIdeal Mbad := by
    rw [show (MvPolynomial.X 0 ^ 2 : T) = -(hilbertBurchMinor Mbad 1) by rw [hd1, neg_neg]]
    exact (hilbertBurchIdeal Mbad).neg_mem (Ideal.subset_span ⟨1, rfl⟩)
  have hx0sq_nzd : (MvPolynomial.X 0 ^ 2 : T) ∈ nonZeroDivisors T :=
    mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0))
  have hinj := hb_injective Mbad ⟨MvPolynomial.X 0 ^ 2, hx0sq_mem, hx0sq_nzd⟩
  have hmemKer : ![MvPolynomial.X 0, MvPolynomial.X 1] ∈
      LinearMap.ker (hilbertBurchMap Mbad 1) := by
    rw [LinearMap.mem_ker]
    change ∑ i : Fin 2,
      (1 * hilbertBurchMinor Mbad i) * (![MvPolynomial.X 0, MvPolynomial.X 1]) i = 0
    rw [Fin.sum_univ_two, hd0, hd1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hnotRange : ![MvPolynomial.X 0, MvPolynomial.X 1] ∉
      LinearMap.range (Matrix.mulVecLin Mbad) := by
    rintro ⟨v, hv⟩
    have hrow0 := congrFun hv 0
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Mbad,
      Matrix.of_apply, Matrix.cons_val_zero] at hrow0
    let ev : T →ₐ[ℤ] Polynomial ℤ :=
      MvPolynomial.aeval (![Polynomial.X, 0] : Fin 2 → Polynomial ℤ)
    have hev := congrArg ev hrow0
    have hev0 : ev (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.aeval_X _ 0
    rw [map_mul, map_pow, hev0] at hev
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff 1) hev
    rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_one] at hcoeff
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte] at hcoeff
    exact zero_ne_one hcoeff
  exact ⟨hx0sq_mem, hx0sq_nzd, hinj, hmemKer, hnotRange⟩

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
