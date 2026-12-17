/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Foundations.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.LowerBound
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.MvPolynomial.WeightSubstitution
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-Characteristic Sparse Multivariate Polynomial Interpolation and Deterministic PIT

This module formalizes sparse multivariate polynomial interpolation and deterministic black-box
Polynomial Identity Testing (PIT) across **all field characteristics** (`[Field K]`, including
characteristic zero `ℚ` and finite prime fields `ZMod p` such as `ZMod 2` and `ZMod 5`), combining
four algebraic mechanisms:

1. **Kronecker base-`B` substitution and exact unpacking (`kroneckerWeight`, `kroneckerCode`,
   `kroneckerDecode`, `kroneckerSubst`, `kroneckerUnpack`):** over any commutative semiring `R`,
   substituting `X_i ↦ t ^ (B ^ i)` bijects `n`-variate exponent vectors of individual degree
   strictly below `B` onto `{0, …, B ^ n - 1}`, preserving every coefficient and the exact support
   cardinality `(kroneckerSubst B f).support.card = f.support.card` without characteristic
   assumptions, with exact inverse `kroneckerUnpack B n (kroneckerSubst B f) = f`.
2. **Ben-Or–Tiwari / Prony / Vandermonde `2s`-query unique recovery and coefficient extraction
   (`monomialEval`, `powerQueryPoint`, `pronyLocator`, `vandermondeExtractCoeff`,
   `vandermondeInterpolate`):** over any integral domain or field `K` (building on
   [BenOrTiwari1988] and [Zippel1979]), if `monomialEval ω` is injective on a candidate exponent
   domain `𝒟`, then `2 * s` geometric queries `(ω_i ^ j)_{j < 2s}` uniquely determine every
   `s`-sparse polynomial supported on `𝒟` (`eq_of_sparse_eval_powerQueryPoint_eq`), and `2 * s - 1`
   queries are provably insufficient for every `s ≥ 1`
   (`exists_ne_sparse_eval_powerQueryPoint_eq_lt`). The Prony error-locator polynomial
   `pronyLocator ω f = ∏_{m ∈ f.support} (X - C (monomialEval ω m))` is the unique minimal-degree
   monic annihilator of the `2 * s` Hankel evaluation window (`pronyLocator_dvd_of_hankel_eq_zero`,
   `eq_pronyLocator_of_monic_hankel`), and Lagrange–Vandermonde duality recovers every coefficient
   `f.coeff m` directly from `#S` geometric evaluations (`vandermondeExtractCoeff_eq_coeff`,
   `vandermondeInterpolate_eq_self`). Concrete separating generators are constructed both in
   characteristic zero (`injOn_monomialEval_kroneckerGenerator_two`) and in finite fields / prime
   fields `ZMod p` via cyclic unit generators (`exists_unit_injOn_monomialEval_kroneckerGenerator`,
   `exists_zmod_unit_unique_sparse_recovery`).
3. **Klivans–Spielman prime-modulus monomial separation and coordinate-probing recovery
   (`ksWeight`, `ksCode`, `ksUnivarSubst`, `ksPrimePool`, `probeWeight`, `probeUnivarSubst`,
   `reconstructFromProbedPolys`):** reducing Kronecker weights modulo a prime `q` compresses the
   univariate degree from `(d + 1) ^ n` down to `d * (q - 1)` ([KlivansSpielman2001]; cf.
   [AgrawalGurjarKorwarSaxena2015], Lemma 4). Because the prime `q` acts on monomial exponents
   rather than field scalars, separation is independent of `char K`: in the explicit
   polynomial-size pool `ksPrimePool n d s`, at least one prime `q` separates all pairs of
   monomials in `f.support` simultaneously (`exists_prime_mem_ksPrimePool_injOn`). Augmenting
   `ksWeight (d + 1) q` with `n` coordinate probes `probeWeight d (ksWeight (d + 1) q) k` recovers
   every exponent coordinate `m k` as a remainder modulo `d + 1` and reconstructs `f` identically
   (`reconstructFromProbedPolys_eq_self`).
4. **End-to-end deterministic black-box `s`-sparse interpolation and explicit `poly(n, d, s)` query
   complexity (`sparsePitQuerySet`, `sparseInterpQuerySet`, `blackBoxSparseInterpolate`,
   `sparseInterpQueryBound`):** over any field extension `[Field K] [Field L] [Algebra K L]`
   (specializing to `L = K` over characteristic-zero fields and `ZMod p` for
   `sparseInterpNodeBound n d s ≤ p`, and to `L = GaloisField p (sparseInterpExtDeg p n d s)` over
   arbitrary prime fields `ZMod p` including `ZMod 2` and `ZMod 5` for all `n, d, s`),
   `blackBoxSparseInterpolate` queries the black box only on `sparseInterpQuerySet n d s v` of
   cardinality at most
   `sparseInterpQueryBound n d s ≤ 256 * (n + 1) ^ 5 * (d + 1) ^ 6 * (s + 1) ^ 8` and recovers `f`
   identically.

## Design notes

* `vandermondeExtractCoeff`, `vandermondeInterpolate`, `reconstructFromProbedPolys`, and
  `blackBoxSparseInterpolate` are `noncomputable` mathematical specifications over arbitrary fields
  (and `exists_galoisField_blackBoxSparseInterpolate_zmod` enumerates field scalars via
  `Fintype.equivFin`). The complexity guarantees (`card_sparseInterpQuerySet_le`,
  `sparseInterpQueryBound_le_poly`) bound evaluation query count, not bit-level Turing-machine
  running time.

## Main definitions

* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.kroneckerWeight`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.kroneckerCode`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.kroneckerDecode`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.kroneckerSubst`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.kroneckerUnpack`: base-`B` Kronecker encoding,
  decoding, univariate substitution, and multivariate unpacking.
* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.monomialEval`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.powerQueryPoint`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.pronyLocator`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.vandermondeExtractCoeff`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.vandermondeInterpolate`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.kroneckerGenerator`: Ben-Or–Tiwari / Prony /
  Vandermonde geometric evaluation, error-locator polynomial, and coefficient extractor.
* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.ksWeight`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.ksCode`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.ksUnivarSubst`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.ksBadPrimeBudget`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.ksPrimeUpperBound`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.ksPrimePool`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.probeWeight`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.probeUnivarSubst`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.reconstructFromProbedPolys`: Klivans–Spielman
  prime-modulus weights, prime pool, coordinate-probing substitutions, and exact reconstructor.
* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.sparseInterpNodeBound`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.sparseInterpQueryBound`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.sparseInterpExtDeg`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.sparsePitPoint`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.sparseProbePoint`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.sparsePitQuerySet`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.sparseInterpQuerySet`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.blackBoxSparseInterpolate`: explicit
  `poly(n, d, s)` query sets and deterministic black-box sparse interpolator.

## Main results

* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.kroneckerDecode_kroneckerCode`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.card_support_kroneckerSubst_eq`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.kroneckerUnpack_kroneckerSubst`: exact Kronecker
  bijection, sparsity preservation, and multivariate unpacking over any commutative semiring.
* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.eq_of_sparse_eval_powerQueryPoint_eq`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.exists_ne_sparse_eval_powerQueryPoint_eq_lt`:
  sharp `2 * s`-query Ben-Or–Tiwari unique recovery and `2 * s - 1` impossibility lower bound.
* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.pronyLocator_hankel_eq_zero`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.pronyLocator_dvd_of_hankel_eq_zero`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.eq_pronyLocator_of_monic_hankel`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.vandermondeExtractCoeff_eq_coeff`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.vandermondeInterpolate_eq_self`: Prony locator
  uniqueness from `2 * s` Hankel syndromes and exact Vandermonde–Lagrange coefficient recovery.
* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.exists_unit_injOn_monomialEval_kroneckerGenerator`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.exists_zmod_unit_unique_sparse_recovery`:
  primitive-root `2 * s`-query sparse recovery over finite fields and `ZMod p`.
* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.exists_prime_mem_ksPrimePool_injOn`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.reconstructFromProbedPolys_eq_self`:
  all-characteristic Klivans–Spielman prime-modulus separation and coordinate-probing recovery.
* `Cslib.Circuits.Arithmetic.SparseAllCharInterp.card_sparseInterpQuerySet_le`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.sparseInterpQueryBound_le_poly`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.isHittingSet_sparsePitQuerySet`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.aeval_eq_zero_on_sparsePitQuerySet_iff`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.blackBoxSparseInterpolate_congr`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.blackBoxSparseInterpolate_eq_self`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.blackBoxSparseInterpolate_charZero_eq_self`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.blackBoxSparseInterpolate_zmod_largePrime_eq_self`,
  `Cslib.Circuits.Arithmetic.SparseAllCharInterp.exists_galoisField_blackBoxSparseInterpolate_zmod`:
  explicit `poly(n, d, s)` query complexity, deterministic PIT hitting sets, and exact black-box
  `s`-sparse interpolation across `ℚ`, `ZMod p`, and all characteristics.

## References

* [AgrawalGurjarKorwarSaxena2015]
* [BenOrTiwari1988]
* [KlivansSpielman2001]
* [Zippel1979]
-/

public section

namespace Cslib.Circuits.Arithmetic.SparseAllCharInterp

open Finset MvPolynomial
open scoped Polynomial

/-! ### Section 1: Kronecker Base-`B` Substitution and All-Characteristic Unpacking -/

section Kronecker

/-- Exponential base-`B` weight `i ↦ B ^ i` for Kronecker substitution on `n` variables. -/
@[expose] def kroneckerWeight {n : ℕ} (B : ℕ) (i : Fin n) : ℕ :=
  B ^ i.val

/-- Base-`B` Kronecker integer code `∑ i, m i * B ^ i` of an exponent vector `m : Fin n →₀ ℕ`. -/
@[expose] def kroneckerCode {n : ℕ} (B : ℕ) (m : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, m i * B ^ i.val

/-- Base-`B` digit decoder mapping `e : ℕ` to the exponent vector `i ↦ (e / B ^ i) % B`. -/
@[expose] noncomputable def kroneckerDecode (B n e : ℕ) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i ((e / B ^ i.val) % B)

/-- Kronecker univariate substitution `X_i ↦ t ^ (B ^ i)` over any commutative semiring `R`. -/
@[expose] noncomputable def kroneckerSubst {R : Type*} [CommSemiring R] {n : ℕ} (B : ℕ)
    (f : MvPolynomial (Fin n) R) : R[X] :=
  MvPolynomial.aeval (fun i : Fin n => (Polynomial.X : R[X]) ^ kroneckerWeight B i) f

/-- Exact multivariate unpacking of a univariate polynomial `P : R[X]` of degree `< B ^ n` via
base-`B` digit decoding of exponents. -/
@[expose] noncomputable def kroneckerUnpack {R : Type*} [CommSemiring R] (B n : ℕ)
    (P : R[X]) : MvPolynomial (Fin n) R :=
  ∑ e ∈ Finset.range (B ^ n), MvPolynomial.monomial (kroneckerDecode B n e) (P.coeff e)

@[simp]
theorem kroneckerDecode_apply (B n e : ℕ) (i : Fin n) :
    kroneckerDecode B n e i = (e / B ^ i.val) % B := by
  simp only [kroneckerDecode, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

theorem kroneckerDecode_lt {B n e : ℕ} (hB : 1 ≤ B) (i : Fin n) :
    kroneckerDecode B n e i < B := by
  rw [kroneckerDecode_apply]
  exact Nat.mod_lt _ hB

private theorem kroneckerCode_eq_weight {n : ℕ} (B : ℕ) (m : Fin n →₀ ℕ) :
    kroneckerCode B m = Finsupp.weight (kroneckerWeight B) m := by
  rw [kroneckerCode, Finsupp.weight_apply, Finsupp.sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi, smul_eq_mul, zero_mul]

private theorem sum_range_digit_mul_pow_lt {B : ℕ} (hB : 1 ≤ B) (k : ℕ) (g : ℕ → ℕ)
    (hg : ∀ j < k, g j < B) :
    ∑ j ∈ Finset.range k, g j * B ^ j < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hlow := ih fun j hj => hg j (Nat.lt_succ_of_lt hj)
    have hgk : g k ≤ B - 1 := Nat.le_sub_one_of_lt (hg k (Nat.lt_succ_self k))
    have hmul : g k * B ^ k ≤ (B - 1) * B ^ k := Nat.mul_le_mul_right _ hgk
    have hcap : B ^ k + (B - 1) * B ^ k = B * B ^ k := by
      have h1 : 1 + (B - 1) = B := by omega
      calc B ^ k + (B - 1) * B ^ k = (1 + (B - 1)) * B ^ k := by ring
        _ = B * B ^ k := by rw [h1]
    omega

private theorem kroneckerCode_eq_sum_range {n B : ℕ} (m : Fin n →₀ ℕ) :
    kroneckerCode B m = ∑ j ∈ Finset.range n, (if h : j < n then m ⟨j, h⟩ else 0) * B ^ j := by
  rw [kroneckerCode, ← Fin.sum_univ_eq_sum_range
    (fun j => (if h : j < n then m ⟨j, h⟩ else 0) * B ^ j) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

theorem kroneckerCode_lt_pow {n B : ℕ} (hB : 1 ≤ B) {m : Fin n →₀ ℕ}
    (hm : ∀ i, m i < B) : kroneckerCode B m < B ^ n := by
  rw [kroneckerCode_eq_sum_range]
  refine sum_range_digit_mul_pow_lt hB n _ fun j hj => ?_
  rw [dite_eq_left hj]
  exact hm ⟨j, hj⟩

private theorem sum_range_div_mod_mul_pow {B : ℕ} (hB : 1 ≤ B) (k e : ℕ) :
    ∑ j ∈ Finset.range k, ((e / B ^ j) % B) * B ^ j = e % B ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    set A := B ^ k
    have hA : 1 ≤ A := Nat.one_le_pow k B hB
    have h1 := Nat.mod_add_div e A
    have h2 := Nat.mod_add_div (e / A) B
    set r0 := e % A
    set r1 := (e / A) % B
    set q2 := (e / A) / B
    have hr0 : r0 < A := Nat.mod_lt e hA
    have hr1 : r1 ≤ B - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt (e / A) hB)
    have hlt : r0 + r1 * A < A * B := by
      have hmul : r1 * A ≤ (B - 1) * A := Nat.mul_le_mul_right A hr1
      have hcap : A + (B - 1) * A = A * B := by
        have hB1 : 1 + (B - 1) = B := by omega
        calc A + (B - 1) * A = A * (1 + (B - 1)) := by ring
          _ = A * B := by rw [hB1]
      omega
    have heq : e = (r0 + r1 * A) + (A * B) * q2 := by
      calc e = r0 + A * (e / A) := h1.symm
        _ = r0 + A * (r1 + B * q2) := by rw [← h2]
        _ = (r0 + r1 * A) + (A * B) * q2 := by ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem kroneckerDecode_kroneckerCode {n B : ℕ} (hB : 1 ≤ B) {m : Fin n →₀ ℕ}
    (hm : ∀ i, m i < B) : kroneckerDecode B n (kroneckerCode B m) = m := by
  ext i
  rw [kroneckerDecode_apply]
  let d : ℕ → ℕ := fun j => if h : j < n then m ⟨j, h⟩ else 0
  have hcode : kroneckerCode B m = ∑ j ∈ Finset.range n, d j * B ^ j :=
    kroneckerCode_eq_sum_range m
  have hn_split : n = (i.val + 1) + (n - 1 - i.val) := by
    have := i.isLt
    omega
  have hsum_split : ∑ j ∈ Finset.range n, d j * B ^ j =
      (∑ j ∈ Finset.range i.val, d j * B ^ j) +
      B ^ i.val * (m i + B * ∑ t ∈ Finset.range (n - 1 - i.val), d (i.val + 1 + t) * B ^ t) := by
    conv_lhs => rw [hn_split, Finset.sum_range_add, Finset.sum_range_succ]
    have hdi : d i.val = m i := by simp only [d, i.isLt, ↓reduceDIte, Fin.eta]
    have hhigh : ∑ t ∈ Finset.range (n - 1 - i.val), d (i.val + 1 + t) * B ^ (i.val + 1 + t) =
        B ^ i.val * (B * ∑ t ∈ Finset.range (n - 1 - i.val), d (i.val + 1 + t) * B ^ t) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_add, pow_succ]
      ring
    rw [hdi, hhigh]
    ring
  set low := ∑ j ∈ Finset.range i.val, d j * B ^ j
  set high := ∑ t ∈ Finset.range (n - 1 - i.val), d (i.val + 1 + t) * B ^ t
  have hlow : low < B ^ i.val := by
    refine sum_range_digit_mul_pow_lt hB i.val d fun j hj => ?_
    have hjn : j < n := hj.trans i.isLt
    simp only [d, hjn, ↓reduceDIte]
    exact hm ⟨j, hjn⟩
  have hpow_pos : 0 < B ^ i.val := Nat.pow_pos hB
  rw [hcode, hsum_split, Nat.add_mul_div_left low (m i + B * high) hpow_pos,
    Nat.div_eq_of_lt hlow, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hm i)]

theorem kroneckerCode_kroneckerDecode {n B e : ℕ} (hB : 1 ≤ B) (he : e < B ^ n) :
    kroneckerCode B (kroneckerDecode B n e) = e := by
  have hcode : kroneckerCode B (kroneckerDecode B n e) =
      ∑ j ∈ Finset.range n, ((e / B ^ j) % B) * B ^ j := by
    rw [kroneckerCode]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (Fin.sum_univ_eq_sum_range (fun j => ((e / B ^ j) % B) * B ^ j) n)
    rw [kroneckerDecode_apply]
  rw [hcode, sum_range_div_mod_mul_pow hB n e, Nat.mod_eq_of_lt he]

theorem injOn_kroneckerCode {n B : ℕ} (hB : 1 ≤ B) :
    Set.InjOn (kroneckerCode (n := n) B) {m : Fin n →₀ ℕ | ∀ i, m i < B} := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [← kroneckerDecode_kroneckerCode hB hm₁, ← kroneckerDecode_kroneckerCode hB hm₂, heq]

theorem coeff_kroneckerSubst_eq {R : Type*} [CommSemiring R] {n B : ℕ} (hB : 1 ≤ B)
    {f : MvPolynomial (Fin n) R} (hf : ∀ i, f.degreeOf i < B)
    {m : Fin n →₀ ℕ} (hm : ∀ i, m i < B) :
    (kroneckerSubst B f).coeff (kroneckerCode B m) = f.coeff m := by
  classical
  rw [kroneckerSubst, MvPolynomial.coeff_aeval_X_pow]
  have hsupp : ∀ m' ∈ f.support, ∀ i, m' i < B := fun m' hm' i =>
    (MvPolynomial.monomial_le_degreeOf i hm').trans_lt (hf i)
  by_cases hm_mem : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · intro m' hm' hne
      rw [Finset.mem_filter, ← kroneckerCode_eq_weight B m'] at hm'
      exact absurd (injOn_kroneckerCode hB (hsupp m' hm'.1) hm hm'.2) hne
    · intro hnot
      rw [Finset.mem_filter, ← kroneckerCode_eq_weight B m] at hnot
      exact absurd ⟨hm_mem, rfl⟩ hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm_mem]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [Finset.mem_filter, ← kroneckerCode_eq_weight B m'] at hm'
    exact absurd (injOn_kroneckerCode hB (hsupp m' hm'.1) hm hm'.2 ▸ hm'.1) hm_mem

theorem card_support_kroneckerSubst_eq {R : Type*} [CommSemiring R] {n B : ℕ} (hB : 1 ≤ B)
    {f : MvPolynomial (Fin n) R} (hf : ∀ i, f.degreeOf i < B) :
    (kroneckerSubst B f).support.card = f.support.card := by
  classical
  have hsupp : ∀ m' ∈ f.support, ∀ i, m' i < B := fun m' hm' i =>
    (MvPolynomial.monomial_le_degreeOf i hm').trans_lt (hf i)
  have heq : (kroneckerSubst B f).support = f.support.image (kroneckerCode B) := by
    ext e
    simp only [Polynomial.mem_support_iff, Finset.mem_image, MvPolynomial.mem_support_iff]
    constructor
    · intro hne
      rw [kroneckerSubst, MvPolynomial.coeff_aeval_X_pow] at hne
      obtain ⟨m, hm, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_filter, ← kroneckerCode_eq_weight] at hm
      exact ⟨m, MvPolynomial.mem_support_iff.mp hm.1, hm.2⟩
    · rintro ⟨m, hm_ne, rfl⟩
      have hm_mem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hm_ne
      rwa [coeff_kroneckerSubst_eq hB hf (hsupp m hm_mem)]
  rw [heq, Finset.card_image_of_injOn]
  exact (injOn_kroneckerCode hB).mono fun m hm => hsupp m hm

theorem kroneckerUnpack_kroneckerSubst {R : Type*} [CommSemiring R] {n B : ℕ} (hB : 1 ≤ B)
    {f : MvPolynomial (Fin n) R} (hf : ∀ i, f.degreeOf i < B) :
    kroneckerUnpack B n (kroneckerSubst B f) = f := by
  classical
  ext m
  rw [kroneckerUnpack, MvPolynomial.coeff_sum]
  by_cases hm : ∀ i, m i < B
  · rw [Finset.sum_eq_single (kroneckerCode B m)]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left (kroneckerDecode_kroneckerCode hB hm).symm,
        coeff_kroneckerSubst_eq hB hf hm]
    · intro e he hne
      rw [Finset.mem_range] at he
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro hdec
      apply hne
      rw [hdec, kroneckerCode_kroneckerDecode hB he]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (kroneckerCode_lt_pow hB hm)) hnot
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    have hfm : f.coeff m = 0 := by
      by_contra hne
      have hle := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hne)
      exact (hf i).not_ge (hi.trans hle)
    rw [hfm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro hdec
    have hlt := kroneckerDecode_lt (n := n) (e := e) hB i
    rw [← hdec] at hlt
    exact hlt.not_ge hi

end Kronecker

/-! ### Section 2: Ben-Or–Tiwari / Prony / Vandermonde `2s`-Query Unique Recovery -/

section BenOrTiwariProny

/-- Evaluation `∏ i, ω i ^ m i` of the monomial `X ^ m` at generator point `ω : σ → R`. -/
@[expose] def monomialEval {σ R : Type*} [CommSemiring R] (ω : σ → R) (m : σ →₀ ℕ) : R :=
  m.prod fun i k => ω i ^ k

/-- The `j`-th Ben-Or–Tiwari geometric query point `i ↦ ω i ^ j`. -/
@[expose] def powerQueryPoint {σ R : Type*} [CommSemiring R] (ω : σ → R) (j : ℕ) : σ → R :=
  fun i => ω i ^ j

/-- Prony / Ben-Or–Tiwari monic error-locator polynomial
`∏_{m ∈ f.support} (X - C (monomialEval ω m))` whose roots are the active monomial values. -/
@[expose] noncomputable def pronyLocator {σ R : Type*} [CommRing R] (ω : σ → R)
    (f : MvPolynomial σ R) : R[X] :=
  ∏ m ∈ f.support, (Polynomial.X - Polynomial.C (monomialEval ω m))

open scoped Classical in
/-- Vandermonde–Lagrange dual linear functional extracting the coefficient of `X ^ m` from the
first `#S` geometric evaluations `y_0, …, y_{#S - 1}` over any field `K`. -/
noncomputable def vandermondeExtractCoeff {σ K : Type*} [Field K]
    (S : Finset (σ →₀ ℕ)) (ω : σ → K) (y : ℕ → K) (m : σ →₀ ℕ) : K :=
  ∑ j ∈ Finset.range S.card, (Lagrange.basis S (monomialEval ω) m).coeff j * y j

/-- Full multivariate polynomial reconstructed on candidate support `S` from `#S` geometric
evaluations via `vandermondeExtractCoeff`. -/
noncomputable def vandermondeInterpolate {σ K : Type*} [Field K]
    (S : Finset (σ →₀ ℕ)) (ω : σ → K) (y : ℕ → K) : MvPolynomial σ K :=
  ∑ m ∈ S, MvPolynomial.monomial m (vandermondeExtractCoeff S ω y m)

/-- Kronecker power generator `i ↦ g ^ (B ^ i)` mapping base-`B` exponent vectors to powers of a
single scalar `g`. -/
@[expose] def kroneckerGenerator {K : Type*} [Monoid K] {n : ℕ} (g : K) (B : ℕ) : Fin n → K :=
  fun i => g ^ (B ^ i.val)

theorem eval_powerQueryPoint {σ R : Type*} [CommSemiring R] (ω : σ → R) (j : ℕ)
    (f : MvPolynomial σ R) :
    MvPolynomial.eval (powerQueryPoint ω j) f =
      ∑ m ∈ f.support, f.coeff m * monomialEval ω m ^ j := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [monomialEval, Finsupp.prod, ← Finset.prod_pow]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by
    rw [powerQueryPoint, ← pow_mul, ← pow_mul, mul_comm])

private theorem eq_zero_of_sparse_eval_pow_eq_zero {σ K : Type*} [CommRing K] [IsDomain K]
    {𝒟 : Set (σ →₀ ℕ)} {ω : σ → K} (hω : Set.InjOn (monomialEval ω) 𝒟) {s : ℕ}
    {f : MvPolynomial σ K} (hf : f.support.card ≤ s) (h𝒟 : (f.support : Set (σ →₀ ℕ)) ⊆ 𝒟)
    (hzero : ∀ j < s, MvPolynomial.eval (powerQueryPoint ω j) f = 0) :
    f = 0 := by
  classical
  by_contra hf0
  set e := f.support.equivFin
  have hinj : Function.Injective fun t : Fin f.support.card =>
      monomialEval ω (e.symm t).val := by
    intro t₁ t₂ ht
    have hval : (e.symm t₁).val = (e.symm t₂).val :=
      hω (h𝒟 (e.symm t₁).property) (h𝒟 (e.symm t₂).property) ht
    exact e.symm.injective (Subtype.ext hval)
  have hv : (fun t : Fin f.support.card => f.coeff (e.symm t).val) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun i => by
      have hz := hzero i.val (i.isLt.trans_le hf)
      rw [eval_powerQueryPoint] at hz
      rw [← hz, ← Finset.sum_coe_sort f.support]
      exact Equiv.sum_comp e.symm fun m : f.support =>
        f.coeff m.val * monomialEval ω m.val ^ i.val
  obtain ⟨m, hm⟩ := Finset.ne_empty_iff_nonempty.mp (MvPolynomial.support_eq_empty.not.mpr hf0)
  have hcoeff := congrFun hv (e ⟨m, hm⟩)
  rw [Equiv.symm_apply_apply] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hm hcoeff

/-- **Ben-Or–Tiwari `2s`-query unique-recovery theorem (all characteristics):** over any integral
domain `K`, if `monomialEval ω` is injective on `𝒟`, then `2 * s` geometric evaluations uniquely
identify every `s`-sparse polynomial supported in `𝒟` ([BenOrTiwari1988]). -/
theorem eq_of_sparse_eval_powerQueryPoint_eq {σ K : Type*} [CommRing K] [IsDomain K]
    {𝒟 : Set (σ →₀ ℕ)} {ω : σ → K} (hω : Set.InjOn (monomialEval ω) 𝒟) {s : ℕ}
    {f₁ f₂ : MvPolynomial σ K} (hf₁ : f₁.support.card ≤ s) (hf₂ : f₂.support.card ≤ s)
    (h𝒟₁ : (f₁.support : Set (σ →₀ ℕ)) ⊆ 𝒟) (h𝒟₂ : (f₂.support : Set (σ →₀ ℕ)) ⊆ 𝒟)
    (heval : ∀ j < 2 * s,
      MvPolynomial.eval (powerQueryPoint ω j) f₁ =
        MvPolynomial.eval (powerQueryPoint ω j) f₂) :
    f₁ = f₂ := by
  classical
  have hsub_supp : (f₁ - f₂).support ⊆ f₁.support ∪ f₂.support := Finsupp.support_sub
  have hcard : (f₁ - f₂).support.card ≤ 2 * s := by finset_card
  have h𝒟 : ((f₁ - f₂).support : Set (σ →₀ ℕ)) ⊆ 𝒟 := fun m hm => by
    rcases Finset.mem_union.mp (hsub_supp hm) with h1 | h2
    · exact h𝒟₁ h1
    · exact h𝒟₂ h2
  refine sub_eq_zero.mp (eq_zero_of_sparse_eval_pow_eq_zero hω hcard h𝒟 fun j hj => ?_)
  rw [map_sub, sub_eq_zero]
  exact heval j hj

private theorem support_sum_monomial_subset {σ K : Type*} [CommSemiring K]
    (A : Finset (σ →₀ ℕ)) (g : MvPolynomial σ K) :
    (∑ m ∈ A, MvPolynomial.monomial m (g.coeff m)).support ⊆ A := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  by_contra hmA
  refine hm (Finset.sum_eq_zero fun x hx => ?_)
  rw [MvPolynomial.coeff_monomial, ite_eq_right]
  intro hxm
  exact hmA (hxm ▸ hx)

/-- **Sharpness of the `2s` query threshold:** for every `s ≥ 1`, every field `K`, every generator
`ω : σ → K`, and every set `T` of at least `2 * s` exponent vectors, there exist two distinct
`s`-sparse polynomials supported on `T` that agree on all `2 * s - 1` geometric queries
`j < 2 * s - 1`. -/
theorem exists_ne_sparse_eval_powerQueryPoint_eq_lt {σ K : Type*} [Field K]
    (ω : σ → K) {s : ℕ} (hs : 1 ≤ s) {T : Finset (σ →₀ ℕ)} (hT : 2 * s ≤ T.card) :
    ∃ f₁ f₂ : MvPolynomial σ K,
      f₁ ≠ f₂ ∧ f₁.support ⊆ T ∧ f₂.support ⊆ T ∧
      f₁.support.card ≤ s ∧ f₂.support.card ≤ s ∧
      ∀ j < 2 * s - 1,
        MvPolynomial.eval (powerQueryPoint ω j) f₁ =
          MvPolynomial.eval (powerQueryPoint ω j) f₂ := by
  classical
  obtain ⟨T₀, hT₀T, hT₀_card⟩ := Finset.exists_subset_card_eq hT
  let H : Finset (σ → K) := (Finset.range (2 * s - 1)).image (powerQueryPoint ω)
  have hH_le : H.card ≤ 2 * s - 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hH_lt : H.card < T₀.card := by omega
  obtain ⟨g, hg0, hgT₀, hgeval⟩ := exists_ne_zero_forall_eval_eq_zero H T₀ hH_lt
  have hg_card : g.support.card ≤ 2 * s := by finset_card
  obtain ⟨A, hAg, hA_card⟩ := Finset.exists_subset_card_eq (min_le_right s g.support.card)
  let B : Finset (σ →₀ ℕ) := g.support \ A
  have hB_card : B.card ≤ s := by
    dsimp only [B]
    finset_card
  let f₁ : MvPolynomial σ K := ∑ m ∈ A, MvPolynomial.monomial m (g.coeff m)
  let f₂ : MvPolynomial σ K := -∑ m ∈ B, MvPolynomial.monomial m (g.coeff m)
  have hf_sub : f₁ - f₂ = g := by
    rw [sub_neg_eq_add, add_comm]
    change (∑ m ∈ g.support \ A, MvPolynomial.monomial m (g.coeff m)) +
      (∑ m ∈ A, MvPolynomial.monomial m (g.coeff m)) = g
    rw [Finset.sum_sdiff hAg, MvPolynomial.support_sum_monomial_coeff]
  have hf₁_supp : f₁.support ⊆ A := support_sum_monomial_subset A g
  have hf₂_supp : f₂.support ⊆ B := by
    rw [show f₂.support = (∑ m ∈ B, MvPolynomial.monomial m (g.coeff m)).support from
      Finsupp.support_neg _]
    exact support_sum_monomial_subset B g
  refine ⟨f₁, f₂, sub_ne_zero.mp (hf_sub.symm ▸ hg0),
    hf₁_supp.trans (hAg.trans (hgT₀.trans hT₀T)),
    hf₂_supp.trans (Finset.sdiff_subset.trans (hgT₀.trans hT₀T)),
    (Finset.card_le_card hf₁_supp).trans (hA_card.trans_le (min_le_left _ _)),
    (Finset.card_le_card hf₂_supp).trans hB_card, fun j hj => ?_⟩
  apply sub_eq_zero.mp
  rw [← map_sub, hf_sub]
  exact hgeval _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)

theorem pronyLocator_monic {σ R : Type*} [CommRing R] (ω : σ → R) (f : MvPolynomial σ R) :
    (pronyLocator ω f).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

theorem natDegree_pronyLocator {σ R : Type*} [CommRing R] [Nontrivial R] (ω : σ → R)
    (f : MvPolynomial σ R) :
    (pronyLocator ω f).natDegree = f.support.card := by
  rw [pronyLocator, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem eval_pronyLocator_eq_zero_iff {σ K : Type*} [CommRing K] [IsDomain K]
    {𝒟 : Set (σ →₀ ℕ)} {ω : σ → K} (hω : Set.InjOn (monomialEval ω) 𝒟)
    {f : MvPolynomial σ K} (hf𝒟 : (f.support : Set (σ →₀ ℕ)) ⊆ 𝒟)
    {m : σ →₀ ℕ} (hm : m ∈ 𝒟) :
    (pronyLocator ω f).eval (monomialEval ω m) = 0 ↔ m ∈ f.support := by
  rw [pronyLocator, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨m', hm', hzero⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzero
    exact hω hm (hf𝒟 hm') hzero ▸ hm'
  · intro hmem
    refine ⟨m, hmem, ?_⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

/-- **Prony linear recurrence:** the coefficients of `pronyLocator ω f` annihilate every shifted
window of the geometric evaluation sequence `j ↦ eval (powerQueryPoint ω j) f`. -/
theorem pronyLocator_hankel_eq_zero {σ R : Type*} [CommRing R] [Nontrivial R]
    (ω : σ → R) (f : MvPolynomial σ R) (k : ℕ) :
    ∑ j ∈ Finset.range (f.support.card + 1),
      (pronyLocator ω f).coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f = 0 := by
  have hdeg : (pronyLocator ω f).natDegree < f.support.card + 1 := by
    rw [natDegree_pronyLocator]
    exact Nat.lt_succ_self _
  rw [show (∑ j ∈ Finset.range (f.support.card + 1),
        (pronyLocator ω f).coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f) =
      ∑ m ∈ f.support,
        (f.coeff m * monomialEval ω m ^ k) * (pronyLocator ω f).eval (monomialEval ω m) by
    sum_ring [eval_powerQueryPoint, Polynomial.eval_eq_sum_range' hdeg, pow_add]]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hroot : (pronyLocator ω f).eval (monomialEval ω m) = 0 := by
    rw [pronyLocator, Polynomial.eval_prod]
    refine Finset.prod_eq_zero hm ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  rw [hroot, mul_zero]

private theorem eval_eq_zero_of_hankel_eq_zero {σ K : Type*} [Field K] {ω : σ → K}
    {f : MvPolynomial σ K} {s : ℕ} (hs : f.support.card ≤ s)
    (hω : Set.InjOn (monomialEval ω) f.support) {P : K[X]} (hPdeg : P.natDegree ≤ s)
    (hhankel : ∀ k < s,
      ∑ j ∈ Finset.range (s + 1),
        P.coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f = 0) :
    ∀ m ∈ f.support, P.eval (monomialEval ω m) = 0 := by
  classical
  set e := f.support.equivFin
  have hinj : Function.Injective fun t : Fin f.support.card =>
      monomialEval ω (e.symm t).val := by
    intro t₁ t₂ ht
    exact e.symm.injective (Subtype.ext (hω (e.symm t₁).property (e.symm t₂).property ht))
  have hv : (fun t : Fin f.support.card =>
      (f.coeff (e.symm t).val * P.eval (monomialEval ω (e.symm t).val))) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun i => by
      have hk := hhankel i.val (i.isLt.trans_le hs)
      rw [show (∑ j ∈ Finset.range (s + 1),
            P.coeff j * MvPolynomial.eval (powerQueryPoint ω (i.val + j)) f) =
          ∑ m ∈ f.support,
            (f.coeff m * P.eval (monomialEval ω m)) * monomialEval ω m ^ i.val by
        sum_ring [eval_powerQueryPoint, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg),
          pow_add]] at hk
      rw [← hk, ← Finset.sum_coe_sort f.support]
      exact Equiv.sum_comp e.symm fun m : f.support =>
        (f.coeff m.val * P.eval (monomialEval ω m.val)) * monomialEval ω m.val ^ i.val
  intro m hm
  have hmul := congrFun hv (e ⟨m, hm⟩)
  rw [Equiv.symm_apply_apply] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.mem_support_iff.mp hm)

private theorem prod_X_sub_C_dvd_of_eval_eq_zero {α K : Type*} [Field K] {g : α → K}
    {S : Finset α} (hg : Set.InjOn g S) {P : K[X]} (hroots : ∀ a ∈ S, P.eval (g a) = 0) :
    (∏ a ∈ S, (Polynomial.X - Polynomial.C (g a))) ∣ P := by
  induction S using Finset.cons_induction with
  | empty => exact one_dvd P
  | cons a S ha ih =>
    have hS_sub : (S : Set α) ⊆ ↑(Finset.cons a S ha) := fun x hx =>
      Finset.mem_cons.mpr (Or.inr hx)
    obtain ⟨Q, hQ⟩ := ih (hg.mono hS_sub) fun x hx => hroots x (hS_sub hx)
    rw [Finset.prod_cons, hQ]
    have heval0 : P.eval (g a) = 0 := hroots a (Finset.mem_cons_self a S)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at heval0
    have hprod_ne : (∏ m ∈ S, (g a - g m)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro m hm heq
      have hma : a = m := hg (Finset.mem_cons_self a S) (hS_sub hm) (sub_eq_zero.mp heq)
      exact ha (hma ▸ hm)
    have hprod_eval :
        (∏ x ∈ S, Polynomial.eval (g a) (Polynomial.X - Polynomial.C (g x))) =
        ∏ m ∈ S, (g a - g m) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hprod_eval] at heval0
    have hQa : Q.eval (g a) = 0 := (mul_eq_zero.mp heval0).resolve_left hprod_ne
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
    refine ⟨R, ?_⟩
    rw [hR]
    ring

/-- **Prony locator divisibility from `2s` syndromes:** over any field `K`, any polynomial `P` of
degree at most `s` annihilating the `s × (s + 1)` Hankel matrix formed by the first `2 * s`
geometric queries is divisible by `pronyLocator ω f` ([BenOrTiwari1988]). -/
theorem pronyLocator_dvd_of_hankel_eq_zero {σ K : Type*} [Field K] {ω : σ → K}
    {f : MvPolynomial σ K} {s : ℕ} (hs : f.support.card ≤ s)
    (hω : Set.InjOn (monomialEval ω) f.support) {P : K[X]} (hPdeg : P.natDegree ≤ s)
    (hhankel : ∀ k < s,
      ∑ j ∈ Finset.range (s + 1),
        P.coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f = 0) :
    pronyLocator ω f ∣ P :=
  prod_X_sub_C_dvd_of_eval_eq_zero hω (eval_eq_zero_of_hankel_eq_zero hs hω hPdeg hhankel)

/-- **Uniqueness of the minimal-degree monic Prony locator from `2s` queries:** over any field `K`,
`pronyLocator ω f` is the unique monic polynomial of degree at most `f.support.card` annihilating
the `2 * s` Hankel syndrome equations ([BenOrTiwari1988]). -/
theorem eq_pronyLocator_of_monic_hankel {σ K : Type*} [Field K] {ω : σ → K}
    {f : MvPolynomial σ K} {s : ℕ} (hs : f.support.card ≤ s)
    (hω : Set.InjOn (monomialEval ω) f.support) {P : K[X]} (hPmonic : P.Monic)
    (hPdeg : P.natDegree ≤ f.support.card)
    (hhankel : ∀ k < s,
      ∑ j ∈ Finset.range (s + 1),
        P.coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f = 0) :
    P = pronyLocator ω f := by
  obtain ⟨Q, hQ⟩ := pronyLocator_dvd_of_hankel_eq_zero hs hω (hPdeg.trans hs) hhankel
  have hLmonic := pronyLocator_monic ω f
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hPmonic.ne_zero hQ
  have hdeg_add : P.natDegree = (pronyLocator ω f).natDegree + Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul hLmonic.ne_zero hQ0]
  rw [natDegree_pronyLocator] at hdeg_add
  have hQdeg : Q.natDegree = 0 := by omega
  have hQmonic : Q.Monic := by
    have hlc : P.leadingCoeff = (pronyLocator ω f).leadingCoeff * Q.leadingCoeff := by
      rw [hQ, Polynomial.leadingCoeff_mul]
    rw [hPmonic.leadingCoeff, hLmonic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQmonic hQdeg
  rw [hQ, hQ1, mul_one]

/-- **Exact Vandermonde–Lagrange coefficient extraction (all characteristics):** over any field `K`,
for any finite superset `S` of `f.support` on which `monomialEval ω` is injective, `#S` geometric
evaluations recover `f.coeff m` for every `m ∈ S` ([BenOrTiwari1988], [Zippel1979]). -/
theorem vandermondeExtractCoeff_eq_coeff {σ K : Type*} [Field K]
    {S : Finset (σ →₀ ℕ)} {ω : σ → K} (hω : Set.InjOn (monomialEval ω) S)
    {f : MvPolynomial σ K} (hfS : f.support ⊆ S) {m : σ →₀ ℕ} (hm : m ∈ S) :
    vandermondeExtractCoeff S ω (fun j => MvPolynomial.eval (powerQueryPoint ω j) f) m =
      f.coeff m := by
  classical
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨m, hm⟩
  have hb_deg : (Lagrange.basis S (monomialEval ω) m).natDegree < S.card := by
    rw [Lagrange.natDegree_basis hω hm]
    omega
  rw [show vandermondeExtractCoeff S ω (fun j => MvPolynomial.eval (powerQueryPoint ω j) f) m =
      ∑ m' ∈ f.support,
        f.coeff m' * (Lagrange.basis S (monomialEval ω) m).eval (monomialEval ω m') by
    sum_ring [vandermondeExtractCoeff, eval_powerQueryPoint, Polynomial.eval_eq_sum_range' hb_deg]]
  have hterm (m' : σ →₀ ℕ) (hm' : m' ∈ f.support) :
      f.coeff m' * (Lagrange.basis S (monomialEval ω) m).eval (monomialEval ω m') =
      if m' = m then f.coeff m else 0 := by
    by_cases heq : m' = m
    · subst heq
      rw [ite_eq_left rfl, Lagrange.eval_basis_self hω hm, mul_one]
    · rw [ite_eq_right heq, Lagrange.eval_basis_of_ne (Ne.symm heq) (hfS hm'), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : m ∈ f.support
  · rw [ite_eq_left hmem]
  · rw [ite_eq_right hmem, MvPolynomial.notMem_support_iff.mp hmem]

theorem vandermondeInterpolate_eq_self {σ K : Type*} [Field K]
    {S : Finset (σ →₀ ℕ)} {ω : σ → K} (hω : Set.InjOn (monomialEval ω) S)
    {f : MvPolynomial σ K} (hfS : f.support ⊆ S) :
    vandermondeInterpolate S ω (fun j => MvPolynomial.eval (powerQueryPoint ω j) f) = f := by
  rw [vandermondeInterpolate]
  have hcongr :
      ∑ m ∈ S, MvPolynomial.monomial m
        (vandermondeExtractCoeff S ω (fun j => MvPolynomial.eval (powerQueryPoint ω j) f) m) =
      ∑ m ∈ S, MvPolynomial.monomial m (f.coeff m) :=
    Finset.sum_congr rfl fun m hm => by rw [vandermondeExtractCoeff_eq_coeff hω hfS hm]
  rw [hcongr, ← Finset.sum_subset hfS]
  · exact MvPolynomial.support_sum_monomial_coeff f
  · intro m _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.monomial_zero]

theorem monomialEval_kroneckerGenerator {K : Type*} [CommSemiring K] {n : ℕ}
    (g : K) (B : ℕ) (m : Fin n →₀ ℕ) :
    monomialEval (kroneckerGenerator g B) m = g ^ kroneckerCode B m := by
  have hsum : kroneckerCode B m = ∑ i ∈ m.support, m i * B ^ i.val := by
    rw [kroneckerCode]
    symm
    refine Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
  rw [monomialEval, hsum, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [kroneckerGenerator, ← pow_mul, mul_comm]

theorem injOn_monomialEval_kroneckerGenerator_two {K : Type*} [CommSemiring K] [CharZero K]
    {n B : ℕ} (hB : 1 ≤ B) :
    Set.InjOn (monomialEval (kroneckerGenerator (2 : K) B))
      {m : Fin n →₀ ℕ | ∀ i, m i < B} := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [monomialEval_kroneckerGenerator, monomialEval_kroneckerGenerator] at heq
  have hcast : ((2 ^ kroneckerCode B m₁ : ℕ) : K) = ((2 ^ kroneckerCode B m₂ : ℕ) : K) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using heq
  have hcode : kroneckerCode B m₁ = kroneckerCode B m₂ :=
    Nat.pow_right_injective (by decide : 1 < 2) (Nat.cast_injective hcast)
  exact injOn_kroneckerCode hB hm₁ hm₂ hcode

theorem exists_unit_injOn_monomialEval_kroneckerGenerator {K : Type*} [Field K] [Fintype K]
    {n B : ℕ} (hB : 1 ≤ B) (hcard : B ^ n ≤ Fintype.card K - 1) :
    ∃ ζ : Kˣ, Set.InjOn (monomialEval (kroneckerGenerator (ζ : K) B))
      {m : Fin n →₀ ℕ | ∀ i, m i < B} := by
  classical
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hζ
  refine ⟨ζ, fun m₁ hm₁ m₂ hm₂ heq => ?_⟩
  rw [monomialEval_kroneckerGenerator, monomialEval_kroneckerGenerator] at heq
  have hlt₁ : kroneckerCode B m₁ < orderOf ζ := (kroneckerCode_lt_pow hB hm₁).trans_le (hζ ▸ hcard)
  have hlt₂ : kroneckerCode B m₂ < orderOf ζ := (kroneckerCode_lt_pow hB hm₂).trans_le (hζ ▸ hcard)
  have hu : ζ ^ kroneckerCode B m₁ = ζ ^ kroneckerCode B m₂ := Units.ext (by simpa using heq)
  have hcode : kroneckerCode B m₁ = kroneckerCode B m₂ := by
    have heq_of_le {a b : ℕ} (hle : a ≤ b) (hb : b < orderOf ζ) (hp : ζ ^ a = ζ ^ b) : a = b := by
      have hpow1 : ζ ^ (b - a) = 1 := by
        apply mul_left_cancel (a := ζ ^ a)
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hp]
      have hzero := Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one hpow1) (by omega)
      omega
    rcases le_total (kroneckerCode B m₁) (kroneckerCode B m₂) with hle | hle
    · exact heq_of_le hle hlt₂ hu
    · exact (heq_of_le hle hlt₁ hu.symm).symm
  exact injOn_kroneckerCode hB hm₁ hm₂ hcode

/-- **Primitive-root `2s`-query unique recovery over prime fields `ZMod p`:** whenever
`(d + 1) ^ n ≤ p - 1`, some unit `ζ : (ZMod p)ˣ` separates all individual-degree-`≤ d` monomials
so `2 * s` geometric queries in `(ZMod p) ^ n` uniquely determine every `s`-sparse polynomial
([BenOrTiwari1988]). -/
theorem exists_zmod_unit_unique_sparse_recovery {p n d s : ℕ} [Fact p.Prime]
    (hcard : (d + 1) ^ n ≤ p - 1) :
    ∃ ζ : (ZMod p)ˣ, ∀ {f₁ f₂ : MvPolynomial (Fin n) (ZMod p)},
      f₁.support.card ≤ s → f₂.support.card ≤ s →
      (∀ i, f₁.degreeOf i ≤ d) → (∀ i, f₂.degreeOf i ≤ d) →
      (∀ j < 2 * s,
        MvPolynomial.eval (powerQueryPoint (kroneckerGenerator (ζ : ZMod p) (d + 1)) j) f₁ =
          MvPolynomial.eval (powerQueryPoint (kroneckerGenerator (ζ : ZMod p) (d + 1)) j) f₂) →
      f₁ = f₂ := by
  have hcard' : (d + 1) ^ n ≤ Fintype.card (ZMod p) - 1 := by rwa [ZMod.card]
  obtain ⟨ζ, hζ⟩ := exists_unit_injOn_monomialEval_kroneckerGenerator (Nat.succ_pos d) hcard'
  refine ⟨ζ, fun hf₁ hf₂ hd₁ hd₂ heval =>
    eq_of_sparse_eval_powerQueryPoint_eq hζ hf₁ hf₂ ?_ ?_ heval⟩
  · intro m hm i
    exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i hm).trans (hd₁ i))
  · intro m hm i
    exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i hm).trans (hd₂ i))

end BenOrTiwariProny

/-! ### Section 3: Klivans–Spielman Prime-Modulus Separation & Coordinate-Probing Recovery -/

section KlivansSpielman

/-- Klivans–Spielman modular weight `i ↦ (B ^ i) % q` compressing Kronecker exponents `< q`
([KlivansSpielman2001]). -/
@[expose] def ksWeight {n : ℕ} (B q : ℕ) (i : Fin n) : ℕ :=
  (B ^ i.val) % q

/-- Compressed modular weight `∑ i, m i * ((B ^ i) % q)` of an exponent vector `m : Fin n →₀ ℕ`. -/
@[expose] def ksCode {n : ℕ} (B q : ℕ) (m : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, m i * ksWeight B q i

/-- Univariate substitution `X_i ↦ t ^ ((B ^ i) % q)` of degree at most `d * (q - 1)`. -/
@[expose] noncomputable def ksUnivarSubst {R : Type*} [CommSemiring R] {n : ℕ} (B q : ℕ)
    (f : MvPolynomial (Fin n) R) : R[X] :=
  MvPolynomial.aeval (fun i : Fin n => (Polynomial.X : R[X]) ^ ksWeight B q i) f

/-- Upper bound `s.choose 2 * (n * (⌊log₂ (d + 1)⌋ + 1))` on the number of primes `q` for which any
two distinct monomials of an `n`-variate, degree-`≤ d`, `s`-sparse polynomial collide mod `q`. -/
@[expose] def ksBadPrimeBudget (n d s : ℕ) : ℕ :=
  s.choose 2 * (n * (Nat.log 2 (d + 1) + 1))

/-- Explicit Chebyshev prime-search ceiling guaranteeing strictly more than `ksBadPrimeBudget n d s`
primes in `ksPrimePool n d s`. -/
@[expose] def ksPrimeUpperBound (n d s : ℕ) : ℕ :=
  (ksBadPrimeBudget n d s + 2) * (2 * Nat.log 2 (ksBadPrimeBudget n d s + 2) + 4)

/-- Explicit finite pool of primes `≤ ksPrimeUpperBound n d s`. -/
@[expose] def ksPrimePool (n d s : ℕ) : Finset ℕ :=
  Nat.primesLE (ksPrimeUpperBound n d s)

/-- Coordinate-probing weight `i ↦ (d + 1) * w i + δ_{i, k}` encoding `m k` into the remainder of
the univariate exponent modulo `d + 1`. -/
@[expose] def probeWeight {n : ℕ} (d : ℕ) (w : Fin n → ℕ) (k i : Fin n) : ℕ :=
  (d + 1) * w i + if i = k then 1 else 0

/-- Coordinate-probing univariate substitution along variable `k : Fin n`. -/
@[expose] noncomputable def probeUnivarSubst {R : Type*} [CommSemiring R] {n : ℕ}
    (d B q : ℕ) (k : Fin n) (f : MvPolynomial (Fin n) R) : R[X] :=
  MvPolynomial.aeval (fun i : Fin n => (Polynomial.X : R[X]) ^ probeWeight d (ksWeight B q) k i) f

open scoped Classical in
/-- Decodes the exponent vector `m : Fin n →₀ ℕ` corresponding to base-weight slot `u` from the `n`
coordinate-probed univariate polynomials `P_probe`. -/
private noncomputable def decodeProbedExponent {R : Type*} [Semiring R] {n : ℕ}
    (d : ℕ) (P_probe : Fin n → R[X]) (u : ℕ) : Fin n →₀ ℕ :=
  ∑ k : Fin n, Finsupp.single k
    (((List.range (d + 1)).find? fun r => decide ((P_probe k).coeff ((d + 1) * u + r) ≠ 0)).getD 0)

open scoped Classical in
/-- Reconstructs an `n`-variate polynomial over `R` from its compressed base polynomial `P_base`
and `n` coordinate-probed univariate polynomials `P_probe`. -/
noncomputable def reconstructFromProbedPolys {R : Type*} [CommSemiring R]
    {n : ℕ} (d q : ℕ) (P_base : R[X]) (P_probe : Fin n → R[X]) : MvPolynomial (Fin n) R :=
  ∑ u ∈ (Finset.range (d * (q - 1) + 1)).filter (fun u => P_base.coeff u ≠ 0),
    MvPolynomial.monomial (decodeProbedExponent d P_probe u) (P_base.coeff u)

private theorem ksCode_eq_weight {n B q : ℕ} (m : Fin n →₀ ℕ) :
    ksCode B q m = Finsupp.weight (ksWeight B q) m := by
  rw [ksCode, Finsupp.weight_apply, Finsupp.sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi, smul_eq_mul, zero_mul]

private theorem ksCode_modEq_kroneckerCode {n B q : ℕ} (m : Fin n →₀ ℕ) :
    ksCode B q m ≡ kroneckerCode B m [MOD q] := by
  have hsum (s : Finset (Fin n)) :
      (∑ i ∈ s, m i * ksWeight B q i) ≡ (∑ i ∈ s, m i * B ^ i.val) [MOD q] := by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact ((Nat.mod_modEq (B ^ a.val) q).mul_left (m a)).add ih
  exact hsum Finset.univ

theorem card_ksPrimePool_gt (n d s : ℕ) :
    ksBadPrimeBudget n d s < (ksPrimePool n d s).card := by
  have h := Nat.le_card_primesLE_mul_log (ksBadPrimeBudget n d s + 1)
  have h2 : ksBadPrimeBudget n d s + 1 + 1 = ksBadPrimeBudget n d s + 2 := by omega
  rw [h2] at h
  dsimp only [ksPrimePool, ksPrimeUpperBound]
  omega

theorem natDegree_ksUnivarSubst_le {R : Type*} [CommSemiring R] {n B q d : ℕ} (hq : 1 ≤ q)
    {f : MvPolynomial (Fin n) R} (hf : f.totalDegree ≤ d) :
    (ksUnivarSubst B q f).natDegree ≤ d * (q - 1) := by
  refine (MvPolynomial.natDegree_aeval_le_mul (k := q - 1) (fun i => ?_) f).trans
    (Nat.mul_le_mul_right _ hf)
  have hlt : (B ^ i.val) % q < q := Nat.mod_lt _ hq
  dsimp only [ksWeight]
  nat_degree

theorem natDegree_probeUnivarSubst_le {R : Type*} [CommSemiring R] {n d B q : ℕ} (hq : 1 ≤ q)
    (k : Fin n) {f : MvPolynomial (Fin n) R} (hf : f.totalDegree ≤ d) :
    (probeUnivarSubst d B q k f).natDegree ≤ d * ((d + 1) * (q - 1) + 1) := by
  refine (MvPolynomial.natDegree_aeval_le_mul (k := (d + 1) * (q - 1) + 1) (fun i => ?_) f).trans
    (Nat.mul_le_mul_right _ hf)
  refine (Polynomial.natDegree_X_pow_le (probeWeight d (ksWeight B q) k i)).trans ?_
  have hlt : ksWeight B q i ≤ q - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hq)
  dsimp only [probeWeight]
  split_ifs
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hlt) 1
  · exact (Nat.add_zero _).le.trans
      ((Nat.mul_le_mul_left _ hlt).trans (Nat.le_succ _))

private theorem card_strictPairs_le_choose_two (S : Finset ℕ) :
    ((S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 < ab.2)).card ≤ S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun ab : ℕ × ℕ => ({ab.1, ab.2} : Finset ℕ)) ?_ ?_
  · intro ab hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
    rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.card_pair (Nat.ne_of_lt hab.2)]
    exact ⟨fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hab.1.1
      · exact (Finset.mem_singleton.mp hx2) ▸ hab.1.2, rfl⟩
  · intro ab₁ h₁ ab₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    have hlt₁ : ab₁.1 < ab₁.2 := h₁.2
    have hlt₂ : ab₂.1 < ab₂.2 := h₂.2
    dsimp only at heq
    have hmem1 : ab₁.1 ∈ ({ab₂.1, ab₂.2} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
    have hmem2 : ab₁.2 ∈ ({ab₂.1, ab₂.2} : Finset ℕ) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
    · omega
    · exact Prod.ext h11 h22
    · omega
    · omega

private theorem card_primeFactors_lt_of_lt_two_pow {δ E : ℕ} (hpos : 0 < δ) (hlt : δ < 2 ^ E) :
    δ.primeFactors.card ≤ E := by
  have hpow : 2 ^ δ.primeFactors.card < 2 ^ E :=
    calc 2 ^ δ.primeFactors.card = ∏ _p ∈ δ.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ δ.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ δ := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd δ)
      _ < 2 ^ E := hlt
  exact ((Nat.pow_lt_pow_iff_right one_lt_two).mp hpow).le

private theorem card_badPrimes_le {n d s : ℕ} {C_codes : Finset ℕ}
    (hC_card : C_codes.card ≤ s) (hC_lt : ∀ c ∈ C_codes, c < (d + 1) ^ n) :
    (((C_codes ×ˢ C_codes).filter (fun ab => ab.1 < ab.2)).biUnion
      (fun ab => (ab.2 - ab.1).primeFactors)).card ≤ ksBadPrimeBudget n d s := by
  set pairs := (C_codes ×ˢ C_codes).filter (fun ab => ab.1 < ab.2)
  have hpairs_card : pairs.card ≤ s.choose 2 :=
    (card_strictPairs_le_choose_two C_codes).trans (Nat.choose_le_choose 2 hC_card)
  refine Finset.card_biUnion_le.trans ?_
  have hterm : ∀ ab ∈ pairs, (ab.2 - ab.1).primeFactors.card ≤
      n * (Nat.log 2 (d + 1) + 1) := by
    intro ab hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    have hb_lt : ab.2 < (d + 1) ^ n := hC_lt ab.2 hab.1.2
    have hd1_lt : d + 1 < 2 ^ (Nat.log 2 (d + 1) + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two (d + 1)
    have hpow_le : (d + 1) ^ n ≤ 2 ^ (n * (Nat.log 2 (d + 1) + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hd1_lt.le n
    exact card_primeFactors_lt_of_lt_two_pow (by omega) (by omega)
  calc ∑ ab ∈ pairs, (ab.2 - ab.1).primeFactors.card
      ≤ ∑ _ab ∈ pairs, (n * (Nat.log 2 (d + 1) + 1)) := Finset.sum_le_sum hterm
    _ = pairs.card * (n * (Nat.log 2 (d + 1) + 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ksBadPrimeBudget n d s := Nat.mul_le_mul_right _ hpairs_card

/-- **All-characteristic Klivans–Spielman prime-modulus separation:** over every commutative
semiring `R` (regardless of characteristic), for every `s`-sparse `f` of total degree at most `d`,
some prime `q ∈ ksPrimePool n d s` separates all monomials of `f.support` simultaneously
([KlivansSpielman2001]; cf. [AgrawalGurjarKorwarSaxena2015], Lemma 4). -/
theorem exists_prime_mem_ksPrimePool_injOn {R : Type*} [CommSemiring R] {n d s : ℕ}
    {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d) (hsp : f.support.card ≤ s) :
    ∃ q ∈ ksPrimePool n d s, q.Prime ∧
      Set.InjOn (ksCode (n := n) (d + 1) q) (f.support : Set (Fin n →₀ ℕ)) := by
  classical
  have hsupp_lt : ∀ m ∈ f.support, ∀ i, m i < d + 1 := fun m hm i =>
    Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree f i).trans hdeg))
  let C_codes : Finset ℕ := f.support.image (kroneckerCode (d + 1))
  have hC_card : C_codes.card ≤ s := by
    have hinj : Set.InjOn (kroneckerCode (d + 1)) f.support :=
      (injOn_kroneckerCode (Nat.succ_pos d)).mono fun m hm => hsupp_lt m hm
    rw [Finset.card_image_of_injOn hinj]
    exact hsp
  have hC_lt : ∀ c ∈ C_codes, c < (d + 1) ^ n := by
    intro c hc
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
    exact kroneckerCode_lt_pow (Nat.succ_pos d) (hsupp_lt m hm)
  let badPrimes : Finset ℕ :=
    ((C_codes ×ˢ C_codes).filter (fun ab => ab.1 < ab.2)).biUnion
      (fun ab => (ab.2 - ab.1).primeFactors)
  have hbad_le : badPrimes.card ≤ ksBadPrimeBudget n d s := card_badPrimes_le hC_card hC_lt
  have hpool_gt := card_ksPrimePool_gt n d s
  have hsdiff_pos : 0 < (ksPrimePool n d s \ badPrimes).card := by finset_card
  obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff] at hq_mem
  have hq_prime : q.Prime := (Nat.mem_primesLE.mp hq_mem.1).2
  refine ⟨q, hq_mem.1, hq_prime, fun m₁ hm₁ m₂ hm₂ heq => ?_⟩
  have hmod : kroneckerCode (d + 1) m₁ ≡ kroneckerCode (d + 1) m₂ [MOD q] :=
    (ksCode_modEq_kroneckerCode m₁).symm.trans (heq ▸ ksCode_modEq_kroneckerCode m₂)
  by_contra hne
  have hcode_ne : kroneckerCode (d + 1) m₁ ≠ kroneckerCode (d + 1) m₂ := fun hc =>
    hne (injOn_kroneckerCode (Nat.succ_pos d) (hsupp_lt m₁ hm₁) (hsupp_lt m₂ hm₂) hc)
  rcases lt_or_gt_of_ne hcode_ne with hlt | hgt
  · have hdvd : q ∣ kroneckerCode (d + 1) m₂ - kroneckerCode (d + 1) m₁ :=
      (Nat.modEq_iff_dvd' hlt.le).mp hmod
    exact hq_mem.2 (Finset.mem_biUnion.mpr
      ⟨(kroneckerCode (d + 1) m₁, kroneckerCode (d + 1) m₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hm₁, Finset.mem_image_of_mem _ hm₂⟩, hlt⟩,
        Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, by omega⟩⟩)
  · have hdvd : q ∣ kroneckerCode (d + 1) m₁ - kroneckerCode (d + 1) m₂ :=
      (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
    exact hq_mem.2 (Finset.mem_biUnion.mpr
      ⟨(kroneckerCode (d + 1) m₂, kroneckerCode (d + 1) m₁),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hm₂, Finset.mem_image_of_mem _ hm₁⟩, hgt⟩,
        Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, by omega⟩⟩)

theorem coeff_ksUnivarSubst_eq_of_injOn {R : Type*} [CommSemiring R] {n B q : ℕ}
    {f : MvPolynomial (Fin n) R}
    (hinj : Set.InjOn (ksCode (n := n) B q) (f.support : Set (Fin n →₀ ℕ)))
    {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    (ksUnivarSubst B q f).coeff (ksCode B q m) = f.coeff m := by
  classical
  rw [ksUnivarSubst, MvPolynomial.coeff_aeval_X_pow]
  rw [Finset.sum_eq_single m]
  · intro m' hm' hne
    rw [Finset.mem_filter, ← ksCode_eq_weight] at hm'
    exact absurd (hinj hm'.1 hm hm'.2) hne
  · intro hnot
    rw [Finset.mem_filter, ← ksCode_eq_weight] at hnot
    exact absurd ⟨hm, rfl⟩ hnot

theorem card_support_ksUnivarSubst_eq_of_injOn {R : Type*} [CommSemiring R] {n B q : ℕ}
    {f : MvPolynomial (Fin n) R}
    (hinj : Set.InjOn (ksCode (n := n) B q) (f.support : Set (Fin n →₀ ℕ))) :
    (ksUnivarSubst B q f).support.card = f.support.card := by
  classical
  have heq : (ksUnivarSubst B q f).support = f.support.image (ksCode B q) := by
    ext e
    simp only [Polynomial.mem_support_iff, Finset.mem_image, MvPolynomial.mem_support_iff]
    constructor
    · intro hne
      rw [ksUnivarSubst, MvPolynomial.coeff_aeval_X_pow] at hne
      obtain ⟨m, hm, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_filter, ← ksCode_eq_weight] at hm
      exact ⟨m, MvPolynomial.mem_support_iff.mp hm.1, hm.2⟩
    · rintro ⟨m, hm_ne, rfl⟩
      rwa [coeff_ksUnivarSubst_eq_of_injOn hinj (MvPolynomial.mem_support_iff.mpr hm_ne)]
  rw [heq, Finset.card_image_of_injOn hinj]

private theorem weight_probeWeight_eq {n d B q : ℕ} (k : Fin n) (m : Fin n →₀ ℕ) :
    Finsupp.weight (probeWeight d (ksWeight B q) k) m = (d + 1) * ksCode B q m + m k := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hsupp : ∑ i ∈ m.support, m i • probeWeight d (ksWeight B q) k i =
      ∑ i : Fin n, m i * probeWeight d (ksWeight B q) k i := by
    refine Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, smul_eq_mul, zero_mul]
  rw [hsupp]
  have hsplit : ∑ i : Fin n, m i * probeWeight d (ksWeight B q) k i =
      (d + 1) * (∑ i : Fin n, m i * ksWeight B q i) +
        ∑ i : Fin n, if i = k then m i else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [probeWeight]
    split_ifs <;> ring
  rw [hsplit, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k), ksCode]

private theorem find_range_getD_eq_of_unique {d a : ℕ} (ha : a < d + 1) {p : ℕ → Bool}
    (hpa : p a = true) (huniq : ∀ r < d + 1, p r = true → r = a) :
    ((List.range (d + 1)).find? p).getD 0 = a := by
  cases h : (List.range (d + 1)).find? p with
  | none =>
    have hf := List.find?_eq_none.mp h a (List.mem_range.mpr ha)
    exact absurd hpa hf
  | some r =>
    have hpr := List.find?_some h
    have hrmem := List.mem_range.mp (List.mem_of_find?_eq_some h)
    exact huniq r hrmem hpr

private theorem ksCode_le_of_mem_support {R : Type*} [CommSemiring R] {n d q : ℕ} (hq : 1 ≤ q)
    {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d) {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    ksCode (d + 1) q m ≤ d * (q - 1) := by
  rw [ksCode]
  have hsum_supp : ∑ i : Fin n, m i * ksWeight (d + 1) q i =
      ∑ i ∈ m.support, m i * ksWeight (d + 1) q i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
  rw [hsum_supp]
  calc ∑ i ∈ m.support, m i * ksWeight (d + 1) q i
      ≤ ∑ i ∈ m.support, m i * (q - 1) := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (Nat.mod_lt _ hq))
    _ = (∑ i ∈ m.support, m i) * (q - 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ f.totalDegree * (q - 1) := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hm)
    _ ≤ d * (q - 1) := Nat.mul_le_mul_right _ hdeg

private theorem filter_coeff_ksUnivarSubst_eq_image {R : Type*} [CommSemiring R] [DecidableEq R]
    {n d q : ℕ} (hq : 1 ≤ q) {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d)
    (hinj : Set.InjOn (ksCode (n := n) (d + 1) q) (f.support : Set (Fin n →₀ ℕ))) :
    (Finset.range (d * (q - 1) + 1)).filter (fun u => (ksUnivarSubst (d + 1) q f).coeff u ≠ 0) =
      f.support.image (ksCode (d + 1) q) := by
  classical
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨_, hne⟩
    rw [ksUnivarSubst, MvPolynomial.coeff_aeval_X_pow] at hne
    obtain ⟨m, hm, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_filter, ← ksCode_eq_weight] at hm
    exact ⟨m, hm.1, hm.2⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨Nat.lt_succ_of_le (ksCode_le_of_mem_support hq hdeg hm), ?_⟩
    rw [coeff_ksUnivarSubst_eq_of_injOn hinj hm]
    exact MvPolynomial.mem_support_iff.mp hm

private theorem coeff_probeUnivarSubst_eq {R : Type*} [CommSemiring R] {n d q : ℕ}
    {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d)
    (hinj : Set.InjOn (ksCode (n := n) (d + 1) q) (f.support : Set (Fin n →₀ ℕ)))
    (k : Fin n) {m : Fin n →₀ ℕ} (hm : m ∈ f.support) {r : ℕ} (hr : r < d + 1) :
    (probeUnivarSubst d (d + 1) q k f).coeff ((d + 1) * ksCode (d + 1) q m + r) =
      if r = m k then f.coeff m else 0 := by
  classical
  have hmk_lt : m k < d + 1 := Nat.lt_succ_of_le
    ((MvPolynomial.monomial_le_degreeOf k hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree f k).trans hdeg))
  have hprobe_div (u : ℕ) {t : ℕ} (ht : t < d + 1) : ((d + 1) * u + t) / (d + 1) = u := by
    rw [mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos d),
      Nat.div_eq_of_lt ht, zero_add]
  have hunique {m' : Fin n →₀ ℕ} (hm' : m' ∈ f.support)
      (hw : Finsupp.weight (probeWeight d (ksWeight (d + 1) q) k) m' =
        (d + 1) * ksCode (d + 1) q m + r) : m' = m := by
    rw [weight_probeWeight_eq] at hw
    have hm'k_lt : m' k < d + 1 := Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf k hm').trans
        ((MvPolynomial.degreeOf_le_totalDegree f k).trans hdeg))
    have hdiv : ksCode (d + 1) q m' = ksCode (d + 1) q m := by
      rw [← hprobe_div (ksCode (d + 1) q m') hm'k_lt,
        ← hprobe_div (ksCode (d + 1) q m) hr, hw]
    exact hinj hm' hm hdiv
  rw [probeUnivarSubst, MvPolynomial.coeff_aeval_X_pow]
  by_cases hrm : r = m k
  · subst hrm
    rw [ite_eq_left rfl, Finset.sum_eq_single m]
    · intro m' hm' hne
      rw [Finset.mem_filter] at hm'
      exact absurd (hunique hm'.1 hm'.2) hne
    · intro hnot
      rw [Finset.mem_filter, weight_probeWeight_eq] at hnot
      exact absurd ⟨hm, rfl⟩ hnot
  · rw [ite_eq_right hrm]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [Finset.mem_filter] at hm'
    have hm'eq : m' = m := hunique hm'.1 hm'.2
    subst hm'eq
    rw [weight_probeWeight_eq] at hm'
    exact absurd (Nat.add_left_cancel hm'.2).symm hrm

private theorem decodeProbedExponent_eq {R : Type*} [CommSemiring R] {n d q : ℕ}
    {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d)
    (hinj : Set.InjOn (ksCode (n := n) (d + 1) q) (f.support : Set (Fin n →₀ ℕ)))
    {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    decodeProbedExponent d (fun k => probeUnivarSubst d (d + 1) q k f)
      (ksCode (d + 1) q m) = m := by
  classical
  ext k
  simp only [decodeProbedExponent, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have hmk_lt : m k < d + 1 := Nat.lt_succ_of_le
    ((MvPolynomial.monomial_le_degreeOf k hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree f k).trans hdeg))
  refine find_range_getD_eq_of_unique hmk_lt ?_ (fun r hr htr => ?_)
  · rw [decide_eq_true_eq, coeff_probeUnivarSubst_eq hdeg hinj k hm hmk_lt, ite_eq_left rfl]
    exact MvPolynomial.mem_support_iff.mp hm
  · rw [decide_eq_true_eq, coeff_probeUnivarSubst_eq hdeg hinj k hm hr] at htr
    by_contra hne
    rw [ite_eq_right hne] at htr
    exact htr rfl

/-- **Exact coordinate-probing multivariate recovery (all characteristics):** at any modulus `q ≥ 1`
separating `f.support`, `reconstructFromProbedPolys` recovers `f` identically from the `n + 1`
compressed univariate polynomials over any commutative semiring `R` ([KlivansSpielman2001]). -/
theorem reconstructFromProbedPolys_eq_self {R : Type*} [CommSemiring R]
    {n d q : ℕ} (hq : 1 ≤ q) {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d)
    (hinj : Set.InjOn (ksCode (n := n) (d + 1) q) (f.support : Set (Fin n →₀ ℕ))) :
    reconstructFromProbedPolys d q (ksUnivarSubst (d + 1) q f)
      (fun k => probeUnivarSubst d (d + 1) q k f) = f := by
  classical
  rw [reconstructFromProbedPolys, filter_coeff_ksUnivarSubst_eq_image hq hdeg hinj,
    Finset.sum_image hinj]
  refine (Finset.sum_congr rfl fun m hm => ?_).trans (MvPolynomial.support_sum_monomial_coeff f)
  rw [decodeProbedExponent_eq hdeg hinj hm, coeff_ksUnivarSubst_eq_of_injOn hinj hm]

end KlivansSpielman

/-! ### Section 4: Black-Box Deterministic PIT, Exact Sparse Interpolation, & `poly(n, d, s)` -/

section BlackBoxInterpolation

/-- Number of distinct scalar evaluation nodes sufficient for both `(2 * s)`-sparse PIT
verification and coordinate-probed `s`-sparse Lagrange interpolation. -/
@[expose] def sparseInterpNodeBound (n d s : ℕ) : ℕ :=
  d * ((d + 1) * ksPrimeUpperBound n d (2 * s) + 1) + 1

/-- Explicit query-complexity upper bound for deterministic black-box `s`-sparse interpolation. -/
@[expose] def sparseInterpQueryBound (n d s : ℕ) : ℕ :=
  ksPrimeUpperBound n d (2 * s) * (n + 1) * sparseInterpNodeBound n d s

/-- Explicit extension degree `⌊log_p (sparseInterpNodeBound n d s)⌋ + 1` ensuring that
`GaloisField p (sparseInterpExtDeg p n d s)` has strictly more than `sparseInterpNodeBound n d s`
elements for every prime `p`. -/
@[expose] def sparseInterpExtDeg (p n d s : ℕ) : ℕ :=
  Nat.log p (sparseInterpNodeBound n d s) + 1

/-- Evaluation point `i ↦ α ^ (((d + 1) ^ i) % q)` on the Klivans–Spielman modular curve. -/
@[expose] def sparsePitPoint {L : Type*} [Monoid L] {n : ℕ} (d q : ℕ) (α : L) : Fin n → L :=
  fun i => α ^ ksWeight (d + 1) q i

/-- Evaluation point `i ↦ α ^ ((d + 1) * (((d + 1) ^ i) % q) + δ_{i, k})` on the `k`-th
coordinate-probing modular curve. -/
@[expose] def sparseProbePoint {L : Type*} [Monoid L] {n : ℕ} (d q : ℕ) (k : Fin n)
    (α : L) : Fin n → L :=
  fun i => α ^ probeWeight d (ksWeight (d + 1) q) k i

/-- Explicit all-characteristic deterministic PIT query set for `n`-variate, degree-`≤ d`,
`s`-sparse polynomials using scalar nodes `v : ℕ → L` ([KlivansSpielman2001]). -/
@[expose] def sparsePitQuerySet {L : Type*} [Monoid L] [DecidableEq L] (n d s : ℕ)
    (v : ℕ → L) : Finset (Fin n → L) :=
  (ksPrimePool n d s).biUnion fun q =>
    (Finset.range (d * (q - 1) + 1)).image fun j => sparsePitPoint d q (v j)

/-- Complete black-box evaluation query set combining `(2 * s)`-sparse PIT verification points and
coordinate-probed interpolation points across `ksPrimePool n d s`. -/
@[expose] def sparseInterpQuerySet {L : Type*} [Monoid L] [DecidableEq L] (n d s : ℕ)
    (v : ℕ → L) : Finset (Fin n → L) :=
  sparsePitQuerySet n d (2 * s) v ∪
    (ksPrimePool n d s).biUnion fun q =>
      Finset.univ.biUnion fun k : Fin n =>
        (Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)).image fun j =>
          sparseProbePoint d q k (v j)

/-- Candidate `K`-polynomial interpolated at prime modulus `q` by Lagrange-interpolating the base
and `n` coordinate-probed modular curves in `L[X]` and pulling coefficients back along
`algebraMap K L`. -/
private noncomputable def blackBoxCandidateAt {K L : Type*} [Field K] [Field L] [Algebra K L]
    (n d q : ℕ) (v : ℕ → L) (oracle : (Fin n → L) → L) : MvPolynomial (Fin n) K :=
  let P_base : L[X] :=
    Lagrange.interpolate (Finset.range (d * (q - 1) + 1)) v
      (fun j => oracle (sparsePitPoint d q (v j)))
  let P_probe : Fin n → L[X] := fun k =>
    Lagrange.interpolate (Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)) v
      (fun j => oracle (sparseProbePoint d q k (v j)))
  let g_L : MvPolynomial (Fin n) L := reconstructFromProbedPolys d q P_base P_probe
  ∑ m ∈ g_L.support,
    MvPolynomial.monomial m (Function.invFun (algebraMap K L) (g_L.coeff m))

/-- Deterministic all-characteristic black-box `s`-sparse multivariate polynomial interpolator:
searches `q ∈ ksPrimePool n d s` in ascending order and returns the unique `s`-sparse, degree-`≤ d`
candidate consistent with `oracle` on the deterministic `(2 * s)`-sparse PIT hitting set
([KlivansSpielman2001]). -/
noncomputable def blackBoxSparseInterpolate {K L : Type*} [Field K] [Field L]
    [Algebra K L] [DecidableEq L] (n d s : ℕ) (v : ℕ → L)
    (oracle : (Fin n → L) → L) : MvPolynomial (Fin n) K :=
  let primes := (List.range (ksPrimeUpperBound n d s + 1)).filter Nat.Prime
  let valid (g : MvPolynomial (Fin n) K) : Bool :=
    decide (g.totalDegree ≤ d) &&
    decide (g.support.card ≤ s) &&
    decide
      (((sparsePitQuerySet n d (2 * s) v).filter fun x => MvPolynomial.aeval x g ≠ oracle x) = ∅)
  match primes.find? (fun q => valid (blackBoxCandidateAt n d q v oracle)) with
  | some q => blackBoxCandidateAt n d q v oracle
  | none => 0

private theorem ksPrimeUpperBound_mono_s (n d : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    ksPrimeUpperBound n d s₁ ≤ ksPrimeUpperBound n d s₂ := by
  have hbad : ksBadPrimeBudget n d s₁ ≤ ksBadPrimeBudget n d s₂ :=
    Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hs)
  dsimp only [ksPrimeUpperBound]
  exact Nat.mul_le_mul (Nat.add_le_add_right hbad 2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega))) 4)

theorem card_sparsePitQuerySet_le {L : Type*} [Monoid L] [DecidableEq L] (n d s : ℕ)
    (v : ℕ → L) :
    (sparsePitQuerySet n d s v).card ≤
      ksPrimeUpperBound n d s * (d * ksPrimeUpperBound n d s + 1) := by
  rw [sparsePitQuerySet]
  refine Finset.card_biUnion_le.trans ?_
  have hterm : ∀ q ∈ ksPrimePool n d s,
      ((Finset.range (d * (q - 1) + 1)).image
        (fun j => sparsePitPoint (n := n) d q (v j))).card ≤
        d * ksPrimeUpperBound n d s + 1 := by
    intro q hq
    have hq_le : q ≤ ksPrimeUpperBound n d s := (Nat.mem_primesLE.mp hq).1
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left d (by omega)) 1
  calc ∑ q ∈ ksPrimePool n d s,
        ((Finset.range (d * (q - 1) + 1)).image
          (fun j => sparsePitPoint (n := n) d q (v j))).card
      ≤ ∑ _q ∈ ksPrimePool n d s, (d * ksPrimeUpperBound n d s + 1) := Finset.sum_le_sum hterm
    _ = (ksPrimePool n d s).card * (d * ksPrimeUpperBound n d s + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ksPrimeUpperBound n d s * (d * ksPrimeUpperBound n d s + 1) :=
        Nat.mul_le_mul_right _ (Nat.card_primesLE_le _)

theorem card_sparseInterpQuerySet_le {L : Type*} [Monoid L] [DecidableEq L] (n d s : ℕ)
    (v : ℕ → L) :
    (sparseInterpQuerySet n d s v).card ≤ sparseInterpQueryBound n d s := by
  rw [sparseInterpQuerySet]
  refine (Finset.card_union_le _ _).trans ?_
  set M := ksPrimeUpperBound n d (2 * s)
  set N := sparseInterpNodeBound n d s
  have hpit : (sparsePitQuerySet n d (2 * s) v).card ≤ M * N := by
    refine (card_sparsePitQuerySet_le n d (2 * s) v).trans (Nat.mul_le_mul_left M ?_)
    dsimp only [N, sparseInterpNodeBound, M]
    have h1 : ksPrimeUpperBound n d (2 * s) ≤ (d + 1) * ksPrimeUpperBound n d (2 * s) + 1 := by
      have : 1 * ksPrimeUpperBound n d (2 * s) ≤ (d + 1) * ksPrimeUpperBound n d (2 * s) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos d)
      omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left d h1) 1
  have hprobe :
      ((ksPrimePool n d s).biUnion fun q =>
        Finset.univ.biUnion fun k : Fin n =>
          (Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)).image fun j =>
            sparseProbePoint d q k (v j)).card ≤ M * (n * N) := by
    refine Finset.card_biUnion_le.trans ?_
    have hq_le_M : ksPrimeUpperBound n d s ≤ M := ksPrimeUpperBound_mono_s n d (by omega)
    have hq_term : ∀ q ∈ ksPrimePool n d s,
        (Finset.univ.biUnion fun k : Fin n =>
          (Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)).image fun j =>
            sparseProbePoint d q k (v j)).card ≤ n * N := by
      intro q hq
      have hq_le : q ≤ M := (Nat.mem_primesLE.mp hq).1.trans hq_le_M
      refine Finset.card_biUnion_le.trans ?_
      have hk_term : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          ((Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)).image fun j =>
            sparseProbePoint d q k (v j)).card ≤ N := by
        intro k _
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_range]
        dsimp only [N, sparseInterpNodeBound, M]
        have hqm : q - 1 ≤ ksPrimeUpperBound n d (2 * s) := by omega
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_left d (Nat.add_le_add_right (Nat.mul_le_mul_left (d + 1) hqm) 1)) 1
      calc ∑ k ∈ (Finset.univ : Finset (Fin n)),
            ((Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)).image fun j =>
              sparseProbePoint d q k (v j)).card
          ≤ ∑ _k ∈ (Finset.univ : Finset (Fin n)), N := Finset.sum_le_sum hk_term
        _ = n * N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hpool_card : (ksPrimePool n d s).card ≤ M := (Nat.card_primesLE_le _).trans hq_le_M
    calc ∑ q ∈ ksPrimePool n d s,
          (Finset.univ.biUnion fun k : Fin n =>
            (Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)).image fun j =>
              sparseProbePoint d q k (v j)).card
        ≤ ∑ _q ∈ ksPrimePool n d s, (n * N) := Finset.sum_le_sum hq_term
      _ = (ksPrimePool n d s).card * (n * N) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M * (n * N) := Nat.mul_le_mul_right _ hpool_card
  dsimp only [sparseInterpQueryBound]
  calc _ ≤ M * N + M * (n * N) := Nat.add_le_add hpit hprobe
    _ = M * (n + 1) * N := by ring

private theorem ksPrimeUpperBound_le_poly (n d s : ℕ) :
    ksPrimeUpperBound n d (2 * s) ≤ 16 * (n + 1) ^ 2 * (d + 1) ^ 2 * (s + 1) ^ 4 := by
  have hchoose : (2 * s).choose 2 ≤ 2 * s ^ 2 := by
    rw [Nat.choose_two_right]
    refine Nat.div_le_of_le_mul ?_
    rcases s with _ | s'
    · simp
    · have hsub : 2 * (s' + 1) - 1 = 2 * s' + 1 := by omega
      rw [hsub]
      nlinarith
  have hlog_d : Nat.log 2 (d + 1) + 1 ≤ d + 1 := by
    rcases d with _ | d'
    · decide
    · exact Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega))
  set w2 := ksBadPrimeBudget n d (2 * s) + 2
  have hw2_ge : 2 ≤ w2 := by
    dsimp only [w2]
    omega
  have hw2_le : w2 ≤ 2 * (n + 1) * (d + 1) * (s + 1) ^ 2 := by
    have hbad : ksBadPrimeBudget n d (2 * s) ≤ 2 * s ^ 2 * (n * (d + 1)) :=
      Nat.mul_le_mul hchoose (Nat.mul_le_mul_left n hlog_d)
    have hexp : 2 * (n + 1) * (d + 1) * (s + 1) ^ 2 =
        2 * s ^ 2 * (n * (d + 1)) +
          (d + 1) * (4 * n * s + 2 * n + 2 * s ^ 2 + 4 * s + 2) := by
      ring
    have hrem : 2 ≤ (d + 1) * (4 * n * s + 2 * n + 2 * s ^ 2 + 4 * s + 2) :=
      Nat.le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul (Nat.succ_pos d) (by omega))
    dsimp only [w2]
    omega
  have hlog_w2 : Nat.log 2 w2 < w2 := Nat.log_lt_self 2 (by omega)
  have hfac : 2 * Nat.log 2 w2 + 4 ≤ 4 * w2 := by omega
  have hM_w2 : ksPrimeUpperBound n d (2 * s) ≤ 4 * w2 ^ 2 := by
    dsimp only [ksPrimeUpperBound]
    calc w2 * (2 * Nat.log 2 w2 + 4) ≤ w2 * (4 * w2) := Nat.mul_le_mul_left w2 hfac
      _ = 4 * w2 ^ 2 := by ring
  calc ksPrimeUpperBound n d (2 * s)
      ≤ 4 * (2 * (n + 1) * (d + 1) * (s + 1) ^ 2) ^ 2 :=
        hM_w2.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hw2_le 2))
    _ = 16 * (n + 1) ^ 2 * (d + 1) ^ 2 * (s + 1) ^ 4 := by
      generalize n + 1 = a
      generalize d + 1 = b
      generalize s + 1 = c
      ring

/-- **Explicit log-free `poly(n, d, s)` query-complexity upper bound:** for all `n, d, s : ℕ`,
`sparseInterpQueryBound n d s ≤ 256 * (n + 1) ^ 5 * (d + 1) ^ 6 * (s + 1) ^ 8`. -/
theorem sparseInterpQueryBound_le_poly (n d s : ℕ) :
    sparseInterpQueryBound n d s ≤ 256 * (n + 1) ^ 5 * (d + 1) ^ 6 * (s + 1) ^ 8 := by
  set M := ksPrimeUpperBound n d (2 * s)
  have hM_pos : 1 ≤ M := by
    dsimp only [M, ksPrimeUpperBound]
    exact Nat.mul_pos (by omega) (by omega)
  have hM_le : M ≤ 16 * (n + 1) ^ 2 * (d + 1) ^ 2 * (s + 1) ^ 4 := ksPrimeUpperBound_le_poly n d s
  set N := sparseInterpNodeBound n d s
  have hN_le : N ≤ 16 * (n + 1) ^ 2 * (d + 1) ^ 4 * (s + 1) ^ 4 := by
    have hN_M : N ≤ (d + 1) ^ 2 * M := by
      dsimp only [N, sparseInterpNodeBound]
      rcases d with _ | d'
      · simp only [zero_mul, zero_add, one_pow, one_mul]
        exact hM_pos
      · have hdM : d' + 2 ≤ (d' + 2) * M := Nat.le_mul_of_pos_right _ hM_pos
        nlinarith
    calc N ≤ (d + 1) ^ 2 * (16 * (n + 1) ^ 2 * (d + 1) ^ 2 * (s + 1) ^ 4) :=
          hN_M.trans (Nat.mul_le_mul_left _ hM_le)
      _ = 16 * (n + 1) ^ 2 * (d + 1) ^ 4 * (s + 1) ^ 4 := by
        generalize n + 1 = a
        generalize d + 1 = b
        generalize s + 1 = c
        ring
  dsimp only [sparseInterpQueryBound]
  calc M * (n + 1) * N
      ≤ (16 * (n + 1) ^ 2 * (d + 1) ^ 2 * (s + 1) ^ 4) * (n + 1) *
          (16 * (n + 1) ^ 2 * (d + 1) ^ 4 * (s + 1) ^ 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (n + 1) hM_le) hN_le
    _ = 256 * (n + 1) ^ 5 * (d + 1) ^ 6 * (s + 1) ^ 8 := by
      generalize n + 1 = a
      generalize d + 1 = b
      generalize s + 1 = c
      ring

private theorem aeval_pow_eq_eval_map {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {n : ℕ} (w : Fin n → ℕ) (α : L) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (fun i => α ^ w i) f =
      (MvPolynomial.aeval (fun i : Fin n => (Polynomial.X : Polynomial L) ^ w i)
        (MvPolynomial.map (algebraMap K L) f)).eval α := by
  rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq_eval_map]
  exact congrArg (fun p => MvPolynomial.eval p (MvPolynomial.map (algebraMap K L) f))
    (funext fun i => by rw [Polynomial.eval_pow, Polynomial.eval_X])

private theorem aeval_sparsePitPoint_eq_eval {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {n : ℕ} (d q : ℕ) (α : L) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (sparsePitPoint d q α) f =
      (ksUnivarSubst (d + 1) q (MvPolynomial.map (algebraMap K L) f)).eval α :=
  aeval_pow_eq_eval_map (ksWeight (d + 1) q) α f

private theorem aeval_sparseProbePoint_eq_eval {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {n : ℕ} (d q : ℕ) (k : Fin n) (α : L) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (sparseProbePoint d q k α) f =
      (probeUnivarSubst d (d + 1) q k (MvPolynomial.map (algebraMap K L) f)).eval α :=
  aeval_pow_eq_eval_map (probeWeight d (ksWeight (d + 1) q) k) α f

private theorem degree_ksUnivarSubst_lt_card_range {R : Type*} [CommSemiring R] {n d q : ℕ}
    (hq : 1 ≤ q) {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d) :
    (ksUnivarSubst (d + 1) q f).degree <
      ((Finset.range (d * (q - 1) + 1)).card : WithBot ℕ) := by
  have _ := natDegree_ksUnivarSubst_le (B := d + 1) hq hdeg
  nat_degree

/-- **Algebra-extension deterministic sparse PIT equivalence:** over any field extension `L / K`
with `d * ksPrimeUpperBound n d s + 1` distinct scalars, an `s`-sparse polynomial `f` of degree at
most `d` vanishes on `sparsePitQuerySet n d s v` if and only if `f = 0`
([KlivansSpielman2001]). -/
theorem aeval_eq_zero_on_sparsePitQuerySet_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] {n d s : ℕ} {v : ℕ → L}
    (hv : Set.InjOn v (Finset.range (d * ksPrimeUpperBound n d s + 1)))
    {f : MvPolynomial (Fin n) K} (hdeg : f.totalDegree ≤ d) (hsp : f.support.card ≤ s) :
    (∀ x ∈ sparsePitQuerySet n d s v, MvPolynomial.aeval x f = 0) ↔ f = 0 := by
  constructor
  · intro hall
    by_contra hf0
    set f_L := MvPolynomial.map (algebraMap K L) f
    have hf_L0 : f_L ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective _ (RingHom.injective _))).mpr hf0
    have hf_Ldeg : f_L.totalDegree ≤ d :=
      (MvPolynomial.totalDegree_map_le (algebraMap K L) f).trans hdeg
    have hf_Lsp : f_L.support.card ≤ s := by
      classical
      exact (Finset.card_le_card (MvPolynomial.support_map_subset (algebraMap K L) f)).trans hsp
    obtain ⟨q, hq_mem, hq_prime, hinj⟩ := exists_prime_mem_ksPrimePool_injOn hf_Ldeg hf_Lsp
    have hP_ne : ksUnivarSubst (d + 1) q f_L ≠ 0 := by
      intro h0
      have hcard0 : (ksUnivarSubst (d + 1) q f_L).support.card = 0 := by
        rw [h0]
        simp
      rw [card_support_ksUnivarSubst_eq_of_injOn hinj, Finset.card_eq_zero,
        MvPolynomial.support_eq_empty] at hcard0
      exact hf_L0 hcard0
    have hq_le : q ≤ ksPrimeUpperBound n d s := (Nat.mem_primesLE.mp hq_mem).1
    have hsub : Finset.range (d * (q - 1) + 1) ⊆
        Finset.range (d * ksPrimeUpperBound n d s + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj ⊢
      have : q - 1 ≤ ksPrimeUpperBound n d s := by omega
      exact hj.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left d this) 1)
    refine hP_ne (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
      (Finset.range (d * (q - 1) + 1)) (hv.mono hsub)
      (degree_ksUnivarSubst_lt_card_range hq_prime.one_le hf_Ldeg) fun j hj => ?_)
    rw [← aeval_sparsePitPoint_eq_eval]
    exact hall _ (Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩)
  · rintro rfl _ _
    exact map_zero _

/-- **All-characteristic deterministic sparse PIT hitting set (`L = K`):** over any field `K` with
`d * ksPrimeUpperBound n d s + 1` distinct evaluation scalars, `sparsePitQuerySet n d s v` hits
every nonzero `n`-variate, degree-`≤ d`, `s`-sparse polynomial ([KlivansSpielman2001]). -/
theorem isHittingSet_sparsePitQuerySet {K : Type*} [Field K] [DecidableEq K] (n d s : ℕ)
    {v : ℕ → K} (hv : Set.InjOn v (Finset.range (d * ksPrimeUpperBound n d s + 1))) :
    IsHittingSet (sparsePitQuerySet n d s v)
      {f : MvPolynomial (Fin n) K | f.totalDegree ≤ d ∧ f.support.card ≤ s} := by
  rintro f ⟨hdeg, hsp⟩ hf0
  by_contra hnone
  push Not at hnone
  have hall : ∀ x ∈ sparsePitQuerySet n d s v, MvPolynomial.aeval x f = 0 := by
    intro x hx
    simpa only [MvPolynomial.aeval_eq_eval] using hnone x hx
  exact hf0 ((aeval_eq_zero_on_sparsePitQuerySet_iff hv hdeg hsp).mp hall)

private theorem blackBoxCandidateAt_congr {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] {n d s q : ℕ} (hq : q ∈ ksPrimePool n d s) (v : ℕ → L)
    {oracle₁ oracle₂ : (Fin n → L) → L}
    (h : ∀ x ∈ sparseInterpQuerySet n d s v, oracle₁ x = oracle₂ x) :
    blackBoxCandidateAt (K := K) n d q v oracle₁ =
      blackBoxCandidateAt (K := K) n d q v oracle₂ := by
  have hq2 : q ∈ ksPrimePool n d (2 * s) := by
    rw [ksPrimePool, Nat.mem_primesLE] at hq ⊢
    exact ⟨hq.1.trans (ksPrimeUpperBound_mono_s n d (by omega)), hq.2⟩
  have hbase :
      Lagrange.interpolate (Finset.range (d * (q - 1) + 1)) v
        (fun j => oracle₁ (sparsePitPoint d q (v j))) =
      Lagrange.interpolate (Finset.range (d * (q - 1) + 1)) v
        (fun j => oracle₂ (sparsePitPoint d q (v j))) := by
    simp only [Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h (sparsePitPoint d q (v j))]
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨q, hq2, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩)
  have hprobe :
      (fun k : Fin n =>
        Lagrange.interpolate (Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)) v
          (fun j => oracle₁ (sparseProbePoint d q k (v j)))) =
      (fun k : Fin n =>
        Lagrange.interpolate (Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)) v
          (fun j => oracle₂ (sparseProbePoint d q k (v j)))) := by
    funext k
    simp only [Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h (sparseProbePoint d q k (v j))]
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q, hq,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩⟩)
  dsimp only [blackBoxCandidateAt]
  rw [hbase, hprobe]

/-- **Query-set locality certificate:** `blackBoxSparseInterpolate` depends on `oracle` exclusively
through its values at the `≤ sparseInterpQueryBound n d s` points of `sparseInterpQuerySet n d s v`.
-/
theorem blackBoxSparseInterpolate_congr {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] (n d s : ℕ) (v : ℕ → L) {oracle₁ oracle₂ : (Fin n → L) → L}
    (h : ∀ x ∈ sparseInterpQuerySet n d s v, oracle₁ x = oracle₂ x) :
    blackBoxSparseInterpolate (K := K) n d s v oracle₁ =
      blackBoxSparseInterpolate (K := K) n d s v oracle₂ := by
  let primes := (List.range (ksPrimeUpperBound n d s + 1)).filter Nat.Prime
  have hmem_pool : ∀ q ∈ primes, q ∈ ksPrimePool n d s := by
    intro q hq
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    exact Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp hq.1, hq.2⟩
  let valid₁ (g : MvPolynomial (Fin n) K) : Bool :=
    decide (g.totalDegree ≤ d) &&
    decide (g.support.card ≤ s) &&
    decide
      (((sparsePitQuerySet n d (2 * s) v).filter fun x => MvPolynomial.aeval x g ≠ oracle₁ x) = ∅)
  let valid₂ (g : MvPolynomial (Fin n) K) : Bool :=
    decide (g.totalDegree ≤ d) &&
    decide (g.support.card ≤ s) &&
    decide
      (((sparsePitQuerySet n d (2 * s) v).filter fun x => MvPolynomial.aeval x g ≠ oracle₂ x) = ∅)
  have hvalid_eq : ∀ g : MvPolynomial (Fin n) K, valid₁ g = valid₂ g := by
    intro g
    have hfilt :
        ((sparsePitQuerySet n d (2 * s) v).filter fun x => MvPolynomial.aeval x g ≠ oracle₁ x) =
        ((sparsePitQuerySet n d (2 * s) v).filter fun x => MvPolynomial.aeval x g ≠ oracle₂ x) := by
      refine Finset.filter_congr fun x hx => ?_
      rw [h x (Finset.mem_union_left _ hx)]
    dsimp only [valid₁, valid₂]
    rw [hfilt]
  have hfind :
      primes.find? (fun q => valid₁ (blackBoxCandidateAt n d q v oracle₁)) =
      primes.find? (fun q => valid₂ (blackBoxCandidateAt n d q v oracle₂)) := by
    have haux : ∀ (l : List ℕ) (p₁ p₂ : ℕ → Bool),
        (∀ q ∈ l, p₁ q = p₂ q) → l.find? p₁ = l.find? p₂ := by
      intro l p₁ p₂ hlp
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.find?_cons, hlp a List.mem_cons_self]
        cases p₂ a
        · exact ih fun q hq => hlp q (List.mem_cons_of_mem a hq)
        · rfl
    refine haux primes _ _ fun q hq => ?_
    rw [blackBoxCandidateAt_congr (hmem_pool q hq) v h, hvalid_eq]
  change (match primes.find? (fun q => valid₁ (blackBoxCandidateAt n d q v oracle₁)) with
    | some q => blackBoxCandidateAt n d q v oracle₁
    | none => 0) =
    (match primes.find? (fun q => valid₂ (blackBoxCandidateAt n d q v oracle₂)) with
    | some q => blackBoxCandidateAt n d q v oracle₂
    | none => 0)
  rw [hfind]
  cases hopt : primes.find? (fun q => valid₂ (blackBoxCandidateAt n d q v oracle₂)) with
  | none => rfl
  | some q =>
    have hq_mem : q ∈ ksPrimePool n d s := hmem_pool q (List.mem_of_find?_eq_some hopt)
    exact blackBoxCandidateAt_congr hq_mem v h

private theorem range_pit_subset_nodeBound (n d s : ℕ) :
    (Finset.range (d * ksPrimeUpperBound n d (2 * s) + 1) : Set ℕ) ⊆
      Finset.range (sparseInterpNodeBound n d s) := by
  intro j hj
  rw [Finset.mem_coe, Finset.mem_range] at hj ⊢
  dsimp only [sparseInterpNodeBound]
  have h1 : ksPrimeUpperBound n d (2 * s) ≤
      (d + 1) * ksPrimeUpperBound n d (2 * s) + 1 := by
    have : 1 * ksPrimeUpperBound n d (2 * s) ≤ (d + 1) * ksPrimeUpperBound n d (2 * s) :=
      Nat.mul_le_mul_right _ (Nat.succ_pos d)
    omega
  exact hj.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left d h1) 1)

private theorem range_curve_subsets_nodeBound {n d s q : ℕ}
    (hq : q ≤ ksPrimeUpperBound n d (2 * s)) :
    Finset.range (d * (q - 1) + 1) ⊆ Finset.range (sparseInterpNodeBound n d s) ∧
      Finset.range (d * ((d + 1) * (q - 1) + 1) + 1) ⊆
        Finset.range (sparseInterpNodeBound n d s) := by
  constructor
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    dsimp only [sparseInterpNodeBound]
    have h1 : q - 1 ≤ (d + 1) * ksPrimeUpperBound n d (2 * s) + 1 := by
      have : 1 * ksPrimeUpperBound n d (2 * s) ≤ (d + 1) * ksPrimeUpperBound n d (2 * s) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos d)
      omega
    exact hj.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left d h1) 1)
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    dsimp only [sparseInterpNodeBound]
    have h1 : q - 1 ≤ ksPrimeUpperBound n d (2 * s) := by omega
    exact hj.trans_le (Nat.add_le_add_right
      (Nat.mul_le_mul_left d (Nat.add_le_add_right (Nat.mul_le_mul_left (d + 1) h1) 1)) 1)

private theorem blackBoxCandidateAt_eq_self {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n d s q₀ : ℕ} {v : ℕ → L}
    (hv : Set.InjOn v (Finset.range (sparseInterpNodeBound n d s)))
    {f : MvPolynomial (Fin n) K} (hdeg : f.totalDegree ≤ d)
    (hq₀_pos : 1 ≤ q₀) (hq₀_le : q₀ ≤ ksPrimeUpperBound n d (2 * s))
    (hinj₀ : Set.InjOn (ksCode (n := n) (d + 1) q₀)
      ((MvPolynomial.map (algebraMap K L) f).support : Set (Fin n →₀ ℕ))) :
    blackBoxCandidateAt (K := K) n d q₀ v (fun x => MvPolynomial.aeval x f) = f := by
  classical
  set f_L : MvPolynomial (Fin n) L := MvPolynomial.map (algebraMap K L) f
  have hf_Ldeg : f_L.totalDegree ≤ d :=
    (MvPolynomial.totalDegree_map_le (algebraMap K L) f).trans hdeg
  obtain ⟨hsub_base, hsub_probe⟩ := range_curve_subsets_nodeBound hq₀_le
  have hbase_eq :
      Lagrange.interpolate (Finset.range (d * (q₀ - 1) + 1)) v
        (fun j => MvPolynomial.aeval (sparsePitPoint d q₀ (v j)) f) =
      ksUnivarSubst (d + 1) q₀ f_L := by
    have heval_eq :
        (fun j => MvPolynomial.aeval (sparsePitPoint d q₀ (v j)) f) =
        (fun j => (ksUnivarSubst (d + 1) q₀ f_L).eval (v j)) :=
      funext fun j => aeval_sparsePitPoint_eq_eval d q₀ (v j) f
    rw [heval_eq]
    exact (Lagrange.eq_interpolate (hv.mono hsub_base)
      (degree_ksUnivarSubst_lt_card_range hq₀_pos hf_Ldeg)).symm
  have hprobe_eq :
      (fun k : Fin n =>
        Lagrange.interpolate (Finset.range (d * ((d + 1) * (q₀ - 1) + 1) + 1)) v
          (fun j => MvPolynomial.aeval (sparseProbePoint d q₀ k (v j)) f)) =
      (fun k : Fin n => probeUnivarSubst d (d + 1) q₀ k f_L) := by
    funext k
    have hdeg_lt : (probeUnivarSubst d (d + 1) q₀ k f_L).degree <
        ((Finset.range (d * ((d + 1) * (q₀ - 1) + 1) + 1)).card : WithBot ℕ) := by
      have _ := natDegree_probeUnivarSubst_le (B := d + 1) hq₀_pos k hf_Ldeg
      nat_degree
    have heval_eq :
        (fun j => MvPolynomial.aeval (sparseProbePoint d q₀ k (v j)) f) =
        (fun j => (probeUnivarSubst d (d + 1) q₀ k f_L).eval (v j)) :=
      funext fun j => aeval_sparseProbePoint_eq_eval d q₀ k (v j) f
    rw [heval_eq]
    exact (Lagrange.eq_interpolate (hv.mono hsub_probe) hdeg_lt).symm
  dsimp only [blackBoxCandidateAt]
  rw [hbase_eq, hprobe_eq, reconstructFromProbedPolys_eq_self hq₀_pos hf_Ldeg hinj₀,
    MvPolynomial.support_map_of_injective f (RingHom.injective (algebraMap K L))]
  have hinv := Function.leftInverse_invFun (RingHom.injective (algebraMap K L))
  refine (Finset.sum_congr rfl fun m _ => ?_).trans (MvPolynomial.support_sum_monomial_coeff f)
  rw [MvPolynomial.coeff_map, hinv (f.coeff m)]

/-- **All-characteristic exact black-box `s`-sparse interpolation theorem:** over any field `K` and
`K`-algebra field `L` supplying `sparseInterpNodeBound n d s` distinct scalars,
`blackBoxSparseInterpolate` recovers every `n`-variate, degree-`≤ d`, `s`-sparse polynomial `f`
over `K` identically from `poly(n, d, s)` black-box evaluations ([KlivansSpielman2001]). -/
theorem blackBoxSparseInterpolate_eq_self {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] {n d s : ℕ} {v : ℕ → L}
    (hv : Set.InjOn v (Finset.range (sparseInterpNodeBound n d s)))
    {f : MvPolynomial (Fin n) K} (hdeg : f.totalDegree ≤ d) (hsp : f.support.card ≤ s) :
    blackBoxSparseInterpolate (K := K) n d s v (fun x => MvPolynomial.aeval x f) = f := by
  classical
  set oracle : (Fin n → L) → L := fun x => MvPolynomial.aeval x f
  set f_L : MvPolynomial (Fin n) L := MvPolynomial.map (algebraMap K L) f
  have hf_Ldeg : f_L.totalDegree ≤ d :=
    (MvPolynomial.totalDegree_map_le (algebraMap K L) f).trans hdeg
  have hf_Lsp : f_L.support.card ≤ s :=
    (Finset.card_le_card (MvPolynomial.support_map_subset (algebraMap K L) f)).trans hsp
  obtain ⟨q₀, hq₀_pool, hq₀_prime, hinj₀⟩ := exists_prime_mem_ksPrimePool_injOn hf_Ldeg hf_Lsp
  have hq₀_le_M : q₀ ≤ ksPrimeUpperBound n d (2 * s) :=
    (Nat.mem_primesLE.mp hq₀_pool).1.trans (ksPrimeUpperBound_mono_s n d (by omega))
  have hcand_q₀ : blackBoxCandidateAt (K := K) n d q₀ v oracle = f :=
    blackBoxCandidateAt_eq_self hv hdeg hq₀_prime.one_le hq₀_le_M hinj₀
  let primes := (List.range (ksPrimeUpperBound n d s + 1)).filter Nat.Prime
  let valid (g : MvPolynomial (Fin n) K) : Bool :=
    decide (g.totalDegree ≤ d) &&
    decide (g.support.card ≤ s) &&
    decide
      (((sparsePitQuerySet n d (2 * s) v).filter fun x => MvPolynomial.aeval x g ≠ oracle x) = ∅)
  have hq₀_primes : q₀ ∈ primes := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le (Nat.mem_primesLE.mp hq₀_pool).1, hq₀_prime⟩
  have hvalid_f : valid f = true := by
    dsimp only [valid]
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, Finset.filter_eq_empty_iff]
    exact ⟨⟨hdeg, hsp⟩, fun _ _ hne => hne rfl⟩
  change (match primes.find? (fun q => valid (blackBoxCandidateAt n d q v oracle)) with
    | some q => blackBoxCandidateAt n d q v oracle
    | none => 0) = f
  cases hfind : primes.find? (fun q => valid (blackBoxCandidateAt n d q v oracle)) with
  | none =>
    have hf_none := List.find?_eq_none.mp hfind q₀ hq₀_primes
    rw [hcand_q₀, hvalid_f] at hf_none
    exact absurd rfl hf_none
  | some q =>
    have hvq := List.find?_some hfind
    dsimp only [valid] at hvq
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, Finset.filter_eq_empty_iff] at hvq
    set g := blackBoxCandidateAt (K := K) n d q v oracle
    have hg_deg : (g - f).totalDegree ≤ d :=
      MvPolynomial.totalDegree_sub_le hvq.1.1 hdeg
    have hsub_supp : (g - f).support ⊆ g.support ∪ f.support := Finsupp.support_sub
    have hg_card : g.support.card ≤ s := hvq.1.2
    have hg_sp : (g - f).support.card ≤ 2 * s := by finset_card
    have hv_pit := hv.mono (range_pit_subset_nodeBound n d s)
    refine sub_eq_zero.mp
      ((aeval_eq_zero_on_sparsePitQuerySet_iff hv_pit hg_deg hg_sp).mp fun x hx => ?_)
    have heqx : MvPolynomial.aeval x g = oracle x := by_contra fun hne => hvq.2 hx hne
    rw [map_sub, heqx, sub_self]

/-- **Characteristic-zero ground-field specialization (e.g. `ℚ`):** natural-number nodes
`j ↦ (j : K)` give unconditional exact black-box `s`-sparse interpolation directly in `K ^ n`. -/
theorem blackBoxSparseInterpolate_charZero_eq_self {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {n d s : ℕ} {f : MvPolynomial (Fin n) K}
    (hdeg : f.totalDegree ≤ d) (hsp : f.support.card ≤ s) :
    blackBoxSparseInterpolate (K := K) (L := K) n d s (Nat.cast : ℕ → K)
      (fun x => MvPolynomial.eval x f) = f := by
  have heq : (fun x : Fin n → K => MvPolynomial.eval x f) =
      (fun x : Fin n → K => MvPolynomial.aeval x f) := by
    funext x
    exact congrFun (MvPolynomial.aeval_eq_eval x).symm f
  rw [heq]
  exact blackBoxSparseInterpolate_eq_self Nat.cast_injective.injOn hdeg hsp

/-- **Polynomial-prime `ZMod p` ground-field specialization:** whenever
`sparseInterpNodeBound n d s ≤ p`, natural-number residues `j ↦ (j : ZMod p)` give unconditional
exact black-box `s`-sparse interpolation directly inside `(ZMod p) ^ n` with zero field extension.
-/
theorem blackBoxSparseInterpolate_zmod_largePrime_eq_self {p n d s : ℕ} [Fact p.Prime]
    (hp : sparseInterpNodeBound n d s ≤ p) {f : MvPolynomial (Fin n) (ZMod p)}
    (hdeg : f.totalDegree ≤ d) (hsp : f.support.card ≤ s) :
    blackBoxSparseInterpolate (K := ZMod p) (L := ZMod p) n d s (Nat.cast : ℕ → ZMod p)
      (fun x => MvPolynomial.eval x f) = f := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p)
      (Finset.range (sparseInterpNodeBound n d s)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    rcases le_total a b with hle | hle
    · have hsub : ((b - a : ℕ) : ZMod p) = 0 := by rw [Nat.cast_sub hle, hab, sub_self]
      have hdvd := (CharP.cast_eq_zero_iff (ZMod p) p (b - a)).mp hsub
      have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hsub : ((a - b : ℕ) : ZMod p) = 0 := by rw [Nat.cast_sub hle, hab, sub_self]
      have hdvd := (CharP.cast_eq_zero_iff (ZMod p) p (a - b)).mp hsub
      have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have heq : (fun x : Fin n → ZMod p => MvPolynomial.eval x f) =
      (fun x : Fin n → ZMod p => MvPolynomial.aeval x f) := by
    funext x
    exact congrFun (MvPolynomial.aeval_eq_eval x).symm f
  rw [heq]
  exact blackBoxSparseInterpolate_eq_self hinj hdeg hsp

/-- **Unconditional all-regime prime-field `ZMod p` sparse interpolation (including `ZMod 2` and
`ZMod 5` for arbitrary `n, d, s`):** over `L := GaloisField p (sparseInterpExtDeg p n d s)`, there
exist a query set `Q` (obtained non-constructively via `Fintype.equivFin L` by instantiating
`sparseInterpQuerySet` with an injection into `L`) of size at most `sparseInterpQueryBound n d s`
and a reconstructor recovering every degree-`≤ d`, `s`-sparse `f : MvPolynomial (Fin n) (ZMod p)`
and all its coefficients exactly from black-box `aeval` queries on `Q` alone
([KlivansSpielman2001]). -/
theorem exists_galoisField_blackBoxSparseInterpolate_zmod (p n d s : ℕ) [Fact p.Prime] :
    let L := GaloisField p (sparseInterpExtDeg p n d s)
    ∃ (Q : Finset (Fin n → L))
      (interp : ((Fin n → L) → L) → MvPolynomial (Fin n) (ZMod p)),
      Q.card ≤ sparseInterpQueryBound n d s ∧
      (∀ oracle₁ oracle₂ : (Fin n → L) → L,
        (∀ x ∈ Q, oracle₁ x = oracle₂ x) → interp oracle₁ = interp oracle₂) ∧
      ∀ f : MvPolynomial (Fin n) (ZMod p),
        f.totalDegree ≤ d → f.support.card ≤ s →
        interp (fun x => MvPolynomial.aeval x f) = f ∧
        (∀ m : Fin n →₀ ℕ, (interp (fun x => MvPolynomial.aeval x f)).coeff m = f.coeff m) ∧
        ((∀ x ∈ Q, MvPolynomial.aeval x f = 0) ↔ f = 0) := by
  classical
  intro L
  have : Fintype L := Fintype.ofFinite L
  have hr_ne : sparseInterpExtDeg p n d s ≠ 0 := Nat.succ_ne_zero _
  have hcard : Fintype.card L = p ^ sparseInterpExtDeg p n d s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p (sparseInterpExtDeg p n d s) hr_ne
  have hlt : sparseInterpNodeBound n d s < Fintype.card L := by
    rw [hcard, sparseInterpExtDeg]
    exact Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _
  let eL : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let v : ℕ → L := fun j => if h : j < Fintype.card L then eL ⟨j, h⟩ else 0
  have hv : Set.InjOn v (Finset.range (sparseInterpNodeBound n d s)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have ha' : a < Fintype.card L := ha.trans hlt
    have hb' : b < Fintype.card L := hb.trans hlt
    simp only [v, ha', hb', ↓reduceDIte] at hab
    exact congrArg Fin.val (eL.injective hab)
  refine ⟨sparseInterpQuerySet n d s v,
    blackBoxSparseInterpolate (K := ZMod p) n d s v,
    card_sparseInterpQuerySet_le n d s v,
    fun o₁ o₂ ho => blackBoxSparseInterpolate_congr n d s v ho,
    fun f hdeg hsp => ?_⟩
  have hrec := blackBoxSparseInterpolate_eq_self (K := ZMod p) hv hdeg hsp
  refine ⟨hrec, fun m => by rw [hrec], ?_⟩
  constructor
  · intro hall
    have hv_pit := hv.mono (range_pit_subset_nodeBound n d s)
    have hsp2 : f.support.card ≤ 2 * s := by omega
    exact (aeval_eq_zero_on_sparsePitQuerySet_iff hv_pit hdeg hsp2).mp fun x hx =>
      hall x (Finset.mem_union_left _ hx)
  · rintro rfl _ _
    exact map_zero _

end BlackBoxInterpolation

end Cslib.Circuits.Arithmetic.SparseAllCharInterp
