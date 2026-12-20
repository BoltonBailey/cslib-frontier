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
import Mathlib.LinearAlgebra.Lagrange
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
open Cslib.ForMathlib.MvPolynomial (coeff_aeval_X_pow)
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
  rw [kroneckerCode, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun i => zero_smul ℕ (kroneckerWeight B i))]
  rfl

private theorem sum_range_digit_mul_pow_lt {B : ℕ} (k : ℕ) (g : ℕ → ℕ)
    (hg : ∀ j < k, g j < B) :
    ∑ j ∈ Finset.range k, g j * B ^ j < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hlow := ih fun j hj => hg j (Nat.lt_succ_of_lt hj)
    have hmul : (g k + 1) * B ^ k ≤ B * B ^ k :=
      Nat.mul_le_mul_right _ (hg k (Nat.lt_succ_self k))
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private theorem kroneckerCode_eq_sum_range {n B : ℕ} (m : Fin n →₀ ℕ) :
    kroneckerCode B m = ∑ j ∈ Finset.range n, (if h : j < n then m ⟨j, h⟩ else 0) * B ^ j := by
  rw [kroneckerCode, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

theorem kroneckerCode_lt_pow {n B : ℕ} {m : Fin n →₀ ℕ}
    (hm : ∀ i, m i < B) : kroneckerCode B m < B ^ n := by
  rw [kroneckerCode_eq_sum_range]
  exact sum_range_digit_mul_pow_lt n _ fun j hj => by simpa [hj] using hm ⟨j, hj⟩

private theorem sum_range_div_mod_mul_pow {B : ℕ} (k e : ℕ) :
    ∑ j ∈ Finset.range k, ((e / B ^ j) % B) * B ^ j = e % B ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul, mul_comm (B ^ k)]

theorem kroneckerDecode_kroneckerCode {n B : ℕ} (hB : 1 ≤ B) {m : Fin n →₀ ℕ}
    (hm : ∀ i, m i < B) : kroneckerDecode B n (kroneckerCode B m) = m := by
  ext i
  rw [kroneckerDecode_apply, kroneckerCode_eq_sum_range]
  let d : ℕ → ℕ := fun j => if h : j < n then m ⟨j, h⟩ else 0
  have hn : n = (i.val + 1) + (n - 1 - i.val) := by omega
  have hsum : ∑ j ∈ Finset.range n, d j * B ^ j =
      (∑ j ∈ Finset.range i.val, d j * B ^ j) +
      B ^ i.val * (m i + B * ∑ t ∈ Finset.range (n - 1 - i.val), d (i.val + 1 + t) * B ^ t) := by
    conv_lhs => rw [hn, Finset.sum_range_add, Finset.sum_range_succ]
    have hdi : d i.val = m i := by simp only [d, i.isLt, ↓reduceDIte, Fin.eta]
    have hhigh : ∑ t ∈ Finset.range (n - 1 - i.val), d (i.val + 1 + t) * B ^ (i.val + 1 + t) =
        B ^ i.val * (B * ∑ t ∈ Finset.range (n - 1 - i.val), d (i.val + 1 + t) * B ^ t) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_add, pow_succ]
      ring
    rw [hdi, hhigh]
    ring
  have hlow : ∑ j ∈ Finset.range i.val, d j * B ^ j < B ^ i.val :=
    sum_range_digit_mul_pow_lt i.val d fun j hj => by
      simpa [d, hj.trans i.isLt] using hm ⟨j, hj.trans i.isLt⟩
  rw [hsum, Nat.add_mul_div_left _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hm i)]

theorem kroneckerCode_kroneckerDecode {n B e : ℕ} (he : e < B ^ n) :
    kroneckerCode B (kroneckerDecode B n e) = e := by
  rw [kroneckerCode]
  simp_rw [kroneckerDecode_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((e / B ^ j) % B) * B ^ j),
    sum_range_div_mod_mul_pow, Nat.mod_eq_of_lt he]

theorem injOn_kroneckerCode {n B : ℕ} (hB : 1 ≤ B) :
    Set.InjOn (kroneckerCode (n := n) B) {m : Fin n →₀ ℕ | ∀ i, m i < B} := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [← kroneckerDecode_kroneckerCode hB hm₁, ← kroneckerDecode_kroneckerCode hB hm₂, heq]

open scoped Classical in
private theorem coeff_aeval_X_pow_of_injOn {R : Type*} [CommSemiring R] {n : ℕ} {w : Fin n → ℕ}
    {f : MvPolynomial (Fin n) R} {𝒟 : Set (Fin n →₀ ℕ)}
    (hinj : Set.InjOn (Finsupp.weight w) 𝒟) (hsupp : (f.support : Set (Fin n →₀ ℕ)) ⊆ 𝒟)
    {m : Fin n →₀ ℕ} (hm : m ∈ 𝒟) :
    (MvPolynomial.aeval (fun i => (Polynomial.X : R[X]) ^ w i) f).coeff (Finsupp.weight w m) =
      f.coeff m := by
  rw [coeff_aeval_X_pow]
  refine Finset.sum_eq_single m (fun m' hm' hne => ?_) (fun hnot => ?_)
  · exact absurd (hinj (hsupp (Finset.mem_filter.mp hm').1) hm (Finset.mem_filter.mp hm').2) hne
  · exact MvPolynomial.notMem_support_iff.mp fun hm' => hnot (Finset.mem_filter.mpr ⟨hm', rfl⟩)

open scoped Classical in
private theorem support_aeval_X_pow_of_injOn {R : Type*} [CommSemiring R] {n : ℕ} {w : Fin n → ℕ}
    {f : MvPolynomial (Fin n) R}
    (hinj : Set.InjOn (Finsupp.weight w) (f.support : Set (Fin n →₀ ℕ))) :
    (MvPolynomial.aeval (fun i => (Polynomial.X : R[X]) ^ w i) f).support =
      f.support.image (Finsupp.weight w) := by
  ext e
  simp only [Polynomial.mem_support_iff, Finset.mem_image, MvPolynomial.mem_support_iff]
  refine ⟨fun hne => ?_, fun ⟨m, hm_ne, he⟩ => he ▸ by
    rwa [coeff_aeval_X_pow_of_injOn hinj subset_rfl (MvPolynomial.mem_support_iff.mpr hm_ne)]⟩
  rw [coeff_aeval_X_pow] at hne
  obtain ⟨m, hm, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_filter] at hm
  exact ⟨m, MvPolynomial.mem_support_iff.mp hm.1, hm.2⟩

theorem coeff_kroneckerSubst_eq {R : Type*} [CommSemiring R] {n B : ℕ} (hB : 1 ≤ B)
    {f : MvPolynomial (Fin n) R} (hf : ∀ i, f.degreeOf i < B)
    {m : Fin n →₀ ℕ} (hm : ∀ i, m i < B) :
    (kroneckerSubst B f).coeff (kroneckerCode B m) = f.coeff m := by
  rw [kroneckerSubst, kroneckerCode_eq_weight]
  exact coeff_aeval_X_pow_of_injOn (𝒟 := {m | ∀ i, m i < B})
    (fun m₁ hm₁ m₂ hm₂ heq => injOn_kroneckerCode hB hm₁ hm₂
      (by rwa [kroneckerCode_eq_weight, kroneckerCode_eq_weight]))
    (fun m' hm' i => (MvPolynomial.monomial_le_degreeOf i hm').trans_lt (hf i)) hm

theorem card_support_kroneckerSubst_eq {R : Type*} [CommSemiring R] {n B : ℕ} (hB : 1 ≤ B)
    {f : MvPolynomial (Fin n) R} (hf : ∀ i, f.degreeOf i < B) :
    (kroneckerSubst B f).support.card = f.support.card := by
  have hinj : Set.InjOn (Finsupp.weight (kroneckerWeight B)) (f.support : Set (Fin n →₀ ℕ)) :=
    fun m₁ hm₁ m₂ hm₂ heq => injOn_kroneckerCode hB
      (fun i => (MvPolynomial.monomial_le_degreeOf i hm₁).trans_lt (hf i))
      (fun i => (MvPolynomial.monomial_le_degreeOf i hm₂).trans_lt (hf i))
      (by rwa [kroneckerCode_eq_weight, kroneckerCode_eq_weight])
  rw [kroneckerSubst, support_aeval_X_pow_of_injOn hinj, Finset.card_image_of_injOn hinj]

theorem kroneckerUnpack_kroneckerSubst {R : Type*} [CommSemiring R] {n B : ℕ} (hB : 1 ≤ B)
    {f : MvPolynomial (Fin n) R} (hf : ∀ i, f.degreeOf i < B) :
    kroneckerUnpack B n (kroneckerSubst B f) = f := by
  classical
  ext m
  rw [kroneckerUnpack, MvPolynomial.coeff_sum]
  by_cases hm : ∀ i, m i < B
  · rw [Finset.sum_eq_single_of_mem (kroneckerCode B m)
      (Finset.mem_range.mpr (kroneckerCode_lt_pow hm))]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left (kroneckerDecode_kroneckerCode hB hm).symm,
        coeff_kroneckerSubst_eq hB hf hm]
    · intro e he hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro hdec
      exact hne (by rw [hdec, kroneckerCode_kroneckerDecode (Finset.mem_range.mp he)])
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    have hfm : f.coeff m = 0 := by
      by_contra hne
      exact (hf i).not_ge (hi.trans (MvPolynomial.monomial_le_degreeOf i
        (MvPolynomial.mem_support_iff.mpr hne)))
    rw [hfm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro hdec
    exact (hdec ▸ kroneckerDecode_lt (n := n) (e := e) hB i).not_ge hi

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

private theorem eq_zero_of_forall_pow_sum_mul_pow {σ K : Type*} [CommRing K] [IsDomain K]
    {S : Finset (σ →₀ ℕ)} {ω : σ → K} (hω : Set.InjOn (monomialEval ω) S) {s : ℕ}
    (hs : S.card ≤ s) {c : (σ →₀ ℕ) → K}
    (hzero : ∀ j < s, ∑ m ∈ S, c m * monomialEval ω m ^ j = 0) :
    ∀ m ∈ S, c m = 0 := by
  classical
  set e := S.equivFin
  have hinj : Function.Injective fun t : Fin S.card => monomialEval ω (e.symm t).val :=
    fun _ _ ht =>
    e.symm.injective (Subtype.ext (hω (e.symm _).property (e.symm _).property ht))
  have hv : (fun t : Fin S.card => c (e.symm t).val) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun i => by
      rw [← hzero i.val (i.isLt.trans_le hs), ← Finset.sum_coe_sort S]
      exact Equiv.sum_comp e.symm fun m : S => c m.val * monomialEval ω m.val ^ i.val
  intro m hm
  simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hv (e ⟨m, hm⟩)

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
  have h𝒟 : ((f₁ - f₂).support : Set (σ →₀ ℕ)) ⊆ 𝒟 := fun m hm =>
    (Finset.mem_union.mp (hsub_supp hm)).elim (fun h => h𝒟₁ h) (fun h => h𝒟₂ h)
  have hzero := eq_zero_of_forall_pow_sum_mul_pow (hω.mono h𝒟) hcard fun j hj => by
    rw [← eval_powerQueryPoint, map_sub, sub_eq_zero]
    exact heval j hj
  exact sub_eq_zero.mp (MvPolynomial.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem
    fun m hm => MvPolynomial.mem_support_iff.mp hm (hzero m hm)))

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
  obtain ⟨g, hg0, hgT₀, hgeval⟩ := exists_ne_zero_forall_eval_eq_zero H T₀ (by omega)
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
    exact (Finset.sum_sdiff hAg).trans (MvPolynomial.support_sum_monomial_coeff g)
  have hsupp : ∀ U : Finset (σ →₀ ℕ),
      (∑ m ∈ U, MvPolynomial.monomial m (g.coeff m)).support ⊆ U := fun U =>
    MvPolynomial.support_sum.trans (Finset.biUnion_subset.mpr fun m hm =>
      MvPolynomial.support_monomial_subset.trans (Finset.singleton_subset_iff.mpr hm))
  have hf₁_supp : f₁.support ⊆ A := hsupp A
  have hf₂_supp : f₂.support ⊆ B := by
    rw [show f₂.support = (∑ m ∈ B, MvPolynomial.monomial m (g.coeff m)).support from
      Finsupp.support_neg _]
    exact hsupp B
  refine ⟨f₁, f₂, sub_ne_zero.mp (hf_sub.symm ▸ hg0),
    hf₁_supp.trans (hAg.trans (hgT₀.trans hT₀T)),
    hf₂_supp.trans (Finset.sdiff_subset.trans (hgT₀.trans hT₀T)),
    (Finset.card_le_card hf₁_supp).trans (hA_card.trans_le (min_le_left _ _)),
    (Finset.card_le_card hf₂_supp).trans hB_card, fun j hj => ?_⟩
  apply sub_eq_zero.mp
  rw [← map_sub, hf_sub]
  exact hgeval _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))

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
  · exact fun hmem => ⟨m, hmem, by simp⟩

/-- **Prony linear recurrence:** the coefficients of `pronyLocator ω f` annihilate every shifted
window of the geometric evaluation sequence `j ↦ eval (powerQueryPoint ω j) f`. -/
theorem pronyLocator_hankel_eq_zero {σ R : Type*} [CommRing R]
    (ω : σ → R) (f : MvPolynomial σ R) (k : ℕ) :
    ∑ j ∈ Finset.range (f.support.card + 1),
      (pronyLocator ω f).coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f = 0 := by
  have hdeg : (pronyLocator ω f).natDegree < f.support.card + 1 :=
    Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans
      (by simpa using Finset.sum_le_sum fun m _ =>
        Polynomial.natDegree_X_sub_C_le (monomialEval ω m)))
  rw [show (∑ j ∈ Finset.range (f.support.card + 1),
        (pronyLocator ω f).coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f) =
      ∑ m ∈ f.support,
        (f.coeff m * monomialEval ω m ^ k) * (pronyLocator ω f).eval (monomialEval ω m) by
    sum_ring [eval_powerQueryPoint, Polynomial.eval_eq_sum_range' hdeg, pow_add]]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [pronyLocator, Polynomial.eval_prod, Finset.prod_eq_zero hm (by simp), mul_zero]

private theorem eval_eq_zero_of_hankel_eq_zero {σ K : Type*} [CommRing K] [IsDomain K] {ω : σ → K}
    {f : MvPolynomial σ K} {s : ℕ} (hs : f.support.card ≤ s)
    (hω : Set.InjOn (monomialEval ω) f.support) {P : K[X]} (hPdeg : P.natDegree ≤ s)
    (hhankel : ∀ k < s,
      ∑ j ∈ Finset.range (s + 1),
        P.coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f = 0) :
    ∀ m ∈ f.support, P.eval (monomialEval ω m) = 0 := by
  have hmul := eq_zero_of_forall_pow_sum_mul_pow hω hs
    (c := fun m => f.coeff m * P.eval (monomialEval ω m)) fun k hk => by
    rw [← hhankel k hk]
    sum_ring [eval_powerQueryPoint,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg), pow_add]
  exact fun m hm => (mul_eq_zero.mp (hmul m hm)).resolve_left (MvPolynomial.mem_support_iff.mp hm)

private theorem prod_X_sub_C_dvd_of_eval_eq_zero {α K : Type*} [CommRing K] [IsDomain K]
    {g : α → K} {S : Finset α} (hg : Set.InjOn g S) {P : K[X]}
    (hroots : ∀ a ∈ S, P.eval (g a) = 0) :
    (∏ a ∈ S, (Polynomial.X - Polynomial.C (g a))) ∣ P := by
  classical
  by_cases hP : P = 0
  · exact hP ▸ dvd_zero _
  rw [← Finset.prod_image (f := fun b => Polynomial.X - Polynomial.C b) hg]
  refine (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map ?_)).trans
    (Polynomial.prod_multiset_X_sub_C_dvd P)
  refine Finset.val_le_iff_val_subset.mpr fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  exact (Polynomial.mem_roots hP).mpr (hroots a ha)

/-- **Prony locator divisibility from `2s` syndromes:** over any integral domain `K`, any
polynomial `P` of degree at most `s` annihilating the `s × (s + 1)` Hankel matrix formed by the
first `2 * s` geometric queries is divisible by `pronyLocator ω f` ([BenOrTiwari1988]). -/
theorem pronyLocator_dvd_of_hankel_eq_zero {σ K : Type*} [CommRing K] [IsDomain K] {ω : σ → K}
    {f : MvPolynomial σ K} {s : ℕ} (hs : f.support.card ≤ s)
    (hω : Set.InjOn (monomialEval ω) f.support) {P : K[X]} (hPdeg : P.natDegree ≤ s)
    (hhankel : ∀ k < s,
      ∑ j ∈ Finset.range (s + 1),
        P.coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f = 0) :
    pronyLocator ω f ∣ P :=
  prod_X_sub_C_dvd_of_eval_eq_zero hω (eval_eq_zero_of_hankel_eq_zero hs hω hPdeg hhankel)

/-- **Uniqueness of the minimal-degree monic Prony locator from `2s` queries:** over any integral
domain `K`, `pronyLocator ω f` is the unique monic polynomial of degree at most `f.support.card`
annihilating the `2 * s` Hankel syndrome equations ([BenOrTiwari1988]). -/
theorem eq_pronyLocator_of_monic_hankel {σ K : Type*} [CommRing K] [IsDomain K] {ω : σ → K}
    {f : MvPolynomial σ K} {s : ℕ} (hs : f.support.card ≤ s)
    (hω : Set.InjOn (monomialEval ω) f.support) {P : K[X]} (hPmonic : P.Monic)
    (hPdeg : P.natDegree ≤ f.support.card)
    (hhankel : ∀ k < s,
      ∑ j ∈ Finset.range (s + 1),
        P.coeff j * MvPolynomial.eval (powerQueryPoint ω (k + j)) f = 0) :
    P = pronyLocator ω f :=
  Polynomial.eq_of_monic_of_dvd_of_natDegree_le (pronyLocator_monic ω f) hPmonic
    (pronyLocator_dvd_of_hankel_eq_zero hs hω (hPdeg.trans hs) hhankel)
    (by rwa [natDegree_pronyLocator])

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
  rw [Finset.sum_congr rfl fun m' hm' => ?_, Finset.sum_ite_eq']
  · split_ifs with hmem
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · by_cases heq : m' = m
    · subst heq
      rw [ite_eq_left rfl, Lagrange.eval_basis_self hω hm, mul_one]
    · rw [ite_eq_right heq, Lagrange.eval_basis_of_ne (Ne.symm heq) (hfS hm'), mul_zero]

theorem vandermondeInterpolate_eq_self {σ K : Type*} [Field K]
    {S : Finset (σ →₀ ℕ)} {ω : σ → K} (hω : Set.InjOn (monomialEval ω) S)
    {f : MvPolynomial σ K} (hfS : f.support ⊆ S) :
    vandermondeInterpolate S ω (fun j => MvPolynomial.eval (powerQueryPoint ω j) f) = f := by
  rw [vandermondeInterpolate, Finset.sum_congr rfl fun m hm => by
    rw [vandermondeExtractCoeff_eq_coeff hω hfS hm], ← Finset.sum_subset hfS]
  · exact MvPolynomial.support_sum_monomial_coeff f
  · intro m _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.monomial_zero]

theorem monomialEval_kroneckerGenerator {K : Type*} [CommSemiring K] {n : ℕ}
    (g : K) (B : ℕ) (m : Fin n →₀ ℕ) :
    monomialEval (kroneckerGenerator g B) m = g ^ kroneckerCode B m := by
  rw [monomialEval, kroneckerCode, ← Finsupp.sum_fintype m (fun i k => k * B ^ i.val)
    (fun _ => zero_mul _), Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [kroneckerGenerator, ← pow_mul, mul_comm]

theorem injOn_monomialEval_kroneckerGenerator_two {K : Type*} [CommSemiring K] [CharZero K]
    {n B : ℕ} (hB : 1 ≤ B) :
    Set.InjOn (monomialEval (kroneckerGenerator (2 : K) B))
      {m : Fin n →₀ ℕ | ∀ i, m i < B} := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [monomialEval_kroneckerGenerator, monomialEval_kroneckerGenerator] at heq
  have hcast : ((2 ^ kroneckerCode B m₁ : ℕ) : K) = ((2 ^ kroneckerCode B m₂ : ℕ) : K) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using heq
  exact injOn_kroneckerCode hB hm₁ hm₂
    (Nat.pow_right_injective (by decide : 1 < 2) (Nat.cast_injective hcast))

theorem exists_unit_injOn_monomialEval_kroneckerGenerator {K : Type*} [Field K] [Fintype K]
    {n B : ℕ} (hB : 1 ≤ B) (hcard : B ^ n ≤ Fintype.card K - 1) :
    ∃ ζ : Kˣ, Set.InjOn (monomialEval (kroneckerGenerator (ζ : K) B))
      {m : Fin n →₀ ℕ | ∀ i, m i < B} := by
  classical
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hζ
  refine ⟨ζ, fun m₁ hm₁ m₂ hm₂ heq => ?_⟩
  rw [monomialEval_kroneckerGenerator, monomialEval_kroneckerGenerator] at heq
  have hlt₁ : kroneckerCode B m₁ < orderOf ζ := (kroneckerCode_lt_pow hm₁).trans_le (hζ ▸ hcard)
  have hlt₂ : kroneckerCode B m₂ < orderOf ζ := (kroneckerCode_lt_pow hm₂).trans_le (hζ ▸ hcard)
  have hmod : kroneckerCode B m₁ ≡ kroneckerCode B m₂ [MOD orderOf ζ] :=
    pow_eq_pow_iff_modEq.mp (Units.ext (by simpa using heq))
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  exact injOn_kroneckerCode hB hm₁ hm₂ hmod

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

private theorem ksCode_eq_weight {n : ℕ} (B q : ℕ) (m : Fin n →₀ ℕ) :
    ksCode B q m = Finsupp.weight (ksWeight B q) m := by
  simp [ksCode, ksWeight, Finsupp.weight_apply, Finsupp.sum_fintype]

private theorem ksCode_modEq_kroneckerCode {n B q : ℕ} (m : Fin n →₀ ℕ) :
    ksCode B q m ≡ kroneckerCode B m [MOD q] := by
  simp only [Nat.ModEq, ksCode, kroneckerCode, ksWeight, Finset.sum_nat_mod, Nat.mul_mod,
    Nat.mod_mod]

theorem card_ksPrimePool_gt (n d s : ℕ) :
    ksBadPrimeBudget n d s < (ksPrimePool n d s).card := by
  have h := Nat.le_card_primesLE_mul_log (ksBadPrimeBudget n d s + 1)
  change _ ≤ (ksPrimePool n d s).card at h
  omega

theorem natDegree_ksUnivarSubst_le {R : Type*} [CommSemiring R] {n B q d : ℕ} (hq : 1 ≤ q)
    {f : MvPolynomial (Fin n) R} (hf : f.totalDegree ≤ d) :
    (ksUnivarSubst B q f).natDegree ≤ d * (q - 1) := by
  refine (MvPolynomial.natDegree_aeval_le_mul (k := q - 1) (fun i => ?_) f).trans (by gcongr)
  have hlt : (B ^ i.val) % q < q := Nat.mod_lt _ hq
  dsimp only [ksWeight]
  nat_degree

theorem natDegree_probeUnivarSubst_le {R : Type*} [CommSemiring R] {n d B q : ℕ} (hq : 1 ≤ q)
    (k : Fin n) {f : MvPolynomial (Fin n) R} (hf : f.totalDegree ≤ d) :
    (probeUnivarSubst d B q k f).natDegree ≤ d * ((d + 1) * (q - 1) + 1) := by
  refine (MvPolynomial.natDegree_aeval_le_mul (k := (d + 1) * (q - 1) + 1) (fun i => ?_) f).trans
    (by gcongr)
  refine (Polynomial.natDegree_X_pow_le _).trans ?_
  have hlt : ksWeight B q i ≤ q - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hq)
  dsimp only [probeWeight]
  split_ifs
  · gcongr
  · exact (Nat.add_zero _).le.trans ((Nat.mul_le_mul_left _ hlt).trans (Nat.le_succ _))

private theorem card_strictPairs_le_choose_two (S : Finset ℕ) :
    ((S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 < ab.2)).card ≤ S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun ab : ℕ × ℕ => ({ab.1, ab.2} : Finset ℕ)) ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.card_pair (Nat.ne_of_lt hab.2),
      and_true]
    exact Finset.insert_subset_iff.mpr ⟨hab.1.1, Finset.singleton_subset_iff.mpr hab.1.2⟩
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
    have hmem := fun x => Finset.ext_iff.mp heq x
    have ha₁ := (hmem a₁).mp (Finset.mem_insert_self _ _)
    have hb₁ := (hmem b₁).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
    exact Prod.ext (by omega) (by omega)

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
  refine Finset.card_biUnion_le.trans <| (Finset.sum_le_card_nsmul _ _ _ fun ab hab => ?_).trans
    (by simpa [ksBadPrimeBudget] using Nat.mul_le_mul_right _ hpairs_card)
  rw [Finset.mem_filter, Finset.mem_product] at hab
  have hb_lt : ab.2 < (d + 1) ^ n := hC_lt ab.2 hab.1.2
  have hpow_le : (d + 1) ^ n ≤ 2 ^ (n * (Nat.log 2 (d + 1) + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two (d + 1)).le n
  exact card_primeFactors_lt_of_lt_two_pow (by omega) (by omega)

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
  have hC_card : C_codes.card ≤ s := Finset.card_image_le.trans hsp
  have hC_lt : ∀ c ∈ C_codes, c < (d + 1) ^ n := by
    rintro _ hc
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
    exact kroneckerCode_lt_pow (hsupp_lt m hm)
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
  by_contra hne
  have hcode_ne : kroneckerCode (d + 1) m₁ ≠ kroneckerCode (d + 1) m₂ := fun hc =>
    hne (injOn_kroneckerCode (Nat.succ_pos d) (hsupp_lt m₁ hm₁) (hsupp_lt m₂ hm₂) hc)
  wlog hlt : kroneckerCode (d + 1) m₁ < kroneckerCode (d + 1) m₂ generalizing m₁ m₂
  · exact this m₂ hm₂ m₁ hm₁ heq.symm (Ne.symm hne) (Ne.symm hcode_ne) (by omega)
  have hmod : kroneckerCode (d + 1) m₁ ≡ kroneckerCode (d + 1) m₂ [MOD q] :=
    (ksCode_modEq_kroneckerCode m₁).symm.trans (heq ▸ ksCode_modEq_kroneckerCode m₂)
  have hdvd : q ∣ kroneckerCode (d + 1) m₂ - kroneckerCode (d + 1) m₁ :=
    (Nat.modEq_iff_dvd' hlt.le).mp hmod
  exact hq_mem.2 (Finset.mem_biUnion.mpr
    ⟨(kroneckerCode (d + 1) m₁, kroneckerCode (d + 1) m₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hm₁, Finset.mem_image_of_mem _ hm₂⟩, hlt⟩,
      Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, by omega⟩⟩)

theorem coeff_ksUnivarSubst_eq_of_injOn {R : Type*} [CommSemiring R] {n B q : ℕ}
    {f : MvPolynomial (Fin n) R}
    (hinj : Set.InjOn (ksCode (n := n) B q) (f.support : Set (Fin n →₀ ℕ)))
    {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    (ksUnivarSubst B q f).coeff (ksCode B q m) = f.coeff m := by
  rw [ksUnivarSubst, ksCode_eq_weight]
  exact coeff_aeval_X_pow_of_injOn
    (fun m₁ hm₁ m₂ hm₂ heq => hinj hm₁ hm₂ (by rwa [ksCode_eq_weight, ksCode_eq_weight]))
    subset_rfl hm

theorem card_support_ksUnivarSubst_eq_of_injOn {R : Type*} [CommSemiring R] {n B q : ℕ}
    {f : MvPolynomial (Fin n) R}
    (hinj : Set.InjOn (ksCode (n := n) B q) (f.support : Set (Fin n →₀ ℕ))) :
    (ksUnivarSubst B q f).support.card = f.support.card := by
  have hinj' : Set.InjOn (Finsupp.weight (ksWeight B q)) (f.support : Set (Fin n →₀ ℕ)) :=
    fun m₁ hm₁ m₂ hm₂ heq => hinj hm₁ hm₂ (by rwa [ksCode_eq_weight, ksCode_eq_weight])
  rw [ksUnivarSubst, support_aeval_X_pow_of_injOn hinj', Finset.card_image_of_injOn hinj']

private theorem weight_probeWeight_eq {n d B q : ℕ} (k : Fin n) (m : Fin n →₀ ℕ) :
    Finsupp.weight (probeWeight d (ksWeight B q) k) m = (d + 1) * ksCode B q m + m k := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, probeWeight, ksCode, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

private theorem find_range_getD_eq_of_unique {d a : ℕ} (ha : a < d + 1) {p : ℕ → Bool}
    (hpa : p a = true) (huniq : ∀ r < d + 1, p r = true → r = a) :
    ((List.range (d + 1)).find? p).getD 0 = a := by
  cases h : (List.range (d + 1)).find? p with
  | none => exact absurd hpa (List.find?_eq_none.mp h a (List.mem_range.mpr ha))
  | some r => exact huniq r (List.mem_range.mp (List.mem_of_find?_eq_some h)) (List.find?_some h)

private theorem ksCode_le_of_mem_support {R : Type*} [CommSemiring R] {n d q : ℕ} (hq : 1 ≤ q)
    {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d) {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    ksCode (d + 1) q m ≤ d * (q - 1) := by
  calc ksCode (d + 1) q m
      ≤ ∑ i : Fin n, m i * (q - 1) := by
        unfold ksCode ksWeight
        gcongr with i
        exact Nat.le_sub_one_of_lt (Nat.mod_lt _ hq)
    _ = (m.sum fun _ k => k) * (q - 1) := by
        rw [← Finset.sum_mul, Finsupp.sum_fintype _ _ fun _ => rfl]
    _ ≤ d * (q - 1) := by
        gcongr
        exact (MvPolynomial.le_totalDegree hm).trans hdeg

open scoped Classical in
private theorem filter_coeff_ksUnivarSubst_eq_image {R : Type*} [CommSemiring R]
    {n d q : ℕ} (hq : 1 ≤ q) {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d)
    (hinj : Set.InjOn (ksCode (n := n) (d + 1) q) (f.support : Set (Fin n →₀ ℕ))) :
    (Finset.range (d * (q - 1) + 1)).filter (fun u => (ksUnivarSubst (d + 1) q f).coeff u ≠ 0) =
      f.support.image (ksCode (d + 1) q) := by
  have hinj' : Set.InjOn (Finsupp.weight (ksWeight (d + 1) q)) (f.support : Set (Fin n →₀ ℕ)) :=
    fun m₁ hm₁ m₂ hm₂ heq => hinj hm₁ hm₂ (by rwa [ksCode_eq_weight, ksCode_eq_weight])
  have hsupp : (ksUnivarSubst (d + 1) q f).support = f.support.image (ksCode (d + 1) q) := by
    rw [ksUnivarSubst, support_aeval_X_pow_of_injOn hinj']
    exact Finset.image_congr fun m _ => (ksCode_eq_weight (d + 1) q m).symm
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, ← Polynomial.mem_support_iff, hsupp,
    and_iff_right_iff_imp, Finset.mem_image]
  rintro ⟨m, hm, rfl⟩
  exact Nat.lt_succ_of_le (ksCode_le_of_mem_support hq hdeg hm)

private theorem coeff_probeUnivarSubst_eq {R : Type*} [CommSemiring R] {n d q : ℕ}
    {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d)
    (hinj : Set.InjOn (ksCode (n := n) (d + 1) q) (f.support : Set (Fin n →₀ ℕ)))
    (k : Fin n) {m : Fin n →₀ ℕ} (hm : m ∈ f.support) {r : ℕ} (hr : r < d + 1) :
    (probeUnivarSubst d (d + 1) q k f).coeff ((d + 1) * ksCode (d + 1) q m + r) =
      if r = m k then f.coeff m else 0 := by
  classical
  have hdeg_lt : ∀ m' ∈ f.support, m' k < d + 1 := fun m' hm' =>
    Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf k hm').trans
      ((MvPolynomial.degreeOf_le_totalDegree f k).trans hdeg))
  have hunique {m' : Fin n →₀ ℕ} (hm' : m' ∈ f.support)
      (hw : Finsupp.weight (probeWeight d (ksWeight (d + 1) q) k) m' =
        (d + 1) * ksCode (d + 1) q m + r) : m' = m := by
    rw [weight_probeWeight_eq] at hw
    have hdiv := congrArg (· / (d + 1)) hw
    rw [Nat.mul_add_div (Nat.succ_pos d), Nat.mul_add_div (Nat.succ_pos d),
      Nat.div_eq_of_lt (hdeg_lt m' hm'), Nat.div_eq_of_lt hr, add_zero, add_zero] at hdiv
    exact hinj hm' hm hdiv
  rw [probeUnivarSubst, coeff_aeval_X_pow]
  split_ifs with hrm
  · subst hrm
    refine Finset.sum_eq_single_of_mem m
      (Finset.mem_filter.mpr ⟨hm, weight_probeWeight_eq k m⟩) fun m' hm' hne => ?_
    exact absurd (hunique (Finset.mem_filter.mp hm').1 (Finset.mem_filter.mp hm').2) hne
  · refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [Finset.mem_filter] at hm'
    obtain rfl : m' = m := hunique hm'.1 hm'.2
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
    exact htr (ite_eq_right hne)

/-- **Exact coordinate-probing multivariate recovery (all characteristics):** at any modulus `q ≥ 1`
separating `f.support`, `reconstructFromProbedPolys` recovers `f` identically from the `n + 1`
compressed univariate polynomials over any commutative semiring `R` ([KlivansSpielman2001]). -/
theorem reconstructFromProbedPolys_eq_self {R : Type*} [CommSemiring R]
    {n d q : ℕ} (hq : 1 ≤ q) {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d)
    (hinj : Set.InjOn (ksCode (n := n) (d + 1) q) (f.support : Set (Fin n →₀ ℕ))) :
    reconstructFromProbedPolys d q (ksUnivarSubst (d + 1) q f)
      (fun k => probeUnivarSubst d (d + 1) q k f) = f := by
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
private noncomputable def blackBoxCandidateAt {K L : Type*} [CommSemiring K] [Field L]
    [Algebra K L] (n d q : ℕ) (v : ℕ → L) (oracle : (Fin n → L) → L) : MvPolynomial (Fin n) K :=
  letI : Nonempty K := ⟨0⟩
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
noncomputable def blackBoxSparseInterpolate {K L : Type*} [CommSemiring K] [Field L]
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
  exact Nat.mul_le_mul (Nat.add_le_add_right hbad 2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega))) 4)

theorem card_sparsePitQuerySet_le {L : Type*} [Monoid L] [DecidableEq L] (n d s : ℕ)
    (v : ℕ → L) :
    (sparsePitQuerySet n d s v).card ≤
      ksPrimeUpperBound n d s * (d * ksPrimeUpperBound n d s + 1) := by
  refine Finset.card_biUnion_le.trans <| (Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_).trans
    (by simpa only [smul_eq_mul, ksPrimePool] using Nat.mul_le_mul_right _ (Nat.card_primesLE_le _))
  have hq_le : q ≤ ksPrimeUpperBound n d s := (Nat.mem_primesLE.mp hq).1
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_range]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left d (by omega)) 1

theorem card_sparseInterpQuerySet_le {L : Type*} [Monoid L] [DecidableEq L] (n d s : ℕ)
    (v : ℕ → L) :
    (sparseInterpQuerySet n d s v).card ≤ sparseInterpQueryBound n d s := by
  set M := ksPrimeUpperBound n d (2 * s)
  set N := sparseInterpNodeBound n d s
  have hpit : (sparsePitQuerySet n d (2 * s) v).card ≤ M * N := by
    refine (card_sparsePitQuerySet_le n d (2 * s) v).trans (Nat.mul_le_mul_left M ?_)
    have hM1 : M ≤ (d + 1) * M + 1 :=
      (Nat.le_mul_of_pos_left M (Nat.succ_pos d)).trans (Nat.le_succ _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left d hM1) 1
  have hq_le_M : ksPrimeUpperBound n d s ≤ M := ksPrimeUpperBound_mono_s n d (by omega)
  have hprobe :
      ((ksPrimePool n d s).biUnion fun q =>
        Finset.univ.biUnion fun k : Fin n =>
          (Finset.range (d * ((d + 1) * (q - 1) + 1) + 1)).image fun j =>
            sparseProbePoint d q k (v j)).card ≤ M * (n * N) := by
    refine Finset.card_biUnion_le.trans <|
      (Finset.sum_le_card_nsmul _ _ (n * N) fun q hq => ?_).trans
      (by simpa only [smul_eq_mul, ksPrimePool] using
        Nat.mul_le_mul_right _ ((Nat.card_primesLE_le _).trans hq_le_M))
    have hq_le : q ≤ M := (Nat.mem_primesLE.mp hq).1.trans hq_le_M
    refine Finset.card_biUnion_le.trans <|
      (Finset.sum_le_card_nsmul _ _ N fun k _ => ?_).trans (by simp)
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left d
      (Nat.add_le_add_right (Nat.mul_le_mul_left (d + 1) (by omega)) 1)) 1
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add hpit hprobe).trans_eq ?_)
  dsimp only [sparseInterpQueryBound]
  ring

private theorem ksPrimeUpperBound_le_poly (n d s : ℕ) :
    ksPrimeUpperBound n d (2 * s) ≤ 16 * (n + 1) ^ 2 * (d + 1) ^ 2 * (s + 1) ^ 4 := by
  have hchoose : (2 * s).choose 2 ≤ 2 * s ^ 2 := by
    rw [Nat.choose_two_right]
    refine Nat.div_le_of_le_mul ?_
    have hmul : 2 * s * (2 * s - 1) ≤ 2 * s * (2 * s) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact hmul.trans_eq (by ring)
  have hlog_d : Nat.log 2 (d + 1) + 1 ≤ d + 1 := by
    cases d
    · decide
    · exact Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega))
  set w2 := ksBadPrimeBudget n d (2 * s) + 2
  have hw2_le : w2 ≤ 2 * (n + 1) * (d + 1) * (s + 1) ^ 2 := by
    have hbad : ksBadPrimeBudget n d (2 * s) ≤ 2 * s ^ 2 * (n * (d + 1)) :=
      Nat.mul_le_mul hchoose (Nat.mul_le_mul_left n hlog_d)
    have h2 : 2 * (n + 1) * (d + 1) * (s + 1) ^ 2 =
        2 * s ^ 2 * (n * (d + 1)) + 2 * (d + 1) * (2 * n * s + n + s ^ 2 + 2 * s + 1) := by
      ring
    have h3 : 2 ≤ 2 * (d + 1) * (2 * n * s + n + s ^ 2 + 2 * s + 1) :=
      (by omega : 2 ≤ 2 * (d + 1)).trans (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [w2]
    omega
  have hlog_w2 : Nat.log 2 w2 < w2 := Nat.log_lt_self 2 (by omega)
  have hM_w2 : ksPrimeUpperBound n d (2 * s) ≤ 4 * w2 ^ 2 :=
    (Nat.mul_le_mul_left w2 (by omega : 2 * Nat.log 2 w2 + 4 ≤ 4 * w2)).trans_eq (by ring)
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
  have hM_pos : 1 ≤ M := Nat.mul_pos (by omega) (by omega)
  have hM_le : M ≤ 16 * (n + 1) ^ 2 * (d + 1) ^ 2 * (s + 1) ^ 4 := ksPrimeUpperBound_le_poly n d s
  have hN_M : sparseInterpNodeBound n d s ≤ (d + 1) ^ 2 * M := by
    have h1 : d + 1 ≤ (d + 1) * M := Nat.le_mul_of_pos_right _ hM_pos
    have h2 : (d + 1) ^ 2 * M = d * ((d + 1) * M) + (d + 1) * M := by ring
    change d * ((d + 1) * M + 1) + 1 ≤ (d + 1) ^ 2 * M
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc sparseInterpQueryBound n d s
      = M * (n + 1) * sparseInterpNodeBound n d s := rfl
    _ ≤ M * (n + 1) * ((d + 1) ^ 2 * M) := Nat.mul_le_mul_left _ hN_M
    _ ≤ (16 * (n + 1) ^ 2 * (d + 1) ^ 2 * (s + 1) ^ 4) * (n + 1) *
          ((d + 1) ^ 2 * (16 * (n + 1) ^ 2 * (d + 1) ^ 2 * (s + 1) ^ 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hM_le) (Nat.mul_le_mul_left _ hM_le)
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

private theorem degree_ksUnivarSubst_lt_card_range {R : Type*} [CommSemiring R] {n d q : ℕ}
    (hq : 1 ≤ q) {f : MvPolynomial (Fin n) R} (hdeg : f.totalDegree ≤ d) :
    (ksUnivarSubst (d + 1) q f).degree <
      ((Finset.range (d * (q - 1) + 1)).card : WithBot ℕ) := by
  have _ := natDegree_ksUnivarSubst_le (B := d + 1) hq hdeg
  nat_degree

/-- **Algebra-extension deterministic sparse PIT equivalence:** over any commutative ring `K` and
integral domain `K`-algebra `L` with injective structure map (`[FaithfulSMul K L]`, automatic when
`K` is a field or `L = K`) and `d * ksPrimeUpperBound n d s + 1` distinct scalars, an `s`-sparse
polynomial `f` of degree at most `d` vanishes on `sparsePitQuerySet n d s v` if and only if
`f = 0` ([KlivansSpielman2001]). -/
theorem aeval_eq_zero_on_sparsePitQuerySet_iff {K L : Type*} [CommRing K] [CommRing L] [IsDomain L]
    [Algebra K L] [FaithfulSMul K L] [DecidableEq L] {n d s : ℕ} {v : ℕ → L}
    (hv : Set.InjOn v (Finset.range (d * ksPrimeUpperBound n d s + 1)))
    {f : MvPolynomial (Fin n) K} (hdeg : f.totalDegree ≤ d) (hsp : f.support.card ≤ s) :
    (∀ x ∈ sparsePitQuerySet n d s v, MvPolynomial.aeval x f = 0) ↔ f = 0 := by
  classical
  refine ⟨fun hall => by_contra fun hf0 => ?_, fun h0 _ _ => by simp [h0]⟩
  set fL : MvPolynomial (Fin n) L := MvPolynomial.map (algebraMap K L) f
  have hfL_ne : fL ≠ 0 := fun h0 => hf0 <|
    MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective K L) (by simpa [fL] using h0)
  have hfL_deg : fL.totalDegree ≤ d :=
    (MvPolynomial.totalDegree_map_le (algebraMap K L) f).trans hdeg
  have hfL_sp : fL.support.card ≤ s :=
    (Finset.card_le_card (MvPolynomial.support_map_subset (algebraMap K L) f)).trans hsp
  obtain ⟨q, hq_mem, hq_prime, hinj⟩ := exists_prime_mem_ksPrimePool_injOn hfL_deg hfL_sp
  have hP_ne : ksUnivarSubst (d + 1) q fL ≠ 0 := by
    intro h0
    have hcard0 : (ksUnivarSubst (d + 1) q fL).support.card = 0 := by simp [h0]
    rw [card_support_ksUnivarSubst_eq_of_injOn hinj, Finset.card_eq_zero,
      MvPolynomial.support_eq_empty] at hcard0
    exact hfL_ne hcard0
  have hq_le : q ≤ ksPrimeUpperBound n d s := (Nat.mem_primesLE.mp hq_mem).1
  have hsub : (Finset.range (d * (q - 1) + 1) : Set ℕ) ⊆
      Finset.range (d * ksPrimeUpperBound n d s + 1) :=
    Finset.coe_subset.mpr (Finset.range_mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left d (by omega)) 1))
  refine hP_ne (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
    (Finset.range (d * (q - 1) + 1)) (hv.mono hsub)
    (degree_ksUnivarSubst_lt_card_range hq_prime.one_le hfL_deg) fun j hj => ?_)
  rw [ksUnivarSubst, ← aeval_pow_eq_eval_map]
  exact hall _ (Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_image_of_mem _ hj⟩)

/-- **All-characteristic deterministic sparse PIT hitting set (`L = K`):** over any integral
domain `K` with `d * ksPrimeUpperBound n d s + 1` distinct evaluation scalars,
`sparsePitQuerySet n d s v` hits every nonzero `n`-variate, degree-`≤ d`, `s`-sparse polynomial
([KlivansSpielman2001]). -/
theorem isHittingSet_sparsePitQuerySet {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (n d s : ℕ) {v : ℕ → K}
    (hv : Set.InjOn v (Finset.range (d * ksPrimeUpperBound n d s + 1))) :
    IsHittingSet (sparsePitQuerySet n d s v)
      {f : MvPolynomial (Fin n) K | f.totalDegree ≤ d ∧ f.support.card ≤ s} := by
  rintro f ⟨hdeg, hsp⟩ hf0
  by_contra hnone
  push Not at hnone
  exact hf0 ((aeval_eq_zero_on_sparsePitQuerySet_iff (K := K) (L := K) hv hdeg hsp).mp
    (by simpa only [MvPolynomial.aeval_eq_eval] using hnone))

private theorem blackBoxCandidateAt_congr {K L : Type*} [CommSemiring K] [Field L] [Algebra K L]
    [DecidableEq L] {n d s q : ℕ} (hq : q ∈ ksPrimePool n d s) (v : ℕ → L)
    {oracle₁ oracle₂ : (Fin n → L) → L}
    (h : ∀ x ∈ sparseInterpQuerySet n d s v, oracle₁ x = oracle₂ x) :
    blackBoxCandidateAt (K := K) n d q v oracle₁ =
      blackBoxCandidateAt (K := K) n d q v oracle₂ := by
  have hq2 : q ∈ ksPrimePool n d (2 * s) :=
    Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hq).1.trans (ksPrimeUpperBound_mono_s n d (by omega)),
      (Nat.mem_primesLE.mp hq).2⟩
  have hbase :
      Lagrange.interpolate (Finset.range (d * (q - 1) + 1)) v
        (fun j => oracle₁ (sparsePitPoint d q (v j))) =
      Lagrange.interpolate (Finset.range (d * (q - 1) + 1)) v
        (fun j => oracle₂ (sparsePitPoint d q (v j))) := by
    simp only [Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨q, hq2, Finset.mem_image_of_mem _ hj⟩))]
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
    rw [h _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨q, hq, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ hj⟩⟩))]
  dsimp only [blackBoxCandidateAt]
  rw [hbase, hprobe]

/-- **Query-set locality certificate:** `blackBoxSparseInterpolate` depends on `oracle` exclusively
through its values at the `≤ sparseInterpQueryBound n d s` points of `sparseInterpQuerySet n d s v`.
-/
theorem blackBoxSparseInterpolate_congr {K L : Type*} [CommSemiring K] [Field L] [Algebra K L]
    [DecidableEq L] (n d s : ℕ) (v : ℕ → L) {oracle₁ oracle₂ : (Fin n → L) → L}
    (h : ∀ x ∈ sparseInterpQuerySet n d s v, oracle₁ x = oracle₂ x) :
    blackBoxSparseInterpolate (K := K) n d s v oracle₁ =
      blackBoxSparseInterpolate (K := K) n d s v oracle₂ := by
  dsimp only [blackBoxSparseInterpolate]
  set primes := (List.range (ksPrimeUpperBound n d s + 1)).filter Nat.Prime
  have hmem_pool : ∀ q ∈ primes, q ∈ ksPrimePool n d s := fun q hq => by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    exact Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp hq.1, hq.2⟩
  have hfilt : ∀ g : MvPolynomial (Fin n) K,
      ((sparsePitQuerySet n d (2 * s) v).filter fun x => MvPolynomial.aeval x g ≠ oracle₁ x) =
      ((sparsePitQuerySet n d (2 * s) v).filter fun x => MvPolynomial.aeval x g ≠ oracle₂ x) :=
    fun g => Finset.filter_congr fun x hx => by rw [h x (Finset.mem_union_left _ hx)]
  rw [List.find?_congr (l := primes) rfl (p₂ := fun q =>
      decide ((blackBoxCandidateAt (K := K) n d q v oracle₂).totalDegree ≤ d) &&
      decide ((blackBoxCandidateAt (K := K) n d q v oracle₂).support.card ≤ s) &&
      decide (((sparsePitQuerySet n d (2 * s) v).filter
        fun x => MvPolynomial.aeval x (blackBoxCandidateAt (K := K) n d q v oracle₂) ≠ oracle₂ x) =
        ∅)) fun q hq => by
    rw [blackBoxCandidateAt_congr (hmem_pool q hq) v h, hfilt]]
  cases hopt : primes.find? _ with
  | none => rfl
  | some q => exact blackBoxCandidateAt_congr (hmem_pool q (List.mem_of_find?_eq_some hopt)) v h

private theorem range_pit_subset_nodeBound (n d s : ℕ) :
    (Finset.range (d * ksPrimeUpperBound n d (2 * s) + 1) : Set ℕ) ⊆
      Finset.range (sparseInterpNodeBound n d s) :=
  Finset.coe_subset.mpr (Finset.range_mono (Nat.add_le_add_right (Nat.mul_le_mul_left d
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans (Nat.le_succ _))) 1))

private theorem range_curve_subsets_nodeBound {n d s q : ℕ}
    (hq : q ≤ ksPrimeUpperBound n d (2 * s)) :
    Finset.range (d * (q - 1) + 1) ⊆ Finset.range (sparseInterpNodeBound n d s) ∧
      Finset.range (d * ((d + 1) * (q - 1) + 1) + 1) ⊆
        Finset.range (sparseInterpNodeBound n d s) := by
  have hqm : q - 1 ≤ ksPrimeUpperBound n d (2 * s) := by omega
  refine ⟨Finset.range_mono (Nat.add_le_add_right (Nat.mul_le_mul_left d
    (hqm.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans (Nat.le_succ _)))) 1),
    Finset.range_mono (Nat.add_le_add_right (Nat.mul_le_mul_left d
      (Nat.add_le_add_right (Nat.mul_le_mul_left (d + 1) hqm) 1)) 1)⟩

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
    simp_rw [show ∀ j, MvPolynomial.aeval (sparsePitPoint d q₀ (v j)) f =
      (ksUnivarSubst (d + 1) q₀ f_L).eval (v j) from fun j => aeval_pow_eq_eval_map _ _ f]
    exact (Lagrange.eq_interpolate (hv.mono hsub_base)
      (degree_ksUnivarSubst_lt_card_range hq₀_pos hf_Ldeg)).symm
  have hprobe_eq :
      (fun k : Fin n =>
        Lagrange.interpolate (Finset.range (d * ((d + 1) * (q₀ - 1) + 1) + 1)) v
          (fun j => MvPolynomial.aeval (sparseProbePoint d q₀ k (v j)) f)) =
      (fun k : Fin n => probeUnivarSubst d (d + 1) q₀ k f_L) := by
    funext k
    have _ := natDegree_probeUnivarSubst_le (B := d + 1) hq₀_pos k hf_Ldeg
    simp_rw [show ∀ j, MvPolynomial.aeval (sparseProbePoint d q₀ k (v j)) f =
      (probeUnivarSubst d (d + 1) q₀ k f_L).eval (v j) from fun j => aeval_pow_eq_eval_map _ _ f]
    exact (Lagrange.eq_interpolate (hv.mono hsub_probe) (by nat_degree)).symm
  dsimp only [blackBoxCandidateAt]
  rw [hbase_eq, hprobe_eq, reconstructFromProbedPolys_eq_self hq₀_pos hf_Ldeg hinj₀,
    MvPolynomial.support_map_of_injective f (RingHom.injective (algebraMap K L))]
  have hinv := Function.leftInverse_invFun (RingHom.injective (algebraMap K L))
  refine (Finset.sum_congr rfl fun m _ => ?_).trans (MvPolynomial.support_sum_monomial_coeff f)
  rw [MvPolynomial.coeff_map, hinv]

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
  dsimp only [blackBoxSparseInterpolate]
  cases hfind : ((List.range (ksPrimeUpperBound n d s + 1)).filter Nat.Prime).find? _ with
  | none =>
    have hq₀_primes : q₀ ∈ (List.range (ksPrimeUpperBound n d s + 1)).filter Nat.Prime :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hq₀_pool).1),
        decide_eq_true hq₀_prime⟩
    have hf_none := List.find?_eq_none.mp hfind q₀ hq₀_primes
    simp [hcand_q₀, hdeg, hsp, oracle] at hf_none
  | some q =>
    have hvq := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.filter_eq_empty_iff] at hvq
    set g := blackBoxCandidateAt (K := K) n d q v oracle
    have hg_deg : (g - f).totalDegree ≤ d := MvPolynomial.totalDegree_sub_le hvq.1.1 hdeg
    have hsub_supp : (g - f).support ⊆ g.support ∪ f.support := Finsupp.support_sub
    have hg_card : g.support.card ≤ s := hvq.1.2
    have hg_sp : (g - f).support.card ≤ 2 * s := by finset_card
    refine sub_eq_zero.mp ((aeval_eq_zero_on_sparsePitQuerySet_iff
      (hv.mono (range_pit_subset_nodeBound n d s)) hg_deg hg_sp).mp fun x hx => ?_)
    have heqx : MvPolynomial.aeval x g = oracle x := by_contra fun hne => hvq.2 hx hne
    rw [map_sub, heqx, sub_self]

/-- **Characteristic-zero ground-field specialization (e.g. `ℚ`):** natural-number nodes
`j ↦ (j : K)` give unconditional exact black-box `s`-sparse interpolation directly in `K ^ n`. -/
theorem blackBoxSparseInterpolate_charZero_eq_self {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {n d s : ℕ} {f : MvPolynomial (Fin n) K}
    (hdeg : f.totalDegree ≤ d) (hsp : f.support.card ≤ s) :
    blackBoxSparseInterpolate (K := K) (L := K) n d s (Nat.cast : ℕ → K)
      (fun x => MvPolynomial.eval x f) = f := by
  simpa only [← MvPolynomial.aeval_eq_eval] using
    blackBoxSparseInterpolate_eq_self Nat.cast_injective.injOn hdeg hsp

/-- **Polynomial-prime `ZMod p` ground-field specialization:** whenever
`sparseInterpNodeBound n d s ≤ p`, natural-number residues `j ↦ (j : ZMod p)` give unconditional
exact black-box `s`-sparse interpolation directly inside `(ZMod p) ^ n` with zero field extension.
-/
theorem blackBoxSparseInterpolate_zmod_largePrime_eq_self {p n d s : ℕ} [Fact p.Prime]
    (hp : sparseInterpNodeBound n d s ≤ p) {f : MvPolynomial (Fin n) (ZMod p)}
    (hdeg : f.totalDegree ≤ d) (hsp : f.support.card ≤ s) :
    blackBoxSparseInterpolate (K := ZMod p) (L := ZMod p) n d s (Nat.cast : ℕ → ZMod p)
      (fun x => MvPolynomial.eval x f) = f := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range (sparseInterpNodeBound n d s)) := by
    intro a ha b hb hab
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp ha).trans_le hp),
      ZMod.val_natCast_of_lt ((Finset.mem_range.mp hb).trans_le hp)] at hval
  simpa only [← MvPolynomial.aeval_eq_eval] using blackBoxSparseInterpolate_eq_self hinj hdeg hsp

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
  have hlt : sparseInterpNodeBound n d s < Fintype.card L := by
    rw [← Nat.card_eq_fintype_card]
    dsimp only [L]
    rw [GaloisField.card p (sparseInterpExtDeg p n d s) (Nat.succ_ne_zero _), sparseInterpExtDeg]
    exact Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _
  let eL : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let v : ℕ → L := fun j => if h : j < Fintype.card L then eL ⟨j, h⟩ else 0
  have hv : Set.InjOn v (Finset.range (sparseInterpNodeBound n d s)) := by
    intro a ha b hb hab
    have ha' : a < Fintype.card L := (Finset.mem_range.mp ha).trans hlt
    have hb' : b < Fintype.card L := (Finset.mem_range.mp hb).trans hlt
    simp only [v, ha', hb', ↓reduceDIte] at hab
    exact congrArg Fin.val (eL.injective hab)
  refine ⟨sparseInterpQuerySet n d s v, blackBoxSparseInterpolate (K := ZMod p) n d s v,
    card_sparseInterpQuerySet_le n d s v, fun _ _ ho => blackBoxSparseInterpolate_congr n d s v ho,
    fun f hdeg hsp => ?_⟩
  have hrec := blackBoxSparseInterpolate_eq_self (K := ZMod p) hv hdeg hsp
  refine ⟨hrec, fun m => by rw [hrec],
    ⟨fun hall => (aeval_eq_zero_on_sparsePitQuerySet_iff
      (hv.mono (range_pit_subset_nodeBound n d s))
      hdeg (by omega)).mp fun x hx => hall x (Finset.mem_union_left _ hx),
     fun h0 _ _ => by simp [h0]⟩⟩

end BlackBoxInterpolation

end Cslib.Circuits.Arithmetic.SparseAllCharInterp
