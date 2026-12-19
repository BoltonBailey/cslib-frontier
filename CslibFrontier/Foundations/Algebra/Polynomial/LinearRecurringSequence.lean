/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Algebra/LinearRecurrence.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Nat.Periodic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Minimal polynomials and linear complexity of sequences

A polynomial `p = ∑ cᵢ X ^ i` over a field `K` *annihilates* a sequence `u : ℕ → K` when
`∑ cᵢ u (n + i) = 0` for every `n`, that is, when `aeval shift p u = 0` for the shift operator
`Cslib.LinearRecurringSeq.shift`. For a monic `p` of degree `d` this is the linear recurrence
`u (n + d) = -∑_{i < d} cᵢ u (n + i)` of Mathlib's `LinearRecurrence` with characteristic
polynomial `p` (`LinearRecurrence.isSolution_iff_aeval_shift`); a polynomial `X ^ k * q`
annihilates the sequences that satisfy the recurrence of `q` from index `k` on. The annihilating
polynomials of `u` form an ideal of `K[X]` (the torsion ideal of `u` in the `K[X]`-module
`Module.AEval' shift`),
and its monic generator is the *minimal polynomial* `Cslib.LinearRecurringSeq.minpoly u`. Its
degree is the *linear complexity* `Cslib.LinearRecurringSeq.linearComplexity u`. A sequence with
no nonzero annihilating polynomial has minimal polynomial `0` and linear complexity `0`, a junk
value; over a finite field these are exactly the sequences that are not eventually periodic.

Lidl and Niederreiter [Lidl and Niederreiter, Ch. 8][LidlNiederreiter1997] define the minimal
polynomial of a linear recurring sequence as the monic characteristic polynomial of least degree
and show that it divides every characteristic polynomial (Theorem 8.42, p. 418); the divisibility
`Cslib.LinearRecurringSeq.minpoly_dvd_iff` is stated after that theorem, for every sequence and
every polynomial. They speak of the degree of the minimal
polynomial; the name *linear complexity* is the usual one for it in the theory of shift-register
sequences.

The linear complexity `L` measures how much of a sequence determines the rest: the sequence is
the output of a linear feedback shift register of length `L` started from its first `L` terms, so
the first `L` terms and the minimal polynomial determine every later term. If the minimal
polynomial is nonzero and of degree at most `k`, then the first `2k` terms determine the whole
sequence (`Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul`) and hence the minimal polynomial
itself, which the Berlekamp–Massey algorithm computes from them [Lidl and
Niederreiter, Ch. 8, §6, pp. 439–444][LidlNiederreiter1997]. Both statements are about the
first terms of the sequence, not any window of consecutive terms: the sequence `(1, 0, 0, ...)`
over `𝔽₂` has minimal polynomial `X` and the zero sequence has minimal polynomial `1`, both of
degree at most `1`, yet their terms at indices `1` and `2` agree. When the minimal polynomials
have nonzero constant term (over a finite field: when the sequences are purely periodic), any
`2k` consecutive terms do determine the sequence
(`Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul_add`), since the recurrence can then be run
backwards. The algorithm is in
`CslibFrontier.Foundations.Algebra.Polynomial.BerlekampMassey`
(`Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly`); in this file
`Cslib.LinearRecurringSeq.minpoly_eq_iff_hankel` checks a claimed minimal polynomial against the
Hankel matrix of the sequence instead. Finite prefixes are in
`CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringPrefix`.

## Main definitions

* `Cslib.LinearRecurringSeq.shift`: the shift operator `u ↦ (n ↦ u (n + 1))`.
* `Cslib.LinearRecurringSeq.annIdeal`: the ideal of polynomials that annihilate a sequence.
* `Cslib.LinearRecurringSeq.minpoly`: its monic generator, the minimal polynomial.
* `Cslib.LinearRecurringSeq.linearComplexity`: the degree of the minimal polynomial.
* `Cslib.LinearRecurringSeq.hankel`: the `d × d` Hankel matrix `(u (j + k))` of a sequence.
* `Cslib.LinearRecurringSeq.polyOrder`: the order of a polynomial (the multiplicative order of `X`
  modulo its `X`-free part, after
  [Lidl and Niederreiter, Definition 3.2, p. 84][LidlNiederreiter1997]).
* `Cslib.LinearRecurringSeq.leastPeriod`: the least period of ultimate periodicity of a sequence
  (`0` when not ultimately periodic).
* `Cslib.LinearRecurringSeq.preperiod`: the preperiod of ultimate periodicity of a sequence in `ℕ∞`
  (`⊤` when not ultimately periodic).

## Main results

* `Cslib.LinearRecurringSeq.minpoly_dvd_iff`: the minimal polynomial divides exactly the
  annihilating polynomials, after [Lidl and Niederreiter, Theorem 8.42][LidlNiederreiter1997].
* `Cslib.LinearRecurringSeq.minpoly_eq_of_irreducible`,
  `Cslib.LinearRecurringSeq.linearComplexity_mkSol_of_irreducible`: a nonzero sequence with an
  irreducible monic characteristic polynomial `p` has minimal polynomial `p`; a shift register
  with an irreducible characteristic polynomial of degree `n`, started from a nonzero state, has
  linear complexity `n`.
* `Cslib.LinearRecurringSeq.minpoly_add_dvd`, `Cslib.LinearRecurringSeq.linearComplexity_add_le`:
  the minimal polynomial of `u + v` divides every common multiple of those of `u` and `v`, so the
  linear complexity is subadditive (for nonzero minimal polynomials), a consequence of
  [Lidl and Niederreiter, Theorem 8.55][LidlNiederreiter1997].
* `Cslib.LinearRecurringSeq.minpoly_add_of_isCoprime`,
  `Cslib.LinearRecurringSeq.minpoly_sum_of_pairwise_isCoprime`: for pairwise coprime minimal
  polynomials the minimal polynomial of the sum is their product, after
  [Lidl and Niederreiter, Theorem 8.57][LidlNiederreiter1997]; the linear complexities also add
  (`Cslib.LinearRecurringSeq.linearComplexity_add_of_isCoprime`,
  `Cslib.LinearRecurringSeq.linearComplexity_sum_of_pairwise_isCoprime`).
* `Cslib.LinearRecurringSeq.minpoly_sum_of_irreducible`: a sum of nonzero sequences with
  pairwise distinct irreducible monic characteristic polynomials has their product as minimal
  polynomial, and its linear complexity is the sum of their degrees.
* `Cslib.LinearRecurringSeq.eq_of_forall_lt_linearComplexity_add`,
  `Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul`: two sequences with nonzero minimal
  polynomials that agree on their first `L₁ + L₂` terms are equal; so a sequence of linear
  complexity at most `k` is determined by its first `2k` terms (a step of
  [Lidl and Niederreiter, Ch. 8, §6][LidlNiederreiter1997], not a cited result).
* `Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul_add`,
  `Cslib.LinearRecurringSeq.eq_of_isSolution_of_forall_lt_two_mul_add`: when the minimal
  polynomials have nonzero constant term, any `2k` consecutive terms determine the sequence; an
  LFSR of length `L` with nonzero last tap is determined by any `2L` consecutive output terms.
* `Cslib.LinearRecurringSeq.minpoly_aeval_shift_dvd`,
  `LinearRecurrence.IsSolution.aeval_shift`, `LinearRecurrence.charPoly_coeff`: a linear function
  `aeval shift p u` of the state of an LFSR solves the same recurrence, so the previous result
  applies to it; the last tap is the constant term of the characteristic polynomial, up to sign.
* `Cslib.LinearRecurringSeq.minpoly_eq_iff_hankel`, `Cslib.LinearRecurringSeq.det_hankel_ne_zero`,
  `Cslib.LinearRecurringSeq.det_hankel_eq_zero`: a monic annihilating polynomial `m` of degree `d`
  is the minimal polynomial exactly when the `d × d` Hankel matrix has a left inverse; the Hankel
  matrix of size `r` has nonzero determinant at `r = L` (after
  [Lidl and Niederreiter, Theorem 8.51, pp. 422–423][LidlNiederreiter1997]) and zero determinant
  for every `r > L` (the forward direction of
  [Lidl and Niederreiter, Theorem 8.75, pp. 438–439][LidlNiederreiter1997]).
* `Cslib.LinearRecurringSeq.periodic_iff_aeval_shift`,
  `Cslib.LinearRecurringSeq.minpoly_ne_zero_of_periodic`: a sequence is `N`-periodic exactly when
  `X ^ N - 1` annihilates it, so a periodic sequence has a nonzero minimal polynomial.
* `Cslib.LinearRecurringSeq.leastPeriod_eq_polyOrder`,
  `Cslib.LinearRecurringSeq.preperiod_eq_trailingDegree_of_leastPeriod_pos`,
  `Cslib.LinearRecurringSeq.leastPeriod_pos_iff_minpoly_ne_zero`,
  `Cslib.LinearRecurringSeq.preperiod_eq_trailingDegree`: the ultimate least period of a sequence is
  the order of its minimal polynomial, after
  [Lidl and Niederreiter, Theorem 8.44][LidlNiederreiter1997]; its preperiod (in `ℕ∞`) equals the
  trailing degree of its minimal polynomial whenever it is ultimately periodic (and unconditionally
  over a finite field, where ultimate periodicity is equivalent to a nonzero minimal polynomial).
* `Cslib.LinearRecurringSeq.leastPeriod_add_of_isCoprime`,
  `Cslib.LinearRecurringSeq.leastPeriod_sum_of_pairwise_isCoprime`: for pairwise coprime minimal
  polynomials, the ultimate least period of a sum is the lcm of the summands' ultimate least
  periods, after [Lidl and Niederreiter, Theorem 8.59][LidlNiederreiter1997].
* `Cslib.LinearRecurringSeq.minimalPeriod_shift_eq_leastPeriod`,
  `Cslib.LinearRecurringSeq.minimalPeriod_shift_eq_orderOf`,
  `Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff`,
  `Cslib.LinearRecurringSeq.minimalPeriod_shift_add_of_isCoprime`,
  `Cslib.LinearRecurringSeq.minimalPeriod_shift_sum_of_pairwise_isCoprime`: purely periodic
  corollaries derived from the ultimate-periodicity theorems when the minimal polynomials have
  nonzero constant term.
* `Cslib.LinearRecurringSeq.aeval_shift_eq_zero_of_periodic`: on an `N`-periodic sequence, a
  polynomial that annihilates the first `N` windows annihilates the sequence.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed., Ch. 8.
-/

public section

namespace Cslib.LinearRecurringSeq

open Polynomial

variable {K : Type*} [Field K]

/-! ### The shift operator -/

/-- The shift operator `u ↦ (n ↦ u (n + 1))` on sequences. -/
noncomputable def shift : Module.End K (ℕ → K) := LinearMap.funLeft K K Nat.succ

/-- The `i`-th power of the shift drops the first `i` terms. -/
theorem shift_pow_apply (i : ℕ) (u : ℕ → K) (n : ℕ) : (shift ^ i) u n = u (n + i) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => rw [pow_succ, mul_apply_eq_comp, ih]; rfl

/-- **A polynomial in the shift**: term `n` of `aeval shift p u` is `∑ cᵢ u (n + i)`. -/
theorem aeval_shift_apply (p : K[X]) (u : ℕ → K) (n : ℕ) :
    aeval shift p u n = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (n + i) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, shift_pow_apply]

/-- **Mathlib's linear recurrences are annihilation by the characteristic polynomial**: `u`
solves the recurrence `E` exactly when `E.charPoly` annihilates it. -/
theorem _root_.LinearRecurrence.isSolution_iff_aeval_shift (E : LinearRecurrence K)
    (u : ℕ → K) : E.IsSolution u ↔ aeval shift E.charPoly u = 0 := by
  rw [funext_iff, LinearRecurrence.IsSolution]
  refine forall_congr' fun n => ?_
  simp only [LinearRecurrence.charPoly, map_sub, map_sum, aeval_monomial, LinearMap.sub_apply,
    LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, map_one,
    one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shift_pow_apply, Pi.zero_apply,
    sub_eq_zero]

/-- **The coefficients of the characteristic polynomial** below its degree are the negated
coefficients of the recurrence. In particular, for a recurrence of positive order the constant
term is `-E.coeffs 0`: it is nonzero exactly when the oldest term of the state enters the
feedback, the *last tap* of the shift register. -/
theorem _root_.LinearRecurrence.charPoly_coeff {R : Type*} [CommRing R] (E : LinearRecurrence R)
    (i : Fin E.order) : E.charPoly.coeff i = -E.coeffs i := by
  rw [LinearRecurrence.charPoly, coeff_sub, finsetSum_coeff, Finset.sum_eq_single i
    (fun j _ hj => coeff_monomial_of_ne _ fun h => hj (Fin.ext h.symm)) (by simp)]
  simp [coeff_monomial, i.isLt.ne']

/-! ### Annihilating ideal and minimal polynomial -/

/-- The ideal of polynomials that annihilate `u`: the torsion ideal of `u` in the
`K[X]`-module `Module.AEval' shift`, where `X` acts as the shift. -/
noncomputable def annIdeal (u : ℕ → K) : Ideal K[X] :=
  Ideal.torsionOf K[X] (Module.AEval' (shift (K := K))) (Module.AEval'.of shift u)

theorem mem_annIdeal {u : ℕ → K} {p : K[X]} : p ∈ annIdeal u ↔ aeval shift p u = 0 := by
  rw [annIdeal, Ideal.mem_torsionOf_iff, ← Module.AEval.of_aeval_smul,
    LinearEquiv.map_eq_zero_iff]
  rfl

/-- **The minimal polynomial** of a sequence: the monic generator of its annihilating ideal, or
`0` when only `0` annihilates it. -/
noncomputable def minpoly (u : ℕ → K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (annIdeal u)
  g * C g.leadingCoeff⁻¹

theorem span_minpoly (u : ℕ → K) : Ideal.span {minpoly u} = annIdeal u := by
  rw [minpoly]
  by_cases h : Submodule.IsPrincipal.generator (annIdeal u) = 0
  · rw [h, zero_mul, Set.singleton_zero, Ideal.span_zero, eq_comm]
    exact (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).2 h
  · rw [Ideal.span_singleton_mul_right_unit
      (isUnit_C.2 (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.2 h)))),
      Ideal.span_singleton_generator]

/-- **The minimal polynomial divides exactly the annihilating polynomials**, after
[Lidl and Niederreiter, Theorem 8.42, p. 418][LidlNiederreiter1997]. The source states this for a
homogeneous linear recurring sequence and its monic characteristic polynomials of positive
degree. Here it holds for every sequence and every polynomial: when no nonzero polynomial
annihilates `u`, `minpoly u = 0`, which divides only `0`. -/
theorem minpoly_dvd_iff {u : ℕ → K} {p : K[X]} : minpoly u ∣ p ↔ aeval shift p u = 0 := by
  rw [← Ideal.mem_span_singleton, span_minpoly, mem_annIdeal]

/-- The minimal polynomial annihilates the sequence. -/
theorem aeval_minpoly (u : ℕ → K) : aeval shift (minpoly u) u = 0 :=
  minpoly_dvd_iff.1 dvd_rfl

/-- A nonzero minimal polynomial is monic. -/
theorem monic_minpoly {u : ℕ → K} (h : minpoly u ≠ 0) : (minpoly u).Monic :=
  monic_mul_leadingCoeff_inv (mul_ne_zero_iff.1 h).1

/-- A sequence with a nonzero annihilating polynomial has a nonzero minimal polynomial. -/
theorem minpoly_ne_zero {u : ℕ → K} {p : K[X]} (hp : p ≠ 0) (h : aeval shift p u = 0) :
    minpoly u ≠ 0 := fun h0 => hp (zero_dvd_iff.1 (h0 ▸ minpoly_dvd_iff.2 h))

/-- The minimal polynomial is `1` exactly for the zero sequence. -/
theorem minpoly_eq_one_iff {u : ℕ → K} : minpoly u = 1 ↔ u = 0 := by
  constructor
  · intro h
    simpa [h] using aeval_minpoly u
  · rintro rfl
    exact eq_one_of_monic_natDegree_zero (monic_minpoly (minpoly_ne_zero one_ne_zero
      (map_zero _))) (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (minpoly_dvd_iff.2
        (map_zero _))))

/-- A monic annihilating polynomial that divides the minimal polynomial is the minimal
polynomial. -/
theorem minpoly_eq_of_dvd {u : ℕ → K} {m : K[X]} (hm : m.Monic) (hmu : aeval shift m u = 0)
    (hdvd : m ∣ minpoly u) : minpoly u = m :=
  eq_of_monic_of_associated (monic_minpoly (minpoly_ne_zero hm.ne_zero hmu)) hm
    (associated_of_dvd_dvd (minpoly_dvd_iff.2 hmu) hdvd)

/-- **The linear complexity** of a sequence: the degree of its minimal polynomial. It is `0`
for a sequence with no nonzero annihilating polynomial. -/
@[expose] noncomputable def linearComplexity (u : ℕ → K) : ℕ := (minpoly u).natDegree

/-! ### Irreducible characteristic polynomials -/

/-- **A nonzero sequence annihilated by an irreducible monic `p` has minimal polynomial `p`**,
since the minimal polynomial divides `p` (`Cslib.LinearRecurringSeq.minpoly_dvd_iff`) and is
not `1`. -/
theorem minpoly_eq_of_irreducible {u : ℕ → K} {p : K[X]} (hp : Irreducible p) (hpm : p.Monic)
    (hpu : aeval shift p u = 0) (hu : u ≠ 0) : minpoly u = p := by
  obtain ⟨r, hr⟩ := minpoly_dvd_iff.2 hpu
  have hm := monic_minpoly (minpoly_ne_zero hpm.ne_zero hpu)
  rcases hp.isUnit_or_isUnit hr with h | h
  · exact absurd (minpoly_eq_one_iff.1 ((hm.isUnit_iff).1 h)) hu
  · exact eq_of_monic_of_associated hm hpm ⟨h.unit, hr.symm⟩

/-- The shift register `E` started from the state `init` has minimal polynomial
`E.charPoly` when that polynomial is irreducible and the state is nonzero. -/
theorem minpoly_mkSol_of_irreducible (E : LinearRecurrence K) (hE : Irreducible E.charPoly)
    {init : Fin E.order → K} (hinit : init ≠ 0) : minpoly (E.mkSol init) = E.charPoly :=
  minpoly_eq_of_irreducible hE E.charPoly_monic
    ((E.isSolution_iff_aeval_shift _).1 (E.is_sol_mkSol init))
    fun h => hinit (funext fun i => by
      rw [← E.mkSol_eq_init init i, h, Pi.zero_apply, Pi.zero_apply])

/-- **A shift register with an irreducible characteristic polynomial, started from a nonzero
state, has linear complexity equal to its length** (the degree of the polynomial). -/
theorem linearComplexity_mkSol_of_irreducible (E : LinearRecurrence K)
    (hE : Irreducible E.charPoly) {init : Fin E.order → K} (hinit : init ≠ 0) :
    linearComplexity (E.mkSol init) = E.order := by
  rw [linearComplexity, minpoly_mkSol_of_irreducible E hE hinit,
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]

/-! ### Sums of sequences -/

/-- **The minimal polynomial of a sum divides every common multiple** of the minimal polynomials
of the summands, in particular their least common multiple; a consequence of
[Lidl and Niederreiter, Theorem 8.55, p. 425][LidlNiederreiter1997]. -/
theorem minpoly_add_dvd {u v : ℕ → K} {p : K[X]} (hu : minpoly u ∣ p) (hv : minpoly v ∣ p) :
    minpoly (u + v) ∣ p := by
  rw [minpoly_dvd_iff] at hu hv ⊢
  rw [map_add, hu, hv, add_zero]

/-- `minpoly (u + v) * minpoly v` annihilates `u = (u + v) - v`. -/
private theorem aeval_minpoly_add_mul_minpoly (u v : ℕ → K) :
    aeval shift (minpoly (u + v) * minpoly v) u = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, u = w - v := ⟨u + v, (add_sub_cancel_right u v).symm⟩
  rw [sub_add_cancel, map_sub, mul_comm, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    aeval_minpoly w, map_zero, zero_sub, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul,
    mul_apply_eq_comp, aeval_minpoly, map_zero, neg_zero]

/-- **Linear complexity is subadditive** for sequences with nonzero minimal polynomials. The
hypotheses keep out the junk value `0` of a sequence with no nonzero annihilating polynomial,
whose true linear complexity is infinite. -/
theorem linearComplexity_add_le {u v : ℕ → K} (hu : minpoly u ≠ 0) (hv : minpoly v ≠ 0) :
    linearComplexity (u + v) ≤ linearComplexity u + linearComplexity v := by
  rw [linearComplexity, linearComplexity, linearComplexity, ← natDegree_mul hu hv]
  exact natDegree_le_of_dvd (minpoly_add_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    (mul_ne_zero hu hv)

/-- **For coprime minimal polynomials, the minimal polynomial of the sum is their product**,
after [Lidl and Niederreiter, Theorem 8.57, p. 426][LidlNiederreiter1997]. The source states it
for linear recurring sequences over a finite field; here `K` is any field, and a minimal
polynomial may be `0` (then `IsCoprime` forces the other sequence to be `0`). -/
theorem minpoly_add_of_isCoprime {u v : ℕ → K} (h : IsCoprime (minpoly u) (minpoly v)) :
    minpoly (u + v) = minpoly u * minpoly v := by
  have hu : minpoly u ∣ minpoly (u + v) :=
    h.dvd_of_dvd_mul_right (minpoly_dvd_iff.2 (aeval_minpoly_add_mul_minpoly u v))
  have hv : minpoly v ∣ minpoly (u + v) :=
    h.symm.dvd_of_dvd_mul_right
      (minpoly_dvd_iff.2 (add_comm v u ▸ aeval_minpoly_add_mul_minpoly v u))
  set m := minpoly (u + v)
  have hm : m ∣ minpoly u * minpoly v :=
    minpoly_add_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hab : minpoly u * minpoly v ∣ m := h.mul_dvd hu hv
  by_cases h0 : minpoly u * minpoly v = 0
  · rw [h0, zero_dvd_iff] at hab
    rw [hab, h0]
  · obtain ⟨hu0, hv0⟩ := mul_ne_zero_iff.1 h0
    exact minpoly_eq_of_dvd ((monic_minpoly hu0).mul (monic_minpoly hv0))
      (minpoly_dvd_iff.1 hm) hab

/-- **For coprime minimal polynomials, linear complexity is additive.** When either minimal
polynomial is `0`, `IsCoprime` forces the other to be a unit (hence degree `0`) and the sum also
has minimal polynomial `0`, giving `0 = 0 + 0`. -/
theorem linearComplexity_add_of_isCoprime {u v : ℕ → K} (h : IsCoprime (minpoly u) (minpoly v)) :
    linearComplexity (u + v) = linearComplexity u + linearComplexity v := by
  by_cases hu : minpoly u = 0
  · have hvu : IsUnit (minpoly v) := isCoprime_zero_left.1 (hu ▸ h)
    have hsum : minpoly (u + v) = 0 := by rw [minpoly_add_of_isCoprime h, hu, zero_mul]
    simp only [linearComplexity, hu, hsum, natDegree_zero, natDegree_eq_zero_of_isUnit hvu,
      add_zero]
  · by_cases hv : minpoly v = 0
    · have huu : IsUnit (minpoly u) := isCoprime_zero_right.1 (hv ▸ h)
      have hsum : minpoly (u + v) = 0 := by rw [minpoly_add_of_isCoprime h, hv, mul_zero]
      simp only [linearComplexity, hv, hsum, natDegree_zero, natDegree_eq_zero_of_isUnit huu,
        zero_add]
    · rw [linearComplexity, minpoly_add_of_isCoprime h, natDegree_mul hu hv]
      rfl

/-- **The minimal polynomial of a finite sum** of sequences with pairwise coprime minimal
polynomials is their product, after [Lidl and Niederreiter, Theorem 8.57][LidlNiederreiter1997].
As in `Cslib.LinearRecurringSeq.minpoly_add_of_isCoprime`, `K` is any field and the minimal
polynomials may be `0`. -/
theorem minpoly_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    minpoly (∑ i ∈ s, u i) = ∏ i ∈ s, minpoly (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, minpoly_eq_one_iff.2 rfl]
  | insert i s hi ih =>
    have ih := ih (h.mono (by simp))
    have hc : IsCoprime (minpoly (u i)) (minpoly (∑ j ∈ s, u j)) := by
      rw [ih]
      exact IsCoprime.prod_right fun j hj =>
        h (by simp) (by simp [hj]) fun hij => hi (hij ▸ hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, minpoly_add_of_isCoprime hc, ih]

/-- **The linear complexity of a finite sum** of sequences with pairwise coprime minimal
polynomials is the sum of theirs. Whenever some summand has minimal polynomial `0`, pairwise
coprimality forces every other summand's minimal polynomial to be a unit of degree `0` and the
sum's minimal polynomial to be `0`, giving `0 = ∑ 0`. -/
theorem linearComplexity_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    linearComplexity (∑ i ∈ s, u i) = ∑ i ∈ s, linearComplexity (u i) := by
  classical
  by_cases h0 : ∀ i ∈ s, minpoly (u i) ≠ 0
  · rw [linearComplexity, minpoly_sum_of_pairwise_isCoprime s u h, natDegree_prod _ _ h0]
    rfl
  · push Not at h0
    obtain ⟨i₀, hi₀, hi₀_zero⟩ := h0
    have hsum : minpoly (∑ i ∈ s, u i) = 0 := by
      rw [minpoly_sum_of_pairwise_isCoprime s u h]
      exact Finset.prod_eq_zero hi₀ hi₀_zero
    have hterm : ∀ i ∈ s, linearComplexity (u i) = 0 := fun i hi => by
      by_cases heq : i = i₀
      · subst heq
        simp [linearComplexity, hi₀_zero]
      · have hunit : IsUnit (minpoly (u i)) :=
          isCoprime_zero_left.1 (hi₀_zero ▸ h hi₀ hi (Ne.symm heq))
        simp [linearComplexity, natDegree_eq_zero_of_isUnit hunit]
    rw [linearComplexity, hsum, natDegree_zero]
    exact (Finset.sum_eq_zero hterm).symm

/-- **A sum of shift-register sequences with pairwise distinct irreducible characteristic
polynomials and nonzero states has their product as minimal polynomial.** Both hypotheses
matter: two summands with the same polynomial merge into one sequence with that polynomial, and a
zero summand contributes nothing. -/
theorem minpoly_sum_of_irreducible {ι : Type*} (s : Finset ι) (p : ι → K[X])
    (u : ι → ℕ → K) (hirr : ∀ i ∈ s, Irreducible (p i)) (hmonic : ∀ i ∈ s, (p i).Monic)
    (hinj : Set.InjOn p s) (hpu : ∀ i ∈ s, aeval shift (p i) (u i) = 0)
    (hu : ∀ i ∈ s, u i ≠ 0) :
    minpoly (∑ i ∈ s, u i) = ∏ i ∈ s, p i ∧
      linearComplexity (∑ i ∈ s, u i) = ∑ i ∈ s, (p i).natDegree := by
  have hmin : ∀ i ∈ s, minpoly (u i) = p i := fun i hi =>
    minpoly_eq_of_irreducible (hirr i hi) (hmonic i hi) (hpu i hi) (hu i hi)
  have h₁ := minpoly_sum_of_pairwise_isCoprime s u fun i hi j hj hij => by
    change IsCoprime (minpoly (u i)) (minpoly (u j))
    rw [hmin i hi, hmin j hj, (hirr i hi).coprime_iff_not_dvd,
      (hirr i hi).dvd_irreducible_iff_associated (hirr j hj)]
    exact fun hass => hij (hinj hi hj (eq_of_monic_of_associated (hmonic i hi) (hmonic j hj) hass))
  replace h₁ := h₁.trans (Finset.prod_congr rfl hmin)
  refine ⟨h₁, ?_⟩
  rw [linearComplexity, h₁, natDegree_prod _ _ fun i hi => (hirr i hi).ne_zero]

/-! ### Sequences annihilated by a monic polynomial -/

/-- Term `n` of `aeval shift p u` as a sum over any range that covers the coefficients of `p`. -/
private theorem aeval_shift_apply_of_natDegree_lt {p : K[X]} {N : ℕ} (hp : p.natDegree < N)
    (u : ℕ → K) (n : ℕ) :
    aeval shift p u n = ∑ i ∈ Finset.range N, p.coeff i * u (n + i) := by
  rw [aeval_shift_apply]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- Term `j` of `aeval shift p u` depends only on the terms of `u` in the window
`j, …, j + deg p`. -/
theorem aeval_shift_apply_congr {p : K[X]} {u v : ℕ → K} {j : ℕ}
    (h : ∀ i ≤ p.natDegree, u (j + i) = v (j + i)) : aeval shift p u j = aeval shift p v j := by
  rw [aeval_shift_apply, aeval_shift_apply]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.mem_range] at hi
    rw [h i (by omega)]

/-- **A monic polynomial determines the first `n` terms from the first `d`**: if a monic `m` of
degree `d` annihilates the windows of `w` that end before `n`, and the first `d` terms of `w`
vanish, then every term of `w` before `n` vanishes. -/
theorem eq_zero_of_monic_of_lt {w : ℕ → K} {m : K[X]} (hm : m.Monic) {n : ℕ}
    (hmw : ∀ j, j + m.natDegree < n → aeval shift m w j = 0)
    (hinit : ∀ j < m.natDegree, w j = 0) : ∀ j < n, w j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hjd : j < m.natDegree
    · exact hinit j hjd
    obtain ⟨k, rfl⟩ : ∃ k, j = k + m.natDegree := ⟨j - m.natDegree, by omega⟩
    have h := hmw k hj
    rw [aeval_shift_apply, Finset.sum_range_succ, ← leadingCoeff, hm.leadingCoeff, one_mul,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        rw [ih (k + i) (by omega) (by omega), mul_zero],
      zero_add] at h
    exact h

/-- A sequence annihilated by a monic `m` of degree `d` whose first `d` terms vanish is `0`. -/
theorem eq_zero_of_monic {w : ℕ → K} {m : K[X]} (hm : m.Monic) (hmw : aeval shift m w = 0)
    (hinit : ∀ j < m.natDegree, w j = 0) : w = 0 :=
  funext fun j => eq_zero_of_monic_of_lt hm (n := j + 1) (fun i _ => congrFun hmw i) hinit j
    (Nat.lt_succ_self j)

/-- The product of the minimal polynomials of `u` and `v` annihilates `u - v`. -/
private theorem aeval_minpoly_mul_minpoly_sub (u v : ℕ → K) :
    aeval shift (minpoly u * minpoly v) (u - v) = 0 := by
  rw [map_sub, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, aeval_minpoly v, map_zero,
    sub_zero, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp,
    aeval_minpoly, map_zero]

/-- **Two sequences with nonzero minimal polynomials that agree on their first
`linearComplexity u + linearComplexity v` terms are equal**: the product of the minimal
polynomials, monic of that degree, annihilates the difference. -/
theorem eq_of_forall_lt_linearComplexity_add {u v : ℕ → K} (hu : minpoly u ≠ 0)
    (hv : minpoly v ≠ 0) (h : ∀ j < linearComplexity u + linearComplexity v, u j = v j) :
    u = v := by
  refine sub_eq_zero.1 (eq_zero_of_monic ((monic_minpoly hu).mul (monic_minpoly hv))
    (aeval_minpoly_mul_minpoly_sub u v) fun j hj => ?_)
  rw [natDegree_mul hu hv] at hj
  exact sub_eq_zero.2 (h j hj)

/-- A step towards the uniqueness statements behind the Berlekamp–Massey algorithm, not one of
them: two sequences with nonzero minimal polynomials of degree at most `k` that agree on the terms
at `0, …, 2k - 1` are equal, so a sequence of linear complexity at most `k` is determined by its
first `2k` terms. It is a step of the discussion in
[Lidl and Niederreiter, Ch. 8, §6, pp. 439–440][LidlNiederreiter1997]; the cited finite-prefix
statements stay open in #10766 (milestone 4d). The terms must be the first ones: over `𝔽₂` the
sequence `1, 0, 0, …` (minimal polynomial `X`) and the zero sequence (minimal polynomial `1`)
agree at indices `1` and `2`. -/
theorem eq_of_forall_lt_two_mul {u v : ℕ → K} (hu : minpoly u ≠ 0) (hv : minpoly v ≠ 0)
    {k : ℕ} (huk : linearComplexity u ≤ k) (hvk : linearComplexity v ≤ k)
    (h : ∀ j < 2 * k, u j = v j) : u = v :=
  eq_of_forall_lt_linearComplexity_add hu hv fun j hj => h j (by omega)

/-- The minimal polynomial of `aeval shift p u` divides that of `u`: polynomials in the shift
commute, so whatever annihilates `u` annihilates `aeval shift p u`. -/
theorem minpoly_aeval_shift_dvd (u : ℕ → K) (p : K[X]) :
    minpoly (aeval shift p u) ∣ minpoly u := by
  rw [minpoly_dvd_iff, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp,
    aeval_minpoly, map_zero]

/-- The minimal polynomial of a shifted sequence `n ↦ u (n + m)` divides that of `u`. -/
theorem minpoly_shift_dvd (u : ℕ → K) (m : ℕ) : minpoly (fun n => u (n + m)) ∣ minpoly u := by
  have hs : (fun n => u (n + m)) = aeval shift (X ^ m : K[X]) u := funext fun n => by
    rw [map_pow, aeval_X, shift_pow_apply]
  rw [hs]
  exact minpoly_aeval_shift_dvd u _

/-- **A linear function of the state solves the same recurrence**: if `u` solves `E`, so does
`aeval shift p u`, whose term `n` is `∑ cᵢ u (n + i)` for `p = ∑ cᵢ X ^ i`. So a bit computed
linearly from the state of a shift register of length `L` has linear complexity at most `L`. -/
theorem _root_.LinearRecurrence.IsSolution.aeval_shift {E : LinearRecurrence K} {u : ℕ → K}
    (hu : E.IsSolution u) (p : K[X]) : E.IsSolution (aeval shift p u) :=
  (E.isSolution_iff_aeval_shift _).2 (minpoly_dvd_iff.1 ((minpoly_aeval_shift_dvd u p).trans
    (minpoly_dvd_iff.2 ((E.isSolution_iff_aeval_shift u).1 hu))))

/-- **Running a recurrence backwards**: a sequence annihilated by a polynomial with nonzero
constant term that vanishes from index `m` on is `0`, since each term is determined by the
later ones. -/
theorem eq_zero_of_coeff_zero_ne_zero {w : ℕ → K} {f : K[X]} (hf : f.coeff 0 ≠ 0)
    (hfw : aeval shift f w = 0) {m : ℕ} (h : ∀ n, w (n + m) = 0) : w = 0 := by
  have key : ∀ d n, w (n + (m - d)) = 0 := by
    intro d
    induction d with
    | zero => exact h
    | succ d ih =>
      intro n
      rcases Nat.lt_or_ge d m with hd | hd
      · have e := congrFun hfw (n + (m - (d + 1)))
        rw [aeval_shift_apply, Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
          rw [show n + (m - (d + 1)) + (i + 1) = n + i + (m - d) by omega, ih, mul_zero],
          zero_add, add_zero, Pi.zero_apply] at e
        exact (mul_eq_zero.1 e).resolve_left hf
      · rw [show m - (d + 1) = m - d by omega]
        exact ih n
  funext n
  simpa using key m n

/-- **For minimal polynomials with nonzero constant term, any `2k` consecutive terms determine
the sequence**: two sequences of linear complexity at most `k` whose minimal polynomials have
nonzero constant term and that agree on the terms at `m, …, m + 2k - 1` are equal. The shifted
sequences `n ↦ u (n + m)` and `n ↦ v (n + m)` have minimal polynomials dividing those of `u` and
`v`, so they agree by `Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul`; the nonzero constant
terms then let the recurrence run backwards to index `0`
(`Cslib.LinearRecurringSeq.eq_zero_of_coeff_zero_ne_zero`). Over a finite field, a nonzero
constant term means that the sequence is purely periodic
(`Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff`).

The hypothesis on the constant terms is needed: over `𝔽₂` the sequence `1, 0, 0, …` has
minimal polynomial `X`, with constant term `0`, and agrees with the zero sequence (minimal
polynomial `1`) at indices `1` and `2`, a window of `2k` terms for `k = 1`. -/
theorem eq_of_forall_lt_two_mul_add {u v : ℕ → K} (hu : (minpoly u).coeff 0 ≠ 0)
    (hv : (minpoly v).coeff 0 ≠ 0) {k : ℕ} (huk : linearComplexity u ≤ k)
    (hvk : linearComplexity v ≤ k) (m : ℕ) (h : ∀ i < 2 * k, u (m + i) = v (m + i)) : u = v := by
  have hs (w : ℕ → K) (hw : (minpoly w).coeff 0 ≠ 0) (hwk : linearComplexity w ≤ k) :
      minpoly (fun n => w (n + m)) ≠ 0 ∧ linearComplexity (fun n => w (n + m)) ≤ k := by
    have hw0 : minpoly w ≠ 0 := fun h0 => hw (by rw [h0, coeff_zero])
    exact ⟨ne_zero_of_dvd_ne_zero hw0 (minpoly_shift_dvd w m),
      (natDegree_le_of_dvd (minpoly_shift_dvd w m) hw0).trans hwk⟩
  have e := eq_of_forall_lt_two_mul (hs u hu huk).1 (hs v hv hvk).1 (hs u hu huk).2
    (hs v hv hvk).2 fun j hj => by simp only [add_comm j m, h j hj]
  refine sub_eq_zero.1 (eq_zero_of_coeff_zero_ne_zero ?_ (aeval_minpoly_mul_minpoly_sub u v)
    (m := m) fun n => sub_eq_zero.2 (congrFun e n))
  rw [mul_coeff_zero]
  exact mul_ne_zero hu hv

/-- **An LFSR of length `L` with nonzero last tap is determined by any `2L` consecutive output
terms**, for instance any `2L` consecutive output bits over `𝔽₂`: outputs `u` and `v` of linear
recurrences `E` and `F` of order at most `L` whose characteristic polynomials have nonzero
constant term, and that agree on the terms at `m, …, m + 2L - 1`, are equal. For a recurrence
of positive order the constant term of `E.charPoly` is `-E.coeffs 0`, so the hypothesis says
that the oldest term enters the feedback with a nonzero coefficient. Without it the statement
fails, as for `Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul_add`: the sequence `1, 0, 0, …`
solves `u (n + 1) = 0 * u n` and agrees with the zero sequence at indices `1` and `2`. -/
theorem eq_of_isSolution_of_forall_lt_two_mul_add {E F : LinearRecurrence K}
    (hE : E.charPoly.coeff 0 ≠ 0) (hF : F.charPoly.coeff 0 ≠ 0) {L : ℕ} (hEL : E.order ≤ L)
    (hFL : F.order ≤ L) {u v : ℕ → K} (hu : E.IsSolution u) (hv : F.IsSolution v) (m : ℕ)
    (h : ∀ i < 2 * L, u (m + i) = v (m + i)) : u = v := by
  have key (E : LinearRecurrence K) (u : ℕ → K) (hE : E.charPoly.coeff 0 ≠ 0)
      (hu : E.IsSolution u) : (minpoly u).coeff 0 ≠ 0 ∧ linearComplexity u ≤ E.order := by
    obtain ⟨r, hr⟩ := minpoly_dvd_iff.2 ((E.isSolution_iff_aeval_shift u).1 hu)
    refine ⟨fun h0 => hE (by rw [hr, mul_coeff_zero, h0, zero_mul]), ?_⟩
    rw [linearComplexity, ← natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]
    exact natDegree_le_of_dvd ⟨r, hr⟩ E.charPoly_monic.ne_zero
  exact eq_of_forall_lt_two_mul_add (key E u hE hu).1 (key F v hF hv).1
    ((key E u hE hu).2.trans hEL) ((key F v hF hv).2.trans hFL) m h

/-! ### Hankel certificates -/

/-- The `d × d` Hankel matrix `(u (j + k))_{j, k < d}` of a sequence. -/
@[expose] def hankel (u : ℕ → K) (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun j k => u (j + k)

/-- The Hankel matrix applied to the coefficients of a polynomial `q` of degree less than `d`
gives the first `d` terms of `aeval shift q u`. -/
theorem hankel_mulVec_coeff (u : ℕ → K) {d : ℕ} {q : K[X]} (hq : q.natDegree < d) :
    Matrix.mulVec (hankel u d) (fun k : Fin d => q.coeff k) =
      fun j : Fin d => aeval shift q u j := by
  funext j
  rw [aeval_shift_apply_of_natDegree_lt hq, Matrix.mulVec, dotProduct,
    ← Fin.sum_univ_eq_sum_range (fun i => q.coeff i * u (j + i)) d]
  simp only [hankel, Matrix.of_apply, mul_comm]

omit [Field K] in
/-- Two sequences that agree before `2d - 1` have the same `d × d` Hankel matrix. -/
theorem hankel_congr {u v : ℕ → K} {d : ℕ} (h : ∀ j, j + 1 < 2 * d → u j = v j) :
    hankel u d = hankel v d := by
  ext j k
  exact h _ (by omega)

/-- **A Hankel certificate for the minimal polynomial**: a monic annihilating polynomial `m` of
degree `d` is the minimal polynomial when the `d × d` Hankel matrix of the sequence has a left
inverse `G`. A polynomial of lower degree that annihilated the sequence would give a nonzero
vector in the kernel of the Hankel matrix. -/
theorem minpoly_eq_of_hankel {u : ℕ → K} {m : K[X]} (hm : m.Monic) (hmu : aeval shift m u = 0)
    {G : Matrix (Fin m.natDegree) (Fin m.natDegree) K} (hG : G * hankel u m.natDegree = 1) :
    minpoly u = m := by
  have hdvd : minpoly u ∣ m := minpoly_dvd_iff.2 hmu
  have hq := monic_minpoly (minpoly_ne_zero hm.ne_zero hmu)
  refine (eq_of_monic_of_dvd_of_natDegree_le hq hm hdvd ?_).symm
  by_contra hlt
  rw [not_le] at hlt
  have hc := hankel_mulVec_coeff u hlt
  rw [aeval_minpoly] at hc
  have h0 : (fun k : Fin m.natDegree => (minpoly u).coeff k) = 0 := by
    rw [← Matrix.one_mulVec (fun k : Fin m.natDegree => (minpoly u).coeff k), ← hG,
      ← Matrix.mulVec_mulVec, hc]
    exact Matrix.mulVec_zero G
  have := congrFun h0 ⟨(minpoly u).natDegree, hlt⟩
  rw [Pi.zero_apply, ← leadingCoeff, hq.leadingCoeff] at this
  exact one_ne_zero this

/-- **The Hankel matrix of the size of the linear complexity is invertible**, after
[Lidl and Niederreiter, Theorem 8.51, pp. 422–423][LidlNiederreiter1997] (the proof of their
Theorem 8.75 uses it for this step), for a sequence with a nonzero minimal polynomial. A vector
`c` in its kernel gives a polynomial `q` of lower degree with `aeval shift q u` vanishing on its
first `d` terms; that sequence is annihilated by the minimal polynomial, so it is `0`, so the
minimal polynomial divides `q` and `q = 0`. Without
the hypothesis the statement holds trivially: the junk value `linearComplexity u = 0` gives the
`0 × 0` matrix, of determinant `1`. -/
theorem det_hankel_ne_zero {u : ℕ → K} (h : minpoly u ≠ 0) :
    (hankel u (linearComplexity u)).det ≠ 0 := by
  classical
  set d := linearComplexity u
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set q : K[X] := ((degreeLTEquiv K d).symm c : K[X])
  have hcq : (fun k : Fin d => q.coeff k) = c := (degreeLTEquiv K d).apply_symm_apply c
  have hq0 : q ≠ 0 := fun h0 => hc0 (by rw [← hcq, h0]; rfl)
  have hqd : q.natDegree < d :=
    (natDegree_lt_iff_degree_lt hq0).2 (mem_degreeLT.1 ((degreeLTEquiv K d).symm c).property)
  have hw : aeval shift q u = 0 := by
    refine eq_zero_of_monic (monic_minpoly h) ?_ fun j hj => ?_
    · rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, aeval_minpoly,
        map_zero]
    · have := congrFun (hankel_mulVec_coeff u hqd) ⟨j, hj⟩
      rw [hcq, hc] at this
      exact this.symm
  exact hq0 (eq_zero_of_dvd_of_natDegree_lt (minpoly_dvd_iff.2 hw) hqd)

/-- **Hankel matrices larger than the linear complexity are singular**, the forward direction of
[Lidl and Niederreiter, Theorem 8.75, pp. 438–439][LidlNiederreiter1997], pairing with
`Cslib.LinearRecurringSeq.det_hankel_ne_zero` at `r = L` (after
[Theorem 8.51, pp. 422–423][LidlNiederreiter1997]). The coefficients of `minpoly u` form a
nonzero vector in the right kernel of `hankel u r`. The hypothesis `minpoly u ≠ 0` is essential: a
sequence with no nonzero annihilating polynomial has junk value `linearComplexity u = 0 < 1`, yet
`(hankel u 1).det = u 0` can be nonzero. -/
theorem det_hankel_eq_zero {u : ℕ → K} (h : minpoly u ≠ 0) {r : ℕ}
    (hr : linearComplexity u < r) : (hankel u r).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun k : Fin r => (minpoly u).coeff k, ?_, ?_⟩
  · intro hc
    have hlead : (minpoly u).coeff (minpoly u).natDegree = 0 := congrFun hc ⟨linearComplexity u, hr⟩
    rw [← leadingCoeff, (monic_minpoly h).leadingCoeff] at hlead
    exact one_ne_zero hlead
  · rw [hankel_mulVec_coeff u hr, aeval_minpoly]
    rfl

/-- **The Hankel certificate is complete**: a monic `m` is the minimal polynomial exactly when it
annihilates the sequence and the Hankel matrix of its degree has a left inverse. -/
theorem minpoly_eq_iff_hankel {u : ℕ → K} {m : K[X]} (hm : m.Monic) :
    minpoly u = m ↔ aeval shift m u = 0 ∧
      ∃ G : Matrix (Fin m.natDegree) (Fin m.natDegree) K, G * hankel u m.natDegree = 1 := by
  refine ⟨fun h => ?_, fun ⟨hmu, G, hG⟩ => minpoly_eq_of_hankel hm hmu hG⟩
  subst h
  exact ⟨aeval_minpoly u, _, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2
    (det_hankel_ne_zero hm.ne_zero))⟩

/-! ### Periods -/

/-- **A sequence is `N`-periodic exactly when `X ^ N - 1` annihilates it.** -/
theorem periodic_iff_aeval_shift {u : ℕ → K} {N : ℕ} :
    Function.Periodic u N ↔ aeval shift (X ^ N - 1 : K[X]) u = 0 := by
  rw [funext_iff]
  refine forall_congr' fun n => ?_
  rw [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, one_apply_eq_self,
    Pi.sub_apply, shift_pow_apply, Pi.zero_apply, sub_eq_zero]

/-- `N`-periodicity of a sequence is `N`-periodicity of the point `u` under the shift. -/
theorem isPeriodicPt_shift_iff {u : ℕ → K} {N : ℕ} :
    Function.IsPeriodicPt shift N u ↔ Function.Periodic u N := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← FunLike.coe_pow_eq_iterate, funext_iff]
  exact forall_congr' fun n => by rw [shift_pow_apply]

/-- The minimal polynomial of an `N`-periodic sequence divides `X ^ N - 1`. -/
theorem minpoly_dvd_X_pow_sub_one {u : ℕ → K} {N : ℕ} (hu : Function.Periodic u N) :
    minpoly u ∣ X ^ N - 1 :=
  minpoly_dvd_iff.2 (periodic_iff_aeval_shift.1 hu)

/-- **A periodic sequence has a nonzero minimal polynomial.** -/
theorem minpoly_ne_zero_of_periodic {u : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hu : Function.Periodic u N) : minpoly u ≠ 0 :=
  minpoly_ne_zero (X_pow_sub_C_ne_zero hN 1) (periodic_iff_aeval_shift.1 hu)

/-! ### Polynomial order and ultimate periodicity -/

/-- Factoring out the maximal power of `X` from a polynomial `f`. -/
private theorem X_pow_natTrailingDegree_mul_divByMonic (f : K[X]) :
    X ^ f.natTrailingDegree * (f /ₘ X ^ f.natTrailingDegree) = f := by
  have hdvd : X ^ f.natTrailingDegree ∣ f :=
    X_pow_dvd_iff.2 fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have hmod : f %ₘ X ^ f.natTrailingDegree = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 hdvd
  simpa [hmod] using modByMonic_add_div f (X ^ f.natTrailingDegree)

/-- The constant term of `f /ₘ X ^ f.natTrailingDegree` is the trailing coefficient of `f`. -/
private theorem coeff_zero_divByMonic_X_pow_natTrailingDegree (f : K[X]) :
    (f /ₘ X ^ f.natTrailingDegree).coeff 0 = f.trailingCoeff := by
  have h := coeff_X_pow_mul (f /ₘ X ^ f.natTrailingDegree) f.natTrailingDegree 0
  rw [X_pow_natTrailingDegree_mul_divByMonic, zero_add] at h
  exact h.symm

/-- **The order of a polynomial** `f : K[X]`, after
[Lidl and Niederreiter, Definition 3.2, p. 84][LidlNiederreiter1997]: factoring out the maximal
power of `X` as `f = X ^ f.natTrailingDegree * g` (so `g.coeff 0 ≠ 0` when `f ≠ 0`, and `g = 0`
when `f = 0`), this is `orderOf (AdjoinRoot.root g)`, the least `e > 0` with `g ∣ X ^ e - 1`, or
`0` when no such `e` exists. When `f.coeff 0 ≠ 0`, it equals `orderOf (AdjoinRoot.root f)`
(`Cslib.LinearRecurringSeq.polyOrder_eq_orderOf`). -/
@[expose] noncomputable def polyOrder (f : K[X]) : ℕ :=
  orderOf (AdjoinRoot.root (f /ₘ X ^ f.natTrailingDegree))

/-- `polyOrder f` divides `e` exactly when `f` divides `X ^ k * (X ^ e - 1)` for some `k`. -/
theorem polyOrder_dvd_iff {f : K[X]} {e : ℕ} :
    polyOrder f ∣ e ↔ ∃ k : ℕ, f ∣ X ^ k * (X ^ e - 1) := by
  set h := f.natTrailingDegree
  set g := f /ₘ X ^ h
  have hfg : X ^ h * g = f := X_pow_natTrailingDegree_mul_divByMonic f
  rw [polyOrder, orderOf_dvd_iff_pow_eq_one, AdjoinRoot.root, ← map_pow,
    ← map_one (AdjoinRoot.mk g), AdjoinRoot.mk_eq_mk]
  constructor
  · intro hg
    exact ⟨h, hfg ▸ mul_dvd_mul_left (X ^ h) hg⟩
  · rintro ⟨k, hk⟩
    by_cases hf : f = 0
    · rw [hf, zero_dvd_iff, mul_eq_zero] at hk
      rw [show f /ₘ X ^ f.natTrailingDegree = 0 by simp [hf], zero_dvd_iff]
      exact hk.resolve_left (pow_ne_zero k X_ne_zero)
    · have hg0 : g.coeff 0 ≠ 0 := by
        rw [coeff_zero_divByMonic_X_pow_natTrailingDegree]
        exact trailingCoeff_ne_zero.2 hf
      have hcop : IsCoprime g (X ^ k) :=
        ((irreducible_X.coprime_iff_not_dvd.2 fun hX => hg0 (X_dvd_iff.1 hX)).pow_left).symm
      exact hcop.dvd_of_dvd_mul_left ((hfg ▸ dvd_mul_left g (X ^ h)).trans hk)

/-- For a polynomial with nonzero constant term, `polyOrder f` is `orderOf (AdjoinRoot.root f)`. -/
theorem polyOrder_eq_orderOf {f : K[X]} (hf : f.coeff 0 ≠ 0) :
    polyOrder f = orderOf (AdjoinRoot.root f) := by
  rw [polyOrder, natTrailingDegree_eq_zero.2 (Or.inr hf), pow_zero, divByMonic_one]

/-- Multiplying by a power of `X` does not change `polyOrder`. -/
theorem polyOrder_X_pow_mul (k : ℕ) (f : K[X]) : polyOrder (X ^ k * f) = polyOrder f := by
  have hiff (e : ℕ) : polyOrder (X ^ k * f) ∣ e ↔ polyOrder f ∣ e := by
    rw [polyOrder_dvd_iff, polyOrder_dvd_iff]
    refine ⟨fun ⟨m, hm⟩ => ⟨m, (dvd_mul_left f (X ^ k)).trans hm⟩, fun ⟨m, hm⟩ => ⟨k + m, ?_⟩⟩
    rw [pow_add, mul_assoc]
    exact mul_dvd_mul_left (X ^ k) hm
  exact Nat.dvd_antisymm ((hiff _).2 dvd_rfl) ((hiff _).1 dvd_rfl)

/-- **The order of a product of coprime polynomials is the lcm of their orders**, after
[Lidl and Niederreiter, Theorem 3.9, p. 86][LidlNiederreiter1997]. -/
theorem polyOrder_mul_of_isCoprime {f g : K[X]} (h : IsCoprime f g) :
    polyOrder (f * g) = (polyOrder f).lcm (polyOrder g) := by
  have hiff (e : ℕ) : polyOrder (f * g) ∣ e ↔ (polyOrder f).lcm (polyOrder g) ∣ e := by
    rw [Nat.lcm_dvd_iff, polyOrder_dvd_iff, polyOrder_dvd_iff, polyOrder_dvd_iff]
    refine ⟨fun ⟨k, hk⟩ => ⟨⟨k, (dvd_mul_right f g).trans hk⟩, ⟨k, (dvd_mul_left g f).trans hk⟩⟩,
      fun ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ => ⟨max k₁ k₂, h.mul_dvd ?_ ?_⟩⟩
    · exact h₁.trans (mul_dvd_mul_right (pow_dvd_pow X (le_max_left k₁ k₂)) _)
    · exact h₂.trans (mul_dvd_mul_right (pow_dvd_pow X (le_max_right k₁ k₂)) _)
  exact Nat.dvd_antisymm ((hiff _).2 dvd_rfl) ((hiff _).1 dvd_rfl)

/-- **The least period of ultimate periodicity** of a sequence `u : ℕ → α`: the smallest positive
`r` for which there exists `n₀` with `u (n + r) = u n` for all `n ≥ n₀`, or `0` when `u` is not
ultimately periodic [Lidl and Niederreiter, Definition 8.3, p. 398][LidlNiederreiter1997]. Because
every valid period is positive, `0` uniquely indicates that `u` is not ultimately periodic,
matching `Function.minimalPeriod` and `orderOf`. -/
noncomputable def leastPeriod {α : Type*} (u : ℕ → α) : ℕ :=
  sInf {r : ℕ | 0 < r ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, u (n + r) = u n}

/-- **The preperiod** of a sequence `u : ℕ → α`: the least `n₀ : ℕ` (in `ℕ∞`) from which `u` is
periodic with some positive period, or `⊤` when `u` is not ultimately periodic
([Lidl and Niederreiter, Ch. 8, §1, p. 398, following Lemma 8.6][LidlNiederreiter1997]). Returning
`ℕ∞` keeps non-ultimately-periodic sequences (`⊤`) distinct from purely periodic sequences (`0`). -/
noncomputable def preperiod {α : Type*} (u : ℕ → α) : ℕ∞ :=
  ⨅ (n₀ : ℕ) (_ : ∃ r > 0, ∀ n ≥ n₀, u (n + r) = u n), (n₀ : ℕ∞)

/-- Iterating an eventual period `r` from preperiod `n₀`. -/
private theorem eq_of_eventually_periodic_mul {α : Type*} {u : ℕ → α} {n₀ r : ℕ}
    (h : ∀ n ≥ n₀, u (n + r) = u n) (k : ℕ) {n : ℕ} (hn : n ≥ n₀) :
    u (n + r * k) = u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h (n + r * k) (by omega), ih]

/-- **Every ultimate period is a multiple of the least period**, after
[Lidl and Niederreiter, Lemma 8.4, p. 398][LidlNiederreiter1997]: `leastPeriod u ∣ r` holds
exactly when `u` is eventually `r`-periodic, for every `r : ℕ` (including `r = 0` and
non-ultimately-periodic sequences, where `leastPeriod u = 0`). -/
theorem leastPeriod_dvd_iff {α : Type*} {u : ℕ → α} {r : ℕ} :
    leastPeriod u ∣ r ↔ ∃ n₀ : ℕ, ∀ n ≥ n₀, u (n + r) = u n := by
  set S : Set ℕ := {p : ℕ | 0 < p ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, u (n + p) = u n}
  by_cases hS : S.Nonempty
  · obtain ⟨hp_pos, N₀, hN₀⟩ := Nat.sInf_mem hS
    set p := leastPeriod u
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨N₀, fun n hn => eq_of_eventually_periodic_mul hN₀ k hn⟩
    · rintro ⟨n₀, hn₀⟩
      by_contra hndvd
      have hmod_pos : 0 < r % p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
      have hmod_mem : r % p ∈ S := by
        refine ⟨hmod_pos, max N₀ n₀, fun n hn => ?_⟩
        have h1 : u (n + r % p + p * (r / p)) = u (n + r % p) :=
          eq_of_eventually_periodic_mul hN₀ (r / p) (by omega)
        rw [Nat.add_assoc, Nat.add_comm (r % p), Nat.div_add_mod, hn₀ n (by omega)] at h1
        exact h1.symm
      exact (Nat.sInf_le hmod_mem).not_gt (Nat.mod_lt r hp_pos)
  · have hzero : leastPeriod u = 0 := by
      change sInf S = 0
      rw [Set.not_nonempty_iff_eq_empty.1 hS, Nat.sInf_empty]
    rw [hzero, zero_dvd_iff]
    constructor
    · rintro rfl
      exact ⟨0, fun _ _ => rfl⟩
    · rintro ⟨n₀, hn₀⟩
      by_contra hr0
      exact hS ⟨r, Nat.pos_of_ne_zero hr0, n₀, hn₀⟩

/-- A sequence has positive `leastPeriod` exactly when it is ultimately periodic. -/
theorem leastPeriod_pos_iff {α : Type*} {u : ℕ → α} :
    0 < leastPeriod u ↔ ∃ r > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, u (n + r) = u n := by
  constructor
  · intro h
    exact ⟨leastPeriod u, h, leastPeriod_dvd_iff.1 dvd_rfl⟩
  · rintro ⟨r, hr, hn₀⟩
    exact Nat.pos_of_dvd_of_pos (leastPeriod_dvd_iff.2 hn₀) hr

/-- Shifting a sequence does not change its ultimate least period. -/
theorem leastPeriod_shift {α : Type*} (u : ℕ → α) (k : ℕ) :
    leastPeriod (fun n => u (n + k)) = leastPeriod u := by
  have hiff (r : ℕ) : leastPeriod (fun n => u (n + k)) ∣ r ↔ leastPeriod u ∣ r := by
    rw [leastPeriod_dvd_iff, leastPeriod_dvd_iff]
    constructor
    · rintro ⟨n₀, hn₀⟩
      refine ⟨n₀ + k, fun n hn => ?_⟩
      have h := hn₀ (n - k) (by omega)
      rwa [show n - k + r + k = n + r by omega, show n - k + k = n by omega] at h
    · rintro ⟨n₀, hn₀⟩
      exact ⟨n₀, fun n hn => by rw [Nat.add_right_comm n r k]; exact hn₀ (n + k) (by omega)⟩
  exact Nat.dvd_antisymm ((hiff _).2 dvd_rfl) ((hiff _).1 dvd_rfl)

/-- `preperiod u ≤ m` exactly when `u` is periodic with some positive period from index `m` on. -/
theorem preperiod_le_iff {α : Type*} {u : ℕ → α} {m : ℕ} :
    preperiod u ≤ m ↔ ∃ r > 0, ∀ n ≥ m, u (n + r) = u n := by
  classical
  constructor
  · intro hm
    have hex : ∃ n₀ : ℕ, ∃ r > 0, ∀ n ≥ n₀, u (n + r) = u n := by
      by_contra hne
      push Not at hne
      have htop : preperiod u = ⊤ := by
        simp only [preperiod, iInf_eq_top]
        intro n₀ h
        obtain ⟨r, hr, hper⟩ := h
        obtain ⟨n, hn, hne'⟩ := hne n₀ r hr
        exact absurd (hper n hn) hne'
      exact (hm.trans_lt (ENat.natCast_lt_top m)).ne htop
    set k := Nat.find hex
    have hk_le : (k : ℕ∞) ≤ preperiod u :=
      le_iInf₂ fun n₀ hn₀ => Nat.cast_le.2 (Nat.find_min' hex hn₀)
    have hkm : k ≤ m := Nat.cast_le.1 (hk_le.trans hm)
    obtain ⟨r, hr, hper⟩ := Nat.find_spec hex
    exact ⟨r, hr, fun n hn => hper n (hkm.trans hn)⟩
  · intro h
    exact iInf₂_le m h

/-- A sequence has preperiod `0` exactly when it is purely periodic. -/
theorem preperiod_eq_zero_iff {α : Type*} {u : ℕ → α} :
    preperiod u = 0 ↔ ∃ r > 0, Function.Periodic u r := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, preperiod_le_iff]
  simp [Function.Periodic]

/-- From any index `m` at or past the preperiod, `u` repeats with period `leastPeriod u`. -/
theorem periodic_of_preperiod_le {α : Type*} {u : ℕ → α} {m : ℕ} (hm : preperiod u ≤ m) :
    ∀ n ≥ m, u (n + leastPeriod u) = u n := by
  obtain ⟨r, hr, hper⟩ := preperiod_le_iff.1 hm
  obtain ⟨n₀, hn₀⟩ := leastPeriod_dvd_iff.1 (dvd_refl (leastPeriod u))
  intro n hn
  have h1 := eq_of_eventually_periodic_mul hper n₀ hn
  have h2 := eq_of_eventually_periodic_mul hper n₀ (by omega : n + leastPeriod u ≥ m)
  rw [← h1, ← h2, Nat.add_right_comm n (leastPeriod u)]
  exact hn₀ (n + r * n₀) (by nlinarith)

/-- Annihilation by `X ^ n₀ * (X ^ r - 1)` is `r`-periodicity from index `n₀` on. -/
private theorem aeval_shift_X_pow_mul_sub_one_iff {u : ℕ → K} {n₀ r : ℕ} :
    aeval shift (X ^ n₀ * (X ^ r - 1) : K[X]) u = 0 ↔ ∀ n ≥ n₀, u (n + r) = u n := by
  rw [mul_comm, map_mul, mul_apply_eq_comp, map_pow, aeval_X, ← periodic_iff_aeval_shift]
  constructor
  · intro h n hn
    have h' := h (n - n₀)
    simp only [shift_pow_apply] at h'
    rwa [show n - n₀ + r + n₀ = n + r by omega, show n - n₀ + n₀ = n by omega] at h'
  · intro h n
    simp only [shift_pow_apply, Nat.add_right_comm n r n₀]
    exact h (n + n₀) (Nat.le_add_left n₀ n)

/-- **The ultimate least period of a sequence is the order of its minimal polynomial**, after
[Lidl and Niederreiter, Theorem 8.44, p. 420][LidlNiederreiter1997]. Over any field `K` and for
every sequence `u : ℕ → K` (purely periodic, preperiodic, or not ultimately periodic),
`leastPeriod u` equals `polyOrder (minpoly u)`, the order of the `X`-free factor of `minpoly u`
(both are `0` when `u` is not ultimately periodic). -/
theorem leastPeriod_eq_polyOrder (u : ℕ → K) :
    leastPeriod u = polyOrder (minpoly u) := by
  have hiff (e : ℕ) : leastPeriod u ∣ e ↔ polyOrder (minpoly u) ∣ e := by
    rw [leastPeriod_dvd_iff, polyOrder_dvd_iff]
    exact exists_congr fun k => by rw [minpoly_dvd_iff, aeval_shift_X_pow_mul_sub_one_iff]
  exact Nat.dvd_antisymm ((hiff _).2 dvd_rfl) ((hiff _).1 dvd_rfl)

/-- **The preperiod of an ultimately periodic sequence is the trailing degree of its minimal
polynomial**, i.e., the multiplicity of `X` in `minpoly u`. Over an infinite field the hypothesis
`0 < leastPeriod u` is needed: `u n = 2 ^ n` over `ℚ` has `minpoly u = X - 2` (trailing degree `0`)
but `preperiod u = ⊤`. Over a finite field it holds unconditionally
(`Cslib.LinearRecurringSeq.preperiod_eq_trailingDegree`). -/
theorem preperiod_eq_trailingDegree_of_leastPeriod_pos {u : ℕ → K} (h : 0 < leastPeriod u) :
    preperiod u = (minpoly u).trailingDegree := by
  obtain ⟨n₀, hn₀⟩ := leastPeriod_dvd_iff.1 (dvd_refl (leastPeriod u))
  have hmin : minpoly u ≠ 0 :=
    minpoly_ne_zero (mul_ne_zero (pow_ne_zero n₀ X_ne_zero) (X_pow_sub_C_ne_zero h 1))
      (aeval_shift_X_pow_mul_sub_one_iff.2 hn₀)
  have hle (m : ℕ) : preperiod u ≤ m ↔ (minpoly u).natTrailingDegree ≤ m := by
    rw [preperiod_le_iff]
    constructor
    · rintro ⟨r, hr, hper⟩
      have hdvd : (X ^ (minpoly u).natTrailingDegree : K[X]) ∣ X ^ m * (X ^ r - 1) :=
        (X_pow_dvd_iff.2 fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree hd).trans
          (minpoly_dvd_iff.2 (aeval_shift_X_pow_mul_sub_one_iff.2 hper))
      have hcop : IsCoprime (X ^ (minpoly u).natTrailingDegree : K[X]) (X ^ r - 1) := by
        refine (irreducible_X.coprime_iff_not_dvd.2 fun hX => ?_).pow_left
        have hc := X_dvd_iff.1 hX
        simp [coeff_X_pow, hr.ne] at hc
      have hXpow : X ^ (minpoly u).natTrailingDegree ∣ X ^ m := hcop.dvd_of_dvd_mul_right hdvd
      by_contra hlt
      rw [not_le] at hlt
      have := X_pow_dvd_iff.1 hXpow m hlt
      simp [coeff_X_pow] at this
    · intro hm
      refine ⟨leastPeriod u, h, aeval_shift_X_pow_mul_sub_one_iff.1 (minpoly_dvd_iff.1 ?_)⟩
      have hg : minpoly u /ₘ X ^ (minpoly u).natTrailingDegree ∣ X ^ leastPeriod u - 1 := by
        have hpo : polyOrder (minpoly u) ∣ leastPeriod u := by rw [leastPeriod_eq_polyOrder]
        rw [polyOrder, orderOf_dvd_iff_pow_eq_one, AdjoinRoot.root, ← map_pow,
          ← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk] at hpo
        exact hpo
      rw [← X_pow_natTrailingDegree_mul_divByMonic (minpoly u)]
      exact mul_dvd_mul (pow_dvd_pow X hm) hg
  rw [trailingDegree_eq_natTrailingDegree hmin]
  refine le_antisymm ((hle _).2 le_rfl) ?_
  cases hpre : preperiod u with
  | top => exact le_top
  | coe m => exact Nat.cast_le.2 ((hle m).1 (hpre ▸ le_rfl))

/-- Over a finite field, a monic polynomial with nonzero constant term gives a root of positive
multiplicative order in `AdjoinRoot`. -/
private theorem orderOf_root_pos_of_coeff_zero_ne_zero [Finite K] {f : K[X]} (hf : f.Monic)
    (h0 : f.coeff 0 ≠ 0) : 0 < orderOf (AdjoinRoot.root f) := by
  have : Module.Finite K (AdjoinRoot f) := hf.finite_adjoinRoot
  have : Finite (AdjoinRoot f) := Module.finite_of_finite K
  obtain ⟨a, b, hab⟩ : IsCoprime X f :=
    irreducible_X.coprime_iff_not_dvd.2 fun hX => h0 (X_dvd_iff.1 hX)
  have hunit : IsUnit (AdjoinRoot.root f) := by
    have e := congrArg (AdjoinRoot.mk f) hab
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one,
      AdjoinRoot.mk_X] at e
    exact .of_mul_eq_one_right _ e
  rw [← hunit.unit_spec, orderOf_units]
  exact (isOfFinOrder_of_finite _).orderOf_pos

/-- **Over a finite field, a sequence is ultimately periodic exactly when its minimal polynomial
is nonzero.** -/
theorem leastPeriod_pos_iff_minpoly_ne_zero [Finite K] {u : ℕ → K} :
    0 < leastPeriod u ↔ minpoly u ≠ 0 := by
  constructor
  · intro h
    obtain ⟨n₀, hn₀⟩ := leastPeriod_dvd_iff.1 (dvd_refl (leastPeriod u))
    exact minpoly_ne_zero (mul_ne_zero (pow_ne_zero n₀ X_ne_zero) (X_pow_sub_C_ne_zero h 1))
      (aeval_shift_X_pow_mul_sub_one_iff.2 hn₀)
  · intro h
    rw [leastPeriod_eq_polyOrder, polyOrder]
    have hg_monic : (minpoly u /ₘ X ^ (minpoly u).natTrailingDegree).Monic :=
      Monic.of_mul_monic_left (monic_X_pow _)
        ((X_pow_natTrailingDegree_mul_divByMonic (minpoly u)).symm ▸ monic_minpoly h)
    have hg0 : (minpoly u /ₘ X ^ (minpoly u).natTrailingDegree).coeff 0 ≠ 0 := by
      rw [coeff_zero_divByMonic_X_pow_natTrailingDegree]
      exact trailingCoeff_ne_zero.2 h
    exact orderOf_root_pos_of_coeff_zero_ne_zero hg_monic hg0

/-- **Over a finite field, the preperiod of any sequence equals the trailing degree of its minimal
polynomial** (with both sides equal to `⊤` when `minpoly u = 0`). -/
theorem preperiod_eq_trailingDegree [Finite K] (u : ℕ → K) :
    preperiod u = (minpoly u).trailingDegree := by
  by_cases h : minpoly u = 0
  · rw [h, trailingDegree_zero]
    simp only [preperiod, iInf_eq_top]
    intro n₀ ⟨r, hr, hper⟩
    exact absurd (leastPeriod_pos_iff_minpoly_ne_zero.1
      (leastPeriod_pos_iff.2 ⟨r, hr, n₀, hper⟩)) (not_not.2 h)
  · exact preperiod_eq_trailingDegree_of_leastPeriod_pos
      (leastPeriod_pos_iff_minpoly_ne_zero.2 h)

/-- **The ultimate least period of a sum of sequences with coprime minimal polynomials is the least
common multiple of their ultimate least periods**, the two-summand case of
[Lidl and Niederreiter, Theorem 8.59, p. 428][LidlNiederreiter1997]. Holds over any field `K` and
for preperiodic as well as purely periodic summands; `leastPeriod_sum_of_pairwise_isCoprime` states
the finite-sum form. -/
theorem leastPeriod_add_of_isCoprime {u v : ℕ → K} (h : IsCoprime (minpoly u) (minpoly v)) :
    leastPeriod (u + v) = (leastPeriod u).lcm (leastPeriod v) := by
  rw [leastPeriod_eq_polyOrder, leastPeriod_eq_polyOrder, leastPeriod_eq_polyOrder,
    minpoly_add_of_isCoprime h, polyOrder_mul_of_isCoprime h]

/-- **The ultimate least period of a finite sum of sequences with pairwise coprime minimal
polynomials is the least common multiple of their ultimate least periods**, after
[Lidl and Niederreiter, Theorem 8.59, p. 428][LidlNiederreiter1997]. Holds over any field `K` and
for arbitrary finite sums of preperiodic or purely periodic sequences (with `0` when some summand
is not ultimately periodic). -/
theorem leastPeriod_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι) (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    leastPeriod (∑ i ∈ s, u i) = s.lcm fun i => leastPeriod (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.lcm_empty]
    exact Nat.dvd_one.1 (leastPeriod_dvd_iff.2 ⟨0, fun _ _ => rfl⟩)
  | insert i s hi ih =>
    have hc : IsCoprime (minpoly (u i)) (minpoly (∑ j ∈ s, u j)) := by
      rw [minpoly_sum_of_pairwise_isCoprime s u (h.mono (by simp))]
      exact IsCoprime.prod_right fun j hj =>
        h (by simp) (by simp [hj]) fun hij => hi (hij ▸ hj)
    rw [Finset.sum_insert hi, Finset.lcm_insert, leastPeriod_add_of_isCoprime hc,
      ih (h.mono (by simp))]
    rfl

/-! ### Purely periodic corollaries -/

/-- When `(minpoly u).coeff 0 = 0`, `u` has no positive pure period. -/
private theorem minimalPeriod_shift_eq_zero_of_coeff_zero {u : ℕ → K}
    (h0 : (minpoly u).coeff 0 = 0) : Function.minimalPeriod shift u = 0 := by
  by_contra hne
  have hpos : 0 < Function.minimalPeriod shift u := Nat.pos_of_ne_zero hne
  have hu := isPeriodicPt_shift_iff.1 (Function.isPeriodicPt_minimalPeriod shift u)
  have hX := (X_dvd_iff.2 h0).trans (minpoly_dvd_X_pow_sub_one hu)
  rw [X_dvd_iff] at hX
  simp [coeff_X_pow, hpos.ne] at hX

/-- When `f.coeff 0 = 0`, `AdjoinRoot.root f` has multiplicative order `0`. -/
private theorem orderOf_root_eq_zero_of_coeff_zero {f : K[X]} (h0 : f.coeff 0 = 0) :
    orderOf (AdjoinRoot.root f) = 0 := by
  by_contra hne
  have hpos : 0 < orderOf (AdjoinRoot.root f) := Nat.pos_of_ne_zero hne
  have hdvd : f ∣ X ^ orderOf (AdjoinRoot.root f) - 1 := by
    rw [← AdjoinRoot.mk_eq_mk, map_pow, map_one, ← AdjoinRoot.root]
    exact pow_orderOf_eq_one _
  have hX := (X_dvd_iff.2 h0).trans hdvd
  rw [X_dvd_iff] at hX
  simp [coeff_X_pow, hpos.ne] at hX

/-- **When the minimal polynomial has nonzero constant term, pure and ultimate least periods
coincide.** Without the constant-term hypothesis this fails: over `𝔽₂` the impulse `1, 0, 0, …`
has `minpoly = X`, pure period `0`, and ultimate `leastPeriod = 1`. -/
theorem minimalPeriod_shift_eq_leastPeriod {u : ℕ → K} (h0 : (minpoly u).coeff 0 ≠ 0) :
    Function.minimalPeriod shift u = leastPeriod u := by
  by_cases hpos : 0 < leastPeriod u
  · have hpre : preperiod u ≤ (0 : ℕ) := by
      rw [preperiod_eq_trailingDegree_of_leastPeriod_pos hpos,
        trailingDegree_eq_natTrailingDegree (fun hz => h0 (by rw [hz, coeff_zero])),
        natTrailingDegree_eq_zero.2 (Or.inr h0), Nat.cast_zero]
    have hper : Function.Periodic u (leastPeriod u) := fun n =>
      periodic_of_preperiod_le hpre n (Nat.zero_le n)
    have h1 : Function.minimalPeriod shift u ∣ leastPeriod u :=
      (isPeriodicPt_shift_iff.2 hper).minimalPeriod_dvd
    have h2 : leastPeriod u ∣ Function.minimalPeriod shift u :=
      leastPeriod_dvd_iff.2 ⟨0, fun n _ =>
        isPeriodicPt_shift_iff.1 (Function.isPeriodicPt_minimalPeriod shift u) n⟩
    exact Nat.dvd_antisymm h1 h2
  · have hz : leastPeriod u = 0 := Nat.eq_zero_of_not_pos hpos
    rw [hz]
    by_contra hne
    have hmpos : 0 < Function.minimalPeriod shift u := Nat.pos_of_ne_zero hne
    have hper := isPeriodicPt_shift_iff.1 (Function.isPeriodicPt_minimalPeriod shift u)
    exact hpos (leastPeriod_pos_iff.2 ⟨Function.minimalPeriod shift u, hmpos, 0, fun n _ => hper n⟩)

/-- **Purely periodic corollary of `Cslib.LinearRecurringSeq.leastPeriod_eq_polyOrder`**: the least
period of pure periodicity of `u` equals `orderOf (AdjoinRoot.root (minpoly u))` (both sides are
`0` whenever `X ∣ minpoly u`). For the general ultimately periodic statement of
[Lidl and Niederreiter, Theorem 8.44, p. 420][LidlNiederreiter1997], use
`Cslib.LinearRecurringSeq.leastPeriod_eq_polyOrder`. -/
theorem minimalPeriod_shift_eq_orderOf (u : ℕ → K) :
    Function.minimalPeriod shift u = orderOf (AdjoinRoot.root (minpoly u)) := by
  by_cases h0 : (minpoly u).coeff 0 = 0
  · rw [minimalPeriod_shift_eq_zero_of_coeff_zero h0, orderOf_root_eq_zero_of_coeff_zero h0]
  · rw [minimalPeriod_shift_eq_leastPeriod h0, leastPeriod_eq_polyOrder, polyOrder_eq_orderOf h0]

/-- **Over a finite field, a sequence is purely periodic exactly when its minimal polynomial has
nonzero constant term.** The minimal polynomial is then nonzero, since `(0 : K[X]).coeff 0 = 0`. -/
theorem minimalPeriod_shift_pos_iff [Finite K] {u : ℕ → K} :
    0 < Function.minimalPeriod shift u ↔ (minpoly u).coeff 0 ≠ 0 := by
  constructor
  · intro h h0
    rw [minimalPeriod_shift_eq_zero_of_coeff_zero h0] at h
    exact lt_irrefl 0 h
  · intro h0
    rw [minimalPeriod_shift_eq_leastPeriod h0, leastPeriod_pos_iff_minpoly_ne_zero]
    exact fun hz => h0 (by rw [hz, coeff_zero])

/-- **Purely periodic corollary of `Cslib.LinearRecurringSeq.leastPeriod_add_of_isCoprime`**: for
coprime minimal polynomials, the least period of pure periodicity of `u + v` is the lcm of theirs
(`0` when either summand is not purely periodic). For the general ultimately periodic statement of
[Lidl and Niederreiter, Theorem 8.59, p. 428][LidlNiederreiter1997], use
`Cslib.LinearRecurringSeq.leastPeriod_add_of_isCoprime`. -/
theorem minimalPeriod_shift_add_of_isCoprime {u v : ℕ → K}
    (h : IsCoprime (minpoly u) (minpoly v)) :
    Function.minimalPeriod shift (u + v) =
      (Function.minimalPeriod shift u).lcm (Function.minimalPeriod shift v) := by
  by_cases hu : (minpoly u).coeff 0 = 0
  · rw [minimalPeriod_shift_eq_zero_of_coeff_zero
      (by rw [minpoly_add_of_isCoprime h, mul_coeff_zero, hu, zero_mul]),
      minimalPeriod_shift_eq_zero_of_coeff_zero hu, Nat.lcm_zero_left]
  · by_cases hv : (minpoly v).coeff 0 = 0
    · rw [minimalPeriod_shift_eq_zero_of_coeff_zero
        (by rw [minpoly_add_of_isCoprime h, mul_coeff_zero, hv, mul_zero]),
        minimalPeriod_shift_eq_zero_of_coeff_zero hv, Nat.lcm_zero_right]
    · rw [minimalPeriod_shift_eq_leastPeriod (by
          rw [minpoly_add_of_isCoprime h, mul_coeff_zero]
          exact mul_ne_zero hu hv),
        minimalPeriod_shift_eq_leastPeriod hu, minimalPeriod_shift_eq_leastPeriod hv,
        leastPeriod_add_of_isCoprime h]

/-- **Purely periodic corollary of
`Cslib.LinearRecurringSeq.leastPeriod_sum_of_pairwise_isCoprime`**: for pairwise coprime minimal
polynomials, the least period of pure periodicity of a finite sum is the lcm of theirs (`0` when
any summand is not purely periodic). For the general ultimately periodic statement of
[Lidl and Niederreiter, Theorem 8.59, p. 428][LidlNiederreiter1997], use
`Cslib.LinearRecurringSeq.leastPeriod_sum_of_pairwise_isCoprime`. -/
theorem minimalPeriod_shift_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    Function.minimalPeriod shift (∑ i ∈ s, u i) =
      s.lcm fun i => Function.minimalPeriod shift (u i) := by
  classical
  by_cases h0 : ∀ i ∈ s, (minpoly (u i)).coeff 0 ≠ 0
  · have hsum : (minpoly (∑ i ∈ s, u i)).coeff 0 ≠ 0 := by
      rw [minpoly_sum_of_pairwise_isCoprime s u h, coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_ne_zero_iff.2 fun i hi => by
        rw [← coeff_zero_eq_eval_zero]
        exact h0 i hi
    rw [minimalPeriod_shift_eq_leastPeriod hsum, leastPeriod_sum_of_pairwise_isCoprime s u h]
    exact Finset.lcm_congr rfl fun i hi => (minimalPeriod_shift_eq_leastPeriod (h0 i hi)).symm
  · push Not at h0
    obtain ⟨i₀, hi₀, hi₀0⟩ := h0
    have hsum : (minpoly (∑ i ∈ s, u i)).coeff 0 = 0 := by
      rw [minpoly_sum_of_pairwise_isCoprime s u h, coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_eq_zero hi₀ (by
        rw [← coeff_zero_eq_eval_zero]
        exact hi₀0)
    rw [minimalPeriod_shift_eq_zero_of_coeff_zero hsum]
    exact (zero_dvd_iff.1
      (minimalPeriod_shift_eq_zero_of_coeff_zero hi₀0 ▸ Finset.dvd_lcm hi₀)).symm

/-- **Periodic sequences**: on an `N`-periodic sequence, `aeval shift p u` is `N`-periodic, so it
vanishes once its first `N` terms do. -/
theorem aeval_shift_eq_zero_of_periodic {u : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hu : Function.Periodic u N) {p : K[X]} (h : ∀ n < N, aeval shift p u n = 0) :
    aeval shift p u = 0 := by
  have hper : Function.Periodic (aeval shift p u) N := fun n => by
    simp only [aeval_shift_apply, Nat.add_right_comm n N, hu _]
  funext n
  rw [← hper.map_mod_nat n]
  exact h _ (Nat.mod_lt _ hN)

end Cslib.LinearRecurringSeq
