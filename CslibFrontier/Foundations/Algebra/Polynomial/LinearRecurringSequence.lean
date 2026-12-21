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
import CslibFrontier.Foundations.FieldTheory.Finite.PolynomialExponent
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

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
  induction i generalizing u <;>
    simp only [pow_zero, pow_succ, one_apply_eq_self, mul_apply_eq_comp, add_zero, *]
  rfl

/-- **A polynomial in the shift**: term `n` of `aeval shift p u` is `∑ cᵢ u (n + i)`. -/
theorem aeval_shift_apply (p : K[X]) (u : ℕ → K) (n : ℕ) :
    aeval shift p u n = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (n + i) := by
  simp [aeval_eq_sum_range, shift_pow_apply]

/-- **Mathlib's linear recurrences are annihilation by the characteristic polynomial**: `u`
solves the recurrence `E` exactly when `E.charPoly` annihilates it. -/
theorem _root_.LinearRecurrence.isSolution_iff_aeval_shift (E : LinearRecurrence K)
    (u : ℕ → K) : E.IsSolution u ↔ aeval shift E.charPoly u = 0 := by
  simp only [funext_iff, LinearRecurrence.IsSolution, LinearRecurrence.charPoly, map_sub,
    map_sum, aeval_monomial, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
    mul_apply_eq_comp, Module.algebraMap_end_apply, map_one, one_apply_eq_self,
    Pi.smul_apply, smul_eq_mul, shift_pow_apply, sub_eq_zero]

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
  rw [annIdeal, Ideal.mem_torsionOf_iff, ← Module.AEval.of_aeval_smul, LinearEquiv.map_eq_zero_iff]
  rfl

/-- **The minimal polynomial** of a sequence: the monic generator of its annihilating ideal, or
`0` when only `0` annihilates it. -/
noncomputable def minpoly (u : ℕ → K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (annIdeal u)
  g * C g.leadingCoeff⁻¹

theorem span_minpoly (u : ℕ → K) : Ideal.span {minpoly u} = annIdeal u := by
  rcases eq_or_ne (Submodule.IsPrincipal.generator (annIdeal u)) 0 with h | h
  · simpa [minpoly, h] using ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).2 h).symm
  · rw [minpoly, Ideal.span_singleton_mul_right_unit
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

/-- Applying `aeval shift (minpoly u)` after any polynomial in `shift` annihilates `u`. -/
private theorem aeval_minpoly_aeval_shift (u : ℕ → K) (p : K[X]) :
    aeval shift (minpoly u) (aeval shift p u) = 0 := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, aeval_minpoly, map_zero]

/-- A nonzero minimal polynomial is monic. -/
theorem monic_minpoly {u : ℕ → K} (h : minpoly u ≠ 0) : (minpoly u).Monic :=
  monic_mul_leadingCoeff_inv (mul_ne_zero_iff.1 h).1

/-- A sequence with a nonzero annihilating polynomial has a nonzero minimal polynomial. -/
theorem minpoly_ne_zero {u : ℕ → K} {p : K[X]} (hp : p ≠ 0) (h : aeval shift p u = 0) :
    minpoly u ≠ 0 := fun h0 => hp (zero_dvd_iff.1 (h0 ▸ minpoly_dvd_iff.2 h))

/-- The minimal polynomial is `1` exactly for the zero sequence. -/
theorem minpoly_eq_one_iff {u : ℕ → K} : minpoly u = 1 ↔ u = 0 :=
  ⟨fun h => by simpa [h] using aeval_minpoly u, fun h => h ▸
    eq_one_of_monic_natDegree_zero (monic_minpoly (minpoly_ne_zero one_ne_zero (map_zero _)))
      (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (minpoly_dvd_iff.2 (map_zero _))))⟩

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
    (hpu : aeval shift p u = 0) (hu : u ≠ 0) : minpoly u = p :=
  let ⟨_, hr⟩ := minpoly_dvd_iff.2 hpu
  have hm := monic_minpoly (minpoly_ne_zero hpm.ne_zero hpu)
  (hp.isUnit_or_isUnit hr).elim (fun h => absurd (minpoly_eq_one_iff.1 (hm.isUnit_iff.1 h)) hu)
    fun h => eq_of_monic_of_associated hm hpm ⟨h.unit, hr.symm⟩

/-- The shift register `E` started from the state `init` has minimal polynomial
`E.charPoly` when that polynomial is irreducible and the state is nonzero. -/
theorem minpoly_mkSol_of_irreducible (E : LinearRecurrence K) (hE : Irreducible E.charPoly)
    {init : Fin E.order → K} (hinit : init ≠ 0) : minpoly (E.mkSol init) = E.charPoly :=
  minpoly_eq_of_irreducible hE E.charPoly_monic
    ((E.isSolution_iff_aeval_shift _).1 (E.is_sol_mkSol init))
    fun h => hinit (funext fun i => by simpa [h] using (E.mkSol_eq_init init i).symm)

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
    minpoly (u + v) ∣ p :=
  minpoly_dvd_iff.2 (by rw [map_add, minpoly_dvd_iff.1 hu, minpoly_dvd_iff.1 hv, add_zero])

/-- `minpoly (u + v) * minpoly v` annihilates `u = (u + v) - v`. -/
private theorem aeval_minpoly_add_mul_minpoly (u v : ℕ → K) :
    aeval shift (minpoly (u + v) * minpoly v) u = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, u = w - v := ⟨u + v, (add_sub_cancel_right u v).symm⟩
  rw [sub_add_cancel, map_sub, mul_comm, map_mul, mul_apply_eq_comp, aeval_minpoly w, map_zero,
    zero_sub, mul_apply_eq_comp, aeval_minpoly_aeval_shift, neg_zero]

/-- **Linear complexity is subadditive** for sequences with nonzero minimal polynomials. The
hypotheses keep out the junk value `0` of a sequence with no nonzero annihilating polynomial,
whose true linear complexity is infinite. -/
theorem linearComplexity_add_le {u v : ℕ → K} (hu : minpoly u ≠ 0) (hv : minpoly v ≠ 0) :
    linearComplexity (u + v) ≤ linearComplexity u + linearComplexity v :=
  natDegree_mul hu hv ▸
    natDegree_le_of_dvd (minpoly_add_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) (mul_ne_zero hu hv)

/-- **For coprime minimal polynomials, the minimal polynomial of the sum is their product**,
after [Lidl and Niederreiter, Theorem 8.57, p. 426][LidlNiederreiter1997]. The source states it
for linear recurring sequences over a finite field; here `K` is any field, and a minimal
polynomial may be `0` (then `IsCoprime` forces the other sequence to be `0`). -/
theorem minpoly_add_of_isCoprime {u v : ℕ → K} (h : IsCoprime (minpoly u) (minpoly v)) :
    minpoly (u + v) = minpoly u * minpoly v := by
  have hab : minpoly u * minpoly v ∣ minpoly (u + v) := h.mul_dvd
    (h.dvd_of_dvd_mul_right (minpoly_dvd_iff.2 (aeval_minpoly_add_mul_minpoly u v)))
    (h.symm.dvd_of_dvd_mul_right
      (minpoly_dvd_iff.2 (add_comm v u ▸ aeval_minpoly_add_mul_minpoly v u)))
  rcases eq_or_ne (minpoly u * minpoly v) 0 with h0 | h0
  · exact (zero_dvd_iff.1 (h0 ▸ hab)).trans h0.symm
  · exact minpoly_eq_of_dvd ((monic_minpoly (left_ne_zero_of_mul h0)).mul
      (monic_minpoly (right_ne_zero_of_mul h0)))
      (minpoly_dvd_iff.1 (minpoly_add_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))) hab

/-- **For coprime minimal polynomials, linear complexity is additive.** When either minimal
polynomial is `0`, `IsCoprime` forces the other to be a unit (hence degree `0`) and the sum also
has minimal polynomial `0`, giving `0 = 0 + 0`. -/
theorem linearComplexity_add_of_isCoprime {u v : ℕ → K} (h : IsCoprime (minpoly u) (minpoly v)) :
    linearComplexity (u + v) = linearComplexity u + linearComplexity v := by
  rcases eq_or_ne (minpoly u) 0 with hu | hu
  · simp [linearComplexity, minpoly_add_of_isCoprime h, hu,
      natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 (hu ▸ h))]
  rcases eq_or_ne (minpoly v) 0 with hv | hv
  · simp [linearComplexity, minpoly_add_of_isCoprime h, hv,
      natDegree_eq_zero_of_isUnit (isCoprime_zero_right.1 (hv ▸ h))]
  simp only [linearComplexity, minpoly_add_of_isCoprime h, natDegree_mul hu hv]

/-- Induction schema for invariants that turn pairwise-coprime sums into a `Finset` fold. -/
private theorem pairwise_isCoprime_sum_rec {ι α : Type*} {op : α → α → α} {e : α}
    {f : (ℕ → K) → α} (h0 : f 0 = e)
    (hadd : ∀ u v, IsCoprime (minpoly u) (minpoly v) → f (u + v) = op (f u) (f v))
    {fold : Finset ι → (ι → α) → α} (hfold0 : ∀ g, fold ∅ g = e)
    (hfoldi : ∀ [DecidableEq ι] (i : ι) (s : Finset ι), i ∉ s → ∀ g,
      fold (insert i s) g = op (g i) (fold s g))
    (s : Finset ι) (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    minpoly (∑ i ∈ s, u i) = ∏ i ∈ s, minpoly (u i) ∧
      f (∑ i ∈ s, u i) = fold s (fun i => f (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minpoly_eq_one_iff, h0, hfold0]
  | insert i s hi ih =>
    obtain ⟨ihm, ihf⟩ := ih (h.mono (by simp))
    have hc : IsCoprime (minpoly (u i)) (minpoly (∑ j ∈ s, u j)) :=
      ihm ▸ IsCoprime.prod_right fun j hj => h (by simp) (by simp [hj]) fun hij => hi (hij ▸ hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, hfoldi i s hi, minpoly_add_of_isCoprime hc,
      hadd _ _ hc, ihm, ihf]
    exact ⟨rfl, rfl⟩

/-- **The minimal polynomial of a finite sum** of sequences with pairwise coprime minimal
polynomials is their product, after [Lidl and Niederreiter, Theorem 8.57][LidlNiederreiter1997].
As in `Cslib.LinearRecurringSeq.minpoly_add_of_isCoprime`, `K` is any field and the minimal
polynomials may be `0`. -/
theorem minpoly_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    minpoly (∑ i ∈ s, u i) = ∏ i ∈ s, minpoly (u i) :=
  (pairwise_isCoprime_sum_rec (op := fun _ _ => ()) (e := ()) (f := fun _ => ())
    (fold := fun _ _ => ()) rfl (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) s u h).1

/-- **The linear complexity of a finite sum** of sequences with pairwise coprime minimal
polynomials is the sum of theirs. Whenever some summand has minimal polynomial `0`, pairwise
coprimality forces every other summand's minimal polynomial to be a unit of degree `0` and the
sum's minimal polynomial to be `0`, giving `0 = ∑ 0`. -/
theorem linearComplexity_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    linearComplexity (∑ i ∈ s, u i) = ∑ i ∈ s, linearComplexity (u i) :=
  (pairwise_isCoprime_sum_rec (op := (· + ·)) (e := 0) (fold := fun t g => ∑ i ∈ t, g i)
    (by simp [linearComplexity, minpoly_eq_one_iff.2 rfl])
    (fun _ _ => linearComplexity_add_of_isCoprime) (fun _ => Finset.sum_empty)
    (fun _ _ hi _ => Finset.sum_insert hi) s u h).2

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
  have hmin (i : ι) (hi : i ∈ s) : minpoly (u i) = p i :=
    minpoly_eq_of_irreducible (hirr i hi) (hmonic i hi) (hpu i hi) (hu i hi)
  have h₁ : minpoly (∑ i ∈ s, u i) = ∏ i ∈ s, p i :=
    (minpoly_sum_of_pairwise_isCoprime s u fun i hi j hj hij => by
      change IsCoprime (minpoly (u i)) (minpoly (u j))
      rw [hmin i hi, hmin j hj, (hirr i hi).coprime_iff_not_dvd,
        (hirr i hi).dvd_irreducible_iff_associated (hirr j hj)]
      exact fun ha => hij (hinj hi hj (eq_of_monic_of_associated (hmonic i hi) (hmonic j hj) ha)))
    |>.trans (Finset.prod_congr rfl hmin)
  exact ⟨h₁, by rw [linearComplexity, h₁, natDegree_prod _ _ fun i hi => (hirr i hi).ne_zero]⟩

/-! ### Sequences annihilated by a monic polynomial -/

/-- Term `n` of `aeval shift p u` as a sum over any range that covers the coefficients of `p`. -/
private theorem aeval_shift_apply_of_natDegree_lt {p : K[X]} {N : ℕ} (hp : p.natDegree < N)
    (u : ℕ → K) (n : ℕ) :
    aeval shift p u n = ∑ i ∈ Finset.range N, p.coeff i * u (n + i) := by
  rw [aeval_shift_apply]
  exact Finset.sum_subset (Finset.range_subset_range.2 hp) fun i _ hi => by
    rw [coeff_eq_zero_of_natDegree_lt (by grind), zero_mul]

/-- Term `j` of `aeval shift p u` depends only on the terms of `u` in the window
`j, …, j + deg p`. -/
theorem aeval_shift_apply_congr {p : K[X]} {u v : ℕ → K} {j : ℕ}
    (h : ∀ i ≤ p.natDegree, u (j + i) = v (j + i)) : aeval shift p u j = aeval shift p v j := by
  rw [aeval_shift_apply, aeval_shift_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

/-- **A monic polynomial determines the first `n` terms from the first `d`**: if a monic `m` of
degree `d` annihilates the windows of `w` that end before `n`, and the first `d` terms of `w`
vanish, then every term of `w` before `n` vanishes. -/
theorem eq_zero_of_monic_of_lt {w : ℕ → K} {m : K[X]} (hm : m.Monic) {n : ℕ}
    (hmw : ∀ j, j + m.natDegree < n → aeval shift m w j = 0)
    (hinit : ∀ j < m.natDegree, w j = 0) : ∀ j < n, w j = 0 := fun j =>
  Nat.strong_induction_on j fun j ih hj =>
    if hjd : j < m.natDegree then hinit j hjd else by
      have h := hmw (j - m.natDegree) (by omega)
      rwa [aeval_shift_apply, Finset.sum_range_succ, coeff_natDegree, hm.leadingCoeff, one_mul,
        Nat.sub_add_cancel (by omega), Finset.sum_eq_zero fun i hi => by
          rw [ih _ (by grind) (by grind), mul_zero], zero_add] at h

/-- A sequence annihilated by a monic `m` of degree `d` whose first `d` terms vanish is `0`. -/
theorem eq_zero_of_monic {w : ℕ → K} {m : K[X]} (hm : m.Monic) (hmw : aeval shift m w = 0)
    (hinit : ∀ j < m.natDegree, w j = 0) : w = 0 :=
  funext fun j => eq_zero_of_monic_of_lt hm (n := j + 1) (fun i _ => congrFun hmw i) hinit j
    (Nat.lt_succ_self j)

/-- The product of the minimal polynomials of `u` and `v` annihilates `u - v`. -/
private theorem aeval_minpoly_mul_minpoly_sub (u v : ℕ → K) :
    aeval shift (minpoly u * minpoly v) (u - v) = 0 := by
  rw [map_sub, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, aeval_minpoly v, map_zero, sub_zero,
    aeval_minpoly_aeval_shift]

/-- **Two sequences with nonzero minimal polynomials that agree on their first
`linearComplexity u + linearComplexity v` terms are equal**: the product of the minimal
polynomials, monic of that degree, annihilates the difference. -/
theorem eq_of_forall_lt_linearComplexity_add {u v : ℕ → K} (hu : minpoly u ≠ 0)
    (hv : minpoly v ≠ 0) (h : ∀ j < linearComplexity u + linearComplexity v, u j = v j) :
    u = v :=
  sub_eq_zero.1 <| eq_zero_of_monic ((monic_minpoly hu).mul (monic_minpoly hv))
    (aeval_minpoly_mul_minpoly_sub u v) fun j hj => sub_eq_zero.2 (h j (natDegree_mul hu hv ▸ hj))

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
    minpoly (aeval shift p u) ∣ minpoly u :=
  minpoly_dvd_iff.2 (aeval_minpoly_aeval_shift u p)

/-- The minimal polynomial of a shifted sequence `n ↦ u (n + m)` divides that of `u`. -/
theorem minpoly_shift_dvd (u : ℕ → K) (m : ℕ) : minpoly (fun n => u (n + m)) ∣ minpoly u :=
  (funext fun n => by rw [map_pow, aeval_X, shift_pow_apply] :
    (fun n => u (n + m)) = aeval shift (X ^ m : K[X]) u) ▸ minpoly_aeval_shift_dvd u _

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
  induction m with
  | zero => exact funext fun n => by simpa using h n
  | succ m ih => exact ih fun n => (mul_eq_zero.1 <| by
      have e := congrFun hfw (n + m)
      rwa [aeval_shift_apply, Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
        rw [show n + m + (i + 1) = n + i + (m + 1) by omega, h, mul_zero],
        zero_add, add_zero, Pi.zero_apply] at e).resolve_left hf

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
  have hs (w : ℕ → K) (hw : (minpoly w).coeff 0 ≠ 0) :
      minpoly (fun n => w (n + m)) ≠ 0 ∧
        linearComplexity (fun n => w (n + m)) ≤ linearComplexity w :=
    have hw0 : minpoly w ≠ 0 := fun h0 => hw (h0 ▸ coeff_zero 0)
    ⟨ne_zero_of_dvd_ne_zero hw0 (minpoly_shift_dvd w m),
      natDegree_le_of_dvd (minpoly_shift_dvd w m) hw0⟩
  have e := eq_of_forall_lt_two_mul (hs u hu).1 (hs v hv).1 ((hs u hu).2.trans huk)
    ((hs v hv).2.trans hvk) fun j hj => by simpa only [add_comm j m] using h j hj
  exact sub_eq_zero.1 <| eq_zero_of_coeff_zero_ne_zero
    (mul_coeff_zero (minpoly u) (minpoly v) ▸ mul_ne_zero hu hv)
    (aeval_minpoly_mul_minpoly_sub u v) (m := m) fun n => sub_eq_zero.2 (congrFun e n)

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
      (hu : E.IsSolution u) : (minpoly u).coeff 0 ≠ 0 ∧ linearComplexity u ≤ E.order :=
    let ⟨r, hr⟩ := minpoly_dvd_iff.2 ((E.isSolution_iff_aeval_shift u).1 hu)
    ⟨fun h0 => hE (by rw [hr, mul_coeff_zero, h0, zero_mul]),
      natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order ▸
        natDegree_le_of_dvd ⟨r, hr⟩ E.charPoly_monic.ne_zero⟩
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
    hankel u d = hankel v d :=
  Matrix.ext fun _ _ => h _ (by omega)

/-- **Hankel matrices larger than the linear complexity are singular**, the forward direction of
[Lidl and Niederreiter, Theorem 8.75, pp. 438–439][LidlNiederreiter1997], pairing with
`Cslib.LinearRecurringSeq.det_hankel_ne_zero` at `r = L` (after
[Theorem 8.51, pp. 422–423][LidlNiederreiter1997]). The coefficients of `minpoly u` form a
nonzero vector in the right kernel of `hankel u r`. The hypothesis `minpoly u ≠ 0` is essential: a
sequence with no nonzero annihilating polynomial has junk value `linearComplexity u = 0 < 1`, yet
`(hankel u 1).det = u 0` can be nonzero. -/
theorem det_hankel_eq_zero {u : ℕ → K} (h : minpoly u ≠ 0) {r : ℕ}
    (hr : linearComplexity u < r) : (hankel u r).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun k : Fin r => (minpoly u).coeff k, fun hc =>
    one_ne_zero <| by
      simpa only [Pi.zero_apply, linearComplexity, coeff_natDegree, (monic_minpoly h).leadingCoeff]
        using congrFun hc ⟨linearComplexity u, hr⟩,
    (hankel_mulVec_coeff u hr).trans (funext fun j => congrFun (aeval_minpoly u) j)⟩

/-- **A Hankel certificate for the minimal polynomial**: a monic annihilating polynomial `m` of
degree `d` is the minimal polynomial when the `d × d` Hankel matrix of the sequence has a left
inverse `G`. A polynomial of lower degree that annihilated the sequence would give a nonzero
vector in the kernel of the Hankel matrix. -/
theorem minpoly_eq_of_hankel {u : ℕ → K} {m : K[X]} (hm : m.Monic) (hmu : aeval shift m u = 0)
    {G : Matrix (Fin m.natDegree) (Fin m.natDegree) K} (hG : G * hankel u m.natDegree = 1) :
    minpoly u = m :=
  have hu := minpoly_ne_zero hm.ne_zero hmu
  (eq_of_monic_of_dvd_of_natDegree_le (monic_minpoly hu) hm (minpoly_dvd_iff.2 hmu) <|
    not_lt.1 fun hlt => zero_ne_one <| by
      simpa only [Matrix.det_mul, Matrix.det_one, det_hankel_eq_zero hu hlt, mul_zero] using
        congrArg Matrix.det hG).symm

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
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let q := (degreeLTEquiv K (linearComplexity u)).symm c
  have hcq : (fun k : Fin (linearComplexity u) => q.val.coeff k) = c :=
    (degreeLTEquiv K _).apply_symm_apply c
  have hq0 : q.val ≠ 0 := fun h0 => hc0 (hcq.symm.trans (funext fun _ => by simp [h0]))
  have hqd : q.val.natDegree < linearComplexity u :=
    (natDegree_lt_iff_degree_lt hq0).2 (mem_degreeLT.1 q.property)
  exact hq0 <| eq_zero_of_dvd_of_natDegree_lt (minpoly_dvd_iff.2 <| eq_zero_of_monic
    (monic_minpoly h) (aeval_minpoly_aeval_shift u q.val) fun j hj =>
      (congrFun (hankel_mulVec_coeff u hqd) ⟨j, hj⟩).symm.trans
        (hcq.symm ▸ congrFun hc ⟨j, hj⟩)) hqd

/-- **The Hankel certificate is complete**: a monic `m` is the minimal polynomial exactly when it
annihilates the sequence and the Hankel matrix of its degree has a left inverse. -/
theorem minpoly_eq_iff_hankel {u : ℕ → K} {m : K[X]} (hm : m.Monic) :
    minpoly u = m ↔ aeval shift m u = 0 ∧
      ∃ G : Matrix (Fin m.natDegree) (Fin m.natDegree) K, G * hankel u m.natDegree = 1 :=
  ⟨fun h => h ▸ ⟨aeval_minpoly u, _, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.2 (det_hankel_ne_zero (h ▸ hm.ne_zero)))⟩,
    fun ⟨hmu, _, hG⟩ => minpoly_eq_of_hankel hm hmu hG⟩

/-! ### Periods -/

/-- **A sequence is `N`-periodic exactly when `X ^ N - 1` annihilates it.** -/
theorem periodic_iff_aeval_shift {u : ℕ → K} {N : ℕ} :
    Function.Periodic u N ↔ aeval shift (X ^ N - 1 : K[X]) u = 0 := by
  simp only [Function.Periodic, funext_iff, map_sub, map_pow, aeval_X, map_one,
    LinearMap.sub_apply, one_apply_eq_self, shift_pow_apply, sub_eq_zero]

/-- `N`-periodicity of a sequence is `N`-periodicity of the point `u` under the shift. -/
theorem isPeriodicPt_shift_iff {u : ℕ → K} {N : ℕ} :
    Function.IsPeriodicPt shift N u ↔ Function.Periodic u N := by
  simp [Function.IsPeriodicPt, Function.IsFixedPt, Function.Periodic,
    ← FunLike.coe_pow_eq_iterate, funext_iff, shift_pow_apply]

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
  simpa only [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2
    (X_pow_dvd_iff.2 fun _ => coeff_eq_zero_of_lt_natTrailingDegree), zero_add] using
    modByMonic_add_div f (X ^ f.natTrailingDegree)

/-- The constant term of `f /ₘ X ^ f.natTrailingDegree` is the trailing coefficient of `f`. -/
private theorem coeff_zero_divByMonic_X_pow_natTrailingDegree (f : K[X]) :
    (f /ₘ X ^ f.natTrailingDegree).coeff 0 = f.trailingCoeff := by
  simpa only [X_pow_natTrailingDegree_mul_divByMonic, zero_add, trailingCoeff] using
    (coeff_X_pow_mul (f /ₘ X ^ f.natTrailingDegree) f.natTrailingDegree 0).symm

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
  rw [polyOrder, ← dvd_X_pow_sub_one_iff_orderOf_root_dvd]
  refine ⟨fun hg => ⟨f.natTrailingDegree,
    (dvd_of_eq (X_pow_natTrailingDegree_mul_divByMonic f).symm).trans (mul_dvd_mul_left _ hg)⟩,
    fun ⟨k, hk⟩ => ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simpa [pow_ne_zero k X_ne_zero] using hk
  · exact IsCoprime.dvd_of_dvd_mul_left
      ((irreducible_X.coprime_iff_not_dvd.2 fun hX => trailingCoeff_ne_zero.2 hf
        (coeff_zero_divByMonic_X_pow_natTrailingDegree f ▸ X_dvd_iff.1 hX)).pow_left).symm
      ((X_pow_natTrailingDegree_mul_divByMonic f ▸ dvd_mul_left _ _).trans hk)

/-- For a polynomial with nonzero constant term, `polyOrder f` is `orderOf (AdjoinRoot.root f)`. -/
theorem polyOrder_eq_orderOf {f : K[X]} (hf : f.coeff 0 ≠ 0) :
    polyOrder f = orderOf (AdjoinRoot.root f) := by
  rw [polyOrder, natTrailingDegree_eq_zero.2 (Or.inr hf), pow_zero, divByMonic_one]

/-- Multiplying by a power of `X` does not change `polyOrder`. -/
theorem polyOrder_X_pow_mul (k : ℕ) (f : K[X]) : polyOrder (X ^ k * f) = polyOrder f := by
  refine Nat.dvd_right_iff_eq.mp fun e => ?_
  rw [polyOrder_dvd_iff, polyOrder_dvd_iff]
  exact ⟨fun ⟨m, hm⟩ => ⟨m, (dvd_mul_left f (X ^ k)).trans hm⟩, fun ⟨m, hm⟩ => ⟨k + m, by
    rw [pow_add, mul_assoc]
    exact mul_dvd_mul_left (X ^ k) hm⟩⟩

/-- **The order of a product of coprime polynomials is the lcm of their orders**, after
[Lidl and Niederreiter, Theorem 3.9, p. 86][LidlNiederreiter1997]. -/
theorem polyOrder_mul_of_isCoprime {f g : K[X]} (h : IsCoprime f g) :
    polyOrder (f * g) = (polyOrder f).lcm (polyOrder g) := by
  refine Nat.dvd_right_iff_eq.mp fun e => ?_
  rw [Nat.lcm_dvd_iff, polyOrder_dvd_iff, polyOrder_dvd_iff, polyOrder_dvd_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨⟨k, (dvd_mul_right f g).trans hk⟩, ⟨k, (dvd_mul_left g f).trans hk⟩⟩,
    fun ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ => ⟨max k₁ k₂, h.mul_dvd
      (h₁.trans (mul_dvd_mul_right (pow_dvd_pow X (le_max_left k₁ k₂)) _))
      (h₂.trans (mul_dvd_mul_right (pow_dvd_pow X (le_max_right k₁ k₂)) _))⟩⟩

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
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]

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
    refine ⟨fun ⟨k, hk⟩ => ⟨N₀, fun n hn => hk ▸ eq_of_eventually_periodic_mul hN₀ k hn⟩,
      fun ⟨n₀, hn₀⟩ => Nat.dvd_of_mod_eq_zero <| by_contra fun hmod =>
        (Nat.sInf_le (s := S) ⟨Nat.pos_of_ne_zero hmod, max N₀ n₀, fun n hn => by
          have h1 : u (n + r % p + p * (r / p)) = u (n + r % p) :=
            eq_of_eventually_periodic_mul hN₀ (r / p) (by omega)
          rw [Nat.add_assoc, Nat.add_comm (r % p), Nat.div_add_mod, hn₀ n (by omega)] at h1
          exact h1.symm⟩).not_gt (Nat.mod_lt r hp_pos)⟩
  · rw [show leastPeriod u = sInf (∅ : Set ℕ) from
        congrArg sInf (Set.not_nonempty_iff_eq_empty.1 hS), Nat.sInf_empty, zero_dvd_iff]
    exact ⟨fun hr => hr ▸ ⟨0, fun _ _ => rfl⟩,
      fun ⟨n₀, hn₀⟩ => by_contra fun hr0 => hS ⟨r, Nat.pos_of_ne_zero hr0, n₀, hn₀⟩⟩

/-- A sequence has positive `leastPeriod` exactly when it is ultimately periodic. -/
theorem leastPeriod_pos_iff {α : Type*} {u : ℕ → α} :
    0 < leastPeriod u ↔ ∃ r > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, u (n + r) = u n :=
  ⟨fun h => ⟨_, h, leastPeriod_dvd_iff.1 dvd_rfl⟩,
    fun ⟨_, hr, hn₀⟩ => Nat.pos_of_dvd_of_pos (leastPeriod_dvd_iff.2 hn₀) hr⟩

/-- Shifting a sequence does not change its ultimate least period. -/
theorem leastPeriod_shift {α : Type*} (u : ℕ → α) (k : ℕ) :
    leastPeriod (fun n => u (n + k)) = leastPeriod u := by
  refine Nat.dvd_right_iff_eq.mp fun r => ?_
  rw [leastPeriod_dvd_iff, leastPeriod_dvd_iff]
  exact ⟨fun ⟨n₀, hn₀⟩ => ⟨n₀ + k, fun n hn => by
      simpa only [Nat.add_right_comm (n - k) r k, Nat.sub_add_cancel (by omega : k ≤ n)] using
        hn₀ (n - k) (by omega)⟩,
    fun ⟨n₀, hn₀⟩ => ⟨n₀, fun n hn => by
      simpa only [Nat.add_right_comm n r k] using hn₀ (n + k) (by omega)⟩⟩

/-- `preperiod u ≤ m` exactly when `u` is periodic with some positive period from index `m` on. -/
theorem preperiod_le_iff {α : Type*} {u : ℕ → α} {m : ℕ} :
    preperiod u ≤ m ↔ ∃ r > 0, ∀ n ≥ m, u (n + r) = u n :=
  ⟨fun hm => by_contra fun h => absurd (Nat.cast_le.1 <| (le_iInf₂ fun _ ⟨r, hr, hper⟩ =>
    Nat.cast_le.2 <| Nat.succ_le_of_lt <| lt_of_not_ge fun hle =>
      h ⟨r, hr, fun n hn => hper n (hle.trans hn)⟩).trans hm) (Nat.not_succ_le_self m),
    fun h => iInf₂_le m h⟩

/-- A sequence has preperiod `0` exactly when it is purely periodic. -/
theorem preperiod_eq_zero_iff {α : Type*} {u : ℕ → α} :
    preperiod u = 0 ↔ ∃ r > 0, Function.Periodic u r := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, preperiod_le_iff]
  simp [Function.Periodic]

/-- From any index `m` at or past the preperiod, `u` repeats with period `leastPeriod u`. -/
theorem periodic_of_preperiod_le {α : Type*} {u : ℕ → α} {m : ℕ} (hm : preperiod u ≤ m) :
    ∀ n ≥ m, u (n + leastPeriod u) = u n := by
  obtain ⟨r, hr, hper⟩ := preperiod_le_iff.1 hm
  obtain ⟨n₀, hn₀⟩ := (leastPeriod_dvd_iff (u := u)).1 dvd_rfl
  exact fun n hn => by
    rw [← eq_of_eventually_periodic_mul hper n₀ hn,
      ← eq_of_eventually_periodic_mul hper n₀ (by omega : n + leastPeriod u ≥ m),
      Nat.add_right_comm n (leastPeriod u), hn₀ (n + r * n₀) (by nlinarith)]

/-- Annihilation by `X ^ n₀ * (X ^ r - 1)` is `r`-periodicity from index `n₀` on. -/
private theorem aeval_shift_X_pow_mul_sub_one_iff {u : ℕ → K} {n₀ r : ℕ} :
    aeval shift (X ^ n₀ * (X ^ r - 1) : K[X]) u = 0 ↔ ∀ n ≥ n₀, u (n + r) = u n := by
  rw [mul_comm, map_mul, mul_apply_eq_comp, map_pow, aeval_X, ← periodic_iff_aeval_shift]
  exact ⟨fun h n hn => by
      simpa only [shift_pow_apply, Nat.add_right_comm (n - n₀) r n₀, Nat.sub_add_cancel hn] using
        h (n - n₀),
    fun h n => by
      simpa only [shift_pow_apply, Nat.add_right_comm _ r] using h (n + n₀) (Nat.le_add_left _ _)⟩

/-- **The ultimate least period of a sequence is the order of its minimal polynomial**, after
[Lidl and Niederreiter, Theorem 8.44, p. 420][LidlNiederreiter1997]. Over any field `K` and for
every sequence `u : ℕ → K` (purely periodic, preperiodic, or not ultimately periodic),
`leastPeriod u` equals `polyOrder (minpoly u)`, the order of the `X`-free factor of `minpoly u`
(both are `0` when `u` is not ultimately periodic). -/
theorem leastPeriod_eq_polyOrder (u : ℕ → K) :
    leastPeriod u = polyOrder (minpoly u) :=
  Nat.dvd_right_iff_eq.mp fun _ => leastPeriod_dvd_iff.trans <|
    (exists_congr fun _ => by rw [minpoly_dvd_iff, aeval_shift_X_pow_mul_sub_one_iff]).trans
      polyOrder_dvd_iff.symm

private theorem X_not_dvd_X_pow_sub_one {r : ℕ} (hr : 0 < r) : ¬ (X : K[X]) ∣ X ^ r - 1 :=
  fun hX => by simpa [coeff_X_pow, hr.ne] using X_dvd_iff.1 hX

private theorem minpoly_ne_zero_of_leastPeriod_pos {u : ℕ → K} (h : 0 < leastPeriod u) :
    minpoly u ≠ 0 :=
  let ⟨n₀, hn₀⟩ := leastPeriod_dvd_iff.1 dvd_rfl
  minpoly_ne_zero (mul_ne_zero (pow_ne_zero n₀ X_ne_zero) (X_pow_sub_C_ne_zero h 1))
    (aeval_shift_X_pow_mul_sub_one_iff.2 hn₀)

/-- **The preperiod of an ultimately periodic sequence is the trailing degree of its minimal
polynomial**, i.e., the multiplicity of `X` in `minpoly u`. Over an infinite field the hypothesis
`0 < leastPeriod u` is needed: `u n = 2 ^ n` over `ℚ` has `minpoly u = X - 2` (trailing degree `0`)
but `preperiod u = ⊤`. Over a finite field it holds unconditionally
(`Cslib.LinearRecurringSeq.preperiod_eq_trailingDegree`). -/
theorem preperiod_eq_trailingDegree_of_leastPeriod_pos {u : ℕ → K} (h : 0 < leastPeriod u) :
    preperiod u = (minpoly u).trailingDegree := by
  have hle (m : ℕ) : preperiod u ≤ m ↔ (minpoly u).natTrailingDegree ≤ m := by
    rw [preperiod_le_iff]
    refine ⟨fun ⟨r, hr, hper⟩ => ?_, fun hm => ⟨leastPeriod u, h,
      aeval_shift_X_pow_mul_sub_one_iff.1 <| minpoly_dvd_iff.1 <|
        X_pow_natTrailingDegree_mul_divByMonic (minpoly u) ▸ mul_dvd_mul (pow_dvd_pow X hm)
          (dvd_X_pow_sub_one_iff_orderOf_root_dvd.2 (leastPeriod_eq_polyOrder u ▸ dvd_rfl))⟩⟩
    simpa only [natDegree_X_pow] using natDegree_le_of_dvd
      (((irreducible_X.coprime_iff_not_dvd.2
        (X_not_dvd_X_pow_sub_one (K := K) hr)).pow_left).dvd_of_dvd_mul_right <|
        (X_pow_dvd_iff.2 fun _ => coeff_eq_zero_of_lt_natTrailingDegree).trans
          (minpoly_dvd_iff.2 (aeval_shift_X_pow_mul_sub_one_iff.2 hper)))
      (pow_ne_zero m (X_ne_zero (R := K)))
  rw [trailingDegree_eq_natTrailingDegree (minpoly_ne_zero_of_leastPeriod_pos h)]
  refine le_antisymm ((hle _).2 le_rfl) ?_
  cases hpre : preperiod u with
  | top => exact le_top
  | coe m => exact Nat.cast_le.2 ((hle m).1 (hpre ▸ le_rfl))

/-- **Over a finite field, a sequence is ultimately periodic exactly when its minimal polynomial
is nonzero.** -/
theorem leastPeriod_pos_iff_minpoly_ne_zero [Finite K] {u : ℕ → K} :
    0 < leastPeriod u ↔ minpoly u ≠ 0 :=
  ⟨minpoly_ne_zero_of_leastPeriod_pos, fun h => by
    rw [leastPeriod_eq_polyOrder, polyOrder, orderOf_root_pos_iff, isCoprime_comm,
      irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_divByMonic_X_pow_natTrailingDegree]
    exact trailingCoeff_ne_zero.2 h⟩

/-- **Over a finite field, the preperiod of any sequence equals the trailing degree of its minimal
polynomial** (with both sides equal to `⊤` when `minpoly u = 0`). -/
theorem preperiod_eq_trailingDegree [Finite K] (u : ℕ → K) :
    preperiod u = (minpoly u).trailingDegree := by
  by_cases h : minpoly u = 0
  · simp only [h, trailingDegree_zero, preperiod, iInf_eq_top]
    exact fun n₀ ⟨r, hr, hper⟩ =>
      (leastPeriod_pos_iff_minpoly_ne_zero.1 (leastPeriod_pos_iff.2 ⟨r, hr, n₀, hper⟩) h).elim
  · exact preperiod_eq_trailingDegree_of_leastPeriod_pos (leastPeriod_pos_iff_minpoly_ne_zero.2 h)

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
    leastPeriod (∑ i ∈ s, u i) = s.lcm fun i => leastPeriod (u i) :=
  (pairwise_isCoprime_sum_rec (op := Nat.lcm) (e := 1) (fold := Finset.lcm)
    (Nat.dvd_one.1 (leastPeriod_dvd_iff.2 ⟨0, fun _ _ => rfl⟩))
    (fun _ _ => leastPeriod_add_of_isCoprime) (fun _ => Finset.lcm_empty)
    (fun _ _ _ _ => Finset.lcm_insert) s u h).2

/-! ### Purely periodic corollaries -/

private theorem minimalPeriod_shift_dvd_iff {u : ℕ → K} {n : ℕ} :
    Function.minimalPeriod shift u ∣ n ↔ minpoly u ∣ X ^ n - 1 := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_shift_iff,
    periodic_iff_aeval_shift, ← minpoly_dvd_iff]

/-- **Purely periodic corollary of `Cslib.LinearRecurringSeq.leastPeriod_eq_polyOrder`**: the least
period of pure periodicity of `u` equals `orderOf (AdjoinRoot.root (minpoly u))` (both sides are
`0` whenever `X ∣ minpoly u`). For the general ultimately periodic statement of
[Lidl and Niederreiter, Theorem 8.44, p. 420][LidlNiederreiter1997], use
`Cslib.LinearRecurringSeq.leastPeriod_eq_polyOrder`. -/
theorem minimalPeriod_shift_eq_orderOf (u : ℕ → K) :
    Function.minimalPeriod shift u = orderOf (AdjoinRoot.root (minpoly u)) :=
  Nat.dvd_right_iff_eq.mp fun _ =>
    minimalPeriod_shift_dvd_iff.trans dvd_X_pow_sub_one_iff_orderOf_root_dvd

/-- **When the minimal polynomial has nonzero constant term, pure and ultimate least periods
coincide.** Without the constant-term hypothesis this fails: over `𝔽₂` the impulse `1, 0, 0, …`
has `minpoly = X`, pure period `0`, and ultimate `leastPeriod = 1`. -/
theorem minimalPeriod_shift_eq_leastPeriod {u : ℕ → K} (h0 : (minpoly u).coeff 0 ≠ 0) :
    Function.minimalPeriod shift u = leastPeriod u := by
  rw [minimalPeriod_shift_eq_orderOf, leastPeriod_eq_polyOrder, polyOrder_eq_orderOf h0]

/-- **Over a finite field, a sequence is purely periodic exactly when its minimal polynomial has
nonzero constant term.** The minimal polynomial is then nonzero, since `(0 : K[X]).coeff 0 = 0`. -/
theorem minimalPeriod_shift_pos_iff [Finite K] {u : ℕ → K} :
    0 < Function.minimalPeriod shift u ↔ (minpoly u).coeff 0 ≠ 0 := by
  rw [minimalPeriod_shift_eq_orderOf, orderOf_root_pos_iff, isCoprime_comm,
    irreducible_X.coprime_iff_not_dvd, X_dvd_iff]

/-- **Purely periodic corollary of `Cslib.LinearRecurringSeq.leastPeriod_add_of_isCoprime`**: for
coprime minimal polynomials, the least period of pure periodicity of `u + v` is the lcm of theirs
(`0` when either summand is not purely periodic). For the general ultimately periodic statement of
[Lidl and Niederreiter, Theorem 8.59, p. 428][LidlNiederreiter1997], use
`Cslib.LinearRecurringSeq.leastPeriod_add_of_isCoprime`. -/
theorem minimalPeriod_shift_add_of_isCoprime {u v : ℕ → K}
    (h : IsCoprime (minpoly u) (minpoly v)) :
    Function.minimalPeriod shift (u + v) =
      (Function.minimalPeriod shift u).lcm (Function.minimalPeriod shift v) := by
  refine Nat.dvd_right_iff_eq.mp fun n => ?_
  rw [Nat.lcm_dvd_iff, minimalPeriod_shift_dvd_iff, minimalPeriod_shift_dvd_iff,
    minimalPeriod_shift_dvd_iff, minpoly_add_of_isCoprime h]
  exact ⟨fun hd => ⟨(dvd_mul_right _ _).trans hd, (dvd_mul_left _ _).trans hd⟩,
    fun ⟨hu, hv⟩ => h.mul_dvd hu hv⟩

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
      s.lcm fun i => Function.minimalPeriod shift (u i) :=
  (pairwise_isCoprime_sum_rec (op := Nat.lcm) (e := 1) (fold := Finset.lcm)
    ((Function.minimalPeriod_eq_one_iff_isFixedPt (f := shift) (x := 0)).2 rfl)
    (fun _ _ => minimalPeriod_shift_add_of_isCoprime) (fun _ => Finset.lcm_empty)
    (fun _ _ _ _ => Finset.lcm_insert) s u h).2

/-- **Periodic sequences**: on an `N`-periodic sequence, `aeval shift p u` is `N`-periodic, so it
vanishes once its first `N` terms do. -/
theorem aeval_shift_eq_zero_of_periodic {u : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hu : Function.Periodic u N) {p : K[X]} (h : ∀ n < N, aeval shift p u n = 0) :
    aeval shift p u = 0 :=
  funext fun n => (show Function.Periodic (aeval shift p u) N from fun m => by
    simp only [aeval_shift_apply, Nat.add_right_comm m N, hu _]).map_mod_nat n ▸
    h _ (Nat.mod_lt _ hN)

end Cslib.LinearRecurringSeq
