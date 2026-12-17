/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Encoding
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SparseAllCharInterpolation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Tactic.PolyTime

/-!
# Certified polynomial-time Klivans–Spielman sparse hitting-set generator

This module implements a native multi-tape polynomial-time hitting-set generator
`genSparsePitHittingSet n d s` for `s`-sparse `n`-variate polynomials of total degree at most `d`,
matching `sparsePitQuerySet n d s Nat.cast` from
`CslibFrontier/Computability/Circuit/Arithmetic/PIT/SparseAllCharInterpolation.lean`
and casting points via `Cslib.Circuits.Arithmetic.pointToVec` from
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/Encoding.lean`
([KlivansSpielman2001]).

## Relation to the literature

This delivers an intermediate step toward #891, certifying the deterministic polynomial-time
sparse hitting-set generator underlying the black-box sparse PIT pipeline of [KlivansSpielman2001]
over fields of characteristic zero (with natural-number points casting uniformly into every
semiring). Primary-source section/theorem locator verification and `CslibFrontierResults`
registration remain open under #891.

## Encoding and scope

Input parameters `(n, d, s)` are encoded in **unary** (`encSparseParams`): the cardinality of
`sparsePitQuerySet n d s` grows polynomially in `(n, d, s)`, so unary `(n, d, s)` is the natural
parametrization under which full enumeration runs in polynomial time on a multi-tape Turing
machine. Each generated evaluation point is a `List ℕ` of length `n` with entries
`j ^ ((d + 1) ^ i % q)` in binary (`encNat`), bounded in bit-length by `O(q * log (d * q + 1))`
for `q ≤ ksPrimeUpperBound n d s`, so the entire point list `encNatPointList` is constructed
directly in deterministic polynomial time (`computableInPolyTime_genSparsePitHittingSet`).

## Main definitions

* `Cslib.Circuits.Arithmetic.encSparseParams`: unary encoding of `(n, d, s)`.
* `Cslib.Circuits.Arithmetic.genSparsePitHittingSet`: computable hitting-set point list.

## Main results

* `Cslib.Circuits.Arithmetic.length_eq_of_mem_genSparsePitHittingSet`,
  `Cslib.Circuits.Arithmetic.length_genSparsePitHittingSet_le`: length and `poly(n, d, s)` size
  bounds.
* `Cslib.Circuits.Arithmetic.toFinset_map_genSparsePitHittingSet`: exact equality with
  `sparsePitQuerySet n d s (Nat.cast : ℕ → F)` over every semiring `F`.
* `Cslib.Circuits.Arithmetic.isHittingSet_genSparsePitHittingSet_of_injOn`,
  `Cslib.Circuits.Arithmetic.isHittingSet_genSparsePitHittingSet`,
  `Cslib.Circuits.Arithmetic.exists_mem_genSparsePitHittingSet_eval_ne_zero`: hitting-set
  correctness over large-characteristic fields and every `[CharZero F]` field.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_genSparsePitHittingSet`: native multi-tape
  deterministic polynomial-time generation from unary `(n, d, s)` to binary `encNatPointList`.

## References

* [A. R. Klivans and D. Spielman, *Randomness efficient identity testing of multivariate
  polynomials*][KlivansSpielman2001]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM SparseAllCharInterp

/-! ### Encodings and computable generator -/

/-- Unary encoding of a sparse hitting-set parameter triple `(n, d, s)` as a right-nested `encProd`
of `encUnary` encodings (`n` and `d` framed, `s` unframed). -/
abbrev encSparseParams : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

private def genSparsePitPrimes (n d s : ℕ) : List ℕ :=
  (List.range (ksPrimeUpperBound n d s + 1)).filter fun q => decide q.Prime

private theorem mem_genSparsePitPrimes_iff {n d s q : ℕ} :
    q ∈ genSparsePitPrimes n d s ↔ q ∈ ksPrimePool n d s := by
  simp only [genSparsePitPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq,
    ksPrimePool, Nat.mem_primesLE, Nat.lt_succ_iff, and_comm]

private def genSparsePitPoint (n d q j : ℕ) : List ℕ :=
  (List.range n).map fun i => j ^ ((d + 1) ^ i % q)

/-- Computable Klivans–Spielman sparse hitting-set generator emitting `n`-coordinate natural
evaluation points for `s`-sparse `n`-variate polynomials of total degree at most `d`. -/
def genSparsePitHittingSet (n d s : ℕ) : List (List ℕ) :=
  (genSparsePitPrimes n d s).flatMap fun q =>
    (List.range (d * (q - 1) + 1)).map fun j =>
      genSparsePitPoint n d q j

/-! ### Length bounds and exact bridge to `sparsePitQuerySet` -/

/-- Every point emitted by `genSparsePitHittingSet n d s` has length `n`. -/
theorem length_eq_of_mem_genSparsePitHittingSet {n d s : ℕ} {pt : List ℕ}
    (hpt : pt ∈ genSparsePitHittingSet n d s) : pt.length = n := by
  simp only [genSparsePitHittingSet, List.mem_flatMap, List.mem_map, List.mem_range] at hpt
  rcases hpt with ⟨q, -, j, -, rfl⟩
  simp [genSparsePitPoint]

/-- Polynomial upper bound on the number of points emitted by `genSparsePitHittingSet n d s`. -/
theorem length_genSparsePitHittingSet_le (n d s : ℕ) :
    (genSparsePitHittingSet n d s).length ≤
      ksPrimeUpperBound n d s * (d * ksPrimeUpperBound n d s + 1) := by
  have hnodup : (genSparsePitPrimes n d s).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hplen : (genSparsePitPrimes n d s).length ≤ ksPrimeUpperBound n d s := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have hsub : (genSparsePitPrimes n d s).toFinset ⊆ ksPrimePool n d s := fun q hq =>
      mem_genSparsePitPrimes_iff.mp (List.mem_toFinset.mp hq)
    exact (Finset.card_le_card hsub).trans (Nat.card_primesLE_le _)
  rw [genSparsePitHittingSet, List.length_flatMap]
  calc ((genSparsePitPrimes n d s).map fun q =>
          ((List.range (d * (q - 1) + 1)).map fun j => genSparsePitPoint n d q j).length).sum
      ≤ ((genSparsePitPrimes n d s).map fun _ => d * ksPrimeUpperBound n d s + 1).sum := by
        refine List.sum_le_sum fun q hq => ?_
        simp only [genSparsePitPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
        simp only [List.length_map, List.length_range]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.sub_le_of_le_add (by omega))) 1
    _ = (genSparsePitPrimes n d s).length * (d * ksPrimeUpperBound n d s + 1) := by
        simp [List.map_const', List.sum_replicate]
    _ ≤ ksPrimeUpperBound n d s * (d * ksPrimeUpperBound n d s + 1) :=
        Nat.mul_le_mul_right _ hplen

private theorem pointToVec_genSparsePitPoint {F : Type*} [Semiring F] (n d q j : ℕ) :
    pointToVec F n (genSparsePitPoint n d q j) = sparsePitPoint d q (j : F) := by
  funext i
  simp only [pointToVec, List.getD_eq_getElem?_getD, genSparsePitPoint,
    List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
    Nat.cast_pow, sparsePitPoint, ksWeight]

/-- Exact membership equivalence between `sparsePitQuerySet n d s Nat.cast` and points emitted by
`genSparsePitHittingSet n d s` cast into any semiring `F`. -/
theorem mem_sparsePitQuerySet_iff_exists_mem_genSparsePitHittingSet {F : Type*} [Semiring F]
    [DecidableEq F] {n d s : ℕ} {v : Fin n → F} :
    v ∈ sparsePitQuerySet n d s (Nat.cast : ℕ → F) ↔
      ∃ pt ∈ genSparsePitHittingSet n d s, pointToVec F n pt = v := by
  simp only [sparsePitQuerySet, genSparsePitHittingSet, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range, List.mem_flatMap, List.mem_map, List.mem_range, mem_genSparsePitPrimes_iff]
  constructor
  · rintro ⟨q, hq, j, hj, rfl⟩
    exact ⟨genSparsePitPoint n d q j, ⟨q, hq, j, hj, rfl⟩,
      pointToVec_genSparsePitPoint n d q j⟩
  · rintro ⟨pt, ⟨q, hq, j, hj, rfl⟩, rfl⟩
    exact ⟨q, hq, j, hj, (pointToVec_genSparsePitPoint n d q j).symm⟩

/-- Over any semiring `F`, casting `genSparsePitHittingSet n d s` into `Fin n → F` reproduces
`sparsePitQuerySet n d s (Nat.cast : ℕ → F)` verbatim. -/
theorem toFinset_map_genSparsePitHittingSet (F : Type*) [Semiring F] [DecidableEq F]
    (n d s : ℕ) :
    ((genSparsePitHittingSet n d s).map (pointToVec F n)).toFinset =
      sparsePitQuerySet n d s (Nat.cast : ℕ → F) := by
  ext v
  simp only [List.mem_toFinset, List.mem_map,
    mem_sparsePitQuerySet_iff_exists_mem_genSparsePitHittingSet]

/-- **Hitting-set correctness over fields of large enough characteristic:** when `ℕ → F` is
injective on `Finset.range (d * ksPrimeUpperBound n d s + 1)`, the generated list hits every nonzero
`s`-sparse `n`-variate polynomial of total degree at most `d`. -/
theorem isHittingSet_genSparsePitHittingSet_of_injOn (F : Type*) [Field F] [DecidableEq F]
    (n d s : ℕ)
    (hv : Set.InjOn (Nat.cast : ℕ → F) (Finset.range (d * ksPrimeUpperBound n d s + 1))) :
    IsHittingSet (((genSparsePitHittingSet n d s).map (pointToVec F n)).toFinset)
      {f : MvPolynomial (Fin n) F | f.totalDegree ≤ d ∧ f.support.card ≤ s} := by
  rw [toFinset_map_genSparsePitHittingSet]
  exact isHittingSet_sparsePitQuerySet n d s hv

/-- **Hitting-set correctness in characteristic zero:** over any `[Field F] [CharZero F]`,
`genSparsePitHittingSet n d s` casts to a hitting set for `{f | f.totalDegree ≤ d ∧
f.support.card ≤ s}`. -/
theorem isHittingSet_genSparsePitHittingSet (F : Type*) [Field F] [CharZero F] [DecidableEq F]
    (n d s : ℕ) :
    IsHittingSet (((genSparsePitHittingSet n d s).map (pointToVec F n)).toFinset)
      {f : MvPolynomial (Fin n) F | f.totalDegree ≤ d ∧ f.support.card ≤ s} :=
  isHittingSet_genSparsePitHittingSet_of_injOn F n d s Nat.cast_injective.injOn

/-- Explicit witness form of `isHittingSet_genSparsePitHittingSet`: every nonzero `s`-sparse
polynomial of total degree at most `d` over `[Field F] [CharZero F]` evaluates nonzero on at least
one `n`-entry point of `genSparsePitHittingSet n d s`. -/
theorem exists_mem_genSparsePitHittingSet_eval_ne_zero {F : Type*} [Field F] [CharZero F]
    {n d s : ℕ} {f : MvPolynomial (Fin n) F} (hdeg : f.totalDegree ≤ d)
    (hsp : f.support.card ≤ s) (hf0 : f ≠ 0) :
    ∃ pt ∈ genSparsePitHittingSet n d s,
      pt.length = n ∧ MvPolynomial.eval (pointToVec F n pt) f ≠ 0 := by
  classical
  have hmem := isHittingSet_genSparsePitHittingSet F n d s f ⟨hdeg, hsp⟩ hf0
  obtain ⟨v, hv, hne⟩ := hmem
  rw [List.mem_toFinset, List.mem_map] at hv
  obtain ⟨pt, hpt, rfl⟩ := hv
  exact ⟨pt, hpt, length_eq_of_mem_genSparsePitHittingSet hpt, hne⟩

/-! ### Native multi-tape polynomial-time certificate -/

@[local fun_prop]
private theorem computableInPolyTime_ksBadPrimeBudget :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => ksBadPrimeBudget p.1 p.2.1 p.2.2)
      encSparseParams encUnary := by
  have h : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => p.2.2 * (p.2.2 - 1) / 2 * (p.1 * (Nat.log 2 (p.2.1 + 1) + 1)))
      encSparseParams encUnary := by
    polytime
  exact h.of_enc_eq fun p => congrArg encUnary (by simp [ksBadPrimeBudget, Nat.choose_two_right])

@[local fun_prop]
private theorem computableInPolyTime_ksPrimeUpperBound :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => ksPrimeUpperBound p.1 p.2.1 p.2.2)
      encSparseParams encUnary := by
  polytime [ksPrimeUpperBound]

@[local fun_prop]
private theorem computableInPolyTime_genSparsePitPrimes :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => genSparsePitPrimes p.1 p.2.1 p.2.2)
      encSparseParams (encList encUnary) := by
  polytime [genSparsePitPrimes]

private def genSparsePitPrimePoint (n d q j : ℕ) : List ℕ :=
  (List.range n).map fun i => j ^ min q (powMod q (d + 1) i)

private theorem genSparsePitPrimePoint_eq {n d q : ℕ} (hq : q.Prime) (j : ℕ) :
    genSparsePitPrimePoint n d q j = genSparsePitPoint n d q j := by
  refine List.map_congr_left fun i _ => congrArg (j ^ ·) ?_
  rw [powMod_of_ne_zero hq.ne_zero]
  exact Nat.min_eq_right (Nat.mod_lt _ hq.pos).le

@[local fun_prop]
private theorem computableInPolyTime_powMod_unary {α : Type} {encIn : α ↪ List Bool}
    {M x e : α → ℕ} (hM : ComputableInPolyTime M encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary)
    (he : ComputableInPolyTime e encIn encUnary) :
    ComputableInPolyTime (fun a => powMod (M a) (x a) (e a)) encIn encNat :=
  computableInPolyTime_powMod (by polytime) (by polytime) (by polytime)

private theorem computableInPolyTime_genSparsePitPrimePoint :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ => genSparsePitPrimePoint x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) (encList encNat) := by
  polytime [genSparsePitPrimePoint]

private theorem genSparsePitHittingSet_eq_prime (n d s : ℕ) :
    ((genSparsePitPrimes n d s).flatMap fun q =>
      (List.range (d * (q - 1) + 1)).map fun j => genSparsePitPrimePoint n d q j) =
      genSparsePitHittingSet n d s := by
  dsimp only [genSparsePitHittingSet]
  refine congrArg List.flatten (List.map_congr_left fun q hq => List.map_congr_left fun j _ => ?_)
  exact genSparsePitPrimePoint_eq (mem_genSparsePitPrimes_iff.1 hq |> Nat.prime_of_mem_primesLE) j

/-- **Deterministic polynomial-time sparse hitting-set generator:** on unary `(n, d, s)`
(`encSparseParams`), `genSparsePitHittingSet n d s` is computable in deterministic polynomial time
on a multi-tape Turing machine, producing binary-encoded points (`encNatPointList`). -/
@[fun_prop]
theorem computableInPolyTime_genSparsePitHittingSet :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => genSparsePitHittingSet p.1 p.2.1 p.2.2)
      encSparseParams encNatPointList := by
  have hpar : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1))
      encSparseParams (encProd encUnary encUnary) := by
    polytime
  have hq : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ =>
        (List.range (r.1.2 * (r.2 - 1) + 1)).map fun j =>
          genSparsePitPrimePoint r.1.1 r.1.2 r.2 j)
      (encProd (encProd encUnary encUnary) encUnary) encNatPointList :=
    ComputableInPolyTime.mapWith computableInPolyTime_genSparsePitPrimePoint
      (by polytime) (by polytime)
  have hgen := ComputableInPolyTime.flatMapWith hq hpar computableInPolyTime_genSparsePitPrimes
  exact hgen.of_enc_eq fun ⟨n, d, s⟩ =>
    congrArg encNatPointList (genSparsePitHittingSet_eq_prime n d s).symm

/-! ### Boundary and non-vacuity checks -/

private example (d s : ℕ) :
    ∀ pt ∈ genSparsePitHittingSet 0 d s, pt = [] := fun _ hpt =>
  List.length_eq_zero_iff.mp (length_eq_of_mem_genSparsePitHittingSet hpt)

private example :
    ∃ pt ∈ genSparsePitHittingSet 1 1 2,
      pt.length = 1 ∧
        MvPolynomial.eval (pointToVec ℚ 1 pt)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) - 1) ≠ 0 := by
  set f : MvPolynomial (Fin 1) ℚ := (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) - 1
  have hf : f = MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℚ) +
      MvPolynomial.monomial 0 (-1 : ℚ) := by
    change MvPolynomial.monomial (Finsupp.single 0 1) (1 : ℚ) - MvPolynomial.C (1 : ℚ) = _
    rw [sub_eq_add_neg, ← map_neg, MvPolynomial.C_apply]
  have hdeg : f.totalDegree ≤ 1 := by
    rw [hf]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hsp : f.support.card ≤ 2 := by
    have hsub : f.support ⊆ {Finsupp.single (0 : Fin 1) 1, 0} := by
      rw [hf]
      refine MvPolynomial.support_add.trans (Finset.union_subset ?_ ?_)
      · exact MvPolynomial.support_monomial_subset.trans (by simp)
      · exact MvPolynomial.support_monomial_subset.trans (by simp)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hne : f ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) h
    norm_num [f] at h0
  exact exists_mem_genSparsePitHittingSet_eval_ne_zero hdeg hsp hne

end Cslib.Circuits.Arithmetic
