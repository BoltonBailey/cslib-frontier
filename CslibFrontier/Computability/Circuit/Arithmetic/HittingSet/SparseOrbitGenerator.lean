/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Encoding
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.LogHittingSetGenerator
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.SparseOrbit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-!
# Certified polynomial-time generator for the sparse affine orbit hitting set

This module gives a computable, native multi-tape polynomial-time hitting-set generator
`genSparseOrbitHittingSet n s d` producing the rational hitting set `sparseOrbitHittingSet F n s d`
of `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/SparseOrbit.lean` for the
polynomials `p (A x + b)` of total degree at most `d`, where `p` has at most `s` monomials and `A`
is invertible, over any field of characteristic zero ([BhargavaSengupta2026]).

## Relation to the literature

This delivers an intermediate step toward #891, certifying a deterministic polynomial-time
rational generator for the explicit sparse affine orbit hitting set of [BhargavaSengupta2026],
Theorem 1.2 (`isHittingSet_sparseOrbitHittingSet`).

## Construction and encoding

Input parameters `(n, s, d)` are encoded in **unary**
(`encProd encUnary (encProd encUnary encUnary)`): the emitted list length
`(n ^ 2 + 1) * (2 * d * (n * s ^ 2 + s) + 1)` (`length_genSparseOrbitHittingSet`) grows
polynomially in `(n, s, d)`, so unary parameters are the natural parametrization under which full
enumeration runs in deterministic polynomial time on a multi-tape Turing machine.

For `B = n * s ^ 2 + s`, `k ≤ n ^ 2` and `l ≤ 2 * d * B`, the emitted point has coordinates
`k ^ (i + 1) + l ^ B * evalLogCurve B i l` for `i < n`, i.e. the point `a (k) + l ^ B • G (l)`
of `sparseOrbitCurve`. The logarithmic coordinate `evalLogCurve`, its polynomial-time certificate
`computableInPolyTime_evalLogCurve` and the decoder `ratPointToVec` are reused from
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/LogHittingSetGenerator.lean` and
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/Encoding.lean`.

## Main definitions

* `Cslib.Circuits.Arithmetic.genSparseOrbitHittingSet`: computable rational hitting-set point list
  matching `sparseOrbitHittingSet F n s d`.

## Main results

* `Cslib.Circuits.Arithmetic.length_genSparseOrbitHittingSet`,
  `Cslib.Circuits.Arithmetic.length_eq_of_mem_genSparseOrbitHittingSet`: exact list length and
  point length.
* `Cslib.Circuits.Arithmetic.mem_sparseOrbitHittingSet_iff_exists_mem_genSparseOrbitHittingSet`,
  `Cslib.Circuits.Arithmetic.toFinset_map_genSparseOrbitHittingSet`: exact equality between
  `genSparseOrbitHittingSet n s d` cast into any `[Field F] [CharZero F]` and
  `sparseOrbitHittingSet F n s d`.
* `Cslib.Circuits.Arithmetic.isHittingSet_genSparseOrbitHittingSet`,
  `Cslib.Circuits.Arithmetic.exists_mem_genSparseOrbitHittingSet_eval_ne_zero`: hitting-set
  correctness for sparse affine orbits over any `[Field F] [CharZero F]`.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_genSparseOrbitHittingSet`: native multi-tape
  deterministic polynomial-time generation from unary `(n, s, d)` to binary `encRatPointList`.

## References

* [V. Bhargava, A. K. Sengupta, *Polynomial identity testing and lower bounds for sparse affine
  orbits*][BhargavaSengupta2026], Theorem 1.2
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-! ### Computable generator definition -/

/-- The rational point `(k ^ (i + 1) + l ^ B * evalLogCurve B i l)_{i < n}` of
`sparseOrbitCurve` at `β = k` and `t = l`. -/
private def genSparseOrbitPoint (n B k l : ℕ) : List ℚ :=
  (List.range n).map fun i => (k : ℚ) ^ (i + 1) + (l : ℚ) ^ B * evalLogCurve B i l

/-- Computable polynomial-time hitting-set generator emitting the `n`-coordinate rational points
of `sparseOrbitHittingSet F n s d`, for `β = 0, …, n ^ 2` and `t = 0, …, 2 * d * (n * s ^ 2 + s)`.
-/
def genSparseOrbitHittingSet (n s d : ℕ) : List (List ℚ) :=
  let B := n * s ^ 2 + s
  (List.range (n ^ 2 + 1)).flatMap fun k =>
    (List.range (2 * d * B + 1)).map fun l => genSparseOrbitPoint n B k l

/-! ### Length properties and exact bridge to `sparseOrbitHittingSet` -/

/-- `genSparseOrbitHittingSet n s d` emits exactly `(n ^ 2 + 1) * (2 * d * (n * s ^ 2 + s) + 1)`
points. -/
@[simp]
theorem length_genSparseOrbitHittingSet (n s d : ℕ) :
    (genSparseOrbitHittingSet n s d).length = (n ^ 2 + 1) * (2 * d * (n * s ^ 2 + s) + 1) := by
  simp [genSparseOrbitHittingSet, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Every point emitted by `genSparseOrbitHittingSet n s d` has length `n`. -/
theorem length_eq_of_mem_genSparseOrbitHittingSet {n s d : ℕ} {pt : List ℚ}
    (hpt : pt ∈ genSparseOrbitHittingSet n s d) : pt.length = n := by
  simp only [genSparseOrbitHittingSet, List.mem_flatMap, List.mem_map, List.mem_range] at hpt
  rcases hpt with ⟨k, -, l, -, rfl⟩
  simp [genSparseOrbitPoint]

private theorem ratPointToVec_genSparseOrbitPoint {F : Type*} [Field F] [CharZero F]
    (n B k l : ℕ) :
    ratPointToVec F n (genSparseOrbitPoint n B k l) =
      fun i : Fin n => (sparseOrbitCurve F n B (k : F) i).eval (l : F) := by
  funext i
  simp only [ratPointToVec, genSparseOrbitPoint, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some, sparseOrbitCurve,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    evalLogCurve_cast]

/-- Exact membership equivalence between `sparseOrbitHittingSet F n s d` and the points produced
by `genSparseOrbitHittingSet n s d` cast into any field `F` of characteristic zero. -/
theorem mem_sparseOrbitHittingSet_iff_exists_mem_genSparseOrbitHittingSet {F : Type*} [Field F]
    [CharZero F] {n s d : ℕ} {v : Fin n → F} :
    v ∈ sparseOrbitHittingSet F n s d ↔
      ∃ pt ∈ genSparseOrbitHittingSet n s d, ratPointToVec F n pt = v := by
  simp only [sparseOrbitHittingSet, genSparseOrbitHittingSet, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, Prod.exists, List.mem_flatMap, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨k, l, ⟨hk, hl⟩, rfl⟩
    exact ⟨_, ⟨k, hk, l, hl, rfl⟩, ratPointToVec_genSparseOrbitPoint _ _ k l⟩
  · rintro ⟨pt, ⟨k, hk, l, hl, rfl⟩, rfl⟩
    exact ⟨k, l, ⟨hk, hl⟩, (ratPointToVec_genSparseOrbitPoint _ _ k l).symm⟩

/-- Over any field `F` of characteristic zero, casting `genSparseOrbitHittingSet n s d` into
`Fin n → F` reproduces `sparseOrbitHittingSet F n s d` verbatim. -/
theorem toFinset_map_genSparseOrbitHittingSet (F : Type*) [Field F] [CharZero F] (n s d : ℕ)
    [DecidableEq (Fin n → F)] :
    ((genSparseOrbitHittingSet n s d).map (ratPointToVec F n)).toFinset =
      sparseOrbitHittingSet F n s d := by
  ext v
  simp only [List.mem_toFinset, List.mem_map,
    mem_sparseOrbitHittingSet_iff_exists_mem_genSparseOrbitHittingSet]

/-- **Hitting-set correctness of `genSparseOrbitHittingSet`:** over any field `F` of
characteristic zero, the points produced by `genSparseOrbitHittingSet n s d` hit every nonzero
polynomial `p (A x + b)` of total degree at most `d`, where `p` has at most `s` monomials and `A`
is an invertible matrix. -/
theorem isHittingSet_genSparseOrbitHittingSet (F : Type*) [Field F] [CharZero F] (n s d : ℕ)
    [DecidableEq (Fin n → F)] :
    IsHittingSet (((genSparseOrbitHittingSet n s d).map (ratPointToVec F n)).toFinset)
      {f | f.totalDegree ≤ d ∧ ∃ (p : MvPolynomial (Fin n) F) (A : Matrix (Fin n) (Fin n) F)
        (b : Fin n → F), p.support.card ≤ s ∧ IsUnit A.det ∧
          f = MvPolynomial.aeval
            (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j + MvPolynomial.C (b i))
              p} := by
  rw [toFinset_map_genSparseOrbitHittingSet]
  exact isHittingSet_sparseOrbitHittingSet s d

/-- Explicit witness form of `isHittingSet_genSparseOrbitHittingSet`: every nonzero polynomial
`p (A x + b)` of total degree at most `d`, with `p` having at most `s` monomials and `A`
invertible, evaluates nonzero on at least one length-`n` point of
`genSparseOrbitHittingSet n s d`. -/
theorem exists_mem_genSparseOrbitHittingSet_eval_ne_zero {F : Type*} [Field F] [CharZero F]
    {n s d : ℕ} {p : MvPolynomial (Fin n) F} {A : Matrix (Fin n) (Fin n) F} {b : Fin n → F}
    (hs : p.support.card ≤ s) (hA : IsUnit A.det)
    (hd : (MvPolynomial.aeval
      (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j + MvPolynomial.C (b i))
        p).totalDegree ≤ d)
    (hf0 : MvPolynomial.aeval
      (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j + MvPolynomial.C (b i)) p ≠ 0) :
    ∃ pt ∈ genSparseOrbitHittingSet n s d, pt.length = n ∧
      MvPolynomial.eval (ratPointToVec F n pt) (MvPolynomial.aeval
        (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j + MvPolynomial.C (b i))
          p) ≠ 0 := by
  classical
  obtain ⟨v, hv, hne⟩ := isHittingSet_sparseOrbitHittingSet (F := F) (n := n) s d _
    ⟨hd, p, A, b, hs, hA, rfl⟩ hf0
  obtain ⟨pt, hpt, rfl⟩ := mem_sparseOrbitHittingSet_iff_exists_mem_genSparseOrbitHittingSet.1 hv
  exact ⟨pt, hpt, length_eq_of_mem_genSparseOrbitHittingSet hpt, hne⟩

/-! ### Native multi-tape polynomial-time certificate -/

private theorem computableInPolyTime_genSparseOrbitPoint :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ => genSparseOrbitPoint x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) (encList encRat) := by
  have harg : ComputableInPolyTime
      (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (y.1.1.1.2, y.2, y.1.2))
      (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary)
      (encProd encUnary (encProd encUnary encUnary)) := by
    polytime
  have hcurve : ComputableInPolyTime
      (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => evalLogCurve y.1.1.1.2 y.2 y.1.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary)
      encRat :=
    computableInPolyTime_evalLogCurve.comp harg
  have hcoord : ComputableInPolyTime
      (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (y.1.1.2 : ℚ) ^ (y.2 + 1) + (y.1.2 : ℚ) ^ y.1.1.1.2 * evalLogCurve y.1.1.1.2 y.2 y.1.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary)
      encRat := by
    polytime
  exact ComputableInPolyTime.mapWith hcoord .id' (by polytime)

/-- **Deterministic polynomial-time sparse affine orbit hitting-set generator:** on unary
`(n, s, d)` (`encProd encUnary (encProd encUnary encUnary)`), `genSparseOrbitHittingSet n s d` is
computable in deterministic polynomial time on a multi-tape Turing machine, producing
binary-encoded rational points (`encRatPointList`). -/
@[fun_prop]
theorem computableInPolyTime_genSparseOrbitHittingSet :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => genSparseOrbitHittingSet p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encRatPointList := by
  have hrowPar : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ => ((r.1.1.1, r.1.1.2), r.2))
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary)
      (encProd (encProd encUnary encUnary) encUnary) := by
    polytime
  have hrow : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
        (List.range r.1.2).map fun l => genSparseOrbitPoint r.1.1.1 r.1.1.2 r.2 l)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encRatPointList :=
    ComputableInPolyTime.mapWith computableInPolyTime_genSparseOrbitPoint hrowPar (by polytime)
  have hpar : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        ((p.1, p.1 * p.2.1 ^ 2 + p.2.1), 2 * p.2.2 * (p.1 * p.2.1 ^ 2 + p.2.1) + 1))
      (encProd encUnary (encProd encUnary encUnary))
      (encProd (encProd encUnary encUnary) encUnary) := by
    polytime
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => List.range (p.1 ^ 2 + 1))
      (encProd encUnary (encProd encUnary encUnary)) (encList encUnary) := by
    polytime
  exact ComputableInPolyTime.flatMapWith hrow hpar hrange

end Cslib.Circuits.Arithmetic

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.Circuits.Arithmetic

-- Boundary check (`n = 0`): every emitted point is the empty coordinate list `[]`.
private example (s d : ℕ) :
    ∀ pt ∈ genSparseOrbitHittingSet 0 s d, pt = [] := fun _ hpt =>
  List.length_eq_zero_iff.mp (length_eq_of_mem_genSparseOrbitHittingSet hpt)

-- Boundary check (`d = 0`): only `t = 0` is evaluated, so one point per `β = 0, …, n ^ 2`.
private example (n s : ℕ) :
    (genSparseOrbitHittingSet n s 0).length = n ^ 2 + 1 := by
  simp

-- Coordinate check (`n = 1, s = 1`, so `B = 2`): at `β = 1, t = 1` the point is
-- `1 + 1 ^ 2 * evalLogCurve 2 0 1 = 1 + 1 = 2`.
private example : genSparseOrbitPoint 1 2 1 1 = [2] := by
  norm_num [genSparseOrbitPoint, evalLogCurve_eq, List.range_succ]

-- Non-vacuity check (`n = 1, s = 1, d = 1` over `ℚ`): the generator hits the nonzero affine
-- image `X 0 - 1 = p (A x + b)` of the monomial `p = X 0`, with `A = 1` and `b = -1`.
private example :
    ∃ pt ∈ genSparseOrbitHittingSet 1 1 1, pt.length = 1 ∧
      MvPolynomial.eval (ratPointToVec ℚ 1 pt)
        (MvPolynomial.aeval (fun i : Fin 1 => ∑ j, MvPolynomial.C ((1 : Matrix (Fin 1) (Fin 1) ℚ)
          i j) * MvPolynomial.X j + MvPolynomial.C ((fun _ => -1 : Fin 1 → ℚ) i))
          (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)) ≠ 0 := by
  have hf : MvPolynomial.aeval (fun i : Fin 1 => ∑ j, MvPolynomial.C
      ((1 : Matrix (Fin 1) (Fin 1) ℚ) i j) * MvPolynomial.X j +
        MvPolynomial.C ((fun _ => -1 : Fin 1 → ℚ) i)) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) =
      MvPolynomial.X 0 + MvPolynomial.C (-1) := by
    simp
  refine exists_mem_genSparseOrbitHittingSet_eval_ne_zero ?_ (by simp) ?_ ?_
  · exact (Finset.card_le_card MvPolynomial.support_X.subset).trans (by simp)
  · rw [hf]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · exact (MvPolynomial.totalDegree_C (-1 : ℚ)).le.trans (Nat.zero_le 1)
  · rw [hf]
    intro h0
    have h := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) h0
    norm_num at h

end Cslib.Circuits.Arithmetic
