/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Tactic.PolyTime
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Certified polynomial-time generator for the truncated logarithmic hitting set

This module gives a computable, native multi-tape polynomial-time hitting-set generator
`genLogHittingSet n r d` producing the rational hitting set `logHittingSet F n r d` of
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/Basic.lean` for `n`-variate polynomials
of total degree at most `d` lying in a partial-derivative-closed space of dimension at most `r`
over any field of characteristic zero ([BhardwajEtAl2026]).

## Relation to the literature

This delivers an intermediate step toward #21415 (following #891), certifying the deterministic
polynomial-time rational hitting-set generator for small partial-derivative spaces and sums of
powers of linear forms (`isHittingSet_logHittingSet`, `isHittingSet_sum_pow` in
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/Basic.lean`, after [BhardwajEtAl2026]).
Primary-source locator checks and `CslibFrontierResults` registration remain open under #21415.

## Construction and encoding

Input parameters `(n, r, d)` are encoded in **unary**
(`encProd encUnary (encProd encUnary encUnary)`): the emitted list length
`d * (n * r ^ 2 + r) + 1` of `genLogHittingSet n r d` (`length_genLogHittingSet`)—which
is an upper bound on the finite-set cardinality of `logHittingSet F n r d`
(`card_logHittingSet_le`, with duplicates occurring e.g. at `n = 0`)—grows polynomially in
`(n, r, d)`, so unary `(n, r, d)` is the natural parametrization under which full enumeration runs
in deterministic polynomial time on a multi-tape Turing machine.

1. **Truncated logarithmic curve evaluation (`evalLogCurve`):** evaluates
   `∑_{m = 0}^{B - 2} (-1) ^ m * ((i + 1) * k) ^ (m + 1) / (m + 1) ∈ ℚ` directly with positive
   denominators `m + 1 ≥ 1` (`evalLogCurve_eq`). Casting into any `[Field F] [CharZero F]` recovers
   `(logCurve F n B i).eval (k : F)` verbatim (`evalLogCurve_cast`), and evaluating `evalLogCurve`
   from unary `(B, i, k)` (`encProd encUnary (encProd encUnary encUnary)`) to binary `encRat`
   runs in polynomial time (`computableInPolyTime_evalLogCurve`, via
   `Turing.MultiTapeTM.ComputableInPolyTime.rat_sum`).
2. **Hitting-set enumeration (`genLogHittingSet`, `ratPointToVec`):** maps `evalLogCurve B i k` over
   `i < n` and `k ≤ d * B` for `B = n * r ^ 2 + r`, producing `d * (n * r ^ 2 + r) + 1` rational
   points of length `n` in `List (List ℚ)`. Casting coordinates into any `[Field F] [CharZero F]`
   via `Cslib.Circuits.Arithmetic.ratPointToVec` reproduces `logHittingSet F n r d` verbatim
   (`toFinset_map_genLogHittingSet`), transferring both `isHittingSet_logHittingSet`
   (`isHittingSet_genLogHittingSet`, `exists_mem_genLogHittingSet_eval_ne_zero`) and
   `isHittingSet_sum_pow` (`isHittingSet_genLogHittingSet_sum_pow`).
3. **Native polynomial-time certificate (`computableInPolyTime_genLogHittingSet`):** certifies
   `genLogHittingSet` from unary `(n, r, d)` (`encProd encUnary (encProd encUnary encUnary)`) to
   binary `encRatPointList` directly in `Turing.MultiTapeTM.ComputableInPolyTime`.

## Main definitions

* `Cslib.Circuits.Arithmetic.evalLogCurve`: computable rational evaluation of `logCurve F n B i`
  at `t = k` (with defining-equation lemma `Cslib.Circuits.Arithmetic.evalLogCurve_eq`).
* `Cslib.Circuits.Arithmetic.genLogHittingSet`: computable rational hitting-set point list matching
  `logHittingSet F n r d` (reusing `Cslib.Circuits.Arithmetic.encRatPointList` and
  `Cslib.Circuits.Arithmetic.ratPointToVec` from
  `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/Encoding.lean`).

## Main results

* `Cslib.Circuits.Arithmetic.evalLogCurve_cast`: exact agreement between `evalLogCurve` cast into
  any `[Field F] [CharZero F]` and `(logCurve F n B i).eval (k : F)`.
* `Cslib.Circuits.Arithmetic.mem_logHittingSet_iff_exists_mem_genLogHittingSet`,
  `Cslib.Circuits.Arithmetic.toFinset_map_genLogHittingSet`: exact equality between
  `genLogHittingSet n r d` cast into any `[Field F] [CharZero F]` and `logHittingSet F n r d`.
* `Cslib.Circuits.Arithmetic.isHittingSet_genLogHittingSet`,
  `Cslib.Circuits.Arithmetic.exists_mem_genLogHittingSet_eval_ne_zero`,
  `Cslib.Circuits.Arithmetic.isHittingSet_genLogHittingSet_sum_pow`: hitting-set correctness for
  small partial-derivative spaces and sums of powers of linear forms over any
  `[Field F] [CharZero F]`.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_evalLogCurve`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_genLogHittingSet`: native multi-tape
  deterministic polynomial-time generation certificates on unary parameters.

## References

* [S. Bhardwaj, F. Lakhani, P. Mukhopadhyay, R. Saptharishi, P. Shastri, A. K. Sinhababu,
  *Hitting Sets from Derivations: Waring Rank and Noncommutative ABPs*][BhardwajEtAl2026],
  ECCC TR26-217, revision 1 (unrefereed report)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-! ### Computable generator definitions -/

/-- Computable rational evaluation of the `i`-th coordinate of the truncated logarithmic curve
`logCurve F n B i` at `t = k`: sums `(-1) ^ m * ((i + 1) * k) ^ (m + 1) / (m + 1)` over
`0 ≤ m < B - 1`, avoiding zero denominators and returning `0` when `B ≤ 1`. -/
def evalLogCurve (B i k : ℕ) : ℚ :=
  ((List.range (B - 1)).map fun m =>
    (-1 : ℚ) ^ m * ((((i + 1) * k : ℕ) : ℚ) ^ (m + 1)) / ((m + 1 : ℕ) : ℚ)).sum

/-- Defining equation for `evalLogCurve`. -/
theorem evalLogCurve_eq (B i k : ℕ) :
    evalLogCurve B i k =
      ((List.range (B - 1)).map fun m =>
        (-1 : ℚ) ^ m * ((((i + 1) * k : ℕ) : ℚ) ^ (m + 1)) / ((m + 1 : ℕ) : ℚ)).sum := by
  rw [evalLogCurve]

/-- A single `n`-coordinate hitting-set point `(evalLogCurve B i k)_{i < n}` in `ℚ ^ n`. -/
private def genLogHittingPoint (n B k : ℕ) : List ℚ :=
  (List.range n).map fun i => evalLogCurve B i k

/-- Computable polynomial-time hitting-set generator emitting `n`-coordinate rational evaluation
points matching `logHittingSet F n r d` at `t = 0, 1, …, d * (n * r ^ 2 + r)`. -/
def genLogHittingSet (n r d : ℕ) : List (List ℚ) :=
  let B := n * r ^ 2 + r
  (List.range (d * B + 1)).map fun k => genLogHittingPoint n B k

/-! ### Length properties and exact bridge to `logHittingSet` -/

/-- `genLogHittingSet n r d` emits exactly `d * (n * r ^ 2 + r) + 1` points. -/
@[simp]
theorem length_genLogHittingSet (n r d : ℕ) :
    (genLogHittingSet n r d).length = d * (n * r ^ 2 + r) + 1 := by
  simp [genLogHittingSet]

/-- Every point emitted by `genLogHittingSet n r d` has length `n`. -/
theorem length_eq_of_mem_genLogHittingSet {n r d : ℕ} {pt : List ℚ}
    (hpt : pt ∈ genLogHittingSet n r d) : pt.length = n := by
  simp only [genLogHittingSet, List.mem_map, List.mem_range] at hpt
  rcases hpt with ⟨k, -, rfl⟩
  simp [genLogHittingPoint]

/-- Casting `evalLogCurve B i.val k` into any field `F` of characteristic zero agrees with
evaluating `logCurve F n B i` at `(k : F)`. -/
theorem evalLogCurve_cast {F : Type*} [Field F] [CharZero F] {n : ℕ} (B : ℕ) (i : Fin n) (k : ℕ) :
    ((evalLogCurve B i.val k : ℚ) : F) = (logCurve F n B i).eval (k : F) := by
  cases B with
  | zero =>
    simp [evalLogCurve, logCurve]
  | succ B' =>
    have hdeg : (logCurve F n (B' + 1) i).natDegree < B' + 1 :=
      PowerSeries.natDegree_trunc_lt _ B'
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ']
    have h0 : (logCurve F n (B' + 1) i).coeff 0 * (k : F) ^ 0 = 0 := by
      simp [logCurve, logSeries, PowerSeries.coeff_trunc, PowerSeries.coeff_rescale]
    rw [h0, add_zero, evalLogCurve, Nat.add_sub_cancel, Rat.cast_list_sum, List.map_map]
    have hsum (f : ℕ → F) : ((List.range B').map f).sum = ∑ m ∈ Finset.range B', f m := by
      rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]
    rw [hsum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hlt : m + 1 < B' + 1 := Nat.succ_lt_succ (Finset.mem_range.1 hm)
    simp only [Function.comp_apply, logCurve, logSeries, PowerSeries.coeff_trunc, hlt, ↓reduceIte,
      PowerSeries.coeff_rescale, PowerSeries.coeff_log, Nat.succ_ne_zero, map_div₀, map_pow,
      map_neg, map_one, map_natCast]
    push_cast
    have hsign : (-1 : F) ^ (m + 1 + 1) = (-1 : F) ^ m := by
      rw [pow_succ, pow_succ]
      ring
    rw [hsign, mul_pow]
    ring

private theorem ratPointToVec_genLogHittingPoint {F : Type*} [Field F] [CharZero F]
    (n B k : ℕ) :
    ratPointToVec F n (genLogHittingPoint n B k) =
      fun i : Fin n => (logCurve F n B i).eval (k : F) := by
  funext i
  simp only [ratPointToVec, genLogHittingPoint, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some, evalLogCurve_cast]

/-- Exact membership equivalence between `logHittingSet F n r d` and the points produced by
`genLogHittingSet n r d` cast into any field `F` of characteristic zero. -/
theorem mem_logHittingSet_iff_exists_mem_genLogHittingSet {F : Type*} [Field F] [CharZero F]
    {n r d : ℕ} {v : Fin n → F} :
    v ∈ logHittingSet F n r d ↔
      ∃ pt ∈ genLogHittingSet n r d, ratPointToVec F n pt = v := by
  classical
  simp only [logHittingSet, genLogHittingSet, Finset.mem_image, Finset.mem_range, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨genLogHittingPoint n (n * r ^ 2 + r) k, ⟨k, hk, rfl⟩,
      ratPointToVec_genLogHittingPoint n (n * r ^ 2 + r) k⟩
  · rintro ⟨pt, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, (ratPointToVec_genLogHittingPoint n (n * r ^ 2 + r) k).symm⟩

/-- Over any field `F` of characteristic zero, casting `genLogHittingSet n r d` into `Fin n → F`
reproduces `logHittingSet F n r d` verbatim. -/
theorem toFinset_map_genLogHittingSet (F : Type*) [Field F] [CharZero F] (n r d : ℕ)
    [DecidableEq (Fin n → F)] :
    ((genLogHittingSet n r d).map (ratPointToVec F n)).toFinset = logHittingSet F n r d := by
  ext v
  simp only [List.mem_toFinset, List.mem_map, mem_logHittingSet_iff_exists_mem_genLogHittingSet]

/-- **Hitting-set correctness of `genLogHittingSet`:** over any field `F` of characteristic zero,
the points produced by `genLogHittingSet n r d` hit every nonzero `n`-variate polynomial of total
degree at most `d` lying in a partial-derivative-closed subspace of dimension at most `r`. -/
theorem isHittingSet_genLogHittingSet (F : Type*) [Field F] [CharZero F] (n r d : ℕ)
    [DecidableEq (Fin n → F)] :
    IsHittingSet (((genLogHittingSet n r d).map (ratPointToVec F n)).toFinset)
      {f | f.totalDegree ≤ d ∧ ∃ V : Submodule F (MvPolynomial (Fin n) F),
        (∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V) ∧ Module.Finite F V ∧
          Module.finrank F V ≤ r ∧ f ∈ V} := by
  rw [toFinset_map_genLogHittingSet]
  exact isHittingSet_logHittingSet r d

/-- Explicit witness form of `isHittingSet_genLogHittingSet`: every nonzero `n`-variate polynomial
of total degree at most `d` in a partial-derivative-closed space of dimension at most `r` evaluates
nonzero on at least one length-`n` point emitted by `genLogHittingSet n r d`. -/
theorem exists_mem_genLogHittingSet_eval_ne_zero {F : Type*} [Field F] [CharZero F]
    {n r d : ℕ} {f : MvPolynomial (Fin n) F} (hd : f.totalDegree ≤ d)
    {V : Submodule F (MvPolynomial (Fin n) F)}
    (hV : ∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V) [Module.Finite F V]
    (hr : Module.finrank F V ≤ r) (hf : f ∈ V) (hf0 : f ≠ 0) :
    ∃ pt ∈ genLogHittingSet n r d,
      pt.length = n ∧ MvPolynomial.eval (ratPointToVec F n pt) f ≠ 0 := by
  obtain ⟨v, hv, hne⟩ :=
    isHittingSet_logHittingSet (F := F) (n := n) r d f ⟨hd, V, hV, inferInstance, hr, hf⟩ hf0
  obtain ⟨pt, hpt, rfl⟩ := mem_logHittingSet_iff_exists_mem_genLogHittingSet.1 hv
  exact ⟨pt, hpt, length_eq_of_mem_genLogHittingSet hpt, hne⟩

/-- **Hitting-set correctness for sums of powers of linear forms:** over any field `F` of
characteristic zero, `genLogHittingSet n (s * (d + 1)) d` hits every nonzero sum of `s` `d`-th
powers of linear forms in `n` variables. -/
theorem isHittingSet_genLogHittingSet_sum_pow (F : Type*) [Field F] [CharZero F] (n s d : ℕ)
    [DecidableEq (Fin n → F)] :
    IsHittingSet (((genLogHittingSet n (s * (d + 1)) d).map (ratPointToVec F n)).toFinset)
      {f | ∃ (c : Fin s → F) (a : Fin s → Fin n → F),
        f = ∑ k, c k • (∑ i, a k i • MvPolynomial.X i) ^ d} := by
  rw [toFinset_map_genLogHittingSet]
  exact isHittingSet_sum_pow s d

/-! ### Native multi-tape polynomial-time certificates -/

/-- Evaluating a single coordinate `evalLogCurve B i k` from unary `(B, i, k)` to binary `encRat`
runs in deterministic polynomial time on a multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_evalLogCurve :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => evalLogCurve p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encRat := by
  have hterm : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ) × ℕ =>
        (-1 : ℚ) ^ x.2 * ((((x.1.2.1 + 1) * x.1.2.2 : ℕ) : ℚ) ^ (x.2 + 1)) /
          ((x.2 + 1 : ℕ) : ℚ))
      (encProd (encProd encUnary (encProd encUnary encUnary)) encUnary) encRat := by
    polytime
  have hlist : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        (List.range (p.1 - 1)).map fun m =>
          (-1 : ℚ) ^ m * ((((p.2.1 + 1) * p.2.2 : ℕ) : ℚ) ^ (m + 1)) / ((m + 1 : ℕ) : ℚ))
      (encProd encUnary (encProd encUnary encUnary)) (encList encRat) :=
    ComputableInPolyTime.mapWith hterm .id' (by polytime)
  exact ComputableInPolyTime.rat_sum.comp hlist

private theorem computableInPolyTime_genLogHittingPoint :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) => genLogHittingPoint x.1.1 x.1.2 x.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList encRat) := by
  have harg : ComputableInPolyTime
      (fun y : ((ℕ × ℕ) × ℕ) × ℕ => (y.1.1.2, y.2, y.1.2))
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary)
      (encProd encUnary (encProd encUnary encUnary)) := by
    polytime
  have hcoord : ComputableInPolyTime
      (fun y : ((ℕ × ℕ) × ℕ) × ℕ => evalLogCurve y.1.1.2 y.2 y.1.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encRat :=
    computableInPolyTime_evalLogCurve.comp harg
  exact ComputableInPolyTime.mapWith hcoord .id' (by polytime)

/-- **Deterministic polynomial-time truncated logarithmic hitting-set generator:** on unary
`(n, r, d)` (`encProd encUnary (encProd encUnary encUnary)`), `genLogHittingSet n r d` is
computable in deterministic polynomial time on a multi-tape Turing machine, producing
binary-encoded rational points (`encRatPointList`). -/
@[fun_prop]
theorem computableInPolyTime_genLogHittingSet :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => genLogHittingSet p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encRatPointList := by
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1 * p.2.1 ^ 2 + p.2.1)
      (encProd encUnary (encProd encUnary encUnary)) encUnary :=
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1 * (p.2.1 * p.2.1) + p.2.1)
      (encProd encUnary (encProd encUnary encUnary)) encUnary).of_enc_eq fun p =>
        congrArg encUnary (by rw [sq])
  have hpar : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => (p.1, p.1 * p.2.1 ^ 2 + p.2.1))
      (encProd encUnary (encProd encUnary encUnary)) (encProd encUnary encUnary) := by
    polytime
  have hrange : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => List.range (p.2.2 * (p.1 * p.2.1 ^ 2 + p.2.1) + 1))
      (encProd encUnary (encProd encUnary encUnary)) (encList encUnary) := by
    polytime
  exact ComputableInPolyTime.mapWith computableInPolyTime_genLogHittingPoint hpar hrange

end Cslib.Circuits.Arithmetic

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.Circuits.Arithmetic

-- Boundary check (`n = 0`): every emitted point is the empty coordinate list `[]`.
private example (r d : ℕ) :
    ∀ pt ∈ genLogHittingSet 0 r d, pt = [] := fun _ hpt =>
  List.length_eq_zero_iff.mp (length_eq_of_mem_genLogHittingSet hpt)

-- Boundary check (`r = 0`): `B = 0`, so `genLogHittingSet n 0 d` emits the single zero vector.
private example (n d : ℕ) :
    genLogHittingSet n 0 d = [List.replicate n 0] := by
  simp [genLogHittingSet, genLogHittingPoint, evalLogCurve_eq]

-- Boundary check (`d = 0`): only `k = 0` is evaluated, emitting the single zero vector.
private example (n r : ℕ) :
    genLogHittingSet n r 0 = [List.replicate n 0] := by
  have h0 (B i : ℕ) : evalLogCurve B i 0 = 0 := by
    simp [evalLogCurve_eq]
  simp [genLogHittingSet, genLogHittingPoint, h0]

-- Non-integer rational coordinate check: `evalLogCurve 3 0 1 = 1 - 1 / 2 = 1 / 2`.
private example : evalLogCurve 3 0 1 = 1 / 2 := by
  norm_num [evalLogCurve_eq, List.range_succ]

-- Non-vacuity check (`n = 1, r = 2, d = 1` over `ℚ`): `genLogHittingSet 1 2 1` hits the nonzero
-- linear polynomial `X 0 - 1` lying in the 2-dimensional derivative-closed space `span {1, X 0}`.
private example :
    ∃ pt ∈ genLogHittingSet 1 2 1,
      pt.length = 1 ∧
        MvPolynomial.eval (ratPointToVec ℚ 1 pt)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) - 1) ≠ 0 := by
  set f : MvPolynomial (Fin 1) ℚ := (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) - 1
  let b : Fin 2 → MvPolynomial (Fin 1) ℚ := ![1, MvPolynomial.X 0]
  let V : Submodule ℚ (MvPolynomial (Fin 1) ℚ) := Submodule.span ℚ (Set.range b)
  have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈ V := Submodule.subset_span ⟨0, rfl⟩
  have hx : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ∈ V := Submodule.subset_span ⟨1, rfl⟩
  have hV : ∀ i : Fin 1, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V := fun i => by
    fin_cases i
    refine (Submodule.span_le (p := V.comap (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap)).2 ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · simp [b]
    · simpa [b] using h1
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range b)
  have hr : Module.finrank ℚ V ≤ 2 := (finrank_range_le_card b).trans_eq (Fintype.card_fin 2)
  have hdeg : f.totalDegree ≤ 1 := by
    have hf : f = MvPolynomial.X 0 + MvPolynomial.C (-1 : ℚ) := by
      simp [f, sub_eq_add_neg]
    rw [hf]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · exact (MvPolynomial.totalDegree_C (-1 : ℚ)).le.trans (Nat.zero_le 1)
  have hne : f ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) h0
    norm_num [f] at h
  exact exists_mem_genLogHittingSet_eval_ne_zero hdeg hV hr (V.sub_mem hx h1) hne

-- Non-vacuity check for `isHittingSet_genLogHittingSet_sum_pow` (`n = 2, s = 1, d = 2` over `ℚ`):
-- `genLogHittingSet 2 3 2` hits the nonzero square of a linear form `(X 0 + X 1) ^ 2`.
private example :
    ∃ v ∈ ((genLogHittingSet 2 3 2).map (ratPointToVec ℚ 2)).toFinset,
      MvPolynomial.eval v (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) + MvPolynomial.X 1) ^ 2) ≠
        0 := by
  have hmem : (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) + MvPolynomial.X 1) ^ 2) ∈
      {f : MvPolynomial (Fin 2) ℚ | ∃ (c : Fin 1 → ℚ) (a : Fin 1 → Fin 2 → ℚ),
        f = ∑ k, c k • (∑ i, a k i • MvPolynomial.X i) ^ 2} :=
    ⟨fun _ => 1, fun _ _ => 1, by simp [Fin.sum_univ_two]⟩
  have hne : (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) + MvPolynomial.X 1) ^ 2) ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))) h0
    norm_num at h
  exact isHittingSet_genLogHittingSet_sum_pow ℚ 2 1 2 _ hmem hne

end Cslib.Circuits.Arithmetic
