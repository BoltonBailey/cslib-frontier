/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.AnyOrder
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.LogHittingSetGenerator
import CslibFrontier.Computability.Complexity.PerfectHashFamily
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Certified polynomial-time generator for multilinear any-order ROABP hitting sets

This module gives a computable, native multi-tape deterministic polynomial-time generator
`genAnyOrderHittingSet n w` producing the rational hitting set `anyOrderHittingSet F n w` of
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/AnyOrder.lean` for `n`-variate
multilinear polynomials of split rank at most `w` across every variable split, and in particular
for multilinear any-order read-once oblivious algebraic branching programs (ROABPs) of width `w`,
over any field of characteristic zero ([Shpilka2026], Theorem 1.1).

## Relation to the literature

This delivers an intermediate polynomial-time hitting-set generator step toward #891, certifying
deterministic polynomial-time rational enumeration of the multilinear hitting set
`anyOrderHittingSet F n w` ([Shpilka2026], Theorem 1.1, in characteristic zero; see
`isHittingSet_anyOrderHittingSet` and `isHittingSet_anyOrderHittingSet_roabp`). It covers the
multilinear setting in characteristic zero only; bounded individual degree `δ > 1`
(`boundedDegreeHittingSet`), positive characteristic, and `CslibFrontierResults` registration are
outside this module's scope.

## Construction and encoding

Input parameters `(n, w)` are encoded in **unary** (`encProd encUnary encUnary`), matching the
polynomial size of the emitted list (`length_genAnyOrderHittingSet_le`,
`length_genAnyOrderHittingSet_le_poly`). Note that `genConcentratingShifts` and
`genAnyOrderHittingSet` may emit duplicate points, so their list lengths are upper bounds on the
corresponding `Finset` cardinalities; the reused
`Cslib.Complexity.genPerfectHashFamily` helper is duplicate-free and sorted lexicographically.

1. **Perfect hash family enumeration (`Cslib.Complexity.genPerfectHashFamily`):** imported from
   `CslibFrontier.Computability.Complexity.PerfectHashFamily` together with its exact bridge to
   `Cslib.perfectHashFamily`, lexicographic order-embedding correspondence
   (`Cslib.Complexity.getD_genPerfectHashFamily_eq_orderEmbOfFin`), and polynomial-time
   certificate for `r ≤ Nat.log 2 w + 1`
   (`Cslib.Complexity.computableInPolyTime_genPerfectHashFamily`).
2. **Concentrating shifts (`genConcentratingShifts`):** evaluates the Lagrange-interpolated
   `seedPoint` of `ConcentratingShiftSet.lean` in `ℚ` on the grid
   `s ≤ n * |P|`, `τ ≤ n * 2 ^ (⌊lg w⌋ + 1)` for `P = Cslib.perfectHashFamily n (⌊lg w⌋ + 1)`,
   matching `concentratingShifts F P` verbatim over every `[Field F] [CharZero F]`
   (`toFinset_map_genConcentratingShifts`) in polynomial time
   (`computableInPolyTime_genConcentratingShifts`, via
   `Turing.MultiTapeTM.ComputableInPolyTime.rat_prod` and
   `Turing.MultiTapeTM.ComputableInPolyTime.rat_sum`).
3. **Any-order ROABP hitting set (`genAnyOrderHittingSet`):** combines `genConcentratingShifts`
   with `Cslib.Complexity.genPerfectHashFamily n r`, bitmasks `mask < 2 ^ r` encoding
   `J : Finset (Fin r)`, `genLogHittingSet n (2 ^ r * w) n` (reused from
   `LogHittingSetGenerator.lean`), and `t ≤ n` for `r ≤ ⌊lg w⌋`. Casting via `ratPointToVec`
   reproduces `anyOrderHittingSet F n w` verbatim (`toFinset_map_genAnyOrderHittingSet`),
   transferring `isHittingSet_anyOrderHittingSet` and `isHittingSet_anyOrderHittingSet_roabp`,
   with a native multi-tape polynomial-time certificate from unary `(n, w)` to binary
   `encRatPointList` (`computableInPolyTime_genAnyOrderHittingSet`).

## Main definitions

* `Cslib.Circuits.Arithmetic.genConcentratingShifts`: computable rational generator for
  `concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1))`.
* `Cslib.Circuits.Arithmetic.genAnyOrderHittingSet`: computable rational generator for
  `anyOrderHittingSet F n w`.

## Main results

* `Cslib.Circuits.Arithmetic.mem_concentratingShifts_iff_exists_mem_genConcentratingShifts`,
  `Cslib.Circuits.Arithmetic.toFinset_map_genConcentratingShifts`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_genConcentratingShifts`: exact bridge to
  `concentratingShifts` over any `[Field F] [CharZero F]` and polynomial-time certificate.
* `Cslib.Circuits.Arithmetic.length_eq_of_mem_genAnyOrderHittingSet`,
  `Cslib.Circuits.Arithmetic.length_genAnyOrderHittingSet_le`,
  `Cslib.Circuits.Arithmetic.length_genAnyOrderHittingSet_le_poly`: exact point length and
  polynomial list-length bounds.
* `Cslib.Circuits.Arithmetic.mem_anyOrderHittingSet_iff_exists_mem_genAnyOrderHittingSet`,
  `Cslib.Circuits.Arithmetic.toFinset_map_genAnyOrderHittingSet`: exact equality with
  `anyOrderHittingSet F n w` over any `[Field F] [CharZero F]`.
* `Cslib.Circuits.Arithmetic.isHittingSet_genAnyOrderHittingSet`,
  `Cslib.Circuits.Arithmetic.isHittingSet_genAnyOrderHittingSet_roabp`,
  `Cslib.Circuits.Arithmetic.exists_mem_genAnyOrderHittingSet_eval_ne_zero`: hitting-set
  correctness for small-split-rank multilinear polynomials and multilinear any-order ROABPs.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_genAnyOrderHittingSet`: native multi-tape
  deterministic polynomial-time generation from unary `(n, w)` to binary `encRatPointList`.

## References

* [A. Shpilka, *Polynomial-size hitting sets for multilinear any-order read-once algebraic
  branching programs and for set-multilinear depth-3 circuits with constant-size variable
  sets*][Shpilka2026], ECCC TR26-314 (November 9 version), Theorem 1.1 (unrefereed preprint)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Concentrating-shift generator and exact bridge -/

/-- Rational evaluation of the `e`-th Lagrange basis polynomial on nodes `0, …, M - 1` at `s`. -/
private def evalLagrangeBasis (M e s : ℕ) : ℚ :=
  ((List.range M).map fun e' =>
    if e' = e then 1 else ((s : ℚ) - (e' : ℚ)) / ((e : ℚ) - (e' : ℚ))).prod

/-- Rational evaluation of the `j`-th coordinate of `seedPoint` (degree `1`) at `(s, τ)` from a
sorted, duplicate-free list `P` of colourings. -/
private def evalSeedCoord (P : List (List ℕ)) (s τ j : ℕ) : ℚ :=
  ((List.range P.length).map fun e =>
    evalLagrangeBasis P.length e s * (τ : ℚ) ^ 2 ^ (P.getD e []).getD j 0).sum

/-- Computable rational generator emitting the `n`-coordinate points of
`concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1))`. -/
def genConcentratingShifts (n w : ℕ) : List (List ℚ) :=
  let k := Nat.log 2 w + 1
  let P := genPerfectHashFamily n k
  (List.range (n * P.length + 1)).flatMap fun s =>
    (List.range (n * 2 ^ k + 1)).map fun τ =>
      (List.range n).map fun j => evalSeedCoord P s τ j

/-- Exact number of points emitted by `genConcentratingShifts n w` (counting duplicates). -/
theorem length_genConcentratingShifts (n w : ℕ) :
    (genConcentratingShifts n w).length =
      (n * (Cslib.perfectHashFamily n (Nat.log 2 w + 1)).card + 1) *
        (n * 2 ^ (Nat.log 2 w + 1) + 1) := by
  simp [genConcentratingShifts, List.length_flatMap, List.map_const', List.sum_replicate,
    length_genPerfectHashFamily]

/-- Upper bound on `(genConcentratingShifts n w).length` matching
`card_concentratingShifts_perfectHashFamily_le`. -/
theorem length_genConcentratingShifts_le (n w : ℕ) :
    (genConcentratingShifts n w).length ≤
      (n * (n * 2 ^ (25 * (Nat.log 2 w + 1))) + 1) * (n * 2 ^ (Nat.log 2 w + 1) + 1) := by
  rw [length_genConcentratingShifts]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Cslib.card_perfectHashFamily_le _ _)) _)

/-- Every point emitted by `genConcentratingShifts n w` has length `n`. -/
theorem length_eq_of_mem_genConcentratingShifts {n w : ℕ} {pt : List ℚ}
    (hpt : pt ∈ genConcentratingShifts n w) : pt.length = n := by
  simp only [genConcentratingShifts, List.mem_flatMap, List.mem_map, List.mem_range] at hpt
  rcases hpt with ⟨_, -, _, -, rfl⟩
  simp

private theorem evalLagrangeBasis_cast {F : Type*} [Field F] [CharZero F] {M : ℕ}
    (e : Fin M) (s : ℕ) :
    ((evalLagrangeBasis M e.val s : ℚ) : F) =
      ∏ e' ∈ Finset.univ.erase e,
        ((s : F) - ((e' : ℕ) : F)) / (((e : ℕ) : F) - ((e' : ℕ) : F)) := by
  rw [evalLagrangeBasis, Rat.cast_list_prod, List.map_map,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.prod_univ_eq_prod_range, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  simp only [Function.comp_apply, ↓reduceIte, Rat.cast_one, one_mul]
  refine Finset.prod_congr rfl fun e' he' => ?_
  have hne : e'.val ≠ e.val := Fin.val_ne_of_ne (Finset.mem_erase.mp he').1
  rw [ite_eq_right hne]
  push_cast
  rfl

private theorem evalSeedCoord_cast {F : Type*} [Field F] [CharZero F] (n k s τ : ℕ) (j : Fin n) :
    ((evalSeedCoord (genPerfectHashFamily n k) s τ j.val : ℚ) : F) =
      ((seedPoint F 1 (Cslib.perfectHashFamily n k) j).eval
        (Polynomial.C (s : F))).eval (τ : F) := by
  rw [evalSeedCoord, length_genPerfectHashFamily, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range, eval_eval_C_seedPoint]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    evalLagrangeBasis_cast e s, getD_genPerfectHashFamily_eq_orderEmbOfFin n k e j]

private theorem ratPointToVec_seedPoint {F : Type*} [Field F] [CharZero F] (n k s τ : ℕ) :
    ratPointToVec F n ((List.range n).map fun j =>
        evalSeedCoord (genPerfectHashFamily n k) s τ j) =
      fun j => ((seedPoint F 1 (Cslib.perfectHashFamily n k) j).eval
        (Polynomial.C (s : F))).eval (τ : F) := by
  funext j
  simp only [ratPointToVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some, evalSeedCoord_cast]

/-- Exact membership equivalence between
`concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1))` and the points emitted by
`genConcentratingShifts n w` cast into any field `F` of characteristic zero. -/
theorem mem_concentratingShifts_iff_exists_mem_genConcentratingShifts {F : Type*} [Field F]
    [CharZero F] {n w : ℕ} {v : Fin n → F} :
    v ∈ concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1)) ↔
      ∃ pt ∈ genConcentratingShifts n w, ratPointToVec F n pt = v := by
  rw [concentratingShifts_eq, mem_boundedDegreeShifts]
  simp only [genConcentratingShifts, length_genPerfectHashFamily, mul_one, List.mem_flatMap,
    List.mem_map, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨s, hs, τ, hτ, rfl⟩
    exact ⟨_, ⟨s, hs, τ, hτ, rfl⟩, ratPointToVec_seedPoint n (Nat.log 2 w + 1) s τ⟩
  · rintro ⟨_, ⟨s, hs, τ, hτ, rfl⟩, rfl⟩
    exact ⟨s, hs, τ, hτ, ratPointToVec_seedPoint n (Nat.log 2 w + 1) s τ⟩

/-- Over any field `F` of characteristic zero, casting `genConcentratingShifts n w` into
`Fin n → F` reproduces `concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1))`
verbatim. -/
theorem toFinset_map_genConcentratingShifts (F : Type*) [Field F] [CharZero F] (n w : ℕ)
    [DecidableEq (Fin n → F)] :
    ((genConcentratingShifts n w).map (ratPointToVec F n)).toFinset =
      concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1)) := by
  ext v
  simp only [List.mem_toFinset, List.mem_map,
    mem_concentratingShifts_iff_exists_mem_genConcentratingShifts]

/-! ### Multilinear any-order ROABP hitting-set generator and correctness -/

/-- Combine a shift `a`, colouring `h`, colour-subset bitmask `mask`, logarithmic hitting-set
point `b`, and scalar `t` into the point `v ↦ a v + (if mask.testBit (h v) then 0 else t * b v)`. -/
private def combineAnyOrderPoint (n : ℕ) (a : List ℚ) (h : List ℕ) (mask : ℕ)
    (b : List ℚ) (t : ℕ) : List ℚ :=
  (List.range n).map fun v =>
    a.getD v 0 + if mask.testBit (h.getD v 0) then 0 else (t : ℚ) * b.getD v 0

/-- Emit all combined points for one colour count `r` from precomputed lists `shifts`, `hs`, `bs`,
and mask-range bound `M = 2 ^ r`. -/
private def genAnyOrderLayer (n : ℕ) (shifts : List (List ℚ)) (hs : List (List ℕ)) (M : ℕ)
    (bs : List (List ℚ)) : List (List ℚ) :=
  shifts.flatMap fun a =>
    hs.flatMap fun h =>
      (List.range M).flatMap fun mask =>
        bs.flatMap fun b =>
          (List.range (n + 1)).map fun t =>
            combineAnyOrderPoint n a h mask b t

/-- Computable polynomial-time hitting-set generator emitting the `n`-coordinate rational points
of `anyOrderHittingSet F n w` for multilinear any-order ROABPs of width `w`. -/
def genAnyOrderHittingSet (n w : ℕ) : List (List ℚ) :=
  let shifts := genConcentratingShifts n w
  shifts ++
    (List.range (Nat.log 2 w + 1)).flatMap fun r =>
      genAnyOrderLayer n shifts (genPerfectHashFamily n r) (2 ^ r)
        (genLogHittingSet n (2 ^ r * w) n)

/-- Every point emitted by `genAnyOrderHittingSet n w` has length `n`. -/
theorem length_eq_of_mem_genAnyOrderHittingSet {n w : ℕ} {pt : List ℚ}
    (hpt : pt ∈ genAnyOrderHittingSet n w) : pt.length = n := by
  simp only [genAnyOrderHittingSet, List.mem_append, List.mem_flatMap, genAnyOrderLayer,
    List.mem_map] at hpt
  rcases hpt with hpt | ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩
  · exact length_eq_of_mem_genConcentratingShifts hpt
  · simp [combineAnyOrderPoint]

private theorem length_genAnyOrderLayer (n : ℕ) (shifts : List (List ℚ)) (hs : List (List ℕ))
    (M : ℕ) (bs : List (List ℚ)) :
    (genAnyOrderLayer n shifts hs M bs).length =
      shifts.length * (hs.length * (M * (bs.length * (n + 1)))) := by
  simp [genAnyOrderLayer, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Upper bound on `(genAnyOrderHittingSet n w).length` matching `card_anyOrderHittingSet_le`. -/
theorem length_genAnyOrderHittingSet_le (n w : ℕ) :
    (genAnyOrderHittingSet n w).length ≤
      (n * (n * 2 ^ (25 * (Nat.log 2 w + 1))) + 1) * (n * 2 ^ (Nat.log 2 w + 1) + 1) *
        (1 + ∑ r ∈ Finset.range (Nat.log 2 w + 1), n * 2 ^ (25 * r) *
          (2 ^ r * ((n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1)))) := by
  simp only [genAnyOrderHittingSet, List.length_append, List.length_flatMap,
    length_genAnyOrderLayer, length_genLogHittingSet]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Finset.mul_sum]
  have hfactor : ∀ A S : ℕ, A + A * S = A * (1 + S) := fun A S => by ring
  rw [hfactor]
  refine Nat.mul_le_mul (length_genConcentratingShifts_le n w)
    (Nat.add_le_add_left (Finset.sum_le_sum fun r _ => ?_) 1)
  exact Nat.mul_le_mul_right _ (length_genPerfectHashFamily_le n r)

/-- Explicit closed-form polynomial bound on the number of points emitted by
`genAnyOrderHittingSet n w`. -/
theorem length_genAnyOrderHittingSet_le_poly (n w : ℕ) :
    (genAnyOrderHittingSet n w).length ≤ 2 ^ 26 * (n + 1) ^ 7 * (w + 1) ^ 57 := by
  set L := Nat.log 2 w
  have hW : 1 ≤ w + 1 := Nat.succ_pos w
  have hL : 2 ^ L ≤ w + 1 := Nat.pow_log_le_add_one 2 w
  have hL1 : 2 ^ (L + 1) ≤ 2 * (w + 1) := two_pow_le_of_le_log_succ le_rfl
  have hLle : L + 1 ≤ w + 1 := Nat.add_le_add_right (Nat.log_le_self 2 w) 1
  have h1 : n * (n * 2 ^ (25 * (L + 1))) + 1 ≤ 2 ^ 25 * (n + 1) ^ 2 * (w + 1) ^ 25 := by
    have hp : 2 ^ (25 * (L + 1)) ≤ 2 ^ 25 * (w + 1) ^ 25 := by
      rw [mul_comm 25, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hL1 25
    have hpos : 1 ≤ 2 ^ 25 * (w + 1) ^ 25 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc n * (n * 2 ^ (25 * (L + 1))) + 1
        ≤ n * (n * (2 ^ 25 * (w + 1) ^ 25)) + 2 ^ 25 * (w + 1) ^ 25 := by gcongr
      _ = (n ^ 2 + 1) * (2 ^ 25 * (w + 1) ^ 25) := by ring
      _ ≤ (n + 1) ^ 2 * (2 ^ 25 * (w + 1) ^ 25) :=
          Nat.mul_le_mul_right _ (by nlinarith only [Nat.zero_le n])
      _ = 2 ^ 25 * (n + 1) ^ 2 * (w + 1) ^ 25 := by ring
  have h2 : n * 2 ^ (L + 1) + 1 ≤ 2 * (n + 1) * (w + 1) := by
    nlinarith [Nat.mul_le_mul_left n hL1]
  have hterm : ∀ r ∈ Finset.range (L + 1),
      n * 2 ^ (25 * r) * (2 ^ r * ((n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1))) ≤
        n * (n + 1) ^ 3 * (w + 1) ^ 30 := by
    intro r hr
    have hr' : 2 ^ r ≤ w + 1 :=
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).trans hL
    have hr25 : 2 ^ (25 * r) ≤ (w + 1) ^ 25 := by
      rw [mul_comm 25, pow_mul]
      exact Nat.pow_le_pow_left hr' 25
    have hrw : 2 ^ r * w ≤ (w + 1) ^ 2 := by nlinarith
    have hW24 : (w + 1) ^ 2 ≤ (w + 1) ^ 4 := Nat.pow_le_pow_right hW (by decide)
    have hB : n * (2 ^ r * w) ^ 2 + 2 ^ r * w ≤ (n + 1) * (w + 1) ^ 4 := by
      calc n * (2 ^ r * w) ^ 2 + 2 ^ r * w
          ≤ n * ((w + 1) ^ 2) ^ 2 + (w + 1) ^ 2 := by gcongr
        _ = n * (w + 1) ^ 4 + (w + 1) ^ 2 := by ring
        _ ≤ n * (w + 1) ^ 4 + (w + 1) ^ 4 := by gcongr
        _ = (n + 1) * (w + 1) ^ 4 := by ring
    have hlog : n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1 ≤ (n + 1) ^ 2 * (w + 1) ^ 4 := by
      have hpos : 1 ≤ (n + 1) * (w + 1) ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith [Nat.mul_le_mul_left n hB]
    calc n * 2 ^ (25 * r) * (2 ^ r * ((n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1)))
        ≤ n * (w + 1) ^ 25 * ((w + 1) * ((n + 1) ^ 2 * (w + 1) ^ 4 * (n + 1))) := by gcongr
      _ = n * (n + 1) ^ 3 * (w + 1) ^ 30 := by ring
  have h3 : 1 + ∑ r ∈ Finset.range (L + 1), n * 2 ^ (25 * r) *
      (2 ^ r * ((n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1))) ≤
        (n + 1) ^ 4 * (w + 1) ^ 31 := by
    have hpos : 1 ≤ (n + 1) ^ 3 * (w + 1) ^ 31 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 1 + ∑ r ∈ Finset.range (L + 1), _
        ≤ 1 + ∑ _r ∈ Finset.range (L + 1), n * (n + 1) ^ 3 * (w + 1) ^ 30 :=
          Nat.add_le_add_left (Finset.sum_le_sum hterm) 1
      _ = 1 + (L + 1) * (n * (n + 1) ^ 3 * (w + 1) ^ 30) := by simp
      _ ≤ (n + 1) ^ 3 * (w + 1) ^ 31 + (w + 1) * (n * (n + 1) ^ 3 * (w + 1) ^ 30) := by gcongr
      _ = (n + 1) ^ 4 * (w + 1) ^ 31 := by ring
  calc (genAnyOrderHittingSet n w).length
      ≤ _ := length_genAnyOrderHittingSet_le n w
    _ ≤ (2 ^ 25 * (n + 1) ^ 2 * (w + 1) ^ 25) * (2 * (n + 1) * (w + 1)) *
          ((n + 1) ^ 4 * (w + 1) ^ 31) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 2 ^ 26 * (n + 1) ^ 7 * (w + 1) ^ 57 := by ring

private theorem ratPointToVec_combineAnyOrderPoint {F : Type*} [Field F] [CharZero F]
    {n r : ℕ} (a b : List ℚ) (h : Fin n → Fin r) (mask t : ℕ) (J : Finset (Fin r))
    (hJ : ∀ c : Fin r, mask.testBit c.val = true ↔ c ∈ J) :
    ratPointToVec F n (combineAnyOrderPoint n a (List.ofFn fun i => (h i : ℕ)) mask b t) =
      fun v => ratPointToVec F n a v +
        if h v ∈ J then 0 else (t : F) * ratPointToVec F n b v := by
  funext v
  simp only [ratPointToVec, combineAnyOrderPoint, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range v.isLt, Option.map_some, Option.getD_some, List.getElem?_ofFn, v.isLt,
    ↓reduceDIte, Rat.cast_add]
  congr 1
  by_cases hv : h v ∈ J
  · rw [ite_eq_left ((hJ (h v)).mpr hv), ite_eq_left hv, Rat.cast_zero]
  · rw [ite_eq_right (mt (hJ (h v)).mp hv), ite_eq_right hv, Rat.cast_mul, Rat.cast_natCast]

/-- Exact membership equivalence between `anyOrderHittingSet F n w` and the points emitted by
`genAnyOrderHittingSet n w` cast into any field `F` of characteristic zero. -/
theorem mem_anyOrderHittingSet_iff_exists_mem_genAnyOrderHittingSet {F : Type*} [Field F]
    [CharZero F] {n w : ℕ} {v : Fin n → F} :
    v ∈ anyOrderHittingSet F n w ↔
      ∃ pt ∈ genAnyOrderHittingSet n w, ratPointToVec F n pt = v := by
  rw [mem_anyOrderHittingSet]
  simp only [genAnyOrderHittingSet, genAnyOrderLayer, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_range]
  constructor
  · rintro (hv | ⟨r, hr, a, ha, h, hh, J, b, hb, t, ht, rfl⟩)
    · obtain ⟨pt, hpt, hvec⟩ :=
        mem_concentratingShifts_iff_exists_mem_genConcentratingShifts.mp hv
      exact ⟨pt, .inl hpt, hvec⟩
    · obtain ⟨pa, hpa, rfl⟩ :=
        mem_concentratingShifts_iff_exists_mem_genConcentratingShifts.mp ha
      obtain ⟨pb, hpb, rfl⟩ := mem_logHittingSet_iff_exists_mem_genLogHittingSet.mp hb
      let mask := Nat.ofBits fun c : Fin r => decide (c ∈ J)
      have hJ : ∀ c : Fin r, mask.testBit c.val = true ↔ c ∈ J := fun c => by
        simp [mask, Nat.testBit_ofBits_lt _ _ c.isLt]
      refine ⟨_, .inr ⟨r, Nat.lt_succ_of_le hr, pa, hpa, List.ofFn fun i => (h i : ℕ),
        mem_genPerfectHashFamily.mpr ⟨h, hh, rfl⟩, mask, Nat.ofBits_lt_two_pow _, pb, hpb,
        t, Nat.lt_succ_of_le ht, rfl⟩, ?_⟩
      exact ratPointToVec_combineAnyOrderPoint pa pb h mask t J hJ
  · rintro ⟨pt, hpt | ⟨r, hr, pa, hpa, lh, hlh, mask, -, pb, hpb, t, ht, rfl⟩, hvec⟩
    · exact .inl (mem_concentratingShifts_iff_exists_mem_genConcentratingShifts.mpr
        ⟨pt, hpt, hvec⟩)
    · obtain ⟨h, hh, rfl⟩ := mem_genPerfectHashFamily.mp hlh
      let J : Finset (Fin r) := Finset.univ.filter fun c => mask.testBit c.val = true
      refine .inr ⟨r, Nat.lt_succ_iff.mp hr, ratPointToVec F n pa,
        mem_concentratingShifts_iff_exists_mem_genConcentratingShifts.mpr ⟨pa, hpa, rfl⟩,
        h, hh, J, ratPointToVec F n pb,
        mem_logHittingSet_iff_exists_mem_genLogHittingSet.mpr ⟨pb, hpb, rfl⟩,
        t, Nat.lt_succ_iff.mp ht, ?_⟩
      rw [← hvec]
      exact ratPointToVec_combineAnyOrderPoint pa pb h mask t J (fun c => by simp [J])

/-- Over any field `F` of characteristic zero, casting `genAnyOrderHittingSet n w` into `Fin n → F`
reproduces `anyOrderHittingSet F n w` verbatim. -/
theorem toFinset_map_genAnyOrderHittingSet (F : Type*) [Field F] [CharZero F] (n w : ℕ)
    [DecidableEq (Fin n → F)] :
    ((genAnyOrderHittingSet n w).map (ratPointToVec F n)).toFinset = anyOrderHittingSet F n w := by
  ext v
  simp only [List.mem_toFinset, List.mem_map,
    mem_anyOrderHittingSet_iff_exists_mem_genAnyOrderHittingSet]

/-- **Hitting-set correctness for multilinear polynomials of small split rank:** over any field `F`
of characteristic zero, the points emitted by `genAnyOrderHittingSet n w` hit every nonzero
multilinear `n`-variate polynomial of split rank at most `w` across every variable split. -/
theorem isHittingSet_genAnyOrderHittingSet (F : Type*) [Field F] [CharZero F] (n w : ℕ)
    [DecidableEq (Fin n → F)] :
    IsHittingSet (((genAnyOrderHittingSet n w).map (ratPointToVec F n)).toFinset)
      {f | (∀ i, f.degreeOf i ≤ 1) ∧
        ∀ U : Finset (Fin n), MvPolynomial.SplitRankLE (U : Set (Fin n)) w f} := by
  rw [toFinset_map_genAnyOrderHittingSet]
  exact isHittingSet_anyOrderHittingSet

/-- **Hitting-set correctness for multilinear any-order ROABPs** ([Shpilka2026], Theorem 1.1, in
characteristic zero): over any field `F` of characteristic zero, the points emitted by
`genAnyOrderHittingSet n w` hit every nonzero multilinear `n`-variate polynomial computed by
width-`w` read-once oblivious algebraic branching programs in every variable order. -/
theorem isHittingSet_genAnyOrderHittingSet_roabp (F : Type*) [Field F] [CharZero F] (n w : ℕ)
    [DecidableEq (Fin n → F)] :
    IsHittingSet (((genAnyOrderHittingSet n w).map (ratPointToVec F n)).toFinset)
      {f | (∀ i, f.degreeOf i ≤ 1) ∧ IsAnyOrderROABP w f} := by
  rw [toFinset_map_genAnyOrderHittingSet]
  exact isHittingSet_anyOrderHittingSet_roabp

/-- Explicit witness form of `isHittingSet_genAnyOrderHittingSet_roabp`: every nonzero multilinear
polynomial in `n` variables computed by width-`w` any-order ROABPs over a characteristic-zero field
`F` evaluates nonzero on at least one length-`n` point emitted by `genAnyOrderHittingSet n w`. -/
theorem exists_mem_genAnyOrderHittingSet_eval_ne_zero {F : Type*} [Field F] [CharZero F]
    {n w : ℕ} {f : MvPolynomial (Fin n) F} (hmul : ∀ i, f.degreeOf i ≤ 1)
    (hroabp : IsAnyOrderROABP w f) (hf0 : f ≠ 0) :
    ∃ pt ∈ genAnyOrderHittingSet n w,
      pt.length = n ∧ MvPolynomial.eval (ratPointToVec F n pt) f ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := isHittingSet_anyOrderHittingSet_roabp (F := F) f ⟨hmul, hroabp⟩ hf0
  obtain ⟨pt, hpt, rfl⟩ := mem_anyOrderHittingSet_iff_exists_mem_genAnyOrderHittingSet.mp hv
  exact ⟨pt, hpt, length_eq_of_mem_genAnyOrderHittingSet hpt, hne⟩

/-! ### Native multi-tape polynomial-time certificates -/

/-- Power `2 ^ c` capped to `2 * (w + 1)` so it is computable in unary from unary `w` and binary
`c`, agreeing with `2 ^ c` whenever `c ≤ Nat.log 2 w + 1`. -/
private def cappedTwoPow (w c : ℕ) : ℕ :=
  min (2 * (w + 1)) (2 ^ min (Nat.log 2 w + 1) c)

private theorem cappedTwoPow_eq {w c : ℕ} (hc : c ≤ Nat.log 2 w + 1) :
    cappedTwoPow w c = 2 ^ c := by
  rw [cappedTwoPow, Nat.min_eq_right hc, Nat.min_eq_right (two_pow_le_of_le_log_succ hc)]

private theorem computableInPolyTime_cappedTwoPow {α : Type} {encIn : α ↪ List Bool}
    {w c : α → ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => cappedTwoPow (w x) (c x)) encIn encUnary := by
  have hlog : ComputableInPolyTime (fun x => Nat.log 2 (w x) + 1) encIn encUnary := by polytime
  have hcap : ComputableInPolyTime (fun x => 2 * (w x + 1)) encIn encUnary := by polytime
  exact .binary_min_unary' hcap
    (ComputableInPolyTime.binary_two_pow.comp (.binary_min_unary' hlog hc))

/-- Inputs `(M, e, s)` for `evalLagrangeBasis`. -/
private structure LagrangeIn where
  /-- Number of interpolation nodes `M`. -/
  M : ℕ
  /-- Basis index `e`. -/
  e : ℕ
  /-- Evaluation point `s`. -/
  s : ℕ

private enc_structure encLagrangeIn : LagrangeIn where
  M : encUnary,
  e : encUnary,
  s : encUnary

private theorem computableInPolyTime_evalLagrangeBasis :
    ComputableInPolyTime
      (fun z : LagrangeIn => evalLagrangeBasis z.M z.e z.s) encLagrangeIn encRat := by
  have hterm : ComputableInPolyTime
      (fun y : LagrangeIn × ℕ =>
        if y.2 = y.1.e then (1 : ℚ)
        else ((y.1.s : ℚ) - (y.2 : ℚ)) / ((y.1.e : ℚ) - (y.2 : ℚ)))
      (encProd encLagrangeIn encUnary) encRat := by
    have he : ComputableInPolyTime (fun y : LagrangeIn × ℕ => y.1.e)
        (encProd encLagrangeIn encUnary) encUnary := by polytime
    have hs : ComputableInPolyTime (fun y : LagrangeIn × ℕ => y.1.s)
        (encProd encLagrangeIn encUnary) encUnary := by polytime
    have he' : ComputableInPolyTime (fun y : LagrangeIn × ℕ => y.2)
        (encProd encLagrangeIn encUnary) encUnary := .snd _ _
    have toRat (f : LagrangeIn × ℕ → ℕ)
        (hf : ComputableInPolyTime f (encProd encLagrangeIn encUnary) encUnary) :
        ComputableInPolyTime (fun y => (f y : ℚ)) (encProd encLagrangeIn encUnary) encRat :=
      ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hf)
    have hfrac := ComputableInPolyTime.rat_div'
      (.rat_sub' (toRat _ hs) (toRat _ he')) (.rat_sub' (toRat _ he) (toRat _ he'))
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite' (.decide_eq' he' he) (.const 1) hfrac
  exact ComputableInPolyTime.rat_prod.comp (.listTabulate (by polytime) hterm)

/-- Inputs `(P, w, s, τ, j)` for capped evaluation of `evalSeedCoord`. -/
private structure SeedCoordIn where
  /-- Sorted, duplicate-free colouring list `P`. -/
  P : List (List ℕ)
  /-- Width parameter `w` capping `2 ^ c ≤ 2 * (w + 1)`. -/
  w : ℕ
  /-- Seed evaluation point `s`. -/
  s : ℕ
  /-- Curve evaluation point `τ`. -/
  τ : ℕ
  /-- Coordinate index `j`. -/
  j : ℕ

private enc_structure encSeedCoordIn : SeedCoordIn where
  P : encNatPointList,
  w : encUnary,
  s : encUnary,
  τ : encUnary,
  j : encUnary

private theorem computableInPolyTime_evalSeedCoordCapped :
    ComputableInPolyTime
      (fun z : SeedCoordIn =>
        ((List.range z.P.length).map fun e =>
          evalLagrangeBasis z.P.length e z.s *
            (z.τ : ℚ) ^ cappedTwoPow z.w ((z.P.getD e []).getD z.j 0)).sum)
      encSeedCoordIn encRat := by
  have hM : ComputableInPolyTime (fun z : SeedCoordIn => z.P.length) encSeedCoordIn encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp (by polytime)
  have hterm : ComputableInPolyTime
      (fun y : SeedCoordIn × ℕ =>
        evalLagrangeBasis y.1.P.length y.2 y.1.s *
          (y.1.τ : ℚ) ^ cappedTwoPow y.1.w ((y.1.P.getD y.2 []).getD y.1.j 0))
      (encProd encSeedCoordIn encUnary) encRat := by
    have hM' : ComputableInPolyTime (fun y : SeedCoordIn × ℕ => y.1.P.length)
        (encProd encSeedCoordIn encUnary) encUnary := hM.comp (.fst _ _)
    have hlagIn : ComputableInPolyTime
        (fun y : SeedCoordIn × ℕ => LagrangeIn.mk y.1.P.length y.2 y.1.s)
        (encProd encSeedCoordIn encUnary) encLagrangeIn := by polytime
    have hlag := computableInPolyTime_evalLagrangeBasis.comp hlagIn
    have hrow := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
      (encIn := encProd encSeedCoordIn encUnary)
      (list := fun y : SeedCoordIn × ℕ => y.1.P) (by polytime) (.snd _ _) []
    have hc := ComputableInPolyTime.listGetDWithInput (encA := encNat) hrow
      (index := fun y : SeedCoordIn × ℕ => y.1.j) (by polytime) 0
    have hexp := computableInPolyTime_cappedTwoPow
      (w := fun y : SeedCoordIn × ℕ => y.1.w) (by polytime) hc
    have hτ : ComputableInPolyTime (fun y : SeedCoordIn × ℕ => (y.1.τ : ℚ))
        (encProd encSeedCoordIn encUnary) encRat :=
      ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
    exact .rat_mul' hlag (.rat_pow' hτ hexp)
  exact ComputableInPolyTime.rat_sum.comp (.listTabulate hM hterm)

/-- Context `(n, w, P, T)` for `genConcentratingShifts`. -/
private structure ShiftsCtx where
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Width parameter `w`. -/
  w : ℕ
  /-- Precomputed `genPerfectHashFamily n (Nat.log 2 w + 1)`. -/
  P : List (List ℕ)
  /-- Upper bound `n * 2 ^ (Nat.log 2 w + 1) + 1` on `τ`. -/
  T : ℕ

private enc_structure encShiftsCtx : ShiftsCtx where
  n : encUnary,
  w : encUnary,
  P : encNatPointList,
  T : encUnary

/-- **Deterministic polynomial-time concentrating-shift generator:** on unary `(n, w)`,
`genConcentratingShifts n w` is computable in deterministic polynomial time on a multi-tape Turing
machine, outputting binary-encoded rational points (`encRatPointList`). -/
@[fun_prop]
theorem computableInPolyTime_genConcentratingShifts :
    ComputableInPolyTime (fun p : ℕ × ℕ => genConcentratingShifts p.1 p.2)
      (encProd encUnary encUnary) encRatPointList := by
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encProd encUnary encUnary) encUnary :=
    .fst _ _
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encProd encUnary encUnary) encUnary :=
    .snd _ _
  have hk := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_log_two.comp hw) (.const 1)
  have hP := computableInPolyTime_genPerfectHashFamily hn hk hw (fun _ => le_rfl)
  have h2k := computableInPolyTime_cappedTwoPow hw
    (ComputableInPolyTime.unary_to_binary.comp hk)
  have hctx : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ShiftsCtx.mk p.1 p.2 (genPerfectHashFamily p.1 (Nat.log 2 p.2 + 1))
          (p.1 * cappedTwoPow p.2 (Nat.log 2 p.2 + 1) + 1))
      (encProd encUnary encUnary) encShiftsCtx := by polytime
  have hgrid : ComputableInPolyTime
      (fun c : ShiftsCtx =>
        (List.range (c.n * c.P.length + 1)).flatMap fun s : ℕ =>
          (List.range c.T).map fun τ : ℕ =>
            (List.range c.n).map fun j : ℕ =>
              ((List.range c.P.length).map fun e : ℕ =>
                evalLagrangeBasis c.P.length e s *
                  (τ : ℚ) ^ cappedTwoPow c.w ((c.P.getD e []).getD j 0)).sum)
      encShiftsCtx encRatPointList := by
    refine .flatMapWithInput (by polytime) ?_
    refine .mapWithInput (by polytime) ?_
    refine .mapWithInput (by polytime) ?_
    have hsc : ComputableInPolyTime
        (fun z : ((ShiftsCtx × ℕ) × ℕ) × ℕ =>
          SeedCoordIn.mk z.1.1.1.P z.1.1.1.w z.1.1.2 z.1.2 z.2)
        (encProd (encProd (encProd encShiftsCtx encUnary) encUnary) encUnary)
        encSeedCoordIn := by polytime
    exact computableInPolyTime_evalSeedCoordCapped.comp hsc
  refine (hgrid.comp hctx).of_enc_eq fun p => congrArg encRatPointList ?_
  simp only [Function.comp_apply, genConcentratingShifts, evalSeedCoord, cappedTwoPow_eq le_rfl]
  refine congrArg List.flatten (List.map_congr_left fun s _ =>
    List.map_congr_left fun τ _ => List.map_congr_left fun j _ =>
      congrArg List.sum (List.map_congr_left fun e _ => ?_))
  rw [cappedTwoPow_eq (getD_getD_genPerfectHashFamily_le p.1 (Nat.log 2 p.2 + 1) e j)]

private abbrev encNatCoordList : List ℕ ↪ List Bool := encList encNat
private abbrev encRatCoordList : List ℚ ↪ List Bool := encList encRat

/-- Inputs for `combineAnyOrderPoint`. -/
private structure CombinePointIn where
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Shift point `a`. -/
  a : List ℚ
  /-- Colouring `h`. -/
  h : List ℕ
  /-- Colour-subset bitmask `mask`. -/
  mask : ℕ
  /-- Logarithmic hitting-set point `b`. -/
  b : List ℚ
  /-- Scalar `t`. -/
  t : ℕ

private enc_structure encCombinePointIn : CombinePointIn where
  n : encUnary,
  a : encRatCoordList,
  h : encNatCoordList,
  mask : encUnary,
  b : encRatCoordList,
  t : encUnary

private theorem computableInPolyTime_combineAnyOrderPoint :
    ComputableInPolyTime
      (fun c : CombinePointIn => combineAnyOrderPoint c.n c.a c.h c.mask c.b c.t)
      encCombinePointIn (encList encRat) := by
  have hbody : ComputableInPolyTime
      (fun z : CombinePointIn × ℕ =>
        z.1.a.getD z.2 0 +
          if z.1.mask.testBit (z.1.h.getD z.2 0) then 0 else (z.1.t : ℚ) * z.1.b.getD z.2 0)
      (encProd encCombinePointIn encUnary) encRat := by
    have ha := ComputableInPolyTime.listGetDWithInput (encA := encRat)
      (encIn := encProd encCombinePointIn encUnary)
      (list := fun z : CombinePointIn × ℕ => z.1.a) (by polytime) (.snd _ _) 0
    have hb := ComputableInPolyTime.listGetDWithInput (encA := encRat)
      (encIn := encProd encCombinePointIn encUnary)
      (list := fun z : CombinePointIn × ℕ => z.1.b) (by polytime) (.snd _ _) 0
    have hh := ComputableInPolyTime.listGetDWithInput (encA := encNat)
      (encIn := encProd encCombinePointIn encUnary)
      (list := fun z : CombinePointIn × ℕ => z.1.h) (by polytime) (.snd _ _) 0
    have hbit := ComputableInPolyTime.binary_testBit_binary
      (n := fun z : CombinePointIn × ℕ => z.1.mask) (by polytime) hh
    have ht : ComputableInPolyTime (fun z : CombinePointIn × ℕ => (z.1.t : ℚ))
        (encProd encCombinePointIn encUnary) encRat :=
      ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
    exact .rat_add' ha (.ite hbit (.const 0) (.rat_mul' ht hb))
  exact .listTabulate (by polytime) hbody

/-- Inputs for `genAnyOrderLayer`. -/
private structure AnyOrderLayerIn where
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Precomputed concentrating shifts. -/
  shifts : List (List ℚ)
  /-- Precomputed perfect hash family for `r` colours. -/
  hs : List (List ℕ)
  /-- Bitmask range bound `M = 2 ^ r`. -/
  M : ℕ
  /-- Precomputed logarithmic hitting set for rank `2 ^ r * w`. -/
  bs : List (List ℚ)

private enc_structure encAnyOrderLayerIn : AnyOrderLayerIn where
  n : encUnary,
  shifts : encRatPointList,
  hs : encNatPointList,
  M : encUnary,
  bs : encRatPointList

private theorem computableInPolyTime_genAnyOrderLayer :
    ComputableInPolyTime
      (fun c : AnyOrderLayerIn => genAnyOrderLayer c.n c.shifts c.hs c.M c.bs)
      encAnyOrderLayerIn encRatPointList := by
  refine .flatMapWithInput (by polytime) ?_
  refine .flatMapWithInput (by polytime) ?_
  refine .flatMapWithInput (by polytime) ?_
  refine .flatMapWithInput (by polytime) ?_
  refine .mapWithInput (by polytime) ?_
  exact computableInPolyTime_combineAnyOrderPoint.comp
    (g := fun z : ((((AnyOrderLayerIn × List ℚ) × List ℕ) × ℕ) × List ℚ) × ℕ =>
      CombinePointIn.mk z.1.1.1.1.1.n z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2)
    (by polytime)

/-- Outer context `(n, w, shifts)` for `genAnyOrderHittingSet`. -/
private structure AnyOrderCtx where
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Width parameter `w`. -/
  w : ℕ
  /-- Precomputed concentrating shifts. -/
  shifts : List (List ℚ)

private enc_structure encAnyOrderCtx : AnyOrderCtx where
  n : encUnary,
  w : encUnary,
  shifts : encRatPointList

/-- **Deterministic polynomial-time multilinear any-order ROABP hitting-set generator:** on unary
`(n, w)` (`encProd encUnary encUnary`), `genAnyOrderHittingSet n w` is computable in deterministic
polynomial time on a multi-tape Turing machine, producing binary-encoded rational points
(`encRatPointList`). -/
@[fun_prop]
theorem computableInPolyTime_genAnyOrderHittingSet :
    ComputableInPolyTime (fun p : ℕ × ℕ => genAnyOrderHittingSet p.1 p.2)
      (encProd encUnary encUnary) encRatPointList := by
  have hshifts := computableInPolyTime_genConcentratingShifts
  have hctx : ComputableInPolyTime
      (fun p : ℕ × ℕ => AnyOrderCtx.mk p.1 p.2 (genConcentratingShifts p.1 p.2))
      (encProd encUnary encUnary) encAnyOrderCtx := by polytime
  have hlayer : ComputableInPolyTime
      (fun z : AnyOrderCtx × ℕ =>
        genAnyOrderLayer z.1.n z.1.shifts
          (genPerfectHashFamily z.1.n (min z.2 (Nat.log 2 z.1.w + 1)))
          (cappedTwoPow z.1.w z.2)
          (genLogHittingSet z.1.n (cappedTwoPow z.1.w z.2 * z.1.w) z.1.n))
      (encProd encAnyOrderCtx encUnary) encRatPointList := by
    have hn : ComputableInPolyTime (fun z : AnyOrderCtx × ℕ => z.1.n)
        (encProd encAnyOrderCtx encUnary) encUnary := by polytime
    have hw : ComputableInPolyTime (fun z : AnyOrderCtx × ℕ => z.1.w)
        (encProd encAnyOrderCtx encUnary) encUnary := by polytime
    have hr : ComputableInPolyTime
        (fun z : AnyOrderCtx × ℕ => min z.2 (Nat.log 2 z.1.w + 1))
        (encProd encAnyOrderCtx encUnary) encUnary :=
      ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.snd _ _).prod
        (.unary_add' (ComputableInPolyTime.unary_log_two.comp hw) (.const 1)))
    have hhs := computableInPolyTime_genPerfectHashFamily hn hr hw (fun _ => min_le_right _ _)
    have hM := computableInPolyTime_cappedTwoPow hw
      (ComputableInPolyTime.unary_to_binary.comp (.snd encAnyOrderCtx encUnary))
    have hbsIn : ComputableInPolyTime
        (fun z : AnyOrderCtx × ℕ => (z.1.n, cappedTwoPow z.1.w z.2 * z.1.w, z.1.n))
        (encProd encAnyOrderCtx encUnary) (encProd encUnary (encProd encUnary encUnary)) := by
      polytime
    have hbs := computableInPolyTime_genLogHittingSet.comp hbsIn
    exact computableInPolyTime_genAnyOrderLayer.comp
      (g := fun z : AnyOrderCtx × ℕ =>
        AnyOrderLayerIn.mk z.1.n z.1.shifts
          (genPerfectHashFamily z.1.n (min z.2 (Nat.log 2 z.1.w + 1)))
          (cappedTwoPow z.1.w z.2)
          (genLogHittingSet z.1.n (cappedTwoPow z.1.w z.2 * z.1.w) z.1.n))
      (by polytime)
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (Nat.log 2 p.2 + 1))
      (encProd encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (.unary_add' (ComputableInPolyTime.unary_log_two.comp (.snd _ _)) (.const 1))
  have hrest := ComputableInPolyTime.flatMapWith hlayer hctx hrange
  refine (ComputableInPolyTime.listAppend' hshifts hrest).of_enc_eq fun p =>
    congrArg encRatPointList ?_
  simp only [genAnyOrderHittingSet]
  congr 1
  refine congrArg List.flatten (List.map_congr_left fun r hr => ?_)
  have hrle : r ≤ Nat.log 2 p.2 + 1 := (List.mem_range.mp hr).le
  rw [Nat.min_eq_left hrle, cappedTwoPow_eq hrle]

end Cslib.Circuits.Arithmetic

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity

-- Boundary check (`n = 0`): for zero variables, only the single empty point `[]` is emitted.
private example (w : ℕ) : genAnyOrderHittingSet 0 w = [[]] := by
  have hP (r : ℕ) : genPerfectHashFamily 0 r = [] :=
    genPerfectHashFamily_eq_nil (Or.inl rfl)
  simp [genAnyOrderHittingSet, genConcentratingShifts, genAnyOrderLayer, hP]

-- Boundary check (`w = 0`): `Nat.log 2 0 = 0` and `genPerfectHashFamily n 0 = []`, so only the
-- concentrating shifts are emitted.
private example (n : ℕ) : genAnyOrderHittingSet n 0 = genConcentratingShifts n 0 := by
  have hP : genPerfectHashFamily n 0 = [] :=
    genPerfectHashFamily_eq_nil (Or.inr rfl)
  simp [genAnyOrderHittingSet, genAnyOrderLayer, hP]

-- Concrete check (`n = 2, w = 1`): `genAnyOrderHittingSet 2 1` emits 15 points and casts onto
-- `anyOrderHittingSet ℚ 2 1 = {(τ, τ) | τ < 5}`.
private example :
    (genAnyOrderHittingSet 2 1).length = 15 ∧
      ((genAnyOrderHittingSet 2 1).map (ratPointToVec ℚ 2)).toFinset =
        anyOrderHittingSet ℚ 2 1 ∧
      ((genAnyOrderHittingSet 2 1).map (ratPointToVec ℚ 2)).toFinset =
        (Finset.range 5).image (fun (τ : ℕ) (_ : Fin 2) => (τ : ℚ)) := by
  have hP1 : genPerfectHashFamily 2 1 = [[0, 0]] := by
    simpa using genPerfectHashFamily_one (n := 2) (by decide)
  have hP0 : genPerfectHashFamily 2 0 = [] :=
    genPerfectHashFamily_eq_nil (Or.inr rfl)
  have hlog : Nat.log 2 1 = 0 := by decide
  have hlist : genAnyOrderHittingSet 2 1 =
      (List.range 3).flatMap fun _ : ℕ =>
        (List.range 5).map fun τ : ℕ => [(τ : ℚ), (τ : ℚ)] := by
    simp [genAnyOrderHittingSet, genConcentratingShifts, genAnyOrderLayer, hlog, hP1, hP0,
      evalSeedCoord, evalLagrangeBasis, List.range_succ]
  refine ⟨by simp [hlist, List.length_flatMap], toFinset_map_genAnyOrderHittingSet ℚ 2 1, ?_⟩
  ext v
  simp only [List.mem_toFinset, List.mem_map, hlist, List.mem_flatMap, List.mem_range,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨_, -, τ, hτ, rfl⟩, rfl⟩
    exact ⟨τ, hτ, funext fun i => by fin_cases i <;> simp [ratPointToVec]⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨[(τ : ℚ), (τ : ℚ)], ⟨0, by decide, τ, hτ, rfl⟩,
      funext fun i => by fin_cases i <;> simp [ratPointToVec]⟩

-- Non-vacuity check (`n = 2, w = 1` over `ℚ`): `genAnyOrderHittingSet 2 1` hits the nonzero
-- multilinear width-1 any-order ROABP polynomial `(X 0 - 1) * X 1` (which vanishes at `(0, 0)`
-- and `(1, 1)`).
private example :
    ∃ pt ∈ genAnyOrderHittingSet 2 1, pt.length = 2 ∧
      MvPolynomial.eval (ratPointToVec ℚ 2 pt)
        (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) - 1) * MvPolynomial.X 1) ≠ 0 := by
  let p : Fin 2 → Polynomial ℚ := ![Polynomial.X - 1, Polynomial.X]
  let f : MvPolynomial (Fin 2) ℚ :=
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) - 1) * MvPolynomial.X 1
  have hmul : ∀ i : Fin 2, f.degreeOf i ≤ 1 := by
    intro i
    fin_cases i
    · refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
      have h0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) - 1).degreeOf 0 ≤ 1 :=
        (MvPolynomial.degreeOf_sub_le 0 _ _).trans (by simp)
      have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).degreeOf 0 = 0 := by
        simp [MvPolynomial.degreeOf_X]
      omega
    · refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
      have h0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) - 1).degreeOf 1 ≤ 0 :=
        (MvPolynomial.degreeOf_sub_le 1 _ _).trans (by simp [MvPolynomial.degreeOf_X])
      have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).degreeOf 1 ≤ 1 := by simp
      omega
  have hroabp : IsAnyOrderROABP 1 f := by
    intro l hnd hall
    let M : Fin 2 → Matrix (Fin 1) (Fin 1) (Polynomial ℚ) := fun i => Matrix.of fun _ _ => p i
    refine ⟨M, 0, 0, ?_⟩
    have hprod : ∀ m : List (Fin 2),
        roabpProd M m 0 0 =
          (m.map fun i =>
            Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) (p i)).prod := by
      intro m
      induction m with
      | nil => simp [roabpProd]
      | cons a m ih =>
        dsimp only [roabpProd] at ih ⊢
        rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.map_apply, List.map_cons, List.prod_cons]
        exact congrArg _ ih
    have hperm : l.Perm [0, 1] :=
      (List.perm_ext_iff_of_nodup hnd (by decide)).mpr fun i => by
        fin_cases i <;> simp [hall]
    rw [hprod, (hperm.map _).prod_eq]
    simp [f, p]
  have hf0 : f ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (2 : ℚ))) h0
    norm_num [f] at h
  exact exists_mem_genAnyOrderHittingSet_eval_ne_zero hmul hroabp hf0

end Cslib.Circuits.Arithmetic
