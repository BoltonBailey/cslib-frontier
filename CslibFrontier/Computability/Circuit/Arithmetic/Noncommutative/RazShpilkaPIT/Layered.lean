/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.ABP
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Raz–Shpilka layered non-commutative ABP PIT and equivalence

This file formalizes the core algebraic layer of **Raz and Shpilka's deterministic polynomial
identity test** ([RazShpilka2005]) for homogeneous layered non-commutative algebraic branching
programs (`NoncommABP K (Fin n) d`) over an arbitrary field `[Field K] [DecidableEq K]`:

* **Incremental spanning-basis elimination (`basisReduce`)**: extracts a linearly independent
  subset of row indices from a list of vectors in `Fin m → K`, together with an exact coordinate
  table expressing every input row in that basis with unit pivot coordinates on the selected rows.
* **Layered non-commutative ABP PIT and equivalence (`razShpilkaIsZero`, `razShpilkaEquiv`)**:
  maintains a spanning basis of linearly independent prefix polynomials layer by layer via
  `basisReduce` (`razShpilka_inv`, `LayerInv.pivots_isEmpty_iff_polynomial_eq_zero`), and
  constructs the layered difference ABP `NoncommABP.sub` (`polynomial_sub`).

## Main definitions

* `Cslib.Circuits.Arithmetic.BasisVec`, `Cslib.Circuits.Arithmetic.BasisState`: echelonized
  spanning-basis state for `basisReduce`.
* `Cslib.Circuits.Arithmetic.BasisOps`, `Cslib.Circuits.Arithmetic.fieldBasisOps`,
  `Cslib.Circuits.Arithmetic.vecSubScaleWith`, `Cslib.Circuits.Arithmetic.vecAddScaleWith`,
  `Cslib.Circuits.Arithmetic.reduceOneRowStepWith`, `Cslib.Circuits.Arithmetic.reduceOneRowWith`,
  `Cslib.Circuits.Arithmetic.basisReduceStepWith`, `Cslib.Circuits.Arithmetic.basisReduceWith`:
  operation-parametric incremental spanning-basis reduction shared by field and runtime-modulus
  elimination.
* `Cslib.Circuits.Arithmetic.basisReduce`: incremental spanning-basis row reduction over a field.
* `Cslib.Circuits.Arithmetic.BasisReduceSpec`: correctness specification for `basisReduce`.
* `Cslib.Circuits.Arithmetic.razShpilkaIsZero`: deterministic PIT decider for `NoncommABP`.
* `Cslib.Circuits.Arithmetic.LayerInv`: layer-wise spanning-basis invariant for the Raz–Shpilka
  loop.
* `Cslib.Circuits.Arithmetic.NoncommABP.sub`: layered difference ABP computing
  `A.polynomial - B.polynomial`.
* `Cslib.Circuits.Arithmetic.razShpilkaEquiv`: deterministic equivalence decider for `NoncommABP`.

## Main results

* `Cslib.Circuits.Arithmetic.basisReduce_spec`: `basisReduce` produces linearly independent pivot
  rows with exact spanning coordinates and unit pivot coordinates.
* `Cslib.Circuits.Arithmetic.razShpilka_inv`: `razShpilkaLayerAt` preserves `LayerInv` across all
  layers `k ≤ d`.
* `Cslib.Circuits.Arithmetic.LayerInv.pivots_isEmpty_iff_polynomial_eq_zero`: at layer `d`, a
  `LayerInv` pivot list is empty iff `A.polynomial = 0`.
* `Cslib.Circuits.Arithmetic.polynomial_sub`:
  `(A.sub B hd).polynomial = A.polynomial - B.polynomial`.

## Implementation notes

* Row vectors are stored as plain `List K` values padded implicitly with `0` via `List.getD` so
  that the same computable algorithms can be certified directly in `P` over `ZMod p` in
  `RazShpilkaPIT.LayeredPolyTime`.
* Both `BasisReduceSpec` and `LayerInv` are packaged as `Prop`-valued `structure`s with named
  fields so downstream minimization and complexity proofs avoid positional projection chains.
* `NoncommABP.sub` keeps widths `1` at the source (`k = 0`) and sink (`k = d`) layers and sums
  internal layer widths `A.width k + B.width k`, negating `B`'s first-layer outgoing weights.

## References

* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra

/-! ### Part 1: Incremental spanning-basis elimination over an arbitrary field -/

section BasisReduce

/-- One echelonized basis element recorded during incremental spanning-basis reduction:
`pivCol` is the pivot column `< m`, `rowIdx` is the original row index, `normRow` is the
echelon-normalized row vector of length `m`, and `invCoord` expresses `normRow` as a linear
combination of the selected original pivot rows `0 .. t`. -/
structure BasisVec (K : Type*) where
  /-- Pivot column where `normRow` equals `1` (and earlier `normRow`s were reduced away). -/
  pivCol : ℕ
  /-- Index of this pivot vector in the original input row list. -/
  rowIdx : ℕ
  /-- Normalized echelon vector of length `m`. -/
  normRow : List K
  /-- Exact linear-combination coefficients expressing `normRow` in terms of original pivots. -/
  invCoord : List K
  deriving Repr

/-- Running state of incremental spanning-basis reduction over rows `0 .. j - 1`. -/
structure BasisState (K : Type*) where
  /-- Echelonized basis vectors chosen so far. -/
  basis : List (BasisVec K)
  /-- For each processed row `l`, its coordinate vector in the chosen original pivot rows. -/
  rowCoords : List (List K)
  deriving Repr

/-- Arithmetic and pivot-testing operations parameterizing incremental spanning-basis reduction,
shared by exact field elimination (`fieldBasisOps`) and runtime-modulus integer elimination. -/
structure BasisOps (α : Type*) where
  /-- Zero element used for default list padding and initial coordinates. -/
  zero : α
  /-- Multiplicative identity placed at pivot unit coordinates. -/
  one : α
  /-- Normalization applied to initial input row entries. -/
  norm : α → α
  /-- Scalar addition. -/
  add : α → α → α
  /-- Scalar subtraction. -/
  sub : α → α → α
  /-- Scalar multiplication. -/
  mul : α → α → α
  /-- Scalar negation. -/
  neg : α → α
  /-- Scalar multiplicative inverse on nonzero pivot entries. -/
  inv : α → α
  /-- Boolean predicate detecting nonzero pivot entries. -/
  isNonzero : α → Bool

/-- Map a `BasisVec α` entrywise along `φ : α → β`. -/
@[expose] def BasisVec.map {α β : Type*} (φ : α → β) (b : BasisVec α) : BasisVec β :=
  ⟨b.pivCol, b.rowIdx, b.normRow.map φ, b.invCoord.map φ⟩

/-- Map a `BasisState α` entrywise along `φ : α → β`. -/
@[expose] def BasisState.map {α β : Type*} (φ : α → β) (st : BasisState α) : BasisState β :=
  ⟨st.basis.map (BasisVec.map φ), st.rowCoords.map (List.map φ)⟩

/-- Subtract `c • w` from `u` across columns `0 .. m - 1` using `ops`. -/
@[expose] def vecSubScaleWith {α : Type*} (ops : BasisOps α) (m : ℕ) (u : List α) (c : α)
    (w : List α) : List α :=
  (List.range m).map fun col => ops.sub (u.getD col ops.zero) (ops.mul c (w.getD col ops.zero))

/-- Add `c • w` to `u` across entries `0 .. r - 1` using `ops`. -/
@[expose] def vecAddScaleWith {α : Type*} (ops : BasisOps α) (r : ℕ) (u : List α) (c : α)
    (w : List α) : List α :=
  (List.range r).map fun a => ops.add (u.getD a ops.zero) (ops.mul c (w.getD a ops.zero))

/-- One fold step of `reduceOneRowWith` eliminating a single basis element `b`. -/
@[expose] def reduceOneRowStepWith {α : Type*} (ops : BasisOps α) (m r : ℕ)
    (acc : List α × List α) (b : BasisVec α) : List α × List α :=
  let c := acc.1.getD b.pivCol ops.zero
  (vecSubScaleWith ops m acc.1 c b.normRow, vecAddScaleWith ops r acc.2 c b.invCoord)

/-- Reduce a candidate row `v` against `basis` using `ops`, returning the residual vector (length
`m`) and accumulated coordinates (length `basis.length`). -/
@[expose] def reduceOneRowWith {α : Type*} (ops : BasisOps α) (m : ℕ) (basis : List (BasisVec α))
    (v : List α) : List α × List α :=
  basis.foldl (reduceOneRowStepWith ops m basis.length)
    ((List.range m).map fun col => ops.norm (v.getD col ops.zero),
      List.replicate basis.length ops.zero)

/-- Process one `(row, rowIdx)` pair during incremental spanning-basis reduction using `ops`. -/
@[expose] def basisReduceStepWith {α : Type*} (ops : BasisOps α) (m : ℕ) (state : BasisState α)
    (rowPair : List α × ℕ) : BasisState α :=
  let v := rowPair.1
  let j := rowPair.2
  let r := state.basis.length
  let res := reduceOneRowWith ops m state.basis v
  let cur := res.1
  let coord := res.2
  ((List.range m).find? fun col => ops.isNonzero (cur.getD col ops.zero)).elim
    ⟨state.basis, state.rowCoords ++ [coord]⟩
    fun p =>
      let inv := ops.inv (cur.getD p ops.zero)
      let normRow := cur.map fun x => ops.mul inv x
      let invCoord := coord.map (fun x => ops.neg (ops.mul inv x)) ++ [inv]
      let unitCoord := List.replicate r ops.zero ++ [ops.one]
      ⟨state.basis ++ [⟨p, j, normRow, invCoord⟩], state.rowCoords ++ [unitCoord]⟩

/-- Extract pivot row indices and coordinate rows from `rows` using `ops`. -/
@[expose] def basisReduceWith {α : Type*} (ops : BasisOps α) (m : ℕ) (rows : List (List α)) :
    List ℕ × List (List α) :=
  let st := rows.zipIdx.foldl (basisReduceStepWith ops m) ⟨[], []⟩
  (st.basis.map BasisVec.rowIdx, st.rowCoords)

private theorem vecSubScaleWith_map {α β : Type*} {ops₁ : BasisOps α} {ops₂ : BasisOps β}
    (φ : α → β) (hzero : φ ops₁.zero = ops₂.zero)
    (hsub : ∀ x y, φ (ops₁.sub x y) = ops₂.sub (φ x) (φ y))
    (hmul : ∀ x y, φ (ops₁.mul x y) = ops₂.mul (φ x) (φ y))
    (m : ℕ) (u : List α) (c : α) (w : List α) :
    (vecSubScaleWith ops₁ m u c w).map φ =
      vecSubScaleWith ops₂ m (u.map φ) (φ c) (w.map φ) := by
  rw [vecSubScaleWith, vecSubScaleWith, List.map_map]
  refine List.map_congr_left fun col _ => ?_
  simp only [Function.comp_apply, hsub, hmul, ← hzero, List.getD_map]

private theorem vecAddScaleWith_map {α β : Type*} {ops₁ : BasisOps α} {ops₂ : BasisOps β}
    (φ : α → β) (hzero : φ ops₁.zero = ops₂.zero)
    (hadd : ∀ x y, φ (ops₁.add x y) = ops₂.add (φ x) (φ y))
    (hmul : ∀ x y, φ (ops₁.mul x y) = ops₂.mul (φ x) (φ y))
    (r : ℕ) (u : List α) (c : α) (w : List α) :
    (vecAddScaleWith ops₁ r u c w).map φ =
      vecAddScaleWith ops₂ r (u.map φ) (φ c) (w.map φ) := by
  rw [vecAddScaleWith, vecAddScaleWith, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, hadd, hmul, ← hzero, List.getD_map]

private theorem reduceOneRowWith_map {α β : Type*} {ops₁ : BasisOps α} {ops₂ : BasisOps β}
    (φ : α → β) (hzero : φ ops₁.zero = ops₂.zero)
    (hnorm : ∀ x, φ (ops₁.norm x) = ops₂.norm (φ x))
    (hadd : ∀ x y, φ (ops₁.add x y) = ops₂.add (φ x) (φ y))
    (hsub : ∀ x y, φ (ops₁.sub x y) = ops₂.sub (φ x) (φ y))
    (hmul : ∀ x y, φ (ops₁.mul x y) = ops₂.mul (φ x) (φ y))
    (m : ℕ) (basis : List (BasisVec α)) (v : List α) :
    let res := reduceOneRowWith ops₁ m basis v
    (res.1.map φ, res.2.map φ) =
      reduceOneRowWith ops₂ m (basis.map (BasisVec.map φ)) (v.map φ) := by
  dsimp only [reduceOneRowWith]
  rw [List.length_map, List.foldl_map]
  have hinit : (((List.range m).map fun col => ops₁.norm (v.getD col ops₁.zero)).map φ,
      (List.replicate basis.length ops₁.zero).map φ) =
      ((List.range m).map fun col => ops₂.norm ((v.map φ).getD col ops₂.zero),
        List.replicate basis.length ops₂.zero) :=
    Prod.ext ((List.map_map ..).trans <| List.map_congr_left fun col _ => by
      simp only [Function.comp_apply, hnorm, ← hzero, List.getD_map])
      (by rw [List.map_replicate, hzero])
  rw [← hinit]
  exact (List.foldl_hom (fun acc : List α × List α => (acc.1.map φ, acc.2.map φ))
    fun acc b => by
      simp only [reduceOneRowStepWith, BasisVec.map, ← hzero, List.getD_map,
        vecSubScaleWith_map φ hzero hsub hmul, vecAddScaleWith_map φ hzero hadd hmul]).symm

/-- Homomorphism transfer for `basisReduceWith`: any scalar map `φ` preserving the `BasisOps`
operations (and `inv` on nonzero entries) preserves pivot indices and maps coordinate rows. -/
theorem basisReduceWith_map {α β : Type*} {ops₁ : BasisOps α} {ops₂ : BasisOps β}
    (φ : α → β) (hzero : φ ops₁.zero = ops₂.zero) (hone : φ ops₁.one = ops₂.one)
    (hnorm : ∀ x, φ (ops₁.norm x) = ops₂.norm (φ x))
    (hadd : ∀ x y, φ (ops₁.add x y) = ops₂.add (φ x) (φ y))
    (hsub : ∀ x y, φ (ops₁.sub x y) = ops₂.sub (φ x) (φ y))
    (hmul : ∀ x y, φ (ops₁.mul x y) = ops₂.mul (φ x) (φ y))
    (hneg : ∀ x, φ (ops₁.neg x) = ops₂.neg (φ x))
    (hinv : ∀ x, ops₁.isNonzero x = true → φ (ops₁.inv x) = ops₂.inv (φ x))
    (hnz : ∀ x, ops₁.isNonzero x = ops₂.isNonzero (φ x))
    (m : ℕ) (rows : List (List α)) :
    let out₁ := basisReduceWith ops₁ m rows
    let out₂ := basisReduceWith ops₂ m (rows.map (List.map φ))
    out₁.1 = out₂.1 ∧ out₁.2.map (List.map φ) = out₂.2 := by
  have hstep (st : BasisState α) (vp : List α × ℕ) :
      (basisReduceStepWith ops₁ m st vp).map φ =
        basisReduceStepWith ops₂ m (st.map φ) (vp.1.map φ, vp.2) := by
    dsimp only [basisReduceStepWith, BasisState.map]
    set res := reduceOneRowWith ops₁ m st.basis vp.1
    set zres := reduceOneRowWith ops₂ m (st.basis.map (BasisVec.map φ)) (vp.1.map φ)
    obtain ⟨hres1, hres2⟩ : res.1.map φ = zres.1 ∧ res.2.map φ = zres.2 :=
      Prod.mk.inj (reduceOneRowWith_map φ hzero hnorm hadd hsub hmul m st.basis vp.1)
    have hcol (col : ℕ) : φ (res.1.getD col ops₁.zero) = zres.1.getD col ops₂.zero := by
      rw [← hres1, ← hzero, List.getD_map]
    have hfind : (List.range m).find? (fun col => ops₁.isNonzero (res.1.getD col ops₁.zero)) =
        (List.range m).find? (fun col => ops₂.isNonzero (zres.1.getD col ops₂.zero)) :=
      congrArg (fun f => (List.range m).find? f) (funext fun col => by rw [hnz, hcol])
    rw [hfind]
    cases hf : (List.range m).find? (fun col => ops₂.isNonzero (zres.1.getD col ops₂.zero)) with
    | none => simp [Option.elim, hres2]
    | some pcol =>
      have hp_nz : ops₁.isNonzero (res.1.getD pcol ops₁.zero) = true := by
        rw [hnz, hcol]
        simpa using List.find?_some hf
      have hinv_eq : φ (ops₁.inv (res.1.getD pcol ops₁.zero)) =
          ops₂.inv (zres.1.getD pcol ops₂.zero) := by
        rw [hinv _ hp_nz, hcol]
      simp only [Option.elim, List.map_append, List.map_singleton, List.length_map]
      refine congrArg₂ BasisState.mk (congrArg (st.basis.map (BasisVec.map φ) ++ [·]) ?_) ?_
      · refine congrArg₂ (BasisVec.mk pcol vp.2) ?_ ?_
        · rw [List.map_map, ← hres1, List.map_map]
          exact List.map_congr_left fun x _ => by
            simp only [Function.comp_apply, hmul, hinv_eq, hres1]
        · rw [List.map_append, List.map_singleton, List.map_map, ← hres2, List.map_map, hinv_eq]
          exact congrArg (· ++ [_]) (List.map_congr_left fun x _ => by
            simp only [Function.comp_apply, hneg, hmul, hinv_eq])
      · exact congrArg (st.rowCoords.map (List.map φ) ++ [·]) (by
          rw [List.map_replicate, hzero, hone])
  dsimp only [basisReduceWith]
  rw [List.zipIdx_map, List.foldl_map]
  have hres := (List.foldl_hom (BasisState.map φ) (g₁ := basisReduceStepWith ops₁ m)
    (g₂ := fun zst vp => basisReduceStepWith ops₂ m zst (Prod.map (List.map φ) id vp))
    (fun st vp => (hstep st vp).symm) (init := ⟨[], []⟩) (l := rows.zipIdx)).symm
  refine ⟨?_, by simpa only [BasisState.map, List.map_nil] using congrArg BasisState.rowCoords hres⟩
  have hrow := congrArg (fun s : BasisState β => s.basis.map BasisVec.rowIdx) hres
  simpa only [BasisState.map, BasisVec.map, List.map_map, List.map_nil,
    Function.comp_def] using hrow

variable {K : Type*} [Field K]

/-- Exact field operations for `basisReduceWith`. -/
@[expose] def fieldBasisOps (K : Type*) [Field K] [DecidableEq K] : BasisOps K where
  zero := 0
  one := 1
  norm := id
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (-·)
  inv := (·⁻¹)
  isNonzero x := decide (x ≠ 0)

/-- Subtract `α • w` from `u` across columns `0 .. m - 1`, returning a list of length `m`. -/
@[expose] def vecSubScale (m : ℕ) (u : List K) (α : K) (w : List K) : List K :=
  vecSubScaleWith ⟨0, 1, id, (· + ·), (· - ·), (· * ·), (-·), (·⁻¹), fun _ => false⟩ m u α w

/-- Add `α • w` to `u` across entries `0 .. r - 1`, returning a list of length `r`. -/
@[expose] def vecAddScale (r : ℕ) (u : List K) (α : K) (w : List K) : List K :=
  vecAddScaleWith ⟨0, 1, id, (· + ·), (· - ·), (· * ·), (-·), (·⁻¹), fun _ => false⟩ r u α w

/-- Reduce a candidate row `v` against `basis`, returning the residual vector `cur` (length `m`)
and the accumulated coordinates `coord` (length `basis.length`) in the original pivot rows. -/
@[expose] def reduceOneRow (m : ℕ) (basis : List (BasisVec K)) (v : List K) :
    List K × List K :=
  reduceOneRowWith ⟨0, 1, id, (· + ·), (· - ·), (· * ·), (-·), (·⁻¹), fun _ => false⟩ m basis v

/-- Process one `(row, rowIdx)` pair during incremental spanning-basis reduction. -/
@[expose] def basisReduceStep [DecidableEq K] (m : ℕ) (state : BasisState K)
    (rowPair : List K × ℕ) : BasisState K :=
  basisReduceStepWith (fieldBasisOps K) m state rowPair

/-- Extract a linearly independent subset of row indices from `rows` (seen as vectors in
`Fin m → K`) together with row-coordinate vectors expressing every row in that basis. -/
@[expose] def basisReduce [DecidableEq K] (m : ℕ) (rows : List (List K)) :
    List ℕ × List (List K) :=
  basisReduceWith (fieldBasisOps K) m rows

/-- `vecSubScale m u α w` always has length `m`. -/
theorem vecSubScale_length (m : ℕ) (u : List K) (α : K) (w : List K) :
    (vecSubScale m u α w).length = m := by
  simp [vecSubScale, vecSubScaleWith]

private theorem vecSubScale_getD {m : ℕ} (u : List K) (α : K) (w : List K) {col : ℕ}
    (hcol : col < m) :
    (vecSubScale m u α w).getD col 0 = u.getD col 0 - α * w.getD col 0 := by
  simp [vecSubScale, vecSubScaleWith, List.getD_eq_getElem?_getD, hcol]

/-- `vecAddScale r u α w` always has length `r`. -/
theorem vecAddScale_length (r : ℕ) (u : List K) (α : K) (w : List K) :
    (vecAddScale r u α w).length = r := by
  simp [vecAddScale, vecAddScaleWith]

private theorem vecAddScale_getD {r : ℕ} (u : List K) (α : K) (w : List K) {a : ℕ}
    (ha : a < r) :
    (vecAddScale r u α w).getD a 0 = u.getD a 0 + α * w.getD a 0 := by
  simp [vecAddScale, vecAddScaleWith, List.getD_eq_getElem?_getD, ha]

private def rowVec (m : ℕ) (rows : List (List K)) (j : ℕ) : Fin m → K :=
  fun col => (rows.getD j []).getD col.val 0

/-- Specification of the `(pivots, coords)` output produced by `basisReduce m rows`. -/
structure BasisReduceSpec (m : ℕ) (rows : List (List K))
    (pivots : List ℕ) (coords : List (List K)) : Prop where
  /-- At most `rows.length` pivot rows are selected. -/
  pivots_length_le : pivots.length ≤ rows.length
  /-- Every selected pivot index is in bounds for `rows`. -/
  pivots_lt : ∀ i ∈ pivots, i < rows.length
  /-- One coordinate vector is emitted per input row. -/
  coords_length : coords.length = rows.length
  /-- Each coordinate vector has length at most `pivots.length`. -/
  coord_length_le : ∀ c ∈ coords, c.length ≤ pivots.length
  /-- Every input row equals the coordinate combination of the selected pivot rows. -/
  coord_span : ∀ j < rows.length, ∀ col : Fin m,
    (rows.getD j []).getD col.val 0 =
      ∑ a : Fin pivots.length, (coords.getD j []).getD a.val 0 *
        (rows.getD pivots[a.val] []).getD col.val 0
  /-- The selected pivot rows are linearly independent over `K`. -/
  linearIndependent : LinearIndependent K
    (fun a : Fin pivots.length => fun col : Fin m =>
      (rows.getD pivots[a.val] []).getD col.val 0)
  /-- Each selected pivot row has the standard unit coordinate vector in the chosen basis. -/
  pivot_coords : ∀ a b : Fin pivots.length,
    (coords.getD pivots[b.val] []).getD a.val 0 = if a.val = b.val then 1 else 0

private structure BasisInv (m : ℕ) (rows : List (List K)) (j : ℕ) (st : BasisState K) : Prop where
  rcLen : st.rowCoords.length = j
  bLen : st.basis.length ≤ j
  rcLe : ∀ c ∈ st.rowCoords, c.length ≤ st.basis.length
  rowIdx_lt : ∀ b ∈ st.basis, b.rowIdx < j
  pivCol_lt : ∀ b ∈ st.basis, b.pivCol < m
  ech : ∀ (t : ℕ) (ht : t < st.basis.length),
    st.basis[t].normRow.getD st.basis[t].pivCol 0 = 1 ∧
    ∀ (s : ℕ) (hs : s < t), st.basis[t].normRow.getD (st.basis[s]'(lt_trans hs ht)).pivCol 0 = 0
  invLen : ∀ (t : ℕ) (ht : t < st.basis.length), st.basis[t].invCoord.length = t + 1
  normInv : ∀ (t : ℕ) (ht : t < st.basis.length) (col : Fin m),
    st.basis[t].normRow.getD col.val 0 =
      ∑ a : Fin st.basis.length, st.basis[t].invCoord.getD a.val 0 *
        rowVec m rows st.basis[a.val].rowIdx col
  coordSpan : ∀ l < j, ∀ col : Fin m,
    rowVec m rows l col =
      ∑ a : Fin st.basis.length, (st.rowCoords.getD l []).getD a.val 0 *
        rowVec m rows st.basis[a.val].rowIdx col
  pivCoords : ∀ (a b : ℕ) (_ : a < st.basis.length) (hb : b < st.basis.length),
    (st.rowCoords.getD st.basis[b].rowIdx []).getD a 0 = if a = b then 1 else 0

private theorem unitCoord_getD (r i : ℕ) :
    (List.replicate r (0 : K) ++ [(1 : K)]).getD i 0 = if i = r then 1 else 0 := by
  rw [List.getD_append_singleton, List.length_replicate]
  split_ifs <;> first | omega | rfl | simp [List.getD_eq_getElem?_getD, *]

private theorem sum_fin_append_singleton {M : Type*} [AddCommMonoid M] {α : Type*}
    (l : List α) (x : α) (f : Fin (l ++ [x]).length → M) :
    ∑ a : Fin (l ++ [x]).length, f a =
      (∑ a : Fin l.length, f ⟨a.val, by simp⟩) + f ⟨l.length, by simp⟩ := by
  have hlen : (l ++ [x]).length = l.length + 1 := by simp
  rw [Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv f
      (fun a => f (Fin.cast hlen.symm a)) (fun _ => by simp), Fin.sum_univ_castSucc]
  rfl

private def reduceOneRowPrefix (m : ℕ) (basis : List (BasisVec K)) (t : ℕ) (v : List K) :
    List K × List K :=
  (basis.take t).foldl
    (fun acc b =>
      let α := acc.1.getD b.pivCol 0
      (vecSubScale m acc.1 α b.normRow, vecAddScale basis.length acc.2 α b.invCoord))
    ((List.range m).map (fun col => v.getD col 0), List.replicate basis.length 0)

private structure ReduceOneRowInv (m : ℕ) (rows : List (List K)) (st : BasisState K)
    (v : List K) (t : ℕ) (ht : t ≤ st.basis.length) (res : List K × List K) : Prop where
  cur_len : res.1.length = m
  coord_len : res.2.length = st.basis.length
  tail_zero : ∀ a : ℕ, t ≤ a → res.2.getD a 0 = 0
  piv_zero : ∀ s : ℕ, (hs : s < t) →
    res.1.getD (st.basis[s]'(lt_of_lt_of_le hs ht)).pivCol 0 = 0
  decomp : ∀ col : Fin m,
    res.1.getD col.val 0 +
      ∑ a : Fin st.basis.length, res.2.getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col = v.getD col.val 0

private theorem reduceOneRow_inv (m : ℕ) (rows : List (List K)) (j : ℕ)
    (st : BasisState K) (hst : BasisInv m rows j st) (v : List K) (t : ℕ)
    (ht : t ≤ st.basis.length) :
    ReduceOneRowInv m rows st v t ht (reduceOneRowPrefix m st.basis t v) := by
  induction t with
  | zero =>
    refine ⟨by simp [reduceOneRowPrefix], by simp [reduceOneRowPrefix],
      fun a _ => by simp [reduceOneRowPrefix, List.getD_eq_getElem?_getD],
      fun _ hs => absurd hs (Nat.not_lt_zero _),
      fun col => by simp [reduceOneRowPrefix, List.getD_eq_getElem?_getD, col.isLt]⟩
  | succ t ih =>
    have hprev := ih (Nat.le_of_lt ht)
    set acc := reduceOneRowPrefix m st.basis t v
    rw [show reduceOneRowPrefix m st.basis (t + 1) v =
        (vecSubScale m acc.1 (acc.1.getD st.basis[t].pivCol 0) st.basis[t].normRow,
          vecAddScale st.basis.length acc.2 (acc.1.getD st.basis[t].pivCol 0)
            st.basis[t].invCoord) by
      simp only [reduceOneRowPrefix, acc, List.take_succ_eq_append_getElem ht,
        List.foldl_append, List.foldl_cons, List.foldl_nil]]
    refine ⟨vecSubScale_length m _ _ _, vecAddScale_length st.basis.length _ _ _,
      fun a ha => ?_, fun s hs => ?_, fun col => ?_⟩
    · by_cases har : a < st.basis.length
      · rw [vecAddScale_getD _ _ _ har, hprev.tail_zero a (by omega),
          List.getD_eq_default st.basis[t].invCoord 0 ((hst.invLen t ht).symm ▸ ha),
          mul_zero, add_zero]
      · exact List.getD_eq_default _ _ (by simpa [vecAddScale_length] using Nat.le_of_not_lt har)
    · rw [vecSubScale_getD _ _ _ (hst.pivCol_lt _ (List.getElem_mem (lt_of_lt_of_le hs ht)))]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
      · rw [hprev.piv_zero s hlt, (hst.ech t ht).2 s hlt, mul_zero, sub_zero]
      · rw [(hst.ech s ht).1, mul_one, sub_self]
    · rw [vecSubScale_getD _ _ _ col.isLt, ← hprev.decomp col]
      simp_rw [vecAddScale_getD _ _ _ (Fin.isLt _), add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      rw [← hst.normInv t ht col]
      ring

private theorem basisInv_append_pivot (m : ℕ) (rows : List (List K)) (j : ℕ)
    (st : BasisState K) (hst : BasisInv m rows j st) (cur coord : List K)
    (hlen1 : cur.length = m) (hlen2 : coord.length = st.basis.length)
    (hkill : ∀ s : ℕ, (hs : s < st.basis.length) →
      cur.getD (st.basis[s]'hs).pivCol 0 = 0)
    (hsum : ∀ col : Fin m,
      cur.getD col.val 0 +
        ∑ a : Fin st.basis.length, coord.getD a.val 0 *
          rowVec m rows (st.basis[a.val]).rowIdx col = rowVec m rows j col)
    (p : ℕ) (hp_lt : p < m) (hp_ne : cur.getD p 0 ≠ 0) :
    BasisInv m rows (j + 1)
      ⟨st.basis ++ [⟨p, j, cur.map (fun x => (cur.getD p 0)⁻¹ * x),
        coord.map (fun x => -((cur.getD p 0)⁻¹ * x)) ++ [(cur.getD p 0)⁻¹]⟩],
        st.rowCoords ++ [List.replicate st.basis.length (0 : K) ++ [(1 : K)]]⟩ := by
  set r := st.basis.length
  set inv := (cur.getD p 0)⁻¹
  set newB : BasisVec K :=
    ⟨p, j, cur.map (fun x => inv * x), coord.map (fun x => -(inv * x)) ++ [inv]⟩
  have hlt : ∀ {i}, i < (st.basis ++ [newB]).length → i < st.basis.length ∨ i = st.basis.length :=
    fun hi => Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi))
  have hcur : ∀ {c}, c < m → newB.normRow.getD c 0 = inv * cur.getD c 0 := fun hc =>
    List.getD_map_of_lt _ cur 0 0 (hlen1.symm ▸ hc)
  refine ⟨by simp [hst.rcLen], by simpa [r] using Nat.succ_le_succ hst.bLen,
    List.forall_mem_append.mpr ⟨fun c h => (hst.rcLe c h).trans (by simp), by simp [r]⟩,
    List.forall_mem_append.mpr ⟨fun b h => Nat.lt_succ_of_lt (hst.rowIdx_lt b h), by simp [newB]⟩,
    List.forall_mem_append.mpr ⟨hst.pivCol_lt, by simp [newB, hp_lt]⟩,
    ?_, fun t ht => (hlt ht).elim (fun ht' => by simpa [ht'] using hst.invLen t ht')
      (fun ht' => by simp [ht', newB, hlen2, r]), ?_, ?_, ?_⟩
  -- Echelon condition for old and newly appended basis vectors
  · intro t ht
    rcases hlt ht with ht' | rfl
    · exact ⟨by simpa [ht'] using (hst.ech t ht').1, fun s hst' => by
        simpa [ht', lt_trans hst' ht'] using (hst.ech t ht').2 s hst'⟩
    · simp only [List.getElem_concat_length, newB]
      exact ⟨by rw [hcur hp_lt, inv_mul_cancel₀ hp_ne], fun s hs => by
        simp only [List.getElem_append_left hs]
        rw [hcur (hst.pivCol_lt _ (List.getElem_mem hs)), hkill s hs, mul_zero]⟩
  -- Normalized row reconstruction from `invCoord`
  · intro t ht col
    rw [sum_fin_append_singleton st.basis newB]
    rcases hlt ht with ht' | rfl
    · simp only [List.getElem_append_left ht', List.getElem_append_left (Fin.isLt _)]
      rw [hst.normInv t ht' col,
        List.getD_eq_default _ _ ((hst.invLen t ht').symm ▸ Nat.succ_le_of_lt ht'),
        zero_mul, add_zero]
    · simp only [List.getElem_concat_length, List.getElem_append_left (Fin.isLt _), newB,
        List.getD_append_singleton, List.length_map, hlen2, r, Fin.isLt, lt_irrefl, ↓reduceIte]
      rw [hcur col.isLt, Finset.sum_congr rfl fun a _ => by
          rw [List.getD_map_of_lt _ coord 0 0 (hlen2.symm ▸ a.isLt), neg_mul, mul_assoc],
        Finset.sum_neg_distrib, ← Finset.mul_sum, ← hsum col]
      ring
  -- Row coordinate spanning condition for all rows `l ≤ j`
  · intro l hl col
    rw [sum_fin_append_singleton st.basis newB, List.getD_append_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
    · have hl_len : l < st.rowCoords.length := hst.rcLen.symm ▸ hl'
      simp only [hl_len, ↓reduceIte, List.getElem_append_left (Fin.isLt _),
        List.getD_eq_default _ _ (hst.rcLe _ (List.getD_mem [] hl_len)), zero_mul, add_zero]
      exact hst.coordSpan l hl' col
    · simp only [hst.rcLen, lt_irrefl, ↓reduceIte, unitCoord_getD, r,
        List.getElem_concat_length, newB, one_mul]
      rw [Finset.sum_eq_zero fun a _ => by simp [Nat.ne_of_lt a.isLt], zero_add]
  -- Unit pivot coordinates on selected pivot rows
  · intro a b ha hb
    rcases hlt hb with hb' | rfl
    · have hbidx : st.basis[b].rowIdx < st.rowCoords.length :=
        hst.rcLen.symm ▸ hst.rowIdx_lt _ (List.getElem_mem hb')
      simp only [List.getElem_append_left hb', List.getD_append_singleton, hbidx, ↓reduceIte]
      rcases hlt ha with ha' | rfl
      · exact hst.pivCoords a b ha' hb'
      · rw [ite_eq_right (Nat.ne_of_gt hb')]
        exact List.getD_eq_default _ _ (hst.rcLe _ (List.getD_mem [] hbidx))
    · simp only [List.getElem_concat_length, newB]
      rw [List.getD_append_singleton, hst.rcLen, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
        unitCoord_getD]

private theorem basisReduceStep_preserves [DecidableEq K] (m : ℕ) (rows : List (List K))
    (j : ℕ) (hj : j < rows.length) (st : BasisState K) (hst : BasisInv m rows j st) :
    BasisInv m rows (j + 1) (basisReduceStep m st (rows[j], j)) := by
  set res := reduceOneRow m st.basis rows[j]
  have hinv := reduceOneRow_inv m rows j st hst rows[j] st.basis.length le_rfl
  rw [show reduceOneRowPrefix m st.basis st.basis.length rows[j] = res by
    rw [reduceOneRowPrefix, List.take_length]; rfl] at hinv
  have hsum' : ∀ col : Fin m, res.1.getD col.val 0 +
      ∑ a : Fin st.basis.length, res.2.getD a.val 0 *
        rowVec m rows st.basis[a.val].rowIdx col = rowVec m rows j col := fun col => by
    simpa [rowVec, List.getD_eq_getElem?_getD, hj] using hinv.decomp col
  dsimp only [basisReduceStep, basisReduceStepWith, fieldBasisOps]
  change BasisInv m rows (j + 1)
    (((List.range m).find? (fun col => decide (res.1.getD col 0 ≠ 0))).elim _ _)
  cases hfind : (List.range m).find? (fun col => decide (res.1.getD col 0 ≠ 0)) with
  | none =>
    simp only [Option.elim_none]
    refine ⟨by simp [hst.rcLen], Nat.le_succ_of_le hst.bLen,
      List.forall_mem_append.mpr ⟨hst.rcLe, List.forall_mem_singleton.mpr hinv.coord_len.le⟩,
      fun b hb => Nat.lt_succ_of_lt (hst.rowIdx_lt b hb), hst.pivCol_lt,
      hst.ech, hst.invLen, hst.normInv, fun l hl col => ?_, fun a b ha hb => ?_⟩
    · rw [List.getD_append_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
      · simpa only [hst.rcLen, hl', ↓reduceIte] using hst.coordSpan l hl' col
      · simp only [hst.rcLen, lt_irrefl, ↓reduceIte]
        rw [← hsum' col, show res.1.getD col.val 0 = 0 by
          simpa using List.find?_eq_none.mp hfind col.val (List.mem_range.mpr col.isLt), zero_add]
        rfl
    · rw [List.getD_append_singleton,
        ite_eq_left (hst.rcLen.symm ▸ hst.rowIdx_lt _ (List.getElem_mem hb))]
      exact hst.pivCoords a b ha hb
  | some p =>
    simp only [Option.elim_some]
    exact basisInv_append_pivot m rows j st hst res.1 res.2
      hinv.cur_len hinv.coord_len hinv.piv_zero hsum' p
      (List.mem_range.mp (List.mem_of_find?_eq_some hfind))
      (by simpa using List.find?_some hfind)

private theorem basisReduce_inv [DecidableEq K] (m : ℕ) (rows : List (List K)) :
    BasisInv m rows rows.length (rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩) := by
  suffices ∀ j ≤ rows.length,
      BasisInv m rows j ((rows.zipIdx.take j).foldl (basisReduceStep m) ⟨[], []⟩) by
    have h := this rows.length le_rfl
    rwa [List.take_of_length_le (by simp)] at h
  intro j hj
  induction j with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    refine ⟨rfl, le_rfl, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> exfalso <;> simp_all
  | succ j ih =>
    rw [List.take_succ_eq_append_getElem (by simpa using hj), List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    simpa using basisReduceStep_preserves m rows j hj _ (ih (Nat.le_of_lt hj))

/-- **Correctness of `basisReduce`**: the returned `(pivots, coords)` satisfy all properties in
`BasisReduceSpec` (bounds, spanning coordinates, linear independence, and unit pivot rows). -/
theorem basisReduce_spec [DecidableEq K] (m : ℕ) (rows : List (List K)) :
    BasisReduceSpec m rows (basisReduce m rows).1 (basisReduce m rows).2 := by
  have hinv := basisReduce_inv m rows
  dsimp only [basisReduce, basisReduceWith]
  change BasisReduceSpec m rows
    ((rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩).basis.map BasisVec.rowIdx)
    (rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩).rowCoords
  set st := rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩
  have hst_len : (st.basis.map BasisVec.rowIdx).length = st.basis.length := List.length_map _
  have hlin : LinearIndependent K (fun a : Fin st.basis.length =>
      rowVec m rows st.basis[a.val].rowIdx) := by
    let normVec : Fin st.basis.length → Fin m → K := fun t col =>
      st.basis[t.val].normRow.getD col.val 0
    have hnorm_li : LinearIndependent K normVec :=
      Fintype.linearIndependent_iff.mpr fun g hsum s =>
        Nat.strongRecOn (motive := fun k => ∀ hk : k < st.basis.length, g ⟨k, hk⟩ = 0) s.val
          (fun k ih hk => by
            have h0 := congrFun hsum
              ⟨st.basis[k].pivCol, hinv.pivCol_lt _ (List.getElem_mem hk)⟩
            rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single ⟨k, hk⟩] at h0
            · simpa only [Pi.smul_apply, smul_eq_mul, normVec, (hinv.ech k hk).1, mul_one] using h0
            · intro t _ htne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htne) with hlt | hgt
              · simp [ih t.val hlt t.isLt]
              · simp only [Pi.smul_apply, smul_eq_mul, normVec, (hinv.ech t.val t.isLt).2 k hgt,
                  mul_zero]
            · exact fun h => absurd (Finset.mem_univ _) h) s.isLt
    let φ := Fintype.linearCombination K (fun a : Fin st.basis.length =>
      rowVec m rows st.basis[a.val].rowIdx)
    have hle : st.basis.length ≤ Module.finrank K (LinearMap.range φ) := by
      simpa [finrank_span_eq_card hnorm_li] using Submodule.finrank_mono
        (show Submodule.span K (Set.range normVec) ≤ LinearMap.range φ from
          Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun t =>
            ⟨fun a => st.basis[t.val].invCoord.getD a.val 0, funext fun col => by
              simpa [φ, Fintype.linearCombination_apply, Finset.sum_apply, normVec] using
                (hinv.normInv t.val t.isLt col).symm⟩)
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fin_fun] at hrn
    have hker : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact Fintype.linearIndependent_iff.mpr fun g hg => congrFun <|
      LinearMap.ker_eq_bot.mp hker (by simpa [φ, Fintype.linearCombination_apply] using hg)
  refine ⟨by simpa [hst_len] using hinv.bLen,
    by simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using
      hinv.rowIdx_lt,
    hinv.rcLen, fun c hc => by simpa [hst_len] using hinv.rcLe c hc,
    fun j hj col => (hinv.coordSpan j hj col).trans
      (Fintype.sum_equiv (Fin.castOrderIso hst_len).toEquiv _ _
        (fun a => by simp [Fin.castOrderIso, st, rowVec])).symm,
    ?_, fun a b => by
      simpa using hinv.pivCoords a.val b.val (by simpa using a.isLt) (by simpa using b.isLt)⟩
  convert hlin.comp (Fin.castOrderIso hst_len).toEquiv
    (Fin.castOrderIso hst_len).toEquiv.injective using 1
  ext a col
  simp [Fin.castOrderIso, rowVec]

end BasisReduce

/-! ### Part 2: Raz–Shpilka layered non-commutative ABP PIT and equivalence -/

section RazShpilkaPIT

variable {K : Type*} [Field K]

private abbrev srcIdx {R X : Type*} [CommSemiring R] {d : ℕ} (A : NoncommABP R X d) :
    Fin (A.width 0) :=
  ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩

private abbrev sinkIdx {R X : Type*} [CommSemiring R] {d : ℕ} (A : NoncommABP R X d) :
    Fin (A.width d) :=
  ⟨0, A.width_deg.symm ▸ Nat.zero_lt_one⟩

/-- Evaluate a sum over `Fin m` when `m = 1` at its unique index `⟨0, _⟩`. -/
theorem sum_fin_of_eq_one {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : m = 1)
    (f : Fin m → M) : ∑ i : Fin m, f i = f ⟨0, by omega⟩ := by
  subst hm
  exact Fin.sum_univ_one f

/-- A homogeneous degree-`k` non-commutative polynomial vanishes once every length-`k` word
coefficient vanishes. -/
theorem eq_zero_of_coeff_ofFn {R X : Type*} [CommSemiring R] {k : ℕ}
    {f : FreeAlgebra R X} (hf : f.IsHomogeneous k)
    (hcoeff : ∀ u : Fin k → X, coeff (FreeMonoid.ofFn u) f = 0) : f = 0 :=
  FreeAlgebra.ext_coeff fun w => by
    rw [map_zero]
    by_cases hw : w.toList.length = k
    · obtain ⟨u, rfl⟩ := FreeMonoid.exists_ofFn_eq w hw
      exact hcoeff u
    · exact hf.coeff_eq_zero hw

/-- Any singleton family `(1 : FreeAlgebra K X)` indexed by `Fin m` with `m = 1` is linearly
independent over a field `K`. -/
theorem linearIndependent_const_one {K X : Type*} [Field K] {m : ℕ} (hm : m = 1) :
    LinearIndependent K (fun _ : Fin m => (1 : FreeAlgebra K X)) := by
  subst hm
  refine Fintype.linearIndependent_iff.mpr fun g hs i => ?_
  rw [Fin.sum_univ_one, Algebra.smul_def, mul_one] at hs
  simpa [Fin.eq_zero i, FreeAlgebra.coeff_algebraMap] using
    congrArg (FreeAlgebra.coeff (1 : FreeMonoid X)) hs

/-- At layer `1`, the prefix polynomial at vertex `j` equals the edge label from the unique
source vertex `0`. -/
theorem NoncommABP.pre_one {R X : Type*} [CommSemiring R] [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) (j : Fin (A.width 1)) :
    A.pre 1 j = A.edge 0 ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩ j := by
  rw [A.pre_succ, sum_fin_of_eq_one A.width_zero, A.pre_zero, one_mul]

/-- The polynomial of a `NoncommABP` equals the prefix polynomial at the unique sink vertex. -/
theorem NoncommABP.polynomial_eq_pre_deg {R X : Type*} [CommRing R] [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    A.polynomial = A.pre d ⟨0, A.width_deg.symm ▸ Nat.zero_lt_one⟩ := by
  rw [A.polynomial_eq_sum_pre_mul_suf d 0 (add_zero d), sum_fin_of_eq_one A.width_deg,
    A.suf_zero, mul_one]

/-- The polynomial of a `NoncommABP` equals the suffix polynomial at the unique source vertex. -/
theorem NoncommABP.polynomial_eq_suf_zero {R X : Type*} [CommRing R] [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    A.polynomial = A.suf 0 d ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩ := by
  rw [A.polynomial_eq_sum_pre_mul_suf 0 d (zero_add d), sum_fin_of_eq_one A.width_zero,
    A.pre_zero, one_mul]

/-- Build the `A.width (k + 1)` transition coefficient rows for layer `k → k + 1` of a `NoncommABP`:
row `j` encodes `A.pre (k + 1) j` in the shifted basis `{ A.pre k (pivIdx[a]) * ι K x }`
with flattened columns `(a, x) ↦ a * n + x`. -/
@[expose] def razShpilkaTransitionRows {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (r : ℕ) (C : List (List K)) : List (List K) :=
  (List.range (A.width (k + 1))).map fun j =>
    (List.range r).flatMap fun a =>
      (List.range n).map fun x =>
        if hj : j < A.width (k + 1) then
          if hx : x < n then
            (List.range (A.width k)).foldl
              (fun acc l =>
                if hl : l < A.width k then
                  acc + (C.getD l []).getD a 0 * A.weight k ⟨x, hx⟩ ⟨l, hl⟩ ⟨j, hj⟩
                else acc)
              0
          else 0
        else 0

/-- Perform one layer-transition step `k → k + 1` of Raz–Shpilka PIT: form the transition rows
from the previous basis size `r_k` and coordinate table `C_k`, and reduce them via `basisReduce`
to obtain `(pivIdx_{k+1}, C_{k+1})`. -/
@[expose] def razShpilkaStep [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (state : List ℕ × List (List K)) (k : ℕ) : List ℕ × List (List K) :=
  basisReduce (state.1.length * n) (razShpilkaTransitionRows A k state.1.length state.2)

/-- Run the Raz–Shpilka basis-maintenance loop for `k` layers of `A`, returning the pivot
vertex indices (`⊆ Fin (A.width k)`) and coordinate matrix at layer `k`. -/
@[expose] def razShpilkaLayerAt [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) : List ℕ × List (List K) :=
  (List.range k).foldl (razShpilkaStep A) ([0], [[1]])

/-- Run the Raz–Shpilka basis-maintenance loop across all `d` layers of `A`, returning the
final pivot vertex indices (`⊆ Fin (A.width d)`) and coordinate matrix at layer `d`. -/
@[expose] def razShpilkaLayers [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    List ℕ × List (List K) :=
  razShpilkaLayerAt A d

/-- **Raz–Shpilka deterministic PIT** ([RazShpilka2005]) for a layered homogeneous
`NoncommABP K (Fin n) d`: returns `true` if and only if `A.polynomial = 0`. -/
@[expose] def razShpilkaIsZero [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) : Bool :=
  (razShpilkaLayers A).1.isEmpty

/-- Layer-`k` spanning-basis invariant maintained by `razShpilkaLayerAt A k`: `pivots` indexes a
linearly independent subset of prefix polynomials at layer `k`, `coords` expresses every layer-`k`
prefix polynomial in that basis, and each pivot vertex carries its standard unit coordinate. -/
structure LayerInv {n d : ℕ} (A : NoncommABP K (Fin n) d) (k : ℕ)
    (pivots : List ℕ) (coords : List (List K)) : Prop where
  /-- Number of pivot vertices does not exceed layer width. -/
  pivots_length_le : pivots.length ≤ A.width k
  /-- Every pivot index lies strictly below `A.width k`. -/
  pivots_lt : ∀ i ∈ pivots, i < A.width k
  /-- Coordinate table has one row per vertex of layer `k`. -/
  coords_length : coords.length = A.width k
  /-- Each coordinate row has length at most `pivots.length`. -/
  coord_length_le : ∀ c ∈ coords, c.length ≤ pivots.length
  /-- Selected prefix polynomials are linearly independent over `K`. -/
  linearIndependent : ∀ (hbound : ∀ a : Fin pivots.length, pivots[a.val] < A.width k),
    LinearIndependent K (fun a : Fin pivots.length => A.pre k ⟨pivots[a.val], hbound a⟩)
  /-- Every layer-`k` prefix polynomial is a coordinate linear combination of the pivot prefixes. -/
  span : ∀ (hbound : ∀ a : Fin pivots.length, pivots[a.val] < A.width k)
    (j : Fin (A.width k)),
    A.pre k j =
      ∑ a : Fin pivots.length, (coords.getD j.val []).getD a.val 0 •
        A.pre k ⟨pivots[a.val], hbound a⟩
  /-- Pivot vertices have standard unit coordinate vectors in `coords`. -/
  pivot_coords : ∀ a b : Fin pivots.length,
    (coords.getD pivots[b.val] []).getD a.val 0 = if a.val = b.val then 1 else 0

/-- Convenience bound accessor extracting `pivots[a.val] < A.width k` from `LayerInv`. -/
theorem LayerInv.pivots_bound {n d : ℕ} {A : NoncommABP K (Fin n) d} {k : ℕ}
    {pivots : List ℕ} {coords : List (List K)} (h : LayerInv A k pivots coords)
    (a : Fin pivots.length) : pivots[a.val] < A.width k :=
  h.pivots_lt _ (List.getElem_mem a.isLt)

/-- Shifting a homogeneous linearly independent family `{ b a | a < r }` of degree `k` on the
right by every variable `x : Fin n` yields a linearly independent family `{ b a * ι K x }` of
size `r * n` in `FreeAlgebra K (Fin n)`. -/
private theorem linearIndependent_shift_right {n k r : ℕ}
    (b : Fin r → FreeAlgebra K (Fin n)) (hb : LinearIndependent K b)
    (hhom : ∀ a : Fin r, (b a).IsHomogeneous k) :
    LinearIndependent K (fun p : Fin r × Fin n => b p.1 * ι K p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro α hsum ⟨a₀, y₀⟩
  refine Fintype.linearIndependent_iff.mp hb (fun a => α (a, y₀)) ?_ a₀
  refine eq_zero_of_coeff_ofFn (IsHomogeneous.sum _ _ fun a _ => (hhom a).smul _) fun u => ?_
  have hhom' : ∀ a, (b a).IsHomogeneous (FreeMonoid.ofFn u).toList.length := fun a => by
    simpa [FreeMonoid.length_ofFn] using hhom a
  have hcoeff0 := congrArg (FreeAlgebra.coeff (FreeMonoid.ofFn (Fin.snoc u y₀))) hsum
  simp only [map_zero, map_sum, map_smul, Fintype.sum_prod_type_right, FreeMonoid.ofFn_snoc,
    FreeAlgebra.coeff_mul_mul_of_isHomogeneous (ι K _) _ _ (hhom' _),
    FreeAlgebra.coeff_ι] at hcoeff0
  rw [Finset.sum_eq_single y₀] at hcoeff0
  · simpa [map_sum, map_smul, Finsupp.single_eq_same] using hcoeff0
  · intro y _ hy
    simp [Finsupp.single_eq_of_ne (FreeMonoid.of_injective.ne hy.symm)]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem flatMap_getD_add {r n : ℕ} (f : ℕ → ℕ → K) {a x : ℕ}
    (ha : a < r) (hx : x < n) :
    ((List.range r).flatMap (fun i => (List.range n).map (f i))).getD (a * n + x) 0 =
      f a x := by
  induction r with
  | zero => exact absurd ha (Nat.not_lt_zero _)
  | succ r ih =>
    have hlen : ((List.range r).flatMap (fun i => (List.range n).map (f i))).length = r * n := by
      simp [List.length_flatMap, List.map_const']
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | rfl
    · rw [List.getD_append _ _ _ _ (hlen.symm ▸
        lt_of_lt_of_le (Nat.add_lt_add_left hx _)
          (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right n ha'))]
      exact ih ha'
    · rw [List.getD_append_right _ _ _ _ (hlen.symm ▸ Nat.le_add_right _ _), hlen,
        Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, hx]

private theorem foldl_range_fin {m : ℕ} (f : Fin m → K) (t : ℕ) (ht : t ≤ m) :
    (List.range t).foldl
      (fun acc l => if hl : l < m then acc + f ⟨l, hl⟩ else acc) 0 =
      ∑ l : Fin t, f ⟨l.val, lt_of_lt_of_le l.isLt ht⟩ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (Nat.le_of_lt ht), Fin.sum_univ_castSucc]
    simp only [show t < m from ht, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]

private theorem razShpilkaTransitionRows_eval {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k r : ℕ) (coords : List (List K)) (j : Fin (A.width (k + 1))) (a : Fin r) (x : Fin n) :
    rowVec (r * n) (razShpilkaTransitionRows A k r coords) j.val (finProdFinEquiv (a, x)) =
      ∑ l : Fin (A.width k), (coords.getD l.val []).getD a.val 0 * A.weight k x l j := by
  have hidx : (finProdFinEquiv (a, x)).val = a.val * n + x.val := by
    simp [finProdFinEquiv]
    ring
  dsimp only [rowVec]
  rw [hidx, List.getD_eq_getElem (razShpilkaTransitionRows A k r coords) []
    (by simp [razShpilkaTransitionRows, j.isLt])]
  simp only [razShpilkaTransitionRows, List.getElem_map, List.getElem_range,
    flatMap_getD_add _ a.isLt x.isLt, j.isLt, x.isLt, ↓reduceDIte]
  simpa using foldl_range_fin
    (fun l : Fin (A.width k) => (coords.getD l.val []).getD a.val 0 * A.weight k x l j)
    (A.width k) le_rfl

private noncomputable def shiftedBasis {n d : ℕ} (A : NoncommABP K (Fin n) d) (k : ℕ)
    (basis : List ℕ) (hbound : ∀ a : Fin basis.length, basis[a.val] < A.width k)
    (col : Fin (basis.length * n)) : FreeAlgebra K (Fin n) :=
  A.pre k ⟨basis[(finProdFinEquiv.symm col).1.val], hbound (finProdFinEquiv.symm col).1⟩ *
    ι K (finProdFinEquiv.symm col).2

private theorem linearCombination_razShpilkaTransitionRows {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (basis : List ℕ) (coords : List (List K))
    (hbound_k : ∀ a : Fin basis.length, basis[a.val] < A.width k)
    (hspan_k : ∀ j : Fin (A.width k), A.pre k j =
      ∑ a : Fin basis.length, (coords.getD j.val []).getD a.val 0 •
        A.pre k ⟨basis[a.val], hbound_k a⟩)
    (j : Fin (A.width (k + 1))) :
    Fintype.linearCombination K (shiftedBasis A k basis hbound_k)
        (rowVec (basis.length * n) (razShpilkaTransitionRows A k basis.length coords) j.val) =
      A.pre (k + 1) j := by
  rw [Fintype.linearCombination_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [shiftedBasis, Equiv.symm_apply_apply, razShpilkaTransitionRows_eval, Finset.sum_smul,
    ← smul_mul_smul_comm]
  rw [NoncommABP.pre_succ]
  simp_rw [NoncommABP.edge, Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by rw [hspan_k l, Finset.sum_mul]

private theorem razShpilka_step_preserves [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (st : List ℕ × List (List K)) (hst : LayerInv A k st.1 st.2) :
    LayerInv A (k + 1) (razShpilkaStep A st k).1 (razShpilkaStep A st k).2 := by
  have hbound_k := hst.pivots_bound
  set r := st.1.length
  set rows := razShpilkaTransitionRows A k r st.2
  have hrows_len : rows.length = A.width (k + 1) := by simp [rows, razShpilkaTransitionRows]
  have hspec := basisReduce_spec (r * n) rows
  let Ψ := Fintype.linearCombination K (shiftedBasis A k st.1 hbound_k)
  have hΨ_ker : LinearMap.ker Ψ = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun c hc => funext <|
      Fintype.linearIndependent_iff.mp
        ((linearIndependent_shift_right _ (hst.linearIndependent hbound_k)
          (fun a => A.isHomogeneous_pre k _)).comp finProdFinEquiv.symm
          finProdFinEquiv.symm.injective : LinearIndependent K (shiftedBasis A k st.1 hbound_k))
        c (by simpa [Ψ, Fintype.linearCombination_apply, shiftedBasis] using hc)
  have hΨ_row : ∀ j : Fin (A.width (k + 1)), Ψ (rowVec (r * n) rows j.val) = A.pre (k + 1) j :=
    linearCombination_razShpilkaTransitionRows A k st.1 st.2 hbound_k (hst.span hbound_k)
  dsimp only [razShpilkaStep]
  refine ⟨by simpa [hrows_len] using hspec.pivots_length_le,
    fun i hi => by simpa [hrows_len] using hspec.pivots_lt i hi,
    by simpa [hrows_len] using hspec.coords_length, hspec.coord_length_le, ?_, ?_,
    hspec.pivot_coords⟩
  · intro hbound1
    convert hspec.linearIndependent.map' Ψ hΨ_ker using 1
    exact funext fun a => (hΨ_row ⟨(basisReduce (r * n) rows).1[a.val], hbound1 a⟩).symm
  · intro hbound1 j
    rw [← hΨ_row j, show rowVec (r * n) rows j.val =
        ∑ a : Fin (basisReduce (r * n) rows).1.length,
          ((basisReduce (r * n) rows).2.getD j.val []).getD a.val 0 •
            rowVec (r * n) rows (basisReduce (r * n) rows).1[a.val] from
        funext fun col => by
          simpa [Finset.sum_apply, rowVec] using
            hspec.coord_span j.val (hrows_len.symm ▸ j.isLt) col,
      map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_smul, hΨ_row ⟨(basisReduce (r * n) rows).1[a.val], hbound1 a⟩]

/-- **Layer invariant of Raz–Shpilka PIT**: for every layer `k`, `razShpilkaLayerAt A k` satisfies
`LayerInv A k`. -/
theorem razShpilka_inv [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) (k : ℕ) :
    LayerInv A k (razShpilkaLayerAt A k).1 (razShpilkaLayerAt A k).2 := by
  dsimp only [razShpilkaLayerAt]
  induction k with
  | zero =>
    rw [List.range_zero, List.foldl_nil]
    have hw0 : A.width 0 = 1 := A.width_zero
    refine ⟨by simp [hw0], fun i hi => by simp [List.mem_singleton.mp hi, hw0], by simp [hw0],
      fun c hc => by simp [List.mem_singleton.mp hc],
      fun _ => by simpa only [NoncommABP.pre_zero] using
        linearIndependent_const_one (K := K) (X := Fin n) (by simp : ([0] : List ℕ).length = 1),
      fun _ j => by
        rw [sum_fin_of_eq_one (by simp : ([0] : List ℕ).length = 1), A.pre_zero, A.pre_zero]
        simp [show j.val = 0 by omega],
      fun a b => by simp [Fin.eq_zero a, Fin.eq_zero b]⟩
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact razShpilka_step_preserves A k _ ih

/-- At the output layer `d`, a layer invariant's pivot list is empty iff `A.polynomial = 0`. -/
theorem LayerInv.pivots_isEmpty_iff_polynomial_eq_zero {n d : ℕ} {A : NoncommABP K (Fin n) d}
    {pivots : List ℕ} {coords : List (List K)} (hinv : LayerInv A d pivots coords) :
    pivots.isEmpty = true ↔ A.polynomial = 0 := by
  rw [A.polynomial_eq_pre_deg]
  constructor
  · intro hisEmpty
    have hlen : pivots.length = 0 := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp hisEmpty)
    rw [hinv.span hinv.pivots_bound (sinkIdx A)]
    exact Finset.sum_eq_zero fun a _ => absurd (lt_of_lt_of_eq a.isLt hlen) (Nat.not_lt_zero _)
  · intro hzero
    by_contra hne
    have hpos : 0 < pivots.length :=
      List.length_pos_iff.mpr (by simpa [List.isEmpty_iff] using hne)
    have hidx0 : (⟨pivots[0], hinv.pivots_bound ⟨0, hpos⟩⟩ : Fin (A.width d)) = sinkIdx A :=
      Fin.ext (Nat.lt_one_iff.mp (A.width_deg ▸ hinv.pivots_bound ⟨0, hpos⟩))
    exact (hinv.linearIndependent hinv.pivots_bound).ne_zero ⟨0, hpos⟩ (hidx0 ▸ hzero)

/-- Layer-width schedule for `NoncommABP.sub`. -/
private def subWidth {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = d then 1 else A.width k + B.width k

private theorem subWidth_mid_lt {R : Type*} [CommRing R] {X : Type*} {d k j : ℕ}
    {A B : NoncommABP R X d} (hk0 : k ≠ 0) (hkd : k ≠ d)
    (hj : j < subWidth A B k) (hnot : ¬ j < A.width k) :
    j - A.width k < B.width k := by
  dsimp only [subWidth] at hj
  simp only [hk0, hkd, ↓reduceIte] at hj
  omega

/-- Edge-weight helper for `NoncommABP.sub`. -/
private def subWeight {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (_hd : 1 ≤ d)
    (k : ℕ) (x : X) (i : Fin (subWidth A B k)) (j : Fin (subWidth A B (k + 1))) : R :=
  if hk0 : k = 0 then
    if hd1 : d = 1 then
      A.weight 0 x (srcIdx A) (Fin.cast (congrArg A.width hd1) (sinkIdx A)) -
      B.weight 0 x (srcIdx B) (Fin.cast (congrArg B.width hd1) (sinkIdx B))
    else
      if hj : j.val < A.width 1 then
        A.weight 0 x (srcIdx A) ⟨j.val, hj⟩
      else
        -B.weight 0 x (srcIdx B)
          ⟨j.val - A.width 1,
            subWidth_mid_lt (k := 1) (by omega) (by omega) (show j.val < subWidth A B 1 from
              hk0 ▸ j.isLt) hj⟩
  else if hkd : k + 1 = d then
    if hi : i.val < A.width k then
      A.weight k x ⟨i.val, hi⟩ (Fin.cast (congrArg A.width hkd.symm) (sinkIdx A))
    else
      B.weight k x
        ⟨i.val - A.width k, subWidth_mid_lt hk0 (by omega) i.isLt hi⟩
        (Fin.cast (congrArg B.width hkd.symm) (sinkIdx B))
  else if _hlt : k + 1 < d then
    if hi : i.val < A.width k then
      if hj : j.val < A.width (k + 1) then
        A.weight k x ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else 0
    else
      if hj : j.val < A.width (k + 1) then 0
      else
        B.weight k x
          ⟨i.val - A.width k, subWidth_mid_lt hk0 (by omega) i.isLt hi⟩
          ⟨j.val - A.width (k + 1), subWidth_mid_lt (by omega) (by omega) j.isLt hj⟩
  else 0

/-- Layered difference ABP `A - B` for `1 ≤ d`, computing `A.polynomial - B.polynomial`
with internal layer widths `A.width k + B.width k`. -/
def NoncommABP.sub {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) : NoncommABP R X d where
  width k := subWidth A B k
  width_zero := by simp [subWidth]
  width_deg := by
    have hd0 : d ≠ 0 := by omega
    simp [subWidth, hd0]
  weight k x := Matrix.of (subWeight A B hd k x)

/-- Width formula for the layered difference ABP `A.sub B hd`. -/
theorem NoncommABP.sub_width {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) (k : ℕ) :
    (A.sub B hd).width k =
      if k = 0 then 1 else if k = d then 1 else A.width k + B.width k := by
  rfl

/-- Layer-`0` weight formula for `A.sub B hd` when `d = 1`. -/
theorem NoncommABP.sub_weight_zero_of_deg_eq_one {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) (hd1 : d = 1) (x : X)
    (i : Fin ((A.sub B hd).width 0)) (j : Fin ((A.sub B hd).width 1)) :
    (A.sub B hd).weight 0 x i j =
      A.weight 0 x ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩
        (Fin.cast (congrArg A.width hd1) ⟨0, A.width_deg.symm ▸ Nat.zero_lt_one⟩) -
      B.weight 0 x ⟨0, B.width_zero.symm ▸ Nat.zero_lt_one⟩
        (Fin.cast (congrArg B.width hd1) ⟨0, B.width_deg.symm ▸ Nat.zero_lt_one⟩) := by
  change subWeight A B hd 0 x i j = _
  simp [subWeight, hd1]

/-- Layer-`0` weight formula for `A.sub B hd` when `d ≠ 1`. -/
theorem NoncommABP.sub_weight_zero_of_deg_ne_one {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) (hd1 : d ≠ 1) (x : X)
    (i : Fin ((A.sub B hd).width 0)) (j : Fin ((A.sub B hd).width 1)) :
    (A.sub B hd).weight 0 x i j =
      if hj : j.val < A.width 1 then
        A.weight 0 x ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩ ⟨j.val, hj⟩
      else
        -B.weight 0 x ⟨0, B.width_zero.symm ▸ Nat.zero_lt_one⟩
          ⟨j.val - A.width 1, by
            have hjlt := lt_of_lt_of_eq j.isLt (A.sub_width B hd 1)
            simp only [Nat.one_ne_zero, hd1.symm, ↓reduceIte] at hjlt
            rw [Nat.zero_add]
            omega⟩ := by
  change subWeight A B hd 0 x i j = _
  simp only [subWeight, hd1, ↓reduceDIte]

/-- Final-layer (`k + 1 = d`, `k ≠ 0`) weight formula for `A.sub B hd`. -/
theorem NoncommABP.sub_weight_last {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) {k : ℕ} (hk0 : k ≠ 0) (hkd : k + 1 = d) (x : X)
    (i : Fin ((A.sub B hd).width k)) (j : Fin ((A.sub B hd).width (k + 1))) :
    (A.sub B hd).weight k x i j =
      if hi : i.val < A.width k then
        A.weight k x ⟨i.val, hi⟩
          (Fin.cast (congrArg A.width hkd.symm) ⟨0, A.width_deg.symm ▸ Nat.zero_lt_one⟩)
      else
        B.weight k x
          ⟨i.val - A.width k, by
            have hilt := lt_of_lt_of_eq i.isLt (A.sub_width B hd k)
            have hk_ne_d : k ≠ d := by omega
            simp only [hk0, hk_ne_d, ↓reduceIte] at hilt
            omega⟩
          (Fin.cast (congrArg B.width hkd.symm) ⟨0, B.width_deg.symm ▸ Nat.zero_lt_one⟩) := by
  change subWeight A B hd k x i j = _
  simp only [subWeight, hk0, hkd, ↓reduceDIte]

/-- Internal-layer (`k ≠ 0`, `k + 1 < d`) weight formula for `A.sub B hd`. -/
theorem NoncommABP.sub_weight_mid {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) {k : ℕ} (hk0 : k ≠ 0) (hkd : k + 1 < d) (x : X)
    (i : Fin ((A.sub B hd).width k)) (j : Fin ((A.sub B hd).width (k + 1))) :
    (A.sub B hd).weight k x i j =
      if hi : i.val < A.width k then
        if hj : j.val < A.width (k + 1) then A.weight k x ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if hj : j.val < A.width (k + 1) then 0
      else
        B.weight k x
          ⟨i.val - A.width k, by
            have hilt := lt_of_lt_of_eq i.isLt (A.sub_width B hd k)
            have hk_ne_d : k ≠ d := by omega
            simp only [hk0, hk_ne_d, ↓reduceIte] at hilt
            omega⟩
          ⟨j.val - A.width (k + 1), by
            have hjlt := lt_of_lt_of_eq j.isLt (A.sub_width B hd (k + 1))
            have hk1_ne_d : k + 1 ≠ d := by omega
            simp only [Nat.succ_ne_zero, hk1_ne_d, ↓reduceIte] at hjlt
            omega⟩ := by
  have hne : k + 1 ≠ d := by omega
  change subWeight A B hd k x i j = _
  simp only [subWeight, hk0, hne, hkd, ↓reduceDIte]

private theorem sum_fin_eq_add {M : Type*} [AddCommMonoid M] {m a b : ℕ}
    (h : m = a + b) (f : Fin m → M) :
    ∑ i : Fin m, f i =
      (∑ i : Fin a, f ⟨i.val, by omega⟩) + ∑ i : Fin b, f ⟨a + i.val, by omega⟩ := by
  subst h
  rw [Fin.sum_univ_add]
  rfl

private theorem sub_width_mid {R : Type*} [CommRing R] {X : Type*} {d k : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) (hk0 : k ≠ 0) (hkd : k ≠ d) :
    (A.sub B hd).width k = A.width k + B.width k := by
  simp [NoncommABP.sub_width, hk0, hkd]

private theorem sub_edge_mid_left {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d k : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) (hk0 : k ≠ 0) (hkd : k + 1 < d)
    (i : Fin ((A.sub B hd).width k)) (j : Fin (A.width (k + 1))) :
    (A.sub B hd).edge k i
        ⟨j.val, by rw [sub_width_mid A B hd (by omega) (by omega)]; omega⟩ =
      if hi : i.val < A.width k then A.edge k ⟨i.val, hi⟩ j else 0 := by
  split_ifs with hi <;>
    simp [NoncommABP.edge, A.sub_weight_mid B hd hk0 hkd, hi, j.isLt]

private theorem sub_edge_mid_right {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d k : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) (hk0 : k ≠ 0) (hkd : k + 1 < d)
    (i : Fin ((A.sub B hd).width k)) (j : Fin (B.width (k + 1))) :
    (A.sub B hd).edge k i
        ⟨A.width (k + 1) + j.val,
          by rw [sub_width_mid A B hd (by omega) (by omega)]; omega⟩ =
      if hi : i.val < A.width k then 0
      else B.edge k ⟨i.val - A.width k, subWidth_mid_lt hk0 (by omega) i.isLt hi⟩ j := by
  split_ifs with hi <;>
    simp [NoncommABP.edge, A.sub_weight_mid B hd hk0 hkd, hi,
      Nat.not_lt.mpr (Nat.le_add_right _ _)]

private theorem sub_pre_blocks {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) :
    ∀ (k : ℕ) (hkd : k < d) (hk0 : k ≠ 0),
      (∀ j : Fin (A.width k),
        (A.sub B hd).pre k ⟨j.val, by rw [sub_width_mid A B hd hk0 (by omega)]; omega⟩ =
          A.pre k j) ∧
      (∀ j : Fin (B.width k),
        (A.sub B hd).pre k
            ⟨A.width k + j.val, by rw [sub_width_mid A B hd hk0 (by omega)]; omega⟩ =
          -B.pre k j) := by
  intro k hkd hk0
  induction k with
  | zero => exact absurd rfl hk0
  | succ k ih =>
    by_cases hk0' : k = 0
    · subst hk0'
      have hd1 : d ≠ 1 := by omega
      refine ⟨fun j => ?_, fun j => ?_⟩
      · simp [(A.sub B hd).pre_one, A.pre_one, NoncommABP.edge,
          A.sub_weight_zero_of_deg_ne_one B hd hd1, j.isLt]
      · rw [(A.sub B hd).pre_one, B.pre_one, NoncommABP.edge, NoncommABP.edge,
          ← Finset.sum_neg_distrib]
        simp [A.sub_weight_zero_of_deg_ne_one B hd hd1, Nat.not_lt.mpr (Nat.le_add_right _ _)]
    · obtain ⟨ihL, ihR⟩ := ih (Nat.lt_of_succ_lt hkd) hk0'
      have hws := sub_width_mid A B hd hk0' (by omega)
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [NoncommABP.pre_succ, sum_fin_eq_add hws, A.pre_succ]
        simp [sub_edge_mid_left A B hd hk0' hkd, Nat.not_lt.mpr (Nat.le_add_right _ _), ihL]
      · rw [NoncommABP.pre_succ, sum_fin_eq_add hws, B.pre_succ, ← Finset.sum_neg_distrib]
        simp [sub_edge_mid_right A B hd hk0' hkd, Nat.not_lt.mpr (Nat.le_add_right _ _), ihR]

/-- Correctness of the layered difference ABP:
`(A.sub B hd).polynomial = A.polynomial - B.polynomial`. -/
theorem polynomial_sub {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) :
    (A.sub B hd).polynomial = A.polynomial - B.polynomial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [(A.sub B hd).polynomial_eq_pre_deg, A.polynomial_eq_pre_deg, B.polynomial_eq_pre_deg]
  by_cases hm0 : m = 0
  · subst hm0
    rw [(A.sub B hd).pre_one, A.pre_one, B.pre_one, NoncommABP.edge, NoncommABP.edge,
      NoncommABP.edge, ← Finset.sum_sub_distrib]
    simp [A.sub_weight_zero_of_deg_eq_one B hd rfl, sub_smul]
  · obtain ⟨ihL, ihR⟩ := sub_pre_blocks A B hd m (Nat.lt_succ_self m) hm0
    rw [NoncommABP.pre_succ, A.pre_succ, B.pre_succ,
      sum_fin_eq_add (sub_width_mid A B hd hm0 (Nat.ne_of_lt (Nat.lt_succ_self m))),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp [NoncommABP.edge, A.sub_weight_last B hd hm0 rfl, Nat.not_lt.mpr (Nat.le_add_right _ _),
      ihL, ihR]

/-- **Raz–Shpilka deterministic equivalence test** ([RazShpilka2005]) for layered homogeneous
non-commutative ABPs of the same degree `d`. -/
@[expose] def razShpilkaEquiv [DecidableEq K] {n d : ℕ} (A B : NoncommABP K (Fin n) d) : Bool :=
  if hd : 1 ≤ d then razShpilkaIsZero (A.sub B hd) else true

end RazShpilkaPIT

end Cslib.Circuits.Arithmetic
