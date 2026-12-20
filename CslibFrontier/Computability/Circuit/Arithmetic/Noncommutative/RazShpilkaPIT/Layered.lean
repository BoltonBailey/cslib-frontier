/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.ABP
import CslibFrontier.Foundations.Data.List.Finset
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

variable {K : Type*} [Field K]

/-- Subtract `α • w` from `u` across columns `0 .. m - 1`, returning a list of length `m`. -/
@[expose] def vecSubScale (m : ℕ) (u : List K) (α : K) (w : List K) : List K :=
  (List.range m).map (fun col => u.getD col 0 - α * w.getD col 0)

/-- Add `α • w` to `u` across entries `0 .. r - 1`, returning a list of length `r`. -/
@[expose] def vecAddScale (r : ℕ) (u : List K) (α : K) (w : List K) : List K :=
  (List.range r).map (fun a => u.getD a 0 + α * w.getD a 0)

/-- Reduce a candidate row `v` against `basis`, returning the residual vector `cur` (length `m`)
and the accumulated coordinates `coord` (length `basis.length`) in the original pivot rows. -/
@[expose] def reduceOneRow (m : ℕ) (basis : List (BasisVec K)) (v : List K) :
    List K × List K :=
  basis.foldl
    (fun acc b =>
      let α := acc.1.getD b.pivCol 0
      (vecSubScale m acc.1 α b.normRow, vecAddScale basis.length acc.2 α b.invCoord))
    ((List.range m).map (fun col => v.getD col 0), List.replicate basis.length 0)

/-- Process one `(row, rowIdx)` pair during incremental spanning-basis reduction. -/
@[expose] def basisReduceStep [DecidableEq K] (m : ℕ) (state : BasisState K)
    (rowPair : List K × ℕ) : BasisState K :=
  let v := rowPair.1
  let j := rowPair.2
  let r := state.basis.length
  let res := reduceOneRow m state.basis v
  let cur := res.1
  let coord := res.2
  ((List.range m).find? (fun col => decide (cur.getD col 0 ≠ 0))).elim
    ⟨state.basis, state.rowCoords ++ [coord]⟩
    (fun p =>
      let inv := (cur.getD p 0)⁻¹
      let normRow := cur.map (fun x => inv * x)
      let invCoord := coord.map (fun x => -(inv * x)) ++ [inv]
      let unitCoord : List K := List.replicate r (0 : K) ++ [(1 : K)]
      ⟨state.basis ++ [⟨p, j, normRow, invCoord⟩], state.rowCoords ++ [unitCoord]⟩)

/-- Extract a linearly independent subset of row indices from `rows` (seen as vectors in
`Fin m → K`) together with row-coordinate vectors expressing every row in that basis. -/
@[expose] def basisReduce [DecidableEq K] (m : ℕ) (rows : List (List K)) :
    List ℕ × List (List K) :=
  let st := rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩
  (st.basis.map BasisVec.rowIdx, st.rowCoords)

/-- `vecSubScale m u α w` always has length `m`. -/
theorem vecSubScale_length (m : ℕ) (u : List K) (α : K) (w : List K) :
    (vecSubScale m u α w).length = m := by
  simp [vecSubScale]

private theorem vecSubScale_getD {m : ℕ} (u : List K) (α : K) (w : List K) {col : ℕ}
    (hcol : col < m) :
    (vecSubScale m u α w).getD col 0 = u.getD col 0 - α * w.getD col 0 := by
  simp [vecSubScale, List.getD_eq_getElem?_getD, hcol]

/-- `vecAddScale r u α w` always has length `r`. -/
theorem vecAddScale_length (r : ℕ) (u : List K) (α : K) (w : List K) :
    (vecAddScale r u α w).length = r := by
  simp [vecAddScale]

private theorem vecAddScale_getD {r : ℕ} (u : List K) (α : K) (w : List K) {a : ℕ}
    (ha : a < r) :
    (vecAddScale r u α w).getD a 0 = u.getD a 0 + α * w.getD a 0 := by
  simp [vecAddScale, List.getD_eq_getElem?_getD, ha]

private theorem vecAddScale_getD_ge {r : ℕ} (u : List K) (α : K) (w : List K) {a : ℕ}
    (ha : r ≤ a) :
    (vecAddScale r u α w).getD a 0 = 0 :=
  List.getD_eq_default _ _ (by simpa [vecAddScale_length] using ha)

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
  rcLe : ∀ c ∈ st.rowCoords, c.length ≤ st.basis.length
  rowIdx_lt : ∀ a : Fin st.basis.length, (st.basis[a.val]).rowIdx < j
  pivCol_lt : ∀ a : Fin st.basis.length, (st.basis[a.val]).pivCol < m
  normLen : ∀ a : Fin st.basis.length, (st.basis[a.val]).normRow.length = m
  ech : ∀ t : Fin st.basis.length,
    (st.basis[t.val]).normRow.getD (st.basis[t.val]).pivCol 0 = 1 ∧
    ∀ s : Fin st.basis.length, s.val < t.val →
      (st.basis[t.val]).normRow.getD (st.basis[s.val]).pivCol 0 = 0
  invLen : ∀ t : Fin st.basis.length, (st.basis[t.val]).invCoord.length = t.val + 1
  normInv : ∀ t : Fin st.basis.length, ∀ col : Fin m,
    (st.basis[t.val]).normRow.getD col.val 0 =
      ∑ a : Fin st.basis.length, (st.basis[t.val]).invCoord.getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col
  coordSpan : ∀ l : ℕ, l < j → ∀ col : Fin m,
    rowVec m rows l col =
      ∑ a : Fin st.basis.length, (st.rowCoords.getD l []).getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col
  pivCoords : ∀ a b : Fin st.basis.length,
    (st.rowCoords.getD (st.basis[b.val]).rowIdx []).getD a.val 0 =
      if a.val = b.val then 1 else 0

private theorem basisInv_zero (m : ℕ) (rows : List (List K)) :
    BasisInv m rows 0 ⟨[], []⟩ where
  rcLen := rfl
  rcLe := by simp
  rowIdx_lt a := Fin.elim0 a
  pivCol_lt a := Fin.elim0 a
  normLen a := Fin.elim0 a
  ech a := Fin.elim0 a
  invLen a := Fin.elim0 a
  normInv a := Fin.elim0 a
  coordSpan _ hl := absurd hl (Nat.not_lt_zero _)
  pivCoords a := Fin.elim0 a

private theorem unitCoord_getD (r i : ℕ) (hi : i ≤ r) :
    (List.replicate r (0 : K) ++ [(1 : K)]).getD i 0 = if i = r then 1 else 0 := by
  rw [List.getD_append_singleton, List.length_replicate]
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · simp [hlt, Nat.ne_of_lt hlt, List.getD_eq_getElem?_getD]
  · simp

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
    refine ⟨by simp [reduceOneRowPrefix], by simp [reduceOneRowPrefix], fun a _ => ?_,
      fun _ hs => absurd hs (Nat.not_lt_zero _), fun col => ?_⟩
    · by_cases ha : a < st.basis.length
      · simp [reduceOneRowPrefix, List.getD_eq_getElem?_getD, ha]
      · refine List.getD_eq_default _ _ ?_
        simp only [reduceOneRowPrefix, List.take_zero, List.foldl_nil, List.length_replicate]
        omega
    · simp only [reduceOneRowPrefix, List.take_zero, List.foldl_nil]
      rw [Finset.sum_eq_zero fun a _ => by simp [List.getD_eq_getElem?_getD, a.isLt], add_zero]
      simp [List.getD_eq_getElem?_getD, col.isLt]
  | succ t ih =>
    -- Advance the fold by one basis vector `b = st.basis[t]`
    have ht' : t < st.basis.length := ht
    have hprev := ih (le_of_lt ht')
    set acc := reduceOneRowPrefix m st.basis t v
    set b := st.basis[t]
    set α := acc.1.getD b.pivCol 0
    have hstep : reduceOneRowPrefix m st.basis (t + 1) v =
        (vecSubScale m acc.1 α b.normRow, vecAddScale st.basis.length acc.2 α b.invCoord) := by
      dsimp only [reduceOneRowPrefix, acc, b, α]
      rw [List.take_succ_eq_append_getElem ht', List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]
    have hinvlen : b.invCoord.length = t + 1 := hst.invLen ⟨t, ht'⟩
    refine ⟨vecSubScale_length m _ _ _, vecAddScale_length st.basis.length _ _ _,
      fun a ha => ?_, fun s hs => ?_, fun col => ?_⟩
    -- Entries past `t` remain zero in the coordinate accumulator
    · by_cases har : a < st.basis.length
      · rw [vecAddScale_getD _ _ _ har, hprev.tail_zero a (by omega),
          List.getD_eq_default _ _ (by omega : b.invCoord.length ≤ a), mul_zero, add_zero]
      · exact vecAddScale_getD_ge _ _ _ (le_of_not_gt har)
    -- Pivot columns `s ≤ t` vanish in the residual vector
    · have hslt : s < st.basis.length := lt_of_lt_of_le hs ht
      rw [vecSubScale_getD _ _ _ (hst.pivCol_lt ⟨s, hslt⟩)]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [hprev.piv_zero s hlt, (hst.ech ⟨t, ht'⟩).2 ⟨s, hslt⟩ hlt, mul_zero, sub_zero]
      · have hpi : (st.basis[s]).pivCol = b.pivCol := by simp only [b, heq]
        rw [hpi, (hst.ech ⟨t, ht'⟩).1, mul_one, sub_self]
    -- Residual plus basis combination still reconstructs `v`
    · have hadd : ∑ a : Fin st.basis.length,
          (vecAddScale st.basis.length acc.2 α b.invCoord).getD a.val 0 *
            rowVec m rows (st.basis[a.val]).rowIdx col =
        (∑ a : Fin st.basis.length,
            acc.2.getD a.val 0 * rowVec m rows (st.basis[a.val]).rowIdx col) +
          α * b.normRow.getD col.val 0 := by
        rw [hst.normInv ⟨t, ht'⟩ col, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by
          rw [vecAddScale_getD _ _ _ a.isLt]
          ring
      rw [vecSubScale_getD _ _ _ col.isLt, hadd, ← hprev.decomp col]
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
  set unitCoord : List K := List.replicate r (0 : K) ++ [(1 : K)]
  set basis' := st.basis ++ [newB]
  have hlen' : basis'.length = r + 1 := by simp [basis', r]
  have hsplit : ∀ {i : ℕ}, i < basis'.length → i < r ∨ i = r :=
    fun hi => Nat.lt_succ_iff_lt_or_eq.mp (by omega)
  have hlt_eq : ∀ {i : ℕ} (hi : i < r) (hi' : i < basis'.length),
      basis'[i]'hi' = st.basis[i]'hi := fun hi _ => List.getElem_append_left hi
  have hlast_eq : ∀ {i : ℕ} (hi : i = r) (hi' : i < basis'.length),
      basis'[i]'hi' = newB := fun hi _ => by simp [basis', r, hi]
  have hidx_b : ∀ (P : ℕ → BasisVec K → Prop),
      (∀ a : Fin r, P a.val st.basis[a.val]) → P r newB →
      ∀ a : Fin basis'.length, P a.val basis'[a.val] := fun P hold hnew a => by
    rcases hsplit a.isLt with ha | ha
    · rw [hlt_eq ha a.isLt]
      exact hold ⟨a.val, ha⟩
    · rw [hlast_eq ha a.isLt, ha]
      exact hnew
  refine ⟨by simp [hst.rcLen], fun c hc => (List.mem_append.mp hc).elim
      (fun h => (hst.rcLe c h).trans (by simp [basis']))
      (fun h => by simp [List.mem_singleton.mp h, unitCoord, basis', r]),
    hidx_b (fun _ b => b.rowIdx < j + 1)
      (fun a => Nat.lt_succ_of_lt (hst.rowIdx_lt a)) (Nat.lt_succ_self j),
    hidx_b (fun _ b => b.pivCol < m) (fun a => hst.pivCol_lt a) hp_lt,
    hidx_b (fun _ b => b.normRow.length = m) (fun a => hst.normLen a) (by simpa [newB] using hlen1),
    ?_, hidx_b (fun i b => b.invCoord.length = i + 1) (fun t => hst.invLen t)
      (by simp [newB, hlen2, r]),
    ?_, ?_, ?_⟩
  -- Echelon condition for old and newly appended basis vectors
  · intro t
    rcases hsplit t.isLt with ht | ht
    · rw [hlt_eq ht t.isLt]
      exact ⟨(hst.ech ⟨t.val, ht⟩).1, fun s hst' => by
        rw [hlt_eq (lt_trans hst' ht) s.isLt]
        exact (hst.ech ⟨t.val, ht⟩).2 ⟨s.val, lt_trans hst' ht⟩ hst'⟩
    · rw [hlast_eq ht t.isLt]
      refine ⟨by rw [List.getD_map_of_lt _ cur 0 0 (hlen1.symm ▸ hp_lt), inv_mul_cancel₀ hp_ne],
        fun s hs => ?_⟩
      have hs' : s.val < r := ht ▸ hs
      rw [hlt_eq hs' s.isLt,
        List.getD_map_of_lt _ cur 0 0 (hlen1.symm ▸ hst.pivCol_lt ⟨s.val, hs'⟩),
        hkill s.val hs', mul_zero]
  -- Normalized row reconstruction from `invCoord`
  · intro t col
    rw [sum_fin_append_singleton st.basis newB]
    rcases hsplit t.isLt with ht | ht
    · rw [hlt_eq ht t.isLt, hst.normInv ⟨t.val, ht⟩ col,
        List.getD_eq_default _ _ ((hst.invLen ⟨t.val, ht⟩).symm ▸ Nat.succ_le_of_lt ht),
        zero_mul, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [hlt_eq a.isLt]
    · have hnew_lt (a : Fin r) : newB.invCoord.getD a.val 0 = -(inv * coord.getD a.val 0) := by
        rw [List.getD_append_singleton, ite_eq_left (by simp [hlen2, r, a.isLt]),
          List.getD_map_of_lt _ coord 0 0 (hlen2.symm ▸ a.isLt)]
      rw [hlast_eq ht t.isLt, List.getD_map_of_lt _ cur 0 0 (hlen1.symm ▸ col.isLt),
        hlast_eq rfl (by simp [basis', r]),
        (by simp [newB, hlen2, r] : newB.invCoord.getD r 0 = inv),
        Finset.sum_congr rfl fun a _ => by rw [hlt_eq a.isLt, hnew_lt a, neg_mul, mul_assoc],
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      dsimp only [newB]
      rw [← hsum col]
      ring
  -- Row coordinate spanning condition for all rows `l ≤ j`
  · intro l hl col
    rw [sum_fin_append_singleton st.basis newB, List.getD_append_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
    · have hl_len : l < st.rowCoords.length := hst.rcLen.symm ▸ hl'
      rw [ite_eq_left hl_len, hst.coordSpan l hl' col,
        List.getD_eq_default _ _ (hst.rcLe _ (List.getD_mem [] hl_len)), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [hlt_eq a.isLt]
    · rw [hst.rcLen, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
        Finset.sum_eq_zero fun a _ => by
          rw [unitCoord_getD r a.val a.isLt.le, ite_eq_right (Nat.ne_of_lt a.isLt), zero_mul],
        zero_add, unitCoord_getD r r le_rfl, ite_eq_left rfl, one_mul,
        hlast_eq (rfl : st.basis.length = r)]
  -- Unit pivot coordinates on selected pivot rows
  · intro a b
    rcases hsplit b.isLt with hb | hb
    · have hbidx : (st.basis[b.val]'hb).rowIdx < st.rowCoords.length :=
        hst.rcLen.symm ▸ hst.rowIdx_lt ⟨b.val, hb⟩
      rw [hlt_eq hb b.isLt, List.getD_append_singleton, ite_eq_left hbidx]
      rcases hsplit a.isLt with ha | ha
      · exact hst.pivCoords ⟨a.val, ha⟩ ⟨b.val, hb⟩
      · rw [ite_eq_right (Nat.ne_of_gt (ha ▸ hb))]
        exact List.getD_eq_default _ _ ((hst.rcLe _ (List.getD_mem [] hbidx)).trans ha.symm.le)
    · rw [hlast_eq hb b.isLt, List.getD_append_singleton, hst.rcLen, ite_eq_right (lt_irrefl _),
        ite_eq_left rfl,
        unitCoord_getD r a.val (Nat.le_of_lt_succ (by simpa [basis', r] using a.isLt)), hb]

private theorem basisReduceStep_preserves [DecidableEq K] (m : ℕ) (rows : List (List K))
    (j : ℕ) (hj : j < rows.length) (st : BasisState K) (hst : BasisInv m rows j st) :
    BasisInv m rows (j + 1) (basisReduceStep m st (rows[j], j)) := by
  have hinv := reduceOneRow_inv m rows j st hst (rows[j]) st.basis.length le_rfl
  have hpref_eq : reduceOneRowPrefix m st.basis st.basis.length rows[j] =
      reduceOneRow m st.basis rows[j] := by
    simp only [reduceOneRowPrefix, reduceOneRow, List.take_length]
  rw [hpref_eq] at hinv
  have hsum' : ∀ col : Fin m, (reduceOneRow m st.basis rows[j]).1.getD col.val 0 +
      ∑ a : Fin st.basis.length, (reduceOneRow m st.basis rows[j]).2.getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col = rowVec m rows j col := fun col => by
    simpa [rowVec, List.getD_eq_getElem?_getD, hj] using hinv.decomp col
  dsimp only [basisReduceStep]
  cases hfind : (List.range m).find?
      (fun col => decide ((reduceOneRow m st.basis (rows[j])).1.getD col 0 ≠ 0)) with
  | none =>
    -- Residual is zero: record row `j`'s coordinates without growing the basis
    simp only [Option.elim_none]
    have hcur0 : ∀ col : Fin m, (reduceOneRow m st.basis rows[j]).1.getD col.val 0 = 0 :=
      fun col => by
        simpa using List.find?_eq_none.mp hfind col.val (List.mem_range.mpr col.isLt)
    refine ⟨by simp [hst.rcLen], ?_, fun a => Nat.lt_succ_of_lt (hst.rowIdx_lt a),
      hst.pivCol_lt, hst.normLen, hst.ech, hst.invLen, hst.normInv, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hst.rcLe c hc
      · exact (List.mem_singleton.mp hc ▸ hinv.coord_len).le
    · intro l hl col
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
      · have hl_len : l < st.rowCoords.length := hst.rcLen.symm ▸ hl'
        rw [List.getD_append_singleton]
        simp only [hl_len, ↓reduceIte]
        exact hst.coordSpan l hl' col
      · rw [List.getD_append_singleton, hst.rcLen]
        simp only [lt_irrefl, ↓reduceIte]
        have hcol := hsum' col
        rw [hcur0 col, zero_add] at hcol
        exact hcol.symm
    · intro a b
      have hb_len : (st.basis[b.val]).rowIdx < st.rowCoords.length :=
        hst.rcLen.symm ▸ hst.rowIdx_lt b
      rw [List.getD_append_singleton]
      simp only [hb_len, ↓reduceIte]
      exact hst.pivCoords a b
  | some p =>
    -- Residual is nonzero at pivot column `p`: append a normalized pivot vector
    simp only [Option.elim_some]
    exact basisInv_append_pivot m rows j st hst
      (reduceOneRow m st.basis rows[j]).1 (reduceOneRow m st.basis rows[j]).2
      hinv.cur_len hinv.coord_len hinv.piv_zero hsum' p
      (List.mem_range.mp (List.mem_of_find?_eq_some hfind))
      (by simpa using List.find?_some hfind)

private theorem basisReduce_inv [DecidableEq K] (m : ℕ) (rows : List (List K)) :
    BasisInv m rows rows.length (rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩) := by
  have hpref : ∀ j : ℕ, j ≤ rows.length →
      BasisInv m rows j ((rows.zipIdx.take j).foldl (basisReduceStep m) ⟨[], []⟩) := by
    intro j hj
    induction j with
    | zero => simpa using basisInv_zero m rows
    | succ j ih =>
      have hj' : j < rows.length := hj
      have htake : rows.zipIdx.take (j + 1) = rows.zipIdx.take j ++ [(rows[j], j)] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hj')]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact basisReduceStep_preserves m rows j hj' _ (ih (Nat.le_of_lt hj'))
  have hfull := hpref rows.length le_rfl
  rwa [List.take_of_length_le (by simp)] at hfull

private theorem linearIndependent_of_echelon {r m : ℕ}
    (p : Fin r → Fin m) (w : Fin r → Fin m → K)
    (hech : ∀ t : Fin r, w t (p t) = 1 ∧ ∀ s : Fin r, s.val < t.val → w t (p s) = 0) :
    LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hind : ∀ k : ℕ, (hk : k < r) → g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have h0 := congrFun hsum (p ⟨k, hk⟩)
      rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single ⟨k, hk⟩] at h0
      · simpa only [Pi.smul_apply, smul_eq_mul, (hech ⟨k, hk⟩).1, mul_one] using h0
      · intro s _ hsne
        simp only [Pi.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne (fun h => hsne (Fin.ext h)) with hlt | hgt
        · rw [ih s.val hlt s.isLt, zero_mul]
        · rw [(hech s).2 ⟨k, hk⟩ hgt, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
  exact fun s => hind s.val s.isLt

/-- **Correctness of `basisReduce`**: the returned `(pivots, coords)` satisfy all properties in
`BasisReduceSpec` (bounds, spanning coordinates, linear independence, and unit pivot rows). -/
theorem basisReduce_spec [DecidableEq K] (m : ℕ) (rows : List (List K)) :
    BasisReduceSpec m rows (basisReduce m rows).1 (basisReduce m rows).2 := by
  have hinv := basisReduce_inv m rows
  dsimp only [basisReduce]
  set st := rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩
  have hst_len : (st.basis.map BasisVec.rowIdx).length = st.basis.length := by simp
  -- Prove linear independence of original pivot rows via rank-nullity against the echelon rows
  have hlin : LinearIndependent K (fun a : Fin st.basis.length =>
      rowVec m rows (st.basis[a.val]).rowIdx) := by
    let normVec : Fin st.basis.length → Fin m → K := fun t col =>
      (st.basis[t.val]).normRow.getD col.val 0
    have hnorm_li : LinearIndependent K normVec :=
      linearIndependent_of_echelon (fun t => ⟨(st.basis[t.val]).pivCol, hinv.pivCol_lt t⟩)
        normVec hinv.ech
    let φ : (Fin st.basis.length → K) →ₗ[K] (Fin m → K) :=
      Fintype.linearCombination K (fun a : Fin st.basis.length =>
        rowVec m rows (st.basis[a.val]).rowIdx)
    have hsub : Submodule.span K (Set.range normVec) ≤ LinearMap.range φ := by
      refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t =>
        ⟨fun a => (st.basis[t.val]).invCoord.getD a.val 0, funext fun col => ?_⟩)
      simpa [φ, Fintype.linearCombination_apply, Finset.sum_apply, normVec] using
        (hinv.normInv t col).symm
    have hle : st.basis.length ≤ Module.finrank K (LinearMap.range φ) := by
      simpa [finrank_span_eq_card hnorm_li] using Submodule.finrank_mono hsub
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fin_fun] at hrn
    have hker : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact Fintype.linearIndependent_iff.mpr fun g hg => congrFun
      (LinearMap.ker_eq_bot.mp hker (by simpa [φ, Fintype.linearCombination_apply] using hg))
  -- Assemble each field of `BasisReduceSpec` from `hinv` and `hlin`
  have hmem_lt : ∀ i ∈ st.basis.map BasisVec.rowIdx, i < rows.length := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    exact hinv.rowIdx_lt ⟨k, hk⟩
  refine ⟨?_, hmem_lt, hinv.rcLen, fun c hc => by simpa [hst_len] using hinv.rcLe c hc, ?_, ?_, ?_⟩
  · have hnodup : (st.basis.map BasisVec.rowIdx).Nodup :=
      List.nodup_iff_injective_getElem.mpr fun a b hab => Fin.ext <| Fin.mk.inj <|
        hlin.injective (a₁ := ⟨a.val, by simpa using a.isLt⟩)
          (a₂ := ⟨b.val, by simpa using b.isLt⟩)
          (by simpa only [List.getElem_map] using congrArg (rowVec m rows) hab)
    exact (hnodup.length_le_card_of_subset (s := Finset.range rows.length) fun x hx =>
      Finset.mem_range.mpr (hmem_lt x hx)).trans_eq (Finset.card_range _)
  · intro j hj col
    change rowVec m rows j col = _
    rw [hinv.coordSpan j hj col]
    exact (Fintype.sum_equiv (Fin.castOrderIso hst_len).toEquiv _ _
      (fun a => by simp [Fin.castOrderIso, st, rowVec])).symm
  · have heqv : (fun a : Fin (st.basis.map BasisVec.rowIdx).length =>
        fun col : Fin m => (rows.getD (st.basis.map BasisVec.rowIdx)[a.val] []).getD col.val 0) =
      (fun a : Fin st.basis.length => rowVec m rows (st.basis[a.val]).rowIdx) ∘
        (Fin.castOrderIso hst_len).toEquiv := funext fun a => funext fun col => by
      simp [Fin.castOrderIso, rowVec]
    rw [heqv]
    exact hlin.comp (Fin.castOrderIso hst_len).toEquiv (Fin.castOrderIso hst_len).toEquiv.injective
  · intro a b
    simpa using hinv.pivCoords ⟨a.val, by simpa using a.isLt⟩ ⟨b.val, by simpa using b.isLt⟩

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
  rw [Fintype.linearIndependent_iff]
  intro g hs i
  rw [Fin.sum_univ_one, Algebra.smul_def, mul_one] at hs
  have h0 : g 0 = 0 := by
    simpa only [FreeAlgebra.coeff_algebraMap, Finsupp.single_eq_same, map_zero] using
      congrArg (FreeAlgebra.coeff (1 : FreeMonoid X)) hs
  exact Fin.eq_zero i ▸ h0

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
  have hlin0 : ∑ a : Fin r, α (a, y₀) • b a = 0 := by
    refine eq_zero_of_coeff_ofFn (IsHomogeneous.sum _ _ fun a _ => (hhom a).smul _) fun u => ?_
    have hcoeff0 := congrArg (FreeAlgebra.coeff (FreeMonoid.ofFn (Fin.snoc u y₀))) hsum
    rw [map_zero, Fintype.sum_prod_type_right, map_sum, Finset.sum_eq_single y₀] at hcoeff0
    · rw [map_sum] at hcoeff0 ⊢
      refine (Finset.sum_congr rfl fun a _ => ?_).trans hcoeff0
      rw [map_smul, map_smul, FreeMonoid.ofFn_snoc,
        FreeAlgebra.coeff_mul_mul_of_isHomogeneous (ι K y₀) _ _
          (by simpa [FreeMonoid.length_ofFn] using hhom a),
        FreeAlgebra.coeff_ι, Finsupp.single_eq_same, mul_one]
    · intro y _ hy
      rw [map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_smul, FreeMonoid.ofFn_snoc,
        FreeAlgebra.coeff_mul_mul_of_isHomogeneous (ι K y) _ _
          (by simpa [FreeMonoid.length_ofFn] using hhom a),
        FreeAlgebra.coeff_ι, Finsupp.single_eq_of_ne (FreeMonoid.of_injective.ne hy.symm),
        mul_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  exact Fintype.linearIndependent_iff.mp hb (fun a => α (a, y₀)) hlin0 a₀

private theorem flatMap_getD_add {r n : ℕ} (f : ℕ → ℕ → K) {a x : ℕ}
    (ha : a < r) (hx : x < n) :
    ((List.range r).flatMap (fun i => (List.range n).map (f i))).getD (a * n + x) 0 =
      f a x := by
  induction r generalizing a with
  | zero => exact absurd ha (Nat.not_lt_zero _)
  | succ r ih =>
    have hlen : ((List.range r).flatMap (fun i => (List.range n).map (f i))).length = r * n := by
      simp [List.length_flatMap, List.map_const']
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | rfl
    · have hlt : a * n + x <
          ((List.range r).flatMap (fun i => (List.range n).map (f i))).length := by
        rw [hlen]
        calc a * n + x < a * n + n := Nat.add_lt_add_left hx _
          _ = (a + 1) * n := by ring
          _ ≤ r * n := Nat.mul_le_mul_right n ha'
      rw [List.getD_append _ _ _ _ hlt]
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
    have ht_lt : t < m := ht
    simp only [ht_lt, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]

private theorem razShpilkaTransitionRows_eval {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k r : ℕ) (coords : List (List K)) (j : Fin (A.width (k + 1))) (a : Fin r) (x : Fin n) :
    rowVec (r * n) (razShpilkaTransitionRows A k r coords) j.val (finProdFinEquiv (a, x)) =
      ∑ l : Fin (A.width k), (coords.getD l.val []).getD a.val 0 * A.weight k x l j := by
  have hrows_j : (razShpilkaTransitionRows A k r coords).getD j.val [] =
      (List.range r).flatMap fun a' =>
        (List.range n).map fun x' =>
          if hj : j.val < A.width (k + 1) then
            if hx : x' < n then
              (List.range (A.width k)).foldl
                (fun acc l =>
                  if hl : l < A.width k then
                    acc + (coords.getD l []).getD a' 0 *
                      A.weight k ⟨x', hx⟩ ⟨l, hl⟩ ⟨j.val, hj⟩
                  else acc) 0
            else 0
          else 0 := by
    simp [razShpilkaTransitionRows, List.getD_eq_getElem?_getD, j.isLt]
  have hidx : (finProdFinEquiv (a, x)).val = a.val * n + x.val := by
    simp [finProdFinEquiv]
    ring
  dsimp only [rowVec]
  rw [hidx, hrows_j, flatMap_getD_add _ a.isLt x.isLt]
  simp only [j.isLt, x.isLt, ↓reduceDIte]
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
  let e := finProdFinEquiv (m := basis.length) (n := n)
  rw [Fintype.linearCombination_apply, Fintype.sum_equiv e.symm
    (fun col => rowVec (basis.length * n) (razShpilkaTransitionRows A k basis.length coords) j.val
      col • shiftedBasis A k basis hbound_k col)
    (fun p : Fin basis.length × Fin n =>
      rowVec (basis.length * n) (razShpilkaTransitionRows A k basis.length coords) j.val (e p) •
        (A.pre k ⟨basis[p.1.val], hbound_k p.1⟩ * ι K p.2))
    (fun col => by simp only [shiftedBasis, e, Equiv.apply_symm_apply]), Fintype.sum_prod_type]
  -- Expand each transition-matrix entry into a sum over layer `k`
  have hstep1 :
      ∑ a : Fin basis.length, ∑ x : Fin n,
          rowVec (basis.length * n) (razShpilkaTransitionRows A k basis.length coords) j.val
            (e (a, x)) • (A.pre k ⟨basis[a.val], hbound_k a⟩ * ι K x) =
        ∑ a : Fin basis.length, ∑ x : Fin n, ∑ l : Fin (A.width k),
          ((coords.getD l.val []).getD a.val 0 • A.pre k ⟨basis[a.val], hbound_k a⟩) *
            (A.weight k x l j • ι K x) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    rw [razShpilkaTransitionRows_eval A k basis.length coords j a x, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← smul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  rw [hstep1]
  -- Re-index the triple sum and collapse the inner basis combination via `hspan_k`
  calc ∑ a : Fin basis.length, ∑ x : Fin n, ∑ l : Fin (A.width k),
          ((coords.getD l.val []).getD a.val 0 • A.pre k ⟨basis[a.val], hbound_k a⟩) *
            (A.weight k x l j • ι K x)
      = ∑ x : Fin n, ∑ l : Fin (A.width k),
          (∑ a : Fin basis.length, (coords.getD l.val []).getD a.val 0 •
            A.pre k ⟨basis[a.val], hbound_k a⟩) *
            (A.weight k x l j • ι K x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul ..).symm
    _ = ∑ x : Fin n, ∑ l : Fin (A.width k), A.pre k l * (A.weight k x l j • ι K x) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun l _ => by rw [← hspan_k l]
    _ = ∑ l : Fin (A.width k), A.pre k l * ∑ x : Fin n, A.weight k x l j • ι K x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = A.pre (k + 1) j := by
        rw [NoncommABP.pre_succ]
        rfl

private theorem razShpilka_step_preserves [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (st : List ℕ × List (List K)) (hst : LayerInv A k st.1 st.2) :
    LayerInv A (k + 1) (razShpilkaStep A st k).1 (razShpilkaStep A st k).2 := by
  have hbound_k := hst.pivots_bound
  have hlin_k := hst.linearIndependent hbound_k
  have hspan_k := hst.span hbound_k
  set r := st.1.length
  set rows := razShpilkaTransitionRows A k r st.2
  have hrows_len : rows.length = A.width (k + 1) := by simp [rows, razShpilkaTransitionRows]
  have hspec := basisReduce_spec (r * n) rows
  set res1 := basisReduce (r * n) rows
  -- Lift `basisReduce_spec` into `FreeAlgebra K (Fin n)` along the injective shifted-basis map `Ψ`
  let e := finProdFinEquiv (m := r) (n := n)
  have hshift : LinearIndependent K (shiftedBasis A k st.1 hbound_k) :=
    (linearIndependent_shift_right _ hlin_k (fun a => A.isHomogeneous_pre k _)).comp
      e.symm e.symm.injective
  let Ψ : (Fin (r * n) → K) →ₗ[K] FreeAlgebra K (Fin n) :=
    Fintype.linearCombination K (shiftedBasis A k st.1 hbound_k)
  have hΨ_inj : Function.Injective Ψ := fun c₁ c₂ h => funext fun i => by
    have hc : ∑ col : Fin (r * n), (c₁ - c₂) col • shiftedBasis A k st.1 hbound_k col = 0 := by
      rw [← Fintype.linearCombination_apply]
      change Ψ (c₁ - c₂) = 0
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hshift (c₁ - c₂) hc i)
  have hΨ_row : ∀ j : Fin (A.width (k + 1)), Ψ (rowVec (r * n) rows j.val) = A.pre (k + 1) j :=
    linearCombination_razShpilkaTransitionRows A k st.1 st.2 hbound_k hspan_k
  dsimp only [razShpilkaStep]
  refine ⟨by simpa [hrows_len] using hspec.pivots_length_le,
    fun i hi => by simpa [hrows_len] using hspec.pivots_lt i hi,
    by simpa [hrows_len] using hspec.coords_length,
    hspec.coord_length_le, ?_, ?_, hspec.pivot_coords⟩
  · intro hbound1
    have hcomp : (fun a : Fin res1.1.length => A.pre (k + 1) ⟨res1.1[a.val], hbound1 a⟩) =
        Ψ ∘ (fun a : Fin res1.1.length => rowVec (r * n) rows res1.1[a.val]) :=
      funext fun a => (hΨ_row ⟨res1.1[a.val], hbound1 a⟩).symm
    rw [hcomp]
    exact hspec.linearIndependent.map' Ψ (LinearMap.ker_eq_bot_of_injective hΨ_inj)
  · intro hbound1 j
    have hvec : rowVec (r * n) rows j.val =
        ∑ a : Fin res1.1.length, (res1.2.getD j.val []).getD a.val 0 •
          rowVec (r * n) rows res1.1[a.val] := by
      funext col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hspec.coord_span j.val (hrows_len.symm ▸ j.isLt) col
    rw [← hΨ_row j, hvec, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hΨ_row ⟨res1.1[a.val], hbound1 a⟩]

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
      fun c hc => by simp [List.mem_singleton.mp hc], ?_, ?_, ?_⟩
    · intro hbound
      simpa only [NoncommABP.pre_zero] using
        linearIndependent_const_one (K := K) (X := Fin n) (by simp : ([0] : List ℕ).length = 1)
    · intro hbound j
      have hj0 : j.val = 0 := by omega
      rw [sum_fin_of_eq_one (by simp : ([0] : List ℕ).length = 1), hj0]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, one_smul]
      rw [A.pre_zero, A.pre_zero]
    · intro a b
      have ha0 : a = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
      have hb0 : b = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp b.isLt)
      rw [ha0, hb0]
      rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact razShpilka_step_preserves A k _ ih

/-- At the output layer `d`, a layer invariant's pivot list is empty iff `A.polynomial = 0`. -/
theorem LayerInv.pivots_isEmpty_iff_polynomial_eq_zero {n d : ℕ} {A : NoncommABP K (Fin n) d}
    {pivots : List ℕ} {coords : List (List K)} (hinv : LayerInv A d pivots coords) :
    pivots.isEmpty = true ↔ A.polynomial = 0 := by
  have hbound := hinv.pivots_bound
  have hlin := hinv.linearIndependent hbound
  have hspan := hinv.span hbound
  have hpoly : A.polynomial = A.pre d (sinkIdx A) := A.polynomial_eq_pre_deg
  constructor
  · intro hisEmpty
    have hlen : pivots.length = 0 := by
      simp [List.isEmpty_iff.mp hisEmpty]
    rw [hpoly, hspan (sinkIdx A)]
    exact Finset.sum_eq_zero fun a _ => absurd (lt_of_lt_of_eq a.isLt hlen) (Nat.not_lt_zero _)
  · intro hzero
    by_contra hne
    have hpos : 0 < pivots.length :=
      List.length_pos_iff.mpr (by simpa [List.isEmpty_iff] using hne)
    let a0 : Fin pivots.length := ⟨0, hpos⟩
    have hpre_ne : A.pre d ⟨pivots[0], hbound a0⟩ ≠ 0 := hlin.ne_zero a0
    have hidx0 : (⟨pivots[0], hbound a0⟩ : Fin (A.width d)) = sinkIdx A :=
      Fin.ext (Nat.lt_one_iff.mp (A.width_deg ▸ hbound a0))
    rw [hidx0, ← hpoly] at hpre_ne
    exact hpre_ne hzero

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
  split_ifs with hi
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [A.sub_weight_mid B hd hk0 hkd]
    simp only [hi, j.isLt, ↓reduceDIte]
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [A.sub_weight_mid B hd hk0 hkd]
    simp [hi, j.isLt]

private theorem sub_edge_mid_right {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d k : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) (hk0 : k ≠ 0) (hkd : k + 1 < d)
    (i : Fin ((A.sub B hd).width k)) (j : Fin (B.width (k + 1))) :
    (A.sub B hd).edge k i
        ⟨A.width (k + 1) + j.val,
          by rw [sub_width_mid A B hd (by omega) (by omega)]; omega⟩ =
      if hi : i.val < A.width k then 0
      else B.edge k ⟨i.val - A.width k, subWidth_mid_lt hk0 (by omega) i.isLt hi⟩ j := by
  have hj : ¬ A.width (k + 1) + j.val < A.width (k + 1) := Nat.not_lt.mpr (Nat.le_add_right _ _)
  split_ifs with hi
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [A.sub_weight_mid B hd hk0 hkd]
    simp [hi, hj]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [A.sub_weight_mid B hd hk0 hkd]
    simp only [hi, hj, ↓reduceDIte]
    exact congrArg (fun u => B.weight k x _ u • ι R x) (Fin.ext (Nat.add_sub_cancel_left _ _))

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
      constructor
      · intro j
        rw [(A.sub B hd).pre_one, A.pre_one]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [A.sub_weight_zero_of_deg_ne_one B hd hd1]
        simp only [j.isLt, ↓reduceDIte]
      · intro j
        rw [(A.sub B hd).pre_one, B.pre_one, NoncommABP.edge, NoncommABP.edge,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [A.sub_weight_zero_of_deg_ne_one B hd hd1]
        have hj : ¬ A.width 1 + j.val < A.width 1 := Nat.not_lt.mpr (Nat.le_add_right _ _)
        simp only [hj, ↓reduceDIte, neg_smul]
        exact congrArg (fun u => -(B.weight 0 x (srcIdx B) u • ι R x))
          (Fin.ext (Nat.add_sub_cancel_left _ _))
    · obtain ⟨ihL, ihR⟩ := ih (Nat.lt_of_succ_lt hkd) hk0'
      have hws := sub_width_mid A B hd hk0' (by omega)
      constructor
      -- Left block: `j` belongs to `A`'s copy; cross-edges from `B` vanish
      · intro j
        have hR : ∑ i : Fin (B.width k),
            (A.sub B hd).pre k ⟨A.width k + i.val, by omega⟩ *
              (A.sub B hd).edge k ⟨A.width k + i.val, by omega⟩
                ⟨j.val, by rw [sub_width_mid A B hd hk0 (by omega)]; omega⟩ = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [sub_edge_mid_left A B hd hk0' hkd]
            simp
        rw [NoncommABP.pre_succ, sum_fin_eq_add hws, A.pre_succ, hR, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ihL i, sub_edge_mid_left A B hd hk0' hkd]
        simp only [i.isLt, ↓reduceDIte]
      -- Right block: `j` belongs to `B`'s copy; cross-edges from `A` vanish
      · intro j
        have hL : ∑ i : Fin (A.width k),
            (A.sub B hd).pre k ⟨i.val, by omega⟩ *
              (A.sub B hd).edge k ⟨i.val, by omega⟩
                ⟨A.width (k + 1) + j.val, by rw [sub_width_mid A B hd hk0 (by omega)]; omega⟩ = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [sub_edge_mid_right A B hd hk0' hkd]
            simp [i.isLt]
        rw [NoncommABP.pre_succ, sum_fin_eq_add hws, B.pre_succ, ← Finset.sum_neg_distrib,
          hL, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ A.width k + i.val < A.width k := Nat.not_lt.mpr (Nat.le_add_right _ _)
        rw [ihR i, neg_mul, sub_edge_mid_right A B hd hk0' hkd]
        simp only [hnot, ↓reduceDIte]
        exact congrArg (fun u => -(B.pre k i * B.edge k u j))
          (Fin.ext (Nat.add_sub_cancel_left _ _))

/-- Correctness of the layered difference ABP:
`(A.sub B hd).polynomial = A.polynomial - B.polynomial`. -/
theorem polynomial_sub {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) :
    (A.sub B hd).polynomial = A.polynomial - B.polynomial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [(A.sub B hd).polynomial_eq_pre_deg, A.polynomial_eq_pre_deg, B.polynomial_eq_pre_deg]
  by_cases hm0 : m = 0
  -- Degree 1: source connects directly to sink with subtracted edge weights
  · subst hm0
    rw [(A.sub B hd).pre_one, A.pre_one, B.pre_one,
      NoncommABP.edge, NoncommABP.edge, NoncommABP.edge, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [A.sub_weight_zero_of_deg_eq_one B hd rfl, sub_smul]
    rfl
  -- Degree ≥ 2: split the penultimate layer into `A`'s and `B`'s blocks
  · obtain ⟨ihL, ihR⟩ := sub_pre_blocks A B hd m (Nat.lt_succ_self m) hm0
    rw [NoncommABP.pre_succ, A.pre_succ, B.pre_succ,
      sum_fin_eq_add (sub_width_mid A B hd hm0 (Nat.ne_of_lt (Nat.lt_succ_self m))),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ihL i]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [A.sub_weight_last B hd hm0 rfl]
      simp only [i.isLt, ↓reduceDIte]
      rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ A.width m + i.val < A.width m := Nat.not_lt.mpr (Nat.le_add_right _ _)
      rw [ihR i, neg_mul]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [A.sub_weight_last B hd hm0 rfl]
      simp only [hnot, ↓reduceDIte]
      exact congrArg (fun u => B.weight m x u (sinkIdx B) • ι R x)
        (Fin.ext (Nat.add_sub_cancel_left _ _))

/-- **Raz–Shpilka deterministic equivalence test** ([RazShpilka2005]) for layered homogeneous
non-commutative ABPs of the same degree `d`. -/
@[expose] def razShpilkaEquiv [DecidableEq K] {n d : ℕ} (A B : NoncommABP K (Fin n) d) : Bool :=
  if hd : 1 ≤ d then razShpilkaIsZero (A.sub B hd) else true

end RazShpilkaPIT

end Cslib.Circuits.Arithmetic
