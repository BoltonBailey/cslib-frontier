/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.SumIndicator
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic polynomial-time PIT for white-box rational ROABPs

This module defines a binary encoding `Cslib.Circuits.Arithmetic.encUnknownOrderROABP` and the
polynomial identity testing language `Cslib.Circuits.Arithmetic.UnknownOrderROABPPIT` for
white-box rational read-once oblivious algebraic branching programs
(`SumROABPPit.UnknownOrderROABP ℚ n d w`, where the instance supplies its variable order `order`),
and proves `UnknownOrderROABPPIT ∈ Complexity.P encUnknownOrderROABP`.

## Encoding and reduction

An instance `⟨n, d, w, P⟩ : Σ n d w, SumROABPPit.UnknownOrderROABP ℚ n d w` is serialized via an
injective concrete record (`ROABPData`) containing:

* unary `numVars := n`, `degree := d`, and `width := w` (`encUnary`);
* the variable permutation `order` as a list of `n` unary indices (`encList encUnary`);
* dense `leftVec` and `rightVec` coefficient lists (`encList encRat`);
* dense `n × w × w` layer univariate polynomials represented as length-`(d + 1)` coefficient
  lists (`encList (encList (encList (encList encRat)))` via `Polynomial.coeffsBelow`).

Membership in `Complexity.P` is established by a polynomial-time many-one reduction
(`roabpDataToIntSparse`) to `Cslib.Algorithms.WordRAM.ROABP.SparseRatROABPPIT`, which is in `P`
by `Cslib.Algorithms.WordRAM.ROABP.sparseRatROABPPIT_mem_P`:

1. Pad the ambient variables to `n + 2` and state width to `w + 2` with source `w` and sink `w + 1`,
   handling `n = 0` and `w = 0` uniformly without case splits.
2. Clear denominators independently for `leftVec`, each layer matrix, and `rightVec` using the
   product of rational denominators in that slice (`scaleRat`).
3. Emit constant (`exp = 0`) boundary layers at dummy variables `n` and `n + 1` and sparse
   monomial terms for each dense layer entry, yielding an integer sparse ROABP whose rational
   polynomial is a positive scalar multiple of `MvPolynomial.rename (Fin.castLE _) P.evalPoly`.

## Main definitions

* `Cslib.Circuits.Arithmetic.encUnknownOrderROABP`: binary encoding of rational ROABPs.
* `Cslib.Circuits.Arithmetic.UnknownOrderROABPPIT`: zero-testing language for rational ROABPs.

## Main results

* `Cslib.Circuits.Arithmetic.params_add_le_length_encUnknownOrderROABP`: unary parameter sum
  `n + d + w` is at most the encoding length.
* `Cslib.Circuits.Arithmetic.unknownOrderROABPPIT_mem_P`:
  `UnknownOrderROABPPIT ∈ Complexity.P encUnknownOrderROABP`.

## References

* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Algorithms.WordRAM.ROABP Cslib.Complexity MvPolynomial SumROABPPit
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators Polynomial

/-! ### Concrete serialized ROABP representation and injective encoding -/

private structure ROABPData where
  numVars : ℕ
  degree : ℕ
  width : ℕ
  order : List ℕ
  leftVec : List ℚ
  rightVec : List ℚ
  layers : List (List (List (List ℚ)))
  deriving DecidableEq

private enc_structure encROABPData : ROABPData where
  numVars : encUnary,
  degree : encUnary,
  width : encUnary,
  order : (encList encUnary),
  leftVec : (encList encRat),
  rightVec : (encList encRat),
  layers : (encList (encList (encList (encList encRat))))

private noncomputable def toROABPData :
    (Σ n d w, UnknownOrderROABP ℚ n d w) → ROABPData
  | ⟨n, d, w, P⟩ =>
    { numVars := n
      degree := d
      width := w
      order := (List.finRange n).map fun t => (P.order t).val
      leftVec := (List.finRange w).map P.leftVec
      rightVec := (List.finRange w).map P.rightVec
      layers := (List.finRange n).map fun t =>
        (List.finRange w).map fun i =>
          (List.finRange w).map fun j =>
            (P.layer t i j).coeffsBelow (d + 1) }

private theorem getD_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) (fallback : α)
    (i : Fin n) : ((List.finRange n).map f).getD i.val fallback = f i := by
  have hi : i.val < ((List.finRange n).map f).length := by simp
  rw [← List.getElem_eq_getD (h := hi)]
  simp

private theorem toROABPData_injective : Function.Injective toROABPData := by
  rintro ⟨n₁, d₁, w₁, P₁⟩ ⟨n₂, d₂, w₂, P₂⟩ h
  have hn : n₁ = n₂ := congrArg ROABPData.numVars h
  have hd : d₁ = d₂ := congrArg ROABPData.degree h
  have hw : w₁ = w₂ := congrArg ROABPData.width h
  subst hn hd hw
  have hord : P₁.order = P₂.order := Equiv.ext fun t => Fin.ext <| by
    simpa only [toROABPData, getD_map_finRange] using
      congrArg (fun R : ROABPData => R.order.getD t.val 0) h
  have hl : P₁.leftVec = P₂.leftVec := funext fun i => by
    simpa only [toROABPData, getD_map_finRange] using
      congrArg (fun R : ROABPData => R.leftVec.getD i.val 0) h
  have hr : P₁.rightVec = P₂.rightVec := funext fun j => by
    simpa only [toROABPData, getD_map_finRange] using
      congrArg (fun R : ROABPData => R.rightVec.getD j.val 0) h
  have hlay : P₁.layer = P₂.layer := funext fun t => Matrix.ext fun i j => by
    have hij := congrArg
      (fun R : ROABPData => ((R.layers.getD t.val []).getD i.val []).getD j.val []) h
    simp only [toROABPData, getD_map_finRange] at hij
    rw [← Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_of_le (P₁.layer_natDegree_le t i j)),
      hij, Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_of_le (P₂.layer_natDegree_le t i j))]
  cases P₁
  cases P₂
  simp only at hord hl hr hlay
  subst hord hl hr hlay
  rfl

/-- Binary encoding of rational ROABPs `⟨n, d, w, P⟩` charging `(n, d, w)` in unary and the
variable order, boundary vectors, and degree-bounded layer coefficients densely. -/
noncomputable def encUnknownOrderROABP :
    (Σ n d w, UnknownOrderROABP ℚ n d w) ↪ List Bool :=
  ⟨fun P => encROABPData (toROABPData P), fun _ _ h =>
    toROABPData_injective (encROABPData.injective h)⟩

/-- The sum `n + d + w` is bounded by `(encUnknownOrderROABP ⟨n, d, w, P⟩).length`. -/
theorem params_add_le_length_encUnknownOrderROABP {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    n + d + w ≤ (encUnknownOrderROABP ⟨n, d, w, P⟩).length := by
  set R := toROABPData ⟨n, d, w, P⟩
  change n + d + w ≤ (encROABPData R).length
  rw [encROABPData_apply]
  simp only [encROABPDataFields, length_encProd, encUnary_apply, List.length_replicate, R,
    toROABPData]
  omega

/-- The polynomial identity testing problem for white-box rational ROABPs:
instances `⟨n, d, w, P⟩` whose formal polynomial `P.evalPoly` is identically zero. -/
@[expose] def UnknownOrderROABPPIT :
    Set (Σ n d w, UnknownOrderROABP ℚ n d w) :=
  {P | match P with
    | ⟨_, _, _, Q⟩ => Q.evalPoly = 0}

@[simp] theorem mem_unknownOrderROABPPIT {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    (⟨n, d, w, P⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∈ UnknownOrderROABPPIT ↔
      P.evalPoly = 0 :=
  Iff.rfl

/-! ### Polynomial-time reduction to `SparseRatROABPPIT` -/

private def scaleRat (D : ℕ) (q : ℚ) : ℤ :=
  q.num * ((D / q.den : ℕ) : ℤ)

private def layerDenProd (mat : List (List (List ℚ))) : ℕ :=
  (mat.flatten.flatten.map Rat.den).prod

private def leftBoundaryLayer (w : ℕ) (u : List ℚ) : List SparseIntCellTerm :=
  let D := (u.map Rat.den).prod
  (List.range w).map fun i =>
    { row := w, col := i, exp := 0, coeff := scaleRat D (u.getD i 0) }

private def rightBoundaryLayer (w : ℕ) (v : List ℚ) : List SparseIntCellTerm :=
  let D := (v.map Rat.den).prod
  (List.range w).map fun j =>
    { row := j, col := w + 1, exp := 0, coeff := scaleRat D (v.getD j 0) }

private def denseLayerToSparse (w d : ℕ) (mat : List (List (List ℚ))) : List SparseIntCellTerm :=
  let D := layerDenProd mat
  (List.range w).flatMap fun i =>
    (List.range w).flatMap fun j =>
      (List.range (d + 1)).map fun e =>
        { row := i, col := j, exp := e,
          coeff := scaleRat D (((mat.getD i []).getD j []).getD e 0) }

private def roabpDataToIntSparse (R : ROABPData) : IntSparseROABP where
  numVars := R.numVars + 2
  width := R.width + 2
  src := R.width
  snk := R.width + 1
  order := R.numVars :: (R.order ++ [R.numVars + 1])
  layers :=
    leftBoundaryLayer R.width R.leftVec ::
      (R.layers.map (denseLayerToSparse R.width R.degree) ++
        [rightBoundaryLayer R.width R.rightVec])

@[local fun_prop]
private theorem scaleRat_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ => scaleRat p.1 p.2)
      (encProd encNat encRat) encIntBin := by
  have hq : ComputableInPolyTime (fun p : ℕ × ℚ => ((p.1 / p.2.den : ℕ) : ℤ))
      (encProd encNat encRat) encIntBin :=
    intBin_natCast.comp (by polytime)
  polytime [scaleRat]

@[local fun_prop]
private theorem scaleRat_polyTime' {α : Type} {encIn : α ↪ List Bool}
    {D : α → ℕ} {q : α → ℚ}
    (hD : ComputableInPolyTime D encIn encNat)
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => scaleRat (D x) (q x)) encIn encIntBin :=
  scaleRat_polyTime.comp (hD.prod hq)

@[local fun_prop]
private theorem mkSparseIntTerm_polyTime {α : Type} {encIn : α ↪ List Bool}
    {r c e : α → ℕ} {coeff : α → ℤ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (he : ComputableInPolyTime e encIn encUnary)
    (hcoeff : ComputableInPolyTime coeff encIn encIntBin) :
    ComputableInPolyTime
      (fun x => ({ row := r x, col := c x, exp := e x, coeff := coeff x } : SparseIntCellTerm))
      encIn encSparseIntCellTerm := by
  have hr' := unary_to_binary.comp hr
  have hc' := unary_to_binary.comp hc
  have he' := unary_to_binary.comp he
  polytime

@[local fun_prop]
private theorem leftBoundaryLayer_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ => leftBoundaryLayer p.1 p.2)
      (encProd encUnary (encList encRat)) encSparseIntLayer := by
  polytime [leftBoundaryLayer]

@[local fun_prop]
private theorem rightBoundaryLayer_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ => rightBoundaryLayer p.1 p.2)
      (encProd encUnary (encList encRat)) encSparseIntLayer := by
  polytime [rightBoundaryLayer]

@[local fun_prop]
private theorem denseLayerToSparse_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List (List ℚ)) => denseLayerToSparse p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList (encList (encList encRat))))
      encSparseIntLayer := by
  unfold denseLayerToSparse layerDenProd
  refine flatMapWithInput
    (list := fun p : (ℕ × ℕ) × List (List (List ℚ)) => List.range p.1.1) (by polytime) ?_
  refine flatMapWithInput
    (list := fun p : ((ℕ × ℕ) × List (List (List ℚ))) × ℕ => List.range p.1.1.1) (by polytime) ?_
  polytime

private theorem roabpDataToIntSparse_polyTime :
    ComputableInPolyTime roabpDataToIntSparse encROABPData encIntSparseROABP := by
  have _ : ComputableInPolyTime (fun R : ROABPData => R.numVars + 2) encROABPData encNat :=
    unary_to_binary.comp (by polytime)
  have _ : ComputableInPolyTime (fun R : ROABPData => R.width + 2) encROABPData encNat :=
    unary_to_binary.comp (by polytime)
  have _ : ComputableInPolyTime ROABPData.width encROABPData encNat :=
    unary_to_binary.comp (by polytime)
  have _ : ComputableInPolyTime (fun R : ROABPData => R.width + 1) encROABPData encNat :=
    unary_to_binary.comp (by polytime)
  have _ : ComputableInPolyTime (fun R : ROABPData => R.numVars :: (R.order ++ [R.numVars + 1]))
      encROABPData encVarOrder :=
    reencodeList (encA := encUnary) (by polytime) unary_to_binary
  have _ : ComputableInPolyTime
      (fun R : ROABPData => R.layers.map (denseLayerToSparse R.width R.degree))
      encROABPData encSparseIntLayerList :=
    mapWith denseLayerToSparse_polyTime
      (par := fun R : ROABPData => (R.width, R.degree)) (list := ROABPData.layers)
      (by polytime) (by polytime)
  polytime [roabpDataToIntSparse]

/-! ### Correctness of the reduction -/

private noncomputable def ratLayerMat (n w v : ℕ) (terms : List SparseIntCellTerm) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) ℚ) :=
  (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix (sparseIntLayerMvMatrix n w v terms)

private theorem sum_fin_add_two_of_hi {R : Type*} [AddCommMonoid R] {w : ℕ}
    (f : Fin (w + 2) → R) (hhi : ∀ x : Fin 2, f (Fin.natAdd w x) = 0) :
    ∑ x : Fin (w + 2), f x = ∑ x : Fin w, f (x.castAdd 2) := by
  rw [Fin.sum_univ_add, Finset.sum_eq_zero fun x _ => hhi x, add_zero]

private theorem ratLayerMat_entry {n w v : ℕ} (hv : v < n) (terms : List SparseIntCellTerm)
    (r c : Fin w) :
    ratLayerMat n w v terms r c =
      (terms.map fun t =>
        if t.row = r.val ∧ t.col = c.val then
          C (t.coeff : ℚ) * (X ⟨v, hv⟩ : MvPolynomial (Fin n) ℚ) ^ t.exp
        else 0).sum := by
  simp only [ratLayerMat, RingHom.mapMatrix_apply, Matrix.map_apply, sparseIntLayerMvMatrix, hv,
    ↓reduceDIte, evalSparseIntLayer, Matrix.of_apply, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  by_cases hrc : t.row = r.val ∧ t.col = c.val
  · simp [hrc, Polynomial.single_eq_monomial, Polynomial.aeval_monomial, algebraMap_eq]
  · simp [hrc]

private theorem boundaryVec_sum_eq {n w : ℕ} (v : Fin w → ℚ) (k : ℕ) (P : Prop) [Decidable P] :
    let xs := (List.finRange w).map v
    let D := (xs.map Rat.den).prod
    ((List.range w).map fun i =>
      if P ∧ i = k then
        (C ((scaleRat D (xs.getD i 0) : ℤ) : ℚ) : MvPolynomial (Fin n) ℚ)
      else 0).sum =
      if h : P ∧ k < w then C ((D : ℚ) * v ⟨k, h.2⟩) else 0 := by
  intro xs D
  by_cases hP : P
  · simp only [hP, true_and, List.sum_map_ite_eq_of_nodup List.nodup_range, List.mem_range]
    by_cases hk : k < w
    · rw [ite_eq_left hk, dite_eq_left hk, getD_map_finRange v 0 ⟨k, hk⟩, scaleRat,
        ← Rat.clearDenom_entry (List.dvd_prod (List.mem_map_of_mem (by simp [xs])))]
    · rw [ite_eq_right hk, dite_eq_right hk]
  · simp [hP]

private theorem leftBoundary_ratMat_entry {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w)
    (r c : Fin (w + 2)) :
    let R := toROABPData ⟨n, d, w, P⟩
    let D := (R.leftVec.map Rat.den).prod
    ratLayerMat (n + 2) (w + 2) n (leftBoundaryLayer w R.leftVec) r c =
      if h : r.val = w ∧ c.val < w then C ((D : ℚ) * P.leftVec ⟨c.val, h.2⟩) else 0 := by
  intro R D
  rw [ratLayerMat_entry (by omega : n < n + 2)]
  simp only [leftBoundaryLayer, List.map_map, Function.comp_def, pow_zero, mul_one,
    eq_comm (a := w)]
  exact boundaryVec_sum_eq (n := n + 2) P.leftVec c.val (r.val = w)

private theorem rightBoundary_ratMat_entry {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w)
    (r c : Fin (w + 2)) :
    let R := toROABPData ⟨n, d, w, P⟩
    let D := (R.rightVec.map Rat.den).prod
    ratLayerMat (n + 2) (w + 2) (n + 1) (rightBoundaryLayer w R.rightVec) r c =
      if h : r.val < w ∧ c.val = w + 1 then C ((D : ℚ) * P.rightVec ⟨r.val, h.1⟩) else 0 := by
  intro R D
  rw [ratLayerMat_entry (by omega : n + 1 < n + 2)]
  simp only [rightBoundaryLayer, List.map_map, Function.comp_def, pow_zero, mul_one,
    eq_comm (a := w + 1)]
  dsimp only [R, D, toROABPData]
  simpa only [and_comm] using boundaryVec_sum_eq (n := n + 2) P.rightVec r.val (c.val = w + 1)

private theorem poly_sum_range_aeval {n : ℕ} (v : Fin n) (p : ℚ[X]) {d : ℕ}
    (hdeg : p.natDegree ≤ d) :
    ((List.range (d + 1)).map fun e =>
      C (p.coeff e) * (X v : MvPolynomial (Fin n) ℚ) ^ e).sum =
      Polynomial.aeval (X v : MvPolynomial (Fin n) ℚ) p := by
  have hsum : p = ∑ e ∈ Finset.range (d + 1), Polynomial.C (p.coeff e) * Polynomial.X ^ e :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hdeg)
  conv_rhs => rw [hsum]
  rw [List.sum_map_range_eq_sum_range, map_sum]
  exact Finset.sum_congr rfl fun e _ => by simp

private theorem middleLayer_ratMat_entry {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w)
    (t : Fin n) (r c : Fin (w + 2)) :
    let mat := (toROABPData ⟨n, d, w, P⟩).layers.getD t.val []
    ratLayerMat (n + 2) (w + 2) (P.order t).val (denseLayerToSparse w d mat) r c =
      if h : r.val < w ∧ c.val < w then
        C (layerDenProd mat : ℚ) * MvPolynomial.rename (Fin.castLE (by omega : n ≤ n + 2))
          (P.intervalProd t.val (t.val + 1) ⟨r.val, h.1⟩ ⟨c.val, h.2⟩)
      else 0 := by
  intro mat
  have hord : (P.order t).val < n + 2 := by omega
  let term (i j e : ℕ) : MvPolynomial (Fin (n + 2)) ℚ :=
    C ((scaleRat (layerDenProd mat) (((mat.getD i []).getD j []).getD e 0) : ℤ) : ℚ) *
      (X ⟨(P.order t).val, hord⟩ : MvPolynomial (Fin (n + 2)) ℚ) ^ e
  rw [ratLayerMat_entry hord]
  simp only [denseLayerToSparse, List.sum_map_flatMap, List.map_map, Function.comp_def]
  have hred : ∀ i : ℕ,
      ((List.range w).map fun j =>
        ((List.range (d + 1)).map fun e => if i = r.val ∧ j = c.val then term i j e else 0).sum).sum
        = if i = r.val then if c.val < w then ((List.range (d + 1)).map (term i c.val)).sum else 0
          else 0 := fun i => by
    by_cases hi : i = r.val
    · simp only [hi, true_and, ↓reduceIte]
      rw [List.map_congr_left (g := fun j =>
          if j = c.val then ((List.range (d + 1)).map (term r.val j)).sum else 0)
        fun j _ => by by_cases hj : j = c.val <;> simp [hj]]
      simp only [List.sum_map_ite_eq_of_nodup List.nodup_range, List.mem_range]
    · simp [hi]
  rw [List.map_congr_left fun i _ => hred i]
  simp only [List.sum_map_ite_eq_of_nodup List.nodup_range, List.mem_range]
  by_cases hrc : r.val < w ∧ c.val < w
  · rw [ite_eq_left hrc.1, ite_eq_left hrc.2, dite_eq_left hrc]
    have hmat_eq : mat = (List.finRange w).map fun i =>
        (List.finRange w).map fun j => (P.layer t i j).coeffsBelow (d + 1) := by
      simp [mat, toROABPData]
    have hent : (mat.getD r.val []).getD c.val [] =
        (P.layer t ⟨r.val, hrc.1⟩ ⟨c.val, hrc.2⟩).coeffsBelow (d + 1) := by
      rw [hmat_eq, getD_map_finRange _ [] ⟨r.val, hrc.1⟩, getD_map_finRange _ [] ⟨c.val, hrc.2⟩]
    have hterm : ∀ e ∈ List.range (d + 1), term r.val c.val e =
        C (layerDenProd mat : ℚ) * (C ((P.layer t ⟨r.val, hrc.1⟩ ⟨c.val, hrc.2⟩).coeff e) *
          (X ⟨(P.order t).val, hord⟩ : MvPolynomial (Fin (n + 2)) ℚ) ^ e) := fun e he => by
      have hel : e < d + 1 := List.mem_range.mp he
      have hq : ((mat.getD r.val []).getD c.val []).getD e 0 =
          (P.layer t ⟨r.val, hrc.1⟩ ⟨c.val, hrc.2⟩).coeff e := by
        rw [hent, Polynomial.coeffsBelow, ← List.getElem_eq_getD (h := by simp [hel])]
        simp
      have hmem : (P.layer t ⟨r.val, hrc.1⟩ ⟨c.val, hrc.2⟩).coeff e ∈ mat.flatten.flatten := by
        rw [hmat_eq, List.mem_flatten]
        refine ⟨_, (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.mem_finRange ⟨r.val, hrc.1⟩),
          List.mem_map_of_mem (List.mem_finRange ⟨c.val, hrc.2⟩)⟩),
          List.mem_map_of_mem (List.mem_range.mpr hel)⟩
      dsimp only [term]
      rw [hq, scaleRat,
        ← Rat.clearDenom_entry (d := layerDenProd mat) (List.dvd_prod (List.mem_map_of_mem hmem)),
        map_mul, mul_assoc]
    rw [List.map_congr_left hterm, List.sum_map_mul_left,
      poly_sum_range_aeval _ _ (P.layer_natDegree_le t ⟨r.val, hrc.1⟩ ⟨c.val, hrc.2⟩),
      P.intervalProd_singleton t, Matrix.map_apply]
    congr 1
    simp [Fin.castLE]
  · rw [dite_eq_right hrc]
    by_cases hr : r.val < w
    · rw [ite_eq_left hr, ite_eq_right (fun hc => hrc ⟨hr, hc⟩)]
    · rw [ite_eq_right hr]

private theorem middleProd_eq {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    ∀ k ≤ n,
      let R := toROABPData ⟨n, d, w, P⟩
      let mats := ((R.order.zip (R.layers.map (denseLayerToSparse w d))).take k).map fun pair =>
        ratLayerMat (n + 2) (w + 2) pair.1 pair.2
      let Dprod : ℕ := ((R.layers.take k).map layerDenProd).prod
      (∀ i j : Fin w,
        mats.prod (i.castAdd 2) (j.castAdd 2) =
          C (Dprod : ℚ) * MvPolynomial.rename (Fin.castLE (by omega : n ≤ n + 2))
            (P.intervalProd 0 k i j)) ∧
      (∀ (i : Fin w) (c : Fin (w + 2)), w ≤ c.val → mats.prod (i.castAdd 2) c = 0)
  | 0, _ => by
    refine ⟨fun i j => ?_, fun i c hc => ?_⟩
    · simp only [List.take_zero, List.map_nil, List.prod_nil, Nat.cast_one, map_one, one_mul,
        P.intervalProd_empty le_rfl, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : i.castAdd 2 ≠ j.castAdd 2 :=
          fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hij, hne]
    · have hne : i.castAdd 2 ≠ c := fun h => by
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd] at this
        omega
      simp [hne]
  | k + 1, hk => by
    obtain ⟨ih_in, ih_out⟩ := middleProd_eq P k (by omega)
    dsimp only at ih_in ih_out ⊢
    set R := toROABPData ⟨n, d, w, P⟩
    set pairs := R.order.zip (R.layers.map (denseLayerToSparse w d))
    have hlen_p : pairs.length = n := by simp [pairs, R, toROABPData]
    have hlen_l : R.layers.length = n := by simp [R, toROABPData]
    let t : Fin n := ⟨k, hk⟩
    have hmat_get : R.layers[k]'(by omega) = R.layers.getD t.val [] :=
      List.getElem_eq_getD (h := by omega) []
    have hpair_k : pairs[k]'(by omega) =
        ((P.order t).val, denseLayerToSparse w d (R.layers.getD t.val [])) := by
      simp only [pairs, List.getElem_zip, List.getElem_map, hmat_get]
      exact Prod.ext (by simp [R, toROABPData, t]) rfl
    set prevM := ((pairs.take k).map fun pair => ratLayerMat (n + 2) (w + 2) pair.1 pair.2).prod
    set stepM := ratLayerMat (n + 2) (w + 2) (P.order t).val
      (denseLayerToSparse w d (R.layers.getD t.val []))
    have hprod_eq : ((pairs.take (k + 1)).map fun pair =>
        ratLayerMat (n + 2) (w + 2) pair.1 pair.2).prod = prevM * stepM := by
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, hpair_k]
    have hD_eq : ((R.layers.take (k + 1)).map layerDenProd).prod =
        ((R.layers.take k).map layerDenProd).prod * layerDenProd (R.layers.getD t.val []) := by
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, hmat_get]
    refine ⟨fun i j => ?_, fun i c hc => ?_⟩
    · rw [hprod_eq, hD_eq, Matrix.mul_apply,
        ← P.intervalProd_mul (a := 0) (b := k) (c := k + 1) (Nat.zero_le k) (Nat.le_succ k),
        Matrix.mul_apply, map_sum, Finset.mul_sum,
        sum_fin_add_two_of_hi _ fun x => by rw [ih_out i (Fin.natAdd w x) (by simp), zero_mul]]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hst : stepM (x.castAdd 2) (j.castAdd 2) =
          C (layerDenProd (R.layers.getD t.val []) : ℚ) *
            MvPolynomial.rename (Fin.castLE (by omega : n ≤ n + 2))
              (P.intervalProd t.val (t.val + 1) x j) := by
        simpa only [stepM, R, Fin.val_castAdd, Fin.is_lt, and_self, ↓reduceDIte, Fin.eta] using
          middleLayer_ratMat_entry P t (x.castAdd 2) (j.castAdd 2)
      rw [ih_in i x, hst, Nat.cast_mul, map_mul, map_mul]
      ring
    · rw [hprod_eq, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hst : stepM x c = 0 :=
        (middleLayer_ratMat_entry P t x c).trans (dite_eq_right (by omega))
      rw [hst, mul_zero]

private theorem roabpDataToIntSparse_wellFormed {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    (roabpDataToIntSparse (toROABPData ⟨n, d, w, P⟩)).WellFormed := by
  set R := toROABPData ⟨n, d, w, P⟩
  have hord_lt : ∀ v ∈ R.order, v < n := fun v hv => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
    exact (P.order t).isLt
  have hnd : R.order.Nodup :=
    (List.nodup_finRange n).map fun a b h => P.order.injective (Fin.ext h)
  refine
    { src_lt := by simp [roabpDataToIntSparse]
      snk_lt := by simp [roabpDataToIntSparse]
      order_length_eq := by simp [roabpDataToIntSparse, R, toROABPData]
      order_nodup := List.nodup_cons.mpr ⟨fun h => by
          simp only [List.mem_append, List.mem_singleton] at h
          exact h.elim (fun h1 => Nat.lt_irrefl n (hord_lt n h1)) (by simp [R, toROABPData]),
        List.Nodup.append hnd (List.nodup_singleton _) fun _ hx hy =>
          absurd (hord_lt _ hx) (by simp [List.mem_singleton.mp hy, R, toROABPData])⟩
      order_lt := fun v hv => by
        simp only [roabpDataToIntSparse, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hv ⊢
        rcases hv with rfl | h | rfl <;> first | exact Nat.lt_succ_self _ |
          exact Nat.lt_add_of_pos_right (by decide) |
          exact (hord_lt v h).trans (Nat.lt_add_of_pos_right (by decide))
      terms_lt := fun L hL t ht => by
        simp only [roabpDataToIntSparse, List.mem_cons, List.mem_append, List.mem_map,
          List.not_mem_nil, or_false] at hL ⊢
        rcases hL with rfl | ⟨_, _, rfl⟩ | rfl
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
          exact ⟨Nat.lt_add_of_pos_right (by decide), (List.mem_range.mp hi).trans (by omega)⟩
        · simp only [denseLayerToSparse, List.mem_flatMap, List.mem_map, List.mem_range] at ht
          obtain ⟨i, hi, j, hj, _, _, rfl⟩ := ht
          exact ⟨hi.trans (by omega), hj.trans (by omega)⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
          exact ⟨(List.mem_range.mp hj).trans (by omega), Nat.lt_succ_self _⟩ }

private theorem roabpDataToIntSparse_toRatMvPolynomial {n d w : ℕ}
    (P : UnknownOrderROABP ℚ n d w) :
    ∃ D : ℕ, 0 < D ∧
      (roabpDataToIntSparse (toROABPData ⟨n, d, w, P⟩)).toRatMvPolynomial =
        C (D : ℚ) * MvPolynomial.rename (Fin.castLE (by omega : n ≤ n + 2)) P.evalPoly := by
  set R := toROABPData ⟨n, d, w, P⟩
  set D_L := (R.leftVec.map Rat.den).prod
  set D_mid := (R.layers.map layerDenProd).prod
  set D_R := (R.rightVec.map Rat.den).prod
  refine ⟨D_L * D_mid * D_R,
    by simp [D_L, D_mid, D_R, layerDenProd, Rat.den_pos], ?_⟩
  have hsrc : w < w + 2 ∧ w + 1 < w + 2 := by omega
  set Lmat := ratLayerMat (n + 2) (w + 2) n (leftBoundaryLayer w R.leftVec)
  set Mmat := ((R.order.zip (R.layers.map (denseLayerToSparse w d))).map fun pair =>
    ratLayerMat (n + 2) (w + 2) pair.1 pair.2).prod
  set Rmat := ratLayerMat (n + 2) (w + 2) (n + 1) (rightBoundaryLayer w R.rightVec)
  have hlhs : (roabpDataToIntSparse R).toRatMvPolynomial =
      (Lmat * (Mmat * Rmat)) ⟨w, hsrc.1⟩ ⟨w + 1, hsrc.2⟩ := by
    rw [IntSparseROABP.toRatMvPolynomial, IntSparseROABP.toIntMvPolynomial,
      dite_eq_left (by simp [roabpDataToIntSparse] : (roabpDataToIntSparse R).src <
        (roabpDataToIntSparse R).width ∧ (roabpDataToIntSparse R).snk <
        (roabpDataToIntSparse R).width)]
    change ((MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix
      (((n :: (R.order ++ [n + 1])).zip (leftBoundaryLayer w R.leftVec ::
        (R.layers.map (denseLayerToSparse w d) ++ [rightBoundaryLayer w R.rightVec]))).map
        fun pair => sparseIntLayerMvMatrix (n + 2) (w + 2) pair.1 pair.2).prod)
      ⟨w, hsrc.1⟩ ⟨w + 1, hsrc.2⟩ = _
    rw [List.zip_cons_cons, List.zip_append (by simp [R, toROABPData]), map_list_prod,
      List.map_map]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_append,
      List.prod_cons, List.prod_append, Function.comp_def, List.map_nil, List.prod_nil, mul_one]
    rfl
  have hmain : (Lmat * (Mmat * Rmat)) ⟨w, hsrc.1⟩ ⟨w + 1, hsrc.2⟩ =
      C ((D_L * D_mid * D_R : ℕ) : ℚ) *
        MvPolynomial.rename (Fin.castLE (by omega : n ≤ n + 2)) P.evalPoly := by
    have hmid := (middleProd_eq P n le_rfl).1
    rw [List.take_of_length_le (by simp [toROABPData]),
      List.take_of_length_le (by simp [toROABPData])] at hmid
    rw [Matrix.mul_apply, UnknownOrderROABP.evalPoly, map_sum, Finset.mul_sum,
      sum_fin_add_two_of_hi _ fun x => by
        rw [show Lmat ⟨w, hsrc.1⟩ (Fin.natAdd w x) = 0 from
          (leftBoundary_ratMat_entry P ⟨w, hsrc.1⟩ (Fin.natAdd w x)).trans
            (dite_eq_right (by simp)), zero_mul]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, sum_fin_add_two_of_hi _ fun y => by
        rw [show Rmat (Fin.natAdd w y) ⟨w + 1, hsrc.2⟩ = 0 from
          (rightBoundary_ratMat_entry P (Fin.natAdd w y) ⟨w + 1, hsrc.2⟩).trans
            (dite_eq_right (by simp)), mul_zero],
      Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hL : Lmat ⟨w, hsrc.1⟩ (i.castAdd 2) = C ((D_L : ℚ) * P.leftVec i) := by
      simpa [Lmat, D_L, R] using leftBoundary_ratMat_entry P ⟨w, hsrc.1⟩ (i.castAdd 2)
    have hR : Rmat (j.castAdd 2) ⟨w + 1, hsrc.2⟩ = C ((D_R : ℚ) * P.rightVec j) := by
      simpa [Rmat, D_R, R] using rightBoundary_ratMat_entry P (j.castAdd 2) ⟨w + 1, hsrc.2⟩
    rw [hL, show Mmat (i.castAdd 2) (j.castAdd 2) = C (D_mid : ℚ) *
        MvPolynomial.rename (Fin.castLE (by omega : n ≤ n + 2)) (P.intervalProd 0 n i j) from
        hmid i j, hR]
    simp only [Nat.cast_mul, map_mul, MvPolynomial.rename_C]
    ring
  exact hlhs.trans hmain

private theorem roabpDataToIntSparse_mem_iff {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    roabpDataToIntSparse (toROABPData ⟨n, d, w, P⟩) ∈ SparseRatROABPPIT ↔ P.evalPoly = 0 := by
  obtain ⟨D, hDpos, hpoly⟩ := roabpDataToIntSparse_toRatMvPolynomial P
  have hDne : (C (D : ℚ) : MvPolynomial (Fin (n + 2)) ℚ) ≠ 0 :=
    MvPolynomial.C_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hDpos.ne')
  have hinj := MvPolynomial.rename_injective (R := ℚ) _
    (Fin.castLE_injective (by omega : n ≤ n + 2))
  rw [SparseRatROABPPIT, Set.mem_ofPred_eq, and_iff_right (roabpDataToIntSparse_wellFormed P)]
  have hzero :
      (C (D : ℚ) * MvPolynomial.rename (Fin.castLE (by omega : n ≤ n + 2)) P.evalPoly = 0) ↔
        P.evalPoly = 0 := by
    rw [mul_eq_zero, or_iff_right hDne]
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  exact (show _ = (0 : MvPolynomial (Fin (n + 2)) ℚ) ↔ _ from hpoly ▸ hzero)

/-! ### Main `P` membership theorem -/

/-- White-box polynomial identity testing for rational ROABPs with supplied variable order is in
`P`: reduced in polynomial time to `Cslib.Algorithms.WordRAM.ROABP.SparseRatROABPPIT`
(`sparseRatROABPPIT_mem_P`). -/
theorem unknownOrderROABPPIT_mem_P :
    UnknownOrderROABPPIT ∈ Complexity.P encUnknownOrderROABP := by
  obtain ⟨dec, hdec_poly, hdec_iff⟩ := sparseRatROABPPIT_mem_P
  refine ⟨fun P => dec (roabpDataToIntSparse (toROABPData P)), ?_, fun ⟨n, d, w, P⟩ => ?_⟩
  · have hto : ComputableInPolyTime toROABPData encUnknownOrderROABP encROABPData :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact hdec_poly.comp (roabpDataToIntSparse_polyTime.comp hto)
  · rw [mem_unknownOrderROABPPIT, ← roabpDataToIntSparse_mem_iff P, hdec_iff]

end Cslib.Circuits.Arithmetic
