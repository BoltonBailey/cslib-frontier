/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GuruswamiSudan
public import CslibFrontier.Foundations.Data.Code.RothRuckenstein
public import CslibFrontier.Foundations.Data.Code.Sudan
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.Arith
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Hamming

/-!
# Computable Sudan and Guruswami–Sudan List Decoding via Elimination and `CoeffList`

Eliminates `noncomputable` (`Fintype.equivFin`, `Finset.equivFin`, and `Polynomial.roots`) from
`Cslib.Code.Sudan.interpolant`, `Cslib.Code.GuruswamiSudan.interpolant`,
`Cslib.Code.RothRuckenstein.rrRoots`, `Cslib.Code.sudan`, and `Cslib.Code.guruswamiSudan` by
working directly on little-endian univariate coefficient lists (`List F`) and bivariate row lists
(`List (List F)`) over any field `[Field F] [DecidableEq F]` with `Fin n`-indexed evaluation
points `α : Fin n → F` and exhaustive field enumeration `enumF : List F` (`∀ a, a ∈ enumF`).

All algorithmic definitions (`rrRootsCompute`, `Sudan.interpolantCompute`,
`GuruswamiSudan.interpolantCompute`, `sudanDecodeCoeffs`, `sudanDecodeEval`,
`guruswamiSudanDecodeCoeffs`, and `guruswamiSudanDecodeEval`) are computable and free of
`Classical.choose`; only the semantic interpretation map `toBivPoly` lifting `List (List R)` to
`R[X][Y]` is `noncomputable` (matching `Polynomial.ofCoeffList`). Machine-model running-time
certificates (`ComputableInPolyTime`) remain open under #13700.

1. **Bivariate `CoeffList` algebra and computable Roth–Ruckenstein (`rrRootsCompute`):** represents
   `Q(X, Y) = ∑ b, ofCoeffList (Q.getD b []) * Y ^ b` via `toBivPoly`, implements computable
   canonical trimming (`trimBivRows`), `X`-power stripping (`stripXBiv`), `X = 0` specialization
   (`evalZeroBiv`), and Horner-in-`Y` bivariate shift `Q(X, β + X * Y₁)` (`shiftYBiv`), and
   proves literal list equality `rrRootsCompute enumF Q k = rrRoots enumF (toBivPoly Q) k`.
2. **Computable least-`Y`-degree interpolation (`Sudan.interpolantCompute`,
   `GuruswamiSudan.interpolantCompute`):** solves the homogeneous linear systems over explicit
   monomial lists `monomialsUpToList d D j` using `Cslib.LinearAlgebra.kernelVec` and selects the
   smallest `j` yielding a nonzero polynomial, proving weighted-degree, vanishing, and `Y`-degree
   minimality.
3. **Executable Sudan and Guruswami–Sudan list decoders (`sudanDecodeCoeffs`,
   `guruswamiSudanDecodeCoeffs`):** combine computable interpolation, `rrRootsCompute`, and Horner
   agreement filtering (`Polynomial.evalCoeffList`) into canonical trimmed coefficient-list decoders
   agreeing identically (under `Polynomial.ofCoeffList` and `.toFinset`) with `Cslib.Code.sudan`
   and `Cslib.Code.guruswamiSudan`, including the full integer Johnson radius.

## Main definitions

* `Cslib.Code.toBivPoly`: semantic lift from bivariate coefficient lists `List (List R)` to
  `R[X][Y]`.
* `Cslib.Code.RothRuckenstein.rrRootsCompute`: computable breadth-first Roth–Ruckenstein bivariate
  root finder over `List (List F)`.
* `Cslib.Code.Sudan.interpolantCompute`: computable least-`Y`-degree Sudan bivariate interpolant.
* `Cslib.Code.GuruswamiSudan.interpolantCompute`: computable least-`Y`-degree multiplicity-`m`
  Guruswami–Sudan bivariate interpolant.
* `Cslib.Code.sudanDecodeCoeffs`, `Cslib.Code.sudanDecodeEval`: computable Sudan list decoder
  returning trimmed coefficient lists and evaluated codewords.
* `Cslib.Code.guruswamiSudanDecodeCoeffs`, `Cslib.Code.guruswamiSudanDecodeEval`: computable
  multiplicity-`m` Guruswami–Sudan list decoder returning trimmed coefficient lists and evaluated
  codewords.

## Main results

* `Cslib.Code.RothRuckenstein.rrRootsCompute_eq_rrRoots`: exact equality
  `rrRootsCompute enumF Q k = rrRoots enumF (toBivPoly Q) k`.
* `Cslib.Code.Sudan.isInterpolant_toBivPoly_interpolantCompute`,
  `Cslib.Code.Sudan.natDegree_toBivPoly_interpolantCompute_le`: correctness and least-`Y`-degree
  minimality of `Sudan.interpolantCompute`.
* `Cslib.Code.GuruswamiSudan.isInterpolant_toBivPoly_interpolantCompute`,
  `Cslib.Code.GuruswamiSudan.natDegree_toBivPoly_interpolantCompute_le`: correctness and
  least-`Y`-degree minimality of `GuruswamiSudan.interpolantCompute`.
* `Cslib.Code.sudanDecodeCoeffs_spec`, `Cslib.Code.length_sudanDecodeCoeffs_mul_le`,
  `Cslib.Code.toFinset_map_sudanDecodeCoeffs_eq_sudan`,
  `Cslib.Code.mem_sudanDecodeCoeffs_iff_of_lt`,
  `Cslib.Code.mem_sudanDecodeEval_of_mem_reedSolomon`: soundness, list-size bound, and exact
  refinement of `Cslib.Code.sudan`.
* `Cslib.Code.guruswamiSudanDecodeCoeffs_spec`,
  `Cslib.Code.length_guruswamiSudanDecodeCoeffs_mul_le`,
  `Cslib.Code.toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan`,
  `Cslib.Code.mem_guruswamiSudanDecodeCoeffs_johnson_iff`,
  `Cslib.Code.mem_guruswamiSudanDecodeEval_of_mem_reedSolomon`: soundness, list-size bound, exact
  refinement of `Cslib.Code.guruswamiSudan`, and Johnson-radius decoding.

## References

* [M. Sudan, *Decoding of Reed Solomon codes beyond the error-correction bound*][Sudan1997]
* [V. Guruswami and M. Sudan, *Improved Decoding of Reed–Solomon and Algebraic-Geometry Codes*]
  [GuruswamiSudan1999]
* [R. M. Roth, G. Ruckenstein, *Efficient Decoding of Reed–Solomon Codes Beyond Half the Minimum
  Distance*][RothRuckenstein2000]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
-/

public section

namespace Cslib.Code

open Finset Polynomial Polynomial.CoeffList Cslib.LinearAlgebra
open scoped Polynomial.Bivariate

/-! ### Part 1: Bivariate coefficient lists and algebra -/

/-- Lift a `Y`-little-endian list of `X`-little-endian coefficient lists `List (List R)` to
`R[X][Y]`, matching `Polynomial.ofCoeffList` in both variables. -/
@[expose] noncomputable def toBivPoly {R : Type*} [Semiring R] (Q : List (List R)) : R[X][Y] :=
  ofCoeffList (Q.map ofCoeffList)

private theorem toBivPoly_nil {R : Type*} [Semiring R] :
    toBivPoly ([] : List (List R)) = 0 := by
  simp only [toBivPoly, List.map_nil, ofCoeffList_nil]

attribute [local simp] toBivPoly_nil

@[local simp] private theorem toBivPoly_cons {R : Type*} [Semiring R]
    (r : List R) (rs : List (List R)) :
    toBivPoly (r :: rs) = C (ofCoeffList r) + Y * toBivPoly rs := by
  simp only [toBivPoly, List.map_cons, ofCoeffList_cons]

private theorem coeff_toBivPoly {R : Type*} [Semiring R] (Q : List (List R)) (j : ℕ) :
    (toBivPoly Q).coeff j = ofCoeffList (Q.getD j []) := by
  rw [toBivPoly, coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases Q[j]? <;> simp

private theorem coeff_coeff_toBivPoly {R : Type*} [Semiring R] (Q : List (List R)) (a b : ℕ) :
    ((toBivPoly Q).coeff b).coeff a = (Q.getD b []).getD a 0 := by
  rw [coeff_toBivPoly, coeff_ofCoeffList]

private theorem polyOfCoeffs_eq_ofCoeffList {R : Type*} [Semiring R] (cs : List R) :
    RothRuckenstein.polyOfCoeffs cs = ofCoeffList cs := by
  induction cs <;> simp [ofCoeffList_cons, *]

private def trimBivRows {R : Type*} [Zero R] [DecidableEq R] : List (List R) → List (List R)
  | [] => []
  | r :: rs =>
    let rt := CoeffList.trim r
    let rest := trimBivRows rs
    if rt.isEmpty && rest.isEmpty then [] else rt :: rest

@[local simp] private theorem toBivPoly_trimBivRows {R : Type*} [Semiring R] [DecidableEq R]
    (Q : List (List R)) : toBivPoly (trimBivRows Q) = toBivPoly Q := by
  induction Q with
  | nil => rfl
  | cons r rs ih =>
    simp only [trimBivRows]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rw [h.2] at ih
      simp [← ofCoeffList_trim r, h.1, ← ih]
    · simp [ih]

private theorem trimBivRows_eq_nil_iff {R : Type*} [Semiring R] [DecidableEq R]
    (Q : List (List R)) : trimBivRows Q = [] ↔ toBivPoly Q = 0 := by
  refine ⟨fun h => by rw [← toBivPoly_trimBivRows, h, toBivPoly_nil], fun h => ?_⟩
  induction Q with
  | nil => rfl
  | cons r rs ih =>
    have h0 : ofCoeffList r = 0 := by
      simpa [coeff_toBivPoly] using congrArg (fun P : R[X][Y] => P.coeff 0) h
    have hrs : toBivPoly rs = 0 := by
      ext b a
      simpa [coeff_X_mul] using congrArg (fun P : R[X][Y] => (P.coeff (b + 1)).coeff a) h
    simp [trimBivRows, h0, ih hrs]

@[local simp] private theorem toBivPoly_map_trim {R : Type*} [Semiring R] [DecidableEq R]
    (Q : List (List R)) : toBivPoly (Q.map CoeffList.trim) = toBivPoly Q := by
  induction Q <;> simp [*]

private def bivAddRaw {R : Type*} [Semiring R] [DecidableEq R] :
    List (List R) → List (List R) → List (List R)
  | [], Q => Q.map CoeffList.trim
  | P, [] => P.map CoeffList.trim
  | p :: ps, q :: qs => CoeffList.add p q :: bivAddRaw ps qs

private theorem toBivPoly_bivAddRaw {R : Type*} [Semiring R] [DecidableEq R]
    (P Q : List (List R)) : toBivPoly (bivAddRaw P Q) = toBivPoly P + toBivPoly Q := by
  induction P generalizing Q with
  | nil => simp [bivAddRaw]
  | cons p ps ih =>
    cases Q with
    | nil => simp [bivAddRaw]
    | cons q qs =>
      simp only [bivAddRaw, toBivPoly_cons, ofCoeffList_add, ih qs, map_add, mul_add]
      abel

private def bivAdd {R : Type*} [Semiring R] [DecidableEq R] (P Q : List (List R)) :
    List (List R) :=
  trimBivRows (bivAddRaw P Q)

private theorem toBivPoly_bivAdd {R : Type*} [Semiring R] [DecidableEq R]
    (P Q : List (List R)) : toBivPoly (bivAdd P Q) = toBivPoly P + toBivPoly Q :=
  (toBivPoly_trimBivRows _).trans (toBivPoly_bivAddRaw P Q)

private def evalZeroBiv {R : Type*} [Zero R] (Q : List (List R)) : List R :=
  Q.map fun r => r.headD 0

private theorem ofCoeffList_evalZeroBiv {F : Type*} [Field F] (Q : List (List F)) :
    ofCoeffList (evalZeroBiv Q) = RothRuckenstein.evalZeroPoly (toBivPoly Q) := by
  ext j
  simp only [coeff_ofCoeffList, RothRuckenstein.coeff_evalZeroPoly, coeff_coeff_toBivPoly,
    evalZeroBiv, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Q[j]? with
  | none => rfl
  | some r => cases r <;> rfl

private theorem evalCoeffList_evalZeroBiv {F : Type*} [Field F] (Q : List (List F)) (β : F) :
    evalCoeffList β (evalZeroBiv Q) = (RothRuckenstein.evalZeroPoly (toBivPoly Q)).eval β := by
  rw [← eval_ofCoeffList, ofCoeffList_evalZeroBiv]

private theorem le_foldl_max_length {R : Type*} :
    ∀ (Q : List (List R)) (m : ℕ),
      m ≤ Q.foldl (fun a r => max a r.length) m ∧
        ∀ r ∈ Q, r.length ≤ Q.foldl (fun a r => max a r.length) m
  | [], _ => ⟨le_rfl, fun _ h => by simp at h⟩
  | r :: rs, m =>
    let ⟨h1, h2⟩ := le_foldl_max_length rs (max m r.length)
    ⟨(le_max_left m r.length).trans h1, fun q hq => (List.mem_cons.mp hq).elim
      (fun e => e ▸ (le_max_right m r.length).trans h1) (h2 q)⟩

private def minXValBiv {R : Type*} [Zero R] [DecidableEq R] (Q : List (List R)) : Option ℕ :=
  let maxLen := Q.foldl (fun a r => max a r.length) 0
  (List.range maxLen).find? fun i => Q.any fun r => decide (r.getD i 0 ≠ 0)

private def stripXBiv {R : Type*} [Zero R] [DecidableEq R] (Q : List (List R)) : List (List R) :=
  match minXValBiv Q with
  | none => []
  | some k => trimBivRows (Q.map (·.drop k))

@[local simp] private theorem toBivPoly_stripXBiv {F : Type*} [Field F] [DecidableEq F]
    (Q : List (List F)) :
    toBivPoly (stripXBiv Q) = RothRuckenstein.stripX (toBivPoly Q) := by
  unfold stripXBiv minXValBiv
  dsimp only
  cases hfind : (List.range (Q.foldl (fun a r => max a r.length) 0)).find?
      (fun i => Q.any fun r => decide (r.getD i 0 ≠ 0)) with
  | none =>
    have hQ0 : toBivPoly Q = 0 := by
      ext b a
      rw [coeff_coeff_toBivPoly, Polynomial.coeff_zero, Polynomial.coeff_zero,
        List.getD_eq_getElem?_getD (l := Q)]
      cases hq : Q[b]? with
      | none => rfl
      | some r =>
        by_contra hne
        have hlt : a < Q.foldl (fun a r => max a r.length) 0 :=
          (Nat.lt_of_not_ge fun hge => hne (List.getD_eq_default _ _ hge)).trans_le
            ((le_foldl_max_length Q 0).2 r (List.mem_of_getElem? hq))
        exact absurd (List.any_eq_true.mpr ⟨r, List.mem_of_getElem? hq, decide_eq_true hne⟩)
          (List.find?_eq_none.mp hfind a (List.mem_range.mpr hlt))
    ext j a
    simp [hQ0, RothRuckenstein.coeff_coeff_stripX]
  | some k =>
    obtain ⟨hpk, idx, _, rfl, hmin⟩ := List.find?_eq_some_iff_getElem.mp hfind
    simp only [List.getElem_range] at hpk hmin ⊢
    obtain ⟨r₀, hr₀, hr₀ne⟩ := List.any_eq_true.mp hpk
    obtain ⟨j₀, hj₀lt, hj₀eq⟩ := List.getElem_of_mem hr₀
    have hPQ_k : ((toBivPoly Q).coeff j₀).coeff idx ≠ 0 := by
      simpa only [coeff_coeff_toBivPoly, List.getD_eq_getElem _ _ hj₀lt, hj₀eq] using
        of_decide_eq_true hr₀ne
    have hPQ_lt : ∀ j a, a < idx → ((toBivPoly Q).coeff j).coeff a = 0 := fun j a ha => by
      rw [coeff_coeff_toBivPoly, List.getD_eq_getElem?_getD (l := Q)]
      cases hget : Q[j]? with
      | none => rfl
      | some r =>
        exact by_contra fun hne => List.any_eq_false.mp (Bool.not_eq_true' _ ▸ hmin a ha) r
          (List.mem_of_getElem? hget) (decide_eq_true hne)
    have hx : RothRuckenstein.xVal (toBivPoly Q) = idx := by
      refine le_antisymm
        (Nat.le_of_not_lt fun hlt => hPQ_k (RothRuckenstein.coeff_coeff_eq_zero_of_lt_xVal j₀ hlt))
        (Nat.le_of_not_lt fun hgt => ?_)
      have hQ0 : toBivPoly Q ≠ 0 := fun h0 => hPQ_k (by simp [h0])
      obtain ⟨j₁, hj₁⟩ := Polynomial.support_nonempty.mpr
        (RothRuckenstein.evalZeroPoly_stripX_ne_zero hQ0)
      rw [Polynomial.mem_support_iff, RothRuckenstein.coeff_evalZeroPoly,
        RothRuckenstein.coeff_coeff_stripX, zero_add] at hj₁
      exact hj₁ (hPQ_lt j₁ _ hgt)
    rw [toBivPoly_trimBivRows]
    ext j a
    simp only [RothRuckenstein.coeff_coeff_stripX, hx, coeff_coeff_toBivPoly,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases Q[j]? <;> simp [List.getElem?_drop, add_comm]

private theorem toBivPoly_map_mul {R : Type*} [Semiring R] (f : List R → List R) (p : R[X])
    (hf : ∀ q, ofCoeffList (f q) = p * ofCoeffList q) (acc : List (List R)) :
    toBivPoly (acc.map f) = C p * toBivPoly acc := by
  induction acc with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, toBivPoly_cons, hf, ih, map_mul, mul_add, ← mul_assoc]
    rw [(Polynomial.commute_X (C p)).eq, mul_assoc]

private theorem toBivPoly_smul_rows {R : Type*} [Semiring R] [DecidableEq R]
    (β : R) (acc : List (List R)) :
    toBivPoly (acc.map (CoeffList.smul β)) = C (C β) * toBivPoly acc :=
  toBivPoly_map_mul _ (C β) (ofCoeffList_smul β) acc

private theorem toBivPoly_shift_rows {R : Type*} [Semiring R] [DecidableEq R]
    (acc : List (List R)) :
    toBivPoly ([] :: acc.map (CoeffList.shift 1)) = C X * Y * toBivPoly acc := by
  rw [toBivPoly_cons, ofCoeffList_nil, map_zero, zero_add,
    toBivPoly_map_mul _ X (fun q => by simp [ofCoeffList_shift]) acc, ← mul_assoc,
    (Polynomial.commute_X (C X)).eq]

private def bivMulStep {R : Type*} [Semiring R] [DecidableEq R]
    (β : R) (r : List R) (acc : List (List R)) : List (List R) :=
  bivAdd [CoeffList.trim r]
    (bivAddRaw (acc.map (CoeffList.smul β)) ([] :: acc.map (CoeffList.shift 1)))

private def shiftYBiv {R : Type*} [Semiring R] [DecidableEq R]
    (Q : List (List R)) (β : R) : List (List R) :=
  Q.foldr (bivMulStep β) []

private theorem eval_toBivPoly_shiftYBiv {F : Type*} [Field F] [DecidableEq F]
    (Q : List (List F)) (β : F) (P₁ : F[X]) :
    (toBivPoly (shiftYBiv Q β)).eval P₁ = (toBivPoly Q).eval (C β + X * P₁) := by
  induction Q with
  | nil => simp [shiftYBiv]
  | cons r rs ih =>
    rw [shiftYBiv, List.foldr_cons, ← shiftYBiv, bivMulStep, toBivPoly_bivAdd, toBivPoly_bivAddRaw,
      toBivPoly_smul_rows, toBivPoly_shift_rows]
    simp only [toBivPoly_cons, toBivPoly_nil, mul_zero, add_zero, ofCoeffList_trim,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ih]
    ring

@[local simp] private theorem toBivPoly_shiftYBiv {F : Type*} [Field F] [DecidableEq F]
    (Q : List (List F)) (β : F) :
    toBivPoly (shiftYBiv Q β) = RothRuckenstein.shiftY (toBivPoly Q) β :=
  Polynomial.funext fun P₁ => by rw [eval_toBivPoly_shiftYBiv, RothRuckenstein.eval_shiftY]

/-! ### Part 2: Computable breadth-first Roth–Ruckenstein root finder -/

section RootFinding

variable {F : Type*} [Field F] [DecidableEq F]

private def rrStepCompute (enumF : List F) (frontier : List (List F × List (List F))) :
    List (List F × List (List F)) :=
  frontier.flatMap fun p =>
    (enumF.filter fun β => decide (evalCoeffList β (evalZeroBiv p.2) = 0)).map fun β =>
      (p.1 ++ [β], stripXBiv (shiftYBiv p.2 β))

private def rrLevelsCompute (enumF : List F) (Q : List (List F)) (k : ℕ) :
    List (List F × List (List F)) :=
  let Qt := trimBivRows Q
  if Qt.isEmpty then [] else (rrStepCompute enumF)^[k] [([], stripXBiv Qt)]

private theorem rrStepCompute_map_eq (enumF : List F)
    (frontier : List (List F × List (List F))) :
    (rrStepCompute enumF frontier).map (fun p => (p.1, toBivPoly p.2)) =
      (frontier.map fun p => (p.1, toBivPoly p.2)).flatMap fun p =>
        (enumF.filter fun β =>
            decide ((RothRuckenstein.evalZeroPoly p.2).eval β = 0)).map fun β =>
          (p.1 ++ [β], RothRuckenstein.stripX (RothRuckenstein.shiftY p.2 β)) := by
  simp [rrStepCompute, List.map_flatMap, List.flatMap_map, List.map_map,
    evalCoeffList_evalZeroBiv, Function.comp_def]

private theorem rrLevelsCompute_map_eq (enumF : List F) (Q : List (List F)) (k : ℕ) :
    (rrLevelsCompute enumF Q k).map (fun p => (p.1, toBivPoly p.2)) =
      RothRuckenstein.rrLevels enumF (toBivPoly Q) k := by
  unfold rrLevelsCompute
  dsimp only
  by_cases h0 : toBivPoly Q = 0
  · have hzero : ∀ m, RothRuckenstein.rrLevels enumF (0 : F[X][Y]) m = [] := fun m => by
      induction m <;> simp [RothRuckenstein.rrLevels_zero, RothRuckenstein.rrLevels_succ, *]
    simp [(trimBivRows_eq_nil_iff Q).mpr h0, h0, hzero]
  · have hne : trimBivRows Q ≠ [] := mt (trimBivRows_eq_nil_iff Q).mp h0
    simp only [List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]
    induction k with
    | zero => simp [RothRuckenstein.rrLevels_zero, h0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', rrStepCompute_map_eq, ih, ← RothRuckenstein.rrLevels_succ]

/-- **Computable breadth-first Roth–Ruckenstein bivariate root finder**: given a finite
enumeration `enumF : List F` of field elements, a bivariate coefficient list `Q : List (List F)`,
and degree bound `k : ℕ`, returns all ascending coefficient lists `cs` of length `k` satisfying
`(toBivPoly Q).eval (ofCoeffList cs) = 0` whenever `toBivPoly Q ≠ 0` and `∀ a, a ∈ enumF`. -/
def RothRuckenstein.rrRootsCompute (enumF : List F) (Q : List (List F)) (k : ℕ) : List (List F) :=
  ((rrLevelsCompute enumF Q k).filter fun p =>
    decide ((CoeffList.trim (p.2.headD [])).isEmpty)).map Prod.fst

/-- **Exact refinement of `RothRuckenstein.rrRoots`**: on every bivariate coefficient list `Q`,
computable `rrRootsCompute enumF Q k` returns the exact same list as
`RothRuckenstein.rrRoots enumF (toBivPoly Q) k`. -/
theorem RothRuckenstein.rrRootsCompute_eq_rrRoots (enumF : List F) (Q : List (List F)) (k : ℕ) :
    RothRuckenstein.rrRootsCompute enumF Q k =
      RothRuckenstein.rrRoots enumF (toBivPoly Q) k := by
  rw [RothRuckenstein.rrRootsCompute, RothRuckenstein.rrRoots_eq, ← rrLevelsCompute_map_eq,
    List.filter_map, List.map_map]
  simp [Function.comp_def, coeff_toBivPoly, List.isEmpty_iff, List.head?_eq_getElem?]

end RootFinding

/-! ### Part 3: Computable monomial enumeration and least-`Y`-degree interpolation -/

section Interpolation

private def monomialsList (d D : ℕ) : List (ℕ × ℕ) :=
  ((List.range (D + 1)).flatMap fun b =>
    (List.range (D + 1)).map fun a => (a, b)).filter fun ab => decide (ab.1 + d * ab.2 ≤ D)

private theorem nodup_monomialsList (d D : ℕ) : (monomialsList d D).Nodup := by
  refine (List.nodup_flatMap.mpr
    ⟨fun _ _ => List.nodup_range.map fun _ _ h => (Prod.ext_iff.mp h).1,
      List.pairwise_lt_range.imp fun hlt => ?_⟩).filter _
  dsimp only [Function.onFun]
  rw [List.disjoint_iff_ne]
  rintro _ hx _ hy rfl
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, h1⟩ := hx
  obtain ⟨_, _, h2⟩ := hy
  exact hlt.ne (congrArg Prod.snd (h1.trans h2.symm))

private theorem mem_monomialsList {d D : ℕ} {ab : ℕ × ℕ} :
    ab ∈ monomialsList d D ↔ ab ∈ Sudan.monomials d D := by
  simp only [monomialsList, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, Sudan.mem_monomials]
  constructor
  · rintro ⟨⟨_, hb, _, ha, rfl⟩, hle⟩
    exact ⟨by omega, by omega, hle⟩
  · rintro ⟨ha, hb, hle⟩
    exact ⟨⟨ab.2, by omega, ab.1, by omega, Prod.mk.eta⟩, hle⟩

private def monomialsUpToList (d D j : ℕ) : List (ℕ × ℕ) :=
  (monomialsList d D).filter fun m => decide (m.2 ≤ j)

private theorem nodup_monomialsUpToList (d D j : ℕ) : (monomialsUpToList d D j).Nodup :=
  (nodup_monomialsList d D).filter _

private theorem mem_monomialsUpToList {d D j : ℕ} {m : ℕ × ℕ} :
    m ∈ monomialsUpToList d D j ↔ m ∈ Sudan.monomialsUpTo d D j := by
  simp only [monomialsUpToList, List.mem_filter, mem_monomialsList, decide_eq_true_eq,
    Sudan.monomialsUpTo, Finset.mem_filter]

private def bivTerm {R : Type*} [Semiring R] [DecidableEq R] (a b : ℕ) (c : R) : List (List R) :=
  if c = 0 then [] else List.replicate b [] ++ [CoeffList.shift a [c]]

private theorem toBivPoly_bivTerm {R : Type*} [Semiring R] [DecidableEq R]
    (a b : ℕ) (c : R) :
    toBivPoly (bivTerm a b c) = Polynomial.monomial b (Polynomial.monomial a c) := by
  unfold bivTerm
  split_ifs with hc
  · simp [hc]
  · simp only [toBivPoly, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      ofCoeffList_nil, ofCoeffList_append, ofCoeffList_replicate_zero, List.length_replicate,
      zero_add, ofCoeffList_shift, ofCoeffList_cons, mul_zero, add_zero]
    rw [((Polynomial.commute_X (C c)).pow_left a).eq, Polynomial.C_mul_X_pow_eq_monomial,
      ((Polynomial.commute_X (C (Polynomial.monomial a c))).pow_left b).eq,
      Polynomial.C_mul_X_pow_eq_monomial]

private def bivOfList {R : Type*} [Semiring R] [DecidableEq R]
    (cols : List (ℕ × ℕ)) (u : Fin cols.length → R) : List (List R) :=
  (List.finRange cols.length).foldl
    (fun acc col => bivAdd acc (bivTerm cols[col].1 cols[col].2 (u col))) []

private theorem toBivPoly_bivOfList_foldl {R : Type*} [Semiring R] [DecidableEq R]
    (cols : List (ℕ × ℕ)) (u : Fin cols.length → R)
    (l : List (Fin cols.length)) (init : List (List R)) :
    toBivPoly (l.foldl (fun acc col => bivAdd acc (bivTerm cols[col].1 cols[col].2 (u col)))
        init) =
      toBivPoly init +
        (l.map fun col =>
          Polynomial.monomial cols[col].2 (Polynomial.monomial cols[col].1 (u col))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toBivPoly_bivAdd,
      toBivPoly_bivTerm, add_assoc]

private theorem toBivPoly_bivOfList {R : Type*} [Semiring R] [DecidableEq R]
    (cols : List (ℕ × ℕ)) (u : Fin cols.length → R) :
    toBivPoly (bivOfList cols u) =
      ∑ col : Fin cols.length,
        Polynomial.monomial cols[col].2 (Polynomial.monomial cols[col].1 (u col)) := by
  rw [bivOfList, toBivPoly_bivOfList_foldl, toBivPoly_nil, zero_add,
    ← Fin.sum_univ_def (fun col =>
      Polynomial.monomial cols[col].2 (Polynomial.monomial cols[col].1 (u col)))]

private def coeffsOfList {R : Type*} [Zero R] (cols : List (ℕ × ℕ))
    (u : Fin cols.length → R) (m : ℕ × ℕ) : R :=
  if h : m ∈ cols then u ⟨cols.idxOf m, List.idxOf_lt_length_iff.mpr h⟩ else 0

private theorem sum_toFinset_coeffsOfList {F : Type*} [Field F] {M : Type*} [AddCommMonoid M]
    {cols : List (ℕ × ℕ)} (hnodup : cols.Nodup) (u : Fin cols.length → F)
    (f : ℕ × ℕ → F → M) :
    ∑ m ∈ cols.toFinset, f m (coeffsOfList cols u m) =
      ∑ col : Fin cols.length, f cols[col] (u col) := by
  have himg : cols.toFinset = Finset.univ.image fun col : Fin cols.length => cols[col] := by
    ext m
    simp [List.mem_iff_getElem, Fin.exists_iff]
  rw [himg, Finset.sum_image]
  · exact Finset.sum_congr rfl fun col _ => by
      simp [coeffsOfList, List.getElem_mem, List.Nodup.idxOf_getElem hnodup]
  · exact fun _ _ _ _ h => List.nodup_iff_injective_getElem.mp hnodup h

private theorem toBivPoly_bivOfList_eq_bivariateOf {F : Type*} [Field F] [DecidableEq F]
    {cols : List (ℕ × ℕ)} (hnodup : cols.Nodup) (u : Fin cols.length → F) :
    toBivPoly (bivOfList cols u) = Sudan.bivariateOf cols.toFinset (coeffsOfList cols u) := by
  rw [toBivPoly_bivOfList, Sudan.bivariateOf,
    sum_toFinset_coeffsOfList hnodup u fun m c =>
      Polynomial.monomial m.2 (Polynomial.monomial m.1 c)]

private theorem toBivPoly_bivOfList_ne_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {cols : List (ℕ × ℕ)} (hnodup : cols.Nodup) (u : Fin cols.length → F) :
    toBivPoly (bivOfList cols u) ≠ 0 ↔ u ≠ 0 := by
  refine ⟨fun h hu => h (by simp [hu, toBivPoly_bivOfList]),
    fun hu h0 => hu (funext fun col => ?_)⟩
  have hc := congrArg (fun P : F[X][Y] => (P.coeff cols[col].2).coeff cols[col].1) h0
  rw [toBivPoly_bivOfList_eq_bivariateOf hnodup] at hc
  simpa [coeffsOfList, List.getElem_mem, List.Nodup.idxOf_getElem hnodup] using hc

private theorem weightedDegreeLE_toBivPoly_bivOfList {F : Type*} [Field F] [DecidableEq F]
    {d D : ℕ} {cols : List (ℕ × ℕ)} (hnodup : cols.Nodup)
    (hsub : ∀ m ∈ cols, m.1 + d * m.2 ≤ D) (u : Fin cols.length → F) :
    Sudan.WeightedDegreeLE d D (toBivPoly (bivOfList cols u)) := fun a b hab => by
  rw [toBivPoly_bivOfList_eq_bivariateOf hnodup, Sudan.coeff_coeff_bivariateOf] at hab
  exact hsub (a, b) (List.mem_toFinset.mp (ite_ne_right_iff.mp hab).1)

private theorem natDegree_toBivPoly_bivOfList_le {F : Type*} [Field F] [DecidableEq F]
    {j : ℕ} {cols : List (ℕ × ℕ)} (hnodup : cols.Nodup) (hj : ∀ m ∈ cols, m.2 ≤ j)
    (u : Fin cols.length → F) : (toBivPoly (bivOfList cols u)).natDegree ≤ j := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
  ext a
  rw [toBivPoly_bivOfList_eq_bivariateOf hnodup, Sudan.coeff_coeff_bivariateOf,
    Polynomial.coeff_zero]
  exact ite_eq_right fun hm => not_le.mpr hb (hj (a, b) (List.mem_toFinset.mp hm))

private noncomputable def bivSupport {R : Type*} [Semiring R] (Q : R[X][Y]) : Finset (ℕ × ℕ) :=
  open scoped Classical in
  Q.support.biUnion fun b => (Q.coeff b).support.image (·, b)

private theorem mem_bivSupport {R : Type*} [Semiring R] {Q : R[X][Y]} {m : ℕ × ℕ} :
    m ∈ bivSupport Q ↔ (Q.coeff m.2).coeff m.1 ≠ 0 := by
  classical
  simp only [bivSupport, Finset.mem_biUnion, Finset.mem_image, Polynomial.mem_support_iff]
  exact ⟨fun ⟨_, _, _, ha, h⟩ => h ▸ ha,
    fun h => ⟨m.2, fun h0 => h (by simp [h0]), m.1, h, rfl⟩⟩

private noncomputable def evalBivLinear {R : Type*} [Semiring R] (row : ℕ × ℕ → R)
    (Q : R[X][Y]) : R :=
  ∑ m ∈ bivSupport Q, (Q.coeff m.2).coeff m.1 * row m

private theorem evalBivLinear_eq_sum_of_support_subset {F : Type*} [Field F]
    (row : ℕ × ℕ → F) {Q : F[X][Y]} {M : Finset (ℕ × ℕ)}
    (hsupp : ∀ a b, (Q.coeff b).coeff a ≠ 0 → (a, b) ∈ M) :
    evalBivLinear row Q = ∑ m ∈ M, (Q.coeff m.2).coeff m.1 * row m :=
  Finset.sum_subset (fun m hm => hsupp m.1 m.2 (mem_bivSupport.mp hm)) fun m _ hm => by
    simp [not_not.mp (mt mem_bivSupport.mpr hm)]

private theorem evalBivLinear_bivariateOf {F : Type*} [Field F] (M : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → F) (row : ℕ × ℕ → F) :
    evalBivLinear row (Sudan.bivariateOf M c) = ∑ m ∈ M, c m * row m := by
  rw [evalBivLinear_eq_sum_of_support_subset row (M := M) fun a b hnz =>
    (ite_ne_right_iff.mp (Sudan.coeff_coeff_bivariateOf M c a b ▸ hnz)).1]
  exact Finset.sum_congr rfl fun m hm => by simp [hm]

private theorem evalBivLinear_bivOfList {F : Type*} [Field F] [DecidableEq F]
    {cols : List (ℕ × ℕ)} (hnodup : cols.Nodup) (u : Fin cols.length → F) (row : ℕ × ℕ → F) :
    evalBivLinear row (toBivPoly (bivOfList cols u)) =
      ∑ col : Fin cols.length, u col * row cols[col] := by
  rw [toBivPoly_bivOfList_eq_bivariateOf hnodup, evalBivLinear_bivariateOf]
  exact sum_toFinset_coeffsOfList hnodup u fun m c => c * row m

private theorem evalBivLinear_evalEval {F : Type*} [Field F] (x y : F) (Q : F[X][Y]) :
    evalBivLinear (fun ab => x ^ ab.1 * y ^ ab.2) Q = Q.evalEval x y := by
  conv_rhs =>
    rw [Sudan.eq_bivariateOf (Q := Q) (M := bivSupport Q) (fun a b hab => mem_bivSupport.mpr hab),
      Sudan.evalEval_bivariateOf]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem evalBivLinear_shift {F : Type*} [Field F] (x y : F) (r s : ℕ) (Q : F[X][Y]) :
    evalBivLinear (fun ab =>
        (Nat.choose ab.1 r : F) * (Nat.choose ab.2 s : F) * x ^ (ab.1 - r) * y ^ (ab.2 - s)) Q =
      ((Polynomial.Bivariate.shift x y Q).coeff s).coeff r :=
  (GuruswamiSudan.coeff_coeff_shift_bivariateOf (bivSupport Q) _ x y r s).symm.trans <|
    congrArg (fun P => ((Polynomial.Bivariate.shift x y P).coeff s).coeff r)
      (Sudan.eq_bivariateOf (M := bivSupport Q) fun _ _ h => mem_bivSupport.mpr h).symm

private def searchLimit (d D : ℕ) : ℕ :=
  D / d

private theorem natDegree_le_searchLimit {F : Type*} [Field F] {d D : ℕ} (hd : 1 ≤ d)
    {Q : F[X][Y]} (hQ : Sudan.WeightedDegreeLE d D Q) : Q.natDegree ≤ searchLimit d D :=
  (Nat.le_div_iff_mul_le hd).mpr hQ.natDegree_mul_le

private def kernelBivUpTo {F : Type*} [Field F] [DecidableEq F]
    (rows : List (ℕ × ℕ → F)) (d D j : ℕ) : List (List F) :=
  let cols := monomialsUpToList d D j
  let A : Matrix (Fin rows.length) (Fin cols.length) F := fun i col => rows[i] cols[col]
  bivOfList cols (kernelVec A)

private def minDegBivCompute {F : Type*} [Field F] [DecidableEq F]
    (rows : List (ℕ × ℕ → F)) (d D : ℕ) : List (List F) :=
  ((List.range (searchLimit d D + 1)).map (kernelBivUpTo rows d D)).find?
    (fun Q => !(trimBivRows Q).isEmpty) |>.getD []

private theorem kernelBivUpTo_ne_zero_of_exists {F : Type*} [Field F] [DecidableEq F]
    (rows : List (ℕ × ℕ → F)) {d D : ℕ} {Q₀ : F[X][Y]} (hQ₀0 : Q₀ ≠ 0)
    (hQ₀wd : Sudan.WeightedDegreeLE d D Q₀) (hd : 1 ≤ d)
    (hQ₀L : ∀ row ∈ rows, evalBivLinear row Q₀ = 0) {j : ℕ} (hj : Q₀.natDegree ≤ j) :
    toBivPoly (kernelBivUpTo rows d D j) ≠ 0 := by
  set cols := monomialsUpToList d D j
  have hnodup := nodup_monomialsUpToList d D j
  have hsupp_cols : ∀ a b, (Q₀.coeff b).coeff a ≠ 0 → (a, b) ∈ cols := fun a b hab =>
    mem_monomialsUpToList.mpr (Finset.mem_filter.mpr
      ⟨Sudan.mem_monomials.mpr ⟨Nat.le_trans (Nat.le_add_right a _) (hQ₀wd a b hab),
          Nat.le_trans (Nat.le_mul_of_pos_left b hd)
            (Nat.le_trans (Nat.le_add_left _ a) (hQ₀wd a b hab)),
          hQ₀wd a b hab⟩,
        (Polynomial.le_natDegree_of_ne_zero fun h => hab (by simp [h])).trans hj⟩)
  rw [kernelBivUpTo, toBivPoly_bivOfList_ne_zero_iff hnodup]
  refine kernelVec_ne_zero _ ⟨fun col => (Q₀.coeff cols[col].2).coeff cols[col].1, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr hQ₀0
    obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
    have ha' := Polynomial.mem_support_iff.mp ha
    obtain ⟨col, hlt, heq⟩ := List.getElem_of_mem (hsupp_cols a b ha')
    intro h0
    exact ha' (by simpa [heq] using congrFun h0 ⟨col, hlt⟩)
  · funext i
    have hQeq : toBivPoly (bivOfList cols
        (fun col => (Q₀.coeff cols[col].2).coeff cols[col].1)) = Q₀ := by
      rw [toBivPoly_bivOfList_eq_bivariateOf hnodup]
      refine (Sudan.bivariateOf_congr fun m hm => ?_).trans
        (Sudan.eq_bivariateOf fun a b hab => List.mem_toFinset.mpr (hsupp_cols a b hab)).symm
      simp only [coeffsOfList, List.mem_toFinset.mp hm, ↓reduceDIte, Fin.getElem_fin]
      rw [List.getElem_idxOf]
    have hl := hQ₀L rows[i] (List.getElem_mem _)
    rw [← hQeq, evalBivLinear_bivOfList hnodup] at hl
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_comm] using hl

private theorem minDegBivCompute_spec {F : Type*} [Field F] [DecidableEq F]
    (rows : List (ℕ × ℕ → F)) (d D : ℕ) :
    Sudan.WeightedDegreeLE d D (toBivPoly (minDegBivCompute rows d D)) ∧
      (∀ row ∈ rows, evalBivLinear row (toBivPoly (minDegBivCompute rows d D)) = 0) ∧
      (∀ Q₀ : F[X][Y], Q₀ ≠ 0 → Sudan.WeightedDegreeLE d D Q₀ → 1 ≤ d →
        (∀ row ∈ rows, evalBivLinear row Q₀ = 0) →
        toBivPoly (minDegBivCompute rows d D) ≠ 0 ∧
          (toBivPoly (minDegBivCompute rows d D)).natDegree ≤ Q₀.natDegree) := by
  unfold minDegBivCompute
  cases hfind : ((List.range (searchLimit d D + 1)).map (kernelBivUpTo rows d D)).find?
      (fun Q => !(trimBivRows Q).isEmpty) with
  | none =>
    refine ⟨by simp, fun row _ => by simp [evalBivLinear, bivSupport],
      fun Q₀ hQ₀0 hQ₀wd hd hQ₀L => False.elim ?_⟩
    have hmem : kernelBivUpTo rows d D Q₀.natDegree ∈
        (List.range (searchLimit d D + 1)).map (kernelBivUpTo rows d D) :=
      List.mem_map.mpr
        ⟨Q₀.natDegree, List.mem_range.mpr (Nat.lt_succ_of_le (natDegree_le_searchLimit hd hQ₀wd)),
          rfl⟩
    have hf : trimBivRows (kernelBivUpTo rows d D Q₀.natDegree) = [] := by
      simpa using List.find?_eq_none.mp hfind _ hmem
    exact kernelBivUpTo_ne_zero_of_exists rows hQ₀0 hQ₀wd hd hQ₀L le_rfl
      ((trimBivRows_eq_nil_iff _).mp hf)
  | some Q =>
    obtain ⟨hjp, j, _, rfl, hjmin⟩ := List.find?_eq_some_iff_getElem.mp hfind
    simp only [List.getElem_map, List.getElem_range] at hjmin ⊢
    simp only [Option.getD_some]
    refine ⟨weightedDegreeLE_toBivPoly_bivOfList (nodup_monomialsUpToList d D j)
        (fun m hm => (Sudan.mem_monomials.mp
          (Finset.mem_filter.mp (mem_monomialsUpToList.mp hm)).1).2.2) _,
      fun row hrow => ?_, fun Q₀ hQ₀0 hQ₀wd hd hQ₀L => ?_⟩
    · obtain ⟨i, hilt, rfl⟩ := List.getElem_of_mem hrow
      rw [kernelBivUpTo, evalBivLinear_bivOfList (nodup_monomialsUpToList d D j)]
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_comm, Fin.getElem_fin] using
        congrFun (mulVec_kernelVec (fun r (col : Fin (monomialsUpToList d D j).length) =>
          rows[r] (monomialsUpToList d D j)[col])) ⟨i, hilt⟩
    · have hjle : j ≤ Q₀.natDegree := Nat.le_of_not_lt fun hlt =>
        kernelBivUpTo_ne_zero_of_exists rows hQ₀0 hQ₀wd hd hQ₀L le_rfl
          ((trimBivRows_eq_nil_iff _).mp (by simpa [List.isEmpty_iff] using hjmin Q₀.natDegree hlt))
      refine ⟨mt (trimBivRows_eq_nil_iff _).mpr (by simpa [List.isEmpty_iff] using hjp),
        (natDegree_toBivPoly_bivOfList_le (nodup_monomialsUpToList d D j) (fun m hm =>
          (Finset.mem_filter.mp (mem_monomialsUpToList.mp hm)).2) _).trans hjle⟩

end Interpolation

/-! ### Part 4: Computable Sudan and Guruswami–Sudan interpolants and list decoders -/

section Decoders

private def sudanRows {F : Type*} [Field F] {n : ℕ} (α w : Fin n → F) :
    List (ℕ × ℕ → F) :=
  (List.finRange n).map fun i ab => α i ^ ab.1 * w i ^ ab.2

private theorem forall_mem_sudanRows_iff {F : Type*} [Field F] {n : ℕ}
    (α w : Fin n → F) (Q : F[X][Y]) :
    (∀ row ∈ sudanRows α w, evalBivLinear row Q = 0) ↔ ∀ i, Q.evalEval (α i) (w i) = 0 := by
  simp [sudanRows, evalBivLinear_evalEval]

/-- **Computable least-`Y`-degree Sudan bivariate interpolant** on `List (List F)` via
`Cslib.LinearAlgebra.kernelVec`. -/
def Sudan.interpolantCompute {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α w : Fin n → F) (d D : ℕ) : List (List F) :=
  minDegBivCompute (sudanRows α w) d D

/-- `Sudan.interpolantCompute` always has `(1, d)`-weighted degree at most `D`. -/
theorem Sudan.weightedDegreeLE_toBivPoly_interpolantCompute {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α w : Fin n → F) (d D : ℕ) :
    Sudan.WeightedDegreeLE d D (toBivPoly (Sudan.interpolantCompute α w d D)) :=
  (minDegBivCompute_spec (sudanRows α w) d D).1

/-- `Sudan.interpolantCompute` always vanishes at every point `(α i, w i)`. -/
theorem Sudan.evalEval_toBivPoly_interpolantCompute {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α w : Fin n → F) (d D : ℕ) (i : Fin n) :
    (toBivPoly (Sudan.interpolantCompute α w d D)).evalEval (α i) (w i) = 0 :=
  (forall_mem_sudanRows_iff α w _).mp (minDegBivCompute_spec (sudanRows α w) d D).2.1 i

private theorem Sudan.isInterpolant_of_exists {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {α w : Fin n → F} {d D : ℕ} (hd : 1 ≤ d)
    (hex : ∃ Q₀ : F[X][Y], Sudan.IsInterpolant α w d D Q₀) :
    Sudan.IsInterpolant α w d D (toBivPoly (Sudan.interpolantCompute α w d D)) :=
  let ⟨Q₀, hQ₀⟩ := hex
  ⟨((minDegBivCompute_spec (sudanRows α w) d D).2.2 Q₀ hQ₀.ne_zero hQ₀.weightedDegree_le hd
      ((forall_mem_sudanRows_iff α w Q₀).mpr hQ₀.evalEval_eq_zero)).1,
    Sudan.weightedDegreeLE_toBivPoly_interpolantCompute α w d D,
    Sudan.evalEval_toBivPoly_interpolantCompute α w d D⟩

/-- **Correctness of `Sudan.interpolantCompute`**: for `d ≥ 1` and `n < #(Sudan.monomials d D)`,
`toBivPoly (Sudan.interpolantCompute α w d D)` is a Sudan interpolant (`Sudan.IsInterpolant`). -/
theorem Sudan.isInterpolant_toBivPoly_interpolantCompute {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α w : Fin n → F) {d D : ℕ} (hd : 1 ≤ d)
    (hn : n < #(Sudan.monomials d D)) :
    Sudan.IsInterpolant α w d D (toBivPoly (Sudan.interpolantCompute α w d D)) :=
  Sudan.isInterpolant_of_exists hd
    (Sudan.exists_isInterpolant α w (by simpa only [Fintype.card_fin] using hn))

/-- **Least `Y`-degree minimality of `Sudan.interpolantCompute`** among all Sudan interpolants. -/
theorem Sudan.natDegree_toBivPoly_interpolantCompute_le {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α w : Fin n → F) {d D : ℕ} (hd : 1 ≤ d) {Q : F[X][Y]}
    (hQ : Sudan.IsInterpolant α w d D Q) :
    (toBivPoly (Sudan.interpolantCompute α w d D)).natDegree ≤ Q.natDegree :=
  ((minDegBivCompute_spec (sudanRows α w) d D).2.2 Q hQ.ne_zero hQ.weightedDegree_le hd
    ((forall_mem_sudanRows_iff α w Q).mpr hQ.evalEval_eq_zero)).2

private def multPairsList (m : ℕ) : List (ℕ × ℕ) :=
  ((List.range m).flatMap fun r => (List.range m).map fun s => (r, s)).filter fun rs =>
    decide (rs.1 + rs.2 < m)

private theorem mem_multPairsList {m : ℕ} {rs : ℕ × ℕ} :
    rs ∈ multPairsList m ↔ rs ∈ GuruswamiSudan.multPairs m := by
  simp only [multPairsList, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, GuruswamiSudan.mem_multPairs]
  exact ⟨fun ⟨_, hlt⟩ => hlt, fun hlt => ⟨⟨rs.1, by omega, rs.2, by omega, Prod.mk.eta⟩, hlt⟩⟩

private def gsRows {F : Type*} [Field F] {n : ℕ} (m : ℕ) (α w : Fin n → F) :
    List (ℕ × ℕ → F) :=
  (List.finRange n).flatMap fun i =>
    (multPairsList m).map fun rs ab =>
      (Nat.choose ab.1 rs.1 : F) * (Nat.choose ab.2 rs.2 : F) *
        α i ^ (ab.1 - rs.1) * w i ^ (ab.2 - rs.2)

private theorem forall_mem_gsRows_iff {F : Type*} [Field F] {n : ℕ}
    (m : ℕ) (α w : Fin n → F) (Q : F[X][Y]) :
    (∀ row ∈ gsRows m α w, evalBivLinear row Q = 0) ↔
      ∀ i, Polynomial.Bivariate.VanishesToOrder m (α i) (w i) Q := by
  simp [gsRows, evalBivLinear_shift, mem_multPairsList, GuruswamiSudan.mem_multPairs,
    Polynomial.Bivariate.VanishesToOrder]

/-- **Computable least-`Y`-degree multiplicity-`m` Guruswami–Sudan bivariate interpolant** on
`List (List F)` via `Cslib.LinearAlgebra.kernelVec`. -/
def GuruswamiSudan.interpolantCompute {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α w : Fin n → F) (m d D : ℕ) : List (List F) :=
  minDegBivCompute (gsRows m α w) d D

/-- `GuruswamiSudan.interpolantCompute` always has `(1, d)`-weighted degree at most `D`. -/
theorem GuruswamiSudan.weightedDegreeLE_toBivPoly_interpolantCompute
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (α w : Fin n → F) (m d D : ℕ) :
    Sudan.WeightedDegreeLE d D (toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)) :=
  (minDegBivCompute_spec (gsRows m α w) d D).1

/-- `GuruswamiSudan.interpolantCompute` always vanishes to order at least `m` at every point
`(α i, w i)`. -/
theorem GuruswamiSudan.vanishes_toBivPoly_interpolantCompute
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (α w : Fin n → F) (m d D : ℕ) (i : Fin n) :
    Polynomial.Bivariate.VanishesToOrder m (α i) (w i)
      (toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)) :=
  (forall_mem_gsRows_iff m α w _).mp (minDegBivCompute_spec (gsRows m α w) d D).2.1 i

private theorem GuruswamiSudan.isInterpolant_of_exists {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {α w : Fin n → F} {m d D : ℕ} (hd : 1 ≤ d)
    (hex : ∃ Q₀ : F[X][Y], GuruswamiSudan.IsInterpolant α w m d D Q₀) :
    GuruswamiSudan.IsInterpolant α w m d D
      (toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)) :=
  let ⟨Q₀, hQ₀⟩ := hex
  ⟨((minDegBivCompute_spec (gsRows m α w) d D).2.2 Q₀ hQ₀.ne_zero hQ₀.weightedDegree_le hd
      ((forall_mem_gsRows_iff m α w Q₀).mpr hQ₀.vanishes)).1,
    GuruswamiSudan.weightedDegreeLE_toBivPoly_interpolantCompute α w m d D,
    GuruswamiSudan.vanishes_toBivPoly_interpolantCompute α w m d D⟩

/-- **Correctness of `GuruswamiSudan.interpolantCompute`**: for `d ≥ 1` and
`n * (m * (m + 1) / 2) < #(Sudan.monomials d D)`,
`toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)` satisfies
`GuruswamiSudan.IsInterpolant α w m d D`. -/
theorem GuruswamiSudan.isInterpolant_toBivPoly_interpolantCompute
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (α w : Fin n → F) {m d D : ℕ} (hd : 1 ≤ d)
    (hn : n * (m * (m + 1) / 2) < #(Sudan.monomials d D)) :
    GuruswamiSudan.IsInterpolant α w m d D
      (toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)) :=
  GuruswamiSudan.isInterpolant_of_exists hd
    (GuruswamiSudan.exists_isInterpolant α w (by simpa only [Fintype.card_fin] using hn))

/-- **Least `Y`-degree minimality of `GuruswamiSudan.interpolantCompute`** among all
multiplicity-`m` Guruswami–Sudan interpolants. -/
theorem GuruswamiSudan.natDegree_toBivPoly_interpolantCompute_le
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (α w : Fin n → F) {m d D : ℕ} (hd : 1 ≤ d)
    {Q : F[X][Y]} (hQ : GuruswamiSudan.IsInterpolant α w m d D Q) :
    (toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)).natDegree ≤ Q.natDegree :=
  ((minDegBivCompute_spec (gsRows m α w) d D).2.2 Q hQ.ne_zero hQ.weightedDegree_le hd
    ((forall_mem_gsRows_iff m α w Q).mpr hQ.vanishes)).2

private def countAgreeCoeffList {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α w : Fin n → F) (cs : List F) : ℕ :=
  (List.finRange n).countP fun i => decide (evalCoeffList (α i) cs = w i)

private theorem countAgreeCoeffList_eq {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α w : Fin n → F) (cs : List F) :
    countAgreeCoeffList α w cs = #{i : Fin n | (ofCoeffList cs).eval (α i) = w i} := by
  rw [countAgreeCoeffList, List.countP_eq_length_filter]
  have hfin : ((List.finRange n).filter fun i => decide (evalCoeffList (α i) cs = w i)).toFinset =
      ({i : Fin n | (ofCoeffList cs).eval (α i) = w i} : Finset (Fin n)) := by
    ext i
    simp [eval_ofCoeffList]
  rw [← hfin, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

private theorem length_fst_of_mem_rrLevelsCompute {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} {Q : List (List F)} {k : ℕ} {p : List F × List (List F)}
    (hp : p ∈ rrLevelsCompute enumF Q k) : p.1.length = k := by
  unfold rrLevelsCompute at hp
  dsimp only at hp
  split_ifs at hp with h0
  · simp at hp
  · induction k generalizing p with
    | zero =>
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hp
      simp [hp]
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hp
      obtain ⟨q, hq, hqm⟩ := List.mem_flatMap.mp hp
      obtain ⟨β, _, rfl⟩ := List.mem_map.mp hqm
      simp [ih hq]

private theorem length_of_mem_rrRootsCompute {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} {Q : List (List F)} {k : ℕ} {cs : List F}
    (hcs : cs ∈ RothRuckenstein.rrRootsCompute enumF Q k) : cs.length = k := by
  simp only [RothRuckenstein.rrRootsCompute, List.mem_map, List.mem_filter] at hcs
  obtain ⟨_, ⟨hp, _⟩, rfl⟩ := hcs
  exact length_fst_of_mem_rrLevelsCompute hp

private def decodeCoeffsOfBiv {F : Type*} [Field F] [DecidableEq F]
    (enumF : List F) (Q : List (List F)) (k : ℕ) (pred : List F → Bool) : List (List F) :=
  ((RothRuckenstein.rrRootsCompute enumF Q k).filter pred).map CoeffList.trim

private theorem decodeCoeffsOfBiv_spec {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} {Q : List (List F)} {k : ℕ} {pred : List F → Bool}
    {c : List F} (hc : c ∈ decodeCoeffsOfBiv enumF Q k pred) (P_agree : F[X] → Prop)
    (hpred : ∀ cs, pred cs = true ↔ P_agree (ofCoeffList cs)) :
    CoeffList.IsTrimmed c ∧ c.length ≤ k ∧ (ofCoeffList c).degree < k ∧
      P_agree (ofCoeffList c) := by
  simp only [decodeCoeffsOfBiv, List.mem_map, List.mem_filter] at hc
  obtain ⟨cs, ⟨hmem, hp⟩, rfl⟩ := hc
  have hlen := length_of_mem_rrRootsCompute hmem
  exact ⟨isTrimmed_trim cs, (length_trim_le cs).trans_eq hlen,
    ofCoeffList_trim cs ▸ (degree_ofCoeffList_lt cs).trans_le (by exact_mod_cast hlen.le),
    ofCoeffList_trim cs ▸ (hpred cs).mp hp⟩

private theorem decodeCoeffsOfBiv_eq_nil_of_toBivPoly_eq_zero {F : Type*} [Field F] [DecidableEq F]
    (enumF : List F) {Q : List (List F)} (hQ : toBivPoly Q = 0) (k : ℕ) (pred : List F → Bool) :
    decodeCoeffsOfBiv enumF Q k pred = [] := by
  have hlev : rrLevelsCompute enumF Q k = [] := by
    simp [rrLevelsCompute, (trimBivRows_eq_nil_iff Q).mpr hQ]
  simp [decodeCoeffsOfBiv, RothRuckenstein.rrRootsCompute, hlev]

private theorem ofCoeffList_coeffsBelow_of_degree_lt {F : Type*} [Semiring F]
    {P : F[X]} {k : ℕ} (hdeg : P.degree < k) : ofCoeffList (P.coeffsBelow k) = P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [Polynomial.coeffsBelow]
    · exact ofCoeffList_coeffsBelow (by simpa using hk0)
  · rw [Polynomial.degree_eq_natDegree hP0] at hdeg
    exact ofCoeffList_coeffsBelow (WithBot.coe_lt_coe.mp hdeg)

private theorem length_le_of_isTrimmed_of_degree_lt {F : Type*} [Semiring F]
    {c : List F} (hc : CoeffList.IsTrimmed c) {k : ℕ} (hdeg : (ofCoeffList c).degree < k) :
    c.length ≤ k := by
  classical
  exact hc.trim_eq ▸ CoeffList.length_trim_le_of_coeff_eq_zero fun _ hm =>
    Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le (WithBot.coe_le_coe.mpr hm))

private theorem length_decodeCoeffsOfBiv_mul_le {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} (hnodup : enumF.Nodup) (Q : List (List F)) (d D k : ℕ)
    (hQ : Sudan.WeightedDegreeLE d D (toBivPoly Q)) (pred : List F → Bool) :
    (decodeCoeffsOfBiv enumF Q k pred).length * d ≤ D := by
  have hlen : (decodeCoeffsOfBiv enumF Q k pred).length ≤ (toBivPoly Q).natDegree := by
    calc (decodeCoeffsOfBiv enumF Q k pred).length
        = ((RothRuckenstein.rrRootsCompute enumF Q k).filter pred).length := List.length_map _
      _ ≤ (RothRuckenstein.rrRootsCompute enumF Q k).length := List.length_filter_le _ _
      _ ≤ (toBivPoly Q).natDegree := by
          rw [RothRuckenstein.rrRootsCompute_eq_rrRoots]
          exact RothRuckenstein.length_rrRoots_le hnodup _ k
  exact (Nat.mul_le_mul_right d hlen).trans hQ.natDegree_mul_le

private theorem mem_map_ofCoeffList_decodeCoeffsOfBiv {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF) {Q : List (List F)} (hQ0 : toBivPoly Q ≠ 0)
    (k : ℕ) {pred : List F → Bool} {P_agree : F[X] → Prop}
    (hpred : ∀ cs, pred cs = true ↔ P_agree (ofCoeffList cs)) {P : F[X]} :
    P ∈ (decodeCoeffsOfBiv enumF Q k pred).map ofCoeffList ↔
      P.degree < k ∧ (toBivPoly Q).eval P = 0 ∧ P_agree P := by
  constructor
  · intro hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨_, _, hdeg, hp⟩ := decodeCoeffsOfBiv_spec hc P_agree hpred
    refine ⟨hdeg, ?_, hp⟩
    simp only [decodeCoeffsOfBiv, List.mem_map, List.mem_filter,
      RothRuckenstein.rrRootsCompute_eq_rrRoots] at hc
    obtain ⟨cs, ⟨hrr, _⟩, rfl⟩ := hc
    rw [ofCoeffList_trim, ← polyOfCoeffs_eq_ofCoeffList]
    exact ((RothRuckenstein.mem_rrRoots_iff hfull hQ0 k cs).mp hrr).2
  · rintro ⟨hdeg, heval, hp⟩
    have hcb := ofCoeffList_coeffsBelow_of_degree_lt hdeg
    refine List.mem_map.mpr ⟨CoeffList.trim (P.coeffsBelow k), ?_, by rw [ofCoeffList_trim, hcb]⟩
    simp only [decodeCoeffsOfBiv, List.mem_map, List.mem_filter,
      RothRuckenstein.rrRootsCompute_eq_rrRoots]
    exact ⟨P.coeffsBelow k,
      ⟨(RothRuckenstein.mem_rrRoots_iff hfull hQ0 k _).mpr
        ⟨P.length_coeffsBelow k, by rwa [polyOfCoeffs_eq_ofCoeffList, hcb]⟩,
      (hpred _).mpr (by rwa [hcb])⟩, rfl⟩

private theorem toFinset_map_decodeCoeffsOfBiv_eq {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF) {Q : List (List F)} {k : ℕ}
    {pred : List F → Bool} (P_agree : F[X] → Prop) {S : Finset F[X]}
    (hpred : ∀ cs, pred cs = true ↔ P_agree (ofCoeffList cs))
    (hcase : (toBivPoly Q ≠ 0 ∧ (∀ P : F[X], P.degree < k → P_agree P → (toBivPoly Q).eval P = 0) ∧
        ∀ P : F[X], P ∈ S ↔ P.degree < k ∧ P_agree P) ∨
      (toBivPoly Q = 0 ∧ S = ∅)) :
    ((decodeCoeffsOfBiv enumF Q k pred).map ofCoeffList).toFinset = S := by
  rcases hcase with ⟨hQ0, hroot, hS⟩ | ⟨hQ0, hS⟩
  · ext P
    rw [List.mem_toFinset, mem_map_ofCoeffList_decodeCoeffsOfBiv hfull hQ0 k hpred, hS]
    exact ⟨fun ⟨hd, _, hp⟩ => ⟨hd, hp⟩, fun ⟨hd, hp⟩ => ⟨hd, hroot P hd hp, hp⟩⟩
  · rw [decodeCoeffsOfBiv_eq_nil_of_toBivPoly_eq_zero _ hQ0, hS]
    rfl

private theorem mem_trimmed_list_iff {F : Type*} [Field F] [DecidableEq F]
    {L : List (List F)} {S : Finset F[X]} {k : ℕ} {P_cond : F[X] → Prop}
    (htrim : ∀ c ∈ L, CoeffList.IsTrimmed c) (hfin : (L.map ofCoeffList).toFinset = S)
    (hS : ∀ P, P ∈ S ↔ P.degree < k ∧ P_cond P) (c : List F) :
    c ∈ L ↔ CoeffList.IsTrimmed c ∧ c.length ≤ k ∧ P_cond (ofCoeffList c) := by
  constructor
  · intro hc
    have ⟨hdeg, hp⟩ := (hS _).mp (hfin ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))
    exact ⟨htrim c hc, length_le_of_isTrimmed_of_degree_lt (htrim c hc) hdeg, hp⟩
  · rintro ⟨ht, hlen, hp⟩
    have hmem := List.mem_toFinset.mp (hfin.symm ▸ (hS _).mpr
      ⟨(degree_ofCoeffList_lt c).trans_le (by exact_mod_cast hlen), hp⟩)
    obtain ⟨c', hc', heq⟩ := List.mem_map.mp hmem
    rwa [ht.eq_of_ofCoeffList_eq (htrim c' hc') heq.symm]

private theorem mem_map_evalCoeffList_of_exists_mem {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {α : Fin n → F} {L : List (List F)} {S : Finset F[X]} {c : Fin n → F}
    (hfin : (L.map ofCoeffList).toFinset = S)
    (hex : ∃ P ∈ S, (fun i => P.eval (α i)) = c) :
    c ∈ L.map fun cs i => evalCoeffList (α i) cs := by
  obtain ⟨P, hP, rfl⟩ := hex
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hfin ▸ hP))
  exact List.mem_map.mpr ⟨cs, hcs, funext fun i => (eval_ofCoeffList (α i) cs).symm⟩

/-- **Computable Sudan list decoder** returning canonical trimmed univariate coefficient lists
(`List F`) of length at most `k` that filter for agreement with `w` at strictly more than `D`
positions (matching all such polynomials `P` of degree `< k` under the interpolation
hypotheses). -/
def sudanDecodeCoeffs {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (enumF : List F) (α w : Fin n → F) (k D : ℕ) : List (List F) :=
  decodeCoeffsOfBiv enumF (Sudan.interpolantCompute α w (k - 1) D) k
    fun cs => decide (D < countAgreeCoeffList α w cs)

/-- **Computable Sudan list decoder** returning evaluated Reed–Solomon codewords `Fin n → F`. -/
@[expose] def sudanDecodeEval {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (enumF : List F) (α w : Fin n → F) (k D : ℕ) : List (Fin n → F) :=
  (sudanDecodeCoeffs enumF α w k D).map fun cs i => evalCoeffList (α i) cs

/-- **Soundness of `sudanDecodeCoeffs`**: every returned coefficient list is trimmed, has length at
most `k`, represents a polynomial of degree `< k`, and agrees with `w` at strictly more than `D`
evaluation points. -/
theorem sudanDecodeCoeffs_spec {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} {α w : Fin n → F} {k D : ℕ} {c : List F}
    (hc : c ∈ sudanDecodeCoeffs enumF α w k D) :
    CoeffList.IsTrimmed c ∧ c.length ≤ k ∧ (ofCoeffList c).degree < k ∧
      D < #{i : Fin n | (ofCoeffList c).eval (α i) = w i} :=
  decodeCoeffsOfBiv_spec hc (fun P => D < #{i | P.eval (α i) = w i})
    fun cs => by simp [countAgreeCoeffList_eq]

/-- **List-size bound for `sudanDecodeCoeffs`**: when `enumF` has no duplicates, the number of
returned coefficient lists times `k - 1` is at most `D`. -/
theorem length_sudanDecodeCoeffs_mul_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hnodup : enumF.Nodup) (α w : Fin n → F) (k D : ℕ) :
    (sudanDecodeCoeffs enumF α w k D).length * (k - 1) ≤ D :=
  length_decodeCoeffsOfBiv_mul_le hnodup _ (k - 1) D k
    (Sudan.weightedDegreeLE_toBivPoly_interpolantCompute α w (k - 1) D) _

/-- **Exact refinement of `Cslib.Code.sudan`**: for `k ≥ 2`, mapping `Polynomial.ofCoeffList`
over `sudanDecodeCoeffs` gives the exact same polynomial `Finset` as `Cslib.Code.sudan`. -/
theorem toFinset_map_sudanDecodeCoeffs_eq_sudan {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k D : ℕ} (hk : 2 ≤ k) :
    ((sudanDecodeCoeffs enumF α w k D).map ofCoeffList).toFinset = Cslib.Code.sudan α w k D := by
  have hd : 1 ≤ k - 1 := by omega
  have hlin : ∀ (M : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (i : Fin n),
      (Sudan.bivariateOf M c).evalEval (α i) (w i) = ∑ m ∈ M, c m * (α i ^ m.1 * w i ^ m.2) :=
    fun M c i => (Sudan.evalEval_bivariateOf M c (α i) (w i)).trans
      (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _)
  refine toFinset_map_decodeCoeffsOfBiv_eq hfull (fun P => D < #{i | P.eval (α i) = w i})
    (fun cs => by simp [countAgreeCoeffList_eq]) ?_
  by_cases hex : ∃ Q₀ : F[X][Y], Sudan.IsInterpolant α w (k - 1) D Q₀
  · have hQ_comp := Sudan.isInterpolant_of_exists hd hex
    obtain ⟨Q₀, hQ₀⟩ := hex
    obtain ⟨h0, hwd, hev⟩ := Sudan.minDegPoly_spec _ (fun i Q => Q.evalEval (α i) (w i)) hlin hd
      ⟨Q₀, hQ₀.ne_zero, hQ₀.weightedDegree_le, hQ₀.evalEval_eq_zero⟩
    have hQ_spec : Sudan.IsInterpolant α w (k - 1) D (Sudan.interpolant α w (k - 1) D) :=
      ⟨h0, hwd, hev⟩
    refine Or.inl ⟨hQ_comp.ne_zero,
      fun P hdeg hagree => hQ_comp.eval_eq_zero hα (Polynomial.natDegree_le_pred_of_degree_lt hdeg)
        hagree, fun P => ?_⟩
    simp only [Cslib.Code.sudan, Finset.mem_filter, Multiset.mem_toFinset]
    exact ⟨fun ⟨_, hdeg, hagree⟩ => ⟨hdeg, hagree⟩, fun ⟨hdeg, hagree⟩ =>
      ⟨hQ_spec.mem_roots hα (Polynomial.natDegree_le_pred_of_degree_lt hdeg) hagree, hdeg, hagree⟩⟩
  · refine Or.inr ⟨by_contra fun hne => hex ⟨_, hne,
        Sudan.weightedDegreeLE_toBivPoly_interpolantCompute α w (k - 1) D,
        Sudan.evalEval_toBivPoly_interpolantCompute α w (k - 1) D⟩, ?_⟩
    have hQ_spec0 : Sudan.interpolant α w (k - 1) D = 0 := by_contra fun hne =>
      hex ⟨_, hne, Sudan.weightedDegreeLE_interpolant α w (k - 1) D,
        Sudan.apply_minDegPoly_eq_zero _ (fun i Q => Q.evalEval (α i) (w i)) hlin (k - 1) D⟩
    simp [Cslib.Code.sudan, hQ_spec0]

/-- **Closed-form completeness and soundness of `sudanDecodeCoeffs`** under
`2 * (k - 1) * n < (D + 1) * (D + 2)`: a coefficient list `c` is returned if and only if it is
trimmed, has length at most `k`, and agrees with `w` at strictly more than `D` positions. -/
theorem mem_sudanDecodeCoeffs_iff_of_lt {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k D : ℕ} (hk : 2 ≤ k)
    (hlt : 2 * (k - 1) * n < (D + 1) * (D + 2)) (c : List F) :
    c ∈ sudanDecodeCoeffs enumF α w k D ↔
      CoeffList.IsTrimmed c ∧ c.length ≤ k ∧
        D < #{i : Fin n | (ofCoeffList c).eval (α i) = w i} :=
  mem_trimmed_list_iff (fun _ hc => (sudanDecodeCoeffs_spec hc).1)
    (toFinset_map_sudanDecodeCoeffs_eq_sudan hfull hα hk)
    (fun _ => Cslib.Code.mem_sudan_iff_of_lt hα hk (by simpa only [Fintype.card_fin] using hlt)) c

/-- **Reed–Solomon recovery for `sudanDecodeEval`**: any Reed–Solomon codeword agreeing with `w` at
strictly more than `D` coordinates appears verbatim in `sudanDecodeEval enumF α w k D`. -/
theorem mem_sudanDecodeEval_of_mem_reedSolomon {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k D : ℕ} (hk : 2 ≤ k)
    (hlt : 2 * (k - 1) * n < (D + 1) * (D + 2)) {c : Fin n → F}
    (hc : c ∈ Cslib.Code.reedSolomon α k) (hagree : D < #{i : Fin n | c i = w i}) :
    c ∈ sudanDecodeEval enumF α w k D :=
  mem_map_evalCoeffList_of_exists_mem (toFinset_map_sudanDecodeCoeffs_eq_sudan hfull hα hk)
    (Cslib.Code.exists_mem_sudan_of_mem_reedSolomon hα hk
      (by simpa only [Fintype.card_fin] using hlt) hc hagree)

/-- **Computable Guruswami–Sudan list decoder** with uniform multiplicity `m`, returning canonical
trimmed univariate coefficient lists (`List F`) of length at most `k`. -/
def guruswamiSudanDecodeCoeffs {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (enumF : List F) (α w : Fin n → F) (m k D : ℕ) : List (List F) :=
  decodeCoeffsOfBiv enumF (GuruswamiSudan.interpolantCompute α w m (k - 1) D) k
    fun cs => decide (D < m * countAgreeCoeffList α w cs)

/-- **Computable Guruswami–Sudan list decoder** returning evaluated Reed–Solomon codewords
`Fin n → F`. -/
@[expose] def guruswamiSudanDecodeEval {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (enumF : List F) (α w : Fin n → F) (m k D : ℕ) : List (Fin n → F) :=
  (guruswamiSudanDecodeCoeffs enumF α w m k D).map fun cs i => evalCoeffList (α i) cs

/-- **Soundness of `guruswamiSudanDecodeCoeffs`**: every returned coefficient list is trimmed, has
length at most `k`, represents a polynomial of degree `< k`, and satisfies
`D < m * #{i | (ofCoeffList c).eval (α i) = w i}`. -/
theorem guruswamiSudanDecodeCoeffs_spec {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} {α w : Fin n → F} {m k D : ℕ} {c : List F}
    (hc : c ∈ guruswamiSudanDecodeCoeffs enumF α w m k D) :
    CoeffList.IsTrimmed c ∧ c.length ≤ k ∧ (ofCoeffList c).degree < k ∧
      D < m * #{i : Fin n | (ofCoeffList c).eval (α i) = w i} :=
  decodeCoeffsOfBiv_spec hc (fun P => D < m * #{i | P.eval (α i) = w i})
    fun cs => by simp [countAgreeCoeffList_eq]

/-- **List-size bound for `guruswamiSudanDecodeCoeffs`**: when `enumF` has no duplicates, the
number of returned coefficient lists times `k - 1` is at most `D`. -/
theorem length_guruswamiSudanDecodeCoeffs_mul_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hnodup : enumF.Nodup) (α w : Fin n → F) (m k D : ℕ) :
    (guruswamiSudanDecodeCoeffs enumF α w m k D).length * (k - 1) ≤ D :=
  length_decodeCoeffsOfBiv_mul_le hnodup _ (k - 1) D k
    (GuruswamiSudan.weightedDegreeLE_toBivPoly_interpolantCompute α w m (k - 1) D) _

/-- **Exact refinement of `Cslib.Code.guruswamiSudan`**: for `k ≥ 2`, mapping
`Polynomial.ofCoeffList` over `guruswamiSudanDecodeCoeffs` yields `Cslib.Code.guruswamiSudan`. -/
theorem toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {m k D : ℕ} (hk : 2 ≤ k) :
    ((guruswamiSudanDecodeCoeffs enumF α w m k D).map ofCoeffList).toFinset =
      Cslib.Code.guruswamiSudan α w m k D := by
  have hd : 1 ≤ k - 1 := by omega
  refine toFinset_map_decodeCoeffsOfBiv_eq hfull (fun P => D < m * #{i | P.eval (α i) = w i})
    (fun cs => by simp [countAgreeCoeffList_eq]) ?_
  by_cases hex : ∃ Q₀ : F[X][Y], GuruswamiSudan.IsInterpolant α w m (k - 1) D Q₀
  · have hQ := GuruswamiSudan.isInterpolant_of_exists hd hex
    exact Or.inl ⟨hQ.ne_zero,
      fun P hdeg hagree => (Polynomial.mem_roots hQ.ne_zero).mp
        (hQ.mem_roots hα (Polynomial.natDegree_le_pred_of_degree_lt hdeg) hagree),
      fun _ => Cslib.Code.mem_guruswamiSudan_iff_of_exists hα hk hex⟩
  · refine Or.inr ⟨by_contra fun hne => hex ⟨_, hne,
        GuruswamiSudan.weightedDegreeLE_toBivPoly_interpolantCompute α w m (k - 1) D,
        GuruswamiSudan.vanishes_toBivPoly_interpolantCompute α w m (k - 1) D⟩, ?_⟩
    have hQ_spec0 : GuruswamiSudan.interpolant α w m (k - 1) D = 0 := by_contra fun hne =>
      hex ⟨_, hne,
        GuruswamiSudan.weightedDegreeLE_weightedInterpolant α w (fun _ => m) (k - 1) D,
        GuruswamiSudan.vanishesToOrder_weightedInterpolant α w (fun _ => m) (k - 1) D⟩
    have hle := Cslib.Code.card_guruswamiSudan_le_natDegree (α := α) (w := w) (m := m) (k := k)
      (D := D)
    rw [hQ_spec0, Polynomial.natDegree_zero] at hle
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp hle)

/-- **Closed-form completeness and soundness of `guruswamiSudanDecodeCoeffs`** under
`n * (k - 1) * m * (m + 1) < (D + 1) * (D + 2)`. -/
theorem mem_guruswamiSudanDecodeCoeffs_iff_of_lt {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {m k D : ℕ} (hk : 2 ≤ k)
    (hlt : n * (k - 1) * m * (m + 1) < (D + 1) * (D + 2)) (c : List F) :
    c ∈ guruswamiSudanDecodeCoeffs enumF α w m k D ↔
      CoeffList.IsTrimmed c ∧ c.length ≤ k ∧
        D < m * #{i : Fin n | (ofCoeffList c).eval (α i) = w i} :=
  mem_trimmed_list_iff (fun _ hc => (guruswamiSudanDecodeCoeffs_spec hc).1)
    (toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan hfull hα hk)
    (fun _ => Cslib.Code.mem_guruswamiSudan_iff_of_lt hα hk
      (by simpa only [Fintype.card_fin] using hlt)) c

/-- **Johnson-radius decoding for `guruswamiSudanDecodeCoeffs`**: whenever
`n * (k - 1) < (n - e)^2` and `2 ≤ k`, choosing `m` and `D` via the integer Johnson parameters
returns precisely all trimmed coefficient lists of length at most `k` whose evaluations lie
within Hamming distance `e` of `w`. -/
theorem mem_guruswamiSudanDecodeCoeffs_johnson_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k : ℕ} (hk : 2 ≤ k) {e : ℕ}
    (he : n * (k - 1) < (n - e) ^ 2) (c : List F) :
    let m := n * (k - 1) / ((n - e) ^ 2 - n * (k - 1)) + 1
    let D := m * (n - e) - 1
    c ∈ guruswamiSudanDecodeCoeffs enumF α w m k D ↔
      CoeffList.IsTrimmed c ∧ c.length ≤ k ∧
        hammingDist (fun i => (ofCoeffList c).eval (α i)) w ≤ e :=
  mem_trimmed_list_iff (fun _ hc => (guruswamiSudanDecodeCoeffs_spec hc).1)
    (toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan hfull hα hk)
    (fun P => by
      simpa only [Fintype.card_fin] using
        Cslib.Code.mem_guruswamiSudan_johnson_iff (w := w) (P := P) hα hk
          (by simpa only [Fintype.card_fin] using he)) c

/-- **Reed–Solomon recovery for `guruswamiSudanDecodeEval`**: any Reed–Solomon codeword `c` with
`D < m * #{i | c i = w i}` appears verbatim in `guruswamiSudanDecodeEval enumF α w m k D`. -/
theorem mem_guruswamiSudanDecodeEval_of_mem_reedSolomon
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {m k D : ℕ} (hk : 2 ≤ k)
    (hlt : n * (k - 1) * m * (m + 1) < (D + 1) * (D + 2)) {c : Fin n → F}
    (hc : c ∈ Cslib.Code.reedSolomon α k) (hagree : D < m * #{i : Fin n | c i = w i}) :
    c ∈ guruswamiSudanDecodeEval enumF α w m k D :=
  mem_map_evalCoeffList_of_exists_mem
    (toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan hfull hα hk)
    (Cslib.Code.exists_mem_guruswamiSudan_of_mem_reedSolomon hα hk
      (by simpa only [Fintype.card_fin] using hlt) hc hagree)

/-- **Johnson-radius Reed–Solomon recovery for `guruswamiSudanDecodeEval`**: whenever
`n * (k - 1) < (n - e)^2` and `2 ≤ k`, any codeword `c ∈ reedSolomon α k` at Hamming distance at
most `e` from `w` appears verbatim in `guruswamiSudanDecodeEval enumF α w m k D`. -/
theorem mem_guruswamiSudanDecodeEval_johnson_of_mem_reedSolomon
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k : ℕ} (hk : 2 ≤ k) {e : ℕ}
    (he : n * (k - 1) < (n - e) ^ 2)
    {c : Fin n → F} (hc : c ∈ Cslib.Code.reedSolomon α k) (hdist : hammingDist c w ≤ e) :
    let m := n * (k - 1) / ((n - e) ^ 2 - n * (k - 1)) + 1
    let D := m * (n - e) - 1
    c ∈ guruswamiSudanDecodeEval enumF α w m k D := by
  dsimp only
  have hineq := Cslib.Code.guruswamiSudan_johnson_ineq he
  have hpart : #{i : Fin n | c i = w i} + hammingDist c w = n := by
    simpa only [Fintype.card_fin] using card_filter_eq_add_hammingDist c w
  have hmul := Nat.mul_le_mul_left (n * (k - 1) / ((n - e) ^ 2 - n * (k - 1)) + 1)
    (show n - e ≤ #{i : Fin n | c i = w i} by omega)
  have hD := hineq.2.1
  exact mem_guruswamiSudanDecodeEval_of_mem_reedSolomon hfull hα hk hineq.2.2 hc (by omega)

end Decoders

end Cslib.Code
