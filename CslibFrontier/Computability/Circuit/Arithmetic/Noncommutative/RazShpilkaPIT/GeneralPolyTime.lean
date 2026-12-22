/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.GeneralABP
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.LayeredPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time deciders for serialized general non-commutative ABP PIT

This file provides coefficient-parametric serialized encodings (`GeneralNoncommABPData R`,
`GeneralNoncommABPPairData R`), strict upper-triangularity predicates and checkers (`UpperTriMat`,
`checkUpperTriMat`), `BasisOps`-parametric Horner nilpotent closure (`constClosureWith`),
homogenization tables (`generalLayerWidths`, `generalLayerWeights`), direct-sum equivalence
reduction (`razShpilkaGeneralDataEquivOf`), and the concrete `ComputableInPolyTime` certificates
for **Raz–Shpilka PIT and equivalence of general (unlayered, non-homogeneous) non-commutative
ABPs** over each fixed prime field `ZMod p` (`[Fact p.Prime]`), backing the `Cslib.Complexity.P`
membership headlines in `RazShpilkaPIT.lean`:

* **Serialized general ABPs (`GeneralNoncommABPData`, `GeneralNoncommABPPairData`)**: unary
  structural encodings (`encUnary`) for `numVars` and `inner`, paired with an arbitrary coefficient
  encoding `encR` (specialized to binary `encZMod p` for `ZMod p` and binary `encRat` for `ℚ`) for
  strictly upper-triangular transition matrices (`UpperTriMat`,
  `GeneralNoncommABPData.WellFormed`).
* **Native nilpotent closure & homogenization**: computes `T = ∑ r < N, C ^ r` via shared
  `BasisOps`-parametric Horner iteration (`constClosureWith`), builds `T * V_x` and `T * V_x * T`,
  tabulates `generalLayerWidths` and `generalLayerWeights`, and invokes layered
  `razShpilkaDataIsZero` across degrees `1 .. inner + 1`.
* **Languages and polynomial-time deciders**: `GeneralNoncommABPPIT p` /
  `razShpilkaGeneralDataIsZero` and `GeneralNoncommABPEquiv p` / `razShpilkaGeneralDataEquiv`
  (assembled into `Cslib.Complexity.P` membership theorems in `RazShpilkaPIT.lean`).

## Main definitions

* `Cslib.Circuits.Arithmetic.GeneralNoncommABPData`, `encGeneralNoncommABPDataWith`,
  `encGeneralNoncommABPData`, `GeneralNoncommABPData.toGeneralNoncommABPWith`,
  `GeneralNoncommABPData.toGeneralNoncommABP`: coefficient-parametric serialized general ABPs and
  encodings.
* `Cslib.Circuits.Arithmetic.GeneralNoncommABPPairData`, `encGeneralNoncommABPPairDataWith`,
  `encGeneralNoncommABPPairData`, `razShpilkaGeneralDataEquivOf`: coefficient-parametric serialized
  general ABP pairs and direct-sum equivalence reduction.
* `Cslib.Circuits.Arithmetic.UpperTriMat`, `GeneralNoncommABPData.WellFormed`,
  `checkUpperTriMat`, `GeneralNoncommABPData.checkWellFormed`: strict upper-triangularity
  predicates and checkers.
* `Cslib.Circuits.Arithmetic.matMulWith`, `constClosureWith`, `generalLayerWidths`,
  `generalLayerMat`, `generalLayerWeights`: shared matrix multiplication, Horner nilpotent
  closure, and homogenization tables reused by runtime-modulus rational PIT.
* `Cslib.Circuits.Arithmetic.GeneralNoncommABPPIT`, `razShpilkaGeneralDataIsZero`,
  `GeneralNoncommABPEquiv`, `razShpilkaGeneralDataEquiv`: deciders and languages for `ZMod p`
  general PIT and equivalence.

## Main results

* `Cslib.Circuits.Arithmetic.GeneralNoncommABPData.checkWellFormed_eq_true_iff`,
  `checkWellFormed_polyTime`, `razShpilkaGeneralDataEquivOf_eq_true_iff`,
  `razShpilkaGeneralDataEquivOf_polyTime`: shared well-formedness and direct-sum equivalence
  reduction over arbitrary commutative rings and encodings.
* `Cslib.Circuits.Arithmetic.matMulWith_entry`, `constClosureWith_entry`,
  `generalLayerWidths_getD`, `generalLayerWidths_eq`, `generalLayerWeights_eq_toNoncommABP`:
  entrywise soundness of shared matrix multiplication, Horner closure, and homogenization.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralDataIsZero_polyTime`: correctness and polynomial-time
  computability for general non-commutative ABP PIT.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralDataEquiv_polyTime`: correctness and polynomial-time
  computability for general non-commutative ABP equivalence.

## Implementation notes

* `UpperTriMat` and `GeneralNoncommABPData.WellFormed` are `Prop`-valued `structure`s with
  named fields, eliminating positional projection chains across this module,
  `RazShpilkaPIT.GeneralRatPolyTime`, and `RazShpilkaPIT.Formula`.
* Direct-sum matrix agreement (`addMat_entry_eq`) reduces directly to
  `GeneralNoncommABP.add_constWeight_apply` and `add_varWeight_apply`, avoiding re-exposing the
  internal `embedMat` helpers of `RazShpilkaPIT.GeneralABP`.

## References

* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits FreeAlgebra Turing.MultiTapeTM

/-! ### Serialized data structures and encodings for general ABPs -/

/-- Serializable representation of a general (unlayered) non-commutative ABP over `R`. -/
structure GeneralNoncommABPData (R : Type*) where
  /-- Number of input variables `n`. -/
  numVars : ℕ
  /-- Number of internal vertices (`inner + 2` total vertices). -/
  inner : ℕ
  /-- Constant-weight transition matrix of shape `(inner + 2) × (inner + 2)`. -/
  constRows : List (List R)
  /-- Per-variable transition matrices `varMats[x][i][j]`. -/
  varMats : List (List (List R))
  deriving Repr

/-- Encoding of serialized general ABP `GeneralNoncommABPData R` (`numVars` and `inner` in unary
via `encUnary`; coefficient entries via `encR`). -/
enc_structure encGeneralNoncommABPDataWith (R : Type) (encR : R ↪ List Bool) :
    GeneralNoncommABPData R where
  numVars : encUnary,
  inner : encUnary,
  constRows : (encList (encList encR)),
  varMats : (encList (encList (encList encR)))

/-- Encoding of serialized general ABP `GeneralNoncommABPData (ZMod p)` (`numVars` and `inner` in
unary via `encUnary`; `ZMod p` entries in binary via `encZMod p`). -/
abbrev encGeneralNoncommABPData (p : ℕ) : GeneralNoncommABPData (ZMod p) ↪ List Bool :=
  encGeneralNoncommABPDataWith (ZMod p) (encZMod p)

/-- Serializable pair of general non-commutative ABPs sharing `numVars` over `R`. -/
structure GeneralNoncommABPPairData (R : Type*) where
  /-- Shared number of variables `n`. -/
  numVars : ℕ
  /-- Left ABP internal vertex count. -/
  lhsInner : ℕ
  /-- Left ABP constant-weight matrix. -/
  lhsConstRows : List (List R)
  /-- Left ABP variable transition matrices. -/
  lhsVarMats : List (List (List R))
  /-- Right ABP internal vertex count. -/
  rhsInner : ℕ
  /-- Right ABP constant-weight matrix. -/
  rhsConstRows : List (List R)
  /-- Right ABP variable transition matrices. -/
  rhsVarMats : List (List (List R))
  deriving Repr

/-- Encoding of serialized general ABP pair `GeneralNoncommABPPairData R` (`numVars`, `lhsInner`,
`rhsInner` in unary via `encUnary`; coefficient entries via `encR`). -/
enc_structure encGeneralNoncommABPPairDataWith (R : Type) (encR : R ↪ List Bool) :
    GeneralNoncommABPPairData R where
  numVars : encUnary,
  lhsInner : encUnary,
  lhsConstRows : (encList (encList encR)),
  lhsVarMats : (encList (encList (encList encR))),
  rhsInner : encUnary,
  rhsConstRows : (encList (encList encR)),
  rhsVarMats : (encList (encList (encList encR)))

/-- Encoding of serialized general ABP pair `GeneralNoncommABPPairData (ZMod p)` (`numVars`,
`lhsInner`, `rhsInner` in unary via `encUnary`; `ZMod p` entries in binary via `encZMod p`). -/
abbrev encGeneralNoncommABPPairData (p : ℕ) : GeneralNoncommABPPairData (ZMod p) ↪ List Bool :=
  encGeneralNoncommABPPairDataWith (ZMod p) (encZMod p)

attribute [local fun_prop] zmod_add_polyTime zmod_sub_polyTime zmod_mul_polyTime
  zmod_neg_polyTime polytime_getElem?_getD razShpilkaDataIsZero_polyTime

attribute [local aesop safe apply (rule_sets := [PolyTime])]
  encNoncommABPDataWith_mk_polyTime encGeneralNoncommABPDataWith_mk_polyTime
  encGeneralNoncommABPPairDataWith_mk_polyTime razShpilkaDataIsZero_comp_polyTime

/-! ### Semantics and strict upper-triangularity well-formedness -/

section GeneralNoncommABPPolyTime

/-- Interpret a serialized `GeneralNoncommABPData R` as a formal `GeneralNoncommABP S
(Fin G.numVars)` by mapping strictly upper-triangular entries along `f : R → S`. Entries on and
below the main diagonal are zeroed out so topological ordering holds unconditionally. -/
abbrev GeneralNoncommABPData.toGeneralNoncommABPWith {R S : Type*} [Zero R] [CommSemiring S]
    (f : R → S) (G : GeneralNoncommABPData R) : GeneralNoncommABP S (Fin G.numVars) where
  inner := G.inner
  constWeight := Matrix.of fun i j =>
    if i.val < j.val then f ((G.constRows.getD i.val []).getD j.val 0) else 0
  varWeight x := Matrix.of fun i j =>
    if i.val < j.val then f (((G.varMats.getD x.val []).getD i.val []).getD j.val 0) else 0
  constWeight_eq_zero i j hji := by simp [not_lt.mpr hji]
  varWeight_eq_zero x i j hji := by simp [not_lt.mpr hji]

/-- Interpret a serialized `GeneralNoncommABPData R` as a formal `GeneralNoncommABP R
(Fin G.numVars)`. -/
@[expose] def GeneralNoncommABPData.toGeneralNoncommABP {R : Type*} [CommSemiring R]
    (G : GeneralNoncommABPData R) : GeneralNoncommABP R (Fin G.numVars) :=
  G.toGeneralNoncommABPWith id

/-- Dimension and strict upper triangularity predicate for an `m × m` matrix over `R`. -/
structure UpperTriMat {R : Type*} [Zero R] (m : ℕ) (M : List (List R)) : Prop where
  /-- Matrix has `m` rows. -/
  length_eq : M.length = m
  /-- Every row has length `m`. -/
  row_length_eq : ∀ r ∈ M, r.length = m
  /-- Entries on and below the main diagonal vanish. -/
  strictUpperTri : ∀ i j, i < m → j ≤ i → (M.getD i []).getD j 0 = 0

/-- Dimension and strict upper triangularity well-formedness predicate for
`GeneralNoncommABPData R`. -/
structure GeneralNoncommABPData.WellFormed {R : Type*} [Zero R]
    (G : GeneralNoncommABPData R) : Prop where
  /-- Constant-weight matrix is strictly upper triangular of shape `(inner + 2) × (inner + 2)`. -/
  constRows_upperTri : UpperTriMat (G.inner + 2) G.constRows
  /-- One variable-weight matrix is supplied per variable. -/
  varMats_length : G.varMats.length = G.numVars
  /-- Each variable-weight matrix is strictly upper triangular of shape
  `(inner + 2) × (inner + 2)`. -/
  varMats_upperTri : ∀ M ∈ G.varMats, UpperTriMat (G.inner + 2) M

/-- Boolean checker for strict upper triangularity and square `m × m` shape. -/
@[expose] def checkUpperTriMat {R : Type*} [Zero R] [BEq R] (m : ℕ)
    (M : List (List R)) : Bool :=
  (M.length == m) &&
  (List.range m).all fun i =>
    let row := M.getD i []
    (row.length == m) &&
    (List.range (i + 1)).all fun j => row.getD j 0 == 0

/-- `checkUpperTriMat m M = true` iff `UpperTriMat m M`. -/
theorem checkUpperTriMat_eq_true_iff {R : Type*} [Zero R] [BEq R] [LawfulBEq R] (m : ℕ)
    (M : List (List R)) :
    checkUpperTriMat m M = true ↔ UpperTriMat m M := by
  dsimp only [checkUpperTriMat]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun r hr => ?_, fun i j hi hji => (hall i hi).2 j (Nat.lt_succ_of_le hji)⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hr' := (hall i (hm ▸ hi)).1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr'
  · intro h
    exact ⟨h.length_eq, fun i hi =>
      ⟨h.row_length_eq _ (List.getD_mem [] (h.length_eq.symm ▸ hi)),
        fun j hj => h.strictUpperTri i j hi (Nat.lt_succ_iff.mp hj)⟩⟩

/-- Boolean well-formedness checker for `GeneralNoncommABPData R`. -/
@[expose] def GeneralNoncommABPData.checkWellFormed {R : Type*} [Zero R] [BEq R]
    (G : GeneralNoncommABPData R) : Bool :=
  checkUpperTriMat (G.inner + 2) G.constRows &&
  (G.varMats.length == G.numVars) &&
  G.varMats.all (checkUpperTriMat (G.inner + 2))

/-- `G.checkWellFormed = true` iff `G.WellFormed`. -/
theorem GeneralNoncommABPData.checkWellFormed_eq_true_iff {R : Type*} [Zero R] [BEq R]
    [LawfulBEq R] (G : GeneralNoncommABPData R) :
    G.checkWellFormed = true ↔ G.WellFormed := by
  dsimp only [GeneralNoncommABPData.checkWellFormed]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, checkUpperTriMat_eq_true_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
    fun h => ⟨⟨h.constRows_upperTri, h.varMats_length⟩, h.varMats_upperTri⟩⟩

private theorem checkUpperTriMat_polyTime {R α : Type} [Zero R] [BEq R]
    {encR : R ↪ List Bool} {encIn : α ↪ List Bool}
    (hzero : ComputableInPolyTime (fun x : R => x == 0) encR encBool)
    {m : α → ℕ} {M : α → List (List R)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hM : ComputableInPolyTime M encIn (encList (encList encR))) :
    ComputableInPolyTime (fun a => checkUpperTriMat (m a) (M a)) encIn encBool := by
  have h1 : ComputableInPolyTime (fun a => (M a).length == m a) encIn encBool := by polytime
  have h2 : ComputableInPolyTime (fun a => List.range (m a)) encIn (encList encUnary) := by
    polytime
  have h3 : ComputableInPolyTime (fun p : α × ℕ => ((M p.1).getD p.2 []).length == m p.1)
      (encProd encIn encUnary) encBool := by polytime
  have h4 : ComputableInPolyTime (fun p : α × ℕ => List.range (p.2 + 1))
      (encProd encIn encUnary) (encList encUnary) := by polytime
  have h5 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => ((M q.1.1).getD q.1.2 []).getD q.2 0)
      (encProd (encProd encIn encUnary) encUnary) encR := by polytime
  exact ComputableInPolyTime.bool_and.comp (h1.prod
    (ComputableInPolyTime.allWithInput h2
      (ComputableInPolyTime.bool_and.comp (h3.prod
        (ComputableInPolyTime.allWithInput h4 (hzero.comp h5))))))

/-- Polynomial-time computability of `GeneralNoncommABPData.checkWellFormed` for any encoding
with a polynomial-time zero test. -/
theorem GeneralNoncommABPData.checkWellFormed_polyTime (R : Type) [Zero R] [BEq R]
    (encR : R ↪ List Bool) (hzero : ComputableInPolyTime (fun x : R => x == 0) encR encBool) :
    ComputableInPolyTime (GeneralNoncommABPData.checkWellFormed (R := R))
      (encGeneralNoncommABPDataWith R encR) encBool := by
  let encG := encGeneralNoncommABPDataWith R encR
  let encM := encList (encList encR)
  have hc := checkUpperTriMat_polyTime (encIn := encG) (m := fun G => G.inner + 2)
    (M := fun G => G.constRows) hzero (by polytime [encG]) (by polytime [encG])
  have hl : ComputableInPolyTime (fun G : GeneralNoncommABPData R => G.varMats.length == G.numVars)
      encG encBool := by polytime [encG]
  have hvm : ComputableInPolyTime (fun G : GeneralNoncommABPData R => G.varMats)
      encG (encList encM) := by polytime [encG, encM]
  have hve := checkUpperTriMat_polyTime (encIn := encProd encG encM)
    (m := fun p => p.1.inner + 2) (M := Prod.snd) hzero
    (by polytime [encG, encM]) (ComputableInPolyTime.snd encG encM)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hc.prod hl)).prod
      (ComputableInPolyTime.allWithInput hvm hve))

/-- Language of well-formed general (unlayered) non-commutative ABPs over `ZMod p` computing
the zero polynomial. -/
@[expose] def GeneralNoncommABPPIT (p : ℕ) : Set (GeneralNoncommABPData (ZMod p)) :=
  { G | G.WellFormed ∧ G.toGeneralNoncommABP.polynomial = 0 }

/-- On well-formed `G`, `G.toGeneralNoncommABP.constWeight` matches raw `G.constRows` entries. -/
theorem GeneralNoncommABPData.constWeight_eq {R : Type*} [CommSemiring R]
    {G : GeneralNoncommABPData R} (hG : G.WellFormed) (i j : Fin (G.inner + 2)) :
    G.toGeneralNoncommABP.constWeight i j = (G.constRows.getD i.val []).getD j.val 0 := by
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP,
    GeneralNoncommABPData.toGeneralNoncommABPWith, id_eq, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · exact (hG.constRows_upperTri.strictUpperTri i.val j.val i.isLt (not_lt.mp hij)).symm

/-- On well-formed `G`, `G.toGeneralNoncommABP.varWeight` matches raw `G.varMats` entries. -/
theorem GeneralNoncommABPData.varWeight_eq {R : Type*} [CommSemiring R]
    {G : GeneralNoncommABPData R} (hG : G.WellFormed) (x : Fin G.numVars)
    (i j : Fin (G.inner + 2)) :
    G.toGeneralNoncommABP.varWeight x i j =
      ((G.varMats.getD x.val []).getD i.val []).getD j.val 0 := by
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP,
    GeneralNoncommABPData.toGeneralNoncommABPWith, id_eq, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · have hx' : x.val < G.varMats.length := hG.varMats_length.symm ▸ x.isLt
    have hM := hG.varMats_upperTri _ (List.getD_mem [] hx')
    exact (hM.strictUpperTri i.val j.val i.isLt (not_lt.mp hij)).symm

/-! ### Shared `BasisOps`-parametric matrix multiplication, Horner closure, and homogenization -/

section SharedGeneralOps

/-- Zero `m × m` matrix using `ops.zero`. -/
@[expose] def matZeroWith {α : Type*} (ops : BasisOps α) (m : ℕ) : List (List α) :=
  List.replicate m (List.replicate m ops.zero)

/-- `m × m` identity matrix using `ops.one` and `ops.zero`. -/
@[expose] def matIdWith {α : Type*} (ops : BasisOps α) (m : ℕ) : List (List α) :=
  (List.range m).map fun i => (List.range m).map fun j => if i == j then ops.one else ops.zero

/-- Entrywise sum of two `m × m` matrices using `ops`. -/
@[expose] def matAddWith {α : Type*} (ops : BasisOps α) (m : ℕ)
    (A B : List (List α)) : List (List α) :=
  (List.range m).map fun i =>
    (List.range m).map fun j => ops.add ((A.getD i []).getD j ops.zero)
      ((B.getD i []).getD j ops.zero)

/-- Entry `(i, j)` of the `m × m` matrix product `A * B` using `ops`. -/
@[expose] def matMulEntryWith {α : Type*} (ops : BasisOps α) (m : ℕ)
    (A B : List (List α)) (i j : ℕ) : α :=
  (List.range m).foldl
    (fun acc k => ops.add acc (ops.mul ((A.getD i []).getD k ops.zero)
      ((B.getD k []).getD j ops.zero)))
    ops.zero

/-- `m × m` matrix product `A * B` using `ops`. -/
@[expose] def matMulWith {α : Type*} (ops : BasisOps α) (m : ℕ)
    (A B : List (List α)) : List (List α) :=
  (List.range m).map fun i => (List.range m).map fun j => matMulEntryWith ops m A B i j

/-- One Horner iteration `T ↦ I + C * T` using `ops`. -/
@[expose] def constClosureStepWith {α : Type*} (ops : BasisOps α) (m : ℕ)
    (C T : List (List α)) (_k : ℕ) : List (List α) :=
  matAddWith ops m (matIdWith ops m) (matMulWith ops m C T)

/-- Concrete nilpotent closure `∑ r < m, C ^ r` for an `m × m` matrix `C` using `ops`. -/
@[expose] def constClosureWith {α : Type*} (ops : BasisOps α) (m : ℕ)
    (C : List (List α)) : List (List α) :=
  (List.range m).foldl (constClosureStepWith ops m C) (matZeroWith ops m)

/-- Homogenized degree-`d` layer width table `[1, inner, …, inner, 1]` (or `[1, 1]` for `d = 1`,
`[1]` for `d = 0`). -/
@[expose] def generalLayerWidths (inner d : ℕ) : List ℕ :=
  (List.range (d + 1)).map fun k => if (k == 0) || (k == d) then 1 else inner

/-- Transition matrix at layer `k` in the degree-`d` homogenization built from `stepM` and
`lastM`. -/
@[expose] def generalLayerMat {R : Type*} [Zero R] (inner d k : ℕ)
    (stepM lastM : List (List R)) : List (List R) :=
  if d == 1 then
    [[(lastM.getD 0 []).getD (inner + 1) 0]]
  else if k == 0 then
    [(List.range inner).map fun j => (stepM.getD 0 []).getD (j + 1) 0]
  else if k + 1 == d then
    (List.range inner).map fun i => [(lastM.getD (i + 1) []).getD (inner + 1) 0]
  else
    (List.range inner).map fun i =>
      (List.range inner).map fun j => (stepM.getD (i + 1) []).getD (j + 1) 0

/-- Homogenized degree-`d` layer transition tables built from `stepMats` and `lastMats`. -/
@[expose] def generalLayerWeights {R : Type*} [Zero R] (n inner d : ℕ)
    (stepMats lastMats : List (List (List R))) : List (List (List (List R))) :=
  (List.range d).map fun k =>
    (List.range n).map fun x =>
      generalLayerMat inner d k (stepMats.getD x []) (lastMats.getD x [])

/-- Entrywise lookup of `generalLayerWidths` for `k ≤ d`. -/
theorem generalLayerWidths_getD (inner d : ℕ) {k : ℕ} (hk : k ≤ d) :
    (generalLayerWidths inner d).getD k 0 = if k = 0 ∨ k = d then 1 else inner := by
  dsimp only [generalLayerWidths]
  rw [getD_range_map_lt _ _ (Nat.lt_succ_of_le hk)]
  simp

/-- Layer widths of `A.toNoncommABP d hd` agree with `generalLayerWidths A.inner d`. -/
theorem generalLayerWidths_eq {R : Type*} [CommSemiring R] {n : ℕ}
    (A : GeneralNoncommABP R (Fin n)) {d : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk : k ≤ d) :
    (A.toNoncommABP d hd).width k = (generalLayerWidths A.inner d).getD k 0 := by
  rw [generalLayerWidths_getD _ _ hk]
  match d, hd with
  | 1, _ => rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> rfl
  | _ + 2, _ => rfl

/-- Entrywise correspondence between `generalLayerWeights` (mapped along `φ`) and the homogenized
layered ABP `A.toNoncommABP d hd`. -/
theorem generalLayerWeights_eq_toNoncommABP {R α : Type*} [CommSemiring R] [Zero α] {n : ℕ}
    (φ : α → R) (A : GeneralNoncommABP R (Fin n))
    {stepMats lastMats : List (List (List α))}
    (hstep : ∀ (x : Fin n) (u v : Fin (A.inner + 2)),
      φ (((stepMats.getD x.val []).getD u.val []).getD v.val 0) =
        (A.constClosure * A.varWeight x) u v)
    (hlast : ∀ (x : Fin n) (u v : Fin (A.inner + 2)),
      φ (((lastMats.getD x.val []).getD u.val []).getD v.val 0) =
        (A.constClosure * A.varWeight x * A.constClosure) u v)
    {d : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk : k < d) (x : Fin n)
    (l : Fin ((A.toNoncommABP d hd).width k))
    (j : Fin ((A.toNoncommABP d hd).width (k + 1))) :
    φ (((((generalLayerWeights n A.inner d stepMats lastMats).getD k []).getD x.val []).getD
        l.val []).getD j.val 0) =
      (A.toNoncommABP d hd).weight k x l j := by
  dsimp only [generalLayerWeights]
  rw [getD_range_map_lt _ _ hk, getD_range_map_lt _ _ x.isLt]
  match d, hd with
  | 1, _ =>
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    have hl0 : l.val = 0 := Nat.lt_one_iff.mp l.isLt
    have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    simp only [generalLayerMat, beq_self_eq_true, ↓reduceIte, hl0, hj0, List.getD_cons_zero]
    exact hlast x 0 (Fin.last (A.inner + 1))
  | m + 2, _ =>
    have hbd1 : (m + 2 == 1) = false := beq_false_of_ne (by omega)
    dsimp only [generalLayerMat, GeneralNoncommABP.toNoncommABP]
    simp only [hbd1, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      have hl0 : l.val = 0 := Nat.lt_one_iff.mp
        (by simpa [GeneralNoncommABP.toNoncommABP] using l.isLt)
      have hj' : j.val < A.inner := by simpa [GeneralNoncommABP.toNoncommABP] using j.isLt
      simp only [beq_self_eq_true, ↓reduceIte, ↓reduceDIte, hl0,
        List.getD_cons_zero, getD_range_map_lt _ _ hj']
      exact hstep x 0 ⟨j.val + 1, by omega⟩
    · have hbk0 : (k == 0) = false := beq_false_of_ne hk0
      have hl' : l.val < A.inner := by
        simpa [GeneralNoncommABP.toNoncommABP, hk0, Nat.ne_of_lt hk] using l.isLt
      by_cases hkm : k = m + 1
      · subst hkm
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp
          (by simpa [GeneralNoncommABP.toNoncommABP] using j.isLt)
        simp only [hbk0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hk0, ↓reduceDIte,
          getD_range_map_lt _ _ hl', hj0, List.getD_cons_zero]
        exact hlast x ⟨l.val + 1, by omega⟩ (Fin.last (A.inner + 1))
      · have hbk1 : (k + 1 == m + 2) = false := beq_false_of_ne (by omega)
        have hklt : k < m + 1 := by omega
        have hj' : j.val < A.inner := by
          simpa [GeneralNoncommABP.toNoncommABP, hkm] using j.isLt
        simp only [hbk0, hbk1, Bool.false_eq_true, ↓reduceIte, hk0, hkm, hklt, ↓reduceDIte,
          getD_range_map_lt _ _ hl', getD_range_map_lt _ _ hj']
        exact hstep x ⟨l.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

private theorem matZeroWith_entry {α : Type*} (ops : BasisOps α) {m i j : ℕ} :
    ((matZeroWith ops m).getD i []).getD j ops.zero = ops.zero := by
  dsimp only [matZeroWith]
  by_cases hi : i < m <;> by_cases hj : j < m <;>
    simp [List.getD_eq_getElem?_getD, hi, hj]

private theorem matZeroWith_shape {α : Type*} (ops : BasisOps α) (m : ℕ) :
    (matZeroWith ops m).length = m ∧ ∀ r ∈ matZeroWith ops m, r.length = m := by
  dsimp only [matZeroWith]
  refine ⟨List.length_replicate, fun r hr => ?_⟩
  rw [(List.mem_replicate.mp hr).2, List.length_replicate]

private theorem matAddWith_shape {α : Type*} (ops : BasisOps α) (m : ℕ) (A B : List (List α)) :
    (matAddWith ops m A B).length = m ∧ ∀ r ∈ matAddWith ops m A B, r.length = m := by
  dsimp only [matAddWith]
  refine ⟨by simp, fun r hr => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
  simp

/-- Entrywise correspondence between `matMulWith` (mapped along a semiring-preserving map `φ`) and
matrix multiplication over a semiring `R`. -/
theorem matMulWith_entry {α R : Type*} [Semiring R] (ops : BasisOps α) (φ : α → R)
    (h0 : φ ops.zero = 0)
    (hadd : ∀ a b, φ (ops.add a b) = φ a + φ b)
    (hmul : ∀ a b, φ (ops.mul a b) = φ a * φ b)
    {m : ℕ} (A B : List (List α)) {i j : ℕ} (hi : i < m) (hj : j < m) :
    φ (((matMulWith ops m A B).getD i []).getD j ops.zero) =
      ∑ k : Fin m, φ ((A.getD i []).getD k.val ops.zero) *
        φ ((B.getD k.val []).getD j ops.zero) := by
  dsimp only [matMulWith, matMulEntryWith]
  rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ hj]
  have hhom := (List.foldl_hom φ
    (g₁ := fun acc k =>
      ops.add acc (ops.mul ((A.getD i []).getD k ops.zero) ((B.getD k []).getD j ops.zero)))
    (g₂ := fun acc k =>
      acc + φ ((A.getD i []).getD k ops.zero) * φ ((B.getD k []).getD j ops.zero))
    (l := List.range m) (init := ops.zero) fun acc k => by rw [hadd, hmul]).symm
  rw [hhom, h0, sum_range_eq_foldl_zmod]
  exact (Fin.sum_univ_eq_sum_range _ m).symm

/-- Shared Horner geometric-sum induction for `constClosureStepWith`: iterating `t` steps from
`matZeroWith` matches `∑ r ∈ Finset.range t, C ^ r` entrywise under any map `φ` preserving `zero`,
`one`, `add`, and `mul`. -/
theorem constClosureWith_entry {α R : Type*} [Semiring R] (ops : BasisOps α) (φ : α → R)
    (h0 : φ ops.zero = 0) (h1 : φ ops.one = 1)
    (hadd : ∀ a b, φ (ops.add a b) = φ a + φ b)
    (hmul : ∀ a b, φ (ops.mul a b) = φ a * φ b)
    {m : ℕ} {M : List (List α)} {C : Matrix (Fin m) (Fin m) R}
    (hC : ∀ u v : Fin m, φ ((M.getD u.val []).getD v.val ops.zero) = C u v) :
    ∀ (t : ℕ) (i j : Fin m),
      φ ((((List.range t).foldl (constClosureStepWith ops m M)
          (matZeroWith ops m)).getD i.val []).getD j.val ops.zero) =
        (∑ r ∈ Finset.range t, C ^ r) i j
  | 0, i, j => by
    rw [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, matZeroWith_entry, h0]
    rfl
  | t + 1, i, j => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ', pow_zero, Matrix.add_apply, Matrix.one_apply,
      add_comm ((∑ r ∈ Finset.range t, C ^ (r + 1)) i j)]
    dsimp only [constClosureStepWith, matAddWith, matIdWith]
    rw [getD_range_map_lt _ _ i.isLt, getD_range_map_lt _ _ j.isLt, hadd,
      getD_range_map_lt _ _ i.isLt, getD_range_map_lt _ _ j.isLt,
      matMulWith_entry ops φ h0 hadd hmul _ _ i.isLt j.isLt]
    congr 1
    · by_cases hij : i = j
      · subst hij
        simp [h1]
      · simp [hij, Fin.val_ne_of_ne hij, h0]
    · have hmul' : (∑ k : Fin m, φ ((M.getD i.val []).getD k.val ops.zero) *
            φ ((((List.range t).foldl (constClosureStepWith ops m M)
              (matZeroWith ops m)).getD k.val []).getD j.val ops.zero)) =
          (C * ∑ r ∈ Finset.range t, C ^ r) i j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by
          rw [hC i k, constClosureWith_entry ops φ h0 h1 hadd hmul hC t k j]
      rw [hmul', Matrix.mul_sum, Matrix.sum_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [← pow_succ']

end SharedGeneralOps

/-! ### Native nilpotent closure, homogenization, PIT, and equivalence in `P` -/

section GeneralAlgorithms

variable {p : ℕ} [Fact p.Prime]

private abbrev matZeroData (p : ℕ) [Fact p.Prime] (m : ℕ) : List (List (ZMod p)) :=
  matZeroWith (fieldBasisOps (ZMod p)) m

private abbrev matMulData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) : List (List (ZMod p)) :=
  matMulWith (fieldBasisOps (ZMod p)) m A B

private abbrev constClosureStep (p : ℕ) [Fact p.Prime] (m : ℕ)
    (C T : List (List (ZMod p))) (k : ℕ) : List (List (ZMod p)) :=
  constClosureStepWith (fieldBasisOps (ZMod p)) m C T k

private abbrev constClosureData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (C : List (List (ZMod p))) : List (List (ZMod p)) :=
  constClosureWith (fieldBasisOps (ZMod p)) m C

/-- Precomputed per-variable step matrices `T * V_x` for homogenization of `G`. -/
private def generalStepMats (p : ℕ) [Fact p.Prime] (G : GeneralNoncommABPData (ZMod p)) :
    List (List (List (ZMod p))) :=
  let N := G.inner + 2
  let T := constClosureData p N G.constRows
  (List.range G.numVars).map fun x => matMulData p N T (G.varMats.getD x [])

/-- Precomputed per-variable last-layer matrices `T * V_x * T` for homogenization of `G`. -/
private def generalLastMats (p : ℕ) [Fact p.Prime] (G : GeneralNoncommABPData (ZMod p)) :
    List (List (List (ZMod p))) :=
  let N := G.inner + 2
  let T := constClosureData p N G.constRows
  let stepMats := generalStepMats p G
  (List.range G.numVars).map fun x => matMulData p N (stepMats.getD x []) T

/-- Concrete degree-`d` layered homogenization (`1 ≤ d`) from precomputed `stepMats` and
`lastMats`. -/
private def generalToLayeredData (p : ℕ) (n inner d : ℕ)
    (stepMats lastMats : List (List (List (ZMod p)))) : NoncommABPData (ZMod p) where
  numVars := n
  degree := d
  widths := generalLayerWidths inner d
  weights := generalLayerWeights n inner d stepMats lastMats

/-- **Native polynomial-time Raz–Shpilka PIT for general non-commutative ABPs** over
`ZMod p`: checks strict upper triangularity, zero constant term via the nilpotent closure
`T = ∑ r < N, C ^ r`, and layered Raz–Shpilka PIT for every positive degree `1 ≤ d ≤ inner + 1`. -/
def razShpilkaGeneralDataIsZero {p : ℕ} [Fact p.Prime]
    (G : GeneralNoncommABPData (ZMod p)) : Bool :=
  let N := G.inner + 2
  let T := constClosureData p N G.constRows
  let stepMats := (List.range G.numVars).map fun x =>
    matMulData p N T (G.varMats.getD x [])
  let lastMats := (List.range G.numVars).map fun x =>
    matMulData p N (stepMats.getD x []) T
  G.checkWellFormed &&
  ((T.getD 0 []).getD (G.inner + 1) 0 == 0) &&
  (List.range (G.inner + 1)).all fun m =>
    razShpilkaDataIsZero (generalToLayeredData p G.numVars G.inner (m + 1) stepMats lastMats)

private theorem constClosureData_apply {G : GeneralNoncommABPData (ZMod p)} (hG : G.WellFormed)
    (i j : Fin (G.toGeneralNoncommABP.inner + 2)) :
    ((constClosureData p (G.inner + 2) G.constRows).getD i.val []).getD j.val 0 =
      G.toGeneralNoncommABP.constClosure i j :=
  constClosureWith_entry (fieldBasisOps (ZMod p)) id rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun u v => (G.constWeight_eq hG u v).symm) (G.inner + 2) i j

private theorem generalStepMats_def (G : GeneralNoncommABPData (ZMod p)) :
    ((List.range G.numVars).map fun x =>
      matMulData p (G.inner + 2) (constClosureData p (G.inner + 2) G.constRows)
        (G.varMats.getD x [])) = generalStepMats p G := rfl

private theorem generalLastMats_def (G : GeneralNoncommABPData (ZMod p)) :
    ((List.range G.numVars).map fun x =>
      matMulData p (G.inner + 2) ((generalStepMats p G).getD x [])
        (constClosureData p (G.inner + 2) G.constRows)) = generalLastMats p G := rfl

private theorem stepMats_apply {G : GeneralNoncommABPData (ZMod p)} (hG : G.WellFormed)
    (x : Fin G.numVars) (i j : Fin (G.inner + 2)) :
    (((generalStepMats p G).getD x.val []).getD i.val []).getD j.val 0 =
      (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x) i j := by
  dsimp only [generalStepMats]
  have hmul : (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x) i j =
      ∑ k : Fin (G.inner + 2),
        G.toGeneralNoncommABP.constClosure i k * G.toGeneralNoncommABP.varWeight x k j :=
    Matrix.mul_apply
  rw [hmul, getD_range_map_lt _ _ x.isLt]
  exact (matMulWith_entry (fieldBasisOps (ZMod p)) id rfl (fun _ _ => rfl) (fun _ _ => rfl) _ _
    i.isLt j.isLt).trans (Finset.sum_congr rfl fun k _ => by
      dsimp only [fieldBasisOps, id_eq]
      rw [constClosureData_apply hG i k, G.varWeight_eq hG x k j])

private theorem lastMats_apply {G : GeneralNoncommABPData (ZMod p)} (hG : G.WellFormed)
    (x : Fin G.numVars) (i j : Fin (G.inner + 2)) :
    (((generalLastMats p G).getD x.val []).getD i.val []).getD j.val 0 =
      (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x *
        G.toGeneralNoncommABP.constClosure) i j := by
  dsimp only [generalLastMats]
  have hmul : (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x *
      G.toGeneralNoncommABP.constClosure) i j =
      ∑ k : Fin (G.inner + 2),
        (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x) i k *
          G.toGeneralNoncommABP.constClosure k j :=
    Matrix.mul_apply
  rw [hmul, getD_range_map_lt _ _ x.isLt]
  exact (matMulWith_entry (fieldBasisOps (ZMod p)) id rfl (fun _ _ => rfl) (fun _ _ => rfl) _ _
    i.isLt j.isLt).trans (Finset.sum_congr rfl fun k _ => by
      dsimp only [fieldBasisOps, id_eq]
      rw [stepMats_apply hG x i k, constClosureData_apply hG k j])

omit [Fact p.Prime] in
private theorem generalToLayeredData_wellFormed (n inner : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (stepMats lastMats : List (List (List (ZMod p)))) :
    (generalToLayeredData p n inner d stepMats lastMats).WellFormed := by
  refine ⟨by simp [generalToLayeredData, generalLayerWidths], ?_, ?_,
    by simp [generalToLayeredData, generalLayerWeights], fun k hk => ?_⟩
  · dsimp only [generalToLayeredData]
    rw [generalLayerWidths_getD _ _ (Nat.zero_le d)]
    simp
  · dsimp only [generalToLayeredData]
    rw [generalLayerWidths_getD _ _ le_rfl]
    simp
  · dsimp only [generalToLayeredData, generalLayerWeights] at hk ⊢
    rw [getD_range_map_lt _ _ hk]
    refine ⟨by simp, fun M hM => ?_⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM
    rw [generalLayerWidths_getD _ _ hk.le, generalLayerWidths_getD _ _ hk]
    dsimp only [generalLayerMat]
    by_cases hd1 : d = 1
    · subst hd1
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      simp
    · have hbd1 : (d == 1) = false := beq_false_of_ne hd1
      by_cases hk0 : k = 0
      · subst hk0
        simp [hbd1, Ne.symm hd1]
      · by_cases hk1d : k + 1 = d
        · simp [hbd1, hk0, beq_false_of_ne hk0, Nat.ne_of_lt hk, hk1d]
        · simp [hbd1, hk0, beq_false_of_ne hk0, Nat.ne_of_lt hk, beq_false_of_ne hk1d, hk1d]

private theorem polynomial_generalToLayeredData {G : GeneralNoncommABPData (ZMod p)}
    (hG : G.WellFormed) {d : ℕ} (hd : 1 ≤ d) :
    (generalToLayeredData p G.numVars G.inner d
        (generalStepMats p G) (generalLastMats p G)).toNoncommABP.polynomial =
      (G.toGeneralNoncommABP.toNoncommABP d hd).polynomial := by
  set D := generalToLayeredData p G.numVars G.inner d (generalStepMats p G) (generalLastMats p G)
  have hw : ∀ k ≤ d, D.toNoncommABP.width k = (G.toGeneralNoncommABP.toNoncommABP d hd).width k :=
    fun k hk => (D.width_toNoncommABP_eq (generalToLayeredData_wellFormed _ _ hd _ _) k).trans
      (generalLayerWidths_eq G.toGeneralNoncommABP hd hk).symm
  refine noncommABP_polynomial_eq_of_eq_on D.toNoncommABP (G.toGeneralNoncommABP.toNoncommABP d hd)
    hw fun k hk x i _ hiA j _ hjA => ?_
  exact generalLayerWeights_eq_toNoncommABP id G.toGeneralNoncommABP
    (stepMats_apply hG) (lastMats_apply hG) hd hk x ⟨i, hiA⟩ ⟨j, hjA⟩

/-- **Correctness of native general-ABP PIT**: `razShpilkaGeneralDataIsZero G = true` iff `G`
is well-formed and computes the zero polynomial. -/
theorem razShpilkaGeneralDataIsZero_eq_true_iff (G : GeneralNoncommABPData (ZMod p)) :
    razShpilkaGeneralDataIsZero G = true ↔ G ∈ GeneralNoncommABPPIT p := by
  dsimp only [razShpilkaGeneralDataIsZero, GeneralNoncommABPPIT, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true, G.checkWellFormed_eq_true_iff, beq_iff_eq,
    List.all_eq_true, generalStepMats_def, generalLastMats_def]
  simp only [List.mem_range]
  -- Compare the concrete `T(0, last)` constant entry and each positive degree `1 .. inner + 1`
  constructor
  · rintro ⟨⟨hG, hc0⟩, hall⟩
    refine ⟨hG, ?_⟩
    rw [GeneralNoncommABP.polynomial_eq_zero_iff]
    refine ⟨?_, fun m hm => ?_⟩
    · rw [← constClosureData_apply hG 0 (Fin.last (G.toGeneralNoncommABP.inner + 1))]
      exact hc0
    · have hm' := (razShpilkaDataIsZero_eq_true_iff _).mp (hall m hm)
      rw [← polynomial_generalToLayeredData hG (d := m + 1) (by omega)]
      exact hm'.2
  · rintro ⟨hG, hzero⟩
    rw [GeneralNoncommABP.polynomial_eq_zero_iff] at hzero
    refine ⟨⟨hG, ?_⟩, fun m hm => ?_⟩
    · exact (constClosureData_apply hG 0 (Fin.last (G.toGeneralNoncommABP.inner + 1))).trans hzero.1
    · rw [razShpilkaDataIsZero_eq_true_iff]
      refine ⟨generalToLayeredData_wellFormed _ _ (by omega) _ _, ?_⟩
      rw [polynomial_generalToLayeredData hG (d := m + 1) (by omega)]
      exact hzero.2 m hm

@[local fun_prop]
private theorem generalCheckWellFormed_polyTime :
    ComputableInPolyTime (GeneralNoncommABPData.checkWellFormed (R := ZMod p))
      (encGeneralNoncommABPData p) encBool := by
  polytime [GeneralNoncommABPData.checkWellFormed, checkUpperTriMat]

@[local fun_prop]
private theorem matMulEntryData_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {A B : α → List (List (ZMod p))} {i j : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn (encZModMat p))
    (hB : ComputableInPolyTime B encIn (encZModMat p))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime
      (fun q => matMulEntryWith (fieldBasisOps (ZMod p)) (m q) (A q) (B q) (i q) (j q))
      encIn (encZMod p) := by
  let encPair := encProd (encProd encUnary (encProd (encZModMat p) (encZModMat p)))
    (encProd encUnary encUnary)
  have hbase : ComputableInPolyTime
      (fun ⟨⟨m', ⟨A', B'⟩⟩, ⟨i', j'⟩⟩ =>
        matMulEntryWith (fieldBasisOps (ZMod p)) m' A' B' i' j')
      encPair (encZMod p) :=
    zmod_foldl_add_range_polyTime (encIn := encPair) (by polytime) (by polytime)
  exact hbase.comp ((hm.prod (hA.prod hB)).prod (hi.prod hj))

@[local fun_prop]
private theorem matMulData_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {A B : α → List (List (ZMod p))}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn (encZModMat p))
    (hB : ComputableInPolyTime B encIn (encZModMat p)) :
    ComputableInPolyTime (fun q => matMulData p (m q) (A q) (B q))
      encIn (encZModMat p) := by
  polytime [matMulData, matMulWith]

@[local fun_prop]
private theorem constClosureData_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {C : α → List (List (ZMod p))}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hC : ComputableInPolyTime C encIn (encZModMat p)) :
    ComputableInPolyTime (fun q => constClosureData p (m q) (C q))
      encIn (encZModMat p) := by
  let encPair := encProd encUnary (encZModMat p)
  have hstep : ComputableInPolyTime
      (fun ⟨⟨⟨m', C'⟩, T⟩, k⟩ => constClosureStep p m' C' T k)
      (encProd (encProd encPair (encZModMat p)) encUnary) (encZModMat p) := by
    polytime [constClosureStep, constClosureStepWith, matAddWith, matIdWith, fieldBasisOps]
  -- Each Horner iteration preserves the `m × m` matrix shape, yielding a quadratic size bound
  let inv : (ℕ × List (List (ZMod p))) → List ℕ → List (List (ZMod p)) → Prop :=
    fun q _ T => T.length = q.1 ∧ ∀ r ∈ T, r.length = q.1
  have hbase : ComputableInPolyTime
      (fun q : ℕ × List (List (ZMod p)) => constClosureData p q.1 q.2)
      encPair (encZModMat p) :=
    (ComputableInPolyTime.foldlWith_spec
      (encIn := encPair) (encP := encPair) (encA := encUnary) (encB := encZModMat p)
      (encL := encList encUnary)
      (par := id) (list := fun q => List.range q.1) (init := fun q => matZeroData p q.1)
      (step := fun q => constClosureStep p q.1 q.2)
      (by polytime) (by polytime) (by polytime [matZeroData, matZeroWith, fieldBasisOps]) hstep
      inv (fun q => matZeroWith_shape _ q.1) (fun q _ _ _ _ _ => matAddWith_shape _ q.1 _ _)
      (PolyBounded.of_forall_le (2 * zmodListUnitBound p + 2) 2 (fun _ => le_rfl))
      (fun q _ T _ ⟨hlen, hrows⟩ => by
        have hm_le : q.1 ≤ (encPair q).length := by enc_len [encPair]
        have hmat := (length_encList_list_zmod_le T (fun r hr =>
          (hrows r hr).le.trans hm_le)).trans (Nat.mul_le_mul_right _ (hlen.le.trans hm_le))
        nlinarith)).1
  exact hbase.comp (hm.prod hC)

omit [Fact p.Prime] in
@[local fun_prop]
private theorem generalToLayeredData_polyTime {α : Type} {encIn : α ↪ List Bool}
    {n inner d : α → ℕ} {stepMats lastMats : α → List (List (List (ZMod p)))}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hinner : ComputableInPolyTime inner encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hstep : ComputableInPolyTime stepMats encIn (encZModMatList p))
    (hlast : ComputableInPolyTime lastMats encIn (encZModMatList p)) :
    ComputableInPolyTime
      (fun q => generalToLayeredData p (n q) (inner q) (d q) (stepMats q) (lastMats q))
      encIn (encNoncommABPData p) := by
  polytime [generalToLayeredData, generalLayerWidths, generalLayerWeights, generalLayerMat]

/-- Polynomial-time computability of `razShpilkaGeneralDataIsZero`. -/
@[local fun_prop]
theorem razShpilkaGeneralDataIsZero_polyTime :
    ComputableInPolyTime (razShpilkaGeneralDataIsZero (p := p))
      (encGeneralNoncommABPData p) encBool := by
  polytime [razShpilkaGeneralDataIsZero]

end GeneralAlgorithms

/-! ### Shared direct-sum addition, subtraction, and equivalence reduction -/

section GeneralEquiv

/-- Extract the left component of a `GeneralNoncommABPPairData R`. -/
abbrev GeneralNoncommABPPairData.lhs {R : Type*}
    (P : GeneralNoncommABPPairData R) : GeneralNoncommABPData R :=
  ⟨P.numVars, P.lhsInner, P.lhsConstRows, P.lhsVarMats⟩

/-- Extract the right component of a `GeneralNoncommABPPairData R`. -/
abbrev GeneralNoncommABPPairData.rhs {R : Type*}
    (P : GeneralNoncommABPPairData R) : GeneralNoncommABPData R :=
  ⟨P.numVars, P.rhsInner, P.rhsConstRows, P.rhsVarMats⟩

/-- Negate row `0` of an `m × m` strictly upper-triangular matrix over `R`. -/
private def negMat {R : Type*} [Zero R] [Neg R] (m : ℕ)
    (M : List (List R)) : List (List R) :=
  (List.range m).map fun i => (List.range m).map fun j =>
    if i < j then
      if i == 0 then -((M.getD 0 []).getD j 0) else (M.getD i []).getD j 0
    else 0

/-- Negate a `GeneralNoncommABPData R` by scaling row `0` by `-1`. -/
private abbrev GeneralNoncommABPData.neg {R : Type*} [Zero R] [Neg R]
    (G : GeneralNoncommABPData R) : GeneralNoncommABPData R :=
  ⟨G.numVars, G.inner, negMat (G.inner + 2) G.constRows,
    (List.range G.numVars).map fun x => negMat (G.inner + 2) (G.varMats.getD x [])⟩

/-- Entry `(i, j)` of the direct-sum matrix for `GeneralNoncommABPData.add`. -/
@[expose] def GeneralNoncommABPData.addMatEntry {R : Type*} [AddZeroClass R] (n1 n2 : ℕ)
    (M₁ M₂ : List (List R)) (i j : ℕ) : R :=
  if i < j then
    if i == 0 then
      if j < n1 + 1 then (M₁.getD 0 []).getD j 0
      else if j < n1 + n2 + 1 then (M₂.getD 0 []).getD (j - n1) 0
      else (M₁.getD 0 []).getD (n1 + 1) 0 + (M₂.getD 0 []).getD (n2 + 1) 0
    else if i < n1 + 1 then
      if j < n1 + 1 then (M₁.getD i []).getD j 0
      else if j < n1 + n2 + 1 then 0
      else (M₁.getD i []).getD (n1 + 1) 0
    else if i < n1 + n2 + 1 then
      if j < n1 + 1 then 0
      else if j < n1 + n2 + 1 then (M₂.getD (i - n1) []).getD (j - n1) 0
      else (M₂.getD (i - n1) []).getD (n2 + 1) 0
    else 0
  else 0

/-- Direct-sum matrix of size `n1 + n2 + 2` combining `M₁` and `M₂`. -/
@[expose] def GeneralNoncommABPData.addMat {R : Type*} [AddZeroClass R] (n1 n2 : ℕ)
    (M₁ M₂ : List (List R)) : List (List R) :=
  (List.range (n1 + n2 + 2)).map fun i =>
    (List.range (n1 + n2 + 2)).map fun j =>
      GeneralNoncommABPData.addMatEntry n1 n2 M₁ M₂ i j

/-- Concrete direct-sum addition `A + B` of two `GeneralNoncommABPData R` values. -/
@[expose] def GeneralNoncommABPData.add {R : Type*} [AddZeroClass R]
    (A B : GeneralNoncommABPData R) : GeneralNoncommABPData R where
  numVars := A.numVars
  inner := A.inner + B.inner
  constRows := GeneralNoncommABPData.addMat A.inner B.inner A.constRows B.constRows
  varMats := (List.range A.numVars).map fun x =>
    GeneralNoncommABPData.addMat A.inner B.inner (A.varMats.getD x []) (B.varMats.getD x [])

/-- Concrete difference ABP `P.lhs + (-P.rhs)` for equivalence checking. -/
private def GeneralNoncommABPPairData.subData {R : Type*} [Ring R]
    (P : GeneralNoncommABPPairData R) : GeneralNoncommABPData R :=
  GeneralNoncommABPData.add P.lhs (GeneralNoncommABPData.neg P.rhs)

/-- Tabulating a function `f` vanishing on `j ≤ i` yields an `UpperTriMat`. -/
theorem upperTriMat_of_ite_lt {R : Type*} [Zero R] (m : ℕ) (f : ℕ → ℕ → R)
    (hf : ∀ i j, i < m → j ≤ i → f i j = 0) :
    UpperTriMat m ((List.range m).map fun i => (List.range m).map fun j => f i j) := by
  refine ⟨by simp, fun r hr => ?_, fun i j hi hji => ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp
  · rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ (by omega : j < m)]
    exact hf i j hi hji

/-- A `GeneralNoncommABPData` whose constant and variable matrices satisfy `UpperTriMat` is
well-formed. -/
theorem wellFormed_of_upperTri {R : Type*} [Zero R] {n inner : ℕ} {c : List (List R)}
    {v : ℕ → List (List R)} (hc : UpperTriMat (inner + 2) c)
    (hv : ∀ x, UpperTriMat (inner + 2) (v x)) :
    (GeneralNoncommABPData.mk n inner c ((List.range n).map v)).WellFormed :=
  ⟨hc, by simp, fun _ hM => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM
    exact hv x⟩

private theorem negMat_upperTri {R : Type*} [Zero R] [Neg R] (m : ℕ) (M : List (List R)) :
    UpperTriMat m (negMat m M) :=
  upperTriMat_of_ite_lt m _ fun _ _ _ hji => by simp [not_lt.mpr hji]

private theorem neg_wellFormed {R : Type*} [Zero R] [Neg R] (G : GeneralNoncommABPData R) :
    G.neg.WellFormed :=
  wellFormed_of_upperTri (negMat_upperTri _ _) fun _ => negMat_upperTri _ _

private theorem addMat_upperTri {R : Type*} [AddZeroClass R] (n1 n2 : ℕ)
    (M₁ M₂ : List (List R)) :
    UpperTriMat (n1 + n2 + 2) (GeneralNoncommABPData.addMat n1 n2 M₁ M₂) :=
  upperTriMat_of_ite_lt (n1 + n2 + 2) _ fun _ _ _ hji => by
    simp [GeneralNoncommABPData.addMatEntry, not_lt.mpr hji]

/-- Direct-sum addition of two `GeneralNoncommABPData` values is always well-formed. -/
theorem GeneralNoncommABPData.add_wellFormed {R : Type*} [AddZeroClass R]
    (A B : GeneralNoncommABPData R) : (A.add B).WellFormed :=
  wellFormed_of_upperTri (addMat_upperTri _ _ _ _) fun _ => addMat_upperTri _ _ _ _

/-- Generic equality criterion for binary matrix-combining operations on `GeneralNoncommABPData`. -/
theorem toGeneralNoncommABP_binOp_eq {R : Type*} [CommSemiring R] {n iOut : ℕ}
    {cA cB : List (List R)} {vA vB : List (List (List R))}
    {matOp : List (List R) → List (List R) → List (List R)}
    {out : GeneralNoncommABP R (Fin n)} (hi : iOut = out.inner)
    (hc : ∀ i j : Fin (iOut + 2),
      (if i.val < j.val then ((matOp cA cB).getD i.val []).getD j.val 0 else 0) =
        out.constWeight ⟨i.val, hi ▸ i.isLt⟩ ⟨j.val, hi ▸ j.isLt⟩)
    (hv : ∀ (x : Fin n) (i j : Fin (iOut + 2)),
      (if i.val < j.val then
          ((matOp (vA.getD x.val []) (vB.getD x.val [])).getD i.val []).getD j.val 0 else 0) =
        out.varWeight x ⟨i.val, hi ▸ i.isLt⟩ ⟨j.val, hi ▸ j.isLt⟩) :
    (GeneralNoncommABPData.mk n iOut (matOp cA cB)
      ((List.range n).map fun x => matOp (vA.getD x []) (vB.getD x []))).toGeneralNoncommABP =
      out := by
  refine GeneralNoncommABP.ext_fields hi hc fun x i j => ?_
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP,
    GeneralNoncommABPData.toGeneralNoncommABPWith, id_eq, Matrix.of_apply]
  rw [getD_range_map_lt _ _ x.isLt]
  exact hv x i j

private theorem negMat_entry_eq {R : Type*} [Ring R] {m : ℕ} (M : List (List R))
    (i j : Fin (m + 2)) :
    (if i.val < j.val then ((negMat (m + 2) M).getD i.val []).getD j.val 0 else 0) =
      if i = 0 then (-1 : R) * (if i.val < j.val then (M.getD i.val []).getD j.val 0 else 0)
      else if i.val < j.val then (M.getD i.val []).getD j.val 0 else 0 := by
  by_cases hij : i.val < j.val
  · dsimp only [negMat]
    rw [getD_range_map_lt _ _ i.isLt, getD_range_map_lt _ _ j.isLt]
    by_cases hi0 : i = 0
    · subst hi0
      have hjpos : 0 < j.val := hij
      simp only [Fin.val_zero, hjpos, beq_self_eq_true, ↓reduceIte, neg_one_mul]
    · have hi0v : i.val ≠ 0 := Fin.val_ne_of_ne hi0
      simp only [hij, hi0, beq_false_of_ne hi0v, Bool.false_eq_true, ↓reduceIte]
  · simp only [hij, ↓reduceIte, mul_zero, ite_self]

private theorem toGeneralNoncommABP_neg {R : Type*} [CommRing R]
    {G : GeneralNoncommABPData R} :
    G.neg.toGeneralNoncommABP = G.toGeneralNoncommABP.smul (-1 : R) := by
  refine GeneralNoncommABP.ext_fields rfl (fun i j => negMat_entry_eq G.constRows i j)
    (fun x i j => ?_)
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP,
    GeneralNoncommABPData.toGeneralNoncommABPWith, id_eq, GeneralNoncommABP.smul, Matrix.of_apply]
  rw [getD_range_map_lt _ _ x.isLt]
  exact negMat_entry_eq (m := G.inner) (G.varMats.getD x.val []) i j

private theorem addMat_entry_eq {R : Type*} [CommSemiring R] {n1 n2 : ℕ}
    {M₁ M₂ : List (List R)} {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) R}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) R}
    (h1 : ∀ i j : Fin (n1 + 2), W₁ i j = (M₁.getD i.val []).getD j.val 0)
    (h2 : ∀ i j : Fin (n2 + 2), W₂ i j = (M₂.getD i.val []).getD j.val 0)
    (i j : Fin (n1 + n2 + 2)) :
    (if i.val < j.val then
        ((GeneralNoncommABPData.addMat n1 n2 M₁ M₂).getD i.val []).getD j.val 0
      else 0) = GeneralNoncommABP.addEntry W₁ W₂ i j := by
  dsimp only [GeneralNoncommABP.addEntry]
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceIte]
    dsimp only [GeneralNoncommABPData.addMat]
    rw [getD_range_map_lt _ _ i.isLt, getD_range_map_lt _ _ j.isLt]
    simp only [GeneralNoncommABPData.addMatEntry, hij, ↓reduceIte, beq_iff_eq, Nat.lt_succ_iff]
    split_ifs <;> simp [h1, h2]
  · simp only [hij, ↓reduceIte]

/-- Interpretation commutes with direct-sum addition on well-formed `GeneralNoncommABPData`. -/
theorem toGeneralNoncommABP_add_eq {R : Type*} [CommSemiring R] (n iA iB : ℕ)
    (cA cB : List (List R)) (vA vB : List (List (List R)))
    (hA : (GeneralNoncommABPData.mk n iA cA vA).WellFormed)
    (hB : (GeneralNoncommABPData.mk n iB cB vB).WellFormed) :
    ((GeneralNoncommABPData.mk n iA cA vA).add
        (GeneralNoncommABPData.mk n iB cB vB)).toGeneralNoncommABP =
      (GeneralNoncommABPData.mk n iA cA vA).toGeneralNoncommABP.add
        (GeneralNoncommABPData.mk n iB cB vB).toGeneralNoncommABP := by
  let A := GeneralNoncommABPData.mk n iA cA vA
  let B := GeneralNoncommABPData.mk n iB cB vB
  exact toGeneralNoncommABP_binOp_eq (cA := cA) (cB := cB) (vA := vA) (vB := vB)
    (A.toGeneralNoncommABP.add_inner B.toGeneralNoncommABP).symm
    (fun i j =>
      (addMat_entry_eq (A.constWeight_eq hA) (B.constWeight_eq hB) i j).trans
        (A.toGeneralNoncommABP.add_constWeight_apply B.toGeneralNoncommABP i j).symm)
    (fun x i j =>
      (addMat_entry_eq (A.varWeight_eq hA x) (B.varWeight_eq hB x) i j).trans
        (A.toGeneralNoncommABP.add_varWeight_apply B.toGeneralNoncommABP x i j).symm)

/-- Transfer `toGeneralNoncommABP.polynomial` through eta-expansion when `G.numVars = n`. -/
theorem GeneralNoncommABPData.polynomial_mk_eq {R : Type*} [CommSemiring R] (n : ℕ)
    {G : GeneralNoncommABPData R} {H : GeneralNoncommABP R (Fin n)} (hn : G.numVars = n)
    (h : G.toGeneralNoncommABP = hn.symm ▸ H) :
    (GeneralNoncommABPData.mk n G.inner G.constRows G.varMats).toGeneralNoncommABP.polynomial =
      H.polynomial := by
  cases G
  cases hn
  exact congrArg GeneralNoncommABP.polynomial h

/-- Equivalence checker on `GeneralNoncommABPPairData R` built from any PIT decider `isZero` via
direct-sum subtraction `P.lhs + (-P.rhs)`. -/
def razShpilkaGeneralDataEquivOf {R : Type*} [Ring R] [BEq R]
    (isZero : GeneralNoncommABPData R → Bool) (P : GeneralNoncommABPPairData R) : Bool :=
  P.lhs.checkWellFormed && P.rhs.checkWellFormed && isZero P.subData

/-- Correctness of `razShpilkaGeneralDataEquivOf isZero` whenever `isZero` decides general PIT over
a commutative ring `R`. -/
theorem razShpilkaGeneralDataEquivOf_eq_true_iff {R : Type*} [CommRing R] [BEq R] [LawfulBEq R]
    {isZero : GeneralNoncommABPData R → Bool}
    (his : ∀ G : GeneralNoncommABPData R,
      isZero G = true ↔ G.WellFormed ∧ G.toGeneralNoncommABP.polynomial = 0)
    (P : GeneralNoncommABPPairData R) :
    razShpilkaGeneralDataEquivOf isZero P = true ↔
      P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
        P.lhs.toGeneralNoncommABP.polynomial = P.rhs.toGeneralNoncommABP.polynomial := by
  dsimp only [razShpilkaGeneralDataEquivOf]
  rw [Bool.and_eq_true, Bool.and_eq_true, P.lhs.checkWellFormed_eq_true_iff,
    P.rhs.checkWellFormed_eq_true_iff, his]
  dsimp only [GeneralNoncommABPPairData.subData]
  have hwf : (P.lhs.add P.rhs.neg).WellFormed := GeneralNoncommABPData.add_wellFormed _ _
  have hpoly : ∀ (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed),
      (P.lhs.add P.rhs.neg).toGeneralNoncommABP.polynomial =
        P.lhs.toGeneralNoncommABP.polynomial - P.rhs.toGeneralNoncommABP.polynomial := by
    intro hL hR
    have hadd := toGeneralNoncommABP_add_eq P.numVars P.lhsInner P.rhs.neg.inner P.lhsConstRows
      P.rhs.neg.constRows P.lhsVarMats P.rhs.neg.varMats hL (neg_wellFormed P.rhs)
    refine (congrArg (GeneralNoncommABP.polynomial (X := Fin P.numVars)) hadd).trans ?_
    rw [GeneralNoncommABP.polynomial_add,
      GeneralNoncommABPData.polynomial_mk_eq P.numVars rfl (toGeneralNoncommABP_neg (G := P.rhs)),
      GeneralNoncommABP.polynomial_smul, neg_one_smul, ← sub_eq_add_neg]
  exact ⟨fun ⟨⟨hL, hR⟩, _, hzero⟩ => ⟨hL, hR, sub_eq_zero.mp ((hpoly hL hR).symm.trans hzero)⟩,
    fun ⟨hL, hR, heq⟩ => ⟨⟨hL, hR⟩, hwf, (hpoly hL hR).trans (sub_eq_zero.mpr heq)⟩⟩

private theorem addMat_polyTimeOf {R α : Type} [AddZeroClass R] {encR : R ↪ List Bool}
    {encIn : α ↪ List Bool}
    (hadd : ComputableInPolyTime (fun q : R × R => q.1 + q.2) (encProd encR encR) encR)
    {n1 n2 : α → ℕ} {M₁ M₂ : α → List (List R)}
    (hn1 : ComputableInPolyTime n1 encIn encUnary)
    (hn2 : ComputableInPolyTime n2 encIn encUnary)
    (hM1 : ComputableInPolyTime M₁ encIn (encList (encList encR)))
    (hM2 : ComputableInPolyTime M₂ encIn (encList (encList encR))) :
    ComputableInPolyTime
      (fun q => GeneralNoncommABPData.addMat (n1 q) (n2 q) (M₁ q) (M₂ q))
      encIn (encList (encList encR)) := by
  have hadd' : ∀ {β : Type} {e : β ↪ List Bool} {f g : β → R},
      ComputableInPolyTime f e encR → ComputableInPolyTime g e encR →
      ComputableInPolyTime (fun b => f b + g b) e encR := fun hf hg => hadd.comp (hf.prod hg)
  have hent : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ =>
        GeneralNoncommABPData.addMatEntry (n1 q.1.1) (n2 q.1.1) (M₁ q.1.1) (M₂ q.1.1) q.1.2 q.2)
      (encProd (encProd encIn encUnary) encUnary) encR := by
    unfold GeneralNoncommABPData.addMatEntry
    refine ComputableInPolyTime.ite_decide (by polytime) ?_ (by polytime)
    refine ComputableInPolyTime.ite (by polytime) ?_ (by polytime)
    refine ComputableInPolyTime.ite_decide (by polytime) (by polytime) ?_
    exact ComputableInPolyTime.ite_decide (by polytime) (by polytime)
      (hadd' (by polytime) (by polytime))
  exact ComputableInPolyTime.mapWithInput (by polytime)
    (ComputableInPolyTime.mapWithInput (by polytime) hent)

/-- Polynomial-time computability of `GeneralNoncommABPData.add` for any coefficient encoding with
polynomial-time addition. -/
theorem generalAdd_polyTimeOf {R α : Type} [AddZeroClass R] {encR : R ↪ List Bool}
    {encIn : α ↪ List Bool}
    (hadd : ComputableInPolyTime (fun q : R × R => q.1 + q.2) (encProd encR encR) encR)
    {A B : α → GeneralNoncommABPData R}
    (hA : ComputableInPolyTime A encIn (encGeneralNoncommABPDataWith R encR))
    (hB : ComputableInPolyTime B encIn (encGeneralNoncommABPDataWith R encR)) :
    ComputableInPolyTime (fun q => (A q).add (B q))
      encIn (encGeneralNoncommABPDataWith R encR) := by
  unfold GeneralNoncommABPData.add
  exact encGeneralNoncommABPDataWith_mk_polyTime R encR (by polytime) (by polytime)
    (addMat_polyTimeOf hadd (by polytime) (by polytime) (by polytime) (by polytime))
    (ComputableInPolyTime.mapWithInput (by polytime)
      (addMat_polyTimeOf hadd (by polytime) (by polytime) (by polytime) (by polytime)))

/-- Polynomial-time computability of `razShpilkaGeneralDataEquivOf isZero` for any coefficient
encoding `encR` with polynomial-time zero test, addition, and negation. -/
theorem razShpilkaGeneralDataEquivOf_polyTime {R : Type} [Ring R] [BEq R] (encR : R ↪ List Bool)
    {isZero : GeneralNoncommABPData R → Bool}
    (his : ComputableInPolyTime isZero (encGeneralNoncommABPDataWith R encR) encBool)
    (hzero : ComputableInPolyTime (fun x : R => x == 0) encR encBool)
    (hadd : ComputableInPolyTime (fun q : R × R => q.1 + q.2) (encProd encR encR) encR)
    (hneg : ComputableInPolyTime (fun x : R => -x) encR encR) :
    ComputableInPolyTime (razShpilkaGeneralDataEquivOf isZero)
      (encGeneralNoncommABPPairDataWith R encR) encBool := by
  have hnegM : ∀ {α : Type} {encIn : α ↪ List Bool} {m : α → ℕ} {M : α → List (List R)},
      ComputableInPolyTime m encIn encUnary →
      ComputableInPolyTime M encIn (encList (encList encR)) →
      ComputableInPolyTime (fun a => negMat (m a) (M a)) encIn (encList (encList encR)) :=
    fun hm hM => ComputableInPolyTime.mapWithInput (by polytime)
      (ComputableInPolyTime.mapWithInput (by polytime)
        (ComputableInPolyTime.ite_decide (by polytime)
          (ComputableInPolyTime.ite (by polytime) (hneg.comp (by polytime)) (by polytime))
          (by polytime)))
  have hwf := GeneralNoncommABPData.checkWellFormed_polyTime R encR hzero
  have hsub : ComputableInPolyTime (GeneralNoncommABPPairData.subData (R := R))
      (encGeneralNoncommABPPairDataWith R encR) (encGeneralNoncommABPDataWith R encR) :=
    generalAdd_polyTimeOf hadd
      (encGeneralNoncommABPDataWith_mk_polyTime R encR (by polytime) (by polytime)
        (by polytime) (by polytime))
      (encGeneralNoncommABPDataWith_mk_polyTime R encR (by polytime) (by polytime)
        (hnegM (by polytime) (by polytime))
        (ComputableInPolyTime.mapWithInput (by polytime) (hnegM (by polytime) (by polytime))))
  unfold razShpilkaGeneralDataEquivOf
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((hwf.comp (by polytime [GeneralNoncommABPPairData.lhs])).prod
        (hwf.comp (by polytime [GeneralNoncommABPPairData.rhs])))).prod
      (his.comp hsub))

/-- Language of well-formed general non-commutative ABP pairs `(A, B)` computing the same
polynomial over `ZMod p`. -/
@[expose] def GeneralNoncommABPEquiv (p : ℕ) : Set (GeneralNoncommABPPairData (ZMod p)) :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toGeneralNoncommABP.polynomial = P.rhs.toGeneralNoncommABP.polynomial }

/-- **Native polynomial-time Raz–Shpilka equivalence test for general non-commutative ABPs**
over `ZMod p`. -/
def razShpilkaGeneralDataEquiv {p : ℕ} [Fact p.Prime]
    (P : GeneralNoncommABPPairData (ZMod p)) : Bool :=
  razShpilkaGeneralDataEquivOf razShpilkaGeneralDataIsZero P

/-- Correctness of the native general-ABP equivalence decider `razShpilkaGeneralDataEquiv`. -/
theorem razShpilkaGeneralDataEquiv_eq_true_iff {p : ℕ} [Fact p.Prime]
    (P : GeneralNoncommABPPairData (ZMod p)) :
    razShpilkaGeneralDataEquiv P = true ↔ P ∈ GeneralNoncommABPEquiv p :=
  razShpilkaGeneralDataEquivOf_eq_true_iff razShpilkaGeneralDataIsZero_eq_true_iff P

/-- Polynomial-time computability of `GeneralNoncommABPData.add` over `ZMod p`. -/
@[local fun_prop]
theorem generalAdd_polyTime {p : ℕ} [Fact p.Prime] {α : Type} {encIn : α ↪ List Bool}
    {A B : α → GeneralNoncommABPData (ZMod p)}
    (hA : ComputableInPolyTime A encIn (encGeneralNoncommABPData p))
    (hB : ComputableInPolyTime B encIn (encGeneralNoncommABPData p)) :
    ComputableInPolyTime (fun q => (A q).add (B q))
      encIn (encGeneralNoncommABPData p) :=
  generalAdd_polyTimeOf (by polytime) hA hB

/-- Polynomial-time computability of `razShpilkaGeneralDataEquiv`. -/
@[local fun_prop]
theorem razShpilkaGeneralDataEquiv_polyTime {p : ℕ} [Fact p.Prime] :
    ComputableInPolyTime (razShpilkaGeneralDataEquiv (p := p))
      (encGeneralNoncommABPPairData p) encBool :=
  razShpilkaGeneralDataEquivOf_polyTime (encZMod p) razShpilkaGeneralDataIsZero_polyTime
    (by polytime) (by polytime) (by polytime)

end GeneralEquiv

end GeneralNoncommABPPolyTime

end Cslib.Circuits.Arithmetic
