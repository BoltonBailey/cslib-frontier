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
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time deciders for serialized general non-commutative ABP PIT

This file provides the serialized encodings, decision procedures, correctness proofs, and
`ComputableInPolyTime` certificates for **Raz–Shpilka PIT and equivalence of general (unlayered,
non-homogeneous) non-commutative ABPs** over each fixed prime field `ZMod p` (`[Fact p.Prime]`),
backing the `Cslib.Complexity.P` membership headlines in `RazShpilkaPIT.lean`:

* **Serialized general ABPs (`GeneralNoncommABPData`, `GeneralNoncommABPPairData`)**: unary
  structural encodings (`encUnary`) for `numVars` and `inner`, paired with binary `ZMod p`
  encodings (`encZMod p`) for strictly upper-triangular transition matrices (`ZModUpperTriMat`,
  `GeneralNoncommABPData.WellFormed`).
* **Native nilpotent closure & homogenization**: computes `T = ∑ r < N, C ^ r` via Horner
  iteration (`constClosureData`), builds `T * V_x` and `T * V_x * T`, and invokes layered
  `razShpilkaDataIsZero` across degrees `1 .. inner + 1`.
* **Languages and polynomial-time deciders**: `GeneralNoncommABPPIT p` /
  `razShpilkaGeneralDataIsZero` and `GeneralNoncommABPEquiv p` / `razShpilkaGeneralDataEquiv`
  (assembled into `Cslib.Complexity.P` membership theorems in `RazShpilkaPIT.lean`).

## Main definitions

* `Cslib.Circuits.Arithmetic.GeneralNoncommABPData`, `encGeneralNoncommABPData`,
  `GeneralNoncommABPPairData`, `encGeneralNoncommABPPairData`: serialized general ABPs and pairs.
* `Cslib.Circuits.Arithmetic.ZModUpperTriMat`, `GeneralNoncommABPData.WellFormed`,
  `checkUpperTriMat`, `GeneralNoncommABPData.checkWellFormed`: strict upper-triangularity
  predicates and checkers.
* `Cslib.Circuits.Arithmetic.GeneralNoncommABPPIT`, `razShpilkaGeneralDataIsZero`,
  `GeneralNoncommABPEquiv`, `razShpilkaGeneralDataEquiv`: deciders and languages for general PIT
  and equivalence.

## Main results

* `Cslib.Circuits.Arithmetic.razShpilkaGeneralDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralDataIsZero_polyTime`: correctness and polynomial-time
  computability for general non-commutative ABP PIT.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralDataEquiv_polyTime`: correctness and polynomial-time
  computability for general non-commutative ABP equivalence.

## Implementation notes

* `ZModUpperTriMat` and `GeneralNoncommABPData.WellFormed` are `Prop`-valued `structure`s with
  named fields, eliminating positional projection chains across both this module and
  `RazShpilkaPIT.Formula`.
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

/-- Serializable representation of a general (unlayered) non-commutative ABP over `ZMod p`. -/
structure GeneralNoncommABPData (p : ℕ) where
  /-- Number of input variables `n`. -/
  numVars : ℕ
  /-- Number of internal vertices (`inner + 2` total vertices). -/
  inner : ℕ
  /-- Constant-weight transition matrix of shape `(inner + 2) × (inner + 2)`. -/
  constRows : List (List (ZMod p))
  /-- Per-variable transition matrices `varMats[x][i][j]`. -/
  varMats : List (List (List (ZMod p)))
  deriving Repr

/-- Encoding of serialized general ABP `GeneralNoncommABPData p` (`numVars` and `inner` in unary
via `encUnary`; `ZMod p` entries in binary via `encZMod p`). -/
enc_structure encGeneralNoncommABPData (p : ℕ) : GeneralNoncommABPData p where
  numVars : encUnary,
  inner : encUnary,
  constRows : (encZModMat p),
  varMats : (encZModMatList p)

/-- Serializable pair of general non-commutative ABPs sharing `numVars` over `ZMod p`. -/
structure GeneralNoncommABPPairData (p : ℕ) where
  /-- Shared number of variables `n`. -/
  numVars : ℕ
  /-- Left ABP internal vertex count. -/
  lhsInner : ℕ
  /-- Left ABP constant-weight matrix. -/
  lhsConstRows : List (List (ZMod p))
  /-- Left ABP variable transition matrices. -/
  lhsVarMats : List (List (List (ZMod p)))
  /-- Right ABP internal vertex count. -/
  rhsInner : ℕ
  /-- Right ABP constant-weight matrix. -/
  rhsConstRows : List (List (ZMod p))
  /-- Right ABP variable transition matrices. -/
  rhsVarMats : List (List (List (ZMod p)))
  deriving Repr

/-- Encoding of serialized general ABP pair `GeneralNoncommABPPairData p` (`numVars`, `lhsInner`,
`rhsInner` in unary via `encUnary`; `ZMod p` entries in binary via `encZMod p`). -/
enc_structure encGeneralNoncommABPPairData (p : ℕ) : GeneralNoncommABPPairData p where
  numVars : encUnary,
  lhsInner : encUnary,
  lhsConstRows : (encZModMat p),
  lhsVarMats : (encZModMatList p),
  rhsInner : encUnary,
  rhsConstRows : (encZModMat p),
  rhsVarMats : (encZModMatList p)

attribute [local fun_prop] zmod_add_polyTime zmod_sub_polyTime zmod_mul_polyTime
  zmod_neg_polyTime polytime_getElem?_getD razShpilkaDataIsZero_polyTime

attribute [local aesop safe apply (rule_sets := [PolyTime])]
  encNoncommABPDataWith_mk_polyTime encGeneralNoncommABPData_mk_polyTime
  encGeneralNoncommABPPairData_mk_polyTime razShpilkaDataIsZero_comp_polyTime

/-! ### Semantics and strict upper-triangularity well-formedness -/

section GeneralNoncommABPPolyTime

/-- Interpret a serialized `GeneralNoncommABPData p` as a formal `GeneralNoncommABP (ZMod p)
(Fin G.numVars)`. Off-upper-triangular entries in raw input are zeroed out so topological
ordering holds unconditionally and matches raw entries on every well-formed input. -/
@[expose] def GeneralNoncommABPData.toGeneralNoncommABP {p : ℕ}
    (G : GeneralNoncommABPData p) : GeneralNoncommABP (ZMod p) (Fin G.numVars) where
  inner := G.inner
  constWeight := Matrix.of fun i j =>
    if i.val < j.val then (G.constRows.getD i.val []).getD j.val 0 else 0
  varWeight x := Matrix.of fun i j =>
    if i.val < j.val then ((G.varMats.getD x.val []).getD i.val []).getD j.val 0 else 0
  constWeight_eq_zero i j hji := by simp [not_lt.mpr hji]
  varWeight_eq_zero x i j hji := by simp [not_lt.mpr hji]

/-- Dimension and strict upper triangularity predicate for an `m × m` matrix over `ZMod p`. -/
structure ZModUpperTriMat (p m : ℕ) (M : List (List (ZMod p))) : Prop where
  /-- Matrix has `m` rows. -/
  length_eq : M.length = m
  /-- Every row has length `m`. -/
  row_length_eq : ∀ r ∈ M, r.length = m
  /-- Entries on and below the main diagonal vanish. -/
  strictUpperTri : ∀ i j, i < m → j ≤ i → (M.getD i []).getD j 0 = 0

/-- Dimension and strict upper triangularity well-formedness predicate for
`GeneralNoncommABPData p`. -/
structure GeneralNoncommABPData.WellFormed {p : ℕ} (G : GeneralNoncommABPData p) : Prop where
  /-- Constant-weight matrix is strictly upper triangular of shape `(inner + 2) × (inner + 2)`. -/
  constRows_upperTri : ZModUpperTriMat p (G.inner + 2) G.constRows
  /-- One variable-weight matrix is supplied per variable. -/
  varMats_length : G.varMats.length = G.numVars
  /-- Each variable-weight matrix is strictly upper triangular of shape
  `(inner + 2) × (inner + 2)`. -/
  varMats_upperTri : ∀ M ∈ G.varMats, ZModUpperTriMat p (G.inner + 2) M

/-- Boolean checker for strict upper triangularity and square `m × m` shape. -/
@[expose] def checkUpperTriMat {p : ℕ} [Fact p.Prime] (m : ℕ)
    (M : List (List (ZMod p))) : Bool :=
  (M.length == m) &&
  (List.range m).all fun i =>
    let row := M.getD i []
    (row.length == m) &&
    (List.range (i + 1)).all fun j => row.getD j 0 == 0

/-- `checkUpperTriMat m M = true` iff `ZModUpperTriMat p m M`. -/
theorem checkUpperTriMat_eq_true_iff {p : ℕ} [Fact p.Prime] (m : ℕ)
    (M : List (List (ZMod p))) :
    checkUpperTriMat m M = true ↔ ZModUpperTriMat p m M := by
  dsimp only [checkUpperTriMat]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun r hr => ?_, fun i j hi hji => ?_⟩
    · rw [List.mem_iff_getElem] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      have hlt : i < m := by omega
      have hr' := (hall i hlt).1
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr'
    · exact (hall i hi).2 j (Nat.lt_succ_of_le hji)
  · intro h
    refine ⟨h.length_eq, fun i hi =>
      ⟨?_, fun j hj => h.strictUpperTri i j hi (Nat.lt_succ_iff.mp hj)⟩⟩
    have hi' : i < M.length := h.length_eq ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact h.row_length_eq _ (List.getElem_mem hi')

/-- Boolean well-formedness checker for `GeneralNoncommABPData p`. -/
@[expose] def GeneralNoncommABPData.checkWellFormed {p : ℕ} [Fact p.Prime]
    (G : GeneralNoncommABPData p) : Bool :=
  checkUpperTriMat (G.inner + 2) G.constRows &&
  (G.varMats.length == G.numVars) &&
  G.varMats.all (checkUpperTriMat (G.inner + 2))

/-- `G.checkWellFormed = true` iff `G.WellFormed`. -/
theorem GeneralNoncommABPData.checkWellFormed_eq_true_iff {p : ℕ} [Fact p.Prime]
    (G : GeneralNoncommABPData p) :
    G.checkWellFormed = true ↔ G.WellFormed := by
  dsimp only [GeneralNoncommABPData.checkWellFormed]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, checkUpperTriMat_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · intro h
    exact ⟨⟨h.constRows_upperTri, h.varMats_length⟩, h.varMats_upperTri⟩

/-- Language of well-formed general (unlayered) non-commutative ABPs over `ZMod p` computing
the zero polynomial. -/
@[expose] def GeneralNoncommABPPIT (p : ℕ) : Set (GeneralNoncommABPData p) :=
  { G | G.WellFormed ∧ G.toGeneralNoncommABP.polynomial = 0 }

/-- On well-formed `G`, `G.toGeneralNoncommABP.constWeight` matches raw `G.constRows` entries. -/
theorem GeneralNoncommABPData.constWeight_eq {p : ℕ} {G : GeneralNoncommABPData p}
    (hG : G.WellFormed) (i j : Fin (G.inner + 2)) :
    G.toGeneralNoncommABP.constWeight i j = (G.constRows.getD i.val []).getD j.val 0 := by
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · exact (hG.constRows_upperTri.strictUpperTri i.val j.val i.isLt (not_lt.mp hij)).symm

/-- On well-formed `G`, `G.toGeneralNoncommABP.varWeight` matches raw `G.varMats` entries. -/
theorem GeneralNoncommABPData.varWeight_eq {p : ℕ} {G : GeneralNoncommABPData p}
    (hG : G.WellFormed) (x : Fin G.numVars) (i j : Fin (G.inner + 2)) :
    G.toGeneralNoncommABP.varWeight x i j =
      ((G.varMats.getD x.val []).getD i.val []).getD j.val 0 := by
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · have hx' : x.val < G.varMats.length := hG.varMats_length.symm ▸ x.isLt
    have hM : ZModUpperTriMat p (G.inner + 2) (G.varMats.getD x.val []) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
      exact hG.varMats_upperTri _ (List.getElem_mem hx')
    exact (hM.strictUpperTri i.val j.val i.isLt (not_lt.mp hij)).symm

/-! ### Native nilpotent closure, homogenization, PIT, and equivalence in `P` -/

section GeneralAlgorithms

variable {p : ℕ} [Fact p.Prime]

/-- Zero `m × m` matrix over `ZMod p`. -/
private def matZeroData (p : ℕ) [Fact p.Prime] (m : ℕ) : List (List (ZMod p)) :=
  List.replicate m (List.replicate m 0)

/-- `m × m` identity matrix over `ZMod p`. -/
private def matIdData (p : ℕ) [Fact p.Prime] (m : ℕ) : List (List (ZMod p)) :=
  (List.range m).map fun i => (List.range m).map fun j => if i == j then 1 else 0

/-- Entrywise sum of two `m × m` matrices over `ZMod p`. -/
private def matAddData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).map fun i =>
    (List.range m).map fun j => (A.getD i []).getD j 0 + (B.getD i []).getD j 0

/-- Entry `(i, j)` of the `m × m` matrix product `A * B` over `ZMod p`. -/
private def matMulEntryData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) (i j : ℕ) : ZMod p :=
  (List.range m).foldl (fun acc k => acc + (A.getD i []).getD k 0 * (B.getD k []).getD j 0) 0

/-- `m × m` matrix product `A * B` over `ZMod p`. -/
private def matMulData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).map fun i => (List.range m).map fun j => matMulEntryData p m A B i j

/-- One Horner iteration `T ↦ I + C * T` for computing the nilpotent closure `∑ r < m, C^r`. -/
private def constClosureStep (p : ℕ) [Fact p.Prime] (m : ℕ)
    (C T : List (List (ZMod p))) (_k : ℕ) : List (List (ZMod p)) :=
  matAddData p m (matIdData p m) (matMulData p m C T)

/-- Concrete nilpotent closure `∑ r < m, C ^ r` for an `m × m` matrix `C` over `ZMod p`. -/
private def constClosureData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (C : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).foldl (constClosureStep p m C) (matZeroData p m)

/-- Precomputed per-variable step matrices `T * V_x` for homogenization of `G`. -/
private def generalStepMats (p : ℕ) [Fact p.Prime] (G : GeneralNoncommABPData p) :
    List (List (List (ZMod p))) :=
  let N := G.inner + 2
  let T := constClosureData p N G.constRows
  (List.range G.numVars).map fun x => matMulData p N T (G.varMats.getD x [])

/-- Precomputed per-variable last-layer matrices `T * V_x * T` for homogenization of `G`. -/
private def generalLastMats (p : ℕ) [Fact p.Prime] (G : GeneralNoncommABPData p) :
    List (List (List (ZMod p))) :=
  let N := G.inner + 2
  let T := constClosureData p N G.constRows
  let stepMats := generalStepMats p G
  (List.range G.numVars).map fun x => matMulData p N (stepMats.getD x []) T

/-- Transition matrix at layer `k` for variable `x` in the degree-`d` homogenization of a
general ABP with precomputed `stepM = T * V_x` and `lastM = T * V_x * T`. -/
private def generalLayerDataMat (p : ℕ) [Fact p.Prime] (inner d k : ℕ)
    (stepM lastM : List (List (ZMod p))) : List (List (ZMod p)) :=
  if d == 1 then
    [[(lastM.getD 0 []).getD (inner + 1) 0]]
  else if k == 0 then
    [(List.range inner).map fun j => (stepM.getD 0 []).getD (j + 1) 0]
  else if k + 1 == d then
    (List.range inner).map fun i => [(lastM.getD (i + 1) []).getD (inner + 1) 0]
  else
    (List.range inner).map fun i =>
      (List.range inner).map fun j => (stepM.getD (i + 1) []).getD (j + 1) 0

/-- Concrete degree-`d` layered homogenization (`1 ≤ d`) from precomputed `stepMats` and
`lastMats`. -/
private def generalToLayeredData (p : ℕ) [Fact p.Prime] (n inner d : ℕ)
    (stepMats lastMats : List (List (List (ZMod p)))) : NoncommABPData (ZMod p) where
  numVars := n
  degree := d
  widths := (List.range (d + 1)).map fun k => if (k == 0) || (k == d) then 1 else inner
  weights := (List.range d).map fun k =>
    (List.range n).map fun x =>
      generalLayerDataMat p inner d k (stepMats.getD x []) (lastMats.getD x [])

/-- **Native polynomial-time Raz–Shpilka PIT for general non-commutative ABPs** over
`ZMod p`: checks strict upper triangularity, zero constant term via the nilpotent closure
`T = ∑ r < N, C ^ r`, and layered Raz–Shpilka PIT for every positive degree `1 ≤ d ≤ inner + 1`. -/
def razShpilkaGeneralDataIsZero {p : ℕ} [Fact p.Prime]
    (G : GeneralNoncommABPData p) : Bool :=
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

private theorem matZeroData_shape (m : ℕ) :
    (matZeroData p m).length = m ∧ ∀ r ∈ matZeroData p m, r.length = m := by
  dsimp only [matZeroData]
  refine ⟨List.length_replicate, fun r hr => ?_⟩
  rw [List.mem_replicate] at hr
  rw [hr.2, List.length_replicate]

private theorem matZeroData_entry {m i j : ℕ} :
    ((matZeroData p m).getD i []).getD j 0 = 0 := by
  dsimp only [matZeroData]
  by_cases hi : i < m <;> by_cases hj : j < m <;>
    simp [List.getD_eq_getElem?_getD, hi, hj]

private theorem matAddData_shape (m : ℕ) (A B : List (List (ZMod p))) :
    (matAddData p m A B).length = m ∧ ∀ r ∈ matAddData p m A B, r.length = m := by
  dsimp only [matAddData]
  refine ⟨by simp, fun r hr => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
  simp

private theorem matAddData_entry {m : ℕ} (A B : List (List (ZMod p)))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    ((matAddData p m A B).getD i []).getD j 0 =
      (A.getD i []).getD j 0 + (B.getD i []).getD j 0 := by
  dsimp only [matAddData]
  rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ hj]

private theorem matIdData_entry {m i j : ℕ} (hi : i < m) (hj : j < m) :
    ((matIdData p m).getD i []).getD j 0 = if i = j then 1 else 0 := by
  dsimp only [matIdData]
  rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ hj]
  simp

private theorem matMulData_entry {m : ℕ} (A B : List (List (ZMod p)))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    ((matMulData p m A B).getD i []).getD j 0 =
      ∑ k : Fin m, (A.getD i []).getD k.val 0 * (B.getD k.val []).getD j 0 := by
  dsimp only [matMulData, matMulEntryData]
  rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ hj, sum_range_eq_foldl_zmod]
  exact Fin.sum_univ_eq_sum_range
    (fun k => (A.getD i []).getD k 0 * (B.getD k []).getD j 0) m |>.symm

private theorem constClosureData_eq {m : ℕ} {M : List (List (ZMod p))}
    {C : Matrix (Fin m) (Fin m) (ZMod p)}
    (hC : ∀ i j : Fin m, C i j = (M.getD i.val []).getD j.val 0) :
    ∀ (t : ℕ) (i j : Fin m),
      (((List.range t).foldl (constClosureStep p m M) (matZeroData p m)).getD i.val []).getD
          j.val 0 =
        (∑ r ∈ Finset.range t, C ^ r) i j := by
  intro t
  induction t with
  | zero =>
    intro i j
    rw [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, matZeroData_entry]
    rfl
  | succ t ih =>
    intro i j
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ', pow_zero, Matrix.add_apply, Matrix.one_apply,
      add_comm ((∑ k ∈ Finset.range t, C ^ (k + 1)) i j)]
    dsimp only [constClosureStep]
    rw [matAddData_entry _ _ i.isLt j.isLt, matIdData_entry i.isLt j.isLt,
      matMulData_entry _ _ i.isLt j.isLt]
    congr 1
    · by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Fin.val_ne_of_ne hij]
    · have hmul : (∑ k : Fin m,
          (M.getD i.val []).getD k.val 0 *
            (((List.range t).foldl (constClosureStep p m M)
                (matZeroData p m)).getD k.val []).getD j.val 0) =
          (C * ∑ r ∈ Finset.range t, C ^ r) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hC i k, ih k j]
      rw [hmul, Matrix.mul_sum, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← pow_succ']

private theorem constClosureData_apply {G : GeneralNoncommABPData p} (hG : G.WellFormed)
    (i j : Fin (G.toGeneralNoncommABP.inner + 2)) :
    ((constClosureData p (G.inner + 2) G.constRows).getD i.val []).getD j.val 0 =
      G.toGeneralNoncommABP.constClosure i j :=
  constClosureData_eq (G.constWeight_eq hG) (G.inner + 2) i j

private theorem generalStepMats_def (G : GeneralNoncommABPData p) :
    ((List.range G.numVars).map fun x =>
      matMulData p (G.inner + 2) (constClosureData p (G.inner + 2) G.constRows)
        (G.varMats.getD x [])) = generalStepMats p G := rfl

private theorem generalLastMats_def (G : GeneralNoncommABPData p) :
    ((List.range G.numVars).map fun x =>
      matMulData p (G.inner + 2) ((generalStepMats p G).getD x [])
        (constClosureData p (G.inner + 2) G.constRows)) = generalLastMats p G := rfl

private theorem stepMats_apply {G : GeneralNoncommABPData p} (hG : G.WellFormed)
    (x : Fin G.numVars) (i j : Fin (G.inner + 2)) :
    (((generalStepMats p G).getD x.val []).getD i.val []).getD j.val 0 =
      (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x) i j := by
  dsimp only [generalStepMats]
  have hmul : (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x) i j =
      ∑ k : Fin (G.inner + 2),
        G.toGeneralNoncommABP.constClosure i k * G.toGeneralNoncommABP.varWeight x k j :=
    Matrix.mul_apply
  rw [hmul, getD_range_map_lt _ _ x.isLt, matMulData_entry _ _ i.isLt j.isLt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [constClosureData_apply hG i k, G.varWeight_eq hG x k j]

private theorem lastMats_apply {G : GeneralNoncommABPData p} (hG : G.WellFormed)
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
  rw [hmul, getD_range_map_lt _ _ x.isLt, matMulData_entry _ _ i.isLt j.isLt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [stepMats_apply hG x i k, constClosureData_apply hG k j]

private theorem generalToLayeredData_wellFormed (n inner : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (stepMats lastMats : List (List (List (ZMod p)))) :
    (generalToLayeredData p n inner d stepMats lastMats).WellFormed := by
  refine ⟨by simp [generalToLayeredData], ?_, ?_, by simp [generalToLayeredData], ?_⟩
  · dsimp only [generalToLayeredData]
    rw [getD_range_map_lt _ _ (Nat.zero_lt_of_lt (by omega : 0 < d + 1))]
    simp
  · dsimp only [generalToLayeredData]
    rw [getD_range_map_lt _ _ (Nat.lt_succ_self d)]
    simp
  · intro k hk
    dsimp only [generalToLayeredData] at hk ⊢
    rw [getD_range_map_lt _ _ hk]
    refine ⟨by simp, fun M hM => ?_⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM
    rw [getD_range_map_lt _ _ (by omega : k < d + 1),
      getD_range_map_lt _ _ (by omega : k + 1 < d + 1)]
    dsimp only [generalLayerDataMat]
    by_cases hd1 : d = 1
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [hd1]
    · have hbd1 : (d == 1) = false := beq_false_of_ne hd1
      by_cases hk0 : k = 0
      · subst hk0
        simp [hbd1, beq_false_of_ne (by omega : 0 ≠ d), beq_false_of_ne (Ne.symm hd1)]
      · have hbk0 : (k == 0) = false := beq_false_of_ne hk0
        have hkd : (k == d) = false := beq_false_of_ne (by omega)
        by_cases hk1d : k + 1 = d
        · simp [hbd1, hbk0, hkd, hk1d]
        · simp [hbd1, hbk0, hkd, beq_false_of_ne hk1d]

private theorem generalToLayeredData_width_eq (G : GeneralNoncommABPData p)
    (stepMats lastMats : List (List (List (ZMod p)))) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (hk : k ≤ d) :
    (generalToLayeredData p G.numVars G.inner d stepMats lastMats).toNoncommABP.width k =
      (G.toGeneralNoncommABP.toNoncommABP d hd).width k := by
  set D := generalToLayeredData p G.numVars G.inner d stepMats lastMats
  rw [D.width_toNoncommABP_eq (generalToLayeredData_wellFormed _ _ hd _ _) k]
  dsimp only [D, generalToLayeredData]
  rw [getD_range_map_lt _ _ (by omega : k < d + 1)]
  match d, hd with
  | 1, _ => rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  | m + 2, _ =>
    by_cases h0 : k = 0
    · subst h0
      rfl
    · by_cases hm : k = m + 2
      · subst hm
        simp [GeneralNoncommABP.toNoncommABP]
      · simp [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP,
          h0, hm, beq_false_of_ne h0, beq_false_of_ne hm]

private theorem generalToLayeredData_weight_eq_ge_two {G : GeneralNoncommABPData p}
    (hG : G.WellFormed) (m : ℕ) (hd : 1 ≤ m + 2)
    {k : ℕ} (hk : k < m + 2) (x : Fin G.numVars) (i : ℕ)
    (hiD : i < (generalToLayeredData p G.numVars G.inner (m + 2)
      (generalStepMats p G) (generalLastMats p G)).toNoncommABP.width k)
    (hiA : i < (G.toGeneralNoncommABP.toNoncommABP (m + 2) hd).width k)
    (j : ℕ)
    (hjD : j < (generalToLayeredData p G.numVars G.inner (m + 2)
      (generalStepMats p G) (generalLastMats p G)).toNoncommABP.width (k + 1))
    (hjA : j < (G.toGeneralNoncommABP.toNoncommABP (m + 2) hd).width (k + 1)) :
    (generalToLayeredData p G.numVars G.inner (m + 2)
        (generalStepMats p G) (generalLastMats p G)).toNoncommABP.weight k x ⟨i, hiD⟩ ⟨j, hjD⟩ =
      (G.toGeneralNoncommABP.toNoncommABP (m + 2) hd).weight k x ⟨i, hiA⟩ ⟨j, hjA⟩ := by
  set D := generalToLayeredData p G.numVars G.inner (m + 2)
    (generalStepMats p G) (generalLastMats p G)
  change (((D.weights.getD k []).getD x.val []).getD i []).getD j 0 = _
  dsimp only [D, generalToLayeredData]
  rw [getD_range_map_lt _ _ hk, getD_range_map_lt _ _ x.isLt]
  have hbd1 : (m + 2 == 1) = false := beq_false_of_ne (by omega)
  -- Split across source layer `k = 0`, final layer `k = m + 1`, and interior layers
  by_cases hk0 : k = 0
  · subst hk0
    have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa [GeneralNoncommABP.toNoncommABP] using hiA)
    subst hi0
    have hjlt : j < G.inner := by
      simpa [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP] using hjA
    dsimp only [generalLayerDataMat, GeneralNoncommABP.toNoncommABP]
    simp only [hbd1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    simp only [↓reduceDIte, Matrix.of_apply, List.getD_cons_zero]
    rw [getD_range_map_lt _ _ hjlt]
    exact (stepMats_apply hG x 0 ⟨j + 1, by omega⟩).trans
      (congrArg _ (Fin.ext (by simp [GeneralNoncommABP.midIdx])))
  · have hbk0 : (k == 0) = false := beq_false_of_ne hk0
    have hilt : i < G.inner := by
      simpa [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP, hk0,
        Nat.ne_of_lt hk] using hiA
    by_cases hkm : k = m + 1
    · subst hkm
      have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa [GeneralNoncommABP.toNoncommABP] using hjA)
      subst hj0
      dsimp only [generalLayerDataMat, GeneralNoncommABP.toNoncommABP]
      simp only [hbd1, hbk0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hk0,
        ↓reduceDIte, Matrix.of_apply]
      rw [getD_range_map_lt _ _ hilt, List.getD_cons_zero]
      exact (lastMats_apply hG x ⟨i + 1, by omega⟩ (Fin.last (G.inner + 1))).trans
        (congrArg₂ _ (Fin.ext (by simp [GeneralNoncommABP.midIdx])) rfl)
    · have hbk1d : (k + 1 == m + 2) = false := beq_false_of_ne (by omega)
      have hklt : k < m + 1 := by omega
      have hjlt : j < G.inner := by
        simpa [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP,
          hkm] using hjA
      dsimp only [generalLayerDataMat, GeneralNoncommABP.toNoncommABP]
      simp only [hbd1, hbk0, hbk1d, Bool.false_eq_true, ↓reduceIte]
      simp only [hk0, hkm, hklt, ↓reduceDIte, Matrix.of_apply]
      rw [getD_range_map_lt _ _ hilt, getD_range_map_lt _ _ hjlt]
      exact (stepMats_apply hG x ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).trans
        (congrArg₂ _ (Fin.ext (by simp [GeneralNoncommABP.midIdx]))
          (Fin.ext (by simp [GeneralNoncommABP.midIdx])))

private theorem polynomial_generalToLayeredData {G : GeneralNoncommABPData p} (hG : G.WellFormed)
    {d : ℕ} (hd : 1 ≤ d) :
    (generalToLayeredData p G.numVars G.inner d
        (generalStepMats p G) (generalLastMats p G)).toNoncommABP.polynomial =
      (G.toGeneralNoncommABP.toNoncommABP d hd).polynomial := by
  set D := generalToLayeredData p G.numVars G.inner d (generalStepMats p G) (generalLastMats p G)
  refine noncommABP_polynomial_eq_of_eq_on D.toNoncommABP (G.toGeneralNoncommABP.toNoncommABP d hd)
    (generalToLayeredData_width_eq G (generalStepMats p G) (generalLastMats p G) hd) ?_
  -- Verify all `d` homogenized layers agree entrywise; treat `d = 1` and `d ≥ 2` separately
  obtain rfl | ⟨m, rfl⟩ : d = 1 ∨ ∃ m, d = m + 2 :=
    (eq_or_lt_of_le hd).elim (fun h => Or.inl h.symm) (fun _ => Or.inr ⟨d - 2, by omega⟩)
  · intro k hk x i _ hiA j _ hjA
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hiA
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hjA
    have hx' : x.val < G.numVars := x.isLt
    change (((D.weights.getD 0 []).getD x.val []).getD 0 []).getD 0 0 = _
    dsimp only [D, generalToLayeredData, generalLayerDataMat, GeneralNoncommABP.toNoncommABP]
    rw [getD_range_map_lt _ _ Nat.zero_lt_one, getD_range_map_lt _ _ hx']
    simp only [beq_self_eq_true, ↓reduceIte]
    exact lastMats_apply hG ⟨x.val, hx'⟩ 0 (Fin.last (G.inner + 1))
  · intro k hk x i hiD hiA j hjD hjA
    exact generalToLayeredData_weight_eq_ge_two hG m hd hk x i hiD hiA j hjD hjA

/-- **Correctness of native general-ABP PIT**: `razShpilkaGeneralDataIsZero G = true` iff `G`
is well-formed and computes the zero polynomial. -/
theorem razShpilkaGeneralDataIsZero_eq_true_iff (G : GeneralNoncommABPData p) :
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
    ComputableInPolyTime (GeneralNoncommABPData.checkWellFormed (p := p))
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
    ComputableInPolyTime (fun q => matMulEntryData p (m q) (A q) (B q) (i q) (j q))
      encIn (encZMod p) := by
  let encPair := encProd (encProd encUnary (encProd (encZModMat p) (encZModMat p)))
    (encProd encUnary encUnary)
  have hbase : ComputableInPolyTime
      (fun ⟨⟨m', ⟨A', B'⟩⟩, ⟨i', j'⟩⟩ => matMulEntryData p m' A' B' i' j')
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
  polytime [matMulData]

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
    polytime [constClosureStep, matAddData, matIdData]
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
      (by polytime) (by polytime) (by polytime [matZeroData]) hstep
      inv (fun q => matZeroData_shape q.1) (fun q _ _ _ _ _ => matAddData_shape q.1 _ _)
      (PolyBounded.of_forall_le (2 * zmodListUnitBound p + 2) 2 (fun _ => le_rfl))
      (fun q _ T _ ⟨hlen, hrows⟩ => by
        have hm_le : q.1 ≤ (encPair q).length := by enc_len [encPair]
        have hmat := (length_encList_list_zmod_le T (fun r hr =>
          (hrows r hr).le.trans hm_le)).trans (Nat.mul_le_mul_right _ (hlen.le.trans hm_le))
        nlinarith)).1
  exact hbase.comp (hm.prod hC)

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
  polytime [generalToLayeredData, generalLayerDataMat]

/-- Polynomial-time computability of `razShpilkaGeneralDataIsZero`. -/
@[local fun_prop]
theorem razShpilkaGeneralDataIsZero_polyTime :
    ComputableInPolyTime (razShpilkaGeneralDataIsZero (p := p))
      (encGeneralNoncommABPData p) encBool := by
  polytime [razShpilkaGeneralDataIsZero]

/-- Extract the left component of a `GeneralNoncommABPPairData p`. -/
abbrev GeneralNoncommABPPairData.lhs {p : ℕ}
    (P : GeneralNoncommABPPairData p) : GeneralNoncommABPData p :=
  ⟨P.numVars, P.lhsInner, P.lhsConstRows, P.lhsVarMats⟩

/-- Extract the right component of a `GeneralNoncommABPPairData p`. -/
abbrev GeneralNoncommABPPairData.rhs {p : ℕ}
    (P : GeneralNoncommABPPairData p) : GeneralNoncommABPData p :=
  ⟨P.numVars, P.rhsInner, P.rhsConstRows, P.rhsVarMats⟩

/-- Language of well-formed general non-commutative ABP pairs `(A, B)` computing the same
polynomial over `ZMod p`. -/
@[expose] def GeneralNoncommABPEquiv (p : ℕ) : Set (GeneralNoncommABPPairData p) :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toGeneralNoncommABP.polynomial = P.rhs.toGeneralNoncommABP.polynomial }

/-- Negate row `0` of an `m × m` strictly upper-triangular matrix over `ZMod p`. -/
private def negMat (p : ℕ) [Fact p.Prime] (m : ℕ)
    (M : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).map fun i => (List.range m).map fun j =>
    if i < j then
      if i == 0 then -((M.getD 0 []).getD j 0) else (M.getD i []).getD j 0
    else 0

/-- Negate a `GeneralNoncommABPData p` by scaling row `0` by `-1`. -/
private abbrev GeneralNoncommABPData.neg (p : ℕ) [Fact p.Prime]
    (G : GeneralNoncommABPData p) : GeneralNoncommABPData p :=
  ⟨G.numVars, G.inner, negMat p (G.inner + 2) G.constRows,
    (List.range G.numVars).map fun x => negMat p (G.inner + 2) (G.varMats.getD x [])⟩

/-- Entry `(i, j)` of the direct-sum matrix for `GeneralNoncommABPData.add`. -/
@[expose] def GeneralNoncommABPData.addMatEntry (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) (i j : ℕ) : ZMod p :=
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
@[expose] def GeneralNoncommABPData.addMat (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range (n1 + n2 + 2)).map fun i =>
    (List.range (n1 + n2 + 2)).map fun j =>
      GeneralNoncommABPData.addMatEntry p n1 n2 M₁ M₂ i j

/-- Concrete direct-sum addition `A + B` of two `GeneralNoncommABPData p` values. -/
@[expose] def GeneralNoncommABPData.add (p : ℕ) [Fact p.Prime]
    (A B : GeneralNoncommABPData p) : GeneralNoncommABPData p where
  numVars := A.numVars
  inner := A.inner + B.inner
  constRows := GeneralNoncommABPData.addMat p A.inner B.inner A.constRows B.constRows
  varMats := (List.range A.numVars).map fun x =>
    GeneralNoncommABPData.addMat p A.inner B.inner (A.varMats.getD x []) (B.varMats.getD x [])

/-- Concrete difference ABP `P.lhs + (-P.rhs)` for equivalence checking. -/
private def GeneralNoncommABPPairData.subData (p : ℕ) [Fact p.Prime]
    (P : GeneralNoncommABPPairData p) : GeneralNoncommABPData p :=
  GeneralNoncommABPData.add p P.lhs (GeneralNoncommABPData.neg p P.rhs)

/-- **Native polynomial-time Raz–Shpilka equivalence test for general non-commutative ABPs**
over `ZMod p`. -/
def razShpilkaGeneralDataEquiv {p : ℕ} [Fact p.Prime]
    (P : GeneralNoncommABPPairData p) : Bool :=
  P.lhs.checkWellFormed && P.rhs.checkWellFormed &&
    razShpilkaGeneralDataIsZero (P.subData p)

/-- Tabulating a function `f` vanishing on `j ≤ i` yields a `ZModUpperTriMat`. -/
theorem upperTriMat_of_ite_lt (m : ℕ) (f : ℕ → ℕ → ZMod p)
    (hf : ∀ i j, i < m → j ≤ i → f i j = 0) :
    ZModUpperTriMat p m ((List.range m).map fun i => (List.range m).map fun j => f i j) := by
  refine ⟨by simp, fun r hr => ?_, fun i j hi hji => ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp
  · rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ (by omega : j < m)]
    exact hf i j hi hji

omit [Fact p.Prime] in
/-- A `GeneralNoncommABPData` whose constant and variable matrices satisfy `ZModUpperTriMat` is
well-formed. -/
theorem wellFormed_of_upperTri {n inner : ℕ} {c : List (List (ZMod p))}
    {v : ℕ → List (List (ZMod p))} (hc : ZModUpperTriMat p (inner + 2) c)
    (hv : ∀ x, ZModUpperTriMat p (inner + 2) (v x)) :
    (GeneralNoncommABPData.mk n inner c ((List.range n).map v)).WellFormed :=
  ⟨hc, by simp, fun _ hM => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM
    exact hv x⟩

private theorem negMat_upperTri (m : ℕ) (M : List (List (ZMod p))) :
    ZModUpperTriMat p m (negMat p m M) :=
  upperTriMat_of_ite_lt m _ fun _ _ _ hji => by simp [not_lt.mpr hji]

private theorem neg_wellFormed (G : GeneralNoncommABPData p) :
    (GeneralNoncommABPData.neg p G).WellFormed :=
  wellFormed_of_upperTri (negMat_upperTri _ _) fun _ => negMat_upperTri _ _

private theorem addMat_upperTri (n1 n2 : ℕ) (M₁ M₂ : List (List (ZMod p))) :
    ZModUpperTriMat p (n1 + n2 + 2) (GeneralNoncommABPData.addMat p n1 n2 M₁ M₂) :=
  upperTriMat_of_ite_lt (n1 + n2 + 2) _ fun _ _ _ hji => by
    simp [GeneralNoncommABPData.addMatEntry, not_lt.mpr hji]

/-- Direct-sum addition of two `GeneralNoncommABPData` values is always well-formed. -/
theorem GeneralNoncommABPData.add_wellFormed (A B : GeneralNoncommABPData p) :
    (GeneralNoncommABPData.add p A B).WellFormed :=
  wellFormed_of_upperTri (addMat_upperTri _ _ _ _) fun _ => addMat_upperTri _ _ _ _

/-- Generic equality criterion for binary matrix-combining operations on `GeneralNoncommABPData`. -/
theorem toGeneralNoncommABP_binOp_eq {n iOut : ℕ}
    {cA cB : List (List (ZMod p))} {vA vB : List (List (List (ZMod p)))}
    {matOp : List (List (ZMod p)) → List (List (ZMod p)) → List (List (ZMod p))}
    {out : GeneralNoncommABP (ZMod p) (Fin n)} (hi : iOut = out.inner)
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
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, Matrix.of_apply]
  rw [getD_range_map_lt _ _ x.isLt]
  exact hv x i j

private theorem negMat_entry_eq {m : ℕ} (M : List (List (ZMod p))) (i j : Fin (m + 2)) :
    (if i.val < j.val then ((negMat p (m + 2) M).getD i.val []).getD j.val 0 else 0) =
      if i = 0 then (-1 : ZMod p) * (if i.val < j.val then (M.getD i.val []).getD j.val 0 else 0)
      else if i.val < j.val then (M.getD i.val []).getD j.val 0 else 0 := by
  by_cases hij : i.val < j.val
  · dsimp only [negMat]
    rw [getD_range_map_lt _ _ i.isLt, getD_range_map_lt _ _ j.isLt]
    by_cases hi0 : i = 0
    · subst hi0
      have hjpos : 0 < j.val := hij
      simp only [Fin.val_zero, hjpos, beq_self_eq_true, ↓reduceIte, neg_one_mul]
    · have hi0v : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      simp only [hij, hi0, beq_false_of_ne hi0v, Bool.false_eq_true, ↓reduceIte]
  · simp only [hij, ↓reduceIte, mul_zero, ite_self]

private theorem toGeneralNoncommABP_neg {G : GeneralNoncommABPData p} :
    (GeneralNoncommABPData.neg p G).toGeneralNoncommABP =
      G.toGeneralNoncommABP.smul (-1 : ZMod p) := by
  refine GeneralNoncommABP.ext_fields rfl (fun i j => negMat_entry_eq G.constRows i j)
    (fun x i j => ?_)
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABP.smul, Matrix.of_apply]
  rw [getD_range_map_lt _ _ x.isLt]
  exact negMat_entry_eq (m := G.inner) (G.varMats.getD x.val []) i j

private theorem addMat_entry_eq {n1 n2 : ℕ}
    {M₁ M₂ : List (List (ZMod p))} {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) (ZMod p)}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) (ZMod p)}
    (h1 : ∀ i j : Fin (n1 + 2), W₁ i j = (M₁.getD i.val []).getD j.val 0)
    (h2 : ∀ i j : Fin (n2 + 2), W₂ i j = (M₂.getD i.val []).getD j.val 0)
    (i j : Fin (n1 + n2 + 2)) :
    (if i.val < j.val then
        ((GeneralNoncommABPData.addMat p n1 n2 M₁ M₂).getD i.val []).getD j.val 0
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
theorem toGeneralNoncommABP_add_eq (n iA iB : ℕ)
    (cA cB : List (List (ZMod p))) (vA vB : List (List (List (ZMod p))))
    (hA : (GeneralNoncommABPData.mk n iA cA vA).WellFormed)
    (hB : (GeneralNoncommABPData.mk n iB cB vB).WellFormed) :
    ((GeneralNoncommABPData.mk n iA cA vA).add p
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
theorem GeneralNoncommABPData.polynomial_mk_eq {p : ℕ} (n : ℕ) {G : GeneralNoncommABPData p}
    {H : GeneralNoncommABP (ZMod p) (Fin n)} (hn : G.numVars = n)
    (h : G.toGeneralNoncommABP = hn.symm ▸ H) :
    (GeneralNoncommABPData.mk n G.inner G.constRows G.varMats).toGeneralNoncommABP.polynomial =
      H.polynomial := by
  cases G
  cases hn
  exact congrArg GeneralNoncommABP.polynomial h

/-- Correctness of the native general-ABP equivalence decider `razShpilkaGeneralDataEquiv`. -/
theorem razShpilkaGeneralDataEquiv_eq_true_iff (P : GeneralNoncommABPPairData p) :
    razShpilkaGeneralDataEquiv P = true ↔ P ∈ GeneralNoncommABPEquiv p := by
  dsimp only [razShpilkaGeneralDataEquiv, GeneralNoncommABPEquiv, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true, P.lhs.checkWellFormed_eq_true_iff,
    P.rhs.checkWellFormed_eq_true_iff, razShpilkaGeneralDataIsZero_eq_true_iff]
  dsimp only [GeneralNoncommABPPIT, Set.mem_ofPred_eq, GeneralNoncommABPPairData.subData]
  have hwf : (GeneralNoncommABPData.add p P.lhs (GeneralNoncommABPData.neg p P.rhs)).WellFormed :=
    GeneralNoncommABPData.add_wellFormed _ _
  -- Reduce equivalence of `(lhs, rhs)` to zero-testing the direct-sum difference `lhs + (-rhs)`
  have hpoly : ∀ (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed),
      (GeneralNoncommABPData.add p P.lhs
        (GeneralNoncommABPData.neg p P.rhs)).toGeneralNoncommABP.polynomial =
        P.lhs.toGeneralNoncommABP.polynomial - P.rhs.toGeneralNoncommABP.polynomial := by
    intro hL hR
    have hadd := toGeneralNoncommABP_add_eq P.numVars P.lhsInner
      (GeneralNoncommABPData.neg p P.rhs).inner P.lhsConstRows
      (GeneralNoncommABPData.neg p P.rhs).constRows P.lhsVarMats
      (GeneralNoncommABPData.neg p P.rhs).varMats hL (neg_wellFormed P.rhs)
    refine (congrArg (GeneralNoncommABP.polynomial (X := Fin P.numVars)) hadd).trans ?_
    rw [GeneralNoncommABP.polynomial_add,
      GeneralNoncommABPData.polynomial_mk_eq P.numVars rfl (toGeneralNoncommABP_neg (G := P.rhs)),
      GeneralNoncommABP.polynomial_smul, neg_one_smul, ← sub_eq_add_neg]
  refine ⟨fun ⟨⟨hL, hR⟩, _, hzero⟩ => ⟨hL, hR, sub_eq_zero.mp ((hpoly hL hR).symm.trans hzero)⟩,
    fun ⟨hL, hR, heq⟩ => ⟨⟨hL, hR⟩, hwf, (hpoly hL hR).trans (sub_eq_zero.mpr heq)⟩⟩

@[local fun_prop]
private theorem addMat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {n1 n2 : α → ℕ} {M₁ M₂ : α → List (List (ZMod p))}
    (hn1 : ComputableInPolyTime n1 encIn encUnary)
    (hn2 : ComputableInPolyTime n2 encIn encUnary)
    (hM1 : ComputableInPolyTime M₁ encIn (encZModMat p))
    (hM2 : ComputableInPolyTime M₂ encIn (encZModMat p)) :
    ComputableInPolyTime
      (fun q => GeneralNoncommABPData.addMat p (n1 q) (n2 q) (M₁ q) (M₂ q))
      encIn (encZModMat p) := by
  polytime [GeneralNoncommABPData.addMat, GeneralNoncommABPData.addMatEntry]

/-- Polynomial-time computability of `GeneralNoncommABPData.add`. -/
@[local fun_prop]
theorem generalAdd_polyTime {α : Type} {encIn : α ↪ List Bool}
    {A B : α → GeneralNoncommABPData p}
    (hA : ComputableInPolyTime A encIn (encGeneralNoncommABPData p))
    (hB : ComputableInPolyTime B encIn (encGeneralNoncommABPData p)) :
    ComputableInPolyTime (fun q => GeneralNoncommABPData.add p (A q) (B q))
      encIn (encGeneralNoncommABPData p) := by
  polytime [GeneralNoncommABPData.add]

/-- Polynomial-time computability of `razShpilkaGeneralDataEquiv`. -/
@[local fun_prop]
theorem razShpilkaGeneralDataEquiv_polyTime :
    ComputableInPolyTime (razShpilkaGeneralDataEquiv (p := p))
      (encGeneralNoncommABPPairData p) encBool := by
  polytime [razShpilkaGeneralDataEquiv, GeneralNoncommABPPairData.subData,
    GeneralNoncommABPPairData.lhs, GeneralNoncommABPPairData.rhs,
    GeneralNoncommABPData.neg, negMat]

end GeneralAlgorithms

end GeneralNoncommABPPolyTime

end Cslib.Circuits.Arithmetic
