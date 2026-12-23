/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-time Bareiss–Jordan rational linear algebra

Multi-tape Turing machine polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`)
for exact rational elimination (`rationalElim`, `ratRref`, `ratRank`, `ratRowBasis`,
`ratKernelBasis`) and linear system solving (`ratSolve`).

## Encodings and local adaptations

* Alexander Schrijver, *Theory of Linear and Integer Programming* (Wiley, 1986), Section 3.3,
  Theorem 3.3 (pp. 32–33), Corollary 3.3a (pp. 33–34), and the Gauss–Jordan discussion with
  Equations (28)–(30) (p. 35), together with Section 3.2, Theorem 3.2 (pp. 29–30).
* **Local adaptations:** (1) Instead of Schrijver's normalized rational elimination, the underlying
  algorithm executes row-denominator-cleared fraction-free Bareiss–Jordan integer updates bounded
  by the factorial/Hadamard `stageEntryBound`. (2) To certify native multi-tape Turing machine time
  and workspace bounds (`Turing.MultiTapeTM.ComputableInPolyTime`) unconditionally, all matrix
  dimension counters (`numRows`, `numCols`, `rank`, `pivotRows`, `pivotCols`, `nonPivotCols`) use
  explicit `encUnary` headers inside `enc_structure` codecs alongside framed signed-binary
  (`encIntBin`) and rational (`encRat`) entries, preventing exponential blowup from oversized
  declared dimensions on malformed or zero-entry tables.

## Main definitions

* `Cslib.LinearAlgebra.IntTable.enc`, `Cslib.LinearAlgebra.RatTable.enc`,
  `Cslib.LinearAlgebra.BareissState.enc`, `Cslib.LinearAlgebra.RationalElimResult.enc`,
  `Cslib.LinearAlgebra.LinearSystemInput.enc`, `Cslib.LinearAlgebra.LinearSolveResult.enc`:
  structured multi-tape binary encodings via `enc_structure`.

## Main results

* `Cslib.LinearAlgebra.rowDenomProd_computableInPolyTime`
* `Cslib.LinearAlgebra.clearRow_computableInPolyTime`
* `Cslib.LinearAlgebra.rationalElim_computableInPolyTime`
* `Cslib.LinearAlgebra.ratRref_computableInPolyTime`
* `Cslib.LinearAlgebra.ratRank_computableInPolyTime`
* `Cslib.LinearAlgebra.ratRowBasis_computableInPolyTime`
* `Cslib.LinearAlgebra.ratKernelBasis_computableInPolyTime`
* `Cslib.LinearAlgebra.ratSolve_computableInPolyTime`
-/

public section

namespace Cslib.LinearAlgebra

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Structured binary encodings (`#4391`) -/

namespace IntTable

/-- Binary encoding of an `IntTable` with unary matrix dimensions and framed signed-binary rows. -/
enc_structure enc : Cslib.RowTable ℤ where
  numRows : encUnary,
  numCols : encUnary,
  rows : (encList (encList encIntBin))

end IntTable

namespace RatTable

/-- Binary encoding of a `RatTable` with unary matrix dimensions and framed rational rows. -/
enc_structure enc : Cslib.RowTable ℚ where
  numRows : encUnary,
  numCols : encUnary,
  rows : (encList (encList encRat))

end RatTable

namespace BareissState

/-- Binary encoding of a `BareissState` with unary pivot row/column index lists. -/
enc_structure enc : BareissState where
  table : IntTable.enc,
  pivotDet : encIntBin,
  pivotRows : (encList encUnary),
  pivotCols : (encList encUnary)

end BareissState

namespace RationalElimResult

/-- Binary encoding of a `RationalElimResult`. -/
enc_structure enc : RationalElimResult where
  rref : RatTable.enc,
  rank : encUnary,
  pivotRows : (encList encUnary),
  pivotCols : (encList encUnary),
  nonPivotCols : (encList encUnary),
  kernelBasis : (encList (encList encRat))

end RationalElimResult

namespace LinearSystemInput

/-- Binary encoding of a `LinearSystemInput`. -/
enc_structure enc : LinearSystemInput where
  matrix : RatTable.enc,
  rhs : (encList encRat)

end LinearSystemInput

namespace LinearSolveResult

/-- Binary encoding of a `LinearSolveResult`. -/
enc_structure enc : LinearSolveResult where
  solution : (encSilentOption (encList encRat)),
  pivotRows : (encList encUnary),
  pivotCols : (encList encUnary)

end LinearSolveResult

open scoped IntTable RatTable BareissState RationalElimResult LinearSystemInput
  LinearSolveResult

/-! ### Encoding length and coefficient magnitude bounds -/

section SizeBounds

/-- Exact bit-length decomposition of `IntTable.enc T`. -/
theorem IntTable.length_enc_eq (T : IntTable) :
    (IntTable.enc T).length =
      2 * T.numRows + 1 + (2 * T.numCols + 1 + (encList (encList encIntBin) T.rows).length) := by
  rw [IntTable.enc_apply, length_encProd, length_encProd, encUnary_apply, List.length_replicate,
    encUnary_apply, List.length_replicate]

private theorem length_ratTableEnc_eq (M : RatTable) :
    (RatTable.enc M).length =
      2 * M.numRows + 1 + (2 * M.numCols + 1 + (encList (encList encRat) M.rows).length) := by
  rw [RatTable.enc_apply, length_encProd, length_encProd, encUnary_apply, List.length_replicate,
    encUnary_apply, List.length_replicate]

/-- Declared row count of an `IntTable` is bounded by its encoded bit-length. -/
theorem IntTable.numRows_le_length_enc (T : IntTable) : T.numRows ≤ (IntTable.enc T).length := by
  have := IntTable.length_enc_eq T; omega

/-- Declared column count of an `IntTable` is bounded by its encoded bit-length. -/
theorem IntTable.numCols_le_length_enc (T : IntTable) : T.numCols ≤ (IntTable.enc T).length := by
  have := IntTable.length_enc_eq T; omega

/-- Every entry of `T : IntTable` has absolute value below `2 ^ (IntTable.enc T).length`. -/
theorem IntTable.natAbs_entry_lt_two_pow_enc (T : IntTable) (i j : ℕ) :
    (T.entry i j).natAbs < 2 ^ (IntTable.enc T).length := by
  have hrows_le : (encList (encList encIntBin) T.rows).length ≤ (IntTable.enc T).length := by
    have := IntTable.length_enc_eq T; omega
  refine Cslib.RowTable.entry_rel_of_mem
    (P := fun z : ℤ => z.natAbs < 2 ^ (IntTable.enc T).length)
    (Nat.two_pow_pos _) (fun row hrow z hz => ?_) i j
  have h1 : (encIntBin z).length ≤ (encList encIntBin row).length :=
    SizedListEncoding.length_elem_le row z hz
  have h2 : (encList encIntBin row).length ≤ (encList (encList encIntBin) T.rows).length :=
    SizedListEncoding.length_elem_le T.rows row hrow
  rw [length_encIntBin] at h1
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

private theorem length_encList_ratRow_le (M : RatTable) (j : ℕ) :
    (encList encRat (M.rows.getD j [])).length ≤ (RatTable.enc M).length := by
  have hrows_le : (encList (encList encRat) M.rows).length ≤ (RatTable.enc M).length := by
    have := length_ratTableEnc_eq M; omega
  by_cases hj : j < M.rows.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact (SizedListEncoding.length_elem_le M.rows _ (List.getElem_mem hj)).trans hrows_le
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp

/-- Every rational in row `j` of `M : RatTable` has numerator and denominator strictly below
`2 ^ (RatTable.enc M).length`. -/
theorem RatTable.natAbs_num_and_den_lt_two_pow_enc {M : RatTable} {j : ℕ} {q : ℚ}
    (hq : q ∈ M.rows.getD j []) :
    q.num.natAbs < 2 ^ (RatTable.enc M).length ∧ q.den < 2 ^ (RatTable.enc M).length := by
  have hq_len : (encRat q).length ≤ (RatTable.enc M).length :=
    (SizedListEncoding.length_elem_le _ q hq).trans (length_encList_ratRow_le M j)
  exact ⟨(natAbs_num_lt_two_pow_length_encRat q).trans_le
      (Nat.pow_le_pow_right (by omega) hq_len),
    (den_lt_two_pow_length_encRat q).trans_le (Nat.pow_le_pow_right (by omega) hq_len)⟩

/-- Upper bound on the framed list-of-rows encoding length of a well-formed `RowTable` from a
uniform entry-encoding length bound `b`. -/
theorem length_encList_rows_le {α : Type} [Zero α] {encA : α ↪ List Bool}
    {T : Cslib.RowTable α} (hwf : T.WellFormed) {b : ℕ}
    (hb : ∀ i < T.numRows, ∀ j < T.numCols, (encA (T.entry i j)).length ≤ b) :
    (encList (encList encA) T.rows).length ≤
      T.numRows * (2 * (T.numCols * (2 * b + 1)) + 1) := by
  refine (length_encList_le (encList encA) T.rows (b := T.numCols * (2 * b + 1))
    fun row hrow => ?_).trans (by rw [hwf.1])
  have hrl : row.length = T.numCols := hwf.2 row hrow
  refine (length_encList_le encA row (b := b) fun x hx => ?_).trans (by rw [hrl])
  obtain ⟨i, j, hi, hj, heq⟩ := Cslib.RowTable.exists_entry_eq_of_mem hrow hx
  exact heq ▸ hb i (hwf.1 ▸ hi) j (hrl ▸ hj)

/-- Upper bound on `(IntTable.enc T).length` for a well-formed `IntTable` from a uniform
entry-encoding length bound `b`. -/
theorem IntTable.length_enc_le {T : IntTable} (hwf : T.WellFormed) {b : ℕ}
    (hb : ∀ i < T.numRows, ∀ j < T.numCols, (encIntBin (T.entry i j)).length ≤ b) :
    (IntTable.enc T).length ≤
      2 * T.numRows + 1 +
        (2 * T.numCols + 1 + T.numRows * (2 * (T.numCols * (2 * b + 1)) + 1)) := by
  rw [IntTable.length_enc_eq]
  exact Nat.add_le_add_left (Nat.add_le_add_left (length_encList_rows_le hwf hb) _) _

/-- Upper bound on `(RatTable.enc M).length` for a well-formed `RatTable` from a uniform
entry-encoding length bound `b`. -/
theorem RatTable.length_enc_le {M : RatTable} (hwf : M.WellFormed) {b : ℕ}
    (hb : ∀ i < M.numRows, ∀ j < M.numCols, (encRat (M.entry i j)).length ≤ b) :
    (RatTable.enc M).length ≤
      2 * M.numRows + 1 +
        (2 * M.numCols + 1 + M.numRows * (2 * (M.numCols * (2 * b + 1)) + 1)) := by
  rw [length_ratTableEnc_eq]
  exact Nat.add_le_add_left (Nat.add_le_add_left (length_encList_rows_le hwf hb) _) _

/-- Numerator and denominator of `l.getD idx 0` are bounded by `2 ^ L` whenever
`(encList encRat l).length ≤ L`. -/
theorem list_getD_rat_bounds {l : List ℚ} {idx L : ℕ}
    (hlen : (encList encRat l).length ≤ L) :
    (l.getD idx 0).num.natAbs ≤ 2 ^ L ∧ (l.getD idx 0).den ≤ 2 ^ L := by
  by_cases hi : idx < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hq : (encRat l[idx]).length ≤ L :=
      (length_le_encList_of_mem _ (List.getElem_mem hi)).trans hlen
    exact ⟨(natAbs_num_lt_two_pow_length_encRat _).le.trans (Nat.pow_le_pow_right (by omega) hq),
      (den_lt_two_pow_length_encRat _).le.trans (Nat.pow_le_pow_right (by omega) hq)⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    exact ⟨Nat.zero_le _, Nat.one_le_two_pow⟩

private theorem ratTable_encoding_bounds (M : RatTable) :
    let L := (RatTable.enc M).length
    M.numRows ≤ L ∧ M.numCols ≤ L ∧
      ∀ i : Fin M.numRows, ∀ j : Fin M.numCols,
        (M.toMatrix i j).num.natAbs ≤ 2 ^ L ∧ (M.toMatrix i j).den ≤ 2 ^ L := by
  intro L
  have hL : (encProd encUnary (encProd encUnary (encList (encList encRat)))
      (M.numRows, M.numCols, M.rows)).length = L := by
    rw [← RatTable.enc_apply]
  have hp2 : (encProd encUnary (encList (encList encRat)) (M.numCols, M.rows)).length ≤ L :=
    (length_le_encProd_right encUnary _ (M.numRows, M.numCols, M.rows)).trans_eq hL
  have hrows : (encUnary M.numRows).length ≤ L :=
    (length_le_encProd_left encUnary _ (M.numRows, M.numCols, M.rows)).trans_eq hL
  have hcols : (encUnary M.numCols).length ≤ L :=
    (length_le_encProd_left encUnary _ (M.numCols, M.rows)).trans hp2
  have hmat : (encList (encList encRat) M.rows).length ≤ L :=
    (length_le_encProd_right encUnary _ (M.numCols, M.rows)).trans hp2
  refine ⟨by simpa only [encUnary_apply, List.length_replicate] using hrows,
    by simpa only [encUnary_apply, List.length_replicate] using hcols, fun i j => ?_⟩
  simp only [Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry]
  by_cases hi : i.val < M.rows.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hrow_len : (encList encRat (M.rows[i.val])).length ≤ L :=
      (length_le_encList_of_mem _ (List.getElem_mem hi)).trans hmat
    exact list_getD_rat_bounds hrow_len
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    simp only [List.getD_nil]
    exact ⟨Nat.zero_le _, Nat.one_le_two_pow⟩

private theorem linearSystemInput_encoding_bounds (sys : LinearSystemInput) :
    let L := (LinearSystemInput.enc sys).length
    sys.matrix.numRows ≤ L ∧ sys.matrix.numCols ≤ L ∧
      (∀ i : Fin sys.matrix.numRows, ∀ j : Fin sys.matrix.numCols,
        (sys.matrix.toMatrix i j).num.natAbs ≤ 2 ^ L ∧
        (sys.matrix.toMatrix i j).den ≤ 2 ^ L) ∧
      (∀ i : Fin sys.matrix.numRows,
        (sys.rhs.getD i.val 0).num.natAbs ≤ 2 ^ L ∧
        (sys.rhs.getD i.val 0).den ≤ 2 ^ L) := by
  intro L
  have hm : (RatTable.enc sys.matrix).length ≤ L := by
    dsimp only [L]
    rw [LinearSystemInput.enc_apply]
    exact length_le_encProd_left RatTable.enc (encList encRat) (sys.matrix, sys.rhs)
  have hr : (encList encRat sys.rhs).length ≤ L := by
    dsimp only [L]
    rw [LinearSystemInput.enc_apply]
    exact length_le_encProd_right RatTable.enc (encList encRat) (sys.matrix, sys.rhs)
  obtain ⟨hmr, hmc, hment⟩ := ratTable_encoding_bounds sys.matrix
  refine ⟨hmr.trans hm, hmc.trans hm, fun i j => ?_, fun i => list_getD_rat_bounds hr⟩
  have hij := hment i j
  exact ⟨hij.1.trans (Nat.pow_le_pow_right (by omega) hm),
    hij.2.trans (Nat.pow_le_pow_right (by omega) hm)⟩

private theorem length_encIntBin_of_natAbs_le {z : ℤ} {S : ℕ} (hz : |z| ≤ (S : ℤ)) :
    (encIntBin z).length ≤ S.size + 1 := by
  rw [length_encIntBin]
  have hna : z.natAbs ≤ S := Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hz)
  exact Nat.add_le_add_right (Nat.size_le_size hna) 1

private def bareissStateSizeBound (m n sB : ℕ) : ℕ :=
  let sS := (m + 1) * (m + 1 + (sB + 1)) + 2
  2 * (2 * m + 1 + (2 * n + 1 + m * (2 * (n * (2 * (sS + 1) + 1)) + 1))) + 1 +
    (2 * (sS + 1) + 1 + (2 * (m * (2 * m + 1)) + 1 + m * (2 * n + 1)))

private theorem length_encBareissState_le_of_inv {T : IntTable} {c : ℕ} {st : BareissState}
    (hinv : BareissInv T c st) {B : ℕ}
    (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ (B : ℤ)) :
    (BareissState.enc st).length ≤ bareissStateSizeBound T.numRows T.numCols B.size := by
  set S := stageEntryBound T.numRows T.numCols B
  set sS := (T.numRows + 1) * (T.numRows + 1 + (B.size + 1)) + 2
  have hS_size : S.size ≤ sS := by
    have h1 := size_stageEntryBound_le T.numRows T.numCols B
    have h2 : (min T.numRows T.numCols + 1).size ≤ T.numRows + 1 :=
      (Nat.size_le_self _).trans (Nat.add_le_add_right (Nat.min_le_left _ _) 1)
    have h3 : (B + 1).size ≤ B.size + 1 := by nat_log
    have h4 : min T.numRows T.numCols + 1 ≤ T.numRows + 1 :=
      Nat.add_le_add_right (Nat.min_le_left _ _) 1
    calc S.size
        ≤ (min T.numRows T.numCols + 1) * ((min T.numRows T.numCols + 1).size + (B + 1).size) + 2 :=
          h1
      _ ≤ (T.numRows + 1) * (T.numRows + 1 + (B.size + 1)) + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul h4 (Nat.add_le_add h2 h3)) 2
  have hbd := bareissInv_entry_bound hinv hB
  have hwf := hinv.wellFormed
  have htable_enc : (IntTable.enc st.table).length ≤
      2 * T.numRows + 1 +
        (2 * T.numCols + 1 + T.numRows * (2 * (T.numCols * (2 * (sS + 1) + 1)) + 1)) := by
    have h := IntTable.length_enc_le hwf (b := sS + 1) fun ri hri ci hci =>
      (length_encIntBin_of_natAbs_le
        (hbd.1 ⟨ri, hinv.dims.1 ▸ hri⟩ ⟨ci, hinv.dims.2 ▸ hci⟩)).trans
        (Nat.add_le_add_right hS_size 1)
    rwa [hinv.dims.1, hinv.dims.2] at h
  have hpiv_det : (encIntBin st.pivotDet).length ≤ sS + 1 :=
    (length_encIntBin_of_natAbs_le hbd.2).trans (Nat.add_le_add_right hS_size 1)
  have hk_le : st.pivotRows.length ≤ T.numRows :=
    (bareissInv_pivotRows_length_le hinv).trans (Nat.min_le_left _ _)
  have hpiv_rows : (encList encUnary st.pivotRows).length ≤ T.numRows * (2 * T.numRows + 1) := by
    refine (length_encList_le encUnary st.pivotRows (b := T.numRows) fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ hk_le)
    simp only [encUnary_apply, List.length_replicate]
    exact (hinv.row_lt r hr).le
  have hpiv_cols : (encList encUnary st.pivotCols).length ≤ T.numRows * (2 * T.numCols + 1) := by
    refine (length_encList_le encUnary st.pivotCols (b := T.numCols) fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ (by rw [← hinv.len_eq]; exact hk_le))
    simp only [encUnary_apply, List.length_replicate]
    exact (hinv.col_dim c hc).le
  rw [BareissState.enc_apply, length_encProd, length_encProd, length_encProd]
  dsimp only [bareissStateSizeBound, sS] at *
  gcongr

end SizeBounds

/-! ### Polynomial-time component certificates and public theorems -/

section PolyTimeImpl

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  BareissState.enc RationalElimResult.enc LinearSystemInput.enc LinearSolveResult.enc

/-- Entry lookup on a `RatTable` is computable in polynomial time. -/
@[fun_prop]
theorem ratTable_entry_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {i j : α → ℕ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => (M a).entry (i a) (j a)) encIn encRat := by
  polytime [Cslib.RowTable.entry]

/-- Entry lookup on an `IntTable` is computable in polynomial time. -/
@[fun_prop]
theorem intTable_entry_poly {α : Type} {encIn : α ↪ List Bool}
    {T : α → IntTable} {i j : α → ℕ}
    (hT : ComputableInPolyTime T encIn IntTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => (T a).entry (i a) (j a)) encIn encIntBin :=
  Cslib.computableInPolyTime_rowEntry (by fun_prop) hi hj

@[local fun_prop]
private theorem normalizedRatRow_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {r : α → ℕ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun a => normalizedRatRow (M a) (r a)) encIn (encList encRat) := by
  polytime [normalizedRatRow]

/-- `rowDenomProd` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem rowDenomProd_computableInPolyTime :
    ComputableInPolyTime rowDenomProd (encList encRat) encNat := by
  unfold rowDenomProd
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encBool) (encA := encRat) (encB := encNat)
    (par := fun _ => false) (list := fun row => row) (init := fun _ => 1)
    (step := fun _ acc q => acc * q.den)
    (.const false) (.id') (.const 1) ?_
    (fun _ consumed acc => acc ≤ 2 ^ (encList encRat consumed).length)
    (fun _ => Nat.one_le_two_pow)
    (fun _ consumed state value _ hinv => ?_)
    (size := fun row => (encList encRat row).length + 1)
    (PolyBounded.self.add (.const 1))
    (fun row consumed state hpre hinv => ?_)).1
  · polytime
  · have hval : value.den ≤ 2 ^ (encRat value).length :=
      (den_lt_two_pow_length_encRat value).le
    have hlen : (encList encRat (consumed ++ [value])).length =
        (encList encRat consumed).length + (2 * (encRat value).length + 1) := by
      rw [encList_append, List.length_append, encList_cons, encList_nil,
        List.append_nil, length_delimit]
    rw [hlen]
    nat_log
  · have hpre_len : (encList encRat consumed).length ≤ (encList encRat row).length := by
      obtain ⟨rest, rfl⟩ := hpre
      simp only [encList_append, List.length_append, Nat.le_add_right]
    rw [encNat_apply, Nat.size_eq_bits_len]
    nat_log

@[local fun_prop]
private theorem rowDenomProd_poly {α : Type} {encIn : α ↪ List Bool} {r : α → List ℚ}
    (hr : ComputableInPolyTime r encIn (encList encRat)) :
    ComputableInPolyTime (fun a => rowDenomProd (r a)) encIn encNat :=
  rowDenomProd_computableInPolyTime.comp hr

/-- `clearRow` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem clearRow_computableInPolyTime :
    ComputableInPolyTime clearRow (encList encRat) (encList encIntBin) := by
  have := intBin_natCast
  polytime [clearRow]

@[local fun_prop]
private theorem clearRow_poly {α : Type} {encIn : α ↪ List Bool} {r : α → List ℚ}
    (hr : ComputableInPolyTime r encIn (encList encRat)) :
    ComputableInPolyTime (fun a => clearRow (r a)) encIn (encList encIntBin) :=
  clearRow_computableInPolyTime.comp hr

@[local fun_prop]
private theorem clearDenoms_poly {α : Type} {encIn : α ↪ List Bool} {M : α → RatTable}
    (hM : ComputableInPolyTime M encIn RatTable.enc) :
    ComputableInPolyTime (fun a => clearDenoms (M a)) encIn IntTable.enc := by
  polytime [clearDenoms]

@[local fun_prop]
private theorem bareissStep_poly {α : Type} {encIn : α ↪ List Bool}
    {st : α → BareissState} {c : α → ℕ}
    (hst : ComputableInPolyTime st encIn BareissState.enc)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun a => bareissStep (st a) (c a)) encIn BareissState.enc := by
  dsimp only [bareissStep, Cslib.RowTable.tabulate]
  option_match_to_elim
  polytime [findPivotRow]

private theorem bareissElimCols_poly_of_bound {γ : Type} {encIn : γ ↪ List Bool}
    {toTable : γ → IntTable} {colLimit : γ → ℕ} {B : γ → ℕ}
    (htoTable : ComputableInPolyTime toTable encIn IntTable.enc)
    (hcolLimit : ComputableInPolyTime colLimit encIn encUnary)
    (hwf : ∀ x, (toTable x).WellFormed)
    (hlim : ∀ x, colLimit x ≤ (toTable x).numCols)
    (hrows : PolyBounded (fun x => (encIn x).length) (fun x => (toTable x).numRows))
    (hcols : PolyBounded (fun x => (encIn x).length) (fun x => (toTable x).numCols))
    (hsizeB : PolyBounded (fun x => (encIn x).length) (fun x => (B x).size))
    (hB : ∀ x, ∀ i : Fin (toTable x).numRows, ∀ j : Fin (toTable x).numCols,
      |(toTable x).toMatrix i j| ≤ (B x : ℤ)) :
    ComputableInPolyTime (fun x => bareissElimCols (toTable x) (colLimit x))
      encIn BareissState.enc := by
  unfold bareissElimCols bareissInit
  have hpoly_bound : PolyBounded (fun x => (encIn x).length)
      (fun x => bareissStateSizeBound (toTable x).numRows (toTable x).numCols (B x).size) := by
    growth_poly
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encBool) (encA := encUnary) (encB := BareissState.enc)
    (par := fun _ => false) (list := fun x => List.range (colLimit x))
    (init := fun x => ⟨toTable x, 1, [], []⟩)
    (step := fun _ st c => bareissStep st c)
    (.const false) (by polytime) (by polytime) (by polytime)
    (fun x consumed st =>
      ∃ k ≤ colLimit x, consumed = List.range k ∧ BareissInv (toTable x) k st)
    (fun x => ⟨0, Nat.zero_le _, rfl, bareissInv_init (hwf x)⟩)
    (fun x consumed st c hpre ⟨k, hk, hcon, hinv⟩ => ?_)
    hpoly_bound
    (fun x consumed st _ ⟨_, _, _, hinv⟩ =>
      length_encBareissState_le_of_inv hinv (hB x))).1
  have hlen := hpre.length_le
  simp only [hcon, List.length_append, List.length_range, List.length_singleton] at hlen
  have hk' : k < colLimit x := by omega
  have hc_eq : c = k := by
    have hget := hpre.getElem (by simp [hcon] : k < (consumed ++ [c]).length)
    simpa [hcon] using hget
  rw [hc_eq]
  exact ⟨k + 1, hk', by simp only [hcon, List.range_succ],
    bareissInv_step (hk'.trans_le (hlim x)) hinv⟩

@[local fun_prop]
private theorem bareissElim_clearDenoms_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} (hM : ComputableInPolyTime M encIn RatTable.enc) :
    ComputableInPolyTime (fun a => bareissElim (clearDenoms (M a))) encIn BareissState.enc := by
  have hbase : ComputableInPolyTime (fun M => bareissElim (clearDenoms M))
      RatTable.enc BareissState.enc := by
    unfold bareissElim
    have hrows : PolyBounded (fun M => (RatTable.enc M).length)
        (fun M => (clearDenoms M).numRows) :=
      PolyBounded.self.mono fun M => (ratTable_encoding_bounds M).1
    have hcols : PolyBounded (fun M => (RatTable.enc M).length)
        (fun M => (clearDenoms M).numCols) :=
      PolyBounded.self.mono fun M => (ratTable_encoding_bounds M).2.1
    have hsizeB : PolyBounded (fun M => (RatTable.enc M).length)
        (fun M => (2 ^ ((M.numCols + 1) * (RatTable.enc M).length)).size) := by
      growth_poly [@Nat.size_pow, fun M => (ratTable_encoding_bounds M).2.1]
    exact bareissElimCols_poly_of_bound (by fun_prop) (by fun_prop) clearDenoms_wellFormed
      (fun _ => le_refl _) hrows hcols hsizeB
      fun M i j => clearDenoms_abs_le M (ratTable_encoding_bounds M).2.2 i j
  exact hbase.comp hM

@[local fun_prop]
private theorem augmentRatTable_poly {α : Type} {encIn : α ↪ List Bool}
    {A : α → RatTable} {b : α → List ℚ}
    (hA : ComputableInPolyTime A encIn RatTable.enc)
    (hb : ComputableInPolyTime b encIn (encList encRat)) :
    ComputableInPolyTime (fun a => augmentRatTable (A a) (b a)) encIn RatTable.enc := by
  polytime [augmentRatTable]

@[local fun_prop]
private theorem bareissElimCols_aug_poly {α : Type} {encIn : α ↪ List Bool}
    {sys : α → LinearSystemInput}
    (hsys : ComputableInPolyTime sys encIn LinearSystemInput.enc) :
    ComputableInPolyTime
      (fun a => bareissElimCols (clearDenoms (augmentRatTable (sys a).matrix (sys a).rhs))
        (sys a).matrix.numCols)
      encIn BareissState.enc := by
  have hbase : ComputableInPolyTime
      (fun sys : LinearSystemInput =>
        bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs)) sys.matrix.numCols)
      LinearSystemInput.enc BareissState.enc := by
    let toT : LinearSystemInput → IntTable :=
      fun sys => clearDenoms (augmentRatTable sys.matrix sys.rhs)
    let Bfn : LinearSystemInput → ℕ :=
      fun sys => 2 ^ ((sys.matrix.numCols + 2) * (LinearSystemInput.enc sys).length)
    have hrows : PolyBounded (fun sys => (LinearSystemInput.enc sys).length)
        (fun sys => (toT sys).numRows) :=
      PolyBounded.self.mono fun sys => (linearSystemInput_encoding_bounds sys).1
    have hcols : PolyBounded (fun sys => (LinearSystemInput.enc sys).length)
        (fun sys => (toT sys).numCols) :=
      (by growth_poly : PolyBounded _ fun sys => (LinearSystemInput.enc sys).length + 1).mono
        fun sys => Nat.add_le_add_right (linearSystemInput_encoding_bounds sys).2.1 1
    have hsizeB : PolyBounded (fun sys => (LinearSystemInput.enc sys).length)
        (fun sys => (Bfn sys).size) := by
      dsimp only [Bfn]
      growth_poly [@Nat.size_pow, fun sys => (linearSystemInput_encoding_bounds sys).2.1]
    refine bareissElimCols_poly_of_bound (by fun_prop) (by fun_prop)
      (fun sys => clearDenoms_wellFormed _)
      (fun sys => by simp only [clearDenoms, augmentRatTable]; omega)
      hrows hcols hsizeB fun sys i j => ?_
    refine clearDenoms_abs_le (augmentRatTable sys.matrix sys.rhs) (fun i' j' => ?_) i j
    have hb := linearSystemInput_encoding_bounds sys
    rw [augmentRatTable_toMatrix_apply]
    split_ifs with hj
    · exact hb.2.2.1 ⟨i'.val, i'.isLt⟩ ⟨j'.val, hj⟩
    · exact hb.2.2.2 ⟨i'.val, i'.isLt⟩
  exact hbase.comp hsys

@[local fun_prop]
private theorem scaledIntRow_poly {α : Type} {encIn : α ↪ List Bool}
    {T : α → IntTable} {Δ : α → ℤ} {r : α → ℕ}
    (hT : ComputableInPolyTime T encIn IntTable.enc)
    (hΔ : ComputableInPolyTime Δ encIn encIntBin)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun a => scaledIntRow (T a) (Δ a) (r a)) encIn (encList encRat) := by
  polytime [scaledIntRow]

@[local fun_prop]
private theorem selectRatRows_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {idxs : α → List ℕ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hidxs : ComputableInPolyTime idxs encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => selectRatRows (M a) (idxs a))
      encIn (encList (encList encRat)) := by
  polytime [selectRatRows]

@[local fun_prop]
private theorem computeNonPivotCols_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {cols : α → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => computeNonPivotCols (n a) (cols a))
      encIn (encList encUnary) := by
  polytime [computeNonPivotCols]

@[local fun_prop]
private theorem buildKernelVec_poly {α : Type} {encIn : α ↪ List Bool}
    {st : α → BareissState} {j : α → ℕ}
    (hst : ComputableInPolyTime st encIn BareissState.enc)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => buildKernelVec (st a) (j a)) encIn (encList encRat) := by
  unfold buildKernelVec
  option_match_to_elim
  polytime

/-- `rationalElim` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem rationalElim_computableInPolyTime :
    ComputableInPolyTime rationalElim RatTable.enc RationalElimResult.enc := by
  polytime [rationalElim]

/-- `ratRref` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem ratRref_computableInPolyTime :
    ComputableInPolyTime ratRref RatTable.enc RatTable.enc := by
  unfold ratRref
  fun_prop

/-- `ratRank` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem ratRank_computableInPolyTime :
    ComputableInPolyTime ratRank RatTable.enc encUnary := by
  unfold ratRank
  fun_prop

/-- `ratRowBasis` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem ratRowBasis_computableInPolyTime :
    ComputableInPolyTime ratRowBasis RatTable.enc (encList (encList encRat)) := by
  unfold ratRowBasis
  fun_prop

/-- `ratKernelBasis` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem ratKernelBasis_computableInPolyTime :
    ComputableInPolyTime ratKernelBasis RatTable.enc (encList (encList encRat)) := by
  unfold ratKernelBasis
  fun_prop

/-- `ratSolve` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem ratSolve_computableInPolyTime :
    ComputableInPolyTime ratSolve LinearSystemInput.enc LinearSolveResult.enc := by
  unfold ratSolve
  option_match_to_elim
  have hsol : ComputableInPolyTime
      (fun sys : LinearSystemInput =>
        let st := bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
          sys.matrix.numCols
        (List.range sys.matrix.numCols).map fun c =>
          ((st.pivotRows.zip st.pivotCols).find? fun pc => pc.2 == c).elim 0
            fun pc => Rat.divInt (st.table.entry pc.1 sys.matrix.numCols) st.pivotDet)
      LinearSystemInput.enc (encList encRat) := by polytime
  exact (allWithInput (unary_range' (by polytime)) (by polytime)).ite (by polytime) (by polytime)

end PolyTimeImpl

end Cslib.LinearAlgebra
