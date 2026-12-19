/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance.Spec
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CircuitImbalance
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Gram–Bareiss Bridge and Polynomial Signed Width Certificates

Internal pure-mathematics bridge for `CircuitImbalance`: proves exact orthogonality of the
Gram–Bareiss kernel projection (`gramBareiss_projection_correct`) via `Cslib.LinearAlgebra.ratSolve`
and provides signed `(w - 2)`-bit fit bundles for Phases 1–3 (`gramStep_signedFits`,
`bareissCell_signedFits`, `extract_signedFits`).
-/

public section

namespace Cslib.Algorithms.WordRAM.LinearProgramming.Internal

open Matrix Finset Submodule Cslib.LinearAlgebra Cslib.LinearAlgebra.CircuitImbalance
open Cslib.GenericRAM
open scoped Matrix BigOperators

/-! ### Row-major table and projection-extraction definitions -/

/-- Row-major integer entry `A[i, k]` defaulting to `0` out of bounds. -/
@[expose] def matGet (inst : ProjectionInstance) (i k : ℕ) : ℤ :=
  inst.matEntries.getD (i * inst.cols + k) 0

/-- Objective entry `c[k]` defaulting to `0` out of bounds. -/
@[expose] def objGet (inst : ProjectionInstance) (k : ℕ) : ℤ :=
  inst.objEntries.getD k 0

/-- Partial inner product `∑_{k < len} A[i, k] * c[k]`. -/
@[expose] def gramRhsSum (inst : ProjectionInstance) (i len : ℕ) : ℤ :=
  ∑ k ∈ Finset.range len, matGet inst i k * objGet inst k

/-- Partial Gram entry `∑_{k < len} A[i, k] * A[j, k]`. -/
@[expose] def gramMatSum (inst : ProjectionInstance) (i j len : ℕ) : ℤ :=
  ∑ k ∈ Finset.range len, matGet inst i k * matGet inst j k

/-- Integer augmented Gram table `[A * Aᵀ | A *ᵥ c]` of shape `m × (m + 1)`. -/
@[expose] def augGramTable (inst : ProjectionInstance) : IntTable :=
  Cslib.RowTable.tabulate inst.rows (inst.rows + 1) fun i j =>
    if j < inst.rows then gramMatSum inst i j inst.cols
    else gramRhsSum inst i inst.cols

/-- `augGramTable inst` is rectangular (`WellFormed`). -/
theorem augGramTable_wellFormed (inst : ProjectionInstance) :
    (augGramTable inst).WellFormed :=
  Cslib.RowTable.wellFormed_tabulate _ _ _

/-- In-bounds entry lookup on `augGramTable inst`. -/
theorem augGramTable_entry (inst : ProjectionInstance) {i j : ℕ}
    (hi : i < inst.rows) (hj : j < inst.rows + 1) :
    (augGramTable inst).entry i j =
      if j < inst.rows then gramMatSum inst i j inst.cols
      else gramRhsSum inst i inst.cols :=
  Cslib.RowTable.entry_tabulate_of_lt _ hi hj

/-- Pivot row recorded for column `col` in `st`, or `m` if `col` is non-pivot. -/
@[expose] def pivOfCol (st : BareissState) (m col : ℕ) : ℕ :=
  match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col) with
  | some (p, _) => p
  | none => m

/-- Final `BareissState` after eliminating all `inst.rows` Gram columns. -/
@[expose] def gramBareissFinal (inst : ProjectionInstance) : BareissState :=
  bareissElimCols (augGramTable inst) inst.rows

/-- Minor-scaled dual solution entry `y_num[col]` read from `gramBareissFinal inst`. -/
@[expose] def gramYNum (inst : ProjectionInstance) (col : ℕ) : ℤ :=
  let st := gramBareissFinal inst
  let p := pivOfCol st inst.rows col
  if p < inst.rows then st.table.entry p inst.rows else 0

/-- Partial extracted projection numerator `p_den * c[j] - ∑_{col < len} A[col, j] * y_num[col]`. -/
@[expose] def projExtractSum (inst : ProjectionInstance) (j len : ℕ) : ℤ :=
  (gramBareissFinal inst).pivotDet * objGet inst j -
    ∑ col ∈ Finset.range len, matGet inst col j * gramYNum inst col

/-- Extracted integer projection numerator vector `p_num`. -/
@[expose] def projNumVec (inst : ProjectionInstance) (j : Fin inst.cols) : ℤ :=
  projExtractSum inst j.val inst.rows

/-- Extracted nonzero integer projection denominator `p_den`. -/
@[expose] def projDenVal (inst : ProjectionInstance) : ℤ :=
  (gramBareissFinal inst).pivotDet

/-! ### Algebraic Gram–Bareiss correctness over `ℚ` -/

private def gramRatSys (inst : ProjectionInstance) : LinearSystemInput :=
  let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ := inst.toMatrix.map (Int.cast : ℤ → ℚ)
  ⟨Cslib.RowTable.ofMatrix (AQ * AQᵀ),
    (List.range inst.rows).map fun i => (gramRhsSum inst i inst.cols : ℚ)⟩

private theorem clearDenoms_gramRatSys (inst : ProjectionInstance) :
    clearDenoms (augmentRatTable (gramRatSys inst).matrix (gramRatSys inst).rhs) =
      augGramTable inst := by
  set sys := gramRatSys inst
  set AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ := inst.toMatrix.map (Int.cast : ℤ → ℚ)
  set aug := augmentRatTable sys.matrix sys.rhs
  have haug : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      aug.entry i j = ((augGramTable inst).entry i j : ℚ) := fun i hi j hj => by
    have h := augmentRatTable_toMatrix_apply sys.matrix sys.rhs ⟨i, hi⟩ ⟨j, hj⟩
    rw [Cslib.RowTable.toMatrix_apply, show sys.matrix.toMatrix = AQ * AQᵀ by
      simp [sys, gramRatSys, AQ]] at h
    change aug.entry i j =
      if hj' : j < inst.rows then (AQ * AQᵀ) ⟨i, hi⟩ ⟨j, hj'⟩ else sys.rhs.getD i 0 at h
    rw [h, augGramTable_entry inst hi hj]
    split_ifs with hlt
    · simp [Matrix.mul_apply, AQ, ProjectionInstance.toMatrix, gramMatSum, matGet,
        ← Fin.sum_univ_eq_sum_range]
    · simp [sys, gramRatSys, List.getD_eq_getElem?_getD, hi]
  refine Cslib.RowTable.eq_of_wellFormed_of_entry_eq (clearDenoms_wellFormed aug)
    (augGramTable_wellFormed inst) rfl rfl fun i hi j hj => ?_
  have hi' : i < inst.rows := hi
  have hj' : j < inst.rows + 1 := hj
  have hden1 : rowDenomProd (normalizedRatRow aug i) = 1 :=
    le_antisymm (by
      simpa using rowDenomProd_le_pow (b := 0) fun q hq => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
        rw [haug i hi' k (List.mem_range.mp hk)]
        simp) (rowDenomProd_pos _)
  change ((clearDenoms aug).rows.getD i []).getD j 0 = (augGramTable inst).entry i j
  simp only [clearDenoms, show aug.numRows = inst.rows from rfl, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi', Option.map_some, Option.getD_some]
  rw [clearRow, hden1]
  simp [normalizedRatRow, show aug.numCols = inst.rows + 1 from rfl, List.getElem?_range hj',
    haug i hi' j hj']

/-- Over `ℚ`, the normal system `(A * Aᵀ) *ᵥ y = A *ᵥ c` is unconditionally consistent for every
matrix `A` (including rank-deficient `A`), and `projNumVec` / `projDenVal` yield the exact
orthogonal projection of `c` onto `ker(A)`. -/
theorem gramBareiss_projection_correct (inst : ProjectionInstance) :
    projDenVal inst ≠ 0 ∧
      let p : Fin inst.cols → ℚ := fun j => (projNumVec inst j : ℚ) / (projDenVal inst : ℚ)
      let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ := inst.toMatrix.map (Int.cast : ℤ → ℚ)
      let cQ : Fin inst.cols → ℚ := fun j => (inst.objVec j : ℚ)
      AQ *ᵥ p = 0 ∧ cQ - p ∈ LinearMap.range AQᵀ.mulVecLin := by
  set st := gramBareissFinal inst
  have hinv := bareissElimCols_inv (augGramTable_wellFormed inst)
    (colLimit := inst.rows) (Nat.le_succ inst.rows)
  refine ⟨hinv.pivotDet_ne_zero, ?_⟩
  intro p AQ cQ
  set sys := gramRatSys inst
  have hGMat : sys.matrix.toMatrix = AQ * AQᵀ := by simp [sys, gramRatSys, AQ]
  have hRhs : (fun i : Fin inst.rows => sys.rhs.getD i.val 0) = AQ *ᵥ cQ := by
    ext i
    simp [sys, gramRatSys, List.getD_eq_getElem?_getD, i.isLt, mulVec, dotProduct, AQ, cQ,
      ProjectionInstance.toMatrix, ProjectionInstance.objVec, gramRhsSum, matGet, objGet,
      ← Fin.sum_univ_eq_sum_range]
  have hex : ∃ y : Fin inst.rows → ℚ,
      sys.matrix.toMatrix *ᵥ y = fun i : Fin inst.rows => sys.rhs.getD i.val 0 := by
    obtain ⟨p₀, hp₀, _, ⟨y₀, hy₀⟩, hsum⟩ := Submodule.mem_sup.mp (by
      rw [← dotOrthogonal_ker_mulVecLin AQ, sup_dotOrthogonal_eq_top]
      exact Submodule.mem_top : cQ ∈ LinearMap.ker AQ.mulVecLin ⊔ LinearMap.range AQᵀ.mulVecLin)
    refine ⟨y₀, ?_⟩
    rw [hGMat, hRhs, ← hsum, mulVec_add, show AQ *ᵥ p₀ = 0 from hp₀, zero_add, ← hy₀,
      mulVecLin_apply, mulVec_mulVec]
    rfl
  obtain ⟨hsol_ok, hsol_none⟩ := ratSolve_spec sys
  cases hsol : (ratSolve sys).solution with
  | none => exact False.elim ((hsol_none.mp hsol) hex)
  | some xList =>
    obtain ⟨-, hx_mulVec⟩ := hsol_ok xList hsol
    have hx_eq : (AQ * AQᵀ) *ᵥ (fun col : Fin inst.rows => xList.getD col.val 0) = AQ *ᵥ cQ :=
      hGMat ▸ hRhs ▸ hx_mulVec
    dsimp only [ratSolve] at hsol
    rw [show sys.matrix.numCols = inst.rows from rfl, show sys.matrix.numRows = inst.rows from rfl,
      clearDenoms_gramRatSys inst,
      show bareissElimCols (augGramTable inst) inst.rows = st from rfl] at hsol
    split_ifs at hsol
    have hxList_eq := Option.some.inj hsol
    let ySol : Fin inst.rows → ℚ := fun col => (gramYNum inst col.val : ℚ) / (st.pivotDet : ℚ)
    have hySol_eq : (fun col : Fin inst.rows => xList.getD col.val 0) = ySol := by
      ext col
      simp only [ySol, ← hxList_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range col.isLt, Option.map_some, Option.getD_some, gramYNum, pivOfCol,
        show gramBareissFinal inst = st from rfl]
      cases hfind : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col.val) with
      | none => simp
      | some pc =>
        have hpiv_lt : pc.1 < inst.rows :=
          hinv.row_lt pc.1 (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).left
        simp [hpiv_lt, Rat.divInt_eq_div]
    rw [hySol_eq] at hx_eq
    have hp_eq : p = cQ - AQᵀ *ᵥ ySol := by
      have hdenQ_ne : (st.pivotDet : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hinv.pivotDet_ne_zero
      ext j
      simp only [p, projNumVec, projExtractSum, projDenVal, Pi.sub_apply, mulVec, dotProduct,
        transpose_apply, AQ, cQ, ySol, ProjectionInstance.toMatrix, ProjectionInstance.objVec,
        matGet, objGet, of_apply, map_apply, show gramBareissFinal inst = st from rfl,
        ← Fin.sum_univ_eq_sum_range]
      push_cast
      rw [sub_div, mul_div_cancel_left₀ _ hdenQ_ne, div_eq_mul_inv, Finset.sum_mul]
      simp [← div_eq_mul_inv, mul_div_assoc]
    exact ⟨by rw [hp_eq, mulVec_sub, mulVec_mulVec, hx_eq, sub_self],
      ⟨ySol, by rw [mulVecLin_apply, hp_eq, sub_sub_cancel]⟩⟩

/-! ### Polynomial signed word-width envelope and phase fit bundles -/

private def gramBound (d L : ℕ) : ℕ :=
  (d + 1) * 2 ^ (2 * max L 1)

private def minorBound (m d L : ℕ) : ℕ :=
  stageEntryBound m (m + 1) (gramBound d L)

private def arithEnvelope (m d L : ℕ) : ℕ :=
  2 * minorBound m d L ^ 2

/-- Every `bareissGramWidth d L` is at least `32`. -/
theorem bareissGramWidth_ge_32 (d L : ℕ) : 32 ≤ bareissGramWidth d L := by
  unfold bareissGramWidth
  have := le_max_right L 1
  exact (show 32 = 8 * 4 from rfl) ▸ Nat.mul_le_mul (by omega) (by omega)

private theorem gramBound_le_pow (m d L : ℕ) :
    gramBound d L ≤ (gramBound d L + 1) ^ (m + 1) :=
  (Nat.le_succ _).trans ((pow_one _).symm.le.trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos m)))

private theorem gramBound_le_minorBound (m d L : ℕ) : gramBound d L ≤ minorBound m d L := by
  unfold minorBound stageEntryBound
  rw [Nat.min_eq_left (Nat.le_succ m)]
  exact (gramBound_le_pow m d L).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))

private theorem two_pow_le_gramBound (d L : ℕ) : 2 ^ L ≤ gramBound d L :=
  (Nat.pow_le_pow_right (by decide) (by have := le_max_left L 1; omega)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem minorBound_mul_le_arithEnvelope (m d L : ℕ) :
    minorBound m d L * minorBound m d L ≤ arithEnvelope m d L := by
  unfold arithEnvelope
  rw [← sq]
  exact Nat.le_mul_of_pos_left _ (by decide)

private theorem fits_of_le_minor {m d L w : ℕ}
    (hEnv : Signed.Fits (w - 2) (arithEnvelope m d L : ℤ))
    {z : ℤ} (hz : z.natAbs ≤ minorBound m d L) : Signed.Fits (w - 2) z :=
  hEnv.of_natAbs_le (hz.trans ((Nat.le_mul_of_pos_right _
    (one_le_stageEntryBound _ _ _)).trans (minorBound_mul_le_arithEnvelope m d L)))

private theorem fits_mul_of_le_minor {m d L w : ℕ}
    (hEnv : Signed.Fits (w - 2) (arithEnvelope m d L : ℤ))
    {a b : ℤ} (ha : a.natAbs ≤ minorBound m d L) (hb : b.natAbs ≤ minorBound m d L) :
    Signed.Fits (w - 2) (a * b) :=
  hEnv.of_natAbs_le (((Int.natAbs_mul a b).symm ▸ Nat.mul_le_mul ha hb).trans
    (minorBound_mul_le_arithEnvelope m d L))

private theorem arithEnvelope_fits {m n L w : ℕ} (hw : bareissGramWidth (m + n) L ≤ w) :
    Signed.Fits (w - 2) (arithEnvelope m (m + n) L : ℤ) := by
  set d := m + n
  set L' := max L 1
  set c := Nat.clog 2 (d + 3)
  have hw32 : 32 ≤ w := (bareissGramWidth_ge_32 d L).trans hw
  have hL'1 : 1 ≤ L' := le_max_right L 1
  have hclog : d + 3 ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) (d + 3)
  have hgb : gramBound d L + 1 ≤ 2 ^ (2 * L' + c) := by
    have hp : 1 ≤ 2 ^ (2 * L') := Nat.two_pow_pos _
    have h1 : gramBound d L + 1 ≤ (d + 3) * 2 ^ (2 * L') := by
      unfold gramBound
      nlinarith
    exact (h1.trans (Nat.mul_le_mul_right _ hclog)).trans_eq (by rw [← Nat.pow_add, Nat.add_comm])
  have hminor : minorBound m d L ≤ 2 ^ ((2 * L' + 2 * c) * (d + 2)) := by
    have pow_le : ∀ {a k}, a ≤ 2 ^ k → a ^ (m + 1) ≤ 2 ^ (k * (d + 2)) := fun h =>
      ((Nat.pow_le_pow_left h _).trans
        (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))).trans_eq (Nat.pow_mul 2 _ _).symm
    unfold minorBound stageEntryBound
    rw [Nat.min_eq_left (Nat.le_succ m)]
    have hfact := (Nat.factorial_le_pow _).trans (pow_le ((by omega : m + 1 ≤ d + 3).trans hclog))
    exact (Nat.mul_le_mul hfact (pow_le hgb)).trans_eq <| by
      rw [← Nat.pow_add]
      congr 1
      ring
  have henv : arithEnvelope m d L ≤ 2 ^ (4 * (d + 2) * L' + 4 * (d + 2) * c + 1) := by
    unfold arithEnvelope
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hminor 2)).trans_eq <| by
      rw [← Nat.pow_mul, ← pow_succ']
      congr 1
      ring
  have hexp_lt : 4 * (d + 2) * L' + 4 * (d + 2) * c + 1 < w - 3 := by
    have hbg : 4 * (d + 2) * (2 * L' + c + 2) ≤ w := hw
    have hexp : 4 * (d + 2) * (2 * L' + c + 2) =
        2 * (4 * (d + 2) * L') + 4 * (d + 2) * c + 8 * (d + 2) := by ring
    have hA1 : 8 ≤ 4 * (d + 2) * L' :=
      (show 8 = 8 * 1 from rfl) ▸ Nat.mul_le_mul (by omega) hL'1
    omega
  refine ⟨by omega, le_trans (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _), ?_⟩
  rw [show (w - 2) - 1 = w - 3 by omega]
  exact_mod_cast lt_of_le_of_lt henv (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt)

private theorem list_getD_natAbs_lt {xs : List ℤ} {L : ℕ}
    (hxs : ∀ z ∈ xs, z.natAbs < 2 ^ L) (k : ℕ) : (xs.getD k 0).natAbs < 2 ^ L := by
  rcases Nat.lt_or_ge k xs.length with hlt | hge
  · rw [List.getD_eq_getElem _ _ hlt]
    exact hxs _ (List.getElem_mem hlt)
  · rw [List.getD_eq_default _ _ hge]
    exact Nat.two_pow_pos L

private theorem sum_range_natAbs_le (t B : ℕ) (f : ℕ → ℤ)
    (hf : ∀ k < t, (f k).natAbs ≤ B) : (∑ k ∈ Finset.range t, f k).natAbs ≤ t * B := by
  induction t with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (ih fun k hk => hf k (Nat.lt_succ_of_lt hk)) (hf u (Nat.lt_succ_self u)))

private theorem gramPartial_natAbs_le {inst : ProjectionInstance} {L : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    {len : ℕ} (hlen : len ≤ inst.cols) (i j : ℕ) :
    (gramRhsSum inst i len).natAbs ≤ gramBound (inst.rows + inst.cols) L ∧
      (gramMatSum inst i j len).natAbs ≤ gramBound (inst.rows + inst.cols) L := by
  have h2L : 2 ^ L * 2 ^ L ≤ 2 ^ (2 * max L 1) := by
    rw [← Nat.pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (le_max_left L 1))
  have hcap : len * 2 ^ (2 * max L 1) ≤ gramBound (inst.rows + inst.cols) L :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨(sum_range_natAbs_le len _ _ fun k _ =>
      ((Int.natAbs_mul _ _).symm ▸ Nat.mul_le_mul (list_getD_natAbs_lt hMagA _).le
        (list_getD_natAbs_lt hMagC _).le).trans h2L).trans hcap,
    (sum_range_natAbs_le len _ _ fun k _ =>
      ((Int.natAbs_mul _ _).symm ▸ Nat.mul_le_mul (list_getD_natAbs_lt hMagA _).le
        (list_getD_natAbs_lt hMagA _).le).trans h2L).trans hcap⟩

private theorem bareissStage_natAbs_le {inst : ProjectionInstance} {L col : ℕ}
    {st : BareissState} (hinv : BareissInv (augGramTable inst) col st)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L) :
    (∀ i < inst.rows, ∀ j < inst.rows + 1,
      (st.table.entry i j).natAbs ≤ minorBound inst.rows (inst.rows + inst.cols) L) ∧
      st.pivotDet.natAbs ≤ minorBound inst.rows (inst.rows + inst.cols) L := by
  have haug : ∀ (i : Fin (augGramTable inst).numRows) (j : Fin (augGramTable inst).numCols),
      |(augGramTable inst).toMatrix i j| ≤ (gramBound (inst.rows + inst.cols) L : ℤ) :=
    fun i j => by
      rw [← Int.natCast_natAbs, Int.ofNat_le, Cslib.RowTable.toMatrix_apply,
        augGramTable_entry inst i.isLt j.isLt]
      obtain ⟨hRhs, hMat⟩ := gramPartial_natAbs_le hMagA hMagC le_rfl i.val j.val
      split_ifs
      exacts [hMat, hRhs]
  obtain ⟨htbl, hdet⟩ := bareissInv_entry_bound hinv haug
  exact ⟨fun i hi j hj => Int.ofNat_le.mp (Int.natCast_natAbs _ ▸ htbl ⟨i, hi⟩ ⟨j, hj⟩),
    Int.ofNat_le.mp (Int.natCast_natAbs _ ▸ hdet)⟩

private theorem input_natAbs_le_minor {inst : ProjectionInstance} {L : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L) :
    (∀ r j, (matGet inst r j).natAbs ≤ minorBound inst.rows (inst.rows + inst.cols) L) ∧
      (∀ j, (objGet inst j).natAbs ≤ minorBound inst.rows (inst.rows + inst.cols) L) := by
  have h2L := (two_pow_le_gramBound (inst.rows + inst.cols) L).trans
    (gramBound_le_minorBound inst.rows (inst.rows + inst.cols) L)
  exact ⟨fun _ _ => (list_getD_natAbs_lt hMagA _).le.trans h2L,
    fun _ => (list_getD_natAbs_lt hMagC _).le.trans h2L⟩

/-- Signed `(w - 2)`-bit fits for Phase-1 Gram accumulation. -/
theorem gramStep_signedFits {inst : ProjectionInstance} {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    {len : ℕ} (hlen : len ≤ inst.cols) (i j k : ℕ) :
    Signed.Fits (w - 2) (matGet inst i k) ∧ Signed.Fits (w - 2) (objGet inst k) ∧
      Signed.Fits (w - 2) (matGet inst i k * objGet inst k) ∧
      Signed.Fits (w - 2) (gramRhsSum inst i len) ∧ Signed.Fits (w - 2) (matGet inst j k) ∧
      Signed.Fits (w - 2) (matGet inst i k * matGet inst j k) ∧
      Signed.Fits (w - 2) (gramMatSum inst i j len) := by
  have hEnv := arithEnvelope_fits hw
  have hgb := gramBound_le_minorBound inst.rows (inst.rows + inst.cols) L
  obtain ⟨hA, hC⟩ := input_natAbs_le_minor hMagA hMagC
  obtain ⟨hRhs, hMat⟩ := gramPartial_natAbs_le hMagA hMagC hlen i j
  exact ⟨fits_of_le_minor hEnv (hA i k), fits_of_le_minor hEnv (hC k),
    fits_mul_of_le_minor hEnv (hA i k) (hC k), fits_of_le_minor hEnv (hRhs.trans hgb),
    fits_of_le_minor hEnv (hA j k), fits_mul_of_le_minor hEnv (hA i k) (hA j k),
    fits_of_le_minor hEnv (hMat.trans hgb)⟩

/-- Signed `(w - 2)`-bit fits for all operands and intermediates of one Sylvester–Bareiss cell
update `(T[p, col] * T[i, j] - T[i, col] * T[p, j]) / pivotDet`. -/
theorem bareissCell_signedFits {inst : ProjectionInstance} {w L col p i j : ℕ}
    {st : BareissState} (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hinv : BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows) (hi : i < inst.rows) (hj : j < inst.rows + 1) :
    Signed.Fits (w - 2) (st.table.entry p col) ∧ Signed.Fits (w - 2) (st.table.entry i j) ∧
      Signed.Fits (w - 2) (st.table.entry i col) ∧ Signed.Fits (w - 2) (st.table.entry p j) ∧
      Signed.Fits (w - 2) st.pivotDet ∧
      Signed.Fits (w - 2) (st.table.entry p col * st.table.entry i j) ∧
      Signed.Fits (w - 2) (st.table.entry i col * st.table.entry p j) ∧
      Signed.Fits (w - 2)
        (st.table.entry p col * st.table.entry i j -
          st.table.entry i col * st.table.entry p j) := by
  have hEnv := arithEnvelope_fits hw
  obtain ⟨htbl, hdet⟩ := bareissStage_natAbs_le hinv hMagA hMagC
  have hpc := htbl p hp col (Nat.lt_succ_of_lt hcol)
  have hij := htbl i hi j hj
  have hic := htbl i hi col (Nat.lt_succ_of_lt hcol)
  have hpj := htbl p hp j hj
  refine ⟨fits_of_le_minor hEnv hpc, fits_of_le_minor hEnv hij, fits_of_le_minor hEnv hic,
    fits_of_le_minor hEnv hpj, fits_of_le_minor hEnv hdet, fits_mul_of_le_minor hEnv hpc hij,
    fits_mul_of_le_minor hEnv hic hpj, hEnv.of_natAbs_le ((Int.natAbs_sub_le _ _).trans ?_)⟩
  have hp1 := (Int.natAbs_mul _ _).symm ▸ Nat.mul_le_mul hpc hij
  have hp2 := (Int.natAbs_mul _ _).symm ▸ Nat.mul_le_mul hic hpj
  unfold arithEnvelope
  rw [sq]
  linarith

/-- Signed `(w - 2)`-bit fits for Phase-3 extraction and output certificates. -/
theorem extract_signedFits {inst : ProjectionInstance} {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L) :
    Signed.Fits (w - 2) (gramBareissFinal inst).pivotDet ∧
      (∀ p < inst.rows,
        Signed.Fits (w - 2) ((gramBareissFinal inst).table.entry p inst.rows)) ∧
      (∀ r j, Signed.Fits (w - 2) (matGet inst r j)) ∧
      (∀ j, Signed.Fits (w - 2) (objGet inst j)) ∧
      (∀ j, Signed.Fits (w - 2) ((gramBareissFinal inst).pivotDet * objGet inst j)) ∧
      (∀ col j p, p < inst.rows →
        Signed.Fits (w - 2)
          (matGet inst col j * (gramBareissFinal inst).table.entry p inst.rows)) ∧
      (∀ {len}, len ≤ inst.rows → ∀ j, Signed.Fits (w - 2) (projExtractSum inst j len)) := by
  have hEnv := arithEnvelope_fits hw
  have hinv := bareissElimCols_inv (augGramTable_wellFormed inst)
    (colLimit := inst.rows) (Nat.le_succ inst.rows)
  obtain ⟨htbl, hdet⟩ := bareissStage_natAbs_le hinv hMagA hMagC
  obtain ⟨hA, hC⟩ := input_natAbs_le_minor hMagA hMagC
  set M := minorBound inst.rows (inst.rows + inst.cols) L
  refine ⟨fits_of_le_minor hEnv hdet,
    fun p hp => fits_of_le_minor hEnv (htbl p hp inst.rows (Nat.lt_succ_self _)),
    fun r j => fits_of_le_minor hEnv (hA r j), fun j => fits_of_le_minor hEnv (hC j),
    fun j => fits_mul_of_le_minor hEnv hdet (hC j),
    fun col j p hp => fits_mul_of_le_minor hEnv (hA col j)
      (htbl p hp inst.rows (Nat.lt_succ_self _)),
    fun {len} hlen j => hEnv.of_natAbs_le ?_⟩
  have hm1_2L_le_M : (inst.rows + 1) * 2 ^ L ≤ M := by
    unfold M minorBound stageEntryBound
    rw [Nat.min_eq_left (Nat.le_succ inst.rows)]
    exact Nat.mul_le_mul (Nat.self_le_factorial _)
      ((two_pow_le_gramBound _ L).trans (gramBound_le_pow inst.rows _ L))
  have hsum_le : (∑ col ∈ Finset.range len, matGet inst col j * gramYNum inst col).natAbs ≤
      len * (2 ^ L * M) :=
    sum_range_natAbs_le len (2 ^ L * M) _ fun col _ => by
      refine (Int.natAbs_mul _ _).symm ▸ Nat.mul_le_mul (list_getD_natAbs_lt hMagA _).le ?_
      dsimp only [gramYNum]
      split_ifs with hp
      · exact htbl _ hp inst.rows (Nat.lt_succ_self _)
      · simp
  have hhead : (gramBareissFinal inst).pivotDet.natAbs * (objGet inst j).natAbs ≤ 2 ^ L * M :=
    Nat.mul_comm _ _ ▸ Nat.mul_le_mul (list_getD_natAbs_lt hMagC _).le hdet
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul]
  calc (gramBareissFinal inst).pivotDet.natAbs * (objGet inst j).natAbs +
        (∑ col ∈ Finset.range len, matGet inst col j * gramYNum inst col).natAbs
      ≤ 2 ^ L * M + inst.rows * (2 ^ L * M) :=
        Nat.add_le_add hhead (hsum_le.trans (Nat.mul_le_mul_right _ hlen))
    _ = ((inst.rows + 1) * 2 ^ L) * M := by ring
    _ ≤ M * M := Nat.mul_le_mul_right M hm1_2L_le_M
    _ ≤ arithEnvelope inst.rows (inst.rows + inst.cols) L :=
        minorBound_mul_le_arithEnvelope inst.rows (inst.rows + inst.cols) L

end Cslib.Algorithms.WordRAM.LinearProgramming.Internal
