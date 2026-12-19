/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead.SemanticReadOne
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import Mathlib.Data.List.Intervals
import Mathlib.Tactic.Linarith

/-!
# Out-degree-`1` Hamiltonian path predicate and accepting-semantic-read-once upper bound

Defines the explicit `n × n` out-degree-`1` Hamiltonian path predicate `outDegOneHamMatrix n`,
row-major grid primitives (`juknaCell`, `hamEntry`, `hamRowUnique`, `hamStep`), functional-path
injectivity (`functional_path_injective`), and Jukna's polynomial-size (`≤ n ^ 4 + 2`) time-`n ^ 2`
accepting-semantic-read-once deterministic branching program (`outDegOneHam_upper_bound`).
-/

public section

namespace Cslib.BranchingPrograms

/-! ### Row-major grid indexing and Hamiltonian-row primitives -/

namespace JuknaInternal

/-- Row-major matrix entry `(i, j)` of `X : Fin (n * n) → Bool`, defaulting to `false` out of
bounds. -/
@[expose] def hamEntry (n : ℕ) (X : Fin (n * n) → Bool) (i j : ℕ) : Bool :=
  if h : i * n + j < n * n then X ⟨i * n + j, h⟩ else false

/-- Returns `some w` iff row `i` of `X` has a unique `true` entry, located at column `w < n`. -/
@[expose] def hamRowUnique (n : ℕ) (X : Fin (n * n) → Bool) (i : ℕ) : Option ℕ :=
  match (List.range n).filter (fun j => hamEntry n X i j) with
  | [w] => some w
  | _ => none

/-- Single fold step tracking the unique out-neighbor along a length-`(n - 1)` Hamiltonian walk from
`0` to `n - 1`. -/
@[expose] def hamStep (n : ℕ) (X : Fin (n * n) → Bool) (acc : Option ℕ) (t : ℕ) : Option ℕ :=
  match acc with
  | none => none
  | some v =>
    match hamRowUnique n X v with
    | none => none
    | some w =>
      if t + 1 < n - 1 then (if w = n - 1 then none else some w)
      else (if w = n - 1 then some w else none)

end JuknaInternal

/-- Explicit `n × n` out-degree-`1` Hamiltonian path predicate on `Fin (n * n) → Bool` in row-major
indexing `i * n + j`: checks that `2 ≤ n`, row `n - 1` is all `false`, every row `i < n - 1` has a
unique `true` entry `w_i`, and iterating `i ↦ w_i` from `0` stays below `n - 1` for `n - 2` steps
and reaches `n - 1` at step `n - 1`. -/
@[expose] def outDegOneHamMatrix (n : ℕ) (X : Fin (n * n) → Bool) : Bool :=
  if n < 2 then false
  else
    ((List.range (n - 1)).foldl (JuknaInternal.hamStep n X) (some 0)).isSome &&
      (List.range n).all (fun j => !JuknaInternal.hamEntry n X (n - 1) j)

namespace JuknaInternal

/-- Unfolding of `outDegOneHamMatrix n X` for `2 ≤ n` in terms of `hamStep` and `hamEntry`. -/
theorem outDegOneHamMatrix_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) (X : Fin (n * n) → Bool) :
    outDegOneHamMatrix n X =
      (((List.range (n - 1)).foldl (hamStep n X) (some 0)).isSome &&
        (List.range n).all (fun j => !hamEntry n X (n - 1) j)) := by
  have hlt : ¬ n < 2 := by omega
  simp only [outDegOneHamMatrix, hlt, ↓reduceIte]

/-- Folding `hamStep` from `none` remains `none`. -/
@[simp]
theorem hamStep_foldl_none {n : ℕ} (X : Fin (n * n) → Bool) (l : List ℕ) :
    l.foldl (hamStep n X) none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem hamRowUnique_eq_some_iff_filter {n : ℕ} (X : Fin (n * n) → Bool) (i w : ℕ) :
    hamRowUnique n X i = some w ↔ (List.range n).filter (fun j => hamEntry n X i j) = [w] := by
  unfold hamRowUnique
  cases (List.range n).filter (fun j => hamEntry n X i j) with
  | nil => simp
  | cons a l => cases l <;> simp

/-- Characterization of `hamRowUnique n X i = some w`: `w < n` and `w` is the unique `true` column
in row `i`. -/
theorem hamRowUnique_eq_some_iff {n : ℕ} (X : Fin (n * n) → Bool) (i w : ℕ) :
    hamRowUnique n X i = some w ↔
      w < n ∧ ∀ j < n, hamEntry n X i j = decide (j = w) := by
  rw [hamRowUnique_eq_some_iff_filter]
  constructor
  · intro hf
    obtain ⟨hrng, hew⟩ := List.mem_filter.mp (hf ▸ List.mem_singleton_self w)
    refine ⟨List.mem_range.mp hrng, fun j hj => ?_⟩
    by_cases hjw : j = w
    · subst hjw
      simpa using hew
    · simp only [hjw, decide_false, Bool.eq_false_iff]
      intro htrue
      have hmem := List.mem_filter.mpr ⟨List.mem_range.mpr hj, htrue⟩
      rw [hf, List.mem_singleton] at hmem
      exact hjw hmem
  · rintro ⟨hw, hj_eq⟩
    have hsplit : List.range n = List.Ico 0 w ++ (w :: List.Ico (w + 1) n) := by
      rw [← List.Ico.zero_bot n, ← List.Ico.eq_cons hw,
        List.Ico.append_consecutive (Nat.zero_le w) (le_of_lt hw)]
    have hnil {a b : ℕ} (hb : b ≤ n) (havoid : w < a ∨ b ≤ w) :
        (List.Ico a b).filter (fun j => hamEntry n X i j) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      have hj_b := List.Ico.mem.mp hj
      rw [hj_eq j (lt_of_lt_of_le hj_b.2 hb)]
      simp [show j ≠ w by omega]
    rw [hsplit, List.filter_append, hnil (le_of_lt hw) (Or.inr le_rfl), List.nil_append,
      List.filter_cons_of_pos (by simpa using hj_eq w hw),
      hnil le_rfl (Or.inl (Nat.lt_succ_self w))]

/-- Row-major coordinate `r * n + c` in `Fin (n * n)`. -/
@[expose] def juknaCell {n : ℕ} (r c : ℕ) (hr : r < n) (hc : c < n) : Fin (n * n) :=
  ⟨r * n + c, by
    calc r * n + c < r * n + n := Nat.add_lt_add_left hc _
      _ = (r + 1) * n := (Nat.succ_mul r n).symm
      _ ≤ n * n := Nat.mul_le_mul_right n hr⟩

/-- Row index recovered from `juknaCell r c` by integer division by `n`. -/
@[simp, scoped grind =]
theorem juknaCell_div_n {n r c : ℕ} (hr : r < n) (hc : c < n) :
    (juknaCell r c hr hc).val / n = r := by
  simp only [juknaCell]
  rw [mul_comm r n, Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hc, add_zero]

/-- Column index recovered from `juknaCell r c` by remainder modulo `n`. -/
@[simp, scoped grind =]
theorem juknaCell_mod_n {n r c : ℕ} (hr : r < n) (hc : c < n) :
    (juknaCell r c hr hc).val % n = c := by
  simp only [juknaCell]
  rw [mul_comm r n, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- Two `juknaCell` coordinates coincide iff their row and column indices coincide. -/
@[simp, scoped grind =]
theorem juknaCell_eq_iff {n r₁ c₁ r₂ c₂ : ℕ}
    (hr₁ : r₁ < n) (hc₁ : c₁ < n) (hr₂ : r₂ < n) (hc₂ : c₂ < n) :
    juknaCell r₁ c₁ hr₁ hc₁ = juknaCell r₂ c₂ hr₂ hc₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have hd := congrArg (fun z : Fin (n * n) => z.val / n) h
    have hm := congrArg (fun z : Fin (n * n) => z.val % n) h
    grind
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `hamEntry n X i j` on in-bounds indices reads `X (juknaCell i j hi hj)`. -/
@[simp]
theorem hamEntry_juknaCell {n : ℕ} (X : Fin (n * n) → Bool)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    hamEntry n X i j = X (juknaCell i j hi hj) := by
  have hlt : i * n + j < n * n := (juknaCell i j hi hj).isLt
  simp only [hamEntry, juknaCell, hlt, ↓reduceDIte]

/-- A finite sequence `v : Fin n → Fin n` whose transitions follow a deterministic step function
`step : ℕ → Option ℕ`, remaining below `n - 1` before index `n - 1` and reaching `n - 1` at index
`n - 1`, must visit `n` distinct vertices. -/
theorem functional_path_injective {n : ℕ} (hn : 1 ≤ n) (step : ℕ → Option ℕ)
    {v : Fin n → Fin n}
    (hstep : ∀ k : ℕ, (hk : k < n - 1) →
      (v ⟨k, by omega⟩).val < n - 1 ∧
        step (v ⟨k, by omega⟩).val = some (v ⟨k + 1, by omega⟩).val)
    (hend : (v ⟨n - 1, by omega⟩).val = n - 1) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  have hj_lt : j.val < n := j.isLt
  have hshift : ∀ s : ℕ, (hs : j.val + s ≤ n - 1) →
      (v ⟨i.val + s, by omega⟩).val = (v ⟨j.val + s, by omega⟩).val := by
    intro s
    induction s with
    | zero => exact fun _ => congrArg Fin.val hij
    | succ s ih =>
      intro hs
      have hi_r := (hstep (i.val + s) (by omega)).2
      have hj_r := (hstep (j.val + s) (by omega)).2
      rw [ih (by omega)] at hi_r
      injection (hi_r.symm.trans hj_r)
  have hend_eq := hshift (n - 1 - j.val) (by omega)
  have hj_last : (⟨j.val + (n - 1 - j.val), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    Fin.ext (show j.val + (n - 1 - j.val) = n - 1 by omega)
  rw [hj_last, hend] at hend_eq
  have hi_lt := (hstep (i.val + (n - 1 - j.val)) (by omega)).1
  omega

/-! ### Polynomial-size accepting-semantic-read-once branching program -/

section JuknaUpperBound

private inductive JuknaNode (n : ℕ) where
  | scanRow (step : Fin (n - 1)) (cur : Fin (n - 1)) (col : Fin n) (found : Option (Fin n))
  | scanLast (col : Fin n)
  | sinkNode (b : Bool)

private def juknaNodeEquiv (n : ℕ) :
    JuknaNode n ≃ ((Fin (n - 1) × Fin (n - 1) × Fin n × Option (Fin n)) ⊕ Fin n) ⊕ Bool where
  toFun
    | .scanRow s c col f => .inl (.inl (s, c, col, f))
    | .scanLast col => .inl (.inr col)
    | .sinkNode b => .inr b
  invFun
    | .inl (.inl (s, c, col, f)) => .scanRow s c col f
    | .inl (.inr col) => .scanLast col
    | .inr b => .sinkNode b
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (⟨s, c, col, f⟩ | col) | b <;> rfl

private instance (n : ℕ) : Fintype (JuknaNode n) :=
  Fintype.ofEquiv _ (juknaNodeEquiv n).symm

private theorem card_juknaNode_le {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (JuknaNode n) ≤ n ^ 4 + 2 := by
  rw [Fintype.card_congr (juknaNodeEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    Fintype.card_bool]
  set m := n - 2
  rw [show n - 1 = m + 1 by omega, show n = m + 2 by omega]
  nlinarith only [Nat.zero_le (m ^ 2), Nat.zero_le m]

private def juknaRank {n : ℕ} : JuknaNode n → ℕ
  | .sinkNode _ => 0
  | .scanLast col => n - col.val
  | .scanRow step _ col _ => (n - 1 - step.val) * n + (n - col.val)

private def juknaAfterRow {n : ℕ} (hn : 2 ≤ n) (step : Fin (n - 1)) :
    Option (Fin n) → JuknaNode n
  | none => .sinkNode false
  | some w =>
    if hstep : step.val + 1 < n - 1 then
      if hw : w.val < n - 1 then .scanRow ⟨step.val + 1, hstep⟩ ⟨w.val, hw⟩ ⟨0, by omega⟩ none
      else .sinkNode false
    else
      if w.val = n - 1 then .scanLast ⟨0, by omega⟩
      else .sinkNode false

private theorem juknaRank_afterRow_lt {n : ℕ} (hn : 2 ≤ n) (step : Fin (n - 1))
    (found' : Option (Fin n)) :
    juknaRank (juknaAfterRow hn step found') < (n - 1 - step.val) * n + 1 := by
  have hs_lt : step.val < n - 1 := step.isLt
  cases found' with
  | none => simp [juknaAfterRow, juknaRank]
  | some w =>
    dsimp only [juknaAfterRow]
    split_ifs with hstep hw hwn <;> simp only [juknaRank]
    · have hmul : (n - 1 - (step.val + 1)) * n + n = (n - 1 - step.val) * n := by
        rw [← Nat.add_one_mul, show n - 1 - (step.val + 1) + 1 = n - 1 - step.val by omega]
      omega
    · omega
    · rw [show n - 1 - step.val = 1 by omega, Nat.one_mul]
      omega
    · omega

private def juknaAdvanceCol {n : ℕ} (hn : 2 ≤ n) (step cur : Fin (n - 1)) (col : Fin n)
    (found' : Option (Fin n)) : JuknaNode n :=
  if hcol : col.val + 1 < n then .scanRow step cur ⟨col.val + 1, hcol⟩ found'
  else juknaAfterRow hn step found'

private def juknaScanRowNext {n : ℕ} (hn : 2 ≤ n) (step cur : Fin (n - 1)) (col : Fin n)
    (found : Option (Fin n)) (b : Bool) : JuknaNode n :=
  match b, found with
  | true, some _ => .sinkNode false
  | true, none => juknaAdvanceCol hn step cur col (some col)
  | false, _ => juknaAdvanceCol hn step cur col found

private def juknaScanLastNext {n : ℕ} (col : Fin n) (b : Bool) : JuknaNode n :=
  if b then .sinkNode false
  else if hcol : col.val + 1 < n then .scanLast ⟨col.val + 1, hcol⟩
  else .sinkNode true

private def juknaGraph (n : ℕ) (hn : 2 ≤ n) :
    BranchingProgram.Graph (Fin (n * n)) Bool (JuknaNode n) where
  start := .scanRow ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ none
  node
    | .sinkNode b => .sink b
    | .scanLast col =>
        .branch (juknaCell (n - 1) col.val (by omega) col.isLt) (juknaScanLastNext col)
    | .scanRow step cur col found =>
        .branch (juknaCell cur.val col.val (lt_trans cur.isLt (by omega)) col.isLt)
          (juknaScanRowNext hn step cur col found)
  rank := juknaRank
  rank_lt v i next b h := by
    cases v with
    | sinkNode _ => cases h
    | scanLast col =>
      have := col.isLt
      injection h with _ hnext
      subst hnext
      dsimp only [juknaScanLastNext]
      split_ifs <;> simp only [juknaRank] <;> omega
    | scanRow step cur col found =>
      have := col.isLt
      have := step.isLt
      injection h with _ hnext
      subst hnext
      have hadv (f' : Option (Fin n)) :
          juknaRank (juknaAdvanceCol hn step cur col f') <
            juknaRank (.scanRow step cur col found) := by
        unfold juknaAdvanceCol
        split_ifs with hcol
        · simp only [juknaRank]
          omega
        · simpa only [juknaRank, show n - col.val = 1 by omega] using
            juknaRank_afterRow_lt hn step f'
      cases b <;> cases found
      · exact hadv none
      · exact hadv _
      · exact hadv (some col)
      · simp only [juknaScanRowNext, juknaRank]
        omega

private def rowCellList {n : ℕ} (r c : ℕ) (hr : r < n) : List (Fin (n * n)) :=
  ((List.finRange n).drop c).map fun j => juknaCell r j.val hr j.isLt

@[local simp, local grind =]
private theorem rowCellList_cons {n : ℕ} (r c : ℕ) (hr : r < n) (hc : c < n) :
    rowCellList r c hr = juknaCell r c hr hc :: rowCellList r (c + 1) hr := by
  rw [rowCellList, Cslib.ForMathlib.List.drop_finRange_eq_cons hc, List.map_cons]
  rfl

@[local simp, local grind =]
private theorem rowCellList_eq_nil_of_ge {n : ℕ} (r c : ℕ) (hr : r < n) (hc : n ≤ c) :
    rowCellList r c hr = [] := by
  rw [rowCellList, List.drop_eq_nil_of_le (by simpa using hc), List.map_nil]

private theorem juknaGraph_scanLast_spec {n : ℕ} (hn : 2 ≤ n) :
    ∀ (rem : ℕ) (col : Fin n) (X : Fin (n * n) → Bool),
      n - col.val = rem →
      (juknaGraph n hn).evalNode X (.scanLast col) =
        (List.Ico col.val n).all (fun j => !hamEntry n X (n - 1) j) ∧
      ((juknaGraph n hn).evalNode X (.scanLast col) = true →
        (juknaGraph n hn).queryList X (.scanLast col) =
          rowCellList (n - 1) col.val (by omega))
  | 0, col, _, hrem => absurd col.isLt (by omega)
  | rem + 1, col, X, hrem => by
      let G := juknaGraph n hn
      have hc_lt : col.val < n := col.isLt
      have hnode : G.node (.scanLast col) =
          .branch (juknaCell (n - 1) col.val (by omega) hc_lt) (juknaScanLastNext col) := rfl
      have hev_step := BranchingProgram.Graph.evalNode_branch X hnode
      have hq_step := G.queryList_branch X hnode
      rw [List.Ico.eq_cons hc_lt, List.all_cons, hamEntry_juknaCell X (by omega) hc_lt]
      cases hx : X (juknaCell (n - 1) col.val (by omega) hc_lt)
      · simp only [Bool.not_false, Bool.true_and]
        simp only [hx, juknaScanLastNext, Bool.false_eq_true, ↓reduceIte] at hev_step hq_step
        by_cases hcol : col.val + 1 < n
        · simp only [hcol, ↓reduceDIte] at hev_step hq_step
          obtain ⟨he_ih, hq_ih⟩ := juknaGraph_scanLast_spec hn rem ⟨col.val + 1, hcol⟩ X
            (show n - (col.val + 1) = rem by omega)
          refine ⟨hev_step.trans he_ih, fun htrue => ?_⟩
          have hq := hq_ih (hev_step ▸ htrue)
          grind
        · simp only [hcol, ↓reduceDIte] at hev_step hq_step
          have hc_end : n ≤ col.val + 1 := by omega
          have hqs : G.queryList X (.sinkNode true) = [] := G.queryList_sink X rfl
          refine ⟨?_, fun _ => by grind⟩
          rw [hev_step, List.Ico.eq_empty_iff.mpr hc_end, List.all_nil]
          exact BranchingProgram.Graph.evalNode_sink X rfl
      · simp only [Bool.not_true, Bool.false_and]
        simp only [hx, juknaScanLastNext, ↓reduceIte] at hev_step
        have hev : G.evalNode X (.scanLast col) = false :=
          hev_step.trans (BranchingProgram.Graph.evalNode_sink X rfl)
        exact ⟨hev, fun h => absurd (hev.symm.trans h) (by decide)⟩

private def rowHits {n : ℕ} (X : Fin (n * n) → Bool) (cur col : ℕ) (found : Option (Fin n)) :
    List ℕ :=
  found.toList.map Fin.val ++ (List.Ico col n).filter (fun j => hamEntry n X cur j)

private def ScanRowSpec {n : ℕ} (hn : 2 ≤ n) (step cur : Fin (n - 1)) (col : Fin n)
    (found : Option (Fin n)) (X : Fin (n * n) → Bool) : Prop :=
  (∀ w : ℕ, (hw : w < n) → rowHits X cur.val col.val found = [w] →
    (juknaGraph n hn).evalNode X (.scanRow step cur col found) =
      (juknaGraph n hn).evalNode X (juknaAfterRow hn step (some ⟨w, hw⟩)) ∧
    (juknaGraph n hn).queryList X (.scanRow step cur col found) =
      rowCellList cur.val col.val (lt_trans cur.isLt (by omega)) ++
        (juknaGraph n hn).queryList X (juknaAfterRow hn step (some ⟨w, hw⟩))) ∧
  ((∀ w, rowHits X cur.val col.val found ≠ [w]) →
    (juknaGraph n hn).evalNode X (.scanRow step cur col found) = false)

private theorem juknaGraph_scanRow_end {n : ℕ} (hn : 2 ≤ n) (step cur : Fin (n - 1)) (col : Fin n)
    (found found' : Option (Fin n)) (X : Fin (n * n) → Bool) (hcol : ¬ col.val + 1 < n)
    (hev : (juknaGraph n hn).evalNode X (.scanRow step cur col found) =
      (juknaGraph n hn).evalNode X (juknaAfterRow hn step found'))
    (hq : (juknaGraph n hn).queryList X (.scanRow step cur col found) =
      juknaCell cur.val col.val (lt_trans cur.isLt (by omega)) col.isLt ::
        (juknaGraph n hn).queryList X (juknaAfterRow hn step found'))
    (hhits : rowHits X cur.val col.val found = rowHits X cur.val (col.val + 1) found') :
    ScanRowSpec hn step cur col found X := by
  unfold ScanRowSpec
  have hc_end : n ≤ col.val + 1 := by omega
  have hnil : rowHits X cur.val col.val found = found'.toList.map Fin.val := by
    rw [hhits]
    simp [rowHits, List.Ico.eq_empty_iff.mpr hc_end]
  rw [hnil]
  cases found' with
  | none =>
    exact ⟨fun _ _ h => False.elim (by cases h),
      fun _ => hev.trans (BranchingProgram.Graph.evalNode_sink X rfl)⟩
  | some w₀ =>
    refine ⟨fun w hw hs => ?_, fun hnot => absurd rfl (hnot w₀.val)⟩
    have hweq : (⟨w, hw⟩ : Fin n) = w₀ := Fin.ext (by simpa using hs.symm)
    rw [hweq]
    exact ⟨hev, by grind⟩

private theorem juknaGraph_scanRow_spec {n : ℕ} (hn : 2 ≤ n) :
    ∀ (rem : ℕ) (step cur : Fin (n - 1)) (col : Fin n) (found : Option (Fin n))
      (X : Fin (n * n) → Bool), n - col.val = rem → ScanRowSpec hn step cur col found X
  | 0, _, _, col, _, _, hrem => absurd col.isLt (by omega)
  | rem + 1, step, cur, col, found, X, hrem => by
      let G := juknaGraph n hn
      have hcur_n : cur.val < n := lt_trans cur.isLt (by omega)
      have hnode : G.node (.scanRow step cur col found) =
          .branch (juknaCell cur.val col.val hcur_n col.isLt)
            (juknaScanRowNext hn step cur col found) := rfl
      have hev_step := BranchingProgram.Graph.evalNode_branch X hnode
      have hq_step := G.queryList_branch X hnode
      have hadv_spec (found' : Option (Fin n))
          (hnxt : juknaScanRowNext hn step cur col found
              (X (juknaCell cur.val col.val hcur_n col.isLt)) =
            juknaAdvanceCol hn step cur col found')
          (hhits : rowHits X cur.val col.val found = rowHits X cur.val (col.val + 1) found') :
          ScanRowSpec hn step cur col found X := by
        rw [hnxt, juknaAdvanceCol] at hev_step hq_step
        by_cases hcol : col.val + 1 < n
        · simp only [hcol, ↓reduceDIte] at hev_step hq_step
          obtain ⟨h1, h2⟩ := juknaGraph_scanRow_spec hn rem step cur ⟨col.val + 1, hcol⟩ found' X
            (show n - (col.val + 1) = rem by omega)
          unfold ScanRowSpec
          rw [hhits]
          refine ⟨fun w hw hs => ⟨hev_step.trans (h1 w hw hs).1, ?_⟩,
            fun hnot => hev_step.trans (h2 hnot)⟩
          have hq_ih := (h1 w hw hs).2
          grind
        · simp only [hcol, ↓reduceDIte] at hev_step hq_step
          exact juknaGraph_scanRow_end hn step cur col found found' X hcol hev_step hq_step hhits
      cases hx : X (juknaCell cur.val col.val hcur_n col.isLt)
      · refine hadv_spec found (by simp [juknaScanRowNext, hx]) ?_
        unfold rowHits
        have hf : hamEntry n X cur.val col.val = false := by
          rw [hamEntry_juknaCell X hcur_n col.isLt, hx]
        rw [List.Ico.eq_cons col.isLt, List.filter_cons_of_neg (by simp [hf])]
      · have hcons : (List.Ico col.val n).filter (fun j => hamEntry n X cur.val j) =
            col.val :: (List.Ico (col.val + 1) n).filter (fun j => hamEntry n X cur.val j) := by
          rw [List.Ico.eq_cons col.isLt,
            List.filter_cons_of_pos ((hamEntry_juknaCell X hcur_n col.isLt).trans hx)]
        cases found with
        | some w₀ =>
          have hne : ∀ w, rowHits X cur.val col.val (some w₀) ≠ [w] := fun w h => by
            unfold rowHits at h
            rw [hcons] at h
            cases h
          simp only [hx, juknaScanRowNext] at hev_step
          exact ⟨fun w _ hs => absurd hs (hne w),
            fun _ => hev_step.trans (BranchingProgram.Graph.evalNode_sink X rfl)⟩
        | none =>
          exact hadv_spec (some col) (by simp [juknaScanRowNext, hx]) (by simp [rowHits, hcons])

private def ValidRowTrace {n : ℕ} (X : Fin (n * n) → Bool) (srem : ℕ) (cur : Fin (n - 1))
    (qs : List (Fin (n * n))) : Prop :=
  ∃ (rows : List (Fin n)) (_ : rows.length = srem + 1),
    (∀ k : ℕ, (hk : k < srem) → (rows[k]'(by omega)).val < n - 1 ∧
      hamRowUnique n X (rows[k]'(by omega)).val = some (rows[k + 1]'(by omega)).val) ∧
    (rows[0]'(by omega)).val = cur.val ∧
    (rows[srem]'(by omega)).val = n - 1 ∧
    qs = rows.flatMap fun r => rowCellList r.val 0 r.isLt

private def StepsSpec {n : ℕ} (hn : 2 ≤ n) (srem : ℕ) (step cur : Fin (n - 1))
    (X : Fin (n * n) → Bool) : Prop :=
  (juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) =
    (((List.Ico step.val (n - 1)).foldl (hamStep n X) (some cur.val)).isSome &&
      (List.range n).all (fun j => !hamEntry n X (n - 1) j)) ∧
  ((juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) = true →
    ValidRowTrace X srem cur
      ((juknaGraph n hn).queryList X (.scanRow step cur ⟨0, by omega⟩ none)))

private theorem juknaGraph_steps_false {n : ℕ} (hn : 2 ≤ n) (srem : ℕ) (step cur : Fin (n - 1))
    (X : Fin (n * n) → Bool)
    (hev_f : (juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) = false)
    (hstep_none : hamStep n X (some cur.val) step.val = none) :
    StepsSpec hn (srem + 1) step cur X := by
  unfold StepsSpec
  rw [List.Ico.eq_cons step.isLt, List.foldl_cons, hstep_none, hamStep_foldl_none]
  exact ⟨hev_f, fun h => absurd (hev_f.symm.trans h) (by decide)⟩

private theorem juknaGraph_steps_final {n : ℕ} (hn : 2 ≤ n) (step cur : Fin (n - 1))
    (X : Fin (n * n) → Bool) (hstep : ¬ step.val + 1 < n - 1)
    (hru : hamRowUnique n X cur.val = some (n - 1))
    (hev_ok : (juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) =
      (juknaGraph n hn).evalNode X (juknaAfterRow hn step (some ⟨n - 1, by omega⟩)))
    (hq_ok : (juknaGraph n hn).queryList X (.scanRow step cur ⟨0, by omega⟩ none) =
      rowCellList cur.val 0 (lt_trans cur.isLt (by omega)) ++
        (juknaGraph n hn).queryList X (juknaAfterRow hn step (some ⟨n - 1, by omega⟩))) :
    StepsSpec hn 1 step cur X := by
  have hs_lt : step.val < n - 1 := step.isLt
  have hafter : juknaAfterRow hn step (some ⟨n - 1, by omega⟩) = .scanLast ⟨0, by omega⟩ := by
    simp [juknaAfterRow, hstep]
  obtain ⟨he_l, hq_l⟩ := juknaGraph_scanLast_spec hn n ⟨0, by omega⟩ X (by simp)
  rw [List.Ico.zero_bot] at he_l
  have hst_eq : hamStep n X (some cur.val) step.val = some (n - 1) := by
    simp [hamStep, hru, hstep]
  unfold StepsSpec
  rw [List.Ico.eq_cons hs_lt, List.foldl_cons, hst_eq,
    List.Ico.eq_empty_iff.mpr (by omega), List.foldl_nil]
  refine ⟨by simpa using hev_ok.trans (hafter ▸ he_l), fun htrue => ?_⟩
  rw [hev_ok, hafter] at htrue
  refine ⟨[⟨cur.val, lt_trans cur.isLt (by omega)⟩, ⟨n - 1, by omega⟩], rfl, fun k hk => ?_,
    rfl, rfl, ?_⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨cur.isLt, hru⟩
  · rw [hq_ok, hafter, hq_l htrue, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]

private theorem juknaGraph_steps_spec {n : ℕ} (hn : 2 ≤ n) :
    ∀ (srem : ℕ) (step cur : Fin (n - 1)) (X : Fin (n * n) → Bool),
      n - 1 - step.val = srem → StepsSpec hn srem step cur X
  | 0, step, _, _, hs => absurd step.isLt (by omega)
  | srem + 1, step, cur, X, hsrem => by
      have hs_lt : step.val < n - 1 := step.isLt
      have hcur_n : cur.val < n := lt_trans cur.isLt (by omega)
      obtain ⟨hrn_ok, hrn_fail⟩ :=
        juknaGraph_scanRow_spec hn n step cur ⟨0, by omega⟩ none X (by simp)
      have hhits_eq : rowHits X cur.val 0 none =
          (List.range n).filter (fun j => hamEntry n X cur.val j) := by
        simp [rowHits, List.Ico.zero_bot]
      simp only [hhits_eq] at hrn_ok hrn_fail
      cases hru : hamRowUnique n X cur.val with
      | none =>
        refine juknaGraph_steps_false hn srem step cur X (hrn_fail fun w h => ?_)
          (by simp [hamStep, hru])
        have := (hamRowUnique_eq_some_iff_filter X cur.val w).mpr h
        rw [hru] at this
        cases this
      | some w =>
        have hw_lt : w < n := ((hamRowUnique_eq_some_iff X cur.val w).mp hru).1
        obtain ⟨hev_ok, hq_ok⟩ :=
          hrn_ok w hw_lt ((hamRowUnique_eq_some_iff_filter X cur.val w).mp hru)
        have hsink_fail (hafter : juknaAfterRow hn step (some ⟨w, hw_lt⟩) = .sinkNode false)
            (hnone : hamStep n X (some cur.val) step.val = none) :=
          juknaGraph_steps_false hn srem step cur X
            (hev_ok.trans (hafter ▸ BranchingProgram.Graph.evalNode_sink X rfl)) hnone
        by_cases hstep : step.val + 1 < n - 1
        · by_cases hw1 : w < n - 1
          · have hstep_val : hamStep n X (some cur.val) step.val = some w := by
              simp [hamStep, hru, hstep, show w ≠ n - 1 by omega]
            have hafter : juknaAfterRow hn step (some ⟨w, hw_lt⟩) =
                .scanRow ⟨step.val + 1, hstep⟩ ⟨w, hw1⟩ ⟨0, by omega⟩ none := by
              simp [juknaAfterRow, hstep, hw1]
            obtain ⟨he_ih, hq_ih⟩ := juknaGraph_steps_spec hn srem ⟨step.val + 1, hstep⟩ ⟨w, hw1⟩ X
              (show n - 1 - (step.val + 1) = srem by omega)
            unfold StepsSpec
            rw [List.Ico.eq_cons hs_lt, List.foldl_cons, hstep_val]
            refine ⟨hev_ok.trans (hafter ▸ he_ih), fun htrue => ?_⟩
            rw [hev_ok, hafter] at htrue
            obtain ⟨rows', hlen', hrel', h0', hend', hq'⟩ := hq_ih htrue
            refine ⟨⟨cur.val, hcur_n⟩ :: rows', by simp [hlen'], fun k hk => ?_, rfl,
              by simpa only [List.getElem_cons_succ] using hend',
              by rw [hq_ok, hafter, hq', List.flatMap_cons]⟩
            cases k with
            | zero => simpa only [List.getElem_cons_zero, List.getElem_cons_succ, h0'] using
                And.intro cur.isLt hru
            | succ k => simpa only [List.getElem_cons_succ] using hrel' k (by omega)
          · exact hsink_fail (by simp [juknaAfterRow, hstep, hw1])
              (by simp [hamStep, hru, hstep, show w = n - 1 by omega])
        · by_cases hwn : w = n - 1
          · have hs_end : srem = 0 := by omega
            subst hs_end hwn
            exact juknaGraph_steps_final hn step cur X hstep hru hev_ok hq_ok
          · exact hsink_fail (by simp [juknaAfterRow, hstep, hwn])
              (by simp [hamStep, hru, hstep, hwn])

private theorem juknaGraph_rows_flatMap_nodup {n : ℕ} (hn : 2 ≤ n) (X : Fin (n * n) → Bool)
    {cur : Fin (n - 1)} {qs : List (Fin (n * n))} (htrace : ValidRowTrace X (n - 1) cur qs) :
    qs.Nodup := by
  obtain ⟨rows, hlen, hrel, _, hend, rfl⟩ := htrace
  have hrows_nodup : rows.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    let v : Fin n → Fin n := fun i => rows[i.val]'(by omega)
    have hv_inj := functional_path_injective (by omega) (hamRowUnique n X) (v := v) hrel hend
    intro i j hij
    exact Fin.ext (congrArg (Fin.val (n := n))
      (hv_inj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij))
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, hrows_nodup.pairwise_of_forall_ne fun r₁ _ r₂ _ hr_ne => ?_⟩
  · unfold rowCellList
    rw [List.drop_zero]
    exact (List.nodup_finRange n).map fun a b h => Fin.ext (by grind)
  · dsimp only [Function.onFun, rowCellList]
    rw [List.disjoint_left]
    intro cell hc₁ hc₂
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hc₁
    obtain ⟨j₂, _, hcell_eq⟩ := List.mem_map.mp hc₂
    exact hr_ne (Fin.ext (by grind))

end JuknaUpperBound

/-- Polynomial-size (`≤ n ^ 4 + 2`), time-`n ^ 2`, accepting-semantic-read-once deterministic
branching program computing `outDegOneHamMatrix n` for every `2 ≤ n`. -/
theorem outDegOneHam_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ Q : BranchingProgram (Fin (n * n)) Bool,
      Q.IsAcceptSemanticReadK 1 ∧
      Q.RunsInTime (n * n) ∧
      Q.size ≤ n ^ 4 + 2 ∧
      ∀ x, Q.eval x = outDegOneHamMatrix n x := by
  let G := juknaGraph n hn
  obtain ⟨Q, hsize, heval, htime, hqcnt⟩ := G.exists_bp_queryCount
  have hrank_start : G.rank G.start = n * n := by
    change (n - 1 - 0) * n + (n - 0) = n * n
    rw [Nat.sub_zero, Nat.sub_zero, ← Nat.add_one_mul, show n - 1 + 1 = n by omega]
  rw [hrank_start] at htime
  refine ⟨Q, fun X hQ_true idx => ?_, htime, hsize ▸ card_juknaNode_le hn, fun X => ?_⟩
  · rw [hqcnt X idx]
    rw [heval X] at hQ_true
    obtain ⟨_, hq_rows⟩ := juknaGraph_steps_spec hn (n - 1) ⟨0, by omega⟩ ⟨0, by omega⟩ X (by simp)
    exact List.nodup_iff_count_le_one.mp (juknaGraph_rows_flatMap_nodup hn X (hq_rows hQ_true)) idx
  · rw [heval X, outDegOneHamMatrix_eq_of_two_le hn X]
    obtain ⟨hev, _⟩ := juknaGraph_steps_spec hn (n - 1) ⟨0, by omega⟩ ⟨0, by omega⟩ X (by simp)
    change G.evalNode X (.scanRow ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ none) = _
    simpa only [List.Ico.zero_bot] using hev

end JuknaInternal

end Cslib.BranchingPrograms

end
