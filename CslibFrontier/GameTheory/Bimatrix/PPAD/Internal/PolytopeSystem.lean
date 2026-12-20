/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.FNP
public import CslibFrontier.GameTheory.Bimatrix.RationalVertex
public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Foundations.Data.Finset.DecodeFinEquiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Shared polytope-system substrate for `Bimatrix.PPAD`

Privately imported substrate shared by `Bimatrix.PPAD.Internal.Graph` and `Bimatrix.PPAD`:
positive integer normalization bridged to `RationalVertex.clearDenom*`, canonical `Fin m ⊕ Fin n`
order and basis-list decoding (`IsBasisList`, `decodeBasis`), and executable row-table / Cramer
routines (`allRowsP`, `allRowsQ`, `subRows`, `cramerVecRows`) against `IntSystem`.
-/

public section

namespace Cslib.GameTheory.BimatrixCode.PPADInternal

open Cslib Cslib.BitString Cslib.Circuits.Rational Cslib.Complexity Cslib.GameTheory.BimatrixGame
  Matrix
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Positive integer normalization and `RationalVertex` bridge -/

/-- Sum of absolute scaled entries of a rational matrix as a natural number. -/
@[expose] def matAbsSumNat (D : ℤ) (M : List (List ℚ)) : ℕ :=
  (M.map fun row => (row.map fun q => (scaledEntry D q).natAbs).sum).sum

/-- Positive natural shift `1 + ∑ |scaled entries|` ensuring all normalized payoffs are `≥ 1`. -/
@[expose] def shiftValNat (c : BimatrixCode) : ℕ :=
  1 + matAbsSumNat (clearScale c) c.matA + matAbsSumNat (clearScale c) c.matB

/-- Positive entry upper bound `H = 2 * shiftValNat c`. -/
@[expose] def HVal (c : BimatrixCode) : ℕ := 2 * shiftValNat c

private def posMat (c : BimatrixCode) (M : List (List ℚ)) : List (List ℤ) :=
  M.map fun row => row.map fun q => scaledEntry (clearScale c) q + (shiftValNat c : ℤ)

/-- Perturbation bit-bound exponent `bitBound c.rows c.cols (HVal c)`. -/
@[expose] def bitBoundVal (c : BimatrixCode) : ℕ := bitBound c.rows c.cols (HVal c)

@[local fun_prop]
private theorem shiftValNat_polytime :
    ComputableInPolyTime shiftValNat encBimatrix encNat := by
  polytime [shiftValNat, matAbsSumNat]

@[fun_prop]
theorem bitBoundVal_polytime :
    ComputableInPolyTime bitBoundVal encBimatrix encUnary :=
  (show ComputableInPolyTime
      (fun c : BimatrixCode => 4 * (c.rows + c.cols) * (c.rows + c.cols + ((HVal c).size - 1) + 3))
      encBimatrix encUnary by polytime [HVal]).of_enc_eq fun c => by
    simp only [bitBoundVal, bitBound, ← Nat.log2_eq_log_two, Nat.log2_eq_size_sub_one]

@[to_additive]
private lemma prod_map_mat {α : Type*} [CommMonoid α] {m n : ℕ} {M : List (List ℚ)}
    (hlen : M.length = m) (hrows : ∀ r ∈ M, r.length = n) (f : ℚ → α) :
    (M.map fun row => (row.map f).prod).prod =
      ∏ i : Fin m, ∏ j : Fin n, f ((M.getD i.val []).getD j.val 0) := by
  rw [← List.ofFn_getD_eq_map_of_length (n := m) _ [] hlen, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← List.ofFn_getD_eq_map_of_length (n := n) f 0 (hrows _ (List.getD_mem [] (hlen ▸ i.isLt))),
      List.prod_ofFn]

private lemma scaledEntry_eq_clearDenomInt {c : BimatrixCode} (hc : c.WellFormed)
    (M : Matrix (Fin c.rows) (Fin c.cols) ℚ) (i : Fin c.rows) (j : Fin c.cols) :
    scaledEntry (clearScale c) (M i j) = clearDenomInt c.toMatA c.toMatB M i j := by
  have hsc : clearScale c = (clearDenomScale c.toMatA c.toMatB : ℤ) := by
    dsimp only [clearScale, clearDenomScale]
    rw [prod_map_mat (m := c.rows) rfl hc.2.2.2.1, prod_map_mat (m := c.rows) hc.2.2.1 hc.2.2.2.2]
    push_cast
    simp only [Finset.prod_mul_distrib, toMatA, toMatB]
  rw [scaledEntry, clearDenomInt, hsc, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    ← Int.natCast_ediv]

private lemma shiftValNat_eq_clearDenomShift {c : BimatrixCode} (hc : c.WellFormed) :
    (shiftValNat c : ℤ) = clearDenomShift c.toMatA c.toMatB := by
  simp only [shiftValNat, matAbsSumNat, clearDenomShift,
    sum_map_mat (m := c.rows) (n := c.cols) rfl hc.2.2.2.1,
    sum_map_mat (m := c.rows) (n := c.cols) hc.2.2.1 hc.2.2.2.2,
    Nat.cast_add, Nat.cast_one, Nat.cast_sum, Int.natCast_natAbs, ← Finset.sum_add_distrib,
    add_assoc]
  exact congrArg (1 + ·) <| Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg₂ (|·| + |·|) (scaledEntry_eq_clearDenomInt hc c.toMatA i j)
      (scaledEntry_eq_clearDenomInt hc c.toMatB i j)

theorem HVal_eq_clearDenomBound {c : BimatrixCode} (hc : c.WellFormed) :
    HVal c = clearDenomBound c.toMatA c.toMatB := by
  rw [HVal, clearDenomBound, ← shiftValNat_eq_clearDenomShift hc, Int.natAbs_natCast]

private lemma posMat_getD_eq {c : BimatrixCode} (hc : c.WellFormed) {M : List (List ℚ)}
    (hlen : M.length = c.rows) (hrows : ∀ r ∈ M, r.length = c.cols)
    (i : Fin c.rows) (j : Fin c.cols) :
    ((posMat c M).getD i.val []).getD j.val 0 =
      clearDenomInt c.toMatA c.toMatB (fun a b => (M.getD a.val []).getD b.val 0) i j +
        clearDenomShift c.toMatA c.toMatB := by
  have hi : i.val < M.length := hlen.symm ▸ i.isLt
  rw [posMat, List.getD_map_of_lt _ M [] [] hi,
    List.getD_map_of_lt _ (M.getD i.val []) 0 0 ((hrows _ (List.getD_mem [] hi)).symm ▸ j.isLt),
    ← shiftValNat_eq_clearDenomShift hc,
    scaledEntry_eq_clearDenomInt hc (fun a b => (M.getD a.val []).getD b.val 0) i j]

/-! ### Section 2: Canonical `Fin m ⊕ Fin n` order, basis lists, and unified `decodeBasis` -/

/-- Canonical linear order on `Fin m ⊕ Fin n` lifted along `finSumFinEquiv`. -/
@[instance_reducible, expose]
def sumLinearOrder (m n : ℕ) : LinearOrder (Fin m ⊕ Fin n) :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

/-- Scoped `LinearOrder` instance on `Fin m ⊕ Fin n` via `sumLinearOrder`. -/
scoped instance (priority := high) instLinearOrderFinSumPPAD (m n : ℕ) :
    LinearOrder (Fin m ⊕ Fin n) := sumLinearOrder m n

/-- Scoped `LE` instance on `Fin m ⊕ Fin n` via `sumLinearOrder`. -/
scoped instance (priority := high) instLEFinSumPPAD (m n : ℕ) :
    LE (Fin m ⊕ Fin n) := (sumLinearOrder m n).toLE

/-- Scoped `LT` instance on `Fin m ⊕ Fin n` via `sumLinearOrder`. -/
scoped instance (priority := high) instLTFinSumPPAD (m n : ℕ) :
    LT (Fin m ⊕ Fin n) := (sumLinearOrder m n).toLT

/-- Decode a list of row indices `< m + n` into a `Finset (Fin m ⊕ Fin n)`. -/
abbrev finsetOfList (m n : ℕ) (L : List ℕ) : Finset (Fin m ⊕ Fin n) :=
  Finset.decodeFinEquiv (finSumFinEquiv (m := m) (n := n)) L

/-- Sorted list of `k` row indices strictly below `m + n`, representing a `k`-element basis. -/
structure IsBasisList (m n k : ℕ) (T : List ℕ) : Prop where
  /-- Strictly increasing row indices. -/
  sorted : T.Pairwise (· < ·)
  /-- Every index lies below `m + n`. -/
  lt : ∀ r ∈ T, r < m + n
  /-- Exact basis cardinality `k`. -/
  len : T.length = k

theorem IsBasisList.card {m n k : ℕ} {T : List ℕ} (h : IsBasisList m n k T) :
    (finsetOfList m n T).card = k :=
  (Finset.card_decodeFinEquiv h.sorted.nodup h.lt).trans h.len

theorem IsBasisList.eq_of_finset_eq {m n k : ℕ} {T₁ T₂ : List ℕ}
    (h₁ : IsBasisList m n k T₁) (h₂ : IsBasisList m n k T₂)
    (heq : finsetOfList m n T₁ = finsetOfList m n T₂) : T₁ = T₂ :=
  h₁.sorted.eq_of_mem_iff h₂.sorted (Finset.mem_iff_of_decodeFinEquiv_eq h₁.lt h₂.lt heq)

theorem orderIsoOfFin_finsetOfList {m n k : ℕ} {L : List ℕ} (hL : IsBasisList m n k L)
    (i : Fin k) :
    (finSumFinEquiv ((finsetOfList m n L).orderIsoOfFin hL.card i).val).val = L.getD i.val 0 := by
  let e : Fin k ≃o finsetOfList m n L := (finsetOfList m n L).orderIsoOfFin hL.card
  let f : Fin k → ℕ := fun j => (finSumFinEquiv (e j).val).val
  have hsort : (List.ofFn f).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.2 fun a b _ _ hab => by
      simpa only [List.getElem_ofFn, f] using Nat.lt_of_le_of_ne
        (e.le_iff_le.2 (Nat.le_of_lt hab)) fun h => hab.ne <| Fin.mk.inj <|
          e.injective <| Subtype.ext <| finSumFinEquiv.injective <| Fin.ext h
  exact (List.getD_ofFn f i 0).symm.trans <| congrArg (·.getD i.val 0) <|
    hsort.eq_of_mem_iff hL.sorted fun x => by
      rw [List.mem_ofFn]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ Finset.mem_decodeFinEquiv.1 (e j).property, fun hx =>
        ⟨e.symm ⟨finSumFinEquiv.symm ⟨x, hL.lt x hx⟩, by simp [hx]⟩, by simp [f]⟩⟩

private lemma IsBasisList.orderIso_eq_symm {m n k : ℕ} {T : List ℕ} (h : IsBasisList m n k T)
    (i : Fin k) :
    ((finsetOfList m n T).orderIsoOfFin h.card i).val =
      finSumFinEquiv.symm ⟨T.getD i.val 0, h.lt _ (List.getD_mem 0 (h.len ▸ i.isLt))⟩ :=
  finSumFinEquiv.injective <| Fin.ext <| by
    simpa only [Equiv.apply_symm_apply] using orderIsoOfFin_finsetOfList h i

theorem isBasisList_range_rows (m n : ℕ) : IsBasisList m n m (List.range m) :=
  ⟨List.pairwise_lt_range,
    fun _ hr => Nat.lt_of_lt_of_le (List.mem_range.1 hr) (Nat.le_add_right m n),
    List.length_range⟩

theorem isBasisList_map_add_rows (m n : ℕ) :
    IsBasisList m n n ((List.range n).map (· + m)) :=
  ⟨List.pairwise_lt_range.map _ fun _ _ h => by omega,
    fun _ hr => by
      rcases List.mem_map.1 hr with ⟨j, hj, rfl⟩
      exact Nat.add_comm j m ▸ Nat.add_lt_add_left (List.mem_range.1 hj) m,
    by simp⟩

theorem finsetOfList_range_rows (m n : ℕ) :
    finsetOfList m n (List.range m) = Finset.univ.image Sum.inl := by
  ext (i | j) <;> simp

theorem finsetOfList_map_add_rows (m n : ℕ) :
    finsetOfList m n ((List.range n).map (· + m)) = Finset.univ.image Sum.inr := by
  ext (i | j)
  · simp only [Finset.mem_decodeFinEquiv, List.mem_map, List.mem_range, finSumFinEquiv_apply_left,
      Fin.val_castAdd, Finset.mem_image, reduceCtorEq, and_false, exists_false, iff_false,
      not_exists, not_and]
    omega
  · simp [Nat.add_comm]

/-- Artificial origin bit-mask for player 1 (`side = false`, `[0 .. m-1]`) or player 2
(`side = true`, `[m .. m+n-1]`). -/
@[expose] def originMask (m : ℕ) (side : Bool) (k : ℕ) : Bool :=
  if side then decide (m ≤ k) else decide (k < m)

/-- Decode player-1 (`side = false`) or player-2 (`side = true`) tight row indices in
`[0 .. rows + cols - 1]` from bit string `u`, XORed with `originMask`. -/
@[expose] def decodeBasis (c : BimatrixCode) (side : Bool) (u : List Bool) : List ℕ :=
  let d := c.rows + c.cols
  (List.range d).filter fun k =>
    (u.getD (if side then d + k else k) false) != originMask c.rows side k

@[fun_prop]
theorem decodeBasis_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {side : α → Bool} {u : α → List Bool}
    (hc : ComputableInPolyTime c encIn encBimatrix) (hs : ComputableInPolyTime side encIn encBool)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x => decodeBasis (c x) (side x) (u x)) encIn (encList encUnary) := by
  polytime [decodeBasis, originMask]

theorem decodeBasis_sorted (c : BimatrixCode) (side : Bool) (u : List Bool) :
    (decodeBasis c side u).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem decodeBasis_lt (c : BimatrixCode) (side : Bool) (u : List Bool) {k : ℕ}
    (hk : k ∈ decodeBasis c side u) : k < c.rows + c.cols :=
  List.mem_range.1 (List.mem_filter.1 hk).1

/-! ### Section 3: Executable row tables, `IntSystem`, and Cramer basis routines -/

/-- All `m + n` rows of `intMatP (clearDenomPosB c.toMatA c.toMatB)` as `List (List ℤ)`. -/
def allRowsP (c : BimatrixCode) : List (List ℤ) :=
  let Bpos := posMat c c.matB
  tabulateTable (c.rows + c.cols) c.rows fun r i =>
    if r < c.rows then if i = r then -1 else 0 else rowEntry Bpos i (r - c.rows)

/-- All `m + n` rows of `intMatQ (clearDenomPosA c.toMatA c.toMatB)` as `List (List ℤ)`. -/
def allRowsQ (c : BimatrixCode) : List (List ℤ) :=
  let Apos := posMat c c.matA
  tabulateTable (c.rows + c.cols) c.cols fun r j =>
    if r < c.rows then rowEntry Apos r j else if j = r - c.rows then -1 else 0

/-- Extract the `k × k` basis submatrix for row list `T` from full row table `allRows`. -/
def subRows (k : ℕ) (allRows : List (List ℤ)) (T : List ℕ) : List (List ℤ) :=
  T.map fun r => (List.range k).map fun j => rowEntry allRows r j

private def updateColRows (k : ℕ) (M : List (List ℤ)) (col : ℕ) (rhs : List ℤ) : List (List ℤ) :=
  tabulateTable k k fun r j => if j = col then rhs.getD r 0 else rowEntry M r j

/-- Cramer vector `(det (M.updateCol i (rhsAll|_T)))_{i < k}` for basis rows `T`. -/
def cramerVecRows (k : ℕ) (M : List (List ℤ)) (rhsAll : List ℤ) (T : List ℕ) : List ℤ :=
  let rhs := T.map fun r => rhsAll.getD r 0
  (List.range k).map fun i => detRows (updateColRows k M i rhs)

@[fun_prop]
theorem allRowsP_polytime : ComputableInPolyTime allRowsP encBimatrix encIntTable := by
  polytime [allRowsP, posMat]

@[fun_prop]
theorem allRowsQ_polytime : ComputableInPolyTime allRowsQ encBimatrix encIntTable := by
  polytime [allRowsQ, posMat]

@[fun_prop]
theorem subRows_polytime {α : Type} {encIn : α ↪ List Bool}
    {k : α → ℕ} {allRows : α → List (List ℤ)} {T : α → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hall : ComputableInPolyTime allRows encIn encIntTable)
    (hT : ComputableInPolyTime T encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => subRows (k x) (allRows x) (T x)) encIn encIntTable := by
  polytime [subRows]

@[fun_prop]
theorem cramerVecRows_polytime {α : Type} {encIn : α ↪ List Bool}
    {k : α → ℕ} {M : α → List (List ℤ)} {rhsAll : α → List ℤ} {T : α → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) (hM : ComputableInPolyTime M encIn encIntTable)
    (hrhs : ComputableInPolyTime rhsAll encIn (encList encIntBin))
    (hT : ComputableInPolyTime T encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => cramerVecRows (k x) (M x) (rhsAll x) (T x))
      encIn (encList encIntBin) := by
  polytime [cramerVecRows, updateColRows]

/-- Bundled integer inequality system `(M, b)` with its row-table and RHS-list representations. -/
structure IntSystem (m n k : ℕ) where
  /-- Integer constraint matrix `M`. -/
  M : Matrix (Fin m ⊕ Fin n) (Fin k) ℤ
  /-- Integer right-hand side vector `b`. -/
  b : Fin m ⊕ Fin n → ℤ
  /-- Row-table representation of `M`. -/
  rows : List (List ℤ)
  /-- List representation of `b`. -/
  rhs : List ℤ
  /-- Entrywise agreement between `rows` and `M`. -/
  hrows : ∀ (r : Fin (m + n)) (j : Fin k), rowEntry rows r.val j.val = M (finSumFinEquiv.symm r) j
  /-- Entrywise agreement between `rhs` and `b`. -/
  hrhs : ∀ (r : Fin (m + n)), rhs.getD r.val 0 = b (finSumFinEquiv.symm r)

/-- Rational lift of the constraint matrix of `S`. -/
abbrev IntSystem.matQ {m n k : ℕ} (S : IntSystem m n k) : Matrix (Fin m ⊕ Fin n) (Fin k) ℚ :=
  S.M.map Int.cast

/-- Rational lift of the right-hand side of `S`. -/
abbrev IntSystem.rhsQ {m n k : ℕ} (S : IntSystem m n k) : Fin m ⊕ Fin n → ℚ :=
  fun r => (S.b r : ℚ)

theorem subRows_eq_basisMat {m n k : ℕ} (S : IntSystem m n k) {T : List ℕ}
    (hT : IsBasisList m n k T) :
    (subRows k S.rows T).length = k ∧
      (∀ i j : Fin k, rowEntry (subRows k S.rows T) i.val j.val =
        basisMat S.M (finsetOfList m n T) hT.card i j) ∧
      detRows (subRows k S.rows T) = (basisMat S.M (finsetOfList m n T) hT.card).det := by
  have hlen : (subRows k S.rows T).length = k := by simp [subRows, hT.len]
  have hentry (i j : Fin k) : rowEntry (subRows k S.rows T) i.val j.val =
      basisMat S.M (finsetOfList m n T) hT.card i j := by
    have hi : i.val < T.length := hT.len ▸ i.isLt
    change ((subRows k S.rows T).getD i.val []).getD j.val 0 = _
    rw [subRows, List.getD_map_of_lt _ T 0 [] hi, List.getD_map_range _ 0 j.isLt,
      S.hrows ⟨T.getD i.val 0, hT.lt _ (List.getD_mem 0 hi)⟩ j, ← hT.orderIso_eq_symm i]
    rfl
  exact ⟨hlen, hentry, detRows_eq_det_of_rowEntry _ hlen hentry⟩

theorem cramerVecRows_eq_cramerVec {m n k : ℕ} (S : IntSystem m n k) {T : List ℕ}
    (hT : IsBasisList m n k T) :
    let cv := cramerVecRows k (subRows k S.rows T) S.rhs T
    cv.length = k ∧
      ∀ i : Fin k, cv.getD i.val 0 = cramerVec S.M S.b (finsetOfList m n T) hT.card i := by
  intro cv
  obtain ⟨_, hentry, _⟩ := subRows_eq_basisMat S hT
  refine ⟨by simp [cv, cramerVecRows], fun i => ?_⟩
  rw [show cv.getD i.val 0 = detRows (updateColRows k (subRows k S.rows T) i.val
      (T.map fun r => S.rhs.getD r 0)) from List.getD_map_range _ 0 i.isLt]
  refine (detRows_eq_det_of_rowEntry _ (by simp [updateColRows, tabulateTable]) fun r j => ?_).trans
    (Matrix.cramer_apply _ _ i).symm
  rw [updateColRows, rowEntry_tabulateTable, ite_eq_left ⟨r.isLt, j.isLt⟩, Matrix.updateCol_apply]
  by_cases hji : j = i
  · subst hji
    have hr : r.val < T.length := hT.len ▸ r.isLt
    simp only [↓reduceIte]
    rw [List.getD_map_of_lt _ T 0 0 hr,
      S.hrhs ⟨T.getD r.val 0, hT.lt _ (List.getD_mem 0 hr)⟩, ← hT.orderIso_eq_symm r]
  · simp only [Fin.val_ne_of_ne hji, hji, ↓reduceIte, hentry r j]

theorem apply_finSumFinEquiv_symm {m n : ℕ} {α : Type*} {h : ℕ → α}
    {f : Fin m → α} {g : Fin n → α}
    (hf : ∀ i : Fin m, h i.val = f i) (hg : ∀ j : Fin n, h (m + j.val) = g j)
    (r : Fin (m + n)) : h r.val = Sum.elim f g (finSumFinEquiv.symm r) := by
  by_cases hlt : r.val < m
  · have he : finSumFinEquiv.symm r = Sum.inl ⟨r.val, hlt⟩ := finSumFinEquiv.injective <| by simp
    exact (hf ⟨r.val, hlt⟩).trans (by rw [he, Sum.elim_inl])
  · have he : finSumFinEquiv.symm r = Sum.inr ⟨r.val - m, by omega⟩ :=
      finSumFinEquiv.injective <| Fin.ext <| by simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
    rw [he, Sum.elim_inr, ← hg ⟨r.val - m, by omega⟩]
    exact congrArg h (Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)).symm

private lemma rowEntry_tabulateTable_sumElim {m n k : ℕ} {h : ℕ → ℕ → ℤ}
    {M : Matrix (Fin m ⊕ Fin n) (Fin k) ℤ}
    (hl : ∀ (i : Fin m) (j : Fin k), h i.val j.val = M (.inl i) j)
    (hr : ∀ (i : Fin n) (j : Fin k), h (m + i.val) j.val = M (.inr i) j)
    (r : Fin (m + n)) (j : Fin k) :
    rowEntry (tabulateTable (m + n) k h) r.val j.val = M (finSumFinEquiv.symm r) j := by
  rw [rowEntry_tabulateTable, ite_eq_left ⟨r.isLt, j.isLt⟩,
    apply_finSumFinEquiv_symm (h := fun r => h r j.val) (fun i => hl i j) (fun i => hr i j) r]
  cases finSumFinEquiv.symm r <;> rfl

private lemma neg_one_diag_ite {k : ℕ} (a b : Fin k) :
    (if b.val = a.val then (-1 : ℤ) else 0) = if a = b then -1 else 0 := by
  by_cases hab : a = b <;> simp [hab, eq_comm, Fin.val_inj]

theorem allRowsP_spec {c : BimatrixCode} (hc : c.WellFormed) (r : Fin (c.rows + c.cols))
    (j : Fin c.rows) :
    rowEntry (allRowsP c) r.val j.val =
      intMatP (clearDenomPosB c.toMatA c.toMatB) (finSumFinEquiv.symm r) j :=
  rowEntry_tabulateTable_sumElim
    (fun i j => by rw [ite_eq_left i.isLt, intMatP_inl, neg_one_diag_ite])
    (fun i j => by
      simp only [show ¬ c.rows + i.val < c.rows by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        intMatP_inr, rowEntry]
      exact posMat_getD_eq hc hc.2.2.1 hc.2.2.2.2 j i) r j

theorem allRowsQ_spec {c : BimatrixCode} (hc : c.WellFormed) (r : Fin (c.rows + c.cols))
    (j : Fin c.cols) :
    rowEntry (allRowsQ c) r.val j.val =
      intMatQ (clearDenomPosA c.toMatA c.toMatB) (finSumFinEquiv.symm r) j :=
  rowEntry_tabulateTable_sumElim
    (fun i j => (ite_eq_left i.isLt).trans <|
      (intMatQ_inl ..).symm ▸ posMat_getD_eq hc rfl hc.2.2.2.1 i j)
    (fun i j => by
      rw [ite_eq_right (by omega : ¬ c.rows + i.val < c.rows), Nat.add_sub_cancel_left,
        intMatQ_inr, neg_one_diag_ite]) r j

theorem getD_map_range_sumElim {m n : ℕ} {h : ℕ → ℤ} {f' : Fin m → ℤ} {g' : Fin n → ℤ}
    (hf : ∀ i : Fin m, h i.val = f' i) (hg : ∀ j : Fin n, h (m + j.val) = g' j)
    (r : Fin (m + n)) :
    ((List.range (m + n)).map h).getD r.val 0 = Sum.elim f' g' (finSumFinEquiv.symm r) :=
  (List.getD_map_range _ 0 r.isLt).trans (apply_finSumFinEquiv_symm hf hg r)

end Cslib.GameTheory.BimatrixCode.PPADInternal
