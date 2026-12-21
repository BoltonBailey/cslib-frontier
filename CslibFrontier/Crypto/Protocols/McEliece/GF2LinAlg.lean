/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.LinearHash
public import CslibFrontier.Computability.Probabilistic.Sampling.FisherYates
public import CslibFrontier.Foundations.Data.BitString.List.ZModTwo
public import CslibFrontier.Foundations.Data.Matrix.Binary
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg.Augmented
import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Word-Level Linear Algebra over `𝔽₂`

Executable word-level (`List Bool`) matrix and vector operations over `ZMod 2`, exact bridges to
Mathlib `Matrix (Fin r) (Fin c) (ZMod 2)` via `Cslib.Matrix.toBinary` / `Cslib.Matrix.ofBinary`
(with bit width `1`), and uniform polynomial-time Turing machine certificates
(`Turing.MultiTapeTM.ComputableInPolyTime`).

Reusing the pivot-basis engine `Cslib.Complexity.ZModLinAlg` on column-augmented length-`(r + c)`
vectors `[col_j(A) | e_j]`, this module computes in polynomial time:
* full-rank / invertibility predicates (`isFullRankBits`),
* dual / kernel-basis matrices (`dualMatrixBits`: full-rank `(c - r) × c` matrix `D` with
  `A * Dᵀ = 0` when `A` has rank `r`),
* syndrome preimages (`preimageBits`: `c₀` with `A *ᵥ c₀ = s`), and
* right inverses (`rightInverseBits`: `R` with `A * R = 1`).

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.matFromBits`, `Cslib.Crypto.Protocols.McEliece.matToBits`:
  conversions between row-major `List Bool` words and matrices over `ZMod 2` (paired with
  `Cslib.BitString.bitsToZMod` / `Cslib.BitString.zmodToBits` for vectors).
* `Cslib.Crypto.Protocols.McEliece.vecXorBits`,
  `Cslib.Crypto.Protocols.McEliece.vecMatBits`,
  `Cslib.Crypto.Protocols.McEliece.permMatBits`: polynomial-time word-level vector, matrix, and
  permutation operations (binary matrix multiplication reuses `Cslib.Matrix.mulBinary _ _ _ 1`).
* `Cslib.Crypto.Protocols.McEliece.isFullRankBits`: full-row-rank decision procedure over `ZMod 2`.
* `Cslib.Crypto.Protocols.McEliece.dualMatrixBits`: `(c - r) × c` dual matrix computation.
* `Cslib.Crypto.Protocols.McEliece.preimageBits`: linear-system preimage computation.
* `Cslib.Crypto.Protocols.McEliece.rightInverseBits`: `c × r` right-inverse computation.

## Main results

* `Cslib.Crypto.Protocols.McEliece.wordHash_eq`,
  `Cslib.Crypto.Protocols.McEliece.vecMatBits_eq`,
  `Cslib.Crypto.Protocols.McEliece.matFromBits_permMatBits`: exact algebraic bridges to `Matrix`.
* `Cslib.Crypto.Protocols.McEliece.isFullRankBits_eq_true_iff`,
  `Cslib.Crypto.Protocols.McEliece.dualMatrixBits_spec`,
  `Cslib.Crypto.Protocols.McEliece.preimageBits_spec`,
  `Cslib.Crypto.Protocols.McEliece.rightInverseBits_spec`: exact correctness specifications.
* `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_isFullRankBits`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_dualMatrixBits`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_preimageBits`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_rightInverseBits`: uniform polynomial-time
  Turing machine certificates.
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open _root_.Matrix BitString Turing.MultiTapeTM Cslib.Complexity.ZModLinAlg

/-! ### Bit-string matrix & vector conversions over `ZMod 2` -/

/-- Read a row-major flat bit list of `r * c` bits into a matrix over `ZMod 2`. -/
@[expose] def matFromBits (r c : ℕ) (w : List Bool) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  Cslib.Matrix.ofBinary r c 1 w

/-- Encode a matrix over `ZMod 2` into its row-major flat bit list of length `r * c`. -/
@[expose] def matToBits {r c : ℕ} (A : Matrix (Fin r) (Fin c) (ZMod 2)) : List Bool :=
  Cslib.Matrix.toBinary (rows := r) (cols := c) (w := 1) A

@[simp] theorem length_matToBits {r c : ℕ} (A : Matrix (Fin r) (Fin c) (ZMod 2)) :
    (matToBits A).length = r * c := by
  simp [matToBits]

private theorem matFromBits_apply (r c : ℕ) (w : List Bool) (i : Fin r) (j : Fin c) :
    matFromBits r c w i j = bitEquiv.symm (w.getD (i.val * c + j.val) false) := by
  rw [matFromBits, Cslib.Matrix.ofBinary_apply, Cslib.Matrix.binaryEntry,
    listRow_eq_ofFn 1 (⟨i.val * c + j.val, Nat.lt_succ_self _⟩ : Fin _), List.ofFn_succ,
    List.ofFn_zero]
  simp only [block, ofList, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_zero, zero_add,
    one_mul, List.foldr_cons, List.foldr_nil]
  cases w.getD (i.val * c + j.val) false <;> rfl

@[simp] theorem matFromBits_matToBits {r c : ℕ} (A : Matrix (Fin r) (Fin c) (ZMod 2)) :
    matFromBits r c (matToBits A) = A := by
  simpa only [matFromBits, matToBits] using
    Cslib.Matrix.ofBinary_toBinary (rows := r) (cols := c) (w := 1) A

theorem matToBits_matFromBits {r c : ℕ} {w : List Bool} (hw : w.length = r * c) :
    matToBits (matFromBits r c w) = w := by
  simpa only [matFromBits, matToBits] using
    Cslib.Matrix.toBinary_ofBinary (rows := r) (cols := c) (w := 1) (by simpa using hw)

/-! ### Word-level XOR, matrix-vector, matrix-matrix, and permutation operations -/

/-- Pointwise XOR of two bit lists (stopping at the shorter length). -/
def vecXorBits (u v : List Bool) : List Bool :=
  u.zipWith Bool.xor v

@[simp] theorem length_vecXorBits (u v : List Bool) :
    (vecXorBits u v).length = min u.length v.length := by
  simp [vecXorBits]

theorem bitsToZMod_vecXorBits {n : ℕ} {u v : List Bool} (hu : u.length = n) (hv : v.length = n) :
    bitsToZMod n (vecXorBits u v) = bitsToZMod n u + bitsToZMod n v := by
  ext i
  have hiu : i.val < u.length := by omega
  have hiv : i.val < v.length := by omega
  simp only [vecXorBits, bitsToZMod, Pi.add_apply, List.getD_eq_getElem?_getD,
    List.getElem?_zipWith, List.getElem?_eq_getElem hiu, List.getElem?_eq_getElem hiv,
    Option.getD_some]
  cases u[i.val] <;> cases v[i.val] <;> rfl

theorem wordHash_eq {r c : ℕ} {Mbits vbits : List Bool} (hv : vbits.length = c) :
    Cslib.BitString.LinearHash.wordHash r Mbits vbits =
      zmodToBits (Matrix.mulVec (matFromBits r c Mbits) (bitsToZMod c vbits)) := by
  apply List.ext_getElem (by simp [Cslib.BitString.LinearHash.wordHash, listRows])
  intro i hi _
  simp only [Cslib.BitString.LinearHash.wordHash, listRows, List.length_map,
    List.length_range] at hi ⊢
  simp only [List.getElem_map, List.getElem_range, zmodToBits, List.getElem_ofFn, Matrix.mulVec,
    dotProduct, hv]
  have hrow : listRow c i Mbits =
      List.ofFn fun j : Fin c => bitEquiv (matFromBits r c Mbits ⟨i, hi⟩ j) :=
    List.ext_getElem (by simp) fun j hj _ => by
      simp [getElem_listRow (by simpa using hj), matFromBits_apply]
  rw [hrow]
  conv_lhs => rw [show vbits = List.ofFn fun j : Fin c => bitEquiv (bitsToZMod c vbits j) from
    (zmodToBits_bitsToZMod hv).symm]
  rw [listDot_ofFn]
  simp only [dotProduct, map_sum, map_mul]

/-- Transpose an `r × c` row-major matrix word into a `c × r` row-major word. -/
private def transposeBits (r c : ℕ) (Mbits : List Bool) : List Bool :=
  (List.range c).flatMap fun j => (List.range r).map fun i => Mbits.getD (i * c + j) false

@[simp] private theorem length_transposeBits (r c : ℕ) (Mbits : List Bool) :
    (transposeBits r c Mbits).length = c * r := by
  simp [transposeBits, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem getD_transposeBits {r c : ℕ} (Mbits : List Bool) {j i : ℕ} (hj : j < c)
    (hi : i < r) :
    (transposeBits r c Mbits).getD (j * r + i) false = Mbits.getD (i * c + j) false := by
  rw [← getD_listRow hi, show listRow r j (transposeBits r c Mbits) =
      (List.range r).map fun i => Mbits.getD (i * c + j) false by
    simpa [transposeBits, hj] using listRow_flatMap_append (α := ℕ) (width := r)
      (fun j => (List.range r).map fun i => Mbits.getD (i * c + j) false)
      (List.range c) (fun _ _ => by simp) [] j (by simpa using hj)]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem matFromBits_transposeBits (r c : ℕ) (Mbits : List Bool) :
    matFromBits c r (transposeBits r c Mbits) = (matFromBits r c Mbits).transpose := by
  ext j i
  rw [Matrix.transpose_apply, matFromBits_apply, matFromBits_apply,
    getD_transposeBits Mbits j.isLt i.isLt]

/-- Row-vector matrix product `m ᵥ* G` on words. -/
def vecMatBits (r c : ℕ) (Gbits mbits : List Bool) : List Bool :=
  Cslib.BitString.LinearHash.wordHash c (transposeBits r c Gbits) mbits

@[simp] theorem length_vecMatBits (r c : ℕ) (Gbits mbits : List Bool) :
    (vecMatBits r c Gbits mbits).length = c :=
  Cslib.BitString.LinearHash.length_wordHash c _ mbits

theorem vecMatBits_eq {r c : ℕ} {Gbits mbits : List Bool} (hm : mbits.length = r) :
    vecMatBits r c Gbits mbits =
      zmodToBits (Matrix.vecMul (bitsToZMod r mbits) (matFromBits r c Gbits)) := by
  rw [vecMatBits, wordHash_eq (c := r) hm, matFromBits_transposeBits, Matrix.mulVec_transpose]

/-- Row-major bit matrix of a permutation list `perm` (where `perm[i] = π(i)`), matching
`Matrix.permMatrix`. -/
def permMatBits (n : ℕ) (perm : List ℕ) : List Bool :=
  (List.range n).flatMap fun i => (List.range n).map fun j => decide (perm.getD i 0 == j)

@[simp] theorem length_permMatBits (n : ℕ) (perm : List ℕ) :
    (permMatBits n perm).length = n * n := by
  simp [permMatBits, List.length_flatMap, List.map_const', List.sum_replicate]

theorem matFromBits_permMatBits {n : ℕ} (P : Equiv.Perm (Fin n)) :
    matFromBits n n (permMatBits n (Probability.permOfEquiv P)) = P.permMatrix (ZMod 2) := by
  ext i j
  rw [matFromBits_apply, ← getD_listRow j.isLt,
    show listRow n i.val (permMatBits n (Probability.permOfEquiv P)) =
      (List.range n).map fun l => decide ((Probability.permOfEquiv P).getD i.val 0 == l) by
      simpa [permMatBits] using listRow_flatMap_append (α := ℕ) (width := n)
        (fun k => (List.range n).map fun l => decide ((Probability.permOfEquiv P).getD k 0 == l))
        (List.range n) (fun _ _ => by simp) [] i.val (by simp [i.isLt]),
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.isLt]), Option.getD_some,
    List.getElem_map, List.getElem_range, Probability.permOfEquiv, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [i.isLt]), Option.getD_some, List.getElem_ofFn]
  simp only [Option.mem_def, Equiv.toPEquiv_apply, beq_iff_eq, Option.some.injEq, Fin.ext_iff]
  split_ifs <;> simp_all [bitEquiv_symm_true, bitEquiv_symm_false]

/-! ### `ZModLinAlg` column-augmented engine (`dualMatrixBits`, `preimageBits`, `rightInverseBits`)
-/

private def natToBool (x : ℕ) : Bool := decide (x % 2 = 1)

private def bitsToZModVec (v : List Bool) : List ℕ :=
  v.map Bool.toNat

private def zmodVecToBits (v : List ℕ) : List Bool :=
  v.map natToBool

@[simp] private theorem length_bitsToZModVec (v : List Bool) :
    (bitsToZModVec v).length = v.length := by
  simp [bitsToZModVec]

@[simp] private theorem length_zmodVecToBits (v : List ℕ) :
    (zmodVecToBits v).length = v.length := by
  simp [zmodVecToBits]

private theorem toZModVec_bitsToZModVec (n : ℕ) (v : List Bool) :
    toZModVec 2 n (bitsToZModVec v) = bitsToZMod n v := by
  ext i
  simp only [toZModVec_apply, bitsToZMod, bitsToZModVec, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases v[i.val]? with
  | none => simp
  | some b => cases b <;> rfl

private theorem bitsToZMod_zmodVecToBits (n : ℕ) (v : List ℕ) :
    bitsToZMod n (zmodVecToBits v) = toZModVec 2 n v := by
  ext i
  simp only [bitsToZMod, toZModVec_apply, zmodVecToBits, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases v[i.val]? with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [← ZMod.natCast_mod, h] <;>
      simp [natToBool, h]

private def matRowsZMod (r c : ℕ) (Mbits : List Bool) : List (List ℕ) :=
  (List.range r).map fun i => bitsToZModVec (listRow c i Mbits)

/-- Test whether an `r × c` matrix word over `ZMod 2` has full row rank `r`. -/
def isFullRankBits (r c : ℕ) (Mbits : List Bool) : Bool :=
  decide ((vecListInsert 2 [] (matRowsZMod r c Mbits)).length = r)

private def matColsAugRows (r c : ℕ) (Mbits : List Bool) : List (List ℕ) :=
  (List.range c).map fun j =>
    (List.range r).map (fun i => Bool.toNat (Mbits.getD (i * c + j) false)) ++
      (List.range c).map (fun l => if l == j then 1 else 0)

private def colAugBasis (r c : ℕ) (Mbits : List Bool) : PivotBasis :=
  vecListInsert 2 [] (matColsAugRows r c Mbits)

/-- Compute a `(c - r) × c` matrix word `D` orthogonal to `M` (`M * Dᵀ = 0`). -/
def dualMatrixBits (r c : ℕ) (Mbits : List Bool) : List Bool :=
  ((colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index))).flatMap fun pr =>
    zmodVecToBits (pr.row.drop r)

/-- Compute a preimage word `c₀` of length `c` such that `M *ᵥ c₀ = s` when `M` has full row
rank `r`. -/
def preimageBits (r c : ℕ) (Mbits sbits : List Bool) : List Bool :=
  let pivB := (colAugBasis r c Mbits).filter (fun pr => decide (pr.index < r))
  let target := bitsToZModVec (listRow r 0 sbits) ++ List.replicate c 0
  zmodVecToBits ((reduceVec 2 pivB target).drop r)

private def unitBitWord (r i : ℕ) : List Bool :=
  (List.range r).map fun l => decide (l = i)

/-- Compute a `c × r` right-inverse matrix word `R` such that `M * R = 1` when `M` has full row
rank `r`. -/
def rightInverseBits (r c : ℕ) (Mbits : List Bool) : List Bool :=
  transposeBits r c ((List.range r).flatMap fun i => preimageBits r c Mbits (unitBitWord r i))

/-! ### Correctness of `isFullRankBits`, `dualMatrixBits`, `preimageBits`, and `rightInverseBits` -/

private theorem isPivotBasis_nil (p N : ℕ) : IsPivotBasis p N [] :=
  ⟨fun _ h => (nomatch h), List.Pairwise.nil⟩

private theorem isPivotBasis_filter {p N : ℕ} {B : PivotBasis} (hB : IsPivotBasis p N B)
    (pred : PivotRow → Bool) : IsPivotBasis p N (B.filter pred) :=
  ⟨fun pr hpr => hB.1 pr (List.mem_of_mem_filter hpr), hB.2.filter _⟩

private theorem linearIndependent_pivotBasis {p N : ℕ} (hp : p.Prime) {B : PivotBasis}
    (hB : IsPivotBasis p N B) :
    LinearIndependent (ZMod p) (fun i : Fin B.length => toZModVec p N B[i.val].row) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst h
    have h0 := congrFun hc ⟨B[i.val].index, (hB.1 _ (List.getElem_mem i.isLt)).1⟩
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h0
    · simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, toZModVec_apply,
        (hB.1 _ (List.getElem_mem i.isLt)).2.2.2, Nat.cast_one, mul_one] using h0
    · intro j _ hji
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
      · simp [ih j.val hlt j rfl]
      · simp only [Pi.smul_apply, smul_eq_mul, toZModVec_apply,
          (List.pairwise_iff_getElem.mp hB.2 _ _ i.isLt j.isLt hgt).2, Nat.cast_zero, mul_zero]
    · exact fun hi => (hi (Finset.mem_univ i)).elim

private theorem finrank_spanOfBasis {p N : ℕ} (hp : p.Prime) {B : PivotBasis}
    (hB : IsPivotBasis p N B) :
    Module.finrank (ZMod p) (spanOfBasis p N B) = B.length := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show spanOfBasis p N B =
      Submodule.span (ZMod p) (Set.range fun i : Fin B.length => toZModVec p N B[i.val].row) from
      congrArg (Submodule.span (ZMod p)) (Set.ext fun w => by
        simp [List.mem_iff_getElem, Fin.exists_iff, eq_comm]),
    finrank_span_eq_card (linearIndependent_pivotBasis hp hB), Fintype.card_fin]

theorem isFullRankBits_eq_true_iff (r c : ℕ) (Mbits : List Bool) :
    isFullRankBits r c Mbits = true ↔ (matFromBits r c Mbits).rank = r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrows : ∀ v ∈ matRowsZMod r c Mbits, v.length = c := fun v hv => by
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    simp
  have hB := isPivotBasis_vecListInsert Nat.prime_two (isPivotBasis_nil 2 c) hrows
  have hrow (i : Fin r) : toZModVec 2 c (bitsToZModVec (listRow c i.val Mbits)) =
      matFromBits r c Mbits i := funext fun j => by
    rw [toZModVec_bitsToZModVec, bitsToZMod, matFromBits_apply, getD_listRow j.isLt]
  have hspan : spanOfBasis 2 c (vecListInsert 2 [] (matRowsZMod r c Mbits)) =
      Submodule.span (ZMod 2) (Set.range (matFromBits r c Mbits)) := by
    rw [spanOfBasis_vecListInsert Nat.prime_two (isPivotBasis_nil 2 c) hrows,
      spanOfBasis_nil, bot_sup_eq]
    exact congrArg (Submodule.span (ZMod 2)) (Set.ext fun w =>
      ⟨fun ⟨_, hv, hw⟩ => by
          rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
          exact ⟨⟨i, List.mem_range.mp hi⟩, (hrow ⟨i, _⟩).symm.trans hw.symm⟩,
        fun ⟨i, hi⟩ => ⟨_, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩,
          hi.symm.trans (hrow i).symm⟩⟩)
  have hfin : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (matFromBits r c Mbits))) =
      (matFromBits r c Mbits).rank := Matrix.finrank_span_range_row (matFromBits r c Mbits)
  rw [isFullRankBits, decide_eq_true_eq, ← finrank_spanOfBasis Nat.prime_two hB, hspan, hfin]

private theorem matColsAugRows_mem_len {r c : ℕ} {Mbits : List Bool} :
    ∀ v ∈ matColsAugRows r c Mbits, v.length = r + c := by
  intro v hv
  rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
  simp

private noncomputable def augMap {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) :
    (Fin c → ZMod 2) →ₗ[ZMod 2] (Fin (r + c) → ZMod 2) where
  toFun u := Fin.addCases (Matrix.mulVec M u) u
  map_add' u v := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
      simp [Matrix.mulVec_add, Fin.addCases_left, Fin.addCases_right]
  map_smul' a u := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
      simp [Matrix.mulVec_smul, Fin.addCases_left, Fin.addCases_right]

private theorem augMap_injective {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) :
    Function.Injective (augMap M) := by
  intro u v h
  ext j
  have h' := congrFun h (Fin.natAdd r j)
  simpa [augMap] using h'

private theorem toZModVec_augCol (r c : ℕ) (Mbits : List Bool) (j : Fin c) :
    toZModVec 2 (r + c)
      ((List.range r).map (fun i => Bool.toNat (Mbits.getD (i * c + j.val) false)) ++
        (List.range c).map (fun l => if l == j.val then 1 else 0)) =
      augMap (matFromBits r c Mbits) (Pi.single j 1) := by
  ext idx
  refine Fin.addCases (fun i => ?_) (fun l => ?_) idx
  · simp only [Fin.addCases_left, toZModVec_apply, augMap, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.val_castAdd, Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_smul, one_smul,
      List.getD_eq_getElem?_getD, matFromBits_apply]
    rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_eq_getElem (by simp [i.isLt]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    cases Mbits[i.val * c + j.val]?.getD false <;> rfl
  · simp only [Fin.addCases_right, toZModVec_apply, augMap, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.val_natAdd, List.getD_eq_getElem?_getD, Pi.single_apply, Fin.ext_iff]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [l.isLt]), Option.getD_some,
      List.getElem_map, List.getElem_range]
    simp only [beq_iff_eq]
    split_ifs <;> simp_all

private theorem spanOfBasis_colAugBasis (r c : ℕ) (Mbits : List Bool) :
    spanOfBasis 2 (r + c) (colAugBasis r c Mbits) =
      LinearMap.range (augMap (matFromBits r c Mbits)) := by
  rw [colAugBasis, spanOfBasis_vecListInsert Nat.prime_two (isPivotBasis_nil 2 (r + c))
    matColsAugRows_mem_len, spanOfBasis_nil, bot_sup_eq,
    ← Submodule.map_top, ← (Pi.basisFun (ZMod 2) (Fin c)).span_eq, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg (Submodule.span (ZMod 2)) (Set.ext fun w =>
    ⟨fun ⟨_, hv, hw⟩ => by
        rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
        exact ⟨⟨j, List.mem_range.mp hj⟩, by
          simpa only [Function.comp_def, Pi.basisFun_apply] using
            (toZModVec_augCol r c Mbits ⟨j, _⟩).symm.trans hw.symm⟩,
      fun ⟨j, hj⟩ => ⟨_, List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩, by
        rw [Function.comp_apply, Pi.basisFun_apply] at hj
        exact hj.symm.trans (toZModVec_augCol r c Mbits j).symm⟩⟩)

private theorem isPivotBasis_colAugBasis (r c : ℕ) (Mbits : List Bool) :
    IsPivotBasis 2 (r + c) (colAugBasis r c Mbits) :=
  isPivotBasis_vecListInsert Nat.prime_two (isPivotBasis_nil 2 (r + c)) matColsAugRows_mem_len

private theorem length_colAugBasis (r c : ℕ) (Mbits : List Bool) :
    (colAugBasis r c Mbits).length = c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← finrank_spanOfBasis Nat.prime_two (isPivotBasis_colAugBasis r c Mbits),
    spanOfBasis_colAugBasis, LinearMap.finrank_range_of_inj (augMap_injective _),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem drop_toZModVec_eq {r c : ℕ} {v : List ℕ} :
    bitsToZMod c (zmodVecToBits (v.drop r)) =
      fun j => toZModVec 2 (r + c) v (Fin.natAdd r j) := by
  ext j
  rw [bitsToZMod_zmodVecToBits]
  simp [toZModVec_apply, List.getD, List.getElem?_drop]

private theorem colAugBasis_zero_lt (r c : ℕ) (Mbits : List Bool) :
    ∀ pr ∈ colAugBasis r c Mbits, ∀ i < pr.index, pr.row.getD i 0 = 0 :=
  getD_eq_zero_of_lt_index_vecListInsert (fun _ h => by cases h)

private theorem ker_spanOfBasis_colAug {r c : ℕ} {Mbits : List Bool} {Bsub : PivotBasis}
    (hsub : ∀ pr ∈ Bsub, pr ∈ colAugBasis r c Mbits ∧ r ≤ pr.index) :
    spanOfBasis 2 (r + c) Bsub ≤
      Submodule.map (augMap (matFromBits r c Mbits))
        (Cslib.Code.parityCheckCode (matFromBits r c Mbits)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨pr, hpr, rfl⟩
  obtain ⟨hmem, hge⟩ := hsub pr hpr
  obtain ⟨u, hu⟩ := (spanOfBasis_colAugBasis r c Mbits).le (mem_spanOfBasis_of_mem hmem)
  refine ⟨u, Cslib.Code.mem_parityCheckCode.mpr (funext fun i => ?_), hu⟩
  simpa only [augMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, toZModVec_apply,
    Fin.val_castAdd, Pi.zero_apply,
    colAugBasis_zero_lt r c Mbits pr hmem i.val (i.isLt.trans_le hge), Nat.cast_zero] using
    congrFun hu (Fin.castAdd c i)

private theorem split_colAug_basis_counts {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) :
    (((colAugBasis r c Mbits).filter (fun pr => decide (pr.index < r))).map
      PivotRow.index).toFinset = Finset.range r ∧
    ((colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index))).length = c - r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set B := colAugBasis r c Mbits
  have hB := isPivotBasis_colAugBasis r c Mbits
  set Bp := B.filter (fun pr => decide (pr.index < r))
  set Bk := B.filter (fun pr => decide (r ≤ pr.index))
  have hlen_sum : Bp.length + Bk.length = c := by
    have h := (List.length_eq_length_filter_add (fun pr : PivotRow => decide (pr.index < r))
      (l := B)).symm
    have hnot : B.filter (fun pr => !decide (pr.index < r)) = Bk :=
      List.filter_congr fun pr _ => by cases Nat.lt_or_ge pr.index r <;> simp [*]
    rw [hnot, length_colAugBasis] at h
    exact h
  have hnodup : (Bp.map PivotRow.index).Nodup :=
    List.pairwise_map.mpr ((isPivotBasis_filter hB _).2.imp fun h => h.1)
  have hsub : (Bp.map PivotRow.index).toFinset ⊆ Finset.range r := fun i hi => by
    rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨pr, hpr, rfl⟩
    exact Finset.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hpr).2)
  have hBp_le : Bp.length ≤ r := by
    simpa [List.toFinset_card_of_nodup hnodup] using Finset.card_le_card hsub
  have hrc : r ≤ c := hrank ▸ (matFromBits r c Mbits).rank_le_card_width.trans (by simp)
  have hBk_le : Bk.length ≤ c - r := by
    have hfin := Submodule.finrank_mono (ker_spanOfBasis_colAug (Mbits := Mbits) (Bsub := Bk)
      fun pr hpr => ⟨(List.mem_filter.mp hpr).1, of_decide_eq_true (List.mem_filter.mp hpr).2⟩)
    rw [finrank_spanOfBasis Nat.prime_two
        (isPivotBasis_filter hB (fun pr => decide (r ≤ pr.index))),
      (Submodule.equivMapOfInjective _ (augMap_injective _) _).finrank_eq.symm] at hfin
    have hker := Cslib.Code.finrank_parityCheckCode_add_rank (matFromBits r c Mbits)
    rw [hrank, Fintype.card_fin] at hker
    change Bk.length ≤ _ at hfin
    omega
  exact ⟨Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnodup, List.length_map]
    omega), by omega⟩

private theorem dualMatrixBits_row {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) (i : Fin (c - r)) :
    (fun j => matFromBits (c - r) c (dualMatrixBits r c Mbits) i j) =
      bitsToZMod c (zmodVecToBits
        (List.drop r (((colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index)))[i.val]'(
          Nat.lt_of_lt_of_eq i.isLt (split_colAug_basis_counts hrank).2.symm)).row)) := by
  have hB := isPivotBasis_colAugBasis r c Mbits
  set Bk := (colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index))
  have hrow_l : listRow c i.val (dualMatrixBits r c Mbits) =
      zmodVecToBits (List.drop r (Bk[i.val]'(Nat.lt_of_lt_of_eq i.isLt
        (split_colAug_basis_counts hrank).2.symm)).row) := by
    simpa [dualMatrixBits] using listRow_flatMap_append
      (fun pr : PivotRow => zmodVecToBits (pr.row.drop r)) Bk
      (fun pr hpr => by simp [(hB.1 pr (List.mem_filter.mp hpr).1).2.1]) [] i.val
      (Nat.lt_of_lt_of_eq i.isLt (split_colAug_basis_counts hrank).2.symm)
  ext j
  rw [matFromBits_apply, bitsToZMod, ← getD_listRow j.isLt, hrow_l]

theorem dualMatrixBits_spec {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) :
    matFromBits r c Mbits * (matFromBits (c - r) c (dualMatrixBits r c Mbits)).transpose = 0 ∧
      (matFromBits (c - r) c (dualMatrixBits r c Mbits)).rank = c - r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Bk := (colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index))
  set D := matFromBits (c - r) c (dualMatrixBits r c Mbits)
  have hcounts := (split_colAug_basis_counts hrank).2
  have haug (i : Fin (c - r)) :
      Matrix.mulVec (matFromBits r c Mbits) (D i) = 0 ∧
        augMap (matFromBits r c Mbits) (D i) =
          toZModVec 2 (r + c) (Bk[i.val]'(Nat.lt_of_lt_of_eq i.isLt hcounts.symm)).row := by
    obtain ⟨u, hu_ker, hu_eq⟩ := ker_spanOfBasis_colAug (Mbits := Mbits) (Bsub := Bk)
      (fun pr hpr => ⟨(List.mem_filter.mp hpr).1, of_decide_eq_true (List.mem_filter.mp hpr).2⟩)
      (mem_spanOfBasis_of_mem (List.getElem_mem (Nat.lt_of_lt_of_eq i.isLt hcounts.symm)))
    have hu_vec : u = D i := funext fun j => by
      have h1 := congrFun (dualMatrixBits_row hrank i) j
      rw [drop_toZModVec_eq] at h1
      simpa only [augMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, ← h1] using
        congrFun hu_eq (Fin.natAdd r j)
    exact ⟨hu_vec ▸ Cslib.Code.mem_parityCheckCode.mp hu_ker, hu_vec ▸ hu_eq⟩
  refine ⟨Matrix.ext fun p i => by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (haug i).1 p,
    (LinearIndependent.rank_matrix (M := D) ?_).trans (Fintype.card_fin _)⟩
  have hli := (linearIndependent_pivotBasis Nat.prime_two
    (isPivotBasis_filter (isPivotBasis_colAugBasis r c Mbits)
      (fun pr => decide (r ≤ pr.index)))).comp
    (Fin.cast hcounts.symm) (Fin.cast_injective _)
  refine LinearIndependent.of_comp (augMap (matFromBits r c Mbits)) ?_
  convert hli using 1
  exact funext fun i => (haug i).2

theorem length_preimageBits_eq (r c : ℕ) (Mbits sbits : List Bool) :
    (preimageBits r c Mbits sbits).length = c := by
  have hBp_piv := isPivotBasis_filter (isPivotBasis_colAugBasis r c Mbits)
    (fun pr => decide (pr.index < r))
  have hred := reduceVec_length (p := 2) (N := r + c) (fun pr hpr => (hBp_piv.1 pr hpr).2.1)
    (show (bitsToZModVec (listRow r 0 sbits) ++ List.replicate c 0).length = r + c by simp)
  simp [preimageBits, hred]

theorem preimageBits_spec {r c : ℕ} {Mbits sbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) :
    Matrix.mulVec (matFromBits r c Mbits) (bitsToZMod c (preimageBits r c Mbits sbits)) =
      bitsToZMod r sbits := by
  set Bp := (colAugBasis r c Mbits).filter (fun pr => decide (pr.index < r))
  have hBp_piv := isPivotBasis_filter (isPivotBasis_colAugBasis r c Mbits)
    (fun pr => decide (pr.index < r))
  set target := bitsToZModVec (listRow r 0 sbits) ++ List.replicate c 0
  have htlen : target.length = r + c := by simp [target]
  obtain ⟨u, hu⟩ : toZModVec 2 (r + c) (reduceVec 2 Bp target) - toZModVec 2 (r + c) target ∈
      LinearMap.range (augMap (matFromBits r c Mbits)) :=
    (spanOfBasis_colAugBasis r c Mbits) ▸
      spanOfBasis_mono (fun pr hpr => (List.mem_filter.mp hpr).1)
        (reduceVec_sub_mem_span Nat.zero_lt_two (fun pr hpr => (hBp_piv.1 pr hpr).2.1) htlen)
  have hu_eq : u = bitsToZMod c (preimageBits r c Mbits sbits) := funext fun j => by
    have ht0 : toZModVec 2 (r + c) target (Fin.natAdd r j) = 0 := by
      simp [target, List.getD_eq_getElem?_getD, j.isLt]
    simpa only [augMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, Pi.sub_apply, ht0,
      sub_zero, preimageBits, drop_toZModVec_eq] using congrFun hu (Fin.natAdd r j)
  rw [← hu_eq]
  ext i
  obtain ⟨pr, hpr, hidx⟩ := List.mem_map.mp (List.mem_toFinset.mp
    ((split_colAug_basis_counts hrank).1.symm ▸ Finset.mem_range.mpr i.isLt))
  have hres0 : toZModVec 2 (r + c) (reduceVec 2 Bp target) (Fin.castAdd c i) = 0 := by
    rw [toZModVec_apply, Fin.val_castAdd, ← hidx,
      reduceVec_pivot_zero Nat.zero_lt_two hBp_piv htlen pr hpr, Nat.cast_zero]
  have ht_pref : toZModVec 2 (r + c) target (Fin.castAdd c i) = bitsToZMod r sbits i := by
    rw [toZModVec_apply, Fin.val_castAdd, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [i.isLt]), ← List.getD_eq_getElem?_getD,
      ← toZModVec_apply 2 r, toZModVec_bitsToZModVec]
    simp only [bitsToZMod, getD_listRow i.isLt, zero_mul, zero_add]
  have hi := congrFun hu (Fin.castAdd c i)
  simp only [augMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Pi.sub_apply,
    hres0, ht_pref, zero_sub] at hi
  exact hi.trans (CharTwo.neg_eq _)

theorem length_rightInverseBits (r c : ℕ) (Mbits : List Bool) :
    (rightInverseBits r c Mbits).length = c * r := by
  simp [rightInverseBits]

theorem rightInverseBits_spec {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) :
    matFromBits r c Mbits * matFromBits c r (rightInverseBits r c Mbits) = 1 := by
  rw [rightInverseBits, matFromBits_transposeBits]
  ext i j
  have hrow : listRow c j.val
      ((List.range r).flatMap fun l => preimageBits r c Mbits (unitBitWord r l)) =
      preimageBits r c Mbits (unitBitWord r j.val) := by
    simpa using listRow_flatMap_append (fun l => preimageBits r c Mbits (unitBitWord r l))
      (List.range r) (fun l _ => length_preimageBits_eq r c Mbits _) [] j.val (by simp)
  rw [Matrix.mul_apply, show (∑ l : Fin c, matFromBits r c Mbits i l *
      (matFromBits r c _).transpose l j) =
      Matrix.mulVec (matFromBits r c Mbits)
        (bitsToZMod c (preimageBits r c Mbits (unitBitWord r j.val))) i from
      Finset.sum_congr rfl fun l _ => by
        simp only [Matrix.transpose_apply, matFromBits_apply, bitsToZMod, ← getD_listRow l.isLt,
          hrow],
    preimageBits_spec hrank, Matrix.one_apply]
  rw [bitsToZMod, unitBitWord, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [i.isLt]), Option.getD_some, List.getElem_map,
    List.getElem_range]
  simp only [Fin.ext_iff]
  split_ifs <;> simp_all

/-! ### Polynomial-time Turing machine certificates -/

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Pointwise XOR of computed words is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vecXorBits {u v : α → List Bool}
    (hu : ComputableInPolyTime u input encBits) (hv : ComputableInPolyTime v input encBits) :
    ComputableInPolyTime (fun a => vecXorBits (u a) (v a)) input encBits :=
  (bitsZipWith Bool.xor).comp (hu.prod hv)

/-- Transposing a matrix word is polynomial time. -/
@[fun_prop]
private theorem computableInPolyTime_transposeBits {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => transposeBits (r a) (c a) (Mbits a)) input encBits := by
  unfold transposeBits
  realize_ppt

/-- Row-vector matrix product `m ᵥ* G` on words is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vecMatBits {r c : α → ℕ} {Gbits mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hG : ComputableInPolyTime Gbits input encBits)
    (hm : ComputableInPolyTime mbits input encBits) :
    ComputableInPolyTime (fun a => vecMatBits (r a) (c a) (Gbits a) (mbits a)) input encBits :=
  Cslib.BitString.LinearHash.computableInPolyTime_wordHash hc
    (computableInPolyTime_transposeBits hr hc hG) hm

/-- Row-major matrix bit encoding of a permutation list is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_permMatBits {n : α → ℕ} {perm : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hp : ComputableInPolyTime perm input (encList encUnary)) :
    ComputableInPolyTime (fun a => permMatBits (n a) (perm a)) input encBits := by
  unfold permMatBits
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_boolToNat :
    ComputableInPolyTime Bool.toNat encBool encNat :=
  of_finite Bool.toNat

@[fun_prop]
private theorem computableInPolyTime_natToBool :
    ComputableInPolyTime natToBool encNat encBool := by
  unfold natToBool
  exact (binary_mod' id' (const 2)).decide_eq' (const 1)

@[fun_prop]
private theorem computableInPolyTime_bitsToZModVec {v : α → List Bool}
    (hv : ComputableInPolyTime v input encBits) :
    ComputableInPolyTime (fun a => bitsToZModVec (v a)) input encZModVec := by
  unfold bitsToZModVec
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_zmodVecToBits {v : α → List ℕ}
    (hv : ComputableInPolyTime v input encZModVec) :
    ComputableInPolyTime (fun a => zmodVecToBits (v a)) input encBits := by
  unfold zmodVecToBits
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_matRowsZMod {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => matRowsZMod (r a) (c a) (Mbits a))
      input (encList encZModVec) := by
  unfold matRowsZMod
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_isFullRankBits {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => isFullRankBits (r a) (c a) (Mbits a)) input encBool := by
  unfold isFullRankBits
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_colAugBasis {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => colAugBasis (r a) (c a) (Mbits a)) input encPivotBasis := by
  unfold colAugBasis matColsAugRows
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_dualMatrixBits {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => dualMatrixBits (r a) (c a) (Mbits a)) input encBits := by
  unfold dualMatrixBits
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_preimageBits {r c : α → ℕ} {Mbits sbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits)
    (hs : ComputableInPolyTime sbits input encBits) :
    ComputableInPolyTime (fun a => preimageBits (r a) (c a) (Mbits a) (sbits a)) input encBits := by
  unfold preimageBits
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_rightInverseBits {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => rightInverseBits (r a) (c a) (Mbits a)) input encBits := by
  unfold rightInverseBits unitBitWord
  realize_ppt

end Cslib.Crypto.Protocols.McEliece
