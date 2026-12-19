/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Schensted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK.Internal.Recording
import CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK.Internal.ShadowLines
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup

/-!
# Computable Robinson–Schensted–Knuth Bijection, Viennot Symmetry, and Cauchy Identities

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` development of the computable
Robinson–Schensted–Knuth (RSK) and dual RSK correspondences, Knuth–Viennot transpose symmetry,
Frobenius–Young and involution identities, and all-`CommRing` Cauchy and dual Cauchy identities on
`YoungTableaux.Basic` and `YoungTableaux.Schensted`.

1. **Matrix, contingency, dual, and permutation RSK bijections:**
   `matrixBiword`, `rskMatrixEquiv` (`rskMatrixEquiv_eq_foldl_insert`, `rskMatrixEquiv_weights`),
   `rskContingencyEquiv` (`rskContingencyEquiv_eq_rskMatrixEquiv`), `dualRskMatrixEquiv`
   (`dualRskMatrixEquiv_weights`), and `rskPermEquiv`.
2. **Transpose symmetry, Frobenius–Young, involutions, and Cauchy identities:**
   `rskMatrixEquiv_transpose`, `rskPermEquiv_eq_foldl_and_inv`,
   `frobenius_young_and_involution_card`, `cauchy_schur_identity`, and
   `dual_cauchy_schur_identity`.

The internal recording and Viennot shadow-line engines live in privately imported submodules under
`CslibFrontier/Foundations/Combinatorics/YoungTableaux/RSK/Internal/`: `Recording` and
`ShadowLines`.

## References

* [D. E. Knuth, *The Art of Computer Programming*, Vol. 3][Knuth1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* G. de B. Robinson (1938); C. Schensted (1961); D. E. Knuth (1970); G. Viennot (1977)
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.RSK

open scoped BigOperators
open YoungTableaux
open Internal

universe u

/-! ### 1. Matrix biwords and matrix, contingency, dual, and permutation RSK bijections -/

private theorem list_count_eq_sum_fin {m n : ℕ} (bw : List (Fin m × Fin n)) :
    ∑ i : Fin m, ∑ j : Fin n, bw.count (i, j) = bw.length := by
  induction bw with
  | nil => simp
  | cons p _ ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih, beq_iff_eq]
    have h1 : (∑ i : Fin m, ∑ j : Fin n, if p = (i, j) then 1 else 0) = 1 := by
      rw [← Fintype.sum_prod_type']
      simp [Finset.sum_ite_eq]
    omega

private theorem list_map_count_eq_sum {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype γ] (e : α ≃ γ × β) (bw : List α) (b : β) :
    (bw.map (fun x => (e x).snd)).count b = ∑ c : γ, bw.count (e.symm (c, b)) := by
  induction bw with
  | nil => simp
  | cons p _ ih =>
    simp only [List.map_cons, List.count_cons, Finset.sum_add_distrib, ih, beq_iff_eq]
    congr 1
    classical
    by_cases hpb : (e p).snd = b <;> simp [Equiv.eq_symm_apply, Prod.ext_iff, hpb]

/-- Row-major lexicographically sorted biword of a nonnegative integer matrix `A`. -/
@[expose] def matrixBiword {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).flatMap fun j => List.replicate (A i j) (i, j)

private theorem matrixBiword_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) : (matrixBiword A).count (i, j) = A i j := by
  simp [matrixBiword, List.count_flatMap, ← Fin.sum_univ_def, List.count_replicate,
    Prod.ext_iff, ite_and]

private theorem matrixBiword_length {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    (matrixBiword A).length = ∑ i : Fin m, ∑ j : Fin n, A i j := by
  simp [matrixBiword, List.length_flatMap, ← Fin.sum_univ_def]

private theorem matrixBiword_pairwise {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    (matrixBiword A).Pairwise (biwordRel true) := by
  unfold matrixBiword
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, (List.pairwise_lt_finRange m).imp fun {i₁ i₂} hi x hx y hy => ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun j _ => List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, le_rfl⟩)),
      (List.pairwise_lt_finRange n).imp fun {j₁ j₂} hj x hx y hy => ?_⟩
    rw [(List.mem_replicate.mp hx).right, (List.mem_replicate.mp hy).right]
    exact Or.inr ⟨rfl, le_of_lt hj⟩
  · rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩
    rcases List.mem_flatMap.mp hy with ⟨_, _, hy⟩
    rw [(List.mem_replicate.mp hx).right, (List.mem_replicate.mp hy).right]
    exact Or.inl hi

private theorem matrixBiword_map_snd_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    ((matrixBiword A).map Prod.snd).count j = ∑ i : Fin m, A i j := by
  have h := list_map_count_eq_sum (Equiv.refl (Fin m × Fin n)) (matrixBiword A) j
  simpa only [Equiv.refl_apply, Equiv.refl_symm] using
    h.trans (Finset.sum_congr rfl fun i _ => matrixBiword_count A i j)

private theorem matrixBiword_map_fst_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    ((matrixBiword A).map Prod.fst).count i = ∑ j : Fin n, A i j := by
  have h := list_map_count_eq_sum (Equiv.prodComm (Fin m) (Fin n)) (matrixBiword A) i
  simpa only [Equiv.prodComm_apply, Prod.snd_swap, Equiv.prodComm_symm, Prod.swap_prod_mk] using
    h.trans (Finset.sum_congr rfl fun j _ => matrixBiword_count A i j)

private def matrixBiwordEquiv (m n N : ℕ) :
    { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N } ≃
      { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel true) } where
  toFun A := ⟨matrixBiword A.val, (matrixBiword_length A.val).trans A.property,
    matrixBiword_pairwise A.val⟩
  invFun bw := ⟨fun i j => bw.val.count (i, j),
    (list_count_eq_sum_fin bw.val).trans bw.property.left⟩
  left_inv A := Subtype.ext (funext fun i => funext fun j => matrixBiword_count A.val i j)
  right_inv bw := Subtype.ext (list_eq_of_pairwise_biwordRel_of_count_eq
    (matrixBiword_pairwise _) bw.property.right fun ⟨i, j⟩ => matrixBiword_count _ i j)

/-- **Robinson–Schensted–Knuth (RSK) bijection** between `m × n` nonnegative integer matrices of
total sum `N` and same-shape pairs `(P, Q) ∈ FinSSYT λ n × FinSSYT λ m` (`|λ| = N`). -/
def rskMatrixEquiv (m n N : ℕ) :
    { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N } ≃
      Σ lam : { lam : YoungDiagram // lam.card = N }, FinSSYT lam.val n × FinSSYT lam.val m :=
  (matrixBiwordEquiv m n N).trans (biwordToSSYTEquiv m n N)

instance instFintypeBoundedSumMatrix (m n N : ℕ) :
    Fintype { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N } :=
  Fintype.ofEquiv _ (rskMatrixEquiv m n N).symm

private theorem rowsToSSYT_getElem? {k : ℕ} {lam : YoungDiagram} {rows : List (List (Fin k))}
    (hv : ValidTab true rows) (hsh : rows.map List.length = lam.rowLens) (c : YoungBox lam) :
    some ((rowsToSSYT rows hv hsh).val c) =
      (rows[c.val.fst]?).bind (fun row => row[c.val.snd]?) := by
  have hi : c.val.fst < rows.length := youngBox_fst_lt_rows_length hsh c
  have hj : c.val.snd < rows[c.val.fst].length :=
    rowLen_eq_row_length hsh hi ▸ YoungDiagram.mem_iff_lt_rowLen.mp c.prop
  rw [List.getElem?_eq_getElem hi, Option.bind_some, List.getElem?_eq_getElem hj]
  rfl

/-- Cell-for-cell agreement between `rskMatrixEquiv` and folding `rskInsertStep true` along
`matrixBiword A`. -/
theorem rskMatrixEquiv_eq_foldl_insert {m n N : ℕ}
    (A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N }) :
    let pq := (matrixBiword A.val).foldl
      (fun (acc : List (List (Fin n)) × List (List (Fin m))) p =>
        rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])
    let ⟨lam, (P, Q)⟩ := rskMatrixEquiv m n N A
    lam.val.rowLens = pq.fst.map List.length ∧
    (∀ c : YoungBox lam.val,
      some (P.val c) =
        (pq.fst[c.val.fst]?).bind (fun row => row[c.val.snd]?) ∧
      some (Q.val c) =
        (pq.snd[c.val.fst]?).bind (fun row => row[c.val.snd]?)) := by
  rw [show rskMatrixEquiv m n N A = biwordToSSYTEquiv m n N (matrixBiwordEquiv m n N A) from rfl,
    biwordToSSYTEquiv_apply]
  dsimp only [matrixBiwordEquiv, Equiv.coe_fn_mk]
  exact ⟨rowsToYoungDiagram_rowLens _ _, fun c =>
    ⟨rowsToSSYT_getElem? _ _ c, rowsToSSYT_getElem? _ _ c⟩⟩

/-- Content weights of the RSK tableaux equal the column sums and row sums of `A`. -/
theorem rskMatrixEquiv_weights {m n N : ℕ}
    (A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N }) :
    let ⟨_, (P, Q)⟩ := rskMatrixEquiv m n N A
    (∀ j : Fin n, finSSYTCount P.val j =
      ∑ i : Fin m, A.val i j) ∧
    (∀ i : Fin m, finSSYTCount Q.val i =
      ∑ j : Fin n, A.val i j) := by
  have hspec := foldRsk_spec true (matrixBiword A.val) (matrixBiword_pairwise A.val)
  rw [show rskMatrixEquiv m n N A = biwordToSSYTEquiv m n N (matrixBiwordEquiv m n N A) from rfl,
    biwordToSSYTEquiv_apply]
  dsimp only [matrixBiwordEquiv, Equiv.coe_fn_mk]
  exact ⟨fun j => (rowsToSSYT_count _ _ _ j).trans
      ((hspec.countP j).trans (matrixBiword_map_snd_count A.val j)),
    fun i => (rowsToSSYT_count _ _ _ i).trans
      ((hspec.countQ i).trans (matrixBiword_map_fst_count A.val i))⟩

/-- RSK restriction to contingency tables with prescribed row and column marginals. -/
def rskContingencyEquiv {m n : ℕ} (rowWt : Fin m → ℕ) (colWt : Fin n → ℕ) :
    { A : Matrix (Fin m) (Fin n) ℕ //
        (∀ i : Fin m, ∑ j : Fin n, A i j = rowWt i) ∧
        (∀ j : Fin n, ∑ i : Fin m, A i j = colWt j) } ≃
      Σ lam : { lam : YoungDiagram // lam.card = ∑ i : Fin m, rowWt i },
        { P : FinSSYT lam.val n // finSSYTCount P.val = colWt } ×
        { Q : FinSSYT lam.val m // finSSYTCount Q.val = rowWt } :=
  let eDom : { A : Matrix (Fin m) (Fin n) ℕ //
        (∀ i : Fin m, ∑ j : Fin n, A i j = rowWt i) ∧
        (∀ j : Fin n, ∑ i : Fin m, A i j = colWt j) } ≃
      { A : { A : Matrix (Fin m) (Fin n) ℕ //
          ∑ i : Fin m, ∑ j : Fin n, A i j = ∑ i : Fin m, rowWt i } //
        (∀ i : Fin m, ∑ j : Fin n, A.val i j = rowWt i) ∧
        (∀ j : Fin n, ∑ i : Fin m, A.val i j = colWt j) } :=
    { toFun := fun A => ⟨⟨A.val, Finset.sum_congr rfl fun i _ => A.property.left i⟩, A.property⟩
      invFun := fun A => ⟨A.val.val, A.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eCod : { x : Σ lam : { lam : YoungDiagram // lam.card = ∑ i : Fin m, rowWt i },
        FinSSYT lam.val n × FinSSYT lam.val m //
        finSSYTCount x.snd.fst.val = colWt ∧ finSSYTCount x.snd.snd.val = rowWt } ≃
      Σ lam : { lam : YoungDiagram // lam.card = ∑ i : Fin m, rowWt i },
        { P : FinSSYT lam.val n // finSSYTCount P.val = colWt } ×
        { Q : FinSSYT lam.val m // finSSYTCount Q.val = rowWt } :=
    { toFun := fun ⟨⟨lam, (P, Q)⟩, hP, hQ⟩ => ⟨lam, (⟨P, hP⟩, ⟨Q, hQ⟩)⟩
      invFun := fun ⟨lam, (P, Q)⟩ => ⟨⟨lam, (P.val, Q.val)⟩, P.property, Q.property⟩
      left_inv := fun ⟨⟨_, (_, _)⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, (⟨_, _⟩, ⟨_, _⟩)⟩ => rfl }
  eDom.trans ((Equiv.subtypeEquiv (rskMatrixEquiv m n (∑ i : Fin m, rowWt i)) fun A => by
    have hwt := rskMatrixEquiv_weights A
    rcases hres : rskMatrixEquiv m n (∑ i : Fin m, rowWt i) A with ⟨_, P, Q⟩
    rw [hres] at hwt
    exact ⟨fun ⟨hr, hc⟩ => ⟨funext fun j => (hwt.left j).trans (hc j),
        funext fun i => (hwt.right i).trans (hr i)⟩,
      fun ⟨hP, hQ⟩ => ⟨fun i => (hwt.right i).symm.trans (congrFun hQ i),
        fun j => (hwt.left j).symm.trans (congrFun hP j)⟩⟩).trans eCod)

/-- `rskContingencyEquiv` agrees with `rskMatrixEquiv` on the underlying shape and tableaux. -/
theorem rskContingencyEquiv_eq_rskMatrixEquiv {m n : ℕ} (rowWt : Fin m → ℕ) (colWt : Fin n → ℕ)
    (A : { A : Matrix (Fin m) (Fin n) ℕ //
        (∀ i : Fin m, ∑ j : Fin n, A i j = rowWt i) ∧
        (∀ j : Fin n, ∑ i : Fin m, A i j = colWt j) }) :
    let hsum : ∑ i : Fin m, ∑ j : Fin n, A.val i j = ∑ i : Fin m, rowWt i :=
      Finset.sum_congr rfl fun i _ => A.property.left i
    let ⟨lam, (P, Q)⟩ := rskContingencyEquiv rowWt colWt A
    (⟨lam, (P.val, Q.val)⟩ :
      Σ lam : { lam : YoungDiagram // lam.card = ∑ i : Fin m, rowWt i },
        FinSSYT lam.val n × FinSSYT lam.val m) =
      rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, hsum⟩ := by
  simp [rskContingencyEquiv]

private def boolToNatMat {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) ℕ :=
  fun i j => if B i j then 1 else 0

private def boolMatrixBiword {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) : List (Fin m × Fin n) :=
  matrixBiword (boolToNatMat B)

private theorem boolMatrixBiword_count {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    (boolMatrixBiword B).count (i, j) = if B i j = true then 1 else 0 :=
  matrixBiword_count (boolToNatMat B) i j

private theorem boolMatrixBiword_pairwise {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) :
    (boolMatrixBiword B).Pairwise (biwordRel false) := by
  have hnd : (boolMatrixBiword B).Nodup := List.nodup_iff_count_le_one.mpr fun ⟨i, j⟩ => by
    rw [boolMatrixBiword_count]
    split_ifs <;> omega
  refine ((matrixBiword_pairwise (boolToNatMat B)).and hnd).imp fun ⟨hrel, hne⟩ => ?_
  rcases hrel with hlt | ⟨hfst, hsnd⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨hfst, lt_of_le_of_ne hsnd fun h => hne (Prod.ext hfst h)⟩

private theorem nodup_of_pairwise_biwordRel_false {m n : ℕ} {l : List (Fin m × Fin n)}
    (hl : l.Pairwise (biwordRel false)) : l.Nodup :=
  hl.imp fun h hxy => by
    subst hxy
    rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

private def boolMatrixBiwordEquiv (m n N : ℕ) :
    { B : Matrix (Fin m) (Fin n) Bool //
        (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N } ≃
      { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel false) } where
  toFun B := ⟨boolMatrixBiword B.val,
    (matrixBiword_length (boolToNatMat B.val)).trans
      (((Fintype.sum_prod_type _).symm.trans (Finset.card_filter _ _).symm).trans B.property),
    boolMatrixBiword_pairwise B.val⟩
  invFun bw := ⟨fun i j => decide ((i, j) ∈ bw.val), by
    have h1 : bw.val.toFinset =
        Finset.univ.filter fun p : Fin m × Fin n => decide ((p.fst, p.snd) ∈ bw.val) = true :=
      Finset.ext fun ⟨_, _⟩ => by simp
    rw [← h1, List.toFinset_card_of_nodup (nodup_of_pairwise_biwordRel_false bw.property.right),
      bw.property.left]⟩
  left_inv B := Subtype.ext (funext fun i => funext fun j => by
    have h := List.count_pos_iff (a := (i, j)) (l := boolMatrixBiword B.val)
    rw [boolMatrixBiword_count] at h
    cases hb : B.val i j <;> simpa [hb] using h)
  right_inv bw := Subtype.ext (list_eq_of_pairwise_biwordRel_of_count_eq
    (boolMatrixBiword_pairwise _) bw.property.right fun ⟨i, j⟩ => by
      rw [boolMatrixBiword_count, (nodup_of_pairwise_biwordRel_false bw.property.right).count]
      simp)

/-- **Dual RSK bijection** between `m × n` Boolean matrices of Hamming weight `N` and conjugate
pairs `(P, Q) ∈ FinSSYT λ' n × FinSSYT λ m` (`|λ| = N`). -/
def dualRskMatrixEquiv (m n N : ℕ) :
    { B : Matrix (Fin m) (Fin n) Bool //
        (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N } ≃
      Σ lam : { lam : YoungDiagram // lam.card = N },
        FinSSYT lam.val.transpose n × FinSSYT lam.val m :=
  (boolMatrixBiwordEquiv m n N).trans (dualBiwordToSSYTEquiv m n N)

/-- Content weights of the dual RSK tableaux equal the Boolean column and row Hamming weights. -/
theorem dualRskMatrixEquiv_weights {m n N : ℕ}
    (B : { B : Matrix (Fin m) (Fin n) Bool //
        (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N }) :
    let ⟨_, (P, Q)⟩ := dualRskMatrixEquiv m n N B
    (∀ j : Fin n, finSSYTCount P.val j =
      (Finset.univ.filter fun i : Fin m => B.val i j = true).card) ∧
    (∀ i : Fin m, finSSYTCount Q.val i =
      (Finset.univ.filter fun j : Fin n => B.val i j = true).card) := by
  have hspec := foldRsk_spec false (boolMatrixBiword B.val) (boolMatrixBiword_pairwise B.val)
  rw [show dualRskMatrixEquiv m n N B =
      dualBiwordToSSYTEquiv m n N (boolMatrixBiwordEquiv m n N B) from rfl,
    dualBiwordToSSYTEquiv_apply]
  dsimp only [boolMatrixBiwordEquiv, Equiv.coe_fn_mk]
  exact ⟨fun j => (rowsToConjSSYT_count _ _ _ j).trans ((hspec.countP j).trans (by
      rw [boolMatrixBiword, matrixBiword_map_snd_count, Finset.card_filter]
      rfl)),
    fun i => (rowsToSSYT_count _ _ _ i).trans ((hspec.countQ i).trans (by
      rw [boolMatrixBiword, matrixBiword_map_fst_count, Finset.card_filter]
      rfl))⟩

private def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if σ i = j then 1 else 0

private theorem permMatrix_rowSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, permMatrix σ i j = 1 := by
  simp [permMatrix]

private theorem permMatrix_colSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, permMatrix σ i j = 1 := by
  simp [permMatrix, ← Equiv.eq_symm_apply]

private theorem permMatrix_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ).transpose = permMatrix σ⁻¹ := by
  ext i j
  simp [permMatrix, Equiv.eq_symm_apply, eq_comm]

private theorem unit_sum_vec_spec {n : ℕ} (v : Fin n → ℕ) (hv : ∑ k : Fin n, v k = 1) :
    ∃ k₀, (∀ k, v k = if k = k₀ then 1 else 0) ∧
      (List.finRange n).find? (fun k => decide (v k = 1)) = some k₀ := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : Fin n, v k ≠ 0)
  have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
  have := Finset.add_sum_erase Finset.univ v (Finset.mem_univ k₀)
  have hval : ∀ k, v k = if k = k₀ then 1 else 0 := fun k => by
    split_ifs with hk
    · exact hk ▸ by omega
    · exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ Finset.univ.erase k₀, v j = 0)) k
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  refine ⟨k₀, hval, ?_⟩
  cases h : (List.finRange n).find? (fun k => decide (v k = 1)) with
  | none => simpa [hval k₀] using List.find?_eq_none.mp h k₀ (List.mem_finRange _)
  | some k' =>
    have hs : v k' = 1 := by simpa using List.find?_some h
    exact congrArg some (by_contra fun hne => by simp [hval k', hne] at hs)

private theorem unit_sum_vec_find_eq {n : ℕ} {v : Fin n → ℕ} (hv : ∑ k : Fin n, v k = 1)
    {k₀ : Fin n} (hk : v k₀ = 1) (d : Fin n) :
    ((List.finRange n).find? fun k => decide (v k = 1)).getD d = k₀ := by
  obtain ⟨k₁, hval, hfind⟩ := unit_sum_vec_spec v hv
  have heq : k₀ = k₁ := by_contra fun hne => by simp [hval k₀, hne] at hk
  simp [hfind, heq]

private theorem unit_sum_vec_at_find {n : ℕ} {v : Fin n → ℕ} (hv : ∑ k : Fin n, v k = 1)
    (d : Fin n) : v (((List.finRange n).find? fun k => decide (v k = 1)).getD d) = 1 := by
  obtain ⟨k₁, hval, hfind⟩ := unit_sum_vec_spec v hv
  simp [hfind, hval k₁]

private def permToContingencyEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      { A : Matrix (Fin n) (Fin n) ℕ //
          (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
          (∀ j : Fin n, ∑ i : Fin n, A i j = 1) } where
  toFun σ := ⟨permMatrix σ, permMatrix_rowSum σ, permMatrix_colSum σ⟩
  invFun A :=
    ⟨fun i => ((List.finRange n).find? fun j => decide (A.val i j = 1)).getD i,
     fun j => ((List.finRange n).find? fun i => decide (A.val i j = 1)).getD j,
     fun i =>
       unit_sum_vec_find_eq (A.property.right _) (unit_sum_vec_at_find (A.property.left i) i) _,
     fun j =>
       unit_sum_vec_find_eq (A.property.left _) (unit_sum_vec_at_find (A.property.right j) j) _⟩
  left_inv σ := Equiv.ext fun i =>
    unit_sum_vec_find_eq (permMatrix_rowSum σ i) (by simp [permMatrix]) i
  right_inv A := Subtype.ext (funext fun i => funext fun j => by
    obtain ⟨j₀, hj₀, hfj⟩ := unit_sum_vec_spec (A.val i) (A.property.left i)
    simp only [permMatrix, Equiv.coe_fn_mk, hfj, Option.getD_some, hj₀ j]
    simp [eq_comm])

private theorem ssytOneWeight_toSYT_mem {n : ℕ} (lam : { lam : YoungDiagram // lam.card = n })
    (T : FinSSYT lam.val n) (hwt : finSSYTCount T.val = fun _ => 1) :
    (fun c => Fin.cast lam.property.symm (T.val c)) ∈ sytFinset lam.val := by
  rw [sytFinset, Finset.mem_filter]
  have hT := (mem_finSSYTFinset_iff _).mp T.property
  have hsurj : Function.Surjective T.val := fun k => by
    have hc1 : (Finset.univ.filter fun c : YoungBox lam.val => T.val c = k).card = 1 :=
      congrFun hwt k
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (hc1.symm ▸ Nat.zero_lt_one)
    exact ⟨c, (Finset.mem_filter.mp hc).right⟩
  have hbij : Function.Bijective T.val :=
    (Fintype.bijective_iff_surjective_and_card T.val).mpr ⟨hsurj, by simp [YoungBox, lam.property]⟩
  refine ⟨Finset.mem_univ _, (finCongr lam.property.symm).bijective.comp hbij,
    fun a b hrow hcol => Fin.lt_def.mpr (lt_of_le_of_ne (hT.left a b hrow (le_of_lt hcol))
      fun h => ne_of_lt hcol
        (congrArg (fun c : YoungBox lam.val => c.val.snd) (hbij.injective (Fin.ext h)))),
    hT.right⟩

private theorem syt_toFinSSYT_wt {n : ℕ} (lam : { lam : YoungDiagram // lam.card = n })
    (T : SYT lam.val) :
    finSSYTCount (fun c => Fin.cast lam.property (T.val c)) = fun _ => 1 := by
  have hT := (Finset.mem_filter.mp T.property).right
  refine funext fun a => ?_
  obtain ⟨c₀, hc₀⟩ := hT.left.surjective (Fin.cast lam.property.symm a)
  refine Finset.card_eq_one.mpr ⟨c₀, Finset.ext fun c => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => hT.left.injective (hc₀ ▸ Fin.ext (by simpa using congrArg Fin.val h)),
    fun h => h ▸ Fin.ext (by simpa using congrArg Fin.val hc₀)⟩

private def ssytOneWeightEquivSYT {n : ℕ} (lam : { lam : YoungDiagram // lam.card = n }) :
    { T : FinSSYT lam.val n // finSSYTCount T.val = fun _ => 1 } ≃ SYT lam.val where
  toFun T := ⟨fun c => Fin.cast lam.property.symm (T.val.val c),
    ssytOneWeight_toSYT_mem lam T.val T.property⟩
  invFun T :=
    have hT := (Finset.mem_filter.mp T.property).right
    ⟨⟨fun c => Fin.cast lam.property (T.val c),
      (mem_finSSYTFinset_iff _).mpr
        ⟨fun a b hrow hcol => (eq_or_lt_of_le hcol).elim
            (fun h => by rw [Subtype.ext (Prod.ext hrow h)])
            (fun h => le_of_lt (hT.right.left a b hrow h)),
         hT.right.right⟩⟩,
      syt_toFinSSYT_wt lam T⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Subtype.ext (funext fun _ => Fin.ext rfl))
  right_inv := fun ⟨_, _⟩ => Subtype.ext (funext fun _ => Fin.ext rfl)

private def sigmaSSYTOneWeightToSYT {m n : ℕ} :
    m = n →
    (Σ lam : { lam : YoungDiagram // lam.card = m },
        { P : FinSSYT lam.val n // finSSYTCount P.val = fun _ => 1 } ×
        { Q : FinSSYT lam.val n // finSSYTCount Q.val = fun _ => 1 }) ≃
      Σ lam : { lam : YoungDiagram // lam.card = n }, SYT lam.val × SYT lam.val
  | rfl => Equiv.sigmaCongrRight fun lam =>
      Equiv.prodCongr (ssytOneWeightEquivSYT lam) (ssytOneWeightEquivSYT lam)

/-- **Robinson–Schensted permutation bijection** between `Equiv.Perm (Fin n)` and same-shape pairs
of standard Young tableaux. -/
def rskPermEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      Σ lam : { lam : YoungDiagram // lam.card = n }, SYT lam.val × SYT lam.val :=
  (permToContingencyEquiv n).trans
    ((rskContingencyEquiv (fun _ : Fin n => 1) (fun _ : Fin n => 1)).trans
      (sigmaSSYTOneWeightToSYT (by simp)))

/-! ### 2. Knuth–Viennot transpose symmetry, involutions, Frobenius–Young, and Cauchy identities -/

private theorem sigma_finSSYTPair_ext {N m n : ℕ}
    {lam₁ lam₂ : { lam : YoungDiagram // lam.card = N }} (hlam : lam₁ = lam₂)
    {P₁ : FinSSYT lam₁.val n} {Q₁ : FinSSYT lam₁.val m}
    {P₂ : FinSSYT lam₂.val n} {Q₂ : FinSSYT lam₂.val m}
    (hP : ∀ c : YoungBox lam₁.val, P₁.val c = P₂.val ⟨c.val, hlam ▸ c.prop⟩)
    (hQ : ∀ c : YoungBox lam₁.val, Q₁.val c = Q₂.val ⟨c.val, hlam ▸ c.prop⟩) :
    (⟨lam₁, (P₁, Q₁)⟩ : Σ lam : { lam : YoungDiagram // lam.card = N },
        FinSSYT lam.val n × FinSSYT lam.val m) = ⟨lam₂, (P₂, Q₂)⟩ := by
  subst hlam
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (funext hP)) (Subtype.ext (funext hQ))))

/-- **Knuth–Viennot transpose symmetry:** transposing `A` swaps `P` and `Q`. -/
theorem rskMatrixEquiv_transpose {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∑ i : Fin m, ∑ j : Fin n, A i j = N) :
    rskMatrixEquiv n m N ⟨A.transpose, by
        simp only [Matrix.transpose_apply]; rw [Finset.sum_comm]; exact hA⟩ =
      ⟨(rskMatrixEquiv m n N ⟨A, hA⟩).fst, (rskMatrixEquiv m n N ⟨A, hA⟩).snd.swap⟩ := by
  have hfold := foldRsk_transpose (matrixBiword A) (matrixBiword A.transpose)
    (matrixBiword_pairwise A) (matrixBiword_pairwise A.transpose)
    (fun i j => by rw [matrixBiword_count, Matrix.transpose_apply, matrixBiword_count])
  change biwordToSSYTEquiv n m N (matrixBiwordEquiv n m N ⟨A.transpose, _⟩) =
    ⟨(biwordToSSYTEquiv m n N (matrixBiwordEquiv m n N ⟨A, hA⟩)).fst,
      (biwordToSSYTEquiv m n N (matrixBiwordEquiv m n N ⟨A, hA⟩)).snd.swap⟩
  rw [biwordToSSYTEquiv_apply, biwordToSSYTEquiv_apply]
  dsimp only [matrixBiwordEquiv, Equiv.coe_fn_mk]
  have hP_eq : (foldRsk true (matrixBiword A.transpose)).fst =
      (foldRsk true (matrixBiword A)).snd := congrArg Prod.fst hfold
  have hQ_eq : (foldRsk true (matrixBiword A.transpose)).snd =
      (foldRsk true (matrixBiword A)).fst := congrArg Prod.snd hfold
  have hspecA := foldRsk_spec true (matrixBiword A) (matrixBiword_pairwise A)
  have hspecAT := foldRsk_spec true (matrixBiword A.transpose) (matrixBiword_pairwise A.transpose)
  refine sigma_finSSYTPair_ext
    (Subtype.ext (rowsToYoungDiagram_eq hspecAT.validP
      ((congrArg (List.map List.length) hP_eq).trans
        (hspecA.shape.trans (rowsToYoungDiagram_rowLens _ hspecA.validP).symm))))
    (fun _ => by simp only [rowsToSSYT, hP_eq]) (fun _ => by simp only [rowsToSSYT, hQ_eq])

private theorem matrixBiword_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    matrixBiword (permMatrix σ) = (List.finRange n).map fun i => (i, σ i) := by
  refine list_eq_of_pairwise_biwordRel_of_count_eq (matrixBiword_pairwise _)
    (List.pairwise_map.mpr ((List.pairwise_lt_finRange n).imp fun h => Or.inl h)) fun ⟨i, j⟩ => ?_
  have hnd : ((List.finRange n).map fun i => (i, σ i)).Nodup :=
    (List.nodup_finRange n).map fun _ _ h => (Prod.ext_iff.mp h).left
  rw [matrixBiword_count, permMatrix, hnd.count]
  simp [List.mem_map, Prod.ext_iff]

private def sytPairToSSYT {n : ℕ} :
    (Σ lam : { lam : YoungDiagram // lam.card = n }, SYT lam.val × SYT lam.val) →
      Σ lam : { lam : YoungDiagram // lam.card = n }, FinSSYT lam.val n × FinSSYT lam.val n
  | ⟨lam, (P, Q)⟩ =>
    ⟨lam, ((ssytOneWeightEquivSYT lam).symm P).val, ((ssytOneWeightEquivSYT lam).symm Q).val⟩

private theorem sytPairToSSYT_injective {n : ℕ} : Function.Injective (@sytPairToSSYT n) := by
  rintro ⟨l₁, P₁, Q₁⟩ ⟨l₂, P₂, Q₂⟩ h
  cases congrArg Sigma.fst h
  obtain ⟨hP, hQ⟩ := Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h).right)
  exact Sigma.ext rfl (heq_of_eq (Prod.ext
    ((ssytOneWeightEquivSYT l₁).symm.injective (Subtype.ext hP))
    ((ssytOneWeightEquivSYT l₁).symm.injective (Subtype.ext hQ))))

private theorem sytPairToSSYT_rskPermEquiv {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    sytPairToSSYT (rskPermEquiv n τ) =
      rskMatrixEquiv n n n ⟨permMatrix τ, by simp [permMatrix_rowSum]⟩ := by
  have hgen : ∀ (m : ℕ) (hm : m = n) (hsum : ∑ i : Fin n, ∑ j : Fin n, permMatrix τ i j = m)
      (x : Σ lam : { lam : YoungDiagram // lam.card = m },
        { P : FinSSYT lam.val n // finSSYTCount P.val = fun _ => 1 } ×
        { Q : FinSSYT lam.val n // finSSYTCount Q.val = fun _ => 1 }),
      (⟨x.fst, (x.snd.fst.val, x.snd.snd.val)⟩ :
        Σ lam : { lam : YoungDiagram // lam.card = m }, FinSSYT lam.val n × FinSSYT lam.val n) =
        rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩ →
      sytPairToSSYT (sigmaSSYTOneWeightToSYT hm x) =
        rskMatrixEquiv n n n ⟨permMatrix τ, by simp [permMatrix_rowSum]⟩ := by
    rintro m rfl _ ⟨lam, ⟨P, Q⟩⟩ hy
    change sytPairToSSYT ⟨lam, (ssytOneWeightEquivSYT lam P, ssytOneWeightEquivSYT lam Q)⟩ = _
    simpa only [sytPairToSSYT, Equiv.symm_apply_apply] using hy
  exact hgen _ (by simp) (Finset.sum_congr rfl fun i _ => permMatrix_rowSum τ i) _
    (rskContingencyEquiv_eq_rskMatrixEquiv (fun _ => 1) (fun _ => 1) (permToContingencyEquiv n τ))

private theorem rskPermEquiv_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rskPermEquiv n σ⁻¹ = ⟨(rskPermEquiv n σ).fst, (rskPermEquiv n σ).snd.swap⟩ := by
  apply sytPairToSSYT_injective
  have hsum : ∑ i : Fin n, ∑ j : Fin n, permMatrix σ i j = n := by simp [permMatrix_rowSum]
  have htr : rskMatrixEquiv n n n ⟨permMatrix σ⁻¹, by simp [permMatrix_rowSum]⟩ =
      ⟨(rskMatrixEquiv n n n ⟨permMatrix σ, hsum⟩).fst,
        (rskMatrixEquiv n n n ⟨permMatrix σ, hsum⟩).snd.swap⟩ := by
    convert rskMatrixEquiv_transpose (permMatrix σ) hsum using 2
    exact Subtype.ext (permMatrix_transpose σ).symm
  rw [sytPairToSSYT_rskPermEquiv, htr, ← sytPairToSSYT_rskPermEquiv]
  rfl

/-- Cell-for-cell foldl pin, inversion symmetry, and involution characterization for `rskPermEquiv`.
-/
theorem rskPermEquiv_eq_foldl_and_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    let pq := ((List.finRange n).map fun i => (i, σ i)).foldl
      (fun (acc : List (List (Fin n)) × List (List (Fin n))) p =>
        rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])
    let ⟨lam, (P, Q)⟩ := rskPermEquiv n σ
    lam.val.rowLens = pq.fst.map List.length ∧
    (∀ c : YoungBox lam.val,
      some (Fin.cast lam.property (P.val c)) =
        (pq.fst[c.val.fst]?).bind (fun row => row[c.val.snd]?) ∧
      some (Fin.cast lam.property (Q.val c)) =
        (pq.snd[c.val.fst]?).bind (fun row => row[c.val.snd]?)) ∧
    rskPermEquiv n σ⁻¹ = ⟨lam, (Q, P)⟩ ∧
    (σ * σ = 1 ↔ P = Q) := by
  dsimp only
  have hsum : ∑ i : Fin n, ∑ j : Fin n, permMatrix σ i j = n := by simp [permMatrix_rowSum]
  have hfold := rskMatrixEquiv_eq_foldl_insert ⟨permMatrix σ, hsum⟩
  rw [matrixBiword_permMatrix σ, ← sytPairToSSYT_rskPermEquiv σ] at hfold
  have hinv_eq := rskPermEquiv_inv σ
  rcases h1 : rskPermEquiv n σ with ⟨lam, P, Q⟩
  rw [h1] at hfold hinv_eq
  refine ⟨hfold.left, hfold.right, hinv_eq, ?_⟩
  have hmul_iff : σ * σ = 1 ↔ σ⁻¹ = σ :=
    ⟨inv_eq_of_mul_eq_one_right, fun h => (congrArg (· * σ) h.symm).trans (inv_mul_cancel σ)⟩
  rw [hmul_iff, ← (rskPermEquiv n).injective.eq_iff, hinv_eq, h1]
  exact ⟨fun h => (Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h).right)).left.symm,
    fun h => Sigma.ext rfl (heq_of_eq (Prod.ext h.symm h))⟩

/-- **Frobenius–Young degree-square identity** and **involution enumeration identity**. -/
theorem frobenius_young_and_involution_card (n : ℕ) :
    (∑ lam : { lam : YoungDiagram // lam.card = n }, (sytFinset lam.val).card ^ 2 = n.factorial) ∧
    (∑ lam : { lam : YoungDiagram // lam.card = n }, (sytFinset lam.val).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ * σ = 1).card) := by
  constructor
  · have hcard := Fintype.card_congr (rskPermEquiv n)
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_sigma] at hcard
    rw [hcard]
    exact Finset.sum_congr rfl fun lam _ => by rw [Fintype.card_prod, Fintype.card_coe, sq]
  · let e : (Σ lam : { lam : YoungDiagram // lam.card = n }, SYT lam.val) ≃
        { σ : Equiv.Perm (Fin n) // σ * σ = 1 } :=
      { toFun := fun ⟨lam, P⟩ => ⟨(rskPermEquiv n).symm ⟨lam, (P, P)⟩, by
          have hp := rskPermEquiv_eq_foldl_and_inv ((rskPermEquiv n).symm ⟨lam, (P, P)⟩)
          rw [(rskPermEquiv n).apply_symm_apply] at hp
          exact hp.right.right.right.mpr rfl⟩
        invFun := fun ⟨σ, _⟩ => ⟨(rskPermEquiv n σ).fst, (rskPermEquiv n σ).snd.fst⟩
        left_inv := fun ⟨_, _⟩ => by
          dsimp only
          rw [(rskPermEquiv n).apply_symm_apply]
        right_inv := fun ⟨σ, hσ⟩ => Subtype.ext (by
          have hp := rskPermEquiv_eq_foldl_and_inv σ
          rcases hres : rskPermEquiv n σ with ⟨lam, P, Q⟩
          rw [hres] at hp
          have heq := hp.right.right.right.mp hσ
          exact (rskPermEquiv n).injective (by
            rw [(rskPermEquiv n).apply_symm_apply, hres]
            exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl heq)))) }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_sigma, Fintype.card_subtype] at hcard
    simpa only [Fintype.card_coe] using hcard

private theorem rename_schurPoly_mul {R : Type u} [CommRing R] (m n : ℕ)
    (lam₁ lam₂ : YoungDiagram) :
    MvPolynomial.rename Sum.inl (schurPoly R n lam₁) *
      MvPolynomial.rename Sum.inr (schurPoly R m lam₂) =
    ∑ p : FinSSYT lam₁ n × FinSSYT lam₂ m,
      (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          finSSYTCount p.fst.val j) *
        ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          finSSYTCount p.snd.val i := by
  rw [schurPoly_eq_sum_monomial, schurPoly_eq_sum_monomial, map_sum, map_sum,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨_, _⟩ _ => ?_
  rw [MvPolynomial.monomial_equivFunOnFinite_eq_prod,
    MvPolynomial.monomial_equivFunOnFinite_eq_prod, map_prod, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun _ _ => by rw [map_pow, MvPolynomial.rename_X]

private theorem sum_schur_eq_sum_equiv {R : Type u} [CommRing R] {α : Type*} [Fintype α]
    (m n d : ℕ) (fShape : YoungDiagram → YoungDiagram)
    (e : α ≃ Σ lam : { lam : YoungDiagram // lam.card = d },
      FinSSYT (fShape lam.val) n × FinSSYT lam.val m)
    (wCol : α → Fin n → ℕ) (wRow : α → Fin m → ℕ)
    (hwt : ∀ a : α,
      let ⟨_, (P, Q)⟩ := e a
      (∀ j : Fin n, finSSYTCount P.val j = wCol a j) ∧
      (∀ i : Fin m, finSSYTCount Q.val i = wRow a i)) :
    ∑ lam : { lam : YoungDiagram // lam.card = d },
        MvPolynomial.rename Sum.inl (schurPoly R n (fShape lam.val)) *
          MvPolynomial.rename Sum.inr (schurPoly R m lam.val) =
      ∑ a : α,
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^ wCol a j) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^ wRow a i) := by
  let g (x : Σ lam : { lam : YoungDiagram // lam.card = d },
      FinSSYT (fShape lam.val) n × FinSSYT lam.val m) : MvPolynomial (Fin n ⊕ Fin m) R :=
    (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
        finSSYTCount x.snd.fst.val j) *
      ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
        finSSYTCount x.snd.snd.val i
  have h1 : (∑ lam : { lam : YoungDiagram // lam.card = d },
      MvPolynomial.rename Sum.inl (schurPoly R n (fShape lam.val)) *
        MvPolynomial.rename Sum.inr (schurPoly R m lam.val)) = ∑ x, g x := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun lam _ => rename_schurPoly_mul m n (fShape lam.val) lam.val
  rw [h1]
  refine (Fintype.sum_equiv e _ g fun a => ?_).symm
  have hw := hwt a
  rcases hres : e a with ⟨_, P, Q⟩
  rw [hres] at hw
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by rw [hw.left j]
  · exact Finset.prod_congr rfl fun i _ => by rw [hw.right i]

/-- **Cauchy Schur identity** in degree `N` over every commutative ring `R`. -/
theorem cauchy_schur_identity (R : Type u) [CommRing R] (m n N : ℕ) :
    ∑ lam : { lam : YoungDiagram // lam.card = N },
        MvPolynomial.rename Sum.inl (schurPoly R n lam.val) *
          MvPolynomial.rename Sum.inr (schurPoly R m lam.val) =
      ∑ A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N },
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (∑ i : Fin m, A.val i j)) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (∑ j : Fin n, A.val i j)) :=
  sum_schur_eq_sum_equiv m n N id (rskMatrixEquiv m n N)
    (fun A j => ∑ i : Fin m, A.val i j) (fun A i => ∑ j : Fin n, A.val i j)
    fun A => rskMatrixEquiv_weights A

private theorem prod_bool_matrix_fiber {M : Type*} [CommMonoid M] {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ]
    (e : ι × κ ≃ σ) (P : σ → Prop) [DecidablePred P] (v : ι → M) :
    ∏ i : ι, v i ^ (Finset.univ.filter fun k : κ => P (e (i, k))).card =
      ∏ p ∈ Finset.univ.filter (fun s : σ => P s), v (e.symm p).fst := by
  rw [Finset.prod_filter, ← Fintype.prod_equiv e (fun p : ι × κ => if P (e p) then v p.fst else 1)
    (fun s => if P s then v (e.symm s).fst else 1) (fun _ => by simp), Fintype.prod_prod_type]
  simp [← Finset.prod_filter]

private theorem sum_bool_matrix_eq_prod_one_add (R : Type u) [CommRing R] (m n : ℕ) :
    ∑ d ∈ Finset.range (m * n + 1),
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool //
          (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = d },
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun i : Fin m => B.val i j = true).card) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun j : Fin n => B.val i j = true).card) =
      ∏ i : Fin m, ∏ j : Fin n,
        (1 + (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr i)) := by
  let wt (B : Matrix (Fin m) (Fin n) Bool) : ℕ :=
    (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card
  let term (B : Matrix (Fin m) (Fin n) Bool) : MvPolynomial (Fin n ⊕ Fin m) R :=
    (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
        (Finset.univ.filter fun i : Fin m => B i j = true).card) *
      ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
        (Finset.univ.filter fun j : Fin n => B i j = true).card
  have hsum_all : (∑ d ∈ Finset.range (m * n + 1),
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool // wt B = d }, term B.val) =
      ∑ B : Matrix (Fin m) (Fin n) Bool, term B := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (t := Finset.range (m * n + 1)) fun B _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [wt, Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ
          (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true)))]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_subtype _ (fun _ => by simp) term).symm
  change (∑ d ∈ Finset.range (m * n + 1),
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool // wt B = d }, term B.val) = _
  rw [hsum_all, ← Fintype.prod_prod_type', Finset.prod_congr rfl fun _ _ => add_comm _ _,
    Finset.prod_add, Finset.powerset_univ]
  let eMat : Matrix (Fin m) (Fin n) Bool ≃ Finset (Fin m × Fin n) :=
    { toFun := fun B => Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true
      invFun := fun S i j => decide ((i, j) ∈ S)
      left_inv := fun _ => funext fun _ => funext fun _ => by simp
      right_inv := fun _ => Finset.ext fun ⟨_, _⟩ => by simp }
  refine Fintype.sum_equiv eMat _ _ fun B => ?_
  simp only [eMat, term, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
  congr 1
  · exact prod_bool_matrix_fiber (Equiv.prodComm (Fin n) (Fin m))
      (fun p : Fin m × Fin n => B p.fst p.snd = true)
      (fun j => (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R))
  · exact prod_bool_matrix_fiber (Equiv.refl (Fin m × Fin n))
      (fun p : Fin m × Fin n => B p.fst p.snd = true)
      (fun i => (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R))

/-- **Dual Cauchy Schur identity** (both degree-`N` and full product `∏ (1 + X_j Y_i)`) over every
commutative ring `R`. -/
theorem dual_cauchy_schur_identity (R : Type u) [CommRing R] (m n N : ℕ) :
    (∑ lam : { lam : YoungDiagram // lam.card = N },
        MvPolynomial.rename Sum.inl (schurPoly R n lam.val.transpose) *
          MvPolynomial.rename Sum.inr (schurPoly R m lam.val) =
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool //
          (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N },
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun i : Fin m => B.val i j = true).card) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun j : Fin n => B.val i j = true).card)) ∧
    (∑ d ∈ Finset.range (m * n + 1), ∑ lam : { lam : YoungDiagram // lam.card = d },
        MvPolynomial.rename Sum.inl (schurPoly R n lam.val.transpose) *
          MvPolynomial.rename Sum.inr (schurPoly R m lam.val) =
      ∏ i : Fin m, ∏ j : Fin n,
        (1 + (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr i))) := by
  have hdeg (d : ℕ) := sum_schur_eq_sum_equiv (R := R) m n d YoungDiagram.transpose
    (dualRskMatrixEquiv m n d)
    (fun B j => (Finset.univ.filter fun i : Fin m => B.val i j = true).card)
    (fun B i => (Finset.univ.filter fun j : Fin n => B.val i j = true).card)
    fun B => dualRskMatrixEquiv_weights B
  refine ⟨hdeg N, ?_⟩
  rw [Finset.sum_congr rfl fun d _ => hdeg d]
  exact sum_bool_matrix_eq_prod_one_add R m n

end Cslib.Combinatorics.RSK
