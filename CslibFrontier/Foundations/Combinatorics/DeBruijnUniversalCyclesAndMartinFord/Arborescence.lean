/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Basic
public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Arborescence
public import Mathlib.Data.Matrix.Mul

import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Internal
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# De Bruijn Digraph Regularity, Adjacency Power Law, and Spanning In-Arborescence Count

Proves `k`-regularity (`deBruijnDigraph_regular`), the adjacency power law `A ^ (n - 1) = J`
(`deBruijnDigraph_arcMatrix_pow`), the public bridge `deBruijnInArbEquivMultidigraph` to
`Cslib.Multidigraph.IsInArborescence`, and the exact spanning in-arborescence count
`k ^ (k ^ (n - 1) - n)` (`deBruijnDigraph_inArbCount`, `deBruijnDigraph_natCard_isInArborescence`)
via the directed matrix-tree theorem and exact rational determinant algebra.

## Main definitions

* `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnInArbEquivMultidigraph`: canonical
  equivalence between `DeBruijnInArborescence D r` and
  `Cslib.Multidigraph.IsInArborescence D.tail D.head r`.

## Main results

* `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_regular`: `k`-regularity of
  `deBruijnDigraph k n`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_arcMatrix_pow`: adjacency power
  law `arcMatrix ^ (n - 1) = J`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_inArbCount`: spanning
  in-arborescence count `k ^ (k ^ (n - 1) - n)` for all `1 ≤ k, 1 ≤ n`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_natCard_isInArborescence`: direct
  `Cslib.Multidigraph.IsInArborescence` cardinality transport via `deBruijnInArbEquivMultidigraph`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.DeBruijnUniversalCycles

open scoped BigOperators
open Internal

/-! ### Regularity and adjacency power law `A ^ (n - 1) = J` -/

/-- Every vertex of `deBruijnDigraph k n` has out-degree `k` and in-degree `k`. -/
theorem deBruijnDigraph_regular (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) :
    wordOutDeg (deBruijnDigraph k n hk hn) v = k ∧
      wordInDeg (deBruijnDigraph k n hk hn) v = k :=
  ⟨deBruijn_outDeg_eq k n hk hn v, deBruijn_inDeg_eq k n hk hn v⟩

private theorem deBruijn_adj_entry_of_two_le (k n : ℕ) (hk : 1 ≤ k) (hn2 : 2 ≤ n)
    (u v : Fin (k ^ (n - 1))) :
    Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk (by omega)).tail
        (deBruijnDigraph k n hk (by omega)).head ℤ u v =
      if ∀ j : Fin (n - 2),
          (finWordBaseEquiv k (n - 1) hk).symm u ⟨j.val + 1, by omega⟩ =
            (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val, by omega⟩
      then 1 else 0 := by
  have hn : 1 ≤ n := by omega
  rw [Cslib.Multidigraph.arcMatrix_apply]
  set D := deBruijnDigraph k n hk hn
  set V := (finWordBaseEquiv k (n - 1) hk).symm v
  split_ifs with hmatch
  · let e₀ : Fin (k ^ n) := deBruijnAppendArc k n hn u (V ⟨n - 2, by omega⟩)
    have hfilt : (Finset.univ.filter fun e => D.tail e = u ∧ D.head e = v) = {e₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hh⟩
        have hlast : (finWordBaseEquiv k n hk).symm e ⟨n - 1, by omega⟩ = V ⟨n - 2, by omega⟩ := by
          have h := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hh) ⟨n - 2, by omega⟩
          rw [wordOf_head] at h
          exact (congrArg _ (Fin.ext (by dsimp only; omega))).trans h
        rw [← deBruijn_appendArc_eq_of_tail k n hk hn e, ht, hlast]
      · rintro rfl
        refine ⟨deBruijn_tail_appendArc k n hk hn u _,
          (finWordBaseEquiv k (n - 1) hk).symm.injective (funext fun j => ?_)⟩
        rw [wordOf_head, deBruijn_word_appendArc]
        have hj_lt := j.is_lt
        split_ifs with hj
        · dsimp only at hj
          exact hmatch ⟨j.val, by omega⟩
        · dsimp only at hj
          exact congrArg V (Fin.ext (by dsimp only; omega))
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt : (Finset.univ.filter fun e => D.tail e = u ∧ D.head e = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ ⟨ht, hh⟩
      apply hmatch
      intro j
      have h1 := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm ht) ⟨j.val + 1, by omega⟩
      have h2 := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hh) ⟨j.val, by omega⟩
      rw [wordOf_tail] at h1
      rw [wordOf_head] at h2
      exact h1.symm.trans h2
    rw [hfilt, Finset.card_empty, Nat.cast_zero]

private theorem deBruijn_adj_pow_entry (k n : ℕ) (hk : 1 ≤ k) (hn2 : 2 ≤ n) :
    ∀ (t : ℕ) (_ht : t ≤ n - 1) (u v : Fin (k ^ (n - 1))),
      (Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk (by omega)).tail
          (deBruijnDigraph k n hk (by omega)).head ℤ ^ t) u v =
        if ∀ j : Fin (n - 1 - t),
            (finWordBaseEquiv k (n - 1) hk).symm u ⟨j.val + t, by omega⟩ =
              (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val, by omega⟩
        then 1 else 0
  | 0, _, u, v => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs with huv hmatch hmatch
    · rfl
    · exact absurd (fun j => huv ▸ rfl) hmatch
    · exact absurd ((finWordBaseEquiv k (n - 1) hk).symm.injective
        (funext fun j => hmatch ⟨j.val, by omega⟩)) huv
    · rfl
  | t + 1, ht, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    set U := (finWordBaseEquiv k (n - 1) hk).symm u
    set V := (finWordBaseEquiv k (n - 1) hk).symm v
    set P : Fin (k ^ (n - 1)) → Prop := fun w =>
      (∀ j : Fin (n - 1 - t),
        U ⟨j.val + t, by omega⟩ = (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val, by omega⟩) ∧
      (∀ j : Fin (n - 2),
        (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val + 1, by omega⟩ = V ⟨j.val, by omega⟩)
    have hsum :
        (∑ w : Fin (k ^ (n - 1)),
            (Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk (by omega)).tail
                (deBruijnDigraph k n hk (by omega)).head ℤ ^ t) u w *
              Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk (by omega)).tail
                (deBruijnDigraph k n hk (by omega)).head ℤ w v) =
          ∑ w : Fin (k ^ (n - 1)), if P w then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [deBruijn_adj_pow_entry k n hk hn2 t (by omega) u w,
        deBruijn_adj_entry_of_two_le k n hk hn2 w v]
      dsimp only [P, U, V]
      split_ifs <;> simp_all
    rw [hsum]
    split_ifs with hmatch
    · let w₀ : Fin (k ^ (n - 1)) :=
        (deBruijnDigraph k n hk (by omega)).tail (deBruijnPrependArc k n (by omega)
          (U ⟨t, by omega⟩) v)
      have hw₀_word : ∀ i : Fin (n - 1),
          (finWordBaseEquiv k (n - 1) hk).symm w₀ i =
            if hi : i.val = 0 then U ⟨t, by omega⟩ else V ⟨i.val - 1, by omega⟩ := fun i => by
        rw [wordOf_tail, deBruijn_word_prependArc]
      rw [Finset.sum_eq_single w₀]
      · refine ite_eq_left ⟨fun j => ?_, fun j => ?_⟩
        · rw [hw₀_word]
          have hj_lt := j.is_lt
          split_ifs with hj
          · dsimp only at hj
            exact congrArg U (Fin.ext (by dsimp only; omega))
          · dsimp only at hj
            have hm := hmatch ⟨j.val - 1, by omega⟩
            simpa only [show j.val - 1 + (t + 1) = j.val + t by omega] using hm
        · rw [hw₀_word]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      · intro w _ hwne
        refine ite_eq_right fun ⟨h1, h2⟩ => hwne ?_
        apply (finWordBaseEquiv k (n - 1) hk).symm.injective
        funext i
        rw [hw₀_word]
        have hi_lt := i.is_lt
        split_ifs with hi
        · have h0 := (h1 ⟨0, by omega⟩).symm
          have hidx0 : (⟨0, by omega⟩ : Fin (n - 1)) = i := Fin.ext hi.symm
          have hidxt : (⟨0 + t, by omega⟩ : Fin (n - 1)) = ⟨t, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx0, hidxt] at h0
        · have h := h2 ⟨i.val - 1, by omega⟩
          have hidxi : (⟨i.val - 1 + 1, by omega⟩ : Fin (n - 1)) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [hidxi] at h
      · intro habs; exact absurd (Finset.mem_univ w₀) habs
    · refine Finset.sum_eq_zero fun w _ => ite_eq_right fun ⟨h1, h2⟩ => hmatch fun j => ?_
      have ha : U ⟨j.val + (t + 1), by omega⟩ =
          (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val + 1, by omega⟩ := by
        simpa only [show j.val + 1 + t = j.val + (t + 1) by omega] using h1 ⟨j.val + 1, by omega⟩
      exact ha.trans (h2 ⟨j.val, by omega⟩)

/-- Adjacency power law `A ^ (n - 1) = J` for `deBruijnDigraph k n` (`1 ≤ k, 1 ≤ n`). -/
theorem deBruijnDigraph_arcMatrix_pow (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk hn).tail
        (deBruijnDigraph k n hk hn).head ℤ ^ (n - 1) =
      Matrix.of fun _ _ => 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    ext u v
    simp only [Nat.sub_self, pow_zero, Matrix.one_apply, Matrix.of_apply]
    have huv : u = v := Fin.ext (by
      have hu := u.is_lt; have hv := v.is_lt
      simp only [Nat.sub_self, pow_zero] at hu hv
      omega)
    simp only [huv, ↓reduceIte]
  · have hn2 : 2 ≤ n := by omega
    ext u v
    rw [deBruijn_adj_pow_entry k n hk hn2 (n - 1) le_rfl u v, Matrix.of_apply]
    exact ite_eq_left fun j => Fin.elim0 (j.cast (Nat.sub_self (n - 1)))

/-! ### Arborescence bridge and exact spanning in-arborescence count -/

/-- Canonical equivalence bridging `DeBruijnInArborescence D r` to
`Cslib.Multidigraph.IsInArborescence D.tail D.head r`. -/
def deBruijnInArbEquivMultidigraph {n m : ℕ} (D : FinWordDigraph n m) (r : Fin n) :
    DeBruijnInArborescence D r ≃
      { f : {v : Fin n // v ≠ r} → Fin m // Cslib.Multidigraph.IsInArborescence D.tail D.head r f }
    where
  toFun T :=
    ⟨T.arc,
      (Cslib.Multidigraph.isInArborescence_iff_exists_iterate (p := wordArbParent D r T.arc)
        (fun v => by simp only [wordArbParent, v.property, ↓reduceDIte])).mpr
        ⟨T.tail_eq, fun v => ⟨n, T.converges v⟩⟩⟩
  invFun f :=
    have hiff :=
      (Cslib.Multidigraph.isInArborescence_iff_exists_iterate (p := wordArbParent D r f.val)
        (fun v => by simp only [wordArbParent, v.property, ↓reduceDIte])).mp f.property
    ⟨f.val, hiff.left, fun v => by
      have habs : Cslib.FunctionalGraph.absorb (wordArbParent D r f.val) (· = r) =
          wordArbParent D r f.val := funext fun x => by
        by_cases hx : x = r <;> simp [Cslib.FunctionalGraph.absorb, wordArbParent, hx]
      simpa only [habs, Fintype.card_fin] using
        (Cslib.FunctionalGraph.absorb_iterate_card_eq_iff (wordArbParent D r f.val) (· = r) v).mpr
          (hiff.right v)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_deBruijnInArb_eq_det {n m : ℕ} (D : FinWordDigraph n m) (r : Fin n) :
    (Fintype.card (DeBruijnInArborescence D r) : ℤ) =
      ((Cslib.Multidigraph.arcMatrix D.tail D.head ℤ).laplacian.submatrix
        (Subtype.val : {v : Fin n // v ≠ r} → Fin n) Subtype.val).det := by
  rw [Cslib.Multidigraph.det_laplacian_arcMatrix_submatrix_eq_natCard_isInArborescence,
    ← Nat.card_congr (deBruijnInArbEquivMultidigraph D r), Nat.card_eq_fintype_card]

private theorem det_one_sub_of_nilpotent {N : ℕ} {C : Matrix (Fin N) (Fin N) ℚ} {m : ℕ}
    (hC : C ^ m = 0) : (1 - C).det = 1 := by
  let XCp : Matrix (Fin N) (Fin N) (Polynomial ℚ) :=
    (Polynomial.X : Polynomial ℚ) • (Polynomial.C.mapMatrix C)
  let M : Matrix (Fin N) (Fin N) (Polynomial ℚ) := 1 - XCp
  let M' : Matrix (Fin N) (Fin N) (Polynomial ℚ) := ∑ r ∈ Finset.range m, XCp ^ r
  have hnil : XCp ^ m = 0 := by
    rw [smul_pow, ← RingHom.map_pow, hC, map_zero, smul_zero]
  have hmul : M * M' = 1 := by
    have htele : M * M' = ∑ r ∈ Finset.range m, (XCp ^ r - XCp ^ (r + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sub_mul, one_mul, pow_succ']
    rw [htele, Finset.sum_range_sub' (fun r => XCp ^ r) m, pow_zero, hnil, sub_zero]
  have hunit : IsUnit M.det := isUnit_iff_exists_inv.mpr
    ⟨M'.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  have hCeq : M.det = Polynomial.C (M.det.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hunit)
  have heval : ∀ q : ℚ, Polynomial.eval q M.det = (1 - q • C).det := fun q => by
    have hmap := RingHom.map_det (Polynomial.evalRingHom q) M
    have hMq : (Polynomial.evalRingHom q).mapMatrix M = 1 - q • C := by
      ext i j
      by_cases hij : i = j
      · simp [M, XCp, hij]
        ring
      · simp [M, XCp, hij]
        ring
    rwa [hMq] at hmap
  have h0 : M.det.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, heval 0, zero_smul, sub_zero, Matrix.det_one]
  have h1 := heval 1
  rw [one_smul] at h1
  rw [← h1, hCeq, h0, Polynomial.eval_C]

private theorem det_one_add_smul_allOnes {N : ℕ} (a : ℚ) :
    ((1 : Matrix (Fin N) (Fin N) ℚ) + a • Matrix.of fun _ _ => (1 : ℚ)).det =
      1 + (N : ℚ) * a := by
  have hmat : (1 : Matrix (Fin N) (Fin N) ℚ) + a • Matrix.of (fun _ _ => (1 : ℚ)) =
      (1 : Matrix (Fin N) (Fin N) ℚ) +
        Matrix.replicateCol Unit (fun _ : Fin N => a) *
          Matrix.replicateRow Unit (fun _ : Fin N => (1 : ℚ)) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmat, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

private theorem det_add_allOnes_eq_sq_mul_submatrix {N : ℕ} (L : Matrix (Fin N) (Fin N) ℚ)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, L i j = 0)
    (hcol : ∀ j : Fin N, ∑ i : Fin N, L i j = 0) (r : Fin N) :
    (L + Matrix.of fun _ _ => (1 : ℚ)).det =
      ((N : ℚ) ^ 2) *
        (L.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val).det := by
  have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos r).ne'
  let J : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun _ _ => 1
  let M1 : Matrix (Fin N) (Fin N) ℚ := (L + J).updateRow r (fun _ => (N : ℚ))
  have hdet1 : (L + J).det = M1.det := by
    have h := Matrix.det_updateRow_sum (L + J) r (fun _ => (1 : ℚ))
    have hsum : (∑ k : Fin N, (L + J) k) = fun _ => (N : ℚ) := funext fun j => by
      rw [Finset.sum_apply j Finset.univ (fun k => (L + J) k)]
      simp [J, Finset.sum_add_distrib, hcol j]
    simpa only [one_smul, hsum] using h.symm
  let M2 : Matrix (Fin N) (Fin N) ℚ :=
    M1.updateCol r (fun i => if i = r then (N : ℚ) ^ 2 else (N : ℚ))
  have hdet2 : M1.det = M2.det := by
    have h := Matrix.det_updateCol_sum M1 r (fun _ => (1 : ℚ))
    have hsum : (fun i => ∑ k : Fin N, M1 i k) =
        fun i => if i = r then (N : ℚ) ^ 2 else (N : ℚ) := funext fun i => by
      by_cases hi : i = r
      · subst hi; simp [M1, sq]
      · simp [M1, J, hi, Finset.sum_add_distrib, hrow i]
    simpa only [one_smul, hsum] using h.symm
  let e : Unit ⊕ {v : Fin N // v ≠ r} ≃ Fin N :=
    { toFun := Sum.elim (fun _ => r) Subtype.val
      invFun := fun i => if h : i = r then Sum.inl () else Sum.inr ⟨i, h⟩
      left_inv := fun x => by cases x with
        | inl _ => simp
        | inr v => simp [v.property]
      right_inv := fun i => by by_cases h : i = r <;> simp [h] }
  let A : Matrix Unit Unit ℚ := Matrix.of fun _ _ => (N : ℚ) ^ 2
  let B : Matrix Unit {v : Fin N // v ≠ r} ℚ := Matrix.of fun _ _ => (N : ℚ)
  let C : Matrix {v : Fin N // v ≠ r} Unit ℚ := Matrix.of fun _ _ => (N : ℚ)
  let D : Matrix {v : Fin N // v ≠ r} {v : Fin N // v ≠ r} ℚ :=
    L.submatrix Subtype.val Subtype.val + Matrix.of fun _ _ => (1 : ℚ)
  have hblk : M2.submatrix e e = Matrix.fromBlocks A B C D := by
    ext x y
    rcases x with _ | x <;> rcases y with _ | y
    · simp [e, A, M2]
    · simp [e, B, M2, M1, y.property]
    · simp [e, C, M2, x.property]
    · simp [e, D, M2, M1, J, x.property, y.property]
  let Ainv : Matrix Unit Unit ℚ := Matrix.of fun _ _ => ((N : ℚ) ^ 2)⁻¹
  let : Invertible A :=
    ⟨Ainv, by ext _ _; simp [A, Ainv, Matrix.mul_apply, pow_ne_zero 2 hNne],
      by ext _ _; simp [A, Ainv, Matrix.mul_apply, pow_ne_zero 2 hNne]⟩
  have hschur : D - C * ⅟A * B = L.submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [D, C, B, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_unique]
    change L i.val j.val + 1 - (N : ℚ) * ((N : ℚ) ^ 2)⁻¹ * (N : ℚ) = L i.val j.val
    field_simp [hNne]
    ring
  rw [hdet1, hdet2, ← Matrix.det_submatrix_equiv_self e M2, hblk,
    Matrix.det_fromBlocks₁₁ A B C D, hschur]
  simp [A]

private theorem sum_filter_pair_eq_card_filter {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f g : α → β) (u : β) :
    (∑ v : β, ((Finset.univ : Finset α).filter fun e => f e = u ∧ g e = v).card) =
      ((Finset.univ : Finset α).filter fun e => f e = u).card := by
  simpa only [Finset.filter_filter, Finset.mem_univ, and_true] using
    Finset.sum_card_fiberwise_eq_card_filter
      ((Finset.univ : Finset α).filter fun e => f e = u) Finset.univ g

private theorem deBruijn_arcMatrix_row_col_sum (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    let A : Matrix (Fin (k ^ (n - 1))) (Fin (k ^ (n - 1))) ℚ :=
      (Int.castRingHom ℚ).mapMatrix
        (Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk hn).tail
          (deBruijnDigraph k n hk hn).head ℤ)
    (∀ u, ∑ v, A u v = (k : ℚ)) ∧ (∀ v, ∑ u, A u v = (k : ℚ)) := by
  set D := deBruijnDigraph k n hk hn
  refine ⟨fun u => ?_, fun v => ?_⟩
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Cslib.Multidigraph.arcMatrix_apply,
      eq_intCast, Int.cast_natCast, ← Nat.cast_sum, sum_filter_pair_eq_card_filter]
    exact congrArg Nat.cast (deBruijn_outDeg_eq k n hk hn u)
  · have hcard : (∑ u, (Finset.univ.filter fun e => D.tail e = u ∧ D.head e = v).card) = k :=
      (Finset.sum_congr rfl fun u _ => congrArg Finset.card (by ext e; simp [and_comm])).trans
        ((sum_filter_pair_eq_card_filter D.head D.tail v).trans (deBruijn_inDeg_eq k n hk hn v))
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Cslib.Multidigraph.arcMatrix_apply,
      eq_intCast, Int.cast_natCast, ← Nat.cast_sum, hcard]

private theorem mapMatrix_laplacian_submatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (r : Fin N) :
    (Int.castRingHom ℚ).mapMatrix
        (M.laplacian.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val) =
      (((Int.castRingHom ℚ).mapMatrix M).laplacian).submatrix Subtype.val Subtype.val := by
  ext i j
  by_cases hij : i.val = j.val
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.laplacian_apply, hij, ↓reduceIte, map_sub, map_sum]
  · simp [Matrix.laplacian_apply, hij]

/-- **Spanning In-Arborescence Count `k ^ (k ^ (n - 1) - n)` of `deBruijnDigraph` (`1 ≤ k, n`).** -/
theorem deBruijnDigraph_inArbCount (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (r : Fin (k ^ (n - 1))) :
    Fintype.card (DeBruijnInArborescence (deBruijnDigraph k n hk hn) r) =
      k ^ (k ^ (n - 1) - n) := by
  by_cases htriv : k = 1 ∨ n = 1
  · have hN1 : k ^ (n - 1) = 1 := by rcases htriv with rfl | rfl <;> simp
    have hempty : IsEmpty {v : Fin (k ^ (n - 1)) // v ≠ r} :=
      ⟨fun v => v.property (Fin.ext (by have := v.val.is_lt; have := r.is_lt; omega))⟩
    have hcard : Fintype.card (DeBruijnInArborescence (deBruijnDigraph k n hk hn) r) = 1 :=
      Nat.cast_injective (R := ℤ)
        (by rw [card_deBruijnInArb_eq_det, Matrix.det_isEmpty, Nat.cast_one])
    rw [hcard, hN1]
    rcases htriv with rfl | rfl <;> simp
  have hk2 : 2 ≤ k := by omega
  have hn2 : 2 ≤ n := by omega
  let D := deBruijnDigraph k n hk hn
  let N := k ^ (n - 1)
  have hNn : n ≤ N := deBruijn_n_le_pow k n hk2
  have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let A : Matrix (Fin N) (Fin N) ℚ :=
    (Int.castRingHom ℚ).mapMatrix (Cslib.Multidigraph.arcMatrix D.tail D.head ℤ)
  let J : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun _ _ => 1
  let P : Matrix (Fin N) (Fin N) ℚ := (N : ℚ)⁻¹ • J
  have hA_row : ∀ u : Fin N, ∑ v, A u v = (k : ℚ) := (deBruijn_arcMatrix_row_col_sum k n hk hn).1
  have hA_col : ∀ v : Fin N, ∑ u, A u v = (k : ℚ) := (deBruijn_arcMatrix_row_col_sum k n hk hn).2
  let L : Matrix (Fin N) (Fin N) ℚ := A.laplacian
  have hL_eq : L = (k : ℚ) • 1 - A := by
    ext u v
    simp [L, Matrix.laplacian_apply, hA_row u, Matrix.one_apply]
  have hJJ : J * J = (N : ℚ) • J := by
    ext u v
    simp [J, Matrix.mul_apply]
  have hPP : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul]
    rw [show (N : ℚ)⁻¹ * ((N : ℚ)⁻¹ * (N : ℚ)) = (N : ℚ)⁻¹ by field_simp [hNne]]
  have hAP : A * P = (k : ℚ) • P := by
    ext u v
    simp only [P, J, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      ← Finset.sum_mul, hA_row u]
  have hPA : P * A = (k : ℚ) • P := by
    ext u v
    simp only [P, J, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      ← Finset.mul_sum, hA_col v, mul_comm]
  have hApow : A ^ (n - 1) = J := by
    rw [← RingHom.map_pow, deBruijnDigraph_arcMatrix_pow k n hk hn]
    ext u v
    simp [J]
  let B : Matrix (Fin N) (Fin N) ℚ := (1 - P) * A
  have hBnil : B ^ (n - 1) = 0 := by
    have hcomm : Commute (1 - P) A := by
      change (1 - P) * A = A * (1 - P)
      rw [sub_mul, one_mul, mul_sub, mul_one, hAP, hPA]
    have hidem : IsIdempotentElem (1 - P) := by
      change (1 - P) * (1 - P) = 1 - P
      rw [sub_mul, one_mul, mul_sub, mul_one, hPP]
      abel
    rw [hcomm.mul_pow, show n - 1 = (n - 2) + 1 by omega, hidem.pow_succ_eq,
      show (n - 2) + 1 = n - 1 by omega, hApow, sub_mul, one_mul]
    simp only [P, Matrix.smul_mul, hJJ, smul_smul, inv_mul_cancel₀ hNne, one_smul, sub_self]
  have hdet_kB : ((k : ℚ) • 1 - B).det = (k : ℚ) ^ N := by
    rw [show (k : ℚ) • 1 - B = (k : ℚ) • (1 - (k : ℚ)⁻¹ • B) by
        simp [smul_sub, smul_smul, mul_inv_cancel₀ hkne], Matrix.det_smul, Fintype.card_fin,
      det_one_sub_of_nilpotent (m := n - 1) (by simp [smul_pow, hBnil]), mul_one]
  have hfactor : L + J = ((k : ℚ) • 1 - B) *
      (1 + (((N : ℚ) - (k : ℚ)) / ((k : ℚ) * (N : ℚ))) • J) := by
    have hBP : B * P = 0 := by
      rw [Matrix.mul_assoc, hAP, Matrix.mul_smul, sub_mul, one_mul, hPP, sub_self, smul_zero]
    have hBJ : B * J = 0 := by
      simpa [P, smul_smul, mul_inv_cancel₀ hNne] using congrArg (fun M => (N : ℚ) • M) hBP
    have hBeq : B = A - ((k : ℚ) / (N : ℚ)) • J := by
      simp [B, sub_mul, hPA, P, smul_smul, div_eq_mul_inv]
    rw [mul_add, mul_one, Matrix.mul_smul, sub_mul, hBJ, sub_zero, Matrix.smul_mul, one_mul,
      smul_smul, hBeq, hL_eq]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, J, smul_eq_mul, mul_one]
    field_simp [hkne, hNne]
    ring
  have hsub_det : (L.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val).det =
      (k : ℚ) ^ (N - n) := by
    have hsq := det_add_allOnes_eq_sq_mul_submatrix L
      (fun u => by simp [hL_eq, Finset.sum_sub_distrib, Matrix.one_apply, hA_row u])
      (fun v => by simp [hL_eq, Finset.sum_sub_distrib, Matrix.one_apply, hA_col v]) r
    rw [hfactor, Matrix.det_mul, hdet_kB, det_one_add_smul_allOnes] at hsq
    have hpow : (k : ℚ) ^ N = (N : ℚ) * (k : ℚ) * (k : ℚ) ^ (N - n) := by
      rw [show (N : ℚ) = (k : ℚ) ^ (n - 1) by simp [N], ← pow_succ, ← pow_add]
      exact congrArg ((k : ℚ) ^ ·) (by omega)
    refine (mul_left_cancel₀ (pow_ne_zero 2 hNne) ?_).symm
    rw [← hsq, hpow]
    field_simp [hkne, hNne]
    ring
  refine Nat.cast_injective (R := ℚ) ?_
  have hQ := congrArg (Int.castRingHom ℚ) (card_deBruijnInArb_eq_det D r)
  rw [RingHom.map_det, mapMatrix_laplacian_submatrix, hsub_det] at hQ
  simpa only [eq_intCast, Int.cast_natCast, Nat.cast_pow] using hQ

/-- Direct `Cslib.Multidigraph.IsInArborescence` cardinality transport of
`deBruijnDigraph_inArbCount` via `deBruijnInArbEquivMultidigraph`. -/
theorem deBruijnDigraph_natCard_isInArborescence (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (r : Fin (k ^ (n - 1))) :
    Nat.card
        { f : {v : Fin (k ^ (n - 1)) // v ≠ r} → Fin (k ^ n) //
            Cslib.Multidigraph.IsInArborescence
              (deBruijnDigraph k n hk hn).tail (deBruijnDigraph k n hk hn).head r f } =
      k ^ (k ^ (n - 1) - n) := by
  rw [← Nat.card_congr (deBruijnInArbEquivMultidigraph (deBruijnDigraph k n hk hn) r),
    Nat.card_eq_fintype_card]
  exact deBruijnDigraph_inArbCount k n hk hn r

end Cslib.Combinatorics.DeBruijnUniversalCycles
