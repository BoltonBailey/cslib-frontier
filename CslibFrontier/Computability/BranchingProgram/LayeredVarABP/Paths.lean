/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Path-sum semantics, degree homogeneity, and layer reversal for `LayeredVarABP`

Establishes the source-to-sink path-sum characterization (`Path`, `evalAt_eq_sum_paths`,
`eval_eq_sum_paths`), degree homogeneity (`isHomogeneous_eval`, `totalDegree_eval_le`), and layer
reversal (`reverse`) with its width, vertex-count, edge-count, and evaluation invariances proved
directly by path reversal.
-/

public section

namespace Cslib.BranchingPrograms.LayeredVarABP

universe u v

variable {σ : Type u}

/-! ### Path-sum characterization, homogeneity, and total degree -/

/-- A source-to-sink path of vertices choosing one vertex from each layer `0, …, A.length`. -/
abbrev Path (A : LayeredVarABP σ) : Type :=
  (k : Fin (A.length + 1)) → Fin (A.layerSize k)

private def extPath (A : LayeredVarABP σ) {j : ℕ} (hj : j ≤ A.length)
    (p : (i : Fin j) → Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hj)⟩))
    (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) :
    (i : Fin (j + 1)) →
      Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hj)⟩) :=
  Fin.lastCases v p

private def splitPrefixEquiv (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length) :
    (_ : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩)) ×
      ((i : Fin j) →
        Fin (A.layerSize
          ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hj))⟩)) ≃
    ((i : Fin (j + 1)) →
      Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hj)⟩)) where
  toFun q := Fin.lastCases q.1 q.2
  invFun p := ⟨p (Fin.last j), fun i => p i.castSucc⟩
  left_inv q := by
    rcases q with ⟨_, p⟩
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  right_inv p := funext fun i =>
    Fin.lastCases (by simp only [Fin.lastCases_last])
      (fun _ => by simp only [Fin.lastCases_castSucc]) i

private theorem prefixVecAt_eq_sum_paths {S : Type v} [CommSemiring S] (w : σ → S)
    (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      A.prefixVecAt w j hj v =
        ∑ p : (i : Fin j) →
            Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hj)⟩),
          ∏ k : Fin j,
            Option.elim
              (A.edgeLabel ⟨k.val, Nat.lt_of_lt_of_le k.isLt hj⟩ (p k) (extPath A hj p v k.succ))
              0 w
  | 0, _, _ => by
      simp only [prefixVecAt_zero, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
        Finset.prod_empty]
  | j + 1, hj, v => by
      symm
      refine (Fintype.sum_equiv (splitPrefixEquiv A hj).symm _
        (fun q => (∏ k : Fin j, Option.elim
          (A.edgeLabel ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hj)⟩ (q.2 k)
            (extPath A (Nat.le_of_succ_le hj) q.2 q.1 k.succ)) 0 w) *
          Option.elim (A.edgeLabel ⟨j, hj⟩ q.1 v) 0 w) fun p => ?_).trans ?_
      · rw [Fin.prod_univ_castSucc]
        dsimp only [splitPrefixEquiv, Equiv.symm, Equiv.coe_fn_mk]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) ?_
        · congr 1
          refine edgeLabel_congr A rfl rfl ?_
          have h1 : (extPath A hj p v k.castSucc.succ).val = (p k.succ).val := by
            rw [← Fin.castSucc_succ]
            simp only [extPath, Fin.lastCases_castSucc]
          rw [h1]
          exact Fin.lastCases (motive := fun x =>
              (p x).val = (extPath A (Nat.le_of_succ_le hj) (fun i => p i.castSucc)
                (p (Fin.last j)) x).val)
            (by simp only [extPath, Fin.lastCases_last])
            (fun _ => by simp only [extPath, Fin.lastCases_castSucc]) k.succ
        · congr 1
          refine edgeLabel_congr A (Fin.ext (by simp only [Fin.val_last])) rfl ?_
          simp only [Fin.succ_last, extPath, Fin.lastCases_last]
      · rw [Fintype.sum_sigma, prefixVecAt_succ]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only
        rw [← Finset.sum_mul, prefixVecAt_eq_sum_paths w A j (Nat.le_of_succ_le hj) u]

/-- Path-sum characterization of `evalAt`: the sum over all source-to-sink vertex paths of the
product of edge weights along the path. -/
theorem evalAt_eq_sum_paths {S : Type v} [CommSemiring S] (w : σ → S) (A : LayeredVarABP σ) :
    A.evalAt w =
      ∑ p : A.Path,
        ∏ k : Fin A.length, Option.elim (A.edgeLabel k (p k.castSucc) (p k.succ)) 0 w := by
  rw [evalAt_eq_prefixVecAt, prefixVecAt_eq_sum_paths]
  let e : ((i : Fin A.length) → Fin (A.layerSize ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ≃ A.Path :=
    { toFun := fun p => extPath A le_rfl p A.sink
      invFun := fun p i => p i.castSucc
      left_inv := fun p => funext fun i => by simp only [extPath, Fin.lastCases_castSucc]
      right_inv := fun p => funext fun i =>
        Fin.lastCases (by
          simp only [extPath, Fin.lastCases_last]
          exact (A.eq_sink _).symm)
          (fun _ => by simp only [extPath, Fin.lastCases_castSucc]) i }
  refine Fintype.sum_equiv e _ _ fun p => Finset.prod_congr rfl fun k _ => ?_
  simp only [e, Equiv.coe_fn_mk, extPath, Fin.lastCases_castSucc]

/-- Path-sum characterization of `eval` in `MvPolynomial σ R`. -/
theorem eval_eq_sum_paths {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    A.eval (R := R) =
      ∑ p : A.Path,
        ∏ k : Fin A.length,
          Option.elim (A.edgeLabel k (p k.castSucc) (p k.succ)) 0 MvPolynomial.X := by
  rw [eval_eq_evalAt]
  exact A.evalAt_eq_sum_paths MvPolynomial.X

private theorem isHomogeneous_prefixVecAt {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      (A.prefixVecAt (MvPolynomial.X (R := R)) j hj v).IsHomogeneous j
  | 0, _, _ => by
      rw [prefixVecAt_zero]
      exact MvPolynomial.isHomogeneous_one σ R
  | j + 1, hj, v => by
      rw [prefixVecAt_succ]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ => ?_
      cases A.edgeLabel ⟨j, hj⟩ u v with
      | none =>
          simp only [Option.elim, mul_zero]
          exact MvPolynomial.isHomogeneous_zero σ R (j + 1)
      | some x =>
          exact (isHomogeneous_prefixVecAt A j (Nat.le_of_succ_le hj) u).mul
            (MvPolynomial.isHomogeneous_X R x)

/-- Every `LayeredVarABP` computes a homogeneous polynomial of degree `A.length`. -/
theorem isHomogeneous_eval {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    (A.eval (R := R)).IsHomogeneous A.length := by
  rw [eval_eq_evalAt, evalAt_eq_prefixVecAt]
  exact A.isHomogeneous_prefixVecAt A.length le_rfl A.sink

/-- The total degree of `A.eval` is at most `A.length`. -/
theorem totalDegree_eval_le {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    (A.eval (R := R)).totalDegree ≤ A.length :=
  (A.isHomogeneous_eval (R := R)).totalDegree_le

/-! ### Layer reversal -/

/-- Layer reversal of `A`: reverses the order of layers and direction of every edge. -/
@[expose]
def reverse (A : LayeredVarABP σ) : LayeredVarABP σ where
  length := A.length
  layerSize k := A.layerSize ⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  sourceUnit := A.sinkUnit
  sinkUnit := by simpa only [Nat.sub_self] using A.sourceUnit
  edgeLabel k u v :=
    A.edgeLabel ⟨A.length - (k.val + 1), by
      have := k.isLt
      omega⟩ v
      (u.cast (congrArg A.layerSize (Fin.ext (by
        have := k.isLt
        dsimp only
        omega))))

@[simp]
theorem length_reverse (A : LayeredVarABP σ) : A.reverse.length = A.length := rfl

@[simp]
theorem layerSize_reverse (A : LayeredVarABP σ) (k : Fin (A.length + 1)) :
    A.reverse.layerSize k = A.layerSize ⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ :=
  rfl

/-- Layer reversal preserves `width`. -/
@[simp]
theorem width_reverse (A : LayeredVarABP σ) : A.reverse.width = A.width := by
  apply Nat.le_antisymm
  · exact (width_le_iff _).mpr fun k =>
      A.layerSize_le_width ⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  · refine (width_le_iff _).mpr fun k => ?_
    have hk : (⟨A.length - (A.length - k.val), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ :
        Fin (A.length + 1)) = k := Fin.ext (Nat.sub_sub_self (Nat.le_of_lt_succ k.isLt))
    simpa only [reverse, hk] using A.reverse.layerSize_le_width
      (⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (A.reverse.length + 1))

/-- Layer reversal preserves `vertexCount`. -/
@[simp]
theorem vertexCount_reverse (A : LayeredVarABP σ) : A.reverse.vertexCount = A.vertexCount := by
  simp only [vertexCount_eq, reverse]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun k => congrArg A.layerSize <| Fin.ext (by
    have := k.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega)

/-- Layer reversal preserves `edgeCount`. -/
@[simp]
theorem edgeCount_reverse (A : LayeredVarABP σ) : A.reverse.edgeCount = A.edgeCount := by
  simp only [edgeCount_eq]
  change (∑ k : Fin A.length, ∑ u, ∑ v, if (A.reverse.edgeLabel k u v).isSome then 1 else 0) = _
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  rw [Finset.sum_comm]
  have hk := k.isLt
  refine Fintype.sum_equiv (finCongr (congrArg A.layerSize (Fin.ext (by
    simp only [Fin.revPerm_apply, Fin.val_rev])))) _ _ fun v =>
    Fintype.sum_equiv (finCongr (congrArg A.layerSize (Fin.ext (by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega)))) _ _ fun u => ?_
  dsimp only [reverse, Fin.revPerm_apply, finCongr_apply]
  congr 2

private def revPathEquiv (A : LayeredVarABP σ) :
    ((k : Fin (A.length + 1)) →
      Fin (A.layerSize ⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)) ≃ A.Path where
  toFun p j := (p (Fin.rev j)).cast (congrArg A.layerSize (Fin.ext (by
    have := j.isLt
    dsimp only
    rw [Fin.val_rev]
    omega)))
  invFun q k := (q (Fin.rev k)).cast (congrArg A.layerSize (Fin.ext (by
    have := k.isLt
    dsimp only
    rw [Fin.val_rev]
    omega)))
  left_inv p := funext fun k => Fin.ext (by
    dsimp only
    rw [Fin.val_cast, Fin.val_cast, Fin.rev_rev])
  right_inv q := funext fun j => Fin.ext (by
    dsimp only
    rw [Fin.val_cast, Fin.val_cast, Fin.rev_rev])

/-- Layer reversal preserves `evalAt` over every commutative semiring. -/
@[simp]
theorem evalAt_reverse {S : Type v} [CommSemiring S] (w : σ → S) (A : LayeredVarABP σ) :
    A.reverse.evalAt w = A.evalAt w := by
  rw [evalAt_eq_sum_paths, evalAt_eq_sum_paths]
  change (∑ p : (k : Fin (A.length + 1)) →
        Fin (A.layerSize ⟨A.length - k.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩),
      ∏ k : Fin A.length, Option.elim (A.reverse.edgeLabel k (p k.castSucc) (p k.succ)) 0 w) = _
  refine Fintype.sum_equiv (revPathEquiv A) _ _ fun p =>
    Fintype.prod_equiv Fin.revPerm _ _ fun k => congrArg (Option.elim · 0 w) ?_
  have hk := k.isLt
  have hval : ∀ {a b : Fin (A.length + 1)}, a = b → (p a).val = (p b).val := fun h => by
    subst h
    rfl
  refine edgeLabel_congr A (Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev])) ?_ ?_
  · exact (hval <| Fin.ext (by
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.revPerm_apply, Fin.val_succ]
      omega)).symm
  · exact (hval <| Fin.ext (by
      simp only [Fin.val_rev, Fin.val_succ, Fin.revPerm_apply, Fin.val_castSucc]
      omega)).symm

/-- Layer reversal preserves `eval` over every commutative semiring. -/
@[simp]
theorem eval_reverse {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) :
    A.reverse.eval (R := R) = A.eval (R := R) := by
  rw [eval_eq_evalAt, eval_eq_evalAt]
  exact A.evalAt_reverse MvPolynomial.X

end Cslib.BranchingPrograms.LayeredVarABP
