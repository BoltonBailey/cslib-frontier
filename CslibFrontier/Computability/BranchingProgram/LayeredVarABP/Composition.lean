/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Series composition (`concat`) and parallel sum (`add`) for `LayeredVarABP`

Provides series composition (`concat`, multiplying evaluations over every semiring) and parallel sum
for equal length `≥ 2` (`add`, adding evaluations over every semiring via the disjoint union
`Fin (A.layerSize k) ⊕ Fin (B.layerSize k)` on interior layers), with exact width, vertex-count,
edge-count, and evaluation laws.
-/

public section

namespace Cslib.BranchingPrograms.LayeredVarABP

universe u v

variable {σ : Type u}

private theorem sum_fin_eq_one {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 1) (f : Fin n → M) :
    (∑ x : Fin n, f x) = f ⟨0, hn.symm ▸ Nat.zero_lt_one⟩ := by
  subst hn
  exact Fin.sum_univ_one f

/-! ### Series composition (`concat`) -/

/-- Series composition of `A` and `B`, identifying `A.sink` with `B.source`. -/
@[expose]
def concat (A B : LayeredVarABP σ) : LayeredVarABP σ where
  length := A.length + B.length
  layerSize k :=
    if h : k.val ≤ A.length then A.layerSize ⟨k.val, Nat.lt_succ_of_le h⟩
    else B.layerSize ⟨k.val - A.length, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_ge h)
      (Nat.lt_of_lt_of_eq k.isLt (Nat.add_assoc A.length B.length 1))⟩
  sourceUnit := dite_eq_left (Nat.zero_le A.length) |>.trans A.sourceUnit
  sinkUnit := by
    dsimp only
    split_ifs with h
    · have hB : B.length = 0 := by omega
      simpa only [hB, Nat.add_zero] using A.sinkUnit
    · simpa only [Nat.add_sub_cancel_left] using B.sinkUnit
  edgeLabel k u v :=
    if hk : k.val < A.length then
      A.edgeLabel ⟨k.val, hk⟩
        (u.cast (dite_eq_left (Nat.le_of_lt hk)))
        (v.cast (dite_eq_left (Nat.succ_le_of_lt hk)))
    else
      B.edgeLabel ⟨k.val - A.length, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.isLt⟩
        (u.cast (if hle : k.val ≤ A.length then
          (dite_eq_left hle).trans <|
            (congrArg A.layerSize (Fin.ext (Nat.le_antisymm hle (Nat.le_of_not_lt hk)))).trans <|
              A.sinkUnit.trans <| B.sourceUnit.symm.trans <|
                congrArg B.layerSize (Fin.ext (Nat.sub_eq_zero_of_le hle).symm)
          else dite_eq_right hle))
        (v.cast ((dite_eq_right
          (Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt hk)))).trans <|
          congrArg B.layerSize (Fin.ext (Nat.sub_add_comm (Nat.le_of_not_lt hk)))))

@[simp]
theorem length_concat (A B : LayeredVarABP σ) : (A.concat B).length = A.length + B.length := rfl

theorem layerSize_concat_of_le (A B : LayeredVarABP σ) (k : Fin (A.length + B.length + 1))
    (hk : k.val ≤ A.length) :
    (A.concat B).layerSize k = A.layerSize ⟨k.val, Nat.lt_succ_of_le hk⟩ :=
  dite_eq_left hk

theorem layerSize_concat_of_ge (A B : LayeredVarABP σ) (k : Fin (A.length + B.length + 1))
    (hk : A.length ≤ k.val) :
    (A.concat B).layerSize k = B.layerSize ⟨k.val - A.length, by
      have := k.isLt
      omega⟩ := by
  dsimp only [concat]
  split_ifs with hle
  · exact (congrArg A.layerSize (Fin.ext (Nat.le_antisymm hle hk))).trans <|
      A.sinkUnit.trans <| B.sourceUnit.symm.trans <|
        congrArg B.layerSize (Fin.ext (Nat.sub_eq_zero_of_le hle).symm)
  · rfl

/-- Width of a series composition equals `max A.width B.width`. -/
@[simp]
theorem width_concat (A B : LayeredVarABP σ) : (A.concat B).width = max A.width B.width := by
  apply Nat.le_antisymm
  · refine (width_le_iff _).mpr fun k => ?_
    by_cases hk : k.val ≤ A.length
    · rw [layerSize_concat_of_le A B k hk]
      exact (A.layerSize_le_width _).trans (le_max_left _ _)
    · rw [layerSize_concat_of_ge A B k (Nat.le_of_not_ge hk)]
      exact (B.layerSize_le_width _).trans (le_max_right _ _)
  · refine max_le ((width_le_iff _).mpr fun k => ?_) ((width_le_iff _).mpr fun k => ?_)
    · have hk := k.isLt
      have h := (A.concat B).layerSize_le_width
        (⟨k.val, by omega⟩ : Fin (A.length + B.length + 1))
      rwa [layerSize_concat_of_le A B ⟨k.val, by omega⟩ (Nat.le_of_lt_succ hk)] at h
    · have hk := k.isLt
      have h := (A.concat B).layerSize_le_width
        (⟨A.length + k.val, by omega⟩ : Fin (A.length + B.length + 1))
      rw [layerSize_concat_of_ge A B ⟨A.length + k.val, by omega⟩ (Nat.le_add_right _ _)] at h
      simpa only [Nat.add_sub_cancel_left] using h

/-- Vertex count of `A.concat B` identifies the single shared vertex `A.sink = B.source`. -/
theorem vertexCount_concat (A B : LayeredVarABP σ) :
    (A.concat B).vertexCount + 1 = A.vertexCount + B.vertexCount := by
  simp only [vertexCount_eq]
  change (∑ k : Fin (A.length + B.length + 1), (A.concat B).layerSize k) + 1 = _
  rw [(Fintype.sum_equiv (finCongr (Nat.add_right_comm A.length 1 B.length)) _
    (fun k => (A.concat B).layerSize k) fun _ => rfl).symm, Fin.sum_univ_add, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => layerSize_concat_of_le A B _ (Nat.le_of_lt_succ k.isLt)
  · rw [Fin.sum_univ_succ, add_comm]
    refine congrArg₂ (· + ·) B.sourceUnit.symm (Finset.sum_congr rfl fun k _ => ?_)
    exact (layerSize_concat_of_ge A B
      ((Fin.natAdd (A.length + 1) k).cast (Nat.add_right_comm A.length 1 B.length))
      (by
        simp only [Fin.val_cast, Fin.val_natAdd]
        omega)).trans (congrArg B.layerSize (Fin.ext (by
          simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
          omega)))

private theorem edgeLabel_concat_left (A B : LayeredVarABP σ) (k : Fin A.length)
    (u : Fin ((A.concat B).layerSize
      ⟨k.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩))
    (v : Fin ((A.concat B).layerSize
      ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩)) :
    (A.concat B).edgeLabel ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩ u v =
      A.edgeLabel k
        (u.cast (layerSize_concat_of_le A B
          ⟨k.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩
          (Nat.le_of_lt k.isLt)))
        (v.cast (layerSize_concat_of_le A B
          ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩
          k.isLt)) := by
  change (if hk : k.val < A.length then A.edgeLabel ⟨k.val, hk⟩ _ _ else _) = _
  rw [dite_eq_left_of_eq_true (eq_true k.isLt)]
  exact edgeLabel_congr A rfl rfl rfl

private theorem concat_right_layerSize (A B : LayeredVarABP σ) {t : ℕ} (ht : t ≤ B.length) :
    (A.concat B).layerSize
        ⟨A.length + t, Nat.lt_succ_of_le (Nat.add_le_add_left ht A.length)⟩ =
      B.layerSize ⟨t, Nat.lt_succ_of_le ht⟩ :=
  (layerSize_concat_of_ge A B _ (Nat.le_add_right A.length t)).trans
    (congrArg B.layerSize (Fin.ext (Nat.add_sub_cancel_left A.length t)))

private theorem edgeLabel_concat_right (A B : LayeredVarABP σ) (k : Fin B.length)
    (u : Fin ((A.concat B).layerSize
      ⟨A.length + k.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left k.isLt A.length)⟩))
    (v : Fin ((A.concat B).layerSize
      ⟨A.length + k.val + 1, Nat.succ_lt_succ (Nat.add_lt_add_left k.isLt A.length)⟩)) :
    (A.concat B).edgeLabel ⟨A.length + k.val, Nat.add_lt_add_left k.isLt A.length⟩ u v =
      B.edgeLabel k
        (u.cast (concat_right_layerSize A B (Nat.le_of_lt k.isLt)))
        (v.cast (concat_right_layerSize A B k.isLt)) := by
  change (if hk : A.length + k.val < A.length then _ else B.edgeLabel _ _ _) = _
  rw [dite_eq_right_of_eq_false (eq_false (Nat.not_lt_of_le (Nat.le_add_right _ _)))]
  exact edgeLabel_congr B (Fin.ext (Nat.add_sub_cancel_left A.length k.val)) rfl rfl

/-- Edge count of `A.concat B` equals `A.edgeCount + B.edgeCount`. -/
@[simp]
theorem edgeCount_concat (A B : LayeredVarABP σ) :
    (A.concat B).edgeCount = A.edgeCount + B.edgeCount := by
  simp only [edgeCount_eq]
  change (∑ k : Fin (A.length + B.length), ∑ u, ∑ v,
      if ((A.concat B).edgeLabel k u v).isSome then 1 else 0) = _
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · refine Fintype.sum_equiv (finCongr (layerSize_concat_of_le A B
        ⟨k.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩
        (Nat.le_of_lt k.isLt))) _ _ fun u =>
      Fintype.sum_equiv (finCongr (layerSize_concat_of_le A B
        ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩
        k.isLt)) _ _ fun v => ?_
    change (if ((A.concat B).edgeLabel ⟨k.val, _⟩ u v).isSome then 1 else 0) = _
    rw [edgeLabel_concat_left A B k u v, finCongr_apply, finCongr_apply]
  · refine Fintype.sum_equiv (finCongr (concat_right_layerSize A B (Nat.le_of_lt k.isLt)))
        _ _ fun u =>
      Fintype.sum_equiv (finCongr (concat_right_layerSize A B k.isLt)) _ _ fun v => ?_
    change (if ((A.concat B).edgeLabel ⟨A.length + k.val, _⟩ u v).isSome then 1 else 0) = _
    rw [edgeLabel_concat_right A B k u v, finCongr_apply, finCongr_apply]

private theorem prefixVecAt_concat_left {S : Type v} [Semiring S] (w : σ → S)
    (A B : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length)
      (v : Fin ((A.concat B).layerSize
        ⟨j, Nat.lt_succ_of_le (hj.trans (Nat.le_add_right A.length B.length))⟩)),
      (A.concat B).prefixVecAt w j (hj.trans (Nat.le_add_right A.length B.length)) v =
        A.prefixVecAt w j hj (v.cast (layerSize_concat_of_le A B ⟨j, by omega⟩ hj))
  | 0, _, _ => by
      rw [prefixVecAt_zero, prefixVecAt_zero]
  | j + 1, hj, v => by
      rw [prefixVecAt_succ w (A.concat B) (hj := hj.trans (Nat.le_add_right A.length B.length)) v,
        prefixVecAt_succ]
      refine Fintype.sum_equiv
        (finCongr (layerSize_concat_of_le A B ⟨j, by omega⟩ (Nat.le_of_succ_le hj))) _ _
        fun u => ?_
      rw [prefixVecAt_concat_left w A B j (Nat.le_of_succ_le hj) u,
        edgeLabel_concat_left A B ⟨j, hj⟩ u v, finCongr_apply]

private theorem prefixVecAt_concat_right {S : Type v} [Semiring S] (w : σ → S)
    (A B : LayeredVarABP σ) :
    ∀ (t : ℕ) (ht : t ≤ B.length)
      (v : Fin ((A.concat B).layerSize
        ⟨A.length + t, Nat.lt_succ_of_le (Nat.add_le_add_left ht A.length)⟩)),
      (A.concat B).prefixVecAt w (A.length + t) (Nat.add_le_add_left ht A.length) v =
        A.evalAt w * B.prefixVecAt w t ht (v.cast (concat_right_layerSize A B ht))
  | 0, _, v => by
      change (A.concat B).prefixVecAt w A.length _ v = _
      rw [prefixVecAt_concat_left w A B A.length le_rfl v]
      simp only [prefixVecAt_zero, mul_one, evalAt_eq_prefixVecAt, A.eq_sink]
  | t + 1, ht, v => by
      change (A.concat B).prefixVecAt w (A.length + t + 1) _ v = _
      rw [prefixVecAt_succ w (A.concat B) (j := A.length + t)
        (hj := Nat.add_le_add_left ht A.length) v, prefixVecAt_succ, Finset.mul_sum]
      refine Fintype.sum_equiv (finCongr (concat_right_layerSize A B (Nat.le_of_succ_le ht)))
        _ _ fun u => ?_
      rw [prefixVecAt_concat_right w A B t (Nat.le_of_succ_le ht) u, mul_assoc,
        edgeLabel_concat_right A B ⟨t, ht⟩ u v, finCongr_apply]

/-- Series composition multiplies evaluations over every semiring. -/
@[simp]
theorem evalAt_concat {S : Type v} [Semiring S] (w : σ → S) (A B : LayeredVarABP σ) :
    (A.concat B).evalAt w = A.evalAt w * B.evalAt w := by
  rw [evalAt_eq_prefixVecAt]
  exact (prefixVecAt_concat_right w A B B.length le_rfl (A.concat B).sink).trans <| by
    simp only [evalAt_eq_prefixVecAt, B.eq_sink]

/-- Series composition multiplies computed polynomials. -/
@[simp]
theorem eval_concat {R : Type v} [CommSemiring R] (A B : LayeredVarABP σ) :
    (A.concat B).eval (R := R) = A.eval (R := R) * B.eval (R := R) := by
  rw [eval_eq_evalAt, eval_eq_evalAt, eval_eq_evalAt]
  exact evalAt_concat MvPolynomial.X A B

/-! ### Parallel sum (`add`) for equal length `≥ 2` -/

/-- Parallel sum of two equal-length `LayeredVarABP`s of length at least `2` (sharing the source
and sink while taking the disjoint union of every interior layer). Note that `2 ≤ A.length` is
sharp: without parallel edges, a length-`1` ABP can only compute `0` or a single variable `X x`. -/
@[expose]
def add (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    LayeredVarABP σ where
  length := A.length
  layerSize k :=
    if k.val = 0 ∨ k.val = A.length then 1
    else A.layerSize k + B.layerSize (k.cast (congrArg (· + 1) hlen))
  sourceUnit := ite_eq_left (Or.inl rfl)
  sinkUnit := ite_eq_left (Or.inr rfl)
  edgeLabel k u v :=
    let kB : Fin B.length := k.cast hlen
    let subLt (i : Fin (A.length + 1)) (hne : ¬ (i.val = 0 ∨ i.val = A.length))
        (w : Fin (if i.val = 0 ∨ i.val = A.length then 1
          else A.layerSize i + B.layerSize (i.cast (congrArg (· + 1) hlen))))
        (hw : ¬ w.val < A.layerSize i) :
        w.val - A.layerSize i < B.layerSize (i.cast (congrArg (· + 1) hlen)) :=
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hw) (Nat.lt_of_lt_of_eq w.isLt (ite_eq_right hne))
    if h0 : k.val = 0 then
      if hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then
        A.edgeLabel k (A.source.cast (congrArg A.layerSize (Fin.ext h0.symm))) ⟨v.val, hv⟩
      else
        B.edgeLabel kB
          (B.source.cast (congrArg B.layerSize (Fin.ext (Fin.val_cast hlen k ▸ h0.symm))))
          ⟨v.val - A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩,
            subLt ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
              (not_or.mpr ⟨Nat.succ_ne_zero _, Nat.ne_of_lt
                (lt_of_eq_of_lt (congrArg (· + 1) h0)
                  (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2))⟩) v hv⟩
    else if hL : k.val + 1 = A.length then
      if hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then
        A.edgeLabel k ⟨u.val, hu⟩ (A.sink.cast (congrArg A.layerSize (Fin.ext hL.symm)))
      else
        B.edgeLabel kB
          ⟨u.val - A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩,
            subLt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
              (not_or.mpr ⟨h0, Nat.ne_of_lt k.isLt⟩) u hu⟩
          (B.sink.cast (congrArg B.layerSize (Fin.ext (hlen.symm.trans hL.symm))))
    else
      if hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then
        if hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then
          A.edgeLabel k ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else none
      else if hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then none
      else
        B.edgeLabel kB
          ⟨u.val - A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩,
            subLt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
              (not_or.mpr ⟨h0, Nat.ne_of_lt k.isLt⟩) u hu⟩
          ⟨v.val - A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩,
            subLt ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
              (not_or.mpr ⟨Nat.succ_ne_zero _, hL⟩) v hv⟩

@[simp]
theorem length_add (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).length = A.length := rfl

theorem layerSize_add_interior (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.length + 1)) (h0 : k.val ≠ 0) (hL : k.val ≠ A.length) :
    (A.add B hlen h2).layerSize k =
      A.layerSize k + B.layerSize (k.cast (congrArg (· + 1) hlen)) := by
  simp only [add, h0, hL, or_self, ite_false]

/-- Width of a parallel sum is at most `A.width + B.width`. -/
theorem width_add_le (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).width ≤ A.width + B.width := by
  refine (width_le_iff _).mpr fun k => ?_
  by_cases h : k.val = 0 ∨ k.val = A.length
  · simp only [add, h, ite_true]
    exact A.one_le_width.trans (Nat.le_add_right _ _)
  · push Not at h
    rw [layerSize_add_interior A B hlen h2 k h.1 h.2]
    exact Nat.add_le_add (A.layerSize_le_width k) (B.layerSize_le_width _)

private theorem sum_fin_add_two {m : ℕ} (f : Fin (m + 3) → ℕ) :
    (∑ k : Fin (m + 3), f k) =
      f 0 + (∑ x : Fin (m + 1), f x.castSucc.succ) + f (Fin.last (m + 2)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
  rfl

/-- Vertex count of `A.add B` identifies both the source and the sink. -/
theorem vertexCount_add (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).vertexCount + 2 = A.vertexCount + B.vertexCount := by
  rcases A with ⟨L, lsA, suA, tuA, elA⟩
  rcases B with ⟨LB, lsB, suB, tuB, elB⟩
  dsimp only at hlen h2
  subst hlen
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  let A : LayeredVarABP σ := ⟨m + 2, lsA, suA, tuA, elA⟩
  let B : LayeredVarABP σ := ⟨m + 2, lsB, suB, tuB, elB⟩
  change (A.add B rfl h2).vertexCount + 2 = A.vertexCount + B.vertexCount
  rw [vertexCount_eq, vertexCount_eq, vertexCount_eq]
  change (∑ k : Fin (m + 3), (A.add B rfl h2).layerSize k) + 2 =
    (∑ k : Fin (m + 3), A.layerSize k) + (∑ k : Fin (m + 3), B.layerSize k)
  rw [sum_fin_add_two (fun k : Fin (m + 3) => (A.add B rfl h2).layerSize k),
    sum_fin_add_two, sum_fin_add_two]
  have hmid : (∑ x : Fin (m + 1), (A.add B rfl h2).layerSize x.castSucc.succ) =
      (∑ x : Fin (m + 1), A.layerSize x.castSucc.succ) +
      (∑ x : Fin (m + 1), B.layerSize x.castSucc.succ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ =>
      layerSize_add_interior A B rfl h2 x.castSucc.succ (Nat.succ_ne_zero _)
        (Nat.ne_of_lt (Nat.succ_lt_succ x.isLt))
  have h0_add : (A.add B rfl h2).layerSize (0 : Fin (m + 3)) = 1 := rfl
  have hL_add : (A.add B rfl h2).layerSize (Fin.last (m + 2) : Fin (m + 3)) = 1 :=
    ite_eq_left (.inr rfl)
  rw [hmid, h0_add, hL_add, show A.layerSize (0 : Fin (m + 3)) = 1 from A.sourceUnit,
    show A.layerSize (Fin.last (m + 2) : Fin (m + 3)) = 1 from A.sinkUnit,
    show B.layerSize (0 : Fin (m + 3)) = 1 from B.sourceUnit,
    show B.layerSize (Fin.last (m + 2) : Fin (m + 3)) = 1 from B.sinkUnit]
  omega

/-- Canonical disjoint-union equivalence on an interior layer of `A.add B`. -/
private def addLayerEquiv (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) {i : ℕ} (hi : i < A.length + 1) (h0 : i ≠ 0) (hL : i ≠ A.length) :
    Fin (A.layerSize ⟨i, hi⟩) ⊕ Fin (B.layerSize ⟨i, hlen ▸ hi⟩) ≃
      Fin ((A.add B hlen h2).layerSize ⟨i, hi⟩) :=
  finSumFinEquiv.trans <| finCongr <|
    ((layerSize_add_interior A B hlen h2 ⟨i, hi⟩ h0 hL).trans
      (congrArg (A.layerSize _ + B.layerSize ·) (Fin.ext rfl))).symm

private theorem addLayerEquiv_inl_lt (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) {i : ℕ} (hi : i < A.length + 1) (h0 : i ≠ 0) (hL : i ≠ A.length)
    (u : Fin (A.layerSize ⟨i, hi⟩)) :
    (addLayerEquiv A B hlen h2 hi h0 hL (Sum.inl u)).val < A.layerSize ⟨i, hi⟩ := u.isLt

private theorem addLayerEquiv_inr_val (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) {i : ℕ} (hi : i < A.length + 1) (h0 : i ≠ 0) (hL : i ≠ A.length)
    (v : Fin (B.layerSize ⟨i, hlen ▸ hi⟩)) :
    (addLayerEquiv A B hlen h2 hi h0 hL (Sum.inr v)).val = A.layerSize ⟨i, hi⟩ + v.val := rfl

private theorem addLayerEquiv_inr_not_lt (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) {i : ℕ} (hi : i < A.length + 1) (h0 : i ≠ 0) (hL : i ≠ A.length)
    (v : Fin (B.layerSize ⟨i, hlen ▸ hi⟩)) :
    ¬ (addLayerEquiv A B hlen h2 hi h0 hL (Sum.inr v)).val < A.layerSize ⟨i, hi⟩ :=
  Nat.not_lt_of_le (Nat.le_add_right _ _)

private theorem edgeLabel_add_zero (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val = 0)
    (u : Fin ((A.add B hlen h2).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (x : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) ⊕
      Fin (B.layerSize ⟨k.val + 1, hlen ▸ Nat.succ_lt_succ k.isLt⟩)) :
    (A.add B hlen h2).edgeLabel k u
        (addLayerEquiv A B hlen h2 (Nat.succ_lt_succ k.isLt) (Nat.succ_ne_zero _) (by omega) x) =
      x.elim
        (fun v => A.edgeLabel (k.cast (length_add A B hlen h2))
          (A.source.cast (congrArg A.layerSize (Fin.ext (by
            simp only [Fin.val_cast]
            exact h0.symm)))) v)
        (fun v => B.edgeLabel (k.cast ((length_add A B hlen h2).trans hlen))
          (B.source.cast (congrArg B.layerSize (Fin.ext (by simp only [Fin.val_cast, h0]))))
          (v.cast (congrArg B.layerSize (Fin.ext rfl)))) := by
  change (if h0' : k.val = 0 then _ else _) = _
  rw [dite_eq_left_of_eq_true (eq_true h0)]
  cases x with
  | inl v =>
      rw [dite_eq_left_of_eq_true (eq_true (addLayerEquiv_inl_lt A B hlen h2 _ _ _ v))]
      exact edgeLabel_congr A rfl rfl rfl
  | inr v =>
      rw [dite_eq_right_of_eq_false (eq_false (addLayerEquiv_inr_not_lt A B hlen h2 _ _ _ v))]
      exact edgeLabel_congr B rfl rfl (by
        dsimp only
        rw [addLayerEquiv_inr_val, Nat.add_sub_cancel_left, Fin.val_cast])

private theorem edgeLabel_add_last (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 = A.length)
    (x : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⊕
      Fin (B.layerSize ⟨k.val, hlen ▸ Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.add B hlen h2).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    (A.add B hlen h2).edgeLabel k
        (addLayerEquiv A B hlen h2 (Nat.lt_succ_of_lt k.isLt) h0 (by omega) x) v =
      x.elim
        (fun u => A.edgeLabel (k.cast (length_add A B hlen h2)) u
          (A.sink.cast (congrArg A.layerSize (Fin.ext (by
            simp only [Fin.val_cast]
            exact hL.symm)))))
        (fun u => B.edgeLabel (k.cast ((length_add A B hlen h2).trans hlen))
          (u.cast (congrArg B.layerSize (Fin.ext rfl)))
          (B.sink.cast (congrArg B.layerSize (Fin.ext (by
            simp only [Fin.val_cast]
            omega))))) := by
  change (if h0' : k.val = 0 then _ else if hL' : k.val + 1 = A.length then _ else _) = _
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hL)]
  cases x with
  | inl u =>
      rw [dite_eq_left_of_eq_true (eq_true (addLayerEquiv_inl_lt A B hlen h2 _ _ _ u))]
      exact edgeLabel_congr A rfl rfl rfl
  | inr u =>
      rw [dite_eq_right_of_eq_false (eq_false (addLayerEquiv_inr_not_lt A B hlen h2 _ _ _ u))]
      exact edgeLabel_congr B rfl (by
        dsimp only
        rw [addLayerEquiv_inr_val, Nat.add_sub_cancel_left, Fin.val_cast]) rfl

private theorem edgeLabel_add_mid (A B : LayeredVarABP σ) (hlen : A.length = B.length)
    (h2 : 2 ≤ A.length) (k : Fin (A.add B hlen h2).length) (h0 : k.val ≠ 0)
    (hL : k.val + 1 ≠ A.length)
    (x : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⊕
      Fin (B.layerSize ⟨k.val, hlen ▸ Nat.lt_succ_of_lt k.isLt⟩))
    (y : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) ⊕
      Fin (B.layerSize ⟨k.val + 1, hlen ▸ Nat.succ_lt_succ k.isLt⟩)) :
    (A.add B hlen h2).edgeLabel k
        (addLayerEquiv A B hlen h2 (Nat.lt_succ_of_lt k.isLt) h0
          (Nat.ne_of_lt (show k.val < A.length from k.isLt)) x)
        (addLayerEquiv A B hlen h2 (Nat.succ_lt_succ k.isLt) (Nat.succ_ne_zero _) hL y) =
      match x, y with
      | .inl u, .inl v => A.edgeLabel (k.cast (length_add A B hlen h2)) u v
      | .inr u, .inr v => B.edgeLabel (k.cast ((length_add A B hlen h2).trans hlen))
          (u.cast (congrArg B.layerSize (Fin.ext rfl)))
          (v.cast (congrArg B.layerSize (Fin.ext rfl)))
      | _, _ => none := by
  change (if h0' : k.val = 0 then _ else if hL' : k.val + 1 = A.length then _ else _) = _
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hL)]
  rcases x with u | u <;> rcases y with v | v
  · rw [dite_eq_left_of_eq_true (eq_true (addLayerEquiv_inl_lt A B hlen h2 _ _ _ u)),
      dite_eq_left_of_eq_true (eq_true (addLayerEquiv_inl_lt A B hlen h2 _ _ _ v))]
    exact edgeLabel_congr A rfl rfl rfl
  · rw [dite_eq_left_of_eq_true (eq_true (addLayerEquiv_inl_lt A B hlen h2 _ _ _ u)),
      dite_eq_right_of_eq_false (eq_false (addLayerEquiv_inr_not_lt A B hlen h2 _ _ _ v))]
  · rw [dite_eq_right_of_eq_false (eq_false (addLayerEquiv_inr_not_lt A B hlen h2 _ _ _ u)),
      dite_eq_left_of_eq_true (eq_true (addLayerEquiv_inl_lt A B hlen h2 _ _ _ v))]
  · rw [dite_eq_right_of_eq_false (eq_false (addLayerEquiv_inr_not_lt A B hlen h2 _ _ _ u)),
      dite_eq_right_of_eq_false (eq_false (addLayerEquiv_inr_not_lt A B hlen h2 _ _ _ v))]
    exact edgeLabel_congr B rfl
      (by
        dsimp only
        rw [addLayerEquiv_inr_val, Nat.add_sub_cancel_left, Fin.val_cast])
      (by
        dsimp only
        rw [addLayerEquiv_inr_val, Nat.add_sub_cancel_left, Fin.val_cast])

/-- Edge count of `A.add B` equals `A.edgeCount + B.edgeCount`. -/
@[simp]
theorem edgeCount_add (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).edgeCount = A.edgeCount + B.edgeCount := by
  rcases A with ⟨L, lsA, suA, tuA, elA⟩
  rcases B with ⟨LB, lsB, suB, tuB, elB⟩
  dsimp only at hlen h2
  subst hlen
  let A : LayeredVarABP σ := ⟨L, lsA, suA, tuA, elA⟩
  let B : LayeredVarABP σ := ⟨L, lsB, suB, tuB, elB⟩
  change (A.add B rfl h2).edgeCount = A.edgeCount + B.edgeCount
  rw [edgeCount_eq, edgeCount_eq, edgeCount_eq]
  change (∑ k : Fin L, ∑ u, ∑ v, if ((A.add B rfl h2).edgeLabel k u v).isSome then 1 else 0) =
    (∑ k : Fin L, ∑ u, ∑ v, if (A.edgeLabel k u v).isSome then 1 else 0) +
    (∑ k : Fin L, ∑ u, ∑ v, if (B.edgeLabel k u v).isSome then 1 else 0)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.val < L := k.isLt
  by_cases h0 : k.val = 0
  · have hk0 : k = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two h2⟩ := Fin.ext h0
    clear hk h0
    subst hk0
    rw [sum_sourceLayer, sum_sourceLayer, sum_sourceLayer,
      ← Fintype.sum_equiv (addLayerEquiv A B rfl h2
        (Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_two h2))
        (Nat.succ_ne_zero _) (by
          dsimp only [A]
          omega)) _ _ (fun _ => rfl), Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_)
      (Finset.sum_congr rfl fun v _ => ?_)
    · congr 3
      exact edgeLabel_add_zero A B rfl h2 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two h2⟩ rfl _ (.inl v)
    · congr 3
      exact edgeLabel_add_zero A B rfl h2 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two h2⟩ rfl _ (.inr v)
  · by_cases hL : k.val + 1 = L
    · rw [← Fintype.sum_equiv (addLayerEquiv A B rfl h2 (Nat.lt_succ_of_lt k.isLt) h0
        (Nat.ne_of_lt hk)) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ => ?_)
        (Finset.sum_congr rfl fun u _ => ?_)
      · rw [sum_fin_eq_one (show (A.add B rfl h2).layerSize _ = 1 from ite_eq_left (.inr hL)),
          sum_fin_eq_one ((congrArg A.layerSize (Fin.ext hL)).trans A.sinkUnit),
          edgeLabel_add_last A B rfl h2 k h0 hL (Sum.inl u)]
        dsimp only [Sum.elim]
        congr 2
      · rw [sum_fin_eq_one (show (A.add B rfl h2).layerSize _ = 1 from ite_eq_left (.inr hL)),
          sum_fin_eq_one ((congrArg B.layerSize (Fin.ext hL)).trans B.sinkUnit),
          edgeLabel_add_last A B rfl h2 k h0 hL (Sum.inr u)]
        dsimp only [Sum.elim]
        congr 2
    · rw [← Fintype.sum_equiv (addLayerEquiv A B rfl h2 (Nat.lt_succ_of_lt k.isLt) h0
        (Nat.ne_of_lt hk)) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ => ?_)
        (Finset.sum_congr rfl fun u _ => ?_) <;>
        · rw [← Fintype.sum_equiv (addLayerEquiv A B rfl h2 (Nat.succ_lt_succ k.isLt)
            (Nat.succ_ne_zero _) hL) _ _ (fun _ => rfl), Fintype.sum_sum_type]
          simp_rw [edgeLabel_add_mid A B rfl h2 k h0 hL]
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Finset.sum_const_zero,
            Nat.add_zero, Nat.zero_add]
          exact Finset.sum_congr rfl fun v _ => by congr 2

private theorem prefixVecAt_add_interior {S : Type v} [Semiring S] (w : σ → S)
    (A B : LayeredVarABP σ) (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjL : j < A.length)
      (x : Fin (A.layerSize ⟨j, Nat.lt_succ_of_lt hjL⟩) ⊕
        Fin (B.layerSize ⟨j, hlen ▸ Nat.lt_succ_of_lt hjL⟩)),
      (A.add B hlen h2).prefixVecAt w j (Nat.le_of_lt hjL)
          (addLayerEquiv A B hlen h2 (Nat.lt_succ_of_lt hjL) (by omega) (Nat.ne_of_lt hjL) x) =
        x.elim (A.prefixVecAt w j (Nat.le_of_lt hjL))
          (B.prefixVecAt w j (hlen ▸ Nat.le_of_lt hjL))
  | 0, hj1, _, _ => by omega
  | 1, _, hjL, x => by
      have hstep := prefixVecAt_succ w (A.add B hlen h2) (j := 0) (hj := Nat.le_of_lt hjL)
        (addLayerEquiv A B hlen h2 (Nat.lt_succ_of_lt hjL) (by omega) (Nat.ne_of_lt hjL) x)
      rw [hstep, sum_sourceLayer, prefixVecAt_zero, one_mul,
        edgeLabel_add_zero A B hlen h2 ⟨0, Nat.le_of_lt hjL⟩ rfl]
      cases x with
      | inl v =>
          rw [Sum.elim_inl, Sum.elim_inl, prefixVecAt_succ, sum_sourceLayer, prefixVecAt_zero,
            one_mul]
          congr 1
      | inr v =>
          rw [Sum.elim_inr, Sum.elim_inr, prefixVecAt_succ, sum_sourceLayer, prefixVecAt_zero,
            one_mul]
          congr 1
  | j + 2, _, hjL, x => by
      have hjL' : j + 1 < A.length := Nat.lt_of_succ_lt hjL
      have h0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have hL : j + 1 + 1 ≠ A.length := Nat.ne_of_lt hjL
      have hstep := prefixVecAt_succ w (A.add B hlen h2) (j := j + 1) (hj := Nat.le_of_lt hjL)
        (addLayerEquiv A B hlen h2 (Nat.lt_succ_of_lt hjL) (by omega) (Nat.ne_of_lt hjL) x)
      rw [hstep, ← Fintype.sum_equiv (addLayerEquiv A B hlen h2 (Nat.lt_succ_of_lt hjL') h0
          (Nat.ne_of_lt hjL')) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      simp_rw [prefixVecAt_add_interior w A B hlen h2 (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
        hjL', edgeLabel_add_mid A B hlen h2 ⟨j + 1, hjL'⟩ h0 hL]
      cases x with
      | inl v =>
          simp only [Sum.elim_inl, Option.elim, mul_zero, Finset.sum_const_zero, add_zero,
            prefixVecAt_succ]
          exact Finset.sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl (congrArg (Option.elim · 0 w)
            (edgeLabel_congr A (Fin.ext rfl) rfl rfl))
      | inr v =>
          simp only [Sum.elim_inr, Option.elim, mul_zero, Finset.sum_const_zero, zero_add,
            prefixVecAt_succ]
          exact Finset.sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl (congrArg (Option.elim · 0 w)
            (edgeLabel_congr B (Fin.ext rfl) rfl rfl))

/-- Parallel sum adds evaluations over every semiring. -/
@[simp]
theorem evalAt_add {S : Type v} [Semiring S] (w : σ → S) (A B : LayeredVarABP σ)
    (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).evalAt w = A.evalAt w + B.evalAt w := by
  rcases A with ⟨L, lsA, suA, tuA, elA⟩
  rcases B with ⟨LB, lsB, suB, tuB, elB⟩
  dsimp only at hlen h2
  subst hlen
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  let A : LayeredVarABP σ := ⟨m + 1, lsA, suA, tuA, elA⟩
  let B : LayeredVarABP σ := ⟨m + 1, lsB, suB, tuB, elB⟩
  change (A.add B rfl h2).evalAt w = A.evalAt w + B.evalAt w
  rw [evalAt_eq_prefixVecAt, evalAt_eq_prefixVecAt, evalAt_eq_prefixVecAt]
  change (A.add B rfl h2).prefixVecAt w (m + 1) le_rfl (A.add B rfl h2).sink =
    A.prefixVecAt w (m + 1) le_rfl A.sink + B.prefixVecAt w (m + 1) le_rfl B.sink
  have hm_le : m + 1 ≤ (A.add B rfl h2).length := le_rfl
  have hstep := prefixVecAt_succ w (A.add B rfl h2) (j := m) (hj := hm_le) (A.add B rfl h2).sink
  have hm0 : m ≠ 0 := by omega
  rw [hstep, prefixVecAt_succ, prefixVecAt_succ,
    ← Fintype.sum_equiv (addLayerEquiv A B rfl h2 (Nat.lt_succ_of_lt (Nat.lt_succ_self m))
      hm0 (Nat.ne_of_lt (Nat.lt_succ_self m))) _ _ (fun _ => rfl), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ => ?_)
    (Finset.sum_congr rfl fun u _ => ?_)
  · have hel := edgeLabel_add_last A B rfl h2 ⟨m, hm_le⟩ hm0 rfl (Sum.inl u) (A.add B rfl h2).sink
    rw [prefixVecAt_add_interior w A B rfl h2 m (by omega) (Nat.lt_succ_self m) (Sum.inl u), hel]
    dsimp only [Sum.elim]
    congr 2
  · have hel := edgeLabel_add_last A B rfl h2 ⟨m, hm_le⟩ hm0 rfl (Sum.inr u) (A.add B rfl h2).sink
    rw [prefixVecAt_add_interior w A B rfl h2 m (by omega) (Nat.lt_succ_self m) (Sum.inr u), hel]
    dsimp only [Sum.elim]
    congr 2

/-- Parallel sum adds computed polynomials. -/
@[simp]
theorem eval_add {R : Type v} [CommSemiring R] (A B : LayeredVarABP σ)
    (hlen : A.length = B.length) (h2 : 2 ≤ A.length) :
    (A.add B hlen h2).eval (R := R) = A.eval (R := R) + B.eval (R := R) := by
  rw [eval_eq_evalAt, eval_eq_evalAt, eval_eq_evalAt]
  exact evalAt_add MvPolynomial.X A B hlen h2

end Cslib.BranchingPrograms.LayeredVarABP
