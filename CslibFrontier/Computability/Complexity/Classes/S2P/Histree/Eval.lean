/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Encoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD

/-!
# GGM evaluation, post-order comparison, and succinct `evalDesc`

Clamped doubling map (`Cslib.Complexity.clampOut`), GGM tree evaluation
(`Cslib.Complexity.ggmStep`, `Cslib.Complexity.ggmEval`), strict post-order comparison
(`Cslib.Complexity.postOrderLt`, `Cslib.Complexity.descStopLt`), the succinct description
evaluator (`Cslib.Complexity.evalDesc`), their invariants, and polynomial-time certificates
[Li2024].

## Main definitions

* `Cslib.Complexity.clampOut`, `Cslib.Complexity.ggmStep`, `Cslib.Complexity.ggmEval`.
* `Cslib.Complexity.postOrderLt`, `Cslib.Complexity.descStopLt`, `Cslib.Complexity.evalDesc`.

## Main results

* `Cslib.Complexity.postOrderLt_irrefl`, `Cslib.Complexity.postOrderLt_asymm`,
  `Cslib.Complexity.postOrderLt_trans`, `Cslib.Complexity.postOrderLt_trichotomy`.
* `Cslib.Complexity.evalDesc_failed_eq_some_iff`, `Cslib.Complexity.evalDesc_append`,
  `Cslib.Complexity.isSome_evalDesc_iff`, `Cslib.Complexity.length_of_evalDesc_eq_some`,
  `Cslib.Complexity.length_of_evalDesc_eq_some_le`.
* `Cslib.Complexity.computableInPolyTime_clampOut`,
  `Cslib.Complexity.computableInPolyTime_ggmEval`,
  `Cslib.Complexity.computableInPolyTime_postOrderLt`,
  `Cslib.Complexity.computableInPolyTime_descStopLt`,
  `Cslib.Complexity.computableInPolyTime_evalDesc`.

## References

* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### Clamped map and GGM evaluation -/

/-- Clamping an arbitrary map `C : List Bool → List Bool` to output exactly `2 * N` bits. -/
@[expose] def clampOut (C : List Bool → List Bool) (N : ℕ) (v : List Bool) : List Bool :=
  (C v ++ List.replicate (2 * N) false).take (2 * N)

@[simp] theorem length_clampOut (C : List Bool → List Bool) (N : ℕ) (v : List Bool) :
    (clampOut C N v).length = 2 * N := by
  simp only [clampOut, List.length_take, List.length_append, List.length_replicate]
  omega

theorem clampOut_eq {C : List Bool → List Bool} {N : ℕ} {v : List Bool}
    (h : (C v).length = 2 * N) : clampOut C N v = C v :=
  List.take_left' h

/-- One GGM step from an `N`-bit seed `v` along child bit `b` (`false` = left half, `true` =
right half). -/
@[expose] def ggmStep (C : List Bool → List Bool) (N : ℕ) (v : List Bool) (b : Bool) : List Bool :=
  let y := clampOut C N v
  if b then y.drop N else y.take N

@[simp] theorem length_ggmStep (C : List Bool → List Bool) (N : ℕ) (v : List Bool) (b : Bool) :
    (ggmStep C N v b).length = N := by
  unfold ggmStep
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_drop,
    length_clampOut] <;> omega

/-- Evaluate the GGM tree rooted at `seed` along relative path `path`. -/
@[expose] def ggmEval (C : List Bool → List Bool) (N : ℕ) (seed path : List Bool) : List Bool :=
  path.foldl (ggmStep C N) seed

theorem ggmEval_nil (C : List Bool → List Bool) (N : ℕ) (seed : List Bool) :
    ggmEval C N seed [] = seed := rfl

theorem ggmEval_append (C : List Bool → List Bool) (N : ℕ) (seed p₁ p₂ : List Bool) :
    ggmEval C N seed (p₁ ++ p₂) = ggmEval C N (ggmEval C N seed p₁) p₂ :=
  List.foldl_append

theorem length_ggmEval {C : List Bool → List Bool} {N : ℕ} {seed : List Bool}
    (hs : seed.length = N) (path : List Bool) : (ggmEval C N seed path).length = N := by
  induction path generalizing seed with
  | nil => exact hs
  | cons b _ ih => exact ih (length_ggmStep C N seed b)

private theorem length_ggmEval_le (C : List Bool → List Bool) (N : ℕ) (seed path : List Bool) :
    (ggmEval C N seed path).length ≤ N + seed.length := by
  cases path using List.reverseRecOn with
  | nil => simp [ggmEval_nil]
  | append_singleton _ _ => simp [ggmEval]

/-! ### Post-order comparison and `descStopLt` -/

/-- Strict post-order comparison of binary-tree node paths [Li2024]:
descendants precede ancestors, and at the first differing bit `false` precedes `true`. -/
@[expose] def postOrderLt (p₁ p₂ : List Bool) : Bool :=
  let m := min p₁.length p₂.length
  ((List.range m).any fun i =>
    ((List.range i).all fun j => p₁.getD j false == p₂.getD j false) &&
      (!p₁.getD i false && p₂.getD i false)) ||
  (((List.range m).all fun j => p₁.getD j false == p₂.getD j false) &&
    decide (p₂.length < p₁.length))

/-- The root `[]` never strictly precedes any node in post-order. -/
theorem postOrderLt_nil_left (p : List Bool) : postOrderLt [] p = false := by
  simp [postOrderLt]

/-- Every non-empty path precedes the root `[]` in post-order. -/
theorem postOrderLt_cons_nil (a : Bool) (as : List Bool) : postOrderLt (a :: as) [] = true := by
  simp [postOrderLt]

/-- Recursive characterization of `postOrderLt` on non-empty paths. -/
theorem postOrderLt_cons_cons (a b : Bool) (as bs : List Bool) :
    postOrderLt (a :: as) (b :: bs) = if a = b then postOrderLt as bs else !a && b := by
  have hmin : min (a :: as).length (b :: bs).length = min as.length bs.length + 1 := by
    simp only [List.length_cons]
    omega
  unfold postOrderLt
  rw [hmin]
  apply Bool.eq_iff_iff.2
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, List.length_cons,
      Nat.add_lt_add_iff_right]
    refine ⟨?_, ?_⟩
    · rintro (⟨_ | i, hi, hpref, ha, hb⟩ | ⟨hall, hlen⟩)
      · exact Bool.noConfusion (ha.symm.trans hb)
      · exact Or.inl ⟨i, Nat.lt_of_succ_lt_succ hi,
          fun j hj => hpref (j + 1) (Nat.succ_lt_succ hj), ha, hb⟩
      · exact Or.inr ⟨fun j hj => hall (j + 1) (Nat.succ_lt_succ hj), hlen⟩
    · rintro (⟨i, hi, hpref, ha, hb⟩ | ⟨hall, hlen⟩)
      · exact Or.inl ⟨i + 1, Nat.succ_lt_succ hi,
          fun | 0, _ => rfl | j + 1, hj => hpref j (Nat.lt_of_succ_lt_succ hj), ha, hb⟩
      · exact Or.inr ⟨fun | 0, _ => rfl | j + 1, hj => hall j (Nat.lt_of_succ_lt_succ hj), hlen⟩
  · rw [ite_eq_right hab]
    cases a <;> cases b
    · exact absurd rfl hab
    · simp only [Bool.not_false, Bool.and_true, iff_true, Bool.or_eq_true, List.any_eq_true,
        List.mem_range, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
      exact Or.inl ⟨0, Nat.succ_pos _, fun _ hj => absurd hj (Nat.not_lt_zero _), rfl, rfl⟩
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, iff_false, Bool.or_eq_true,
        List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        Bool.not_eq_true', decide_eq_true_eq, not_or, not_exists, not_and]
      exact ⟨fun | 0, _, _, ha, _ => by simp at ha
                 | _ + 1, _, hpref, _, _ => by simpa using hpref 0 (Nat.succ_pos _),
        fun hall _ => by simpa using hall 0 (Nat.succ_pos _)⟩
    · exact absurd rfl hab

theorem postOrderLt_irrefl (p : List Bool) : postOrderLt p p = false := by
  induction p with
  | nil => exact postOrderLt_nil_left []
  | cons _ _ ih => simp [postOrderLt_cons_cons, ih]

theorem postOrderLt_asymm {p₁ p₂ : List Bool} (h : postOrderLt p₁ p₂ = true) :
    postOrderLt p₂ p₁ = false := by
  induction p₁ generalizing p₂ with
  | nil => simp [postOrderLt_nil_left] at h
  | cons a _ ih =>
    cases p₂ with
    | nil => exact postOrderLt_nil_left _
    | cons b _ =>
      rw [postOrderLt_cons_cons] at h ⊢
      cases a <;> cases b <;> simp_all

theorem postOrderLt_trans {p₁ p₂ p₃ : List Bool}
    (h₁₂ : postOrderLt p₁ p₂ = true) (h₂₃ : postOrderLt p₂ p₃ = true) :
    postOrderLt p₁ p₃ = true := by
  induction p₁ generalizing p₂ p₃ with
  | nil => simp [postOrderLt_nil_left] at h₁₂
  | cons a as ih =>
    cases p₂ with
    | nil => simp [postOrderLt_nil_left] at h₂₃
    | cons b _ =>
      cases p₃ with
      | nil => exact postOrderLt_cons_nil a as
      | cons c _ =>
        rw [postOrderLt_cons_cons] at h₁₂ h₂₃ ⊢
        cases a <;> cases b <;> cases c <;>
          simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_and,
            Bool.and_false, Bool.false_eq_true] at h₁₂ h₂₃ ⊢
        all_goals first | exact ih h₁₂ h₂₃ | contradiction

theorem postOrderLt_trichotomy (p₁ p₂ : List Bool) :
    p₁ = p₂ ∨ postOrderLt p₁ p₂ = true ∨ postOrderLt p₂ p₁ = true := by
  induction p₁ generalizing p₂ with
  | nil => cases p₂ <;> simp [postOrderLt_cons_nil]
  | cons a as ih =>
    cases p₂ with
    | nil => exact Or.inr (Or.inl (postOrderLt_cons_nil a as))
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        rcases ih bs with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simpa [postOrderLt_cons_cons] using h1))
        · exact Or.inr (Or.inr (by simpa [postOrderLt_cons_cons] using h2))
      · cases a <;> cases b <;> simp [postOrderLt_cons_cons] at hab ⊢

/-- Prefix characterization of `postOrderLt node u = true`: either `node` branches left from
some `true` bit of `u`, or `node` properly extends `u` via `u ++ [false]` or `u ++ [true]`. -/
theorem postOrderLt_iff_prefix_cases (node u : List Bool) :
    ((∃ k < u.length, u.getD k false = true ∧ (u.take k ++ [false]) <+: node) ∨
      (u ++ [false]) <+: node ∨
      (u ++ [true]) <+: node) ↔
    postOrderLt node u = true := by
  induction u generalizing node with
  | nil =>
    cases node with
    | nil => simp [postOrderLt_nil_left]
    | cons b _ => cases b <;> simp [postOrderLt_cons_nil]
  | cons b _ ih =>
    cases node with
    | nil => simp [postOrderLt_nil_left]
    | cons a rest =>
      rw [postOrderLt_cons_cons]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, ← ih rest]
        simp only [List.cons_append, List.cons_prefix_cons, true_and]
        refine or_congr_left ⟨?_, fun ⟨k, hk, hgk, hpre⟩ =>
          ⟨k + 1, Nat.succ_lt_succ hk, hgk, by simpa using hpre⟩⟩
        rintro ⟨_ | k, hk, hgk, hpre⟩
        · simp_all
        · exact ⟨k, Nat.lt_of_succ_lt_succ hk, hgk, by simpa using hpre⟩
      · rw [ite_eq_right hab]
        cases a <;> cases b
        · exact absurd rfl hab
        · exact iff_of_true (Or.inl ⟨0, Nat.succ_pos _, rfl, ⟨rest, rfl⟩⟩) rfl
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, iff_false, not_or,
            not_exists, not_and, List.cons_append, List.cons_prefix_cons, false_and,
            not_false_eq_true, and_true]
          exact fun | 0, _, hgk, _ => by simp at hgk | _ + 1, _, _, hpre => by simp at hpre
        · exact absurd rfl hab

/-- Stopping-point comparison: `.failed u₁` precedes `.failed u₂` iff `postOrderLt u₁ u₂`, and
every `.failed` precedes every `.inRange`. -/
@[expose] def descStopLt (D₁ D₂ : HistreeDesc) : Bool :=
  D₁.isFailed && (!D₂.isFailed || postOrderLt D₁.uPath D₂.uPath)

/-- `descStopLt` is asymmetric: if `descStopLt D₁ D₂ = true`, then `descStopLt D₂ D₁ = false`. -/
theorem descStopLt_asymm {D₁ D₂ : HistreeDesc} (h : descStopLt D₁ D₂ = true) :
    descStopLt D₂ D₁ = false := by
  unfold descStopLt at h ⊢
  cases h1 : D₁.isFailed <;> cases h2 : D₂.isFailed <;>
    simp only [h1, h2, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.true_or, Bool.false_or, Bool.false_eq_true] at h ⊢
  exact postOrderLt_asymm h

/-! ### Succinct evaluator `evalDesc` -/

/-- State for scanning left-sibling roots of a failed `HistreeDesc`. -/
private structure EvalScanState where
  step : ℕ
  found : Option (List Bool)

private enc_structure encEvalScanState : EvalScanState where
  step : encUnary, found : (encOption encBits)

private def evalLeftStep (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (node : List Bool) (st : EvalScanState) : EvalScanState :=
  let k := st.step
  if st.found.isSome then ⟨k + 1, st.found⟩
  else if D.uPath.getD k false && decide (D.uPath.take k ++ [false] = node.take (k + 1)) then
    ⟨k + 1, some (ggmEval C N (D.leftSeeds.getD ((D.uPath.take k).count true) [])
      (node.drop (k + 1)))⟩
  else
    ⟨k + 1, none⟩

/-- Succinct evaluator `Eval(C, D, node)` on a `HistreeDesc` [Li2024]. -/
def evalDesc (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (node : List Bool) : Option (List Bool) :=
  if !D.isFailed then
    some (ggmEval C N D.rootSeed node)
  else
    let res := ((evalLeftStep C N D node)^[D.uPath.length] ⟨0, none⟩).found
    if res.isSome then res
    else if decide (D.uPath ++ [false] = node.take (D.uPath.length + 1)) then
      some (ggmEval C N D.vL (node.drop (D.uPath.length + 1)))
    else if decide (D.uPath ++ [true] = node.take (D.uPath.length + 1)) then
      some (ggmEval C N D.vR (node.drop (D.uPath.length + 1)))
    else
      none

private theorem evalLeftStep_iterate_step (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (node : List Bool) (m : ℕ) (st : EvalScanState) :
    ((evalLeftStep C N D node)^[m] st).step = st.step + m := by
  induction m generalizing st with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, show (evalLeftStep C N D node st).step = st.step + 1 by
      unfold evalLeftStep
      dsimp only
      split_ifs <;> rfl]
    omega

private theorem evalLeftStep_iterate_spec (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (node : List Bool) (m : ℕ) (hm : m ≤ D.uPath.length) :
    (((evalLeftStep C N D node)^[m] ⟨0, none⟩).found = none ∧
      ∀ k < m, ¬(D.uPath.getD k false = true ∧ (D.uPath.take k ++ [false]) <+: node)) ∨
    (∃ k < m, D.uPath.getD k false = true ∧ (D.uPath.take k ++ [false]) <+: node ∧
      ((evalLeftStep C N D node)^[m] ⟨0, none⟩).found =
        some (ggmEval C N (D.leftSeeds.getD ((D.uPath.take k).count true) [])
          (node.drop (k + 1)))) := by
  have hpre_iff {k : ℕ} (hk : k < D.uPath.length) :
      D.uPath.take k ++ [false] = node.take (k + 1) ↔ (D.uPath.take k ++ [false]) <+: node := by
    rw [← show (D.uPath.take k ++ [false]).length = k + 1 by simp [Nat.min_eq_left hk.le]]
    exact List.prefix_iff_eq_take.symm
  induction m with
  | zero => exact Or.inl ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih (by omega) with ⟨hnone, hno⟩ | ⟨k, hk, hget, hpre, hsome⟩
    · have hst : ((evalLeftStep C N D node)^[m] ⟨0, none⟩).step = m := by
        simpa using evalLeftStep_iterate_step C N D node m ⟨0, none⟩
      by_cases hcond : D.uPath.getD m false = true ∧ (D.uPath.take m ++ [false]) <+: node
      · have hgm : D.uPath[m]?.getD false = true := by
          simpa only [List.getD_eq_getElem?_getD] using hcond.1
        exact Or.inr ⟨m, Nat.lt_succ_self m, hcond.1, hcond.2, by
          simp [evalLeftStep, hnone, hst, hgm, (hpre_iff hm).2 hcond.2]⟩
      · have hcond' :
            ¬(D.uPath[m]?.getD false = true ∧ D.uPath.take m ++ [false] = node.take (m + 1)) :=
          fun h => hcond ⟨by simpa only [List.getD_eq_getElem?_getD] using h.1, (hpre_iff hm).1 h.2⟩
        exact Or.inl ⟨by simp [evalLeftStep, hnone, hst, hcond'],
          fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hno j) (· ▸ hcond)⟩
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hget, hpre, by simp [evalLeftStep, hsome]⟩

private theorem getD_eq_of_leftSibling_prefix {u node : List Bool} {k : ℕ} (hk : k < u.length)
    (hpre : (u.take k ++ [false]) <+: node) :
    node.getD k false = false ∧ ∀ j < k, node.getD j false = u.getD j false := by
  obtain ⟨π, rfl⟩ := hpre
  have hlen : (u.take k).length = k := List.length_take_of_le hk.le
  refine ⟨by rw [List.append_assoc, List.getD_append_right _ _ _ _ hlen.le, hlen, Nat.sub_self]
             rfl, fun j hj => ?_⟩
  have hlt : j < (u.take k).length := hlen.symm ▸ hj
  rw [List.append_assoc, List.getD_append _ _ _ _ hlt, List.getD_eq_getElem _ _ hlt,
    List.getElem_take, List.getD_eq_getElem _ _ (hj.trans hk)]

private theorem leftSibling_not_prefix_of_child {u node : List Bool} {k : ℕ} {b : Bool}
    (hk : k < u.length) (hgk : u.getD k false = true)
    (h1 : (u.take k ++ [false]) <+: node) (h2 : (u ++ [b]) <+: node) : False := by
  have hnk := (getD_eq_of_leftSibling_prefix hk h1).1
  obtain ⟨π, rfl⟩ := h2
  rw [List.append_assoc, List.getD_append _ _ _ _ hk, hgk] at hnk
  exact Bool.noConfusion hnk

private theorem prefix_leftSibling_unique {u node : List Bool} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < u.length) (hk₂ : k₂ < u.length)
    (hg₁ : u.getD k₁ false = true) (hg₂ : u.getD k₂ false = true)
    (h1 : (u.take k₁ ++ [false]) <+: node) (h2 : (u.take k₂ ++ [false]) <+: node) : k₁ = k₂ := by
  obtain ⟨hnk₁, hpre₁⟩ := getD_eq_of_leftSibling_prefix hk₁ h1
  obtain ⟨hnk₂, hpre₂⟩ := getD_eq_of_leftSibling_prefix hk₂ h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Bool.noConfusion ((hnk₁.symm.trans (hpre₂ k₁ hlt)).trans hg₁)
  · exact Bool.noConfusion ((hnk₂.symm.trans (hpre₁ k₂ hgt)).trans hg₂)

/-- Complete case characterization of `evalDesc` on a failed description (`D.isFailed = true`):
`evalDesc C N D node = some v` iff `node` extends a unique proper left sibling of `D.uPath` or
one of the two children `D.uPath ++ [false]`, `D.uPath ++ [true]`, with `v` given by `ggmEval`
along the remaining suffix. -/
theorem evalDesc_failed_eq_some_iff {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (hf : D.isFailed = true) (node v : List Bool) :
    evalDesc C N D node = some v ↔
      (∃ k < D.uPath.length, D.uPath.getD k false = true ∧
        ∃ π, node = (D.uPath.take k ++ [false]) ++ π ∧
          v = ggmEval C N (D.leftSeeds.getD ((D.uPath.take k).count true) []) π) ∨
      (∃ π, node = (D.uPath ++ [false]) ++ π ∧ v = ggmEval C N D.vL π) ∨
      (∃ π, node = (D.uPath ++ [true]) ++ π ∧ v = ggmEval C N D.vR π) := by
  have hchild_iff (b : Bool) :
      D.uPath ++ [b] = node.take (D.uPath.length + 1) ↔ (D.uPath ++ [b]) <+: node := by
    rw [← show (D.uPath ++ [b]).length = D.uPath.length + 1 by simp]
    exact List.prefix_iff_eq_take.symm
  have hchild_inj {b₁ b₂ : Bool} {π₁ π₂ : List Bool}
      (h : (D.uPath ++ [b₁]) ++ π₁ = (D.uPath ++ [b₂]) ++ π₂) : b₁ = b₂ ∧ π₁ = π₂ := by
    simpa [List.append_assoc] using h
  unfold evalDesc
  simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases evalLeftStep_iterate_spec C N D node D.uPath.length le_rfl with
    ⟨hnone, hno⟩ | ⟨k, hk, hgk, hpre, hsome⟩
  · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [or_iff_right fun ⟨k, hk, hgk, π, hπ, _⟩ => hno k hk ⟨hgk, ⟨π, hπ.symm⟩⟩]
    split_ifs with hL hR
    · obtain ⟨π, rfl⟩ := (hchild_iff false).1 (of_decide_eq_true hL)
      rw [List.drop_left' (by simp), Option.some.injEq]
      refine ⟨fun hv => Or.inl ⟨π, rfl, hv.symm⟩, ?_⟩
      rintro (⟨_, h, hv⟩ | ⟨_, h, _⟩)
      · exact (hchild_inj h).2 ▸ hv.symm
      · exact Bool.noConfusion (hchild_inj h).1
    · obtain ⟨π, rfl⟩ := (hchild_iff true).1 (of_decide_eq_true hR)
      rw [List.drop_left' (by simp), Option.some.injEq]
      refine ⟨fun hv => Or.inr ⟨π, rfl, hv.symm⟩, ?_⟩
      rintro (⟨_, h, _⟩ | ⟨_, h, hv⟩)
      · exact Bool.noConfusion (hchild_inj h).1
      · exact (hchild_inj h).2 ▸ hv.symm
    · simp only [false_iff, not_or, not_exists, not_and]
      exact ⟨fun π heq _ => hL (decide_eq_true ((hchild_iff false).2 ⟨π, heq.symm⟩)),
        fun π heq _ => hR (decide_eq_true ((hchild_iff true).2 ⟨π, heq.symm⟩))⟩
  · simp only [hsome, Option.isSome_some, ↓reduceIte, Option.some.injEq]
    obtain ⟨π, rfl⟩ := hpre
    rw [List.drop_left' (by simp [Nat.min_eq_left hk.le])]
    refine ⟨fun hv => Or.inl ⟨k, hk, hgk, π, rfl, hv.symm⟩, ?_⟩
    rintro (⟨k', hk', hgk', π', heq, hv⟩ | ⟨π', heq, _⟩ | ⟨π', heq, _⟩)
    · obtain rfl : k' = k := prefix_leftSibling_unique hk' hk hgk' hgk ⟨π', heq.symm⟩ ⟨π, rfl⟩
      exact (List.append_cancel_left heq) ▸ hv.symm
    · exact False.elim (leftSibling_not_prefix_of_child hk hgk ⟨π, rfl⟩ ⟨π', heq.symm⟩)
    · exact False.elim (leftSibling_not_prefix_of_child hk hgk ⟨π, rfl⟩ ⟨π', heq.symm⟩)

/-- Prefix-extension property of `evalDesc`: if `evalDesc C N D q = some v`, then for every
suffix `π`, `evalDesc C N D (q ++ π) = some (ggmEval C N v π)`. -/
theorem evalDesc_append {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    {q v : List Bool} (hq : evalDesc C N D q = some v) (π : List Bool) :
    evalDesc C N D (q ++ π) = some (ggmEval C N v π) := by
  cases hf : D.isFailed
  · simp only [evalDesc, hf, Bool.not_false, ↓reduceIte, Option.some.injEq] at hq ⊢
    rw [← hq, ggmEval_append]
  · rw [evalDesc_failed_eq_some_iff hf] at hq ⊢
    rcases hq with ⟨k, hk, hgk, π₀, rfl, rfl⟩ | ⟨π₀, rfl, rfl⟩ | ⟨π₀, rfl, rfl⟩
    · exact Or.inl ⟨k, hk, hgk, π₀ ++ π, List.append_assoc _ _ _, (ggmEval_append ..).symm⟩
    · exact Or.inr (Or.inl ⟨π₀ ++ π, List.append_assoc _ _ _, (ggmEval_append ..).symm⟩)
    · exact Or.inr (Or.inr ⟨π₀ ++ π, List.append_assoc _ _ _, (ggmEval_append ..).symm⟩)

/-- Exact domain of `evalDesc`: `evalDesc C N D node` is `some _` iff `D.isFailed = false ∨
postOrderLt node D.uPath = true`. -/
theorem isSome_evalDesc_iff {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (node : List Bool) :
    (evalDesc C N D node).isSome = true ↔
      (D.isFailed = false ∨ postOrderLt node D.uPath = true) := by
  cases hf : D.isFailed
  · simp [evalDesc, hf]
  · simp only [Bool.true_eq_false, false_or, Option.isSome_iff_exists,
      evalDesc_failed_eq_some_iff hf, ← postOrderLt_iff_prefix_cases]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, hk, hgk, π, hπ, _⟩ | ⟨π, hπ, _⟩ | ⟨π, hπ, _⟩⟩
      · exact Or.inl ⟨k, hk, hgk, ⟨π, hπ.symm⟩⟩
      · exact Or.inr (Or.inl ⟨π, hπ.symm⟩)
      · exact Or.inr (Or.inr ⟨π, hπ.symm⟩)
    · rintro (⟨k, hk, hgk, ⟨π, hπ⟩⟩ | ⟨π, hπ⟩ | ⟨π, hπ⟩)
      · exact ⟨_, Or.inl ⟨k, hk, hgk, π, hπ.symm, rfl⟩⟩
      · exact ⟨_, Or.inr (Or.inl ⟨π, hπ.symm, rfl⟩)⟩
      · exact ⟨_, Or.inr (Or.inr ⟨π, hπ.symm, rfl⟩)⟩

/-- Every value returned by `evalDesc` on a well-formed description has length `N`. -/
theorem length_of_evalDesc_eq_some {C : List Bool → List Bool} {N d : ℕ} {D : HistreeDesc}
    (hD : D.wellFormed N d = true) {node v : List Bool} (hv : evalDesc C N D node = some v) :
    v.length = N := by
  cases hf : D.isFailed
  · obtain ⟨hr, _⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_false hf).1 hD
    simp only [evalDesc, hf, Bool.not_false, ↓reduceIte, Option.some.injEq] at hv
    exact hv ▸ length_ggmEval hr node
  · obtain ⟨_, _, hls_len, hls_all, hvL, hvR⟩ :=
      (HistreeDesc.wellFormed_iff_of_isFailed_true hf).1 hD
    rcases (evalDesc_failed_eq_some_iff hf node v).1 hv with
      ⟨k, hk, hgk, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · have hcnt : (D.uPath.take k).count true < D.uPath.count true := by
        conv_rhs => rw [← List.take_append_drop k D.uPath, List.drop_eq_getElem_cons hk]
        rw [← List.getD_eq_getElem _ false hk, hgk]
        simp
      have hidx_lt : (D.uPath.take k).count true < D.leftSeeds.length := hls_len ▸ hcnt
      exact length_ggmEval (by rw [List.getD_eq_getElem _ _ hidx_lt]
                               exact hls_all _ (List.getElem_mem hidx_lt)) _
    · exact length_ggmEval hvL _
    · exact length_ggmEval hvR _

/-- On an in-range description (`D.isFailed = false`), `evalDesc` evaluates GGM directly from
`D.rootSeed`. -/
theorem evalDesc_of_isFailed_false {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (hf : D.isFailed = false) (node : List Bool) :
    evalDesc C N D node = some (ggmEval C N D.rootSeed node) := by
  simp [evalDesc, hf]

/-- On a failed description (`D.isFailed = true`), evaluating a proper left sibling
`D.uPath.take k ++ [false]` where `D.uPath[k] = true` returns the stored seed in `D.leftSeeds`. -/
theorem evalDesc_failed_leftSibling {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (hf : D.isFailed = true) {k : ℕ} (hk : k < D.uPath.length)
    (hgk : D.uPath.getD k false = true) :
    evalDesc C N D (D.uPath.take k ++ [false]) =
      some (D.leftSeeds.getD ((D.uPath.take k).count true) []) :=
  (evalDesc_failed_eq_some_iff hf _ _).2 (Or.inl ⟨k, hk, hgk, [], by simp, rfl⟩)

/-- On a failed description (`D.isFailed = true`), evaluating the left or right child of the
failing node `D.uPath` returns `D.vL` or `D.vR`. -/
theorem evalDesc_failed_child {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (hf : D.isFailed = true) (b : Bool) :
    evalDesc C N D (D.uPath ++ [b]) = some (if b then D.vR else D.vL) := by
  cases b
  · exact (evalDesc_failed_eq_some_iff hf _ _).2 (Or.inr (Or.inl ⟨[], by simp, rfl⟩))
  · exact (evalDesc_failed_eq_some_iff hf _ _).2 (Or.inr (Or.inr ⟨[], by simp, rfl⟩))

/-- Any node where `evalDesc` returns `some _` either lies under the root of an in-range
description or extends a left-sibling root or child of `D.uPath` in a failed description. -/
theorem evalDesc_isSome_root_prefix {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    {u : List Bool} (hs : (evalDesc C N D u).isSome = true) :
    (D.isFailed = false ∧ [] <+: u) ∨
    (D.isFailed = true ∧
      ((∃ k < D.uPath.length, D.uPath.getD k false = true ∧
          (D.uPath.take k ++ [false]) <+: u) ∨
       (D.uPath ++ [false]) <+: u ∨
       (D.uPath ++ [true]) <+: u)) := by
  cases hf : D.isFailed
  · exact Or.inl ⟨rfl, List.nil_prefix⟩
  · refine Or.inr ⟨rfl, ?_⟩
    rw [isSome_evalDesc_iff, hf, Bool.true_eq_false, false_or, ← postOrderLt_iff_prefix_cases] at hs
    exact hs

/-- Unconditional output-length bound for `evalDesc`: any returned value has length at most
`N + (encHistreeDesc D).length` (even without `wellFormed`). -/
theorem length_of_evalDesc_eq_some_le {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    {node v : List Bool} (hv : evalDesc C N D node = some v) :
    v.length ≤ N + (encHistreeDesc D).length := by
  cases hf : D.isFailed
  · simp only [evalDesc, hf, Bool.not_false, ↓reduceIte, Option.some.injEq] at hv
    exact hv ▸ (length_ggmEval_le C N D.rootSeed node).trans
      (Nat.add_le_add_left (encHistreeDesc_rootSeed_length_le D) N)
  · rcases (evalDesc_failed_eq_some_iff hf node v).1 hv with
      ⟨_, _, _, π, _, rfl⟩ | ⟨π, _, rfl⟩ | ⟨π, _, rfl⟩
    · exact (length_ggmEval_le C N _ π).trans
        (Nat.add_le_add_left (D.length_getD_leftSeeds_le_enc _) N)
    · exact (length_ggmEval_le C N D.vL π).trans
        (Nat.add_le_add_left (encHistreeDesc_vL_length_le D) N)
    · exact (length_ggmEval_le C N D.vR π).trans
        (Nat.add_le_add_left (encHistreeDesc_vR_length_le D) N)

/-- If `descStopLt Dl De = false`, every node in the domain of `evalDesc C N De` is also in the
domain of `evalDesc C N Dl`. -/
theorem isSome_evalDesc_of_descStopLt_false {C : List Bool → List Bool} {N : ℕ}
    {De Dl : HistreeDesc} (hle : descStopLt Dl De = false) {q : List Bool}
    (hq : (evalDesc C N De q).isSome = true) :
    (evalDesc C N Dl q).isSome = true := by
  rw [isSome_evalDesc_iff] at hq ⊢
  unfold descStopLt at hle
  cases hfl : Dl.isFailed
  · exact Or.inl rfl
  · right
    cases hfe : De.isFailed
    · simp [hfl, hfe] at hle
    · simp only [hfl, hfe, Bool.not_true, Bool.false_or, Bool.true_and] at hle hq
      rcases hq with hbad | hlt
      · exact Bool.noConfusion hbad
      · rcases postOrderLt_trichotomy De.uPath Dl.uPath with heq | hlt' | hgt'
        · exact heq ▸ hlt
        · exact postOrderLt_trans hlt hlt'
        · exact Bool.noConfusion (hgt'.symm.trans hle)

/-- Every index `i < u.count true` corresponds to a position `k < u.length` where `u` has `true`
with exactly `i` preceding `true` entries. -/
theorem exists_index_count_true_eq (u : List Bool) (i : ℕ) (hi : i < u.count true) :
    ∃ k < u.length, u.getD k false = true ∧ (u.take k).count true = i := by
  induction u generalizing i with
  | nil => simp at hi
  | cons b _ ih =>
    cases b
    · obtain ⟨k, hk, hgk, hcnt⟩ := ih i (by simpa using hi)
      exact ⟨k + 1, Nat.succ_lt_succ hk, hgk, by simpa using hcnt⟩
    · cases i with
      | zero => exact ⟨0, Nat.succ_pos _, rfl, rfl⟩
      | succ i =>
        obtain ⟨k, hk, hgk, hcnt⟩ := ih i (by simpa [List.count_cons] using hi)
        exact ⟨k + 1, Nat.succ_lt_succ hk, hgk, by simpa [List.count_cons] using hcnt⟩

/-! ### Polynomial-time certificates for `clampOut`, `ggmEval`, `postOrderLt`, and `evalDesc` -/

/-- `clampOut` is computable in polynomial time when `C` is. -/
theorem computableInPolyTime_clampOut {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {N : γ → ℕ} {v : γ → List Bool} {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hv : ComputableInPolyTime v encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => clampOut (C (par a)) (N a) (v a)) encIn encBits := by
  have _ : ComputableInPolyTime (fun a => C (par a) (v a)) encIn encBits :=
    hC.comp (hpar.prod hv)
  unfold clampOut
  fun_prop

/-- `ggmEval` is computable in polynomial time when `C` is. -/
theorem computableInPolyTime_ggmEval {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {N : γ → ℕ} {seed path : γ → List Bool} {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hseed : ComputableInPolyTime seed encIn encBits)
    (hpath : ComputableInPolyTime path encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => ggmEval (C (par a)) (N a) (seed a) (path a)) encIn encBits := by
  unfold ggmEval
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encBool) (encL := encBits)
    hseed ⟨hpath, ?_, inferInstance, inferInstance⟩ (growth := N) ⟨hN.polyBounded, ?_⟩
  · have _ := computableInPolyTime_clampOut (encIn := encProd (encProd encIn encBits) encBool)
      (C := C) (par := fun p : (γ × List Bool) × Bool => par p.1.1)
      (N := fun p => N p.1.1) (v := fun p => p.1.2) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold ggmStep
    fun_prop
  · intro _ _ _ _
    simp only [encBits_apply, length_ggmStep]
    omega

/-- `postOrderLt` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_postOrderLt {γ : Type} {encIn : γ ↪ List Bool}
    {p₁ p₂ : γ → List Bool}
    (hp₁ : ComputableInPolyTime p₁ encIn encBits)
    (hp₂ : ComputableInPolyTime p₂ encIn encBits) :
    ComputableInPolyTime (fun a => postOrderLt (p₁ a) (p₂ a)) encIn encBool := by
  unfold postOrderLt
  fun_prop

/-- `descStopLt D₁ D₂` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_descStopLt {γ : Type} {encIn : γ ↪ List Bool}
    {D₁ D₂ : γ → HistreeDesc}
    (hD₁ : ComputableInPolyTime D₁ encIn encHistreeDesc)
    (hD₂ : ComputableInPolyTime D₂ encIn encHistreeDesc) :
    ComputableInPolyTime (fun a => descStopLt (D₁ a) (D₂ a)) encIn encBool := by
  unfold descStopLt
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_bits_decide_eq {α : Type} {encIn : α ↪ List Bool}
    {f g : α → List Bool} (hf : ComputableInPolyTime f encIn encBits)
    (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun a => decide (f a = g a)) encIn encBool :=
  ComputableInPolyTime.decide_eq' hf hg

@[local fun_prop]
private theorem computableInPolyTime_optionBits_isSome {α : Type} {encIn : α ↪ List Bool}
    {f : α → Option (List Bool)} (hf : ComputableInPolyTime f encIn (encOption encBits)) :
    ComputableInPolyTime (fun a => (f a).isSome) encIn encBool :=
  ComputableInPolyTime.optionIsSome hf

/-- `evalDesc` is computable in polynomial time when `C` is. -/
theorem computableInPolyTime_evalDesc {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {N : γ → ℕ} {D : γ → HistreeDesc} {node : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hD : ComputableInPolyTime D encIn encHistreeDesc)
    (hnode : ComputableInPolyTime node encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => evalDesc (C (par a)) (N a) (D a) (node a))
      encIn (encOption encBits) := by
  have hdrop : ComputableInPolyTime
      (fun a => (node a).drop ((D a).uPath.length + 1)) encIn encBits := by fun_prop
  have _ := computableInPolyTime_ggmEval (encIn := encIn) hpar hN
    (by fun_prop : ComputableInPolyTime (fun a => (D a).rootSeed) encIn encBits) hnode hC
  have _ := computableInPolyTime_ggmEval (encIn := encIn) hpar hN
    (by fun_prop : ComputableInPolyTime (fun a => (D a).vL) encIn encBits) hdrop hC
  have _ := computableInPolyTime_ggmEval (encIn := encIn) hpar hN
    (by fun_prop : ComputableInPolyTime (fun a => (D a).vR) encIn encBits) hdrop hC
  have hstep : ComputableInPolyTime
      (fun p : γ × EvalScanState => evalLeftStep (C (par p.1)) (N p.1) (D p.1) (node p.1) p.2)
      (encProd encIn encEvalScanState) encEvalScanState := by
    have _ := computableInPolyTime_ggmEval (encIn := encProd encIn encEvalScanState) (C := C)
      (par := fun p : γ × EvalScanState => par p.1) (N := fun p => N p.1)
      (seed := fun p => (D p.1).leftSeeds.getD (((D p.1).uPath.take p.2.step).count true) [])
      (path := fun p => (node p.1).drop (p.2.step + 1))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold evalLeftStep
    dsimp only
    fun_prop
  have _ : ComputableInPolyTime
      (fun a => (evalLeftStep (C (par a)) (N a) (D a) (node a))^[(D a).uPath.length] ⟨0, none⟩)
      encIn encEvalScanState := by
    refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
      (by fun_prop) (by fun_prop) hstep
      (growth := fun a => N a + (encHistreeDesc (D a)).length + 3)
      ⟨by growth_poly, fun a st => ?_⟩
    unfold evalLeftStep
    dsimp only
    split_ifs <;>
      simp only [encEvalScanState_apply, length_encProd, encUnary_apply, encOption_some,
        encOption_none, encBits_apply, List.length_replicate, List.length_cons, List.length_nil]
    all_goals try omega
    have h1 := length_ggmEval_le (C (par a)) (N a)
      ((D a).leftSeeds.getD (((D a).uPath.take st.step).count true) [])
      ((node a).drop (st.step + 1))
    have h2 := (D a).length_getD_leftSeeds_le_enc (((D a).uPath.take st.step).count true)
    omega
  unfold evalDesc
  dsimp only
  fun_prop

end Cslib.Complexity
