/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Simplification
public import CslibFrontier.Init

/-!
# Sibling-clean De Morgan formulas and the truncated Subbotovskaya drop lemma

This module develops the combinatorial formula-cleaning layer for the Komargodski–Raz adaptive
shrinkage correlation bound [KomargodskiRaz2013] on negation-normal-form De Morgan formulas
(`DMFormula`):

1. **Single-variable restriction (`DMFormula.restrictSimplify`):** bottom-up substitution of one
   variable with constant propagation, eliminating every leaf labelled by the restricted variable.
2. **Computable sibling cleaning (`DMFormula.IsSiblingClean`, `DMFormula.siblingClean`):**
   bottom-up elimination of constant children and redundant sibling-literal occurrences
   (`v ∧ G(v) ↦ v ∧ G(1)` and dual `v ∨ G(v) ↦ v ∨ G(0)`), preserving evaluation while never
   increasing `leafSize` or any variable's occurrence count.
3. **Pointwise truncated Subbotovskaya drop lemma (`DMFormula.min_drop_false_add_true_ge`):**
   for every sibling-clean formula `F : DMFormula m` with `2 ≤ F.leafSize` and every variable `v`,
   `min (L - L(F ↾ v=0)) (2 * occ v F) + min (L - L(F ↾ v=1)) (2 * occ v F) ≥ 3 * occ v F`
   [Subbotovskaya1961].

## Main definitions

* `Cslib.Circuits.Formula.Hastad.DMFormula.restrictSimplify`: single-variable restriction with
  constant propagation.
* `Cslib.Circuits.Formula.Hastad.DMFormula.IsSiblingClean`: inductive cleanliness predicate on
  `DMFormula`.
* `Cslib.Circuits.Formula.Hastad.DMFormula.siblingClean`: computable sibling-variable cleaner on
  `DMFormula`.

## Main results

* `Cslib.Circuits.Formula.Hastad.DMFormula.leafSize_restrictSimplify_add_occ_le`: restricting `v`
  drops `leafSize` by at least `occ v`.
* `Cslib.Circuits.Formula.Hastad.DMFormula.min_drop_false_add_true_ge`: pointwise truncated
  Subbotovskaya drop bound on sibling-clean De Morgan formulas [Subbotovskaya1961].

## Implementation notes

* `IsSiblingClean` is defined as an inductive `Prop` predicate rather than a recursive 6-conjunct
  proposition so callers pattern-match directly on the constructors without positional projection
  chains.
* `siblingClean` is implemented through a private invariant-carrying recursion `siblingCleanAux`
  terminating lexicographically on `(F.leafSize, F.nodeSize)`, because simplifying a sibling
  literal strictly decreases `leafSize` while descending into children preserves `leafSize` and
  strictly decreases `nodeSize`.
* Internal binary-gate helpers parameterize over `isOr : Bool` (`mkGate`, `cleanMkGate`) to share
  the dual `and`/`or` proofs without duplication.

## References

* [KomargodskiRaz2013]
* [Subbotovskaya1961]
-/

public section

namespace Cslib.Circuits.Formula.Hastad.DMFormula

open Cslib.BitString Finset Function

variable {m : ℕ}

/-! ### Single-variable restriction -/

/-- Restrict a single variable `v` to `val` and propagate constants bottom-up. -/
@[expose] def restrictSimplify (F : DMFormula m) (v : Fin m) (val : Bool) : DMFormula m :=
  match F with
  | const c => const c
  | lit i neg => if i = v then const (val != neg) else lit i neg
  | and A B =>
      match A.restrictSimplify v val, B.restrictSimplify v val with
      | const false, _ => const false
      | const true, B' => B'
      | _, const false => const false
      | A', const true => A'
      | A', B' => and A' B'
  | or A B =>
      match A.restrictSimplify v val, B.restrictSimplify v val with
      | const true, _ => const true
      | const false, B' => B'
      | _, const true => const true
      | A', const false => A'
      | A', B' => or A' B'

@[local simp] private theorem restrictSimplify_and (A B : DMFormula m) (v : Fin m) (val : Bool) :
    (and A B).restrictSimplify v val =
      mkAndConst (A.restrictSimplify v val) (B.restrictSimplify v val) := by
  dsimp only [restrictSimplify, mkAndConst]
  rcases A.restrictSimplify v val with (_ | _) | _ | _ | _ <;>
    first | rfl | rcases B.restrictSimplify v val with (_ | _) | _ | _ | _ <;> rfl

@[local simp] private theorem restrictSimplify_or (A B : DMFormula m) (v : Fin m) (val : Bool) :
    (or A B).restrictSimplify v val =
      mkOrConst (A.restrictSimplify v val) (B.restrictSimplify v val) := by
  dsimp only [restrictSimplify, mkOrConst]
  rcases A.restrictSimplify v val with (_ | _) | _ | _ | _ <;>
    first | rfl | rcases B.restrictSimplify v val with (_ | _) | _ | _ | _ <;> rfl

/-- Evaluating `F.restrictSimplify v val` at `x` equals evaluating `F` at `update x v val`. -/
@[simp] theorem eval_restrictSimplify (F : DMFormula m) (v : Fin m) (val : Bool)
    (x : BitString m) :
    (F.restrictSimplify v val).eval x = F.eval (Function.update x v val) := by
  induction F with
  | const _ => rfl
  | lit i _ => by_cases h : i = v <;> simp [restrictSimplify, h]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [eval_mkAndConst, eval_mkOrConst, ihA, ihB]

/-- Restricting `v` removes every leaf labelled by `v`, decreasing `leafSize` by at least
`occ v`. -/
theorem leafSize_restrictSimplify_add_occ_le (F : DMFormula m) (v : Fin m) (val : Bool) :
    (F.restrictSimplify v val).leafSize + F.occ v ≤ F.leafSize := by
  induction F with
  | const _ => exact Nat.le_refl 0
  | lit i _ => by_cases h : i = v <;> simp [restrictSimplify, h]
  | and _ _ ihA ihB =>
    exact (restrictSimplify_and _ _ _ _ ▸ Nat.add_le_add_right (leafSize_mkAndConst_le _ _) _).trans
      ((Nat.add_add_add_comm _ _ _ _).trans_le (Nat.add_le_add ihA ihB))
  | or _ _ ihA ihB =>
    exact (restrictSimplify_or _ _ _ _ ▸ Nat.add_le_add_right (leafSize_mkOrConst_le _ _) _).trans
      ((Nat.add_add_add_comm _ _ _ _).trans_le (Nat.add_le_add ihA ihB))

/-- Restricting `v` never increases `leafSize`. -/
theorem leafSize_restrictSimplify_le (F : DMFormula m) (v : Fin m) (val : Bool) :
    (F.restrictSimplify v val).leafSize ≤ F.leafSize :=
  Nat.le_of_add_right_le (leafSize_restrictSimplify_add_occ_le F v val)

/-- Restricting `v` eliminates all occurrences of `v`. -/
@[simp] theorem occ_restrictSimplify_self (F : DMFormula m) (v : Fin m) (val : Bool) :
    (F.restrictSimplify v val).occ v = 0 := by
  induction F with
  | const _ => rfl
  | lit i _ => by_cases h : i = v <;> simp [restrictSimplify, h]
  | and A B ihA ihB =>
    simpa [ihA, ihB] using occ_mkAndConst_le v (A.restrictSimplify v val) (B.restrictSimplify v val)
  | or A B ihA ihB =>
    simpa [ihA, ihB] using occ_mkOrConst_le v (A.restrictSimplify v val) (B.restrictSimplify v val)

/-- Restricting `v` never increases the occurrence count of any variable `w`. -/
theorem occ_restrictSimplify_le (F : DMFormula m) (v w : Fin m) (val : Bool) :
    (F.restrictSimplify v val).occ w ≤ F.occ w := by
  induction F with
  | const _ => exact Nat.le_refl 0
  | lit i _ => by_cases h : i = v <;> simp [restrictSimplify, h]
  | and _ _ ihA ihB =>
    exact restrictSimplify_and _ _ _ _ ▸ (occ_mkAndConst_le w _ _).trans (Nat.add_le_add ihA ihB)
  | or _ _ ihA ihB =>
    exact restrictSimplify_or _ _ _ _ ▸ (occ_mkOrConst_le w _ _).trans (Nat.add_le_add ihA ihB)

/-! ### Sibling cleanliness and computable sibling cleaning -/

/-- A node-count measure used only for lexicographic termination of `siblingClean`. -/
private def nodeSize : DMFormula m → ℕ
  | const _ => 1
  | lit _ _ => 1
  | and A B => 1 + A.nodeSize + B.nodeSize
  | or A B => 1 + A.nodeSize + B.nodeSize

/-- An NNF formula is *sibling-clean* when no internal gate has a constant child and whenever one
child of an internal gate is a literal `lit v p`, variable `v` does not occur in the sibling. -/
inductive IsSiblingClean : DMFormula m → Prop
  | const (c : Bool) : IsSiblingClean (const c)
  | lit (i : Fin m) (neg : Bool) : IsSiblingClean (lit i neg)
  | and {A B : DMFormula m}
      (left : A.IsSiblingClean) (right : B.IsSiblingClean)
      (left_ne_const : ∀ c, A ≠ const c) (right_ne_const : ∀ c, B ≠ const c)
      (right_occ_eq_zero : ∀ v p, A = lit v p → B.occ v = 0)
      (left_occ_eq_zero : ∀ v p, B = lit v p → A.occ v = 0) :
      IsSiblingClean (and A B)
  | or {A B : DMFormula m}
      (left : A.IsSiblingClean) (right : B.IsSiblingClean)
      (left_ne_const : ∀ c, A ≠ const c) (right_ne_const : ∀ c, B ≠ const c)
      (right_occ_eq_zero : ∀ v p, A = lit v p → B.occ v = 0)
      (left_occ_eq_zero : ∀ v p, B = lit v p → A.occ v = 0) :
      IsSiblingClean (or A B)

/-- Non-constant sibling-clean formulas have at least one literal leaf. -/
theorem one_le_leafSize_of_isSiblingClean {F : DMFormula m}
    (hc : F.IsSiblingClean) (hnc : ∀ c, F ≠ const c) : 1 ≤ F.leafSize := by
  cases hc with
  | const c => exact (hnc c rfl).elim
  | lit _ _ => exact le_rfl
  | and hA _ hncA _ _ _ | or hA _ hncA _ _ _ =>
    exact Nat.le_add_right_of_le (one_le_leafSize_of_isSiblingClean hA hncA)

/-- Named cleanliness fields extracted from an internal binary gate (`and` or `or`). -/
private structure GateClean (A B : DMFormula m) : Prop where
  left : A.IsSiblingClean
  right : B.IsSiblingClean
  left_ne_const : ∀ c, A ≠ const c
  right_ne_const : ∀ c, B ≠ const c
  right_occ_eq_zero : ∀ v p, A = lit v p → B.occ v = 0
  left_occ_eq_zero : ∀ v p, B = lit v p → A.occ v = 0

private abbrev mkGate (isOr : Bool) (A B : DMFormula m) : DMFormula m :=
  if isOr then or A B else and A B

private abbrev cleanMkGate (isOr : Bool) (A B : DMFormula m) : DMFormula m :=
  if isOr then mkOrConst A B else mkAndConst A B

private theorem gateClean_of_mkGate {isOr : Bool} {A B : DMFormula m}
    (hc : (mkGate isOr A B).IsSiblingClean) : GateClean A B := by
  cases isOr <;> cases hc <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

@[local simp] private theorem leafSize_mkGate (isOr : Bool) (A B : DMFormula m) :
    (mkGate isOr A B).leafSize = A.leafSize + B.leafSize := by
  cases isOr <;> rfl

@[local simp] private theorem occ_mkGate (isOr : Bool) (v : Fin m) (A B : DMFormula m) :
    (mkGate isOr A B).occ v = A.occ v + B.occ v := by
  cases isOr <;> rfl

private theorem restrictSimplify_mkGate (isOr : Bool) (A B : DMFormula m)
    (v : Fin m) (val : Bool) :
    (mkGate isOr A B).restrictSimplify v val =
      cleanMkGate isOr (A.restrictSimplify v val) (B.restrictSimplify v val) := by
  cases isOr <;> simp [mkGate, cleanMkGate]

private theorem eval_mkGate_comm (isOr : Bool) (A B : DMFormula m) (x : BitString m) :
    (mkGate isOr A B).eval x = (mkGate isOr B A).eval x := by
  cases isOr <;> simp [mkGate, Bool.and_comm, Bool.or_comm]

private theorem eval_gate_lit_restrictSimplify (isOr : Bool) (v : Fin m) (p : Bool)
    (B : DMFormula m) (x : BitString m) :
    (mkGate isOr (lit v p) (B.restrictSimplify v (p == isOr))).eval x =
      (mkGate isOr (lit v p) B).eval x := by
  by_cases h : x v = (p == isOr)
  · rw [← h]
    cases isOr <;> simp [mkGate]
  · have hlit : (x v != p) = isOr := by
      cases isOr <;> cases p <;> cases hx : x v <;> first | rfl | exact absurd hx h
    cases isOr <;> simp [mkGate, hlit]

private theorem occ_eq_zero_symm_lit {v u : Fin m} {p q : Bool} (h : (lit u q).occ v = 0) :
    (lit v p).occ u = 0 := by
  simpa only [occ_lit, eq_comm (a := v) (b := u)] using h

private structure CleanRes (F : DMFormula m) where
  val : DMFormula m
  leaf_le : val.leafSize ≤ F.leafSize
  eval_eq : ∀ x, val.eval x = F.eval x
  occ_le : ∀ v, val.occ v ≤ F.occ v
  clean : val.IsSiblingClean

section CleanResConstructors

variable (isOr : Bool) {A B : DMFormula m}

private def CleanRes.commGate (r : CleanRes (mkGate isOr B A)) : CleanRes (mkGate isOr A B) where
  val := r.val
  leaf_le := r.leaf_le.trans_eq (by rw [leafSize_mkGate, leafSize_mkGate, Nat.add_comm])
  eval_eq x := (r.eval_eq x).trans (eval_mkGate_comm isOr B A x)
  occ_le v := (r.occ_le v).trans_eq (by rw [occ_mkGate, occ_mkGate, Nat.add_comm])
  clean := r.clean

private def CleanRes.of_gate_annih_left (rA : CleanRes A) (hA : rA.val = const isOr) :
    CleanRes (mkGate isOr A B) where
  val := const isOr
  leaf_le := Nat.zero_le _
  eval_eq x := by cases isOr <;> simp [mkGate, ← rA.eval_eq, hA]
  occ_le _ := Nat.zero_le _
  clean := .const isOr

private def CleanRes.of_gate_id_left (rA : CleanRes A) (rB : CleanRes B)
    (hA : rA.val = const (!isOr)) : CleanRes (mkGate isOr A B) where
  val := rB.val
  leaf_le := (Nat.le_add_left_of_le rB.leaf_le).trans_eq (leafSize_mkGate isOr A B).symm
  eval_eq x := by cases isOr <;> simp [mkGate, ← rA.eval_eq, ← rB.eval_eq, hA]
  occ_le v := (Nat.le_add_left_of_le (rB.occ_le v)).trans_eq (occ_mkGate isOr v A B).symm
  clean := rB.clean

private def CleanRes.of_gate_clean (rA : CleanRes A) (rB : CleanRes B)
    (hncA : ∀ c, rA.val ≠ const c) (hncB : ∀ c, rB.val ≠ const c)
    (hdA : ∀ v p, rA.val = lit v p → rB.val.occ v = 0)
    (hdB : ∀ v p, rB.val = lit v p → rA.val.occ v = 0) : CleanRes (mkGate isOr A B) where
  val := mkGate isOr rA.val rB.val
  leaf_le := (leafSize_mkGate isOr _ _).trans_le <|
    (Nat.add_le_add rA.leaf_le rB.leaf_le).trans_eq (leafSize_mkGate isOr A B).symm
  eval_eq x := by cases isOr <;> simp [mkGate, rA.eval_eq, rB.eval_eq]
  occ_le v := (occ_mkGate isOr v _ _).trans_le <|
    (Nat.add_le_add (rA.occ_le v) (rB.occ_le v)).trans_eq (occ_mkGate isOr v A B).symm
  clean := by
    cases isOr
    · exact .and rA.clean rB.clean hncA hncB hdA hdB
    · exact .or rA.clean rB.clean hncA hncB hdA hdB

private def CleanRes.lift_gate_left_lit (rA : CleanRes A) (rB : CleanRes B)
    {v : Fin m} {p : Bool} (hA : rA.val = lit v p)
    (rR : CleanRes (mkGate isOr (lit v p) (rB.val.restrictSimplify v (p == isOr)))) :
    CleanRes (mkGate isOr A B) where
  val := rR.val
  leaf_le := rR.leaf_le.trans <| (leafSize_mkGate isOr _ _).trans_le <|
    (Nat.add_le_add (hA ▸ rA.leaf_le)
      ((leafSize_restrictSimplify_le _ _ _).trans rB.leaf_le)).trans_eq
      (leafSize_mkGate isOr A B).symm
  eval_eq x := by
    rw [rR.eval_eq x, eval_gate_lit_restrictSimplify, ← hA]
    cases isOr <;> simp [mkGate, rA.eval_eq, rB.eval_eq]
  occ_le w := (rR.occ_le w).trans <| (occ_mkGate isOr w _ _).trans_le <|
    (Nat.add_le_add (hA ▸ rA.occ_le w)
      ((occ_restrictSimplify_le _ _ _ _).trans (rB.occ_le w))).trans_eq
      (occ_mkGate isOr w A B).symm
  clean := rR.clean

private def CleanRes.combineNonConst (rA : CleanRes A) (rB : CleanRes B)
    (hncA : ∀ c, rA.val ≠ const c) (hncB : ∀ c, rB.val ≠ const c)
    (rec : ∀ G : DMFormula m, G.leafSize < (mkGate isOr A B).leafSize → CleanRes G) :
    CleanRes (mkGate isOr A B) :=
  match hA : rA.val with
  | const c => (hncA c hA).elim
  | lit v p =>
    -- Left child is a literal: simplify `v` out of `rB.val` if it occurs there.
    if hv : 0 < rB.val.occ v then
      have hdec : (mkGate isOr (lit v p) (rB.val.restrictSimplify v (p == isOr))).leafSize <
          (mkGate isOr A B).leafSize :=
        (leafSize_mkGate isOr _ _).trans_lt <|
          (Nat.add_lt_add_of_le_of_lt (hA ▸ rA.leaf_le)
            ((Nat.lt_add_of_pos_right hv).trans_le
              ((leafSize_restrictSimplify_add_occ_le _ _ _).trans rB.leaf_le))).trans_eq
            (leafSize_mkGate isOr A B).symm
      CleanRes.lift_gate_left_lit isOr rA rB hA (rec _ hdec)
    else
      have hB0 : rB.val.occ v = 0 := Nat.eq_zero_of_not_pos hv
      CleanRes.of_gate_clean isOr rA rB hncA hncB
        (fun _ _ h => by cases hA.symm.trans h; exact hB0)
        (fun _ _ h => hA ▸ occ_eq_zero_symm_lit (h ▸ hB0))
  | and _ _ | or _ _ =>
    match hB : rB.val with
    | const c => (hncB c hB).elim
    | lit v p =>
      -- Right child is a literal: simplify `v` out of `rA.val` if it occurs there.
      if hv : 0 < rA.val.occ v then
        have hdec : (mkGate isOr (lit v p) (rA.val.restrictSimplify v (p == isOr))).leafSize <
            (mkGate isOr A B).leafSize :=
          (leafSize_mkGate isOr _ _).trans_lt <|
            (Nat.add_lt_add_of_le_of_lt (hB ▸ rB.leaf_le)
              ((Nat.lt_add_of_pos_right hv).trans_le
                ((leafSize_restrictSimplify_add_occ_le _ _ _).trans rA.leaf_le))).trans_eq
              ((Nat.add_comm _ _).trans (leafSize_mkGate isOr A B).symm)
        (CleanRes.lift_gate_left_lit isOr rB rA hB (rec _ hdec)).commGate isOr
      else
        have hA0 : rA.val.occ v = 0 := Nat.eq_zero_of_not_pos hv
        CleanRes.of_gate_clean isOr rA rB hncA hncB
          (fun _ _ h => by cases hA.symm.trans h)
          (fun _ _ h => by cases hB.symm.trans h; exact hA0)
    | and _ _ | or _ _ =>
      CleanRes.of_gate_clean isOr rA rB hncA hncB
        (fun _ _ h => by cases hA.symm.trans h)
        (fun _ _ h => by cases hB.symm.trans h)

private def CleanRes.combineGate (rA : CleanRes A) (rB : CleanRes B)
    (rec : ∀ G : DMFormula m, G.leafSize < (mkGate isOr A B).leafSize → CleanRes G) :
    CleanRes (mkGate isOr A B) :=
  match hA : rA.val with
  | const c =>
    if hc : c = isOr then CleanRes.of_gate_annih_left isOr rA (hc ▸ hA)
    else CleanRes.of_gate_id_left isOr rA rB
      (by cases c <;> cases isOr <;> first | exact (hc rfl).elim | exact hA)
  | lit _ _ | and _ _ | or _ _ =>
    have hncA : ∀ c, rA.val ≠ const c := fun _ hc => by cases hA.symm.trans hc
    match hB : rB.val with
    | const c =>
      if hc : c = isOr then (CleanRes.of_gate_annih_left isOr rB (hc ▸ hB)).commGate isOr
      else (CleanRes.of_gate_id_left isOr rB rA
        (by cases c <;> cases isOr <;> first | exact (hc rfl).elim | exact hB)).commGate isOr
    | lit _ _ | and _ _ | or _ _ =>
      have hncB : ∀ c, rB.val ≠ const c := fun _ hc => by cases hB.symm.trans hc
      CleanRes.combineNonConst isOr rA rB hncA hncB rec

end CleanResConstructors

private theorem lex_lt_of_le_lt {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ ≤ a₂) (h2 : b₁ < b₂) :
    Prod.Lex (· < ·) (· < ·) (a₁, b₁) (a₂, b₂) :=
  h1.lt_or_eq.elim (Prod.Lex.left _ _) (· ▸ Prod.Lex.right _ h2)

/-- Bundled computable sibling-variable cleaner carrying its invariants across recursion on
`(F.leafSize, F.nodeSize)`. -/
private def siblingCleanAux (F : DMFormula m) : CleanRes F :=
  match F with
  | const c => ⟨const c, le_rfl, fun _ => rfl, fun _ => le_rfl, .const c⟩
  | lit i pos => ⟨lit i pos, le_rfl, fun _ => rfl, fun _ => le_rfl, .lit i pos⟩
  | and A B =>
    CleanRes.combineGate false (siblingCleanAux A) (siblingCleanAux B)
      (fun G _ => siblingCleanAux G)
  | or A B =>
    CleanRes.combineGate true (siblingCleanAux A) (siblingCleanAux B)
      (fun G _ => siblingCleanAux G)
termination_by (F.leafSize, F.nodeSize)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.left _ _ ‹_›
    | exact lex_lt_of_le_lt (Nat.le_add_right _ _)
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left Nat.one_pos) (Nat.le_add_right _ _))
    | exact lex_lt_of_le_lt (Nat.le_add_left _ _)
        (Nat.lt_add_of_pos_left (Nat.add_pos_left Nat.one_pos _))

/-- Computable sibling-variable cleaner on `DMFormula m`: removes all internal constants and
simplifies sibling-literal occurrences `v ∧ G(v) ↦ v ∧ G(1)` and `v ∨ G(v) ↦ v ∨ G(0)`. -/
def siblingClean (F : DMFormula m) : DMFormula m :=
  (siblingCleanAux F).val

/-- `siblingClean` never increases leaf size. -/
theorem leafSize_siblingClean_le (F : DMFormula m) : F.siblingClean.leafSize ≤ F.leafSize :=
  (siblingCleanAux F).leaf_le

/-- `siblingClean` preserves semantic evaluation on every input. -/
@[simp] theorem eval_siblingClean (F : DMFormula m) (x : BitString m) :
    F.siblingClean.eval x = F.eval x :=
  (siblingCleanAux F).eval_eq x

/-- `siblingClean` never increases any variable's occurrence count. -/
theorem occ_siblingClean_le (F : DMFormula m) (v : Fin m) : F.siblingClean.occ v ≤ F.occ v :=
  (siblingCleanAux F).occ_le v

/-- The output of `siblingClean` is always sibling-clean. -/
theorem isSiblingClean_siblingClean (F : DMFormula m) : F.siblingClean.IsSiblingClean :=
  (siblingCleanAux F).clean

/-! ### Pointwise truncated Subbotovskaya drop lemma -/

private theorem leafSize_cleanMkGate_const (isOr isLeft c : Bool) (A : DMFormula m) :
    (if isLeft then cleanMkGate isOr (const c) A else cleanMkGate isOr A (const c)).leafSize =
      if c = isOr then 0 else A.leafSize := by
  cases isLeft
  · cases isOr <;> cases c <;> rcases A with (_ | _) | _ | _ | _ <;> rfl
  · cases isOr <;> cases c <;> rfl

private theorem drop_cleanMkGate_ge (isOr : Bool) (A B : DMFormula m) (v : Fin m) (b : Bool) :
    (A.leafSize - (A.restrictSimplify v b).leafSize) +
      (B.leafSize - (B.restrictSimplify v b).leafSize) ≤
      (mkGate isOr A B).leafSize - ((mkGate isOr A B).restrictSimplify v b).leafSize := by
  have hmk : ((mkGate isOr A B).restrictSimplify v b).leafSize ≤
      (A.restrictSimplify v b).leafSize + (B.restrictSimplify v b).leafSize := by
    cases isOr
    · exact restrictSimplify_and A B v b ▸ leafSize_mkAndConst_le _ _
    · exact restrictSimplify_or A B v b ▸ leafSize_mkOrConst_le _ _
  rw [leafSize_mkGate]
  refine Nat.le_sub_of_add_le ((Nat.add_le_add_left hmk _).trans_eq ?_)
  rw [Nat.add_add_add_comm, Nat.sub_add_cancel (leafSize_restrictSimplify_le A v b),
    Nat.sub_add_cancel (leafSize_restrictSimplify_le B v b)]

private theorem min_drop_gate_lit (isOr isLeft : Bool) {G : DMFormula m} {i : Fin m} {p : Bool}
    (hG1 : 1 ≤ G.leafSize) (hGo : G.occ i = 0) :
    let F := if isLeft then mkGate isOr (lit i p) G else mkGate isOr G (lit i p)
    3 * F.occ i ≤
      min (F.leafSize - (F.restrictSimplify i false).leafSize) (2 * F.occ i) +
      min (F.leafSize - (F.restrictSimplify i true).leafSize) (2 * F.occ i) := by
  intro F
  have hocc : F.occ i = 1 := by cases isLeft <;> simp [F, hGo]
  have hL : F.leafSize = G.leafSize + 1 := by cases isLeft <;> simp [F, Nat.add_comm]
  have hR (b : Bool) : (F.restrictSimplify i b).leafSize =
      if (b != p) = isOr then 0 else (G.restrictSimplify i b).leafSize := by
    have hlit : (lit i p).restrictSimplify i b = const (b != p) := by
      simp only [restrictSimplify, ↓reduceIte]
    have hconst := leafSize_cleanMkGate_const isOr isLeft (b != p) (G.restrictSimplify i b)
    cases isLeft <;>
      simpa only [F, Bool.false_eq_true, ↓reduceIte, restrictSimplify_mkGate, hlit] using hconst
  have h1 (b : Bool) : 1 ≤ min (G.leafSize + 1 - (G.restrictSimplify i b).leafSize) (2 * 1) :=
    le_min (Nat.le_sub_of_add_le' (Nat.succ_le_succ (leafSize_restrictSimplify_le G i b)))
      (Nat.le_succ 1)
  have h2 : 2 ≤ min (G.leafSize + 1 - 0) (2 * 1) := le_min (Nat.succ_le_succ hG1) le_rfl
  rw [hocc, hL, hR false, hR true]
  by_cases hp : p = isOr
  · simp only [Bool.false_bne, Bool.true_bne, hp, ↓reduceIte, Bool.not_eq_self]
    exact (Nat.add_le_add h2 (h1 true) : 2 + 1 ≤ _)
  · have hnp : (!p) = isOr := by cases p <;> cases isOr <;> first | rfl | exact absurd rfl hp
    simp only [Bool.false_bne, Bool.true_bne, hp, hnp, ↓reduceIte]
    exact (Nat.add_le_add (h1 false) h2 : 1 + 2 ≤ _)

private theorem min_drop_combine {dF0 dF1 dA0 dA1 dB0 dB1 oA oB : ℕ}
    (hd0 : dA0 + dB0 ≤ dF0) (hd1 : dA1 + dB1 ≤ dF1)
    (hA : 3 * oA ≤ min dA0 (2 * oA) + min dA1 (2 * oA))
    (hB : 3 * oB ≤ min dB0 (2 * oB) + min dB1 (2 * oB)) :
    3 * (oA + oB) ≤ min dF0 (2 * (oA + oB)) + min dF1 (2 * (oA + oB)) := by
  have hle {a c e : ℕ} (h : a + c ≤ e) :
      min a (2 * oA) + min c (2 * oB) ≤ min e (2 * (oA + oB)) :=
    le_min ((Nat.add_le_add (min_le_left _ _) (min_le_left _ _)).trans h)
      (Nat.mul_add 2 oA oB ▸ Nat.add_le_add (min_le_right _ _) (min_le_right _ _))
  exact (Nat.mul_add 3 oA oB).trans_le <| (Nat.add_le_add hA hB).trans <|
    (Nat.add_add_add_comm _ _ _ _).trans_le (Nat.add_le_add (hle hd0) (hle hd1))

private theorem min_drop_gate_step (isOr : Bool) {A B : DMFormula m} (v : Fin m)
    (hc : (mkGate isOr A B).IsSiblingClean)
    (ihA : A.IsSiblingClean → (∀ p, A ≠ lit v p) → 3 * A.occ v ≤
      min (A.leafSize - (A.restrictSimplify v false).leafSize) (2 * A.occ v) +
      min (A.leafSize - (A.restrictSimplify v true).leafSize) (2 * A.occ v))
    (ihB : B.IsSiblingClean → (∀ p, B ≠ lit v p) → 3 * B.occ v ≤
      min (B.leafSize - (B.restrictSimplify v false).leafSize) (2 * B.occ v) +
      min (B.leafSize - (B.restrictSimplify v true).leafSize) (2 * B.occ v)) :
    3 * (mkGate isOr A B).occ v ≤
      min ((mkGate isOr A B).leafSize - ((mkGate isOr A B).restrictSimplify v false).leafSize)
          (2 * (mkGate isOr A B).occ v) +
      min ((mkGate isOr A B).leafSize - ((mkGate isOr A B).restrictSimplify v true).leafSize)
          (2 * (mkGate isOr A B).occ v) := by
  have hg := gateClean_of_mkGate hc
  rcases em (∃ p, A = lit v p) with ⟨p, rfl⟩ | hA
  · exact min_drop_gate_lit isOr true (one_le_leafSize_of_isSiblingClean hg.right hg.right_ne_const)
      (hg.right_occ_eq_zero v p rfl)
  rcases em (∃ q, B = lit v q) with ⟨q, rfl⟩ | hB
  · exact min_drop_gate_lit isOr false (one_le_leafSize_of_isSiblingClean hg.left hg.left_ne_const)
      (hg.left_occ_eq_zero v q rfl)
  rw [occ_mkGate]
  exact min_drop_combine (drop_cleanMkGate_ge isOr A B v false)
    (drop_cleanMkGate_ge isOr A B v true)
    (ihA hg.left fun p h => hA ⟨p, h⟩) (ihB hg.right fun q h => hB ⟨q, h⟩)

private theorem min_drop_of_ne_lit {F : DMFormula m} (hc : F.IsSiblingClean) (v : Fin m)
    (hnl : ∀ p, F ≠ lit v p) :
    3 * F.occ v ≤
      min (F.leafSize - (F.restrictSimplify v false).leafSize) (2 * F.occ v) +
      min (F.leafSize - (F.restrictSimplify v true).leafSize) (2 * F.occ v) := by
  induction F with
  | const _ => exact Nat.zero_le _
  | lit i p =>
    simp only [occ_lit, show i ≠ v from fun h => hnl p (h ▸ rfl), ↓reduceIte, mul_zero]
    exact Nat.zero_le _
  | and _ _ ihA ihB => exact min_drop_gate_step false v hc ihA ihB
  | or _ _ ihA ihB => exact min_drop_gate_step true v hc ihA ihB

/-- **Pointwise truncated Subbotovskaya drop lemma**: for any sibling-clean NNF formula `F` with
`2 ≤ F.leafSize` and any variable `v`, the two single-bit drops truncated at `2 * F.occ v` sum to
at least `3 * F.occ v` ([Subbotovskaya1961]). -/
theorem min_drop_false_add_true_ge {F : DMFormula m} (hc : F.IsSiblingClean)
    (hL : 2 ≤ F.leafSize) (v : Fin m) :
    3 * F.occ v ≤
      min (F.leafSize - (F.restrictSimplify v false).leafSize) (2 * F.occ v) +
      min (F.leafSize - (F.restrictSimplify v true).leafSize) (2 * F.occ v) :=
  min_drop_of_ne_lit hc v fun p h => by simp [h] at hL

end Cslib.Circuits.Formula.Hastad.DMFormula
