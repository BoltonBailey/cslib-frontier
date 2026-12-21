/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive
public import CslibFrontier.Foundations.Data.BitString.CyclicDifference

/-!
# Finite crossover gadgets

This module verifies the conjunctions in [DvorakKupec2015], §4, printed pp. 440–441,
Figure 1. Ports `0,1,2,3` correspond to the cyclic boundary order `v₁,v₂,v₃,v₄`.
Figure 1(a) uses `R(m,v₃,v₄,v₁)`, `R(v₃,m̄,v₁,v̄₂)`, `N(m,m̄)`, `N(v̄₂,v₂)`;
Figure 1(b) uses `NEAR-CROSS(v₁,v₂,m,v₄)`, `NEAR-CROSS(v₃,v₄,m,v₂)`.
These are actual `CSP.PPGadget` bodies, with exact scope widths and existential auxiliaries.

Only finite relation semantics is proved here: no embedding, planar substitution, normalization
from non-delta-matroids (the source's Lemma 6, stated without proof), hardness or runtime
certificate is supplied. No expressibility theorem is assumed.

## Main definitions

* `Cslib.BitString.cross`, `Cslib.BitString.nearCross`: ordered four-port relations.
* `Cslib.BitString.IsStandardizedInconsistent`: the hypothesis on Figure 1(a)'s relation.
* `Cslib.BitString.standardizedRelation`: all eight possible standardized relations.
* `Cslib.Logic.PL.CSP.Crossover.figureOneA`: Figure 1(a) as a primitive-positive gadget.
* `Cslib.Logic.PL.CSP.Crossover.figureOneB`: Figure 1(b) as a primitive-positive gadget.

## Main results

* `Cslib.BitString.isStandardizedInconsistent_iff`: exhaustive three-bit classification.
* `Cslib.Logic.PL.CSP.Crossover.figureOneA_target`: the first target is CROSS or NEAR-CROSS.
-/

public section

namespace Cslib.BitString

/-- CROSS connects opposite ports in cyclic order: `0=2` and `1=3`. -/
@[expose] def cross : Set (Fin 4 → Bool) := {x | x 0 = x 2 ∧ x 1 = x 3}

instance : DecidablePred (· ∈ cross) := fun _ =>
  inferInstanceAs (Decidable (_ = _ ∧ _ = _))

/-- NEAR-CROSS adds `0001` and `1110` to CROSS, in the same cyclic port order. -/
@[expose] def nearCross : Set (Fin 4 → Bool) :=
  {x | x ∈ cross ∨ (x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 ≠ x 3)}

instance : DecidablePred (· ∈ nearCross) := fun _ =>
  inferInstanceAs (Decidable (_ ∈ cross ∨ (_ = _ ∧ _ = _ ∧ _ ≠ _)))

/-- Standardized inconsistency in [DvorakKupec2015], §4, printed p. 440.
The relation is self-complementary, contains CROSS, and has only the specified tuples. -/
@[expose] def IsStandardizedInconsistent (R : Set (Fin 4 → Bool)) : Prop :=
  IsSelfComplementary R ∧ cross ⊆ R ∧
    ∀ x ∈ R, x 0 = x 1 ∨ (x 0 = x 2 ∧ x 0 ≠ x 1 ∧ x 1 = x 3)

/-- The eight standardized relations. Bits `p,q,r` select the complementary pairs
`0001/1110`, `0010/1101`, `0011/1100`, respectively, in addition to CROSS. -/
@[expose] def standardizedRelation (p q r : Bool) : Set (Fin 4 → Bool) :=
  {x | x ∈ cross ∨ (x 0 = x 1 ∧
    ((x 2 = x 0 ∧ x 3 ≠ x 0 ∧ p = true) ∨
     (x 2 ≠ x 0 ∧ x 3 = x 0 ∧ q = true) ∨
     (x 2 ≠ x 0 ∧ x 3 ≠ x 0 ∧ r = true)))}

instance instDecidableStandardizedRelation (p q r : Bool) :
    DecidablePred (· ∈ standardizedRelation p q r) := fun _ => by
  unfold standardizedRelation
  infer_instance

private theorem tuple_eq (x : Fin 4 → Bool) : x = ![x 0, x 1, x 2, x 3] :=
  funext (Fin.cases rfl <| Fin.cases rfl <| Fin.cases rfl <| Fin.cases rfl fun i => i.elim0)

private theorem forall_fin4 {P : (Fin 4 → Bool) → Prop}
    (h : ∀ a b c d : Bool, P ![a, b, c, d]) (x : Fin 4 → Bool) : P x :=
  tuple_eq x ▸ h (x 0) (x 1) (x 2) (x 3)

/-- The three optional complementary pairs exhaust the standardized condition. -/
theorem isStandardizedInconsistent_iff (R : Set (Fin 4 → Bool)) :
    IsStandardizedInconsistent R ↔ ∃ p q r, R = standardizedRelation p q r := by
  have hstd (p q r : Bool) : IsStandardizedInconsistent (standardizedRelation p q r) :=
    ⟨forall_fin4 (by cases p <;> cases q <;> cases r <;> decide), fun _ => Or.inl,
      forall_fin4 (by cases p <;> cases q <;> cases r <;> decide)⟩
  refine ⟨fun ⟨hc, hin, hout⟩ => ?_, fun ⟨p, q, r, h⟩ => h ▸ hstd p q r⟩
  classical
  have hnot : ∀ a b c d : Bool, (fun i => !(![a, b, c, d] i)) = ![!a, !b, !c, !d] := by decide
  refine ⟨decide (![false, false, false, true] ∈ R), decide (![false, false, true, false] ∈ R),
    decide (![false, false, true, true] ∈ R), Set.ext <| forall_fin4 fun a b c d => ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> first
    | exact iff_of_true (hin (by decide)) (Or.inl (by decide))
    | exact iff_of_false (mt (hout _) (by decide)) (mt ((hstd _ _ _).2.2 _) (by decide))
    | solve | simp [standardizedRelation, cross]
    | rw [hc, hnot]
      simp [standardizedRelation, cross]

end Cslib.BitString

namespace Cslib.Logic.PL.CSP.Crossover

open Cslib.BitString

/-- A common Boolean complement makes each of the language's relations self-complementary. -/
theorem isSelfComplementary_of_hasComplement {Rel : Type} {ar : Rel → ℕ}
    {s : Rel → List Bool → Bool}
    (hnot : HasPolymorphism ar s (fun a : Fin 1 → Bool => !(a 0))) (r : Rel) :
    IsSelfComplementary (booleanRelation ar s r) := fun x =>
  ⟨fun hx => hnot r (fun _ => x) (fun _ => hx),
    fun hx => by simpa only [Bool.not_not] using hnot r (fun _ i => !(x i)) (fun _ => hx)⟩

/-- The alphabet for Figure 1(a): the given four-ary relation and binary disequality. -/
inductive Symbol where
  /-- The standardized relation. -/
  | relation
  /-- Boolean disequality. -/
  | disequality
  deriving DecidableEq

/-- Declared widths of the two Figure 1(a) symbols. -/
@[expose] def arity : Symbol → ℕ
  | .relation => 4
  | .disequality => 2

/-- Width-guarded interpretation of the given relation and Boolean disequality. -/
@[expose] def sem (R : Set (Fin 4 → Bool)) [DecidablePred (· ∈ R)] :
    Symbol → List Bool → Bool
  | .relation, [a, b, c, d] => decide (![a, b, c, d] ∈ R)
  | .disequality, [a, b] => decide (a ≠ b)
  | _, _ => false

/-- The ordered relation symbol reads its canonical tuple without changing any coordinate. -/
theorem sem_relation (R : Set (Fin 4 → Bool)) [DecidablePred (· ∈ R)]
    (x : Fin 4 → Bool) : sem R .relation (List.ofFn x) = true ↔ x ∈ R := by
  simp [sem, List.ofFn_succ, ← tuple_eq]

/-- The binary symbol has exactly disequality semantics in its original argument order. -/
theorem sem_disequality (R : Set (Fin 4 → Bool)) [DecidablePred (· ∈ R)]
    (x : Fin 2 → Bool) : sem R .disequality (List.ofFn x) = true ↔ x 0 ≠ x 1 := by
  simp [sem, List.ofFn_succ]

/-- Figure 1(a)'s four constraints. Auxiliary indices `0,1,2` are `m,m̄,v̄₂`.
The order inside each scope is the numbered order in the figure. -/
@[expose] def figureOneABody : CSP Symbol (Fin 4 ⊕ Fin 3) :=
  [⟨.relation, [.inr 0, .inl 2, .inl 3, .inl 0]⟩,
   ⟨.relation, [.inl 2, .inr 1, .inl 0, .inr 2]⟩,
   ⟨.disequality, [.inr 0, .inr 1]⟩,
   ⟨.disequality, [.inr 2, .inl 1]⟩]

/-- Figure 1(a)'s existential boundary relation, using the existing CSP evaluator. -/
@[expose] def figureOneARelation (R : Set (Fin 4 → Bool)) [DecidablePred (· ∈ R)] :
    Set (Fin 4 → Bool) :=
  {a | ∃ b, figureOneABody.eval (sem R) (Sum.elim a b) = true}

instance (R : Set (Fin 4 → Bool)) [DecidablePred (· ∈ R)] :
    DecidablePred (· ∈ figureOneARelation R) := fun _ =>
  inferInstanceAs (Decidable (∃ _, _ = true))

/-- The first figure as a well-formed primitive-positive gadget for its boundary relation. -/
@[expose] def figureOneA (R : Set (Fin 4 → Bool)) [DecidablePred (· ∈ R)] :
    PPGadget arity (sem R) (figureOneARelation R) where
  numAux := 3
  body := figureOneABody
  wellFormed := by decide
  correct _ := Iff.rfl

/-- Exhaustive finite semantics of Figure 1(a). The third optional pair has no effect;
either of the first two optional pairs produces precisely NEAR-CROSS. -/
theorem figureOneARelation_standardized (p q r : Bool) :
    figureOneARelation (standardizedRelation p q r) =
      if p || q then nearCross else cross := by
  cases p <;> cases q <;> cases r <;>
    simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true] <;>
    exact Set.ext (forall_fin4 (by decide))

/-- The exact first target can be selected by inspecting only `0001` and `0010` in `R`. -/
theorem figureOneARelation_eq (R : Set (Fin 4 → Bool)) [inst : DecidablePred (· ∈ R)]
    (h : IsStandardizedInconsistent R) :
    figureOneARelation R =
      if decide (![false, false, false, true] ∈ R ∨ ![false, false, true, false] ∈ R)
      then nearCross else cross := by
  obtain ⟨p, q, r, rfl⟩ := (isStandardizedInconsistent_iff R).mp h
  cases Subsingleton.elim inst (instDecidableStandardizedRelation p q r)
  rw [figureOneARelation_standardized]
  cases p <;> cases q <;> simp [standardizedRelation, cross]

/-- Under exactly the standardized hypothesis, the actual first figure defines CROSS
or NEAR-CROSS. No planar expressibility premise or conclusion is used. -/
theorem figureOneA_target (R : Set (Fin 4 → Bool)) [inst : DecidablePred (· ∈ R)]
    (h : IsStandardizedInconsistent R) :
    figureOneARelation R = cross ∨ figureOneARelation R = nearCross := by
  rw [figureOneARelation_eq R h]
  split_ifs <;> simp

/-- Figure 1(a) with its explicitly identified CROSS or NEAR-CROSS target.
The body still has exactly the four constraints displayed in the source. -/
@[expose] def figureOneAStandardized (R : Set (Fin 4 → Bool)) [DecidablePred (· ∈ R)]
    (h : IsStandardizedInconsistent R) :
    PPGadget arity (sem R)
      (if decide (![false, false, false, true] ∈ R ∨ ![false, false, true, false] ∈ R)
       then nearCross else cross) where
  numAux := 3
  body := figureOneABody
  wellFormed := by decide
  correct a := Iff.of_eq (congrArg (a ∈ ·) (figureOneARelation_eq R h).symm)

/-- The width-guarded NEAR-CROSS interpretation for Figure 1(b)'s single symbol. -/
@[expose] def nearSem : Unit → List Bool → Bool
  | _, [a, b, c, d] => decide (![a, b, c, d] ∈ nearCross)
  | _, _ => false

/-- Figure 1(b)'s symbol reads NEAR-CROSS at precisely the canonical ordered tuple. -/
theorem nearSem_relation (x : Fin 4 → Bool) :
    nearSem () (List.ofFn x) = true ↔ x ∈ nearCross := by
  simp [nearSem, List.ofFn_succ, ← tuple_eq]

/-- Figure 1(b)'s two constraints; its one auxiliary is `m`. -/
@[expose] def figureOneBBody : CSP Unit (Fin 4 ⊕ Fin 1) :=
  [⟨(), [.inl 0, .inl 1, .inr 0, .inl 3]⟩,
   ⟨(), [.inl 2, .inl 3, .inr 0, .inl 1]⟩]

/-- Figure 1(b) defines precisely CROSS, with existential `m`. -/
theorem figureOneB_correct (a : Fin 4 → Bool) :
    a ∈ cross ↔ ∃ b, figureOneBBody.eval nearSem (Sum.elim a b) = true := by
  revert a
  exact forall_fin4 (by decide)

/-- The actual Figure 1(b) primitive-positive gadget from NEAR-CROSS to CROSS. -/
@[expose] def figureOneB : PPGadget (fun _ : Unit => 4) nearSem cross where
  numAux := 1
  body := figureOneBBody
  wellFormed := by decide
  correct := figureOneB_correct

end Cslib.Logic.PL.CSP.Crossover
