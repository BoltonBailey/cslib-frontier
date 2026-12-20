/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateLookup
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Star
import CslibFrontier.Foundations.Data.List.IdxOfIdentification
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Atom
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.AtomBoundary
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Crossover
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Equality
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.GadgetCyclic
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! Exact adjacent-equality output, original-language NAE disequality, OneHot pins and points. -/

namespace CslibFrontierTests.PlanarEqualityBoundary

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP Cslib.Complexity.CSP.OrderedBoundary Graph

private abbrev arity (_ : Unit) := 3
private def naeSem (_ : Unit) (scope : List Bool) : Bool :=
  decide (scope.count true ≠ 0 ∧ scope.count true ≠ 3)
private def hotSem (_ : Unit) (scope : List Bool) : Bool := decide (scope.count true = 1)
private abbrev naeAtom := PPGadget.atom (arity := arity) (sem := naeSem) ()
private abbrev hotAtom := PPGadget.atom (arity := arity) (sem := hotSem) ()
private noncomputable def naeBoundary := (Witness.atom arity naeSem ()).equalDrop
private noncomputable def hotBoundary := (Witness.atom arity hotSem ()).equalDrop
private abbrev expected : RotationCertificate := ⟨[8, 3, 0, 5, 6, 1, 4, 9, 2, 7]⟩

-- Complete generated table, followed by execution of both actual checks on that exact table.
example : naeBoundary.certificate = expected := by
  unfold naeBoundary
  rw [GadgetWitness.equalDrop_certificate]
  decide +kernel

example : hotBoundary.certificate = expected := by
  unfold hotBoundary
  rw [GadgetWitness.equalDrop_certificate]
  decide +kernel

example : naeAtom.equalDrop.body = [⟨(), [Sum.inl 0, Sum.inl 0, Sum.inl 1]⟩] := rfl

example : verify naeAtom.equalDrop.body (List.ofFn Sum.inl) expected = true := by
  decide +kernel

example : verify hotAtom.equalDrop.body (List.ofFn Sum.inl) expected = true := by
  decide +kernel

-- NAE(x,x,y) supplies disequality internally, with the original symbol and no auxiliaries.
private def derivedN : PPGadget arity naeSem RelationMinor.disequality :=
  naeAtom.equalDrop.retarget (by
    unfold RelationMinor.disequality RelationMinor.adjacent booleanRelation relation
    decide +kernel)

example : derivedN.numAux = 0 ∧ derivedN.body = naeAtom.equalDrop.body := ⟨rfl, rfl⟩

-- OneHot(x,x,y) forces x=false,y=true; hide x to obtain the actual unary-one gadget.
private def derivedOne : PPGadget arity hotSem (RelationMinor.pin true) :=
  (hotAtom.equalDrop.project 0).retarget (by
    unfold RelationMinor.pin RelationMinor.project RelationMinor.adjacent booleanRelation relation
    decide +kernel)
private noncomputable def derivedOneBoundary : GadgetWitness derivedOne := hotBoundary.projectHead

example : derivedOne.body = [⟨(), [Sum.inr (0 : Fin 1), Sum.inr (0 : Fin 1), Sum.inl 0]⟩] := rfl
example : derivedOneBoundary.certificate = ⟨[2, 3, 0, 5, 6, 1, 4, 7]⟩ := by
  unfold derivedOneBoundary
  rw [GadgetWitness.projectHead_certificate]
  have hc : hotBoundary.certificate = expected := by
    unfold hotBoundary
    rw [GadgetWitness.equalDrop_certificate]
    decide +kernel
  rw [hc]
  decide +kernel
example : verify derivedOne.body (List.ofFn Sum.inl) ⟨[2, 3, 0, 5, 6, 1, 4, 7]⟩ = true := by
  decide +kernel

-- Hide the other coordinate: the existing arbitrary-coordinate projection gives unary zero.
private def derivedZero : PPGadget arity hotSem (RelationMinor.pin false) :=
  (hotAtom.equalDrop.project (1 : Fin 2)).retarget (by
    unfold RelationMinor.pin RelationMinor.project RelationMinor.adjacent booleanRelation relation
    decide +kernel)

noncomputable example : GadgetWitness derivedZero :=
  hotBoundary.project (1 : Fin 2)

example : derivedZero.body = [⟨(), [Sum.inl 0, Sum.inl 0, Sum.inr (0 : Fin 1)]⟩] := rfl

-- There need be no original atom or alphabet symbol. Unused free ports are actual probe leaves.
private def emptyGadget : PPGadget (fun r : Empty => nomatch r) (fun r => nomatch r)
    (Set.univ : Set (Fin 2 → Bool)) where
  numAux := 0
  body := []
  wellFormed := by intro c hc; cases hc
  correct := by intro a; exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => Set.mem_univ _⟩

private def emptyBoundary : GadgetWitness emptyGadget where
  certificate := ⟨[0, 3, 2, 1]⟩
  accepted := by decide +kernel

example : emptyBoundary.equalDrop.certificate = ⟨[0, 1]⟩ := by
  rw [GadgetWitness.equalDrop_certificate]
  decide +kernel
example : verify emptyGadget.equalDrop.body (List.ofFn Sum.inl) ⟨[0, 1]⟩ = true := by
  decide +kernel

-- Dense-name comparison allows repeated declarations and selected names absent from the list.
example :
    let l : List ℕ := [7, 7, 9]
    Function.update id (l.idxOf 200) (l.idxOf 100) (l.idxOf 7) =
      Function.update id (l.idxOf 200) (l.idxOf 100) (l.idxOf 9) ↔
    Function.update id 200 100 7 = Function.update id 200 100 9 := by
  exact Cslib.ForMathlib.List.idxOf_update_id_eq_iff [7, 7, 9] 100 200 7 9 (by decide) (by decide)

-- Huge raw indices fund no loops; malformed tables retain the honest raw fallback.
example : RotationCertificate.swapSuccessors ⟨[1, 0]⟩ (2 ^ 250) (2 ^ 251) = ⟨[1, 0]⟩ := by
  decide +kernel
example : RotationCertificate.swapSuccessors ⟨[]⟩ (2 ^ 250) 0 = ⟨[]⟩ := by decide +kernel
example : verify naeAtom.equalDrop.body (List.ofFn Sum.inl)
    ⟨[8, 5, 0, 1, 6, 3, 4, 9, 2, 7]⟩ = false := by decide +kernel

-- Identical original binary constraints retain their distinct positions. Identification
-- leaves repeated boundary visits at the resulting cutvertex, rather than deduplicating them.
private abbrev pairAtom := PPGadget.atom (arity := fun _ : Unit => 2)
  (sem := fun _ _ => true) ()
private abbrev repeatedGadget := pairAtom.conj pairAtom
private def repeatedBoundary : GadgetWitness repeatedGadget where
  certificate := ⟨[4, 3, 8, 1, 10, 7, 2, 5, 6, 11, 0, 9]⟩
  accepted := by decide +kernel

example : repeatedBoundary.equalDrop.certificate = ⟨[4, 3, 0, 1, 8, 7, 2, 5, 6, 9]⟩ := by
  rw [GadgetWitness.equalDrop_certificate]
  decide +kernel
example : repeatedGadget.equalDrop.body =
    [⟨(), [Sum.inl 0, Sum.inl 0]⟩, ⟨(), [Sum.inl 0, Sum.inl 0]⟩] := rfl
example : verify repeatedGadget.equalDrop.body (List.ofFn Sum.inl)
    ⟨[4, 3, 0, 1, 8, 7, 2, 5, 6, 9]⟩ = true := by decide +kernel

-- No degree-four shortcut: identify adjacent ports in a degree-five original atom.
private abbrev highAtom := PPGadget.atom (arity := fun _ : Unit => 5)
  (sem := fun _ _ => false) ()
example : verify highAtom.equalDrop.body (List.ofFn Sum.inl)
    (equalDropCertificate highAtom.body 3 (atomBoundaryCertificate 5)) = true := by
  decide +kernel

-- True and false nullaries remain distinct closed point components; structural order
-- accepts them while the original conjunction is unsatisfiable.
private def nullaryGadget : PPGadget (fun _ : Bool => 0) (fun r _ => r)
    (∅ : Set (Fin 2 → Bool)) where
  numAux := 0
  body := [⟨false, []⟩, ⟨true, []⟩]
  wellFormed := by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                   rcases hc with rfl | rfl <;> rfl
  correct := by decide +kernel
private def nullaryBoundary : GadgetWitness nullaryGadget where
  certificate := ⟨[0, 3, 2, 1]⟩
  accepted := by decide +kernel
example : nullaryBoundary.equalDrop.certificate = ⟨[0, 1]⟩ := by
  rw [GadgetWitness.equalDrop_certificate]
  decide +kernel
example : verify nullaryGadget.equalDrop.body (List.ofFn Sum.inl) ⟨[0, 1]⟩ = true := by
  decide +kernel
example : ∀ (a : Fin 1 → Bool) (b : Fin 0 → Bool),
    nullaryGadget.equalDrop.body.eval (fun r _ => r) (Sum.elim a b) = false := by
  decide +kernel

-- The order congruence does not silently require a wellformed rotation table.
example (a b : ℕ) : verifyArgumentOrder ([⟨(), [7, 7]⟩] : CSP Unit ℕ) ⟨[a, 3, b, 1]⟩ =
    verifyArgumentOrder ([⟨(), [7, 7]⟩] : CSP Unit ℕ) ⟨[0, 3, 0, 1]⟩ := by
  apply verifyArgumentOrder_congr
  intro i hi
  change i < 2 at hi
  have he : i = 0 ∨ i = 1 := by omega
  rcases he with rfl | rfl <;> rfl

end CslibFrontierTests.PlanarEqualityBoundary

/-! Exact generated cyclic tables, clockwise sign, and arbitrary actual gadget projection. -/

namespace CslibFrontierTests.PlanarCyclicBoundary

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP Cslib.Complexity.CSP.OrderedBoundary Graph

private abbrev body : CSP Unit (Fin 3) := [⟨(), List.ofFn id⟩]
private abbrev scope : Fin 3 → Fin 3 := Fin.rev
private abbrev q : Equiv.Perm (Fin 3) := finRotate 3
private abbrev input : CSP Unit (Fin 3) := body ++ [Constraint.mk () (List.ofFn scope)]
private abbrev supplied : RotationCertificate := ⟨[10, 3, 8, 5, 6, 1, 4, 9, 2, 11, 0, 7]⟩
private abbrev expected : RotationCertificate := ⟨[8, 3, 6, 5, 10, 1, 2, 9, 0, 11, 4, 7]⟩

private theorem source_rotation : RotationCertificate.verifyRotation (incidenceGraph input)
    supplied = true := by decide +kernel

private noncomputable abbrev converted :=
  reindexLastScopeCertificate body () scope q supplied source_rotation

private def bodyOccurrence (j : Fin 3) : body.Occurrence :=
  ⟨0, j⟩

private noncomputable def bodyO (j : Fin 3) : input.Occurrence :=
  appendOfFnOccurrenceEquiv body () scope (Sum.inl (bodyOccurrence j))

private noncomputable def probeO (j : Fin 3) : input.Occurrence :=
  appendOfFnOccurrenceEquiv body () scope (Sum.inr j)

private theorem source_body_index (j : Fin 3) : incidenceEdgeIndex (bodyO j) = j.val := by
  unfold incidenceEdgeIndex bodyO
  rw [record_appendOfFnOccurrenceEquiv_inl]
  fin_cases j <;> decide +kernel

private theorem source_probe_index (j : Fin 3) : incidenceEdgeIndex (probeO j) = 3 + j.val := by
  unfold incidenceEdgeIndex probeO
  rw [record_appendOfFnOccurrenceEquiv_inr]
  fin_cases j <;> decide +kernel

private theorem target_body_index (j : Fin 3) :
    incidenceEdgeIndex (reindexLastScopeOccurrenceEquiv body () scope q (bodyO j)) = j.val := by
  unfold incidenceEdgeIndex bodyO
  rw [reindexLastScopeOccurrenceEquiv_apply]
  change (body ++ [Constraint.mk () (List.ofFn (scope ∘ q))]).occurrences.idxOf
    (appendOfFnOccurrenceEquiv body () (scope ∘ q) (Sum.inl (bodyOccurrence j))).record = _
  rw [record_appendOfFnOccurrenceEquiv_inl]
  fin_cases j <;> decide +kernel

private theorem target_probe_index (j : Fin 3) :
    incidenceEdgeIndex (reindexLastScopeOccurrenceEquiv body () scope q (probeO j)) =
      3 + (q.symm j).val := by
  unfold incidenceEdgeIndex probeO
  rw [reindexLastScopeOccurrenceEquiv_apply]
  change (body ++ [Constraint.mk () (List.ofFn (scope ∘ q))]).occurrences.idxOf
    (appendOfFnOccurrenceEquiv body () (scope ∘ q) (Sum.inr (q.symm j))).record = _
  rw [record_appendOfFnOccurrenceEquiv_inr]
  fin_cases j <;> decide +kernel

private theorem source_steps (j : Fin 3) :
    supplied.successor.getD (incidenceDart (bodyO j) false).index 0 =
        (incidenceDart (probeO j.rev) false).index ∧
    supplied.successor.getD (incidenceDart (bodyO j) true).index 0 =
        (incidenceDart (bodyO (finRotate 3 j)) true).index ∧
    supplied.successor.getD (incidenceDart (probeO j) false).index 0 =
        (incidenceDart (bodyO j.rev) false).index ∧
    supplied.successor.getD (incidenceDart (probeO j) true).index 0 =
        (incidenceDart (probeO (finRotate 3 j)) true).index := by
  simp only [Dart.index, incidenceDart, source_body_index, source_probe_index,
    Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  fin_cases j <;> decide +kernel

private theorem converted_steps (j : Fin 3) :
    converted.successor.getD (2 * j.val) 0 = 2 * (3 + (q.symm j.rev).val) ∧
    converted.successor.getD (2 * j.val + 1) 0 = 2 * (finRotate 3 j).val + 1 ∧
    converted.successor.getD (2 * (3 + (q.symm j).val)) 0 = 2 * j.rev.val ∧
    converted.successor.getD (2 * (3 + (q.symm j).val) + 1) 0 =
      2 * (3 + (q.symm (finRotate 3 j)).val) + 1 := by
  have h₁ := getD_reindexLastScopeCertificate_of_step body () scope q supplied source_rotation
    (bodyO j) (probeO j.rev) false false (source_steps j).1
  have h₂ := getD_reindexLastScopeCertificate_of_step body () scope q supplied source_rotation
    (bodyO j) (bodyO (finRotate 3 j)) true true (source_steps j).2.1
  have h₃ := getD_reindexLastScopeCertificate_of_step body () scope q supplied source_rotation
    (probeO j) (bodyO j.rev) false false (source_steps j).2.2.1
  have h₄ := getD_reindexLastScopeCertificate_of_step body () scope q supplied source_rotation
    (probeO j) (probeO (finRotate 3 j)) true true (source_steps j).2.2.2
  have hall := And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))
  simpa only [Dart.index, incidenceDart, target_body_index, target_probe_index,
    Bool.toNat_false, Bool.toNat_true, Nat.add_zero] using hall

-- The whole generated certificate, not just its length or a signature, is identified.
example : converted = expected := by
  let rho := RotationCertificate.decode (incidenceGraph input) supplied source_rotation
  let tau := reindexLastScopeRotation body () scope q rho
  change RotationCertificate.ofRotation tau = expected
  apply (RotationCertificate.ofRotation_eq_iff tau expected).mpr
  refine ⟨by decide +kernel, ?_⟩
  intro d
  have hb : d.index < 12 := (Dart.indexEquiv _ d).isLt
  have hs₀ := converted_steps (0 : Fin 3)
  have hs₁ := converted_steps (1 : Fin 3)
  have hs₂ := converted_steps (2 : Fin 3)
  change converted.successor.getD 0 0 = 8 ∧ converted.successor.getD 1 0 = 3 ∧
    converted.successor.getD 10 0 = 4 ∧ converted.successor.getD 11 0 = 7 at hs₀
  change converted.successor.getD 2 0 = 6 ∧ converted.successor.getD 3 0 = 5 ∧
    converted.successor.getD 6 0 = 2 ∧ converted.successor.getD 7 0 = 9 at hs₁
  change converted.successor.getD 4 0 = 10 ∧ converted.successor.getD 5 0 = 1 ∧
    converted.successor.getD 8 0 = 0 ∧ converted.successor.getD 9 0 = 11 at hs₂
  have he (i : ℕ) (hi : i < 12) :
      expected.successor.getD i 0 = converted.successor.getD i 0 := by
    interval_cases i <;> simp_all
  have h := he d.index hb
  change expected.successor.getD d.index 0 =
    (RotationCertificate.ofRotation tau).successor.getD d.index 0 at h
  rw [RotationCertificate.getD_ofRotation] at h
  exact h

example : verifyRotationCertificate (body ++ [Constraint.mk () (List.ofFn (scope ∘ q))])
    converted = true :=
  verifyRotationCertificate_reindexLastScopeCertificate body () scope q (by intro j; rfl)
    supplied source_rotation (by decide +kernel)

example : verifyRotationCertificate (body ++ [Constraint.mk () (List.ofFn (scope ∘ q))])
    expected = true := by
  decide +kernel

-- Reflection fails the exact directed commutation condition at this concrete arity.
example : ¬∀ j : Fin 3, (finRotate 3 j).rev = finRotate 3 j.rev := by decide +kernel

end CslibFrontierTests.PlanarCyclicBoundary

/-! Existing checker execution on actual gadget bodies and positional boundary probes. -/

namespace CslibFrontierTests.PlanarOrderedBoundary

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP Cslib.Complexity.CSP.OrderedBoundary




-- Inverting the whole rotation changes ternary/quaternary argument chirality.
example : verifyArgumentOrder
    (probeBody Crossover.figureOneABody (List.ofFn Sum.inl))
    ⟨(List.range Crossover.figureOneABoundaryCertificate.successor.length).map
      Crossover.figureOneABoundaryCertificate.successor.idxOf⟩ = false := by decide +kernel

-- Repeated boundary names remain separate probe edge occurrences at a cutvertex.
example : verify ([] : CSP Unit ℕ) [7, 7] ⟨[2, 3, 0, 1]⟩ = true := by decide +kernel

example : verify ([] : CSP Unit ℕ) [7] ⟨[0, 1]⟩ = true := by decide +kernel

example : verify ([] : CSP Empty ℕ) [] ⟨[]⟩ = true := by decide +kernel

-- Both nullary truth values give isolated constraint vertices; truth is a semantic issue.
example : verify ([⟨true, []⟩, ⟨false, []⟩] : CSP Bool ℕ) [] ⟨[]⟩ = true := by decide +kernel

example : ¬ CSP.Satisfiable (fun (r : Bool) (_ : List Bool) => r)
    ([⟨true, []⟩, ⟨false, []⟩] : CSP Bool ℕ) := by
  simp [CSP.Satisfiable, CSP.eval, Constraint.eval]

-- The general atom-star theorem includes zero, one and unrestricted higher arity.
example : (Graph.RotationSystem.starRotation 0).NumericalGenusZero :=
  Graph.RotationSystem.numericalGenusZero_starRotation 0

example : (Graph.RotationSystem.starRotation 1).NumericalGenusZero :=
  Graph.RotationSystem.numericalGenusZero_starRotation 1

example : (Graph.RotationSystem.starRotation 31).NumericalGenusZero :=
  Graph.RotationSystem.numericalGenusZero_starRotation 31

private def atom (n : ℕ) := PPGadget.atom (arity := fun (_ : Unit) => n)
  (sem := fun (_ : Unit) (_ : List Bool) => true) ()

example : verifyRotationCertificate (atom 0).body (atomBodyCertificate 0) = true := by
  decide +kernel

example : verifyRotationCertificate (atom 1).body (atomBodyCertificate 1) = true := by
  decide +kernel

example : verifyRotationCertificate (atom 5).body (atomBodyCertificate 5) = true := by
  decide +kernel

example : verifyRotationCertificate (atom 31).body (atomBodyCertificate 31) = true :=
  atomBodyCertificate_accepted _ _ _

example : (Witness.empty (Rel := Empty) (List.finRange 31)
    (List.nodup_finRange 31)).certificate = atomBodyCertificate 31 := rfl

example : verify ([] : CSP Unit ℕ) [0, 1, 0, 1]
    ⟨[4, 3, 6, 5, 0, 7, 2, 1]⟩ = false := by decide +kernel

end CslibFrontierTests.PlanarOrderedBoundary

/-! Exact body extraction and actual semantic projection; nullary, repeated and point cases. -/

namespace CslibFrontierTests.PlanarProbeProjection

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP Cslib.Complexity.CSP.OrderedBoundary

-- A cutvertex meets two distinct indexed copies of the same unary constraint.
private abbrev repeated : CSP Unit ℕ := [⟨(), [7]⟩, ⟨(), [7]⟩]
private def repeatedWitness : Witness repeated [7] :=
  Witness.ofProbe (by decide) ⟨[2, 1, 4, 3, 0, 5]⟩ (by decide +kernel)

example : repeatedWitness.certificate = ⟨[2, 1, 4, 3, 0, 5]⟩ ∧
    bodyCertificate repeated repeatedWitness.certificate = ⟨[2, 1, 0, 3]⟩ := by decide +kernel


-- The two body visits at label 7 are retained after the only boundary marker disappears.
example : (repeatedWitness.forgetHead (by decide)).certificate = ⟨[2, 1, 0, 3]⟩ ∧
    verify repeated [] (repeatedWitness.forgetHead (by decide)).certificate = true := by
  constructor
  · decide +kernel
  · exact (repeatedWitness.forgetHead (by decide)).accepted

-- Automatic body extraction requires distinct boundary names, but the boundary interface
-- itself permits repeated markers. Deleting one marker from an actual parallel bigon works.
private def repeatedBoundary : Witness ([] : CSP Unit ℕ) [7, 7] where
  certificate := ⟨[2, 3, 0, 1]⟩
  accepted := by decide +kernel

example : (repeatedBoundary.forgetHead (by decide)).certificate = ⟨[0, 1]⟩ ∧
    verify ([] : CSP Unit ℕ) [7] ⟨[0, 1]⟩ = true := by decide +kernel

-- True/false nullaries remain in the original body; both are isolated incidence points.
-- A sparse unused port supplies a further point/leaf case without any loop to its value.
private abbrev withNullaries : CSP Bool ℕ := [⟨true, []⟩, ⟨false, []⟩, ⟨true, [7]⟩, ⟨true, [7]⟩]
private def nullaryWitness : Witness withNullaries [7, 2 ^ 250] :=
  Witness.ofProbe (by decide) ⟨[2, 1, 6, 3, 4, 7, 0, 5]⟩ (by decide +kernel)

example : bodyCertificate withNullaries nullaryWitness.certificate = ⟨[2, 1, 0, 3]⟩ ∧
    verifyRotationCertificate withNullaries ⟨[2, 1, 0, 3]⟩ = true := by decide +kernel

example : ¬withNullaries.Satisfiable (fun (r : Bool) (_ : List Bool) => r) := by
  rintro ⟨a, ha⟩
  simp [withNullaries, CSP.eval, Constraint.eval] at ha

-- Empty body/alphabet and zero boundary require no dart and no relation symbol.
private def emptyWitness : Witness ([] : CSP Empty ℕ) [] :=
  Witness.ofProbe (by decide) ⟨[]⟩ (by decide +kernel)

example : emptyWitness.certificate = ⟨[]⟩ ∧
    bodyCertificate ([] : CSP Empty ℕ) emptyWitness.certificate = ⟨[]⟩ := by decide +kernel

private def atom (n : ℕ) := PPGadget.atom (arity := fun (_ : Unit) => n)
  (sem := fun (_ : Unit) (a : List Bool) => a.all id) ()

-- The witness is for the existing PPGadget.project body, including its hidden label.
private def projected := (Witness.atom (fun (_ : Unit) => 3)
  (fun (_ : Unit) (a : List Bool) => a.all id) ()).projectHead

example : projected.certificate = ⟨[0, 3, 8, 5, 6, 1, 4, 9, 2, 7]⟩ := by
  unfold projected
  rw [GadgetWitness.projectHead_certificate]
  decide +kernel

example : ((atom 3).project 0).body =
    [⟨(), [Sum.inr (0 : Fin 1), Sum.inl 0, Sum.inl 1]⟩] := by rfl


-- Unary projection reaches arity zero; a degree-five atom exercises the same constructor.
example : ((Witness.atom (fun (_ : Unit) => 1) (fun _ _ => true) ()).projectHead).certificate =
    ⟨[0, 1]⟩ := by
  rw [GadgetWitness.projectHead_certificate]
  decide +kernel

example : verify ((atom 5).project 0).body (List.ofFn Sum.inl)
    ⟨[0, 3, 16, 5, 14, 7, 12, 9, 10, 1, 8, 13, 6, 15, 4, 17, 2, 11]⟩ = true := by
  decide +kernel

-- The actual surviving port word is distinct; this is the guard used by probe extraction.
example : (List.ofFn (Sum.inl : Fin 2 → Fin 2 ⊕ Fin ((atom 3).project 0).numAux)).Nodup :=
  List.nodup_ofFn.mpr Sum.inl_injective

-- Apply the actual-body extraction theorem with its distinct-port hypothesis visible.
-- The source here is literally the structural probe on the existing semantic gadget body.
example : verifyRotationCertificate ((atom 3).project 0).body
    (bodyCertificate ((atom 3).project 0).body ⟨[0, 3, 8, 5, 6, 1, 4, 9, 2, 7]⟩) = true := by
  have hn : (List.ofFn
      (Sum.inl : Fin 2 → Fin 2 ⊕ Fin ((atom 3).project 0).numAux)).Nodup :=
    List.nodup_ofFn.mpr Sum.inl_injective
  apply bodyCertificate_accepted_of_probe ((atom 3).project 0).body (List.ofFn Sum.inl) hn
  decide +kernel

-- Existential projection retains all three original argument slots and their semantics.
example : ((atom 3).project 0).body.eval (fun (_ : Unit) (a : List Bool) => a.all id)
    (Sum.elim ![true, false] (fun _ => true)) = false := by decide +kernel

example : ((atom 3).project 0).body.eval (fun (_ : Unit) (a : List Bool) => a.all id)
    (Sum.elim ![true, true] (fun _ => true)) = true := by decide +kernel

end CslibFrontierTests.PlanarProbeProjection

/-! Actual middle/wrap projection bodies and semantics, cyclic rotation, and point cases. -/

namespace CslibFrontierTests.PlanarProjectionAll

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP Cslib.Complexity.CSP.OrderedBoundary

private abbrev arity (_ : Unit) := 3
private def sem (_ : Unit) (a : List Bool) : Bool := decide (a = [true, false, true])
private abbrev atom := PPGadget.atom (arity := arity) (sem := sem) ()
private noncomputable def middle := (Witness.atom arity sem ()).project (1 : Fin 3)
noncomputable example : GadgetWitness (atom.project (2 : Fin 3)) :=
  (Witness.atom arity sem ()).project (2 : Fin 3)
noncomputable example : GadgetWitness (atom.relabelFree (fun i => i + 1)) :=
  (Witness.atom arity sem ()).rotate

-- These are the existing original-language bodies: no argument of the original atom is erased.
example : (atom.project (1 : Fin 3)).body =
    [⟨(), [Sum.inl 0, Sum.inr (0 : Fin 1), Sum.inl 1]⟩] := by rfl

example : (atom.project (2 : Fin 3)).body =
    [⟨(), [Sum.inl 0, Sum.inl 1, Sum.inr (0 : Fin 1)]⟩] := by rfl

example : (atom.relabelFree (fun i => i + 1)).body =
    [⟨(), [Sum.inl 1, Sum.inl 2, Sum.inl 0]⟩] := by rfl




-- The extraction theorem's actual original body/probe and canonical Nodup premise are visible.
example : verifyRotationCertificate (atom.project (1 : Fin 3)).body
    (bodyCertificate (atom.project (1 : Fin 3)).body middle.certificate) = true := by
  have hn : (List.ofFn
      (Sum.inl : Fin 2 → Fin 2 ⊕ Fin (atom.project (1 : Fin 3)).numAux)).Nodup :=
    List.nodup_ofFn.mpr Sum.inl_injective
  exact bodyCertificate_accepted_of_probe _ (List.ofFn Sum.inl) hn _ middle.probe_accepted

example : (atom.project (1 : Fin 3)).body.eval sem
    (Sum.elim ![true, true] (fun _ => false)) = true ∧
    (atom.project (1 : Fin 3)).body.eval sem
      (Sum.elim ![true, true] (fun _ => true)) = false := by decide +kernel

example : (atom.relabelFree (fun i => i + 1)).body.eval sem
    (Sum.elim ![true, true, false] Fin.elim0) = true ∧
    (atom.relabelFree (fun i => i + 1)).body.eval sem
      (Sum.elim ![true, false, true] Fin.elim0) = false := by decide +kernel

-- Projection at the final boundary position still permits an original degree-five constraint.
private abbrev atomFive := PPGadget.atom (arity := fun (_ : Unit) => 5)
  (sem := fun (_ : Unit) (_ : List Bool) => true) ()

example : verify (atomFive.project (4 : Fin 5)).body (List.ofFn Sum.inl)
    ⟨[16, 3, 14, 5, 12, 7, 10, 9, 8, 1, 6, 13, 4, 15, 2, 17, 0, 11]⟩ = true := by
  decide +kernel

-- Empty original alphabet, all ports unused, and non-head deletion retain survivor order.
noncomputable example : Witness ([] : CSP Empty ℕ) [2 ^ 250, 9] :=
  (Witness.empty (Rel := Empty) [2 ^ 250, 7, 9] (by decide)).forgetAt 1 (by decide) (by decide)


-- Original false/true nullaries stay present when an unused final port is hidden.
private abbrev points : CSP Bool ℕ := [⟨false, []⟩, ⟨true, []⟩]
private def pointWitness : Witness points [2 ^ 250, 7, 9] :=
  Witness.ofProbe (by decide) ⟨[0, 3, 2, 5, 4, 1]⟩ (by decide +kernel)

example : verify points [2 ^ 250, 7]
    (pointWitness.forgetAt 2 (by decide) (by decide)).certificate = true :=
  (pointWitness.forgetAt 2 (by decide) (by decide)).accepted

-- Generic word operations keep positional duplicates, rather than deleting by value.
example : ([7, 7, 9] : List ℕ).eraseIdx 1 = [7, 9] ∧
    (List.ofFn (Fin.cons 7 ![7, 9] ∘ finRotate 3)) = [7, 9, 7] := by decide +kernel

example : (List.ofFn (fun (_ : Fin 0) => (7 : ℕ))).reverse = [] := by decide +kernel

end CslibFrontierTests.PlanarProjectionAll
