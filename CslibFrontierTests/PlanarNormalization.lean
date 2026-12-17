/-
Copyright (c) 2026 OpenAI, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Erik Demaine
-/

import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.DegreeTwo
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.AtomBoundary
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.FreshSpoke
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Normalization
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Normalization.Program
import CslibFrontier.Logics.Propositional.CSP.Planar.Normalization

namespace CslibFrontierTests.PlanarNormalization

/-!
# Ordered normalization regression cases

These tests exercise actual ordered operations and primitive-positive witnesses. The finite
families are supporting examples; arbitrary arity is proved by `exists_construction`.
-/

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.CSP.Normalization

private def twoDifferences (n : ℕ) : Set (Fin n → Bool) :=
  {x | cyclicDifference x = (fun _ => false) ∨ cyclicDifference x = (fun _ => true)}

private instance (n : ℕ) : DecidablePred (· ∈ twoDifferences n) := fun x =>
  inferInstanceAs (Decidable (cyclicDifference x = (fun _ => false) ∨
    cyclicDifference x = (fun _ => true)))

private instance (P : Set (Fin 4 → Bool)) [DecidablePred (· ∈ P)] :
    Decidable (IsStandardizedInconsistent P) := by
  change Decidable ((∀ x : Fin 4 → Bool, x ∈ P ↔ (fun i => !x i) ∈ P) ∧
    (∀ x : Fin 4 → Bool, x ∈ cross → x ∈ P) ∧
    ∀ x : Fin 4 → Bool, x ∈ P → x 0 = x 1 ∨ (x 0 = x 2 ∧ x 0 ≠ x 1 ∧ x 1 = x 3))
  infer_instance

private theorem mem_twoDifferences_image {n : ℕ}
    (hp : parityOn Finset.univ (fun _ : Fin n => true) = false) (d : Fin n → Bool) :
    d ∈ cyclicDifferenceRelation (twoDifferences n) ↔
      d = (fun _ => false) ∨ d = (fun _ => true) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · rintro (rfl | rfl)
    · exact ⟨fun _ => false, Or.inl (cyclicDifference_const n false),
        cyclicDifference_const n false⟩
    · have he := cyclicDifference_cyclicIntegral (fun _ : Fin n => true) hp
      exact ⟨_, Or.inr he, he⟩

private theorem twoDifferences_obstruction (n : ℕ)
    (hp : parityOn Finset.univ (fun _ : Fin (n + 1) => true) = false)
    (hpair : ∀ j : Fin (n + 1), j ≠ 0 →
      flipOn {0, j} (fun _ => false) ≠ (fun _ => false) ∧
      flipOn {0, j} (fun _ => false) ≠ (fun _ => true)) :
    CyclicExchangeObstruction (twoDifferences (n + 1)) (fun _ => true) := by
  refine ⟨?_, Or.inl (cyclicDifference_const _ false), ?_, rfl, ?_⟩
  · exact isSelfComplementary_preimage_cyclicDifference
      {d | d = (fun _ => false) ∨ d = (fun _ => true)}
  · exact (mem_twoDifferences_image hp _).mpr (Or.inr rfl)
  · intro j hj _ hf
    rcases (mem_twoDifferences_image hp _).mp hf with he | he
    · exact (hpair j hj).1 he
    · exact (hpair j hj).2 he

private theorem six_obstruction :
    CyclicExchangeObstruction (twoDifferences 6) (fun _ => true) :=
  twoDifferences_obstruction 5 (by decide) (by decide)

private theorem eight_obstruction :
    CyclicExchangeObstruction (twoDifferences 8) (fun _ => true) :=
  twoDifferences_obstruction 7 (by decide) (by decide)

private theorem twelve_obstruction :
    CyclicExchangeObstruction (twoDifferences 12) (fun _ => true) :=
  twoDifferences_obstruction 11 (by decide) (by decide)

-- Full-support families force repeated caps rather than a feasible quartet finish.
private theorem twoDifferences_no_quartet {n : ℕ}
    (hp : parityOn Finset.univ (fun _ : Fin (n + 4) => true) = false)
    (hq : ∀ k : Fin (n + 4), 3 ≤ k.val →
      flipOn {0, 1, 2, k} (fun _ => false) ≠ (fun _ => false) ∧
      flipOn {0, 1, 2, k} (fun _ => false) ≠ (fun _ => true)) :
    ∀ k : Fin (n + 4), 3 ≤ k.val →
      flipOn {0, 1, 2, k} (fun _ => false) ∉
        cyclicDifferenceRelation (twoDifferences (n + 4)) := by
  intro k hk hf
  rcases (mem_twoDifferences_image hp _).mp hf with he | he
  · exact (hq k hk).1 he
  · exact (hq k hk).2 he

private def sixToFour : Program 6 4 := .cap (by decide) (.done 4)
private def eightToFour : Program 8 4 := .cap (by decide) sixToFour
private def twelveToFour : Program 12 4 :=
  .cap (by decide) (.cap (by decide) eightToFour)

example : IsStandardizedInconsistent (sixToFour.eval (twoDifferences 6)) := by
  exact (six_obstruction.cap (twoDifferences_no_quartet (by decide) (by decide))).standardized

example : IsStandardizedInconsistent (eightToFour.eval (twoDifferences 8)) := by
  simp only [eightToFour, sixToFour, Program.eval]
  decide
example : IsStandardizedInconsistent (twelveToFour.eval (twoDifferences 12)) := by
  simp only [twelveToFour, eightToFour, sixToFour, Program.eval]
  decide

example : eightToFour.reductions = 2 ∧ eightToFour.caps = 2 := by decide
example : twelveToFour.reductions = 4 ∧ twelveToFour.caps = 4 := by decide

private theorem cross_eq_twoDifferences : cross = twoDifferences 4 := by
  ext x
  exact (by decide : ∀ x : Fin 4 → Bool, x ∈ cross ↔ x ∈ twoDifferences 4) x

private theorem cross_obstruction : CyclicExchangeObstruction cross (fun _ => true) := by
  rw [cross_eq_twoDifferences]
  exact twoDifferences_obstruction 3 (by decide) (by decide)

example : Nonempty (Construction cross) :=
  (exists_construction cross ⟨_, cross_obstruction.zero_mem⟩ cross_obstruction.selfComplementary
    cross_obstruction.not_isEvenDeltaMatroid).2

-- The full input hypotheses are realized at arities six, eight and twelve.
example : 4 ≤ 6 ∧ Nonempty (Construction (twoDifferences 6)) :=
  exists_construction _ ⟨_, six_obstruction.zero_mem⟩ six_obstruction.selfComplementary
    six_obstruction.not_isEvenDeltaMatroid
example : 4 ≤ 8 ∧ Nonempty (Construction (twoDifferences 8)) :=
  exists_construction _ ⟨_, eight_obstruction.zero_mem⟩ eight_obstruction.selfComplementary
    eight_obstruction.not_isEvenDeltaMatroid
example : 4 ≤ 12 ∧ Nonempty (Construction (twoDifferences 12)) :=
  exists_construction _ ⟨_, twelve_obstruction.zero_mem⟩ twelve_obstruction.selfComplementary
    twelve_obstruction.not_isEvenDeltaMatroid

-- A feasible quartet must supply the full witness after conditioned deletion.
private def quartetFamily : Set (Fin 6 → Bool) :=
  {x | cyclicDifference x = (fun _ => false) ∨
    cyclicDifference x = flipOn {0, 1, 2, 5} (fun _ => false) ∨
    cyclicDifference x = (fun _ => true)}
private instance : DecidablePred (· ∈ quartetFamily) := fun x =>
  inferInstanceAs (Decidable (cyclicDifference x = (fun _ => false) ∨
    cyclicDifference x = flipOn {0, 1, 2, 5} (fun _ => false) ∨
    cyclicDifference x = (fun _ => true)))
private def quartetFinish : Program 6 4 := .zero 4 (.zero 3 (.done 4))
example : IsStandardizedInconsistent (quartetFinish.eval quartetFamily) := by
  simp only [quartetFinish, Program.eval, zeroRestriction, quartetFamily]
  decide
example : (fun _ => false) ∈ quartetFinish.eval quartetFamily := by
  simp only [quartetFinish, Program.eval, zeroRestriction, quartetFamily]
  decide
example : ![false, true, false, true] ∈ quartetFinish.eval quartetFamily := by
  simp only [quartetFinish, Program.eval, zeroRestriction, quartetFamily]
  decide
example : ![false, true, true, true] ∉ quartetFinish.eval quartetFamily := by
  simp only [quartetFinish, Program.eval, zeroRestriction, quartetFamily]
  decide

-- Interior and last-edge identifications condition on a zero difference.
example : zeroPort (n := 4) 5 5 = 0 := by decide
example : zeroPort (n := 4) 5 0 = 0 := by decide
example : cyclicDifference (![false, true, true, false, false] ∘ zeroPort 5) 5 = false := by
  exact cyclicDifference_zeroPort _ _
example : cyclicDifference (![false, true, true, false, false] ∘ zeroPort 3) ∘
    differencePort 3 = cyclicDifference ![false, true, true, false, false] :=
  cyclicDifference_zeroPort_differencePort _ _
example : ![false, true, false, true, false] ∉ zeroRestriction 5 (twoDifferences 6) := by decide

-- Proper initial support with distinguished old edge 2 and a last-edge deletion.
private def properSupportFamily : Set (Fin 8 → Bool) :=
  {x | cyclicDifference x = (fun _ => false) ∨
    cyclicDifference x = flipOn {2, 3, 4, 7} (fun _ => false)}
private instance : DecidablePred (· ∈ properSupportFamily) := fun x =>
  inferInstanceAs (Decidable (cyclicDifference x = (fun _ => false) ∨
    cyclicDifference x = flipOn {2, 3, 4, 7} (fun _ => false)))
private def properSupportTrace : Program 8 4 :=
  .rotate 2 (.zero 7 (.zero 6 (.zero 4 (.zero 3 (.done 4)))))
example : IsStandardizedInconsistent (properSupportTrace.eval properSupportFamily) := by
  simp only [properSupportTrace, Program.eval]
  decide
example : properSupportTrace.reductions = 4 ∧ properSupportTrace.caps = 0 := by decide

-- The cap identifies exactly old ports 1 and 3 and gives old port 2 a fresh label.
example : List.ofFn (@capPort 2) =
    [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inl 3] := by decide
example : List.ofFn (@capDifferencePort 2) = [0, 3, 4, 5] := by decide
-- At the smallest arity the retained differences still skip exactly coordinates 1 and 2.
example : List.ofFn (@capDifferencePort 0) = [0, 3] := by decide
example : cyclicDifference ((Sum.elim ![false, true, false, true]
    (fun _ : Fin 1 => false)) ∘ capPort) 1 =
      cyclicDifference ((Sum.elim ![false, true, false, true]
        (fun _ : Fin 1 => false)) ∘ capPort) 2 := cyclicDifference_capPort_pair _ _

example : ![false, true, false, true] ∈ capRelation (twoDifferences 6) := by decide
example : ![false, true, true, true] ∉ capRelation (twoDifferences 6) := by decide

-- The all-false twist uses two disequalities per spoke; all-true uses one.
example : (twistBody (fun _ : Fin 6 => false)).length = 13 := by decide
example : (twistBody (fun _ : Fin 6 => true)).length = 7 := by decide
example : ((twistBody ![false, true, false, true]).map (fun c => c.scope.length)) =
    [4, 2, 2, 2, 2, 2, 2] := by decide

-- Actual satisfying and rejecting auxiliary assignments, rather than only a correctness type.
example : (twistBody (fun _ : Fin 6 => false)).eval (sem (twoDifferences 6))
    (Sum.elim (fun _ => false) (Fin.addCases (fun _ => false) (fun _ => true))) = true := by
  rw [eval_twistBody_iff]
  constructor
  · simpa only [Fin.addCases_left] using six_obstruction.zero_mem
  · intro i
    simp only [Fin.addCases_left, Fin.addCases_right, Bool.false_eq_true, ite_false]
    decide

example : (twistBody (fun _ : Fin 6 => false)).eval (sem (twoDifferences 6))
    (Sum.elim (fun _ => false) (fun _ => false)) ≠ true := by
  intro hf
  rw [eval_twistBody_iff] at hf
  obtain ⟨_, h⟩ := hf
  have hi := h 0
  simp at hi

-- Exact auxiliaries and scope lengths of an executed multiple-cap gadget.
example : (twelveToFour.gadget (twistGadget (twoDifferences 12) (fun _ => false))).numAux = 28 := by
  rw [Program.gadget_numAux]
  rfl
example :
    (sixToFour.gadget (twistGadget (twoDifferences 6) (fun _ => false))).body.map Constraint.rel =
      (twistBody (fun _ : Fin 6 => false)).map Constraint.rel := Program.gadget_symbols _ _

example : ((twelveToFour.gadget
    (twistGadget (twoDifferences 12) (fun _ => false))).body.map (fun c => c.scope.length)) =
      12 :: List.replicate 24 2 := by decide

-- Nullary nonempty relations cannot trigger the exchange obstruction; empty input is excluded.
example : IsEvenDeltaMatroid (cyclicDifferenceRelation (Set.univ : Set (Fin 0 → Bool))) := by
  have he : cyclicDifferenceRelation (Set.univ : Set (Fin 0 → Bool)) = {fun _ => false} := by
    ext x
    constructor
    · intro _
      exact Subsingleton.elim _ _
    · intro _
      exact ⟨x, Set.mem_univ _, Subsingleton.elim _ _⟩
  rw [he]
  exact isEvenDeltaMatroid_singleton _

-- The fixed symbol interpretation rejects malformed original and disequality scopes.
example : sem cross .relation [false, true, false] = false := by simp [sem]
example : sem cross .disequality [false] = false := by simp [sem]

end CslibFrontierTests.PlanarNormalization

/-! Ordinary-import clients of the exact normalization program, including unused free ports,
arbitrary cyclic starts, wrap quotients, repeated high-degree scope labels and cap layout.
The noncomputable constructors supply proofs; the explicit maps and bodies use kernel decision.
-/

namespace CslibFrontierTests.PlanarNormalizationBoundaryProgram

noncomputable section

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open Cslib.Logic.PL.CSP.Normalization Cslib.Complexity.CSP.OrderedBoundary

private abbrev arity (n : ℕ) : Unit → ℕ := fun _ => n
private abbrev sem : Unit → List Bool → Bool := fun _ _ => true
private def atom (n : ℕ) := PPGadget.atom (arity := arity n) (sem := sem) ()

private def mixed : Program 6 3 :=
  .rotate 5 (.cap (by decide) (.zero 3 (.rotate 2 (.done 3))))

private def capSix : Program 6 4 := .cap (by decide) (.done 4)

example : GadgetWitness (mixed.gadget (atom 6)) :=
  mixed.orderedWitness (Witness.atom (arity 6) sem ())

example : (mixed.gadget (atom 6)).numAux = 1 := rfl

-- Every choice of the cyclic edge has exactly its prescribed survivor labels.
example : ∀ i : Fin 6, (List.ofFn (zeroPort i)) =
    match i.val with
    | 0 => [0, 0, 1, 2, 3, 4]
    | 1 => [0, 1, 1, 2, 3, 4]
    | 2 => [0, 1, 2, 2, 3, 4]
    | 3 => [0, 1, 2, 3, 3, 4]
    | 4 => [0, 1, 2, 3, 4, 4]
    | _ => [0, 1, 2, 3, 4, 0] := by decide +kernel

example : List.ofFn (@capPort 2) =
    [.inl 0, .inl 1, .inr 0, .inl 1, .inl 2, .inl 3] := by decide +kernel

private def repeated : Program 10 4 :=
  .zero 0 (.zero 0 (.zero 0 (.zero 0 (.cap (by decide) (.done 4)))))

-- Four consecutive folds produce five occurrences at one free vertex before the cap.
example : GadgetWitness (repeated.gadget (atom 10)) :=
  repeated.orderedWitness (Witness.atom (arity 10) sem ())

example : (repeated.gadget (atom 10)).body =
    ([⟨(), [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0,
      .inl 1, .inr 0, .inl 1, .inl 2, .inl 3]⟩] : CSP Unit (Fin 4 ⊕ Fin 1)) := by
  rfl

example : (repeated.gadget (atom 10)).numAux = 1 := rfl

private def hidden := ((atom 8).project 2).project 4

private noncomputable def hiddenWitness : GadgetWitness hidden :=
  ((Witness.atom (arity 8) sem ()).project 2).project 4

example : GadgetWitness (capSix.gadget hidden) := capSix.orderedWitness hiddenWitness

-- Fresh hidden old port2 is auxiliary0; both pre-existing auxiliaries shift by one.
example : (capSix.gadget hidden).body =
    ([⟨(), [.inl 0, .inl 1, .inr 2, .inr 0, .inl 1, .inr 1, .inl 2, .inl 3]⟩] :
      CSP Unit (Fin 4 ⊕ Fin 3)) := by
  rfl

example : (capSix.gadget hidden).numAux = 3 := rfl

private def unused : PPGadget (arity 6) sem (Set.univ : Set (Fin 6 → Bool)) where
  numAux := 0
  body := []
  wellFormed := by simp [WellFormed]
  correct _ := by simp [CSP.eval]

private def unusedWitness : GadgetWitness unused :=
  Witness.empty (List.ofFn Sum.inl) (List.nodup_ofFn.mpr Sum.inl_injective)

-- Structural probe markers make unused selected ports available to the same program.
example : GadgetWitness (mixed.gadget unused) := mixed.orderedWitness unusedWitness

example : (mixed.gadget unused).body = [] := rfl

-- A cap still allocates its hidden label when that port never occurs in a body row.
example : (mixed.gadget unused).numAux = 1 := rfl

private def disconnected : PPGadget (fun r : Bool => if r then 6 else 0)
    (fun _ _ => true) (Set.univ : Set (Fin 6 → Bool)) where
  numAux := 0
  body := [⟨false, []⟩, ⟨true, List.ofFn Sum.inl⟩]
  wellFormed := by simp [WellFormed]
  correct _ := by simp [CSP.eval, Constraint.eval]

private def disconnectedWitness : GadgetWitness disconnected where
  certificate := atomBoundaryCertificate 6
  accepted := by decide +kernel

-- A closed nullary component survives the same guarded cap; connectedness is unnecessary.
example : GadgetWitness (capSix.gadget disconnected) := capSix.orderedWitness disconnectedWitness

example : (capSix.gadget disconnected).body =
    ([⟨false, []⟩, ⟨true, [.inl 0, .inl 1, .inr 0, .inl 1, .inl 2, .inl 3]⟩] :
      CSP Bool (Fin 4 ⊕ Fin 1)) := by
  rfl

-- Arbitrary starts are genuinely beyond a single shift.
example : List.ofFn ((finCycle (4 : Fin 6)).symm) = [2, 3, 4, 5, 0, 1] := by decide +kernel

end

end CslibFrontierTests.PlanarNormalizationBoundaryProgram

/-! Low-import clients of literal fresh-spoke attachment, including a repeated degree-four
variable in the body-plus-probe. Only actual support, rather than the whole label type, must
avoid the new marker. No normalization or finite label alphabet is required.
-/

namespace CslibFrontierTests.PlanarNormalizationBoundarySpoke

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity.CSP.OrderedBoundary

noncomputable section

example : Witness ([⟨(), [5, 6, 7]⟩] : CSP Unit ℕ) [5, 6, 7] :=
  Witness.namedAtom () (fun i : Fin 3 => i.val + 5) (by
    intro i j he
    apply Fin.ext
    change i.val + 5 = j.val + 5 at he
    omega)

private def repeated : CSP Unit ℕ := [⟨(), [0, 0, 0]⟩]

private def repeatedWitness : Witness repeated [0] where
  certificate := ⟨[6, 3, 0, 5, 2, 1, 4, 7]⟩
  accepted := by decide +kernel

example : Witness (repeated ++ [⟨(), [0, 1]⟩]) [1] :=
  repeatedWitness.freshSpoke (left := []) (right := []) ()
    (by decide +kernel) (by decide +kernel)

example : Witness ([⟨(), [0, 1]⟩] : CSP Unit ℕ) [1] :=
  (Witness.empty [0] (by decide +kernel)).freshSpoke (left := []) (right := []) ()
    (by decide +kernel) (by decide +kernel)

end

end CslibFrontierTests.PlanarNormalizationBoundarySpoke

/-! Literal expected tables of noncomputable witness constructors. Uniqueness derives the
identities from accepted tables and variable fibers of size at most two; the displayed
tables execute with kernel decision. No noncomputable preprocessing is claimed to execute.
-/

namespace CslibFrontierTests.PlanarNormalizationBoundaryTables

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity.CSP
open Cslib.Logic.PL.CSP.Normalization Cslib.Complexity.CSP.OrderedBoundary
open Cslib.Complexity.Graph

private theorem table_eq {Rel V : Type} [DecidableEq V] {F : CSP Rel V} {ports : List V}
    (w : Witness F ports) (c : RotationCertificate)
    (hdegree : ∀ d : Dart (incidenceGraph (probeBody F ports)), d.2 = false →
      (Finset.univ.filter fun e : Dart (incidenceGraph (probeBody F ports)) =>
        e.vertex = d.vertex).card ≤ 2)
    (hc : verify F ports c = true) : w.certificate = c := by
  obtain ⟨hw, _, hwo⟩ := (verifyRotationCertificate_eq_true_iff _ _).mp w.probe_accepted
  have hprobe := ((verify_eq_true_iff F ports c).mp hc).2
  obtain ⟨hc, _, hco⟩ := (verifyRotationCertificate_eq_true_iff _ _).mp hprobe
  exact rotationCertificate_eq_of_variable_degree_le_two hdegree hw hc
    ((verifyArgumentOrder_eq_true_iff hw).mpr hwo) ((verifyArgumentOrder_eq_true_iff hc).mpr hco)

example : (twistBodyWitness (n := 0) Fin.elim0).certificate = ⟨[]⟩ :=
  table_eq _ _ (by decide +kernel) (by decide +kernel)

example : (twistBodyWitness (fun _ : Fin 1 => true)).certificate =
    ⟨[2, 1, 0, 5, 6, 3, 4, 7]⟩ :=
  table_eq _ _ (by decide +kernel) (by decide +kernel)

example : (twistBodyWitness (fun _ : Fin 1 => false)).certificate =
    ⟨[2, 1, 0, 5, 6, 3, 4, 9, 10, 7, 8, 11]⟩ :=
  table_eq _ _ (by decide +kernel) (by decide +kernel)

example : (twistBodyWitness (fun _ : Fin 2 => true)).certificate =
    ⟨[4, 3, 8, 1, 0, 7, 14, 5, 2, 11, 12, 9, 10, 15, 6, 13]⟩ :=
  table_eq _ _ (by decide +kernel) (by decide +kernel)

example : (twistBodyWitness (fun _ : Fin 2 => false)).certificate =
    ⟨[4, 3, 12, 1, 0, 7, 8, 5, 6, 11, 22, 9, 2, 15, 16, 13, 14, 19, 20, 17,
      18, 23, 10, 21]⟩ := table_eq _ _ (by decide +kernel) (by decide +kernel)

example : (twistBodyWitness ![true, false]).certificate =
    ⟨[4, 3, 8, 1, 0, 7, 18, 5, 2, 11, 12, 9, 10, 15, 16, 13, 14, 19, 6, 17]⟩ :=
  table_eq _ _ (by decide +kernel) (by decide +kernel)

-- An independent cyclic-transport client uses the same unrestricted-arity uniqueness API.
example :
    ((Witness.atom (fun (_ : Unit) => 3) (fun _ _ => true) ()).normalizationRotate 2).certificate =
      ⟨[8, 3, 6, 5, 10, 1, 2, 9, 0, 11, 4, 7]⟩ :=
  table_eq _ _ (by decide +kernel) (by decide +kernel)

-- Empty-body source witnesses exercise every arbitrary/wrap zero and the guarded cap.
-- The allocated auxiliary block is retained even though none of its labels occurs.
private def emptyWithAux : PPGadget (fun _ : Unit => 0) (fun _ _ => true)
    (Set.univ : Set (Fin 6 → Bool)) where
  numAux := 2
  body := []
  wellFormed := by simp [WellFormed]
  correct _ := by simp [CSP.eval]

private def emptyWithAuxWitness : GadgetWitness emptyWithAux :=
  Witness.empty (List.ofFn Sum.inl) (List.nodup_ofFn.mpr Sum.inl_injective)

example (i : Fin 6) : (emptyWithAuxWitness.normalizationZero i).certificate =
    ⟨[0, 3, 2, 5, 4, 7, 6, 9, 8, 1]⟩ := by
  apply table_eq _ _
  · change ∀ d : Dart (incidenceGraph (probeBody ([] : CSP Unit (Fin 5 ⊕ Fin 2))
        (List.ofFn Sum.inl))), d.2 = false →
          (Finset.univ.filter fun e : Dart (incidenceGraph (probeBody
            ([] : CSP Unit (Fin 5 ⊕ Fin 2)) (List.ofFn Sum.inl))) =>
              e.vertex = d.vertex).card ≤ 2
    decide +kernel
  · change verify ([] : CSP Unit (Fin 5 ⊕ Fin 2)) (List.ofFn Sum.inl)
      ⟨[0, 3, 2, 5, 4, 7, 6, 9, 8, 1]⟩ = true
    decide +kernel

example : emptyWithAuxWitness.normalizationCap.certificate =
    ⟨[0, 3, 2, 5, 4, 7, 6, 1]⟩ := by
  apply table_eq _ _
  · change ∀ d : Dart (incidenceGraph (probeBody ([] : CSP Unit (Fin 4 ⊕ Fin 3))
        (List.ofFn Sum.inl))), d.2 = false →
          (Finset.univ.filter fun e : Dart (incidenceGraph (probeBody
            ([] : CSP Unit (Fin 4 ⊕ Fin 3)) (List.ofFn Sum.inl))) =>
              e.vertex = d.vertex).card ≤ 2
    decide +kernel
  · change verify ([] : CSP Unit (Fin 4 ⊕ Fin 3)) (List.ofFn Sum.inl)
      ⟨[0, 3, 2, 5, 4, 7, 6, 1]⟩ = true
    decide +kernel

-- The guard detects a genuinely higher-degree variable fiber; it is not vacuous.
example : ¬(∀ d : Dart (incidenceGraph ([⟨(), [0, 0, 0]⟩] : CSP Unit (Fin 1))),
    d.2 = false → (Finset.univ.filter fun e :
      Dart (incidenceGraph ([⟨(), [0, 0, 0]⟩] : CSP Unit (Fin 1))) =>
        e.vertex = d.vertex).card ≤ 2) := by decide +kernel

end CslibFrontierTests.PlanarNormalizationBoundaryTables

/-! Literal twist and completed Construction clients. Noncomputable witnesses are used as
proofs of acceptance; only the displayed explicit tables and coordinate maps execute by kernel
decision. Flipped ports retain their allocated but unused middle labels.
-/

namespace CslibFrontierTests.PlanarNormalizationBoundaryTwist

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open Cslib.Logic.PL.CSP.Normalization Cslib.Complexity.CSP.OrderedBoundary

noncomputable section

example : GadgetWitness (twistGadget (Set.univ : Set (Fin 0 → Bool)) Fin.elim0) :=
  twistBodyWitness _

example : GadgetWitness (twistGadget (Set.univ : Set (Fin 1 → Bool)) (fun _ => false)) :=
  twistBodyWitness _

example : GadgetWitness (twistGadget (Set.univ : Set (Fin 1 → Bool)) (fun _ => true)) :=
  twistBodyWitness _

example : GadgetWitness (twistGadget (Set.univ : Set (Fin 3 → Bool)) ![false, true, false]) :=
  twistBodyWitness _

example : twistBody (n := 0) Fin.elim0 = [⟨.relation, []⟩] := rfl

example : twistBody (fun _ : Fin 1 => true) =
    [⟨.relation, [.inr 0]⟩, ⟨.disequality, [.inr 0, .inl 0]⟩] := rfl

example : twistBody (fun _ : Fin 1 => false) =
    [⟨.relation, [.inr 0]⟩, ⟨.disequality, [.inr 0, .inr 1]⟩,
      ⟨.disequality, [.inr 1, .inl 0]⟩] := rfl

-- Complete actual-body/probe checking of literal tables, including the empty twist.
example : verify (twistBody (n := 0) Fin.elim0) (List.ofFn Sum.inl) ⟨[]⟩ = true := by
  decide +kernel

example : verify (twistBody (fun _ : Fin 1 => true)) (List.ofFn Sum.inl)
    ⟨[2, 1, 0, 5, 6, 3, 4, 7]⟩ = true := by decide +kernel

example : verify (twistBody (fun _ : Fin 1 => false)) (List.ofFn Sum.inl)
    ⟨[2, 1, 0, 5, 6, 3, 4, 9, 10, 7, 8, 11]⟩ = true := by decide +kernel

example : verify (twistBody (fun _ : Fin 2 => true)) (List.ofFn Sum.inl)
    ⟨[4, 3, 8, 1, 0, 7, 14, 5, 2, 11, 12, 9, 10, 15, 6, 13]⟩ = true := by decide +kernel

example : verify (twistBody (fun _ : Fin 2 => false)) (List.ofFn Sum.inl)
    ⟨[4, 3, 12, 1, 0, 7, 8, 5, 6, 11, 22, 9, 2, 15, 16, 13, 14, 19, 20, 17,
      18, 23, 10, 21]⟩ = true := by decide +kernel

example : verify (twistBody ![true, false]) (List.ofFn Sum.inl)
    ⟨[4, 3, 8, 1, 0, 7, 18, 5, 2, 11, 12, 9, 10, 15, 16, 13, 14, 19, 6, 17]⟩ = true := by
  decide +kernel

-- A reflected original ternary row must not pass the positive argument-order check.
example : verify (twistBody ![false, true, false]) (List.ofFn Sum.inl)
    ⟨[6, 3, 14, 5, 18, 1, 0, 9, 10, 7, 8, 13, 30, 11, 2, 17, 28, 15,
      4, 21, 22, 19, 20, 25, 26, 23, 24, 29, 16, 31, 12, 27]⟩ = true := by
  decide +kernel

example : Cslib.Complexity.CSP.verifyArgumentOrder
    (probeBody (twistBody ![false, true, false]) (List.ofFn Sum.inl))
      ⟨[6, 5, 14, 1, 18, 3, 0, 9, 10, 7, 8, 13, 30, 11, 2, 17, 28, 15,
        4, 21, 22, 19, 20, 25, 26, 23, 24, 29, 16, 31, 12, 27]⟩ = false := by
  decide +kernel

-- Flipped middle labels remain allocated and do not occur in the literal body.
example : (Sum.inr (3 : Fin 4) : Fin 2 ⊕ Fin 4) ∉ (twistBody ![false, true]).vars := by
  decide +kernel

example (R : Set (Fin 2 → Bool)) : (twistGadget R (fun _ => true)).numAux = 4 := rfl

example {n : ℕ} {R : Set (Fin n → Bool)} (c : Construction R) :
    verify c.gadget.body (List.ofFn Sum.inl) c.orderedWitness.certificate = true ∧
      c.gadget.numAux ≤ 3 * n - 4 :=
  ⟨c.orderedWitness.accepted, c.numAux_bound⟩

-- The original existence theorem now supplies an actual accepted ordered gadget too.
example {n : ℕ} (R : Set (Fin n → Bool)) (hne : R.Nonempty)
    (hself : IsSelfComplementary R)
    (hfail : ¬IsEvenDeltaMatroid (cyclicDifferenceRelation R)) :
    ∃ c : Construction R, Nonempty (GadgetWitness c.gadget) := by
  obtain ⟨_, ⟨c⟩⟩ := exists_construction R hne hself hfail
  exact ⟨c, ⟨c.orderedWitness⟩⟩

end

end CslibFrontierTests.PlanarNormalizationBoundaryTwist

-- Ensure the mathematical normalization endpoint does not import the runtime compiler.
open Lean Elab Command in
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if (`CslibFrontier.Computability.PolyTime.CSP.Gadget.ConstructionCompiler).isPrefixOf name then
      throwError "normalization audit: mathematical endpoint imports runtime compiler {name}"
