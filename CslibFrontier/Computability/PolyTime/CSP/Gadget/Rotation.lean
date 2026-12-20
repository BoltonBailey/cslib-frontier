/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Substitution.Table
import CslibFrontier.Computability.PolyTime.CSP.Gadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.PermutationTable
import CslibFrontier.Tactic.PolyTime

/-!
# Positional rotation tables for fixed-gadget replacement

The target body is exactly `replaceGadgets`, with its existing even/odd fresh namespaces.
Local rotation blocks use local **occurrence positions**. At each original variable, its
source successor cycle orders the blocks of its distinct source incidences, even when the
same variable occurs repeatedly in one constraint. Target argument rotations are built
from the target's actual ordered scope lists, so no relation is reflected.

Every loop is funded by a source, template, or target list. Binary source names and invalid
binary successor entries are lookup data, not loop bounds. Fixed template preprocessing is
nonuniform in the language. This module defines the executed positional table construction;
its vertex-fiber and componentwise numerical Euler properties are separate proof obligations.
-/

public section

namespace Cslib.Complexity.CSP.GadgetRotation

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM Graph.RotationCertificate
open Cslib.ForMathlib.List (nextInCycles)

variable {Src Rel : Type}

/-- Native bounded successor walking on binary tables and binary starts. The result keeps
binary entries as data and uses only the table length as its iteration clock. -/
theorem computableInPolyTime_cycleWord :
    ComputableInPolyTime (fun p : Graph.RotationCertificate × ℕ => cycleWord p.1 p.2)
      (encProd Graph.encRotationCertificate encNat) (encList encNat) := by
  have _ : ComputableInPolyTime (fun p : Graph.RotationCertificate × ℕ =>
      (List.range p.1.successor.length).map fun k =>
        PermutationTable.walk p.1.successor (k + 1) p.2)
      (encProd Graph.encRotationCertificate encNat) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime) (by polytime)
  polytime [cycleWord]

/-- Fixed template prefix counts use unary list positions and native framed input sizes. -/
theorem computableInPolyTime_occurrencePrefix [Finite Src]
    (encSrc : Src ↪ List Bool) (templates : Src → CSP Rel (Bool × ℕ)) :
    ComputableInPolyTime (fun p : CSP Src ℕ × ℕ => occurrencePrefix templates p.1 p.2)
      (encProd (encCSP encSrc encNat) encUnary) encUnary := by
  have ht : ComputableInPolyTime (fun r => (templates r).vars) encSrc
      (encList (encProd encBool encUnary)) := .of_finite _
  unfold occurrencePrefix
  exact (ComputableInPolyTime.length_list _).comp <|
    ComputableInPolyTime.flatMapWithInput (encA := encConstraint encSrc encNat)
      (by polytime [encCSP]) (ht.comp' (g := fun p : (CSP Src ℕ × ℕ) × Constraint Src ℕ => p.2.rel)
        (by polytime [encCSP]))

/-- Shift unary occurrence positions by a unary prefix; this is independent of labels. -/
theorem computableInPolyTime_shiftBlock :
    ComputableInPolyTime (fun p : ℕ × List ℕ => shiftBlock p.1 p.2)
      (encProd encUnary (encList encUnary)) (encList encUnary) := by
  polytime [shiftBlock]

/-- The next-slot computation scans actual unary occurrence words. -/
theorem computableInPolyTime_nextInCycles :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => nextInCycles p.1 p.2)
      (encProd (encList (encList encUnary)) encUnary) encUnary := by
  have _ := ComputableInPolyTime.findWithInput (encA := encList encUnary)
    (test := fun (q : List (List ℕ) × ℕ) (c : List ℕ) => decide (q.2 ∈ c))
    (ComputableInPolyTime.fst _ _) (by polytime)
  polytime [nextInCycles]

/-- A source body, framed, followed by its unary constraint and argument positions. -/
abbrev encBlockRecordInput (encSrc : Src ↪ List Bool) :=
  encProd (encCSP encSrc encNat) (encProd encUnary encUnary)

/-- Native expansion of a recorded positional incidence. The constraint scan is funded by
its original list, independently of the two indices. -/
theorem computableInPolyTime_blockAtRecord [Finite Src]
    (encSrc : Src ↪ List Bool) (templates : Src → CSP Rel (Bool × ℕ))
    (freeBlocks : Src → List (List ℕ)) :
    ComputableInPolyTime (fun p : CSP Src ℕ × (ℕ × ℕ) =>
      blockAtRecord templates freeBlocks p.1 p.2)
      (encBlockRecordInput encSrc) (encList encUnary) := by
  have _ : ComputableInPolyTime freeBlocks encSrc (encList (encList encUnary)) := .of_finite _
  have _ := computableInPolyTime_shiftBlock
  have _ := computableInPolyTime_occurrencePrefix encSrc templates
  polytime [blockAtRecord, encBlockRecordInput, encCSP]

/-- Read a local block through a binary source-dart lookup, with unary returned positions.
The runtime theorem covers huge malformed certificate indices without a validity premise. -/
theorem computableInPolyTime_incidenceBlock [Finite Src]
    (encSrc : Src ↪ List Bool) (templates : Src → CSP Rel (Bool × ℕ))
    (freeBlocks : Src → List (List ℕ)) :
    ComputableInPolyTime (fun p : CSP Src ℕ × ℕ =>
      incidenceBlock templates freeBlocks p.1 p.2)
      (encProd (encCSP encSrc encNat) encNat) (encList encUnary) := by
  have hocc := computableInPolyTime_occurrences encSrc encNat
  have _ := computableInPolyTime_blockAtRecord encSrc templates freeBlocks
  polytime [incidenceBlock]

/-- A CSP/certificate pair, framed, followed by a binary original variable name. -/
abbrev encVariableBlockInput (encSrc : Src ↪ List Bool) :=
  encProd (encCSPRotationCertificate encSrc encNat) encNat

/-- Source rotations splice local blocks natively; all original names stay binary. -/
theorem computableInPolyTime_variableBlock [Finite Src]
    (encSrc : Src ↪ List Bool) (templates : Src → CSP Rel (Bool × ℕ))
    (freeBlocks : Src → List (List ℕ)) :
    ComputableInPolyTime (fun p : (CSP Src ℕ × Graph.RotationCertificate) × ℕ =>
      variableBlock templates freeBlocks p.1.1 p.1.2 p.2)
      (encVariableBlockInput encSrc) (encList encUnary) := by
  have hocc := computableInPolyTime_occurrences encSrc encNat
  have _ := computableInPolyTime_cycleWord
  have _ := computableInPolyTime_incidenceBlock encSrc templates freeBlocks
  polytime [variableBlock, encVariableBlockInput, encCSPRotationCertificate]

private theorem auxiliaryCycles_polyTime [Finite Src] (encSrc : Src ↪ List Bool)
    (templates : Src → CSP Rel (Bool × ℕ)) (auxiliaryBlocks : Src → List (List ℕ)) :
    ComputableInPolyTime (fun F : CSP Src ℕ => F.zipIdx.flatMap fun entry =>
      (auxiliaryBlocks entry.1.rel).map (shiftBlock (occurrencePrefix templates F entry.2)))
      (encCSP encSrc encNat) (encList (encList encUnary)) := by
  have _ : ComputableInPolyTime auxiliaryBlocks encSrc (encList (encList encUnary)) := .of_finite _
  have _ := computableInPolyTime_shiftBlock
  have _ := computableInPolyTime_occurrencePrefix encSrc templates
  polytime [encCSP]

/-- The full list of target variable cycles is native polynomial-time on every raw input.
The fixed local words may be precomputed nonuniformly; no planarity search is executed. -/
theorem computableInPolyTime_replacementCycles [Finite Src]
    (encSrc : Src ↪ List Bool) (templates : Src → CSP Rel (Bool × ℕ))
    (freeBlocks auxiliaryBlocks : Src → List (List ℕ)) :
    ComputableInPolyTime (fun p : CSP Src ℕ × Graph.RotationCertificate =>
      replacementCycles templates freeBlocks auxiliaryBlocks p.1 p.2)
      (encCSPRotationCertificate encSrc encNat) (encList (encList encUnary)) := by
  have _ := computableInPolyTime_distinctVars encSrc encNat
  have _ := computableInPolyTime_variableBlock encSrc templates freeBlocks
  have _ := auxiliaryCycles_polyTime encSrc templates auxiliaryBlocks
  polytime [replacementCycles, encCSPRotationCertificate]

/-- Target occurrence words and their candidate variable cycles, with both parts framed.
Source variable labels remain binary; candidate local occurrence positions are unary. -/
abbrev encTargetCycles (encRel : Rel ↪ List Bool) :=
  encProd (encCSP encRel encNat) (encList (encList encUnary))

private theorem successorPairs_polyTime (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : CSP Rel ℕ × List (List ℕ) => successorPairs p.1 p.2)
      (encTargetCycles encRel) (encList (encProd encUnary encUnary)) := by
  have hocc := computableInPolyTime_occurrences encRel encNat
  unfold successorPairs encTargetCycles
  refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx _).comp (by polytime)) ?_
  let encE := encProd (encProd (encCSP encRel encNat) (encList (encList encUnary)))
    (encProd (encOccurrenceRecord encNat) encUnary)
  have _ : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × List (List ℕ)) × (CSP.OccurrenceRecord ℕ × ℕ) =>
        nextInCycles p.1.2 p.2.2) encE encUnary := by
    refine computableInPolyTime_nextInCycles.comp'
      (g := fun p : (CSP Rel ℕ × List (List ℕ)) × (CSP.OccurrenceRecord ℕ × ℕ) => (p.1.2, p.2.2)) ?_
    polytime [encE]
  have _ : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × List (List ℕ)) × (CSP.OccurrenceRecord ℕ × ℕ) =>
        argumentNextIndex p.1.1 p.2.1.constraint p.2.1.pos) encE encUnary := by
    refine (argumentNextIndex_polyTime encRel encNat).comp'
      (g := fun p : (CSP Rel ℕ × List (List ℕ)) × (CSP.OccurrenceRecord ℕ × ℕ) =>
        ((p.1.1, p.2.1.constraint), p.2.1.pos)) ?_
    polytime [encE]
  polytime

/-- Emitting the complete framed successor certificate is native polynomial-time, including
malformed words and empty targets. The counter encodings are converted explicitly to binary. -/
theorem computableInPolyTime_certificate (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : CSP Rel ℕ × List (List ℕ) => certificate p.1 p.2)
      (encTargetCycles encRel) Graph.encRotationCertificate := by
  have _ := successorPairs_polyTime encRel
  polytime [certificate]

/-- Full native computation of the explicit candidate target certificate from the original
CSP and original binary source certificate. There is no valid-input premise on this bound. -/
theorem computableInPolyTime_replacementCertificate [Finite Src]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool) (B : ℕ)
    (templates : Src → CSP Rel (Bool × ℕ))
    (freeBlocks auxiliaryBlocks : Src → List (List ℕ)) :
    ComputableInPolyTime (fun p : CSP Src ℕ × Graph.RotationCertificate =>
      replacementCertificate B templates freeBlocks auxiliaryBlocks p.1 p.2)
      (encCSPRotationCertificate encSrc encNat) Graph.encRotationCertificate := by
  have _ := computableInPolyTime_replaceGadgets encSrc encRel B templates
  have _ := computableInPolyTime_replacementCycles encSrc templates freeBlocks auxiliaryBlocks
  have _ := computableInPolyTime_certificate encRel
  polytime [replacementCertificate, encCSPRotationCertificate]

end Cslib.Complexity.CSP.GadgetRotation
