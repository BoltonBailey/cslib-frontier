/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PolyTime.CSP.BoundaryAppend
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Boundary
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Nullary
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Symbols

/-!
# Rotation certificate, reindexing, boundary-append, and point-declaration tests

Kernel-checked regression tests for `RotationCertificate` verification (`verifyRotation`,
`verifyGenusZero`, `faceTable`, `restrictPrefix`, `reindex`, `appendRawCertificate`) and
point/nullary/relation-tag transport.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.RotationCertificate

section Core

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open RotationCertificate

example : verifyGenusZero ⟨[], []⟩ ⟨[]⟩ = true := by decide
example : verifyGenusZero ⟨[0, 10, 10], []⟩ ⟨[]⟩ = true := by decide

-- A bridge has one two-dart face orbit.
example : verifyGenusZero ⟨[0, 1], [(0, 1)]⟩ ⟨[0, 1]⟩ = true := by decide
example : faceTable ⟨[0, 1], [(0, 1)]⟩ ⟨[0, 1]⟩ = [1, 0] := by decide
example : (List.range 2).countP (faceRepBool 2 [1, 0]) = 1 := by decide

private def bridgeRotation : RotationSystem ⟨[0, 1], [(0, 1)]⟩ where
  rotate := Equiv.refl _
  sameCycle_iff := by decide

example : ¬bridgeRotation.IsFaceRepresentative (0, true) := by
  intro h
  have hh := h (0, false) (by decide)
  have : 1 ≤ 0 := hh
  omega

-- A loop retains two darts, and both singleton face orbits must be counted.
example : verifyGenusZero ⟨[0], [(0, 0)]⟩ ⟨[1, 0]⟩ = true := by decide
example : faceTable ⟨[0], [(0, 0)]⟩ ⟨[1, 0]⟩ = [0, 1] := by decide
example : (List.range 2).countP (faceRepBool 2 [0, 1]) = 2 := by decide
example : verifyRotation ⟨[0], [(0, 0)]⟩ ⟨[0, 1]⟩ = false := by decide

private def parallelThree : Graph := ⟨[0, 1], [(0, 1), (0, 1), (0, 1)]⟩

example : verifyGenusZero parallelThree ⟨[2, 5, 4, 1, 0, 3]⟩ = true := by decide
example : verifyRotation parallelThree ⟨[2, 3, 4, 5, 0, 1]⟩ = true := by decide
example : verifyGenusZero parallelThree ⟨[2, 3, 4, 5, 0, 1]⟩ = false := by decide
example : (List.range 6).countP
    (faceRepBool 6 (faceTable parallelThree ⟨[2, 5, 4, 1, 0, 3]⟩)) = 3 := by decide
example : (List.range 6).countP
    (faceRepBool 6 (faceTable parallelThree ⟨[2, 3, 4, 5, 0, 1]⟩)) = 1 := by decide

-- Each component gets its own Euler test; isolates use their point-component face convention.
example : verifyGenusZero ⟨[0, 1, 2, 3, 99], [(0, 1), (2, 3)]⟩ ⟨[0, 1, 2, 3]⟩ = true := by
  decide
example : verifyGenusZero ⟨[0, 1, 2, 3], [(0, 1), (0, 1), (0, 1), (2, 3)]⟩
    ⟨[2, 3, 4, 5, 0, 1, 6, 7]⟩ = false := by decide

example : verifyRotation ⟨[0, 1], [(0, 1)]⟩ ⟨[0]⟩ = false := by decide
example : verifyRotation ⟨[0, 1], [(0, 1)]⟩ ⟨[0, 1, 2]⟩ = false := by decide
example : verifyRotation ⟨[0, 1], [(0, 1)]⟩ ⟨[0, 0]⟩ = false := by decide
example : verifyRotation ⟨[0, 1], [(0, 1)]⟩ ⟨[0, 2 ^ 100]⟩ = false := by decide
example : verifyRotation ⟨[0], [(0, 1)]⟩ ⟨[0, 1]⟩ = false := by decide
example : Cslib.PermutationTable.walk [2 ^ 100] 3 (2 ^ 100) = 0 := by decide
example : verifyGenusZero ⟨[2 ^ 100, 2 ^ 100 + 1], [(2 ^ 100, 2 ^ 100 + 1)]⟩
    ⟨[0, 1]⟩ = true := by decide

-- Automation composes the native checker with a concrete certificate supplier.
example : ComputableInPolyTime (fun G : Graph => verifyGenusZero G ⟨[]⟩) encGraph encBool := by
  fun_prop

end Core

section RestrictionAndPrograms

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP Cslib.Complexity.Graph
open OrderedBoundary
open Cslib.ForMathlib.Nat (blockMove)

example : (restrictPrefix 2 ⟨[0, 3, 2, 1]⟩).successor = [0, 1] := by decide +kernel

example : RotationCertificate.verifyRotation ⟨[0], [(0, 0), (0, 0)]⟩ ⟨[2, 3, 1, 0]⟩ = true ∧
    RotationCertificate.verifyGenusZero ⟨[0], [(0, 0), (0, 0)]⟩ ⟨[2, 3, 1, 0]⟩ = false := by
  decide +kernel

private def singlePort : RotationCertificate := ⟨[2, 1, 0, 3]⟩
private def body : CSP Unit ℕ := [⟨(), [0]⟩, ⟨(), [1]⟩]

example : (RotationCertificate.reindex ⟨[]⟩ 2 (· + 7) (fun _ => 2 ^ 250)).successor =
    [7, 7] := by decide +kernel

example : (List.range 9).map (blockMove 2 3 4) = [0, 1, 6, 7, 8, 2, 3, 4, 5] := by
  decide +kernel

example : (RotationCertificate.reindex ⟨List.range 9⟩ 9
    (blockMove 2 3 4) (blockMove 2 4 3)).successor = List.range 9 := by
  decide +kernel

example : (appendRawCertificate 1 1 1 1 singlePort singlePort).successor =
    [6, 1, 4, 3, 2, 7, 0, 5] := by decide +kernel

example : verify body [0, 1] (appendRawCertificate 1 1 1 1 singlePort singlePort) = true := by
  decide +kernel

example : (appendRawCertificate 1 1 1 0 singlePort ⟨[0, 1]⟩).successor =
    [4, 1, 2, 3, 0, 5] := by decide +kernel

example : verify body [0] (appendRawCertificate 1 1 1 0 singlePort ⟨[0, 1]⟩) = true := by
  decide +kernel

example : appendRawCertificate 0 0 0 0 ⟨[]⟩ ⟨[]⟩ = ⟨[]⟩ := rfl

end RestrictionAndPrograms

section PointDeclarations

open Cslib.Complexity Graph Graph.RotationCertificate Cslib.Logic.PL

private abbrev edges : List (ℕ × ℕ) := [(7, 8), (99, 99)]
private abbrev vertices : List ℕ := [7, 8, 99]
private abbrev morePoints : List ℕ := [1000, 99, 8, 7, 7, 2 ^ 250]

example : verifyGenusZero ⟨vertices, edges⟩ ⟨[0, 1, 3, 2]⟩ = true ∧
    verifyGenusZero ⟨morePoints, edges⟩ ⟨[0, 1, 3, 2]⟩ = true := by decide +kernel

-- Omitting an incident endpoint changes raw acceptance.
example : verifyGenusZero ⟨[7], [(7, 8)]⟩ ⟨[0, 1]⟩ = false ∧
    verifyGenusZero ⟨[7, 8], [(7, 8)]⟩ ⟨[0, 1]⟩ = true := by decide +kernel

-- Adding points cannot repair positive genus.
example : verifyRotation ⟨[0, 8, 8], [(0, 0), (0, 0)]⟩ ⟨[2, 3, 1, 0]⟩ = true ∧
    verifyGenusZero ⟨[0, 8, 8], [(0, 0), (0, 0)]⟩ ⟨[2, 3, 1, 0]⟩ = false := by decide +kernel

private abbrev cspBody : CSP Bool ℕ := [⟨true, [7, 7]⟩, ⟨false, []⟩]

example :
    CSP.verifyRotationCertificate (cspBody ++ [Constraint.mk false []]) ⟨[2, 3, 0, 1]⟩ = true := by
  rw [CSP.verifyRotationCertificate_append_nullary]
  decide +kernel

private abbrev reversed : CSP Bool ℕ := [⟨true, [7, 9, 11]⟩, ⟨false, [7, 11, 9]⟩]
private abbrev sameOrder : CSP Bool ℕ := [⟨true, [7, 9, 11]⟩, ⟨false, [7, 9, 11]⟩]

example : CSP.verifyRotationCertificate (reversed.map fun c => ⟨(), c.scope⟩)
    ⟨[6, 3, 10, 5, 8, 1, 0, 9, 4, 11, 2, 7]⟩ = true := by
  rw [CSP.verifyRotationCertificate_mapRelation reversed (fun _ => ())]
  decide +kernel

example : CSP.verifyRotationCertificate (sameOrder.map fun c => ⟨(), c.scope⟩)
    ⟨[6, 3, 8, 5, 10, 1, 0, 9, 2, 11, 4, 7]⟩ = false := by
  rw [CSP.verifyRotationCertificate_mapRelation sameOrder (fun _ => ())]
  decide +kernel

end PointDeclarations

end CslibFrontierTests.RotationCertificate
