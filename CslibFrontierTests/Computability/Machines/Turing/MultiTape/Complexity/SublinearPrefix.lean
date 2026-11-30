/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

/-! # Clients of sublinear framed-prefix extraction certificates -/

open Turing.MultiTapeTM

/-- Sublinear first projection on `encBits × encBits` (covering empty prefix `u = []`) has bounds
independent of the suffix `v`. -/
example : ComputableInO (fun p : List Bool × List Bool => p.1)
    (encPair encBits encBits) encBits
    (fun p => (encBits p.1).length) (fun p => (encBits p.1).length) :=
  ComputableInO.fstAfterFrame encBits

/-- Sublinear first projection on `encNat × encBits` (covering `0`, where `encNat 0 = []`). -/
example : ComputableInO (fun p : ℕ × List Bool => p.1)
    (encPair encNat encBits) encNat
    (fun p => (encNat p.1).length) (fun p => (encNat p.1).length) :=
  ComputableInO.fstAfterFrame encNat

/-- Sublinear prefix extraction with `L a = 0` (always returns `[]` without scanning `v`). -/
example : ComputableInO (fun p : List Bool × List Bool => p.2.take 0)
    (encPair encBits encBits) encBits
    (fun p => (encBits p.1).length + (encBits p.1).length + 0)
    (fun p => (encBits p.1).length + 0 + 0) :=
  ComputableInO.takeAfterFrame (L := fun _ : List Bool => 0)
    (ComputableInO.constZero 0)

/-- Sublinear prefix extraction with unary length header `L n = n`, covering `L = 0`, `L ≤ |v|`,
and `L > |v|`. -/
example : ComputableInO (fun p : ℕ × List Bool => p.2.take p.1)
    (encPair encUnary encBits) encBits
    (fun p => (encUnary p.1).length + (encUnary p.1).length + p.1)
    (fun p => (encUnary p.1).length + (encUnary p.1).length + p.1) :=
  ComputableInO.takeAfterFrame (L := fun n : ℕ => n)
    (ComputableInO.of_eq (f := fun n : ℕ => n) (encIn := encUnary) (encMid := encUnary)
      fun _ => rfl)

/-- Composing `takeAfterFrame` with `ComputableInO.lengthUnary`: extract `v.take u.length` in time
and charged space `O(|u|)` independent of `|v|`. -/
example : ComputableInO (fun p : List Bool × List Bool => p.2.take p.1.length)
    (encPair encBits encBits) encBits
    (fun p => (encBits p.1).length + p.1.length + p.1.length)
    (fun p => (encBits p.1).length + p.1.length + p.1.length) :=
  ComputableInO.takeAfterFrame ComputableInO.lengthUnary

/-- Composing `takeAfterFrame` with a downstream `ComputableInO` function (`lengthUnary`). -/
example : ComputableInO (fun p : List Bool × List Bool => (p.2.take p.1.length).length)
    (encPair encBits encBits) encUnary
    (fun p => ((encBits p.1).length + p.1.length + p.1.length) + (p.2.take p.1.length).length)
    (fun p => ((encBits p.1).length + p.1.length + p.1.length) + (p.2.take p.1.length).length) :=
  ComputableInO.lengthUnary.comp (ComputableInO.takeAfterFrame ComputableInO.lengthUnary)

/-- Concrete boundary witnesses for empty prefix `u = []`, empty suffix `v = []`, `L = 0`, and
`L > v.length`. -/
example : (encBits []).length = 0 := rfl
example : (encNat 0).length = 0 := rfl
example : (([true, false] : List Bool).take 0) = [] := rfl
example : (([true, false] : List Bool).take 5) = [true, false] := rfl
example : (([] : List Bool).take 3) = [] := rfl
example : encPair encBits encBits ([], [true, false]) = false :: [true, false] := rfl
