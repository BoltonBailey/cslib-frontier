/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Nat

/-! # Clients of linear-time binary natural arithmetic certificates -/

open Turing.MultiTapeTM

/-- Composing `natSub`, `natMul2`, and `natDiv2` preserves degree `(1, 1)`. -/
example : ComputableInDegree (fun p : ℕ × ℕ => (2 * p.1 - p.2) / 2)
    (encPair encNat encNat) encNat 1 1 :=
  (ComputableInDegree.natDiv2.comp
    (ComputableInDegree.natSub.comp
      ((ComputableInDegree.natMul2.comp (ComputableInDegree.fst encNat encNat)).prod
        (ComputableInDegree.snd encNat encNat)))).mono

/-- Composing `natMod2` after `natSub` keeps constant output degree `0`. -/
example : ComputableInDegree (fun p : ℕ × ℕ => decide ((p.1 - p.2) % 2 = 1))
    (encPair encNat encNat) encBool 1 0 :=
  (ComputableInDegree.natMod2.comp ComputableInDegree.natSub).mono

/-- Composing `natBitLen` after `natSub` yields linear-time bit-length of a difference. -/
example : ComputableInDegree (fun p : ℕ × ℕ => (p.1 - p.2).bits.length)
    (encPair encNat encNat) encNat 1 1 :=
  (ComputableInDegree.natBitLen.comp ComputableInDegree.natSub).mono

/-- Linear-time subtraction weakens directly to `ComputableInO` in linear time and charged space. -/
example : ComputableInO (fun p : ℕ × ℕ => p.1 - p.2) (encPair encNat encNat) encNat
    (fun p => (encPair encNat encNat p).length) (fun p => (encPair encNat encNat p).length) :=
  ComputableInDegree.natSub.inO_one

/-- Underflow and zero-operand specializations of `natSub` elaborate directly. -/
example : ComputableInDegree (fun n : ℕ => 0 - n) encNat encNat 1 1 :=
  (ComputableInDegree.natSub.comp
    ((ComputableInDegree.const 0).prod ComputableInDegree.id')).mono

example : ComputableInDegree (fun n : ℕ => n - 2 * n) encNat encNat 1 1 :=
  (ComputableInDegree.natSub.comp
    (ComputableInDegree.id'.prod ComputableInDegree.natMul2)).mono

/-- Concrete boundary values for binary subtraction (zero and underflow), shifts, parity, and
bit-length. -/
example : (0 : ℕ) - 0 = 0 := rfl
example : (0 : ℕ) - 5 = 0 := rfl
example : (3 : ℕ) - 7 = 0 := rfl
example : (8 : ℕ) - 3 = 5 := rfl
example : (0 : ℕ) / 2 = 0 := rfl
example : (1 : ℕ) / 2 = 0 := rfl
example : (5 : ℕ) / 2 = 2 := rfl
example : 2 * (0 : ℕ) = 0 := rfl
example : decide ((0 : ℕ) % 2 = 1) = false := rfl
example : decide ((1 : ℕ) % 2 = 1) = true := rfl
example : decide ((2 : ℕ) % 2 = 1) = false := rfl
example : (0 : ℕ).bits.length = 0 := rfl
example : (1 : ℕ).bits.length = 1 := rfl
example : (8 : ℕ).bits.length = 4 := rfl
