/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.UnaryDivision
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Tactic.PolyTime.Init
public import Mathlib.Data.Nat.NthRoot.Defs
public import CslibFrontier.Foundations.Data.Nat.CeilQuarter

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Polynomial-time unary arithmetic primitives

This module provides reusable deterministic multi-tape Turing machine complexity bounds for
arithmetic operations on unary-encoded natural numbers. Linear-time division by a constant is in
`Complexity.BigO.UnaryDivision`, which it re-exports.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.unary_nthRoot'`: polynomial-time unary integer `q`-th
  root `Nat.nthRoot`, obtained by composing `ComputableInPolyTime.binary_nthRoot'` with unary/binary
  conversions (handling the zero exponent `Nat.nthRoot 0 n = 1` via the `n + 1` output bound).
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_ceilQuarter` computes the ceiling fourth root.
* `Turing.MultiTapeTM.ComputableInPolyTime.two_pow_unary`: compute `2 ^ f a` in unary when
  `2 ^ f a` is polynomially bounded in the input encoding length.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_casesOn`: a case split on a unary natural.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.ForMathlib.Nat (ceilQuarter ceilQuarter_le_self le_ceilQuarter_pow)

/-- Integer `q`-th root `Nat.nthRoot` of computed unary natural numbers is computable in
polynomial time with unary output. When `q a = 0`, `Nat.nthRoot 0 (n a) = 1 ≤ n a + 1`; when
`q a ≠ 0`, `Nat.nthRoot (q a) (n a) ≤ n a ≤ n a + 1`. -/
@[fun_prop]
theorem ComputableInPolyTime.unary_nthRoot' {α : Type} {input : α ↪ List Bool} {q n : α → ℕ}
    (hq : ComputableInPolyTime q input encUnary)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => Nat.nthRoot (q a) (n a)) input encUnary := by
  refine ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_nthRoot' hq (ComputableInPolyTime.unary_to_binary.comp hn))
    (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
    (fun a => ?_)
  rcases eq_or_ne (q a) 0 with hq0 | hq0
  · simp [hq0]
  · exact ((Nat.le_self_pow hq0 _).trans (Nat.pow_nthRoot_le (.inl hq0))).trans (Nat.le_succ (n a))

/-- The ceiling fourth root on unary input is computable in polynomial time by finding the
first fourth power at least as large as the input. -/
theorem ComputableInPolyTime.unary_ceilQuarter :
    ComputableInPolyTime ceilQuarter encUnary encUnary := by
  open ComputableInPolyTime in
  have h := findIdxWithInput (pred := fun n j : ℕ => decide (n ≤ j ^ 4))
    (range.comp (unary_add' (id' (encIn := encUnary)) (const 1)))
    (unary_le' (fst encUnary encUnary) ((unary_pow 4).comp (snd encUnary encUnary)))
  apply h.of_enc_eq
  intro n
  congr 1
  symm
  apply (List.findIdx_eq (by simpa using Nat.lt_succ_of_le (ceilQuarter_le_self n))).2
  simp only [Function.comp_apply, List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨le_ceilQuarter_pow n, fun j hj => Nat.find_min (p := fun r => n ≤ r ^ 4) _ hj⟩

/-- Compute `2 ^ f a` in unary when `2 ^ f a` is polynomially bounded in the input length. -/
theorem ComputableInPolyTime.two_pow_unary {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary)
    (hbudget : PolyBounded (fun a => (input a).length) (fun a => 2 ^ f a)) :
    ComputableInPolyTime (fun a => 2 ^ f a) input encUnary := by
  open ComputableInPolyTime in
  obtain ⟨c, d, hle⟩ := hbudget.exists_le
  have hlen := encoding_length input
  exact binary_to_unary_bounded (binary_two_pow.comp hf) (by fun_prop) hle

/-- A case split on a natural given in unary is polynomial-time when both branches are. The
successor branch reads the predecessor in unary. -/
theorem ComputableInPolyTime.unary_casesOn {α β : Type} {input : α ↪ List Bool}
    {encB : β ↪ List Bool} {n : α → ℕ} {fZero : α → β} {fSucc : α → ℕ → β}
    (hn : ComputableInPolyTime n input encUnary)
    (hZero : ComputableInPolyTime fZero input encB)
    (hSucc : ComputableInPolyTime (fun p : α × ℕ => fSucc p.1 p.2) (encProd input encUnary)
      encB) :
    ComputableInPolyTime (fun a => Nat.casesOn (n a) (fZero a) (fSucc a)) input encB := by
  have h := ite_decide (decide_eq' hn (const 0)) hZero
    (hSucc.comp (id'.prod (unary_sub' hn (const 1))))
  exact h.of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    cases n a <;> simp

end Turing.MultiTapeTM
