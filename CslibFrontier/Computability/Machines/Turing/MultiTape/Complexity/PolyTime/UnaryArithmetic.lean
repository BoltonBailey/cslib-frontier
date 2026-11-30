/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Tactic.PolyTime.Init
public import Mathlib.Data.Nat.NthRoot.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Linear- and polynomial-time unary arithmetic primitives

This module provides reusable deterministic multi-tape Turing machine complexity bounds for basic
arithmetic operations on unary-encoded natural numbers:

## Main results

* `Turing.MultiTapeTM.computableInO_unary_div_const`: integer division `m ↦ m / k` by any positive
  constant `k ≥ 1` is computable in linear time and space on unary naturals via a `k`-state finite
  transducer.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_nthRoot'`: polynomial-time unary integer `q`-th
  root `Nat.nthRoot`, obtained by composing `ComputableInPolyTime.binary_nthRoot'` with unary/binary
  conversions (handling the zero exponent `Nat.nthRoot 0 n = 1` via the `n + 1` output bound).
-/

public section

namespace Turing.MultiTapeTM

/-! ### Linear-time unary division by a positive constant -/

private def divConstUnaryT (k : ℕ) (hk : 1 ≤ k) : Transducer Bool (Fin k) where
  q₀ := ⟨0, hk⟩
  step r _ :=
    if h : r.val + 1 < k then (⟨r.val + 1, h⟩, [])
    else (⟨0, hk⟩, [true])
  final _ := []
  length_step_le r _ := by split_ifs <;> simp
  length_final_le _ := by simp

private lemma divConstUnaryT_run (k : ℕ) (hk : 1 ≤ k) :
    ∀ (m r : ℕ) (hr : r < k),
      (divConstUnaryT k hk).run ⟨r, hr⟩ (List.replicate m true) =
        List.replicate ((m + r) / k) true := by
  intro m
  induction m with
  | zero =>
    intro r hr
    simp only [List.replicate_zero, Transducer.run_nil, divConstUnaryT, zero_add,
      Nat.div_eq_of_lt hr]
  | succ m ih =>
    intro r hr
    rw [List.replicate_succ, Transducer.run_cons]
    by_cases hlt : r + 1 < k
    · have hst : (divConstUnaryT k hk).step ⟨r, hr⟩ true = (⟨r + 1, hlt⟩, []) := by
        simp [divConstUnaryT, hlt]
      rw [hst, List.nil_append, ih (r + 1) hlt]
      congr 1
      rw [show m + 1 + r = m + (r + 1) by omega]
    · have hst : (divConstUnaryT k hk).step ⟨r, hr⟩ true = (⟨0, hk⟩, [true]) := by
        simp [divConstUnaryT, hlt]
      rw [hst, List.singleton_append, ih 0 hk, add_zero, ← List.replicate_succ]
      congr 1
      have hreq : m + 1 + r = m + k := by omega
      rw [hreq, Nat.add_div_right m hk]

/-- Integer division by any positive constant `k ≥ 1` is computable in linear time and space on
unary-encoded natural numbers. -/
theorem computableInO_unary_div_const {k : ℕ} (hk : 1 ≤ k) :
    ComputableInO (fun m : ℕ => m / k) encUnary encUnary (fun m => m) (fun m => m) :=
  (ComputableInO.of_transducer (divConstUnaryT k hk) fun m => by
    have h := (divConstUnaryT_run k hk m 0 hk).symm
    simpa only [add_zero, encUnary_apply, divConstUnaryT] using h).mono_le
    (fun m => by simp [encUnary_apply])
    (fun m => by simp only [encUnary_apply, List.length_replicate]; exact Nat.div_le_self m k)

/-! ### Polynomial-time unary integer `q`-th root -/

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

end Turing.MultiTapeTM
