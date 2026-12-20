/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Tactic.EncLen

/-!
# Linear-time unary division by a constant

A finite-state transducer with `k` states divides a unary natural number by the constant `k`,
emitting one symbol for every `k` it reads.

## Main results

* `Turing.MultiTapeTM.computableInTimeAndSpace_unary_div_const`: exact finite-state transducer
  certificate (`4 * (encUnary m).length + 8` steps, `0` work space) for integer division
  `m ↦ m / k` by any positive constant `k ≥ 1` on unary naturals.
* `Turing.MultiTapeTM.computableInO_unary_div_const`: integer division `m ↦ m / k` by any positive
  constant `k ≥ 1` is computable in linear time and space on unary naturals.
-/

public section

namespace Turing.MultiTapeTM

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

/-- Integer division by any positive constant `k ≥ 1` on unary-encoded natural numbers, by a
finite-state transducer, in `4 * (encUnary m).length + 8` steps and zero work space. -/
theorem computableInTimeAndSpace_unary_div_const {k : ℕ} (hk : 1 ≤ k) :
    ComputableInTimeAndSpace (fun m : ℕ => m / k) encUnary encUnary
      (fun m => 4 * (encUnary m).length + 8) (fun _ => 0) :=
  (divConstUnaryT k hk).computableInTimeAndSpace fun m => by
    have h := (divConstUnaryT_run k hk m 0 hk).symm
    simpa only [add_zero, encUnary_apply, divConstUnaryT] using h

/-- Integer division by any positive constant `k ≥ 1` is computable in linear time and space on
unary-encoded natural numbers. -/
theorem computableInO_unary_div_const {k : ℕ} (hk : 1 ≤ k) :
    ComputableInOWithOutput (fun m : ℕ => m / k) encUnary encUnary (fun m => m) (fun m => m) :=
  .of_bounds (computableInTimeAndSpace_unary_div_const hk) 8
    (fun m => by enc_len)
    (fun _ => Nat.zero_le _)
    (fun m => (by enc_len : (encUnary (m / k)).length ≤ m / k).trans
      ((Nat.div_le_self m k).trans (by omega)))

end Turing.MultiTapeTM
