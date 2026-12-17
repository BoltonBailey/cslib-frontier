/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Signed counts for deterministic and private-bit steps

A step may halt with sign, continue without consuming a bit, or request one bit. A
deterministic replay consumes a bit precisely when requested and checks that every bit
remaining at a halt is zero. When the guess word has at least as many bits as there are
steps on the clock, the sum over all such words equals the signed path count, including
early halts and timeouts. A halt contributes its sign even at clock zero, with only
the all-zero remaining word contributing in replay. A running state at clock zero
contributes zero.

Unlike `SignedProgram.Program.pathCount_eq_sum`, which uses a bit at every tick, replay
advances the bit cursor only on requests. The state space need not be finite.

## Main definitions

* `Turing.SignedReplay.Move` distinguishes a halt, a deterministic step and a bit request.
* `Turing.SignedReplay.count` adds signed contributions with branch multiplicity.
* `Turing.SignedReplay.padded` checks the unused suffix at a halt.
* `Turing.SignedReplay.replay` runs the machine on a fixed guess word.

## Main results

* `Turing.SignedReplay.sum_padded` recovers one terminal sign.
* `Turing.SignedReplay.sum_replay` recovers the path count by summing over words.
* `Turing.SignedReplay.abs_count_le` bounds the magnitude by two to the clock length.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 12,
  the coefficient of a computation][OpenAI2026HamiltonianPermanent]. Here a terminal
  state requires no additional clock tick.
-/

public section

namespace Turing.SignedReplay

variable {σ : Type*}

/-- The alternatives at a configuration of a machine with optional private bits. -/
inductive Move (σ : Type*)
  | halt (sign : SignType)
  | step (next : σ)
  | request (zero one : σ)

/-- The signed branch count at a simulated step budget. A running configuration at
zero remaining steps times out. Each requested bit counts its two occurrences. -/
@[expose] def count (move : σ → Move σ) : ℕ → σ → ℤ
  | 0, s => match move s with
    | .halt a => (a : ℤ)
    | _ => 0
  | t + 1, s => match move s with
    | .halt a => (a : ℤ)
    | .step r => count move t r
    | .request r₀ r₁ => count move t r₀ + count move t r₁

/-- Only the uniquely zero-padded suffix contributes a terminal sign. -/
@[expose] def padded {n : ℕ} (w : Fin n → Bool) (a : SignType) : ℤ :=
  if w = fun _ => false then (a : ℤ) else 0

/-- Deterministic replay of a fixed word. A private-bit step consumes its head; an ordinary
step leaves the whole word available to later requests. -/
@[expose] def replay (move : σ → Move σ) : (t : ℕ) → σ → {n : ℕ} → (Fin n → Bool) → ℤ
  | 0, s, _, w => match move s with
    | .halt a => padded w a
    | _ => 0
  | t + 1, s, n, w => match move s with
    | .halt a => padded w a
    | .step r => replay move t r w
    | .request r₀ r₁ =>
      match n with
      | 0 => 0
      | n + 1 => replay move t (if w 0 then r₁ else r₀) (fun i : Fin n => w i.succ)

/-- The sum over a complete set of padded terminal words is the terminal sign. -/
theorem sum_padded (n : ℕ) (a : SignType) : ∑ w : Fin n → Bool, padded w a = (a : ℤ) := by
  classical
  simp [padded]

/-- At least one bit per remaining step suffices to represent every signed path once. -/
theorem sum_replay (move : σ → Move σ) (t n : ℕ) (h : t ≤ n) (s : σ) :
    ∑ w : Fin n → Bool, replay move t s w = count move t s := by
  induction t generalizing n s with
  | zero =>
    cases hm : move s <;> simp [replay, count, hm, sum_padded]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases hm : move s with
      | halt a => simp [replay, count, hm, sum_padded]
      | step r => simpa only [replay, count, hm] using ih _ (by omega) r
      | request r₀ r₁ =>
        simp only [replay, count, hm]
        rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
        simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        simp [ih n (by omega), add_comm]

-- A request counts both branches even when their successors coincide. At time zero
-- it times out, and an empty word cannot replay it even with a step left.
private example :
    let move : Bool → Move Bool := fun s => if s then .halt .pos else .request true true
    count move 1 false = 2 ∧ count move 0 false = 0 ∧
      replay move 1 false (n := 0) Fin.elim0 = 0 := by
  decide

/-- A clock bounds the magnitude of the signed count regardless of early halts. -/
theorem abs_count_le (move : σ → Move σ) (t : ℕ) (s : σ) : (count move t s).natAbs ≤ 2 ^ t := by
  induction t generalizing s with
  | zero =>
    cases h : move s with
    | halt a => cases a <;> simp [count, h]
    | step | request => simp [count, h]
  | succ t ih =>
    cases h : move s with
    | halt a =>
      have := Nat.two_pow_pos (t + 1)
      cases a <;> simp [count, h] <;> omega
    | step r =>
      simp only [count, h, pow_succ]
      have := ih r
      omega
    | request r₀ r₁ =>
      simp only [count, h, pow_succ]
      have := Int.natAbs_add_le (count move t r₀) (count move t r₁)
      have := ih r₀
      have := ih r₁
      omega

end Turing.SignedReplay
