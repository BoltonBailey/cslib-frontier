/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Signed
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting the private jobs in one processor chunk

The public machine sends a chunk of jobs to one processor. Its controller advances to the
next job only on a positive halt, gives each job its own clock and preserves both occurrences
of each private bit request. Its signed count is `privateWeight`,
the product of individual acceptance counts. For `2 ≤ n`, `count_private_machine` proves this
for at most `n` jobs with a clock of `n ^ 20` simulated transitions per job.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Turing.SignedReplay.PrivateBatch

variable {ι σ : Type*}

/-- Use a signed transition as an accepting private job. Only a positive halt succeeds. -/
def accepting (move : σ → Move σ) (s : σ) : Move σ :=
  match move s with
  | .halt .neg => .halt .zero
  | other => other

/-- A fixed padded private word contributes either zero or one to an accepting job. -/
theorem replay_zero_or_one (move : σ → Move σ) (t : ℕ) (s : σ) {n : ℕ} (b : Fin n → Bool) :
    replay (accepting move) t s b = 0 ∨ replay (accepting move) t s b = 1 := by
  induction t generalizing s n with
  | zero =>
    cases h : move s with
    | halt a =>
      cases a <;> simp [replay, accepting, h, padded]
      grind
    | step | request => simp [replay, accepting, h]
  | succ t ih =>
    cases h : move s with
    | halt a =>
      cases a <;> simp [replay, accepting, h, padded]
      grind
    | step y => simpa only [replay, accepting, h] using ih y b
    | request y z =>
      cases n with
      | zero => simp [replay, accepting, h]
      | succ n =>
        simpa only [replay, accepting, h] using
          ih (if b 0 then z else y) (fun i : Fin n => b i.succ)

/-- A completed private branch is its uniquely zero-padded successful guess word. -/
abbrev SuccessfulWord (move : σ → Move σ) (cap : ℕ) (s : σ) :=
  {b : Fin cap → Bool // replay (accepting move) cap s b = 1}

/-- A private job counts exactly its successful padded words. -/
theorem count_eq_card (move : σ → Move σ) (cap : ℕ) (s : σ) :
    count (accepting move) cap s = (Fintype.card (SuccessfulWord move cap s) : ℤ) := by
  classical
  rw [← sum_replay _ cap cap le_rfl]
  calc
    _ = ∑ b : Fin cap → Bool, if replay (accepting move) cap s b = 1 then 1 else (0 : ℤ) := by
      apply Finset.sum_congr rfl
      intro b _
      rcases replay_zero_or_one move cap s b with h | h <;> simp [h]
    _ = _ := by simp [SuccessfulWord, Fintype.card_subtype]

/-- A controller either completed every job or has a current job and its remaining clock. -/
inductive State (ι σ : Type*)
  | done
  | running (fuel : ℕ) (job : ι) (state : σ) (rest : List ι)

/-- Start the first remaining job at its blank initial state. -/
def start (init : ι → σ) (cap : ℕ) : List ι → State ι σ
  | [] => .done
  | j :: js => .running cap j (init j) js

/-- One controller transition. Switching jobs costs one step. A timed-out private job
rejects the entire chunk. -/
def next (move : ι → σ → Move σ) (init : ι → σ) (cap : ℕ) : State ι σ → Move (State ι σ)
  | .done => .halt .pos
  | .running fuel j x js =>
    match move j x with
    | .halt .pos => .step (start init cap js)
    | .halt _ => .halt .zero
    | .step y => match fuel with
      | 0 => .halt .zero
      | t + 1 => .step (.running t j y js)
    | .request y z => match fuel with
      | 0 => .halt .zero
      | t + 1 => .request (.running t j y js) (.running t j z js)

private theorem count_running (move : ι → σ → Move σ) (init : ι → σ) (cap : ℕ)
    (j : ι) (js : List ι) (v : ℤ) (tailCap : ℕ)
    (htail : ∀ t, tailCap ≤ t → count (next move init cap) t (start init cap js) = v)
    (fuel : ℕ) (s : σ) (t : ℕ) (ht : fuel + 1 + tailCap ≤ t) :
    count (next move init cap) t (.running fuel j s js) =
      count (accepting (move j)) fuel s * v := by
  induction fuel generalizing s t with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      cases h : move j s with
      | halt sign => cases sign <;> simp [count, next, accepting, h, htail t (by omega)]
      | step | request => simp [count, next, accepting, h]
  | succ f ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases h : move j s with
      | halt sign => cases sign <;> simp [count, next, accepting, h, htail t (by omega)]
      | step y => simpa [count, next, accepting, h] using ih y t (by omega)
      | request y z =>
        simp [count, next, accepting, h, ih y t (by omega), ih z t (by omega), add_mul]

/-- Exact multiplicity at every adequate global cap, including empty chunks, duplicate jobs
and jobs that halt before their private cap. -/
theorem count_start (move : ι → σ → Move σ) (init : ι → σ) (cap : ℕ) (js : List ι)
    (t : ℕ) (ht : js.length * (cap + 1) ≤ t) :
    count (next move init cap) t (start init cap js) =
      (js.map fun j => count (accepting (move j)) cap (init j)).prod := by
  induction js generalizing t with
  | nil => cases t <;> simp [start, next, count]
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, start]
    apply count_running move init cap j js _ (js.length * (cap + 1)) ih
    simpa [Nat.succ_mul, Nat.add_comm] using ht

/-- The chunk's count is the number of independent completed private-path assignments, one
per job occurrence. Two identical issued jobs still make independent choices. -/
theorem count_start_eq_card (move : ι → σ → Move σ) (init : ι → σ) (cap : ℕ) (js : List ι)
    (t : ℕ) (ht : js.length * (cap + 1) ≤ t) :
    count (next move init cap) t (start init cap js) =
      (Fintype.card (∀ i : Fin js.length, SuccessfulWord (move (js.get i)) cap (init (js.get i))) :
        ℤ) := by
  classical
  rw [count_start move init cap js t ht, Fintype.card_pi, Nat.cast_prod, ← Fin.prod_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get js, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact count_eq_card ..

/-- At most `n` jobs at the private `n^20` cap fit in the processor's `n^100` cap on the
controller's simulated-step clock. -/
private theorem chunk_clock {n jobs : ℕ} (hn : 2 ≤ n) (hj : jobs ≤ n) :
    jobs * (n ^ 20 + 1) ≤ n ^ 100 := by
  have hpos : 1 ≤ n ^ 20 := Nat.one_le_pow 20 n (by omega)
  calc
    _ ≤ n * (n ^ 20 + 1) := Nat.mul_le_mul_right _ hj
    _ ≤ n * (n ^ 20 + n ^ 20) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ n * (n ^ 20 * n) :=
      Nat.mul_le_mul_left _ (by simpa [Nat.mul_two] using Nat.mul_le_mul_left (n ^ 20) hn)
    _ = n ^ 22 := by rw [← pow_succ, Nat.mul_comm, ← pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

/-- The number of private completions for the jobs of one public branch. Each job
occurrence chooses its own path of the native multitape transition system. -/
def privateWeight (n : ℕ) (d : MultiTapeTM.Universal.Desc) (js : List (List Bool)) : ℤ :=
  (js.map fun j => count (accepting (MultiTapeTM.Universal.Signed.move d
    (j.map MultiTapeTM.Universal.eBit))) (n ^ 20) (MultiTapeTM.Universal.Signed.initial d)).prod

/-- With no jobs there is exactly one private completion. -/
theorem privateWeight_nil (n : ℕ) (d : MultiTapeTM.Universal.Desc) : privateWeight n d [] = 1 := by
  simp [privateWeight]

/-- A single job contributes its signed accepting count at the private clock. -/
theorem privateWeight_singleton (n : ℕ) (d : MultiTapeTM.Universal.Desc) (j : List Bool) :
    privateWeight n d [j] = count (accepting (MultiTapeTM.Universal.Signed.move d
      (j.map MultiTapeTM.Universal.eBit))) (n ^ 20) (MultiTapeTM.Universal.Signed.initial d) := by
  simp [privateWeight]

/-- Run real private multitape transitions on each issued job string, with the private
description fixed for the chunk. The resulting simulated-step count is exactly the product
of the positive accepting path counts. -/
theorem count_private_machine (d : MultiTapeTM.Universal.Desc) (js : List (List Bool)) (n : ℕ)
    (hn : 2 ≤ n) (hj : js.length ≤ n) :
    let move := fun j : List Bool => MultiTapeTM.Universal.Signed.move d
      (j.map MultiTapeTM.Universal.eBit)
    let init := fun _ : List Bool => MultiTapeTM.Universal.Signed.initial d
    count (next move init (n ^ 20)) (n ^ 100) (start init (n ^ 20) js) =
      privateWeight n d js := by
  exact count_start _ _ _ _ _ (chunk_clock hn hj)

end Turing.SignedReplay.PrivateBatch
