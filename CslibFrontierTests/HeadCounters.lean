/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.Separation
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Machines.Turing.MultiTape.HeadCounters
import CslibFrontier.Computability.Machines.Turing.MultiTape.HeadCounters.Simulation
import CslibFrontier.Foundations.Data.Nat.Bits.Halving
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-! Checked clients of the fixed-marker counter simulation (decrement, zero-test, and halting),
the head-counter simulation refutations of Arora–Barak Definition 4.1 (Theorems 3.2, 4.11, 5.12
and Exercise 5 §6), and the clocked time-hierarchy diagonal.
The countdown runs from a represented counter configuration, not from a length-encoded input.
-/

set_option linter.privateModule false

open Cslib.ForMathlib.Nat (flatten_map_range_halfBit halfBit)

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.HeadCounter

private def countdown (_ : Unit) (_ : Option Bool) (zero : Fin 1 → Bool) : Instruction 1 Unit :=
  if zero 0 then ⟨0, fun _ => -1, some true, none⟩
  else ⟨0, fun _ => -1, none, some ()⟩

private theorem countdown_step_succ (input : List Bool) (n : ℕ) :
    (machine () countdown).step
      (cfg (some ()) (1 : Fin (input.length + 2)) (fun _ => n + 1) []) =
      cfg (some ()) 1 (fun _ => n) [] := by
  rw [step_cfg]
  simp [countdown, Nat.cast_add, SignType.cast]

private theorem countdown_step_zero (input : List Bool) :
    (machine () countdown).step
      (cfg (some ()) (1 : Fin (input.length + 2)) (fun _ => 0) []) =
      cfg none 1 (fun _ => 0) [true] := by
  rw [step_cfg]
  simp [countdown, SignType.cast]

-- Every natural counter value counts down and halts; the same one marker suffices throughout.
private theorem countdown_run (input : List Bool) (n : ℕ) :
    (machine () countdown).runFrom
      (cfg (some ()) (1 : Fin (input.length + 2)) (fun _ => n) []) (n + 1) =
      cfg none 1 (fun _ => 0) [true] := by
  induction n with
  | zero => exact countdown_step_zero input
  | succ n ih =>
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, runFrom_add, runFrom_one,
      countdown_step_succ, ih]

example (input : List Bool) (n : ℕ) :
    let c := (machine () countdown).runFrom
      (cfg (some ()) (1 : Fin (input.length + 2)) (fun _ => n) []) (n + 1)
    c.Halted ∧ c.output = [true] ∧ ∀ i, c.workTapePos i = 0 := by
  dsimp only
  rw [countdown_run]
  simp [cfg]

-- The invariant applies to initialized executions and all times, not only to represented starts.
example (input : List Bool) (t : ℕ) (i : Fin 1) (z : ℤ) (hz : z ≠ 0) :
    ((machine () countdown).runFrom ((machine () countdown).initCfg input) t).workTapes i z =
      none := by
  by_contra h
  exact hz (run_support () countdown input t i z h)

/-! ### Clocked time-hierarchy diagonal checks -/

namespace CslibFrontierTests.HierarchyTheorems

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

example : ((List.range 13).map fun i => halfBit ((· / 2)^[i] 13)).flatten =
    [true, false, true, true] := by
  rw [flatten_map_range_halfBit le_rfl]
  decide

example (J : ℕ → ℕ) : timeDiagonal J [] = false := rfl

private def answer (b : Bool) : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }

private theorem runFrom_answer (b : Bool) (x : List Bool) {t : ℕ} (ht : 1 ≤ t) :
    ((answer b).runFrom ((answer b).initCfg x) t).Halted ∧
      ((answer b).runFrom ((answer b).initCfg x) t).output = [b] := by
  have h1 : ((answer b).runFrom ((answer b).initCfg x) 1).state = none ∧
      ((answer b).runFrom ((answer b).initCfg x) 1).output = [b] := by
    change ((answer b).step _).state = none ∧ ((answer b).step _).output = [b]
    rw [MultiTapeTM.step_of_state (q := ()) rfl]
    simp [answer, Action.apply]
  rw [MultiTapeTM.runFrom_eq_of_halt _ _ ht h1.1]
  exact h1

private def unitNum : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => rfl⟩

example (b : Bool) (J : ℕ → ℕ) (hJ : ∀ n, 1 ≤ J n) (pad : List Bool)
    (hpad : 2 ^ (eDesc (desc unitNum eBit (answer b))).length ≤ pad.length) :
    timeDiagonal J (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad) = !b := by
  have hshort : Diagonal.shortDesc (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad) := by
    rw [Diagonal.shortDesc, undelimit_delimit_append, List.length_append, length_delimit]
    exact decide_eq_true (by omega)
  obtain ⟨hhalt, hout⟩ := runFrom_answer b (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad)
    (hJ (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad).length)
  simp only [timeDiagonal, hshort, ↓reduceIte]
  exact clockedDiagonal_desc unitNum (answer b) pad J hhalt hout

end CslibFrontierTests.HierarchyTheorems

/-! ### Head-counter simulation refutations of Arora–Barak Definition 4.1 -/

namespace CslibFrontierTests.HeadCounterSimulation

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Filter

/-- Every natively decided problem has a decider whose only ever-nonblank work cells are its
origins. Under Definition 4.1 this puts the draft's `SPACE(g)` inside `SPACE(f)` for all
`f, g ≥ 1`, contrary to the strict inclusion of the draft's Theorem 3.2 (printed p. 66 /
PDF p. 82). -/
example {α : Type} {A : Set α} {enc : α ↪ List Bool} {t s : α → ℕ}
    (h : DecidableInTimeAndSpace A enc t s) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      (∀ a, tm.Computes (enc a) [indicator A a]) ∧
      ∀ input t i z, (tm.runFrom (tm.initCfg input) t).workTapes i z ≠ none → z = 0 := by
  obtain ⟨k, State, hfin, tm, htm⟩ := h
  obtain ⟨State', hfin', tm', hcomp, hsupp⟩ := HeadCounter.exists_fixed_support_computes tm
  exact ⟨_, State', hfin', tm', fun a => (hcomp _ _).mp (htm a).1, hsupp⟩

/-- A problem outside `PSPACE` has a fixed-support decider, so it lies in the draft's literal
`PSPACE`. -/
private theorem exists_notMem_PSPACE_fixed_support_decider :
    ∃ A : Set (List Bool), A ∉ PSPACE encBits ∧
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
        (∀ x, tm.Computes (encBits x) [indicator A x]) ∧
        ∀ input t i z, (tm.runFrom (tm.initCfg input) t).workTapes i z ≠ none → z = 0 := by
  obtain ⟨A, hA, hAP⟩ := Set.exists_of_ssubset PSPACE_ssubset_EXPSPACE
  obtain ⟨d, c₁, c₂, t, k, State, hfin, tm, htm⟩ := mem_EXPSPACE_iff.mp hA
  obtain ⟨State', hfin', tm', hcomp, hsupp⟩ := HeadCounter.exists_fixed_support_computes tm
  exact ⟨A, hAP, _, State', hfin', tm', fun x => (hcomp _ _).mp (htm x).1, hsupp⟩

/-- The draft's Theorem 4.11 (printed p. 81 / PDF p. 97) fails under Definition 4.1: a problem in
the literal `PSPACE` does not reduce to TQBF in polynomial time, since native `PSPACE` contains
TQBF and is closed under these reductions. -/
example : ∃ A : Set (List Bool), ¬PolyTimeReducible encBits encQBF A TQBF ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      (∀ x, tm.Computes (encBits x) [indicator A x]) ∧
      ∀ input t i z, (tm.runFrom (tm.initCfg input) t).workTapes i z ≠ none → z = 0 :=
  let ⟨A, hA, h⟩ := exists_notMem_PSPACE_fixed_support_decider
  ⟨A, fun hr => hA (hr.mem_PSPACE TQBF_pspaceComplete.1), h⟩

/-- The draft's Theorem 5.12 (printed p. 96 / PDF p. 112), `AP = PSPACE`, fails under
Definition 4.1: alternating polynomial time is native `PSPACE`, which misses a problem in the
literal `PSPACE`. -/
example : ∃ A : Set (List Bool), A ∉ AP encBits ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      (∀ x, tm.Computes (encBits x) [indicator A x]) ∧
      ∀ input t i z, (tm.runFrom (tm.initCfg input) t).workTapes i z ≠ none → z = 0 :=
  let ⟨A, hA, h⟩ := exists_notMem_PSPACE_fixed_support_decider
  ⟨A, fun hAP => hA (AP_eq_PSPACE ▸ hAP), h⟩

/-- The draft's Exercise 5 §6 (printed p. 100 / PDF p. 116), `APSPACE = EXP`, fails under
Definition 4.1: the clocked diagonal with the doubly exponential clock `2 ^ 2 ^ n` is outside
`EXP`, yet it has a fixed-support decider, which is also an alternating machine in constant
ever-nonblank space. -/
example : ∃ A : Set (List Bool), A ∉ EXP encBits ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      (∀ x, tm.Computes (encBits x) [indicator A x]) ∧
      ∀ input t i z, (tm.runFrom (tm.initCfg input) t).workTapes i z ≠ none → z = 0 := by
  refine ⟨{x | timeDiagonal (fun n => 2 ^ 2 ^ n) x = true}, fun h => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := mem_EXP_iff.mp h
    refine setOf_timeDiagonal_notMem_DTIME (fun c => ?_) hd
    filter_upwards [PolynomiallyBounded.eventually_lt_two_pow (f := fun n => n ^ d + c + 1)
      (by fun_prop)] with n hn
    have hc : c + c ≤ 2 ^ (c + 1) := by
      rw [pow_succ 2 c]
      have := Nat.lt_two_pow_self (n := c)
      omega
    calc c * 2 ^ n ^ d + c ≤ (c + c) * 2 ^ n ^ d := by
          have := Nat.one_le_two_pow (n := n ^ d)
          nlinarith
      _ ≤ 2 ^ (c + 1) * 2 ^ n ^ d := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (n ^ d + c + 1) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn.le
  · obtain ⟨c₁, c₂, k, State, hfin, tm, htm⟩ :=
      setOf_timeDiagonal_mem_DTIME timeConstructible_two_pow_two_pow
    obtain ⟨State', hfin', tm', hcomp, hsupp⟩ := HeadCounter.exists_fixed_support_computes tm
    exact ⟨_, State', hfin', tm', fun x => (hcomp _ _).mp (htm x).1, hsupp⟩

/-- The simulator of an always-diverging machine preserves non-halting: it never satisfies
`tm'.Computes input output` on any input or output. -/
example :
    let tm : MultiTapeTM 0 Bool Unit :=
      MultiTapeTM.ofTr () fun _ _ _ =>
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := some () }
    ∃ (State' : Type) (_ : Finite State') (tm' : MultiTapeTM 1 Bool State'),
      (∀ input output, tm.Computes input output ↔ tm'.Computes input output) ∧
      (∀ input output, ¬tm'.Computes input output) ∧
      ∀ input t i z, (tm'.runFrom (tm'.initCfg input) t).workTapes i z ≠ none → z = 0 := by
  intro tm
  have hdiv : ∀ input t, (tm.runFrom (tm.initCfg input) t).state = some () :=
    fun input t => by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [runFrom_succ, step_of_state ih]
        simp [tm, Action.apply]
  obtain ⟨State', hfin', tm', hcomp, hsupp⟩ := HeadCounter.exists_fixed_support_computes tm
  refine ⟨State', hfin', tm', hcomp, fun input output h => ?_, hsupp⟩
  obtain ⟨u, hu, -⟩ := (hcomp input output).mpr h
  exact Option.some_ne_none () ((hdiv input u).symm.trans hu)

end CslibFrontierTests.HeadCounterSimulation
