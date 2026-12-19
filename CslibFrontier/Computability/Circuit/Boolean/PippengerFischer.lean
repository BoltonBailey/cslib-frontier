/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.MachineSimulation
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds

import CslibFrontier.Computability.Circuit.Boolean.PippengerFischer.Internal.Synthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Pippenger–Fischer (1979) `O((n + t) log(n + t))` circuit simulation of multi-tape Turing machines

Any deterministic `k`-tape Turing machine running in time `t(n)` on inputs of length `n` is
simulated by a De Morgan circuit—and hence also by a full binary-basis `B₂` circuit—of size
`O((n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))` [PippengerFischer1979],
[Wegener1987, Theorem 9.2.3], improving the `O((n + t n + 1) ^ 2)` tableau bound of
`CslibFrontier.Computability.Circuit.Boolean.MachineSimulation` [AroraBarak09, Theorem 6.6].
In particular, `DTIME(t) ⊆ SIZE(O((n + t) log(n + t)))`
(`Cslib.Circuits.Boolean.PippengerFischer.exists_mem_SIZE_nlogn_of_mem_DTIME`).

## Scope

This module directly synthesizes the `O((n + t) log(n + t))` Boolean circuit family using an
internal 2-adic hierarchical-tape circuit staging (`Internal.SimCfg`, parameterized by input length
`n` and step budget `T`). It does **not** formalize the intermediate oblivious-`MultiTapeTM`
predicate or Turing-machine-to-oblivious-Turing-machine simulation of [PippengerFischer1979].

## Architecture

The internal construction is organized into two privately imported submodules under
`CslibFrontier.Computability.Circuit.Boolean.PippengerFischer.Internal`:

* `Simulator`: uniform 2-adic hierarchical blocks/tapes (`HierTape`), exact 2-adic count invariant,
  boundary-clamped input tape (`InCell`), pure functional simulator `SimCfg`, and exact output
  correspondence `simRun_out_eq` against `MachineSimulation.cfgAt`.
* `Synthesis`: De Morgan circuit synthesis of hierarchical tape initialization, level-0 shifts,
  2-adic rebalancing, constant-cost `localStep`, amortized `O(K · T)` rebalancing gate sum
  `sum_rebalanceCost_le`, and the full `t`-step bound `complexity_simRun_out_le`.

## Main results

* `Cslib.Circuits.Boolean.PippengerFischer.complexity_slice_acceptedWithin_le_nlogn`:
  `O((n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))` De Morgan circuit simulation of
  `MachineSimulation.acceptedWithin tm t`.
* `Cslib.Circuits.Boolean.PippengerFischer.exists_complexity_slice_nlogn_of_computableInTime`:
  every Boolean function in `ComputableInTimeAndSpaceOfLength f enc encBool t s` agrees along `enc`
  with a language of De Morgan circuit complexity `O((n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))`.
* `Cslib.Circuits.Boolean.PippengerFischer.exists_mem_SIZE_nlogn_of_mem_DTIME`:
  canonical complexity-class inclusion
  `L ∈ DTIME encBits t → ∃ C, L ∈ SIZE (fun n => C * (n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))`.
* `Cslib.Circuits.Boolean.PippengerFischer.complexity_fullInterpretation_le_deMorgan`: full binary
  basis `B₂` complexity is at most De Morgan complexity.
* `Cslib.Circuits.Boolean.PippengerFischer.complexity_b2_slice_le_nlogn_of_computableInLinearTime`:
  linear-time `MultiTapeTM` decidability implies `O((n + 2) * (⌊log₂(n + 2)⌋ + 1))` `B₂` circuit
  complexity (`DTIME(O(n)) ⊆ SIZE_{B₂}(O(n log n))`).

## References

* [N. Pippenger, M. J. Fischer, *Relations Among Complexity Measures*, JACM
  26(2):361–381][PippengerFischer1979]
* [I. Wegener, *The Complexity of Boolean Functions*, Theorem 9.2.3][Wegener1987]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Theorem 6.6][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean.PippengerFischer

open Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Internal

/-- **Pippenger–Fischer (1979) `O((n + t) log(n + t))` circuit simulation (De Morgan basis)**
[PippengerFischer1979], [Wegener1987, Theorem 9.2.3]: for any deterministic `k`-tape Turing
machine with finitely many states, there is a single constant `C` such that for every step
bound `t : ℕ → ℕ` and input length `n`, the slice `(MachineSimulation.acceptedWithin tm t).slice n`
is simulated by a De Morgan circuit of size at most
`C * (n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1)`. -/
theorem complexity_slice_acceptedWithin_le_nlogn
    {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) :
    ∃ C : ℕ, ∀ (t : ℕ → ℕ) (n : ℕ),
      complexity interpretation (single ((MachineSimulation.acceptedWithin tm t).slice n)) ≤
        C * (n + t n + 2) * (Nat.log 2 (n + t n + 2) + 1) := by
  have := Fintype.ofFinite State
  refine ⟨(Fintype.card State + 1) + 4 + (k + 1) * 210 + localStepCost k State + 1620 * (k + 1),
    fun t n => ?_⟩
  set T := t n
  set m := n + T
  set K := Nat.clog 2 (m + 4)
  set L := Nat.log 2 (m + 2) + 1
  have h2K_ge : m + 4 ≤ 2 ^ K := Nat.le_pow_clog Nat.one_lt_two (m + 4)
  have hK_n : n ≤ 2 * (2 ^ (K + 1) - 1) := by
    have : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ K)
    omega
  have hout_eq : (MachineSimulation.acceptedWithin tm t).slice n =
      fun x : BitString n => decide ((simRun tm K x T).out = .one true) := by
    funext x
    rw [MachineSimulation.acceptedWithin, Language.slice_ofSlices, Bool.eq_iff_iff,
      decide_eq_true_eq, MachineSimulation.featureFn, decide_eq_true_eq, Feature.holds_out,
      simRun_out_eq tm hK_n x T (by omega)]
  have hK_le : K ≤ 3 * L :=
    (Nat.clog_two_add_two_le_three_mul_log_two (n := m + 2) (by omega)).trans (by omega)
  have h2K_le : 2 ^ K ≤ 4 * (m + 2) :=
    (Nat.pow_clog_le_mul Nat.one_lt_two (by omega)).trans (by omega)
  have hhalf_le : 2 + 2 * halfTapeInitCost K ≤ 210 * (m + 2) := by
    unfold halfTapeInitCost
    have : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
    have : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ, mul_comm]
    omega
  have h1m : 1 ≤ m + 2 := by omega
  have h1L : 1 ≤ L := Nat.succ_pos _
  have hinit_loc : initCost k State K + T * localStepCost k State ≤
      ((Fintype.card State + 1) + 4 + (k + 1) * 210 + localStepCost k State) * (m + 2) * L :=
    calc initCost k State K + T * localStepCost k State
        = ((Fintype.card State + 1) + 4) * 1 + (k + 1) * (2 + 2 * halfTapeInitCost K) +
            T * localStepCost k State := by simp [initCost]
      _ ≤ ((Fintype.card State + 1) + 4) * (m + 2) + (k + 1) * (210 * (m + 2)) +
            (m + 2) * localStepCost k State := by
          gcongr
          omega
      _ = ((Fintype.card State + 1) + 4 + (k + 1) * 210 + localStepCost k State) * (m + 2) * 1 := by
          ring
      _ ≤ _ := by gcongr
  have hreb_le : ∑ s ∈ Finset.range T, 2 * (k + 1) * rebalanceCost K (s + 1) ≤
      1620 * (k + 1) * (m + 2) * L := by
    rw [← Finset.mul_sum]
    calc 2 * (k + 1) * ∑ s ∈ Finset.range T, rebalanceCost K (s + 1)
        ≤ 2 * (k + 1) * (270 * K * T) := Nat.mul_le_mul_left _ (sum_rebalanceCost_le K T)
      _ ≤ 2 * (k + 1) * (270 * (3 * L) * (m + 2)) := by
          gcongr
          omega
      _ = 1620 * (k + 1) * (m + 2) * L := by ring
  rw [hout_eq]
  exact (complexity_simRun_out_le tm T).trans
    ((Nat.add_le_add hinit_loc hreb_le).trans_eq (by ring))

/-- **Pippenger–Fischer (1979) time-to-circuit bound for any encoding**
[PippengerFischer1979], [Wegener1987, Theorem 9.2.3]: a Boolean function computable in
deterministic time `t n` on length-`n` encodings agrees along `enc` with a language of De Morgan
circuit complexity `O((n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))`. -/
theorem exists_complexity_slice_nlogn_of_computableInTime {α : Type*} {enc : α ↪ List Bool}
    {f : α → Bool} {t s : ℕ → ℕ} (hf : ComputableInTimeAndSpaceOfLength f enc encBool t s) :
    ∃ (L : Language Bool) (C : ℕ), (∀ a, f a = true ↔ enc a ∈ L) ∧
      ∀ n, complexity interpretation (single (L.slice n)) ≤
        C * (n + t n + 2) * (Nat.log 2 (n + t n + 2) + 1) := by
  obtain ⟨k, State, hfin, tm, htm⟩ := hf
  classical
  obtain ⟨C, hC⟩ := complexity_slice_acceptedWithin_le_nlogn tm
  refine ⟨MachineSimulation.acceptedWithin tm t, C, fun a => ?_, hC t⟩
  rw [MachineSimulation.mem_acceptedWithin_iff, ((htm a).runFrom_of_le le_rfl).2, encBool_apply]
  simp [OutView.ofList]

private theorem mul_log_add_one_le_of_le_mul {C₀ u v K : ℕ} (hle : u ≤ K * v) :
    C₀ * u * (Nat.log 2 u + 1) ≤
      (C₀ * K * (Nat.log 2 K + 2)) * v * (Nat.log 2 v + 1) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  have hKv : K * v ≠ 0 := by omega
  have hlog : Nat.log 2 u + 1 ≤ (Nat.log 2 K + 2) * (Nat.log 2 v + 1) := by
    have hlt : K * v < 2 ^ (Nat.log 2 K + Nat.log 2 v + 2) :=
      (Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self Nat.one_lt_two K)
        (Nat.lt_pow_succ_log_self Nat.one_lt_two v)).trans_eq (by
        rw [← pow_add, show (Nat.log 2 K).succ + (Nat.log 2 v).succ =
          Nat.log 2 K + Nat.log 2 v + 2 by omega])
    have hlogKv : Nat.log 2 (K * v) < Nat.log 2 K + Nat.log 2 v + 2 :=
      (Nat.log_lt_iff_lt_pow Nat.one_lt_two hKv).2 hlt
    have hmono : Nat.log 2 u ≤ Nat.log 2 (K * v) := Nat.log_mono_right hle
    have hmul : Nat.log 2 v ≤ (Nat.log 2 K + 2) * Nat.log 2 v :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hmul_eq : (Nat.log 2 K + 2) * (Nat.log 2 v + 1) =
        (Nat.log 2 K + 2) * Nat.log 2 v + (Nat.log 2 K + 2) := by ring
    omega
  calc C₀ * u * (Nat.log 2 u + 1)
      ≤ C₀ * (K * v) * ((Nat.log 2 K + 2) * (Nat.log 2 v + 1)) := by gcongr
    _ = C₀ * K * (Nat.log 2 K + 2) * v * (Nat.log 2 v + 1) := by ring

/-- **Pippenger–Fischer (1979) `DTIME(t) ⊆ SIZE(O((n + t) log(n + t)))`**
[PippengerFischer1979], [Wegener1987, Theorem 9.2.3]: every language `L` decidable in
deterministic multi-tape time `O(t n)` (`L ∈ DTIME encBits t`) lies in
`SIZE (fun n => C * (n + t n + 2) * (⌊log₂(n + t n + 2)⌋ + 1))` for a constant `C` independent of
`n`. -/
theorem exists_mem_SIZE_nlogn_of_mem_DTIME {L : Language Bool} {t : ℕ → ℕ}
    (hL : L ∈ Cslib.Complexity.DTIME encBits t) :
    ∃ C : ℕ, L ∈ SIZE (fun n => C * (n + t n + 2) * (Nat.log 2 (n + t n + 2) + 1)) := by
  obtain ⟨c₁, c₂, htm⟩ := hL
  obtain ⟨L', C₀, hEq, hC₀⟩ := exists_complexity_slice_nlogn_of_computableInTime
    (t := fun n => c₁ * t n + c₂) (s := fun n => c₁ * t n + c₂) htm
  have hLL' : L = L' := Set.ext fun w =>
    ((MultiTapeTM.indicator_eq_iff (A := (L : Set (List Bool)))).1 rfl w).trans (hEq w)
  let K : ℕ := c₁ + c₂ + 1
  refine ⟨C₀ * K * (Nat.log 2 K + 2), fun n => ?_⟩
  rw [hLL']
  refine (hC₀ n).trans (mul_log_add_one_le_of_le_mul ?_)
  calc n + (c₁ * t n + c₂) + 2
      ≤ 1 * n + c₁ * t n + (c₂ + 1) * 2 := by omega
    _ ≤ K * n + K * t n + K * 2 := by gcongr <;> omega
    _ = K * (n + t n + 2) := by ring

/-- **Full binary basis `B₂` simulates De Morgan at unit cost per gate**: for every Boolean
function, its `B₂` circuit complexity (`fullInterpretation (k := 2)`) is at most its De Morgan
circuit complexity (`Boolean.interpretation`). -/
theorem complexity_fullInterpretation_le_deMorgan {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) :
    complexity (fullInterpretation (k := 2)) f ≤ complexity Boolean.interpretation f := by
  have hsim : (fullInterpretation (k := 2)).SimulatesWithCost Boolean.interpretation (fun _ => 1) :=
    fullInterpretation_simulatesWithCost Boolean.interpretation fun op => by cases op <;> simp
  obtain ⟨c, hc, hcs⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation) (f := f)
  obtain ⟨d, hd, hds⟩ := c.exists_simulation_le hsim
  refine (complexity_le_of_computes d fun x => (congrFun hd x).trans (hc x)).trans ?_
  simpa [hcs] using hds

/-- **Linear-time to `O(n log n)` `B₂` circuits** (`DTIME(O(n)) ⊆ SIZE_{B₂}(O(n log n))`)
[PippengerFischer1979], [Wegener1987, Theorem 9.2.3]: every Boolean function computable in linear
time `O(|enc a|)` on a deterministic multi-tape Turing machine agrees along `enc` with a language
of `B₂` circuit complexity `O((n + 2) * (⌊log₂(n + 2)⌋ + 1))`. -/
theorem complexity_b2_slice_le_nlogn_of_computableInLinearTime
    {α : Type*} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInOWithOutput f enc encBool (fun a => (enc a).length) (fun a => (enc a).length))
      :
    ∃ (L : Language Bool) (C : ℕ), (∀ a, f a = true ↔ enc a ∈ L) ∧
      ∀ n, complexity (fullInterpretation (k := 2)) (single (L.slice n)) ≤
        C * (n + 2) * (Nat.log 2 (n + 2) + 1) := by
  obtain ⟨c₀, htm, -⟩ := hf
  obtain ⟨L, C₀, hL, hC₀⟩ := exists_complexity_slice_nlogn_of_computableInTime
    (t := fun n => c₀ * (n + 1)) (s := fun n => c₀ * (n + 1)) htm
  let K : ℕ := c₀ + 1
  refine ⟨L, C₀ * K * (Nat.log 2 K + 2), hL, fun n => ?_⟩
  refine (complexity_fullInterpretation_le_deMorgan _).trans
    ((hC₀ n).trans (mul_log_add_one_le_of_le_mul ?_))
  have h : K * (n + 2) = n + c₀ * (n + 1) + 2 + c₀ := by
    dsimp only [K]
    ring
  omega

end Cslib.Circuits.Boolean.PippengerFischer
