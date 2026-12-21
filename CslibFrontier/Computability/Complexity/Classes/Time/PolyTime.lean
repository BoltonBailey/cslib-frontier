/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Promise.Time
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Computability.Probabilistic.Sampling.Verifier
import CslibFrontier.Foundations.Analysis.ENNRealFraction
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomial-time classes as unions of time classes

Each polynomial-time class of the library is the union of the corresponding parametric time
classes of time `O(n ^ k)`, as in [Arora and Barak, Definition 1.13, Theorem 2.6,
Definition 7.2][AroraBarak09]:

* `Cslib.Complexity.mem_P_iff_exists_mem_DTIME`: `P = ⋃ k, DTIME (n ^ k)`.
* `Cslib.Complexity.mem_NP_iff_exists_mem_NTIME`: `NP = ⋃ k, NTIME (n ^ k)`, through the machine
  characterization `Cslib.Complexity.mem_NP_iff_decidableInPolyTime`.
* `Cslib.Complexity.mem_PromiseBPP_iff_exists_mem_PromiseBPTIME`,
  `Cslib.Complexity.PromiseBPTIME_pow_subset_PromiseBPP`: `PromiseBPP = ⋃ k, PromiseBPTIME (n ^ k)`,
  from which `Cslib.Complexity.mem_BPP_iff_exists_mem_BPTIME` follows via `PromiseProblem.ofSet`.

## Main results

* `Cslib.Complexity.mem_P_iff_exists_mem_DTIME`, `Cslib.Complexity.mem_NP_iff_exists_mem_NTIME`,
  `Cslib.Complexity.mem_PromiseBPP_iff_exists_mem_PromiseBPTIME`,
  `Cslib.Complexity.PromiseBPTIME_pow_subset_PromiseBPP`,
  `Cslib.Complexity.mem_BPP_iff_exists_mem_BPTIME`: the polynomial classes are unions of time
  classes.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

open Cslib.ForMathlib.ENNReal (two_div_three_le_natCast_div_two_pow_iff)

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Probability
open scoped ENNReal

variable {α : Type*}

/-- A bound `O(n ^ k)` is polynomially bounded. -/
private theorem polyBounded_linear_pow (enc : α ↪ List Bool) (c₁ c₂ k : ℕ) :
    PolyBounded (fun a => (enc a).length) fun a => c₁ * (enc a).length ^ k + c₂ := by growth_poly

/-- **`P` is the union of the classes `DTIME (n ^ k)`**, the definition of `P` in the classes
proposed upstream [Arora and Barak, Definition 1.13][AroraBarak09]. -/
theorem mem_P_iff_exists_mem_DTIME {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ P enc ↔ ∃ k, A ∈ DTIME enc (· ^ k) := by
  constructor
  · intro hA
    obtain ⟨t, s, ⟨d, hd⟩, -, h⟩ := mem_P_iff_exists_decidableInTimeAndSpace.mp hA
    exact ⟨d, DTIME_mono_of_eventually_le hd (mem_DTIME_of_decidableInTimeAndSpace h)⟩
  · rintro ⟨k, c₁, c₂, h⟩
    exact mem_P_of_decidableInTimeAndSpace (t := fun n => c₁ * n ^ k + c₂)
      (.of_forall_le (c₁ + c₂) k fun n => by
        have h₁ : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
        have h₂ : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos n)
        nlinarith) h

/-- **`NP` is the union of the classes `NTIME (n ^ k)`**, through the characterisation of `NP` by
nondeterministic machines [Arora and Barak, Theorem 2.6][AroraBarak09]. -/
theorem mem_NP_iff_exists_mem_NTIME {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NP enc ↔ ∃ k, A ∈ NTIME enc (· ^ k) := by
  rw [mem_NP_iff_decidableInPolyTime]
  constructor
  · rintro ⟨t, ht, k, State, hfinite, ntm, hA⟩
    obtain ⟨c, d, hle⟩ := ht.exists_le
    exact ⟨d, c * 2 ^ d, c, k, State, hfinite, ntm,
      hA.mono fun a => (hle a).trans (Nat.mul_add_one_pow_le_two_pow c d _)⟩
  · rintro ⟨d, c₁, c₂, hA⟩
    exact ⟨_, polyBounded_linear_pow enc c₁ c₂ d, hA⟩

/-- **`PromiseBPP` is the union of the classes `PromiseBPTIME (n ^ k)`**: a polynomial-time
verifier run on uniformly sampled random strings is a fair-coin machine halting within a polynomial
clock, and a fair-coin machine halting within the clock `T` is a verifier replaying random strings
of length `T`. -/
theorem mem_PromiseBPP_iff_exists_mem_PromiseBPTIME {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseBPP enc ↔ ∃ k, Q ∈ PromiseBPTIME enc (· ^ k) := by
  rw [mem_PromiseBPP_iff]
  constructor
  · rintro ⟨p, V, hV, hQ⟩
    obtain ⟨k, State, hfinite, machine, c, d, heval, hhalt⟩ :=
      (isPPTOn_sampleVerify p hV).exists_halting_machine
    have hprob (a : α) (b : Bool) (hb : BoundedErrorAt enc p V a b) :
        (2 : ℝ≥0∞) / 3 ≤ ProbComp.eval (machine.runClosed (c * ((enc a).length + 1) ^ d)
          (enc a)) [b] := by
      rw [← heval a, show [b] = encBool b from rfl,
        Probability.PMF.map_apply_of_injective _ encBool.injective, ProbComp.eval_map,
        BitString.eval_sampleList, BitString.uniformList_map_apply]
      exact two_div_three_le_natCast_div_two_pow_iff.mpr hb
    exact ⟨d, c * 2 ^ d, c, k, State, hfinite, machine,
      MultiTapePTM.SolvesPromiseWithBoundedErrorInTime.mono
        (t := fun a => c * ((enc a).length + 1) ^ d)
        (fun a => ⟨hhalt (enc a), fun ha => hprob a true ((hQ a).1 ha),
          fun ha => hprob a false ((hQ a).2 ha)⟩)
        fun a => Nat.mul_add_one_pow_le_two_pow c d _⟩
  · rintro ⟨d, c₁, c₂, k, State, hfinite, machine, hQ⟩
    refine ⟨Polynomial.C c₁ * Polynomial.X ^ d + Polynomial.C c₂,
      fun x => decide (machine.runClosedCoins x.2 (enc x.1) = [true]),
      MultiTapePTM.computableInPolyTime_decide_runClosedCoins machine, fun a => ?_⟩
    have heval : (Polynomial.C c₁ * Polynomial.X ^ d + Polynomial.C c₂).eval (enc a).length =
        c₁ * (enc a).length ^ d + c₂ := by simp
    obtain ⟨-, hyes, hno⟩ := hQ a
    rw [MultiTapePTM.eval_runClosed_eq_map_coins, BitString.uniformList_map_apply,
      two_div_three_le_natCast_div_two_pow_iff] at hyes hno
    dsimp only [BoundedErrorAt]
    rw [heval]
    refine ⟨fun ha => by simpa [decide_eq_true_eq] using hyes ha, fun ha => ?_⟩
    refine (hno ha).trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun r => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
    intro hr
    rw [hr]
    decide

/-- Every polynomial `PromiseBPTIME` class is contained in `PromiseBPP`. -/
theorem PromiseBPTIME_pow_subset_PromiseBPP {α : Type} (enc : α ↪ List Bool) (k : ℕ) :
    PromiseBPTIME enc (· ^ k) ⊆ PromiseBPP enc := fun _ hQ =>
  mem_PromiseBPP_iff_exists_mem_PromiseBPTIME.mpr ⟨k, hQ⟩

/-- **`BPP` is the union of the classes `BPTIME (n ^ k)`** [Arora and Barak, Definition 7.2,
Section 7.1][AroraBarak09]: the decision-problem specialization of
`Cslib.Complexity.mem_PromiseBPP_iff_exists_mem_PromiseBPTIME`. -/
theorem mem_BPP_iff_exists_mem_BPTIME {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ BPP enc ↔ ∃ k, A ∈ BPTIME enc (· ^ k) := by
  simp only [← ofSet_mem_PromiseBPP, ← ofSet_mem_PromiseBPTIME]
  exact mem_PromiseBPP_iff_exists_mem_PromiseBPTIME

private example (Q : PromiseProblem (List Bool)) :
    Q ∈ PromiseBPP encBits ↔ ∃ k, Q ∈ PromiseBPTIME encBits (· ^ k) :=
  mem_PromiseBPP_iff_exists_mem_PromiseBPTIME

end Cslib.Complexity
