/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Randomized
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BoundedGuessSeparation
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.NondeterministicTISP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Randomized.StreamReplay
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Randomized.Verdict
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ChoiceTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.FlipVerdict
import CslibFrontier.Foundations.Analysis.ENNRealFraction
import CslibFrontier.Foundations.Data.Nat.AffineBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Randomized simultaneous time and space (`BPTISP` and `ExistsBPTISP`)

Canonical bounded-error randomized simultaneous time–space classes on native fair-coin multi-tape
Turing machines (`Turing.MultiTapePTM`: read-once fair coins following the space-bounded randomized
Turing machine model of [Arora and Barak, Section 7.7][AroraBarak09], read-only input tape,
write-only output tape, and work-tape space counted over every execution branch), combining the
simultaneous time–space convention of `TISP` [Arora and Barak, Section 5.4][AroraBarak09] with
bounded two-sided error [Arora and Barak, Definition 7.2][AroraBarak09]:

* `Cslib.Complexity.BPTISP enc t s`: simultaneous time- and space-bounded analogue of `BPTIME` and
  `BPSPACE`, consisting of problems decided with two-sided error `≤ 1 / 3` simultaneously within
  time `c₁ * t n + c₂` and work space `c₁ * s n + c₂` on inputs whose encoding under `enc` has
  length `n`.
* `Cslib.Complexity.ExistsBPTISP enc g t s`: existential-witness bounded-error randomized
  time–space on framed pairs `encProd enc encBits (a, w)` clocked in the instance length
  `n = |enc a|` (matching the instance-clocked witness convention of `BPTIMERAND` and
  `SigmaKTIMEGUESS`), accepting some witness `w` of length `≤ c₁ * g n + c₂` with probability
  `≥ 2 / 3` when `a ∈ A` and rejecting every witness `w` with probability `≥ 2 / 3` when `a ∉ A`.

## Main definitions

* `Turing.MultiTapePTM.DecidesWithThresholdInTimeAndSpace`,
  `Turing.MultiTapePTM.DecidesWithBoundedErrorInTimeAndSpace`: time- and space-bounded fair-coin
  decision predicates.
* `Turing.MultiTapePTM.VerifiesWithThresholdInTimeAndSpace`,
  `Turing.MultiTapePTM.VerifiesWithBoundedErrorInTimeAndSpace`: time- and space-bounded fair-coin
  existential-witness verification predicates.
* `Cslib.Complexity.BPTISP`, `Cslib.Complexity.ExistsBPTISP`: randomized simultaneous time–space
  classes.

## Main results

* `Cslib.Complexity.BPTISP_mono_of_le_mul_add`, `Cslib.Complexity.BPTISP_mono`,
  `Cslib.Complexity.BPTISP_mono_of_eventually_le`,
  `Cslib.Complexity.ExistsBPTISP_mono_of_le_mul_add`, `Cslib.Complexity.ExistsBPTISP_mono`,
  `Cslib.Complexity.ExistsBPTISP_mono_of_eventually_le`: monotonicity and constant absorption.
* `Cslib.Complexity.compl_mem_BPTISP`, `Cslib.Complexity.compl_mem_BPTISP_iff`: closure under
  complement via `Turing.MultiTapePTM.flipVerdict`.
* `Cslib.Complexity.TISP_subset_BPTISP`, `Cslib.Complexity.BPTISP_subset_BPTIME`,
  `Cslib.Complexity.BPTISP_self_eq_BPTIME`, `Cslib.Complexity.BPTISP_subset_BPSPACE`,
  `Cslib.Complexity.BPTISP_subset_ExistsBPTISP`, `Cslib.Complexity.TISP_subset_ExistsBPTISP`,
  `Cslib.Complexity.mem_ExistsBPTISP_of_deterministic_verifier`,
  `Cslib.Complexity.BPTIME_subset_exists_BPTIMERAND`,
  `Cslib.Complexity.BPTISP_subset_exists_BPTIMERAND`,
  `Cslib.Complexity.NTISP_subset_ExistsBPTISP`: canonical bridges to `TISP`, `BPTIME`, `BPSPACE`,
  `BPTIMERAND`, and `NTISP`.
* `Cslib.Complexity.mem_BPTISP_iff_error_le`, `Cslib.Complexity.mem_ExistsBPTISP_iff_error_le`:
  space-preserving majority-vote error amplification to `≤ 2 ^ (-r)` for every `r ≥ 2`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Definition 7.2 and
  Sections 5.4 and 7.7][AroraBarak09]
-/

public section

open Cslib.ForMathlib.ENNReal (two_div_three_le_natCast_div_two_pow_iff)

open scoped ENNReal

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine

variable {k : ℕ} {State : Type} {α : Type*}

/-- `machine` decides `A` with success probability at least `p` simultaneously within time `t` and
work space `s` relative to `enc`: on every encoded instance `enc a`, every fair-coin run of `t a`
steps has halted, every computation prefix visits at most `s a` work-tape cells, and the closed
fair-coin run outputs `[true]` if `a ∈ A` and `[false]` otherwise with probability at least `p`. -/
@[expose] def DecidesWithThresholdInTimeAndSpace (machine : MultiTapePTM k Bool State)
    (enc : α ↪ List Bool) (A : Set α) (p : ℝ≥0∞) (t s : α → ℕ) : Prop :=
  ∀ a, (∀ final ∈ (ProbComp.eval
      (machine.runClosedConfigFrom (t a) (machine.initialConfig (enc a)))).support,
      final.tapes.state = none) ∧
    machine.toNTM.RunsInSpace (enc a) (s a) ∧
    p ≤ ProbComp.eval (machine.runClosed (t a) (enc a)) [MultiTapeTM.indicator A a]

/-- `machine` decides `A` with bounded two-sided error `≤ 1 / 3` simultaneously within time `t` and
work space `s` relative to `enc`. -/
@[expose] def DecidesWithBoundedErrorInTimeAndSpace (machine : MultiTapePTM k Bool State)
    (enc : α ↪ List Bool) (A : Set α) (t s : α → ℕ) : Prop :=
  machine.DecidesWithThresholdInTimeAndSpace enc A (2 / 3) t s

/-- `machine` verifies existential witnesses for `A` with success probability at least `p`, witness
length at most `g`, time at most `t`, and work space at most `s` on framed pairs
`encProd enc encBits (a, w)` (clocked in `a` independently of `|w|`). -/
@[expose] def VerifiesWithThresholdInTimeAndSpace (machine : MultiTapePTM k Bool State)
    (enc : α ↪ List Bool) (A : Set α) (p : ℝ≥0∞) (g t s : α → ℕ) : Prop :=
  ∀ a,
    (∀ w : List Bool,
      (∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom (t a)
          (machine.initialConfig (MultiTapeTM.encProd enc MultiTapeTM.encBits (a, w))))).support,
        final.tapes.state = none) ∧
      machine.toNTM.RunsInSpace (MultiTapeTM.encProd enc MultiTapeTM.encBits (a, w)) (s a)) ∧
    (a ∈ A → ∃ w : List Bool, w.length ≤ g a ∧
      p ≤ ProbComp.eval
        (machine.runClosed (t a) (MultiTapeTM.encProd enc MultiTapeTM.encBits (a, w))) [true]) ∧
    (a ∉ A → ∀ w : List Bool,
      p ≤ ProbComp.eval
        (machine.runClosed (t a) (MultiTapeTM.encProd enc MultiTapeTM.encBits (a, w))) [false])

/-- `machine` verifies existential witnesses for `A` with bounded two-sided error `≤ 1 / 3` within
witness length `g`, time `t`, and work space `s`. -/
@[expose] def VerifiesWithBoundedErrorInTimeAndSpace (machine : MultiTapePTM k Bool State)
    (enc : α ↪ List Bool) (A : Set α) (g t s : α → ℕ) : Prop :=
  machine.VerifiesWithThresholdInTimeAndSpace enc A (2 / 3) g t s

/-- Every execution branch of a simultaneous time-and-space decider halts within `t a` steps. -/
theorem DecidesWithThresholdInTimeAndSpace.runsInTime {machine : MultiTapePTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {p : ℝ≥0∞} {t s : α → ℕ}
    (h : machine.DecidesWithThresholdInTimeAndSpace enc A p t s) (a : α) :
    machine.toNTM.RunsInTime (enc a) (t a) :=
  (machine.runsInTime_toNTM_iff).mpr (h a).1

/-- Every execution prefix of a simultaneous time-and-space decider visits at most `s a` cells. -/
theorem DecidesWithThresholdInTimeAndSpace.runsInSpace {machine : MultiTapePTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {p : ℝ≥0∞} {t s : α → ℕ}
    (h : machine.DecidesWithThresholdInTimeAndSpace enc A p t s) (a : α) :
    machine.toNTM.RunsInSpace (enc a) (s a) :=
  (h a).2.1

/-- Both time and space bounds of `DecidesWithThresholdInTimeAndSpace` can be increased. -/
theorem DecidesWithThresholdInTimeAndSpace.mono {machine : MultiTapePTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {p : ℝ≥0∞} {t t' s s' : α → ℕ}
    (h : machine.DecidesWithThresholdInTimeAndSpace enc A p t s)
    (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    machine.DecidesWithThresholdInTimeAndSpace enc A p t' s' := by
  intro a
  obtain ⟨hhalt, hspace, hprob⟩ := h a
  refine ⟨?_, hspace.mono (hs a), ?_⟩
  · rw [machine.eval_runClosedConfigFrom_eq_of_halted _ (ht a) hhalt]
    exact hhalt
  · rwa [machine.eval_runClosed_eq_of_halted _ (ht a) hhalt]

/-- Lowering the required success threshold preserves `DecidesWithThresholdInTimeAndSpace`. -/
theorem DecidesWithThresholdInTimeAndSpace.mono_threshold {machine : MultiTapePTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {p q : ℝ≥0∞} {t s : α → ℕ}
    (h : machine.DecidesWithThresholdInTimeAndSpace enc A q t s) (hpq : p ≤ q) :
    machine.DecidesWithThresholdInTimeAndSpace enc A p t s :=
  fun a => ⟨(h a).1, (h a).2.1, hpq.trans (h a).2.2⟩

/-- Forgetting the space bound yields a `DecidesWithBoundedErrorInTime` decider. -/
theorem DecidesWithBoundedErrorInTimeAndSpace.decidesWithBoundedErrorInTime
    {machine : MultiTapePTM k Bool State} {enc : α ↪ List Bool} {A : Set α} {t s : α → ℕ}
    (h : machine.DecidesWithBoundedErrorInTimeAndSpace enc A t s) :
    machine.DecidesWithBoundedErrorInTime enc A t :=
  fun a => ⟨(h a).1, (h a).2.2⟩

/-- A bounded-error time-`t` fair-coin decider with `k` work tapes uses at most `k * (t a + 1)`
work-tape cells. -/
theorem DecidesWithBoundedErrorInTime.decidesWithBoundedErrorInTimeAndSpace
    {machine : MultiTapePTM k Bool State} {enc : α ↪ List Bool} {A : Set α} {t : α → ℕ}
    (h : machine.DecidesWithBoundedErrorInTime enc A t) :
    machine.DecidesWithBoundedErrorInTimeAndSpace enc A t (fun a => k * (t a + 1)) :=
  fun a => ⟨(h a).1, ((machine.runsInTime_toNTM_iff).mpr (h a).1).runsInSpace, (h a).2⟩

/-- On members, a bounded-error decider accepts on at least `2 / 3` of all `2 ^ t a` coin strings.
-/
theorem DecidesWithBoundedErrorInTimeAndSpace.two_mul_two_pow_le_acceptCoins
    {machine : MultiTapePTM k Bool State} {enc : α ↪ List Bool} {A : Set α} {t s : α → ℕ}
    (h : machine.DecidesWithBoundedErrorInTimeAndSpace enc A t s) {a : α} (ha : a ∈ A) :
    2 * 2 ^ t a ≤ 3 * machine.acceptCoins (enc a) (t a) :=
  two_mul_two_pow_le_acceptCoins_of_eval (h.runsInTime a)
    (by simpa [MultiTapeTM.indicator, ha] using (h a).2.2)

/-- On non-members, a bounded-error decider accepts on at most `1 / 3` of all `2 ^ t a` coin
strings. -/
theorem DecidesWithBoundedErrorInTimeAndSpace.three_mul_acceptCoins_le_two_pow
    {machine : MultiTapePTM k Bool State} {enc : α ↪ List Bool} {A : Set α} {t s : α → ℕ}
    (h : machine.DecidesWithBoundedErrorInTimeAndSpace enc A t s) {a : α} (ha : a ∉ A) :
    3 * machine.acceptCoins (enc a) (t a) ≤ 2 ^ t a :=
  three_mul_acceptCoins_le_two_pow_of_eval (h.runsInTime a)
    (by simpa [MultiTapeTM.indicator, ha] using (h a).2.2)

/-- Witness length, time, and space bounds of `VerifiesWithThresholdInTimeAndSpace` can be
increased. -/
theorem VerifiesWithThresholdInTimeAndSpace.mono {machine : MultiTapePTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {p : ℝ≥0∞} {g g' t t' s s' : α → ℕ}
    (h : machine.VerifiesWithThresholdInTimeAndSpace enc A p g t s)
    (hg : ∀ a, g a ≤ g' a) (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    machine.VerifiesWithThresholdInTimeAndSpace enc A p g' t' s' := by
  intro a
  obtain ⟨hres, hyes, hno⟩ := h a
  refine ⟨fun w => ?_, fun ha => ?_, fun ha w => ?_⟩
  · obtain ⟨hhalt, hspace⟩ := hres w
    refine ⟨?_, hspace.mono (hs a)⟩
    rw [machine.eval_runClosedConfigFrom_eq_of_halted _ (ht a) hhalt]
    exact hhalt
  · obtain ⟨w, hwlen, hprob⟩ := hyes ha
    refine ⟨w, hwlen.trans (hg a), ?_⟩
    rwa [machine.eval_runClosed_eq_of_halted _ (ht a) (hres w).1]
  · have hno' := hno ha w
    rwa [machine.eval_runClosed_eq_of_halted _ (ht a) (hres w).1]

/-- Lowering the required success threshold preserves `VerifiesWithThresholdInTimeAndSpace`. -/
theorem VerifiesWithThresholdInTimeAndSpace.mono_threshold {machine : MultiTapePTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {p q : ℝ≥0∞} {g t s : α → ℕ}
    (h : machine.VerifiesWithThresholdInTimeAndSpace enc A q g t s) (hpq : p ≤ q) :
    machine.VerifiesWithThresholdInTimeAndSpace enc A p g t s := by
  intro a
  obtain ⟨hres, hyes, hno⟩ := h a
  exact ⟨hres, fun ha => let ⟨w, hw, hp⟩ := hyes ha; ⟨w, hw, hpq.trans hp⟩,
    fun ha w => hpq.trans (hno ha w)⟩

end Turing.MultiTapePTM

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM Filter

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### Bounded-error randomized simultaneous time and space (`BPTISP` and `ExistsBPTISP`) -/

/-- **Bounded-error randomized simultaneous time and space `BPTISP enc t s`**: problems decided
with two-sided error `≤ 1 / 3` by one finite-state binary read-once fair-coin machine simultaneously
within time `c₁ * t n + c₂` and work space `c₁ * s n + c₂` on inputs whose encoding under `enc` has
length `n`. -/
def BPTISP (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : MultiTapePTM k Bool State),
      machine.DecidesWithBoundedErrorInTimeAndSpace enc A
        (fun a => c₁ * t (enc a).length + c₂) (fun a => c₁ * s (enc a).length + c₂)}

/-- **Existential-witness bounded-error randomized time and space `ExistsBPTISP enc g t s`**:
problems with a finite-state binary fair-coin verifier on framed pairs `encProd enc encBits (a, w)`
clocked in the instance length `n = |enc a|` (time `c₁ * t n + c₂`, work space `c₁ * s n + c₂` on
every witness `w`) that accepts some witness `w` of length `≤ c₁ * g n + c₂` with probability
`≥ 2 / 3` when `a ∈ A` and rejects every witness `w` with probability `≥ 2 / 3` when `a ∉ A`. -/
def ExistsBPTISP (enc : α ↪ List Bool) (g t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : MultiTapePTM k Bool State),
      machine.VerifiesWithBoundedErrorInTimeAndSpace enc A
        (fun a => c₁ * g (enc a).length + c₂)
        (fun a => c₁ * t (enc a).length + c₂)
        (fun a => c₁ * s (enc a).length + c₂)}

/-- Unfold membership in `BPTISP enc t s`. -/
theorem mem_BPTISP_iff {t s : ℕ → ℕ} :
    A ∈ BPTISP enc t s ↔
      ∃ c₁ c₂ : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State)
        (machine : MultiTapePTM k Bool State),
          machine.DecidesWithBoundedErrorInTimeAndSpace enc A
            (fun a => c₁ * t (enc a).length + c₂) (fun a => c₁ * s (enc a).length + c₂) :=
  Iff.rfl

/-- Unfold membership in `ExistsBPTISP enc g t s`. -/
theorem mem_ExistsBPTISP_iff {g t s : ℕ → ℕ} :
    A ∈ ExistsBPTISP enc g t s ↔
      ∃ c₁ c₂ : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State)
        (machine : MultiTapePTM k Bool State),
          machine.VerifiesWithBoundedErrorInTimeAndSpace enc A
            (fun a => c₁ * g (enc a).length + c₂)
            (fun a => c₁ * t (enc a).length + c₂)
            (fun a => c₁ * s (enc a).length + c₂) :=
  Iff.rfl

/-! ### Monotonicity and constant absorption -/

/-- `BPTISP` absorbs affine constants in both the time and space bounds. -/
theorem BPTISP_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    BPTISP enc t₁ s₁ ⊆ BPTISP enc t₂ s₂ := by
  rintro A ⟨c₁, c₂, k, State, hfin, machine, hA⟩
  exact ⟨c₁ * C, c₁ * C + c₂, k, State, hfin, machine,
    hA.mono (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (ht _) c₁ c₂)
      (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (hs _) c₁ c₂)⟩

/-- `BPTISP` is monotone in both the time and space bounds. -/
theorem BPTISP_mono {t₁ t₂ s₁ s₂ : ℕ → ℕ} (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    BPTISP enc t₁ s₁ ⊆ BPTISP enc t₂ s₂ :=
  BPTISP_mono_of_le_mul_add (C := 1) (fun n => by linarith [ht n]) (fun n => by linarith [hs n])

/-- `BPTISP` depends only on the eventual behavior of both bounds. -/
theorem BPTISP_mono_of_eventually_le {t₁ t₂ s₁ s₂ : ℕ → ℕ}
    (ht : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) (hs : ∀ᶠ n in atTop, s₁ n ≤ s₂ n) :
    BPTISP enc t₁ s₁ ⊆ BPTISP enc t₂ s₂ := by
  obtain ⟨Ct, hCt⟩ := Nat.exists_le_mul_add_of_eventually_le ht
  obtain ⟨Cs, hCs⟩ := Nat.exists_le_mul_add_of_eventually_le hs
  exact BPTISP_mono_of_le_mul_add (C := max Ct Cs)
    (fun n => (hCt n).trans (by nlinarith [le_max_left Ct Cs]))
    (fun n => (hCs n).trans (by nlinarith [le_max_right Ct Cs]))

/-- `ExistsBPTISP` absorbs affine constants in the witness, time, and space bounds. -/
theorem ExistsBPTISP_mono_of_le_mul_add {g₁ g₂ t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (hg : ∀ n, g₁ n ≤ C * g₂ n + C) (ht : ∀ n, t₁ n ≤ C * t₂ n + C)
    (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    ExistsBPTISP enc g₁ t₁ s₁ ⊆ ExistsBPTISP enc g₂ t₂ s₂ := by
  rintro A ⟨c₁, c₂, k, State, hfin, machine, hA⟩
  exact ⟨c₁ * C, c₁ * C + c₂, k, State, hfin, machine,
    hA.mono (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (hg _) c₁ c₂)
      (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (ht _) c₁ c₂)
      (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (hs _) c₁ c₂)⟩

/-- `ExistsBPTISP` is monotone in its witness, time, and space bounds. -/
theorem ExistsBPTISP_mono {g₁ g₂ t₁ t₂ s₁ s₂ : ℕ → ℕ} (hg : ∀ n, g₁ n ≤ g₂ n)
    (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    ExistsBPTISP enc g₁ t₁ s₁ ⊆ ExistsBPTISP enc g₂ t₂ s₂ :=
  ExistsBPTISP_mono_of_le_mul_add (C := 1)
    (fun n => by linarith [hg n]) (fun n => by linarith [ht n]) (fun n => by linarith [hs n])

/-- `ExistsBPTISP` depends only on the eventual behavior of its witness, time, and space bounds. -/
theorem ExistsBPTISP_mono_of_eventually_le {g₁ g₂ t₁ t₂ s₁ s₂ : ℕ → ℕ}
    (hg : ∀ᶠ n in atTop, g₁ n ≤ g₂ n) (ht : ∀ᶠ n in atTop, t₁ n ≤ t₂ n)
    (hs : ∀ᶠ n in atTop, s₁ n ≤ s₂ n) :
    ExistsBPTISP enc g₁ t₁ s₁ ⊆ ExistsBPTISP enc g₂ t₂ s₂ := by
  obtain ⟨Cg, hCg⟩ := Nat.exists_le_mul_add_of_eventually_le hg
  obtain ⟨Ct, hCt⟩ := Nat.exists_le_mul_add_of_eventually_le ht
  obtain ⟨Cs, hCs⟩ := Nat.exists_le_mul_add_of_eventually_le hs
  exact ExistsBPTISP_mono_of_le_mul_add (C := max Cg (max Ct Cs))
    (fun n => (hCg n).trans (by nlinarith [le_max_left Cg (max Ct Cs)]))
    (fun n => (hCt n).trans (by nlinarith [(le_max_left Ct Cs).trans (le_max_right Cg _)]))
    (fun n => (hCs n).trans (by nlinarith [(le_max_right Ct Cs).trans (le_max_right Cg _)]))

/-! ### Complement closure -/

/-- `BPTISP` is closed under complement: negate the output verdict via `flipVerdict` without
changing the time or work-tape space bounds. -/
theorem compl_mem_BPTISP {t s : ℕ → ℕ} (h : A ∈ BPTISP enc t s) : Aᶜ ∈ BPTISP enc t s := by
  obtain ⟨c₁, c₂, k, State, _, machine, hA⟩ := h
  refine ⟨c₁, c₂, k, State × Option Bool, inferInstance, machine.flipVerdict, fun a => ?_⟩
  obtain ⟨hhalt, hspace, hprob⟩ := hA a
  have hntm := hA.runsInTime a
  have hhalt' : ∀ final ∈ (ProbComp.eval (machine.flipVerdict.runClosedConfigFrom
      (c₁ * t (enc a).length + c₂) (machine.flipVerdict.initialConfig (enc a)))).support,
      final.tapes.state = none := by
    rw [← MultiTapePTM.runsInTime_toNTM_iff, MultiTapePTM.runsInTime_toNTM_flipVerdict_iff]
    exact hntm
  refine ⟨hhalt', MultiTapePTM.runsInSpace_toNTM_flipVerdict machine hspace, ?_⟩
  by_cases ha : a ∈ A
  · have hmem : a ∉ Aᶜ := by simpa using ha
    have hprob' : (2 / 3 : ℝ≥0∞) ≤
        ProbComp.eval (machine.runClosed (c₁ * t (enc a).length + c₂) (enc a)) [true] := by
      simpa [MultiTapeTM.indicator, ha] using hprob
    simpa [MultiTapeTM.indicator, hmem,
      MultiTapePTM.eval_runClosed_flipVerdict_false machine hntm] using hprob'
  · have hmem : a ∈ Aᶜ := ha
    have hprob' : (2 / 3 : ℝ≥0∞) ≤
        ProbComp.eval (machine.runClosed (c₁ * t (enc a).length + c₂) (enc a)) [false] := by
      simpa [MultiTapeTM.indicator, ha] using hprob
    simpa [MultiTapeTM.indicator, hmem] using
      hprob'.trans (MultiTapePTM.le_eval_runClosed_flipVerdict_true machine hntm)

/-- `BPTISP` is invariant under taking complements. -/
@[simp, scoped grind =]
theorem compl_mem_BPTISP_iff {t s : ℕ → ℕ} : Aᶜ ∈ BPTISP enc t s ↔ A ∈ BPTISP enc t s :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_BPTISP h, compl_mem_BPTISP⟩

/-! ### Canonical bridges to `TISP`, `BPTIME`, `BPSPACE`, `BPTIMERAND`, and `NTISP` -/

/-- Forgetting the space bound places `BPTISP enc t s` inside `BPTIME enc t`. -/
theorem BPTISP_subset_BPTIME {t s : ℕ → ℕ} : BPTISP enc t s ⊆ BPTIME enc t := by
  rintro A ⟨c₁, c₂, k, State, hfin, machine, hA⟩
  exact ⟨c₁, c₂, k, State, hfin, machine, hA.decidesWithBoundedErrorInTime⟩

/-- With equal bounds, bounded-error simultaneous time and space coincides with `BPTIME`. -/
@[simp, scoped grind =]
theorem BPTISP_self_eq_BPTIME {t : ℕ → ℕ} : BPTISP enc t t = BPTIME enc t := by
  apply Set.Subset.antisymm BPTISP_subset_BPTIME
  rintro A ⟨c₁, c₂, k, State, hfin, machine, hA⟩
  exact ⟨max 1 k * c₁, max 1 k * (c₂ + 1), k, State, hfin, machine,
    hA.decidesWithBoundedErrorInTimeAndSpace.mono
      (fun a => by
        rw [mul_assoc, ← mul_add, ← add_assoc]
        exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
      (fun a => by
        rw [mul_assoc, ← mul_add, ← add_assoc]
        exact Nat.mul_le_mul_right _ (le_max_right 1 k))⟩

/-- **Deterministic time–space embeds into bounded-error randomized time–space**: running a
deterministic decider as a fair-coin machine ignores its coins and succeeds with probability `1`. -/
theorem TISP_subset_BPTISP {t s : ℕ → ℕ} : TISP enc t s ⊆ BPTISP enc t s := by
  intro A hA
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  refine ⟨c, c, k, State, hfin, MultiTapePTM.ofDeterministic tm, fun a => ?_⟩
  have hrun := (htm a).runFrom_of_le (J := c * t (enc a).length + c) (by dsimp only; nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [← MultiTapePTM.runsInTime_toNTM_iff, MultiTapePTM.toNTM_ofDeterministic]
    exact MultiTapeTM.runsInTime_of_halted hrun.1
  · rw [MultiTapePTM.toNTM_ofDeterministic]
    exact (htm a).2.2.mono (by dsimp only; nlinarith)
  · rw [MultiTapePTM.eval_runClosed_ofDeterministic, hrun.2, MultiTapeTM.encBool_apply,
      PMF.pure_apply_self]
    exact ENNReal.div_le_of_le_mul (by norm_num)

/-- Forgetting the explicit time bound places `BPTISP enc t s` inside `BPSPACE enc s`. -/
theorem BPTISP_subset_BPSPACE {t s : ℕ → ℕ} : BPTISP enc t s ⊆ BPSPACE enc s := by
  rintro A ⟨c₁, c₂, k, State, hfin, machine, hA⟩
  refine ⟨k, State, hfin, machine, c₁ + c₂, fun a => ?_⟩
  refine ⟨(hA.runsInSpace a).mono (by nlinarith), c₁ * t (enc a).length + c₂, hA.runsInTime a,
    fun ha => hA.two_mul_two_pow_le_acceptCoins ha,
    fun ha => hA.three_mul_acceptCoins_le_two_pow ha⟩

/-- Any `BPTISP` decider yields an `ExistsBPTISP` verifier (for any witness bound `g`) by running on
the framed first component of `encProd enc encBits (a, w)` via `onDelimitedFst`. -/
theorem BPTISP_subset_ExistsBPTISP {g t s : ℕ → ℕ} :
    BPTISP enc t s ⊆ ExistsBPTISP enc g t s := by
  rintro A ⟨c₁, c₂, k, State, _, machine, hA⟩
  set C₁ := 2 * c₁
  set C₂ := 2 * c₂ + 1
  refine ⟨C₁, C₂, k, MultiTapePTM.DelimState State, inferInstance,
    MultiTapePTM.onDelimitedFst machine, fun a => ?_⟩
  have hT_le : 2 * (c₁ * t (enc a).length + c₂) + 1 ≤ C₁ * t (enc a).length + C₂ := by
    dsimp only [C₁, C₂]
    ring_nf
    omega
  have hS_le : c₁ * s (enc a).length + c₂ ≤ C₁ * s (enc a).length + C₂ := by
    dsimp only [C₁, C₂]
    ring_nf
    omega
  refine ⟨fun w => ?_, fun ha => ⟨[], Nat.zero_le _, ?_⟩, fun ha w => ?_⟩
  · have hrun := MultiTapePTM.onDelimitedFst_runClosed machine (enc a) w (hA a).1
    dsimp only
    rw [encProd_apply, encBits_apply]
    refine ⟨?_, (MultiTapePTM.runsInSpace_toNTM_onDelimitedFst machine (enc a) w
      (hA a).2.1).mono hS_le⟩
    rw [(MultiTapePTM.onDelimitedFst machine).eval_runClosedConfigFrom_eq_of_halted _ hT_le hrun.1]
    exact hrun.1
  · have hrun := MultiTapePTM.onDelimitedFst_runClosed machine (enc a) [] (hA a).1
    dsimp only
    rw [encProd_apply, encBits_apply,
      (MultiTapePTM.onDelimitedFst machine).eval_runClosed_eq_of_halted _ hT_le hrun.1, hrun.2]
    simpa [MultiTapeTM.indicator, ha] using (hA a).2.2
  · have hrun := MultiTapePTM.onDelimitedFst_runClosed machine (enc a) w (hA a).1
    dsimp only
    rw [encProd_apply, encBits_apply,
      (MultiTapePTM.onDelimitedFst machine).eval_runClosed_eq_of_halted _ hT_le hrun.1, hrun.2]
    simpa [MultiTapeTM.indicator, ha] using (hA a).2.2

/-- Deterministic `TISP` embeds into `ExistsBPTISP` for every witness length bound `g`. -/
theorem TISP_subset_ExistsBPTISP {g t s : ℕ → ℕ} :
    TISP enc t s ⊆ ExistsBPTISP enc g t s :=
  TISP_subset_BPTISP.trans BPTISP_subset_ExistsBPTISP

/-- **Deterministic existential verifier embedding into `ExistsBPTISP`**: a deterministic verifier
`tm` on framed pairs `encProd enc encBits (a, w)` halting in time `c₁ * t |enc a| + c₂` and work
space `c₁ * s |enc a| + c₂` (for every `w`) that outputs `[true]` on some witness of length
`≤ c₁ * g |enc a| + c₂` for members and `[false]` on all witnesses for non-members places `A` in
`ExistsBPTISP enc g t s` with zero error. -/
theorem mem_ExistsBPTISP_of_deterministic_verifier {g t s : ℕ → ℕ} {k c₁ c₂ : ℕ} {State : Type}
    [Finite State] (tm : MultiTapeTM k Bool State)
    (hres : ∀ a (w : List Bool),
      (tm.runFrom (tm.initCfg (encProd enc encBits (a, w))) (c₁ * t (enc a).length + c₂)).Halted ∧
      tm.toMultiTapeNTM.RunsInSpace (encProd enc encBits (a, w)) (c₁ * s (enc a).length + c₂))
    (hyes : ∀ a, a ∈ A → ∃ w : List Bool, w.length ≤ c₁ * g (enc a).length + c₂ ∧
      (tm.runFrom (tm.initCfg (encProd enc encBits (a, w))) (c₁ * t (enc a).length + c₂)).output =
        [true])
    (hno : ∀ a, a ∉ A → ∀ w : List Bool,
      (tm.runFrom (tm.initCfg (encProd enc encBits (a, w))) (c₁ * t (enc a).length + c₂)).output =
        [false]) :
    A ∈ ExistsBPTISP enc g t s := by
  refine ⟨c₁, c₂, k, State, inferInstance, MultiTapePTM.ofDeterministic tm, fun a => ?_⟩
  have h1 : (2 / 3 : ℝ≥0∞) ≤ 1 := ENNReal.div_le_of_le_mul (by norm_num)
  refine ⟨fun w => ⟨?_, ?_⟩, fun ha => ?_, fun ha w => ?_⟩
  · rw [← MultiTapePTM.runsInTime_toNTM_iff, MultiTapePTM.toNTM_ofDeterministic]
    exact MultiTapeTM.runsInTime_of_halted (hres a w).1
  · rw [MultiTapePTM.toNTM_ofDeterministic]
    exact (hres a w).2
  · obtain ⟨w, hwlen, hout⟩ := hyes a ha
    refine ⟨w, hwlen, ?_⟩
    rw [MultiTapePTM.eval_runClosed_ofDeterministic, hout, PMF.pure_apply_self]
    exact h1
  · rw [MultiTapePTM.eval_runClosed_ofDeterministic, hno a ha w, PMF.pure_apply_self]
    exact h1

private theorem ofFn_getD_eq_append_replicate {T : ℕ} {w : List Bool} (hw : w.length ≤ T) :
    List.ofFn (fun i : Fin T => w.getD i.val false) =
      w ++ List.replicate (T - w.length) false := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
  by_cases hlt : i < w.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_append_left hlt]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none,
      List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_replicate]

/-- **Bridge from `BPTIME` to instance-clocked `BPTIMERAND`**: streaming the coin tape on
`encProd enc encBits (a, w)` via `streamReplay` places every `BPTIME enc t` language in
`BPTIMERAND enc (fun n => n + t n) (fun n => c * t n + c)` for a constant `c`. -/
theorem BPTIME_subset_exists_BPTIMERAND {t : ℕ → ℕ} (hA : A ∈ BPTIME enc t) :
    ∃ c : ℕ, A ∈ BPTIMERAND enc (fun n => n + t n) (fun n => c * t n + c) := by
  obtain ⟨c₁, c₂, k, State, _, machine, hM⟩ := hA
  set c := max c₁ c₂
  have hM' : machine.DecidesWithBoundedErrorInTimeAndSpace enc A
      (fun a => c * t (enc a).length + c) (fun a => k * (c * t (enc a).length + c + 1)) :=
    (hM.decidesWithBoundedErrorInTimeAndSpace).mono
      (fun a => Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_right _ _))
      (fun a => Nat.mul_le_mul_left k (Nat.succ_le_succ
        (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_right _ _))))
  set r : ℕ → ℕ := fun n => c * t n + c
  let V : α × List Bool → Bool := fun p =>
    decide (machine.runClosedCoins
      (List.ofFn fun i : Fin (r (enc p.1).length) => p.2.getD i.val false) (enc p.1) = [true])
  let s' : ℕ → ℕ := fun m =>
    (Finset.range (m + 1)).sup fun n => (k + 2) * ((c + 3) * (n + t n) + (c + 3) + 1)
  refine ⟨c, mem_BPTIMERAND_iff.mpr ⟨V, ⟨c + 3, c + 3, s', k + 2, MultiTapePTM.StreamState State,
    inferInstance, MultiTapePTM.streamReplay machine, fun p => ?_⟩, fun a => ?_⟩⟩
  · have hrun := MultiTapePTM.streamReplay_runFrom machine (enc p.1) p.2 (hM'.runsInTime p.1)
    have hT_le : 3 * (enc p.1).length + 3 + r (enc p.1).length ≤
        (c + 3) * ((enc p.1).length + t (enc p.1).length) + (c + 3) := by
      dsimp only [r]
      nlinarith
    have hS_le : (k + 2) * ((c + 3) * ((enc p.1).length + t (enc p.1).length) + (c + 3) + 1) ≤
        s' (encProd enc encBits p).length :=
      Finset.le_sup (f := fun n => (k + 2) * ((c + 3) * (n + t n) + (c + 3) + 1))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (length_le_encProd_left enc encBits p)))
    have hout : ((MultiTapePTM.streamReplay machine).runFrom
        ((MultiTapePTM.streamReplay machine).initCfg (encProd enc encBits p))
        (3 * (enc p.1).length + 3 + r (enc p.1).length)).output =
        encBool (indicator {p : α × List Bool | V p = true} p) := by
      rw [encProd_apply, encBits_apply, hrun.2, encBool_apply]
      congr 1
      change V p = indicator {p : α × List Bool | V p = true} p
      by_cases hp : V p = true <;> simp [indicator, hp]
    have hrt : (MultiTapePTM.streamReplay machine).toMultiTapeNTM.RunsInTime
        (encProd enc encBits p) ((c + 3) * ((enc p.1).length + t (enc p.1).length) + (c + 3)) := by
      rw [encProd_apply, encBits_apply]
      exact (MultiTapeTM.runsInTime_of_halted hrun.1).mono hT_le
    refine ⟨⟨_, by simpa only [encProd_apply, encBits_apply] using hrun.1, hout⟩, hrt,
      hrt.runsInSpace.mono hS_le⟩
  · have hcnt : acceptCount V a (r (enc a).length) =
        machine.acceptCoins (enc a) (r (enc a).length) := by
      have ht := hM'.runsInTime a
      rw [acceptCount, MultiTapePTM.acceptCoins]
      congr 1
      ext u
      have hof : List.ofFn (fun i : Fin (r (enc a).length) => (List.ofFn u).getD i.val false) =
          List.ofFn u := by simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, hof,
        decide_eq_true_eq, MultiTapePTM.runClosedCoins, MultiTapePTM.tapes_runClosedConfigFromCoins]
      exact (and_iff_right_of_imp fun _ =>
        machine.halted_stepCoins (coins := List.ofFn u) ht (by rw [List.length_ofFn])).symm
    rw [hcnt]
    exact ⟨hM'.two_mul_two_pow_le_acceptCoins, hM'.three_mul_acceptCoins_le_two_pow⟩

/-- **Bridge from `BPTISP` to instance-clocked `BPTIMERAND`**: immediate corollary of
`BPTIME_subset_exists_BPTIMERAND` via `BPTISP_subset_BPTIME`. -/
theorem BPTISP_subset_exists_BPTIMERAND {t s : ℕ → ℕ} (hA : A ∈ BPTISP enc t s) :
    ∃ c : ℕ, A ∈ BPTIMERAND enc (fun n => n + t n) (fun n => c * t n + c) :=
  BPTIME_subset_exists_BPTIMERAND (BPTISP_subset_BPTIME hA)

/-- **Bridge from `NTISP` to `ExistsBPTISP`**: every nondeterministic simultaneous time-`t`,
space-`s` language is verified deterministically (with zero error) in `ExistsBPTISP` with witness
length `O(t)`, time `O(n + t)`, and work space `O(n + s)` by streaming nondeterministic choice bits
through `MultiTapeNTM.choiceTable` via `streamReplay`. -/
theorem NTISP_subset_ExistsBPTISP {t s : ℕ → ℕ} :
    NTISP enc t s ⊆ ExistsBPTISP enc t (fun n => n + t n) (fun n => n + s n) := by
  intro A hA
  obtain ⟨k, State, _, ntm, c₁, c₂, hA⟩ := mem_NTISP_iff.mp hA
  set M := Nat.card (Turing.Action k Bool State)
  set T : α → ℕ := fun a => c₁ * t (enc a).length + c₂
  set S : α → ℕ := fun a => c₁ * s (enc a).length + c₂
  set Tc : α → ℕ := fun a => M * T a + 1
  set C₁ := M * c₁ + 3 + (k + 2) * (2 * c₁ + 2)
  set C₂ := M * c₂ + 4 + (k + 2) * (2 * c₂ + 3)
  have hT_le (a : α) : 3 * (enc a).length + 3 + Tc a ≤
      C₁ * ((enc a).length + t (enc a).length) + C₂ := by
    dsimp only [C₁, C₂, Tc, T]
    ring_nf
    omega
  have hS_le (a : α) : (k + 2) * (2 * (S a + (enc a).length + 1) + 1) ≤
      C₁ * ((enc a).length + s (enc a).length) + C₂ := by
    dsimp only [C₁, C₂, S]
    ring_nf
    omega
  have hrun (a : α) (w : List Bool) :=
    MultiTapePTM.streamReplay_runFrom ntm.choiceTable (enc a) w
      (ntm.runsInTime_choiceTable (hA a).1)
  have hspace (a : α) (w : List Bool) :=
    MultiTapePTM.runsInSpace_streamReplay ntm.choiceTable (enc a) w
      (ntm.runsInSpace_choiceTable (hA a).2.1)
  refine mem_ExistsBPTISP_of_deterministic_verifier (c₁ := C₁) (c₂ := C₂)
    (MultiTapePTM.streamReplay ntm.choiceTable) (fun a w => ?_) (fun a ha => ?_) (fun a ha w => ?_)
  · rw [encProd_apply, encBits_apply]
    refine ⟨?_, (hspace a w).mono (hS_le a)⟩
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (hT_le a) (hrun a w).1]
    exact (hrun a w).1
  · obtain ⟨p, hptime, hpout⟩ :=
      (MultiTapeNTM.accepts_iff_exists_time_eq (hA a).1).mp ((hA a).2.2.mp ha)
    obtain ⟨coins, hlen, hcoins⟩ :=
      ntm.exists_runClosedCoins_choiceTable p ((hA a).1 p hptime.ge) hpout
    have hlen_m : coins.length ≤ M * T a := by rwa [hptime] at hlen
    have hlen_g : coins.length ≤ C₁ * t (enc a).length + C₂ := by
      refine hlen_m.trans ?_
      dsimp only [C₁, C₂, T]
      ring_nf
      omega
    refine ⟨coins, hlen_g, ?_⟩
    rw [encProd_apply, encBits_apply,
      MultiTapeTM.runFrom_eq_of_halt _ _ (hT_le a) (hrun a coins).1, (hrun a coins).2,
      ofFn_getD_eq_append_replicate (Nat.le_succ_of_le hlen_m), hcoins]
    simp
  · rw [encProd_apply, encBits_apply, MultiTapeTM.runFrom_eq_of_halt _ _ (hT_le a) (hrun a w).1,
      (hrun a w).2]
    have hne : ntm.choiceTable.runClosedCoins
        (List.ofFn fun i : Fin (Nat.card (Turing.Action k Bool State) * T a + 1) =>
          w.getD i.val false) (enc a) ≠ [true] := fun htrue =>
      ha ((hA a).2.2.mpr (ntm.accepts_of_runClosedCoins_choiceTable htrue))
    simp only [hne, decide_false]

/-! ### Space-preserving majority-vote error amplification -/

/-- For every `r ≥ 2`, `(2 ^ r - 1) / 2 ^ r` is at least `2 / 3`. -/
private theorem two_div_three_le_one_sub_two_pow_inv {r : ℕ} (hr : 2 ≤ r) :
    (2 / 3 : ℝ≥0∞) ≤ ((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r := by
  have h4 : 4 ≤ 2 ^ r :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  exact two_div_three_le_natCast_div_two_pow_iff.mpr (by omega)

/-- **Space-preserving majority-vote error amplification for `BPTISP`**: for every `r ≥ 2`,
membership in `BPTISP enc t s` is equivalent to simultaneous time-`O(t)`, space-`O(s)` decision with
two-sided error at most `2 ^ (-r)`. -/
theorem mem_BPTISP_iff_error_le {t s : ℕ → ℕ} {r : ℕ} (hr : 2 ≤ r) :
    A ∈ BPTISP enc t s ↔
      ∃ c₁ c₂ : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State)
        (machine : MultiTapePTM k Bool State),
          machine.DecidesWithThresholdInTimeAndSpace enc A
            (((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r)
            (fun a => c₁ * t (enc a).length + c₂) (fun a => c₁ * s (enc a).length + c₂) := by
  constructor
  · rintro ⟨c₁, c₂, k, State, _, machine, hA⟩
    have hm : 0 < 2 * (6 * r) := by omega
    set m := 2 * (6 * r)
    set C₁ := m * (2 * c₁) + (m * k) * (2 * c₁)
    set C₂ := m * (2 * c₂ + 2) + (m * k) * (2 * c₂ + 1)
    refine ⟨C₁, C₂, m * k, MultiTapePTM.MajorityState State m, inferInstance,
      MultiTapePTM.repeatMajority machine m (6 * r) hm, fun a => ?_⟩
    set Ta := c₁ * t (enc a).length + c₂
    set Sa := c₁ * s (enc a).length + c₂
    have hamp := MultiTapePTM.repeatMajority_amplifies machine (input := enc a) (T := Ta) (r := r)
      (by omega) (hA a).1
    have hT_le : m * (2 * Ta + 2) ≤ C₁ * t (enc a).length + C₂ := by
      dsimp only [C₁, C₂, Ta]
      ring_nf
      omega
    have hS_le : (m * k) * (2 * Sa + 1) ≤ C₁ * s (enc a).length + C₂ := by
      dsimp only [C₁, C₂, Sa]
      ring_nf
      omega
    refine ⟨?_, (MultiTapePTM.runsInSpace_toNTM_repeatMajority machine (6 * r) hm
      (hA a).2.1).mono hS_le, ?_⟩
    · rw [(MultiTapePTM.repeatMajority machine m (6 * r) hm).eval_runClosedConfigFrom_eq_of_halted _
        hT_le hamp.1]
      exact hamp.1
    · rw [(MultiTapePTM.repeatMajority machine m (6 * r) hm).eval_runClosed_eq_of_halted _
        hT_le hamp.1]
      by_cases ha : a ∈ A
      · simpa [MultiTapeTM.indicator, ha] using
          hamp.2.1 (hA.two_mul_two_pow_le_acceptCoins ha)
      · simpa [MultiTapeTM.indicator, ha] using
          hamp.2.2 (hA.three_mul_acceptCoins_le_two_pow ha)
  · rintro ⟨c₁, c₂, k, State, hfin, machine, hA⟩
    exact ⟨c₁, c₂, k, State, hfin, machine,
      hA.mono_threshold (two_div_three_le_one_sub_two_pow_inv hr)⟩

/-- **Space-preserving majority-vote error amplification for `ExistsBPTISP`**: for every `r ≥ 2`,
membership in `ExistsBPTISP enc g t s` is equivalent to existential-witness verification in witness
length `O(g)`, time `O(t)`, and space `O(s)` with two-sided error at most `2 ^ (-r)`. -/
theorem mem_ExistsBPTISP_iff_error_le {g t s : ℕ → ℕ} {r : ℕ} (hr : 2 ≤ r) :
    A ∈ ExistsBPTISP enc g t s ↔
      ∃ c₁ c₂ : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State)
        (machine : MultiTapePTM k Bool State),
          machine.VerifiesWithThresholdInTimeAndSpace enc A
            (((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r)
            (fun a => c₁ * g (enc a).length + c₂)
            (fun a => c₁ * t (enc a).length + c₂)
            (fun a => c₁ * s (enc a).length + c₂) := by
  constructor
  · rintro ⟨c₁, c₂, k, State, _, machine, hA⟩
    have hm : 0 < 2 * (6 * r) := by omega
    set m := 2 * (6 * r)
    set C₁ := c₁ + m * (2 * c₁) + (m * k) * (2 * c₁)
    set C₂ := c₂ + m * (2 * c₂ + 2) + (m * k) * (2 * c₂ + 1)
    refine ⟨C₁, C₂, m * k, MultiTapePTM.MajorityState State m, inferInstance,
      MultiTapePTM.repeatMajority machine m (6 * r) hm, fun a => ?_⟩
    set Ta := c₁ * t (enc a).length + c₂
    set Sa := c₁ * s (enc a).length + c₂
    have hT_le : m * (2 * Ta + 2) ≤ C₁ * t (enc a).length + C₂ := by
      dsimp only [C₁, C₂, Ta]
      ring_nf
      omega
    have hS_le : (m * k) * (2 * Sa + 1) ≤ C₁ * s (enc a).length + C₂ := by
      dsimp only [C₁, C₂, Sa]
      ring_nf
      omega
    have hG_le : c₁ * g (enc a).length + c₂ ≤ C₁ * g (enc a).length + C₂ := by
      dsimp only [C₁, C₂]
      ring_nf
      omega
    obtain ⟨hres, hyes, hno⟩ := hA a
    have hamp (w : List Bool) := MultiTapePTM.repeatMajority_amplifies machine
      (input := encProd enc encBits (a, w)) (T := Ta) (r := r) (by omega) (hres w).1
    refine ⟨fun w => ?_, fun ha => ?_, fun ha w => ?_⟩
    · refine ⟨?_, (MultiTapePTM.runsInSpace_toNTM_repeatMajority machine (6 * r) hm
        (hres w).2).mono hS_le⟩
      rw [(MultiTapePTM.repeatMajority machine m (6 * r) hm).eval_runClosedConfigFrom_eq_of_halted _
        hT_le (hamp w).1]
      exact (hamp w).1
    · obtain ⟨w, hwlen, hprob⟩ := hyes ha
      refine ⟨w, hwlen.trans hG_le, ?_⟩
      rw [(MultiTapePTM.repeatMajority machine m (6 * r) hm).eval_runClosed_eq_of_halted _
        hT_le (hamp w).1]
      exact (hamp w).2.1 (MultiTapePTM.two_mul_two_pow_le_acceptCoins_of_eval
        ((machine.runsInTime_toNTM_iff).mpr (hres w).1) hprob)
    · rw [(MultiTapePTM.repeatMajority machine m (6 * r) hm).eval_runClosed_eq_of_halted _
        hT_le (hamp w).1]
      exact (hamp w).2.2 (MultiTapePTM.three_mul_acceptCoins_le_two_pow_of_eval
        ((machine.runsInTime_toNTM_iff).mpr (hres w).1) (hno ha w))
  · rintro ⟨c₁, c₂, k, State, hfin, machine, hA⟩
    exact ⟨c₁, c₂, k, State, hfin, machine,
      hA.mono_threshold (two_div_three_le_one_sub_two_pow_inv hr)⟩

/-! ### Non-vacuity and boundary witnesses -/

/-- A 0-work-tape machine deciding `{w | w.head? = some true}` in 1 step and 0 space. -/
private def headTrueTM : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ symbol _ => ⟨0, Fin.elim0, some (decide (symbol = some true)), none⟩

private example :
    {w : List Bool | w.head? = some true} ∈ BPTISP encBits (fun _ => 1) (fun _ => 0) ∧
      [true] ∈ ({w : List Bool | w.head? = some true} : Set (List Bool)) ∧
      [false] ∉ ({w : List Bool | w.head? = some true} : Set (List Bool)) := by
  refine ⟨⟨1, 0, 0, Unit, inferInstance, MultiTapePTM.ofDeterministic headTrueTM, fun w => ?_⟩,
    rfl, by decide⟩
  have h1 : headTrueTM.runFrom (headTrueTM.initCfg w) 1 =
      ⟨none, 1, Fin.elim0, Fin.elim0, [decide (w.head? = some true)]⟩ := by
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := ()) rfl]
    have hsym : (headTrueTM.initCfg w).inputSymbol = w.head? := by
      cases w <;> simp [MultiTapeNTM.initCfg, Cfg.init, Cfg.inputSymbol_eq_inputAt, inputAt]
    rw [hsym]
    simp only [headTrueTM, MultiTapeTM.tr_ofTr]
    exact Cfg.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0) (by simp)
  have hind : decide (w.head? = some true) = indicator {w : List Bool | w.head? = some true} w := by
    by_cases hw : w.head? = some true <;> simp [indicator, hw]
  dsimp only
  simp only [Nat.one_mul, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [← MultiTapePTM.runsInTime_toNTM_iff, MultiTapePTM.toNTM_ofDeterministic, encBits_apply]
    refine MultiTapeTM.runsInTime_of_halted ?_
    rw [h1]
  · rw [MultiTapePTM.toNTM_ofDeterministic]
    intro p
    simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]
  · rw [encBits_apply, MultiTapePTM.eval_runClosed_ofDeterministic, h1, hind, PMF.pure_apply_self]
    exact ENNReal.div_le_of_le_mul (by norm_num)

/-- A 0-work-tape deterministic verifier on `encProd encBits encBits (x, w)` checking in 2 steps
that `x = []` (first delimiter bit is `false`) and `w` starts with `true`. -/
private def emptyWitnessTM : MultiTapeTM 0 Bool Bool :=
  MultiTapeTM.ofTr false fun q symbol _ =>
    match q with
    | false =>
      if symbol = some false then ⟨1, Fin.elim0, none, some true⟩
      else ⟨0, Fin.elim0, some false, none⟩
    | true => ⟨0, Fin.elim0, some (decide (symbol = some true)), none⟩

private theorem emptyWitnessTM_runFrom_nil (w : List Bool) :
    emptyWitnessTM.runFrom (emptyWitnessTM.initCfg (false :: w)) 2 =
      ⟨none, ⟨2, by simp⟩, Fin.elim0, Fin.elim0, [decide (w.head? = some true)]⟩ := by
  have h1 : emptyWitnessTM.step (emptyWitnessTM.initCfg (false :: w)) =
      ⟨some true, ⟨2, by simp⟩, Fin.elim0, Fin.elim0, []⟩ := by
    rw [MultiTapeTM.step_of_state (q := false) rfl,
      show (emptyWitnessTM.initCfg (false :: w)).inputSymbol = some false by
        simp [MultiTapeNTM.initCfg, Cfg.init]]
    simp only [emptyWitnessTM, MultiTapeTM.tr_ofTr]
    exact Cfg.ext rfl (Fin.ext (by simp [MultiTapeNTM.initCfg, Cfg.init,
      MultiTapeTM.val_moveInputPos_pos])) (funext fun i => i.elim0) (funext fun i => i.elim0) rfl
  have h2 : emptyWitnessTM.step (⟨some true, ⟨2, by simp⟩, Fin.elim0, Fin.elim0, []⟩ :
      Cfg 0 Bool Bool (false :: w)) =
      ⟨none, ⟨2, by simp⟩, Fin.elim0, Fin.elim0, [decide (w.head? = some true)]⟩ := by
    rw [MultiTapeTM.step_of_state (q := true) rfl,
      show (⟨some true, ⟨2, by simp⟩, Fin.elim0, Fin.elim0, []⟩ :
          Cfg 0 Bool Bool (false :: w)).inputSymbol = w.head? by
        cases w <;> simp [Cfg.inputSymbol_eq_inputAt, inputAt]]
    simp only [emptyWitnessTM, MultiTapeTM.tr_ofTr]
    exact Cfg.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0) rfl
  simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply, Function.iterate_zero, id_eq, h1, h2]

private theorem emptyWitnessTM_runFrom_cons (b : Bool) (xs w : List Bool) :
    emptyWitnessTM.runFrom
        (emptyWitnessTM.initCfg (true :: b :: Cslib.Encoding.delimit xs ++ w)) 2 =
      ⟨none, 1, Fin.elim0, Fin.elim0, [false]⟩ := by
  have h1 : emptyWitnessTM.step
      (emptyWitnessTM.initCfg (true :: b :: Cslib.Encoding.delimit xs ++ w)) =
      ⟨none, 1, Fin.elim0, Fin.elim0, [false]⟩ := by
    rw [MultiTapeTM.step_of_state (q := false) rfl,
      show (emptyWitnessTM.initCfg
          (true :: b :: Cslib.Encoding.delimit xs ++ w)).inputSymbol = some true by
        simp [MultiTapeNTM.initCfg, Cfg.init]]
    simp only [emptyWitnessTM, MultiTapeTM.tr_ofTr]
    exact Cfg.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0) rfl
  have h2 : emptyWitnessTM.step (⟨none, 1, Fin.elim0, Fin.elim0, [false]⟩ :
      Cfg 0 Bool Bool (true :: b :: Cslib.Encoding.delimit xs ++ w)) =
      ⟨none, 1, Fin.elim0, Fin.elim0, [false]⟩ :=
    MultiTapeTM.step_of_halt rfl
  simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply, Function.iterate_zero, id_eq, h1, h2]

private example :
    ({[]} : Set (List Bool)) ∈ ExistsBPTISP encBits (fun _ => 1) (fun _ => 2) (fun _ => 0) ∧
      ([] : List Bool) ∈ ({[]} : Set (List Bool)) ∧
      [true] ∉ ({[]} : Set (List Bool)) := by
  refine ⟨mem_ExistsBPTISP_of_deterministic_verifier (c₁ := 1) (c₂ := 0) emptyWitnessTM ?_ ?_ ?_,
    rfl, by decide⟩
  · intro x w
    simp only [Nat.one_mul, Nat.add_zero, encProd_apply, encBits_apply]
    refine ⟨?_, fun p => by simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]⟩
    cases x with
    | nil =>
      change (emptyWitnessTM.runFrom (emptyWitnessTM.initCfg (false :: w)) 2).Halted
      rw [emptyWitnessTM_runFrom_nil]
    | cons b xs =>
      change (emptyWitnessTM.runFrom
        (emptyWitnessTM.initCfg (true :: b :: Cslib.Encoding.delimit xs ++ w)) 2).Halted
      rw [emptyWitnessTM_runFrom_cons]
  · intro x hx
    obtain rfl : x = [] := hx
    refine ⟨[true], by simp, ?_⟩
    simp only [Nat.one_mul, Nat.add_zero, encProd_apply, encBits_apply]
    change (emptyWitnessTM.runFrom (emptyWitnessTM.initCfg (false :: [true])) 2).output = [true]
    rw [emptyWitnessTM_runFrom_nil]
    rfl
  · intro x hx w
    cases x with
    | nil => exact absurd rfl hx
    | cons b xs =>
      simp only [Nat.one_mul, Nat.add_zero, encProd_apply, encBits_apply]
      change (emptyWitnessTM.runFrom
        (emptyWitnessTM.initCfg (true :: b :: Cslib.Encoding.delimit xs ++ w)) 2).output = [false]
      rw [emptyWitnessTM_runFrom_cons]

/-- Threshold boundary for `mem_BPTISP_iff_error_le` and `mem_ExistsBPTISP_iff_error_le`: `r = 2`
satisfies `2 / 3 ≤ 1 - 2 ^ (-r)`, whereas `r = 1` does not. -/
private example :
    (2 / 3 : ℝ≥0∞) ≤ ((2 ^ 2 - 1 : ℕ) : ℝ≥0∞) / 2 ^ 2 ∧
      ¬ ((2 / 3 : ℝ≥0∞) ≤ ((2 ^ 1 - 1 : ℕ) : ℝ≥0∞) / 2 ^ 1) := by
  refine ⟨two_div_three_le_one_sub_two_pow_inv le_rfl, fun h => ?_⟩
  have h' : (2 / 3 : ℝ≥0∞) ≤ ((1 : ℕ) : ℝ≥0∞) / 2 ^ 1 := by simpa using h
  have hnat := two_div_three_le_natCast_div_two_pow_iff.mp h'
  omega

end Cslib.Complexity
