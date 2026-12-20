/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Finite-control timed composition and polynomial envelopes

Extends `Cslib.Probability.ComputesInControlTimeOn`
(`CslibFrontier.Computability.Probabilistic.ControlTime`) with machine-dimension-preserving
composition combinators so concrete reductions explicitly track tape counts, control-state
cardinalities, and halting step schedules (`#5285`).

## Main definitions

* `Cslib.Probability.ControlTime.ControlProfile`: length-indexed step profile together with finite
  tape and control-state bounds.
* `Cslib.Probability.ControlTime.stepEnvelope`, `Cslib.Probability.ControlTime.gluePoly`,
  `Cslib.Probability.ControlTime.seqTime`: monotone envelopes, polynomial glue bounds, and
  sequential step composition.
* `Cslib.Probability.ControlTime.WithinGlobalControlProfile`,
  `Cslib.Probability.ControlTime.WithinControlProfile`,
  `Cslib.Probability.ControlTime.WithinControlProfileUpTo`: global resource bounds, their
  constant indexed adapter, and length-capped scalar budgets.
* `Cslib.Probability.ControlTime.prepareSteps`,
  `Cslib.Probability.ControlTime.prepareControlProfile`,
  `Cslib.Probability.ControlTime.prepareControlBudget`: deterministic polynomial-time preparation
  step schedule, lifted `ControlProfile`, and lifted scalar `StageControlBudget`.
* `Cslib.Probability.ControlTime.samplePrepareSteps`,
  `Cslib.Probability.ControlTime.samplePrepareControlProfile`: two-stage `keep`-sampling and
  polynomial-time preparation step schedule and lifted `ControlProfile`.
* `Cslib.Probability.ControlTime.keepPrepSteps`,
  `Cslib.Probability.ControlTime.keepPrepPostSteps`,
  `Cslib.Probability.ControlTime.keepPrepPostControlProfile`,
  `Cslib.Probability.ControlTime.keepPrepPostControlBudget`: `keep`-plus-`prepare` (and optional
  pure `post`) schedules, lifted `ControlProfile`, and lifted scalar `StageControlBudget`.
* `Cslib.Probability.ControlTime.SampleKeepStageOverhead`: bundled overhead constants for
  `samplePrepareControlProfile ∘ keepPrepPostControlProfile` stage lifts.
* `Cslib.Probability.ControlTime.wrapSteps`,
  `Cslib.Probability.ControlTime.wrapControlProfile`: deterministic preprocessing, target
  retention, and postprocessing step schedule and lifted `ControlProfile`.

## Main results

* `Cslib.Probability.ControlTime.gluePoly_mono_right`: monotonicity of `gluePoly c d`.
* `Cslib.Probability.ComputesInControlTimeOn.congr`,
  `Cslib.Probability.ComputesInControlTimeOn.length_le`,
  `Cslib.Probability.ComputesInControlTimeOn.bind`,
  `Cslib.Probability.ComputesInControlTimeOn.bind_seqTime`: quantitative composition laws tracking
  tapes, control states, and step schedules.
* `Cslib.Probability.ControlTime.exists_computesInControlTimeOn_of_computableInTimeAndSpace`,
  `Cslib.Probability.ControlTime.exists_computesInControlTimeOn_of_isPPTOn`,
  `Cslib.Probability.ControlTime.exists_withinGlobalControlProfile_of_isPPTOn`,
  `Cslib.Probability.ControlTime.exists_withinControlProfile_of_isPPTOn`,
  `Cslib.Probability.ControlTime.isPPTOn_of_withinControlProfile`,
  `Cslib.Probability.ControlTime.exists_keep_ppt_controlTime`: extract finite-control
  realizations from deterministic and uniform strict PPT certificates and recover `IsPPTOn` from
  polynomial `WithinGlobalControlProfile` bounds.
* `Cslib.Probability.ControlTime.exists_keep_controlTime_of_enc`,
  `Cslib.Probability.ControlTime.exists_keep_controlTime`,
  `Cslib.Probability.ControlTime.exists_pure_controlTime`,
  `Cslib.Probability.ControlTime.exists_prepare_controlTime`: constant-control overhead bounds for
  deterministic glue stages.
* `Cslib.Probability.ControlTime.prepareSteps_mono`,
  `Cslib.Probability.ControlTime.prepareSteps_le`,
  `Cslib.Probability.ControlTime.polynomiallyBounded_prepareSteps`,
  `Cslib.Probability.ControlTime.prepareControlBudget_isPolynomial`,
  `Cslib.Probability.ControlTime.exists_withinControlProfile_prepare`,
  `Cslib.Probability.ControlTime.exists_withinControlProfile_prepare_upTo`: monotonicity,
  polynomial closure, and generic finite-control deterministic preparation lifts (`ControlProfile`
  and scalar `StageControlBudget` `UpTo`).
* `Cslib.Probability.ControlTime.polynomiallyBounded_samplePrepareSteps`,
  `Cslib.Probability.ControlTime.exists_withinControlProfile_samplePrepare`: polynomial closure and
  generic finite-control two-stage `sample`/`prepare` composition lift.
* `Cslib.Probability.ControlTime.keepPrepSteps_mono`,
  `Cslib.Probability.ControlTime.keepPrepSteps_le`,
  `Cslib.Probability.ControlTime.keepPrepSteps_le_const`,
  `Cslib.Probability.ControlTime.polynomiallyBounded_keepPrepSteps`,
  `Cslib.Probability.ControlTime.keepPrepPostSteps_mono`,
  `Cslib.Probability.ControlTime.keepPrepPostSteps_le`,
  `Cslib.Probability.ControlTime.keepPrepPostSteps_le_const`,
  `Cslib.Probability.ControlTime.polynomiallyBounded_keepPrepPostSteps`,
  `Cslib.Probability.ControlTime.exists_keepPrep_controlTime`,
  `Cslib.Probability.ControlTime.exists_keepPrepPost_controlTime`,
  `Cslib.Probability.ControlTime.exists_withinControlProfile_keepPrepPost`: monotonicity,
  polynomial closure, and generic finite-control `keep`/`prepare`/`post` composition lifts.
* `Cslib.Probability.ControlTime.SampleKeepStageOverhead.controlProfile`,
  `Cslib.Probability.ControlTime.SampleKeepStageOverhead.polynomiallyBounded_profile`,
  `Cslib.Probability.ControlTime.exists_withinControlProfile_sampleKeepPrepPost`: bundled
  `samplePrepare ∘ keepPrepPost` stage lift and polynomial closure.
* `Cslib.Probability.ControlTime.polynomiallyBounded_wrapSteps`,
  `Cslib.Probability.ControlTime.exists_withinControlProfile_wrap`: polynomial closure and generic
  finite-control `prep`/`keep`/`post` composition lift.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 7.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Probability.ControlTime

open Turing.MultiTapeTM

/-- Concrete length-indexed finite-control resource profile: maximum tape count, finite-control
state cardinality, and encoded-input-length step schedule `profile`. -/
structure ControlProfile where
  /-- Maximum number of machine tapes. -/
  tapes : ℕ
  /-- Maximum cardinality of the finite control state space. -/
  states : ℕ
  /-- Step schedule indexed by encoded input length. -/
  profile : ℕ → ℕ

/-- Monotone envelope `max_{k ≤ m} T k` of a step profile `T`. -/
@[expose] def stepEnvelope (T : ℕ → ℕ) (m : ℕ) : ℕ :=
  Finset.sup (Finset.range (m + 1)) T

/-- Polynomial bound `c * (m + 1) ^ d` charged for fixed polynomial-time glue. -/
@[expose] def gluePoly (c d m : ℕ) : ℕ :=
  c * (m + 1) ^ d

/-- Step charge `2 * t₁ m + t₂ (t₁ m) + 4` of running a length-`m` stage within `t₁` steps
followed by a stage within `t₂` steps of its (at most `t₁ m`-bit) intermediate output. -/
@[expose, scoped grind =] def seqTime (t₁ t₂ : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * t₁ m + t₂ (t₁ m) + 4

/-- Every entry up to `m` is bounded by `stepEnvelope T m`. -/
theorem le_stepEnvelope (T : ℕ → ℕ) {k m : ℕ} (h : k ≤ m) : T k ≤ stepEnvelope T m :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- Monotonicity of `stepEnvelope T` in the length cap. -/
theorem stepEnvelope_mono (T : ℕ → ℕ) : Monotone (stepEnvelope T) := fun _ _ h =>
  Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

/-- Upper bound on `stepEnvelope T m` from a uniform bound `t` on all `k ≤ m`. -/
theorem stepEnvelope_le {T : ℕ → ℕ} {m t : ℕ} (h : ∀ k ≤ m, T k ≤ t) : stepEnvelope T m ≤ t :=
  Finset.sup_le fun k hk => h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem stepEnvelope_mono_both {t₁ t₂ : ℕ → ℕ} {m₁ m₂ : ℕ}
    (ht : ∀ k ≤ m₁, t₁ k ≤ t₂ k) (hm : m₁ ≤ m₂) :
    stepEnvelope t₁ m₁ ≤ stepEnvelope t₂ m₂ :=
  stepEnvelope_le fun k hk => (ht k hk).trans (le_stepEnvelope t₂ (hk.trans hm))

/-- Constant schedules are fixed points of `stepEnvelope`. -/
theorem stepEnvelope_const (t m : ℕ) : stepEnvelope (fun _ => t) m = t :=
  Finset.sup_const ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ t

/-- Joint monotonicity of `gluePoly` in coefficient, degree, and input length. -/
theorem gluePoly_mono {c d c' d' m m' : ℕ} (hc : c ≤ c') (hd : d ≤ d') (hm : m ≤ m') :
    gluePoly c d m ≤ gluePoly c' d' m' :=
  Nat.mul_le_mul hc (le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ hm) d)
    (Nat.pow_le_pow_right (Nat.succ_pos m') hd))

scoped grind_pattern gluePoly_mono => gluePoly c d m, gluePoly c' d' m'

/-- Monotonicity of `gluePoly c d` in its length argument. -/
theorem gluePoly_mono_right (c d : ℕ) : Monotone (gluePoly c d) := fun _ _ h =>
  gluePoly_mono le_rfl le_rfl h

/-- Sequential composition of monotone schedules is monotone. -/
theorem seqTime_mono {t₁ t₂ : ℕ → ℕ} (h₁ : Monotone t₁) (h₂ : Monotone t₂) :
    Monotone (seqTime t₁ t₂) := fun _ _ h => by
  have := h₁ h
  have := h₂ this
  grind

/-- Pointwise monotonicity of `seqTime` when the upper second schedule is monotone. -/
theorem seqTime_le {t₁ t₂ t₁' t₂' : ℕ → ℕ} (h₁ : ∀ m, t₁ m ≤ t₁' m) (h₂ : ∀ m, t₂ m ≤ t₂' m)
    (h₂' : Monotone t₂') (m : ℕ) : seqTime t₁ t₂ m ≤ seqTime t₁' t₂' m := by
  have := h₁ m
  have := (h₂ (t₁ m)).trans (h₂' (h₁ m))
  grind

/-- Monotone envelopes preserve polynomial boundedness. -/
theorem polynomiallyBounded_stepEnvelope {T : ℕ → ℕ} (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (stepEnvelope T) := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hT
  exact PolynomiallyBounded.of_forall_le c d fun m => stepEnvelope_le fun k hk =>
    (hle k).trans (gluePoly_mono le_rfl le_rfl hk)

/-- Every `gluePoly c d` is polynomially bounded. -/
theorem polynomiallyBounded_gluePoly (c d : ℕ) : PolynomiallyBounded (gluePoly c d) :=
  (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)

/-- Sequential schedule composition preserves polynomial boundedness. -/
theorem polynomiallyBounded_seqTime {t₁ t₂ : ℕ → ℕ} (h₁ : PolynomiallyBounded t₁)
    (h₂ : PolynomiallyBounded t₂) : PolynomiallyBounded (seqTime t₁ t₂) :=
  (((PolynomiallyBounded.const 2).mul h₁).add (h₂.comp h₁)).add (.const 4)

/-- Every polynomially bounded function lies below some `gluePoly c d` with `1 ≤ c` and `1 ≤ d`. -/
theorem exists_le_gluePoly {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ m, f m ≤ gluePoly c d m := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hf
  exact ⟨c + 1, d + 1, Nat.le_add_left 1 c, Nat.le_add_left 1 d, fun m =>
    (hle m).trans (gluePoly_mono (Nat.le_succ c) (Nat.le_succ d) le_rfl)⟩

/-- A program runs within the finite-control profile `b : ControlProfile` (at most `b.tapes`
work tapes, `b.states` control states, and `b.profile |(input a)|` halting steps). -/
@[expose] def WithinGlobalControlProfile {α β : Type} (input : α ↪ List Bool)
    (output : β ↪ List Bool) (b : ControlProfile) (program : α → ProbComp β) : Prop :=
  ComputesInControlTimeOn input output b.tapes b.states
    (fun a => b.profile (input a).length) program

/-- Constant indexed adapter for security games whose budgets may depend on a security
parameter. Admission for a fixed profile is global, independent of the parameter. For an
input length cut-off use `WithinControlProfileUpTo`. -/
@[expose] def WithinControlProfile {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool) :
    ℕ → ControlProfile → (α → ProbComp β) → Prop :=
  fun _ => WithinGlobalControlProfile input output

/-- A program satisfies scalar finite-control budget `b : StageControlBudget` up to input length
`maxLen n`. -/
@[expose] def WithinControlProfileUpTo {α β : Type} (input : α ↪ List Bool)
    (output : β ↪ List Bool) (maxLen : ℕ → ℕ) (n : ℕ) (b : StageControlBudget)
    (program : α → ProbComp β) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ b.steps) ∧
    ComputesInControlTimeOn input output b.tapes b.states (fun a => T (input a).length) program

end Cslib.Probability.ControlTime

namespace Cslib.Probability

open Turing.MultiTapeTM ControlTime

namespace ComputesInControlTimeOn

variable {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
  {output : γ ↪ List Bool} {tapes states tapes₁ tapes₂ states₁ states₂ : ℕ}
  {t t₁ : α → ℕ} {program program' : α → ProbComp γ}

/-- Distributional equality preserves the realizing finite-control machine and budget. -/
theorem congr (h : ComputesInControlTimeOn input output tapes states t program)
    (heq : ∀ a, ProbComp.eval (program a) = ProbComp.eval (program' a)) :
    ComputesInControlTimeOn input output tapes states t program' := by
  rcases h with ⟨k, State, hfin, machine, hk, hs, hmachine⟩
  exact ⟨k, State, hfin, machine, hk, hs, fun a =>
    ⟨(congrArg (PMF.map output) (heq a)).symm.trans (hmachine a).1, (hmachine a).2⟩⟩

/-- Every supported encoded output has length at most the step budget `t a`. -/
theorem length_le (h : ComputesInControlTimeOn input output tapes states t program) (a : α)
    {result : γ} (hresult : result ∈ (ProbComp.eval (program a)).support) :
    (output result).length ≤ t a :=
  h.computesInTimeOn.length_le a hresult

/-- Sequence two finite-control halting realizations, charging additive tapes `+ 2`, additive
control states `+ compOverheadStates`, and `2 * t₁ a + t₂' a + 4` steps. -/
theorem bind {first : α → ProbComp β} {second : β → ProbComp γ} {t₂ : β → ℕ} {t₂' : α → ℕ}
    (hfirst : ComputesInControlTimeOn input middle tapes₁ states₁ t₁ first)
    (hsecond : ComputesInControlTimeOn middle output tapes₂ states₂ t₂ second)
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ b ≤ t₂' a) :
    ComputesInControlTimeOn input output (tapes₂ + tapes₁ + 2)
      (states₁ + states₂ + compOverheadStates) (fun a => 2 * t₁ a + t₂' a + 4)
      (fun a => do
        let b ← first a
        second b) := by
  obtain ⟨k₁, State₁, _, m₁, hk₁, hs₁, hm₁⟩ := hfirst
  obtain ⟨k₂, State₂, _, m₂, hk₂, hs₂, hm₂⟩ := hsecond
  obtain ⟨State, hfin, m, hcard, hm⟩ := ComputesInTimeOn.exists_comp_machine m₁ m₂ hm₁ hm₂ ht₂
  exact ⟨k₂ + k₁ + 2, State, hfin, m, by omega, by omega, hm⟩

/-- Sequential composition of finite-control length-indexed budgets when the second step profile
is monotone. -/
theorem bind_seqTime {first : α → ProbComp β} {second : β → ProbComp γ} {t₁ t₂ : ℕ → ℕ}
    (ht₂ : Monotone t₂)
    (h₁ : ComputesInControlTimeOn input middle tapes₁ states₁
      (fun a => t₁ (input a).length) first)
    (h₂ : ComputesInControlTimeOn middle output tapes₂ states₂
      (fun b => t₂ (middle b).length) second) :
    ComputesInControlTimeOn input output (tapes₂ + tapes₁ + 2)
      (states₁ + states₂ + compOverheadStates) (fun a => seqTime t₁ t₂ (input a).length)
      (fun a => first a >>= second) :=
  h₁.bind h₂ fun a _ hb => ht₂ (h₁.length_le a hb)

end ComputesInControlTimeOn

namespace ControlTime

/-- Lift a deterministic time-and-space computation to a finite-control halting realization. -/
theorem exists_computesInControlTimeOn_of_computableInTimeAndSpace {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f input output t s) :
    ∃ tapes states : ℕ,
      ComputesInControlTimeOn input output tapes states t (fun a => pure (f a)) := by
  obtain ⟨k, State, hfinite, m, hm⟩ := h.computesInTimeOn
  exact ⟨k, Nat.card State, k, State, hfinite, m, le_rfl, le_rfl, hm⟩

/-- **Finite-control retention of polynomial-time data across encoding-preserving maps.**
Whenever `input a = enc₀ (f a)`, pairing `keep₀ (f a)` adds only constant work-tape count
`tapes₀`, constant control states `states₀`, and polynomial steps `gluePoly c d`, independent of
the source type `α`, encoding `input`, and right-hand computation `program`. -/
theorem exists_keep_controlTime_of_enc {α₀ κ : Type} {enc₀ : α₀ ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {keep₀ : α₀ → κ}
    (hkeep : ComputableInPolyTime keep₀ enc₀ keepEnc) :
    ∃ tapes₀ states₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {α β : Type} {input : α ↪ List Bool}
      {right : β ↪ List Bool} {f : α → α₀} (_hf : ∀ a, input a = enc₀ (f a))
      {program : α → ProbComp β} {tapes₂ states₂ : ℕ} {tp : α → ℕ},
      ComputesInControlTimeOn input right tapes₂ states₂ tp program →
      ComputesInControlTimeOn input (encProd keepEnc right) (tapes₀ + tapes₂)
        (states₀ + states₂) (fun a => gluePoly c d (input a).length + tp a)
        (fun a => (fun b => (keep₀ (f a), b)) <$> program a) := by
  have hdel : ComputableInPolyTime (fun a => delimit (keepEnc (keep₀ a))) enc₀ encBits :=
    ComputableInPolyTime.delimit.comp (ComputableInPolyTime.of_enc_eq hkeep fun _ => rfl)
  obtain ⟨k₀, s₀, c, d, hc, hd, hprep⟩ := ComputesInTimeOn.exists_prepend_polyTime_machine hdel
  refine ⟨k₀, s₀, c, d, hc, hd,
    fun {α} {β} {input} {right} {f} hf {program} {tapes₂} {states₂} {tp}
      ⟨k₂, State₂, _, m₂, hk₂, hs₂, hm₂⟩ => ?_⟩
  obtain ⟨State, hfin, m, hcard, hm⟩ := hprep hf m₂ hm₂
  exact ⟨max k₀ k₂, State, hfin, m, by omega, by omega, hm⟩

/-- **Finite-control retention of polynomial-time data.** Pairing `keep a` adds only constant
work-tape count `tapes₀`, constant control states `states₀`, and polynomial steps `gluePoly c d`. -/
theorem exists_keep_controlTime {α κ : Type} {input : α ↪ List Bool} {keepEnc : κ ↪ List Bool}
    {keep : α → κ} (hkeep : ComputableInPolyTime keep input keepEnc) :
    ∃ tapes₀ states₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {β : Type} {right : β ↪ List Bool}
      {program : α → ProbComp β} {tapes₂ states₂ : ℕ} {tp : α → ℕ},
      ComputesInControlTimeOn input right tapes₂ states₂ tp program →
      ComputesInControlTimeOn input (encProd keepEnc right) (tapes₀ + tapes₂)
        (states₀ + states₂) (fun a => gluePoly c d (input a).length + tp a)
        (fun a => (fun b => (keep a, b)) <$> program a) := by
  obtain ⟨tapes₀, states₀, c, d, hc, hd, h⟩ := exists_keep_controlTime_of_enc hkeep
  exact ⟨tapes₀, states₀, c, d, hc, hd, fun hprog => h (f := id) (fun _ => rfl) hprog⟩

/-- **Finite-control deterministic glue.** A polynomial-time function runs as a pure program within
constant tapes, constant control states, and `gluePoly c d` steps. -/
theorem exists_pure_controlTime {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f input output) :
    ∃ tapes₀ states₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInControlTimeOn input output tapes₀ states₀ (fun a => gluePoly c d (input a).length)
        (fun a => pure (f a)) := by
  obtain ⟨_, _, ht, _, hcomp⟩ := hf.exists_bounds
  obtain ⟨c, d, hc, hd, hle⟩ := exists_le_gluePoly ht
  obtain ⟨tapes₀, states₀, htime⟩ :=
    exists_computesInControlTimeOn_of_computableInTimeAndSpace hcomp
  exact ⟨tapes₀, states₀, c, d, hc, hd, htime.mono le_rfl le_rfl fun a => hle _⟩

/-- **Finite-control preparation of an adversary stage.** Preprocessing with a polynomial-time
`prepare` adds only constant tapes, constant control states, and `2 * gluePoly c d + stepEnvelope`
steps. -/
theorem exists_prepare_controlTime {α β : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {prepare : α → β} (hprep : ComputableInPolyTime prepare input middle) :
    ∃ tapes₀ states₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tapesp statesp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tapesp statesp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input output (tapesp + tapes₀ + 2)
        (states₀ + statesp + compOverheadStates)
        (fun a => 2 * gluePoly c d (input a).length +
          stepEnvelope T (gluePoly c d (input a).length) + 4)
        (fun a => program (prepare a)) := by
  obtain ⟨tapes₀, states₀, c, d, hc, hd, hpure⟩ := exists_pure_controlTime hprep
  refine ⟨tapes₀, states₀, c, d, hc, hd, fun {_} {_} {_} {_} {_} {T} hprog => ?_⟩
  refine (hpure.bind hprog fun a b hb => ?_).congr fun a => by simp only [pmf_norm]
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
  rw [hb]
  exact le_stepEnvelope T (hpure.length_le a (by rw [ProbComp.eval_pure, PMF.mem_support_pure_iff]))

/-- Every uniform strict PPT program admits fixed finite-control dimensions `(tapes, states)` and
polynomial step bound `gluePoly c d`. -/
theorem exists_computesInControlTimeOn_of_isPPTOn {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β} (h : IsPPTOn input output program) :
    ∃ tapes states c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInControlTimeOn input output tapes states
        (fun a => gluePoly c d (input a).length) program := by
  obtain ⟨_, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  obtain ⟨c, d, hle⟩ := ht.exists_le
  obtain ⟨k, State, hfinite, m, hm⟩ := hcomp.mono fun a =>
    (hle a).trans (gluePoly_mono (Nat.le_succ c) (Nat.le_succ d) le_rfl)
  exact ⟨k, Nat.card State, c + 1, d + 1, Nat.le_add_left 1 c, Nat.le_add_left 1 d,
    k, State, hfinite, m, le_rfl, le_rfl, hm⟩

/-- Uniform strict PPT provides a single polynomially bounded profile on all inputs. -/
theorem exists_withinGlobalControlProfile_of_isPPTOn {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β} (h : IsPPTOn input output program) :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      WithinGlobalControlProfile input output b program := by
  obtain ⟨tapes, states, c, d, -, -, hc⟩ := exists_computesInControlTimeOn_of_isPPTOn h
  exact ⟨⟨tapes, states, gluePoly c d⟩, polynomiallyBounded_gluePoly c d, hc⟩

/-- Adapter for indexed games. The same global certificate applies at every index. -/
theorem exists_withinControlProfile_of_isPPTOn {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β} (h : IsPPTOn input output program) :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ n, WithinControlProfile input output n b program := by
  obtain ⟨b, hb, hw⟩ := exists_withinGlobalControlProfile_of_isPPTOn h
  exact ⟨b, hb, fun _ => hw⟩

/-- Every `WithinGlobalControlProfile` realization with a polynomially bounded step profile yields a
uniform strict PPT program (`IsPPTOn`). -/
theorem isPPTOn_of_withinControlProfile {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {B : ControlProfile} {prog : α → ProbComp β}
    (hB : PolynomiallyBounded B.profile) (hw : WithinGlobalControlProfile input output B prog) :
    IsPPTOn input output prog := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hB
  exact hw.computesInTimeOn.isPPTOn (PolyBounded.of_forall_le c d fun x => hle (input x).length)

/-- Realize `(fun a => (fun b => (a, b)) <$> program a)` with finite control and `2 * gluePoly`
steps for any uniform strict PPT `program`. -/
theorem exists_keep_ppt_controlTime {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β}
    (hprog : IsPPTOn input output program) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInControlTimeOn input (encProd input output) t₀ s₀
        (fun a => 2 * gluePoly c d (input a).length)
        (fun a => (fun b => (a, b)) <$> program a) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_computesInControlTimeOn_of_isPPTOn hprog
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  exact ⟨t₂ + t₁, s₂ + s₁, c₁ + c₂, d₁ + d₂, by omega, by omega,
    (h2 h1).mono le_rfl le_rfl fun _ => by grind⟩

/-- Step schedule of deterministic polynomial-time preparation `(c, d)` ahead of a subroutine with
step schedule `t`. -/
@[expose, scoped grind =] def prepareSteps (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Finite-control profile lifted across deterministic polynomial-time input preparation with
reduction overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def prepareControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile :=
  ⟨B.tapes + kGlue, B.states + sGlue, prepareSteps c d B.profile⟩

/-- Monotonicity of `prepareSteps c d t` in the input length. -/
theorem prepareSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (prepareSteps c d t) := fun _ _ h => by
  have := stepEnvelope_mono t (gluePoly_mono_right c d h)
  grind

/-- Parameter and step-schedule monotonicity of `prepareSteps`. -/
theorem prepareSteps_le {c₁ c₂ d₁ d₂ : ℕ} {t₁ t₂ : ℕ → ℕ}
    (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) (ht : ∀ m, t₁ m ≤ t₂ m) (m : ℕ) :
    prepareSteps c₁ d₁ t₁ m ≤ prepareSteps c₂ d₂ t₂ m := by
  have := stepEnvelope_mono_both (fun k _ => ht k) (gluePoly_mono hc hd (le_refl m))
  grind

/-- Polynomial closure of `prepareSteps`. -/
theorem polynomiallyBounded_prepareSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (prepareSteps c d t) :=
  (((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

/-- Scalar finite-control `StageControlBudget` lifted across deterministic polynomial-time input
preparation with reduction overheads `(kGlue, sGlue, c, d)` up to input length `maxLen n`. -/
@[expose] def prepareControlBudget (kGlue sGlue c d : ℕ)
    (maxLen : ℕ → ℕ) (b : StageControlBudget) (n : ℕ) : StageControlBudget :=
  ⟨b.tapes + kGlue, b.states + sGlue, prepareSteps c d (fun _ => b.steps) (maxLen n)⟩

/-- Lifted scalar `StageControlBudget` families remain polynomial under `prepareControlBudget`
when `b` is polynomial and `maxLen` is polynomially bounded. -/
theorem prepareControlBudget_isPolynomial (kGlue sGlue c d : ℕ) {maxLen : ℕ → ℕ}
    {b : ℕ → StageControlBudget} (hb : StageControlBudget.IsPolynomial b)
    (hmax : PolynomiallyBounded maxLen) :
    StageControlBudget.IsPolynomial fun n =>
      prepareControlBudget kGlue sGlue c d maxLen (b n) n := by
  refine ⟨fun n => by simp only [prepareControlBudget, hb.tapes_const],
    fun n => by simp only [prepareControlBudget, hb.states_const], ?_⟩
  have hsteps : (fun n => (prepareControlBudget kGlue sGlue c d maxLen (b n) n).steps) =
      fun n => 2 * gluePoly c d (maxLen n) + (b n).steps + 4 :=
    funext fun n => by simp only [prepareControlBudget, prepareSteps, stepEnvelope_const]
  rw [hsteps]
  exact (((PolynomiallyBounded.const 2).mul ((polynomiallyBounded_gluePoly c d).comp hmax)).add
    hb.steps_poly).add (.const 4)

private theorem add_comm_assoc_le (a b c : ℕ) : a + b + c ≤ b + (a + c) := by omega

/-- **Unified finite-control deterministic preparation (`ControlProfile` and scalar
`StageControlBudget` `UpTo`)**: fixed reduction overheads `(kGlue, sGlue, c, d)` lift both
`WithinControlProfile` and bounded-length `WithinControlProfileUpTo` across deterministic
polynomial-time preparation `prep : α → β`. -/
theorem exists_withinControlProfile_prepare_upTo {α β γ : Type}
    {input : α ↪ List Bool} {target : β ↪ List Bool} {output : γ ↪ List Bool}
    {prep : α → β} (hprep : ComputableInPolyTime prep input target) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (∀ (n : ℕ) (B : ControlProfile) (program : β → ProbComp γ),
        WithinControlProfile target output n B program →
        WithinControlProfile input output n (prepareControlProfile kGlue sGlue c d B)
          (fun a => program (prep a))) ∧
      (∀ (maxLen : ℕ → ℕ) (n : ℕ) (b : StageControlBudget) (program : β → ProbComp γ),
        WithinControlProfileUpTo target output (fun k => gluePoly c d (maxLen k)) n b program →
        WithinControlProfileUpTo input output maxLen n
          (prepareControlBudget kGlue sGlue c d maxLen b n)
          (fun a => program (prep a))) := by
  obtain ⟨t₀, s₀, c, d, hc, hd, hwrap⟩ := exists_prepare_controlTime hprep
  refine ⟨t₀ + 2, s₀ + compOverheadStates, c, d, hc, hd,
    fun n B program hP => (hwrap hP).mono (Nat.add_assoc ..).le (add_comm_assoc_le ..)
      (fun _ => le_rfl),
    fun maxLen n b program ⟨T, hT, hctrl⟩ => ⟨prepareSteps c d T, fun m hm => ?_,
      (hwrap hctrl).mono (Nat.add_assoc ..).le (add_comm_assoc_le ..) (fun _ => le_rfl)⟩⟩
  have := stepEnvelope_le fun j hj => hT j (hj.trans (gluePoly_mono_right c d hm))
  simp only [prepareControlBudget, prepareSteps, stepEnvelope_const]
  grind

/-- **Finite-control deterministic preparation.** Whenever `prep : α → β` is polynomial-time
computable, fixed reduction overheads `(kGlue, sGlue, c, d)` (independent of `program` and `n`)
lift any `WithinControlProfile` bound on `program : β → ProbComp γ` to
`fun a => program (prep a)` at profile `prepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_prepare {α β γ : Type}
    {input : α ↪ List Bool} {target : β ↪ List Bool} {output : γ ↪ List Bool}
    {prep : α → β} (hprep : ComputableInPolyTime prep input target) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : β → ProbComp γ),
        WithinControlProfile target output n B program →
        WithinControlProfile input output n (prepareControlProfile kGlue sGlue c d B)
          (fun a => program (prep a)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h, -⟩ := exists_withinControlProfile_prepare_upTo hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, h⟩

/-- Step schedule achieved by sampling a `keep`-stage output followed by polynomial-time input
preparation with reduction constants `(c, d)` ahead of a subroutine having step schedule `t`. -/
@[expose] def samplePrepareSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 2 * gluePoly c d m) (prepareSteps c d t)

/-- Finite-control profile lifted across `keep`-sampling and polynomial-time preparation with
reduction overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def samplePrepareControlProfile (kGlue sGlue c d : ℕ)
    (B : ControlProfile) : ControlProfile :=
  ⟨B.tapes + kGlue, B.states + sGlue, samplePrepareSteps c d B.profile⟩

/-- Polynomial closure of `samplePrepareSteps`. -/
theorem polynomiallyBounded_samplePrepareSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (samplePrepareSteps c d t) :=
  polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d))
    (polynomiallyBounded_prepareSteps ht)

/-- **Finite-control two-stage `sample`/`prepare` composition.** Whenever `samp : α → ProbComp β`
is uniform strict PPT and `prep : α × β → γ` is polynomial-time computable, fixed reduction
overheads `(kGlue, sGlue, c, d)` (independent of `program` and `n`) lift any
`WithinControlProfile` bound on `program : γ → ProbComp δ` to
`fun a => samp a >>= fun b => program (prep (a, b))` at profile
`samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_samplePrepare {α β γ δ : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {target : γ ↪ List Bool} {output : δ ↪ List Bool}
    {samp : α → ProbComp β} {prep : α × β → γ}
    (hsamp : IsPPTOn input middle samp)
    (hprep : ComputableInPolyTime prep (encProd input middle) target) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : γ → ProbComp δ),
        WithinControlProfile target output n B program →
        WithinControlProfile input output n
          (samplePrepareControlProfile kGlue sGlue c d B)
          (fun a => samp a >>= fun b => program (prep (a, b))) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hfirst₀⟩ := exists_keep_ppt_controlTime hsamp
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h₂⟩ := exists_prepare_controlTime hprep
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 4, s₁ + s₂ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B program hP => ?_⟩
  have hfirst := hfirst₀.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂) le_rfl)
  have hsecond := (h₂ hP).mono le_rfl le_rfl fun _ =>
    prepareSteps_le (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁) (fun _ => le_rfl) _
  exact ((hfirst.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
      (prepareSteps_mono c d B.profile) hsecond).mono
    (show B.tapes + t₂ + 2 + t₁ + 2 ≤ B.tapes + (t₂ + t₁ + 4) by omega)
    (show s₁ + (s₂ + B.states + compOverheadStates) + compOverheadStates ≤
      B.states + (s₁ + s₂ + compOverheadStates + compOverheadStates) by omega)
    (fun _ => le_rfl)).congr fun a => by simp only [pmf_norm]

/-- Step schedule of retaining data alongside deterministic polynomial-time preparation `(c, d)`
ahead of a subroutine with step schedule `t`. -/
@[expose, scoped grind =] def keepPrepSteps (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Monotonicity of `keepPrepSteps c d t`. -/
theorem keepPrepSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (keepPrepSteps c d t) := fun _ _ h => by
  have := stepEnvelope_mono t (gluePoly_mono_right c d h)
  grind

/-- Pointwise dominance of `keepPrepSteps` in `(c, d)` and `t`. -/
theorem keepPrepSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) : keepPrepSteps c d t m ≤ keepPrepSteps c' d' t' m := by
  have := stepEnvelope_mono_both (fun k _ => ht k) (gluePoly_mono hc hd (le_refl m))
  grind

/-- Specialize `keepPrepSteps` monotonicity to a scalar length cap `M` and step cap `B`. -/
theorem keepPrepSteps_le_const {c d m M B : ℕ} {T : ℕ → ℕ}
    (hm : m ≤ M) (hT : ∀ j ≤ gluePoly c d M, T j ≤ B) :
    keepPrepSteps c d T m ≤ keepPrepSteps c d (fun _ => B) M := by
  have := stepEnvelope_le fun j hj => hT j (hj.trans (gluePoly_mono_right c d hm))
  rw [keepPrepSteps, keepPrepSteps, stepEnvelope_const]
  grind

private theorem gluePoly_add_prepareSteps_le {c₁ d₁ c₂ d₂ c d m : ℕ} {t : ℕ → ℕ}
    (hc₁ : c₁ ≤ c) (hd₁ : d₁ ≤ d) (hc₂ : c₂ ≤ c) (hd₂ : d₂ ≤ d) :
    gluePoly c₁ d₁ m + prepareSteps c₂ d₂ t m ≤ keepPrepSteps c d t m := by
  have := stepEnvelope_mono t (gluePoly_mono hc₂ hd₂ (le_refl m))
  grind

/-- Polynomial closure of `keepPrepSteps`. -/
theorem polynomiallyBounded_keepPrepSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (keepPrepSteps c d t) :=
  (((PolynomiallyBounded.const 3).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

/-- Step schedule of a `keep`-plus-`prepare` stage followed by a deterministic `gluePoly c d`
post-processing step. Generalizes `wrapSteps` (where the retained input equals the preprocessed
argument) to an independent `keep : α → κ` with a tighter stage-1 schedule. -/
@[expose] def keepPrepPostSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (keepPrepSteps c d t) (gluePoly c d)

/-- Finite-control profile lifted across `keep`, deterministic `prepare`, and deterministic `post`
with reduction overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def keepPrepPostControlProfile (kGlue sGlue c d : ℕ)
    (B : ControlProfile) : ControlProfile :=
  ⟨B.tapes + kGlue, B.states + sGlue, keepPrepPostSteps c d B.profile⟩

/-- Scalar finite-control budget lifted across `keep`, deterministic `prepare`, and deterministic
`post` with reduction overheads `(kGlue, sGlue, c, d)` at input length `m`. -/
@[expose] def keepPrepPostControlBudget (kGlue sGlue c d : ℕ)
    (B : StageControlBudget) (m : ℕ) : StageControlBudget :=
  ⟨B.tapes + kGlue, B.states + sGlue, keepPrepPostSteps c d (fun _ => B.steps) m⟩

/-- Monotonicity of `keepPrepPostSteps c d t`. -/
theorem keepPrepPostSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (keepPrepPostSteps c d t) :=
  seqTime_mono (keepPrepSteps_mono c d t) (gluePoly_mono_right c d)

/-- Pointwise dominance of `keepPrepPostSteps` in `(c, d)` and `t`. -/
theorem keepPrepPostSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    keepPrepPostSteps c d t m ≤ keepPrepPostSteps c' d' t' m :=
  seqTime_le (keepPrepSteps_le hc hd ht) (fun _ => gluePoly_mono hc hd le_rfl)
    (gluePoly_mono_right c' d') m

/-- Specialize `keepPrepPostSteps` monotonicity to a scalar length cap `M` and step cap `B`. -/
theorem keepPrepPostSteps_le_const {c d m M B : ℕ} {T : ℕ → ℕ}
    (hm : m ≤ M) (hT : ∀ j ≤ gluePoly c d M, T j ≤ B) :
    keepPrepPostSteps c d T m ≤ keepPrepPostSteps c d (fun _ => B) M := by
  have := keepPrepSteps_le_const hm hT
  simp only [keepPrepPostSteps, seqTime]
  grind

/-- Polynomial closure of `keepPrepPostSteps`. -/
theorem polynomiallyBounded_keepPrepPostSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (keepPrepPostSteps c d t) :=
  polynomiallyBounded_seqTime (polynomiallyBounded_keepPrepSteps ht)
    (polynomiallyBounded_gluePoly c d)

/-- **Finite-control `keep`-and-`prepare` stage composition.** Whenever `keep : α → κ` and
`prepare : α → β` are polynomial-time computable, fixed overheads `(t₀, s₀, c, d)` (independent of
`program` and `T`) lift any `ComputesInControlTimeOn` bound on `program : β → ProbComp γ` to
`fun a => (fun b => (keep a, b)) <$> program (prepare a)` at step budget `keepPrepSteps c d T`. -/
theorem exists_keepPrep_controlTime {α κ β : Type}
    {input : α ↪ List Bool} {encK : κ ↪ List Bool} {middle : β ↪ List Bool}
    {keep : α → κ} {prepare : α → β}
    (hkeep : ComputableInPolyTime keep input encK)
    (hprep : ComputableInPolyTime prepare input middle) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input (encProd encK output) (tp + t₀) (sp + s₀)
        (fun a => keepPrepSteps c d T (input a).length)
        (fun a => (fun b => (keep a, b)) <$> program (prepare a)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_controlTime hkeep
  refine ⟨t₂ + t₁ + 2, s₂ + s₁ + compOverheadStates, c₁ + c₂, d₁ + d₂, by omega, by omega,
    fun {_} {_} {_} {_} {_} {_} hprog =>
      (h2 (h1 hprog)).mono (by omega) (by omega) fun _ =>
        gluePoly_add_prepareSteps_le (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁)
          (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂)⟩

/-- **Finite-control `keep`/`prepare`/`post` stage composition.** Composes
`exists_keepPrep_controlTime` with a polynomial-time pure post-processor `post : κ × γ → δ` at
step budget `keepPrepPostSteps c d T`. -/
theorem exists_keepPrepPost_controlTime {α κ β γ δ : Type}
    {input : α ↪ List Bool} {encK : κ ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {final : δ ↪ List Bool}
    {keep : α → κ} {prepare : α → β} {post : κ × γ → δ}
    (hkeep : ComputableInPolyTime keep input encK)
    (hprep : ComputableInPolyTime prepare input middle)
    (hpost : ComputableInPolyTime post (encProd encK output) final) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
        ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
        ComputesInControlTimeOn input final (tp + t₀) (sp + s₀)
          (fun a => keepPrepPostSteps c d T (input a).length)
          (fun a => do
            let b ← program (prepare a)
            return post (keep a, b)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keepPrep_controlTime hkeep hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 2, s₁ + s₂ + compOverheadStates, c, d, by omega, by omega,
    fun {_} {_} {_} {T} hprog => ?_⟩
  have h1' := (h1 hprog).mono le_rfl le_rfl fun _ =>
    keepPrepSteps_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have h2' := h2.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  exact ((h1'.bind_seqTime (t₁ := keepPrepSteps c d T) (gluePoly_mono_right c d) h2').mono
    (by omega) (by omega) fun _ => le_rfl).congr fun a => by simp only [pmf_norm]

/-- **Finite-control `WithinControlProfile` lift across `keep`, `prepare`, and `post`.** -/
theorem exists_withinControlProfile_keepPrepPost {α κ β γ δ : Type}
    {input : α ↪ List Bool} {encK : κ ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {final : δ ↪ List Bool}
    {keep : α → κ} {prepare : α → β} {post : κ × γ → δ}
    (hkeep : ComputableInPolyTime keep input encK)
    (hprep : ComputableInPolyTime prepare input middle)
    (hpost : ComputableInPolyTime post (encProd encK output) final) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : β → ProbComp γ),
        WithinControlProfile middle output n B program →
        WithinControlProfile input final n (keepPrepPostControlProfile kGlue sGlue c d B)
          (fun a => do
            let b ← program (prepare a)
            return post (keep a, b)) := by
  obtain ⟨t₀, s₀, c, d, hc, hd, h⟩ := exists_keepPrepPost_controlTime hkeep hprep hpost
  exact ⟨t₀, s₀, c, d, hc, hd, fun _ _ _ hP => h hP⟩

/-- Finite-control overhead constants for one stage lifted through
`samplePrepareControlProfile ∘ keepPrepPostControlProfile`. -/
structure SampleKeepStageOverhead where
  /-- Extra tapes for `keep`/`prepare`/`post`. -/
  kPrep : ℕ
  /-- Extra control states for `keep`/`prepare`/`post`. -/
  sPrep : ℕ
  /-- Polynomial coefficient for `keepPrepPostSteps`. -/
  cPrep : ℕ
  /-- Polynomial degree for `keepPrepPostSteps`. -/
  dPrep : ℕ
  /-- Extra tapes for leading `samplePrepare`. -/
  kSamp : ℕ
  /-- Extra control states for leading `samplePrepare`. -/
  sSamp : ℕ
  /-- Polynomial coefficient for `samplePrepareSteps`. -/
  cSamp : ℕ
  /-- Polynomial degree for `samplePrepareSteps`. -/
  dSamp : ℕ

/-- Lift a `ControlProfile` through `SampleKeepStageOverhead`. -/
@[expose] def SampleKeepStageOverhead.controlProfile (ov : SampleKeepStageOverhead)
    (B : ControlProfile) : ControlProfile :=
  samplePrepareControlProfile ov.kSamp ov.sSamp ov.cSamp ov.dSamp
    (keepPrepPostControlProfile ov.kPrep ov.sPrep ov.cPrep ov.dPrep B)

/-- Polynomial closure of `SampleKeepStageOverhead.controlProfile`. -/
theorem SampleKeepStageOverhead.polynomiallyBounded_profile (ov : SampleKeepStageOverhead)
    {B : ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (ov.controlProfile B).profile :=
  polynomiallyBounded_samplePrepareSteps (polynomiallyBounded_keepPrepPostSteps hB)

/-- Compose `ControlTime.exists_withinControlProfile_samplePrepare` with
`ControlTime.exists_withinControlProfile_keepPrepPost` for any stage of the form
`samp x >>= fun m => stage (prep (x, m)) >>= fun res => pure (post ((x, m), res))`. -/
theorem exists_withinControlProfile_sampleKeepPrepPost
    {X M I C Out : Type} {encX : X ↪ List Bool} {encM : M ↪ List Bool}
    {encI : I ↪ List Bool} {encC : C ↪ List Bool} {encOut : Out ↪ List Bool}
    {samp : X → ProbComp M} {prep : X × M → I} {post : (X × M) × C → Out}
    (hsamp : IsPPTOn encX encM samp)
    (hprep : ComputableInPolyTime prep (encProd encX encM) encI)
    (hpost : ComputableInPolyTime post (encProd (encProd encX encM) encC) encOut) :
    ∃ ov : SampleKeepStageOverhead,
      1 ≤ ov.cPrep ∧ 1 ≤ ov.dPrep ∧ 1 ≤ ov.cSamp ∧ 1 ≤ ov.dSamp ∧
      ∀ (n : ℕ) (B : ControlProfile) (stage : I → ProbComp C),
        WithinControlProfile encI encC n B stage →
        WithinControlProfile encX encOut n (ov.controlProfile B)
          (fun x => do
            let m ← samp x
            let res ← stage (prep (x, m))
            return post ((x, m), res)) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ :=
    exists_withinControlProfile_keepPrepPost
      (ComputableInPolyTime.of_eq (f := id) (encIn := encProd encX encM) fun _ => rfl)
      hprep hpost
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_withinControlProfile_samplePrepare hsamp
      (ComputableInPolyTime.of_eq (f := id) (encIn := encProd encX encM) fun _ => rfl)
  exact ⟨⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂⟩, hc₁, hd₁, hc₂, hd₂, fun n B stage hstage =>
    h2 n _ _ (h1 n B stage hstage)⟩

/-- Step schedule achieved by preprocessing an input with constants `(c, d)`, keeping the target
input alongside a subroutine having step schedule `t`, and deterministic postprocessing with
constants `(c, d)`. -/
@[expose] def wrapSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (prepareSteps c d (fun k => gluePoly c d k + t k)) (gluePoly c d)

/-- Finite-control profile lifted across deterministic preprocessing, target retention, and
deterministic postprocessing with reduction overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def wrapControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile :=
  ⟨B.tapes + kGlue, B.states + sGlue, wrapSteps c d B.profile⟩

/-- Polynomial closure of `wrapSteps`. -/
theorem polynomiallyBounded_wrapSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (wrapSteps c d t) :=
  polynomiallyBounded_seqTime
    (polynomiallyBounded_prepareSteps ((polynomiallyBounded_gluePoly c d).add ht))
    (polynomiallyBounded_gluePoly c d)

/-- **Finite-control wrap composition (`prep`, target retention, `post`).** Whenever `prep : α → γ`
and `post : γ × β → δ` are polynomial-time computable, fixed reduction overheads
`(kGlue, sGlue, c, d)` (independent of `prog`, `B`, and `n`) lift any `WithinControlProfile` bound
on `prog : γ → ProbComp β` to `fun a => (fun b => post (prep a, b)) <$> prog (prep a)` at profile
`wrapControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_wrap {α γ β δ : Type}
    {input : α ↪ List Bool} {target : γ ↪ List Bool} {middle : β ↪ List Bool}
    {output : δ ↪ List Bool} {prep : α → γ} {post : γ × β → δ}
    (hprep : ComputableInPolyTime prep input target)
    (hpost : ComputableInPolyTime post (encProd target middle) output) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (prog : γ → ProbComp β),
        WithinControlProfile target middle n B prog →
        WithinControlProfile input output n (wrapControlProfile kGlue sGlue c d B)
          (fun a => (fun b => post (prep a, b)) <$> prog (prep a)) := by
  obtain ⟨kKeep, sKeep, cKeep, dKeep, _, _, hkeep⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.id' (encIn := target))
  obtain ⟨kPrep, sPrep, cPrep, dPrep, _, _, hprepCT⟩ := exists_prepare_controlTime hprep
  obtain ⟨kPost, sPost, cPost, dPost, hcPost, hdPost, hpure⟩ := exists_pure_controlTime hpost
  let c := cKeep + cPrep + cPost
  let d := dKeep + dPrep + dPost
  refine ⟨kPost + kKeep + kPrep + 4,
    sPrep + sKeep + sPost + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B prog hw => ?_⟩
  have hkeep' := (hkeep hw).mono le_rfl le_rfl (t₂ := fun b =>
    gluePoly c d (target b).length + B.profile (target b).length) fun _ => by grind
  have h1 := (hprepCT (T := fun k => gluePoly c d k + B.profile k) hkeep').mono le_rfl le_rfl
    fun _ => prepareSteps_le (c₂ := c) (d₂ := d) (by omega) (by omega) (fun _ => le_rfl) _
  have h2 := hpure.mono le_rfl le_rfl fun _ => gluePoly_mono (c' := c) (d' := d)
    (by omega) (by omega) le_rfl
  exact ((h1.bind_seqTime (gluePoly_mono_right c d) h2).mono
    (show kPost + (kKeep + B.tapes + kPrep + 2) + 2 ≤ B.tapes + (kPost + kKeep + kPrep + 4) by
      omega)
    (show sPrep + (sKeep + B.states) + compOverheadStates + sPost + compOverheadStates ≤
      B.states + (sPrep + sKeep + sPost + compOverheadStates + compOverheadStates) by omega)
    (fun _ => le_rfl)).congr fun a => by
    simp only [pmf_norm]
    rfl

end ControlTime

end Cslib.Probability
