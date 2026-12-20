/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryTake
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Explicit-time intrinsically halting probabilistic realizations

`Cslib.Probability.ComputesInTimeOn input output t program` asserts that one finite-control
fair-coin machine realizes `program` across all inputs `a` within `t a` steps and has actually
reached a halting state (`final.tapes.state = none`) on every supported execution at step `t a`.

Requiring actual halting rather than clock-cutoff fuel makes monotonicity in the step schedule
(`ComputesInTimeOn.mono`) hold unconditionally for arbitrary functions `t₁ ≤ t₂`, without requiring
`t₂` to be computable, and makes sequential monadic composition (`ComputesInTimeOn.bind`) incur an
explicit machine-independent step bound `2 * t₁ a + t₂' a + 4`. Uniform strict polynomial time
(`IsPPTOn` and `IsPPT`) is equivalent to `ComputesInTimeOn` / `ComputesInTime` under a polynomially
bounded step schedule (`isPPTOn_iff_exists_polyBounded_computesInTimeOn`,
`isPPT_iff_exists_polyBounded_computesInTime`).

## Main definitions

* `Cslib.Probability.ComputesInTimeOn`: uniform halting fair-coin realization within an explicit
  step schedule on encoded inputs.
* `Cslib.Probability.ComputesInTime`: uniform halting fair-coin realization parameterized by a
  unary security parameter and auxiliary input length.

## Main results

* `Cslib.Probability.ComputesInTimeOn.mono`: unconditional step-schedule monotonicity.
* `Cslib.Probability.ComputesInTimeOn.congr`, `Cslib.Probability.ComputesInTimeOn.length_le`:
  distributional congruence and supported output-length bound `≤ t a`.
* `Cslib.Probability.ComputesInTimeOn.uniform_bool`: drawing a fair bit in `1` step.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.computesInTimeOn`: plain deterministic computations
  lift with exact step bound `t`.
* `Cslib.Probability.ComputesInTimeOn.bind`, `.preprocess`, `.map`, `.exists_polyOverhead_map_with`,
  `.prependConst`: quantitative composition and prefixing with explicit step bounds.
* `Cslib.Probability.isPPTOn_iff_exists_polyBounded_computesInTimeOn`,
  `Cslib.Probability.isPPT_iff_exists_polyBounded_computesInTime`: equivalence with `IsPPTOn` and
  `IsPPT`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 7.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- A fixed fair-coin machine realizes `program` within `t a` steps on every input `a` and halts on
every supported configuration at step `t a`. -/
@[expose] def RealizesInTimeOn {α β : Type} {k : ℕ} {State : Type}
    (machine : Turing.MultiTapePTM k Bool State) (input : α ↪ List Bool)
    (output : β ↪ List Bool) (t : α → ℕ) (program : α → ProbComp β) : Prop :=
  ∀ a, (ProbComp.eval (program a)).map output =
      ProbComp.eval (machine.runClosed (t a) (input a)) ∧
    ∀ final ∈ (ProbComp.eval (machine.runConfigFrom (ProbComp.uniform Bool) Empty.elim
      (t a) (machine.initialConfig (input a)))).support,
      final.tapes.state = none

/-- One finite fair-coin machine realizes the encoded program within `t a` steps on every input `a`
and has halted on every supported configuration at step `t a`. -/
@[expose] def ComputesInTimeOn {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (t : α → ℕ) (program : α → ProbComp β) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : Turing.MultiTapePTM k Bool State),
    ∀ a, (ProbComp.eval (program a)).map output =
      ProbComp.eval (machine.runClosed (t a) (input a)) ∧
      ∀ final ∈ (ProbComp.eval (machine.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (t a) (machine.initialConfig (input a)))).support,
        final.tapes.state = none

/-- Uniform halting fair-coin realization on a unary security parameter and auxiliary bit string,
indexed by `(n, aux.length)`. -/
@[expose] def ComputesInTime {β : Type} (output : β ↪ List Bool) (t : ℕ → ℕ → ℕ)
    (program : ℕ → List Bool → ProbComp β) : Prop :=
  ComputesInTimeOn (encProd encUnary encBits) output
    (fun input => t input.1 input.2.length) (fun input => program input.1 input.2)

/-- Fixed control-state overhead added by buffered machine composition (`MultiTapePTM.comp`). -/
noncomputable def ControlTime.compOverheadStates : ℕ :=
  Nat.card MarkWorkState + Nat.card RewindWorkState

namespace ComputesInTimeOn

variable {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
  {output : γ ↪ List Bool} {t t₁ t₂ : α → ℕ} {program program' : α → ProbComp γ}

/-- Enlarging the step schedule preserves halting realization, without requiring the larger
schedule to be computable. -/
theorem mono (h : ComputesInTimeOn input output t₁ program) (hle : ∀ a, t₁ a ≤ t₂ a) :
    ComputesInTimeOn input output t₂ program := by
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := h
  refine ⟨k, State, hfinite, machine, fun a => ?_⟩
  obtain ⟨hout, hhalt⟩ := hmachine a
  refine ⟨hout.trans (machine.eval_runClosed_eq_of_halted (input a) (hle a) hhalt).symm,
    fun final hfinal => hhalt final ?_⟩
  change final ∈ (ProbComp.eval
    (machine.runClosedConfigFrom (t₂ a) (machine.initialConfig (input a)))).support at hfinal
  rwa [machine.eval_runClosedConfigFrom_eq_of_halted _ (hle a) hhalt] at hfinal

/-- Distributional equality preserves the realizing machine and step schedule. -/
theorem congr (h : ComputesInTimeOn input output t program)
    (heq : ∀ a, ProbComp.eval (program a) = ProbComp.eval (program' a)) :
    ComputesInTimeOn input output t program' := by
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := h
  exact ⟨k, State, hfinite, machine, fun a =>
    ⟨(congrArg (PMF.map output) (heq a)).symm.trans (hmachine a).1, (hmachine a).2⟩⟩

/-- Every supported encoded output has length at most the step budget `t a`. -/
theorem length_le (h : ComputesInTimeOn input output t program) (a : α) {result : γ}
    (hresult : result ∈ (ProbComp.eval (program a)).support) :
    (output result).length ≤ t a := by
  obtain ⟨_, _, _, machine, hmachine⟩ := h
  have hmap : output result ∈ ((ProbComp.eval (program a)).map output).support :=
    (PMF.mem_support_map_iff output (ProbComp.eval (program a)) (output result)).mpr
      ⟨result, hresult, rfl⟩
  rw [(hmachine a).1] at hmap
  exact machine.length_output_eval_runClosed_le (t a) (input a) (output result) hmap

/-- Sampling one fair bit takes `1` step on any input encoding. -/
theorem uniform_bool (input : α ↪ List Bool) :
    ComputesInTimeOn input encBool (fun _ => 1) (fun _ => ProbComp.uniform Bool) := by
  refine ⟨0, Unit, inferInstance, Turing.MultiTapePTM.coinMachine (Operation := Empty), fun a => ?_⟩
  let cfg := (Turing.MultiTapePTM.coinMachine (Operation := Empty)).initialConfig (input a)
  have hcfg : ProbComp.eval
      ((Turing.MultiTapePTM.coinMachine (Operation := Empty)).runConfigFrom
        (ProbComp.uniform Bool) Empty.elim 1 cfg) =
      (ProbComp.eval (ProbComp.uniform Bool)).map fun bit =>
        cfg.step { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
          (fun _ => none) (fun _ => 0) := by
    simp only [cfg, Turing.MultiTapePTM.runConfigFrom, Turing.MultiTapeMachine.runConfigFrom,
      Turing.MultiTapeMachine.initialConfig, Turing.Cfg.init,
      Turing.MultiTapePTM.coinMachine, pmf_norm, PMF.map]
  refine ⟨?_, fun final hfinal => ?_⟩
  · rw [Turing.MultiTapePTM.runClosed_eq_map, ProbComp.eval_map]
    dsimp only [Turing.MultiTapePTM.runClosedConfigFrom]
    rw [hcfg, PMF.map_comp]
    rfl
  · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hcfg ▸ hfinal)
    rfl

/-- Compose two halting closed fair-coin machines `m₁` and `m₂` via buffered sequential
composition, tracking exact tape count `k₂ + k₁ + 2` and additive control-state cardinality
`Nat.card State₁ + Nat.card State₂ + ControlTime.compOverheadStates`. -/
theorem exists_comp_machine {first : α → ProbComp β} {second : β → ProbComp γ}
    {t₂ : β → ℕ} {t₂' : α → ℕ} {k₁ k₂ : ℕ} {State₁ State₂ : Type}
    [Finite State₁] [Finite State₂]
    (m₁ : Turing.MultiTapePTM k₁ Bool State₁) (m₂ : Turing.MultiTapePTM k₂ Bool State₂)
    (hm₁ : RealizesInTimeOn m₁ input middle t₁ first)
    (hm₂ : RealizesInTimeOn m₂ middle output t₂ second)
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ b ≤ t₂' a) :
    ∃ (State : Type) (_ : Finite State) (m : Turing.MultiTapePTM (k₂ + k₁ + 2) Bool State),
      Nat.card State ≤ Nat.card State₁ + Nat.card State₂ + ControlTime.compOverheadStates ∧
      RealizesInTimeOn m input output (fun a => 2 * t₁ a + t₂' a + 4)
        (fun a => do
          let b ← first a
          second b) := by
  have hcard : Nat.card (State₁ ⊕ ((MarkWorkState ⊕ RewindWorkState) ⊕ State₂)) ≤
      Nat.card State₁ + Nat.card State₂ + ControlTime.compOverheadStates := by
    simp only [Nat.card_sum, ControlTime.compOverheadStates]
    omega
  refine ⟨_, inferInstance, m₂.comp m₁ true, hcard, fun a => ?_⟩
  obtain ⟨hout₁, hhalt₁⟩ := hm₁ a
  have hhalt₂ : ∀ word ∈ (ProbComp.eval (m₁.runClosed (t₁ a) (input a))).support,
      ∀ final ∈ (ProbComp.eval
        (m₂.runClosedConfigFrom (t₂' a) (m₂.initialConfig word))).support,
        final.tapes.state = none := by
    intro word hword final hfinal
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hout₁ ▸ hword)
    rw [m₂.eval_runClosedConfigFrom_eq_of_halted _ (ht₂ a b hb) (hm₂ b).2] at hfinal
    exact (hm₂ b).2 final hfinal
  have hstep : 2 * t₁ a + t₂' a + 4 = t₁ a + (t₁ a + 4 + t₂' a) := by omega
  dsimp only
  rw [hstep]
  refine ⟨?_, Turing.MultiTapePTM.comp_halted m₁ m₂ true (input a) (t₁ a) (t₂' a) hhalt₁ hhalt₂⟩
  rw [Turing.MultiTapePTM.eval_comp m₁ m₂ true (input a) (t₁ a) (t₂' a) hhalt₁ hhalt₂]
  simp only [pmf_norm]
  rw [← hout₁, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  dsimp only [Function.comp_def]
  rw [m₂.eval_runClosed_eq_of_halted (middle b) (ht₂ a b hb) (hm₂ b).2]
  exact (hm₂ b).1

/-- Sequence two halting probabilistic realizations, charging `2 * t₁ a + t₂' a + 4` steps where
`t₂' a` upper-bounds `t₂` across supported intermediate outputs of `first a`. -/
theorem bind {first : α → ProbComp β} {second : β → ProbComp γ}
    {t₂ : β → ℕ} {t₂' : α → ℕ}
    (hfirst : ComputesInTimeOn input middle t₁ first)
    (hsecond : ComputesInTimeOn middle output t₂ second)
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ b ≤ t₂' a) :
    ComputesInTimeOn input output (fun a => 2 * t₁ a + t₂' a + 4)
      (fun a => do
        let b ← first a
        second b) := by
  obtain ⟨k₁, State₁, _, m₁, hm₁⟩ := hfirst
  obtain ⟨k₂, State₂, _, m₂, hm₂⟩ := hsecond
  obtain ⟨State, hfin, m, -, hm⟩ := exists_comp_machine m₁ m₂ hm₁ hm₂ ht₂
  exact ⟨k₂ + k₁ + 2, State, hfin, m, hm⟩

/-- A polynomially bounded halting schedule gives a uniform strict PPT certificate. -/
theorem isPPTOn (ht : PolyBounded (fun a => (input a).length) t)
    (h : ComputesInTimeOn input output t program) :
    IsPPTOn input output program := by
  obtain ⟨c, d, hle⟩ := ht.exists_le
  obtain ⟨_, _, _, machine, hmachine⟩ := h.mono hle
  exact IsPPTOn.of_halting_clock machine (polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩)
    (fun a => (hmachine a).1) (fun a => (hmachine a).2)

end ComputesInTimeOn

/-- A program returning its declared encoding has the same explicit-time halting certificates. -/
theorem computesInTimeOn_iff_encoded {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {t : α → ℕ} {program : α → ProbComp β} :
    ComputesInTimeOn input output t program ↔
      ComputesInTimeOn input encBits t (fun a => output <$> program a) := by
  simp only [ComputesInTimeOn, ProbComp.eval_map, coe_encBits, PMF.map_id]

end Cslib.Probability

/-- Lift a plain deterministic time-and-space computation to a fair-coin halting realization with
the exact same step bound `t`. -/
theorem Turing.MultiTapeTM.ComputableInTimeAndSpace.computesInTimeOn {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f input output t s) :
    Cslib.Probability.ComputesInTimeOn input output t (fun a => pure (f a)) := by
  obtain ⟨k, State, hfinite, tm, htm⟩ := h
  refine ⟨k, State, hfinite, Turing.MultiTapePTM.ofDeterministic tm, fun a => ?_⟩
  obtain ⟨⟨u, hu, hout⟩, htime, -⟩ := htm a
  have hhalt : (tm.runFrom (tm.initCfg (input a)) (t a)).state = none :=
    Turing.MultiTapeTM.runsInTime_iff_halted.mp htime
  have heq : tm.runFrom (tm.initCfg (input a)) u = tm.runFrom (tm.initCfg (input a)) (t a) :=
    (le_total u (t a)).elim (fun h => (tm.runFrom_eq_of_halt _ h hu).symm)
      (fun h => tm.runFrom_eq_of_halt _ h hhalt)
  refine ⟨by rw [Cslib.ProbComp.eval_pure, PMF.pure_map,
      Turing.MultiTapePTM.eval_runClosed_ofDeterministic, ← heq, hout], fun final hfinal => ?_⟩
  change final ∈ (Cslib.ProbComp.eval
    ((Turing.MultiTapePTM.ofDeterministic tm).runClosedConfigFrom (t a)
      ((Turing.MultiTapePTM.ofDeterministic tm).initialConfig (input a)))).support at hfinal
  rw [Turing.MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic,
    PMF.mem_support_pure_iff] at hfinal
  exact hfinal ▸ hhalt

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Deterministically prepare the input of an explicit-time halting probabilistic program. -/
theorem ComputesInTimeOn.preprocess {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tp : β → ℕ} {tf sf : α → ℕ} {program : β → ProbComp γ} {prepare : α → β}
    (hprogram : ComputesInTimeOn middle output tp program)
    (hprepare : ComputableInTimeAndSpace prepare input middle tf sf) :
    ComputesInTimeOn input output (fun a => 2 * tf a + tp (prepare a) + 4)
      (fun a => program (prepare a)) := by
  refine (hprepare.computesInTimeOn.bind hprogram ?_).congr fun a => by simp only [pmf_norm]
  intro a b hb
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
  rw [hb]

/-- Deterministically postprocess every sampled result of an explicit-time halting program. -/
theorem ComputesInTimeOn.map {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tp tf' : α → ℕ} {tf sf : β → ℕ} {program : α → ProbComp β} {f : β → γ}
    (hprogram : ComputesInTimeOn input middle tp program)
    (hf : ComputableInTimeAndSpace f middle output tf sf)
    (htf : ∀ a b, b ∈ (ProbComp.eval (program a)).support → tf b ≤ tf' a) :
    ComputesInTimeOn input output (fun a => 2 * tp a + tf' a + 4)
      (fun a => f <$> program a) := by
  simpa only [bind_pure_comp] using hprogram.bind hf.computesInTimeOn htf

/-- Postprocess with a deterministic length-indexed bound under a monotone step function, using
`hprogram.length_le` to bound the intermediate encoded word length by `tp a`. -/
theorem ComputesInTimeOn.map_ofLength {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tp : α → ℕ} {tf sf : ℕ → ℕ} {program : α → ProbComp β} {f : β → γ}
    (hprogram : ComputesInTimeOn input middle tp program)
    (hf : ComputableInTimeAndSpaceOfLength f middle output tf sf)
    (hmono : Monotone tf) :
    ComputesInTimeOn input output (fun a => 2 * tp a + tf (tp a) + 4)
      (fun a => f <$> program a) :=
  hprogram.map hf fun a _ hb => hmono (hprogram.length_le a hb)

private theorem tidy_poly_comb_le {tk sk : ℕ → ℕ} {ck dk ck_s dk_s c_tidy n : ℕ}
    (h1 : tk n ≤ ck * (n + 1) ^ dk) (h2 : sk n ≤ ck_s * (n + 1) ^ dk_s) :
    2 * tk n + 3 * sk n + c_tidy ≤
      (2 * ck + 3 * ck_s + c_tidy + 1) * (n + 1) ^ (max dk dk_s + 1) := by
  let P := (n + 1) ^ (max dk dk_s + 1)
  have hp1 : tk n ≤ ck * P := h1.trans (Nat.mul_le_mul_left ck
    (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left dk dk_s).trans (Nat.le_succ _))))
  have hp2 : sk n ≤ ck_s * P := h2.trans (Nat.mul_le_mul_left ck_s
    (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right dk dk_s).trans (Nat.le_succ _))))
  have hp3 : c_tidy ≤ c_tidy * P :=
    Nat.le_mul_of_pos_right c_tidy (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hsum : 2 * (ck * P) + 3 * (ck_s * P) + c_tidy * P ≤
      (2 * ck + 3 * ck_s + c_tidy + 1) * P :=
    (show 2 * (ck * P) + 3 * (ck_s * P) + c_tidy * P = (2 * ck + 3 * ck_s + c_tidy) * P by
      simp only [Nat.add_mul, Nat.mul_assoc]).trans_le (Nat.mul_le_mul_right P (Nat.le_succ _))
  change _ ≤ (2 * ck + 3 * ck_s + c_tidy + 1) * P
  omega

/-- Extract a fixed deterministic tidy prepender for `fun a => delimit (frame (keep₀ a))` that
composes with any halting closed machine `m₁` on `enc₀`-compatible inputs, charging constant work
tapes `k₀`, constant control states `s₀`, and polynomial steps `c₀ * (|input a| + 1) ^ d₀`. -/
theorem ComputesInTimeOn.exists_prepend_polyTime_machine {α₀ σ : Type} {enc₀ : α₀ ↪ List Bool}
    {frame : σ ↪ List Bool} {keep₀ : α₀ → σ}
    (hdel : ComputableInPolyTime (fun a => delimit (frame (keep₀ a))) enc₀ encBits) :
    ∃ k₀ s₀ c₀ d₀ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧
      ∀ {α β : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
        {f : α → α₀} (_hf : ∀ a, input a = enc₀ (f a))
        {prog : α → ProbComp β} {tp : α → ℕ} {k₁ : ℕ} {State₁ : Type} [Finite State₁]
        (m₁ : Turing.MultiTapePTM k₁ Bool State₁),
        RealizesInTimeOn m₁ input middle tp prog →
        ∃ (State : Type) (_ : Finite State)
          (m : Turing.MultiTapePTM (max k₀ k₁) Bool State),
          Nat.card State ≤ s₀ + Nat.card State₁ ∧
          RealizesInTimeOn m input (encProd frame middle)
            (fun a => c₀ * ((input a).length + 1) ^ d₀ + tp a)
            (fun a => (fun b => (keep₀ (f a), b)) <$> prog a) := by
  obtain ⟨tk, sk, htk, hsk, hkC⟩ := hdel.exists_bounds
  obtain ⟨ck, dk, htk_le⟩ := polynomiallyBounded_iff_le.mp htk
  obtain ⟨ck_s, dk_s, hsk_le⟩ := polynomiallyBounded_iff_le.mp hsk
  obtain ⟨c_tidy, k₀, State₀, _, prepare, hprepare⟩ := hkC.exists_computableTidilyInTimeAndSpace
  let c₀ := 2 * ck + 3 * ck_s + c_tidy + 1
  let d₀ := max dk dk_s + 1
  refine ⟨k₀, Nat.card State₀, c₀, d₀, Nat.le_add_left 1 _, Nat.le_add_left 1 _,
    fun {α} {β} {input} {middle} {f} hf {prog} {tp} {k₁} {State₁} _ m₁ hm₁ => ?_⟩
  let e₀ : Fin k₀ ↪ Fin (max k₀ k₁) := Fin.castLEEmb (le_max_left k₀ k₁)
  let e₁ : Fin k₁ ↪ Fin (max k₀ k₁) := Fin.castLEEmb (le_max_right k₀ k₁)
  let m₁' := m₁.extendTapes e₁
  refine ⟨State₀ ⊕ State₁, inferInstance,
    (Turing.MultiTapePTM.ofDeterministic (prepare.extendTapes e₀)).seq m₁',
    by rw [Nat.card_sum], fun a => ?_⟩
  have hprepRun : (prepare.extendTapes e₀).runFrom
      ((prepare.extendTapes e₀).initCfg (input a))
      (2 * tk (input a).length + 3 * sk (input a).length + c_tidy) =
      Turing.wordsCfg (input a) none (fun _ => []) (delimit (frame (keep₀ (f a)))) := by
    have ht := ((hprepare (f a)).extendTapes e₀).runFrom_initCfg_eq
    rw [encBits_apply] at ht
    simpa only [← hf a] using hf a ▸ ht
  have hprepRun' : (prepare.extendTapes e₀).runFrom
      ((prepare.extendTapes e₀).initCfg (input a)) (c₀ * ((input a).length + 1) ^ d₀) =
      Turing.wordsCfg (input a) none (fun _ => []) (delimit (frame (keep₀ (f a)))) := by
    rw [Turing.MultiTapeTM.runFrom_eq_of_halt _ _
      (tidy_poly_comb_le (htk_le _) (hsk_le _)) (congrArg Turing.Cfg.state hprepRun), hprepRun]
  have hhalt := Turing.MultiTapePTM.runClosedConfigFrom_extendTapes_halted m₁ e₁ (tp a) (input a)
    (hm₁ a).2
  refine ⟨?_, Turing.MultiTapePTM.seq_prependOutput_halted (prepare.extendTapes e₀) m₁'
    (input a) (delimit (frame (keep₀ (f a)))) _ (tp a) hprepRun' hhalt⟩
  rw [Turing.MultiTapePTM.eval_seq_prependOutput (prepare.extendTapes e₀) m₁' (input a)
    (delimit (frame (keep₀ (f a)))) _ (tp a) hprepRun' hhalt,
    Turing.MultiTapePTM.runClosed_extendTapes, ← (hm₁ a).1]
  simp only [pmf_norm, encProd_apply]

/-- Postprocess `prog` with a deterministic poly-time function `post` that also receives a framed
input projection `keep a`, exposing an explicit polynomial step-bound transformation depending only
on `keep` and `post`. -/
theorem ComputesInTimeOn.exists_polyOverhead_map_with {α β γ σ : Type}
    {input : α ↪ List Bool} {frame : σ ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {keep : α → σ} {post : σ × β → γ}
    (hkeep : ComputableInPolyTime (fun a => delimit (frame (keep a))) input encBits)
    (hpost : ComputableInPolyTime post (encProd frame middle) output) :
    ∃ c₀ d₀ c₁ d₁ : ℕ, ∀ (tp : α → ℕ) (prog : α → ProbComp β),
      ComputesInTimeOn input middle tp prog →
      ComputesInTimeOn input output
        (fun a => 2 * (c₀ * ((input a).length + 1) ^ d₀ + tp a) +
          c₁ * (c₀ * ((input a).length + 1) ^ d₀ + tp a + 1) ^ d₁ + 4)
        (fun a => (fun b => post (keep a, b)) <$> prog a) := by
  obtain ⟨k₀, _, c₀, d₀, -, -, hprep⟩ := exists_prepend_polyTime_machine hkeep
  obtain ⟨tp_f, sp_f, htp_f, _, kp, Statep, hfp, tmp, htmp⟩ := hpost.exists_bounds
  obtain ⟨c_f, d_f, htp_le⟩ := polynomiallyBounded_iff_le.mp htp_f
  have hpost_mono : ComputableInTimeAndSpaceOfLength post (encProd frame middle) output
      (fun L => c_f * (L + 1) ^ d_f) sp_f :=
    ⟨kp, Statep, hfp, tmp, fun b => ⟨(htmp b).1, (htmp b).2.1.mono (htp_le _), (htmp b).2.2⟩⟩
  refine ⟨c₀, d₀, c_f, d_f, fun tp prog ⟨k₁, State₁, _, machine, hmachine⟩ => ?_⟩
  obtain ⟨State, hfin, m, -, hm⟩ := hprep (f := id) (fun _ => rfl) machine hmachine
  have hpair : ComputesInTimeOn input (encProd frame middle)
      (fun a => c₀ * ((input a).length + 1) ^ d₀ + tp a)
      (fun a => (fun b => (keep a, b)) <$> prog a) := ⟨max k₀ k₁, State, hfin, m, hm⟩
  refine (hpair.map_ofLength hpost_mono fun _ _ hab =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) _)).congr fun a => ?_
  simp only [Functor.map_map]

/-- Prepend a constant encoded prefix `v : α` before the input `b : β` in linear time in
`(encA v).length + (encB b).length`. -/
theorem ComputesInTimeOn.prependConst {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (v : α) :
    ComputesInTimeOn encB (encProd encA encB)
      (fun b => 2 * (2 * (encA v).length + 3) + 2 + (2 * (encB b).length + 4))
      (fun b => pure (v, b)) := by
  let pre := delimit (encA v)
  let idBits := Function.Embedding.refl (List Bool)
  obtain ⟨State₀, _, tm₀, htm₀⟩ :=
    (computableInTimeAndSpace_almostConstTime (encIn := idBits) (encOut := idBits)
      (fun _ : List Bool => pre) ∅ pre (fun _ _ => rfl)).exists_no_work_tapes
  have hconst_len : almostConstTime idBits idBits (fun _ : List Bool => pre) ∅ pre =
      pre.length + 2 := by
    simp only [almostConstTime, Finset.sup_empty, bot_eq_zero]
    omega
  let prepare := tm₀.seq (rewindInput Bool)
  let pTime := 2 * (pre.length + 2) + 2
  have hprep_run (inp : List Bool) :
      prepare.runFrom (prepare.initCfg inp) pTime = Turing.wordsCfg inp none (fun _ => []) pre := by
    simpa only [prepare, pTime, hconst_len, idBits, Function.Embedding.coe_refl, id_eq] using
      (htm₀ inp).computesTidily_seq_rewindInput.runFrom_initCfg_eq
  let copyM : Turing.MultiTapePTM 0 Bool _ := Turing.MultiTapePTM.ofDeterministic (tidyCopy Bool)
  refine ⟨0, _, inferInstance, (Turing.MultiTapePTM.ofDeterministic prepare).seq copyM, fun b => ?_⟩
  have hcopy : ∀ final ∈ (ProbComp.eval
      (copyM.runClosedConfigFrom (2 * (encB b).length + 4) (copyM.initialConfig (encB b)))).support,
      final.tapes.state = none := by
    intro final hfinal
    rw [Turing.MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic,
      PMF.mem_support_pure_iff] at hfinal
    exact hfinal ▸ (computesTidily_tidyCopy (encB b)).runFrom_initCfg.1
  dsimp only
  rw [show 2 * (2 * (encA v).length + 3) + 2 + (2 * (encB b).length + 4) =
      pTime + (2 * (encB b).length + 4) by simp only [pTime, pre, length_delimit]]
  refine ⟨?_, Turing.MultiTapePTM.seq_prependOutput_halted prepare copyM (encB b) pre pTime _
    (hprep_run (encB b)) hcopy⟩
  rw [Turing.MultiTapePTM.eval_seq_prependOutput prepare copyM (encB b) pre pTime _
      (hprep_run (encB b)) hcopy,
    Turing.MultiTapePTM.eval_runClosed_ofDeterministic,
    (computesTidily_tidyCopy (encB b)).runFrom_initCfg.2]
  simp only [pmf_norm, encProd_apply]
  rfl

/-- **Uniform strict PPT is equivalent to halting realization under a polynomially bounded step
schedule.** The forward direction extracts the halting machine and polynomial clock directly via
`IsPPTOn.exists_halting_polyClock`; the backward direction pads the halting schedule via
`ComputesInTimeOn.mono`. -/
theorem isPPTOn_iff_exists_polyBounded_computesInTimeOn {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → ProbComp β} :
    IsPPTOn input output program ↔
      ∃ t, PolyBounded (fun a => (input a).length) t ∧
        ComputesInTimeOn input output t program := by
  constructor
  · intro h
    obtain ⟨k, State, hfinite, machine, c, d, hrun⟩ := h.exists_halting_polyClock
    exact ⟨fun a => c * ((input a).length + 1) ^ d,
      PolyBounded.of_forall_le c d (fun _ => le_rfl),
      k, State, hfinite, machine, hrun⟩
  · rintro ⟨_, ht, hcomp⟩
    exact hcomp.isPPTOn ht

private theorem length_encProd_unary_bits (p : ℕ × List Bool) :
    (encProd encUnary encBits p).length = 2 * p.1 + 1 + p.2.length := by
  rw [encProd_apply, List.length_append, length_delimit, encUnary_apply, List.length_replicate,
    encBits_apply]

/-- Convert a parameterized schedule polynomially bounded in `n + m` into a `PolyBounded` schedule
in `(encProd encUnary encBits p).length`. -/
theorem polyBounded_of_param_schedule {t : ℕ → ℕ → ℕ}
    (ht : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t)) :
    PolyBounded (fun p : ℕ × List Bool => (encProd encUnary encBits p).length)
      (fun p => t p.1 p.2.length) := by
  obtain ⟨c, d, hle⟩ := ht.exists_le
  refine PolyBounded.of_forall_le c d fun p => (hle (p.1, p.2.length)).trans ?_
  have := length_encProd_unary_bits p
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-- Coarsen a `PolyBounded` schedule on `encProd encUnary encBits` into a schedule `t : ℕ → ℕ → ℕ`
polynomially bounded in `n + m` that dominates the original schedule pointwise. -/
theorem exists_param_schedule_of_polyBounded {t₀ : ℕ × List Bool → ℕ}
    (ht₀ : PolyBounded (fun p => (encProd encUnary encBits p).length) t₀) :
    ∃ t : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
      ∀ input : ℕ × List Bool, t₀ input ≤ t input.1 input.2.length := by
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  refine ⟨fun n m => c * 2 ^ d * (n + m + 1) ^ d,
    PolyBounded.of_forall_le (c * 2 ^ d) d (fun _ => le_rfl), fun input => (hle input).trans ?_⟩
  have := length_encProd_unary_bits input
  calc c * ((encProd encUnary encBits input).length + 1) ^ d
      ≤ c * (2 * (input.1 + input.2.length + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    _ = c * 2 ^ d * (input.1 + input.2.length + 1) ^ d := by
        rw [Nat.mul_pow, ← Nat.mul_assoc]

namespace ComputesInTime

variable {β : Type} {output : β ↪ List Bool} {t t₁ t₂ : ℕ → ℕ → ℕ}
  {program program' : ℕ → List Bool → ProbComp β}

/-- Expose the underlying `ComputesInTimeOn` certificate on `encProd encUnary encBits`. -/
theorem on (h : ComputesInTime output t program) :
    ComputesInTimeOn (encProd encUnary encBits) output
      (fun input => t input.1 input.2.length) (fun input => program input.1 input.2) := h

/-- Enlarging a parameterized step schedule preserves halting realization unconditionally. -/
theorem mono (h : ComputesInTime output t₁ program) (hle : ∀ n m, t₁ n m ≤ t₂ n m) :
    ComputesInTime output t₂ program :=
  h.on.mono fun input => hle input.1 input.2.length

/-- Distributional equality preserves parameterized halting realization. -/
theorem congr (h : ComputesInTime output t program)
    (heq : ∀ n aux, ProbComp.eval (program n aux) = ProbComp.eval (program' n aux)) :
    ComputesInTime output t program' :=
  h.on.congr fun input => heq input.1 input.2

/-- Every supported encoded output on `(n, aux)` has length at most `t n aux.length`. -/
theorem length_le (h : ComputesInTime output t program) (n : ℕ) (aux : List Bool) {result : β}
    (hresult : result ∈ (ProbComp.eval (program n aux)).support) :
    (output result).length ≤ t n aux.length :=
  h.on.length_le (n, aux) hresult

/-- A polynomially bounded parameterized halting schedule gives `IsPPT`. -/
theorem isPPT (ht : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t))
    (h : ComputesInTime output t program) :
    IsPPT output program :=
  IsPPTOn.isPPT (h.on.isPPTOn (polyBounded_of_param_schedule ht))

end ComputesInTime

/-- **Parameterized uniform strict PPT is equivalent to `ComputesInTime` under a polynomially
bounded schedule in `n + aux.length`.** -/
theorem isPPT_iff_exists_polyBounded_computesInTime {β : Type}
    {output : β ↪ List Bool} {program : ℕ → List Bool → ProbComp β} :
    IsPPT output program ↔
      ∃ t : ℕ → ℕ → ℕ,
        PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
        ComputesInTime output t program :=
  ⟨fun h =>
    let ⟨_, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h.on
    let ⟨t, ht, hle⟩ := exists_param_schedule_of_polyBounded ht₀
    ⟨t, ht, hcomp.mono hle⟩,
   fun ⟨_, ht, hcomp⟩ => hcomp.isPPT ht⟩

end Cslib.Probability
