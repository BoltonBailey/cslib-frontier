/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PolynomialClock
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial finite-control budgets and clocked word-factoring lifts

This module connects length-indexed `Cslib.Probability.PolyControlBudget` records to
`Cslib.Probability.ControlTime.ControlProfile` and provides explicit budget lifts: closed-form
budgets for `ControlTime.samplePrepareControlProfile` and `ControlTime.wrapControlProfile`, and
clocked word-level factoring (`exists_withinControlProfile_factor_bool`) that is closed-form in
`(b.tapes, b.states)` up to the `(b.coeff, b.degree)`-indexed `Classical.choose` terms
`clockPrepareTapes`, `clockPrepareStates`, `clockPrepareCoeff`, and `clockPrepareDegree`.

## Main definitions

* `Cslib.Probability.ControlTime.polyControlBudgetToProfile`: coerce a `PolyControlBudget` into a
  `ControlProfile` with schedule `PolyControlBudget.eval`.
* `Cslib.Probability.ControlTime.samplePreparePolyControlBudget`: closed-form `PolyControlBudget`
  dominating `samplePrepareControlProfile kGlue sGlue c d`.
* `Cslib.Probability.ControlTime.wrapPolyControlBudget`: closed-form `PolyControlBudget` dominating
  `wrapControlProfile kGlue sGlue c d`.
* `Cslib.Probability.ControlTime.clockPrepareTapes`,
  `Cslib.Probability.ControlTime.clockPrepareStates`,
  `Cslib.Probability.ControlTime.clockPrepareCoeff`,
  `Cslib.Probability.ControlTime.clockPrepareDegree`,
  `Cslib.Probability.ControlTime.factorBoolClockBudget`: finite-control clock overhead isolated to
  `(b.coeff, b.degree)` and linear `(b.tapes, 2 * b.states)` dependence.

## Main results

* `Cslib.Probability.ControlTime.samplePrepareControlProfile_le_polyControlBudget`
* `Cslib.Probability.ControlTime.wrapControlProfile_le_polyControlBudget`
* `Cslib.Probability.ControlTime.exists_withinControlProfile_factor_bool`
-/

public section

namespace Cslib.Probability.ControlTime

open Cslib Turing Turing.MultiTapeTM MultiTapeMachine

/-- Convert a `PolyControlBudget` into a `ControlProfile` whose step bound is
`PolyControlBudget.eval`. -/
@[expose] def polyControlBudgetToProfile (b : PolyControlBudget) :
    ControlProfile :=
  ⟨b.tapes, b.states, b.eval⟩

private theorem const_le_gluePoly (c d m : ℕ) : c ≤ gluePoly c d m :=
  Nat.le_mul_of_pos_right c (Nat.one_le_pow d _ (Nat.succ_pos m))

private theorem gluePoly_comp_le {f : ℕ → ℕ} {C D : ℕ} (hf : ∀ m, f m ≤ gluePoly C D m)
    (c d m : ℕ) : gluePoly c d (f m) ≤ gluePoly (c * (C + 1) ^ d) (D * d) m := by
  have h1 : f m + 1 ≤ (C + 1) * (m + 1) ^ D := by
    have hfm := hf m
    have hpos : 1 ≤ (m + 1) ^ D := Nat.one_le_pow D _ (Nat.succ_pos m)
    dsimp only [gluePoly] at hfm
    rw [Nat.add_one_mul]
    omega
  calc gluePoly c d (f m) ≤ c * ((C + 1) * (m + 1) ^ D) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 d)
    _ = gluePoly (c * (C + 1) ^ d) (D * d) m := by
        dsimp only [gluePoly]
        rw [mul_pow, ← pow_mul, mul_assoc]

private theorem add_gluePoly_le {c₁ d₁ c₂ d₂ : ℕ} {C D : ℕ} (hC : c₁ + c₂ ≤ C)
    (hd₁ : d₁ ≤ D) (hd₂ : d₂ ≤ D) (m : ℕ) :
    gluePoly c₁ d₁ m + gluePoly c₂ d₂ m ≤ gluePoly C D m :=
  (Nat.add_le_add (gluePoly_mono le_rfl hd₁ le_rfl) (gluePoly_mono le_rfl hd₂ le_rfl)).trans
    ((Nat.add_mul ..).symm ▸ gluePoly_mono hC le_rfl le_rfl)

private theorem stepEnvelope_gluePoly_comp_le {f g : ℕ → ℕ} {Cf Df Cg Dg : ℕ}
    (hf : ∀ k, f k ≤ gluePoly Cf Df k) (hg : ∀ k, g k ≤ gluePoly Cg Dg k) (m : ℕ) :
    stepEnvelope f (g m) ≤ gluePoly (Cf * (Cg + 1) ^ Df) (Dg * Df) m :=
  (stepEnvelope_le fun k hk => (hf k).trans (gluePoly_mono_right Cf Df hk)).trans
    (gluePoly_comp_le hg Cf Df m)

private theorem linear_step_gluePoly_le {a₁ a₂ c₁ d₁ c₂ d₂ k : ℕ} (u v : ℕ) (m : ℕ)
    (hu : u ≤ gluePoly c₁ d₁ m) (hv : v ≤ gluePoly c₂ d₂ m) :
    a₁ * u + a₂ * v + k ≤ gluePoly (a₁ * c₁ + a₂ * c₂ + k) (d₁ + d₂) m := by
  have h1 : a₁ * u ≤ gluePoly (a₁ * c₁) (d₁ + d₂) m :=
    (Nat.mul_le_mul_left a₁ hu).trans
      ((Nat.mul_assoc a₁ c₁ _).symm.trans_le (gluePoly_mono le_rfl (Nat.le_add_right ..) le_rfl))
  have h2 : a₂ * v ≤ gluePoly (a₂ * c₂) (d₁ + d₂) m :=
    (Nat.mul_le_mul_left a₂ hv).trans
      ((Nat.mul_assoc a₂ c₂ _).symm.trans_le (gluePoly_mono le_rfl (Nat.le_add_left ..) le_rfl))
  exact (Nat.add_le_add ((Nat.add_le_add h1 h2).trans (add_gluePoly_le le_rfl le_rfl le_rfl m))
    (const_le_gluePoly k (d₁ + d₂) m)).trans (add_gluePoly_le le_rfl le_rfl le_rfl m)

/-- Closed-form `PolyControlBudget` dominating `samplePrepareControlProfile kGlue sGlue c d`. -/
@[expose] def samplePreparePolyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) : PolyControlBudget :=
  ⟨b.tapes + kGlue, b.states + sGlue,
    4 * c + 2 * (c * (2 * c + 1) ^ d) + b.coeff * (c * (2 * c + 1) ^ d + 1) ^ b.degree + 8,
    d + d * d + d * d * b.degree⟩

/-- Explicit polynomial domination of `samplePrepareControlProfile` by
`samplePreparePolyControlBudget`. -/
theorem samplePrepareControlProfile_le_polyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) (m : ℕ) :
    (samplePrepareControlProfile kGlue sGlue c d
      (polyControlBudgetToProfile b)).profile m ≤
      (polyControlBudgetToProfile
        (samplePreparePolyControlBudget kGlue sGlue c d b)).profile m := by
  let u k := 2 * gluePoly c d k
  have hu k : u k ≤ gluePoly (2 * c) d k := (Nat.mul_assoc 2 c _).symm.le
  have hcu := gluePoly_comp_le hu c d
  have h12 : 2 * u m + 2 * gluePoly c d (u m) ≤
      gluePoly (4 * c + 2 * (c * (2 * c + 1) ^ d)) (d + d * d) m := by
    simpa only [Nat.add_zero, show 2 * (2 * c) = 4 * c by omega] using
      linear_step_gluePoly_le (a₁ := 2) (a₂ := 2) (k := 0) (u m) (gluePoly c d (u m)) m
        (hu m) (hcu m)
  have h123 := linear_step_gluePoly_le (a₁ := 1) (a₂ := 1) (k := 8)
    (2 * u m + 2 * gluePoly c d (u m)) (stepEnvelope b.eval (gluePoly c d (u m))) m
    h12 (stepEnvelope_gluePoly_comp_le (fun _ => le_rfl) hcu m)
  simp only [Nat.one_mul] at h123
  simp only [samplePrepareControlProfile, polyControlBudgetToProfile,
    samplePreparePolyControlBudget, samplePrepareSteps, seqTime, prepareSteps,
    PolyControlBudget.eval]
  change 2 * u m + (2 * gluePoly c d (u m) + stepEnvelope b.eval (gluePoly c d (u m)) + 4) + 4 ≤
    gluePoly _ _ m
  omega

/-- Closed-form `PolyControlBudget` dominating `wrapControlProfile kGlue sGlue c d`. -/
@[expose] def wrapPolyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) : PolyControlBudget :=
  let pC := 2 * c + (c + b.coeff) * (c + 1) ^ max d b.degree + 4
  let pD := d + d * max d b.degree
  ⟨b.tapes + kGlue, b.states + sGlue, 2 * pC + c * (pC + 1) ^ d + 4, pD + pD * d⟩

/-- Explicit polynomial domination of `wrapControlProfile` by `wrapPolyControlBudget`. -/
theorem wrapControlProfile_le_polyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) (m : ℕ) :
    (wrapControlProfile kGlue sGlue c d (polyControlBudgetToProfile b)).profile m ≤
      (polyControlBudgetToProfile (wrapPolyControlBudget kGlue sGlue c d b)).profile m := by
  let g k := gluePoly c d k + b.eval k
  have hg k : g k ≤ gluePoly (c + b.coeff) (max d b.degree) k :=
    add_gluePoly_le le_rfl (le_max_left _ _) (le_max_right _ _) k
  let pC := 2 * c + (c + b.coeff) * (c + 1) ^ max d b.degree + 4
  let pD := d + d * max d b.degree
  have hprep k : prepareSteps c d g k ≤ gluePoly pC pD k := by
    simpa only [prepareSteps, Nat.one_mul] using
      linear_step_gluePoly_le (a₁ := 2) (a₂ := 1) (k := 4)
        (gluePoly c d k) (stepEnvelope g (gluePoly c d k)) k
        le_rfl (stepEnvelope_gluePoly_comp_le hg (fun _ => le_rfl) k)
  simpa only [wrapControlProfile, polyControlBudgetToProfile, wrapPolyControlBudget,
    wrapSteps, seqTime, Nat.one_mul, g, pC, pD, gluePoly, PolyControlBudget.eval] using
    linear_step_gluePoly_le (a₁ := 2) (a₂ := 1) (k := 4)
      (prepareSteps c d g m) (gluePoly c d (prepareSteps c d g m)) m
      (hprep m) (gluePoly_comp_le hprep c d m)

/-- Extra tape overhead of `PolynomialClock.exists_prepare c d`, depending solely on `(c, d)`. -/
noncomputable def clockPrepareTapes (c d : ℕ) : ℕ :=
  (MultiTapeTM.PolynomialClock.exists_prepare c d).choose + 1

/-- Extra control-state overhead of `PolynomialClock.exists_prepare c d`, depending solely on
`(c, d)`. -/
noncomputable def clockPrepareStates (c d : ℕ) : ℕ :=
  @Nat.card (MultiTapeTM.PolynomialClock.exists_prepare c d).choose_spec.choose + 2

/-- Halting-clock step coefficient for `PolynomialClock.exists_prepare c d`, depending solely on
`(c, d)`. -/
noncomputable def clockPrepareCoeff (c d : ℕ) : ℕ :=
  let h := MultiTapeTM.PolynomialClock.exists_prepare c d
  h.choose_spec.choose_spec.choose_spec.choose_spec.choose + 2 * c + 1

/-- Halting-clock step degree for `PolynomialClock.exists_prepare c d`, depending solely on
`(c, d)`. -/
noncomputable def clockPrepareDegree (c d : ℕ) : ℕ :=
  let h := MultiTapeTM.PolynomialClock.exists_prepare c d
  max h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose d

/-- Clock-wrapped `PolyControlBudget` for factoring a Boolean `WithinControlProfile` onto words,
with linear `(b.tapes, 2 * b.states)` dependence and clock preparation isolated to
`(b.coeff, b.degree)`. -/
@[expose] noncomputable def factorBoolClockBudget (b : PolyControlBudget) : PolyControlBudget :=
  ⟨b.tapes + clockPrepareTapes b.coeff b.degree,
    2 * b.states + clockPrepareStates b.coeff b.degree,
    clockPrepareCoeff b.coeff b.degree, clockPrepareDegree b.coeff b.degree⟩

private theorem compiledClockMachine_eq_halting {k r : ℕ} {State PrepareState : Type}
    (machine : MultiTapePTM k Bool State) (prepare : MultiTapeTM (r + 1) Bool PrepareState)
    (cp dp cb db ch dh : ℕ)
    (hprep : ∀ w : List Bool,
      prepare.runFrom (prepare.initCfg w) (cp * (w.length + 1) ^ dp) =
        Turing.wordsCfg w none
          (Function.update (fun _ => []) (Fin.last r)
            (MultiTapeTM.PolynomialClock.budget cb db w)) [])
    (hle : ∀ w : List Bool,
      cp * (w.length + 1) ^ dp + (2 * (cb * (w.length + 1) ^ db) + 1) ≤
        ch * (w.length + 1) ^ dh)
    (w : List Bool) :
    ((MultiTapePTM.PolynomialClock.compile machine prepare).runClosed
        (ch * (w.length + 1) ^ dh) w).eval =
      (machine.runClosed (cb * (w.length + 1) ^ db) w).eval ∧
    ∀ final ∈ (ProbComp.eval
        ((MultiTapePTM.PolynomialClock.compile machine prepare).runClosedConfigFrom
          (ch * (w.length + 1) ^ dh)
          (MultiTapeMachine.initialConfig
            (MultiTapePTM.PolynomialClock.compile machine prepare) w))).support,
      final.tapes.state = none := by
  have hrun := MultiTapePTM.PolynomialClock.run_interpret_compile machine prepare
    (ProbComp.uniform Bool) (fun oracle => oracle.elim)
    (fun q s => (·, s) <$> ProbComp.unifOracle q)
    (PMF.uniformOfFintype Bool) (fun s => by
      have hu := ProbComp.eval_uniform Bool
      simp only [ProbComp.eval, OracleComp.evalWith_eq_interpret] at hu
      rw [OracleComp.run_interpret_stateless, PMF.monad_map_eq_map, hu])
    w (cb * (w.length + 1) ^ db) (cp * (w.length + 1) ^ dp)
    (ch * (w.length + 1) ^ dh - (cp * (w.length + 1) ^ dp + (2 * (cb * (w.length + 1) ^ db) + 1)))
    () (hprep w)
  rw [← Nat.add_assoc, Nat.add_sub_cancel' (hle w)] at hrun
  refine ⟨by
    have hout := congrArg (PMF.map fun res => res.1.tapes.output) hrun
    rw [OracleComp.run_interpret_stateless, OracleComp.run_interpret_stateless] at hout
    simp only [pmf_norm] at hout
    simpa only [MultiTapePTM.runClosed, MultiTapePTM.run, MultiTapePTM.runFrom,
      ProbComp.eval, OracleComp.evalWith_eq_interpret, OracleComp.interpret_map,
      MultiTapePTM.PolynomialClock.finish, MultiTapeMachine.Sequential.right,
      Turing.Cfg.mapState, MultiTapeMachine.AuxiliaryTape.stopped_output,
      MultiTapeMachine.Config.embed, embed, PMF.monad_map_eq_map] using hout,
    fun final hfinal => ?_⟩
  rw [MultiTapePTM.runClosedConfigFrom, ProbComp.eval, OracleComp.evalWith_eq_interpret] at hfinal
  have hmem := (PMF.mem_support_map_iff (fun a => (a, ())) _ (final, ())).mpr ⟨final, hfinal, rfl⟩
  rw [← PMF.monad_map_eq_map, ← OracleComp.run_interpret_stateless, hrun] at hmem
  supp_cases hmem
  rfl

/-- Factor a Boolean `WithinControlProfile` onto target words `toWords : α → γ` with fixed
`(n, b, program)`-independent wrapping overheads `(kGlue, sGlue, cGlue, dGlue)` and
`factorBoolClockBudget b`. -/
theorem exists_withinControlProfile_factor_bool {α γ : Type} {input : α ↪ List Bool}
    {words : γ ↪ List Bool} (toWords : α → γ) (hinput : ∀ a, input a = words (toWords a)) :
    ∃ kGlue sGlue cGlue dGlue : ℕ, 1 ≤ cGlue ∧ 1 ≤ dGlue ∧
      ∀ n (b : PolyControlBudget) (program : α → ProbComp Bool),
        WithinControlProfile input encBool n (polyControlBudgetToProfile b) program →
        ∃ W : γ → ProbComp Bool, (∀ a, program a = W (toWords a)) ∧
          WithinControlProfile words encBool n
            (polyControlBudgetToProfile
              (wrapPolyControlBudget kGlue sGlue cGlue dGlue (factorBoolClockBudget b))) W := by
  obtain ⟨kGlue, sGlue, cGlue, dGlue, hcG, hdG, hwrap⟩ := exists_withinControlProfile_wrap
    (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := words)))
    (ComputableInPolyTime.beq (.snd encBits encBits) (.const [true]))
  refine ⟨kGlue, sGlue, cGlue, dGlue, hcG, hdG,
    fun n b program ⟨k, State, _, machine, hk, hst, hm⟩ => ?_⟩
  let hspec := MultiTapeTM.PolynomialClock.exists_prepare b.coeff b.degree
  let r := hspec.choose
  let PrepareState := hspec.choose_spec.choose
  let _ : Finite PrepareState := hspec.choose_spec.choose_spec.choose
  let prepare := hspec.choose_spec.choose_spec.choose_spec.choose
  let cp := hspec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let dp := hspec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hbound : ∀ w : List Bool,
      cp * (w.length + 1) ^ dp + (2 * (b.coeff * (w.length + 1) ^ b.degree) + 1) ≤
        clockPrepareCoeff b.coeff b.degree *
          (w.length + 1) ^ clockPrepareDegree b.coeff b.degree := fun w => by
    have h2 : 2 * gluePoly b.coeff b.degree w.length + 1 ≤
        gluePoly (2 * b.coeff + 1) b.degree w.length :=
      (Nat.add_le_add_right (Nat.mul_assoc 2 b.coeff _).symm.le 1).trans
        ((Nat.add_le_add_left (const_le_gluePoly 1 b.degree w.length) _).trans_eq
          (Nat.add_mul ..).symm)
    exact (Nat.add_le_add_left h2 _).trans
      (add_gluePoly_le (C := clockPrepareCoeff b.coeff b.degree)
        (D := clockPrepareDegree b.coeff b.degree)
        (Nat.add_assoc ..).ge (le_max_left _ _) (le_max_right _ _) w.length)
  let target := MultiTapePTM.PolynomialClock.compile machine prepare
  let ext₀ : List Bool → ProbComp (List Bool) := fun w =>
    target.runClosed (clockPrepareCoeff b.coeff b.degree *
      (w.length + 1) ^ clockPrepareDegree b.coeff b.degree) w
  have heq := compiledClockMachine_eq_halting machine prepare cp dp b.coeff b.degree
    (clockPrepareCoeff b.coeff b.degree) (clockPrepareDegree b.coeff b.degree)
    hspec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec hbound
  have hcards : Nat.card (PrepareState ⊕ Clock.Control State) ≤
      2 * b.states + clockPrepareStates b.coeff b.degree := by
    let _ : Fintype State := Fintype.ofFinite State
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card (α := Option State), Fintype.card_option, ← Nat.card_eq_fintype_card]
    dsimp only [polyControlBudgetToProfile] at hst
    change Nat.card hspec.choose_spec.choose + 2 * (Nat.card State + 1) ≤
      2 * b.states + clockPrepareStates b.coeff b.degree
    dsimp only [clockPrepareStates]
    omega
  have hext₀ : WithinControlProfile encBits encBits n
      (polyControlBudgetToProfile (factorBoolClockBudget b)) ext₀ :=
    ⟨k + r + 1, _, inferInstance, target, by
      dsimp only [polyControlBudgetToProfile] at hk
      change k + hspec.choose + 1 ≤ b.tapes + clockPrepareTapes b.coeff b.degree
      dsimp only [clockPrepareTapes]
      omega, hcards, fun w => ⟨by
        simp only [show (⇑encBits : List Bool → List Bool) = id from rfl, PMF.map_id]
        rfl, (heq w).2⟩⟩
  let ext₁ : γ → ProbComp Bool := fun g => (fun bs => bs == [true]) <$> ext₀ (words g)
  let W : γ → ProbComp Bool := Function.extend toWords program ext₁
  have hinj : Function.Injective toWords := fun a a' h =>
    input.injective (by rw [hinput a, hinput a', h])
  refine ⟨W, fun a => (Function.Injective.extend_apply hinj program ext₁ a).symm,
    ((hwrap n (polyControlBudgetToProfile (factorBoolClockBudget b)) ext₀ hext₀).mono
      le_rfl le_rfl
      fun g => wrapControlProfile_le_polyControlBudget kGlue sGlue cGlue dGlue
        (factorBoolClockBudget b) (words g).length).congr fun g => ?_⟩
  by_cases hg : ∃ a, toWords a = g
  · obtain ⟨a, rfl⟩ := hg
    have hma := (hm a).1
    dsimp only [polyControlBudgetToProfile, PolyControlBudget.eval] at hma
    simp only [W, Function.Injective.extend_apply hinj program ext₁ a, ext₁, ext₀, target,
      ProbComp.eval_map, ← hinput a, (heq (input a)).1, ← hma, PMF.map_comp,
      show ((fun bs : List Bool => bs == [true]) ∘ ⇑encBool) = id from
        funext fun x => by cases x <;> rfl,
      PMF.map_id]
  · exact (congrArg ProbComp.eval (Function.extend_apply' program ext₁ g hg)).symm

end Cslib.Probability.ControlTime
