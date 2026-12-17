/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PolynomialClock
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
@[expose] def polyControlBudgetToProfile (b : PolyControlBudget) : ControlProfile where
  tapes := b.tapes
  states := b.states
  profile := b.eval

private theorem gluePoly_comp_le {f : ℕ → ℕ} {C D : ℕ} (hf : ∀ m, f m ≤ gluePoly C D m)
    (c d m : ℕ) :
    gluePoly c d (f m) ≤ gluePoly (c * (C + 1) ^ d) (D * d) m := by
  have h1 : f m + 1 ≤ (C + 1) * (m + 1) ^ D := by
    have hfm := hf m
    have hpos : 1 ≤ (m + 1) ^ D := Nat.one_le_pow D _ (Nat.succ_pos m)
    dsimp only [gluePoly] at hfm
    calc
      f m + 1 ≤ C * (m + 1) ^ D + 1 := Nat.add_le_add_right hfm 1
      _ ≤ C * (m + 1) ^ D + (m + 1) ^ D := Nat.add_le_add_left hpos _
      _ = (C + 1) * (m + 1) ^ D := (Nat.add_one_mul C _).symm
  calc
    gluePoly c d (f m) = c * (f m + 1) ^ d := rfl
    _ ≤ c * ((C + 1) * (m + 1) ^ D) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 d)
    _ = gluePoly (c * (C + 1) ^ d) (D * d) m := by
      dsimp only [gluePoly]
      rw [mul_pow, ← pow_mul, mul_assoc]

private theorem add_gluePoly_le {c₁ d₁ c₂ d₂ : ℕ} {C D : ℕ} (hC : c₁ + c₂ ≤ C)
    (hd₁ : d₁ ≤ D) (hd₂ : d₂ ≤ D) (m : ℕ) :
    gluePoly c₁ d₁ m + gluePoly c₂ d₂ m ≤ gluePoly C D m := by
  have h1 : gluePoly c₁ d₁ m ≤ gluePoly c₁ D m := gluePoly_mono le_rfl hd₁ le_rfl
  have h2 : gluePoly c₂ d₂ m ≤ gluePoly c₂ D m := gluePoly_mono le_rfl hd₂ le_rfl
  have h3 : gluePoly c₁ D m + gluePoly c₂ D m = (c₁ + c₂) * (m + 1) ^ D := by
    dsimp only [gluePoly]
    rw [add_mul]
  exact (Nat.add_le_add h1 h2).trans
    (h3 ▸ gluePoly_mono (c' := C) (d' := D) (m' := m) hC le_rfl le_rfl)

/-- Closed-form `PolyControlBudget` dominating `samplePrepareControlProfile kGlue sGlue c d`. -/
@[expose] def samplePreparePolyControlBudget (kGlue sGlue c d : ℕ) (b : PolyControlBudget) :
    PolyControlBudget where
  tapes := b.tapes + kGlue
  states := b.states + sGlue
  coeff := 4 * c + 2 * (c * (2 * c + 1) ^ d) +
    b.coeff * (c * (2 * c + 1) ^ d + 1) ^ b.degree + 8
  degree := d + d * d + d * d * b.degree

/-- Explicit polynomial domination of `samplePrepareControlProfile` by
`samplePreparePolyControlBudget`. -/
theorem samplePrepareControlProfile_le_polyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) (m : ℕ) :
    (samplePrepareControlProfile kGlue sGlue c d
      (polyControlBudgetToProfile b)).profile m ≤
      (polyControlBudgetToProfile
        (samplePreparePolyControlBudget kGlue sGlue c d b)).profile m := by
  let u : ℕ → ℕ := fun k => 2 * gluePoly c d k
  have hu : ∀ k, u k ≤ gluePoly (2 * c) d k := fun k => by
    dsimp only [u, gluePoly]
    rw [mul_assoc]
  have hcu : ∀ k, gluePoly c d (u k) ≤ gluePoly (c * (2 * c + 1) ^ d) (d * d) k := fun k =>
    gluePoly_comp_le hu c d k
  have hstep : stepEnvelope b.eval (gluePoly c d (u m)) ≤
      gluePoly (b.coeff * (c * (2 * c + 1) ^ d + 1) ^ b.degree) (d * d * b.degree) m := by
    refine (stepEnvelope_le fun k hk => ?_).trans (gluePoly_comp_le hcu b.coeff b.degree m)
    exact gluePoly_mono_right b.coeff b.degree hk
  let D := d + d * d + d * d * b.degree
  have hD1 : d ≤ D := Nat.le_trans (Nat.le_add_right d (d * d)) (Nat.le_add_right _ _)
  have hD2 : d * d ≤ D := Nat.le_trans (Nat.le_add_left (d * d) d) (Nat.le_add_right _ _)
  have hD3 : d * d * b.degree ≤ D := Nat.le_add_left _ _
  have h1 : 2 * u m ≤ gluePoly (4 * c) D m := by
    refine le_trans ?_ (gluePoly_mono (d' := D) le_rfl hD1 le_rfl)
    dsimp only [u, gluePoly]
    calc
      2 * (2 * (c * (m + 1) ^ d)) = 2 * 2 * c * (m + 1) ^ d := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ 4 * c * (m + 1) ^ d := le_rfl
  have h2 : 2 * gluePoly c d (u m) ≤ gluePoly (2 * (c * (2 * c + 1) ^ d)) D m := by
    have h2_le := Nat.mul_le_mul_left 2 (hcu m)
    refine h2_le.trans ?_
    dsimp only [gluePoly]
    rw [← mul_assoc]
    exact gluePoly_mono (d' := D) le_rfl hD2 le_rfl
  have h3 : stepEnvelope b.eval (gluePoly c d (u m)) ≤
      gluePoly (b.coeff * (c * (2 * c + 1) ^ d + 1) ^ b.degree) D m :=
    hstep.trans (gluePoly_mono (d' := D) le_rfl hD3 le_rfl)
  have h4 : (8 : ℕ) ≤ 8 * (m + 1) ^ D :=
    Nat.le_mul_of_pos_right 8 (Nat.one_le_pow D _ (Nat.succ_pos m))
  have hsum :
      2 * u m + (2 * gluePoly c d (u m) + stepEnvelope b.eval (gluePoly c d (u m)) + 4) + 4 ≤
      (4 * c + 2 * (c * (2 * c + 1) ^ d) +
        b.coeff * (c * (2 * c + 1) ^ d + 1) ^ b.degree + 8) * (m + 1) ^ D := by
    dsimp only [gluePoly] at h1 h2 h3
    calc
      2 * u m + (2 * gluePoly c d (u m) + stepEnvelope b.eval (gluePoly c d (u m)) + 4) + 4
          = 2 * u m + 2 * gluePoly c d (u m) + stepEnvelope b.eval (gluePoly c d (u m)) + 8 := by
            omega
      _ ≤ 4 * c * (m + 1) ^ D + 2 * (c * (2 * c + 1) ^ d) * (m + 1) ^ D +
            b.coeff * (c * (2 * c + 1) ^ d + 1) ^ b.degree * (m + 1) ^ D +
            8 * (m + 1) ^ D :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
      _ = _ := by ring
  simpa only [samplePrepareControlProfile, samplePrepareSteps, seqTime, prepareSteps,
    polyControlBudgetToProfile, samplePreparePolyControlBudget, PolyControlBudget.eval, u, D]
    using hsum

/-- Closed-form `PolyControlBudget` dominating `wrapControlProfile kGlue sGlue c d`. -/
@[expose] def wrapPolyControlBudget (kGlue sGlue c d : ℕ) (b : PolyControlBudget) :
    PolyControlBudget where
  tapes := b.tapes + kGlue
  states := b.states + sGlue
  coeff :=
    let pC := 2 * c + (c + b.coeff) * (c + 1) ^ max d b.degree + 4
    2 * pC + c * (pC + 1) ^ d + 4
  degree :=
    let pD := d + d * max d b.degree
    pD + pD * d

/-- Explicit polynomial domination of `wrapControlProfile` by `wrapPolyControlBudget`. -/
theorem wrapControlProfile_le_polyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) (m : ℕ) :
    (wrapControlProfile kGlue sGlue c d (polyControlBudgetToProfile b)).profile m ≤
      (polyControlBudgetToProfile (wrapPolyControlBudget kGlue sGlue c d b)).profile m := by
  let g : ℕ → ℕ := fun k => gluePoly c d k + b.eval k
  have hg : ∀ k, g k ≤ gluePoly (c + b.coeff) (max d b.degree) k := fun k =>
    add_gluePoly_le le_rfl (le_max_left _ _) (le_max_right _ _) k
  let pC := 2 * c + (c + b.coeff) * (c + 1) ^ max d b.degree + 4
  let pD := d + d * max d b.degree
  have hprep : ∀ k, prepareSteps c d g k ≤ gluePoly pC pD k := fun k => by
    have hstep : stepEnvelope g (gluePoly c d k) ≤
        gluePoly ((c + b.coeff) * (c + 1) ^ max d b.degree) (d * max d b.degree) k := by
      refine (stepEnvelope_le fun j hj => (hg j).trans ?_).trans
        (gluePoly_comp_le (fun j => le_rfl) (c + b.coeff) (max d b.degree) k)
      exact gluePoly_mono_right (c + b.coeff) (max d b.degree) hj
    have h1 : 2 * gluePoly c d k ≤ gluePoly (2 * c) pD k := by
      dsimp only [gluePoly]
      rw [← mul_assoc]
      exact gluePoly_mono (d' := pD) le_rfl (Nat.le_add_right _ _) le_rfl
    have h2 : stepEnvelope g (gluePoly c d k) ≤
        gluePoly ((c + b.coeff) * (c + 1) ^ max d b.degree) pD k :=
      hstep.trans (gluePoly_mono (d' := pD) le_rfl (Nat.le_add_left _ _) le_rfl)
    have h4 : (4 : ℕ) ≤ 4 * (k + 1) ^ pD :=
      Nat.le_mul_of_pos_right 4 (Nat.one_le_pow pD _ (Nat.succ_pos k))
    dsimp only [prepareSteps]
    calc
      2 * gluePoly c d k + stepEnvelope g (gluePoly c d k) + 4
          ≤ gluePoly (2 * c) pD k +
              gluePoly ((c + b.coeff) * (c + 1) ^ max d b.degree) pD k +
              4 * (k + 1) ^ pD :=
            Nat.add_le_add (Nat.add_le_add h1 h2) h4
      _ = gluePoly pC pD k := by
            dsimp only [gluePoly, pC]
            ring
  have hpost : gluePoly c d (prepareSteps c d g m) ≤ gluePoly (c * (pC + 1) ^ d) (pD * d) m :=
    gluePoly_comp_le hprep c d m
  let W := pD + pD * d
  have hP1 : 2 * prepareSteps c d g m ≤ gluePoly (2 * pC) W m := by
    have h2_le := Nat.mul_le_mul_left 2 (hprep m)
    refine h2_le.trans ?_
    dsimp only [gluePoly]
    rw [← mul_assoc]
    exact gluePoly_mono (d' := W) le_rfl (Nat.le_add_right _ _) le_rfl
  have hP2 : gluePoly c d (prepareSteps c d g m) ≤ gluePoly (c * (pC + 1) ^ d) W m :=
    hpost.trans (gluePoly_mono (d' := W) le_rfl (Nat.le_add_left _ _) le_rfl)
  have hP4 : (4 : ℕ) ≤ 4 * (m + 1) ^ W :=
    Nat.le_mul_of_pos_right 4 (Nat.one_le_pow W _ (Nat.succ_pos m))
  dsimp only [wrapControlProfile, wrapSteps, seqTime, polyControlBudgetToProfile,
    wrapPolyControlBudget, PolyControlBudget.eval]
  calc
    2 * prepareSteps c d g m + gluePoly c d (prepareSteps c d g m) + 4
        ≤ gluePoly (2 * pC) W m + gluePoly (c * (pC + 1) ^ d) W m + 4 * (m + 1) ^ W :=
          Nat.add_le_add (Nat.add_le_add hP1 hP2) hP4
    _ = (2 * pC + c * (pC + 1) ^ d + 4) * (m + 1) ^ W := by
          dsimp only [gluePoly]
          ring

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
@[expose] noncomputable def factorBoolClockBudget (b : PolyControlBudget) : PolyControlBudget where
  tapes := b.tapes + clockPrepareTapes b.coeff b.degree
  states := 2 * b.states + clockPrepareStates b.coeff b.degree
  coeff := clockPrepareCoeff b.coeff b.degree
  degree := clockPrepareDegree b.coeff b.degree

private theorem compiledClockMachine_eq_halting {k r : ℕ} {State PrepareState : Type}
    (machine : MultiTapePTM k Bool State)
    (prepare : MultiTapeTM (r + 1) Bool PrepareState)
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
    simp only [PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def] at hout
    simpa [MultiTapePTM.runClosed, MultiTapePTM.run, MultiTapePTM.runFrom,
      ProbComp.eval, OracleComp.evalWith_eq_interpret, OracleComp.interpret_map,
      MultiTapePTM.PolynomialClock.finish, MultiTapeMachine.Sequential.right,
      Turing.Cfg.mapState, MultiTapeMachine.AuxiliaryTape.stopped_output] using hout,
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
    fun n b program ⟨k, State, hfin, machine, hk, hst, hm⟩ => ?_⟩
  let hspec := MultiTapeTM.PolynomialClock.exists_prepare b.coeff b.degree
  let r := hspec.choose
  let PrepareState := hspec.choose_spec.choose
  let hfinP : Finite PrepareState := hspec.choose_spec.choose_spec.choose
  let prepare := hspec.choose_spec.choose_spec.choose_spec.choose
  let cp := hspec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let dp := hspec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hprep := hspec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hbound : ∀ w : List Bool,
      cp * (w.length + 1) ^ dp + (2 * (b.coeff * (w.length + 1) ^ b.degree) + 1) ≤
        clockPrepareCoeff b.coeff b.degree *
          (w.length + 1) ^ clockPrepareDegree b.coeff b.degree := fun w => by
    have hpos : 1 ≤ (w.length + 1) ^ b.degree := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : 2 * (b.coeff * (w.length + 1) ^ b.degree) + 1 ≤
        gluePoly (2 * b.coeff + 1) b.degree w.length := by
      dsimp only [gluePoly]
      rw [add_mul, one_mul, ← Nat.mul_assoc]
      exact Nat.add_le_add_left hpos _
    exact (Nat.add_le_add_left h2 _).trans
      (add_gluePoly_le (C := clockPrepareCoeff b.coeff b.degree)
        (D := clockPrepareDegree b.coeff b.degree)
        (by
          dsimp only [clockPrepareCoeff]
          exact (Nat.add_assoc _ _ _).ge)
        (le_max_left _ _) (le_max_right _ _) w.length)
  let target := MultiTapePTM.PolynomialClock.compile machine prepare
  let ext₀ : List Bool → ProbComp (List Bool) := fun w =>
    target.runClosed (clockPrepareCoeff b.coeff b.degree *
      (w.length + 1) ^ clockPrepareDegree b.coeff b.degree) w
  have hext₀_eq_halting := compiledClockMachine_eq_halting machine prepare cp dp b.coeff b.degree
    (clockPrepareCoeff b.coeff b.degree) (clockPrepareDegree b.coeff b.degree) hprep hbound
  have hcards : Nat.card (PrepareState ⊕ Clock.Control State) ≤
      2 * b.states + clockPrepareStates b.coeff b.degree := by
    let hfinS : Fintype State := Fintype.ofFinite State
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card (α := Option State), Fintype.card_option, ← Nat.card_eq_fintype_card]
    dsimp only [polyControlBudgetToProfile] at hst
    change Nat.card hspec.choose_spec.choose + 2 * (Nat.card State + 1) ≤
      2 * b.states + clockPrepareStates b.coeff b.degree
    dsimp only [clockPrepareStates]
    omega
  have hext₀ : WithinControlProfile encBits encBits n
      (polyControlBudgetToProfile (factorBoolClockBudget b)) ext₀ := by
    refine ⟨k + r + 1, _, inferInstance, target, ?_, hcards, fun w => ⟨?_, (hext₀_eq_halting w).2⟩⟩
    · dsimp only [polyControlBudgetToProfile] at hk
      change k + hspec.choose + 1 ≤ b.tapes + clockPrepareTapes b.coeff b.degree
      dsimp only [clockPrepareTapes]
      omega
    · simp only [show (⇑encBits : List Bool → List Bool) = id from rfl, PMF.map_id]
      rfl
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
    have hma : (program a).eval.map encBool = _ := (hm a).1
    dsimp only [polyControlBudgetToProfile, PolyControlBudget.eval] at hma
    simp only [W, Function.Injective.extend_apply hinj program ext₁ a, ext₀, target,
      ProbComp.eval_map, ← hinput a, (hext₀_eq_halting (input a)).1, ← hma, PMF.map_comp,
      show ((fun bs : List Bool => bs == [true]) ∘ ⇑encBool) = id from
        funext fun x => by cases x <;> rfl,
      PMF.map_id]
  · exact (congrArg ProbComp.eval (Function.extend_apply' program ext₁ g hg)).symm

end Cslib.Probability.ControlTime
