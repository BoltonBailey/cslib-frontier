/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Switch.Asymptotic.Execution
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
import CslibFrontier.Languages.Probabilistic.Oracle.CodecSimulate
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Asymptotic control-bit-conditioned security for garbled switch systems

This module lifts the per-instance control-bit-conditioned CCR reduction
`Cslib.Crypto.Garbling.Switch.reduction` of
`CslibFrontier.Crypto.Primitives.Garbling.Switch.Oblivious` to an asymptotic uniform strict PPT
simulator `switchSimWord`, a uniform strict oracle-PPT reduction `switchReduction`, and a
family security theorem under a novel asymptotic arithmetic CCR assumption.

The implementation is organized into focused submodules re-exported here:

* `CslibFrontier.Crypto.Primitives.Garbling.Switch.Asymptotic.Codec`: arithmetic word labels,
  colour map `colOf`, modular word arithmetic with polynomial-time certificates, and `codec`.
* `CslibFrontier.Crypto.Primitives.Garbling.Switch.Asymptotic.Challenge`: word-level ASTs,
  encodings, admissibility checker `admissibleSwitch`, and typed decoder `toSystem`.
* `CslibFrontier.Crypto.Primitives.Garbling.Switch.Asymptotic.Execution`: shared word-level gate
  execution engine, uniform strict PPT simulator `switchSimWord`, and certified oracle-PPT gate
  loop `runWordSwitchGates`.

Nontrivial security under `ArithmeticCCR` requires super-logarithmic label width
`(labelDims k + 1) * (ringBits k + 1) ∈ ω(log k)` (at constant or `O(log k)` schedules only
`2 ^ ((labelDims k + 1) * (ringBits k + 1))` offsets `Δ` exist—at `ringBits k = labelDims k = 0`
only `Δ = fun _ => 1` has parity `1`—so constant-schedule instantiations hold vacuously). Reaching
full [Heath2024] Theorem 4 obliviousness (#5293) additionally requires randomized oblivious switch
systems whose control-bit distribution is statistically independent of the inputs.

## Main definitions

* `Cslib.Crypto.Garbling.Switch.ArithmeticCCR`: novel asymptotic arithmetic circular correlation
  robustness over `ZMod (2 ^ (ringBits k + 1))` and
  `Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1))`.
* `Cslib.Crypto.Garbling.Switch.WordSwitchGate`, `Cslib.Crypto.Garbling.Switch.SwitchChallenge`,
  `Cslib.Crypto.Garbling.Switch.SwitchSimInput`, `Cslib.Crypto.Garbling.Switch.WordSwitchView`,
  `Cslib.Crypto.Garbling.Switch.SwitchAdversary`: word-level ASTs, encodings, and two-stage
  adversary type for switch systems, challenges, simulator inputs, and views.
* `Cslib.Crypto.Garbling.Switch.switchSimWord`: PPT control-bit-conditioned word simulator.
* `Cslib.Crypto.Garbling.Switch.switchReduction`: certified oracle-PPT CCR reduction.
* `Cslib.Crypto.Garbling.Switch.SwitchControlSimSecure`: asymptotic control-bit-conditioned
  security predicate.

## Main results

* `Cslib.Crypto.Garbling.Switch.isPPTOn_switchSimWord`: `switchSimWord` is uniform strict PPT.
* `Cslib.Crypto.Garbling.Switch.isTweakUnique_switchReduction`: `switchReduction` asks each tweak
  at most once at every level `k`.
* `Cslib.Crypto.Garbling.Switch.isOraclePPT_switchReduction`: `switchReduction` is uniform strict
  oracle PPT.
* `Cslib.Crypto.Garbling.Switch.eval_run_switchReduction`: `switchReduction` runs `Switch.reduction`
  against every typed arithmetic CCR oracle `O`.
* `Cslib.Crypto.Garbling.Switch.switchControlSimAdvantage_eq`: exact equality between real/sim
  word distinguishing advantage and finite `CCR.Arithmetic.advantage` of `switchReduction`.
* `Cslib.Crypto.Garbling.Switch.ArithmeticCCR.negligible_switchControlSimAdvantage`,
  `Cslib.Crypto.Garbling.Switch.ArithmeticCCR.switchControlSimSecure`: asymptotic security under
  `ArithmeticCCR`.

## References

* [D. Heath, *Efficient Arithmetic in Garbled Circuits*][Heath2024]
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
-/

public section

namespace Cslib.Crypto.Garbling.Switch

open Probability Turing.MultiTapeTM

/-- **Arithmetic circular correlation robustness** over `ZMod (2 ^ (ringBits k + 1))` and
`Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1))`, an assumption novel to this library
extending `CCR.Arithmetic` and adapting Boolean `CircularCorrelationRobust`
([ZahurRosulekEvans2015], §4.1) to arithmetic Free-XOR switch-system labels; neither direction is
implied by or proved from Boolean `CircularCorrelationRobust`. At level `k`, evaluating `hash` on
label words of `(labelDims k + 1) * (ringBits k + 1)` bits and binary tweaks `encNat t` gives an
arithmetic hash `hashAt (ringBits k) (labelDims k) hash` such that no tweak-unique uniform strict
oracle-PPT word distinguisher separates the keyed circular oracle
`(lbl, t, shift) ↦ H(lbl - Δ, t) + shift • Δ` (for uniform `Δ` with coordinate-0 parity `1`) from
fresh uniform random labels, except with negligible advantage.

Plausible whenever `hash` acts as a keyed tweakable circular-correlation-robust PRF on sufficiently
wide keys and `(labelDims k + 1) * (ringBits k + 1) ∈ ω(log k)`. When `(labelDims k + 1) *
(ringBits k + 1) = O(log k)` (for example constant schedules, and in particular `ringBits k =
labelDims k = 0` where only `Δ = fun _ => 1` has parity `1`), only `2 ^ ((labelDims k + 1) *
(ringBits k + 1))` offsets `Δ` exist, so a PPT adversary can test/recover `Δ` and `ArithmeticCCR`
fails cleanly (making downstream security theorems vacuous on constant schedules). -/
structure ArithmeticCCR (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) : Prop where
  /-- Ring bit-width schedule is polynomial-time in the unary security parameter. -/
  ringBits_polyTime : ComputableInPolyTime ringBits encUnary encUnary
  /-- Label dimension schedule is polynomial-time in the unary security parameter. -/
  labelDims_polyTime : ComputableInPolyTime labelDims encUnary encUnary
  /-- One deterministic machine evaluates `hash` on word inputs in polynomial time. -/
  polyTime : ComputableInPolyTime (fun (label, tweak) => hash label tweak)
    (encProd encBits encBits) encBits
  /-- At level `k`, the keyed arithmetic circular oracle and fresh uniform random labels, read
  through `codec (ringBits k) (labelDims k)`, are indistinguishable to every tweak-unique uniform
  strict oracle-PPT word distinguisher. -/
  secure : Game.Indistinguishable
    (fun W k => CCR.Arithmetic.realGame (hashAt (ringBits k) (labelDims k) hash)
      (colOf (ringBits k) (labelDims k))
      ((codec (ringBits k) (labelDims k)).adapt (W k [])))
    (fun W k => CCR.Arithmetic.idealGame ((codec (ringBits k) (labelDims k)).adapt (W k [])))
    (fun W : OracleDistinguisher => IsOraclePPT encBool W ∧
      ∀ k, CCR.Arithmetic.IsTweakUnique ((codec (ringBits k) (labelDims k)).adapt (W k [])))

/-- The real asymptotic control-bit switch garbling experiment against a two-stage adversary. -/
@[expose] noncomputable def switchRealExperiment (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) : Game :=
  ProbComp.eval do
    let (ch, state) ← (B k).choose ()
    if admissibleSwitch (ringBits k) ch then
      match toSystem (ringBits k) ch with
      | some S =>
        let G ← garble S (hashAt (ringBits k) (labelDims k) hash)
          (colOf (ringBits k) (labelDims k))
        let V : SwitchView _ ch.numInputs := ⟨G.material, G.encode (ch.toInput (ringBits k))⟩
        (B k).guess state (some (wordViewOf (ringBits k) (labelDims k) V))
      | none => (B k).guess state none
    else (B k).guess state none

/-- The simulated asymptotic experiment calling `sim` on the challenge's public skeleton and
input-dependent control bits `ch.controls (ringBits k)`. -/
@[expose] noncomputable def switchSimExperiment (ringBits : ℕ → ℕ)
    {σ : Type} (sim : ℕ → SwitchSimInput → ProbComp WordSwitchView)
    (B : ℕ → SwitchAdversary σ) (k : ℕ) : Game :=
  ProbComp.eval do
    let (ch, state) ← (B k).choose ()
    if admissibleSwitch (ringBits k) ch then
      let V ← sim k (ch.toSimInput (ringBits k))
      (B k).guess state (some V)
    else (B k).guess state none

/-- Distinguishing advantage of a two-stage adversary between real switch garbling and `sim`. -/
@[expose] noncomputable def switchControlSimAdvantage (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (sim : ℕ → SwitchSimInput → ProbComp WordSwitchView)
    (B : ℕ → SwitchAdversary σ) (k : ℕ) : NNReal :=
  Game.advantage (switchRealExperiment ringBits labelDims hash B k)
    (switchSimExperiment ringBits sim B k)

/-- Asymptotic control-bit-conditioned security: a single uniform strict PPT simulator on
`SwitchSimInput` induces views indistinguishable from real garbling to every uniform strict PPT
two-stage adversary. This exposes the two-stage PPT word-challenge interface needed by `#5293`
rather than full `[Heath2024]` Theorem 4 obliviousness (which additionally requires simulation
without input-dependent `controls`). -/
@[expose] def SwitchControlSimSecure (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) : Prop :=
  ∃ sim : ℕ → SwitchSimInput → ProbComp WordSwitchView,
    IsPPTOn (encProd encUnary encSwitchSimInput) encWordSwitchView (fun p => sim p.1 p.2) ∧
    ∀ {σ : Type} {encσ : σ ↪ List Bool} (B : ℕ → SwitchAdversary σ),
      TwoStage.IsPPT encUnit encSwitchChallenge (encSilentOption encWordSwitchView)
        encBool encσ B →
      Negligible fun k => switchControlSimAdvantage ringBits labelDims hash sim B k

private theorem switchLabelOfWord_codec_encodeReply (b d : ℕ)
    (q : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))))
    (r : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    switchLabelOfWord b d ((codec b d).encodeReply q r) = r := by
  have hr := functionOracle_codec_encodeQuery (b := b) (d := d) (O := fun _ => pure r) q
  rw [OracleCodec.functionOracle_encodeQuery, map_pure, map_pure] at hr
  have h1 := congrArg (fun p => ProbComp.eval p ((codec b d).encodeReply q r)) hr
  simp only [ProbComp.eval_pure, PMF.pure_apply_self, PMF.pure_apply] at h1
  split_ifs at h1 with h2
  · rw [h2, switchLabelOfWord_switchLabelBits]
  · simp at h1

/-- Word-level implementation of `switchReduction` using `runWordSwitchGates`, used to transfer the
uniform strict oracle-PPT certificate via `IsOraclePPT.congr`. -/
private noncomputable def switchReductionWord (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) : OracleDistinguisher := fun k _ => do
  let (ch, state) ← ProbOracleComp.sample ((B k).choose ())
  if admissibleSwitch (ringBits k) ch then
    let b := ringBits k
    let d := labelDims k
    let w := (d + 1) * (b + 1)
    let coins ← ProbOracleComp.sample (BitString.sampleList (ch.numInputs * w))
    let mats ← runWordSwitchGates b d hash ch coins
    ProbOracleComp.sample ((B k).guess state (some ⟨mats, BitString.listRows ch.numInputs w coins⟩))
  else
    ProbOracleComp.sample ((B k).guess state none)

/-- Uniform oracle-PPT CCR distinguisher reducing asymptotic switch-garbling privacy against
control-bit simulation (`switchSimWord`) to `ArithmeticCCR` by running typed `Switch.reduction`
over `codec`. -/
noncomputable def switchReduction (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) : OracleDistinguisher := fun k _ => do
  let (ch, state) ← ProbOracleComp.sample ((B k).choose ())
  if admissibleSwitch (ringBits k) ch then
    match toSystem (ringBits k) ch with
    | some S =>
      ProbOracleComp.simulate
        (fun q => switchLabelOfWord (ringBits k) (labelDims k) <$>
          ProbOracleComp.query ((codec (ringBits k) (labelDims k)).encodeQuery q))
        (Switch.reduction S (hashAt (ringBits k) (labelDims k) hash)
          (colOf (ringBits k) (labelDims k)) (ch.toAssignment (ringBits k))
          (fun V => (B k).guess state (some (wordViewOf (ringBits k) (labelDims k) V))))
    | none => ProbOracleComp.sample ((B k).guess state none)
  else
    ProbOracleComp.sample ((B k).guess state none)

/-- `switchReduction` makes at most one query with each tweak at every level `k`. -/
theorem isTweakUnique_switchReduction (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) :
    CCR.Arithmetic.IsTweakUnique
      ((codec (ringBits k) (labelDims k)).adapt
        (switchReduction ringBits labelDims hash B k [])) := by
  intro t
  unfold switchReduction
  simp only [OracleCodec.adapt_bind, OracleCodec.adapt_sample]
  refine ((ProbOracleComp.isCostBounded_sample _ _).bind (m := 1) fun ⟨ch, state⟩ => ?_).mono
    (by omega)
  dsimp only
  split_ifs
  · cases hsys : toSystem (ringBits k) ch with
    | none =>
      rw [OracleCodec.adapt_sample]
      exact (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _)
    | some S =>
      rw [OracleCodec.adapt_simulate_id (codec (ringBits k) (labelDims k))
        (fun _ => switchLabelOfWord (ringBits k) (labelDims k))
        (switchLabelOfWord_codec_encodeReply (ringBits k) (labelDims k))]
      exact Switch.isTweakUnique_reduction S _ _ _ _ t
  · rw [OracleCodec.adapt_sample]
    exact (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _)

private theorem runWith_switchReductionWord_eq (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ State : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) (aux : List Bool)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle (switchReductionWord ringBits labelDims hash B k aux) s =
      ProbOracleComp.runWith oracle (switchReduction ringBits labelDims hash B k aux) s := by
  simp only [switchReductionWord, switchReduction, ProbOracleComp.runWith_sample_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, state⟩ _ => ?_
  by_cases hadm : admissibleSwitch (ringBits k) ch = true
  · obtain ⟨S, hsys, _, _, _⟩ := toSystem_of_admissible hadm
    have hmap := toSystem_eq_some_gates hsys
    simp only [hadm, ↓reduceIte, hsys, ProbOracleComp.runWith_simulate, Switch.reduction,
      ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList, ProbComp.eval_uniform]
    conv_rhs =>
      rw [← uniformList_map_switchLabelOfWord (ringBits k) (labelDims k) ch.numInputs, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
    have hdec : (fun q => ProbOracleComp.runWith oracle
        (switchLabelOfWord (ringBits k) (labelDims k) <$>
          ProbOracleComp.query ((codec (ringBits k) (labelDims k)).encodeQuery q))) =
        fun q s' => (oracle ((codec (ringBits k) (labelDims k)).encodeQuery q) s').map fun p =>
          (switchLabelOfWord (ringBits k) (labelDims k) p.1, p.2) := by
      funext q s'
      rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rfl
    simp only [hdec, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, Function.comp_def,
      runWith_runWordSwitchGates oracle hash hmap coins s, PMF.bind_map]
    simp [wordViewOf, listRow_toX_switchLabelBits]
  · simp [hadm]

/-- `switchReduction` is uniform strict oracle PPT whenever `ringBits`, `labelDims`, `hash`, and
the two-stage adversary `B` are PPT. -/
theorem isOraclePPT_switchReduction {ringBits labelDims : ℕ → ℕ}
    {hash : List Bool → List Bool → List Bool} {σ : Type} {encσ : σ ↪ List Bool}
    (hring : ComputableInPolyTime ringBits encUnary encUnary)
    (hdim : ComputableInPolyTime labelDims encUnary encUnary)
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {B : ℕ → SwitchAdversary σ}
    (hB : TwoStage.IsPPT encUnit encSwitchChallenge (encSilentOption encWordSwitchView)
      encBool encσ B) :
    IsOraclePPT encBool (switchReduction ringBits labelDims hash B) := by
  have hword : IsOraclePPT encBool (switchReductionWord ringBits labelDims hash B) := by
    have _ := isOraclePPT_runWordSwitchGates hhash
    have _ := hB.choose
    have _ := hB.guess
    exact IsOraclePPTOn.isOraclePPT (by realize_ppt [switchReductionWord])
  exact hword.congr fun k aux _ oracle s =>
    runWith_switchReductionWord_eq ringBits labelDims hash B k aux oracle s

/-- Running the `codec`-adapted word reduction `switchReduction` against any arithmetic oracle `O`
has the exact distribution of sampling `(ch, state)` from `(B k).choose ()` and, on admissible
challenges (`toSystem (ringBits k) ch = some S`), running the concrete typed `Switch.reduction`
against `O` with distinguisher `V ↦ (B k).guess state (some (wordViewOf b d V))`. -/
theorem eval_run_switchReduction (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ)
    (O : CCR.Arithmetic.Query (Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1)))
        (ZMod (2 ^ (ringBits k + 1))) →
      ProbComp (Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1)))) :
    ProbComp.eval (((codec (ringBits k) (labelDims k)).adapt
        (switchReduction ringBits labelDims hash B k [])).run O) =
      ProbComp.eval (do
        let (ch, state) ← (B k).choose ()
        if admissibleSwitch (ringBits k) ch then
          match toSystem (ringBits k) ch with
          | some S =>
            (Switch.reduction S (hashAt (ringBits k) (labelDims k) hash)
              (colOf (ringBits k) (labelDims k)) (ch.toAssignment (ringBits k))
              (fun V => (B k).guess state
                (some (wordViewOf (ringBits k) (labelDims k) V)))).run O
          | none => (B k).guess state none
        else (B k).guess state none) := by
  simp only [switchReduction, OracleCodec.adapt_bind, OracleCodec.adapt_sample,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨ch, state⟩ => ?_)
  dsimp only
  split_ifs
  · cases toSystem (ringBits k) ch with
    | none => simp only [OracleCodec.adapt_sample, ProbOracleComp.run_sample]
    | some S =>
      rw [OracleCodec.adapt_simulate_id (codec (ringBits k) (labelDims k))
        (fun _ => switchLabelOfWord (ringBits k) (labelDims k))
        (switchLabelOfWord_codec_encodeReply (ringBits k) (labelDims k))]
  · simp only [OracleCodec.adapt_sample, ProbOracleComp.run_sample]

private theorem switchRealExperiment_eq_realGame (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) :
    CCR.Arithmetic.realGame (hashAt (ringBits k) (labelDims k) hash)
        (colOf (ringBits k) (labelDims k))
        ((codec (ringBits k) (labelDims k)).adapt
          (switchReduction ringBits labelDims hash B k [])) =
      switchRealExperiment ringBits labelDims hash B k := by
  simp only [CCR.Arithmetic.realGame, PRF.realExperiment, eval_run_switchReduction,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  simp only [switchRealExperiment, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, state⟩ _ => ?_
  by_cases hadm : admissibleSwitch (ringBits k) ch = true
  · obtain ⟨S, hsys, hwf, hsat, _⟩ := toSystem_of_admissible hadm
    have hred := Switch.realGame_reduction hwf hsat (hashAt (ringBits k) (labelDims k) hash)
      (colOf (ringBits k) (labelDims k))
      (fun V => (B k).guess state (some (wordViewOf (ringBits k) (labelDims k) V)))
    simp only [CCR.Arithmetic.realGame, PRF.realExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform] at hred
    simp only [hadm, ↓reduceIte, hsys, hred, Switch.realGame, ProbComp.eval_bind]
  · simp [hadm, PMF.bind_const]

private theorem switchSimExperiment_eq_idealGame (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) :
    CCR.Arithmetic.idealGame ((codec (ringBits k) (labelDims k)).adapt
        (switchReduction ringBits labelDims hash B k [])) =
      switchSimExperiment ringBits (switchSimWord ringBits labelDims hash) B k := by
  simp only [CCR.Arithmetic.idealGame, eval_run_switchReduction, ProbComp.eval_bind,
    switchSimExperiment]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, state⟩ _ => ?_
  by_cases hadm : admissibleSwitch (ringBits k) ch = true
  · obtain ⟨S, hsys, _, _, hctrl⟩ := toSystem_of_admissible hadm
    have hid := Switch.idealGame_reduction S (hashAt (ringBits k) (labelDims k) hash)
      (colOf (ringBits k) (labelDims k)) (ch.toAssignment (ringBits k))
      (fun V => (B k).guess state (some (wordViewOf (ringBits k) (labelDims k) V)))
    simp only [CCR.Arithmetic.idealGame] at hid
    simp only [hadm, ↓reduceIte, hsys, hid, Switch.simGame, ProbComp.eval_bind, hctrl,
      eval_switchSimWord ringBits labelDims hash k hsys, PMF.bind_map, Function.comp_def]
  · simp [hadm]

/-- **Per-instance advantage equality for asymptotic control-bit simulation.** The distinguishing
advantage of any two-stage adversary `B` between `switchRealExperiment` and `switchSimWord`
at security parameter `k` equals `CCR.Arithmetic.advantage` of the `codec`-adapted word
reduction `switchReduction`. -/
theorem switchControlSimAdvantage_eq (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) :
    switchControlSimAdvantage ringBits labelDims hash
        (switchSimWord ringBits labelDims hash) B k =
      CCR.Arithmetic.advantage (hashAt (ringBits k) (labelDims k) hash)
        (colOf (ringBits k) (labelDims k))
        ((codec (ringBits k) (labelDims k)).adapt
          (switchReduction ringBits labelDims hash B k [])) := by
  rw [switchControlSimAdvantage, CCR.Arithmetic.advantage,
    switchRealExperiment_eq_realGame, switchSimExperiment_eq_idealGame]

/-- Step toward asymptotic oblivious switch-garbling privacy under ArithmeticCCR: for any
two-stage PPT adversary `B`, the control-bit-conditioned distinguishing advantage against
`switchSimWord` is negligible under `ArithmeticCCR ringBits labelDims hash`. -/
theorem ArithmeticCCR.negligible_switchControlSimAdvantage {ringBits labelDims : ℕ → ℕ}
    {hash : List Bool → List Bool → List Bool} (h : ArithmeticCCR ringBits labelDims hash)
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → SwitchAdversary σ}
    (hB : TwoStage.IsPPT encUnit encSwitchChallenge (encSilentOption encWordSwitchView)
      encBool encσ B) :
    Negligible fun k =>
      switchControlSimAdvantage ringBits labelDims hash
        (switchSimWord ringBits labelDims hash) B k := by
  have hneg := h.secure _
    ⟨isOraclePPT_switchReduction h.ringBits_polyTime h.labelDims_polyTime h.polyTime hB,
      fun k => isTweakUnique_switchReduction ringBits labelDims hash B k⟩
  simpa only [switchControlSimAdvantage_eq] using hneg

/-- Step toward asymptotic oblivious switch-garbling privacy under ArithmeticCCR: `switchSimWord`
is a uniform strict PPT simulator witnessing `SwitchControlSimSecure ringBits labelDims hash`
whenever `ArithmeticCCR ringBits labelDims hash` holds. -/
theorem ArithmeticCCR.switchControlSimSecure {ringBits labelDims : ℕ → ℕ}
    {hash : List Bool → List Bool → List Bool} (h : ArithmeticCCR ringBits labelDims hash) :
    SwitchControlSimSecure ringBits labelDims hash :=
  ⟨switchSimWord ringBits labelDims hash,
    isPPTOn_switchSimWord h.ringBits_polyTime h.labelDims_polyTime h.polyTime,
    fun _ hB => h.negligible_switchControlSimAdvantage hB⟩

end Cslib.Crypto.Garbling.Switch
