/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security
import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStage
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified Two-Stage Selective and Adaptive Word-Level Security for Dodis–Yampolskiy VRF

This module bridges the fixed-group typed two-stage Dodis–Yampolskiy VRF reductions
(`dySelectiveToQDBDHI`, `dyAdaptiveToQDBDHI` in
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStage`) to uniform strict-PPT
word-level `q`-DBDHI distinguishers (`dyWordSelectiveToQDBDHI`, `dyWordAdaptiveToQDBDHI`) over the
randomized-base word-level VRF (`dyWordKeyGen`, `dyWordEvalWithProof`, `dyWordVerify` from
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security`), allowing evaluation oracle
queries both **before** and **after** receiving the challenge output `y*`.

Unlike `QDBDHI.dyVrfPreChallengeSecure` in
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security`, which restricts the guessing
stage to have no evaluation oracle, both `QDBDHI.dyWordSelectiveSecure` and
`QDBDHI.dyWordAdaptiveSecure` cover full two-stage adversaries with pre- and post-challenge
evaluation oracle access on `{0, ..., B n - 1}`.

These are **original** theorems inspired by [DodisYampolskiy2005] (Definition 1, Section 4.2,
and Theorem 2, pp. 416–431) rather than claims of that paper's exact theorem, with two remaining
material deviations:
1. **Randomized base in `pk`:** `dyWordKeyGen` generates a fresh random nonzero base `δ • g₀` in
   `pk.baseWord` (`sk = ⟨δ, s⟩`), whereas [DodisYampolskiy2005] fixes a single generator `g` in the
   public parameters.
2. **Asymmetric / zero-inclusive novel `QDBDHI`:** `PairingGroupFamily.QDBDHI` exposes `α • g₁` in
   `G₁`, draws `α` uniformly from `ZMod q` (with `0⁻¹ = 0`) rather than `(ZMod q)ˣ`, and permits
   arbitrary `setup`.

## Main definitions

- `Cslib.Crypto.DodisYampolskiyVRF.WordSelectiveInput`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordSelectiveInput`: encoded input record for selective word
  VRF adversaries.
- `Cslib.Crypto.DodisYampolskiyVRF.SelectiveWordVRFAdversary`,
  `Cslib.Crypto.DodisYampolskiyVRF.SelectiveWordVRFAdversary.IsPPT`: selective word VRF
  distinguisher with full evaluation oracle access and its uniform strict oracle-PPT class.
- `Cslib.Crypto.DodisYampolskiyVRF.TwoStageWordVRFAdversary`,
  `Cslib.Crypto.DodisYampolskiyVRF.TwoStageWordVRFAdversary.IsPPT`: full two-stage adaptive word
  VRF distinguisher (with evaluation oracle access in both `phase1` and `phase2`) and its uniform
  strict oracle-PPT class.
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordSelectiveExperiment`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordSelectiveGame`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordAdaptiveExperiment`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordAdaptiveGame`: word-level selective and full two-stage
  adaptive VRF pseudorandomness experiments and games.
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordSelectiveToQDBDHI`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordAdaptiveToQDBDHI`: explicit uniform strict-PPT `q`-DBDHI
  distinguishers for selective and full two-stage adaptive word VRF adversaries.

## Main results

- `Cslib.Crypto.DodisYampolskiyVRF.isPPT_dyWordSelectiveToQDBDHI`,
  `Cslib.Crypto.DodisYampolskiyVRF.isPPT_dyWordAdaptiveToQDBDHI`: uniform strict-PPT efficiency
  certificates for the selective and full two-stage adaptive `q`-DBDHI reductions.
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordSelective_advantage_le`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordAdaptive_advantage_le`: concrete single-parameter
  advantage inequalities linking the word-level selective and adaptive VRF games to the certified
  `q`-DBDHI distinguishers via the exact `PMF` law equalities with `dySelectiveToQDBDHI` and
  `dyAdaptiveToQDBDHI`.
- `Cslib.Crypto.PairingGroupFamily.QDBDHI.dyWordSelectiveSecure`,
  `Cslib.Crypto.PairingGroupFamily.QDBDHI.dyWordAdaptiveSecure`: asymptotic selective and full
  two-stage adaptive pseudorandomness of the word-level randomized-base Dodis–Yampolskiy VRF under
  `PairingGroupFamily.QDBDHI`.
-/

public section

namespace Cslib.Crypto.DodisYampolskiyVRF

open Detail
open Turing.MultiTapeTM Cslib.Probability Cslib.Crypto Cslib.Crypto.PairingGroupFamily
open scoped BigOperators ENNReal NNReal

/-! ### Word-level selective and full two-stage adaptive VRF adversaries and games -/

/-- Input record for a selective word-level VRF adversary targeting a fixed input schedule. -/
structure WordSelectiveInput (P : PairingGroupFamily) where
  /-- The security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public pairing-group descriptor. -/
  groupParameters : P.G₀.Desc
  /-- Word-level VRF public key `(baseWord, pkWord)`. -/
  pk : WordPublicKey
  /-- Challenge target-group word (`out.valueWord` in the real game, `β • gT` in the ideal
  game). -/
  yStarWord : List Bool

/-- Structured polynomial-time encoding of `WordSelectiveInput P`: unary `secParam`, framed
`groupParameters`, framed `pk` via `encWordPublicKey`, and unframed `yStarWord`. -/
enc_structure encWordSelectiveInput (P : PairingGroupFamily) : WordSelectiveInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  pk : encWordPublicKey,
  yStarWord : encBits

/-- A selective word-level VRF distinguisher over `P`: given `(n, d, pk, yStarWord)` and evaluation
oracle access on `{0, ..., B n - 1} \ {xStar n}`, it outputs a decision bit. -/
abbrev SelectiveWordVRFAdversary (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc → WordPublicKey → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict oracle-PPT admissibility for a `SelectiveWordVRFAdversary P` over
`encWordSelectiveInput P`. -/
@[expose] def SelectiveWordVRFAdversary.IsPPT {P : PairingGroupFamily}
    (A : SelectiveWordVRFAdversary P) : Prop :=
  IsOraclePPTOn (encWordSelectiveInput P) encBool
    (fun x => A x.secParam x.groupParameters x.pk x.yStarWord)

/-- A full two-stage adaptive word-level VRF distinguisher over `P`: `phase1` queries the
evaluation oracle and outputs `⟨xStar, stateWord⟩`; `phase2` receives `(n, yStarWord, stateWord)`,
continues querying the evaluation oracle **post-challenge**, and outputs a decision bit. -/
structure TwoStageWordVRFAdversary (P : PairingGroupFamily) where
  /-- Pre-challenge stage with evaluation oracle access, outputting `⟨xStar, stateWord⟩`. -/
  phase1 : ℕ → P.G₀.Desc → WordPublicKey → FunctionOracleComp Unit WordChoice
  /-- Post-challenge stage with evaluation oracle access, given `(n, yStarWord, stateWord)`. -/
  phase2 : ℕ → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict oracle-PPT admissibility for a `TwoStageWordVRFAdversary P` over
`encWordChooseInput P`, `encWordChoice`, and `encWordGuessInput`. -/
structure TwoStageWordVRFAdversary.IsPPT {P : PairingGroupFamily}
    (A : TwoStageWordVRFAdversary P) : Prop where
  /-- Pre-challenge stage is uniform strict oracle PPT on `encWordChooseInput P`. -/
  phase1 : IsOraclePPTOn (encWordChooseInput P) encWordChoice
    (fun x => A.phase1 x.secParam x.groupParameters x.pk)
  /-- Post-challenge stage is uniform strict oracle PPT on `encWordGuessInput`. -/
  phase2 : IsOraclePPTOn encWordGuessInput encBool
    (fun x => A.phase2 x.secParam x.yStarWord x.stateWord)

/-- Fixed-group word-level selective VRF pseudorandomness experiment on `{0, ..., B - 1}` for
target `xStar`: `isRandom = false` gives the genuine VRF output `out.valueWord`; `isRandom = true`
gives a fresh uniform `β • gT`. Any oracle query to `xStar` (or an out-of-domain / undefined
`xStar`) returns `false`. -/
@[expose] noncomputable def dyWordSelectiveExperiment (P : PairingGroupFamily) (B xStar n : ℕ)
    (isRandom : Bool) (A : SelectiveWordVRFAdversary P) (d : P.G₀.Desc) : Experiment := do
  if !(xStar < B) then
    return false
  else
    let kp ← dyWordKeyGen P n d
    match dyWordEvalWithProof P d kp.sk kp.pk xStar with
    | none => return false
    | some out =>
      let yStarWord ←
        if isRandom then do
          let β ← $ᵗ ZMod (P.G₀.order d)
          pure (P.GT.encode d (β • P.GT.generator d))
        else
          pure out.valueWord
      let (b, queried) ← ((A n d kp.pk yStarWord).runState
        (dyVrfOracle P B d kp.sk kp.pk)).run []
      return (b && decide (xStar ∉ queried))

/-- Word-level selective VRF pseudorandomness game on `{0, ..., B n - 1}` with target schedule
`xStar : ℕ → ℕ`, drawing group parameters from `setup n`. -/
@[expose] noncomputable def dyWordSelectiveGame (P : PairingGroupFamily) (B xStar : ℕ → ℕ)
    (isRandom : Bool) (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveWordVRFAdversary P) (n : ℕ) :
    Game :=
  Game.withSetup (setup n) (dyWordSelectiveExperiment P (B n) (xStar n) n isRandom A)

/-- Fixed-group word-level full two-stage adaptive VRF pseudorandomness experiment on
`{0, ..., B - 1}` (allowing evaluation oracle queries both before and after receiving `yStarWord`):
returns `false` if `choice.xStar ≥ B`, `dyWordEvalWithProof` is undefined at `choice.xStar`, or
`choice.xStar` is queried in either `phase1` or `phase2`. -/
@[expose] noncomputable def dyWordAdaptiveExperiment (P : PairingGroupFamily) (B n : ℕ)
    (isRandom : Bool) (A : TwoStageWordVRFAdversary P) (d : P.G₀.Desc) : Experiment := do
  let kp ← dyWordKeyGen P n d
  let (choice, qs₁) ← ((A.phase1 n d kp.pk).runState (dyVrfOracle P B d kp.sk kp.pk)).run []
  if !(choice.xStar < B) then
    return false
  else
    match dyWordEvalWithProof P d kp.sk kp.pk choice.xStar with
    | none => return false
    | some out =>
      let yStarWord ←
        if isRandom then do
          let β ← $ᵗ ZMod (P.G₀.order d)
          pure (P.GT.encode d (β • P.GT.generator d))
        else
          pure out.valueWord
      let (b, qs₂) ← ((A.phase2 n yStarWord choice.stateWord).runState
        (dyVrfOracle P B d kp.sk kp.pk)).run qs₁
      return (b && decide (choice.xStar ∉ qs₂))

/-- Word-level full two-stage adaptive VRF pseudorandomness game on `{0, ..., B n - 1}`, drawing
group parameters from `setup n`. -/
@[expose] noncomputable def dyWordAdaptiveGame (P : PairingGroupFamily) (B : ℕ → ℕ)
    (isRandom : Bool) (setup : ℕ → PMF P.G₀.Desc) (A : TwoStageWordVRFAdversary P) (n : ℕ) :
    Game :=
  Game.withSetup (setup n) (dyWordAdaptiveExperiment P (B n) n isRandom A)

/-! ### Domain, typed adversary adapters, and certified `q`-DBDHI reductions -/

private def dyDomain (q B : ℕ) : Finset (ZMod q) :=
  (Finset.range B).image (Nat.cast : ℕ → ZMod q)

private lemma mem_dyDomain_of_lt {q B x : ℕ} (hx : x < B) : (x : ZMod q) ∈ dyDomain q B :=
  Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, rfl⟩

private lemma zero_mem_dyDomain {q B : ℕ} (hB : 0 < B) : (0 : ZMod q) ∈ dyDomain q B := by
  simpa only [Nat.cast_zero] using mem_dyDomain_of_lt (q := q) hB

private lemma dyDomain_nonempty {q B : ℕ} (hB : 0 < B) : (dyDomain q B).Nonempty :=
  ⟨0, zero_mem_dyDomain hB⟩

private lemma natCast_injOn_range {q B : ℕ} (hBq : B ≤ q) :
    Set.InjOn (Nat.cast : ℕ → ZMod q) (Finset.range B) :=
  fun _ ha _ hb h => CharP.natCast_injOn_Iio (ZMod q) q
    (lt_of_lt_of_le (Finset.mem_range.mp ha) hBq)
    (lt_of_lt_of_le (Finset.mem_range.mp hb) hBq) h

private lemma card_dyDomain {q B : ℕ} (hBq : B ≤ q) : (dyDomain q B).card = B := by
  rw [dyDomain, Finset.card_image_of_injOn (natCast_injOn_range hBq), Finset.card_range]

private lemma natCast_eq_iff_of_lt {q B a b : ℕ} (hBq : B ≤ q) (ha : a < B) (hb : b < B) :
    (a : ZMod q) = (b : ZMod q) ↔ a = b :=
  ⟨fun h => natCast_injOn_range hBq (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) h,
    fun h => h ▸ rfl⟩

/-- Adapt a `FunctionOracleComp Unit α` to a typed VRF oracle over `dyDomain (P.G₀.order d) B`:
queries with `ofBits req < B` are forwarded to the typed oracle and encoded with
`encWordEvalOutput`; out-of-domain queries receive `[]`. -/
private def adaptFunctionOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (B : ℕ) {α : Type}
    (prog : FunctionOracleComp Unit α) :
    ProbOracleComp (fun _ : dyDomain (P.G₀.order d) B => P.GT.Carrier d × P.G₀.Carrier d) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
      (fun ⟨_, reqBits⟩ =>
        let xq := ofBits reqBits
        if h : xq < B then
          ProbOracleComp.query ⟨(xq : ZMod (P.G₀.order d)), mem_dyDomain_of_lt h⟩ >>= fun p =>
            pure (encWordEvalOutput ⟨P.GT.encode d p.1, P.G₀.encode d p.2⟩)
        else
          pure []))
    prog

private lemma adaptFunctionOracle_sample_bind (P : PairingGroupFamily) (d : P.G₀.Desc) (B : ℕ)
    {α : Type} (m : ℕ) (cont : Fin (m + 1) → FunctionOracleComp Unit α) :
    adaptFunctionOracle P d B (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) =
      ProbOracleComp.sample (ProbComp.unifFin m) >>=
        fun i => adaptFunctionOracle P d B (cont i) := by
  simp only [adaptFunctionOracle, OracleComp.interpret_bind, ProbOracleComp.sample_unifFin,
    OracleComp.interpret_query, OracleComp.sumHandler]

private lemma adaptFunctionOracle_query_bind (P : PairingGroupFamily) (d : P.G₀.Desc) (B : ℕ)
    {α : Type} (reqBits : List Bool) (cont : List Bool → FunctionOracleComp Unit α) :
    adaptFunctionOracle P d B (ProbOracleComp.query ((), reqBits) >>= cont) =
      if h : ofBits reqBits < B then
        ProbOracleComp.query ⟨(ofBits reqBits : ZMod (P.G₀.order d)), mem_dyDomain_of_lt h⟩ >>=
          fun p => adaptFunctionOracle P d B (cont (encWordEvalOutput
            ⟨P.GT.encode d p.1, P.G₀.encode d p.2⟩))
      else
        adaptFunctionOracle P d B (cont []) := by
  simp only [adaptFunctionOracle, OracleComp.interpret_bind, ProbOracleComp.query,
    OracleComp.interpret_query, OracleComp.sumHandler]
  split_ifs <;> simp only [bind_assoc, pure_bind]

private def typedSelectiveAdversary (P : PairingGroupFamily) (d : P.G₀.Desc) (B n : ℕ)
    (A : SelectiveWordVRFAdversary P) :
    VRF.SelectiveAdversary (DYPublicKey P d) (dyDomain (P.G₀.order d) B)
      (P.GT.Carrier d) (P.G₀.Carrier d) :=
  fun pk yStar =>
    adaptFunctionOracle P d B
      (A n d ⟨P.G₀.encode d pk.base, P.G₁.encode d pk.key⟩ (P.GT.encode d yStar))

private def typedAdaptiveAdversary (P : PairingGroupFamily) (d : P.G₀.Desc) (B : ℕ) (hB : 0 < B)
    (n : ℕ) (A : TwoStageWordVRFAdversary P) :
    VRF.AdaptiveAdversary (DYPublicKey P d) (dyDomain (P.G₀.order d) B)
      (P.GT.Carrier d) (P.G₀.Carrier d) where
  State := Option (List Bool)
  phase1 pk := do
    let choice ← adaptFunctionOracle P d B
      (A.phase1 n d ⟨P.G₀.encode d pk.base, P.G₁.encode d pk.key⟩)
    if h : choice.xStar < B then
      pure (⟨(choice.xStar : ZMod (P.G₀.order d)), mem_dyDomain_of_lt h⟩, some choice.stateWord)
    else
      pure (⟨0, zero_mem_dyDomain hB⟩, none)
  phase2 yStar stOpt :=
    match stOpt with
    | none => pure false
    | some st => adaptFunctionOracle P d B (A.phase2 n (P.GT.encode d yStar) st)

/-- Explicit uniform strict-PPT `q`-DBDHI distinguisher constructed from a selective word-level
VRF adversary `A` targeting `xStar : ℕ → ℕ` on `{0, ..., B n - 1}`, directly wrapping
`dySelectiveToQDBDHI` via `typedSelectiveAdversary` and `P.G₀.sampleNonzeroExpUnit`. -/
noncomputable def dyWordSelectiveToQDBDHI (P : PairingGroupFamily) (B xStar : ℕ → ℕ)
    (A : SelectiveWordVRFAdversary P) : P.QDBDHIDistinguisher :=
  fun n d powers₀ u₁ z =>
    if h : 0 < B n ∧ B n ≤ P.G₀.order d ∧ xStar n < B n then
      dySelectiveToQDBDHI P d (dyDomain (P.G₀.order d) (B n))
        ⟨(xStar n : ZMod (P.G₀.order d)), mem_dyDomain_of_lt h.2.2⟩
        (typedSelectiveAdversary P d (B n) n A)
        (P.G₀.sampleNonzeroExpUnit n d) n d powers₀ u₁ z
    else
      pure false

/-- Explicit uniform strict-PPT `q`-DBDHI distinguisher constructed from a full two-stage adaptive
word-level VRF adversary `A` (with pre- and post-challenge evaluation oracle access) on
`{0, ..., B n - 1}`, directly wrapping `dyAdaptiveToQDBDHI` behind a dyadic acceptance draw via
`typedAdaptiveAdversary` and `P.G₀.sampleNonzeroExpUnit`. -/
noncomputable def dyWordAdaptiveToQDBDHI (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : TwoStageWordVRFAdversary P) : P.QDBDHIDistinguisher :=
  fun n d powers₀ u₁ z =>
    if h : 0 < B n ∧ B n ≤ P.G₀.order d then do
      let xGuess ← ProbComp.sampleDyadicIndex (B n - 1)
      if xGuess < B n then
        dyAdaptiveToQDBDHI P d (dyDomain (P.G₀.order d) (B n))
          (dyDomain_nonempty h.1)
          (typedAdaptiveAdversary P d (B n) h.1 n A)
          (P.G₀.sampleNonzeroExpUnit n d) n d powers₀ u₁ z
      else
        pure false
    else
      pure false

/-! ### Fair-coin word realizations, exact law equalities, and efficiency certificates -/

private noncomputable def dyWordSelectiveSimWithR (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : SelectiveWordVRFAdversary P) (c : SimCaller P) : ProbComp Bool := do
  let d := c.input.groupParameters
  let powersWords := c.input.powers₀.map (P.G₀.encode d)
  let pkWord := dyVrfSimPublicKey P B c.input c.xGuess c.r
  let yStarWord := dyVrfSimChallengeWord P B c.input c.xGuess c.r
  let (bit, aborted) ←
    ((A c.input.secParam d pkWord yStarWord).runState
      (dyVrfSimOracle P (B c.input.secParam) d c.xGuess c.r powersWords)).run false
  return (if aborted then false else bit)

private noncomputable def dyWordSelectiveBody (P : PairingGroupFamily) (B xStar : ℕ → ℕ)
    (A : SelectiveWordVRFAdversary P) (x : QDBDHIInput P) : ProbComp Bool := do
  let n := x.secParam
  let d := x.groupParameters
  if !(0 < B n && B n ≤ P.G₀.order d && xStar n < B n) then
    return false
  else
    let r ← P.G₀.sampleNonzeroExp n d
    dyWordSelectiveSimWithR P B A ⟨x, min (B n) (xStar n), r⟩

private noncomputable def dyWordAdaptiveSimPhase2 (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : TwoStageWordVRFAdversary P) (c : SimCaller P) (res : WordChoice × Bool) :
    ProbComp Bool := do
  let (choice, aborted₁) := res
  if aborted₁ || !(choice.xStar < B c.input.secParam) || !(choice.xStar == c.xGuess) then
    return false
  else
    let d := c.input.groupParameters
    let powersWords := c.input.powers₀.map (P.G₀.encode d)
    let yStarWord := dyVrfSimChallengeWord P B c.input c.xGuess c.r
    let (bit, aborted₂) ←
      ((A.phase2 c.input.secParam yStarWord choice.stateWord).runState
        (dyVrfSimOracle P (B c.input.secParam) d c.xGuess c.r powersWords)).run false
    return (if aborted₂ then false else bit)

private noncomputable def dyWordAdaptiveSimWithR (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : TwoStageWordVRFAdversary P) (c : SimCaller P) : ProbComp Bool := do
  let d := c.input.groupParameters
  let powersWords := c.input.powers₀.map (P.G₀.encode d)
  let pkWord := dyVrfSimPublicKey P B c.input c.xGuess c.r
  let res ←
    ((A.phase1 c.input.secParam d pkWord).runState
      (dyVrfSimOracle P (B c.input.secParam) d c.xGuess c.r powersWords)).run false
  dyWordAdaptiveSimPhase2 P B A c res

private noncomputable def dyWordAdaptiveWithGuess (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : TwoStageWordVRFAdversary P) (x : QDBDHIInput P) (xGuess : ℕ) : ProbComp Bool := do
  let r ← P.G₀.sampleNonzeroExp x.secParam x.groupParameters
  dyWordAdaptiveSimWithR P B A ⟨x, xGuess, r⟩

private noncomputable def dyWordAdaptiveBody (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : TwoStageWordVRFAdversary P) (x : QDBDHIInput P) : ProbComp Bool := do
  let n := x.secParam
  let d := x.groupParameters
  if !(0 < B n && B n ≤ P.G₀.order d) then
    return false
  else
    let xGuess ← ProbComp.sampleDyadicIndex (B n - 1)
    if !(xGuess < B n) then
      return false
    else
      dyWordAdaptiveWithGuess P B A x xGuess

private lemma cappedAddFold_zip_smul_eq (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ∀ (coeffs : List ℕ) (powers₀ : List (P.G₀.Carrier d)) (acc : P.G₀.Carrier d),
      P.G₀.cappedAddFold (P.G₀.elemLenBound d) d (P.G₀.encode d acc)
          ((coeffs.zip (powers₀.map (P.G₀.encode d))).map fun cw => P.G₀.smul (d, cw.1, cw.2)) =
        P.G₀.encode d (acc +
          ∑ i ∈ Finset.range coeffs.length,
            (coeffs.getD i 0 : ZMod (P.G₀.order d)) • powers₀.getD i 0)
  | [], _, acc => by simp
  | c :: cs, [], acc => by
      simp only [List.map_nil, List.zip_nil_right, PrimeOrderGroupFamily.cappedAddFold_nil,
        List.getD_nil, smul_zero, Finset.sum_const_zero, add_zero]
  | c :: cs, p :: ps, acc => by
      simp only [List.map_cons, List.zip_cons_cons, PrimeOrderGroupFamily.cappedAddFold_cons,
        P.G₀.smul_encode, P.G₀.add_encode, P.G₀.length_encode_le_elemLenBound, ↓reduceIte,
        List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
      rw [cappedAddFold_zip_smul_eq P d cs ps (acc + (c : ZMod (P.G₀.order d)) • p)]
      congr 1
      abel

private lemma evalPowers_map_encode_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (coeffs : List ℕ) (powers₀ : List (P.G₀.Carrier d)) :
    let f : Polynomial (ZMod (P.G₀.order d)) :=
      Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
    P.G₀.evalPowers (P.G₀.elemLenBound d) d coeffs (powers₀.map (P.G₀.encode d)) =
      P.G₀.encode d (∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • powers₀.getD i 0) := by
  intro f
  rw [PrimeOrderGroupFamily.evalPowers, cappedAddFold_zip_smul_eq, zero_add]
  congr 1
  have hcoeff : ∀ i, f.coeff i = (coeffs.getD i 0 : ZMod (P.G₀.order d)) := fun i => by
    simp only [f, Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases coeffs[i]? <;> simp
  simp_rw [← hcoeff]
  rcases le_total coeffs.length (f.natDegree + 1) with hle | hle
  · exact Finset.sum_subset (Finset.range_mono hle) fun i _ hi => by
      rw [hcoeff, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa [Finset.mem_range] using hi)]
      simp
  · exact (Finset.sum_subset (Finset.range_mono hle) fun i _ hi => by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hi),
        zero_smul]).symm

private lemma ofCoeffList_shiftedLinearPoly_eq_dyPoly {q B xGuess : ℕ} [NeZero q]
    (hBq : B ≤ q) (hx : xGuess < B) (skip : Option ℕ)
    (hskip : ∀ xq, skip = some xq → xq < B) :
    Polynomial.ofCoeffList ((shiftedLinearPoly q B xGuess skip).map (Nat.cast : ℕ → ZMod q)) =
      ∏ x ∈ (match skip with
          | none => (dyDomain q B).erase (xGuess : ZMod q)
          | some xq => ((dyDomain q B).erase (xGuess : ZMod q)).erase (xq : ZMod q)),
        (Polynomial.X + Polynomial.C (x - (xGuess : ZMod q))) := by
  rw [ofCoeffList_shiftedLinearPoly]
  refine Finset.prod_bij (fun (j : Fin B) _ => (j.val : ZMod q)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    cases skip with
    | none =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_true,
        decide_eq_true_eq] at hj
      exact Finset.mem_erase.mpr
        ⟨mt (natCast_eq_iff_of_lt hBq j.isLt hx).mp hj, mem_dyDomain_of_lt j.isLt⟩
    | some xq =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hj
      exact Finset.mem_erase.mpr ⟨mt (natCast_eq_iff_of_lt hBq j.isLt (hskip xq rfl)).mp hj.2,
        Finset.mem_erase.mpr
          ⟨mt (natCast_eq_iff_of_lt hBq j.isLt hx).mp hj.1, mem_dyDomain_of_lt j.isLt⟩⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext ((natCast_eq_iff_of_lt hBq j₁.isLt j₂.isLt).mp h)
  · intro x hxMem
    cases skip with
    | none =>
      obtain ⟨hne, hxDom⟩ := Finset.mem_erase.mp hxMem
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxDom
      exact ⟨⟨j, Finset.mem_range.mp hj⟩, by simpa using fun h : j = xGuess => hne (h ▸ rfl), rfl⟩
    | some xq =>
      obtain ⟨hneQ, hxE⟩ := Finset.mem_erase.mp hxMem
      obtain ⟨hneG, hxDom⟩ := Finset.mem_erase.mp hxE
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxDom
      exact ⟨⟨j, Finset.mem_range.mp hj⟩,
        by simpa using ⟨fun h : j = xGuess => hneG (h ▸ rfl), fun h : j = xq => hneQ (h ▸ rfl)⟩,
        rfl⟩

private lemma headD_and_tail_shiftedLinearPoly {q B xGuess : ℕ} [NeZero q]
    (hBq : B ≤ q) (hx : xGuess < B) :
    let f : Polynomial (ZMod q) :=
      ∏ x ∈ (dyDomain q B).erase (xGuess : ZMod q),
        (Polynomial.X + Polynomial.C (x - (xGuess : ZMod q)))
    let l := shiftedLinearPoly q B xGuess none
    ((l.headD 0 : ℕ) : ZMod q) = f.eval 0 ∧
      Polynomial.ofCoeffList (l.tail.map (Nat.cast : ℕ → ZMod q)) = f.divX := by
  intro f l
  have hf := ofCoeffList_shiftedLinearPoly_eq_dyPoly (q := q) hBq hx none (fun _ h => by cases h)
  have hsplit := Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail (l.map (Nat.cast : ℕ → ZMod q))
  have hhead : (l.map (Nat.cast : ℕ → ZMod q)).headD 0 = (l.headD 0 : ZMod q) := by
    cases l <;> simp
  have htail : (l.map (Nat.cast : ℕ → ZMod q)).tail = l.tail.map Nat.cast := by
    cases l <;> rfl
  rw [show Polynomial.ofCoeffList (l.map (Nat.cast : ℕ → ZMod q)) = f from hf,
    hhead, htail] at hsplit
  refine ⟨by simpa using (congrArg (Polynomial.eval 0) hsplit).symm, ?_⟩
  ext i
  simp [Polynomial.coeff_divX, hsplit]

private def toZModUnit {q : ℕ} [Fact q.Prime] (z : ZMod q) : (ZMod q)ˣ :=
  if h : z = 0 then 1 else Units.mk0 z h

private lemma eval_runLogged_typedAdaptiveAdversary_phase1_bind (P : PairingGroupFamily)
    (d : P.G₀.Desc) (B : ℕ) (hB : 0 < B) (n : ℕ) (A : TwoStageWordVRFAdversary P)
    (O : dyDomain (P.G₀.order d) B → P.GT.Carrier d × P.G₀.Carrier d)
    (pk : DYPublicKey P d) (qs : List (dyDomain (P.G₀.order d) B))
    (k : (dyDomain (P.G₀.order d) B × (typedAdaptiveAdversary P d B hB n A).State) ×
      List (dyDomain (P.G₀.order d) B) → Game) :
    (ProbComp.eval (VRF.runLogged O ((typedAdaptiveAdversary P d B hB n A).phase1 pk) qs)).bind k =
      (ProbComp.eval (VRF.runLogged O (adaptFunctionOracle P d B
        (A.phase1 n d ⟨P.G₀.encode d pk.base, P.G₁.encode d pk.key⟩)) qs)).bind fun p =>
      k ((if h : p.1.xStar < B then
        (⟨(p.1.xStar : ZMod (P.G₀.order d)), mem_dyDomain_of_lt h⟩, some p.1.stateWord)
      else
        (⟨0, zero_mem_dyDomain hB⟩, none)), p.2) := by
  dsimp only [typedAdaptiveAdversary, VRF.runLogged] at k ⊢
  simp only [ProbOracleComp.runState_bind, StateT.run_bind, ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg _ (funext fun ⟨choice, log⟩ => ?_)
  by_cases hlt : choice.xStar < B <;>
    simp [hlt, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]

private lemma runState_dyVrfSimOracle_true {α : Type} (P : PairingGroupFamily) (B : ℕ)
    (d : P.G₀.Desc) (xGuess r : ℕ) (powersWords : List (List Bool))
    (prog : FunctionOracleComp Unit α) (k : α × Bool → Game)
    (hk : ∀ a, k (a, true) = PMF.pure false) :
    (ProbComp.eval ((prog.runState
        (dyVrfSimOracle P B d xGuess r powersWords)).run true)).bind k = PMF.pure false := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      hk]
  | sample_bind m cont ih =>
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_bind]
    simp_rw [ih]
    exact PMF.bind_const _ _
  | query_bind req cont ih =>
    rcases req with ⟨⟨⟩, reqBits⟩
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
    dsimp only [StateT.run, dyVrfSimOracle]
    split_ifs <;> (rw [pure_bind]; exact ih _)

private lemma runGuard_adaptFunctionOracle_eq_runState_sim {α : Type} (P : PairingGroupFamily)
    (d : P.G₀.Desc) {B xStar : ℕ} (hBq : B ≤ P.G₀.order d) (hxStar : xStar < B)
    (r : ℕ) (powersWords : List (List Bool))
    (O : {x : dyDomain (P.G₀.order d) B //
      x ≠ ⟨(xStar : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hxStar⟩} →
      ProbComp (P.GT.Carrier d × P.G₀.Carrier d))
    (hO : ∀ (xq : ℕ) (hlt : xq < B) (hne : xq ≠ xStar),
      let xD : dyDomain (P.G₀.order d) B := ⟨(xq : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hlt⟩
      let hneD : xD ≠ ⟨(xStar : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hxStar⟩ :=
        fun h => hne ((natCast_eq_iff_of_lt hBq hlt hxStar).mp (congrArg Subtype.val h))
      ∃ y π, O ⟨xD, hneD⟩ = pure (y, π) ∧
        encWordEvalOutput ⟨P.GT.encode d y, P.G₀.encode d π⟩ =
          dyVrfSimReply P B d xStar r powersWords xq)
    (prog : FunctionOracleComp Unit α) (k : α → Game) :
    (ProbComp.eval ((prog.runState (dyVrfSimOracle P B d xStar r powersWords)).run false)).bind
      (fun p => if p.2 then PMF.pure false else k p.1) =
    (ProbComp.eval (VRF.runGuard
      ⟨(xStar : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hxStar⟩ O
      (adaptFunctionOracle P d B prog))).bind
      (fun o => Option.elim o (PMF.pure false) k) := by
  let xStarD : dyDomain (P.G₀.order d) B :=
    ⟨(xStar : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hxStar⟩
  change _ = (ProbComp.eval (VRF.runGuard xStarD O (adaptFunctionOracle P d B prog))).bind _
  induction prog using ProbOracleComp.induction with
  | pure a =>
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, adaptFunctionOracle,
      OracleComp.interpret_pure, VRF.runGuard, OptionT.run_pure, ProbComp.eval_pure,
      PMF.pure_bind, Bool.false_eq_true, ↓reduceIte, Option.elim_some]
  | sample_bind m cont ih =>
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind, adaptFunctionOracle_sample_bind,
      VRF.runGuard_sample_unifFin_bind, ProbComp.eval_bind, PMF.bind_bind]
    exact congrArg _ (funext ih)
  | query_bind req cont ih =>
    rcases req with ⟨⟨⟩, reqBits⟩
    rw [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      adaptFunctionOracle_query_bind]
    dsimp only [StateT.run, dyVrfSimOracle]
    by_cases hlt : ofBits reqBits < B
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, VRF.runGuard_query_bind]
      by_cases heq : ofBits reqBits = xStar
      · have hEqD : (⟨(ofBits reqBits : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hlt⟩ :
            dyDomain (P.G₀.order d) B) = xStarD := Subtype.ext (by simp [xStarD, heq])
        simp only [beq_iff_eq.mpr heq, ↓reduceIte, hEqD, ↓reduceDIte, pure_bind, ProbComp.eval_pure,
          PMF.pure_bind, Option.elim_none]
        exact runState_dyVrfSimOracle_true _ _ _ _ _ _ _ _ (fun _ => rfl)
      · have hneD : (⟨(ofBits reqBits : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hlt⟩ :
            dyDomain (P.G₀.order d) B) ≠ xStarD :=
          fun h => heq ((natCast_eq_iff_of_lt hBq hlt hxStar).mp (congrArg Subtype.val h))
        obtain ⟨y, π, hOeq, hrep⟩ := hO (ofBits reqBits) hlt heq
        simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte, hneD, ↓reduceDIte,
          hOeq, pure_bind, hrep]
        exact ih (dyVrfSimReply P B d xStar r powersWords (ofBits reqBits))
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, pure_bind]
      exact ih []

private lemma runWithout_adaptFunctionOracle_eq_runState_sim (P : PairingGroupFamily)
    (d : P.G₀.Desc) {B xStar : ℕ} (hBq : B ≤ P.G₀.order d) (hxStar : xStar < B)
    (r : ℕ) (powersWords : List (List Bool))
    (O : {x : dyDomain (P.G₀.order d) B //
      x ≠ ⟨(xStar : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hxStar⟩} →
      ProbComp (P.GT.Carrier d × P.G₀.Carrier d))
    (hO : ∀ (xq : ℕ) (hlt : xq < B) (hne : xq ≠ xStar),
      let xD : dyDomain (P.G₀.order d) B := ⟨(xq : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hlt⟩
      let hneD : xD ≠ ⟨(xStar : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hxStar⟩ :=
        fun h => hne ((natCast_eq_iff_of_lt hBq hlt hxStar).mp (congrArg Subtype.val h))
      ∃ y π, O ⟨xD, hneD⟩ = pure (y, π) ∧
        encWordEvalOutput ⟨P.GT.encode d y, P.G₀.encode d π⟩ =
          dyVrfSimReply P B d xStar r powersWords xq)
    (prog : FunctionOracleComp Unit Bool) :
    (ProbComp.eval ((prog.runState (dyVrfSimOracle P B d xStar r powersWords)).run false)).bind
      (fun p => PMF.pure (if p.2 then false else p.1)) =
    ProbComp.eval (VRF.runWithout
      ⟨(xStar : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hxStar⟩ O
      (adaptFunctionOracle P d B prog)) := by
  have hL : (fun p : Bool × Bool => PMF.pure (if p.2 then false else p.1)) =
      fun p => if p.2 then PMF.pure false else PMF.pure p.1 :=
    funext fun ⟨_, b⟩ => by cases b <;> rfl
  have hR : (PMF.pure ∘ fun o : Option Bool => o.getD false) =
      fun o => Option.elim o (PMF.pure false) PMF.pure :=
    funext fun o => by cases o <;> rfl
  rw [hL, VRF.runWithout, ProbComp.eval_map, ← PMF.bind_pure_comp, hR]
  exact runGuard_adaptFunctionOracle_eq_runState_sim P d hBq hxStar r powersWords O hO prog PMF.pure

private lemma sim_words_match_typed (P : PairingGroupFamily) {B : ℕ → ℕ}
    (x : QDBDHIInput P) {xStar r : ℕ}
    (hBq : B x.secParam ≤ P.G₀.order x.groupParameters) (hx : xStar < B x.secParam) :
    let d := x.groupParameters
    let q := P.G₀.order d
    let evalPow (f : Polynomial (ZMod q)) : P.G₀.Carrier d :=
      ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • x.powers₀.getD i 0
    let D := dyDomain q (B x.secParam)
    let f : Polynomial (ZMod q) :=
      ∏ y ∈ D.erase (xStar : ZMod q), (Polynomial.X + Polynomial.C (y - (xStar : ZMod q)))
    let simOracle : {y : D // y ≠ ⟨(xStar : ZMod q), mem_dyDomain_of_lt hx⟩} →
        ProbComp (P.GT.Carrier d × P.G₀.Carrier d) :=
      fun ⟨⟨y, _⟩, _⟩ =>
        let π := (r : ZMod q) • evalPow (∏ z ∈ (D.erase (xStar : ZMod q)).erase y,
          (Polynomial.X + Polynomial.C (z - (xStar : ZMod q))))
        pure (P.pair d π (P.G₁.generator d), π)
    dyVrfSimPublicKey P B x xStar r =
      ⟨P.G₀.encode d ((r : ZMod q) • evalPow f),
       P.G₁.encode d (x.leftOne - (xStar : ZMod q) • P.G₁.generator d)⟩ ∧
    dyVrfSimChallengeWord P B x xStar r =
      P.GT.encode d ((r : ZMod q) • (P.pair d (evalPow f.divX) (P.G₁.generator d) +
        f.eval 0 • x.targetChallenge)) ∧
    ∀ (xq : ℕ) (hlt : xq < B x.secParam) (hne : xq ≠ xStar),
      let xD : D := ⟨(xq : ZMod q), mem_dyDomain_of_lt hlt⟩
      let hneD : xD ≠ ⟨(xStar : ZMod q), mem_dyDomain_of_lt hx⟩ :=
        fun h => hne ((natCast_eq_iff_of_lt hBq hlt hx).mp (congrArg Subtype.val h))
      ∃ y π', simOracle ⟨xD, hneD⟩ = pure (y, π') ∧
        encWordEvalOutput ⟨P.GT.encode d y, P.G₀.encode d π'⟩ =
          dyVrfSimReply P (B x.secParam) d xStar r (x.powers₀.map (P.G₀.encode d)) xq := by
  let d := x.groupParameters
  let q := P.G₀.order d
  have : NeZero q := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hpoly := ofCoeffList_shiftedLinearPoly_eq_dyPoly (q := q) hBq hx none (fun _ h => by cases h)
  have ⟨hhead, htail⟩ := headD_and_tail_shiftedLinearPoly (q := q) hBq hx
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [dyVrfSimPublicKey]
    rw [evalPowers_map_encode_eq, hpoly, P.G₀.smul_encode, P.G₁.smul_encode, P.G₁.add_encode,
      ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, neg_smul, ← sub_eq_add_neg]
  · dsimp only [dyVrfSimChallengeWord]
    rw [evalPowers_map_encode_eq, htail, P.pairEncoded_encode, P.GT.smul_encode, P.GT.smul_encode,
      P.GT.add_encode, ZMod.natCast_mod, Nat.cast_mul, hhead, smul_add, smul_smul, add_comm]
  · intro xq hxq _
    refine ⟨_, _, rfl, ?_⟩
    dsimp only [dyVrfSimReply]
    rw [Nat.min_eq_right hxq.le, evalPowers_map_encode_eq,
      ofCoeffList_shiftedLinearPoly_eq_dyPoly (q := q) hBq hx (some xq)
        (fun _ h => Option.some.inj h ▸ hxq),
      P.G₀.smul_encode, P.pairEncoded_encode]

private lemma eval_dyWordSelectiveBody_eq (P : PairingGroupFamily) (B xStar : ℕ → ℕ)
    (A : SelectiveWordVRFAdversary P) (x : QDBDHIInput P) :
    ProbComp.eval (dyWordSelectiveBody P B xStar A x) =
      ProbComp.eval (dyWordSelectiveToQDBDHI P B xStar A x.secParam x.groupParameters
        x.powers₀ x.leftOne x.targetChallenge) := by
  let _ : Fact (P.G₀.order x.groupParameters).Prime := ⟨P.G₀.prime_order x.groupParameters⟩
  by_cases hcond : 0 < B x.secParam ∧ B x.secParam ≤ P.G₀.order x.groupParameters ∧
      xStar x.secParam < B x.secParam
  · obtain ⟨hpos, hBq, hx⟩ := hcond
    simp only [dyWordSelectiveBody, dyWordSelectiveToQDBDHI, hpos, hBq, hx, and_self, ↓reduceDIte,
      decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.min_eq_right hx.le, eval_dySelectiveToQDBDHI, PrimeOrderGroupFamily.sampleNonzeroExpUnit,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hrne := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp x.secParam x.groupParameters hr
    simp only [hrne, ↓reduceDIte, Units.val_mk0, dyWordSelectiveSimWithR, ProbComp.eval_bind,
      ProbComp.eval_pure]
    obtain ⟨hpk, hy, horacle⟩ := sim_words_match_typed P (B := B) x (r := r) hBq hx
    rw [hpk, hy]
    exact runWithout_adaptFunctionOracle_eq_runState_sim P x.groupParameters hBq hx r _ _
      (fun xq hlt hne => horacle xq hlt hne) _
  · simp only [dyWordSelectiveBody, dyWordSelectiveToQDBDHI, hcond, ↓reduceDIte]
    split_ifs with h
    · rfl
    · simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, Bool.and_eq_true,
        decide_eq_true_eq] at h
      exact absurd ⟨h.1.1, h.1.2, h.2⟩ hcond

private lemma eval_dyWordAdaptiveSimWithR_of_sim (P : PairingGroupFamily)
    (B : ℕ → ℕ) (A : TwoStageWordVRFAdversary P)
    (x : QDBDHIInput P) {xGuess r : ℕ}
    (hpos : 0 < B x.secParam) (hBq : B x.secParam ≤ P.G₀.order x.groupParameters)
    (hx : xGuess < B x.secParam)
    (pk' : DYPublicKey P x.groupParameters) (yStar : P.GT.Carrier x.groupParameters)
    (O : {y : dyDomain (P.G₀.order x.groupParameters) (B x.secParam) //
      y ≠ ⟨(xGuess : ZMod (P.G₀.order x.groupParameters)), mem_dyDomain_of_lt hx⟩} →
      ProbComp (P.GT.Carrier x.groupParameters × P.G₀.Carrier x.groupParameters))
    (hpk : dyVrfSimPublicKey P B x xGuess r =
      ⟨P.G₀.encode x.groupParameters pk'.base, P.G₁.encode x.groupParameters pk'.key⟩)
    (hy : dyVrfSimChallengeWord P B x xGuess r = P.GT.encode x.groupParameters yStar)
    (hO : ∀ (xq : ℕ) (hlt : xq < B x.secParam) (hne : xq ≠ xGuess),
      let xD : dyDomain (P.G₀.order x.groupParameters) (B x.secParam) :=
        ⟨(xq : ZMod (P.G₀.order x.groupParameters)), mem_dyDomain_of_lt hlt⟩
      let hneD : xD ≠ ⟨(xGuess : ZMod (P.G₀.order x.groupParameters)), mem_dyDomain_of_lt hx⟩ :=
        fun h => hne ((natCast_eq_iff_of_lt hBq hlt hx).mp (congrArg Subtype.val h))
      ∃ y π, O ⟨xD, hneD⟩ = pure (y, π) ∧
        encWordEvalOutput ⟨P.GT.encode x.groupParameters y, P.G₀.encode x.groupParameters π⟩ =
          dyVrfSimReply P (B x.secParam) x.groupParameters xGuess r
            (x.powers₀.map (P.G₀.encode x.groupParameters)) xq) :
    ProbComp.eval (dyWordAdaptiveSimWithR P B A ⟨x, xGuess, r⟩) =
    ProbComp.eval (VRF.runWithout
      ⟨(xGuess : ZMod (P.G₀.order x.groupParameters)), mem_dyDomain_of_lt hx⟩ O
      (VRF.adaptiveToSelective
        ⟨(xGuess : ZMod (P.G₀.order x.groupParameters)), mem_dyDomain_of_lt hx⟩
        (typedAdaptiveAdversary P x.groupParameters (B x.secParam) hpos x.secParam A)
        pk' yStar)) := by
  let c : SimCaller P := ⟨x, xGuess, r⟩
  simp only [dyWordAdaptiveSimWithR, ProbComp.eval_bind]
  rw [show (fun res => ProbComp.eval (dyWordAdaptiveSimPhase2 P B A c res)) =
        fun p => if p.2 then PMF.pure false
          else ProbComp.eval (dyWordAdaptiveSimPhase2 P B A c (p.1, false)) from
      funext fun ⟨_, b⟩ => by cases b <;> simp [dyWordAdaptiveSimPhase2],
    hpk, runGuard_adaptFunctionOracle_eq_runState_sim P x.groupParameters hBq hx r _ O hO _
      (fun res => ProbComp.eval (dyWordAdaptiveSimPhase2 P B A c (res, false)))]
  simp only [VRF.runWithout, VRF.adaptiveToSelective, typedAdaptiveAdversary, bind_assoc,
    VRF.runGuard_bind, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
  refine congrArg _ (funext fun opt => ?_)
  cases opt with
  | none => simp
  | some choice =>
    simp only [Option.elim_some, dyWordAdaptiveSimPhase2, c, Bool.false_or]
    by_cases hlt : choice.xStar < B x.secParam
    · simp only [hlt, ↓reduceDIte, decide_true, Bool.not_true, Bool.false_or, pure_bind,
        VRF.runGuard, OracleComp.interpret_pure, OptionT.run_pure]
      by_cases heq : choice.xStar = xGuess
      · simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, ProbComp.eval_pure, hy]
        exact (runWithout_adaptFunctionOracle_eq_runState_sim P x.groupParameters hBq hx r _ O
          hO _).trans (by simp only [VRF.runWithout, VRF.runGuard, ProbComp.eval_map])
      · simp [heq, mt (natCast_eq_iff_of_lt hBq hlt hx).mp heq]
    · simp only [hlt, ↓reduceDIte, decide_false, Bool.not_false, Bool.true_or, ↓reduceIte,
        VRF.runGuard, OracleComp.interpret_pure, OptionT.run_pure, pure_bind, ProbComp.eval_pure]
      split_ifs <;> simp [OracleComp.interpret_pure, OptionT.run_pure]

private lemma eval_dyWordAdaptiveSimWithR_eq (P : PairingGroupFamily)
    (B : ℕ → ℕ) (A : TwoStageWordVRFAdversary P)
    (x : QDBDHIInput P) {xGuess : ℕ}
    (hpos : 0 < B x.secParam) (hBq : B x.secParam ≤ P.G₀.order x.groupParameters)
    (hx : xGuess < B x.secParam) :
    (ProbComp.eval (P.G₀.sampleNonzeroExp x.secParam x.groupParameters)).bind (fun r =>
      ProbComp.eval (dyWordAdaptiveSimWithR P B A ⟨x, xGuess, r⟩)) =
    ProbComp.eval (dySelectiveToQDBDHI P x.groupParameters
      (dyDomain (P.G₀.order x.groupParameters) (B x.secParam))
      ⟨(xGuess : ZMod (P.G₀.order x.groupParameters)), mem_dyDomain_of_lt hx⟩
      (VRF.adaptiveToSelective
        ⟨(xGuess : ZMod (P.G₀.order x.groupParameters)), mem_dyDomain_of_lt hx⟩
        (typedAdaptiveAdversary P x.groupParameters (B x.secParam) hpos x.secParam A))
      (P.G₀.sampleNonzeroExpUnit x.secParam x.groupParameters) x.secParam x.groupParameters
      x.powers₀ x.leftOne x.targetChallenge) := by
  let _ : Fact (P.G₀.order x.groupParameters).Prime := ⟨P.G₀.prime_order x.groupParameters⟩
  rw [eval_dySelectiveToQDBDHI]
  simp only [PrimeOrderGroupFamily.sampleNonzeroExpUnit, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hrne := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp x.secParam x.groupParameters hr
  obtain ⟨hpk, hy, horacle⟩ := sim_words_match_typed P (B := B) x (r := r) hBq hx
  simp only [hrne, ↓reduceDIte, Units.val_mk0]
  exact eval_dyWordAdaptiveSimWithR_of_sim P B A x hpos hBq hx _ _ _ hpk hy horacle

private lemma eval_sampleDyadicIndex_bind_ite_true {B : ℕ} (hpos : 0 < B) (g : Game) :
    ((ProbComp.eval (ProbComp.sampleDyadicIndex (B - 1))).bind fun i =>
      if i < B then g else PMF.pure false) true =
    ((B : ℝ≥0∞) * (dyadicSize (B - 1) : ℝ≥0∞)⁻¹) * g true := by
  have hBM : B ≤ dyadicSize (B - 1) := by have := lt_dyadicSize (B - 1); omega
  simp only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def, PMF.bind_apply,
    tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
  have hite : ∀ i : Fin (dyadicSize (B - 1)),
      (if i.val < B then g else PMF.pure false) true = if i.val < B then g true else 0 :=
    fun _ => by split_ifs <;> simp
  simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Fin.card_filter_val_lt, Nat.min_eq_right hBM, ← mul_assoc,
    mul_comm (dyadicSize (B - 1) : ℝ≥0∞)⁻¹]

private lemma bind_sampleDyadicIndex_eq_bind_uniform {q B : ℕ} (hpos : 0 < B) (hBq : B ≤ q)
    (f : dyDomain q B → Game) :
    letI : Nonempty (dyDomain q B) := Finset.nonempty_coe_sort.mpr (dyDomain_nonempty hpos)
    (ProbComp.eval (ProbComp.sampleDyadicIndex (B - 1))).bind (fun i =>
      if h : i < B then f ⟨(i : ZMod q), mem_dyDomain_of_lt h⟩ else PMF.pure false) =
    (ProbComp.eval (ProbComp.sampleDyadicIndex (B - 1))).bind fun i =>
      if i < B then (PMF.uniformOfFintype (dyDomain q B)).bind f else PMF.pure false := by
  let _ : Nonempty (dyDomain q B) := Finset.nonempty_coe_sort.mpr (dyDomain_nonempty hpos)
  apply Probability.PMF.ext_bool
  rw [eval_sampleDyadicIndex_bind_ite_true hpos]
  have hBM : B ≤ dyadicSize (B - 1) := by have := lt_dyadicSize (B - 1); omega
  simp only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def, PMF.bind_apply,
    tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, Fintype.card_coe, card_dyDomain hBq,
    ← Finset.mul_sum, mul_comm (B : ℝ≥0∞) (dyadicSize (B - 1) : ℝ≥0∞)⁻¹, mul_assoc]
  congr 1
  let g : ZMod q → ℝ≥0∞ := fun x => if h : x ∈ dyDomain q B then f ⟨x, h⟩ true else 0
  have himg : (Finset.univ.filter fun i : Fin (dyadicSize (B - 1)) => i.val < B).image Fin.val =
      Finset.range B := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨⟨j, lt_of_lt_of_le hj hBM⟩, hj, rfl⟩⟩
  rw [Finset.sum_congr (g := fun i : Fin (dyadicSize (B - 1)) =>
        if i.val < B then g (i.val : ZMod q) else 0) rfl fun i _ => by
      by_cases h : i.val < B <;> simp [g, h, mem_dyDomain_of_lt],
    Finset.sum_ite, Finset.sum_const_zero, add_zero, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top B), one_mul,
    show (∑ x : dyDomain q B, f x true) = ∑ x ∈ dyDomain q B, g x from by
      simpa [g] using Finset.sum_coe_sort (dyDomain q B) g,
    dyDomain, Finset.sum_image fun a ha b hb h =>
      (natCast_eq_iff_of_lt hBq (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)).mp h,
    ← himg, Finset.sum_image fun _ _ _ _ h => Fin.ext h]

private lemma eval_dyWordAdaptiveBody_eq (P : PairingGroupFamily)
    (B : ℕ → ℕ) (A : TwoStageWordVRFAdversary P) (x : QDBDHIInput P) :
    ProbComp.eval (dyWordAdaptiveBody P B A x) =
      ProbComp.eval (dyWordAdaptiveToQDBDHI P B A x.secParam x.groupParameters
        x.powers₀ x.leftOne x.targetChallenge) := by
  by_cases hcond : 0 < B x.secParam ∧ B x.secParam ≤ P.G₀.order x.groupParameters
  · obtain ⟨hpos, hBq⟩ := hcond
    let _ : Nonempty (dyDomain (P.G₀.order x.groupParameters) (B x.secParam)) :=
      Finset.nonempty_coe_sort.mpr (dyDomain_nonempty hpos)
    simp only [dyWordAdaptiveBody, dyWordAdaptiveToQDBDHI, dyWordAdaptiveWithGuess, hpos, hBq,
      and_self, ↓reduceDIte, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind]
    simp_rw [apply_ite ProbComp.eval, eval_dyAdaptiveToQDBDHI, ProbComp.eval_pure]
    rw [← bind_sampleDyadicIndex_eq_bind_uniform hpos hBq]
    refine congrArg _ (funext fun xGuess => ?_)
    by_cases hx : xGuess < B x.secParam
    · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
        ProbComp.eval_bind]
      exact eval_dyWordAdaptiveSimWithR_eq P B A x hpos hBq hx
    · simp [hx]
  · simp only [dyWordAdaptiveBody, dyWordAdaptiveToQDBDHI, hcond, ↓reduceDIte]
    split_ifs with h
    · rfl
    · simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, Bool.and_eq_true,
        decide_eq_true_eq] at h
      exact absurd h hcond

private lemma isPPTOn_dyWordSelectiveSimWithR (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : SelectiveWordVRFAdversary P} (hA : A.IsPPT) :
    IsPPTOn (simCallerEnc P) encBool (dyWordSelectiveSimWithR P B A) := by
  have _ := computableInPolyTime_dyVrfSimPublicKey P hB
  have _ := computableInPolyTime_dyVrfSimChallengeWord P hB
  have hrun := isPPTOn_runState_dyVrfSimOracle P hB hA .id'
    (prepare := fun c : SimCaller P =>
      ⟨c.input.secParam, c.input.groupParameters,
        dyVrfSimPublicKey P B c.input c.xGuess c.r,
        dyVrfSimChallengeWord P B c.input c.xGuess c.r⟩)
    (by realize_ppt)
  exact (hrun.map (f := fun p : Bool × Bool => if p.2 then false else p.1)
    (by realize_ppt)).congr fun c => by
      simp only [dyWordSelectiveSimWithR, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure, ← PMF.bind_pure_comp, Function.comp_def]

/-- `dyWordSelectiveToQDBDHI P B xStar A` is uniform strict PPT whenever `B` is computable in
polynomial time in unary, `xStar` is computable in polynomial time in binary, and `A` satisfies
`SelectiveWordVRFAdversary.IsPPT`. -/
theorem isPPT_dyWordSelectiveToQDBDHI (P : PairingGroupFamily) {B xStar : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hxStar : ComputableInPolyTime xStar encUnary encNat)
    {A : SelectiveWordVRFAdversary P} (hA : A.IsPPT) :
    (dyWordSelectiveToQDBDHI P B xStar A).IsPPT := by
  have _ : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat
      (fun p => P.G₀.sampleNonzeroExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleNonzeroExp (by realize_ppt) (by realize_ppt)
  have hmin : ComputableInPolyTime
      (fun p : QDBDHIInput P × ℕ =>
        (⟨p.1, min (B p.1.secParam) (xStar p.1.secParam), p.2⟩ : SimCaller P))
      (encProd P.encQDBDHIInput encNat) (simCallerEnc P) :=
    simCallerEnc_mk_polyTime P (by realize_ppt)
      (ComputableInPolyTime.binary_min_unary' (by realize_ppt) (by realize_ppt)) (by realize_ppt)
  have _ := (isPPTOn_dyWordSelectiveSimWithR P hB hA).preprocess hmin
  have hbody : IsPPTOn P.encQDBDHIInput encBool (dyWordSelectiveBody P B xStar A) := by
    unfold dyWordSelectiveBody
    exact IsPPTOn.cond (by realize_ppt) (by realize_ppt)
      (IsPPTOn.bind_with (by realize_ppt) (by realize_ppt))
  exact hbody.congr (eval_dyWordSelectiveBody_eq P B xStar A)

private lemma isPPTOn_dyWordAdaptiveSimWithR (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : TwoStageWordVRFAdversary P} (hA : A.IsPPT) :
    IsPPTOn (simCallerEnc P) encBool (dyWordAdaptiveSimWithR P B A) := by
  have _ := computableInPolyTime_dyVrfSimPublicKey P hB
  have _ := computableInPolyTime_dyVrfSimChallengeWord P hB
  have hphase1 := isPPTOn_runState_dyVrfSimOracle P hB hA.phase1 .id'
    (prepare := fun c : SimCaller P =>
      ⟨c.input.secParam, c.input.groupParameters, dyVrfSimPublicKey P B c.input c.xGuess c.r⟩)
    (by realize_ppt)
  have hphase2Run := isPPTOn_runState_dyVrfSimOracle P hB hA.phase2
    (encγ := encProd (simCallerEnc P) (encProd encWordChoice encBool))
    (caller := fun p : SimCaller P × WordChoice × Bool => p.1) (by realize_ppt)
    (prepare := fun p : SimCaller P × WordChoice × Bool =>
      ⟨p.1.input.secParam, dyVrfSimChallengeWord P B p.1.input p.1.xGuess p.1.r, p.2.1.stateWord⟩)
    (by realize_ppt)
  have hphase2 : IsPPTOn (encProd (simCallerEnc P) (encProd encWordChoice encBool)) encBool
      (fun p => dyWordAdaptiveSimPhase2 P B A p.1 p.2) := by
    dsimp only [dyWordAdaptiveSimPhase2]
    refine IsPPTOn.cond (by realize_ppt) (by realize_ppt) ?_
    exact (hphase2Run.map (f := fun p : Bool × Bool => if p.2 then false else p.1)
      (by realize_ppt)).congr fun p => by
        simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
          ← PMF.bind_pure_comp, Function.comp_def]
  exact IsPPTOn.bind_with hphase1 hphase2

/-- `dyWordAdaptiveToQDBDHI P B A` is uniform strict PPT whenever `B` is computable in polynomial
time in unary and `A` satisfies `TwoStageWordVRFAdversary.IsPPT`. -/
theorem isPPT_dyWordAdaptiveToQDBDHI (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : TwoStageWordVRFAdversary P} (hA : A.IsPPT) :
    (dyWordAdaptiveToQDBDHI P B A).IsPPT := by
  have _ : IsPPTOn encUnary encUnary ProbComp.sampleDyadicIndex :=
    isPPTOn_sampleDyadicIndex (by realize_ppt)
  have _ : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat
      (fun p => P.G₀.sampleNonzeroExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleNonzeroExp (by realize_ppt) (by realize_ppt)
  have _ : IsPPTOn (encProd (encProd P.encQDBDHIInput encUnary) encNat) encBool
      (fun p : (QDBDHIInput P × ℕ) × ℕ => dyWordAdaptiveSimWithR P B A ⟨p.1.1, p.1.2, p.2⟩) :=
    (isPPTOn_dyWordAdaptiveSimWithR P hB hA).preprocess (by realize_ppt)
  have _ : IsPPTOn (encProd P.encQDBDHIInput encUnary) encBool
      (fun p : QDBDHIInput P × ℕ => dyWordAdaptiveWithGuess P B A p.1 p.2) :=
    IsPPTOn.bind_with (by realize_ppt) (by realize_ppt)
  have hbody : IsPPTOn P.encQDBDHIInput encBool (dyWordAdaptiveBody P B A) := by
    unfold dyWordAdaptiveBody
    exact IsPPTOn.cond (by realize_ppt) (by realize_ppt)
      (IsPPTOn.bind_with (by realize_ppt) (IsPPTOn.cond (by realize_ppt) (by realize_ppt)
        (by realize_ppt)))
  exact hbody.congr (eval_dyWordAdaptiveBody_eq P B A)

/-! ### Bridging word-level VRF games to typed `dyVRFOn` games -/

private lemma runState_dyVrfOracle_eq_runLogged {α : Type} (P : PairingGroupFamily)
    (d : P.G₀.Desc) {B : ℕ} (hBq : B ≤ P.G₀.order d)
    (r : (ZMod (P.G₀.order d))ˣ) (s : ZMod (P.G₀.order d))
    (hnobad : ∀ j < B, s + (j : ZMod (P.G₀.order d)) ≠ 0)
    (prog : FunctionOracleComp Unit α) (qs : List ℕ) (qsD : List (dyDomain (P.G₀.order d) B))
    (hqs : ∀ x (hx : x < B), x ∈ qs ↔ ⟨(x : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hx⟩ ∈ qsD)
    (fW : α × List ℕ → Game) (fT : α × List (dyDomain (P.G₀.order d) B) → Game)
    (hf : ∀ a log logD,
      (∀ x (hx : x < B), x ∈ log ↔ ⟨(x : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hx⟩ ∈ logD) →
      fW (a, log) = fT (a, logD)) :
    let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
    let skW : WordSecretKey := ⟨(r : ZMod (P.G₀.order d)).val, s.val⟩
    let pkW : WordPublicKey := ⟨P.G₀.encode d g₀', P.G₁.encode d (s • P.G₁.generator d)⟩
    let skT : DYSecretKey P d := ⟨g₀', s⟩
    (ProbComp.eval ((prog.runState (dyVrfOracle P B d skW pkW)).run qs)).bind fW =
    (ProbComp.eval (VRF.runLogged ((dyVRFOn P d (dyDomain (P.G₀.order d) B)).eval skT)
      (adaptFunctionOracle P d B prog) qsD)).bind fT := by
  intro g₀' skW pkW skT
  induction prog using ProbOracleComp.induction generalizing qs qsD with
  | pure a =>
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, adaptFunctionOracle,
      OracleComp.interpret_pure, VRF.runLogged, ProbComp.eval_pure, PMF.pure_bind]
    exact hf a qs qsD hqs
  | sample_bind m cont ih =>
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind, adaptFunctionOracle_sample_bind,
      VRF.runLogged, ProbComp.eval_bind, PMF.bind_bind]
    exact congrArg _ (funext fun i => ih i qs qsD hqs)
  | query_bind req cont ih =>
    rcases req with ⟨⟨⟩, reqBits⟩
    rw [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      adaptFunctionOracle_query_bind]
    dsimp only [StateT.run, dyVrfOracle]
    by_cases hlt : ofBits reqBits < B
    · have hltq : ofBits reqBits < P.G₀.order d := lt_of_lt_of_le hlt hBq
      have hs0 : s ≠ 0 := by simpa using hnobad 0 (Nat.zero_lt_of_lt hlt)
      have hne : s + (ofBits reqBits : ZMod (P.G₀.order d)) ≠ 0 := hnobad _ hlt
      have hev := dyWordEvalWithProof_eq_evalWithProof P d skW g₀'
        (P.G₁.encode d (s • P.G₁.generator d)) (ofBits reqBits)
      rw [show (skW.secretExp : ZMod (P.G₀.order d)) = s from ZMod.natCast_zmod_val s] at hev
      simp only [hltq, ne_eq, hs0, not_false_eq_true, and_self, ↓reduceIte,
        Params.evalWithProof, hne, Option.map_some] at hev
      have hqs' : ∀ x (hx : x < B), x ∈ ofBits reqBits :: qs ↔
          ⟨(x : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hx⟩ ∈
            ⟨(ofBits reqBits : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hlt⟩ :: qsD := by
        intro x hx
        simp only [List.mem_cons, Subtype.mk.injEq, natCast_eq_iff_of_lt hBq hx hlt, hqs x hx]
      rw [VRF.runLogged]
      simp only [hlt, hltq, decide_true, Bool.and_self, ↓reduceIte, ↓reduceDIte, pkW, hev,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
      dsimp only [StateT.run, dyVRFOn, dyVRF, dyParams]
      rw [pure_bind, pure_bind]
      exact ih _ (ofBits reqBits :: qs) _ hqs'
    · simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
        pure_bind]
      exact ih [] qs qsD hqs

private lemma toZModUnit_natCast_spec {q : ℕ} (hq : q.Prime) {rRaw : ℕ} (hlt : rRaw < q) :
    letI : Fact q.Prime := ⟨hq⟩
    ((toZModUnit (rRaw : ZMod q) : ZMod q)).val = (if rRaw = 0 then 1 else rRaw) ∧
      ((if rRaw = 0 then 1 else rRaw : ℕ) : ZMod q) = (toZModUnit (rRaw : ZMod q) : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases h0 : rRaw = 0
  · subst h0
    have h1 : (1 : ZMod q).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hq.one_lt]
    simp [toZModUnit, h1]
  · have hne : (rRaw : ZMod q) ≠ 0 := fun hz =>
      h0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) hlt)
    have hval : (rRaw : ZMod q).val = rRaw := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp [h0, toZModUnit, hne, hval]

private lemma eval_dyWordKeyGen_bind_eq (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (k : WordKeyPair → Game) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    (ProbComp.eval (dyWordKeyGen P n d)).bind k =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δRaw =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun sRaw =>
          let r := toZModUnit (δRaw : ZMod (P.G₀.order d))
          let s : ZMod (P.G₀.order d) :=
            (toZModUnit (sRaw : ZMod (P.G₀.order d)) : ZMod (P.G₀.order d))
          k ⟨⟨(r : ZMod (P.G₀.order d)).val, s.val⟩,
            ⟨P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d),
             P.G₁.encode d (s • P.G₁.generator d)⟩⟩ := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [dyWordKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun δRaw hδ =>
    PMF.bind_congr_on_support _ _ _ fun sRaw hs => ?_
  obtain ⟨hval1, hcast1⟩ :=
    toZModUnit_natCast_spec (P.G₀.prime_order d) (P.G₀.lt_order_of_mem_support_sampleExp hδ)
  obtain ⟨hval2, hcast2⟩ :=
    toZModUnit_natCast_spec (P.G₀.prime_order d) (P.G₀.lt_order_of_mem_support_sampleExp hs)
  simp only [P.G₀.smul_encode, P.G₁.smul_encode, hval1, hval2, hcast1, hcast2]

private lemma advantage_dyWordKeyGen_eq_uniform_units (P : PairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (k : (ZMod (P.G₀.order d))ˣ → ZMod (P.G₀.order d) → Game) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    Game.advantage
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun δRaw =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun sRaw =>
          k (toZModUnit (δRaw : ZMod (P.G₀.order d))) (sRaw : ZMod (P.G₀.order d)))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun r =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s => k r s) ≤
      2 / 2 ^ n + (P.G₀.order d : ℝ≥0)⁻¹ := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have h1 := P.G₀.advantage_bind_sampleExp_pair_le n d fun δ s => k (toZModUnit δ) s
  have hsub : q - q.totient = 1 := by
    rw [Nat.totient_prime (P.G₀.prime_order d)]
    have := (P.G₀.prime_order d).two_le; omega
  have h2 := Game.advantage_bind_units_le q (fun δ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun s => k (toZModUnit δ) s)
  rw [show ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
      (PMF.uniformOfFintype (ZMod q)).bind fun s => k (toZModUnit (r : ZMod q)) s) =
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
      (PMF.uniformOfFintype (ZMod q)).bind fun s => k r s) from by
        congr 1; funext r; simp [toZModUnit, r.ne_zero],
    hsub, Nat.cast_one, one_div] at h2
  exact (Game.advantage_triangle _ _ _).trans (add_le_add h1 h2)

private noncomputable def evalChallengeWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (isRandom : Bool) (realWord : List Bool) : PMF (List Bool) :=
  if isRandom then
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
      PMF.pure (P.GT.encode d (β • P.GT.generator d))
  else PMF.pure realWord

private lemma eval_wordChallenge_run (P : PairingGroupFamily) (d : P.G₀.Desc)
    (isRandom : Bool) (sk : WordSecretKey) (pk : WordPublicKey) (x : ℕ)
    (k : List Bool → ProbComp Bool) :
    ProbComp.eval (match dyWordEvalWithProof P d sk pk x with
      | none => return false
      | some out => do
        let yStarWord ←
          if isRandom then do
            let β ← $ᵗ ZMod (P.G₀.order d)
            pure (P.GT.encode d (β • P.GT.generator d))
          else pure out.valueWord
        k yStarWord) =
    match dyWordEvalWithProof P d sk pk x with
    | none => PMF.pure false
    | some out =>
      (evalChallengeWord P d isRandom out.valueWord).bind fun w => ProbComp.eval (k w) := by
  cases dyWordEvalWithProof P d sk pk x with
  | none => exact ProbComp.eval_pure false
  | some out =>
    cases isRandom <;>
      simp [evalChallengeWord, ProbComp.eval_bind, ProbComp.eval_uniform]

private lemma bind_challengeWord_eq_bind_target (P : PairingGroupFamily) (d : P.G₀.Desc)
    (isRandom : Bool) (yReal : P.GT.Carrier d)
    (fW : List Bool → Game) (fT : P.GT.Carrier d → Game)
    (h : ∀ y : P.GT.Carrier d, fW (P.GT.encode d y) = fT y) :
    letI := P.fintypeGT d
    (evalChallengeWord P d isRandom (P.GT.encode d yReal)).bind fW =
    (if isRandom then PMF.uniformOfFintype (P.GT.Carrier d)
     else PMF.pure yReal).bind fT := by
  let _ := P.fintypeGT d
  cases isRandom with
  | false => simp [evalChallengeWord, h yReal]
  | true =>
    simp only [evalChallengeWord, ↓reduceIte, PMF.bind_bind, PMF.pure_bind]
    have hbij : Function.Bijective fun β : ZMod (P.G₀.order d) => β • P.GT.generator d :=
      P.GT.toFamily.smul_generator_bijective d
    exact PMF.uniformOfFintype_bind_bijective hbij fun β => h (β • P.GT.generator d)

private lemma advantage_dyWordKeyGen_vs_typed_keyGen (P : PairingGroupFamily)
    (B n : ℕ) (hpos : 0 < B) (d : P.G₀.Desc)
    (bodyW : WordKeyPair → Game)
    (bodyT : (ZMod (P.G₀.order d))ˣ → ZMod (P.G₀.order d) → Game)
    (hmatch : ∀ (r : (ZMod (P.G₀.order d))ˣ) (s : ZMod (P.G₀.order d)),
      (∀ j < B, s + (j : ZMod (P.G₀.order d)) ≠ 0) →
      let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
      bodyW ⟨⟨(r : ZMod (P.G₀.order d)).val, s.val⟩,
          ⟨P.G₀.encode d g₀', P.G₁.encode d (s • P.G₁.generator d)⟩⟩ = bodyT r s) :
    Game.advantage
      ((ProbComp.eval (dyWordKeyGen P n d)).bind bodyW)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun r =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s => bodyT r s) ≤
      2 / 2 ^ n + ((B : ℝ≥0) + 1) * (P.G₀.order d : ℝ≥0)⁻¹ := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  rw [eval_dyWordKeyGen_bind_eq]
  have h1 := advantage_dyWordKeyGen_eq_uniform_units P n d (fun r s =>
    let s' : ZMod q := (toZModUnit s : ZMod q)
    bodyW ⟨⟨(r : ZMod q).val, s'.val⟩,
      ⟨P.G₀.encode d ((r : ZMod q) • P.G₀.generator d), P.G₁.encode d (s' • P.G₁.generator d)⟩⟩)
  let bad : Finset (ZMod q) := (Finset.range B).image fun j : ℕ => -(j : ZMod q)
  have h2 :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).bind fun s =>
            let s' : ZMod q := (toZModUnit s : ZMod q)
            bodyW ⟨⟨(r : ZMod q).val, s'.val⟩,
              ⟨P.G₀.encode d ((r : ZMod q) • P.G₀.generator d),
               P.G₁.encode d (s' • P.G₁.generator d)⟩⟩)
        ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).bind fun s => bodyT r s) ≤
        (B : ℝ≥0) * (q : ℝ≥0)⁻¹ := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun r =>
      (Game.advantage_bind_uniformOfFintype_of_notMem_le bad _ _ fun s hs => ?_).trans ?_
    · have hnobad : ∀ j < B, s + (j : ZMod q) ≠ 0 := fun j hj h0 =>
        hs (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, (eq_neg_of_add_eq_zero_left h0).symm⟩)
      have hs0 : s ≠ 0 := by simpa using hnobad 0 hpos
      dsimp only
      rw [show (toZModUnit s : ZMod q) = s from by simp [toZModUnit, hs0]]
      exact hmatch r s hnobad
    · rw [ZMod.card, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))) zero_le
  exact (Game.advantage_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma pure_and_decide_congr (b : Bool) {p : Prop} {d₁ d₂ : Decidable p} :
    PMF.pure (b && @decide p d₁) = PMF.pure (b && @decide p d₂) :=
  congrArg (fun c => PMF.pure (b && c)) (decide_eq_decide.mpr Iff.rfl)

private lemma dyWordSelective_vs_typed_per_desc (P : PairingGroupFamily)
    (B xStar : ℕ → ℕ) (isRandom : Bool) (A : SelectiveWordVRFAdversary P)
    (n : ℕ) (d : P.G₀.Desc) (hBq : B n ≤ P.G₀.order d) (hx : xStar n < B n) :
    letI := P.fintypeGT d
    Game.advantage
      (ProbComp.eval (dyWordSelectiveExperiment P (B n) (xStar n) n isRandom A d))
      ((dyVRFOn P d (dyDomain (P.G₀.order d) (B n))).selectiveGame isRandom
        ⟨(xStar n : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hx⟩
        (typedSelectiveAdversary P d (B n) n A)) ≤
      2 / 2 ^ n + ((B n : ℝ≥0) + 1) * (P.G₀.order d : ℝ≥0)⁻¹ := by
  let _ := P.fintypeGT d
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let xStarD : dyDomain (P.G₀.order d) (B n) :=
    ⟨(xStar n : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hx⟩
  simp only [dyWordSelectiveExperiment, hx, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, VRF.selectiveGame, VRF.selectiveExperiment, dyVRFOn, dyVRF, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  simp_rw [eval_wordChallenge_run P d isRandom]
  refine advantage_dyWordKeyGen_vs_typed_keyGen P (B n) n (Nat.zero_lt_of_lt hx) d _ _
    fun r s hnobad => ?_
  let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
  have hxq : xStar n < P.G₀.order d := lt_of_lt_of_le hx hBq
  have hs0 : s ≠ 0 := by simpa using hnobad 0 (Nat.zero_lt_of_lt hx)
  have hev := dyWordEvalWithProof_eq_evalWithProof P d ⟨(r : ZMod (P.G₀.order d)).val, s.val⟩ g₀'
    (P.G₁.encode d (s • P.G₁.generator d)) (xStar n)
  rw [ZMod.natCast_zmod_val s] at hev
  simp only [hxq, ne_eq, hs0, not_false_eq_true, and_self, ↓reduceIte,
    Params.evalWithProof, hnobad _ hx, Option.map_some] at hev
  dsimp only
  rw [hev, show ∀ (f : P.GT.Carrier d → ProbComp Bool) (y : P.GT.Carrier d),
      ProbComp.eval (if isRandom then (ProbComp.uniform (P.GT.Carrier d) >>= f)
        else (pure y >>= f)) =
      (if isRandom then PMF.uniformOfFintype (P.GT.Carrier d) else PMF.pure y).bind
        (fun yStar => ProbComp.eval (f yStar)) from fun _ _ => by
        cases isRandom <;> simp [ProbComp.eval_bind, ProbComp.eval_uniform]]
  refine bind_challengeWord_eq_bind_target P d isRandom _ _ _ fun yStar => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [runState_dyVrfOracle_eq_runLogged P d hBq r s hnobad _ [] [] (fun _ _ => by simp)
    _ (fun ⟨b, logD⟩ => PMF.pure (b && decide (xStarD ∉ logD)))
    (fun _ _ _ hlog => by simp [hlog (xStar n) hx, xStarD])]
  have hfl := VRF.eval_runLogged_filter_eq_runWithout xStarD
    ((dyVRFOn P d (dyDomain (P.G₀.order d) (B n))).eval ⟨g₀', s⟩)
    (typedSelectiveAdversary P d (B n) n A ⟨g₀', s • P.G₁.generator d⟩ yStar) []
  simp only [List.not_mem_nil, ↓reduceIte, typedSelectiveAdversary, g₀'] at hfl
  exact (congrArg _ (funext fun ⟨b, _⟩ => pure_and_decide_congr b)).trans hfl

private lemma dyWordAdaptive_step_match (P : PairingGroupFamily)
    (B : ℕ → ℕ) (isRandom : Bool) (A : TwoStageWordVRFAdversary P)
    (n : ℕ) (d : P.G₀.Desc) (hpos : 0 < B n) (hBq : B n ≤ P.G₀.order d)
    (r : (ZMod (P.G₀.order d))ˣ) (s : ZMod (P.G₀.order d))
    (hnobad : ∀ j < B n, s + (j : ZMod (P.G₀.order d)) ≠ 0)
    (choice : WordChoice) (qs₁ : List ℕ) (qs₁D : List (dyDomain (P.G₀.order d) (B n)))
    (hqs₁ : ∀ x (hx : x < B n),
      x ∈ qs₁ ↔ ⟨(x : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hx⟩ ∈ qs₁D) :
    letI := P.fintypeGT d
    let q := P.G₀.order d
    let D := dyDomain q (B n)
    let g₀' := (r : ZMod q) • P.G₀.generator d
    let skW : WordSecretKey := ⟨(r : ZMod q).val, s.val⟩
    let pkW : WordPublicKey := ⟨P.G₀.encode d g₀', P.G₁.encode d (s • P.G₁.generator d)⟩
    let skT : DYSecretKey P d := ⟨g₀', s⟩
    (if !(choice.xStar < B n) then PMF.pure false
      else match dyWordEvalWithProof P d skW pkW choice.xStar with
        | none => PMF.pure false
        | some out =>
          (evalChallengeWord P d isRandom out.valueWord).bind fun yStarWord =>
            (ProbComp.eval (((A.phase2 n yStarWord choice.stateWord).runState
              (dyVrfOracle P (B n) d skW pkW)).run qs₁)).bind fun p =>
              PMF.pure (p.1 && decide (choice.xStar ∉ p.2))) =
    (let p : D × Option (List Bool) :=
        if h : choice.xStar < B n then
          (⟨(choice.xStar : ZMod q), mem_dyDomain_of_lt h⟩, some choice.stateWord)
        else (⟨0, zero_mem_dyDomain hpos⟩, none);
      (if isRandom then PMF.uniformOfFintype (P.GT.Carrier d)
        else PMF.pure ((dyVRFOn P d D).eval skT p.1).1).bind fun yStar =>
        (ProbComp.eval (VRF.runLogged ((dyVRFOn P d D).eval skT)
          ((typedAdaptiveAdversary P d (B n) hpos n A).phase2 yStar p.2) qs₁D)).bind
          fun r' => PMF.pure (r'.1 && decide (p.1 ∉ r'.2))) := by
  let _ := P.fintypeGT d
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q D g₀' skW pkW skT
  by_cases hlt : choice.xStar < B n
  · have hltq : choice.xStar < P.G₀.order d := lt_of_lt_of_le hlt hBq
    have hs0 : s ≠ 0 := by simpa using hnobad 0 hpos
    have hev := dyWordEvalWithProof_eq_evalWithProof P d skW g₀'
      (P.G₁.encode d (s • P.G₁.generator d)) choice.xStar
    rw [show (skW.secretExp : ZMod q) = s from ZMod.natCast_zmod_val s] at hev
    simp only [hlt, hltq, ne_eq, hs0, not_false_eq_true, and_self, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Params.evalWithProof, hnobad _ hlt,
      Option.map_some] at hev ⊢
    rw [hev]
    exact bind_challengeWord_eq_bind_target P d isRandom _ _ _ fun yStar =>
      runState_dyVrfOracle_eq_runLogged P d hBq r s hnobad _ qs₁ qs₁D hqs₁ _ _
        (fun _ _ _ hlog => by simp [hlog choice.xStar hlt])
  · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, ↓reduceDIte,
      typedAdaptiveAdversary, VRF.runLogged, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.pure_bind, Bool.false_and]
    cases isRandom <;> simp [PMF.bind_const]

private lemma dyWordAdaptive_vs_typed_per_desc (P : PairingGroupFamily)
    (B : ℕ → ℕ) (isRandom : Bool) (A : TwoStageWordVRFAdversary P)
    (n : ℕ) (d : P.G₀.Desc) (hpos : 0 < B n) (hBq : B n ≤ P.G₀.order d) :
    letI := P.fintypeGT d
    Game.advantage
      (ProbComp.eval (dyWordAdaptiveExperiment P (B n) n isRandom A d))
      ((dyVRFOn P d (dyDomain (P.G₀.order d) (B n))).adaptiveGame isRandom
        (typedAdaptiveAdversary P d (B n) hpos n A)) ≤
      2 / 2 ^ n + ((B n : ℝ≥0) + 1) * (P.G₀.order d : ℝ≥0)⁻¹ := by
  let _ := P.fintypeGT d
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [dyWordAdaptiveExperiment, VRF.adaptiveGame, VRF.adaptiveExperiment, dyVRFOn, dyVRF,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine advantage_dyWordKeyGen_vs_typed_keyGen P (B n) n hpos d _ _ fun r s hnobad => ?_
  dsimp only
  rw [eval_runLogged_typedAdaptiveAdversary_phase1_bind]
  refine runState_dyVrfOracle_eq_runLogged P d hBq r s hnobad _ [] [] (fun _ _ => by simp) _ _
    fun choice qs₁ qs₁D hqs₁ => ?_
  rw [apply_ite ProbComp.eval, ProbComp.eval_pure, eval_wordChallenge_run]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [dyWordAdaptive_step_match P B isRandom A n d hpos hBq r s hnobad choice qs₁ qs₁D hqs₁]
  cases isRandom
  · simp only [Bool.false_eq_true, ↓reduceIte, dyVRFOn, dyVRF, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    exact congrArg _ (funext fun ⟨b, _⟩ => pure_and_decide_congr b)
  · simp only [↓reduceIte, dyVRFOn, dyVRF, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun ⟨b, _⟩ => pure_and_decide_congr b))

/-! ### Concrete single-parameter bounds and asymptotic `QDBDHI` headlines -/

private lemma advantage_le_of_not_le_order {q B : ℕ} (hq : q.Prime) (hnot : ¬ B ≤ q)
    {a c : ℝ≥0} (hc : (B : ℝ≥0) ≤ c) (G₁ G₂ : Game) :
    Game.advantage G₁ G₂ ≤ a + c * (q : ℝ≥0)⁻¹ := by
  have h1 : (1 : ℝ≥0) ≤ (B : ℝ≥0) * (q : ℝ≥0)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div (Nat.cast_pos.mpr hq.pos)).mpr (by exact_mod_cast (by omega : q ≤ B))
  exact (Game.advantage_le_one _ _).trans <|
    h1.trans <| (mul_le_mul_of_nonneg_right hc zero_le).trans le_add_self

private noncomputable abbrev qDbdhiWorld (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (b : Bool) (D : QDBDHIDistinguisher P) (n : ℕ) : Game :=
  if b then P.qDbdhiRandomGame degree setup D n else P.qDbdhiRealGame degree setup D n

private lemma qDbdhiWorld_eq_bind (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (b : Bool) (D : QDBDHIDistinguisher P) (n : ℕ) :
    qDbdhiWorld P degree setup b D n =
      (setup n).bind fun d => qDbdhiWorld P (fun _ => degree n) (fun _ => PMF.pure d) b D n := by
  cases b <;> simp [qDbdhiWorld, qDbdhiRealGame, qDbdhiRandomGame]

private lemma advantage_bind_eq_mul_of_true_eq {α : Type} (μ : PMF α) {G₁ G₂ : Bool → α → Game}
    {c : ℝ≥0} (h : ∀ b a, G₁ b a true = (c : ℝ≥0∞) * G₂ b a true) :
    Game.advantage (μ.bind (G₁ false)) (μ.bind (G₁ true)) =
      c * Game.advantage (μ.bind (G₂ false)) (μ.bind (G₂ true)) :=
  Game.advantage_eq_mul_of_sub_eq <| Game.succProbability_bind_gap μ _ _ _ _ (c : ℝ) fun a _ => by
    simp only [Game.coe_succProbability, h, ENNReal.toReal_mul, ENNReal.coe_toReal, ← mul_sub]

private lemma dyWordSelective_single_world_le (P : PairingGroupFamily) {B xStar degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (isRandom : Bool) (A : SelectiveWordVRFAdversary P) (n : ℕ)
    (hx : xStar n < B n) (hdeg : B n ≤ degree n + 1) :
    let invOrd := (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal
    Game.advantage
      (dyWordSelectiveGame P B xStar isRandom setup A n)
      (qDbdhiWorld P degree setup isRandom (dyWordSelectiveToQDBDHI P B xStar A) n) ≤
      3 / 2 ^ n + (2 * (B n : ℝ≥0) + 1) * invOrd := by
  intro invOrd
  rw [qDbdhiWorld_eq_bind, dyWordSelectiveGame, Game.withSetup]
  refine P.G₀.advantage_bind_le_add_mul_expected_inv_order (setup n)
    (3 / 2 ^ n) (2 * (B n : ℝ≥0) + 1) _ _ fun d _ => ?_
  by_cases hBq : B n ≤ P.G₀.order d
  · let _ := P.fintypeGT d
    let D := dyDomain (P.G₀.order d) (B n)
    have h2 := advantage_dySelective_qDBDHI_le_of_μLaw P d D
      ⟨(xStar n : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hx⟩
      ((card_dyDomain hBq).le.trans hdeg) isRandom
      (typedSelectiveAdversary P d (B n) n A) (P.G₀.sampleNonzeroExpUnit n d)
      (P.G₀.closeTo_sampleNonzeroExpUnit n d) n
    change Game.advantage _ (qDbdhiWorld P (fun _ => degree n) (fun _ => PMF.pure d) isRandom _ n) ≤
      _ at h2
    rw [show qDbdhiWorld P (fun _ => degree n) (fun _ => PMF.pure d) isRandom
          (dySelectiveToQDBDHI P d D ⟨(xStar n : ZMod (P.G₀.order d)), mem_dyDomain_of_lt hx⟩
            (typedSelectiveAdversary P d (B n) n A) (P.G₀.sampleNonzeroExpUnit n d)) n =
        qDbdhiWorld P (fun _ => degree n) (fun _ => PMF.pure d) isRandom
          (dyWordSelectiveToQDBDHI P B xStar A) n from by
      have hpos : 0 < B n := Nat.zero_lt_of_lt hx
      cases isRandom <;> simp only [qDbdhiWorld, Bool.false_eq_true, ↓reduceIte, qDbdhiRealGame,
        qDbdhiRandomGame, dyWordSelectiveToQDBDHI, PMF.monad_bind_eq_bind, PMF.pure_bind,
        hpos, hBq, hx, and_self, ↓reduceDIte, D],
      card_dyDomain hBq, div_eq_mul_inv] at h2
    exact (Game.advantage_triangle _ _ _).trans
      ((add_le_add (dyWordSelective_vs_typed_per_desc P B xStar isRandom A n d hBq hx) h2).trans_eq
        (by ring))
  · exact advantage_le_of_not_le_order (P.G₀.prime_order d) hBq
      (by exact_mod_cast (by omega : B n ≤ 2 * B n + 1)) _ _

/-- Concrete single-parameter advantage bound reducing word-level selective VRF pseudorandomness on
`{0, ..., B n - 1}` (with full evaluation oracle access) to the `q`-DBDHI distinguishing advantage
of `dyWordSelectiveToQDBDHI P B xStar A`. -/
theorem dyWordSelective_advantage_le (P : PairingGroupFamily) {B xStar degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveWordVRFAdversary P) (n : ℕ)
    (hdeg : B n ≤ degree n + 1) :
    let invOrd := (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal
    Game.advantage
      (dyWordSelectiveGame P B xStar false setup A n)
      (dyWordSelectiveGame P B xStar true setup A n) ≤
      Game.advantage
        (P.qDbdhiRealGame degree setup (dyWordSelectiveToQDBDHI P B xStar A) n)
        (P.qDbdhiRandomGame degree setup (dyWordSelectiveToQDBDHI P B xStar A) n) +
        6 / 2 ^ n + (4 * (B n : ℝ≥0) + 2) * invOrd := by
  intro invOrd
  by_cases hx : xStar n < B n
  · have h1 := dyWordSelective_single_world_le P setup false A n hx hdeg
    have h2 := dyWordSelective_single_world_le P setup true A n hx hdeg
    simp only [qDbdhiWorld, Bool.false_eq_true, ↓reduceIte] at h1
    simp only [qDbdhiWorld, ↓reduceIte] at h2
    exact (Game.advantage_four_hop_le h1 h2).trans_eq (by ring)
  · have h0 (b : Bool) : dyWordSelectiveGame P B xStar b setup A n = PMF.pure false := by
      simp [dyWordSelectiveGame, Game.withSetup, dyWordSelectiveExperiment, hx, PMF.bind_const]
    rw [h0 false, h0 true, Game.advantage_self]
    exact zero_le

private lemma qDbdhi_dyWordAdaptive_per_desc_true (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : TwoStageWordVRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (b : Bool)
    (hpos : 0 < B n) :
    qDbdhiWorld P (fun _ => degree n) (fun _ => PMF.pure d) b
        (dyWordAdaptiveToQDBDHI P B A) n true =
    ((B n : ℝ≥0∞) * (dyadicSize (B n - 1) : ℝ≥0∞)⁻¹) *
      (if B n ≤ P.G₀.order d then
        qDbdhiWorld P (fun _ => degree n) (fun _ => PMF.pure d) b
          (dyAdaptiveToQDBDHI P d (dyDomain (P.G₀.order d) (B n)) (dyDomain_nonempty hpos)
            (typedAdaptiveAdversary P d (B n) hpos n A) (P.G₀.sampleNonzeroExpUnit n d)) n
      else PMF.pure false) true := by
  by_cases hBq : B n ≤ P.G₀.order d
  · simp only [hBq, ↓reduceIte, ← eval_sampleDyadicIndex_bind_ite_true hpos]
    refine congrArg (fun g : Game => g true) ?_
    cases b <;> (
      simp only [qDbdhiWorld, Bool.false_eq_true, ↓reduceIte, qDbdhiRealGame, qDbdhiRandomGame,
        dyWordAdaptiveToQDBDHI, hpos, hBq, and_self, ↓reduceDIte, ProbComp.eval_bind,
        PMF.monad_bind_eq_bind, PMF.pure_bind]
      pmf_swap
      split_ifs <;> simp [PMF.bind_const])
  · cases b <;>
      simp [qDbdhiWorld, hBq, qDbdhiRealGame, qDbdhiRandomGame, dyWordAdaptiveToQDBDHI]

private noncomputable def dyAdaptiveTruncDesc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : TwoStageWordVRFAdversary P) (n : ℕ) (hpos : 0 < B n) (b : Bool) (d : P.G₀.Desc) : Game :=
  if B n ≤ P.G₀.order d then
    letI := P.fintypeGT d
    (dyVRFOn P d (dyDomain (P.G₀.order d) (B n))).adaptiveGame b
      (typedAdaptiveAdversary P d (B n) hpos n A)
  else PMF.pure false

private noncomputable def dyAdaptiveAvgDesc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : TwoStageWordVRFAdversary P) (n : ℕ) (hpos : 0 < B n) (b : Bool) (d : P.G₀.Desc) : Game :=
  if B n ≤ P.G₀.order d then
    letI := P.fintypeGT d
    letI : Nonempty (dyDomain (P.G₀.order d) (B n)) :=
      Finset.nonempty_coe_sort.mpr (dyDomain_nonempty hpos)
    (PMF.uniformOfFintype (dyDomain (P.G₀.order d) (B n))).bind fun xStar =>
      (dyVRFOn P d (dyDomain (P.G₀.order d) (B n))).selectiveGame b xStar
        (VRF.adaptiveToSelective xStar (typedAdaptiveAdversary P d (B n) hpos n A))
  else PMF.pure false

private noncomputable def dyAdaptiveQDBDHIDesc (P : PairingGroupFamily) (B degree : ℕ → ℕ)
    (A : TwoStageWordVRFAdversary P) (n : ℕ) (hpos : 0 < B n) (b : Bool) (d : P.G₀.Desc) : Game :=
  if B n ≤ P.G₀.order d then
    qDbdhiWorld P (fun _ => degree n) (fun _ => PMF.pure d) b
      (dyAdaptiveToQDBDHI P d (dyDomain (P.G₀.order d) (B n)) (dyDomain_nonempty hpos)
        (typedAdaptiveAdversary P d (B n) hpos n A) (P.G₀.sampleNonzeroExpUnit n d)) n
  else PMF.pure false

/-- Concrete single-parameter advantage bound reducing full two-stage adaptive word-level VRF
pseudorandomness on `{0, ..., B n - 1}` (allowing both pre- and post-challenge evaluation oracle
queries) to the `q`-DBDHI distinguishing advantage of `dyWordAdaptiveToQDBDHI P B A`. -/
theorem dyWordAdaptive_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : TwoStageWordVRFAdversary P) (n : ℕ)
    (hdeg : B n ≤ degree n + 1) :
    let invOrd := (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal
    Game.advantage
      (dyWordAdaptiveGame P B false setup A n)
      (dyWordAdaptiveGame P B true setup A n) ≤
      4 / 2 ^ n + (2 * (B n : ℝ≥0) + 2) * invOrd +
        (B n : ℝ≥0) * (2 / 2 ^ n + 2 * (B n : ℝ≥0) * invOrd) +
        (dyadicSize (B n - 1) : ℝ≥0) *
          Game.advantage
            (P.qDbdhiRealGame degree setup (dyWordAdaptiveToQDBDHI P B A) n)
            (P.qDbdhiRandomGame degree setup (dyWordAdaptiveToQDBDHI P B A) n) := by
  intro invOrd
  by_cases hB0 : B n = 0
  · simp [dyWordAdaptiveGame, Game.withSetup, dyWordAdaptiveExperiment, hB0]
  have hpos : 0 < B n := Nat.pos_of_ne_zero hB0
  have hMne : (dyadicSize (B n - 1) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne'
  let gT := dyAdaptiveTruncDesc P B A n hpos
  let gA := dyAdaptiveAvgDesc P B A n hpos
  let gQ := dyAdaptiveQDBDHIDesc P B degree A n hpos
  have hLink1 (b : Bool) : Game.advantage (dyWordAdaptiveGame P B b setup A n)
      ((setup n).bind (gT b)) ≤ 2 / 2 ^ n + ((B n : ℝ≥0) + 1) * invOrd :=
    P.G₀.advantage_bind_le_add_mul_expected_inv_order (setup n) _ _ _ _ fun d _ => by
      by_cases hBq : B n ≤ P.G₀.order d
      · simpa only [gT, dyAdaptiveTruncDesc, hBq, ↓reduceIte] using
          dyWordAdaptive_vs_typed_per_desc P B b A n d hpos hBq
      · simpa only [gT, dyAdaptiveTruncDesc, hBq, ↓reduceIte] using
          advantage_le_of_not_le_order (P.G₀.prime_order d) hBq le_self_add _ _
  have hLink2 : Game.advantage ((setup n).bind (gT false)) ((setup n).bind (gT true)) =
      (B n : ℝ≥0) * Game.advantage ((setup n).bind (gA false)) ((setup n).bind (gA true)) :=
    Game.advantage_eq_mul_of_sub_eq <| Game.succProbability_bind_gap (setup n) _ _ _ _ (B n : ℝ)
      fun d _ => by
        by_cases hBq : B n ≤ P.G₀.order d
        · let _ := P.fintypeGT d
          let _ : Nonempty (dyDomain (P.G₀.order d) (B n)) :=
            Finset.nonempty_coe_sort.mpr (dyDomain_nonempty hpos)
          have hprob (b : Bool) : Game.succProbability (gT b d) =
              (B n : ℝ≥0) * Game.succProbability (gA b d) := by
            simpa only [gT, gA, dyAdaptiveTruncDesc, dyAdaptiveAvgDesc, hBq, ↓reduceIte,
              Fintype.card_coe, card_dyDomain hBq] using
              VRF.adaptiveGame_eq_card_mul_avg_selectiveGame
                (dyVRFOn P d (dyDomain (P.G₀.order d) (B n))) b _
          rw [hprob false, hprob true, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
            ← mul_sub]
        · simp [gT, gA, dyAdaptiveTruncDesc, dyAdaptiveAvgDesc, hBq]
  have hLink3 (b : Bool) : Game.advantage ((setup n).bind (gA b)) ((setup n).bind (gQ b)) ≤
      1 / 2 ^ n + (B n : ℝ≥0) * invOrd :=
    P.G₀.advantage_bind_le_add_mul_expected_inv_order (setup n) _ _ _ _ fun d _ => by
      by_cases hBq : B n ≤ P.G₀.order d
      · let _ := P.fintypeGT d
        simpa only [gA, gQ, dyAdaptiveAvgDesc, dyAdaptiveQDBDHIDesc, qDbdhiWorld, hBq,
          ↓reduceIte, card_dyDomain hBq, div_eq_mul_inv, add_comm] using
          advantage_dyAdaptive_avgSelective_qDBDHI_le_of_μLaw P d _ (dyDomain_nonempty hpos)
            ((card_dyDomain hBq).le.trans hdeg) b _ (P.G₀.sampleNonzeroExpUnit n d)
            (P.G₀.closeTo_sampleNonzeroExpUnit n d) n
      · simp [gA, gQ, dyAdaptiveAvgDesc, dyAdaptiveQDBDHIDesc, hBq]
  have hq := advantage_bind_eq_mul_of_true_eq (setup n)
    (c := (B n : ℝ≥0) * (dyadicSize (B n - 1) : ℝ≥0)⁻¹)
    (G₁ := fun b d => qDbdhiWorld P (fun _ => degree n) (fun _ => PMF.pure d) b
      (dyWordAdaptiveToQDBDHI P B A) n)
    (G₂ := gQ) fun b d => by
      simpa only [gQ, dyAdaptiveQDBDHIDesc, ENNReal.coe_mul, ENNReal.coe_natCast,
        ENNReal.coe_inv hMne] using qDbdhi_dyWordAdaptive_per_desc_true P A n d b hpos
  have hLink4 := congrArg ((dyadicSize (B n - 1) : ℝ≥0) * ·) hq
  rw [← qDbdhiWorld_eq_bind, ← qDbdhiWorld_eq_bind, ← mul_assoc,
    mul_left_comm (dyadicSize (B n - 1) : ℝ≥0), mul_inv_cancel₀ hMne, mul_one] at hLink4
  simp only [qDbdhiWorld, Bool.false_eq_true, ↓reduceIte] at hLink4
  have hMid := mul_le_mul_of_nonneg_left (Game.advantage_four_hop_le (hLink3 false) (hLink3 true))
    (zero_le (a := (B n : ℝ≥0)))
  rw [← hLink2, mul_add, mul_add, ← hLink4] at hMid
  exact (Game.advantage_four_hop_le (hLink1 false) (hLink1 true)).trans <|
    (add_le_add (add_le_add le_rfl hMid) le_rfl).trans_eq (by ring)

end Cslib.Crypto.DodisYampolskiyVRF

namespace Cslib.Crypto.PairingGroupFamily

open Cslib.Crypto.DodisYampolskiyVRF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Original asymptotic selective pseudorandomness bound for the randomized-base word-level
Dodis–Yampolskiy VRF on `{0, ..., B n - 1}` with full evaluation oracle access, assuming
`PairingGroupFamily.QDBDHI` when `B` is computable in polynomial time in unary, `xStar` is
computable in polynomial time in binary, and `B n ≤ degree n + 1` eventually.

This is an original formalization inspired by Dodis and Yampolskiy (PKC 2005, Definition 1,
Section 4.2, and Theorem 2), with two material deviations: a randomized key-specific base `δ • g₀`
in `pk.baseWord` rather than a fixed global generator `g`, and the novel asymmetric zero-inclusive
`PairingGroupFamily.QDBDHI` assumption with arbitrary `setup`. -/
theorem QDBDHI.dyWordSelectiveSecure (P : PairingGroupFamily)
    {B xStar degree : ℕ → ℕ} {setup : ℕ → PMF P.G₀.Desc}
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hxStar : ComputableInPolyTime xStar encUnary encNat)
    (hdeg : ∀ᶠ n in Filter.atTop, B n ≤ degree n + 1)
    (hQDBDHI : P.QDBDHI degree setup) :
    Game.Indistinguishable
      (dyWordSelectiveGame P B xStar false setup)
      (dyWordSelectiveGame P B xStar true setup)
      SelectiveWordVRFAdversary.IsPPT := by
  have hinv := hQDBDHI.negligible_expected_inv_order
  intro A hA
  have hadvQ := hQDBDHI _ (isPPT_dyWordSelectiveToQDBDHI P hB hxStar hA)
  have hle := hdeg.mono fun n hdegn =>
    dyWordSelective_advantage_le P (xStar := xStar) setup A n hdegn
  negligible eventually hle

/-- Original asymptotic full two-stage adaptive pseudorandomness bound for the randomized-base
word-level Dodis–Yampolskiy VRF on `{0, ..., B n - 1}` (allowing evaluation oracle queries both
before and after receiving the challenge output `y*`), assuming `PairingGroupFamily.QDBDHI` when
`B` is computable in polynomial time in unary and `B n ≤ degree n + 1` eventually.

This is an original formalization inspired by Dodis and Yampolskiy (PKC 2005, Definition 1,
Section 4.2, and Theorem 2), with two material deviations: a randomized key-specific base `δ • g₀`
in `pk.baseWord` rather than a fixed global generator `g`, and the novel asymmetric zero-inclusive
`PairingGroupFamily.QDBDHI` assumption with arbitrary `setup`. -/
theorem QDBDHI.dyWordAdaptiveSecure (P : PairingGroupFamily)
    {B degree : ℕ → ℕ} {setup : ℕ → PMF P.G₀.Desc}
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hdeg : ∀ᶠ n in Filter.atTop, B n ≤ degree n + 1)
    (hQDBDHI : P.QDBDHI degree setup) :
    Game.Indistinguishable
      (dyWordAdaptiveGame P B false setup)
      (dyWordAdaptiveGame P B true setup)
      TwoStageWordVRFAdversary.IsPPT := by
  have hinv := hQDBDHI.negligible_expected_inv_order
  have _ : ComputableInPolyTime (fun n => dyadicSize (B n - 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_dyadicSize.comp (by realize_ppt)
  intro A hA
  have hadvQ := hQDBDHI _ (isPPT_dyWordAdaptiveToQDBDHI P hB hA)
  have hle := hdeg.mono fun n hdegn => dyWordAdaptive_advantage_le P setup A n hdegn
  negligible eventually hle

end Cslib.Crypto.PairingGroupFamily
