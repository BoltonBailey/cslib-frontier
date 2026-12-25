/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.WordVRF
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.QDBDHI
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.ShiftedPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# `q`-DBDHI Reduction Distinguisher and Single-Guess Oracle Simulation

This module constructs the explicit `q`-DBDHI distinguisher `dyVrfToQDBDHIDistinguisher` from an
adaptive pre-challenge VRF adversary `A : VRFAdversary P`, certifies that it is uniform strict PPT
(`dyVrfToQDBDHIDistinguisher_isPPT`), and proves that on every fixed challenge guess `xGuess < B n`
its simulated oracle view and challenge match the uniformized VRF experiment up to `(order d)⁻¹`
(`qDbdhiSlice_advantage_le`).

## Main definitions

- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfToQDBDHIDistinguisher`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfCoreBody`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfCoreUnifAtGuess`
- `Cslib.Crypto.DodisYampolskiyVRF.Detail.qDbdhiCore`

## Main results

- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfToQDBDHIDistinguisher_isPPT`
- `Cslib.Crypto.DodisYampolskiyVRF.qDbdhiSlice_advantage_le`

## Implementation notes

- **Shifted-polynomial embedding:** Given a guessed challenge `xGuess < B n` and `q`-DBDHI powers
  `[g₀, α • g₀, ..., α^(degree n) • g₀]` with `α = s + xGuess`, the simulator builds
  `f(X) = ∏_{j < B n, j ≠ xGuess} (X + j - xGuess)` via `shiftedLinearPoly`, sets the randomized
  public base to `r • f(α) • g₀` (`δ = r * f(α)`), answers each query `xq ≠ xGuess` using the
  quotient polynomial `f(X) / (X + xq - xGuess)`, and derives the real challenge from
  `r * f(0) • α⁻¹ • gT + r • pair (f_tail(α) • g₀) g₁`.
- **Oracle bisimulation:** `runState_dyVrfOracle_bisim` factors the comparison between the
  history-recording `dyVrfOracle` and the single-bit aborting `dyVrfSimOracle` through an
  intermediate flag-tracking oracle and `ProbOracleComp.IdenticalUntilBad`.
- **Exposed and shared simulator internals:** The bit-level simulator subroutines
  (`Detail.dyVrfSim*`) and `Detail.qDbdhiCore` carry `@[expose]` inside `Detail` so
  `dyVrfToQDBDHIDistinguisher` (with `dyVrfToQDBDHIDistinguisher_eq_pure_false_of_not_bounds`) and
  `qDbdhiAtDesc` unfold across `module` boundaries; `TwoStageSecurity` reuses `Detail.dyVrfSim*`,
  `Detail.SimCaller`, and their `Detail.*` PPT/evaluation lemmas, while `Security.Reduction`
  interacts with `dyVrfToQDBDHIDistinguisher` through `Detail.qDbdhiCore`,
  `eval_dyVrfToQDBDHIDistinguisher`, and `qDbdhiSlice_advantage_le`.
-/

public section

open Turing.MultiTapeTM Cslib.Probability Cslib.Crypto
open scoped ENNReal NNReal

namespace Cslib.Crypto.DodisYampolskiyVRF

open PairingGroupFamily

/-! ### Explicit `q`-DBDHI distinguisher and strict-PPT certification -/

namespace Detail

/-- Simulated VRF evaluation oracle reply for query `xq` avoiding `xGuess`. -/
@[expose] noncomputable def dyVrfSimReply (P : PairingGroupFamily) (B : ℕ) (d : P.G₀.Desc)
    (xGuess r : ℕ) (powersWords : List (List Bool)) (xq : ℕ) : List Bool :=
  let q := P.G₀.order d
  let xqUnary := min B xq
  let qCoeffs := shiftedLinearPoly q B xGuess (some xqUnary)
  let piWord := P.G₀.smul (d, r, P.G₀.evalPowers (P.G₀.elemLenBound d) d qCoeffs powersWords)
  let yWord := P.pairEncoded (d, piWord, P.G₁.encode d (P.G₁.generator d))
  encWordEvalOutput ⟨yWord, piWord⟩

/-- Simulated VRF evaluation oracle enforcing `xq < B` and aborting on `xq = xGuess`. -/
@[expose] noncomputable def dyVrfSimOracle (P : PairingGroupFamily) (B : ℕ) (d : P.G₀.Desc)
    (xGuess r : ℕ) (powersWords : List (List Bool)) :
    Unit × List Bool → StateT Bool ProbComp (List Bool)
  | (_, reqBits), aborted =>
    let xq := ofBits reqBits
    if xq < B then
      if xq == xGuess then
        pure ([], true)
      else
        pure (dyVrfSimReply P B d xGuess r powersWords xq, aborted)
    else
      pure ([], aborted)

/-- Degenerate simulation guard triggered when the planted base or `x.leftOne` encodes `0`. -/
@[expose] noncomputable def dyVrfSimBad (P : PairingGroupFamily) (B : ℕ → ℕ) (x : QDBDHIInput P)
    (xGuess : ℕ) : Bool :=
  let d := x.groupParameters
  let powersWords := x.powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly (P.G₀.order d) (B x.secParam) xGuess none
  P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs powersWords == P.G₀.encode d 0 ||
    P.G₁.encode d x.leftOne == P.G₁.encode d 0

/-- Simulated VRF public key embedded from the `q`-DBDHI challenge tuple `x`. -/
@[expose] noncomputable def dyVrfSimPublicKey (P : PairingGroupFamily) (B : ℕ → ℕ)
    (x : QDBDHIInput P) (xGuess r : ℕ) : WordPublicKey :=
  let d := x.groupParameters
  let q := P.G₀.order d
  let powersWords := x.powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly q (B x.secParam) xGuess none
  let g₀Raw := P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs powersWords
  let g₁Word := P.G₁.encode d (P.G₁.generator d)
  let baseWord := P.G₀.smul (d, r, g₀Raw)
  let pkWord := P.G₁.add (d, P.G₁.encode d x.leftOne,
    P.G₁.smul (d, (q - xGuess % q) % q, g₁Word))
  ⟨baseWord, pkWord⟩

/-- Simulated VRF target output word constructed from `x.targetChallenge`. -/
@[expose] noncomputable def dyVrfSimChallengeWord (P : PairingGroupFamily) (B : ℕ → ℕ)
    (x : QDBDHIInput P) (xGuess r : ℕ) : List Bool :=
  let d := x.groupParameters
  let q := P.G₀.order d
  let powersWords := x.powers₀.map (P.G₀.encode d)
  let fCoeffs := shiftedLinearPoly q (B x.secParam) xGuess none
  let g₁Word := P.G₁.encode d (P.G₁.generator d)
  let pairGWord := P.pairEncoded
    (d, P.G₀.evalPowers (P.G₀.elemLenBound d) d fCoeffs.tail powersWords, g₁Word)
  let zWord := P.GT.encode d x.targetChallenge
  P.GT.add (d, P.GT.smul (d, (r * fCoeffs.headD 0) % q, zWord),
    P.GT.smul (d, r, pairGWord))

/-- Post-`choose` simulator check verifying non-abort, `choice.xStar < B x.secParam`, and
`choice.xStar = xGuess` before invoking `A.guess`. -/
@[expose] noncomputable def dyVrfSimAfterChoose (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (x : QDBDHIInput P) (xGuess r : ℕ) (res : WordChoice × Bool) :
    ProbComp Bool :=
  let (choice, aborted) := res
  if aborted || !(choice.xStar < B x.secParam) || !(choice.xStar == xGuess) then
    return false
  else
    A.guess x.secParam (dyVrfSimChallengeWord P B x xGuess r) choice.stateWord

/-- Execute the simulated `VRFAdversary` experiment at fixed challenge guess `xGuess` and nonzero
rerandomizer `r`. -/
@[expose] noncomputable def dyVrfSimRunWithR (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (x : QDBDHIInput P) (xGuess r : ℕ) : ProbComp Bool :=
  if dyVrfSimBad P B x xGuess then
    return false
  else do
    let d := x.groupParameters
    let powersWords := x.powers₀.map (P.G₀.encode d)
    let res ← ((A.choose x.secParam d (dyVrfSimPublicKey P B x xGuess r)).runState
      (dyVrfSimOracle P (B x.secParam) d xGuess r powersWords)).run false
    dyVrfSimAfterChoose P B A x xGuess r res

/-- Sample a nonzero rerandomizer `r` (mapping `rRaw = 0 ↦ 1` in `ℕ`) and execute
`dyVrfSimRunWithR`. -/
@[expose] noncomputable def dyVrfSimWithGuess (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (x : QDBDHIInput P) (xGuess : ℕ) : ProbComp Bool := do
  let rRaw ← P.G₀.sampleExp x.secParam x.groupParameters
  let r := if rRaw = 0 then 1 else rRaw
  dyVrfSimRunWithR P B A x xGuess r

end Detail

open Detail

/-- Uniform strict PPT `q`-DBDHI distinguisher constructed from an adaptive VRF adversary `A`. -/
@[expose] noncomputable def dyVrfToQDBDHIDistinguisher (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) : P.QDBDHIDistinguisher :=
  fun n d powers₀ u₁ z => do
    if !(0 < B n && B n ≤ P.G₀.order d) then
      return false
    else
      let xGuess ← ProbComp.sampleDyadicIndex (B n - 1)
      if !(xGuess < B n) then
        return false
      else
        dyVrfSimWithGuess P B A ⟨n, d, powers₀, u₁, z⟩ xGuess

/-- When `¬ (0 < B n ∧ B n ≤ P.G₀.order d)`, `dyVrfToQDBDHIDistinguisher P B A` returns
`pure false` on every challenge tuple. -/
theorem dyVrfToQDBDHIDistinguisher_eq_pure_false_of_not_bounds
    (P : PairingGroupFamily) (B : ℕ → ℕ) (A : VRFAdversary P)
    (n : ℕ) (d : P.G₀.Desc) (powers₀ : List (P.G₀.Carrier d)) (u₁ : P.G₁.Carrier d)
    (z : P.GT.Carrier d) (hbad : ¬ (0 < B n ∧ B n ≤ P.G₀.order d)) :
    dyVrfToQDBDHIDistinguisher P B A n d powers₀ u₁ z = pure false := by
  have hcf : (0 < B n && B n ≤ P.G₀.order d) = false := by
    rw [Bool.and_eq_false_iff]
    simpa [decide_eq_false_iff_not] using not_and_or.mp hbad
  simp [dyVrfToQDBDHIDistinguisher, hcf]

namespace Detail

/-- Evaluating `dyVrfSimPublicKey` on a power table `[α^i • g₀]` yields the encoded public key
`(r * f(α)) • g₀` and `(α - xStar) • g₁`. -/
theorem dyVrfSimPublicKey_ofFn (P : PairingGroupFamily) {B : ℕ → ℕ}
    (n Q : ℕ) (d : P.G₀.Desc) {xStar r : ℕ} (hx : xStar < B n) (hBQ : B n ≤ Q + 1)
    (α : ZMod (P.G₀.order d)) (Z : P.GT.Carrier d) :
    let q := P.G₀.order d
    let powers₀ := List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d
    let fCoeffs := shiftedLinearPoly q (B n) xStar none
    dyVrfSimPublicKey P B ⟨n, d, powers₀, α • P.G₁.generator d, Z⟩ xStar r =
      ⟨P.G₀.encode d (((r : ZMod q) * Polynomial.evalCoeffList α
          (fCoeffs.map (Nat.cast : ℕ → ZMod q))) • P.G₀.generator d),
       P.G₁.encode d ((α - (xStar : ZMod q)) • P.G₁.generator d)⟩ := by
  intro q powers₀ fCoeffs
  have hlen : fCoeffs.length ≤ Q + 1 := (length_shiftedLinearPoly_le_of_lt q hx none).trans hBQ
  dsimp only [dyVrfSimPublicKey]
  rw [P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      α (P.G₀.generator d) (Q + 1) fCoeffs hlen,
    P.G₀.smul_encode, smul_smul, P.G₁.smul_encode, P.G₁.add_encode, ZMod.natCast_mod,
    ZMod.natCast_sub_mod_eq_neg, ← add_smul, ← sub_eq_add_neg]

/-- Evaluating `dyVrfSimChallengeWord` on a power table `[α^i • g₀]` yields the encoded target-group
element `r • (f_tail(α) • gT + f_0 • Z)`. -/
theorem dyVrfSimChallengeWord_ofFn (P : PairingGroupFamily) {B : ℕ → ℕ}
    (n Q : ℕ) (d : P.G₀.Desc) {xStar r : ℕ} (hBQ : B n ≤ Q + 1)
    (α : ZMod (P.G₀.order d)) (Z : P.GT.Carrier d) :
    let q := P.G₀.order d
    let powers₀ := List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d
    let fCoeffs := shiftedLinearPoly q (B n) xStar none
    dyVrfSimChallengeWord P B ⟨n, d, powers₀, α • P.G₁.generator d, Z⟩ xStar r =
      P.GT.encode d ((r : ZMod q) •
        (Polynomial.evalCoeffList α (fCoeffs.tail.map (Nat.cast : ℕ → ZMod q)) •
            P.GT.generator d +
          ((fCoeffs.headD 0 : ℕ) : ZMod q) • Z)) := by
  intro q powers₀ fCoeffs
  have hlen : fCoeffs.tail.length ≤ Q + 1 := by
    rw [List.length_tail]
    exact (Nat.sub_le_sub_right (length_shiftedLinearPoly_le q (B n) xStar none) 1).trans hBQ
  dsimp only [dyVrfSimChallengeWord]
  rw [P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      α (P.G₀.generator d) (Q + 1) fCoeffs.tail hlen,
    P.pairEncoded_encode, LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator,
    P.GT.smul_encode, P.GT.smul_encode, P.GT.add_encode, ZMod.natCast_mod, Nat.cast_mul,
    smul_add, smul_smul, smul_smul, add_comm]

/-- Evaluating `dyVrfSimReply` on an encoded power table `[α^i • g₀]` at an in-domain query
`xq < B` yields the encoded `(pair π g₁, π)` reply for the shifted-quotient proof `π`. -/
theorem dyVrfSimReply_ofFn (P : PairingGroupFamily) (B Q : ℕ) (d : P.G₀.Desc)
    {xStar xq r : ℕ} (hxq : xq < B) (hBQ : B ≤ Q + 1)
    (α : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let powersWords := (List.ofFn fun i : Fin (Q + 1) =>
      (α ^ i.val) • P.G₀.generator d).map (P.G₀.encode d)
    let π := ((r : ZMod q) * Polynomial.evalCoeffList α
      ((shiftedLinearPoly q B xStar (some xq)).map (Nat.cast : ℕ → ZMod q))) •
        P.G₀.generator d
    dyVrfSimReply P B d xStar r powersWords xq =
      encWordEvalOutput ⟨P.GT.encode d (P.pair d π (P.G₁.generator d)), P.G₀.encode d π⟩ := by
  intro q powersWords π
  have hlen : (shiftedLinearPoly q B xStar (some xq)).length ≤ Q + 1 :=
    (length_shiftedLinearPoly_some_le_of_lt q xStar hxq).trans hBQ
  dsimp only [dyVrfSimReply, powersWords, π]
  rw [Nat.min_eq_right hxq.le,
    P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      α (P.G₀.generator d) (Q + 1) _ hlen,
    P.G₀.smul_encode, smul_smul, P.pairEncoded_encode]

/-- Caller context `(input, xGuess, r)` shared by word-level `q`-DBDHI VRF simulation steps. -/
structure SimCaller (P : PairingGroupFamily) where
  /-- The `q`-DBDHI challenge input. -/
  input : QDBDHIInput P
  /-- Guessed or selected target VRF input, encoded in unary. -/
  xGuess : ℕ
  /-- Base-rerandomization scalar `r`, encoded in binary. -/
  r : ℕ

/-- Structured encoding of `SimCaller P`: framed `encQDBDHIInput`, framed unary `xGuess`, and
binary `r`. -/
enc_structure simCallerEnc (P : PairingGroupFamily) : SimCaller P where
  input : P.encQDBDHIInput,
  xGuess : encUnary,
  r : encNat

private lemma computableInPolyTime_simShiftedPoly (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun c : SimCaller P =>
        shiftedLinearPoly (P.G₀.order c.input.groupParameters) (B c.input.secParam) c.xGuess none)
      (simCallerEnc P) (encList encNat) :=
  computableInPolyTime_shiftedLinearPoly
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private lemma computableInPolyTime_simEvalPowers (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : QDBDHIInput P × List ℕ =>
        P.G₀.evalPowers (P.G₀.elemLenBound p.1.groupParameters) p.1.groupParameters p.2
          (p.1.powers₀.map (P.G₀.encode p.1.groupParameters)))
      (encProd P.encQDBDHIInput (encList encNat)) encBits :=
  P.G₀.computableInPolyTime_evalPowers
    (P.G₀.computableInPolyTime_elemLenBound (by realize_ppt)) (by realize_ppt) (by realize_ppt)
    ((encQDBDHIInput_powers₀_bits P).comp (by realize_ppt))

private lemma computableInPolyTime_dyVrfSimReply (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun p : SimCaller P × List Bool =>
        dyVrfSimReply P (B p.1.input.secParam) p.1.input.groupParameters p.1.xGuess p.1.r
          (p.1.input.powers₀.map (P.G₀.encode p.1.input.groupParameters)) (ofBits p.2))
      (encProd (simCallerEnc P) encBits) encBits := by
  have _ := P.computableInPolyTime_pairEncoded
  have _ := computableInPolyTime_simEvalPowers P
  have _ : ComputableInPolyTime
      (fun p : SimCaller P × List Bool =>
        shiftedLinearPoly (P.G₀.order p.1.input.groupParameters) (B p.1.input.secParam)
          p.1.xGuess (some (min (B p.1.input.secParam) (ofBits p.2))))
      (encProd (simCallerEnc P) encBits) (encList encNat) :=
    computableInPolyTime_shiftedLinearPoly
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      ((ComputableInPolyTime.optionSome encUnary).comp
        (.binary_min_unary' (by realize_ppt) (by realize_ppt)))
  realize_ppt [dyVrfSimReply]

/-- Computing the simulated public key `dyVrfSimPublicKey` from a `SimCaller` runs in
polynomial time. -/
theorem computableInPolyTime_dyVrfSimPublicKey (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun c : SimCaller P => dyVrfSimPublicKey P B c.input c.xGuess c.r)
      (simCallerEnc P) encWordPublicKey := by
  have _ := P.G₁.computableInPolyTime_add
  have _ := P.G₁.computableInPolyTime_smul
  have _ := ComputableInPolyTime.binary_mod
  have _ := computableInPolyTime_simShiftedPoly P hB
  have _ := computableInPolyTime_simEvalPowers P
  dsimp only [dyVrfSimPublicKey]
  realize_ppt

private lemma computableInPolyTime_dyVrfPrep (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun c : SimCaller P =>
        WordChooseInput.mk c.input.secParam c.input.groupParameters
          (dyVrfSimPublicKey P B c.input c.xGuess c.r))
      (simCallerEnc P) (encWordChooseInput P) := by
  have _ := computableInPolyTime_dyVrfSimPublicKey P hB
  realize_ppt

private lemma isPPTOn_dyVrfSimOracle (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    IsPPTOn (encHandlerCall (simCallerEnc P) (encFinEnum Unit) encBool)
      (encProd encBits encBool)
      (fun ⟨c, req, st⟩ =>
        dyVrfSimOracle P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
          (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)) req st) := by
  have _ := computableInPolyTime_dyVrfSimReply P hB
  have hdet : ComputableInPolyTime
      (fun (⟨c, ⟨_, reqBits⟩, aborted⟩ : SimCaller P × (Unit × List Bool) × Bool) =>
        let xq := ofBits reqBits
        if xq < B c.input.secParam then
          if xq == c.xGuess then ([], true)
          else
            (dyVrfSimReply P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
              (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)) xq, aborted)
        else ([], aborted))
      (encHandlerCall (simCallerEnc P) (encFinEnum Unit) encBool) (encProd encBits encBool) := by
    realize_ppt
  refine hdet.isPPTOn.congr ?_
  rintro ⟨c, ⟨_, req⟩, s⟩
  dsimp only [dyVrfSimOracle]
  split_ifs <;> rfl

/-- Running any oracle-PPT word program against `dyVrfSimOracle` from a polynomial-time prepared
`SimCaller` and input is uniform strict PPT. -/
theorem isPPTOn_runState_dyVrfSimOracle (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encγ : γ ↪ List Bool}
    {prog : α → FunctionOracleComp Unit β} (hprog : IsOraclePPTOn encA encB prog)
    {caller : γ → SimCaller P} {prepare : γ → α}
    (hcaller : ComputableInPolyTime caller encγ (simCallerEnc P))
    (hprep : ComputableInPolyTime prepare encγ encA) :
    IsPPTOn encγ (encProd encB encBool) fun g =>
      let c := caller g
      ((prog (prepare g)).runState
        (dyVrfSimOracle P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
          (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)))).run false := by
  let replyFn : γ × List Bool → List Bool := fun p =>
    let c := caller p.1
    dyVrfSimReply P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
      (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)) (ofBits p.2)
  have _ := computableInPolyTime_dyVrfSimReply P hB
  have hresComp : ComputableInPolyTime
      (fun pair : γ × List Bool => (replyFn pair).length + 1)
      (encProd encγ encBits) encUnary := by
    realize_ppt [replyFn]
  have horacle : IsPPTOn (encHandlerCall encγ (encFinEnum Unit) encBool) (encProd encBits encBool)
      (fun ⟨g, req, st⟩ =>
        let c := caller g
        dyVrfSimOracle P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
          (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)) req st) :=
    (isPPTOn_dyVrfSimOracle P hB).preprocess
      (prepare := fun (⟨g, req, st⟩ : γ × (Unit × List Bool) × Bool) => (caller g, req, st))
      (by realize_ppt)
  refine hprog.isPPTOn_runState (operationEncoding := encFinEnum Unit)
    (oracle := fun g =>
      let c := caller g
      dyVrfSimOracle P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
        (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)))
    (prepare := prepare) (initial := fun _ => false)
    (resources := fun g reqBits => (replyFn (g, reqBits)).length + 1)
    hprep horacle (by realize_ppt) (fun _ _ => True) (fun _ => trivial) hresComp ?_
  -- Every branch of `dyVrfSimOracle` outputs either `[]` or `replyFn (g, req.2)`.
  intro g req s _ res hres
  dsimp only [dyVrfSimOracle] at hres
  split_ifs at hres with hlt heq <;>
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres <;>
    subst hres <;>
    refine ⟨trivial, ?_, by simp [encBool]⟩ <;>
    simp [replyFn]

private lemma isPPTOn_dyVrfSimRun (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary P}
    (hA : IsOraclePPTOn (encWordChooseInput P) encWordChoice
      (fun x => A.choose x.secParam x.groupParameters x.pk)) :
    IsPPTOn (simCallerEnc P) (encProd encWordChoice encBool)
      (fun c : SimCaller P =>
        ((A.choose c.input.secParam c.input.groupParameters
            (dyVrfSimPublicKey P B c.input c.xGuess c.r)).runState
          (dyVrfSimOracle P (B c.input.secParam) c.input.groupParameters c.xGuess c.r
            (c.input.powers₀.map (P.G₀.encode c.input.groupParameters)))).run
          false) :=
  isPPTOn_runState_dyVrfSimOracle P hB hA .id' (computableInPolyTime_dyVrfPrep P hB)

/-- Computing the simulated challenge word `dyVrfSimChallengeWord` from a `SimCaller` runs in
polynomial time. -/
theorem computableInPolyTime_dyVrfSimChallengeWord (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun c : SimCaller P => dyVrfSimChallengeWord P B c.input c.xGuess c.r)
      (simCallerEnc P) encBits := by
  have _ := P.computableInPolyTime_pairEncoded
  have _ := P.GT.computableInPolyTime_add
  have _ := P.GT.computableInPolyTime_smul
  have _ := ComputableInPolyTime.binary_mod
  have _ := computableInPolyTime_simShiftedPoly P hB
  have _ := computableInPolyTime_simEvalPowers P
  have _ := ComputableInPolyTime.listTail encNat
  have _ := ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0
  dsimp only [dyVrfSimChallengeWord]
  realize_ppt

end Detail

private lemma isPPTOn_dyVrfAfterChoose (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary P} (hA : A.IsPPT) :
    IsPPTOn (encProd (simCallerEnc P) (encProd encWordChoice encBool)) encBool
      (fun p => dyVrfSimAfterChoose P B A p.1.input p.1.xGuess p.1.r p.2) := by
  have _ := computableInPolyTime_dyVrfSimChallengeWord P hB
  dsimp only [dyVrfSimAfterChoose]
  exact IsPPTOn.cond (by realize_ppt) (by realize_ppt)
    (hA.guess.preprocess
      (prepare := fun (⟨c, choice, _⟩ : SimCaller P × WordChoice × Bool) =>
        ⟨c.input.secParam, dyVrfSimChallengeWord P B c.input c.xGuess c.r, choice.stateWord⟩)
      (by realize_ppt))

private lemma computableInPolyTime_dyVrfSimGuard (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun c : SimCaller P => dyVrfSimBad P B c.input c.xGuess)
      (simCallerEnc P) encBool := by
  have _ := computableInPolyTime_simShiftedPoly P hB
  have _ := computableInPolyTime_simEvalPowers P
  dsimp only [dyVrfSimBad]
  realize_ppt

private lemma isPPTOn_dyVrfRStep (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    {A : VRFAdversary P} (hA : A.IsPPT) :
    IsPPTOn (encProd P.encQDBDHIInput encUnary) encBool
      (fun p : QDBDHIInput P × ℕ => dyVrfSimWithGuess P B A p.1 p.2) := by
  have hrunOnCaller : IsPPTOn (simCallerEnc P) encBool
      (fun c : SimCaller P => dyVrfSimRunWithR P B A c.input c.xGuess c.r) := by
    dsimp only [dyVrfSimRunWithR]
    exact IsPPTOn.cond (computableInPolyTime_dyVrfSimGuard P hB) (by realize_ppt)
      (IsPPTOn.bind_with (isPPTOn_dyVrfSimRun P hB hA.choose) (isPPTOn_dyVrfAfterChoose P hB hA))
  have _ : IsPPTOn (encProd (encProd P.encQDBDHIInput encUnary) encNat) encBool
      (fun (⟨⟨x, xGuess⟩, r⟩ : (QDBDHIInput P × ℕ) × ℕ) => dyVrfSimRunWithR P B A x xGuess r) :=
    (hrunOnCaller.preprocess
      (prepare := fun (⟨⟨x, xGuess⟩, r⟩ : (QDBDHIInput P × ℕ) × ℕ) => ⟨x, xGuess, r⟩)
      (by realize_ppt)).congr fun ⟨⟨_, _⟩, _⟩ => rfl
  have _ : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat (fun p => P.G₀.sampleExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)
  realize_ppt [dyVrfSimWithGuess]

/-- The `q`-DBDHI distinguisher `dyVrfToQDBDHIDistinguisher P B A` is uniform strict PPT whenever
`B` is computable in polynomial time in unary and `A` satisfies `VRFAdversary.IsPPT`. -/
theorem dyVrfToQDBDHIDistinguisher_isPPT (P : PairingGroupFamily) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) {A : VRFAdversary P} (hA : A.IsPPT) :
    (dyVrfToQDBDHIDistinguisher P B A).IsPPT := by
  have _ : IsPPTOn encUnary encUnary ProbComp.sampleDyadicIndex :=
    isPPTOn_sampleDyadicIndex (by realize_ppt)
  have _ := isPPTOn_dyVrfRStep P hB hA
  unfold QDBDHIDistinguisher.IsPPT dyVrfToQDBDHIDistinguisher
  refine IsPPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine IsPPTOn.bind_with (by realize_ppt) ?_
  exact IsPPTOn.cond (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-! ### Core game abstractions and oracle bisimulation -/

/-- Parameterized core body shared across the real, ideal, and simulated VRF game hops at a fixed
descriptor `d` and key exponents `(δ, s)`. -/
@[expose] noncomputable def dyVrfCoreBody (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal useWordEval : Bool)
    (xGuess? : Option ℕ) (outerBad : Bool) (δ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  if outerBad then
    PMF.pure false
  else
    let pk : WordPublicKey :=
      ⟨P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    (ProbComp.eval
      (((A.choose n d pk).runState (dyVrfOracle P (B n) d ⟨δ.val, s.val⟩ pk)).run [])).bind
      fun res =>
        let badRes := !(res.1.xStar < B n && res.1.xStar < q) || decide (res.1.xStar ∈ res.2) ||
          match xGuess? with
          | none => false
          | some xGuess => !(res.1.xStar == xGuess)
        if badRes then
          PMF.pure false
        else if useWordEval then
          match dyWordEvalWithProof P d ⟨δ.val, s.val⟩ pk res.1.xStar with
          | none => PMF.pure false
          | some out =>
            if isReal then ProbComp.eval (A.guess n out.valueWord res.1.stateWord)
            else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
              ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d)) res.1.stateWord)
        else if isReal then
          let yStar := (dyParams P d (δ • P.G₀.generator d)).eval s (res.1.xStar : ZMod q)
          ProbComp.eval (A.guess n (P.GT.encode d yStar) res.1.stateWord)
        else
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d)) res.1.stateWord)

/-- Uniformized core VRF game restricted to a fixed guessed challenge index `xGuess`. -/
@[expose] noncomputable def dyVrfCoreUnifAtGuess (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ)
    (δ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  dyVrfCoreBody P B A n d isReal false (some xGuess)
    (!(B n ≤ q) || decide (δ = 0) || decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0))
    δ s

namespace Detail

/-- Core fixed-`(xGuess, r)` evaluation of `dyVrfSimRunWithR` on a real or random `q`-DBDHI
challenge tuple. -/
@[expose] noncomputable def qDbdhiCore (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess r : ℕ)
    (α β : ZMod (P.G₀.order d)) : Game :=
  let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
  let z := if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d
  ProbComp.eval (dyVrfSimRunWithR P B A ⟨n, d, powers₀, α • P.G₁.generator d, z⟩ xGuess r)

end Detail

/-- Unfolding `dyVrfToQDBDHIDistinguisher` on a `q`-DBDHI tuple into a `dyadicSize` guess draw,
an exponent draw `sampleExp`, and `qDbdhiCore`. -/
theorem eval_dyVrfToQDBDHIDistinguisher (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (α β : ZMod (P.G₀.order d)) :
    ProbComp.eval (dyVrfToQDBDHIDistinguisher P B A n d
      (List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d)
      (α • P.G₁.generator d)
      (if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d)) =
      if !(0 < B n && B n ≤ P.G₀.order d) then PMF.pure false
      else
        (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
          if !(xGuess < B n) then PMF.pure false
          else
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
              qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β := by
  dsimp only [dyVrfToQDBDHIDistinguisher, dyVrfSimWithGuess, qDbdhiCore]
  simp only [apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure]

private lemma runState_dyVrfOracle_bisim {α : Type} (P : PairingGroupFamily) (B : ℕ)
    (d : P.G₀.Desc) (hBq : B ≤ P.G₀.order d) (sk : WordSecretKey) (pk : WordPublicKey)
    (xGuess r : ℕ) (powersWords : List (List Bool))
    (hreply : ∀ xq < B, xq ≠ xGuess →
      (match dyWordEvalWithProof P d sk pk xq with
      | some out => encWordEvalOutput out
      | none => []) = dyVrfSimReply P B d xGuess r powersWords xq)
    (f : α × Bool → Game) (hf : ∀ a, f (a, true) = PMF.pure false)
    (prog : FunctionOracleComp Unit α) :
    (ProbComp.eval ((prog.runState (dyVrfOracle P B d sk pk)).run [])).bind
      (fun res => f (res.1, decide (xGuess ∈ res.2))) =
    (ProbComp.eval
      ((prog.runState (dyVrfSimOracle P B d xGuess r powersWords)).run false)).bind f := by
  let oReal : Unit × List Bool → StateT (List ℕ) PMF (List Bool) :=
    fun q s => ProbComp.eval (dyVrfOracle P B d sk pk q s)
  let oSim : Unit × List Bool → StateT Bool PMF (List Bool) :=
    fun q s => ProbComp.eval (dyVrfSimOracle P B d xGuess r powersWords q s)
  let oFlag : Unit × List Bool → StateT Bool PMF (List Bool)
    | (_, reqBits), aborted =>
      let xq := ofBits reqBits
      if xq < B then
        let ans := match dyWordEvalWithProof P d sk pk xq with
          | some out => encWordEvalOutput out
          | none => []
        PMF.pure (ans, decide (xGuess = xq) || aborted)
      else
        PMF.pure ([], aborted)
  -- Phase 1: project the query-history list onto the single abort bit `decide (xGuess ∈ queried)`.
  have hmap :
      (ProbOracleComp.runWith oReal prog []).map (fun (a, q) => (a, decide (xGuess ∈ q))) =
        ProbOracleComp.runWith oFlag prog false := by
    simpa only [List.not_mem_nil, decide_false] using
      ProbOracleComp.runWith_map_state oReal oFlag (fun q => decide (xGuess ∈ q))
        (fun ⟨_, reqBits⟩ queried => by
          dsimp only [oReal, oFlag, dyVrfOracle]
          by_cases hlt : ofBits reqBits < B
          · have hltq : ofBits reqBits < P.G₀.order d := lt_of_lt_of_le hlt hBq
            simp only [hlt, hltq, decide_true, Bool.and_self, ↓reduceIte]
            cases dyWordEvalWithProof P d sk pk (ofBits reqBits) <;>
              simp [List.mem_cons, Bool.decide_or]
          · simp [hlt])
        prog []
  -- Phase 2: couple the flag-tracking oracle with `dyVrfSimOracle` up to the abort event.
  have hiub : ProbOracleComp.IdenticalUntilBad oFlag oSim (· = true) := by
    refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨_, reqBits⟩ s hs a s' hs'
      obtain rfl := Bool.eq_false_iff.mpr hs
      obtain rfl := Bool.eq_false_iff.mpr hs'
      dsimp only [oFlag, oSim, dyVrfSimOracle]
      by_cases hlt : ofBits reqBits < B
      · by_cases heq : ofBits reqBits = xGuess
        · rw [heq] at hlt ⊢
          simp [hlt]
        · have hne' : xGuess ≠ ofBits reqBits := Ne.symm heq
          have hr := hreply (ofBits reqBits) hlt heq
          simp [-encWordEvalOutput_apply, hlt, heq, hne', hr]
      · simp [hlt]
    · rintro ⟨_, reqBits⟩ s rfl x hx
      dsimp only [oFlag] at hx
      split_ifs at hx <;> simp_all
    · rintro ⟨_, reqBits⟩ s rfl x hx
      dsimp only [oSim, dyVrfSimOracle] at hx
      split_ifs at hx <;> simp_all
  -- Phase 3: transfer the bind via `hmap` and match non-aborted outcomes pointwise.
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  change (ProbOracleComp.runWith oReal prog []).bind
    (f ∘ fun (a, q) => (a, decide (xGuess ∈ q))) = _
  rw [← PMF.bind_map, hmap]
  apply Cslib.Probability.PMF.ext_bool
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun ⟨a, b⟩ => ?_
  cases b
  · rw [hiub.run_apply prog false a false Bool.false_ne_true]
  · simp [hf a]

/-! ### Shifted-polynomial algebra and single-guess simulation coupling -/

section ShiftedPolyAlgebra

variable {q : ℕ} [Fact q.Prime]

private lemma shiftedLinearPoly_const_ne_zero {bound xGuess : ℕ}
    (hbound : bound ≤ q) (hx : xGuess < bound) :
    (((shiftedLinearPoly q bound xGuess none).headD 0 : ℕ) : ZMod q) ≠ 0 := by
  have hsplit :
      (((shiftedLinearPoly q bound xGuess none).headD 0 : ℕ) : ZMod q) =
        Polynomial.evalCoeffList (0 : ZMod q)
          ((shiftedLinearPoly q bound xGuess none).map Nat.cast) := by
    rw [Polynomial.evalCoeffList_headD_add_tail, zero_mul, add_zero]
    cases shiftedLinearPoly q bound xGuess none <;> simp
  rw [hsplit, evalCoeffList_shiftedLinearPoly_none, Finset.prod_ne_zero_iff]
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [zero_add, sub_ne_zero, ne_eq, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hbound),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hx hbound)]
  exact hj

private lemma shiftedLinearPoly_bad_iff {bound xGuess : ℕ}
    (hx : xGuess < bound) (s : ZMod q) :
    (Polynomial.evalCoeffList (s + (xGuess : ZMod q))
        ((shiftedLinearPoly q bound xGuess none).map Nat.cast) = 0 ∨
      s + (xGuess : ZMod q) = 0) ↔
      ∃ j ∈ Finset.range bound, s + (j : ZMod q) = 0 := by
  rw [evalCoeffList_shiftedLinearPoly_none, Finset.prod_eq_zero_iff]
  constructor
  · rintro (⟨j, _, hzero⟩ | hzero)
    · exact ⟨j.val, Finset.mem_range.mpr j.isLt, by simpa [add_assoc] using hzero⟩
    · exact ⟨xGuess, Finset.mem_range.mpr hx, hzero⟩
  · rintro ⟨j, hj, hzero⟩
    rw [Finset.mem_range] at hj
    by_cases hjeq : j = xGuess
    · exact Or.inr (hjeq ▸ hzero)
    · refine Or.inl ⟨⟨j, hj⟩, by simp [hjeq], ?_⟩
      simpa [add_assoc] using hzero

private lemma natCast_ite_val_eq_ite (r₀ : ZMod q) :
    ((if r₀.val = 0 then 1 else r₀.val : ℕ) : ZMod q) = if r₀ = 0 then 1 else r₀ := by
  simp only [ZMod.val_eq_zero]
  split_ifs <;> simp

private lemma if_val_eq_zero_natCast_ne_zero (r₀ : ZMod q) :
    ((if r₀.val = 0 then 1 else r₀.val : ℕ) : ZMod q) ≠ 0 := by
  rw [natCast_ite_val_eq_ite]
  split_ifs with h0
  · exact one_ne_zero
  · exact h0

private lemma uniform_zmod_nonzero_mul_advantage_le {fα : ZMod q}
    (hfα : fα ≠ 0) (g : ZMod q → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ => g ((if r₀ = 0 then 1 else r₀) * fα))
      ((PMF.uniformOfFintype (ZMod q)).bind g) ≤ (q : ℝ≥0)⁻¹ := by
  have h1 :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ => g ((if r₀ = 0 then 1 else r₀) * fα))
        ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ => g (r₀ * fα)) ≤
        (({0} : Finset (ZMod q)).card : ℝ≥0) / q := by
    have h := Game.advantage_bind_uniformOfFintype_of_notMem_le {0}
      (fun r₀ => g ((if r₀ = 0 then 1 else r₀) * fα))
      (fun r₀ => g (r₀ * fα))
      fun r₀ hr₀ => by
        simp only [Finset.mem_singleton] at hr₀
        simp [hr₀]
    rwa [ZMod.card] at h
  have h2 :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ => g (r₀ * fα)) =
        (PMF.uniformOfFintype (ZMod q)).bind g :=
    Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight₀ fα hfα) g
  rw [h2] at h1
  simpa [one_div] using h1

end ShiftedPolyAlgebra

private abbrev qDbdhiPowers (P : PairingGroupFamily) (degree : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) : List (P.G₀.Carrier d) :=
  List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d

private abbrev qDbdhiTarget (P : PairingGroupFamily) (d : P.G₀.Desc) (isReal : Bool)
    (α β : ZMod (P.G₀.order d)) : P.GT.Carrier d :=
  if isReal then α⁻¹ • P.GT.generator d else β • P.GT.generator d

private abbrev qDbdhiInput (P : PairingGroupFamily) (degree : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (z : P.GT.Carrier d) : QDBDHIInput P :=
  ⟨n, d, qDbdhiPowers P degree n d α, α • P.G₁.generator d, z⟩

private abbrev shiftedPolyVal (q bound xGuess : ℕ) (α : ZMod q) : ZMod q :=
  Polynomial.evalCoeffList α ((shiftedLinearPoly q bound xGuess none).map Nat.cast)

private abbrev dyWordPK (P : PairingGroupFamily) (d : P.G₀.Desc) (δ s : ZMod (P.G₀.order d)) :
    WordPublicKey :=
  ⟨P.G₀.encode d (δ • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩

section SingleGuessSimulation

variable (P : PairingGroupFamily) {B degree : ℕ → ℕ}

private lemma qDbdhiCore_guard_eq (n : ℕ) (d : P.G₀.Desc) (hdeg : B n ≤ degree n)
    {xGuess : ℕ} (hx : xGuess < B n) (s : ZMod (P.G₀.order d)) :
    dyVrfSimBad P B
        (qDbdhiInput P degree n d (s + (xGuess : ZMod (P.G₀.order d))) 0) xGuess =
      decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hflen : (shiftedLinearPoly (P.G₀.order d) (B n) xGuess none).length ≤ degree n + 1 :=
    (length_shiftedLinearPoly_le _ (B n) xGuess none).trans (Nat.succ_le_succ hdeg)
  dsimp only [dyVrfSimBad, qDbdhiInput, qDbdhiPowers]
  rw [P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      (s + (xGuess : ZMod (P.G₀.order d))) (P.G₀.generator d) (degree n + 1) _ hflen,
    Bool.eq_iff_iff]
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
    (P.G₀.encode_injective d).eq_iff, (P.G₁.encode_injective d).eq_iff, decide_eq_true_eq]
  simp only [smul_eq_zero, P.G₀.generator_ne_zero d, P.G₁.generator_ne_zero d, or_false]
  exact shiftedLinearPoly_bad_iff hx s

private lemma dyVrfSimPublicKey_eq (n : ℕ) (d : P.G₀.Desc) (hdeg : B n ≤ degree n)
    {xGuess r : ℕ} (hx : xGuess < B n) (s : ZMod (P.G₀.order d)) (z : P.GT.Carrier d) :
    dyVrfSimPublicKey P B
        (qDbdhiInput P degree n d (s + (xGuess : ZMod (P.G₀.order d))) z) xGuess r =
      dyWordPK P d
        ((r : ZMod (P.G₀.order d)) *
          shiftedPolyVal (P.G₀.order d) (B n) xGuess (s + (xGuess : ZMod (P.G₀.order d)))) s := by
  simpa only [qDbdhiInput, qDbdhiPowers, dyWordPK, shiftedPolyVal, add_sub_cancel_right] using
    dyVrfSimPublicKey_ofFn P n (degree n) d hx (hdeg.trans (Nat.le_succ _))
      (s + (xGuess : ZMod (P.G₀.order d))) z

private lemma dyVrfSimReply_eq_wordEval (n : ℕ) (d : P.G₀.Desc) (hBq : B n ≤ P.G₀.order d)
    (hdeg : B n ≤ degree n) {xGuess xq r : ℕ} (hxq : xq < B n) (hne : xq ≠ xGuess)
    (s : ZMod (P.G₀.order d))
    (hnobad : ¬ ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    (match dyWordEvalWithProof P d
        ⟨((r : ZMod (P.G₀.order d)) *
            shiftedPolyVal (P.G₀.order d) (B n) xGuess
              (s + (xGuess : ZMod (P.G₀.order d)))).val, s.val⟩
        (dyWordPK P d
          ((r : ZMod (P.G₀.order d)) *
            shiftedPolyVal (P.G₀.order d) (B n) xGuess (s + (xGuess : ZMod (P.G₀.order d)))) s)
        xq with
    | some out => encWordEvalOutput out
    | none => []) =
      dyVrfSimReply P (B n) d xGuess r
        ((qDbdhiPowers P degree n d (s + (xGuess : ZMod (P.G₀.order d)))).map (P.G₀.encode d))
        xq := by
  let q := P.G₀.order d
  let α : ZMod q := s + (xGuess : ZMod q)
  let fα : ZMod q := shiftedPolyVal q (B n) xGuess α
  let δ : ZMod q := (r : ZMod q) * fα
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  -- Phase 1: rewrite `dyWordEvalWithProof` to its algebraic form at the non-singular point `xq`.
  have hxq_ord : xq < P.G₀.order d := lt_of_lt_of_le hxq hBq
  have hs0 : s ≠ 0 := fun h =>
    hnobad ⟨0, Finset.mem_range.mpr (Nat.zero_lt_of_lt hxq), by simp [h]⟩
  have hne0 : s + (xq : ZMod q) ≠ 0 :=
    fun h => hnobad ⟨xq, Finset.mem_range.mpr hxq, h⟩
  have hev := dyWordEvalWithProof_eq_evalWithProof P d ⟨δ.val, s.val⟩
    (δ • P.G₀.generator d) (P.G₁.encode d (s • P.G₁.generator d)) xq
  rw [ZMod.natCast_zmod_val] at hev
  simp only [hxq_ord, ne_eq, hs0, not_false_eq_true, and_self, ↓reduceIte,
    Params.evalWithProof, hne0, Option.map_some] at hev
  rw [hev]
  -- Phase 2: evaluate the quotient shifted polynomial via `dyVrfSimReply_ofFn` and match proofs.
  have hqα : (s + (xq : ZMod q)) *
      Polynomial.evalCoeffList α ((shiftedLinearPoly q (B n) xGuess (some xq)).map Nat.cast) =
      fα := by
    simpa [α, fα, shiftedPolyVal, add_assoc] using
      evalCoeffList_shiftedLinearPoly_some (q := q) hxq hne α
  have hinv : Polynomial.evalCoeffList α
      ((shiftedLinearPoly q (B n) xGuess (some xq)).map Nat.cast) = fα * (s + (xq : ZMod q))⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hne0).mpr (by rw [mul_comm, hqα])
  have hπ : ((r : ZMod q) * Polynomial.evalCoeffList α
        ((shiftedLinearPoly q (B n) xGuess (some xq)).map (Nat.cast : ℕ → ZMod q))) •
        P.G₀.generator d =
      (s + (xq : ZMod q))⁻¹ • (δ • P.G₀.generator d) := by
    rw [hinv, smul_smul]
    congr 1
    dsimp only [δ]
    ring
  rw [dyVrfSimReply_ofFn P (B n) (degree n) d hxq (hdeg.trans (Nat.le_succ _)) α, hπ]
  simp only [dyParams, Params.proof, Params.eval, Params.target, LinearMap.map_smul,
    LinearMap.smul_apply]

private lemma qDbdhiCore_challenge_real (n : ℕ) (d : P.G₀.Desc) (hdeg : B n ≤ degree n)
    {xGuess r : ℕ} (s : ZMod (P.G₀.order d))
    (hα0 : s + (xGuess : ZMod (P.G₀.order d)) ≠ 0) :
    dyVrfSimChallengeWord P B
        (qDbdhiInput P degree n d (s + (xGuess : ZMod (P.G₀.order d)))
          ((s + (xGuess : ZMod (P.G₀.order d)))⁻¹ • P.GT.generator d)) xGuess r =
      P.GT.encode d
        ((dyParams P d
            (((r : ZMod (P.G₀.order d)) *
              shiftedPolyVal (P.G₀.order d) (B n) xGuess (s + (xGuess : ZMod (P.G₀.order d)))) •
              P.G₀.generator d)).eval s (xGuess : ZMod (P.G₀.order d))) := by
  let q := P.G₀.order d
  let α : ZMod q := s + (xGuess : ZMod q)
  let fCoeffs := shiftedLinearPoly q (B n) xGuess none
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  -- Phase 1: push both sides into scalar multiples of `P.GT.generator d`.
  rw [qDbdhiInput, qDbdhiPowers,
    dyVrfSimChallengeWord_ofFn P n (degree n) d (hdeg.trans (Nat.le_succ _)) α
      (α⁻¹ • P.GT.generator d)]
  dsimp only [dyParams, Params.eval, Params.target]
  rw [smul_smul, ← add_smul, smul_smul, LinearMap.map_smul, LinearMap.smul_apply, P.pair_generator,
    smul_smul]
  congr 2
  -- Phase 2: split `f(α) = f(0) + α * f_tail(α)` and divide by `α ≠ 0`.
  have hheadD : (fCoeffs.map (Nat.cast : ℕ → ZMod q)).headD 0 = (fCoeffs.headD 0 : ZMod q) := by
    cases fCoeffs <;> simp
  have htail : (fCoeffs.map (Nat.cast : ℕ → ZMod q)).tail = fCoeffs.tail.map Nat.cast := by
    cases fCoeffs <;> rfl
  have hs : shiftedPolyVal q (B n) xGuess α =
      (fCoeffs.headD 0 : ZMod q) + α * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast) := by
    dsimp only [shiftedPolyVal]
    rw [← hheadD, ← htail]
    exact Polynomial.evalCoeffList_headD_add_tail α (fCoeffs.map (Nat.cast : ℕ → ZMod q))
  have hhead : Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast) +
      (fCoeffs.headD 0 : ZMod q) * α⁻¹ =
      shiftedPolyVal q (B n) xGuess α * α⁻¹ := by
    calc Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast) +
          (fCoeffs.headD 0 : ZMod q) * α⁻¹
        = ((fCoeffs.headD 0 : ZMod q) +
            α * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)) * α⁻¹ := by
          rw [add_mul, mul_comm α _, mul_assoc, mul_inv_cancel₀ hα0, mul_one, add_comm]
      _ = shiftedPolyVal q (B n) xGuess α * α⁻¹ := by rw [← hs]
  rw [hhead]
  ring

private lemma qDbdhiCore_challenge_random (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc)
    (hBq : B n ≤ P.G₀.order d) (hdeg : B n ≤ degree n) {xGuess r : ℕ} (hx : xGuess < B n)
    (hr0 : (r : ZMod (P.G₀.order d)) ≠ 0) (α : ZMod (P.G₀.order d)) (stateWord : List Bool) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun β =>
      ProbComp.eval (A.guess n
        (dyVrfSimChallengeWord P B
          (qDbdhiInput P degree n d α (β • P.GT.generator d)) xGuess r) stateWord)) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
      ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d)) stateWord) := by
  let q := P.G₀.order d
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  let fCoeffs := shiftedLinearPoly q (B n) xGuess none
  have hf0 : ((fCoeffs.headD 0 : ℕ) : ZMod q) ≠ 0 := shiftedLinearPoly_const_ne_zero hBq hx
  have hcoeff : ((r * fCoeffs.headD 0 : ℕ) : ZMod q) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hr0 hf0
  -- Re-index the uniform scalar `β` by the affine permutation `β ↦ (r * f(0)) * β + r * f_tail(α)`.
  let e : Equiv.Perm (ZMod q) := (Equiv.mulLeft₀ _ hcoeff).trans
    (Equiv.addRight ((r : ZMod q) * Polynomial.evalCoeffList α (fCoeffs.tail.map Nat.cast)))
  have heq :
      ((PMF.uniformOfFintype (ZMod q)).bind fun β =>
        ProbComp.eval (A.guess n (dyVrfSimChallengeWord P B
          (qDbdhiInput P degree n d α (β • P.GT.generator d)) xGuess r) stateWord)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        ProbComp.eval (A.guess n (P.GT.encode d ((e β) • P.GT.generator d)) stateWord) := by
    peel_binds β
    rw [qDbdhiInput, qDbdhiPowers,
      dyVrfSimChallengeWord_ofFn P n (degree n) d (hdeg.trans (Nat.le_succ _)) α
        (β • P.GT.generator d),
      smul_smul, ← add_smul, smul_smul]
    congr 4
    simp only [e, Equiv.coe_trans, Function.comp_apply, Equiv.coe_addRight, Equiv.mulLeft₀_apply,
      Nat.cast_mul, fCoeffs]
    ring
  rw [heq]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv e
    (fun β => ProbComp.eval (A.guess n (P.GT.encode d (β • P.GT.generator d)) stateWord))

private lemma qDbdhiCore_postChoose_bisim_eq (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc)
    (isReal : Bool) (hBq : B n ≤ P.G₀.order d) (hdeg : B n ≤ degree n) {xGuess r : ℕ}
    (hx : xGuess < B n) (hr0 : (r : ZMod (P.G₀.order d)) ≠ 0) (s : ZMod (P.G₀.order d))
    (hα0 : s + (xGuess : ZMod (P.G₀.order d)) ≠ 0) (choice : WordChoice) (queried : List ℕ) :
    (if decide (xGuess ∈ queried) || !(choice.xStar < B n) || !(choice.xStar == xGuess) then
      PMF.pure false
     else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
       ProbComp.eval (A.guess n
         (dyVrfSimChallengeWord P B
           (qDbdhiInput P degree n d (s + (xGuess : ZMod (P.G₀.order d)))
             (qDbdhiTarget P d isReal (s + (xGuess : ZMod (P.G₀.order d))) β)) xGuess r)
         choice.stateWord)) =
    (if !(choice.xStar < B n && choice.xStar < P.G₀.order d) || decide (choice.xStar ∈ queried) ||
        !(choice.xStar == xGuess) then
      PMF.pure false
     else if isReal then
       ProbComp.eval (A.guess n
         (P.GT.encode d
           ((dyParams P d
               (((r : ZMod (P.G₀.order d)) *
                 shiftedPolyVal (P.G₀.order d) (B n) xGuess
                   (s + (xGuess : ZMod (P.G₀.order d)))) •
                 P.G₀.generator d)).eval s (choice.xStar : ZMod (P.G₀.order d))))
         choice.stateWord)
     else
       (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
         ProbComp.eval
           (A.guess n (P.GT.encode d (β • P.GT.generator d)) choice.stateWord)) := by
  rcases eq_or_ne choice.xStar xGuess with hxEq | hxNe
  · rw [hxEq]
    have hxq : xGuess < P.G₀.order d := lt_of_lt_of_le hx hBq
    by_cases hmem : xGuess ∈ queried
    · simp [hx, hxq, hmem]
    · simp only [hx, hxq, hmem, decide_true, decide_false, beq_self_eq_true, Bool.and_self]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      cases isReal
      · simp only [Bool.false_eq_true, ↓reduceIte, qDbdhiTarget]
        exact qDbdhiCore_challenge_random P A n d hBq hdeg hx hr0 _ choice.stateWord
      · simp only [↓reduceIte, qDbdhiTarget, PMF.bind_const]
        exact congrArg (fun w => ProbComp.eval (A.guess n w choice.stateWord))
          (qDbdhiCore_challenge_real P n d hdeg s hα0)
  · simp [hxNe]

private lemma qDbdhiCore_bind_beta_swap (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc)
    (isReal : Bool) (hdeg : B n ≤ degree n) {xGuess : ℕ} (hx : xGuess < B n)
    (s : ZMod (P.G₀.order d)) (r : ℕ)
    (hnobad : ¬ ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun β =>
      qDbdhiCore P degree B A n d isReal xGuess r (s + (xGuess : ZMod (P.G₀.order d))) β) =
      (ProbComp.eval
        (((A.choose n d
            (dyWordPK P d
              ((r : ZMod (P.G₀.order d)) *
                shiftedPolyVal (P.G₀.order d) (B n) xGuess (s + (xGuess : ZMod (P.G₀.order d))))
              s)).runState
          (dyVrfSimOracle P (B n) d xGuess r
            ((qDbdhiPowers P degree n d (s + (xGuess : ZMod (P.G₀.order d)))).map
              (P.G₀.encode d)))).run false)).bind
        fun (choice, aborted) =>
          if aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess) then PMF.pure false
          else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            ProbComp.eval (A.guess n
              (dyVrfSimChallengeWord P B
                (qDbdhiInput P degree n d (s + (xGuess : ZMod (P.G₀.order d)))
                  (qDbdhiTarget P d isReal (s + (xGuess : ZMod (P.G₀.order d))) β)) xGuess r)
              choice.stateWord) := by
  let q := P.G₀.order d
  let α : ZMod q := s + (xGuess : ZMod q)
  let δ : ZMod q := (r : ZMod q) * shiftedPolyVal q (B n) xGuess α
  -- Phase 1: unfold `qDbdhiCore` using the clean guard and public-key simulation identities.
  have hL : ∀ β,
      qDbdhiCore P degree B A n d isReal xGuess r (s + (xGuess : ZMod (P.G₀.order d))) β =
      (ProbComp.eval
        (((A.choose n d (dyWordPK P d δ s)).runState
          (dyVrfSimOracle P (B n) d xGuess r
            ((qDbdhiPowers P degree n d α).map (P.G₀.encode d)))).run false)).bind
        fun (choice, aborted) =>
          if aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess) then PMF.pure false
          else
            ProbComp.eval (A.guess n
              (dyVrfSimChallengeWord P B
                (qDbdhiInput P degree n d α (qDbdhiTarget P d isReal α β)) xGuess r)
              choice.stateWord) := by
    intro β
    dsimp only [qDbdhiCore, dyVrfSimRunWithR]
    have hbadEq : dyVrfSimBad P B
        (qDbdhiInput P degree n d α (qDbdhiTarget P d isReal α β)) xGuess = false := by
      simpa only [dyVrfSimBad, qDbdhiInput, qDbdhiPowers] using
        (qDbdhiCore_guard_eq P n d hdeg hx s).trans (decide_eq_false hnobad)
    rw [hbadEq]
    simp only [Bool.false_eq_true, ↓reduceIte, dyVrfSimAfterChoose, ProbComp.eval_bind]
    rw [dyVrfSimPublicKey_eq P n d hdeg hx s (qDbdhiTarget P d isReal α β)]
    peel_binds res
    rcases res with ⟨choice, aborted⟩
    by_cases hb : aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess)
    · simp only [hb, ↓reduceIte, ProbComp.eval_pure]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rfl
  -- Phase 2: commute the independent `β` draw past the query stage `A.choose`.
  simp_rw [hL]
  rw [PMF.bind_comm]
  peel_binds res
  rcases res with ⟨choice, aborted⟩
  by_cases hb : aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess)
  · simp only [hb, ↓reduceIte, PMF.bind_const]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rfl

private lemma qDbdhiCore_eq_dyVrfCoreUnifAtGuess (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc)
    (isReal : Bool) (hBq : B n ≤ P.G₀.order d) (hdeg : B n ≤ degree n) {xGuess : ℕ}
    (hx : xGuess < B n) (s r₀ : ZMod (P.G₀.order d)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun β =>
      qDbdhiCore P degree B A n d isReal xGuess (if r₀.val = 0 then 1 else r₀.val)
        (s + (xGuess : ZMod (P.G₀.order d))) β) =
      dyVrfCoreUnifAtGuess P B A n d isReal xGuess
        ((((if r₀.val = 0 then 1 else r₀.val : ℕ) : ZMod (P.G₀.order d))) *
          shiftedPolyVal (P.G₀.order d) (B n) xGuess (s + (xGuess : ZMod (P.G₀.order d)))) s := by
  let q := P.G₀.order d
  let r := if r₀.val = 0 then 1 else r₀.val
  let α : ZMod q := s + (xGuess : ZMod q)
  let fα : ZMod q := shiftedPolyVal q (B n) xGuess α
  let δ : ZMod q := (r : ZMod q) * fα
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hrz : (r : ZMod q) ≠ 0 := if_val_eq_zero_natCast_ne_zero r₀
  by_cases hbad : ∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0
  · -- Bad secret exponent `s`: both simulator and core game abort immediately to `PMF.pure false`.
    have hbody : ∀ β,
        qDbdhiCore P degree B A n d isReal xGuess (if r₀.val = 0 then 1 else r₀.val)
          (s + (xGuess : ZMod (P.G₀.order d))) β = PMF.pure false := by
      intro β
      dsimp only [qDbdhiCore, dyVrfSimRunWithR]
      have hbadEq : dyVrfSimBad P B
          (qDbdhiInput P degree n d α (qDbdhiTarget P d isReal α β)) xGuess = true := by
        simpa only [dyVrfSimBad, qDbdhiInput, qDbdhiPowers] using
          (qDbdhiCore_guard_eq P n d hdeg hx s).trans (decide_eq_true hbad)
      rw [hbadEq]
      simp
    simp_rw [hbody]
    rw [PMF.bind_const]
    dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
    simp only [decide_eq_true hbad, Bool.or_true, ↓reduceIte]
  · -- Good secret exponent `s`: push `β` inside `A.choose`, apply oracle bisimulation, and match
    -- the post-challenge distribution pointwise.
    have hnobad_α : α ≠ 0 := fun h => hbad ⟨xGuess, Finset.mem_range.mpr hx, h⟩
    have hnobad_f : fα ≠ 0 := fun h => hbad ((shiftedLinearPoly_bad_iff hx s).mp (Or.inl h))
    have hδ0 : δ ≠ 0 := mul_ne_zero hrz hnobad_f
    rw [qDbdhiCore_bind_beta_swap P A n d isReal hdeg hx s r hbad]
    have hcondF : (!(B n ≤ P.G₀.order d) || decide (δ = 0) ||
        decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)) = false := by
      simp only [decide_eq_true hBq, decide_eq_false hδ0, decide_eq_false hbad,
        Bool.not_true, Bool.false_or]
    dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
    rw [hcondF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hbisim := (runState_dyVrfOracle_bisim P (B n) d hBq ⟨δ.val, s.val⟩ (dyWordPK P d δ s)
      xGuess r ((qDbdhiPowers P degree n d α).map (P.G₀.encode d))
      (fun xq hxq hne => dyVrfSimReply_eq_wordEval P n d hBq hdeg hxq hne s hbad)
      (fun (choice, aborted) =>
        if aborted || !(choice.xStar < B n) || !(choice.xStar == xGuess) then PMF.pure false
        else (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          ProbComp.eval (A.guess n
            (dyVrfSimChallengeWord P B
              (qDbdhiInput P degree n d α (qDbdhiTarget P d isReal α β)) xGuess r)
            choice.stateWord))
      (fun _ => by simp) (A.choose n d (dyWordPK P d δ s))).symm
    rw [hbisim]
    congr 1
    funext ⟨choice, queried⟩
    exact qDbdhiCore_postChoose_bisim_eq P A n d isReal hBq hdeg hx hrz s hnobad_α choice queried

end SingleGuessSimulation

private lemma dyVrfCoreUnifAtGuess_eq_pure_false_of_bad (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ)
    (δ s : ZMod (P.G₀.order d))
    (hbad : ∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0) :
    dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s = PMF.pure false := by
  dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreBody]
  rw [decide_eq_true hbad]
  simp only [Bool.or_true, ↓reduceIte]

/-- Single-guess slice bound: for fixed `d` and `xGuess < B n` with `B n ≤ order d` and
`B n ≤ degree n`, replacing the `q`-DBDHI simulator slice with the uniformized core game at
`xGuess` incurs advantage at most `(order d)⁻¹`. -/
theorem qDbdhiSlice_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hBq : B n ≤ P.G₀.order d) (hdeg : B n ≤ degree n) {xGuess : ℕ} (hx : xGuess < B n) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            qDbdhiCore P degree B A n d isReal xGuess
              (if r₀.val = 0 then 1 else r₀.val) α β)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s) ≤
      (P.G₀.order d : ℝ≥0)⁻¹ := by
  let q := P.G₀.order d
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  -- Phase 1: shift `α = s + xGuess` and replace the simulator core with `dyVrfCoreUnifAtGuess`.
  have hshift :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            qDbdhiCore P degree B A n d isReal xGuess
              (if r₀.val = 0 then 1 else r₀.val) α β) =
      (PMF.uniformOfFintype (ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
          dyVrfCoreUnifAtGuess P B A n d isReal xGuess
            ((if r₀ = 0 then (1 : ZMod q) else r₀) *
              shiftedPolyVal q (B n) xGuess (s + (xGuess : ZMod q))) s := by
    rw [PMF.bind_comm]
    symm
    relabel_uniform (fun s : ZMod q => s + (xGuess : ZMod q)) with s
    peel_binds r₀
    rw [qDbdhiCore_eq_dyVrfCoreUnifAtGuess P A n d isReal hBq hdeg hx s r₀, natCast_ite_val_eq_ite]
  -- Phase 2: for each good `s`, `f(s + xGuess) ≠ 0` so multiplying by nonzero `r₀` is `q⁻¹`-close
  -- to uniform `δ`.
  rw [hshift, PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))
    (dyVrfCoreUnifAtGuess P B A n d isReal xGuess)]
  peel_binds s
  by_cases hbad : ∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0
  · have hzero (f : ZMod q → ZMod q) :
        ((PMF.uniformOfFintype (ZMod q)).bind fun t =>
          dyVrfCoreUnifAtGuess P B A n d isReal xGuess (f t) s) = PMF.pure false := by
      simp_rw [dyVrfCoreUnifAtGuess_eq_pure_false_of_bad P B A n d isReal xGuess _ s hbad]
      exact PMF.bind_const _ _
    rw [hzero, hzero, Game.advantage_self]
    exact zero_le
  · have hfα : shiftedPolyVal q (B n) xGuess (s + (xGuess : ZMod q)) ≠ 0 :=
      fun h => hbad ((shiftedLinearPoly_bad_iff hx s).mp (Or.inl h))
    exact uniform_zmod_nonzero_mul_advantage_le hfα
      (fun δ => dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s)

end Cslib.Crypto.DodisYampolskiyVRF
