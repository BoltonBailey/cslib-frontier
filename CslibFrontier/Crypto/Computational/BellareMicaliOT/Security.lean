/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.BellareMicaliOT.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Protocols.BellareMicaliOT
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational Security of Word-Level CRS Bellare–Micali Oblivious Transfer

This module proves three security properties for the word-level common-reference-string (CRS)
Bellare–Micali 1-out-of-2 oblivious transfer protocol defined in
`CslibFrontier.Crypto.Computational.BellareMicaliOT.Scheme`, using only the standard
`PrimeOrderGroupFamily.DDH` and `PrimeOrderGroupFamily.CDH` assumptions (no new hardness
assumptions and no random oracle):

1. **Unconditional statistical receiver privacy (`closeTo_bmOTReceiverQuery_choice`,
   `negligible_advantage_bmOTReceiverPrivacy`):** for any group element `C : F.Carrier d` (even
   chosen by an unbounded malicious sender that knows the discrete logarithm of `C`), the
   receiver's Round 1 message distributions for choice bits `false` and `true` are within total
   variation distance `2 / 2 ^ n` (reusing `BellareMicaliOT.map_ddhOTReceiverMsg_eq_iff` and
   `PrimeOrderGroupFamily.closeTo_uniform_sampleExp`).
2. **Semi-honest sender privacy under `DDH` (`DDH.bmOTSemiHonestSenderSecure`):** an explicit
   uniform strict-PPT simulator `bmOTSemiHonestSenderSim` (seeing only the receiver's choice bit
   `σ` and chosen message `m_σ`, never `m_{1-σ}`) reproduces the receiver's full view
   `(cWord, b, msg, resp)` within distinguishing advantage `ddhAdv + 5 / 2 ^ n`, proved via the
   explicit uniform strict-PPT DDH distinguisher `bmOTSemiHonestToDDHDistinguisher`.
3. **Malicious-receiver simultaneous-recovery security for independent uniform random group-element
   messages under `CDH` (`CDH.bmOTMaliciousBothRandomMessagesSecure`):** against any uniform
   strict-PPT two-stage malicious receiver `R` outputting an arbitrary Round 1 query `msg` after
   seeing `(n, d, cWord)`, the probability that the sender accepts (`bmOTValidQuery`) and `R`
   recovers both independent uniform random group-element sender messages `(m₀, m₁)` is at most
   `cdhWordSucc + expected_inv_order + 8 / 2 ^ n`, proved via the explicit uniform strict-PPT
   word-CDH reduction `bmOTMaliciousToWordCDHAdversary` and
   `DecodablePrimeOrderGroupFamily.cdh_iff_encoded` (together with
   `CDH.negligible_expected_inv_order`). Full simulation-based malicious-receiver security for
   arbitrary chosen messages is not proved here.

## Main definitions

* `Cslib.Crypto.BellareMicaliOT.bmOTReceiverPrivacyGame`: receiver choice-bit distinguishing
  experiment against an arbitrary (possibly unbounded, malicious) sender.
* `Cslib.Crypto.BellareMicaliOT.BMOTEnvChooseIn`, `.BMOTEnvChooseOut`, `.BMOTEnvDistIn`,
  `.BMOTSemiHonestEnv`, `.BMOTSimIn`, `.BMOTSimOut`, `.bmOTSemiHonestSenderSim`,
  `.bmOTSemiHonestSenderRealGame`, `.bmOTSemiHonestSenderIdealGame`,
  `.bmOTSemiHonestToDDHDistinguisher`: semi-honest sender-privacy game, PPT simulator, and DDH
  reduction.
* `Cslib.Crypto.BellareMicaliOT.BMOTMalChooseOut`, `.BMOTMalGuessIn`, `.BMOTMaliciousReceiver`,
  `.bmOTMaliciousBothMessagesGame`, `.bmOTMaliciousToWordCDHAdversary`: malicious-receiver
  simultaneous-recovery game and word-CDH reduction.

## Main results

* `Cslib.Crypto.BellareMicaliOT.closeTo_bmOTReceiverQuery_choice`,
  `Cslib.Crypto.BellareMicaliOT.advantage_bmOTReceiverPrivacyGame_le`,
  `Cslib.Crypto.BellareMicaliOT.negligible_advantage_bmOTReceiverPrivacy`: unconditional
  statistical receiver privacy (`≤ 2 / 2 ^ n`).
* `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTSemiHonestSenderSim`,
  `Cslib.Crypto.BellareMicaliOT.isPPT_bmOTSemiHonestToDDHDistinguisher`,
  `Cslib.Crypto.BellareMicaliOT.advantage_bmOTSemiHonestSender_le_ddh`,
  `Cslib.Crypto.BellareMicaliOT.DDH.bmOTSemiHonestSenderSecure`: semi-honest sender privacy under
  `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.BellareMicaliOT.isPPT_bmOTMaliciousToWordCDHAdversary`,
  `Cslib.Crypto.BellareMicaliOT.succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord`,
  `Cslib.Crypto.BellareMicaliOT.CDH.bmOTMaliciousBothRandomMessagesSecure`: malicious-receiver
  simultaneous-recovery security for independent uniform random group-element messages under
  `PrimeOrderGroupFamily.CDH`.

## Scope

The protocol is inspired by M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and
Applications" (CRYPTO 1989); the primary paper was not consulted at source, so the theorems here
are presented as standalone computational security results for this word-level CRS Diffie–Hellman
OT construction rather than cited-paper locator claims.
-/

public section

namespace Cslib.Crypto.BellareMicaliOT

open Cslib.Probability Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Unconditional statistical receiver privacy -/

/-- For any group element CRS `C : F.Carrier d` (even chosen maliciously with known discrete log),
the receiver's Round 1 message distributions for `σ = false` and `σ = true` are within statistical
distance `2 / 2 ^ n`. -/
theorem closeTo_bmOTReceiverQuery_choice (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (C : F.Carrier d) :
    CloseTo
      ((ProbComp.eval (bmOTReceiverQuery F n d (F.encode d C) false)).map Prod.fst)
      ((ProbComp.eval (bmOTReceiverQuery F n d (F.encode d C) true)).map Prod.fst)
      (((2 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let encPair : F.Carrier d × F.Carrier d → BMOTReceiverMsg :=
    fun p => ⟨F.encode d p.1, F.encode d p.2⟩
  have hσ : ∀ σ : Bool,
      CloseTo
        ((PMF.uniformOfFintype (ZMod (F.order d))).map
          fun b => encPair (ddhOTReceiverMsg (F.generator d) σ b C))
        ((ProbComp.eval (bmOTReceiverQuery F n d (F.encode d C) σ)).map Prod.fst)
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    intro σ
    have hmap := (F.closeTo_uniform_sampleExp n d).map
      fun b : ZMod (F.order d) => encPair (ddhOTReceiverMsg (F.generator d) σ b C)
    have hrhs : ((ProbComp.eval (F.sampleExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))).map
          (fun b => encPair (ddhOTReceiverMsg (F.generator d) σ b C)) =
        (ProbComp.eval (bmOTReceiverQuery F n d (F.encode d C) σ)).map Prod.fst := by
      simp only [bmOTReceiverQuery, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp,
        PMF.map_bind, PMF.pure_map, Function.comp_def, encPair, bmOTReceiverMsgOf_encode]
      exact (PMF.bind_pure_comp _ _).symm
    rw [hrhs] at hmap
    exact hmap
  obtain ⟨c, hc⟩ := F.smul_generator_surjective d C
  have hEq :
      (PMF.uniformOfFintype (ZMod (F.order d))).map
        (fun b => ddhOTReceiverMsg (F.generator d) false b C) =
      (PMF.uniformOfFintype (ZMod (F.order d))).map
        (fun b => ddhOTReceiverMsg (F.generator d) true b C) :=
    (Cslib.Crypto.Protocols.BellareMicaliOT.map_ddhOTReceiverMsg_eq_iff
      (F.generator d) C).mpr ⟨c, hc.symm⟩
  have hEqEnc :
      (PMF.uniformOfFintype (ZMod (F.order d))).map
        (fun b => encPair (ddhOTReceiverMsg (F.generator d) false b C)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).map
        (fun b => encPair (ddhOTReceiverMsg (F.generator d) true b C)) := by
    simpa only [PMF.map_comp, Function.comp_def] using congrArg (PMF.map encPair) hEq
  have htr := (hσ false).symm.trans (hEqEnc ▸ hσ true)
  exact htr.mono (le_of_eq (by rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]))

/-- Receiver choice-bit privacy game against an arbitrary (possibly unbounded, malicious) sender
that picks `C : F.Carrier d` and state `st` from `(n, d)` and distinguishes the receiver's Round 1
message for choice bit `σ`. -/
@[expose] noncomputable def bmOTReceiverPrivacyGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (chooseCRS : ℕ → (d : F.Desc) → ProbComp (F.Carrier d × List Bool))
    (distinguish : ℕ → F.Desc → List Bool → BMOTReceiverMsg → Game)
    (σ : Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (chooseCRS n d)).bind fun (C, st) =>
      ((ProbComp.eval (bmOTReceiverQuery F n d (F.encode d C) σ)).map Prod.fst).bind
        fun msg => distinguish n d st msg

/-- Concrete statistical bound `≤ 2 / 2 ^ n` for receiver choice-bit privacy against any sender. -/
theorem advantage_bmOTReceiverPrivacyGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (chooseCRS : ℕ → (d : F.Desc) → ProbComp (F.Carrier d × List Bool))
    (distinguish : ℕ → F.Desc → List Bool → BMOTReceiverMsg → Game) (n : ℕ) :
    Game.advantage (bmOTReceiverPrivacyGame F setup chooseCRS distinguish false n)
      (bmOTReceiverPrivacyGame F setup chooseCRS distinguish true n) ≤ 2 / 2 ^ n := by
  unfold bmOTReceiverPrivacyGame
  peel_binds d crs
  exact Game.advantage_bind_le_of_closeTo (closeTo_bmOTReceiverQuery_choice F n d crs.1)
    (distinguish n d crs.2)

/-- **Unconditional receiver privacy**: against every (possibly unbounded, malicious) sender
choosing any CRS group element `C : F.Carrier d`, the choice-bit distinguishing advantage is
negligible. -/
theorem negligible_advantage_bmOTReceiverPrivacy (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (chooseCRS : ℕ → (d : F.Desc) → ProbComp (F.Carrier d × List Bool))
    (distinguish : ℕ → F.Desc → List Bool → BMOTReceiverMsg → Game) :
    Negligible fun n =>
      Game.advantage (bmOTReceiverPrivacyGame F setup chooseCRS distinguish false n)
        (bmOTReceiverPrivacyGame F setup chooseCRS distinguish true n) := by
  negligible using advantage_bmOTReceiverPrivacyGame_le F setup chooseCRS distinguish

/-! ### Semi-honest sender privacy under `DDH` -/

/-- Stage-1 input to an OT environment or malicious receiver: `(n, d, cWord)`. -/
structure BMOTEnvChooseIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool

/-- Canonical encoding for `BMOTEnvChooseIn`. -/
enc_structure encBMOTEnvChooseIn (F : PrimeOrderGroupFamily) : BMOTEnvChooseIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits

/-- Stage-1 output of a semi-honest sender-privacy environment: sender messages `(msg₀, msg₁)`,
receiver choice `choice`, and saved state `state`. -/
structure BMOTEnvChooseOut where
  /-- Encoded branch-`false` message `m₀`. -/
  msg₀ : List Bool
  /-- Encoded branch-`true` message `m₁`. -/
  msg₁ : List Bool
  /-- Receiver's choice bit `σ`. -/
  choice : Bool
  /-- Auxiliary state passed to the distinguishing stage. -/
  state : List Bool

/-- Canonical encoding for `BMOTEnvChooseOut`. -/
enc_structure encBMOTEnvChooseOut : BMOTEnvChooseOut where
  msg₀ : encBits,
  msg₁ : encBits,
  choice : encBool,
  state : encBits

/-- Stage-2 distinguishing input for semi-honest sender privacy: the receiver's full view
`(n, d, cWord, b, msg, resp)` together with Stage-1 state `state`. -/
structure BMOTEnvDistIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Receiver's sampled secret exponent `b` (binary `encNat`). -/
  secret : ℕ
  /-- Receiver's Round 1 query. -/
  query : BMOTReceiverMsg
  /-- Sender's Round 2 response. -/
  resp : BMOTSenderResp
  /-- Stage-1 auxiliary state. -/
  state : List Bool

/-- Canonical encoding for `BMOTEnvDistIn`. -/
enc_structure encBMOTEnvDistIn (F : PrimeOrderGroupFamily) : BMOTEnvDistIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  secret : encNat,
  query : encBMOTReceiverMsg,
  resp : encBMOTSenderResp,
  state : encBits

/-- Two-stage environment for semi-honest sender privacy. -/
structure BMOTSemiHonestEnv (F : PrimeOrderGroupFamily) where
  /-- Chooses `(m₀, m₁, σ, st)` given `(n, d, cWord)`. -/
  choose : BMOTEnvChooseIn F → ProbComp BMOTEnvChooseOut
  /-- Distinguishes real vs. simulated receiver views. -/
  distinguish : BMOTEnvDistIn F → ProbComp Bool

/-- Uniform strict-PPT membership for a two-stage semi-honest sender-privacy environment. -/
@[expose] def BMOTSemiHonestEnv.IsPPT {F : PrimeOrderGroupFamily} (env : BMOTSemiHonestEnv F) :
    Prop :=
  IsPPTOn (encBMOTEnvChooseIn F) encBMOTEnvChooseOut env.choose ∧
    IsPPTOn (encBMOTEnvDistIn F) encBool env.distinguish

/-- Input record for the semi-honest sender-privacy simulator (receives only the chosen message
`chosenMsg`, never the unchosen message). -/
structure BMOTSimIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Receiver's choice bit `σ`. -/
  choice : Bool
  /-- Encoded chosen message `m_σ`. -/
  chosenMsg : List Bool

/-- Canonical encoding for `BMOTSimIn`. -/
enc_structure encBMOTSimIn (F : PrimeOrderGroupFamily) : BMOTSimIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  choice : encBool,
  chosenMsg : encBits

/-- Output record of `bmOTSemiHonestSenderSim`: simulated `(secret, query, resp)`. -/
structure BMOTSimOut where
  /-- Simulated receiver exponent `b`. -/
  secret : ℕ
  /-- Simulated receiver query. -/
  query : BMOTReceiverMsg
  /-- Simulated sender response. -/
  resp : BMOTSenderResp

/-- Canonical encoding for `BMOTSimOut`. -/
enc_structure encBMOTSimOut : BMOTSimOut where
  secret : encNat,
  query : encBMOTReceiverMsg,
  resp : encBMOTSenderResp

/-- Semi-honest sender-privacy simulator: given `(n, d, cWord, σ, chosenMsgWord)` without the
unchosen message, samples independent `b, rChosen, rUnchosen, u ← F.sampleExp n d`, builds the
honest chosen ciphertext `(rChosen • g, b • (rChosen • g) + m_σ)`, and fills the unchosen branch
with `(rUnchosen • g, u • g)`. -/
@[expose] noncomputable def bmOTSemiHonestSenderSim (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cWord : List Bool) (σ : Bool) (chosenMsgWord : List Bool) :
    ProbComp BMOTSimOut := do
  let b ← F.sampleExp n d
  let rChosen ← F.sampleExp n d
  let rUnchosen ← F.sampleExp n d
  let u ← F.sampleExp n d
  let msg := bmOTReceiverMsgOf F d cWord σ b
  let ephChosen := F.encodeElGamalPublicKey (d, rChosen)
  let ephUnchosen := F.encodeElGamalPublicKey (d, rUnchosen)
  let chosenBody := F.add (d, F.smul (d, b, ephChosen), chosenMsgWord)
  let unchosenBody := F.encodeElGamalPublicKey (d, u)
  let resp : BMOTSenderResp :=
    if σ then ⟨true, ephUnchosen, ephChosen, unchosenBody, chosenBody⟩
    else ⟨true, ephChosen, ephUnchosen, chosenBody, unchosenBody⟩
  return ⟨b, msg, resp⟩

attribute [local program_certificate]
  Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleExp
  Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp
attribute [local fun_prop]
  Turing.MultiTapeTM.ComputableInPolyTime.binary_modInv'
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeElGamalPublicKey
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_decodeElGamal
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime

/-- Uniform strict-PPT certificate for `bmOTSemiHonestSenderSim`. -/
@[program_certificate] theorem isPPTOn_bmOTSemiHonestSenderSim (F : PrimeOrderGroupFamily) :
    IsPPTOn (encBMOTSimIn F) encBMOTSimOut
      (fun s : BMOTSimIn F =>
        bmOTSemiHonestSenderSim F s.secParam s.desc s.crs s.choice s.chosenMsg) := by
  realize_ppt [bmOTSemiHonestSenderSim]

/-- Real game for semi-honest sender privacy: runs `bmOTSetup`, lets `env.choose` pick group
element messages `(m₀, m₁)` and choice `σ`, executes the honest protocol, and feeds the receiver's
view to `env.distinguish`. -/
@[expose] noncomputable def bmOTSemiHonestSenderRealGame (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game :=
  Game.withSetup (setup n) fun d => do
    let cWord ← bmOTSetup F.toPrimeOrderGroupFamily n d
    let ch ← env.choose ⟨n, d, cWord⟩
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
      let (msg, b) ← bmOTReceiverQuery F.toPrimeOrderGroupFamily n d cWord ch.choice
      let resp ← bmOTSenderRespond F n d cWord ch.msg₀ ch.msg₁ msg
      env.distinguish ⟨n, d, cWord, b, msg, resp, ch.state⟩
    else pure false

/-- Ideal game for semi-honest sender privacy: replaces the honest protocol execution by
`bmOTSemiHonestSenderSim`, which receives only `if ch.choice then ch.msg₁ else ch.msg₀`. -/
@[expose] noncomputable def bmOTSemiHonestSenderIdealGame (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game :=
  Game.withSetup (setup n) fun d => do
    let cWord ← bmOTSetup F.toPrimeOrderGroupFamily n d
    let ch ← env.choose ⟨n, d, cWord⟩
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
      let sim ← bmOTSemiHonestSenderSim F.toPrimeOrderGroupFamily n d cWord ch.choice
        (if ch.choice then ch.msg₁ else ch.msg₀)
      env.distinguish ⟨n, d, cWord, sim.secret, sim.query, sim.resp, ch.state⟩
    else pure false

/-- Explicit DDH distinguisher reducing semi-honest sender privacy of CRS Bellare–Micali OT to
`PrimeOrderGroupFamily.DDH`: sets `C := A`, samples fresh `b` and chosen-branch exponent
`rChosen`, places `ephChosen := rChosen • g` and `b • ephChosen + m_σ` on the chosen branch, and
embeds the DDH challenge `(B, (Z - b • B) + m_{1-σ})` on the unchosen branch. -/
@[expose] noncomputable def bmOTSemiHonestToDDHDistinguisher
    (F : DecodablePrimeOrderGroupFamily) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher := fun n d A B Z => do
  let cWord := F.encode d A
  let ch ← env.choose ⟨n, d, cWord⟩
  if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
    let b ← F.sampleExp n d
    let rChosen ← F.sampleExp n d
    let msg := bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d cWord ch.choice b
    let ephChosen := F.encodeElGamalPublicKey (d, rChosen)
    let ephUnchosen := F.encode d B
    let chosenMsg := if ch.choice then ch.msg₁ else ch.msg₀
    let unchosenMsg := if ch.choice then ch.msg₀ else ch.msg₁
    let chosenBody := F.add (d, F.smul (d, b, ephChosen), chosenMsg)
    let unchosenBody := F.add (d, F.decodeElGamal (d, b, ephUnchosen, F.encode d Z), unchosenMsg)
    let resp : BMOTSenderResp :=
      if ch.choice then ⟨true, ephUnchosen, ephChosen, unchosenBody, chosenBody⟩
      else ⟨true, ephChosen, ephUnchosen, chosenBody, unchosenBody⟩
    env.distinguish ⟨n, d, cWord, b, msg, resp, ch.state⟩
  else pure false

/-- Uniform strict-PPT witness for `bmOTSemiHonestToDDHDistinguisher`. -/
theorem isPPT_bmOTSemiHonestToDDHDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (henv : env.IsPPT) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (bmOTSemiHonestToDDHDistinguisher F env) := by
  obtain ⟨hc, hd⟩ := henv
  rw [PrimeOrderGroupFamily.DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith]
  realize_ppt [bmOTSemiHonestToDDHDistinguisher]

/-- Exact algebraic equivalence between the honest sender response and the DDH reduction's
constructed response when `Z = (c * r) • g`. -/
private theorem bmOT_real_resp_eq_ddh (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c r : ZMod (F.order d)) (b rChosen : ℕ) (m₀ m₁ : F.Carrier d) (σ : Bool) :
    let g := F.generator d
    let cWord := F.encode d (c • g)
    let ephChosen := F.encodeElGamalPublicKey (d, rChosen)
    let ephUnchosen := F.encode d (r • g)
    let msg := bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d cWord σ b
    let chosenMsg := if σ then F.encode d m₁ else F.encode d m₀
    let unchosenMsg := if σ then F.encode d m₀ else F.encode d m₁
    let chosenBody := F.add (d, F.smul (d, b, ephChosen), chosenMsg)
    let unchosenBody := F.add (d, F.decodeElGamal (d, b, ephUnchosen, F.encode d ((c * r) • g)),
      unchosenMsg)
    let r₀ := if σ then r.val else rChosen
    let r₁ := if σ then rChosen else r.val
    (⟨true, F.encodeElGamalPublicKey (d, r₀), F.encodeElGamalPublicKey (d, r₁),
      (F.encodeElGamalEncrypt (d, msg.pk₀, F.encode d m₀, r₀)).2,
      (F.encodeElGamalEncrypt (d, msg.pk₁, F.encode d m₁, r₁)).2⟩ : BMOTSenderResp) =
      if σ then ⟨true, ephUnchosen, ephChosen, unchosenBody, chosenBody⟩
      else ⟨true, ephChosen, ephUnchosen, chosenBody, unchosenBody⟩ := by
  intro g cWord ephChosen ephUnchosen msg chosenMsg unchosenMsg chosenBody unchosenBody r₀ r₁
  have hch : ∀ m : F.Carrier d,
      (F.encodeElGamalEncrypt (d, F.encode d ((b : ZMod (F.order d)) • g), F.encode d m,
        rChosen)).2 = F.add (d, F.smul (d, b, ephChosen), F.encode d m) := by
    intro m
    simp only [ephChosen, F.encodeElGamalPublicKey_eq_encode, F.encodeElGamalEncrypt_encode,
      PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt, F.smul_encode, F.add_encode]
    congr 2; rw [smul_comm]
  have hunch : ∀ m : F.Carrier d,
      (F.encodeElGamalEncrypt (d, F.encode d (c • g - (b : ZMod (F.order d)) • g), F.encode d m,
        r.val)).2 = F.add (d, F.decodeElGamal (d, b, ephUnchosen, F.encode d ((c * r) • g)),
        F.encode d m) := by
    intro m
    simp only [ephUnchosen, F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
      ElGamal.encrypt, ZMod.natCast_zmod_val, F.decodeElGamal_encode,
      PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt, F.add_encode]
    congr 1; module
  cases σ <;>
    simp only [r₀, r₁, msg, cWord, bmOTReceiverMsgOf_encode, ddhOTReceiverMsg, chosenBody,
      unchosenBody, chosenMsg, unchosenMsg, Bool.false_eq_true, ↓reduceIte, g] <;>
    rw [hch, hunch] <;>
    simp only [ephChosen, ephUnchosen, F.encodeElGamalPublicKey_eq_encode,
      ZMod.natCast_zmod_val] <;>
    rfl

private noncomputable def bmOTRealKernel (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (c r : ZMod (F.order d)) : Game :=
  let g := F.generator d
  (ProbComp.eval (env.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rChosen =>
          let msg := bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d (F.encode d (c • g)) ch.choice b
          let r₀ := if ch.choice then r.val else rChosen
          let r₁ := if ch.choice then rChosen else r.val
          let resp : BMOTSenderResp :=
            ⟨true, F.encodeElGamalPublicKey (d, r₀), F.encodeElGamalPublicKey (d, r₁),
              (F.encodeElGamalEncrypt (d, msg.pk₀, ch.msg₀, r₀)).2,
              (F.encodeElGamalEncrypt (d, msg.pk₁, ch.msg₁, r₁)).2⟩
          ProbComp.eval (env.distinguish ⟨n, d, F.encode d (c • g), b, msg, resp, ch.state⟩)
    else PMF.pure false

private theorem bmOT_semiHonestReal_eq_sample (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) env n =
      (ProbComp.eval (F.sampleExp n d)).bind fun cNat =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rNat =>
          bmOTRealKernel F n d env (cNat : ZMod (F.order d)) (rNat : ZMod (F.order d)) := by
  simp only [bmOTSemiHonestSenderRealGame, Game.withSetup, bmOTSetup, bmOTReceiverQuery,
    bmOTSenderRespond, F.encodeElGamalPublicKey_eq_encode, ProbComp.eval_bind, ProbComp.eval_pure,
    bmOTRealKernel, pmf_norm]
  pmf_swap with cNat ch
  by_cases hvalid : (F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁)) = true
  · simp only [hvalid, ↓reduceIte, bmOTValidQuery_bmOTReceiverMsgOf,
      ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    obtain ⟨h0, h1⟩ := Bool.and_eq_true _ _ |>.mp hvalid
    obtain ⟨m₀, _, hm₀⟩ := F.exists_decode_eq_some_of_isElem h0
    obtain ⟨m₁, _, hm₁⟩ := F.exists_decode_eq_some_of_isElem h1
    rw [← hm₀, ← hm₁]
    simp only [bmOTReceiverMsgOf_encode, F.encodeElGamalEncrypt_encode]
    cases ch.choice <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_zmod_val] <;>
      pmf_swap
  · simp [hvalid, PMF.bind_const]

private theorem bmOT_semiHonestReal_advantage_ddhReal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    Game.advantage (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) env n)
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (bmOTSemiHonestToDDHDistinguisher F env n d))) ≤ 2 / 2 ^ n := by
  have hddh_eq :
      ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (bmOTSemiHonestToDDHDistinguisher F env n d)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r => bmOTRealKernel F n d env c r := by
    simp only [ddhRealExperiment, bmOTSemiHonestToDDHDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_uniform, bmOTRealKernel, pmf_norm]
    congr 1 with c : 1
    congr 1 with r : 1
    congr 1 with ch : 1
    by_cases hvalid : (F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁)) = true
    · simp only [hvalid, ↓reduceIte, ProbComp.eval_bind, pmf_norm]
      obtain ⟨h0, h1⟩ := Bool.and_eq_true _ _ |>.mp hvalid
      obtain ⟨m₀, _, hm₀⟩ := F.exists_decode_eq_some_of_isElem h0
      obtain ⟨m₁, _, hm₁⟩ := F.exists_decode_eq_some_of_isElem h1
      congr 1 with b : 1
      congr 1 with rChosen : 1
      rw [← hm₀, ← hm₁, ← bmOT_real_resp_eq_ddh F d c r b rChosen m₀ m₁ ch.choice]
    · simp [hvalid]
  rw [bmOT_semiHonestReal_eq_sample, hddh_eq]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d (bmOTRealKernel F n d env)

private noncomputable def bmOTIdealKernel (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (c r u : ZMod (F.order d)) : Game :=
  let g := F.generator d
  (ProbComp.eval (env.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rChosen =>
          let cWord := F.encode d (c • g)
          let ephChosen := F.encodeElGamalPublicKey (d, rChosen)
          let ephUnchosen := F.encode d (r • g)
          let msg := bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d cWord ch.choice b
          let chosenBody := F.add (d, F.smul (d, b, ephChosen),
            if ch.choice then ch.msg₁ else ch.msg₀)
          let unchosenBody := F.encode d (u • g)
          let resp : BMOTSenderResp :=
            if ch.choice then ⟨true, ephUnchosen, ephChosen, unchosenBody, chosenBody⟩
            else ⟨true, ephChosen, ephUnchosen, chosenBody, unchosenBody⟩
          ProbComp.eval (env.distinguish ⟨n, d, cWord, b, msg, resp, ch.state⟩)
    else PMF.pure false

private theorem bmOT_ddhRandom_eq_uniform (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
        (bmOTSemiHonestToDDHDistinguisher F env n d)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
            bmOTIdealKernel F n d env c r u := by
  simp only [ddhRandomExperiment, bmOTSemiHonestToDDHDistinguisher, ProbComp.eval_bind,
    ProbComp.eval_uniform, bmOTIdealKernel, pmf_norm]
  pmf_swap with c r ch
  by_cases hvalid : (F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁)) = true
  · simp only [hvalid, ↓reduceIte, ProbComp.eval_bind, pmf_norm]
    obtain ⟨h0, h1⟩ := Bool.and_eq_true _ _ |>.mp hvalid
    obtain ⟨m₀, _, hm₀⟩ := F.exists_decode_eq_some_of_isElem h0
    obtain ⟨m₁, _, hm₁⟩ := F.exists_decode_eq_some_of_isElem h1
    pmf_hoist (ProbComp.eval (F.sampleExp n d))
    congr 1 with b : 1
    congr 1 with rChosen : 1
    let mOther : F.Carrier d := if ch.choice then m₀ else m₁
    have hmOther : (if ch.choice then ch.msg₀ else ch.msg₁) = F.encode d mOther := by
      cases hch : ch.choice
      · simp [mOther, hch, hm₁]
      · simp [mOther, hch, hm₀]
    have hshift : ∀ z : ZMod (F.order d),
        F.add (d, F.decodeElGamal (d, b, F.encode d (r • F.generator d),
            F.encode d (z • F.generator d)),
          if ch.choice then ch.msg₀ else ch.msg₁) =
          F.encode d (z • F.generator d +
            (mOther - (b : ZMod (F.order d)) • (r • F.generator d))) := by
      intro z
      rw [hmOther, F.decodeElGamal_encode, PrimeOrderGroupFamily.elGamalDecrypt,
        ElGamal.decrypt, F.add_encode]
      congr 1; abel
    simp_rw [hshift]
    exact F.toPrimeOrderGroupFamily.uniform_smul_generator_add d
      (mOther - (b : ZMod (F.order d)) • (r • F.generator d))
      (fun x => ProbComp.eval (env.distinguish ⟨n, d, F.encode d (c • F.generator d), b,
        bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d (F.encode d (c • F.generator d)) ch.choice b,
        if ch.choice then
          ⟨true, F.encode d (r • F.generator d), F.encodeElGamalPublicKey (d, rChosen),
            F.encode d x, F.add (d, F.smul (d, b, F.encodeElGamalPublicKey (d, rChosen)),
              if ch.choice then ch.msg₁ else ch.msg₀)⟩
        else
          ⟨true, F.encodeElGamalPublicKey (d, rChosen), F.encode d (r • F.generator d),
            F.add (d, F.smul (d, b, F.encodeElGamalPublicKey (d, rChosen)),
              if ch.choice then ch.msg₁ else ch.msg₀),
            F.encode d x⟩,
        ch.state⟩))
  · simp [hvalid, PMF.bind_const]

private theorem bmOT_semiHonestIdeal_eq_sample (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) env n =
      (ProbComp.eval (F.sampleExp n d)).bind fun cNat =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rNat =>
          (ProbComp.eval (F.sampleExp n d)).bind fun uNat =>
            bmOTIdealKernel F n d env (cNat : ZMod (F.order d)) (rNat : ZMod (F.order d))
              (uNat : ZMod (F.order d)) := by
  simp only [bmOTSemiHonestSenderIdealGame, Game.withSetup, bmOTSetup, bmOTSemiHonestSenderSim,
    F.encodeElGamalPublicKey_eq_encode, ProbComp.eval_bind, ProbComp.eval_pure, bmOTIdealKernel,
    pmf_norm]
  pmf_swap with cNat ch
  by_cases hvalid : (F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁)) = true
  · simp only [hvalid, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    pmf_swap
  · simp [hvalid, PMF.bind_const]

private theorem bmOT_ddhRandom_advantage_semiHonestIdeal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    Game.advantage
      (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
        (bmOTSemiHonestToDDHDistinguisher F env n d)))
      (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) env n) ≤ 3 / 2 ^ n := by
  rw [bmOT_ddhRandom_eq_uniform, bmOT_semiHonestIdeal_eq_sample, Game.advantage_comm]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_triple_le n d (bmOTIdealKernel F n d env)

/-- Concrete distinguishing advantage bound for semi-honest sender privacy: real vs. simulated
receiver view is within `ddhAdv + 5 / 2 ^ n`. -/
theorem advantage_bmOTSemiHonestSender_le_ddh (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage (bmOTSemiHonestSenderRealGame F setup env n)
      (bmOTSemiHonestSenderIdealGame F setup env n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame setup
          (bmOTSemiHonestToDDHDistinguisher F env) n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup
          (bmOTSemiHonestToDDHDistinguisher F env) n) + 5 / 2 ^ n := by
  let red := bmOTSemiHonestToDDHDistinguisher F env
  let G1 := bmOTSemiHonestSenderRealGame F setup env n
  let G2 := F.toPrimeOrderGroupFamily.ddhRealGame setup red n
  let G3 := F.toPrimeOrderGroupFamily.ddhRandomGame setup red n
  let G4 := bmOTSemiHonestSenderIdealGame F setup env n
  have h1 : Game.advantage G1 G2 ≤ 2 / 2 ^ n := by
    dsimp only [G1, G2, bmOTSemiHonestSenderRealGame, PrimeOrderGroupFamily.ddhRealGame_eq,
      Game.withSetup]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    have h := bmOT_semiHonestReal_advantage_ddhReal F n d env
    rwa [bmOTSemiHonestSenderRealGame, Game.withSetup, PMF.pure_bind] at h
  have h2 : Game.advantage G3 G4 ≤ 3 / 2 ^ n := by
    dsimp only [G3, G4, bmOTSemiHonestSenderIdealGame, PrimeOrderGroupFamily.ddhRandomGame_eq,
      Game.withSetup]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    have h := bmOT_ddhRandom_advantage_semiHonestIdeal F n d env
    rwa [bmOTSemiHonestSenderIdealGame, Game.withSetup, PMF.pure_bind] at h
  game_trans [G2, G3] using [h1, le_rfl, h2]

/-- **Semi-honest sender privacy under `DDH`**: for any `DecodablePrimeOrderGroupFamily` `F` and
setup law `setup` satisfying `F.DDH setup`, every uniform strict-PPT two-stage environment has
negligible advantage in distinguishing the real receiver view of CRS Bellare–Micali OT from the
PPT simulator `bmOTSemiHonestSenderSim` (which never sees the unchosen message). -/
theorem DDH.bmOTSemiHonestSenderSecure (F : DecodablePrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (henv : env.IsPPT) :
    Negligible fun n =>
      Game.advantage (bmOTSemiHonestSenderRealGame F setup env n)
        (bmOTSemiHonestSenderIdealGame F setup env n) := by
  have hred := hDDH (bmOTSemiHonestToDDHDistinguisher F env)
    (isPPT_bmOTSemiHonestToDDHDistinguisher F env henv)
  negligible using advantage_bmOTSemiHonestSender_le_ddh F setup env

/-! ### Malicious-receiver simultaneous-recovery security under `CDH` -/

/-- Stage-1 output of a malicious receiver: an arbitrary Round 1 query `query` and state `state`. -/
structure BMOTMalChooseOut where
  /-- Arbitrary receiver Round 1 message `(pk₀, pk₁)`. -/
  query : BMOTReceiverMsg
  /-- Auxiliary state passed to the guessing stage. -/
  state : List Bool

/-- Canonical encoding for `BMOTMalChooseOut`. -/
enc_structure encBMOTMalChooseOut : BMOTMalChooseOut where
  query : encBMOTReceiverMsg,
  state : encBits

/-- Stage-2 input to a malicious receiver trying to recover both sender messages. -/
structure BMOTMalGuessIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Sender's Round 2 response. -/
  resp : BMOTSenderResp
  /-- Stage-1 auxiliary state. -/
  state : List Bool

/-- Canonical encoding for `BMOTMalGuessIn`. -/
enc_structure encBMOTMalGuessIn (F : PrimeOrderGroupFamily) : BMOTMalGuessIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  resp : encBMOTSenderResp,
  state : encBits

/-- Two-stage malicious receiver attempting to recover both random sender messages `(m₀, m₁)`. -/
structure BMOTMaliciousReceiver (F : PrimeOrderGroupFamily) where
  /-- Chooses an arbitrary Round 1 query and state given `(n, d, cWord)`. -/
  choose : BMOTEnvChooseIn F → ProbComp BMOTMalChooseOut
  /-- Attempts to guess both sender messages `(m₀, m₁)` from the sender's response. -/
  guess : BMOTMalGuessIn F → ProbComp (List Bool × List Bool)

/-- Uniform strict-PPT membership for a two-stage malicious receiver. -/
@[expose] def BMOTMaliciousReceiver.IsPPT {F : PrimeOrderGroupFamily}
    (R : BMOTMaliciousReceiver F) : Prop :=
  IsPPTOn (encBMOTEnvChooseIn F) encBMOTMalChooseOut R.choose ∧
    IsPPTOn (encBMOTMalGuessIn F) (encProd encBits encBits) R.guess

/-- Simultaneous-recovery experiment against a malicious receiver: samples CRS `C` and two
independent uniform random group-element sender messages `m₀ = μ₀ • g`, `m₁ = μ₁ • g` (via
`F.sampleExp n d`), runs `bmOTSenderRespond` on the malicious receiver's query, and accepts when
the sender accepted and `R` outputs both `(m₀Word, m₁Word)`. -/
@[expose] noncomputable def bmOTMaliciousBothMessagesGame (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game :=
  Game.withSetup (setup n) fun d => do
    let cWord ← bmOTSetup F.toPrimeOrderGroupFamily n d
    let ch ← R.choose ⟨n, d, cWord⟩
    let μ₀ ← F.sampleExp n d
    let μ₁ ← F.sampleExp n d
    let m₀Word := F.encodeElGamalPublicKey (d, μ₀)
    let m₁Word := F.encodeElGamalPublicKey (d, μ₁)
    let resp ← bmOTSenderRespond F n d cWord m₀Word m₁Word ch.query
    let (g₀, g₁) ← R.guess ⟨n, d, cWord, resp, ch.state⟩
    return resp.accepted && (g₀ == m₀Word) && (g₁ == m₁Word)

/-- Explicit word-CDH reduction from a malicious receiver recovering both independent uniform random
group-element sender messages: sets `C := aWord`, checks `bmOTValidQuery`, samples a nonzero
multiplier `α ← F.sampleNonzeroExp n d` and random masks `u₀, u₁ ← F.sampleExp n d`, feeds
`(bWord, α • bWord, u₀ • g, u₁ • g)` as the sender's response, and outputs `0` when `bWord = 0` or
`(c₀ - g₀) + α⁻¹ • (c₁ - g₁)` otherwise. -/
@[expose] noncomputable def bmOTMaliciousToWordCDHAdversary
    (F : DecodablePrimeOrderGroupFamily) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) :
    ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) := fun n inp => do
  let (d, aWord, bWord) := inp
  let ch ← R.choose ⟨n, d, aWord⟩
  if bmOTValidQuery F d aWord ch.query then
    let α ← F.sampleNonzeroExp n d
    let u₀ ← F.sampleExp n d
    let u₁ ← F.sampleExp n d
    let eph₁ := F.smul (d, α, bWord)
    let c₀Word := F.encodeElGamalPublicKey (d, u₀)
    let c₁Word := F.encodeElGamalPublicKey (d, u₁)
    let resp : BMOTSenderResp := ⟨true, bWord, eph₁, c₀Word, c₁Word⟩
    let (g₀, g₁) ← R.guess ⟨n, d, aWord, resp, ch.state⟩
    let zeroWord := F.encodeElGamalPublicKey (d, 0)
    if bWord == zeroWord then
      return zeroWord
    else
      let αInv := BinaryGcd.modInv α (F.order d)
      return F.add (d, F.decodeElGamal (d, 1, g₀, c₀Word),
        F.smul (d, αInv, F.decodeElGamal (d, 1, g₁, c₁Word)))
  else
    return []

/-- Uniform strict-PPT witness for `bmOTMaliciousToWordCDHAdversary`. -/
theorem isPPT_bmOTMaliciousToWordCDHAdversary (F : DecodablePrimeOrderGroupFamily)
    (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (hR : R.IsPPT) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => bmOTMaliciousToWordCDHAdversary F R x.1 x.2) := by
  obtain ⟨hc, hg⟩ := hR
  realize_ppt [bmOTMaliciousToWordCDHAdversary]

/-- Algebraic recovery identity: when `pk₀ + pk₁ = c • g`, `c₀ = r₀ • pk₀ + m₀`, and
`c₁ = (α * r₀) • pk₁ + m₁` for a unit `α`, combining `(c₀ - m₀) + α⁻¹ • (c₁ - m₁)` recovers
`(c * r₀) • g`. -/
private theorem bmOT_cdh_recovery_encode (F : PrimeOrderGroupFamily) (d : F.Desc)
    (c r₀ s₀ s₁ u₀ u₁ : ZMod (F.order d)) (α : (ZMod (F.order d))ˣ)
    (hsum : s₀ • F.generator d + s₁ • F.generator d = c • F.generator d) :
    let g := F.generator d
    F.add (d,
      F.decodeElGamal (d, 1, F.encode d ((u₀ - r₀ * s₀) • g), F.encode d (u₀ • g)),
      F.smul (d, BinaryGcd.modInv (α : ZMod (F.order d)).val (F.order d),
        F.decodeElGamal (d, 1,
          F.encode d ((u₁ - ((α : ZMod (F.order d)) * r₀) * s₁) • g), F.encode d (u₁ • g)))) =
      F.encode d ((c * r₀) • g) := by
  have hinv : (BinaryGcd.modInv (α : ZMod (F.order d)).val (F.order d) : ZMod (F.order d)) =
      (α : ZMod (F.order d))⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (F.prime_order d).pos (ZMod.val_coe_unit_coprime α),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hsr : s₀ + s₁ = c :=
    F.smul_generator_injective d (by simpa only [add_smul] using hsum)
  simp only [F.decodeElGamal_encode, PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt,
    F.smul_encode, F.add_encode, hinv, Nat.cast_one, smul_smul, one_mul, ← sub_smul,
    sub_sub_cancel, ← add_smul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ α.ne_zero, one_mul, ← hsr]
  congr 2
  ring

private noncomputable def bmOTMaliciousRealStep (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily)
    (c r₀ : ZMod (F.order d)) (ch : BMOTMalChooseOut) (r₁ μ₀ μ₁ : ZMod (F.order d)) : Game :=
  let g := F.generator d
  let m₀ := F.encode d (μ₀ • g)
  let m₁ := F.encode d (μ₁ • g)
  let resp : BMOTSenderResp :=
    ⟨true, F.encode d (r₀ • g), F.encode d (r₁ • g),
      (F.encodeElGamalEncrypt (d, ch.query.pk₀, m₀, r₀.val)).2,
      (F.encodeElGamalEncrypt (d, ch.query.pk₁, m₁, r₁.val)).2⟩
  (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • g), resp, ch.state⟩)).map
    fun (g₀, g₁) => (g₀ == m₀) && (g₁ == m₁)

private noncomputable def bmOTMaliciousRealBranch (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily)
    (c r₀ : ZMod (F.order d)) (ch : BMOTMalChooseOut) (r₁ : ZMod (F.order d)) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₀ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₁ =>
      bmOTMaliciousRealStep F n d R c r₀ ch r₁ μ₀ μ₁

private noncomputable def bmOTMaliciousRealIdeal (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) : Game :=
  let g := F.generator d
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
      (ProbComp.eval (R.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
        if bmOTValidQuery F d (F.encode d (c • g)) ch.query then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind
            (bmOTMaliciousRealBranch F n d R c r₀ ch)
        else PMF.pure false

private theorem bmOT_malicious_real_advantage_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) :
    Game.advantage (bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) R n)
      (bmOTMaliciousRealIdeal F n d R) ≤ 5 / 2 ^ n := by
  let Ksamp (c r₀ : ZMod (F.order d)) : Game :=
    (ProbComp.eval (R.choose ⟨n, d, F.encode d (c • F.generator d)⟩)).bind fun ch =>
      if bmOTValidQuery F d (F.encode d (c • F.generator d)) ch.query then
        (ProbComp.eval (F.sampleExp n d)).bind fun r₁ =>
          (ProbComp.eval (F.sampleExp n d)).bind fun μ₀ =>
            (ProbComp.eval (F.sampleExp n d)).bind fun μ₁ =>
              bmOTMaliciousRealStep F n d R c r₀ ch r₁ μ₀ μ₁
      else PMF.pure false
  have hreal_eq : bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) R n =
      (ProbComp.eval (F.sampleExp n d)).bind fun cNat =>
        (ProbComp.eval (F.sampleExp n d)).bind fun r₀Nat =>
          Ksamp (cNat : ZMod (F.order d)) (r₀Nat : ZMod (F.order d)) := by
    simp only [bmOTMaliciousBothMessagesGame, Game.withSetup, bmOTSetup, bmOTSenderRespond,
      F.encodeElGamalPublicKey_eq_encode, ProbComp.eval_bind, ProbComp.eval_pure, Ksamp,
      bmOTMaliciousRealStep, pmf_norm]
    pmf_swap with cNat ch
    by_cases hvalid :
        bmOTValidQuery F d (F.encode d ((cNat : ZMod (F.order d)) • F.generator d)) ch.query = true
    · obtain ⟨pk₀, pk₁, hp0, hp1, _⟩ := (bmOTValidQuery_eq_true_iff F d _ ch.query).mp hvalid
      simp only [hvalid, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hp0, hp1,
        F.encodeElGamalEncrypt_encode, ZMod.natCast_zmod_val, Bool.true_and]
      pmf_swap
    · simp [hvalid, PMF.bind_const]
  have h1 := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d Ksamp
  have h2 : Game.advantage ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ => Ksamp c r₀)
      (bmOTMaliciousRealIdeal F n d R) ≤ 3 / 2 ^ n := by
    unfold bmOTMaliciousRealIdeal bmOTMaliciousRealBranch
    dsimp only [Ksamp]
    peel_binds c r₀ ch
    by_cases hv : bmOTValidQuery F d (F.encode d (c • F.generator d)) ch.query = true
    · simpa only [hv, ↓reduceIte] using
        F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_triple_le n d
          (bmOTMaliciousRealStep F n d R c r₀ ch)
    · simp [hv]
  rw [hreal_eq]
  game_trans using [h1, h2]

private noncomputable def bmOTMaliciousCDHStep (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily)
    (c r₀ : ZMod (F.order d)) (ch : BMOTMalChooseOut) (α u₀ u₁ : ZMod (F.order d)) : Game :=
  let g := F.generator d
  let c₀ := F.encode d (u₀ • g)
  let c₁ := F.encode d (u₁ • g)
  let resp : BMOTSenderResp := ⟨true, F.encode d (r₀ • g), F.encode d ((α * r₀) • g), c₀, c₁⟩
  (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • g), resp, ch.state⟩)).map fun (g₀, g₁) =>
    let ans :=
      if F.encode d (r₀ • g) == F.encode d 0 then F.encode d 0
      else F.add (d, F.decodeElGamal (d, 1, g₀, c₀),
        F.smul (d, BinaryGcd.modInv α.val (F.order d), F.decodeElGamal (d, 1, g₁, c₁)))
    decide (ans = F.encode d ((c * r₀) • g))

private noncomputable def bmOTMaliciousCDHIdeal (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) : Game :=
  let g := F.generator d
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
      (ProbComp.eval (R.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
        if bmOTValidQuery F d (F.encode d (c • g)) ch.query then
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun α =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₀ =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
                bmOTMaliciousCDHStep F n d R c r₀ ch (α : ZMod (F.order d)) u₀ u₁
        else PMF.pure (decide (([] : List Bool) = F.encode d ((c * r₀) • g)))

private theorem bmOT_malicious_ideal_le_cdhIdeal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) :
    (bmOTMaliciousRealIdeal F n d R) true ≤
      (bmOTMaliciousCDHIdeal F n d R) true + (F.order d : ℝ≥0∞)⁻¹ := by
  dsimp only [bmOTMaliciousRealIdeal, bmOTMaliciousCDHIdeal]
  refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun c _ =>
    Probability.PMF.bind_apply_le_add_const_on_support _ true fun r₀ _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun ch _ => ?_
  by_cases hvalid : bmOTValidQuery F d (F.encode d (c • F.generator d)) ch.query = true
  · simp only [hvalid, ↓reduceIte]
    by_cases hr₀ : r₀ = 0
    · subst hr₀
      refine (PMF.coe_le_one _ _).trans ?_
      simp [bmOTMaliciousCDHStep, PMF.map, Function.comp_def, PMF.bind_const]
    · have hclose := ((closeTo_uniformOfFintype_zmod_units (F.order d)).bind_left
        (bmOTMaliciousRealBranch F n d R c r₀ ch)) {true}
      simp only [PMF.toOuterMeasure_apply_singleton, PMF.bind_map] at hclose
      refine hclose.trans (add_le_add ?_ le_rfl)
      obtain ⟨pk₀, pk₁, hp0, hp1, hsum⟩ := (bmOTValidQuery_eq_true_iff F d _ ch.query).mp hvalid
      obtain ⟨s₀, rfl⟩ := F.smul_generator_surjective d pk₀
      obtain ⟨s₁, rfl⟩ := F.smul_generator_surjective d pk₁
      have hr₀_beq : (F.encode d (r₀ • F.generator d) == F.encode d 0) = false :=
        beq_false_of_ne fun heq => hr₀ (F.smul_generator_injective d
          ((F.encode_injective d heq).trans (zero_smul _ _).symm))
      rw [← Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight (Units.mk0 r₀ hr₀))]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun α _ => ?_
      have hmul : ((Equiv.mulRight (Units.mk0 r₀ hr₀) α : (ZMod (F.order d))ˣ) : ZMod (F.order d)) =
          (α : ZMod (F.order d)) * r₀ := by simp [Units.val_mul]
      dsimp only [Function.comp_apply, bmOTMaliciousRealBranch, bmOTMaliciousRealStep,
        bmOTMaliciousCDHStep]
      rw [hmul, ← PMF.uniformOfFintype_bind_sub_right (r₀ * s₀)]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun u₀ _ => ?_
      rw [← PMF.uniformOfFintype_bind_sub_right (((α : ZMod (F.order d)) * r₀) * s₁)]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun u₁ _ => ?_
      have hc (pk : List Bool) (s r u : ZMod (F.order d))
          (hpk : pk = F.encode d (s • F.generator d)) :
          (F.encodeElGamalEncrypt (d, pk, F.encode d ((u - r * s) • F.generator d), r.val)).2 =
            F.encode d (u • F.generator d) := by
        simp only [hpk, F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
          ElGamal.encrypt, ZMod.natCast_zmod_val]
        congr 1; module
      rw [hc _ s₀ r₀ u₀ hp0, hc _ s₁ ((α : ZMod (F.order d)) * r₀) u₁ hp1]
      simp only [PMF.map_apply]
      refine tsum_le_tsum fun ⟨g₀, g₁⟩ => ?_
      cases hwin : ((g₀ == F.encode d ((u₀ - r₀ * s₀) • F.generator d)) &&
          (g₁ == F.encode d ((u₁ - ((α : ZMod (F.order d)) * r₀) * s₁) • F.generator d)))
      · simp
      · obtain ⟨rfl, rfl⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hwin
        simp [hr₀_beq, bmOT_cdh_recovery_encode F.toPrimeOrderGroupFamily d c r₀ s₀ s₁ u₀ u₁ α hsum]
  · simp [hvalid]

private theorem bmOT_malicious_cdhIdeal_advantage_cdhWord (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage ((setup n).bind fun d => bmOTMaliciousCDHIdeal F n d R)
      (F.toPrimeOrderGroupFamily.cdhWordGame setup
        (bmOTMaliciousToWordCDHAdversary F R) n) ≤ 3 / 2 ^ n := by
  unfold PrimeOrderGroupFamily.cdhWordGame Game.withSetup
  peel_binds d
  simp only [bmOTMaliciousCDHIdeal, bmOTMaliciousToWordCDHAdversary, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  peel_binds c r₀ ch
  by_cases hv : bmOTValidQuery F d (F.encode d (c • F.generator d)) ch.query = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure,
      F.encodeElGamalPublicKey_eq_encode, Nat.cast_zero, zero_smul, pmf_norm]
    let Ksamp (α : ZMod (F.order d)) : Game :=
      (ProbComp.eval (F.sampleExp n d)).bind fun u₀ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun u₁ =>
          bmOTMaliciousCDHStep F n d R c r₀ ch α (u₀ : ZMod (F.order d)) (u₁ : ZMod (F.order d))
    have hα_adv := F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_units_le n d Ksamp
    have hu_adv := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))ˣ)
      (fun α => Ksamp (α : ZMod (F.order d))) _ fun α =>
        F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d
          (bmOTMaliciousCDHStep F n d R c r₀ ch (α : ZMod (F.order d)))
    rw [Game.advantage_comm]
    convert (by game_trans using [hα_adv, hu_adv] : Game.advantage _ _ ≤ 3 / 2 ^ n) using 2
    refine PMF.bind_congr_on_support _ _ _ fun α hα => ?_
    have hval : (α : ZMod (F.order d)).val = α :=
      ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hα).2
    congr 1 with u₀ : 1
    congr 1 with u₁ : 1
    dsimp only [Ksamp, bmOTMaliciousCDHStep]
    rw [F.smul_encode, smul_smul, hval, PMF.map]
    congr 1 with x : 1
    by_cases h0 : (F.encode d (r₀ • F.generator d) == F.encode d 0) = true <;> simp [h0]
  · simp [hv]

/-- Concrete malicious-receiver simultaneous-recovery bound for independent uniform random
group-element messages: recovering both `(m₀, m₁)` succeeds with probability at most
`cdhWordSucc + (∑' d, setup n d * (F.order d)⁻¹).toNNReal + 8 / 2 ^ n`. -/
theorem succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) ≤
      Game.succProbability
        (F.toPrimeOrderGroupFamily.cdhWordGame setup (bmOTMaliciousToWordCDHAdversary F R) n) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 8 / 2 ^ n := by
  have h1 : Game.advantage (bmOTMaliciousBothMessagesGame F setup R n)
      ((setup n).bind fun d => bmOTMaliciousRealIdeal F n d R) ≤ 5 / 2 ^ n :=
    Game.advantage_bind_le_nnreal (setup n) _ _ fun d => by
      simpa only [bmOTMaliciousBothMessagesGame, Game.withSetup, PMF.pure_bind] using
        bmOT_malicious_real_advantage_ideal F n d R
  have h2 : Game.succProbability ((setup n).bind fun d => bmOTMaliciousRealIdeal F n d R) ≤
      Game.succProbability ((setup n).bind fun d => bmOTMaliciousCDHIdeal F n d R) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    have hcdh_ne := PMF.apply_ne_top ((setup n).bind fun d => bmOTMaliciousCDHIdeal F n d R) true
    have hord_ne := F.toPrimeOrderGroupFamily.expected_inv_order_ne_top (setup n)
    simpa only [Game.succProbability, ENNReal.toNNReal_add hcdh_ne hord_ne] using
      ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨hcdh_ne, hord_ne⟩) (by
        simp only [PMF.bind_apply, ← tsum_add]
        exact tsum_le_tsum fun d => (mul_le_mul_of_nonneg_left
          (bmOT_malicious_ideal_le_cdhIdeal F n d R) zero_le).trans_eq (mul_add _ _ _))
  have h3 := Game.succProbability_le_add_of_advantage_le
    (bmOT_malicious_cdhIdeal_advantage_cdhWord F setup R n)
  calc _ ≤ _ + 5 / 2 ^ n := Game.succProbability_le_add_of_advantage_le h1
    _ ≤ (_ + _) + 5 / 2 ^ n := add_le_add h2 le_rfl
    _ ≤ ((_ + 3 / 2 ^ n) + _) + 5 / 2 ^ n := add_le_add (add_le_add h3 le_rfl) le_rfl
    _ = _ := by rw [add_right_comm _ ((3 : ℝ≥0) / 2 ^ n), add_assoc, ← add_div]; norm_num

/-- **Malicious-receiver simultaneous-recovery security for independent uniform random group-element
messages under `CDH`**: for any `DecodablePrimeOrderGroupFamily` `F` and setup law `setup`
satisfying `F.CDH setup`, no uniform strict-PPT malicious receiver can cause the sender to accept
and recover both independent uniform random group-element messages `(m₀, m₁)` with non-negligible
probability. -/
theorem CDH.bmOTMaliciousBothRandomMessagesSecure (F : DecodablePrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (hR : R.IsPPT) :
    Negligible fun n => Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) := by
  have hWordCDH := (F.cdh_iff_encoded setup).mp hCDH
  have hred := hWordCDH (bmOTMaliciousToWordCDHAdversary F R)
    (isPPT_bmOTMaliciousToWordCDHAdversary F R hR)
  have hord := hCDH.negligible_expected_inv_order
  negligible using succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord F setup R

end Cslib.Crypto.BellareMicaliOT
