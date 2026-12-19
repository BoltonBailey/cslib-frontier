/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BellareMicaliOT.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.BellareMicaliOT
import CslibFrontier.Probability.Uniform.Translate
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
3. **Malicious-receiver simultaneous-recovery security under `CDH`
   (`CDH.bmOTMaliciousBothMessagesSecure`):** against any uniform strict-PPT two-stage
   malicious receiver
   `R` outputting an arbitrary Round 1 query `msg` after seeing `(n, d, cWord)`, the probability
   that the sender accepts (`bmOTValidQuery`) and `R` recovers both random sender messages
   `(m₀, m₁)` is at most `cdhWordSucc + 6 / 2 ^ n`, proved via the explicit uniform strict-PPT
   word-CDH reduction `bmOTMaliciousToWordCDHAdversary` and
   `DecodablePrimeOrderGroupFamily.cdh_iff_encoded`.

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
  `Cslib.Crypto.BellareMicaliOT.CDH.bmOTMaliciousBothMessagesSecure`: malicious-receiver
  simultaneous-recovery security under `PrimeOrderGroupFamily.CDH`.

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
unchosen message, samples `b, r, u ← F.sampleExp n d`, builds the honest chosen ciphertext
`b • (r • g) + m_σ`, and fills the unchosen branch with the random group element `u • g`. -/
@[expose] noncomputable def bmOTSemiHonestSenderSim (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cWord : List Bool) (σ : Bool) (chosenMsgWord : List Bool) :
    ProbComp BMOTSimOut := do
  let b ← F.sampleExp n d
  let r ← F.sampleExp n d
  let u ← F.sampleExp n d
  let msg := bmOTReceiverMsgOf F d cWord σ b
  let eph := F.encodeElGamalPublicKey (d, r)
  let chosenBody := F.add (d, F.smul (d, b, eph), chosenMsgWord)
  let unchosenBody := F.encodeElGamalPublicKey (d, u)
  let resp : BMOTSenderResp :=
    if σ then ⟨true, eph, unchosenBody, chosenBody⟩ else ⟨true, eph, chosenBody, unchosenBody⟩
  return ⟨b, msg, resp⟩

attribute [local program_certificate] Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleExp
attribute [local fun_prop]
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
`PrimeOrderGroupFamily.DDH`: sets `C := A`, `ephemeral := B`, chosen body `b • B + m_σ`, and
unchosen body `(Z - b • B) + m_{1-σ}`. -/
@[expose] noncomputable def bmOTSemiHonestToDDHDistinguisher
    (F : DecodablePrimeOrderGroupFamily) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher := fun n d A B Z => do
  let cWord := F.encode d A
  let ch ← env.choose ⟨n, d, cWord⟩
  if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
    let b ← F.sampleExp n d
    let msg := bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d cWord ch.choice b
    let eWord := F.encode d B
    let chosenMsg := if ch.choice then ch.msg₁ else ch.msg₀
    let unchosenMsg := if ch.choice then ch.msg₀ else ch.msg₁
    let chosenBody := F.add (d, F.smul (d, b, eWord), chosenMsg)
    let unchosenBody := F.add (d, F.decodeElGamal (d, b, eWord, F.encode d Z), unchosenMsg)
    let resp : BMOTSenderResp :=
      if ch.choice then ⟨true, eWord, unchosenBody, chosenBody⟩
      else ⟨true, eWord, chosenBody, unchosenBody⟩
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
    (c r : ZMod (F.order d)) (b : ℕ) (m₀ m₁ : F.Carrier d) (σ : Bool) :
    let g := F.generator d
    let cWord := F.encode d (c • g)
    let eWord := F.encode d (r • g)
    let msg := bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d cWord σ b
    let chosenMsg := if σ then F.encode d m₁ else F.encode d m₀
    let unchosenMsg := if σ then F.encode d m₀ else F.encode d m₁
    let chosenBody := F.add (d, F.smul (d, b, eWord), chosenMsg)
    let unchosenBody := F.add (d, F.decodeElGamal (d, b, eWord, F.encode d ((c * r) • g)),
      unchosenMsg)
    (⟨true, eWord, (F.encodeElGamalEncrypt (d, msg.pk₀, F.encode d m₀, r.val)).2,
      (F.encodeElGamalEncrypt (d, msg.pk₁, F.encode d m₁, r.val)).2⟩ : BMOTSenderResp) =
      if σ then ⟨true, eWord, unchosenBody, chosenBody⟩
      else ⟨true, eWord, chosenBody, unchosenBody⟩ := by
  intro g cWord eWord msg chosenMsg unchosenMsg chosenBody unchosenBody
  have hch : ∀ m : F.Carrier d,
      (F.encodeElGamalEncrypt (d, F.encode d ((b : ZMod (F.order d)) • g), F.encode d m,
        r.val)).2 = F.add (d, F.smul (d, b, eWord), F.encode d m) := by
    intro m
    simp only [eWord, F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
      ElGamal.encrypt, ZMod.natCast_zmod_val, F.smul_encode, F.add_encode]
    congr 2; rw [smul_comm]
  have hunch : ∀ m : F.Carrier d,
      (F.encodeElGamalEncrypt (d, F.encode d (c • g - (b : ZMod (F.order d)) • g), F.encode d m,
        r.val)).2 = F.add (d, F.decodeElGamal (d, b, eWord, F.encode d ((c * r) • g)),
        F.encode d m) := by
    intro m
    simp only [eWord, F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
      ElGamal.encrypt, ZMod.natCast_zmod_val, F.decodeElGamal_encode,
      PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt, F.add_encode]
    congr 1; module
  cases σ
  · simp only [msg, cWord, bmOTReceiverMsgOf_encode, ddhOTReceiverMsg, chosenBody, unchosenBody,
      chosenMsg, unchosenMsg, Bool.false_eq_true, ↓reduceIte, g]
    rw [hch, hunch]
  · simp only [msg, cWord, bmOTReceiverMsgOf_encode, ddhOTReceiverMsg, chosenBody, unchosenBody,
      chosenMsg, unchosenMsg, ↓reduceIte, g]
    rw [hch, hunch]

private noncomputable def bmOTRealKernel (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (c r : ZMod (F.order d)) : Game :=
  let g := F.generator d
  (ProbComp.eval (env.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        let msg := bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d (F.encode d (c • g)) ch.choice b
        let resp : BMOTSenderResp :=
          ⟨true, F.encode d (r • g),
            (F.encodeElGamalEncrypt (d, msg.pk₀, ch.msg₀, r.val)).2,
            (F.encodeElGamalEncrypt (d, msg.pk₁, ch.msg₁, r.val)).2⟩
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
    have hmod : ∀ u m : List Bool, F.isElem (d, u) = true → F.isElem (d, m) = true →
        ∀ rNat : ℕ, (F.encodeElGamalEncrypt (d, u, m, rNat)).2 =
          (F.encodeElGamalEncrypt (d, u, m, (rNat : ZMod (F.order d)).val)).2 := by
      intro u m hu hm rNat
      obtain ⟨u', _, rfl⟩ := F.exists_decode_eq_some_of_isElem hu
      obtain ⟨m', _, rfl⟩ := F.exists_decode_eq_some_of_isElem hm
      simp [F.encodeElGamalEncrypt_encode]
    have hvalid' := Bool.and_eq_true _ _ |>.mp hvalid
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun rNat => congrArg (PMF.bind _) (funext fun b => ?_))
    have hmsg := bmOTReceiverMsgOf_encode F.toPrimeOrderGroupFamily d
      ((cNat : ZMod (F.order d)) • F.generator d) ch.choice b
    rw [hmod _ _ (by rw [hmsg]; exact F.isElem_encode _ _) hvalid'.1,
      hmod _ _ (by rw [hmsg]; exact F.isElem_encode _ _) hvalid'.2]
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
    refine congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _) (funext fun r =>
      congrArg (PMF.bind _) (funext fun ch => ?_)))
    by_cases hvalid : (F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁)) = true
    · simp only [hvalid, ↓reduceIte, ProbComp.eval_bind, pmf_norm]
      obtain ⟨h0, h1⟩ := Bool.and_eq_true _ _ |>.mp hvalid
      obtain ⟨m₀, _, hm₀⟩ := F.exists_decode_eq_some_of_isElem h0
      obtain ⟨m₁, _, hm₁⟩ := F.exists_decode_eq_some_of_isElem h1
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      rw [← hm₀, ← hm₁, ← bmOT_real_resp_eq_ddh F d c r b m₀ m₁ ch.choice]
    · simp [hvalid]
  rw [bmOT_semiHonestReal_eq_sample, hddh_eq]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d (bmOTRealKernel F n d env)

private noncomputable def bmOTIdealKernel (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (c r u : ZMod (F.order d)) : Game :=
  let g := F.generator d
  (ProbComp.eval (env.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        let cWord := F.encode d (c • g)
        let eWord := F.encode d (r • g)
        let msg := bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d cWord ch.choice b
        let chosenBody := F.add (d, F.smul (d, b, eWord),
          if ch.choice then ch.msg₁ else ch.msg₀)
        let unchosenBody := F.encode d (u • g)
        let resp : BMOTSenderResp :=
          if ch.choice then ⟨true, eWord, unchosenBody, chosenBody⟩
          else ⟨true, eWord, chosenBody, unchosenBody⟩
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
          ⟨true, F.encode d (r • F.generator d), F.encode d x,
            F.add (d, F.smul (d, b, F.encode d (r • F.generator d)),
              if ch.choice then ch.msg₁ else ch.msg₀)⟩
        else
          ⟨true, F.encode d (r • F.generator d),
            F.add (d, F.smul (d, b, F.encode d (r • F.generator d)),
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

/-- Simultaneous-recovery experiment against a malicious receiver: samples CRS `C` and two random
sender messages `m₀ = μ₀ • g`, `m₁ = μ₁ • g`, runs `bmOTSenderRespond` on the malicious receiver's
query, and accepts when the sender accepted and `R` outputs both `(m₀Word, m₁Word)`. -/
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

/-- Explicit word-CDH reduction from a malicious receiver recovering both random sender messages:
sets `C := aWord`, checks `bmOTValidQuery`, feeds `(bWord, u₀ • g, u₁ • g)` as the sender's
response, and outputs `(c₀ - g₀) + (c₁ - g₁)`. -/
@[expose] noncomputable def bmOTMaliciousToWordCDHAdversary
    (F : DecodablePrimeOrderGroupFamily) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) :
    ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) := fun n inp => do
  let (d, aWord, bWord) := inp
  let ch ← R.choose ⟨n, d, aWord⟩
  if bmOTValidQuery F d aWord ch.query then
    let u₀ ← F.sampleExp n d
    let u₁ ← F.sampleExp n d
    let c₀Word := F.encodeElGamalPublicKey (d, u₀)
    let c₁Word := F.encodeElGamalPublicKey (d, u₁)
    let resp : BMOTSenderResp := ⟨true, bWord, c₀Word, c₁Word⟩
    let (g₀, g₁) ← R.guess ⟨n, d, aWord, resp, ch.state⟩
    return F.add (d, F.decodeElGamal (d, 1, g₀, c₀Word), F.decodeElGamal (d, 1, g₁, c₁Word))
  else
    return []

/-- Uniform strict-PPT witness for `bmOTMaliciousToWordCDHAdversary`. -/
theorem isPPT_bmOTMaliciousToWordCDHAdversary (F : DecodablePrimeOrderGroupFamily)
    (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (hR : R.IsPPT) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => bmOTMaliciousToWordCDHAdversary F R x.1 x.2) := by
  obtain ⟨hc, hg⟩ := hR
  realize_ppt [bmOTMaliciousToWordCDHAdversary]

/-- Algebraic recovery identity: when `pk₀ + pk₁ = c • g` and `cᵢ = r • pkᵢ + mᵢ`, subtracting
`m₀` and `m₁` from `c₀` and `c₁` and adding recovers `(c * r) • g`. -/
private theorem bmOT_cdh_recovery_encode (F : PrimeOrderGroupFamily) (d : F.Desc)
    (c r s₀ s₁ u₀ u₁ : ZMod (F.order d))
    (hsum : s₀ • F.generator d + s₁ • F.generator d = c • F.generator d) :
    let g := F.generator d
    F.add (d,
      F.decodeElGamal (d, 1, F.encode d ((u₀ - r * s₀) • g), F.encode d (u₀ • g)),
      F.decodeElGamal (d, 1, F.encode d ((u₁ - r * s₁) • g), F.encode d (u₁ • g))) =
      F.encode d ((c * r) • g) := by
  intro g
  simp only [F.decodeElGamal_encode, PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt,
    F.add_encode, Nat.cast_one, one_smul]
  have hsr : s₀ + s₁ = c :=
    F.smul_generator_injective d (by simpa only [add_smul] using hsum)
  congr 1
  rw [← hsr]
  module

private noncomputable def bmOTMaliciousRealIdeal (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) : Game :=
  let g := F.generator d
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (ProbComp.eval (R.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
        if bmOTValidQuery F d (F.encode d (c • g)) ch.query then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₀ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₁ =>
              let m₀ := F.encode d (μ₀ • g)
              let m₁ := F.encode d (μ₁ • g)
              let resp : BMOTSenderResp :=
                ⟨true, F.encode d (r • g),
                  (F.encodeElGamalEncrypt (d, ch.query.pk₀, m₀, r.val)).2,
                  (F.encodeElGamalEncrypt (d, ch.query.pk₁, m₁, r.val)).2⟩
              (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • g), resp, ch.state⟩)).map
                fun (g₀, g₁) => (g₀ == m₀) && (g₁ == m₁)
        else PMF.pure false

private theorem bmOT_malicious_real_advantage_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) :
    Game.advantage (bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) R n)
      (bmOTMaliciousRealIdeal F n d R) ≤
      4 / 2 ^ n := by
  let g := F.generator d
  let K (c r μ₀ μ₁ : ZMod (F.order d)) : Game :=
    (ProbComp.eval (R.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
      if bmOTValidQuery F d (F.encode d (c • g)) ch.query then
        let m₀ := F.encode d (μ₀ • g)
        let m₁ := F.encode d (μ₁ • g)
        let resp : BMOTSenderResp :=
          ⟨true, F.encode d (r • g),
            (F.encodeElGamalEncrypt (d, ch.query.pk₀, m₀, r.val)).2,
            (F.encodeElGamalEncrypt (d, ch.query.pk₁, m₁, r.val)).2⟩
        (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • g), resp, ch.state⟩)).map
          fun (g₀, g₁) => (g₀ == m₀) && (g₁ == m₁)
      else PMF.pure false
  let Ksamp (c : ZMod (F.order d)) : Game :=
    (ProbComp.eval (F.sampleExp n d)).bind fun rNat =>
      (ProbComp.eval (F.sampleExp n d)).bind fun μ₀Nat =>
        (ProbComp.eval (F.sampleExp n d)).bind fun μ₁Nat =>
          K c (rNat : ZMod (F.order d)) (μ₀Nat : ZMod (F.order d)) (μ₁Nat : ZMod (F.order d))
  let U : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₀ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₁ => K c r μ₀ μ₁
  have hreal_eq : bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) R n =
      (ProbComp.eval (F.sampleExp n d)).bind fun cNat => Ksamp (cNat : ZMod (F.order d)) := by
    simp only [bmOTMaliciousBothMessagesGame, Game.withSetup, bmOTSetup, bmOTSenderRespond,
      F.encodeElGamalPublicKey_eq_encode, ProbComp.eval_bind, ProbComp.eval_pure, Ksamp, K,
      pmf_norm]
    pmf_swap with cNat ch
    by_cases hvalid :
        bmOTValidQuery F d (F.encode d ((cNat : ZMod (F.order d)) • F.generator d)) ch.query = true
    · obtain ⟨pk₀, pk₁, hp0, hp1, _⟩ := (bmOTValidQuery_eq_true_iff F d _ ch.query).mp hvalid
      simp only [g, hvalid, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hp0, hp1,
        F.encodeElGamalEncrypt_encode, ZMod.natCast_zmod_val, Bool.true_and]
      pmf_swap
    · simp only [g, hvalid, Bool.false_eq_true, ↓reduceIte, Bool.false_and, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_const]
  have hU_eq : U = bmOTMaliciousRealIdeal F n d R := by
    unfold bmOTMaliciousRealIdeal
    dsimp only [U, K, g]
    pmf_swap with c r ch
    by_cases hv : bmOTValidQuery F d (F.encode d (c • F.generator d)) ch.query = true
    · simp [hv]
    · simp [hv, PMF.bind_const]
  have h1 := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d Ksamp
  have h2 : Game.advantage ((PMF.uniformOfFintype (ZMod (F.order d))).bind Ksamp) U ≤ 3 / 2 ^ n :=
    Game.advantage_bind_le_nnreal _ _ _ fun c =>
      F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_triple_le n d (K c)
  rw [hreal_eq, ← hU_eq]
  game_trans using [h1, h2]

private noncomputable def bmOTMaliciousCDHIdeal (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) : Game :=
  let g := F.generator d
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (ProbComp.eval (R.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
        if bmOTValidQuery F d (F.encode d (c • g)) ch.query then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₀ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
              let c₀ := F.encode d (u₀ • g)
              let c₁ := F.encode d (u₁ • g)
              let resp : BMOTSenderResp := ⟨true, F.encode d (r • g), c₀, c₁⟩
              (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • g), resp, ch.state⟩)).map
                fun (g₀, g₁) => decide (F.add (d, F.decodeElGamal (d, 1, g₀, c₀),
                  F.decodeElGamal (d, 1, g₁, c₁)) = F.encode d ((c * r) • g))
        else PMF.pure (decide (([] : List Bool) = F.encode d ((c * r) • g)))

private theorem bmOT_malicious_ideal_le_cdhIdeal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily)
    (c r : ZMod (F.order d)) :
    let g := F.generator d
    ((ProbComp.eval (R.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
      if bmOTValidQuery F d (F.encode d (c • g)) ch.query then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₀ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₁ =>
            let m₀ := F.encode d (μ₀ • g)
            let m₁ := F.encode d (μ₁ • g)
            let resp : BMOTSenderResp :=
              ⟨true, F.encode d (r • g),
                (F.encodeElGamalEncrypt (d, ch.query.pk₀, m₀, r.val)).2,
                (F.encodeElGamalEncrypt (d, ch.query.pk₁, m₁, r.val)).2⟩
            (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • g), resp, ch.state⟩)).map
              fun (g₀, g₁) => (g₀ == m₀) && (g₁ == m₁)
      else PMF.pure false) true ≤
    ((ProbComp.eval (R.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
      if bmOTValidQuery F d (F.encode d (c • g)) ch.query then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₀ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
            let c₀ := F.encode d (u₀ • g)
            let c₁ := F.encode d (u₁ • g)
            let resp : BMOTSenderResp := ⟨true, F.encode d (r • g), c₀, c₁⟩
            (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • g), resp, ch.state⟩)).map
              fun (g₀, g₁) => decide (F.add (d, F.decodeElGamal (d, 1, g₀, c₀),
                F.decodeElGamal (d, 1, g₁, c₁)) = F.encode d ((c * r) • g))
      else PMF.pure (decide (([] : List Bool) = F.encode d ((c * r) • g)))) true := by
  intro g
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun ch => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hvalid : bmOTValidQuery F d (F.encode d (c • g)) ch.query = true
  · simp only [hvalid, ↓reduceIte]
    obtain ⟨pk₀, pk₁, hp0, hp1, hsum⟩ := (bmOTValidQuery_eq_true_iff F d _ ch.query).mp hvalid
    obtain ⟨s₀, hs₀⟩ := F.smul_generator_surjective d pk₀
    obtain ⟨s₁, hs₁⟩ := F.smul_generator_surjective d pk₁
    rw [← hs₀] at hp0 hsum
    rw [← hs₁] at hp1 hsum
    rw [← PMF.uniformOfFintype_bind_sub_right (r * s₀)]
    conv_lhs => arg 1; arg 2; ext u₀; rw [← PMF.uniformOfFintype_bind_sub_right (r * s₁)]
    simp only [PMF.bind_apply]
    refine tsum_le_tsum fun u₀ => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun u₁ => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
    have hc : ∀ (pk : List Bool) (s u : ZMod (F.order d)), pk = F.encode d (s • g) →
        (F.encodeElGamalEncrypt (d, pk, F.encode d ((u - r * s) • g), r.val)).2 =
          F.encode d (u • g) := by
      intro pk s u hpk
      simp only [hpk, F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
        ElGamal.encrypt, ZMod.natCast_zmod_val]
      congr 1; module
    rw [hc _ s₀ u₀ hp0, hc _ s₁ u₁ hp1]
    simp only [PMF.map_apply]
    refine tsum_le_tsum fun ⟨g₀, g₁⟩ => ?_
    by_cases hwin : ((g₀ == F.encode d ((u₀ - r * s₀) • g)) &&
        (g₁ == F.encode d ((u₁ - r * s₁) • g))) = true
    · obtain ⟨hg0, hg1⟩ := Bool.and_eq_true _ _ |>.mp hwin
      rw [beq_iff_eq] at hg0 hg1
      subst hg0 hg1
      have hrec := bmOT_cdh_recovery_encode F.toPrimeOrderGroupFamily d c r s₀ s₁ u₀ u₁ hsum
      dsimp only at hrec
      simp [g, hrec]
    · have hne : ¬ (true = ((g₀ == F.encode d ((u₀ - r * s₀) • g)) &&
          (g₁ == F.encode d ((u₁ - r * s₁) • g)))) := fun h => hwin h.symm
      simp [hne]
  · simp [hvalid]

private theorem bmOT_malicious_cdhIdeal_advantage_cdhWord (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage ((setup n).bind fun d => bmOTMaliciousCDHIdeal F n d R)
      (F.toPrimeOrderGroupFamily.cdhWordGame setup
        (bmOTMaliciousToWordCDHAdversary F R) n) ≤ 2 / 2 ^ n := by
  unfold PrimeOrderGroupFamily.cdhWordGame Game.withSetup
  peel_binds d
  simp only [bmOTMaliciousCDHIdeal, bmOTMaliciousToWordCDHAdversary, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  peel_binds c r ch
  by_cases hv : bmOTValidQuery F d (F.encode d (c • F.generator d)) ch.query = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      F.encodeElGamalPublicKey_eq_encode, pmf_norm]
    rw [Game.advantage_comm]
    exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d (fun u₀ u₁ =>
      (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • F.generator d),
        ⟨true, F.encode d (r • F.generator d), F.encode d (u₀ • F.generator d),
          F.encode d (u₁ • F.generator d)⟩, ch.state⟩)).bind fun x =>
        PMF.pure (decide (F.add (d, F.decodeElGamal (d, 1, x.1, F.encode d (u₀ • F.generator d)),
          F.decodeElGamal (d, 1, x.2, F.encode d (u₁ • F.generator d))) =
            F.encode d ((c * r) • F.generator d))))
  · simp [hv]

/-- Concrete malicious-receiver simultaneous-recovery bound: recovering both random sender messages
succeeds with probability at most `cdhWordSucc + 6 / 2 ^ n`. -/
theorem succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) ≤
      Game.succProbability
        (F.toPrimeOrderGroupFamily.cdhWordGame setup (bmOTMaliciousToWordCDHAdversary F R) n) +
        6 / 2 ^ n := by
  have h1 : Game.advantage (bmOTMaliciousBothMessagesGame F setup R n)
      ((setup n).bind fun d => bmOTMaliciousRealIdeal F n d R) ≤ 4 / 2 ^ n := by
    dsimp only [bmOTMaliciousBothMessagesGame, Game.withSetup]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    have h := bmOT_malicious_real_advantage_ideal F n d R
    rwa [bmOTMaliciousBothMessagesGame, Game.withSetup, PMF.pure_bind] at h
  have h2 : Game.succProbability ((setup n).bind fun d => bmOTMaliciousRealIdeal F n d R) ≤
      Game.succProbability ((setup n).bind fun d => bmOTMaliciousCDHIdeal F n d R) :=
    Game.succProbability_bind_mono_on_support _ fun d _ =>
      Game.succProbability_bind_mono_on_support _ fun c _ =>
        Game.succProbability_bind_mono_on_support _ fun r _ =>
          Game.succProbability_mono (bmOT_malicious_ideal_le_cdhIdeal F n d R c r)
  have h3 := bmOT_malicious_cdhIdeal_advantage_cdhWord F setup R n
  calc _ ≤ Game.succProbability ((setup n).bind fun d => bmOTMaliciousRealIdeal F n d R) +
            4 / 2 ^ n := Game.succProbability_le_add_of_advantage_le h1
    _ ≤ Game.succProbability ((setup n).bind fun d => bmOTMaliciousCDHIdeal F n d R) +
          4 / 2 ^ n := add_le_add h2 le_rfl
    _ ≤ (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
            (bmOTMaliciousToWordCDHAdversary F R) n) + 2 / 2 ^ n) + 4 / 2 ^ n :=
          add_le_add (Game.succProbability_le_add_of_advantage_le h3) le_rfl
    _ = _ := by rw [add_assoc, ← add_div]; norm_num

/-- **Malicious-receiver simultaneous-recovery security under `CDH`**: for any
`DecodablePrimeOrderGroupFamily` `F` and setup law `setup` satisfying `F.CDH setup`, no uniform
strict-PPT malicious receiver can cause the sender to accept and recover both random sender
messages `(m₀, m₁)` with non-negligible probability. -/
theorem CDH.bmOTMaliciousBothMessagesSecure (F : DecodablePrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (hR : R.IsPPT) :
    Negligible fun n => Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) := by
  have hWordCDH := (F.cdh_iff_encoded setup).mp hCDH
  have hred := hWordCDH (bmOTMaliciousToWordCDHAdversary F R)
    (isPPT_bmOTMaliciousToWordCDHAdversary F R hR)
  negligible using succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord F setup R

end Cslib.Crypto.BellareMicaliOT
