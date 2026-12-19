/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.KeyExchange
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Joux One-Round Tripartite Diffie–Hellman Key Exchange

Formalization of Joux's one-round three-party Diffie–Hellman key-exchange protocol over a
`PairingGroupFamily` (`Cslib.Crypto.PairingGroupFamily`, [BonehShoup2023], Section 15.4,
Definition 15.2 and equation (15.7), p. 625; background attribution to Joux, ANTS 2000 / *J.
Cryptology* 2004, without claimed primary-source locators). Groups are written additively as
`ZMod q`-modules with bilinear pairing `P.pair d : G₀ d → G₁ d → GT d`.

To match `PairingGroupFamily.DBDHInput` ([BonehShoup2023], Attack Game 15.8, p. 649), whether
`P` is asymmetric or symmetric (where `u₀ = u₁ = α • g₀`):

* Alice draws `α`, publishes `(u₀, u₁) = (α • g₀, α • g₁)`, and derives `α • P.pair d v₀ w₁`;
* Bob draws `β`, publishes `v₀ = β • g₀`, and derives `β • P.pair d u₀ w₁`;
* Carol draws `γ`, publishes `w₁ = γ • g₁`, and derives `γ • P.pair d v₀ u₁`.

All three parties obtain the shared target-group element `(α * β * γ) • g_T`. Projecting the
agreed pair `(aliceKey, bobKey)` connects directly to `Cslib.Crypto.KeyExchange`, while
`jouxExecutionProb_three_way_correct` (fair-coin three-party key agreement) and
`map_carolView_jouxExecution` (Carol's ideal-exponent marginal view equality) verify that Carol
matches Alice and Bob.

## Main definitions

* `Cslib.Crypto.Protocols.TripartiteDH.JouxTranscript`,
  `Cslib.Crypto.Protocols.TripartiteDH.encJouxTranscript`: the four-element broadcast transcript
  `(d, α • g₀, α • g₁, β • g₀, γ • g₁)` matching `PairingGroupFamily.DBDHInput`.
* `Cslib.Crypto.Protocols.TripartiteDH.JouxKey`,
  `Cslib.Crypto.Protocols.TripartiteDH.encJouxKey`: target-group keys `P.GT.Carrier d`.
* `Cslib.Crypto.Protocols.TripartiteDH.JouxOutcome`,
  `Cslib.Crypto.Protocols.TripartiteDH.encJouxOutcome`: three-party execution outcomes.
* `Cslib.Crypto.Protocols.TripartiteDH.jouxExecution`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchange`: ideal-exponent tripartite DH execution
  and `KeyExchange` wrapper.
* `Cslib.Crypto.Protocols.TripartiteDH.jouxExecutionProb`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchangeProb`: fair-coin tripartite DH execution
  using `PrimeOrderGroupFamily.sampleExp` and its `KeyExchange` wrapper.
* `Cslib.Crypto.Protocols.TripartiteDH.jouxIdealKey`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxEavToDBDH`: ideal target-group key law and reduction
  from `KeyExchange.Eavesdropper` to `PairingGroupFamily.DBDHDistinguisher`.
* `Cslib.Crypto.Protocols.TripartiteDH.JouxMitmOutcome`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxMitmExecution`: active man-in-the-middle attack
  against unauthenticated tripartite DH.

## Main results

* `Cslib.Crypto.Protocols.TripartiteDH.jouxExecution_three_way_correct`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxExecutionProb_three_way_correct`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchange_correct`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchangeProb_correct`: all three parties derive the
  exact same session key `(α * β * γ) • g_T` on every supported execution.
* `Cslib.Crypto.Protocols.TripartiteDH.isPPTOn_jouxExecutionProb`: honest fair-coin execution is
  uniform strict polynomial-time.
* `Cslib.Crypto.Protocols.TripartiteDH.advantage_eavGame_jouxKeyExchangeProb_le`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchangeProb_eavSecure`: explicit `6 / 2 ^ n`
  sampling-loss bound and passive eavesdropper security (`KeyExchange.EavSecureForTarget`) against
  `jouxIdealKey` under `PairingGroupFamily.DecisionBDH` ([BonehShoup2023], Section 15.6.3.2,
  Attack Game 15.8 and Definition 15.12, pp. 649–650).
* `Cslib.Crypto.Protocols.TripartiteDH.jouxMitmExecution_keys`,
  `Cslib.Crypto.Protocols.TripartiteDH.map_aliceView_jouxMitmExecution`,
  `Cslib.Crypto.Protocols.TripartiteDH.map_bobView_jouxMitmExecution`,
  `Cslib.Crypto.Protocols.TripartiteDH.map_carolView_jouxMitmExecution`: an active adversary learns
  both session keys while every party's marginal view matches an honest execution.

## Scope

Security is established against passive eavesdroppers (`KeyExchange.EavSecureForTarget`) under
`PairingGroupFamily.DecisionBDH` (valid for both asymmetric and symmetric pairing families that
satisfy `DecisionBDH`; in a symmetric pairing `P.G₁ = P.G₀.self`, Alice's shares satisfy
`u₀ = u₁` and source-group DDH breaks via `PairingGroupFamily.not_ddh_of_symmetric` without
refuting `DecisionBDH`) with raw target-group keys (`jouxIdealKey`) rather than KDF-derived bit
strings (`KeyExchange.EavSecureBits`). Fair-coin execution incurs statistical error `≤ 3 / 2 ^ n`
per execution (`#5293`). Unauthenticated tripartite DH does not resist active man-in-the-middle
attacks (`jouxMitmExecution`); deriving uniform bit-string keys and authenticated tripartite key
exchange are tracked in `#640` and `#5739`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4 (Definition 15.2 and equation (15.7), p. 625) and
  Section 15.6.3.2 (Attack Game 15.8 and Definition 15.12, pp. 649–650).
-/

public section

namespace Cslib.Crypto.Protocols.TripartiteDH

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.KeyExchange (Eavesdropper View realView idealView)
open scoped ENNReal NNReal Cslib.Probability.PMF
open scoped Cslib.Crypto.KeyExchange Cslib.Crypto.PairingGroupFamily

variable (P : PairingGroupFamily)

/-! ### Transcript, keys, and outcomes -/

/-- A one-round Joux tripartite Diffie–Hellman transcript over `P`: public group parameters `d`,
Alice's pair `(α • g₀, α • g₁)`, Bob's `β • g₀`, and Carol's `γ • g₁`. -/
structure JouxTranscript where
  /-- Public pairing-group parameters chosen by Alice. -/
  groupParameters : P.G₀.Desc
  /-- Alice's first-group share `α • g₀ ∈ G₀`. -/
  aliceZero : P.G₀.Carrier groupParameters
  /-- Alice's second-group share `α • g₁ ∈ G₁`. -/
  aliceOne : P.G₁.Carrier groupParameters
  /-- Bob's first-group share `β • g₀ ∈ G₀`. -/
  bobZero : P.G₀.Carrier groupParameters
  /-- Carol's second-group share `γ • g₁ ∈ G₁`. -/
  carolOne : P.G₁.Carrier groupParameters

/-- The encoding of a Joux transcript: `d` and the four group shares, each framed except the last.
-/
enc_structure encJouxTranscript (P : PairingGroupFamily) : JouxTranscript P where
  groupParameters : P.G₀.encDesc,
  aliceZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  aliceOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  bobZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  carolOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters)

/-- A session key of Joux tripartite DH lives in the target group `P.GT.Carrier d`. -/
abbrev JouxKey (transcript : JouxTranscript P) : Type :=
  P.GT.Carrier transcript.groupParameters

/-- A Joux session key is encoded by `P.GT.encode` at `transcript.groupParameters`. -/
@[expose] def encJouxKey (transcript : JouxTranscript P) : JouxKey P transcript ↪ List Bool :=
  ⟨P.GT.encode transcript.groupParameters, P.GT.encode_injective _⟩

@[simp] theorem encJouxKey_apply (transcript : JouxTranscript P) (key : JouxKey P transcript) :
    encJouxKey P transcript key = P.GT.encode transcript.groupParameters key :=
  rfl

variable {P} in
/-- A computed Joux session key is encoded by its target-group encoding. -/
@[fun_prop] theorem computableInPolyTime_encJouxKey {α : Type} {enc : α ↪ List Bool}
    {t : α → JouxTranscript P} {key : (a : α) → JouxKey P (t a)}
    (h : ComputableInPolyTime (fun a => P.GT.encode (t a).groupParameters (key a)) enc encBits) :
    ComputableInPolyTime (fun a => encJouxKey P (t a) (key a)) enc encBits :=
  h

/-- The three-party outcome of one honest execution of Joux tripartite DH. -/
structure JouxOutcome (P : PairingGroupFamily) where
  /-- Public four-element transcript seen by an eavesdropper. -/
  transcript : JouxTranscript P
  /-- Key output by Alice (`α • e(v₀, w₁)`). -/
  aliceKey : JouxKey P transcript
  /-- Key output by Bob (`β • e(u₀, w₁)`). -/
  bobKey : JouxKey P transcript
  /-- Key output by Carol (`γ • e(v₀, u₁)`). -/
  carolKey : JouxKey P transcript

/-- The encoding of a three-party Joux outcome. -/
enc_structure encJouxOutcome (P : PairingGroupFamily) : JouxOutcome P where
  transcript : (encJouxTranscript P),
  aliceKey : (P.GT.encode transcript.groupParameters) using
    (P.GT.encode_injective transcript.groupParameters),
  bobKey : (P.GT.encode transcript.groupParameters) using
    (P.GT.encode_injective transcript.groupParameters),
  carolKey : (P.GT.encode transcript.groupParameters) using
    (P.GT.encode_injective transcript.groupParameters)

/-- Project a three-party outcome to a `KeyExchange.Outcome` carrying `(aliceKey, bobKey)`. -/
@[expose] def JouxOutcome.toKeyExchangeOutcome {P : PairingGroupFamily}
    (outcome : JouxOutcome P) : KeyExchange.Outcome (JouxTranscript P) (JouxKey P) where
  transcript := outcome.transcript
  aliceKey := outcome.aliceKey
  bobKey := outcome.bobKey

/-! ### Ideal-exponent protocol and reduction to Decision BDH -/

/-- Exact-uniform honest execution of Joux tripartite DH at group parameters `d`. -/
@[expose] noncomputable def jouxExecution (d : P.G₀.Desc) : PMF (JouxOutcome P) := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let u₀ := α • P.G₀.generator d
  let u₁ := α • P.G₁.generator d
  let v₀ := β • P.G₀.generator d
  let w₁ := γ • P.G₁.generator d
  return {
    transcript := ⟨d, u₀, u₁, v₀, w₁⟩
    aliceKey := α • P.pair d v₀ w₁
    bobKey := β • P.pair d u₀ w₁
    carolKey := γ • P.pair d v₀ u₁ }

/-- Ideal-exponent Joux `KeyExchange` protocol drawing group parameters from `setup n`. -/
@[expose] noncomputable def jouxKeyExchange (setup : ℕ → PMF P.G₀.Desc) :
    KeyExchange (JouxTranscript P) (JouxKey P) where
  execute n := (setup n).bind fun d => (jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome

private theorem joux_three_way_identity (d : P.G₀.Desc) (α β γ : ZMod (P.G₀.order d)) :
    α • P.pair d (β • P.G₀.generator d) (γ • P.G₁.generator d) =
        (α * β * γ) • P.GT.generator d ∧
      β • P.pair d (α • P.G₀.generator d) (γ • P.G₁.generator d) =
        (α * β * γ) • P.GT.generator d ∧
      γ • P.pair d (β • P.G₀.generator d) (α • P.G₁.generator d) =
        (α * β * γ) • P.GT.generator d := by
  simp only [P.pair_smul_generator_smul_generator, smul_smul]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> ring

/-- Every honest ideal-exponent execution yields `(α * β * γ) • g_T` for all three parties. -/
theorem mem_support_jouxExecution {d : P.G₀.Desc} {outcome : JouxOutcome P}
    (h : outcome ∈ (jouxExecution P d).support) :
    ∃ α β γ : ZMod (P.G₀.order d), outcome = {
      transcript :=
        ⟨d, α • P.G₀.generator d, α • P.G₁.generator d, β • P.G₀.generator d, γ • P.G₁.generator d⟩
      aliceKey := (α * β * γ) • P.GT.generator d
      bobKey := (α * β * γ) • P.GT.generator d
      carolKey := (α * β * γ) • P.GT.generator d } := by
  supp_cases h [jouxExecution] with ⟨α, β, γ, rfl⟩
  obtain ⟨hA, hB, hC⟩ := joux_three_way_identity P d α β γ
  exact ⟨α, β, γ, by simp only [hA, hB, hC]⟩

/-- All three parties agree on the exact same session key in `jouxExecution`. -/
theorem jouxExecution_three_way_correct {d : P.G₀.Desc} {outcome : JouxOutcome P}
    (h : outcome ∈ (jouxExecution P d).support) :
    outcome.aliceKey = outcome.bobKey ∧ outcome.bobKey = outcome.carolKey := by
  rcases mem_support_jouxExecution P h with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl⟩

/-- `jouxKeyExchange` satisfies `KeyExchange.Correct`. -/
theorem jouxKeyExchange_correct (setup : ℕ → PMF P.G₀.Desc) :
    (jouxKeyExchange P setup).Correct := by
  intro n outcome h
  supp_cases h [jouxKeyExchange] with ⟨d, -, outcome', h', rfl⟩
  exact (jouxExecution_three_way_correct P h').left

/-- Carol's marginal key-and-transcript view coincides with `realView` in `jouxExecution`. -/
theorem map_carolView_jouxExecution (d : P.G₀.Desc) :
    (jouxExecution P d).map (fun o => (⟨o.transcript, o.carolKey⟩ : View _ _)) =
      realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome) := by
  simp only [pmf_norm, realView, jouxExecution, JouxOutcome.toKeyExchangeOutcome]
  peel_binds α β γ
  obtain ⟨hA, -, hC⟩ := joux_three_way_identity P d α β γ
  rw [hA, hC]

/-- The ideal session key for a Joux transcript: a uniform element of the target group. -/
@[expose] noncomputable def jouxIdealKey (transcript : JouxTranscript P) :
    PMF (JouxKey P transcript) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order transcript.groupParameters))).map
    fun δ => δ • P.GT.generator transcript.groupParameters

/-- Embed an eavesdropper on Joux views into a `PairingGroupFamily.DBDHDistinguisher`. -/
@[expose] def jouxEavToDBDH (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) :
    P.DBDHDistinguisher :=
  fun n d u₀ u₁ v₀ w₁ z => adversary n ⟨⟨d, u₀, u₁, v₀, w₁⟩, z⟩

/-- The real eavesdropping experiment on `jouxExecution` is `dbdhRealExperiment`. -/
private theorem withSetup_realView_jouxExecution
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) (d : P.G₀.Desc) :
    Game.withSetup (realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome))
        (adversary n) =
      ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) (jouxEavToDBDH P adversary n d)) := by
  simp only [pmf_norm, Game.withSetup, realView, jouxExecution,
    JouxOutcome.toKeyExchangeOutcome, eval_dbdhRealExperiment, jouxEavToDBDH]
  peel_binds α β γ
  obtain ⟨hA, -, -⟩ := joux_three_way_identity P d α β γ
  rw [hA]

/-- The ideal eavesdropping experiment on `jouxExecution` is `dbdhRandomExperiment`. -/
private theorem withSetup_idealView_jouxExecution
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) (d : P.G₀.Desc) :
    Game.withSetup (idealView (jouxIdealKey P)
        ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome)) (adversary n) =
      ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) (jouxEavToDBDH P adversary n d)) := by
  simp only [pmf_norm, Game.withSetup, idealView, jouxExecution, jouxIdealKey,
    JouxOutcome.toKeyExchangeOutcome, eval_dbdhRandomExperiment, jouxEavToDBDH]

/-- The real eavesdropping game of `jouxKeyExchange` equals `P.dbdhRealGame`. -/
theorem realGame_jouxKeyExchange (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) :
    (jouxKeyExchange P setup).realGame adversary n =
      P.dbdhRealGame setup (jouxEavToDBDH P adversary) n := by
  rw [PairingGroupFamily.dbdhRealGame, Game.withSetup]
  simp only [KeyExchange.realGame, jouxKeyExchange, KeyExchange.withSetup_realView_bind,
    withSetup_realView_jouxExecution]

/-- The ideal eavesdropping game of `jouxKeyExchange` equals `P.dbdhRandomGame`. -/
theorem idealGame_jouxKeyExchange (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) :
    (jouxKeyExchange P setup).idealGame (fun _ => jouxIdealKey P) adversary n =
      P.dbdhRandomGame setup (jouxEavToDBDH P adversary) n := by
  rw [PairingGroupFamily.dbdhRandomGame, Game.withSetup]
  simp only [KeyExchange.idealGame, jouxKeyExchange, KeyExchange.withSetup_idealView_bind,
    withSetup_idealView_jouxExecution]

/-- `jouxEavToDBDH` preserves uniform strict polynomial time. -/
theorem isPPT_jouxEavToDBDH {adversary : Eavesdropper (JouxTranscript P) (JouxKey P)}
    (hA : adversary.IsPPT (encJouxTranscript P) (encJouxKey P)) :
    (jouxEavToDBDH P adversary).IsPPT := by
  unfold Eavesdropper.IsPPT at hA
  realize_ppt [PairingGroupFamily.DBDHDistinguisher.IsPPT, jouxEavToDBDH]

/-- Ideal-sampling step toward `jouxKeyExchangeProb_eavSecure`: under `DecisionBDH`, no PPT
eavesdropper distinguishes the transcript and shared key of `jouxKeyExchange` from a uniform
target-group element. -/
private theorem jouxKeyExchange_eavSecure_ideal {setup : ℕ → PMF P.G₀.Desc}
    (hDBDH : P.DecisionBDH setup) :
    (jouxKeyExchange P setup).EavSecureForTarget (encJouxTranscript P) (encJouxKey P)
      fun _ => jouxIdealKey P := by
  intro adversary hA
  simpa only [realGame_jouxKeyExchange, idealGame_jouxKeyExchange] using
    hDBDH _ (isPPT_jouxEavToDBDH P hA)

/-! ### Fair-coin Joux protocol -/

/-- Fair-coin execution of Joux tripartite DH using `P.G₀.sampleExp n d` for each party. -/
@[expose] noncomputable def jouxExecutionProb (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (JouxOutcome P) := do
  let α ← P.G₀.sampleExp n d
  let β ← P.G₀.sampleExp n d
  let γ ← P.G₀.sampleExp n d
  let a : ZMod (P.G₀.order d) := α
  let b : ZMod (P.G₀.order d) := β
  let c : ZMod (P.G₀.order d) := γ
  let u₀ := a • P.G₀.generator d
  let u₁ := a • P.G₁.generator d
  let v₀ := b • P.G₀.generator d
  let w₁ := c • P.G₁.generator d
  return {
    transcript := ⟨d, u₀, u₁, v₀, w₁⟩
    aliceKey := a • P.pair d v₀ w₁
    bobKey := b • P.pair d u₀ w₁
    carolKey := c • P.pair d v₀ u₁ }

/-- Fair-coin Joux tripartite `KeyExchange` protocol over `setup`. -/
@[expose] noncomputable def jouxKeyExchangeProb (setup : ℕ → PMF P.G₀.Desc) :
    KeyExchange (JouxTranscript P) (JouxKey P) where
  execute n := (setup n).bind fun d =>
    (ProbComp.eval (jouxExecutionProb P n d)).map JouxOutcome.toKeyExchangeOutcome

/-- Honest fair-coin execution `jouxExecutionProb` is uniform strict PPT when `n` and `d` are
computable in polynomial time. -/
theorem isPPTOn_jouxExecutionProb {ξ : Type} {encIn : ξ ↪ List Bool}
    {n : ξ → ℕ} {d : ξ → P.G₀.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) :
    IsPPTOn encIn (encJouxOutcome P) (fun a => jouxExecutionProb P (n a) (d a)) := by
  realize_ppt [jouxExecutionProb]

/-- All three parties derive the same key in every supported fair-coin execution. -/
theorem jouxExecutionProb_three_way_correct {n : ℕ} {d : P.G₀.Desc} {outcome : JouxOutcome P}
    (h : outcome ∈ (ProbComp.eval (jouxExecutionProb P n d)).support) :
    outcome.aliceKey = outcome.bobKey ∧ outcome.bobKey = outcome.carolKey := by
  supp_cases h [jouxExecutionProb] with ⟨α, -, β, -, γ, -, rfl⟩
  obtain ⟨hA, hB, hC⟩ := joux_three_way_identity P d α β γ
  exact ⟨hA.trans hB.symm, hB.trans hC.symm⟩

/-- `jouxKeyExchangeProb` satisfies `KeyExchange.Correct`. -/
theorem jouxKeyExchangeProb_correct (setup : ℕ → PMF P.G₀.Desc) :
    (jouxKeyExchangeProb P setup).Correct := by
  intro n outcome h
  supp_cases h [jouxKeyExchangeProb] with ⟨d, -, outcome', h', rfl⟩
  exact (jouxExecutionProb_three_way_correct P h').left

/-- Replacing `jouxKeyExchangeProb` by `jouxKeyExchange` before a Boolean continuation changes
`Game.advantage` by at most `3 / 2 ^ n` (from three `sampleExp` draws). -/
theorem advantage_bind_jouxKeyExchangeProb_le (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (k : KeyExchange.Outcome (JouxTranscript P) (JouxKey P) → Game) :
    Game.advantage
      (((jouxKeyExchangeProb P setup).execute n).bind k)
      (((jouxKeyExchange P setup).execute n).bind k) ≤
      3 / 2 ^ n := by
  simp only [jouxKeyExchangeProb, jouxKeyExchange, PMF.bind_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  simpa only [jouxExecutionProb, jouxExecution, JouxOutcome.toKeyExchangeOutcome,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] using
    P.G₀.advantage_bind_sampleExp_triple_le n d fun α β γ => k
      { transcript := ⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
          β • P.G₀.generator d, γ • P.G₁.generator d⟩
        aliceKey := α • P.pair d (β • P.G₀.generator d) (γ • P.G₁.generator d)
        bobKey := β • P.pair d (α • P.G₀.generator d) (γ • P.G₁.generator d) }

/-- Quantitative passive-eavesdropping bound for `jouxKeyExchangeProb`: distinguishing from
`jouxIdealKey` has advantage at most the `DecisionBDH` advantage via `jouxEavToDBDH` plus
`6 / 2 ^ n`. -/
theorem advantage_eavGame_jouxKeyExchangeProb_le (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) :
    Game.advantage
      ((jouxKeyExchangeProb P setup).realGame adversary n)
      ((jouxKeyExchangeProb P setup).idealGame (fun _ => jouxIdealKey P) adversary n) ≤
      Game.advantage
        (P.dbdhRealGame setup (jouxEavToDBDH P adversary) n)
        (P.dbdhRandomGame setup (jouxEavToDBDH P adversary) n) +
      6 / 2 ^ n := by
  have hreal : Game.advantage ((jouxKeyExchangeProb P setup).realGame adversary n)
      ((jouxKeyExchange P setup).realGame adversary n) ≤ 3 / 2 ^ n := by
    simpa only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      advantage_bind_jouxKeyExchangeProb_le P setup n
        (fun o => ProbComp.eval (adversary n ⟨o.transcript, o.aliceKey⟩))
  have hideal : Game.advantage
      ((jouxKeyExchangeProb P setup).idealGame (fun _ => jouxIdealKey P) adversary n)
      ((jouxKeyExchange P setup).idealGame (fun _ => jouxIdealKey P) adversary n) ≤ 3 / 2 ^ n := by
    simpa only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      advantage_bind_jouxKeyExchangeProb_le P setup n
        (fun o => (jouxIdealKey P o.transcript).bind
          fun key => ProbComp.eval (adversary n ⟨o.transcript, key⟩))
  rw [← realGame_jouxKeyExchange, ← idealGame_jouxKeyExchange]
  game_trans using [hreal, le_rfl, hideal]

/-- **Under Decision BDH, Joux tripartite Diffie–Hellman is passive-eavesdropper secure**: the
fair-coin protocol `jouxKeyExchangeProb setup` satisfies `KeyExchange.EavSecureForTarget` against
uniform strict PPT eavesdroppers relative to `jouxIdealKey`. -/
theorem jouxKeyExchangeProb_eavSecure {setup : ℕ → PMF P.G₀.Desc} (hDBDH : P.DecisionBDH setup) :
    (jouxKeyExchangeProb P setup).EavSecureForTarget (encJouxTranscript P) (encJouxKey P)
      fun _ => jouxIdealKey P := by
  intro adversary hA
  have hideal := jouxKeyExchange_eavSecure_ideal P hDBDH adversary hA
  simp only [realGame_jouxKeyExchange, idealGame_jouxKeyExchange] at hideal
  negligible using advantage_eavGame_jouxKeyExchangeProb_le P setup adversary

/-! ### Active man-in-the-middle attack -/

/-- Outcome of an active man-in-the-middle attack against unauthenticated Joux tripartite DH: the
attacker replaces Bob's broadcast with `β' • g₀` toward Alice and Carol, and replaces Alice's
broadcast with `(α' • g₀, α' • g₁)` toward Bob. -/
structure JouxMitmOutcome (P : PairingGroupFamily) where
  /-- Alice's view with substituted Bob share `β' • g₀`. -/
  aliceView : View (JouxTranscript P) (JouxKey P)
  /-- Bob's view with substituted Alice share `(α' • g₀, α' • g₁)`. -/
  bobView : View (JouxTranscript P) (JouxKey P)
  /-- Carol's view with substituted Bob share `β' • g₀`. -/
  carolView : View (JouxTranscript P) (JouxKey P)
  /-- The attacker's session key shared with Alice and Carol. -/
  adversaryACKey : JouxKey P aliceView.transcript
  /-- The attacker's session key shared with Bob. -/
  adversaryBobKey : JouxKey P bobView.transcript

/-- Distributional man-in-the-middle execution over group parameters `d`. -/
@[expose] noncomputable def jouxMitmExecution (d : P.G₀.Desc) : PMF (JouxMitmOutcome P) := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let α' ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β' ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let u₀ := α • P.G₀.generator d
  let u₁ := α • P.G₁.generator d
  let v₀ := β • P.G₀.generator d
  let w₁ := γ • P.G₁.generator d
  let u₀' := α' • P.G₀.generator d
  let u₁' := α' • P.G₁.generator d
  let v₀' := β' • P.G₀.generator d
  let kAC := α • P.pair d v₀' w₁
  return {
    aliceView := ⟨⟨d, u₀, u₁, v₀', w₁⟩, kAC⟩
    bobView := ⟨⟨d, u₀', u₁', v₀, w₁⟩, β • P.pair d u₀' w₁⟩
    carolView := ⟨⟨d, u₀, u₁, v₀', w₁⟩, γ • P.pair d v₀' u₁⟩
    adversaryACKey := β' • P.pair d u₀ w₁
    adversaryBobKey := α' • P.pair d v₀ w₁ }

/-- In `jouxMitmExecution`, the attacker computes the exact same session key as Alice and Carol on
their shared transcript, and the exact same session key as Bob on Bob's transcript. -/
theorem jouxMitmExecution_keys (d : P.G₀.Desc) :
    ∀ outcome ∈ (jouxMitmExecution P d).support,
      ∃ α β γ α' β' : ZMod (P.G₀.order d),
        let acTranscript : JouxTranscript P :=
          ⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
            β' • P.G₀.generator d, γ • P.G₁.generator d⟩
        let bobTranscript : JouxTranscript P :=
          ⟨d, α' • P.G₀.generator d, α' • P.G₁.generator d,
            β • P.G₀.generator d, γ • P.G₁.generator d⟩
        outcome = {
          aliceView := ⟨acTranscript, (α * β' * γ) • P.GT.generator d⟩
          bobView := ⟨bobTranscript, (α' * β * γ) • P.GT.generator d⟩
          carolView := ⟨acTranscript, (α * β' * γ) • P.GT.generator d⟩
          adversaryACKey := (α * β' * γ) • P.GT.generator d
          adversaryBobKey := (α' * β * γ) • P.GT.generator d } := by
  intro outcome h
  supp_cases h [jouxMitmExecution] with ⟨α, β, γ, α', β', rfl⟩
  obtain ⟨hA1, hB1, hC1⟩ := joux_three_way_identity P d α β' γ
  obtain ⟨hA2, hB2, _⟩ := joux_three_way_identity P d α' β γ
  refine ⟨α, β, γ, α', β', ?_⟩
  rw [hB1, hC1, hA2]
  exact congrArg₂
    (fun (kA kB : P.GT.Carrier d) => ({
      aliceView := ⟨⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
        β' • P.G₀.generator d, γ • P.G₁.generator d⟩, kA⟩
      bobView := ⟨⟨d, α' • P.G₀.generator d, α' • P.G₁.generator d,
        β • P.G₀.generator d, γ • P.G₁.generator d⟩, kB⟩
      carolView := ⟨⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
        β' • P.G₀.generator d, γ • P.G₁.generator d⟩, (α * β' * γ) • P.GT.generator d⟩
      adversaryACKey := (α * β' * γ) • P.GT.generator d
      adversaryBobKey := (α' * β * γ) • P.GT.generator d } : JouxMitmOutcome P))
    hA1 hB2

/-- Alice's marginal view in `jouxMitmExecution` equals the honest eavesdropper view
`KeyExchange.realView` of `jouxExecution` (exact `PMF` equality of transcript and key, omitting
private exponents). -/
theorem map_aliceView_jouxMitmExecution (d : P.G₀.Desc) :
    (jouxMitmExecution P d).map JouxMitmOutcome.aliceView =
      realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome) := by
  simp only [pmf_norm, jouxMitmExecution, realView, jouxExecution,
    JouxOutcome.toKeyExchangeOutcome, PMF.bind_const]
  peel_binds α
  rw [PMF.bind_comm]

/-- Carol's marginal view in `jouxMitmExecution` equals the honest eavesdropper view
`KeyExchange.realView` of `jouxExecution` (exact `PMF` equality matching
`map_aliceView_jouxMitmExecution`). -/
theorem map_carolView_jouxMitmExecution (d : P.G₀.Desc) :
    (jouxMitmExecution P d).map JouxMitmOutcome.carolView =
      realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome) := by
  rw [← map_aliceView_jouxMitmExecution]
  simp only [pmf_norm, jouxMitmExecution]
  peel_binds α β γ α' β'
  obtain ⟨hA, _, hC⟩ := joux_three_way_identity P d α β' γ
  rw [hA, hC]

/-- Bob's marginal view in `jouxMitmExecution` equals the honest eavesdropper view
`KeyExchange.realView` of `jouxExecution` (exact `PMF` equality of transcript and key, omitting
private exponents). -/
theorem map_bobView_jouxMitmExecution (d : P.G₀.Desc) :
    (jouxMitmExecution P d).map JouxMitmOutcome.bobView =
      realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome) := by
  simp only [pmf_norm, jouxMitmExecution, realView, jouxExecution,
    JouxOutcome.toKeyExchangeOutcome, PMF.bind_const]
  conv_lhs => enter [2, β]; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  peel_binds α β γ
  obtain ⟨hA, hB, -⟩ := joux_three_way_identity P d α β γ
  rw [hB, hA]

end Cslib.Crypto.Protocols.TripartiteDH
