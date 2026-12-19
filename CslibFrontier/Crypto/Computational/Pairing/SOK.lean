/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Passive single-session Sakai–Ohgishi–Kasahara (SOK) key-exchange step under `DecisionBDH`

This module formalizes a **single-session, identity-free, zero-corruption passive `KeyExchange`
step** after the Sakai–Ohgishi–Kasahara pairing-based non-interactive key exchange protocol
([SakaiOhgishiKasahara2000]; [BonehShoup2023], Chapter 15 Exercises, Exercise 15.20, printed
p. 679 / PDF p. 695), built directly over `PairingGroupFamily`, `Cslib.Crypto.KeyExchange`, and
`PairingGroupFamily.DecisionBDH`. It is **not** the cited adaptive multi-party ID-NIKE security
theorem: identity hashing (`H₀, H₁` random oracles), corrupted-identity `Extract` queries, and
session-key `Reveal` queries remain open in #5739 and #4894.

Specifically, the module packages the KGC public pair `(α • g₀, α • g₁)` and two fresh identity
group shares `(β • g₀, γ • g₁)` as `SOKTranscript`, defines both the exact-uniform `sokKeyExchange`
and the fair-coin uniform strict PPT `sokExecutionProb` / `sokKeyExchangeProb`
(`isPPTOn_sokExecutionProb`, `sokKeyExchangeProb_correct`), and reduces passive target-group
eavesdropping (`KeyExchange.EavSecureForTarget` with `sokIdealKey` on `P.GT`) to
`PairingGroupFamily.DecisionBDH` (`DecisionBDH.sokKeyExchangeProb_eavSecure`) with explicit
`6 / 2 ^ n` sampling loss (`advantage_eavGame_sokKeyExchangeProb_le`).

## Scope and source status

* `DecisionBDH.sokKeyExchangeProb_eavSecure` establishes passive single-session eavesdropper
  indistinguishability (`KeyExchange.EavSecureForTarget`, target-group keys `sokIdealKey` on `P.GT`,
  comparable to [BonehShoup2023], §10.1, p. 400; whereas [KatzLindell2020], Section 11.3,
  Definition 11.1, p. 392 — locator not verified, pending #5657 — defines uniform `n`-bit string
  keys `KeyExchange.EavSecureBits`).
* Adaptive multi-party ID-NIKE adversaries with private-key `Extract` queries for corrupted
  identities, `Reveal` session-key queries, and programmable random-oracle modeling of `H₀, H₁`
  remain out of scope and tracked in #5739 and #4894.
* `[BonehShoup2023]` Section 15.6.3.2 (Attack Game 15.8 & Definition 15.12, pp. 649–650) and
  Chapter 15 Exercises (Exercise 15.20, printed p. 679 / PDF p. 695) follow locally checked sources;
  `[KatzLindell2020]` Chapter 11 is not locally audited (pending #5657), and
  `[SakaiOhgishiKasahara2000]` is cited for scheme attribution only without locally verified SCIS
  2000 section, theorem, or page locators.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.SOKTranscript`,
  `Cslib.Crypto.PairingGroupFamily.encSOKTranscript`,
  `Cslib.Crypto.PairingGroupFamily.SOKKey`, `Cslib.Crypto.PairingGroupFamily.encSOKKey`:
  passive SOK transcript and target-group shared-key word encodings.
* `Cslib.Crypto.PairingGroupFamily.sokExecution`,
  `Cslib.Crypto.PairingGroupFamily.sokKeyExchange`,
  `Cslib.Crypto.PairingGroupFamily.sokExecutionProb`,
  `Cslib.Crypto.PairingGroupFamily.sokKeyExchangeProb`,
  `Cslib.Crypto.PairingGroupFamily.sokIdealKey`: ideal-sampling and fair-coin SOK `KeyExchange`
  protocols and target-group ideal key.
* `Cslib.Crypto.PairingGroupFamily.sokEavToDBDH`: reduction from passive SOK eavesdropping to
  `DecisionBDH`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.isPPTOn_sokExecutionProb`,
  `Cslib.Crypto.PairingGroupFamily.sokKeyExchange_correct`,
  `Cslib.Crypto.PairingGroupFamily.sokKeyExchangeProb_correct`: uniform strict PPT honest
  execution and correctness.
* `Cslib.Crypto.PairingGroupFamily.isPPT_sokEavToDBDH`,
  `Cslib.Crypto.PairingGroupFamily.advantage_bind_sokKeyExchangeProb_le`,
  `Cslib.Crypto.PairingGroupFamily.advantage_eavGame_sokKeyExchangeProb_le`,
  `Cslib.Crypto.PairingGroupFamily.DecisionBDH.sokKeyExchangeProb_eavSecure`: concrete and
  asymptotic passive single-session `KeyExchange.EavSecureForTarget` step under `DecisionBDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.6.3.2 (Attack Game 15.8 & Definition 15.12,
  pp. 649–650) and Chapter 15 Exercises (Exercise 15.20, printed p. 679 / PDF p. 695).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 11.3 (Definition 11.1, p. 392; locator not verified, pending #5657).
* [R. Sakai, K. Ohgishi, M. Kasahara, *Cryptosystems Based on Pairing*,
  SCIS 2000][SakaiOhgishiKasahara2000].
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Probability KeyExchange Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (P : PairingGroupFamily)

/-! ### 1. Transcript, key encodings, and ideal-sampling `DecisionBDH` reduction -/

/-- A passive single-session transcript of an honest SOK run: group parameters `d`, KGC public
pair `(α • g₀, α • g₁)`, Alice's identity group share `hA ∈ G₀`, and Bob's identity group share
`hB ∈ G₁`. -/
structure SOKTranscript where
  /-- Public pairing group parameters. -/
  groupParameters : P.G₀.Desc
  /-- First-group master public key `α • g₀`. -/
  masterPubZero : P.G₀.Carrier groupParameters
  /-- Second-group master public key `α • g₁`. -/
  masterPubOne : P.G₁.Carrier groupParameters
  /-- Alice's hashed identity element `hA = β • g₀`. -/
  aliceShare : P.G₀.Carrier groupParameters
  /-- Bob's hashed identity element `hB = γ • g₁`. -/
  bobShare : P.G₁.Carrier groupParameters

/-- Encoding of an SOK transcript: `groupParameters` (`P.G₀.encDesc`), `masterPubZero`
(`P.G₀.encode`), `masterPubOne` (`P.G₁.encode`), `aliceShare` (`P.G₀.encode`), and `bobShare`
(`P.G₁.encode`), in that order, with each field framed except the last (`encSOKTranscript_apply`).
-/
enc_structure encSOKTranscript (P : PairingGroupFamily) : SOKTranscript P where
  groupParameters : P.G₀.encDesc,
  masterPubZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  masterPubOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  aliceShare : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  bobShare : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters)

/-- A derived SOK shared key lies in the target group `P.GT` named by the transcript. -/
abbrev SOKKey (transcript : P.SOKTranscript) : Type :=
  P.GT.Carrier transcript.groupParameters

/-- Encoding of an SOK shared key in `P.GT.Carrier transcript.groupParameters`. -/
@[expose] def encSOKKey (transcript : P.SOKTranscript) : P.SOKKey transcript ↪ List Bool :=
  ⟨P.GT.encode transcript.groupParameters, P.GT.encode_injective _⟩

/-- Unfold `encSOKKey` to `P.GT.encode`. -/
@[simp] theorem encSOKKey_apply (transcript : P.SOKTranscript) (key : P.SOKKey transcript) :
    P.encSOKKey transcript key = P.GT.encode transcript.groupParameters key :=
  rfl

variable {P} in
/-- A computed SOK shared key is encoded by the word of its target-group element. -/
@[fun_prop] theorem computableInPolyTime_encSOKKey {α : Type} {enc : α ↪ List Bool}
    {t : α → P.SOKTranscript} {key : (a : α) → P.SOKKey (t a)}
    (h : ComputableInPolyTime (fun a => P.GT.encode (t a).groupParameters (key a)) enc encBits) :
    ComputableInPolyTime (fun a => P.encSOKKey (t a) (key a)) enc encBits :=
  h

/-- Single-session, identity-free ideal-sampling SOK execution in group `d` (a passive step after
[BonehShoup2023], Chapter 15 Exercises, Exercise 15.20, printed p. 679 / PDF p. 695): draws
independent exponents `α, β, γ ← PMF.uniformOfFintype (ZMod q)` and outputs both parties' paired
target-group keys `P.pair d (α • hA) hB` and `P.pair d hA (α • hB)`. -/
@[expose] noncomputable def sokExecution (d : P.G₀.Desc) :
    PMF (KeyExchange.Outcome P.SOKTranscript P.SOKKey) := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let mpk₀ := α • P.G₀.generator d
  let mpk₁ := α • P.G₁.generator d
  let hA := β • P.G₀.generator d
  let hB := γ • P.G₁.generator d
  return {
    transcript := ⟨d, mpk₀, mpk₁, hA, hB⟩
    aliceKey := P.pair d (α • hA) hB
    bobKey := P.pair d hA (α • hB) }

/-- The ideal-sampling single-session passive SOK key-exchange protocol over setup distribution
`setup`. -/
@[expose] noncomputable def sokKeyExchange (setup : ℕ → PMF P.G₀.Desc) :
    KeyExchange P.SOKTranscript P.SOKKey where
  execute n := (setup n).bind P.sokExecution

/-- Characterize every honest ideal SOK execution outcome in terms of `(α, β, γ)`. -/
theorem mem_support_sokExecution {d : P.G₀.Desc}
    {outcome : KeyExchange.Outcome P.SOKTranscript P.SOKKey}
    (h : outcome ∈ (P.sokExecution d).support) :
    ∃ α β γ : ZMod (P.G₀.order d), outcome = {
      transcript := ⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
        β • P.G₀.generator d, γ • P.G₁.generator d⟩
      aliceKey := (α * β * γ) • P.GT.generator d
      bobKey := (α * β * γ) • P.GT.generator d } := by
  supp_cases h [sokExecution] with ⟨α, β, γ, rfl⟩
  refine ⟨α, β, γ, ?_⟩
  simp only [smul_smul, P.pair_smul_generator_smul_generator, mul_assoc, mul_left_comm β α γ]

/-- **Ideal SOK correctness**: Alice and Bob derive the same key `(α * β * γ) • gT`. -/
theorem sokKeyExchange_correct (setup : ℕ → PMF P.G₀.Desc) :
    (P.sokKeyExchange setup).Correct := by
  intro n outcome h
  supp_cases h [sokKeyExchange] with ⟨d, -, h⟩
  rcases P.mem_support_sokExecution h with ⟨_, _, _, rfl⟩
  rfl

/-- Ideal target-group key: a uniform element `δ • gT` of `P.GT` named by `transcript`. -/
@[expose] noncomputable def sokIdealKey (transcript : P.SOKTranscript) :
    PMF (P.SOKKey transcript) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order transcript.groupParameters))).map
    fun δ => δ • P.GT.generator transcript.groupParameters

/-- Reduce passive SOK eavesdropping to Decision BDH: reinterprets a DBDH challenge
`(u₀, u₁, v₀, w₁, z)` as the SOK view `⟨⟨d, u₀, u₁, v₀, w₁⟩, z⟩`. -/
@[expose] def sokEavToDBDH (adversary : Eavesdropper P.SOKTranscript P.SOKKey) :
    P.DBDHDistinguisher :=
  fun n d mpk₀ mpk₁ hA hB z => adversary n ⟨⟨d, mpk₀, mpk₁, hA, hB⟩, z⟩

/-- Fixed-group real eavesdropping view on `sokExecution` matches `dbdhRealExperiment`. -/
theorem withSetup_realView_sokExecution (adversary : Eavesdropper P.SOKTranscript P.SOKKey)
    (n : ℕ) (d : P.G₀.Desc) :
    Game.withSetup (realView (P.sokExecution d)) (adversary n) =
      ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) (P.sokEavToDBDH adversary n d)) := by
  simp only [pmf_norm, Game.withSetup, realView, sokExecution, eval_dbdhRealExperiment,
    sokEavToDBDH, smul_smul, P.pair_smul_generator_smul_generator]

/-- Fixed-group ideal eavesdropping view on `sokExecution` matches `dbdhRandomExperiment`. -/
theorem withSetup_idealView_sokExecution (adversary : Eavesdropper P.SOKTranscript P.SOKKey)
    (n : ℕ) (d : P.G₀.Desc) :
    Game.withSetup (idealView P.sokIdealKey (P.sokExecution d)) (adversary n) =
      ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) (P.sokEavToDBDH adversary n d)) := by
  simp only [pmf_norm, Game.withSetup, idealView, sokExecution, sokIdealKey,
    eval_dbdhRandomExperiment, sokEavToDBDH]

/-- The real eavesdropping game on `sokKeyExchange` equals `P.dbdhRealGame`. -/
theorem realGame_sokKeyExchange (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper P.SOKTranscript P.SOKKey) (n : ℕ) :
    (P.sokKeyExchange setup).realGame adversary n =
      P.dbdhRealGame setup (P.sokEavToDBDH adversary) n := by
  rw [dbdhRealGame, Game.withSetup]
  simp only [KeyExchange.realGame, sokKeyExchange, KeyExchange.withSetup_realView_bind,
    withSetup_realView_sokExecution]

/-- The ideal eavesdropping game on `sokKeyExchange` equals `P.dbdhRandomGame`. -/
theorem idealGame_sokKeyExchange (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper P.SOKTranscript P.SOKKey) (n : ℕ) :
    (P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) adversary n =
      P.dbdhRandomGame setup (P.sokEavToDBDH adversary) n := by
  rw [dbdhRandomGame, Game.withSetup]
  simp only [KeyExchange.idealGame, sokKeyExchange, KeyExchange.withSetup_idealView_bind,
    withSetup_idealView_sokExecution]

open scoped KeyExchange in
/-- The DBDH reduction `sokEavToDBDH` preserves uniform strict PPT. -/
theorem isPPT_sokEavToDBDH {adversary : Eavesdropper P.SOKTranscript P.SOKKey}
    (hA : adversary.IsPPT P.encSOKTranscript P.encSOKKey) :
    (P.sokEavToDBDH adversary).IsPPT := by
  dsimp only [Eavesdropper.IsPPT] at hA
  realize_ppt [DBDHDistinguisher.IsPPT, sokEavToDBDH]

/-- Ideal-sampling step toward passive single-session SOK eavesdropper security under
`DecisionBDH`. -/
private theorem DecisionBDH.sokKeyExchange_eavSecure_ideal {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} (hDBDH : P.DecisionBDH setup) :
    (P.sokKeyExchange setup).EavSecureForTarget P.encSOKTranscript P.encSOKKey
      fun _ => P.sokIdealKey := by
  intro adversary hA
  simpa only [realGame_sokKeyExchange, idealGame_sokKeyExchange] using
    hDBDH _ (P.isPPT_sokEavToDBDH hA)

/-! ### 2. Fair-coin PPT execution and passive single-session `DecisionBDH` step -/

/-- Fair-coin single-session SOK run at security parameter `n` and pairing group `d`: draws three
exponents with `P.G₀.sampleExp n d` (within `1 / 2 ^ n` statistical distance of uniform on
`ZMod q`), forms `(α • g₀, α • g₁, β • g₀, γ • g₁)`, and returns both parties' derived keys. -/
@[expose] noncomputable def sokExecutionProb (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (KeyExchange.Outcome P.SOKTranscript P.SOKKey) := do
  let a ← P.G₀.sampleExp n d
  let b ← P.G₀.sampleExp n d
  let c ← P.G₀.sampleExp n d
  let α : ZMod (P.G₀.order d) := a
  let β : ZMod (P.G₀.order d) := b
  let γ : ZMod (P.G₀.order d) := c
  let mpk₀ := α • P.G₀.generator d
  let mpk₁ := α • P.G₁.generator d
  let hA := β • P.G₀.generator d
  let hB := γ • P.G₁.generator d
  return {
    transcript := ⟨d, mpk₀, mpk₁, hA, hB⟩
    aliceKey := P.pair d (α • hA) hB
    bobKey := P.pair d hA (α • hB) }

/-- The fair-coin single-session passive SOK protocol over setup law `setup`. -/
@[expose] noncomputable def sokKeyExchangeProb (setup : ℕ → PMF P.G₀.Desc) :
    KeyExchange P.SOKTranscript P.SOKKey where
  execute n := (setup n).bind fun d => ProbComp.eval (P.sokExecutionProb n d)

open scoped KeyExchange PairingGroupFamily PrimeOrderGroupFamily in
/-- Honest fair-coin execution `sokExecutionProb` is uniform strict PPT whenever `n` and `d` are
computable in polynomial time. -/
theorem isPPTOn_sokExecutionProb {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → P.G₀.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) :
    IsPPTOn encIn (KeyExchange.encOutcome P.encSOKTranscript P.encSOKKey)
      (fun a => P.sokExecutionProb (n a) (d a)) := by
  realize_ppt [sokExecutionProb]

/-- **Fair-coin SOK correctness**: Alice and Bob output equal shared keys on every execution. -/
theorem sokKeyExchangeProb_correct (setup : ℕ → PMF P.G₀.Desc) :
    (P.sokKeyExchangeProb setup).Correct := by
  intro n outcome h
  supp_cases h [sokKeyExchangeProb, sokExecutionProb] with ⟨d, -, a, -, b, -, c, -, rfl⟩
  simp only [smul_smul, P.pair_smul_generator_smul_generator, mul_assoc, mul_left_comm]

/-- Replacing `sokKeyExchangeProb` by `sokKeyExchange` before any Boolean continuation changes
`Game.advantage` by at most `3 / 2 ^ n`. -/
theorem advantage_bind_sokKeyExchangeProb_le (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (k : KeyExchange.Outcome P.SOKTranscript P.SOKKey → Game) :
    Game.advantage
        (((P.sokKeyExchangeProb setup).execute n).bind k)
        (((P.sokKeyExchange setup).execute n).bind k) ≤
      3 / 2 ^ n := by
  simp only [sokKeyExchangeProb, sokKeyExchange, PMF.bind_bind]
  peel_binds d
  simpa only [sokExecutionProb, sokExecution, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
    P.G₀.advantage_bind_sampleExp_triple_le n d fun α β γ => k
      { transcript := ⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
          β • P.G₀.generator d, γ • P.G₁.generator d⟩
        aliceKey := P.pair d (α • (β • P.G₀.generator d)) (γ • P.G₁.generator d)
        bobKey := P.pair d (β • P.G₀.generator d) (α • (γ • P.G₁.generator d)) }

/-- **Concrete passive SOK security reduction**: any eavesdropper's advantage against
`sokKeyExchangeProb` is bounded by the Decision-BDH advantage of `sokEavToDBDH` plus `6 / 2 ^ n`.
-/
theorem advantage_eavGame_sokKeyExchangeProb_le (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper P.SOKTranscript P.SOKKey) (n : ℕ) :
    Game.advantage
        ((P.sokKeyExchangeProb setup).realGame adversary n)
        ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) adversary n) ≤
      Game.advantage
          (P.dbdhRealGame setup (P.sokEavToDBDH adversary) n)
          (P.dbdhRandomGame setup (P.sokEavToDBDH adversary) n) +
        6 / 2 ^ n := by
  have hreal : Game.advantage ((P.sokKeyExchangeProb setup).realGame adversary n)
      ((P.sokKeyExchange setup).realGame adversary n) ≤ 3 / 2 ^ n := by
    simpa only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      P.advantage_bind_sokKeyExchangeProb_le setup n
        (fun outcome => ProbComp.eval (adversary n ⟨outcome.transcript, outcome.aliceKey⟩))
  have hideal : Game.advantage
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) adversary n)
      ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) adversary n) ≤ 3 / 2 ^ n := by
    simpa only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      P.advantage_bind_sokKeyExchangeProb_le setup n
        (fun outcome => (P.sokIdealKey outcome.transcript).bind
          fun key => ProbComp.eval (adversary n ⟨outcome.transcript, key⟩))
  game_trans using [hreal, by rw [P.realGame_sokKeyExchange, P.idealGame_sokKeyExchange], hideal]

/-- **A single-session passive step toward SOK-NIKE under `DecisionBDH`** (after
[BonehShoup2023], Chapter 15 Exercises, Exercise 15.20, printed p. 679 / PDF p. 695; **not** the
cited adaptive multi-party ID-NIKE security theorem, which requires identity hashing and
`Extract`/`Reveal` oracles tracked in #5739 and #4894): if `P.DecisionBDH setup` holds, then the
fair-coin single-session SOK protocol `P.sokKeyExchangeProb setup` satisfies
`KeyExchange.EavSecureForTarget`
against uniform strict PPT eavesdroppers with target-group ideal key `P.sokIdealKey`. -/
theorem DecisionBDH.sokKeyExchangeProb_eavSecure {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} (hDBDH : P.DecisionBDH setup) :
    (P.sokKeyExchangeProb setup).EavSecureForTarget P.encSOKTranscript P.encSOKKey
      fun _ => P.sokIdealKey := by
  intro adversary hA
  have hideal := hDBDH.sokKeyExchange_eavSecure_ideal adversary hA
  simp only [P.realGame_sokKeyExchange, P.idealGame_sokKeyExchange] at hideal
  negligible using P.advantage_eavGame_sokKeyExchangeProb_le setup adversary

end Cslib.Crypto.PairingGroupFamily
