/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive multi-challenge left-or-right chosen-plaintext security

In the `Q`-query left-or-right chosen-plaintext experiment ([Boneh and Shoup, Section 11.3.2,
Attack Game 11.2 and Definition 11.4, p. 439; cf. Attack Game 11.1, Section 11.2,
p. 436][BonehShoup2023]), an adversary first initializes its saved state word from the security
parameter and public key (`start`), then Adaptive-CPA interacts with a left-or-right encryption
oracle for `Q n` queries (`query`), and finally outputs a distinguishing bit (`guess`). At each
query step, `query` receives the unary security parameter,
the current saved state word, and the reverse transcript of challenge ciphertexts seen so far, and
returns a fresh challenge pair `(msg₀, msg₁)` together with an updated state word (`ChoiceOut Msg`).
Because `query` updates the state word at every step, coins flipped or challenge messages chosen in
earlier queries remain available to subsequent queries and to `guess`.

This module also provides the generic `Q`-query public-key replacement distinguishers
`lorDistinguisher` (for a fixed challenge bit) and `lorKeyDistinguisher` (sampling a hidden fair
challenge bit and outputting `guess ^^ bit`), together with their uniform strict PPT composition
certificates (`isPPTOn_lorDistinguisher`, `isPPT_lorDistinguisher`, `isPPT_lorKeyDistinguisher`)
and the loss-two public-key replacement bound `advantage_lorDistinguisher_le`.

## Main definitions

* `Cslib.Crypto.Encryption.LoRAdversaryOf`, `Cslib.Crypto.Encryption.LoRAdversary`,
  `Cslib.Crypto.Encryption.WordLoRAdversary`: stateful adaptive left-or-right adversaries for
  typed, bit, and bit-word messages.
* `Cslib.Crypto.Encryption.encLoRStageInput`, `Cslib.Crypto.Encryption.encLoRLoopState`,
  `Cslib.Crypto.Encryption.transcriptPrefix`: encodings of the adaptive query/guess stage inputs
  and the `(state, transcript)` loop state, plus the chronological prefix of the first `k`
  ciphertext replies.
* `Cslib.Crypto.Encryption.LoRAdversaryOf.IsPPT`, `Cslib.Crypto.Encryption.LoRAdversary.IsPPT`,
  `Cslib.Crypto.Encryption.WordLoRAdversary.IsPPT`: uniform strict PPT admissibility of all three
  stages with bounded-prefix polynomial per-step state growth and challenge-message length bounds.
* `Cslib.Crypto.Encryption.lorStepOn`, `Cslib.Crypto.Encryption.lorStep`,
  `Cslib.Crypto.Encryption.lorRunOn`, `Cslib.Crypto.Encryption.lorRun`: one adaptive query step and
  the `q`-step adaptive query loop, with and without a challenge-pair admissibility predicate.
* `Cslib.Crypto.Encryption.lorDistinguisherOn`, `Cslib.Crypto.Encryption.lorDistinguisher`,
  `Cslib.Crypto.Encryption.lorKeyDistinguisherOn`, `Cslib.Crypto.Encryption.lorKeyDistinguisher`:
  fixed-bit and hidden-bit `Q`-query public-key distinguishers.
* `Cslib.Crypto.Encryption.lorGameOn`, `Cslib.Crypto.Encryption.lorGame`,
  `Cslib.Crypto.Encryption.LoRINDCPAOn`, `Cslib.Crypto.Encryption.LoRINDCPAOf`,
  `Cslib.Crypto.Encryption.LoRINDCPA`, `Cslib.Crypto.Encryption.WordLoRINDCPA`: the `Q`-query
  left-or-right chosen-plaintext experiment and asymptotic security definitions.

## Main results

* `Cslib.Crypto.Encryption.eval_lorGameOn_eq_distinguishingGame`,
  `Cslib.Crypto.Encryption.eval_lorGame_eq_distinguishingGame`: `lorGameOn` and `lorGame` depend
  only on the public-key marginal via `lorDistinguisherOn` / `lorDistinguisher`.
* `Cslib.Crypto.Encryption.distinguishingGame_lorKeyDistinguisherOn`,
  `Cslib.Crypto.Encryption.distinguishingGame_lorKeyDistinguisher`,
  `Cslib.Crypto.Encryption.probability_lorKeyDistinguisherOn`,
  `Cslib.Crypto.Encryption.probability_lorKeyDistinguisher`,
  `Cslib.Crypto.Encryption.advantage_lorDistinguisherOn_le`,
  `Cslib.Crypto.Encryption.advantage_lorDistinguisher_le`: hidden-bit identity and loss-two
  public-key replacement bound for `Q`-query left-or-right experiments.
* `Cslib.Crypto.Encryption.isPPTOn_lorDistinguisherOn`,
  `Cslib.Crypto.Encryption.isPPTOn_lorDistinguisher`,
  `Cslib.Crypto.Encryption.isPPT_lorDistinguisherOn`,
  `Cslib.Crypto.Encryption.isPPT_lorDistinguisher`,
  `Cslib.Crypto.Encryption.isPPT_lorKeyDistinguisherOn`,
  `Cslib.Crypto.Encryption.isPPT_lorKeyDistinguisher`: uniform strict PPT certificates via
  `IsPPTOn.iterateWith_spec`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 11.3.2 (Attack Game 11.2 and Definition 11.4, p. 439; cf. Attack Game 11.1,
  Section 11.2, p. 436).
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped NNReal

variable {Msg : Type}

/-- A stateful adaptive multi-challenge left-or-right adversary over message space `Msg`.
* `start` receives the security parameter and public-key word and returns an initial state word.
* `query` receives the security parameter, current state word, and reverse transcript of challenge
  ciphertext words received so far, and outputs the next challenge pair `(msg₀, msg₁)` together
  with the updated state word (`ChoiceOut Msg`).
* `guess` receives the security parameter, final state word, and complete reverse transcript of
  challenge ciphertext words, and outputs a distinguishing bit. -/
structure LoRAdversaryOf (Msg : Type) where
  /-- Initialize the adversary state word from the security parameter and public key. -/
  start : ℕ → List Bool → ProbComp (List Bool)
  /-- Choose the next challenge pair `(msg₀, msg₁)` and update the saved state word. -/
  query : ℕ → List Bool → List (List Bool) → ProbComp (ChoiceOut Msg)
  /-- Output the final distinguishing bit from the saved state word and ciphertext transcript. -/
  guess : ℕ → List Bool → List (List Bool) → ProbComp Bool

/-- Adaptive query-and-guessing stage input `(1ⁿ, state, transcript)`: the security parameter `n`
in unary, then the adversary's saved state word and the reverse list of challenge ciphertext words.
Both the parameter and the state word are framed. -/
abbrev encLoRStageInput : ℕ × List Bool × List (List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encList encBits))

/-- Adaptive loop state `(state, transcript)`: the adversary's saved state word paired with the
reverse list of challenge ciphertext words received so far. -/
abbrev encLoRLoopState : List Bool × List (List Bool) ↪ List Bool :=
  encProd encBits (encList encBits)

/-- Chronological prefix of the first `k` ciphertext replies in a reverse ciphertext transcript
`transcript : List (List Bool)`. Because `lorStepOn` prepends each fresh ciphertext to the front of
`transcript`, `transcriptPrefix k transcript` retains at most the earliest `k` replies and stays
unchanged once `k ≤ transcript.length`. -/
def transcriptPrefix (k : ℕ) (transcript : List (List Bool)) : List (List Bool) :=
  transcript.drop (transcript.length - k)

@[simp]
theorem transcriptPrefix_zero (transcript : List (List Bool)) :
    transcriptPrefix 0 transcript = [] := by
  simp [transcriptPrefix]

@[simp]
theorem transcriptPrefix_nil (k : ℕ) : transcriptPrefix k [] = [] := by
  simp [transcriptPrefix]

/-- When a reverse transcript has length at most `k`, `transcriptPrefix k` returns it unchanged. -/
theorem transcriptPrefix_of_length_le {k : ℕ} {transcript : List (List Bool)}
    (h : transcript.length ≤ k) : transcriptPrefix k transcript = transcript := by
  simp [transcriptPrefix, Nat.sub_eq_zero_of_le h]

/-- Once a reverse transcript already holds at least `k` replies, prepending another ciphertext
leaves `transcriptPrefix k` unchanged. -/
theorem transcriptPrefix_cons_of_le {k : ℕ} {c : List Bool} {transcript : List (List Bool)}
    (h : k ≤ transcript.length) :
    transcriptPrefix k (c :: transcript) = transcriptPrefix k transcript := by
  simp only [transcriptPrefix, List.length_cons, Nat.sub_add_comm h, List.drop_succ_cons]

/-- While a reverse transcript has fewer than `k` replies, prepending `c` prepends `c` to
`transcriptPrefix k`. -/
theorem transcriptPrefix_cons_of_lt {k : ℕ} {c : List Bool} {transcript : List (List Bool)}
    (h : transcript.length < k) :
    transcriptPrefix k (c :: transcript) = c :: transcriptPrefix k transcript := by
  simp [transcriptPrefix, Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h]

/-- The encoded length of `transcriptPrefix k transcript` is monotone in the prefix bound `k`. -/
theorem length_encList_transcriptPrefix_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (transcript : List (List Bool)) :
    (encList encBits (transcriptPrefix k₁ transcript)).length ≤
      (encList encBits (transcriptPrefix k₂ transcript)).length := by
  set p := transcriptPrefix k₂ transcript
  set m := (transcript.length - k₁) - (transcript.length - k₂)
  have hdrop : transcriptPrefix k₁ transcript = p.drop m := by
    simp only [transcriptPrefix, p, m, List.drop_drop]
    congr 1
    omega
  have happ : (encList encBits (p.take m ++ p.drop m)).length =
      (encList encBits (p.take m)).length + (encList encBits (p.drop m)).length := by
    rw [encList_append, List.length_append]
  rw [List.take_append_drop] at happ
  rw [hdrop]
  omega

/-- The encoded length of `transcriptPrefix k transcript` is at most that of the full
transcript. -/
theorem length_encList_transcriptPrefix_le (k : ℕ) (transcript : List (List Bool)) :
    (encList encBits (transcriptPrefix k transcript)).length ≤
      (encList encBits transcript).length := by
  by_cases hk : k ≤ transcript.length
  · simpa only [transcriptPrefix_of_length_le le_rfl] using
      length_encList_transcriptPrefix_mono hk transcript
  · rw [transcriptPrefix_of_length_le (Nat.le_of_not_ge hk)]

/-- Uniform strict PPT certificate for a stateful `LoRAdversaryOf Msg` over message encoding
`encMsg`: all three stages (`start`, `query`, `guess`) are uniform strict PPT on their complete
inputs, each adaptive `query` increases the bit length of the saved state word by at most a
polynomial in the security parameter and a fixed chronological prefix
`transcriptPrefix k transcript` of ciphertext replies, and each queried challenge pair has encoded
length polynomially bounded in the security parameter, current saved state length, and a fixed
chronological prefix `transcriptPrefix k transcript` of ciphertext replies (admitting adaptive
query-length dependence on earlier oracle replies such as `c₁`, while blocking unbounded-depth
exponential message/ciphertext blowup across `Q n` rounds). -/
structure LoRAdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (adversary : LoRAdversaryOf Msg) : Prop where
  /-- The initialization stage is uniform strict PPT on the parameter and public key. -/
  start : Probability.IsPPT encBits adversary.start
  /-- The adaptive query stage is uniform strict PPT on the parameter, state word, and ciphertext
  transcript. -/
  query : IsPPTOn encLoRStageInput (encChoiceOut encMsg)
    (fun ⟨n, state, transcript⟩ => adversary.query n state transcript)
  /-- The final guessing stage is uniform strict PPT on the parameter, state word, and ciphertext
  transcript. -/
  guess : IsPPTOn encLoRStageInput encBool
    (fun ⟨n, state, transcript⟩ => adversary.guess n state transcript)
  /-- Per-step additive growth of the saved state word is polynomially bounded in the security
  parameter and a fixed chronological prefix `transcriptPrefix k transcript` of ciphertext
  replies. -/
  state_growth : ∃ k cs ds : ℕ, ∀ n state transcript choice,
    choice ∈ (ProbComp.eval (adversary.query n state transcript)).support →
    choice.state.length ≤
      state.length +
        cs * (n + (encList encBits (transcriptPrefix k transcript)).length + 2) ^ ds
  /-- Uniform polynomial bound on the encoded challenge message pair in terms of the security
  parameter, current saved state length, and a fixed chronological prefix
  `transcriptPrefix k transcript` of ciphertext replies. -/
  msg_length_le : ∃ k cm dm : ℕ, ∀ n state transcript choice,
    choice ∈ (ProbComp.eval (adversary.query n state transcript)).support →
    (encMessagePair encMsg choice.toMessagePair).length ≤
      cm * (n + state.length +
        (encList encBits (transcriptPrefix k transcript)).length + 2) ^ dm

/-- A stateful adaptive left-or-right adversary for single-bit messages (`Bool`). -/
abbrev LoRAdversary : Type := LoRAdversaryOf Bool

/-- Native uniform strict PPT admissibility for a bit adaptive left-or-right adversary. -/
abbrev LoRAdversary.IsPPT (adversary : LoRAdversary) : Prop :=
  LoRAdversaryOf.IsPPT encBool adversary

/-- A stateful adaptive left-or-right adversary for bit-word messages (`List Bool`). -/
abbrev WordLoRAdversary : Type := LoRAdversaryOf (List Bool)

/-- Native uniform strict PPT admissibility for a bit-word adaptive left-or-right adversary. -/
abbrev WordLoRAdversary.IsPPT (adversary : WordLoRAdversary) : Prop :=
  LoRAdversaryOf.IsPPT encBits adversary

/-- One adaptive left-or-right query step with challenge-pair admissibility predicate `valid`:
ask `adversary.query` on the current state word and reverse ciphertext transcript; if
`valid security pk msg₀ msg₁` holds, encrypt the challenge message selected by `bit` under `pk`,
and otherwise record `[]` without calling `encrypt`; return the updated state word paired with the
extended ciphertext transcript. -/
noncomputable def lorStepOn (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : LoRAdversaryOf Msg) (security : ℕ) (pk : List Bool) (bit : Bool)
    (loopState : List Bool × List (List Bool)) : ProbComp (List Bool × List (List Bool)) := do
  let choice ← adversary.query security loopState.1 loopState.2
  let c ← (if valid security pk choice.msg₀ choice.msg₁ then
      encrypt security pk (if bit then choice.msg₁ else choice.msg₀)
    else
      pure [])
  return (choice.state, c :: loopState.2)

/-- One unrestricted adaptive left-or-right query step: `lorStepOn` with every challenge pair
admissible. -/
noncomputable abbrev lorStep (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : LoRAdversaryOf Msg) (security : ℕ) (pk : List Bool) (bit : Bool)
    (loopState : List Bool × List (List Bool)) : ProbComp (List Bool × List (List Bool)) :=
  lorStepOn (fun _ _ _ _ => true) encrypt adversary security pk bit loopState

/-- Run `q` adaptive left-or-right query steps with admissibility predicate `valid` starting from
`loopState = (state, transcript)`. -/
noncomputable def lorRunOn (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : LoRAdversaryOf Msg) (security : ℕ) (pk : List Bool) (bit : Bool) (q : ℕ)
    (loopState : List Bool × List (List Bool)) : ProbComp (List Bool × List (List Bool)) :=
  OracleComp.iterate q (lorStepOn valid encrypt adversary security pk bit) loopState

/-- Run `q` unrestricted adaptive left-or-right query steps starting from
`loopState = (state, transcript)`. -/
noncomputable abbrev lorRun (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : LoRAdversaryOf Msg) (security : ℕ) (pk : List Bool) (bit : Bool) (q : ℕ)
    (loopState : List Bool × List (List Bool)) : ProbComp (List Bool × List (List Bool)) :=
  lorRunOn (fun _ _ _ _ => true) encrypt adversary security pk bit q loopState

/-- The `Q`-query left-or-right public-key distinguisher with admissibility predicate `valid` for a
fixed challenge bit `bit`: initialize the adversary state on `pk`, answer `Q security` adaptive
queries under `pk` and `bit`, and return the adversary's final guess. -/
noncomputable def lorDistinguisherOn (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ) (adversary : LoRAdversaryOf Msg) (bit : Bool) : Distinguisher :=
  fun security pk => do
    let st₀ ← adversary.start security pk
    let final ← lorRunOn valid encrypt adversary security pk bit (Q security) (st₀, [])
    adversary.guess security final.1 final.2

/-- The unrestricted `Q`-query left-or-right public-key distinguisher for a fixed challenge bit
`bit`. -/
noncomputable abbrev lorDistinguisher (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ) (adversary : LoRAdversaryOf Msg) (bit : Bool) : Distinguisher :=
  lorDistinguisherOn (fun _ _ _ _ => true) encrypt Q adversary bit

/-- The single uniform hidden-bit public-key distinguisher for `Q`-query left-or-right security
with admissibility predicate `valid`: sample a fair challenge bit `bit`, run `lorDistinguisherOn`
with `bit`, and return `guess ^^ bit`. -/
noncomputable def lorKeyDistinguisherOn (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ) (adversary : LoRAdversaryOf Msg) : Distinguisher :=
  fun security pk => do
    let bit ← ProbComp.uniform Bool
    let guess ← lorDistinguisherOn valid encrypt Q adversary bit security pk
    return guess ^^ bit

/-- The unrestricted single uniform hidden-bit public-key distinguisher for `Q`-query
left-or-right security. -/
noncomputable abbrev lorKeyDistinguisher (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ) (adversary : LoRAdversaryOf Msg) : Distinguisher :=
  lorKeyDistinguisherOn (fun _ _ _ _ => true) encrypt Q adversary

/-- The `Q`-query left-or-right chosen-plaintext experiment with admissibility predicate `valid`
and generated keys. -/
noncomputable def lorGameOn (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (bit : Bool) (security : ℕ) : ProbComp Bool := do
  let keys ← keyGen security
  lorDistinguisherOn valid encrypt Q adversary bit security keys.1

/-- The unrestricted `Q`-query left-or-right chosen-plaintext experiment with generated keys. -/
noncomputable abbrev lorGame (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (bit : Bool) (security : ℕ) : ProbComp Bool :=
  lorGameOn (fun _ _ _ _ => true) keyGen encrypt Q adversary bit security

/-- Adaptive `Q`-query left-or-right IND-CPA security over message encoding `encMsg` with
challenge-pair admissibility predicate `valid`, against every uniform strict PPT
`LoRAdversaryOf Msg`. -/
def LoRINDCPAOn (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n))
    (fun adversary n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n))
    (LoRAdversaryOf.IsPPT encMsg)

/-- Adaptive `Q`-query left-or-right IND-CPA security with every challenge pair admissible. For
fixed-length message types such as `Bool`, this is the textbook notion; for `List Bool` it is
stronger than the textbook equal-length notion, which `WordLoRINDCPA` states. -/
abbrev LoRINDCPAOf (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ) : Prop :=
  LoRINDCPAOn (fun _ _ _ _ => true) encMsg keyGen encrypt Q

/-- Adaptive `Q`-query left-or-right IND-CPA security for single-bit encryption (`Bool`). -/
abbrev LoRINDCPA (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)) (Q : ℕ → ℕ) : Prop :=
  LoRINDCPAOf encBool keyGen encrypt Q

/-- Adaptive `Q`-query left-or-right IND-CPA security for bit-word encryption (`List Bool`) under
Attack Game 11.2's equal-length rule ([BonehShoup2023], Section 11.3.2, Attack Game 11.2 and
Definition 11.4, p. 439; cf. Attack Game 11.1, Section 11.2, p. 436): challenge pairs with
`m₀.length ≠ m₁.length` are inadmissible. -/
abbrev WordLoRINDCPA (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)) (Q : ℕ → ℕ) : Prop :=
  LoRINDCPAOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits keyGen encrypt Q

/-- An honest key generator contributes precisely its public-key marginal to `lorGameOn`. -/
theorem eval_lorGameOn_eq_distinguishingGame (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (bit : Bool) (security : ℕ) :
    ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary bit security) =
      distinguishingGame ((ProbComp.eval (keyGen security)).map Prod.fst)
        (lorDistinguisherOn valid encrypt Q adversary bit security) := by
  simp [lorGameOn, distinguishingGame, Game.withSetup, PMF.bind_map, Function.comp_def]

/-- An honest key generator contributes precisely its public-key marginal to `lorGame`. -/
theorem eval_lorGame_eq_distinguishingGame (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (bit : Bool) (security : ℕ) :
    ProbComp.eval (lorGame keyGen encrypt Q adversary bit security) =
      distinguishingGame ((ProbComp.eval (keyGen security)).map Prod.fst)
        (lorDistinguisher encrypt Q adversary bit security) :=
  eval_lorGameOn_eq_distinguishingGame _ keyGen encrypt Q adversary bit security

/-- The hidden-bit distinguisher `lorKeyDistinguisherOn` averages the two `lorDistinguisherOn`
games, complementing the `true` experiment. -/
theorem distinguishingGame_lorKeyDistinguisherOn (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keys : PMF (List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (security : ℕ) :
    distinguishingGame keys (lorKeyDistinguisherOn valid encrypt Q adversary security) = (do
      let bit ← PMF.uniformOfFintype Bool
      (distinguishingGame keys (lorDistinguisherOn valid encrypt Q adversary bit security)).map
        (fun guess => guess ^^ bit)) := by
  unfold distinguishingGame Game.withSetup lorKeyDistinguisherOn
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind]
  exact PMF.bind_comm _ _ _

/-- The hidden-bit distinguisher `lorKeyDistinguisher` averages the two `lorDistinguisher` games,
complementing the `true` experiment. -/
theorem distinguishingGame_lorKeyDistinguisher (keys : PMF (List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (security : ℕ) :
    distinguishingGame keys (lorKeyDistinguisher encrypt Q adversary security) = (do
      let bit ← PMF.uniformOfFintype Bool
      (distinguishingGame keys (lorDistinguisher encrypt Q adversary bit security)).map
        (fun guess => guess ^^ bit)) :=
  distinguishingGame_lorKeyDistinguisherOn _ keys encrypt Q adversary security

/-- Acceptance of `lorKeyDistinguisherOn` is one half plus half the signed `Q`-query gap. -/
theorem probability_lorKeyDistinguisherOn (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keys : PMF (List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (security : ℕ) :
    (Game.succProbability
      (distinguishingGame keys (lorKeyDistinguisherOn valid encrypt Q adversary security)) : ℝ) =
      (1 + (Game.succProbability
          (distinguishingGame keys
            (lorDistinguisherOn valid encrypt Q adversary false security)) : ℝ) -
        Game.succProbability
          (distinguishingGame keys
            (lorDistinguisherOn valid encrypt Q adversary true security))) / 2 := by
  rw [distinguishingGame_lorKeyDistinguisherOn]
  exact Game.succProbability_uniform_bool_xor _

/-- Acceptance of `lorKeyDistinguisher` is one half plus half the signed `Q`-query gap. -/
theorem probability_lorKeyDistinguisher (keys : PMF (List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (security : ℕ) :
    (Game.succProbability
      (distinguishingGame keys (lorKeyDistinguisher encrypt Q adversary security)) : ℝ) =
      (1 + (Game.succProbability
          (distinguishingGame keys (lorDistinguisher encrypt Q adversary false security)) : ℝ) -
        Game.succProbability
          (distinguishingGame keys (lorDistinguisher encrypt Q adversary true security))) / 2 :=
  probability_lorKeyDistinguisherOn _ keys encrypt Q adversary security

/-- Replacing the public-key law `real` with `ideal` in the `Q`-query left-or-right experiment
with admissibility predicate `valid` costs at most twice the distinguishing advantage of
`lorKeyDistinguisherOn`, plus the `Q`-query advantage under `ideal`. -/
theorem advantage_lorDistinguisherOn_le (valid : ℕ → List Bool → Msg → Msg → Bool)
    (real ideal : PMF (List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (security : ℕ) :
    Game.advantage
      (distinguishingGame real (lorDistinguisherOn valid encrypt Q adversary false security))
      (distinguishingGame real (lorDistinguisherOn valid encrypt Q adversary true security)) ≤
        2 * Game.advantage
          (distinguishingGame real (lorKeyDistinguisherOn valid encrypt Q adversary security))
          (distinguishingGame ideal (lorKeyDistinguisherOn valid encrypt Q adversary security)) +
            Game.advantage
              (distinguishingGame ideal
                (lorDistinguisherOn valid encrypt Q adversary false security))
              (distinguishingGame ideal
                (lorDistinguisherOn valid encrypt Q adversary true security)) := by
  rw [distinguishingGame_lorKeyDistinguisherOn, distinguishingGame_lorKeyDistinguisherOn]
  exact Game.advantage_le_two_mul_uniform_bool_xor
    (fun bit => distinguishingGame real (lorDistinguisherOn valid encrypt Q adversary bit security))
    (fun bit =>
      distinguishingGame ideal (lorDistinguisherOn valid encrypt Q adversary bit security))

/-- Replacing the public-key law `real` with `ideal` in the unrestricted `Q`-query left-or-right
experiment costs at most twice the distinguishing advantage of `lorKeyDistinguisher`, plus the
`Q`-query advantage under `ideal`. -/
theorem advantage_lorDistinguisher_le (real ideal : PMF (List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (security : ℕ) :
    Game.advantage
      (distinguishingGame real (lorDistinguisher encrypt Q adversary false security))
      (distinguishingGame real (lorDistinguisher encrypt Q adversary true security)) ≤
        2 * Game.advantage
          (distinguishingGame real (lorKeyDistinguisher encrypt Q adversary security))
          (distinguishingGame ideal (lorKeyDistinguisher encrypt Q adversary security)) +
            Game.advantage
              (distinguishingGame ideal (lorDistinguisher encrypt Q adversary false security))
              (distinguishingGame ideal (lorDistinguisher encrypt Q adversary true security)) :=
  advantage_lorDistinguisherOn_le _ real ideal encrypt Q adversary security

/-- Parameterized uniform strict PPT certificate for the adaptive query loop `lorRunOn` with a
polynomial-time iteration count and initial loop state, under the hypotheses of
`isPPTOn_lorDistinguisherOn`. -/
theorem isPPTOn_lorRunOn {α : Type} {input : α ↪ List Bool}
    {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {adversary : LoRAdversaryOf Msg} {security : α → ℕ} {pk : α → List Bool}
    {bit : α → Bool} {count : α → ℕ} {initial : α → List Bool × List (List Bool)}
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hadversary : adversary.IsPPT encMsg)
    (hsecurity : ComputableInPolyTime security input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbit : ComputableInPolyTime bit input encBool)
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : ComputableInPolyTime initial input encLoRLoopState) :
    IsPPTOn input encLoRLoopState
      (fun a => lorRunOn valid encrypt adversary (security a) (pk a) (bit a)
        (count a) (initial a)) := by
  have := hadversary.query
  have hstep : IsPPTOn (encProd input encLoRLoopState) encLoRLoopState
      (fun p => lorStepOn valid encrypt adversary (security p.1) (pk p.1) (bit p.1) p.2) := by
    realize_ppt [lorStepOn, encLoRLoopState]
  obtain ⟨ks, cs, ds, hstLen⟩ := hadversary.state_growth
  obtain ⟨km, cm, dm, hmsgLen⟩ := hadversary.msg_length_le
  obtain ⟨ce, de, hencLen⟩ := hencrypt.length_le
  let K : ℕ := max ks km
  let ctBound (n pkLen stB prefB : ℕ) : ℕ :=
    ce * (2 * n + 2 * pkLen + cm * (n + stB + prefB + 2) ^ dm + 3) ^ de
  let stepStage (a : α) (p : ℕ × ℕ) : ℕ × ℕ :=
    (p.1 + cs * (security a + p.2 + 2) ^ ds,
     p.2 + (2 * ctBound (security a) (pk a).length p.1 p.2 + 1))
  let recStage (r : ℕ) (a : α) : ℕ × ℕ :=
    (stepStage a)^[r] ((initial a).1.length, (encList encBits (initial a).2).length)
  have hrecSucc (r : ℕ) (a : α) : recStage (r + 1) a = stepStage a (recStage r a) :=
    Function.iterate_succ_apply' _ _ _
  have hrecMono {r₁ r₂} (hle : r₁ ≤ r₂) (a : α) : (recStage r₁ a).2 ≤ (recStage r₂ a).2 :=
    Nat.le_induction le_rfl
      (fun _ _ ih => (hrecSucc _ _).symm ▸ ih.trans (Nat.le_add_right _ _)) r₂ hle
  have hrecPoly (r : ℕ) : PolyBounded (fun a => (input a).length) (fun a => (recStage r a).1) ∧
      PolyBounded (fun a => (input a).length) (fun a => (recStage r a).2) := by
    induction r with
    | zero =>
      dsimp only [recStage, Function.iterate_zero_apply]
      exact ⟨by growth_poly, by growth_poly⟩
    | succ r ih =>
      obtain ⟨_, _⟩ := ih
      simp only [hrecSucc, stepStage, ctBound]
      exact ⟨by growth_poly, by growth_poly⟩
  let stStep (a : α) : ℕ := cs * (security a + (recStage K a).2 + 2) ^ ds
  let stMax (a : α) : ℕ := (initial a).1.length + count a * stStep a
  let ctMax (a : α) : ℕ := ctBound (security a) (pk a).length (stMax a) (recStage K a).2
  let invariant (a : α) (i : ℕ) (s : List Bool × List (List Bool)) : Prop :=
    i ≤ s.2.length ∧
    (encList encBits (transcriptPrefix K s.2)).length ≤ (recStage (min i K) a).2 ∧
    (i ≤ K → s.1.length ≤ (recStage i a).1) ∧
    s.1.length ≤ (initial a).1.length + i * stStep a ∧
    (encList encBits s.2).length ≤ (encList encBits (initial a).2).length + i * (2 * ctMax a + 1)
  let size (a : α) : ℕ :=
    2 * stMax a + 1 + (encList encBits (initial a).2).length + count a * (2 * ctMax a + 1)
  have hsize : PolyBounded (fun a => (input a).length) size := by
    have _ := (hrecPoly K).2
    dsimp only [size, ctMax, ctBound, stMax, stStep]
    growth_poly
  refine (IsPPTOn.iterateWith_spec hcount hinitial hstep invariant ?_ ?_ hsize ?_).1
  · exact fun a => ⟨Nat.zero_le _, by
      simpa only [Nat.zero_min, recStage, Function.iterate_zero_apply] using
        length_encList_transcriptPrefix_le K (initial a).2,
      fun _ => le_rfl, by simp, by simp⟩
  · intro a i s hi ⟨hlen, hpref, hstK, hstBnd, htrBnd⟩ next hnext
    supp_cases hnext [lorStepOn, apply_ite ProbComp.eval] with
      ⟨choice, hchoice_supp, c, hc_supp, rfl⟩
    have hprefK_le : (encList encBits (transcriptPrefix K s.2)).length ≤ (recStage K a).2 :=
      hpref.trans (hrecMono (Nat.min_le_right i K) a)
    have hstGrow {p} (hp : (encList encBits (transcriptPrefix K s.2)).length ≤ p) :
        choice.state.length ≤ s.1.length + cs * (security a + p + 2) ^ ds := by
      have := (length_encList_transcriptPrefix_mono (le_max_left ks km) _).trans hp
      exact (hstLen _ _ _ _ hchoice_supp).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)) _)
    have hctOf {stB p} (hs : s.1.length ≤ stB)
        (hp : (encList encBits (transcriptPrefix K s.2)).length ≤ p) :
        c.length ≤ ctBound (security a) (pk a).length stB p := by
      rcases hc_supp with ⟨_, hc_supp⟩ | ⟨_, rfl⟩
      · have := (length_encList_transcriptPrefix_mono (le_max_right ks km) _).trans hp
        have hmsg : (encMessagePair encMsg choice.toMessagePair).length ≤
            cm * (security a + stB + p + 2) ^ dm :=
          (hmsgLen _ _ _ _ hchoice_supp).trans
            (Nat.mul_le_mul_left cm (Nat.pow_le_pow_left (by omega) dm))
        have hm : (encMsg (if bit a then choice.msg₁ else choice.msg₀)).length ≤
            (encMessagePair encMsg choice.toMessagePair).length := by
          cases bit a <;> enc_len [encMessagePair_apply, Bool.false_eq_true, ↓reduceIte]
        exact (hencLen (security a, pk a, _) c hc_supp).trans
          (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by enc_len [encKeyedInput]) de))
      · exact Nat.zero_le _
    have hct : c.length ≤ ctMax a :=
      hctOf (hstBnd.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _)) hprefK_le
    refine ⟨by simpa only [List.length_cons] using Nat.succ_le_succ hlen, ?_, ?_, ?_, ?_⟩
    · by_cases htrK : K ≤ s.2.length
      · rw [transcriptPrefix_cons_of_le htrK]
        exact hpref.trans (hrecMono (min_le_min_right K (Nat.le_succ i)) a)
      · have hiK := lt_of_le_of_lt hlen (Nat.lt_of_not_ge htrK)
        rw [Nat.min_eq_left hiK.le] at hpref
        have hct_i := hctOf (hstK hiK.le) hpref
        rw [transcriptPrefix_cons_of_lt (Nat.lt_of_not_ge htrK), Nat.min_eq_left hiK, hrecSucc]
        enc_len [stepStage]
    · intro hiK
      have := hstK (Nat.le_of_succ_le hiK)
      have := hstGrow (Nat.min_eq_left (Nat.le_of_succ_le hiK) ▸ hpref)
      enc_len [hrecSucc, stepStage]
    · have : choice.state.length ≤ s.1.length + stStep a := hstGrow hprefK_le
      have := Nat.add_one_mul i (stStep a)
      enc_len
    · have := Nat.add_one_mul i (2 * ctMax a + 1)
      enc_len
  · intro a i s hi ⟨_, _, _, hst, htr⟩
    have := Nat.mul_le_mul_right (stStep a) hi
    have := Nat.mul_le_mul_right (2 * ctMax a + 1) hi
    enc_len [encLoRLoopState, size, stMax]

/-- Parameterized uniform strict PPT certificate for `lorDistinguisherOn` when `valid` is
computable in polynomial time, encryption is strict PPT, `Q` is computable in polynomial time, and
the adversary satisfies `LoRAdversaryOf.IsPPT`. -/
theorem isPPTOn_lorDistinguisherOn {α : Type} {input : α ↪ List Bool}
    {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {Q : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    {security : α → ℕ} {pk : α → List Bool} {bit : α → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT encMsg)
    (hsecurity : ComputableInPolyTime security input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool
      (fun a => lorDistinguisherOn valid encrypt Q adversary (bit a) (security a) (pk a)) := by
  have := hadversary.start.on
  have := hadversary.guess
  have hrun := isPPTOn_lorRunOn hvalid hencrypt hadversary (input := encProd input encBits)
    (security := fun p => security p.1) (pk := fun p => pk p.1) (bit := fun p => bit p.1)
    (count := fun p => Q (security p.1)) (initial := fun p => (p.2, []))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [lorDistinguisherOn]

/-- Parameterized uniform strict PPT certificate for the unrestricted `lorDistinguisher`. -/
theorem isPPTOn_lorDistinguisher {α : Type} {input : α ↪ List Bool}
    {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {Q : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    {security : α → ℕ} {pk : α → List Bool} {bit : α → Bool}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT encMsg)
    (hsecurity : ComputableInPolyTime security input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool
      (fun a => lorDistinguisher encrypt Q adversary (bit a) (security a) (pk a)) :=
  isPPTOn_lorDistinguisherOn (const true) hencrypt hQ hadversary hsecurity hpk hbit

/-- `lorDistinguisherOn` is one uniform strict PPT distinguisher when `valid` is computable in
polynomial time, encryption is strict PPT, `Q` is computable in polynomial time, and the adversary
satisfies `LoRAdversaryOf.IsPPT`. -/
theorem isPPT_lorDistinguisherOn {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {Q : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT encMsg) (bit : Bool) :
    IsPPT encBool (lorDistinguisherOn valid encrypt Q adversary bit) :=
  isPPTOn_lorDistinguisherOn hvalid hencrypt hQ hadversary
    (fst encUnary encBits) (snd encUnary encBits) (const bit)

/-- `lorDistinguisher` is one uniform strict PPT distinguisher when encryption is strict PPT, `Q`
is computable in polynomial time, and the adversary satisfies `LoRAdversaryOf.IsPPT`. -/
theorem isPPT_lorDistinguisher {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {Q : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT encMsg) (bit : Bool) :
    IsPPT encBool (lorDistinguisher encrypt Q adversary bit) :=
  isPPT_lorDistinguisherOn (const true) hencrypt hQ hadversary bit

/-- The hidden-bit reduction `lorKeyDistinguisherOn` is one uniform strict PPT distinguisher when
`valid` is computable in polynomial time, encryption is strict PPT, `Q` is computable in polynomial
time, and the adversary satisfies `LoRAdversaryOf.IsPPT`. -/
theorem isPPT_lorKeyDistinguisherOn {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {Q : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT encMsg) :
    IsPPT encBool (lorKeyDistinguisherOn valid encrypt Q adversary) := by
  have hdist : IsPPTOn (encProd (encProd encUnary encBits) encBool) encBool
      (fun p => lorDistinguisherOn valid encrypt Q adversary p.2 p.1.1 p.1.2) :=
    isPPTOn_lorDistinguisherOn hvalid hencrypt hQ hadversary
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [lorKeyDistinguisherOn]

/-- The unrestricted hidden-bit reduction `lorKeyDistinguisher` is one uniform strict PPT
distinguisher when encryption is strict PPT, `Q` is computable in polynomial time, and the adversary
satisfies `LoRAdversaryOf.IsPPT`. -/
theorem isPPT_lorKeyDistinguisher {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {Q : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT encMsg) :
    IsPPT encBool (lorKeyDistinguisher encrypt Q adversary) :=
  isPPT_lorKeyDistinguisherOn (const true) hencrypt hQ hadversary

end Cslib.Crypto.Encryption
