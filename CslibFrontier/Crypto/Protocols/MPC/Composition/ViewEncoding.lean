/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Protocols.MPC.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Word encodings of the views of composed protocols

This module provides word encodings of the parts of a party's view that protocol composition
(`Schedule.compose`, `Schedule.ComposedCoins`) builds, for use in the `ProtocolFamily.Encoding` of
a composed protocol, together with their structural laws and family-indexed uniform strict-PPT
certificates for composed coin samplers over a caller parameter encoding `encIn : γ ↪ List Bool`.

* **Plain view words.** `PlainViewWords` packages a party's encoded input, coin, and received
  message words, encoded by `encPlainViewWords`.
* **Received messages.** `Schedule.MessageEncodings sc` holds an embedding into words of the
  message type of each round of a schedule without oracle rounds, as the schedule of a protocol in
  the plain model is; `Schedule.OuterMessageEncodings sc` holds the point-to-point message
  encodings of an outer schedule that may contain oracle rounds. `Schedule.MessageEncodings.append`,
  `Schedule.MessageEncodings.embed`, and `Schedule.MessageEncodings.compose` build them along `++`,
  `Round.embed`, and `Schedule.compose`. `Schedule.receivedWords` lists the words of the messages
  addressed to a party, in the order of the rounds.
* **Composed coins.** `Schedule.subCoinsWords` lists the words of a party's coins for the
  subprotocol calls along an outer schedule, `Schedule.encComposedCoins` is the word of its
  `Schedule.ComposedCoins`, and `encUnitComposedCoins` encodes composed coins whose subprotocol
  coins are `Unit`.

The first property is injectivity: the words determine the received messages
(`Schedule.receivedWords_injective`) and the coins for the subprotocol calls
(`Schedule.subCoinsWords_injective`), which makes `Schedule.encComposedCoins` an embedding.
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Encoding.lean` and
`CslibFrontier/Crypto/Protocols/MPC/GMW/ProbDDH.lean` use them for plain-model protocols.

The received words follow the operations of `Schedule.compose`: along `sc₁ ++ sc₂` they are
the words along `sc₁` followed by the words along `sc₂` (`Schedule.receivedWords_append`), and
along a schedule lifted by `Round.embed parties` the party `parties s` receives the words of slot
`s` (`Schedule.receivedWords_embed`, `Schedule.receivedWords_pushRestrict`) and a party outside the
embedding receives none (`Schedule.receivedWords_embed_of_forall_ne`). Parameterized composed coin
samplers (`Composition.sampleSubCoins` along a fixed outer schedule `sc₁`, `Protocol.compose`, and
`Protocol.randomizedWrapper` with unary-computable coin width `coins : γ → ℕ`) preserve uniform
strict-PPT sampling on any caller parameter encoding `encIn : γ ↪ List Bool`
(`isPPTOn_sampleSubCoins`, `isPPTOn_sampleCoins_compose`,
`isPPTOn_sampleCoins_randomizedWrapper`). Specializing `encIn = encUnit` (and
`hcoins = ComputableInPolyTime.const coins`) certifies only single-instance constant-clock
fair-coin (finite-support dyadic) sampleability for one fixed `Protocol` (excluding non-dyadic
laws such as `ProbComp.uniform (ZMod 3)`, suitable for `.preprocess (.const ())` when `P`, `Sub`,
`sc₁`, and `coins` are independent of the security parameter), not uniformity or polynomial time in
`m`, `sc₁.length`, `coins`, or a `ProtocolFamily` parameter.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.PlainViewWords`,
  `Cslib.Crypto.Protocols.MPC.encPlainViewWords`: the words of a plain-model party view and their
  encoding.
* `Cslib.Crypto.Protocols.MPC.Schedule.MessageEncodings`,
  `Cslib.Crypto.Protocols.MPC.Schedule.OuterMessageEncodings`,
  `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords`: word encodings of messages along plain and
  oracle-hybrid schedules, and the words received by a party.
* `Cslib.Crypto.Protocols.MPC.Schedule.subCoinsWords`,
  `Cslib.Crypto.Protocols.MPC.Schedule.encComposedCoins`,
  `Cslib.Crypto.Protocols.MPC.Schedule.unitSubCoins`,
  `Cslib.Crypto.Protocols.MPC.encUnitComposedCoins`,
  `Cslib.Crypto.Protocols.MPC.encRoundMessageReceived`: encodings of composed coins and
  point-to-point round receipts.

## Main results

* `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_injective`,
  `Cslib.Crypto.Protocols.MPC.Schedule.subCoinsWords_injective`: the words determine the values.
* `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_append`,
  `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_embed`,
  `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_pushRestrict`,
  `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_embed_of_forall_ne`: the received words along
  `++` and `Round.embed`.
* `Cslib.Crypto.Protocols.MPC.Schedule.subsingleton_unitSubCoins`: unit subcoins form a
  subsingleton.
* `Cslib.Crypto.Protocols.MPC.isPPTOn_sampleSubCoins`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_sampleCoins_compose`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_sampleCoins_randomizedWrapper`: family-indexed composed coin
  samplers are uniform strict PPT on `encIn : γ ↪ List Bool` when their component encoded coin
  samplers (and unary `coins : γ → ℕ` for `randomizedWrapper`) are.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Turing.MultiTapeTM

variable {m : ℕ} {spec : MultiOracleSpec}

/-! ### Words of a plain-model party view -/

/-- The words of a party's view in a plain-model composed protocol: its encoded input word, the
word of its coins, and the words of the messages it receives, in round order. -/
structure PlainViewWords where
  /-- The party's encoded input word. -/
  input : List Bool
  /-- The word of the party's coins. -/
  coins : List Bool
  /-- The words of the messages that the party receives, in round order. -/
  received : List (List Bool)

/-- Encoding of `PlainViewWords`: `input` and `coins` framed, then the list of received message
words. -/
enc_structure encPlainViewWords : PlainViewWords where
  input : encBits, coins : encBits, received : (encList encBits)

/-! ### Words of the messages received along a schedule without oracle rounds -/

/-- Word encodings of the messages of a schedule without oracle rounds: an embedding into words of
the message type of each round, in the order of the rounds. A schedule with an oracle round has
none. -/
@[expose, reducible] def Schedule.MessageEncodings : Schedule m spec → Type
  | [] => Unit
  | .message _ _ Msg :: rest => (Msg ↪ List Bool) × Schedule.MessageEncodings rest
  | .oracle _ _ :: _ => Empty

/-- The word encodings of the messages of `sc₁ ++ sc₂`: those of `sc₁`, then those of `sc₂`. -/
@[expose] def Schedule.MessageEncodings.append {sc₂ : Schedule m spec} :
    (sc₁ : Schedule m spec) → sc₁.MessageEncodings → sc₂.MessageEncodings →
      Schedule.MessageEncodings (sc₁ ++ sc₂)
  | [], _, e₂ => e₂
  | .message _ _ _ :: rest, e, e₂ => (e.1, Schedule.MessageEncodings.append rest e.2 e₂)
  | .oracle _ _ :: _, e, _ => Empty.elim e

/-- The word encodings of the messages of a schedule lifted along a party embedding: the message
types are those of the schedule. -/
@[expose] def Schedule.MessageEncodings.embed {k : ℕ} (parties : Fin k ↪ Fin m) :
    (sc : Schedule k spec) → sc.MessageEncodings →
      Schedule.MessageEncodings (sc.map (Round.embed parties))
  | [], _ => ()
  | .message _ _ _ :: rest, e => (e.1, Schedule.MessageEncodings.embed parties rest e.2)
  | .oracle _ _ :: _, e => Empty.elim e

/-- Word encodings of the point-to-point message rounds of an outer schedule `sc` that may contain
oracle rounds: an embedding into words for each `.message` round, in round order. -/
@[expose, reducible] def Schedule.OuterMessageEncodings : Schedule m spec → Type
  | [] => Unit
  | .message _ _ Msg :: rest => (Msg ↪ List Bool) × Schedule.OuterMessageEncodings rest
  | .oracle _ _ :: rest => Schedule.OuterMessageEncodings rest

/-- The outer message encodings of `sc₁ ++ sc₂`: those of `sc₁`, then those of `sc₂`. -/
@[expose] def Schedule.OuterMessageEncodings.append {sc₂ : Schedule m spec} :
    (sc₁ : Schedule m spec) → sc₁.OuterMessageEncodings → sc₂.OuterMessageEncodings →
      (sc₁ ++ sc₂).OuterMessageEncodings
  | [], _, e₂ => e₂
  | .message _ _ _ :: rest, (em, er), e₂ => (em, append rest er e₂)
  | .oracle _ _ :: rest, er, e₂ => append rest er e₂

/-- The outer message encodings of a schedule lifted along a party embedding. -/
@[expose] def Schedule.OuterMessageEncodings.embed {k : ℕ} (parties : Fin k ↪ Fin m) :
    (sc : Schedule k spec) → sc.OuterMessageEncodings →
      Schedule.OuterMessageEncodings (sc.map (Round.embed parties))
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, embed parties rest er)
  | .oracle _ _ :: rest, er => embed parties rest er

/-- Combine outer message encodings `e₁` with inner outer-message encodings `e₂` along
`Schedule.compose sc₂ sc₁`. -/
@[expose] def Schedule.OuterMessageEncodings.compose {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (e₂ : (op : spec₁.Op) → (sc₂ op).OuterMessageEncodings) :
    (sc₁ : Schedule m spec₁) → sc₁.OuterMessageEncodings →
      (Schedule.compose sc₂ sc₁).OuterMessageEncodings
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, compose e₂ rest er)
  | .oracle op parties :: rest, er =>
    append _ (embed parties (sc₂ op) (e₂ op)) (compose e₂ rest er)

/-- Canonical (empty) `OuterMessageEncodings` for a schedule of `k` replicated oracle rounds. -/
@[expose] def Schedule.OuterMessageEncodings.ofReplicateOracle
    (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m) :
    (k : ℕ) → Schedule.OuterMessageEncodings (List.replicate k (Round.oracle op parties))
  | 0 => ()
  | k + 1 => ofReplicateOracle op parties k

/-- Combine outer point-to-point message encodings `e₁` with plain-model inner message encodings
`e₂` along `Schedule.compose sc₂ sc₁`. -/
@[expose] def Schedule.MessageEncodings.compose {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (e₂ : (op : spec₁.Op) → (sc₂ op).MessageEncodings) :
    (sc₁ : Schedule m spec₁) → sc₁.OuterMessageEncodings →
      (Schedule.compose sc₂ sc₁).MessageEncodings
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, Schedule.MessageEncodings.compose e₂ rest er)
  | .oracle op parties :: rest, er =>
    Schedule.MessageEncodings.append _
      (Schedule.MessageEncodings.embed parties (sc₂ op) (e₂ op))
      (Schedule.MessageEncodings.compose e₂ rest er)

/-- Encoding of a party's received record for a point-to-point message round. -/
@[expose] def encRoundMessageReceived {s r : Fin m} {Msg : Type} (em : Msg ↪ List Bool)
    (i : Fin m) : (Round.message (spec := spec) s r Msg).Received i ↪ List Bool where
  toFun recv := if h : i = r then em (recv h) else []
  inj' f g h := by
    by_cases hi : i = r
    · simp only [dite_eq_left hi] at h
      exact Round.received_message_ext fun _ => em.injective h
    · exact Round.received_message_eq_of_ne hi f g

/-- The words of the messages that party `i` receives along a schedule without oracle rounds, in
the order of the rounds: the word of each message addressed to `i`, and nothing for a round
addressed to another party. -/
@[expose] def Schedule.receivedWords {i : Fin m} :
    (sc : Schedule m spec) → sc.MessageEncodings → sc.Received i → List (List Bool)
  | [], _, _ => []
  | .message _ receiver _ :: rest, e, r =>
    if h : i = receiver then e.1 (r.1 h) :: Schedule.receivedWords rest e.2 r.2
    else Schedule.receivedWords rest e.2 r.2
  | .oracle _ _ :: _, e, _ => Empty.elim e

/-- The words of the received messages determine them. -/
theorem Schedule.receivedWords_injective {i : Fin m} :
    (sc : Schedule m spec) → (e : sc.MessageEncodings) →
      Function.Injective (Schedule.receivedWords (i := i) sc e)
  | [], _ => fun _ _ _ => rfl
  | .message _ receiver _ :: rest, e => by
    intro r r' h
    by_cases hi : i = receiver
    · simp only [Schedule.receivedWords, dite_eq_left hi, List.cons.injEq] at h
      exact Prod.ext (Round.received_message_ext fun _ => e.1.injective h.1)
        (Schedule.receivedWords_injective rest e.2 h.2)
    · simp only [Schedule.receivedWords, dite_eq_right hi] at h
      exact Prod.ext (Round.received_message_eq_of_ne hi _ _)
        (Schedule.receivedWords_injective rest e.2 h)
  | .oracle _ _ :: _, e => Empty.elim e

/-- **The words received along `sc₁ ++ sc₂`** are the words received along `sc₁` followed by the
words received along `sc₂`: a run adds one word at the end for each message it delivers. -/
theorem Schedule.receivedWords_append {i : Fin m} {sc₂ : Schedule m spec} :
    (sc₁ : Schedule m spec) → (e₁ : sc₁.MessageEncodings) → (e₂ : sc₂.MessageEncodings) →
      (r₁ : sc₁.Received i) → (r₂ : sc₂.Received i) →
      Schedule.receivedWords (sc₁ ++ sc₂) (Schedule.MessageEncodings.append sc₁ e₁ e₂)
          (Schedule.Received.append r₁ r₂) =
        Schedule.receivedWords sc₁ e₁ r₁ ++ Schedule.receivedWords sc₂ e₂ r₂
  | [], _, _, _, _ => rfl
  | .message _ receiver _ :: rest, e₁, e₂, r₁, r₂ => by
    have ih := Schedule.receivedWords_append (i := i) rest e₁.2 e₂ r₁.2 r₂
    by_cases hi : i = receiver <;>
      simp [Schedule.receivedWords, Schedule.MessageEncodings.append, Schedule.Received.append,
        hi, ih]
  | .oracle _ _ :: _, e₁, _, _, _ => Empty.elim e₁

/-- **Lifting a schedule along a party embedding keeps the received words**: in
`sc.map (Round.embed parties)`, party `parties s` receives the words that slot `s` receives along
`sc`. -/
theorem Schedule.receivedWords_embed {k : ℕ} (parties : Fin k ↪ Fin m) (s : Fin k) :
    (sc : Schedule k spec) → (e : sc.MessageEncodings) → (recv : (t : Fin k) → sc.Received t) →
      Schedule.receivedWords (i := parties s) (sc.map (Round.embed parties))
          (Schedule.MessageEncodings.embed parties sc e)
          (Composition.pushScheduleReceived parties sc recv (parties s)) =
        Schedule.receivedWords sc e (recv s)
  | [], _, _ => rfl
  | .message _ receiver _ :: rest, e, recv => by
    have ih := Schedule.receivedWords_embed parties s rest e.2 fun t => (recv t).2
    by_cases hs : s = receiver
    · subst hs
      refine (dite_eq_left rfl).trans ?_
      simp only [Schedule.receivedWords, dite_true]
      exact congrArg (_ :: ·) ih
    · exact (dite_eq_right fun h => hs (parties.injective h)).trans
        (ih.trans (by simp only [Schedule.receivedWords, dite_eq_right hs]))
  | .oracle _ _ :: _, e, _ => Empty.elim e

/-- In the restricted push of a transcript along `parties : Fin k ↪ Fin m`, a coalition member
`i : I` matching slot `s` (`parties s = i.val`) receives the words of slot `s`. -/
theorem Schedule.receivedWords_pushRestrict {k : ℕ} (parties : Fin k ↪ Fin m)
    (I : Finset (Fin m)) (i : I) (s : Fin k) (hs : parties s = i.val)
    (sc : Schedule k spec) (e : sc.MessageEncodings)
    (recv : (t : Composition.subCoalition parties I) → sc.Received t.val) :
    Schedule.receivedWords (i := i.val) (sc.map (Round.embed parties))
        (Schedule.MessageEncodings.embed parties sc e)
        (Composition.pushScheduleReceivedRestrict parties I sc recv i) =
      Schedule.receivedWords sc e
        (recv ⟨s, Composition.mem_subCoalition.2 (hs.symm ▸ i.property)⟩) := by
  have hi : parties s ∈ I := hs.symm ▸ i.property
  obtain rfl : i = ⟨parties s, hi⟩ := Subtype.ext hs.symm
  induction sc with
  | nil => rfl
  | cons r rest ih =>
    cases r with
    | message _ receiver _ =>
      have htail := ih e.2 fun t => (recv t).2
      by_cases hsr : s = receiver
      · subst hsr
        refine (dite_eq_left rfl).trans ?_
        simp only [Schedule.receivedWords, dite_true]
        exact congrArg (_ :: ·) htail
      · exact (dite_eq_right fun h => hsr (parties.injective h)).trans
          (htail.trans (by simp only [Schedule.receivedWords, dite_eq_right hsr]))
    | oracle _ _ => exact Empty.elim e

/-- A party that fills no slot of a party embedding receives no word along a lifted schedule. -/
theorem Schedule.receivedWords_embed_of_forall_ne {k : ℕ} (parties : Fin k ↪ Fin m) {i : Fin m}
    (hi : ∀ s, parties s ≠ i) :
    (sc : Schedule k spec) → (e : sc.MessageEncodings) →
      (r : Schedule.Received (sc.map (Round.embed parties)) i) →
      Schedule.receivedWords (sc.map (Round.embed parties))
        (Schedule.MessageEncodings.embed parties sc e) r = []
  | [], _, _ => rfl
  | .message _ receiver _ :: rest, e, r =>
    (dite_eq_right fun h => hi receiver h.symm).trans
      (Schedule.receivedWords_embed_of_forall_ne parties hi rest e.2 r.2)
  | .oracle _ _ :: _, e, _ => Empty.elim e

/-! ### Words of the coins of a composed protocol -/

/-- Equal lists `filterMap f l ++ t` for functions that are defined exactly on `p` have equal
values on `p` and equal tails. -/
private theorem filterMap_dite_append_inj {α β : Type} {p : α → Prop} [DecidablePred p]
    {f g : (a : α) → p a → β} {t t' : List β} :
    (l : List α) →
      l.filterMap (fun a => if ha : p a then some (f a ha) else none) ++ t =
        l.filterMap (fun a => if ha : p a then some (g a ha) else none) ++ t' →
      (∀ a ∈ l, ∀ ha : p a, f a ha = g a ha) ∧ t = t'
  | [], h => ⟨fun _ ha => absurd ha List.not_mem_nil, h⟩
  | a :: l, h => by
    by_cases ha : p a
    · simp only [List.filterMap_cons, dite_eq_left ha, List.cons_append, List.cons.injEq] at h
      obtain ⟨ih, ht⟩ := filterMap_dite_append_inj l h.2
      exact ⟨List.forall_mem_cons.mpr ⟨fun _ => h.1, ih⟩, ht⟩
    · simp only [List.filterMap_cons, dite_eq_right ha] at h
      obtain ⟨ih, ht⟩ := filterMap_dite_append_inj l h
      exact ⟨List.forall_mem_cons.mpr ⟨fun ha' => absurd ha' ha, ih⟩, ht⟩

section ComposedCoinsWords

variable {spec₁ : MultiOracleSpec} {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}

/-- The words of the coins that party `i` holds for the subprotocol calls along `sc₁`, in the order
of the oracle rounds: for each call, the word of the coins of each slot that party `i` fills, and
nothing for a call in which it takes no part. -/
@[expose] def Schedule.subCoinsWords
    (e : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool) {i : Fin m} :
    (sc₁ : Schedule m spec₁) → Schedule.SubCoins Coins₂ sc₁ i → List (List Bool)
  | [], _ => []
  | .message _ _ _ :: rest, c => Schedule.subCoinsWords e rest c
  | .oracle op parties :: rest, c =>
    (List.finRange (spec₁.arity op)).filterMap
        (fun s => if h : parties s = i then some (e op s (c.1 s h)) else none) ++
      Schedule.subCoinsWords e rest c.2

/-- The words of the coins for the subprotocol calls determine them. -/
theorem Schedule.subCoinsWords_injective
    (e : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool) {i : Fin m} :
    (sc₁ : Schedule m spec₁) → Function.Injective (Schedule.subCoinsWords e (i := i) sc₁)
  | [] => fun _ _ _ => rfl
  | .message _ _ _ :: rest => Schedule.subCoinsWords_injective e rest
  | .oracle op parties :: rest => by
    intro c c' h
    obtain ⟨hs, ht⟩ := filterMap_dite_append_inj (p := fun s => parties s = i)
      (f := fun s h => e op s (c.1 s h)) (g := fun s h => e op s (c'.1 s h)) _ h
    exact Prod.ext
      (funext fun s => funext fun h => (e op s).injective (hs s (List.mem_finRange s) h))
      (Schedule.subCoinsWords_injective e rest ht)

/-- The word of party `i`'s coins in a composed protocol (`Schedule.ComposedCoins`): the word `e₁`
of its outer coins, framed, then the list (`encList encBits`) of the words of its coins for the
subprotocol calls (`Schedule.subCoinsWords e₂`), one word for each call in which it takes part. -/
@[expose] def Schedule.encComposedCoins {Coins₁ : Fin m → Type} {sc₁ : Schedule m spec₁}
    {i : Fin m} (e₁ : Coins₁ i ↪ List Bool)
    (e₂ : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool) :
    Schedule.ComposedCoins Coins₂ Coins₁ sc₁ i ↪ List Bool where
  toFun c := encProd encBits (encList encBits) (e₁ c.1, Schedule.subCoinsWords e₂ sc₁ c.2)
  inj' c c' h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp ((encProd encBits (encList encBits)).injective h)
    exact Prod.ext (e₁.injective h₁) (Schedule.subCoinsWords_injective e₂ sc₁ h₂)

/-- Canonical value of the subsingleton subcoin type `Schedule.SubCoins (fun _ _ => Unit) sc i`. -/
@[expose] def Schedule.unitSubCoins :
    (sc : Schedule m spec) → (i : Fin m) → Schedule.SubCoins (fun _ _ => Unit) sc i
  | [], _ => ()
  | .message _ _ _ :: rest, i => Schedule.unitSubCoins rest i
  | .oracle _ _ :: rest, i => (fun _ _ => (), Schedule.unitSubCoins rest i)

/-- Every `Schedule.SubCoins (fun _ _ => Unit) sc i` type is a subsingleton. -/
theorem Schedule.subsingleton_unitSubCoins :
    (sc : Schedule m spec) → (i : Fin m) →
      Subsingleton (Schedule.SubCoins (fun _ _ => Unit) sc i)
  | [], _ => inferInstance
  | .message _ _ _ :: rest, i => Schedule.subsingleton_unitSubCoins rest i
  | .oracle _ _ :: rest, i =>
    letI := Schedule.subsingleton_unitSubCoins rest i
    ⟨fun ⟨_, a₂⟩ ⟨_, b₂⟩ =>
      Prod.ext (funext fun _ => funext fun _ => rfl) (Subsingleton.elim a₂ b₂)⟩

/-- Encoding of `Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀ i` by projecting to the outer
coins `Coins₀ i` (the unit subcoins are a subsingleton). -/
@[expose] def encUnitComposedCoins {sc₀ : Schedule m spec} {Coins₀ : Fin m → Type}
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (i : Fin m) :
    Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀ i ↪ List Bool where
  toFun c := encCoins₀ i c.1
  inj' c c' h := by
    have := Schedule.subsingleton_unitSubCoins sc₀ i
    exact Prod.ext ((encCoins₀ i).injective h) (Subsingleton.elim c.2 c'.2)

end ComposedCoinsWords

/-! ### Family-indexed strict-PPT certificates for composed coin samplers -/

section ComposedCoinsPPT

variable {spec₁ : MultiOracleSpec} {γ : Type} {encIn : γ ↪ List Bool}

/-- Sampling subprotocol coins for a `γ`-indexed family `Sub` along a fixed outer schedule `sc₁`
and writing them via `Schedule.subCoinsWords` is uniform strict PPT on `encIn : γ ↪ List Bool`
when each subprotocol slot's encoded coin sampler is uniform strict PPT on `encIn`.

Specializing `encIn = encUnit` certifies only single-instance constant-clock fair-coin
(finite-support dyadic) sampleability for one fixed `Sub` and `sc₁` (excluding non-dyadic laws such
as `ProbComp.uniform (ZMod 3)`), not uniformity or polynomial time in `m` or `sc₁.length`. -/
theorem isPPTOn_sampleSubCoins
    {Coins₂ : γ → (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {spec₂ : γ → MultiOracleSpec}
    {sc₂ : (a : γ) → (op : spec₁.Op) → Schedule (spec₁.arity op) (spec₂ a)}
    (Sub : (a : γ) → (op : spec₁.Op) →
      Protocol (spec₁.arity op) (spec₂ a) (sc₂ a op) (spec₁.Query op) (Coins₂ a op)
        (spec₁.Answer op))
    (enc₂ : (a : γ) → (op : spec₁.Op) → (s : Fin (spec₁.arity op)) →
      Coins₂ a op s ↪ List Bool)
    (hSub : ∀ op s, IsPPTOn encIn encBits fun a => enc₂ a op s <$> (Sub a op).sampleCoins s)
    (sc₁ : Schedule m spec₁) (i : Fin m) :
    IsPPTOn encIn (encList encBits)
      (fun a =>
        Schedule.subCoinsWords (enc₂ a) sc₁ <$> Composition.sampleSubCoins (Sub a) sc₁ i) := by
  induction sc₁ with
  | nil =>
    exact (ComputableInPolyTime.const []).isPPTOn.congr fun _ => by
      simp [Composition.sampleSubCoins, Schedule.subCoinsWords, pmf_norm]
  | cons r rest ih =>
    cases r with
    | message _ _ _ => exact ih
    | oracle op parties =>
      let slotWord (a : γ) (s : Fin (spec₁.arity op)) : ProbComp (List Bool) :=
        if parties s = i then enc₂ a op s <$> (Sub a op).sampleCoins s else pure []
      have hslotPi : IsPPTOn encIn (encDPi fun _ : Fin (spec₁.arity op) => encBits)
          (fun a => OracleComp.pi (slotWord a)) := IsPPTOn.dpi fun s => by
        by_cases h : parties s = i
        · simpa only [slotWord, ite_eq_left h] using hSub op s
        · simpa only [slotWord, ite_eq_right h] using (ComputableInPolyTime.const []).isPPTOn
      have hfm (L : List (Fin (spec₁.arity op))) :
          ComputableInPolyTime (fun w : Fin (spec₁.arity op) → List Bool =>
            L.filterMap fun s => if parties s = i then some (w s) else none)
            (encDPi fun _ : Fin (spec₁.arity op) => encBits) (encList encBits) := by
        induction L with
        | nil => exact .const []
        | cons s L ihL =>
          by_cases h : parties s = i
          · simp only [List.filterMap_cons, ite_eq_left h]
            have _ := ComputableInPolyTime.dpi_apply (fun _ : Fin (spec₁.arity op) => encBits) s
            realize_ppt
          · simpa only [List.filterMap_cons, ite_eq_right h] using ihL
      have _ := hslotPi.map (hfm (List.finRange (spec₁.arity op)))
      have hprog : IsPPTOn encIn (encList encBits) (fun a => do
          let head ← (fun w => (List.finRange (spec₁.arity op)).filterMap
            fun s => if parties s = i then some (w s) else none) <$> OracleComp.pi (slotWord a)
          let tail ← Schedule.subCoinsWords (enc₂ a) rest <$>
            Composition.sampleSubCoins (Sub a) rest i
          pure (head ++ tail)) := by realize_ppt
      refine hprog.congr fun a => ?_
      have hpi : ProbComp.eval (OracleComp.pi (slotWord a)) =
          (ProbComp.eval (Composition.sampleSlotCoins parties (Sub a op).sampleCoins i)).map
            (fun c s => if h : parties s = i then enc₂ a op s (c s h) else []) :=
        (ProbComp.eval_pi_congr fun s => by
          by_cases h : parties s = i <;> simp [slotWord, h, pmf_norm]).trans
          (ProbComp.eval_pi_map _ fun s (cs : (parties s = i) → Coins₂ a op s) =>
            if h : parties s = i then enc₂ a op s (cs h) else [])
      have hfilter (c : (s : Fin (spec₁.arity op)) → (parties s = i) → Coins₂ a op s) :
          ((List.finRange (spec₁.arity op)).filterMap fun s =>
            if parties s = i then some (if h : parties s = i then enc₂ a op s (c s h) else [])
            else none) =
          (List.finRange (spec₁.arity op)).filterMap fun s =>
            if h : parties s = i then some (enc₂ a op s (c s h)) else none :=
        congrArg (List.filterMap · _) <| funext fun s => by by_cases h : parties s = i <;> simp [h]
      simp [Composition.sampleSubCoins, Schedule.subCoinsWords, pmf_norm, hpi, hfilter]

/-- The encoded coin sampler of `(P a).compose (Sub a)` along a fixed outer schedule `sc₁` is
uniform strict PPT on `encIn : γ ↪ List Bool` under `Schedule.encComposedCoins` when the encoded
coin samplers of `P` and `Sub` are uniform strict PPT on `encIn`.

Specializing `encIn = encUnit` (via `isPPTOn_iff_encoded`) certifies only single-instance
constant-clock fair-coin (finite-support dyadic) sampleability for one fixed `P`, `Sub`, and `sc₁`
(suitable for `.preprocess (.const ())` when independent of the security parameter), not uniformity
or polynomial time in `m`, `sc₁.length`, or a `ProtocolFamily` parameter. -/
theorem isPPTOn_sampleCoins_compose
    {Coins₂ : γ → (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {spec₂ : γ → MultiOracleSpec}
    {sc₁ : Schedule m spec₁}
    {sc₂ : (a : γ) → (op : spec₁.Op) → Schedule (spec₁.arity op) (spec₂ a)}
    {In Coins₁ Out : γ → Fin m → Type}
    (P : (a : γ) → Protocol m spec₁ sc₁ (In a) (Coins₁ a) (Out a))
    (Sub : (a : γ) → (op : spec₁.Op) →
      Protocol (spec₁.arity op) (spec₂ a) (sc₂ a op) (spec₁.Query op) (Coins₂ a op)
        (spec₁.Answer op))
    (enc₁ : (a : γ) → (i : Fin m) → Coins₁ a i ↪ List Bool)
    (enc₂ : (a : γ) → (op : spec₁.Op) → (s : Fin (spec₁.arity op)) →
      Coins₂ a op s ↪ List Bool)
    (hP : ∀ i, IsPPTOn encIn encBits fun a => enc₁ a i <$> (P a).sampleCoins i)
    (hSub : ∀ op s, IsPPTOn encIn encBits fun a => enc₂ a op s <$> (Sub a op).sampleCoins s)
    (i : Fin m) :
    IsPPTOn encIn encBits
      (fun a =>
        Schedule.encComposedCoins (enc₁ a i) (enc₂ a) <$>
          ((P a).compose (Sub a)).sampleCoins i) := by
  have _ := hP i
  have _ := isPPTOn_sampleSubCoins Sub enc₂ hSub sc₁ i
  have hprog : IsPPTOn encIn encBits (fun a => do
      let c₁ ← enc₁ a i <$> (P a).sampleCoins i
      let c₂ ← Schedule.subCoinsWords (enc₂ a) sc₁ <$> Composition.sampleSubCoins (Sub a) sc₁ i
      pure (encProd encBits (encList encBits) (c₁, c₂))) := by
    realize_ppt
  exact hprog.congr fun a => by
    simp [Protocol.compose, Schedule.encComposedCoins, pmf_norm]

/-- The encoded coin sampler of `(P a).randomizedWrapper (coins a)` is uniform strict PPT on
`encIn : γ ↪ List Bool` under `encProd (encBitString (coins a)) (encCoins a i)` when the coin
width `coins : γ → ℕ` is polynomial-time computable in unary (`encUnary`) and `P`'s encoded coin
sampler is uniform strict PPT on `encIn`.

Specializing `encIn = encUnit` and `hcoins = ComputableInPolyTime.const c` certifies only
single-instance constant-clock fair-coin sampleability for one fixed width `c`, not polynomial
time in `c`. -/
theorem isPPTOn_sampleCoins_randomizedWrapper
    {spec : γ → MultiOracleSpec} {sc : (a : γ) → Schedule m (spec a)}
    {In Coins Out : γ → Fin m → Type}
    {coins : γ → ℕ} (hcoins : ComputableInPolyTime coins encIn encUnary)
    (P : (a : γ) → Protocol m (spec a) (sc a) (fun i => In a i × BitString (coins a))
      (Coins a) (Out a))
    (encCoins : (a : γ) → (i : Fin m) → Coins a i ↪ List Bool)
    (hP : ∀ i, IsPPTOn encIn encBits fun a => encCoins a i <$> (P a).sampleCoins i)
    (i : Fin m) :
    IsPPTOn encIn encBits
      (fun a =>
        encProd (encBitString (coins a)) (encCoins a i) <$>
          ((P a).randomizedWrapper (coins a)).sampleCoins i) := by
  have _ := hcoins.uniformBitString
  have _ := hP i
  have hprog : IsPPTOn encIn encBits (fun a => do
      let r ← encBitString (coins a) <$> ProbComp.uniform (BitString (coins a))
      let c ← encCoins a i <$> (P a).sampleCoins i
      pure (encProd encBits encBits (r, c))) := by
    realize_ppt
  exact hprog.congr fun a => by
    simp [Protocol.randomizedWrapper, encProd_apply, pmf_norm]

end ComposedCoinsPPT

end Cslib.Crypto.Protocols.MPC
