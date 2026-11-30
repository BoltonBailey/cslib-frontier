/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import CslibFrontier.Crypto.Computational.Encryption.CCA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen

/-!
# Chosen-ciphertext security with associated data (1CCA-AD)

This module defines the single-challenge adaptive chosen-ciphertext security experiment with
associated data (**1CCA with associated data**, [Boneh and Shoup, Section 12.7, Definition 12.7,
printed pp. 501–502][BonehShoup2023]) over an arbitrary message space `Msg`, associated-data space
`AD`, and decryption output space `Out`, extending `Cslib.Crypto.Encryption.CCA2AdversaryOf`,
`cca2GameOn`, and `INDCCA2On` from `CslibFrontier.Crypto.Computational.Encryption.CCA`.

In Phase 1 (`choose`), the adversary makes adaptive decryption queries `(ct, ad)` (encoded as
`encPair encBits encBits (ct, ad)`) and outputs an `ADChoiceOut Msg AD` record holding the two
challenge messages `msg₀` and `msg₁`, challenge associated data `ad`, and saved state word `state`.
If `valid n pk msg₀ msg₁` holds, the challenger encrypts `if bit then msg₁ else msg₀` under `ad` to
obtain `ct`, and runs Phase 2 (`guess`) against `cca2ADPhase2Oracle`, which rejects the exact
challenge pair `(ct, encAD ad)` with `[]` (`encOption encOut none`) and decrypts every other query
`(ct', ad')`.

## Main definitions

* `Cslib.Crypto.Encryption.ADChoiceOut`, `Cslib.Crypto.Encryption.encADChoiceOut`: Phase 1 output
  record `(msg₀, msg₁, ad, state)` of an associated-data 1CCA adversary and its bit-string encoding.
* `Cslib.Crypto.Encryption.ADCCA2AdversaryOf`, `Cslib.Crypto.Encryption.ADCCA2Adversary`,
  `Cslib.Crypto.Encryption.WordADCCA2Adversary`: single-challenge adaptive chosen-ciphertext
  adversaries with associated data (`AD`), together with `Bool` and `List Bool` message
  specializations.
* `Cslib.Crypto.Encryption.ADCCA2AdversaryOf.IsPPT`,
  `Cslib.Crypto.Encryption.ADCCA2AdversaryOf.IsQueryBounded`: uniform strict oracle PPT
  admissibility and per-stage decryption-query bounds.
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.toADUnit`: embedding of an associated-data-free
  `CCA2AdversaryOf Msg` as an `ADCCA2AdversaryOf Msg Unit` with trivial associated data `()`.
* `Cslib.Crypto.Encryption.cca2ADPhase1Oracle`, `Cslib.Crypto.Encryption.cca2ADPhase2Oracle`,
  `Cslib.Crypto.Encryption.cca2ADGameOn`, `Cslib.Crypto.Encryption.cca2ADGame`: Phase 1 and Phase 2
  associated-data decryption oracles and the single-challenge 1CCA-AD experiment.
* `Cslib.Crypto.Encryption.INDCCA2ADOn`, `Cslib.Crypto.Encryption.INDCCA2ADOf`,
  `Cslib.Crypto.Encryption.INDCCA2AD`, `Cslib.Crypto.Encryption.WordINDCCA2AD`: single-challenge
  1CCA security predicates with associated data (Definition 12.7).

## Main results

* `Cslib.Crypto.Encryption.ADCCA2AdversaryOf.IsPPT.query_bounds`: polynomial Phase 1 query,
  Phase 2 query, and saved-state length bounds for strict oracle PPT 1CCA-AD adversaries.
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsPPT.toADUnit`,
  `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsQueryBounded.toADUnit`: `toADUnit` preserves strict
  oracle PPT admissibility and per-stage decryption-query bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.7 (Definition 12.7, printed pp. 501–502).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-- Phase 1 choice output of an `ADCCA2AdversaryOf Msg AD`: the two challenge messages `msg₀` and
`msg₁`, challenge associated data `ad`, and saved state word `state`. -/
structure ADChoiceOut (Msg AD : Type) where
  /-- First challenge message (`bit = false`). -/
  msg₀ : Msg
  /-- Second challenge message (`bit = true`). -/
  msg₁ : Msg
  /-- Associated data bound to the challenge ciphertext. -/
  ad : AD
  /-- State word passed from Phase 1 (`choose`) to Phase 2 (`guess`). -/
  state : List Bool
  deriving DecidableEq, Repr

/-- Bit-string encoding of `ADChoiceOut Msg AD` as the left-grouped tuple
`(((msg₀, msg₁), ad), state)`: the message pair `(msg₀, msg₁)` (`msg₀` framed), framed and paired
with `ad`, then framed and followed by `state`. -/
@[expose] def encADChoiceOut {Msg AD : Type} (encMsg : Msg ↪ List Bool)
    (encAD : AD ↪ List Bool) : ADChoiceOut Msg AD ↪ List Bool :=
  encOfEquiv
    { toFun c := (((c.msg₀, c.msg₁), c.ad), c.state)
      invFun | (((msg₀, msg₁), ad), state) => ⟨msg₀, msg₁, ad, state⟩
      left_inv | ⟨_, _, _, _⟩ => rfl
      right_inv | (((_, _), _), _) => rfl }
    (encPair (encPair (encPair encMsg encMsg) encAD) encBits)

@[simp]
theorem encADChoiceOut_apply {Msg AD : Type} (encMsg : Msg ↪ List Bool)
    (encAD : AD ↪ List Bool) (c : ADChoiceOut Msg AD) :
    encADChoiceOut encMsg encAD c =
      encPair (encPair (encPair encMsg encMsg) encAD) encBits
        (((c.msg₀, c.msg₁), c.ad), c.state) := rfl

section ADChoiceOutFields

variable {Msg AD γ : Type} {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
  {encIn : γ ↪ List Bool} {g : γ → ADChoiceOut Msg AD}

private theorem encADChoiceOut_fields_polyTime :
    ComputableInPolyTime (fun c : ADChoiceOut Msg AD => (((c.msg₀, c.msg₁), c.ad), c.state))
      (encADChoiceOut encMsg encAD)
      (encPair (encPair (encPair encMsg encMsg) encAD) encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[scoped fun_prop]
theorem encADChoiceOut_msg₀_polyTime
    (h : ComputableInPolyTime g encIn (encADChoiceOut encMsg encAD)) :
    ComputableInPolyTime (fun a => (g a).msg₀) encIn encMsg :=
  encADChoiceOut_fields_polyTime.fst'.fst'.fst'.comp h

@[scoped fun_prop]
theorem encADChoiceOut_msg₁_polyTime
    (h : ComputableInPolyTime g encIn (encADChoiceOut encMsg encAD)) :
    ComputableInPolyTime (fun a => (g a).msg₁) encIn encMsg :=
  encADChoiceOut_fields_polyTime.fst'.fst'.snd'.comp h

@[scoped fun_prop]
theorem encADChoiceOut_ad_polyTime
    (h : ComputableInPolyTime g encIn (encADChoiceOut encMsg encAD)) :
    ComputableInPolyTime (fun a => (g a).ad) encIn encAD :=
  encADChoiceOut_fields_polyTime.fst'.snd'.comp h

@[scoped fun_prop]
theorem encADChoiceOut_state_polyTime
    (h : ComputableInPolyTime g encIn (encADChoiceOut encMsg encAD)) :
    ComputableInPolyTime (fun a => (g a).state) encIn encBits :=
  encADChoiceOut_fields_polyTime.snd'.comp h

@[scoped fun_prop]
theorem encADChoiceOut_mk_polyTime {m₀ m₁ : γ → Msg} {ad : γ → AD} {st : γ → List Bool}
    (hm₀ : ComputableInPolyTime m₀ encIn encMsg)
    (hm₁ : ComputableInPolyTime m₁ encIn encMsg)
    (had : ComputableInPolyTime ad encIn encAD)
    (hst : ComputableInPolyTime st encIn encBits) :
    ComputableInPolyTime (fun a => ADChoiceOut.mk (m₀ a) (m₁ a) (ad a) (st a))
      encIn (encADChoiceOut encMsg encAD) :=
  ComputableInPolyTime.of_enc_eq (((hm₀.prod hm₁).prod had).prod hst) fun _ => rfl

end ADChoiceOutFields

/-- A single-challenge adaptive chosen-ciphertext adversary with associated data
(1CCA with associated data, [BonehShoup2023], Section 12.7, Definition 12.7, printed
pp. 501–502) over message space `Msg` and associated-data space `AD`.
Both stages have access to the single-channel decryption oracle (`Operation = Unit`), where each
decryption query is a framed pair `encPair encBits encBits (ct, ad)`. -/
structure ADCCA2AdversaryOf (Msg AD : Type) where
  /-- Phase 1: given the unary security parameter `n` and encoded public key `pk`, make decryption
  queries, choose two challenge messages `msg₀` and `msg₁` together with challenge associated data
  `ad : AD`, and save a state word `state`. -/
  choose : ℕ → List Bool → WordOracleComp Unit (ADChoiceOut Msg AD)
  /-- Phase 2: given `n`, the saved state word, and the challenge ciphertext `ct`, make decryption
  queries (where querying `(ct, encAD ad)` is rejected) and output a guess bit. -/
  guess : ℕ → List Bool → List Bool → WordOracleComp Unit Bool

/-- Uniform strict oracle PPT admissibility of both stages of an `ADCCA2AdversaryOf Msg AD` with
respect to message encoding `encMsg` and associated-data encoding `encAD`. -/
structure ADCCA2AdversaryOf.IsPPT {Msg AD : Type} (encMsg : Msg ↪ List Bool)
    (encAD : AD ↪ List Bool) (adversary : ADCCA2AdversaryOf Msg AD) : Prop where
  /-- Phase 1 message and associated-data selection is uniform strict oracle PPT on `(n, pk)`. -/
  choose : IsOraclePPT (Operation := Unit) (encADChoiceOut encMsg encAD) adversary.choose
  /-- Phase 2 guessing is uniform strict oracle PPT on `(n, state, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) encGuessInput encBool
    (fun ⟨n, state, ct⟩ => adversary.guess n state ct)

/-- Per-stage decryption-query bound `(Q₁ n, Q₂ n)` for an `ADCCA2AdversaryOf Msg AD`. -/
@[expose] def ADCCA2AdversaryOf.IsQueryBounded {Msg AD : Type}
    (adversary : ADCCA2AdversaryOf Msg AD) (Q₁ Q₂ : ℕ → ℕ) : Prop :=
  (∀ n pk, (adversary.choose n pk).IsQueryBounded (Q₁ n)) ∧
  (∀ n state ct, (adversary.guess n state ct).IsQueryBounded (Q₂ n))

/-- Every strict oracle PPT `ADCCA2AdversaryOf Msg AD` has polynomial bounds on its Phase 1
queries and saved-state length in terms of `(n, pk.length)`, and on its Phase 2 queries in terms
of `(n, state.length, ct.length)` for every state word `state`. -/
theorem ADCCA2AdversaryOf.IsPPT.query_bounds {Msg AD : Type} {encMsg : Msg ↪ List Bool}
    {encAD : AD ↪ List Bool} {adversary : ADCCA2AdversaryOf Msg AD}
    (hA : adversary.IsPPT encMsg encAD) :
    ∃ c₁ d₁ c₂ d₂ cs ds : ℕ,
      (∀ n pk, (adversary.choose n pk).IsQueryBounded (c₁ * (n + pk.length + 2) ^ d₁)) ∧
      (∀ n state ct,
        (adversary.guess n state ct).IsQueryBounded
          (c₂ * (n + state.length + ct.length + 2) ^ d₂)) ∧
      (∀ n pk (State : Type)
        (oracle : Unit × List Bool → StateT State PMF (List Bool)) s s' choice,
        (choice, s') ∈ (ProbOracleComp.runWith oracle (adversary.choose n pk) s).support →
        choice.state.length ≤ cs * (n + pk.length + 2) ^ ds) := by
  obtain ⟨c₁, d₁, hchoose⟩ := hA.choose.query_bounds
  obtain ⟨c₂, d₂, hguess⟩ := hA.guess.query_bounds
  obtain ⟨cs, ds, hlen⟩ := hA.choose.on.length_le
  refine ⟨c₁, d₁, c₂ * 4 ^ d₂, d₂, cs * 2 ^ ds, ds, fun n pk => (hchoose n pk).1,
    fun n state ct => ?_, fun n pk State oracle s s' choice hmem => ?_⟩
  · have hsize : (encGuessInput (n, state, ct)).length + 1 ≤
        4 * (n + state.length + ct.length + 2) := by
      enc_len
    have hpoly := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hsize d₂)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at hpoly
    exact (hguess (n, state, ct)).1.mono hpoly
  · have hbound := hlen (n, pk) State oracle s s' choice hmem
    have hstate : choice.state.length ≤ (encADChoiceOut encMsg encAD choice).length := by
      simp only [encADChoiceOut_apply]
      enc_len
    have hsize : (encPair encUnary encBits (n, pk)).length + 1 ≤
        2 * (n + pk.length + 2) := by
      enc_len
    have hpoly := Nat.mul_le_mul_left cs (Nat.pow_le_pow_left hsize ds)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at hpoly
    exact (hstate.trans hbound).trans hpoly

/-- Single-bit 1CCA adversary with associated data `AD` (`Msg = Bool`). -/
abbrev ADCCA2Adversary (AD : Type) : Type := ADCCA2AdversaryOf Bool AD

/-- Native uniform strict oracle PPT admissibility for a bit 1CCA adversary with associated data. -/
abbrev ADCCA2Adversary.IsPPT {AD : Type} (encAD : AD ↪ List Bool)
    (adversary : ADCCA2Adversary AD) : Prop :=
  ADCCA2AdversaryOf.IsPPT encBool encAD adversary

/-- Bit-string 1CCA adversary with associated data `AD` (`Msg = List Bool`). -/
abbrev WordADCCA2Adversary (AD : Type) : Type := ADCCA2AdversaryOf (List Bool) AD

/-- Native uniform strict oracle PPT admissibility for a bit-string 1CCA adversary with associated
data. -/
abbrev WordADCCA2Adversary.IsPPT {AD : Type} (encAD : AD ↪ List Bool)
    (adversary : WordADCCA2Adversary AD) : Prop :=
  ADCCA2AdversaryOf.IsPPT encBits encAD adversary

/-- Embed an associated-data-free `CCA2AdversaryOf Msg` as an `ADCCA2AdversaryOf Msg Unit` with
trivial associated data `() : Unit`. -/
@[expose] def CCA2AdversaryOf.toADUnit {Msg : Type} (adversary : CCA2AdversaryOf Msg) :
    ADCCA2AdversaryOf Msg Unit where
  choose n pk :=
    (fun p => ⟨ChoiceOut.msg₀ p, ChoiceOut.msg₁ p, (), ChoiceOut.state p⟩) <$>
      adversary.choose n pk
  guess := adversary.guess

/-- `CCA2AdversaryOf.toADUnit` preserves uniform strict oracle PPT admissibility. -/
theorem CCA2AdversaryOf.IsPPT.toADUnit {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : CCA2AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    adversary.toADUnit.IsPPT encMsg (encFinEnum Unit) where
  choose := (hA.choose.on.map (encADChoiceOut_mk_polyTime
    (ComputableInPolyTime.fst (encPair encMsg encMsg) encBits).fst'
    (ComputableInPolyTime.fst (encPair encMsg encMsg) encBits).snd'
    (.const ())
    (ComputableInPolyTime.snd (encPair encMsg encMsg) encBits))).isOraclePPT
  guess := hA.guess

/-- `CCA2AdversaryOf.toADUnit` preserves per-stage decryption-query bounds. -/
theorem CCA2AdversaryOf.IsQueryBounded.toADUnit {Msg : Type} {adversary : CCA2AdversaryOf Msg}
    {Q₁ Q₂ : ℕ → ℕ} (hQ : adversary.IsQueryBounded Q₁ Q₂) :
    adversary.toADUnit.IsQueryBounded Q₁ Q₂ :=
  ⟨fun n pk => by
    simp only [CCA2AdversaryOf.toADUnit, ProbOracleComp.IsQueryBounded,
      OracleComp.isCostBounded_map_iff]
    exact hQ.1 n pk,
   hQ.2⟩

/-- Phase 1 decryption oracle with associated data ([BonehShoup2023], Section 12.7,
Definition 12.7, printed pp. 501–502): unpack `request.2` into ciphertext `undelimit request.2` and
associated data `dropDelimited request.2`, and reply with
`encOption encOut (decrypt n sk (undelimit request.2) (dropDelimited request.2))`. -/
@[expose] def cca2ADPhase1Oracle {Out : Type} (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (n : ℕ) (sk : List Bool) (request : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun s => pure (encOption encOut (decrypt n sk (undelimit request.2) (dropDelimited request.2)), s)

/-- Phase 2 decryption oracle with associated data ([BonehShoup2023], Section 12.7,
Definition 12.7, printed pp. 501–502): unpack `request.2` into `(undelimit request.2,
dropDelimited request.2)`, reject the challenge pair `(ct, ad)` with `[]` (`encOption encOut none`),
and answer all other queries with
`encOption encOut (decrypt n sk (undelimit request.2) (dropDelimited request.2))`. -/
@[expose] def cca2ADPhase2Oracle {Out : Type} (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (n : ℕ) (sk ct ad : List Bool) (request : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun s =>
    if (undelimit request.2 == ct) && (dropDelimited request.2 == ad) then
      pure ([], s)
    else
      pure (encOption encOut (decrypt n sk (undelimit request.2) (dropDelimited request.2)), s)

/-- Single-challenge 1CCA experiment with associated data ([BonehShoup2023], Section 12.7,
Definition 12.7, printed pp. 501–502) and challenge-pair admissibility predicate
`valid : ℕ → List Bool → Msg → Msg → Bool`: sample `(pk, sk) ← keyGen n`, run Phase 1 (`choose`)
against `cca2ADPhase1Oracle`, check `valid n pk choice.msg₀ choice.msg₁`, encrypt
`if bit then choice.msg₁ else choice.msg₀` with associated data `choice.ad` to obtain `ct`, and run
Phase 2 (`guess`) against `cca2ADPhase2Oracle` rejecting `(ct, encAD choice.ad)`. -/
@[expose] noncomputable def cca2ADGameOn {Msg AD Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encAD : AD ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let (choice, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2ADPhase1Oracle encOut decrypt n keys.2))
    (adversary.choose n keys.1)).run ()
  if valid n keys.1 choice.msg₀ choice.msg₁ then
    let ct ← encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀) choice.ad
    let (guessBit, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2ADPhase2Oracle encOut decrypt n keys.2 ct (encAD choice.ad)))
      (adversary.guess n choice.state ct)).run ()
    return guessBit
  else
    return false

/-- Unconditional single-challenge 1CCA experiment with associated data
(`valid := fun _ _ _ _ => true`). -/
noncomputable abbrev cca2ADGame {Msg AD Out : Type}
    (encAD : AD ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n : ℕ) : ProbComp Bool :=
  cca2ADGameOn (fun _ _ _ _ => true) encAD encOut keyGen encrypt decrypt adversary bit n

/-- Single-challenge 1CCA security with associated data ([BonehShoup2023], Section 12.7,
Definition 12.7, printed pp. 501–502) with respect to challenge-pair admissibility predicate
`valid`, message encoding `encMsg`, associated-data encoding `encAD`, and decryption output
encoding `encOut`. -/
@[expose] def INDCCA2ADOn {Msg AD Out : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (encAD : AD ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out) : Prop :=
  Game.Indistinguishable
    (fun adversary n =>
      ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt adversary false n))
    (fun adversary n =>
      ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt adversary true n))
    (ADCCA2AdversaryOf.IsPPT encMsg encAD)

/-- Single-challenge 1CCA security with associated data over a fixed-length message space `Msg`
(`valid := fun _ _ _ _ => true`). -/
abbrev INDCCA2ADOf {Msg AD Out : Type} (encMsg : Msg ↪ List Bool) (encAD : AD ↪ List Bool)
    (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out) : Prop :=
  INDCCA2ADOn (fun _ _ _ _ => true) encMsg encAD encOut keyGen encrypt decrypt

/-- Single-challenge 1CCA security with associated data for bit encryption (`Msg = Bool`,
`Out = Bool`). -/
abbrev INDCCA2AD {AD : Type} (encAD : AD ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Bool) : Prop :=
  INDCCA2ADOf encBool encAD encBool keyGen encrypt decrypt

/-- Single-challenge 1CCA security with associated data for bit-string encryption
(`Msg = List Bool`, `Out = List Bool`) under Attack Game 12.1's equal-length challenge rule
`m₀.length == m₁.length`. -/
abbrev WordINDCCA2AD {AD : Type} (encAD : AD ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option (List Bool)) : Prop :=
  INDCCA2ADOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encAD encBits keyGen encrypt decrypt

end Cslib.Crypto.Encryption
