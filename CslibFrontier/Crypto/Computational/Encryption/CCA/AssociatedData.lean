/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Chosen-ciphertext security with associated data (1CCA-AD)

This module defines the single-challenge adaptive chosen-ciphertext security experiment with
associated data (**1CCA with associated data**, [Boneh and Shoup, Section 12.7, Definition 12.7,
printed pp. 501–502][BonehShoup2023]) over an arbitrary message space `Msg`, associated-data space
`AD`, and decryption output space `Out`, extending `Cslib.Crypto.Encryption.CCA2AdversaryOf`,
`cca2GameOn`, and `INDCCA2On` from `CslibFrontier.Crypto.Computational.Encryption.CCA`.

In Phase 1 (`choose`), the adversary makes adaptive decryption queries `(ct, ad)` (encoded as
`encProd encBits encBits (ct, ad)`) and outputs an `ADChoiceOut Msg AD` record holding the two
challenge messages `msg₀` and `msg₁`, challenge associated data `ad`, and saved state word `state`.
If `valid n pk msg₀ msg₁` holds, the challenger encrypts `if bit then msg₁ else msg₀` under `ad` to
obtain `ct`, and runs Phase 2 (`guess`) against `cca2ADPhase2Oracle`, which rejects the exact
challenge pair `(ct, encAD ad)` with `[]` (`encSilentOption encOut none`) and decrypts every other
query `(ct', ad')`.

The module also relates the notion to its neighbours. Unrestricted 1CCA-AD security implies the
notion under every polynomial-time admissibility predicate (`INDCCA2ADOf.indcca2ADOn`). 1CCA-AD
security implies ordinary 1CCA security of the scheme obtained by fixing the associated data
(`INDCCA2ADOn.indcca2On`). In the other direction the associated data must be bound to the
ciphertext: a correct scheme that ignores its associated data is never 1CCA-AD secure, because the
adversary may ask for the decryption of the challenge ciphertext under different associated data
(`not_indcca2ADOn_ignoreAD`).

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
* `Cslib.Crypto.Encryption.ADCCA2AdversaryOf.restrict`: the adversary that plays
  `cca2ADGameOn valid` inside the unrestricted `cca2ADGame`.
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.toADFramed`: the adversary that plays the ordinary 1CCA
  game inside the 1CCA-AD game at fixed associated data `ad₀`, by pairing each of its decryption
  queries with `ad₀`.
* `Cslib.Crypto.Encryption.adIgnoreAdversary`: the one-query adversary that asks for the decryption
  of the challenge ciphertext under different associated data.

## Main results

* `Cslib.Crypto.Encryption.ADCCA2AdversaryOf.IsPPT.query_bounds`: polynomial Phase 1 query,
  Phase 2 query, and saved-state length bounds for strict oracle PPT 1CCA-AD adversaries.
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsPPT.toADUnit`,
  `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsQueryBounded.toADUnit`: `toADUnit` preserves strict
  oracle PPT admissibility and per-stage decryption-query bounds.
* `Cslib.Crypto.Encryption.eval_cca2ADGame_restrict`,
  `Cslib.Crypto.Encryption.ADCCA2AdversaryOf.IsPPT.restrict`,
  `Cslib.Crypto.Encryption.INDCCA2ADOf.indcca2ADOn`: unrestricted 1CCA-AD security implies 1CCA-AD
  security under every polynomial-time admissibility predicate.
* `Cslib.Crypto.Encryption.eval_cca2ADGameOn_toADFramed`,
  `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsPPT.toADFramed`,
  `Cslib.Crypto.Encryption.INDCCA2ADOn.indcca2On`: a 1CCA-AD secure scheme agreeing in
  ciphertext law and decryption at fixed associated data `ad₀` on honest keys is 1CCA secure.
* `Cslib.Crypto.Encryption.isPPT_adIgnoreAdversary`,
  `Cslib.Crypto.Encryption.isQueryBounded_adIgnoreAdversary`,
  `Cslib.Crypto.Encryption.eval_cca2ADGameOn_adIgnoreAdversary`,
  `Cslib.Crypto.Encryption.advantage_cca2ADGameOn_ignoreAD_eq_one`,
  `Cslib.Crypto.Encryption.not_indcca2ADOn_ignoreAD`: a correct scheme that ignores its associated
  data loses the 1CCA-AD game with advantage `1`.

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
    (encProd (encProd (encProd encMsg encMsg) encAD) encBits)

@[simp]
theorem encADChoiceOut_apply {Msg AD : Type} (encMsg : Msg ↪ List Bool)
    (encAD : AD ↪ List Bool) (c : ADChoiceOut Msg AD) :
    encADChoiceOut encMsg encAD c =
      encProd (encProd (encProd encMsg encMsg) encAD) encBits
        (((c.msg₀, c.msg₁), c.ad), c.state) := rfl

section ADChoiceOutFields

variable {Msg AD γ : Type} {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
  {encIn : γ ↪ List Bool} {g : γ → ADChoiceOut Msg AD}

private theorem encADChoiceOut_fields_polyTime :
    ComputableInPolyTime (fun c : ADChoiceOut Msg AD => (((c.msg₀, c.msg₁), c.ad), c.state))
      (encADChoiceOut encMsg encAD)
      (encProd (encProd (encProd encMsg encMsg) encAD) encBits) :=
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
decryption query is a framed pair `encProd encBits encBits (ct, ad)`. -/
structure ADCCA2AdversaryOf (Msg AD : Type) where
  /-- Phase 1: given the unary security parameter `n` and encoded public key `pk`, make decryption
  queries, choose two challenge messages `msg₀` and `msg₁` together with challenge associated data
  `ad : AD`, and save a state word `state`. -/
  choose : ℕ → List Bool → FunctionOracleComp Unit (ADChoiceOut Msg AD)
  /-- Phase 2: given `n`, the saved state word, and the challenge ciphertext `ct`, make decryption
  queries (where querying `(ct, encAD ad)` is rejected) and output a guess bit. -/
  guess : ℕ → List Bool → List Bool → FunctionOracleComp Unit Bool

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
  · refine (hguess (n, state, ct)).1.mono ?_
    rw [Nat.mul_assoc, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) _)
  · rw [Nat.mul_assoc, ← Nat.mul_pow]
    exact le_trans (by enc_len [encADChoiceOut_apply])
      ((hlen (n, pk) State oracle s s' choice hmem).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) _)))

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
    (fun p => ⟨p.msg₀, p.msg₁, (), p.state⟩) <$>
      adversary.choose n pk
  guess := adversary.guess

/-- `CCA2AdversaryOf.toADUnit` preserves uniform strict oracle PPT admissibility. -/
theorem CCA2AdversaryOf.IsPPT.toADUnit {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : CCA2AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    adversary.toADUnit.IsPPT encMsg (encFinEnum Unit) where
  choose := (hA.choose.on.map (by realize_ppt)).isOraclePPT
  guess := hA.guess

/-- `CCA2AdversaryOf.toADUnit` preserves per-stage decryption-query bounds. -/
theorem CCA2AdversaryOf.IsQueryBounded.toADUnit {Msg : Type} {adversary : CCA2AdversaryOf Msg}
    {Q₁ Q₂ : ℕ → ℕ} (hQ : adversary.IsQueryBounded Q₁ Q₂) :
    adversary.toADUnit.IsQueryBounded Q₁ Q₂ :=
  ⟨fun n pk => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hQ.1 n pk), hQ.2⟩

/-- Phase 1 decryption oracle with associated data ([BonehShoup2023], Section 12.7,
Definition 12.7, printed pp. 501–502): unpack `request.2` into ciphertext `undelimit request.2` and
associated data `dropDelimited request.2`, and reply with
`encSilentOption encOut (decrypt n sk (undelimit request.2) (dropDelimited request.2))`. -/
@[expose] def cca2ADPhase1Oracle {Out : Type} (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (n : ℕ) (sk : List Bool) (request : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun s => pure (encSilentOption encOut (decrypt n sk (undelimit request.2)
    (dropDelimited request.2)), s)

/-- Phase 2 decryption oracle with associated data ([BonehShoup2023], Section 12.7,
Definition 12.7, printed pp. 501–502): unpack `request.2` into `(undelimit request.2,
dropDelimited request.2)`, reject the challenge pair `(ct, ad)` with `[]` (`encSilentOption encOut
none`), and answer all other queries with `encSilentOption encOut (decrypt n sk (undelimit
request.2) (dropDelimited request.2))`. -/
@[expose] def cca2ADPhase2Oracle {Out : Type} (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (n : ℕ) (sk ct ad : List Bool) (request : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun s =>
    if (undelimit request.2 == ct) && (dropDelimited request.2 == ad) then
      pure ([], s)
    else
      pure
        (encSilentOption encOut (decrypt n sk (undelimit request.2) (dropDelimited request.2)), s)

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

/-- Single-challenge 1CCA security with associated data ([BonehShoup2023], Section 12.7,
Definition 12.7, printed pp. 501–502) setting `valid := fun _ _ _ _ => true` with an arbitrary
message encoding `encMsg : Msg ↪ List Bool`. Fixed-length messages are an intended
instantiation rather than enforced by `INDCCA2ADOf` itself (unlike `WordINDCCA2AD`, which
enforces the equal-length rule `m₀.length == m₁.length` from Attack Game 12.1). -/
abbrev INDCCA2ADOf {Msg AD Out : Type} (encMsg : Msg ↪ List Bool) (encAD : AD ↪ List Bool)
    (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out) : Prop :=
  INDCCA2ADOn (fun _ _ _ _ => true) encMsg encAD encOut keyGen encrypt decrypt

/-- Single-challenge 1CCA security with associated data ([BonehShoup2023], Section 12.7,
Definition 12.7, printed pp. 501–502) for bit encryption (`Msg = Bool`, `Out = Bool`). -/
abbrev INDCCA2AD {AD : Type} (encAD : AD ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Bool) : Prop :=
  INDCCA2ADOf encBool encAD encBool keyGen encrypt decrypt

/-- Single-challenge 1CCA security with associated data ([BonehShoup2023], Section 12.7,
Definition 12.7, printed pp. 501–502) for bit-string encryption (`Msg = List Bool`,
`Out = List Bool`) under Attack Game 12.1's equal-length challenge rule
`m₀.length == m₁.length`. -/
abbrev WordINDCCA2AD {AD : Type} (encAD : AD ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option (List Bool)) : Prop :=
  INDCCA2ADOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encAD encBits keyGen encrypt decrypt

/-! ### Restriction to an admissibility predicate -/

/-- The adversary that plays `cca2ADGameOn valid` inside the unrestricted `cca2ADGame`. Its
`choose` runs `adversary.choose n pk` and puts the bit `valid n pk msg₀ msg₁` in front of the saved
state; its `guess` returns `false` when that bit is `false` and otherwise runs `adversary.guess` on
the rest of the state. The challenge messages and associated data are passed on unchanged. -/
def ADCCA2AdversaryOf.restrict {Msg AD : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) : ADCCA2AdversaryOf Msg AD where
  choose n pk := do
    let choice ← adversary.choose n pk
    return ⟨choice.msg₀, choice.msg₁, choice.ad,
      valid n pk choice.msg₀ choice.msg₁ :: choice.state⟩
  guess n state ct :=
    if state.headD false then adversary.guess n state.tail ct else pure false

/-- Restricting a uniform strict oracle PPT 1CCA-AD adversary by a polynomial-time predicate
`valid` preserves strict oracle PPT admissibility. -/
theorem ADCCA2AdversaryOf.IsPPT.restrict {Msg AD : Type} {encMsg : Msg ↪ List Bool}
    {encAD : AD ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    {adversary : ADCCA2AdversaryOf Msg AD} (hA : adversary.IsPPT encMsg encAD) :
    (adversary.restrict valid).IsPPT encMsg encAD where
  choose := by realize_ppt [ADCCA2AdversaryOf.restrict]
  guess := by realize_ppt [ADCCA2AdversaryOf.restrict]

/-- Running the unrestricted `cca2ADGame` on `adversary.restrict valid` has the exact same law as
running `cca2ADGameOn valid` on `adversary`. -/
theorem eval_cca2ADGame_restrict {Msg AD Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encAD : AD ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → List Bool → Option Out)
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n : ℕ) :
    ProbComp.eval
        (cca2ADGame encAD encOut keyGen encrypt decrypt (adversary.restrict valid) bit n) =
      ProbComp.eval
        (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt adversary bit n) := by
  simp only [cca2ADGame, cca2ADGameOn, ADCCA2AdversaryOf.restrict, ↓reduceIte, runWith_norm,
    pmf_norm]
  congr 1 with keys : 1
  congr 1 with choiceOut : 1
  cases valid n keys.1 choiceOut.1.msg₀ choiceOut.1.msg₁ <;>
    simp [runWith_norm, pmf_norm, PMF.map]

/-- Unrestricted 1CCA-AD security implies 1CCA-AD security under every polynomial-time
admissibility predicate. -/
theorem INDCCA2ADOf.indcca2ADOn {Msg AD Out : Type} {encMsg : Msg ↪ List Bool}
    {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → List Bool → Option Out}
    (h : INDCCA2ADOf encMsg encAD encOut keyGen encrypt decrypt)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool) :
    INDCCA2ADOn valid encMsg encAD encOut keyGen encrypt decrypt := fun adversary hadversary => by
  simpa only [eval_cca2ADGame_restrict] using
    h (adversary.restrict valid) (hadversary.restrict hvalid)

/-! ### From 1CCA-AD security to 1CCA security at fixed associated data -/

/-- Wrap every function-oracle query `req.2` of `program` as
`encProd encBits encBits (req.2, encAD ad₀)`. -/
private noncomputable def frameADProgram {α AD : Type} (encAD : AD ↪ List Bool) (ad₀ : AD)
    (program : FunctionOracleComp Unit α) : FunctionOracleComp Unit α :=
  ProbOracleComp.simulate
    (fun req => ProbOracleComp.query ((), encProd encBits encBits (req.2, encAD ad₀))) program

/-- The adversary that plays the ordinary 1CCA game inside the 1CCA-AD game at fixed associated
data `ad₀ : AD`. It runs `adversary`, chooses `ad₀` as the challenge associated data, and sends each
decryption query `req` of `adversary` as the pair `encProd encBits encBits (req, encAD ad₀)`. -/
noncomputable def CCA2AdversaryOf.toADFramed {Msg AD : Type}
    (encAD : AD ↪ List Bool) (ad₀ : AD) (adversary : CCA2AdversaryOf Msg) :
    ADCCA2AdversaryOf Msg AD where
  choose n pk :=
    frameADProgram encAD ad₀
      ((fun p => ⟨p.msg₀, p.msg₁, ad₀, p.state⟩) <$>
        adversary.choose n pk)
  guess n state ct :=
    frameADProgram encAD ad₀ (adversary.guess n state ct)

private theorem isOraclePPTOn_frameADProgram {γ α AD : Type} {input : γ ↪ List Bool}
    {output : α ↪ List Bool} (encAD : AD ↪ List Bool) (ad₀ : AD)
    {program : γ → FunctionOracleComp Unit α} (hprog : IsOraclePPTOn input output program) :
    IsOraclePPTOn input output (fun a => frameADProgram encAD ad₀ (program a)) := by
  simpa [frameADProgram] using hprog.simulate_guardedQueries (operationEncoding := encUnit)
    (valid := fun _ => true) (encode := fun p => ((), encProd encBits encBits (p.2.2, encAD ad₀)))
    (.const true) (by realize_ppt)

/-- `CCA2AdversaryOf.toADFramed` preserves uniform strict oracle PPT admissibility with no
reply-length hypothesis. -/
theorem CCA2AdversaryOf.IsPPT.toADFramed {Msg AD : Type} {encMsg : Msg ↪ List Bool}
    {encAD : AD ↪ List Bool} {ad₀ : AD} {adversary : CCA2AdversaryOf Msg}
    (hA : adversary.IsPPT encMsg) :
    (adversary.toADFramed encAD ad₀).IsPPT encMsg encAD where
  choose := (isOraclePPTOn_frameADProgram encAD ad₀ (by realize_ppt)).isOraclePPT
  guess := isOraclePPTOn_frameADProgram encAD ad₀ hA.guess

/-- Suppose on honest keys of `keyGen n` the associated-data scheme `(encryptAD, decryptAD)`
agrees at `ad₀` in ciphertext distribution and decryption with `(encrypt, decrypt)`. Then
`adversary.toADFramed encAD ad₀` has the same output distribution in `cca2ADGameOn` as `adversary`
has in `cca2GameOn`. -/
theorem eval_cca2ADGameOn_toADFramed {Msg AD Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encAD : AD ↪ List Bool) (ad₀ : AD) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (encryptAD : ℕ → List Bool → Msg → AD → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decryptAD : ℕ → List Bool → List Bool → List Bool → Option Out)
    (adversary : CCA2AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (henc : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m,
      ProbComp.eval (encryptAD n keys.1 m ad₀) = ProbComp.eval (encrypt n keys.1 m))
    (hdec : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ req,
      decryptAD n keys.2 req (encAD ad₀) = decrypt n keys.2 req) :
    ProbComp.eval
        (cca2ADGameOn valid encAD encOut keyGen encryptAD decryptAD
          (adversary.toADFramed encAD ad₀) bit n) =
      ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary bit n) := by
  simp only [cca2ADGameOn, cca2GameOn, CCA2AdversaryOf.toADFramed, frameADProgram,
    apply_ite ProbComp.eval, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [cca2ADPhase1Oracle, cca2Phase1Oracle, cca2ADPhase2Oracle, cca2Phase2Oracle,
    encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    beq_self_eq_true, Bool.and_true, hdec keys hkeys]
  congr 1 with choiceOut : 1
  split_ifs <;> simp [henc keys hkeys]

/-- **1CCA-AD security implies 1CCA security at fixed associated data.** If on honest keys of
`keyGen n` the associated-data scheme `(encryptAD, decryptAD)` agrees at `ad₀` in ciphertext
distribution and decryption with `(encrypt, decrypt)`, then `INDCCA2ADOn` for the associated-data
scheme implies `INDCCA2On` for `(encrypt, decrypt)`. -/
theorem INDCCA2ADOn.indcca2On {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {encryptAD : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {decryptAD : ℕ → List Bool → List Bool → List Bool → Option Out}
    (h : INDCCA2ADOn valid encMsg encAD encOut keyGen encryptAD decryptAD) (ad₀ : AD)
    (henc : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m,
      ProbComp.eval (encryptAD n keys.1 m ad₀) = ProbComp.eval (encrypt n keys.1 m))
    (hdec : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ req,
      decryptAD n keys.2 req (encAD ad₀) = decrypt n keys.2 req) :
    INDCCA2On valid encMsg encOut keyGen encrypt decrypt := fun adversary hA => by
  simpa only [eval_cca2ADGameOn_toADFramed _ _ _ _ _ _ _ _ _ _ _ _ (henc _) (hdec _)] using
    h (adversary.toADFramed encAD ad₀) hA.toADFramed

/-! ### Associated data that decryption ignores -/

/-- **The associated-data-swapping adversary.** Phase 1 makes no query, chooses
`(msg₀ n pk, msg₁ n pk)` under the associated data `ad₀ n pk` and saves the public key `pk` as its
state. Phase 2 is Phase 2 of `maulAdversary` for the transformation that pairs the challenge
ciphertext `ct` with the associated data `ad₁ n pk`: it queries the decryption oracle once on
`(ct, ad₁ n pk)` and outputs whether the reply is `target n pk`. -/
def adIgnoreAdversary {Msg AD : Type} (encAD : AD ↪ List Bool)
    (msg₀ msg₁ : ℕ → List Bool → Msg) (ad₀ ad₁ : ℕ → List Bool → AD)
    (target : ℕ → List Bool → List Bool) : ADCCA2AdversaryOf Msg AD where
  choose n pk := pure ⟨msg₀ n pk, msg₁ n pk, ad₀ n pk, pk⟩
  guess := (maulAdversary msg₀ msg₁
    (fun n pk ct => encProd encBits encBits (ct, encAD (ad₁ n pk))) target).guess

/-- `adIgnoreAdversary` is strict oracle PPT whenever its message choices, associated-data choices
and target are computable in polynomial time. -/
theorem isPPT_adIgnoreAdversary {Msg AD : Type} {encMsg : Msg ↪ List Bool}
    (encAD : AD ↪ List Bool)
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD}
    {target : ℕ → List Bool → List Bool}
    (hmsg₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₀ n pk) (encProd encUnary encBits) encMsg)
    (hmsg₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₁ n pk) (encProd encUnary encBits) encMsg)
    (had₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => ad₀ n pk) (encProd encUnary encBits) encAD)
    (had₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => ad₁ n pk) (encProd encUnary encBits) encAD)
    (htarget : ComputableInPolyTime (fun ⟨n, pk⟩ => target n pk)
      (encProd encUnary encBits) encBits) :
    (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target).IsPPT encMsg encAD where
  choose := by realize_ppt [adIgnoreAdversary]
  guess := (isPPT_maulAdversary hmsg₀ hmsg₁
    (maul := fun n pk ct => encProd encBits encBits (ct, encAD (ad₁ n pk)))
    (by realize_ppt) htarget).guess

/-- `adIgnoreAdversary` makes `0` Phase 1 queries and at most `1` Phase 2 query. -/
theorem isQueryBounded_adIgnoreAdversary {Msg AD : Type} (encAD : AD ↪ List Bool)
    (msg₀ msg₁ : ℕ → List Bool → Msg) (ad₀ ad₁ : ℕ → List Bool → AD)
    (target : ℕ → List Bool → List Bool) :
    (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target).IsQueryBounded (fun _ => 0) (fun _ => 1) :=
  ⟨fun _ _ => .pure _ 0, (isQueryBounded_maulAdversary msg₀ msg₁ _ target).2⟩

/-- **Changing the associated data of the challenge wins the 1CCA-AD game when decryption does not
check it.** Suppose the challenge pair of `adIgnoreAdversary` is admissible under every honest
public key, that `ad₁ n pk ≠ ad₀ n pk`, and that, for every honest key pair and every challenge
ciphertext `ct` of world `bit`, decrypting `ct` under the associated data `ad₁ n pk` encodes to
`target n pk` exactly when `bit = true`. Then world `bit` outputs `bit` with probability `1`. -/
theorem eval_cca2ADGameOn_adIgnoreAdversary {Msg AD Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encAD : AD ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → AD → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → List Bool → Option Out}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD}
    {target : ℕ → List Bool → List Bool} {n : ℕ} {bit : Bool}
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (had_ne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ad₁ n keys.1 ≠ ad₀ n keys.1)
    (hshift : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval
        (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1) (ad₀ n keys.1))).support,
        encSilentOption encOut (decrypt n keys.2 ct (encAD (ad₁ n keys.1))) = target n keys.1 ↔
          bit = true) :
    ProbComp.eval (cca2ADGameOn valid encAD encOut keyGen encrypt decrypt
      (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁ target) bit n) = PMF.pure bit := by
  simp only [cca2ADGameOn, adIgnoreAdversary, runWith_norm, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  simp only [hvalid keys hkeys, ↓reduceIte, ProbComp.eval_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun ct hct => ?_).trans (PMF.bind_const _ _)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith,
    runWith_maulAdversary_guess _ _ _ _
      (reply := encSilentOption encOut (decrypt n keys.2 ct (encAD (ad₁ n keys.1)))) (by
      simp [cca2ADPhase2Oracle, encProd_apply, encBits_apply,
        beq_eq_false_iff_ne.mpr fun h => had_ne keys hkeys (encAD.injective h)])]
  simp only [pmf_norm]
  exact congrArg PMF.pure (Bool.eq_iff_iff.mpr
    (by simpa only [decide_eq_true_eq] using hshift keys hkeys ct hct))

/-- **A correct scheme that ignores its associated data loses the 1CCA-AD game with advantage
`1`.** Let `(keyGen n, encrypt n, decrypt n)` be a correct scheme, used as an associated-data
scheme whose encryption and decryption ignore the associated data. If the challenge pair
`msg₀ ≠ msg₁` is admissible and `ad₁ ≠ ad₀` under every honest public key, then
`adIgnoreAdversary` with target the encoding of `msg₁` has 1CCA-AD advantage exactly `1`. -/
theorem advantage_cca2ADGameOn_ignoreAD_eq_one {Msg AD : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Msg}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD} {n : ℕ}
    (hcorrect : (PKE.mk (keyGen n) (encrypt n) (decrypt n)).Correct)
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hm_ne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, msg₀ n keys.1 ≠ msg₁ n keys.1)
    (had_ne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ad₁ n keys.1 ≠ ad₀ n keys.1) :
    Game.advantage
      (ProbComp.eval (cca2ADGameOn valid encAD encMsg keyGen
        (fun m pk msg _ => encrypt m pk msg) (fun m sk ct _ => decrypt m sk ct)
        (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁
          (fun m pk => encSilentOption encMsg (some (msg₁ m pk)))) false n))
      (ProbComp.eval (cca2ADGameOn valid encAD encMsg keyGen
        (fun m pk msg _ => encrypt m pk msg) (fun m sk ct _ => decrypt m sk ct)
        (adIgnoreAdversary encAD msg₀ msg₁ ad₀ ad₁
          (fun m pk => encSilentOption encMsg (some (msg₁ m pk)))) true n)) = 1 := by
  rw [eval_cca2ADGameOn_adIgnoreAdversary hvalid had_ne (fun keys hkeys ct hct => by
      simpa [show decrypt n keys.2 ct = some (msg₀ n keys.1) from hcorrect keys hkeys _ ct hct]
        using hm_ne keys hkeys),
    eval_cca2ADGameOn_adIgnoreAdversary hvalid had_ne (fun keys hkeys ct hct => by
      simp [show decrypt n keys.2 ct = some (msg₁ n keys.1) from hcorrect keys hkeys _ ct hct]),
    Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- **A correct scheme that ignores its associated data is not 1CCA-AD secure.** If the scheme
`(keyGen n, encrypt n, decrypt n)` is correct at every `n`, and there are polynomial-time
admissible challenge pairs `msg₀ ≠ msg₁` and associated data `ad₁ ≠ ad₀`, then the
associated-data scheme whose encryption and decryption ignore the associated data fails
`INDCCA2ADOn valid encMsg encAD encMsg`. -/
theorem not_indcca2ADOn_ignoreAD {Msg AD : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Msg}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {ad₀ ad₁ : ℕ → List Bool → AD}
    (hmsg₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₀ n pk) (encProd encUnary encBits) encMsg)
    (hmsg₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₁ n pk) (encProd encUnary encBits) encMsg)
    (had₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => ad₀ n pk) (encProd encUnary encBits) encAD)
    (had₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => ad₁ n pk) (encProd encUnary encBits) encAD)
    (hcorrect : ∀ n, (PKE.mk (keyGen n) (encrypt n) (decrypt n)).Correct)
    (hvalid : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hm_ne : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, msg₀ n keys.1 ≠ msg₁ n keys.1)
    (had_ne : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ad₁ n keys.1 ≠ ad₀ n keys.1) :
    ¬ INDCCA2ADOn valid encMsg encAD encMsg keyGen
      (fun m pk msg _ => encrypt m pk msg) (fun m sk ct _ => decrypt m sk ct) := fun hsec =>
  not_negligible_const one_ne_zero <| by
    simpa only [advantage_cca2ADGameOn_ignoreAD_eq_one (hcorrect _) (hvalid _) (hm_ne _) (had_ne _)]
      using hsec _ (isPPT_adIgnoreAdversary encAD hmsg₀ hmsg₁ had₀ had₁
        (target := fun m pk => encSilentOption encMsg (some (msg₁ m pk))) (by realize_ppt))

end Cslib.Crypto.Encryption
