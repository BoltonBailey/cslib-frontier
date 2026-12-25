/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol
public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Verifier
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.EqualPlaintexts
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction.Efficient
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational equal-plaintexts Sigma protocol, ROM NIZK, and re-encryption security

Lifts `Protocols.SigmaProtocol.equalPlaintexts` ([BonehShoup2023], Example 20.2, pp. 825–826) to a
computational family over `PrimeOrderGroupFamily`, transferring completeness, efficient
verification, efficient special soundness, and computational special HVZK (Definition 20.6,
Section 20.4.2, p. 840) directly from `PrimeOrderGroupFamily.chaumPedersenProbFamily` via
`LanguageReduction.Efficient` (with the `2 / 2 ^ n` strict-PPT fair-coin relaxation vs exact
Definition 19.5(ii)).

The file also proves concrete single-instance ROM `FiatShamirNIZK` steps toward
[BonehShoup2023], Theorems 20.2 and 20.3 (completeness, plus concrete query-bounded zero-knowledge
and false-statement soundness steps using the uncertified `OracleComp` simulator `nizkSimProve`
and uncertified rewinding extractors; asymptotic Definitions 20.4–20.5 remain open in `#5293` and
`#5767`), and an original (not cited from `[BonehShoup2023]`) word-level ElGamal re-encryption and
interactive honest-verifier proof indistinguishability theorem under `DDH` over
`DecodablePrimeOrderGroupFamily` (sampling a fresh challenge `c ← sampleExp n d`, not a
Fiat–Shamir hash).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WordElGamalCiphertext`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encWordElGamalCiphertext`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WordEqualPlaintextsStatement`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encWordEqualPlaintextsStatement`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WordEqualPlaintextsProof`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encWordEqualPlaintextsProof`: word-level encodings via
  `enc_structure`.
* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsFamily`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsProbFamily`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsEncoding`: ideal-nonce and fair-coin
  equal-plaintexts Sigma protocol families and statement encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsTripleWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsCommit`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsCommitWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsVerifyWordUnchecked`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsVerifyWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsExtract`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsSimulator`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsSimulateWord`: word-level algorithms and
  extractor/simulator realizations.
* `Cslib.Crypto.Protocols.SigmaProtocol.equalPlaintextsSimCoinSource`: statement-independent
  simulator coin source for `FiatShamirNIZK`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordEqualPlaintextsReencryptGuessInput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.encWordEqualPlaintextsReencryptGuessInput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordEqualPlaintextsReencryptAdversary`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.reencryptHonestProof`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.reencryptSimProof`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.equalPlaintextsReencryptRealGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.equalPlaintextsReencryptSimGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.equalPlaintextsReencryptToDDH`: word-level
  re-encryption + interactive honest-verifier proof experiment and `DDH` reduction.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsProbFamily_complete`,
  `Cslib.Crypto.PrimeOrderGroupFamily.efficientVerifier_equalPlaintextsProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.efficientSpecialSoundness_equalPlaintextsProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_transcript_equalPlaintextsProbFamily_simulator`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_chvzkGame_equalPlaintextsProbFamily_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computationalSpecialHVZK_equalPlaintexts`: interactive
  completeness, polynomial-time verification/extraction, and `2 / 2 ^ n` / Attack Game 20.4 /
  Definition 20.6 computational special HVZK transferred from `chaumPedersenProbFamily`.
* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsProbFamily_fiatShamirNIZK_complete`:
  lazy-ROM Fiat–Shamir NIZK completeness for the fair-coin prover.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPT_equalPlaintextsReencryptToDDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_equalPlaintextsReencrypt_le_ddh`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.equalPlaintextsReencrypt` (**original**):
  under `DDH`, no uniform strict-PPT adversary distinguishes a re-encrypted ciphertext paired with
  an interactive honest-verifier fair-coin proof (`c ← sampleExp n d`) from an independent random
  ciphertext pair paired with a simulated proof.

## Steps toward Theorems 20.2 and 20.3

* In `Cslib.Crypto.Protocols.SigmaProtocol`:
  * `equalPlaintexts_unpredictableCommitments`,
  * `equalPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le`,
  * `equalPlaintexts_succProbability_fiatShamirNIZKRealExtGameOn_le_of_false`;
  and in `Cslib.Crypto.PrimeOrderGroupFamily`:
  * `equalPlaintextsProbFamily_advantage_fiatShamirNIZKRealGame_simGame_le`:
  concrete single-instance query-bounded ROM zero-knowledge and false-statement soundness steps
  using the uncertified `OracleComp` simulator `nizkSimProve` (`linearSimulate`, not
  `equalPlaintextsSimulator`) and uncertified rewinding extractors; the asymptotic Theorems 20.2
  and 20.3 (Definitions 20.4–20.5) remain open in `#5293` and `#5767`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.4 (Definitions 19.3–19.5, pp. 772–774), 19.5.2
  (Theorem 19.10, pp. 777–778), 20.2, 20.3.2–20.3.5 (Definitions 20.4–20.5 and Theorems 20.2–20.3),
  and 20.4.2 (Attack Game 20.4 and Definition 20.6, p. 840), and Example 20.2 (pp. 825–826).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Interactive OracleComp
open scoped ENNReal NNReal

namespace Protocols.SigmaProtocol

section FiatShamirROM

/-- Unpredictability of `equalPlaintexts` commitments: since `r ↦ (r • g, r • pk)` is injective
whenever `g ≠ 0`, every commitment pair has probability at most `1 / q`. -/
theorem equalPlaintexts_unpredictableCommitments {q : ℕ} [Fact q.Prime] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0) :
    (equalPlaintexts ι g).UnpredictableCommitments (equalPlaintextsRelation g) (q : ℝ≥0)⁻¹ := by
  intro β ⟨u, ct₀, ct₁⟩ hxy t
  simpa [equalPlaintexts, chaumPedersen, SigmaProtocol.comap, equalPlaintextsTriple, ZMod.card]
    using linear_unpredictableCommitments_of_injective _ Prod.snd ι
      (fun _ _ _ _ _ h => smul_left_injective (ZMod q) hg (Prod.mk.inj h).1) β
      (equalPlaintextsTriple (u, ct₀, ct₁)) (Prod.ext hxy.1 hxy.2) t

/-- Statement-independent simulator coin source for `equalPlaintexts`, requiring no finiteness
on the group carrier `G`. -/
@[expose] noncomputable def equalPlaintextsSimCoinSource {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (g : G) :
    SimCoinSource (G × (G × G) × (G × G)) (G × G) C (ZMod q)
      (fun y c =>
        linearSimulate
          (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
            (LinearMap.toSpanSingleton (ZMod q) G s.1))
          Prod.snd ι (equalPlaintextsTriple y) c) where
  Coins := C × ZMod q
  coins := PMF.uniformOfFintype (C × ZMod q)
  eval
    | (c, z), (u, (v₀, e₀), (v₁, e₁)) =>
      ((z • g - ι c • (v₀ - v₁), z • u - ι c • (e₀ - e₁)), c, z)
  map_eval y := by
    rcases y with ⟨u, ⟨v₀, e₀⟩, ⟨v₁, e₁⟩⟩
    rw [← Probability.PMF.uniformOfFintype_prod]
    simp only [pmf_norm, simulateConversation, linearSimulate, equalPlaintextsTriple]
    rfl

/-- Concrete query-bounded step toward [BonehShoup2023], Theorem 20.3, eq. (20.9) (not the cited
asymptotic niZK theorem, Definition 20.5, which remains open in `#5293`/`#5767`): single-instance
adaptive multi-theorem ROM zero-knowledge bound `Qp * (Qp + Qro) / q` for `equalPlaintexts` when
`g ≠ 0`, using the uncertified `OracleComp` simulator `nizkSimProve` (`linearSimulate`, not
`equalPlaintextsSimulator`). -/
theorem equalPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le {q : ℕ} [Fact q.Prime]
    {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0)
    (valid : ZMod q → G × (G × G) × (G × G) → Bool)
    (hvalid : ∀ β y, valid β y = true → equalPlaintextsRelation g β y)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod q) (G × (G × G) × (G × G)) (G × G) C (ZMod q))
      Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    (Game.advantage
      (fiatShamirNIZKRealGame (equalPlaintexts ι g) valid D)
      (fiatShamirNIZKSimGame (fun y c =>
        linearSimulate
          (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
            (LinearMap.toSpanSingleton (ZMod q) G s.1))
          Prod.snd ι (equalPlaintextsTriple y) c) valid D) : ℝ) ≤
      Qp * (Qp + Qro) / q := by
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast,
    div_eq_mul_inv] using NNReal.coe_le_coe.mpr
      (advantage_fiatShamirNIZKRealGame_simGame_le hvalid equalPlaintexts_specialHVZK
        (equalPlaintexts_unpredictableCommitments (ι := ι) hg) hD)

/-- Concrete query-bounded step toward [BonehShoup2023], Theorem 20.2 (not the cited asymptotic
soundness theorem, Definition 20.4, which remains open in `#5293`/`#5767`): single-instance adaptive
false-statement ROM soundness bound `Qp * (Qp + Qro) / q + (Qro + 1) / |C|` for `equalPlaintexts`
when `q` is prime and `g` generates `G`, using the uncertified rewinding extractor and uncertified
`OracleComp` simulator `nizkSimProve` (`linearSimulate`, not `equalPlaintextsSimulator`). -/
theorem equalPlaintexts_succProbability_fiatShamirNIZKRealExtGameOn_le_of_false {q : ℕ}
    [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    [Fintype C] [Nonempty C] {ι : C ↪ ZMod q} {g : G}
    (hg : Function.Surjective fun β : ZMod q => β • g)
    (valid : ZMod q → G × (G × G) × (G × G) → Bool)
    (hvalid : ∀ β y, valid β y = true → equalPlaintextsRelation g β y)
    {admissible : G × (G × G) × (G × G) → Bool}
    (hfalse : ∀ u ct₀ ct₁, admissible (u, ct₀, ct₁) = true →
      ¬ ∃ (m : G) (β₀ β₁ : ZMod q),
        ct₀ = (β₀ • g, β₀ • u + m) ∧ ct₁ = (β₁ • g, β₁ • u + m))
    {A : NIZKSimProver (ZMod q) (G × (G × G) × (G × G)) (G × G) C (ZMod q)} {Qp Qro : ℕ}
    (hA : A.CallBounded Qp Qro) :
    (Game.succProbability
      (fiatShamirNIZKRealExtGameOn admissible (equalPlaintexts ι g) valid A) : ℝ) ≤
      Qp * (Qp + Qro) / q + (Qro + 1) / Fintype.card C := by
  by_cases hgne : g = 0
  · have hall (x : G) : x = 0 := let ⟨_, h⟩ := hg x; h ▸ by simp [hgne]
    have hadm (y : G × (G × G) × (G × G)) : admissible y = false :=
      Bool.eq_false_iff.mpr fun h => hfalse y.1 y.2.1 y.2.2 h
        ⟨0, 0, 0, by ext <;> simp [hall _], by ext <;> simp [hall _]⟩
    refine le_trans (b := (0 : ℝ)) (le_of_eq ?_) (by positivity)
    simp [fiatShamirNIZKRealExtGameOn, hadm, Game.succProbability]
  · simpa only [NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv] using
      succProbability_fiatShamirNIZKRealExtGameOn_le_of_false hvalid
        equalPlaintexts_specialSoundness equalPlaintexts_specialHVZK
        (equalPlaintexts_unpredictableCommitments (ι := ι) hgne)
        (equalPlaintextsSimCoinSource ι g)
        (fun ⟨u, ct₀, ct₁⟩ hadm β hrel =>
          hfalse u ct₀ ct₁ hadm ((exists_equalPlaintextsRelation_iff hg u ct₀ ct₁).mp ⟨β, hrel⟩))
        hA

end FiatShamirROM

end Protocols.SigmaProtocol

namespace PrimeOrderGroupFamily

/-! ### Word encodings and statement triple reduction -/

/-- Word-level ElGamal ciphertext `(v, e)` consisting of two group-element words. -/
structure WordElGamalCiphertext where
  /-- First ciphertext component `v = β • g`. -/
  v : List Bool
  /-- Second ciphertext component `e = β • pk + m`. -/
  e : List Bool

/-- Word encoding of `WordElGamalCiphertext` via `enc_structure`. -/
enc_structure encWordElGamalCiphertext : WordElGamalCiphertext where
  v : encBits,
  e : encBits

/-- Word-level statement `(pk, ct₀, ct₁)` for ElGamal plaintext equality. -/
structure WordEqualPlaintextsStatement where
  /-- Public key word. -/
  pk : List Bool
  /-- First ciphertext words. -/
  ct₀ : WordElGamalCiphertext
  /-- Second ciphertext words. -/
  ct₁ : WordElGamalCiphertext

/-- Word encoding of `WordEqualPlaintextsStatement` via `enc_structure`. -/
enc_structure encWordEqualPlaintextsStatement : WordEqualPlaintextsStatement where
  pk : encBits,
  ct₀ : encWordElGamalCiphertext,
  ct₁ : encWordElGamalCiphertext

/-- Word-level equal-plaintexts proof `(t₁, t₂, c, z)` with commitment components, binary
challenge, and binary response. -/
structure WordEqualPlaintextsProof where
  /-- First commitment component word `t₁`. -/
  t₁ : List Bool
  /-- Second commitment component word `t₂`. -/
  t₂ : List Bool
  /-- Binary challenge word `c`. -/
  challenge : List Bool
  /-- Binary response word `z`. -/
  response : List Bool

/-- Word encoding of `WordEqualPlaintextsProof` via `enc_structure`. -/
enc_structure encWordEqualPlaintextsProof : WordEqualPlaintextsProof where
  t₁ : encBits,
  t₂ : encBits,
  challenge : encBits,
  response : encBits

variable (F : PrimeOrderGroupFamily)

/-- Statement embedding for `equalPlaintexts` over `F`, factoring through
`encWordEqualPlaintextsStatement`. -/
@[expose] def encEqualPlaintextsStatement (d : F.Desc) :
    (F.Carrier d × (F.Carrier d × F.Carrier d) × (F.Carrier d × F.Carrier d)) ↪ List Bool where
  toFun
    | (pk, (v₀, e₀), (v₁, e₁)) => encWordEqualPlaintextsStatement
        ⟨F.encode d pk, ⟨F.encode d v₀, F.encode d e₀⟩, ⟨F.encode d v₁, F.encode d e₁⟩⟩
  inj' := by
    rintro ⟨pk, ⟨v₀, e₀⟩, ⟨v₁, e₁⟩⟩ ⟨pk', ⟨v₀', e₀'⟩, ⟨v₁', e₁'⟩⟩ h
    have hinj := encWordEqualPlaintextsStatement.injective h
    simp only [WordEqualPlaintextsStatement.mk.injEq, WordElGamalCiphertext.mk.injEq,
      (F.encode_injective d).eq_iff] at hinj
    rcases hinj with ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
    rfl

/-- Ideal-nonce equal-plaintexts Sigma protocol family over `F`, defined as `comap` of
`chaumPedersenFamily` along `equalPlaintextsTriple`. -/
@[expose] noncomputable def equalPlaintextsFamily (i : ℕ × F.Desc) :
    SigmaProtocol (ZMod (F.order i.2))
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2)) :=
  (F.chaumPedersenFamily i).comap (fun β _ => β) equalPlaintextsTriple

/-- Fair-coin equal-plaintexts Sigma protocol family over `F`, defined as `comap` of
`chaumPedersenProbFamily` along `equalPlaintextsTriple`. -/
@[expose] noncomputable def equalPlaintextsProbFamily (i : ℕ × F.Desc) :
    SigmaProtocol (ZMod (F.order i.2))
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2)) :=
  (F.chaumPedersenProbFamily i).comap (fun β _ => β) equalPlaintextsTriple

/-- Word encodings of `equalPlaintextsFamily` and `equalPlaintextsProbFamily`, obtained by
replacing the statement encoding of `chaumPedersenEncoding` with `encEqualPlaintextsStatement`. -/
@[expose] def equalPlaintextsEncoding :
    Encoding (ℕ × F.Desc)
      (fun i =>
        F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (fun i => F.Carrier i.2 × F.Carrier i.2) (fun i => ZMod (F.order i.2))
      (fun i => ZMod (F.order i.2)) :=
  F.chaumPedersenEncoding.withStatement fun i => F.encEqualPlaintextsStatement i.2

/-- Polynomial-time statement map on words taking an encoded statement `(pk, (v₀, e₀), (v₁, e₁))`
to the Chaum–Pedersen statement word `(pk, v₀ - v₁, e₀ - e₁)`. -/
@[expose] def equalPlaintextsTripleWord : (ℕ × F.Desc) × List Bool → List Bool
  | ((_, d), y) =>
    let pkW := undelimit y
    let ct₀W := undelimit (dropDelimited y)
    let ct₁W := dropDelimited (dropDelimited y)
    encProd encBits (encProd encBits encBits)
      (pkW, F.wordSub d (undelimit ct₀W) (undelimit ct₁W),
        F.wordSub d (dropDelimited ct₀W) (dropDelimited ct₁W))

/-- `equalPlaintextsTripleWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_equalPlaintextsTripleWord :
    ComputableInPolyTime F.equalPlaintextsTripleWord
      (encProd F.chaumPedersenEncoding.index encBits) encBits := by
  realize_ppt [equalPlaintextsTripleWord]

/-- `equalPlaintextsTripleWord` computes `equalPlaintextsTriple` on encoded statements. -/
theorem equalPlaintextsTripleWord_realized (i : ℕ × F.Desc)
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) :
    F.equalPlaintextsTripleWord (i, F.equalPlaintextsEncoding.statement i y) =
      F.chaumPedersenEncoding.statement i (equalPlaintextsTriple y) := by
  rcases y with ⟨pk, ⟨v₀, e₀⟩, ⟨v₁, e₁⟩⟩
  simp only [equalPlaintextsEncoding, Encoding.withStatement, encEqualPlaintextsStatement,
    Function.Embedding.coeFn_mk, encWordEqualPlaintextsStatement_apply,
    encWordElGamalCiphertext_apply, equalPlaintextsTripleWord, undelimit_encProd,
    dropDelimited_encProd, encBits_apply, wordSub_encode, equalPlaintextsTriple,
    chaumPedersenEncoding]
  simp only [encProd_apply, encBits_apply, encodeEmbedding, Function.Embedding.coeFn_mk]

/-! ### Interactive completeness, efficient verification, extraction, and simulation -/

/-- Fair-coin completeness for `equalPlaintextsProbFamily` on `equalPlaintextsRelation`. -/
theorem equalPlaintextsProbFamily_complete (i : ℕ × F.Desc) :
    (F.equalPlaintextsProbFamily i).Complete (equalPlaintextsRelation (F.generator i.2)) :=
  (F.chaumPedersenProbFamily_complete i).comap fun _ _ h => h

/-- Fair-coin commitment sampler for `equalPlaintextsProbFamily`. -/
@[expose] noncomputable def equalPlaintextsCommit (i : ℕ × F.Desc) (β : ZMod (F.order i.2))
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) :
    ProbComp ((F.Carrier i.2 × F.Carrier i.2) × ZMod (F.order i.2)) :=
  F.chaumPedersenCommit i β (equalPlaintextsTriple y)

/-- Word-level fair-coin commitment sampler for `equalPlaintextsProbFamily`. -/
@[expose] noncomputable def equalPlaintextsCommitWord (p : (ℕ × F.Desc) × List Bool) :
    ProbComp (List Bool × List Bool) :=
  F.chaumPedersenCommitWord (p.1, F.equalPlaintextsTripleWord p)

/-- On an encoded statement, `equalPlaintextsCommitWord` computes `equalPlaintextsCommit`. -/
theorem eval_equalPlaintextsCommitWord (i : ℕ × F.Desc) (β : ZMod (F.order i.2))
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) :
    ProbComp.eval (F.equalPlaintextsCommitWord (i, F.equalPlaintextsEncoding.statement i y)) =
      (ProbComp.eval (F.equalPlaintextsCommit i β y)).map
        (Prod.map (F.equalPlaintextsEncoding.commitment i) (F.encScalar i.2)) := by
  rw [equalPlaintextsCommitWord, F.equalPlaintextsTripleWord_realized]
  exact F.eval_chaumPedersenCommitWord i β (equalPlaintextsTriple y)

/-- `equalPlaintextsCommitWord` is uniform strict PPT. -/
theorem isPPTOn_equalPlaintextsCommitWord :
    IsPPTOn (encProd F.equalPlaintextsEncoding.index encBits) (encProd encBits encBits)
      F.equalPlaintextsCommitWord := by
  have _ := F.isPPTOn_chaumPedersenCommitWord
  realize_ppt [equalPlaintextsCommitWord, equalPlaintextsEncoding, chaumPedersenEncoding]

/-- `schnorrRespondBits` computes the response step of `equalPlaintextsProbFamily` on words. -/
theorem schnorrRespondBits_equalPlaintexts (i : ℕ × F.Desc) (β : ZMod (F.order i.2))
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (r c : ZMod (F.order i.2)) :
    F.schnorrRespondBits
        (i.2, F.encScalar i.2 β, F.encScalar i.2 r, F.equalPlaintextsEncoding.challenge i c) =
      F.equalPlaintextsEncoding.response i ((F.equalPlaintextsProbFamily i).respond β y r c) :=
  F.schnorrRespondBits_chaumPedersen i β (equalPlaintextsTriple y) r c

/-- Canonical-input-only deterministic polynomial-time word verifier for `equalPlaintexts`.

**Scope:** Assumes `stmtW` and the transcript words `(t, c, z)` are canonical encodings from
`equalPlaintextsEncoding`. Does not check group-element membership (`CanonicalElemMembership`),
canonical delimiter framing, or canonical scalar encodings; adversarial non-canonical words can
forge acceptance on valid `PrimeOrderGroupFamily` instances. Use `equalPlaintextsVerifyWord` with
a `CanonicalElemMembership F` for untrusted inputs. -/
@[expose] def equalPlaintextsVerifyWordUnchecked :
    (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool → Bool
  | (i, stmtW, rest) =>
    F.chaumPedersenVerifyWordUnchecked (i, F.equalPlaintextsTripleWord (i, stmtW), rest)

/-- `equalPlaintextsVerifyWordUnchecked` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_equalPlaintextsVerifyWordUnchecked :
    ComputableInPolyTime F.equalPlaintextsVerifyWordUnchecked
      (encProd F.equalPlaintextsEncoding.index
        (encProd encBits (encProd encBits (encProd encBits encBits)))) encBool := by
  have _ := F.computableInPolyTime_chaumPedersenVerifyWordUnchecked
  realize_ppt [equalPlaintextsVerifyWordUnchecked, equalPlaintextsEncoding, chaumPedersenEncoding]

/-- `equalPlaintextsVerifyWordUnchecked` realizes verification for `equalPlaintextsProbFamily` on
canonical encodings. -/
theorem verifierRealizedBy_equalPlaintextsVerifyWordUnchecked :
    VerifierRealizedBy F.equalPlaintextsProbFamily F.equalPlaintextsEncoding
      F.equalPlaintextsVerifyWordUnchecked := by
  intro i y t c z
  simp only [equalPlaintextsVerifyWordUnchecked, equalPlaintextsTripleWord_realized]
  exact F.verifierRealizedBy_chaumPedersenVerifyWordUnchecked i (equalPlaintextsTriple y) t c z

/-- Membership- and framing-checked deterministic polynomial-time word verifier for
`equalPlaintexts` over a `PrimeOrderGroupFamily` equipped with `cm : CanonicalElemMembership F`.

Validates canonical `encWordEqualPlaintextsStatement` framing of `stmtW` and canonical
group-element membership of `pk, v₀, e₀, v₁, e₁` via `cm.isElem d`, then delegates to
`chaumPedersenVerifyWord cm` on the derived Chaum–Pedersen statement triple. -/
@[expose] def equalPlaintextsVerifyWord (cm : CanonicalElemMembership F) :
    (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool → Bool
  | ((n, d), stmtW, rest) =>
    let pkW := undelimit stmtW
    let ct₀W := undelimit (dropDelimited stmtW)
    let ct₁W := dropDelimited (dropDelimited stmtW)
    let v₀ := undelimit ct₀W
    let e₀ := dropDelimited ct₀W
    let v₁ := undelimit ct₁W
    let e₁ := dropDelimited ct₁W
    decide (encWordEqualPlaintextsStatement ⟨pkW, ⟨v₀, e₀⟩, ⟨v₁, e₁⟩⟩ = stmtW) &&
      cm.isElem d pkW && cm.isElem d v₀ && cm.isElem d e₀ &&
      cm.isElem d v₁ && cm.isElem d e₁ &&
      F.chaumPedersenVerifyWord cm ((n, d), F.equalPlaintextsTripleWord ((n, d), stmtW), rest)

/-- `equalPlaintextsVerifyWord` is computable in polynomial time on arbitrary (possibly malformed)
inputs. -/
theorem computableInPolyTime_equalPlaintextsVerifyWord (cm : CanonicalElemMembership F) :
    ComputableInPolyTime (F.equalPlaintextsVerifyWord cm)
      (encProd F.equalPlaintextsEncoding.index
        (encProd encBits (encProd encBits (encProd encBits encBits)))) encBool := by
  let encIn := encProd F.equalPlaintextsEncoding.index
    (encProd encBits (encProd encBits (encProd encBits encBits)))
  have hstmt : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        let stmtW := p.2.1
        let ct₀W := undelimit (dropDelimited stmtW)
        let ct₁W := dropDelimited (dropDelimited stmtW)
        WordEqualPlaintextsStatement.mk (undelimit stmtW)
          ⟨undelimit ct₀W, dropDelimited ct₀W⟩
          ⟨undelimit ct₁W, dropDelimited ct₁W⟩)
      encIn encWordEqualPlaintextsStatement := by
    realize_ppt [encIn, equalPlaintextsEncoding, chaumPedersenEncoding]
  have hframe : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        let stmtW := p.2.1
        let ct₀W := undelimit (dropDelimited stmtW)
        let ct₁W := dropDelimited (dropDelimited stmtW)
        decide (encWordEqualPlaintextsStatement
          ⟨undelimit stmtW, ⟨undelimit ct₀W, dropDelimited ct₀W⟩,
            ⟨undelimit ct₁W, dropDelimited ct₁W⟩⟩ = stmtW)) encIn encBool :=
    hstmt.encoding_comp.decide_eq'
      (by realize_ppt [encIn, equalPlaintextsEncoding, chaumPedersenEncoding])
  have hmem : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        let d := p.1.2
        let stmtW := p.2.1
        let ct₀W := undelimit (dropDelimited stmtW)
        let ct₁W := dropDelimited (dropDelimited stmtW)
        cm.isElem d (undelimit stmtW) && cm.isElem d (undelimit ct₀W) &&
          cm.isElem d (dropDelimited ct₀W) && cm.isElem d (undelimit ct₁W) &&
          cm.isElem d (dropDelimited ct₁W)) encIn encBool := by
    realize_ppt [encIn, equalPlaintextsEncoding, chaumPedersenEncoding]
  have hcp : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        F.chaumPedersenVerifyWord cm (p.1, F.equalPlaintextsTripleWord (p.1, p.2.1), p.2.2))
      encIn encBool := by
    have _ := F.computableInPolyTime_chaumPedersenVerifyWord cm
    realize_ppt [encIn, equalPlaintextsEncoding, chaumPedersenEncoding]
  exact ((hframe.bool_and' hmem).bool_and' hcp).of_enc_eq fun p => by
    simp [equalPlaintextsVerifyWord, Bool.and_assoc]

/-- `equalPlaintextsVerifyWord` realizes verification for `equalPlaintextsProbFamily` on canonical
encodings. -/
theorem verifierRealizedBy_equalPlaintextsVerifyWord (cm : CanonicalElemMembership F) :
    VerifierRealizedBy F.equalPlaintextsProbFamily F.equalPlaintextsEncoding
      (F.equalPlaintextsVerifyWord cm) := by
  rintro ⟨n, d⟩ ⟨pk, ⟨v₀, e₀⟩, ⟨v₁, e₁⟩⟩ t c z
  have hreal := F.equalPlaintextsTripleWord_realized (n, d) (pk, (v₀, e₀), (v₁, e₁))
  have hchk := F.verifierRealizedBy_chaumPedersenVerifyWord cm (n, d)
    (equalPlaintextsTriple (pk, (v₀, e₀), (v₁, e₁))) t c z
  dsimp only [equalPlaintextsVerifyWord]
  rw [hreal]
  simp only [equalPlaintextsEncoding, Encoding.withStatement, encEqualPlaintextsStatement,
    Function.Embedding.coeFn_mk, encWordEqualPlaintextsStatement_apply,
    encWordElGamalCiphertext_apply, undelimit_encProd, dropDelimited_encProd, encBits_apply,
    cm.isElem_encode, decide_true, Bool.true_and]
  exact hchk

/-- Raw-word soundness and completeness of `equalPlaintextsVerifyWord`: on arbitrary candidate words
`(stmtW, t, c, z)`, acceptance holds if and only if all four words are canonical
`equalPlaintextsEncoding` encodings accepted by `equalPlaintextsProbFamily`. -/
theorem equalPlaintextsVerifyWord_eq_true_iff (cm : CanonicalElemMembership F)
    (n : ℕ) (d : F.Desc) (stmtW t c z : List Bool) :
    F.equalPlaintextsVerifyWord cm ((n, d), stmtW, t, c, z) = true ↔
      ∃ (y : F.Carrier d × (F.Carrier d × F.Carrier d) × (F.Carrier d × F.Carrier d))
        (t' : F.Carrier d × F.Carrier d) (c' z' : ZMod (F.order d)),
        stmtW = F.equalPlaintextsEncoding.statement (n, d) y ∧
        t = F.equalPlaintextsEncoding.commitment (n, d) t' ∧
        c = F.equalPlaintextsEncoding.challenge (n, d) c' ∧
        z = F.equalPlaintextsEncoding.response (n, d) z' ∧
        (F.equalPlaintextsProbFamily (n, d)).Accepts y t' c' z' := by
  constructor
  · intro h
    simp only [equalPlaintextsVerifyWord, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hstmt, hpk⟩, hv₀⟩, he₀⟩, hv₁⟩, he₁⟩, hcp⟩ := h
    obtain ⟨pk, hpk'⟩ := (cm.isElem_iff d _).mp hpk
    obtain ⟨v₀, hv₀'⟩ := (cm.isElem_iff d _).mp hv₀
    obtain ⟨e₀, he₀'⟩ := (cm.isElem_iff d _).mp he₀
    obtain ⟨v₁, hv₁'⟩ := (cm.isElem_iff d _).mp hv₁
    obtain ⟨e₁, he₁'⟩ := (cm.isElem_iff d _).mp he₁
    let y : F.Carrier d × (F.Carrier d × F.Carrier d) × (F.Carrier d × F.Carrier d) :=
      (pk, (v₀, e₀), (v₁, e₁))
    have hstmt' : stmtW = F.equalPlaintextsEncoding.statement (n, d) y := by
      rw [← hstmt, hpk', hv₀', he₀', hv₁', he₁']; rfl
    rw [hstmt', F.equalPlaintextsTripleWord_realized,
      F.chaumPedersenVerifyWord_eq_true_iff cm] at hcp
    obtain ⟨u, v, w, t₁, t₂, c', z', htri, ht, hc, hz, hacc⟩ := hcp
    have htri' : equalPlaintextsTriple y = (u, v, w) :=
      (F.chaumPedersenEncoding.statement (n, d)).injective htri
    refine ⟨y, (t₁, t₂), c', z', hstmt', ht, hc, hz, ?_⟩
    change (F.chaumPedersenFamily (n, d)).Accepts (equalPlaintextsTriple y) (t₁, t₂) c' z'
    rwa [htri']
  · rintro ⟨y, t', c', z', rfl, rfl, rfl, rfl, hacc⟩
    rw [F.verifierRealizedBy_equalPlaintextsVerifyWord cm]
    exact hacc

/-- **Efficient verifier for `equalPlaintextsProbFamily`**, certified by
`equalPlaintextsVerifyWordUnchecked`. -/
theorem efficientVerifier_equalPlaintextsProb :
    EfficientVerifier F.equalPlaintextsProbFamily F.equalPlaintextsEncoding :=
  ⟨F.equalPlaintextsVerifyWordUnchecked, F.computableInPolyTime_equalPlaintextsVerifyWordUnchecked,
    F.verifierRealizedBy_equalPlaintextsVerifyWordUnchecked⟩

/-- Witness extractor for `equalPlaintexts`, delegates to `chaumPedersenExtract` on
`equalPlaintextsTriple`. -/
@[expose] def equalPlaintextsExtract (i : ℕ × F.Desc)
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (t : F.Carrier i.2 × F.Carrier i.2) (c z c' z' : ZMod (F.order i.2)) : ZMod (F.order i.2) :=
  F.chaumPedersenExtract i (equalPlaintextsTriple y) t c z c' z'

/-- **Efficient special soundness for `equalPlaintextsProbFamily`** via
`EfficientSpecialSoundness.comap`. -/
theorem efficientSpecialSoundness_equalPlaintextsProb :
    EfficientSpecialSoundness F.equalPlaintextsProbFamily
      (fun i β y => equalPlaintextsRelation (F.generator i.2) β y) F.equalPlaintextsEncoding
      (fun i => F.encScalar i.2) F.equalPlaintextsExtract :=
  F.efficientSpecialSoundness_chaumPedersenProb.comap (fun _ β _ => β)
    F.computableInPolyTime_equalPlaintextsTripleWord F.equalPlaintextsTripleWord_realized

/-- Fair-coin simulator for `equalPlaintexts`, running `chaumPedersenSimulator` on
`equalPlaintextsTriple`. -/
@[expose] noncomputable def equalPlaintextsSimulator :
    Simulator (ℕ × F.Desc)
      (fun i =>
        F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (fun i => F.Carrier i.2 × F.Carrier i.2) (fun i => ZMod (F.order i.2))
      (fun i => ZMod (F.order i.2)) :=
  fun i y c => F.chaumPedersenSimulator i (equalPlaintextsTriple y) c

/-- Word-level simulator for `equalPlaintexts`. -/
@[expose] noncomputable def equalPlaintextsSimulateWord :
    (ℕ × F.Desc) × List Bool × List Bool → ProbComp (List Bool × List Bool)
  | (i, stmtW, cW) => F.chaumPedersenSimulateWord (i, F.equalPlaintextsTripleWord (i, stmtW), cW)

/-- On encodings, `equalPlaintextsSimulateWord` computes `equalPlaintextsSimulator`. -/
theorem eval_equalPlaintextsSimulateWord (i : ℕ × F.Desc)
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (c : ZMod (F.order i.2)) :
    ProbComp.eval (F.equalPlaintextsSimulateWord
        (i, F.equalPlaintextsEncoding.statement i y, F.equalPlaintextsEncoding.challenge i c)) =
      (ProbComp.eval (F.equalPlaintextsSimulator i y c)).map
        (Prod.map (F.equalPlaintextsEncoding.commitment i)
          (F.equalPlaintextsEncoding.response i)) := by
  rw [equalPlaintextsSimulateWord, F.equalPlaintextsTripleWord_realized]
  exact F.eval_chaumPedersenSimulateWord i (equalPlaintextsTriple y) c

/-- `equalPlaintextsSimulateWord` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_equalPlaintextsSimulateWord :
    IsPPTOn (encProd (encProd encUnary F.encDesc) (encProd encBits encBits))
      (encProd encBits encBits) F.equalPlaintextsSimulateWord := by
  have _ := F.isPPTOn_chaumPedersenSimulateWord
  realize_ppt [equalPlaintextsSimulateWord]

/-- `equalPlaintextsSimulator` is uniform strict PPT, certified by `equalPlaintextsSimulateWord`. -/
theorem isPPT_equalPlaintextsSimulator :
    Simulator.IsPPT F.equalPlaintextsEncoding F.equalPlaintextsSimulator :=
  .of_word F.isPPTOn_equalPlaintextsSimulateWord
    fun i y c => (F.eval_equalPlaintextsSimulateWord i y c).symm

/-- `equalPlaintextsSimulator` realizes the perfect Chaum–Pedersen simulator on
`equalPlaintextsTriple` up to `1 / 2 ^ n`. -/
theorem simulatorRealizedBy_equalPlaintextsSimulator :
    SimulatorRealizedBy
      (fun i : ℕ × F.Desc => fun y c =>
        linearSimulate
          (fun s : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2 =>
            (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2)).prod
              (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) s.1))
          Prod.snd (Function.Embedding.refl _) (equalPlaintextsTriple y) c)
      F.equalPlaintextsSimulator (fun i => 1 / 2 ^ i.1) :=
  fun i y c => F.simulatorRealizedBy_chaumPedersenSimulator i (equalPlaintextsTriple y) c

private theorem efficientSpecialHVZK_equalPlaintexts_ideal :
    EfficientSpecialHVZK F.equalPlaintextsFamily
      (fun i β y => equalPlaintextsRelation (F.generator i.2) β y) F.equalPlaintextsEncoding
      (fun i y c =>
        linearSimulate
          (fun s : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2 =>
            (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2)).prod
              (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) s.1))
          Prod.snd (Function.Embedding.refl _) (equalPlaintextsTriple y) c)
      (fun i => 1 / 2 ^ i.1) :=
  F.efficientSpecialHVZK_chaumPedersen_ideal.comap (fun _ _ _ h => h)
    F.computableInPolyTime_equalPlaintextsTripleWord F.equalPlaintextsTripleWord_realized

/-- Every output of `equalPlaintextsSimulator` is an accepting conversation (error `0`). -/
theorem accepts_equalPlaintextsSimulator (i : ℕ × F.Desc)
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (c : ZMod (F.order i.2)) :
    (ProbComp.eval (F.equalPlaintextsSimulator i y c)).toOuterMeasure
      {tz | (F.equalPlaintextsFamily i).Accepts y tz.1 c tz.2} = 1 :=
  F.accepts_chaumPedersenSimulator i (equalPlaintextsTriple y) c

/-- On valid pairs, honest transcripts of `equalPlaintextsProbFamily` and outputs of
`equalPlaintextsSimulator` are within statistical distance `2 / 2 ^ n`. -/
theorem closeTo_transcript_equalPlaintextsProbFamily_simulator (i : ℕ × F.Desc)
    {β : ZMod (F.order i.2)}
    {y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)}
    (hxy : equalPlaintextsRelation (F.generator i.2) β y) (c : ZMod (F.order i.2)) :
    CloseTo ((F.equalPlaintextsProbFamily i).transcript β y c)
      (ProbComp.eval (F.equalPlaintextsSimulator i y c)) (2 / 2 ^ i.1) :=
  F.closeTo_transcript_chaumPedersenProbFamily_simulator i hxy c

private theorem closeTo_transcript_equalPlaintextsFamily (i : ℕ × F.Desc)
    (β : ZMod (F.order i.2))
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (c : ZMod (F.order i.2)) :
    CloseTo ((F.equalPlaintextsFamily i).transcript β y c)
      ((F.equalPlaintextsProbFamily i).transcript β y c) (1 / 2 ^ i.1 : ℝ≥0) := by
  simp only [equalPlaintextsFamily, equalPlaintextsProbFamily, SigmaProtocol.comap_transcript]
  exact F.closeTo_transcript_linearProbFamily
    (fun i (s : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2) =>
      (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2)).prod
        (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) s.1))
    (fun _ => Prod.snd) (fun _ => Function.Embedding.refl _) i β (equalPlaintextsTriple y) c

/-- Attack Game 20.4 advantage bound `≤ 2 / 2 ^ n` between `equalPlaintextsProbFamily` and
`equalPlaintextsSimulator` against every adversary (including unbounded ones). -/
theorem advantage_chvzkGame_equalPlaintextsProbFamily_le {σ : Type} (setup : ℕ → PMF F.Desc)
    (A : CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2))
      (fun i =>
        F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (fun i => F.Carrier i.2 × F.Carrier i.2) (fun i => ZMod (F.order i.2))
      (fun i => ZMod (F.order i.2)) σ) (n : ℕ) :
    Game.advantage
      (chvzkRealGame F.equalPlaintextsProbFamily
        (fun i β y => equalPlaintextsRelation (F.generator i.2) β y)
        (fun m => (setup m).map (m, ·)) A n)
      (chvzkSimGame
        (fun i β y => equalPlaintextsRelation (F.generator i.2) β y)
        (fun m => (setup m).map (m, ·)) F.equalPlaintextsSimulator A n) ≤
      2 / 2 ^ n := by
  refine (SigmaProtocol.SimulatorRealizedBy.advantage_chvzkGame_le_of_closeTo_transcript
    (P' := F.equalPlaintextsProbFamily) (εP := 1 / 2 ^ n) (εS := 1 / 2 ^ n)
    (fun i => F.efficientSpecialHVZK_equalPlaintexts_ideal.specialHVZK i)
    F.simulatorRealizedBy_equalPlaintextsSimulator
    (fun _ hi β y _ c => by
      obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
      exact F.closeTo_transcript_equalPlaintextsFamily (n, d) β y c)
    (fun _ hi => by
      obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
      simp only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat, le_refl]) A).trans_eq (by rw [← add_div, one_add_one_eq_two])

/-- **Computational special HVZK of `equalPlaintextsProbFamily`** ([BonehShoup2023],
Example 20.2, pp. 825–826, with Definition 20.6, Section 20.4.2, p. 840): relaxes exact special
HVZK (Definition 19.5(ii), impossible for strict-PPT fair-coin provers when `q` is not a power of
two) to the `2 / 2 ^ n` fair-coin transcript deviation against `equalPlaintextsSimulator`, with zero
acceptance error over any setup law. -/
theorem computationalSpecialHVZK_equalPlaintexts (setup : ℕ → PMF F.Desc) :
    ComputationalSpecialHVZK F.equalPlaintextsProbFamily
      (fun i β y => equalPlaintextsRelation (F.generator i.2) β y) F.equalPlaintextsEncoding
      (fun i => F.encScalar i.2) (fun n => (setup n).map (n, ·))
      F.equalPlaintextsSimulator (fun _ => 0) :=
  (F.simulatorRealizedBy_equalPlaintextsSimulator.computationalSpecialHVZK_of_accepts
    (fun i => F.efficientSpecialHVZK_equalPlaintexts_ideal.specialHVZK i)
    F.isPPT_equalPlaintextsSimulator
    (fun i y c => by rw [F.accepts_equalPlaintextsSimulator i y c, tsub_zero])
    (exists_negligible_inv_two_pow_map setup)).of_closeTo_transcript
    (P' := F.equalPlaintextsProbFamily) (fun _ _ _ _ _ h => h)
    ⟨fun n => (1 / 2 : ℝ≥0) ^ n, negligible_geometric (by norm_num), fun n i hi β y _ c => by
      obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
      simpa only [one_div_pow] using F.closeTo_transcript_equalPlaintextsFamily (n, d) β y c⟩

/-! ### Fair-coin Fiat–Shamir ROM NIZK completeness and concrete zero-knowledge step -/

/-- Single-instance lazy-ROM completeness for fair-coin `equalPlaintextsProbFamily` Fiat–Shamir
NIZK proofs. -/
theorem equalPlaintextsProbFamily_fiatShamirNIZK_complete (i : ℕ × F.Desc)
    {β : ZMod (F.order i.2)}
    {y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)}
    (hxy : equalPlaintextsRelation (F.generator i.2) β y)
    (cache : List (((F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) ×
      (F.Carrier i.2 × F.Carrier i.2)) × (F.Carrier i.2 × F.Carrier i.2)) × ZMod (F.order i.2))) :
    (do
      let coins ← (F.equalPlaintextsProbFamily i).commit β y
      let (prf, cache') ← (interpret (ROMSignature.oracle (ZMod (F.order i.2)))
        (fiatShamirNIZKProve (F.equalPlaintextsProbFamily i) β y coins)).run cache
      let (acc, _) ← (interpret (ROMSignature.oracle (ZMod (F.order i.2)))
        (fiatShamirNIZKVerify (F.equalPlaintextsProbFamily i) y prf)).run cache'
      return acc) = PMF.pure true :=
  fiatShamirNIZK_complete (F.equalPlaintextsProbFamily_complete i) hxy cache

private theorem closeTo_fiatShamirNIZKRealGame_equalPlaintextsProbFamily (i : ℕ × F.Desc)
    (valid : ZMod (F.order i.2) →
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) → Bool)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod (F.order i.2))
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2))) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    CloseTo (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
      (fiatShamirNIZKRealGame (equalPlaintexts (Function.Embedding.refl _) (F.generator i.2))
        valid D) ((Qp * (1 / 2 ^ i.1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  simpa only [fiatShamirNIZKRealGame, runWith_eq_run_interpret, ← PMF.bind_pure_comp, pmf_norm,
    ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
    ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] using
    (hD.1.closeTo_runWith (ε := ((1 / 2 ^ i.1 : ℝ≥0) : ℝ≥0∞))
      (left := nizkRealHandler (F.equalPlaintextsProbFamily i) valid)
      (right := nizkRealHandler (equalPlaintexts (Function.Embedding.refl _) (F.generator i.2))
        valid)
      (fun q _ => by
        rcases q with ⟨β, y⟩ | _
        · simp only [Sum.elim_inl, Nat.cast_one, one_mul, nizkRealHandler,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
          split_ifs
          · refine CloseTo.bind_left ?_ _
            simpa only [equalPlaintextsProbFamily, equalPlaintexts, SigmaProtocol.comap,
              chaumPedersenProbFamily, chaumPedersen, linearProbFamily, linearProbCommit, linear,
              pmf_norm, LinearMap.prod_apply, Function.prod, LinearMap.toSpanSingleton_apply,
              equalPlaintextsTriple] using (F.closeTo_uniform_sampleExp i.1 i.2).symm.map
                (fun r : ZMod (F.order i.2) => ((r • F.generator i.2, r • y.1), r))
          · exact (CloseTo.refl _).mono zero_le
        · simp only [Sum.elim_inr, Nat.cast_zero, zero_mul]
          exact CloseTo.refl _) []).map Prod.fst

/-- Concrete query-bounded step toward [BonehShoup2023], Theorem 20.3 (not the cited asymptotic
niZK theorem, Definition 20.5, which remains open in `#5293`/`#5767`): single-instance adaptive
multi-theorem ROM zero-knowledge bound `Qp * (Qp + Qro) / q + Qp / 2 ^ n` for the fair-coin prover
`equalPlaintextsProbFamily` over `F`, using the uncertified `OracleComp` simulator `nizkSimProve`
(`linearSimulate`, not `equalPlaintextsSimulator`). -/
theorem equalPlaintextsProbFamily_advantage_fiatShamirNIZKRealGame_simGame_le (i : ℕ × F.Desc)
    (valid : ZMod (F.order i.2) →
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) → Bool)
    (hvalid : ∀ β y, valid β y = true → equalPlaintextsRelation (F.generator i.2) β y)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod (F.order i.2))
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2))) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    (Game.advantage
      (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
      (fiatShamirNIZKSimGame (fun y c =>
        linearSimulate
          (fun s : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2 =>
            (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2)
              (F.generator i.2)).prod
              (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) s.1))
          Prod.snd (Function.Embedding.refl _) (equalPlaintextsTriple y) c) valid D) : ℝ) ≤
      Qp * (Qp + Qro) / F.order i.2 + Qp / 2 ^ i.1 := by
  have hprob :
      (Game.advantage (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
        (fiatShamirNIZKRealGame (equalPlaintexts (Function.Embedding.refl _) (F.generator i.2))
          valid D) : ℝ) ≤ (Qp : ℝ) / 2 ^ i.1 := by
    simpa [NNReal.coe_mul, div_eq_mul_inv] using NNReal.coe_le_coe.mpr
      (Game.closeTo_iff_advantage_le.mp
        (F.closeTo_fiatShamirNIZKRealGame_equalPlaintextsProbFamily i valid hD))
  game_trans using [hprob, equalPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le
    (ι := Function.Embedding.refl _) (F.generator_ne_zero i.2) valid hvalid hD]

end PrimeOrderGroupFamily

/-! ### Word-level re-encryption and honest-proof indistinguishability under DDH -/

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Guessing-stage input for `WordEqualPlaintextsReencryptAdversary`: the saved state word, group
parameters, public key word, both ciphertext words, and the equal-plaintexts proof words. -/
structure WordEqualPlaintextsReencryptGuessInput where
  /-- Saved state word from stage 1. -/
  state : List Bool
  /-- Group parameters. -/
  desc : F.Desc
  /-- Public key word. -/
  pk : List Bool
  /-- First ciphertext words. -/
  ct₀ : WordElGamalCiphertext
  /-- Challenge/re-encrypted ciphertext words. -/
  ct₁ : WordElGamalCiphertext
  /-- Equal-plaintexts proof words. -/
  proof : WordEqualPlaintextsProof

/-- Word encoding of `WordEqualPlaintextsReencryptGuessInput` via `enc_structure`. -/
enc_structure encWordEqualPlaintextsReencryptGuessInput (F : DecodablePrimeOrderGroupFamily) :
    WordEqualPlaintextsReencryptGuessInput F where
  state : encBits,
  desc : F.encDesc,
  pk : encBits,
  ct₀ : encWordElGamalCiphertext,
  ct₁ : encWordElGamalCiphertext,
  proof : encWordEqualPlaintextsProof

/-- A two-stage uniform adversary distinguishing an honest ElGamal re-encryption plus an honest
fair-coin `equalPlaintexts` proof from an independent random ciphertext pair plus a simulated
proof. -/
structure WordEqualPlaintextsReencryptAdversary where
  /-- Stage 1: given `(n, d, pkW)`, choose a ciphertext word pair `ct₀` and saved state. -/
  choose : ℕ → F.Desc × List Bool → ProbComp (WordElGamalCiphertext × List Bool)
  /-- Stage 2: given `(n, input)`, output a distinguishing bit. -/
  guess : ℕ → WordEqualPlaintextsReencryptGuessInput F → ProbComp Bool

variable {F} in
/-- Uniform strict-PPT admissibility for `WordEqualPlaintextsReencryptAdversary`. -/
@[expose] def WordEqualPlaintextsReencryptAdversary.IsPPT
    (A : WordEqualPlaintextsReencryptAdversary F) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encBits))
      (encProd encWordElGamalCiphertext encBits) (fun x => A.choose x.1 x.2) ∧
    IsPPTOn (encProd encUnary (encWordEqualPlaintextsReencryptGuessInput F)) encBool
      (fun x => A.guess x.1 x.2)

/-- Interactive honest-verifier fair-coin `equalPlaintexts` transcript on words from witness scalar
`βNat`, sampling a fresh random challenge `c ← sampleExp n d` (not a Fiat–Shamir NIZK hash). -/
@[expose] noncomputable def reencryptHonestProof (n : ℕ) (d : F.Desc)
    (stmt : WordEqualPlaintextsStatement) (βNat : ℕ) :
    ProbComp WordEqualPlaintextsProof := do
  let com ← F.equalPlaintextsCommitWord ((n, d), encWordEqualPlaintextsStatement stmt)
  let c ← F.sampleExp n d
  let cW := (c % F.order d).bits
  let zW := F.schnorrRespondBits (d, (βNat % F.order d).bits, com.2, cW)
  return ⟨undelimit com.1, dropDelimited com.1, cW, zW⟩

/-- Witness-free simulated interactive `equalPlaintexts` transcript on words using
`equalPlaintextsSimulateWord`, sampling a fresh random challenge `c ← sampleExp n d` (not a
Fiat–Shamir NIZK hash). -/
@[expose] noncomputable def reencryptSimProof (n : ℕ) (d : F.Desc)
    (stmt : WordEqualPlaintextsStatement) : ProbComp WordEqualPlaintextsProof := do
  let c ← F.sampleExp n d
  let cW := (c % F.order d).bits
  let tz ← F.equalPlaintextsSimulateWord ((n, d), encWordEqualPlaintextsStatement stmt, cW)
  return ⟨undelimit tz.1, dropDelimited tz.1, cW, tz.2⟩

/-- **Original** word-level ElGamal ciphertext re-encryption experiment (real world, not cited
from `[BonehShoup2023]`): draws `α ← sampleExp`, lets `A.choose` pick `ct₀`, aborts with `false`
if `ct₀` has non-canonical components, re-encrypts `ct₀` with `β ← sampleExp`, runs the
interactive honest-verifier fair-coin prover on witness `-β` with a fresh challenge
`c ← sampleExp n d`, and passes `(ct₀, ct₁, proof)` to `A.guess`. -/
@[expose] noncomputable def equalPlaintextsReencryptRealGame (setup : ℕ → PMF F.Desc)
    (A : WordEqualPlaintextsReencryptAdversary F) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let α ← F.sampleExp n d
    let pk := (α : ZMod (F.order d)) • F.generator d
    let pkW := F.encode d pk
    let (ct₀, state) ← A.choose n (d, pkW)
    if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
      let β ← F.sampleExp n d
      let ct₁ : WordElGamalCiphertext :=
        ⟨F.add (d, ct₀.v, F.encode d ((β : ZMod (F.order d)) • F.generator d)),
          F.add (d, ct₀.e, F.encode d ((β : ZMod (F.order d)) • pk))⟩
      let proof ←
        reencryptHonestProof F n d ⟨pkW, ct₀, ct₁⟩ (F.order d - β % F.order d)
      A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩
    else
      return false

/-- **Original** word-level ElGamal ciphertext re-encryption experiment (ideal/simulated world, not
cited from `[BonehShoup2023]`): draws `α`, lets `A.choose` pick `ct₀`, checks canonical
membership, samples an independent random ciphertext pair `ct₁ = (v₁ • g, e₁ • g)` via
`sampleExp`, runs the witness-free interactive transcript simulator `reencryptSimProof`, and passes
`(ct₀, ct₁, proof)` to `A.guess`. -/
@[expose] noncomputable def equalPlaintextsReencryptSimGame (setup : ℕ → PMF F.Desc)
    (A : WordEqualPlaintextsReencryptAdversary F) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let α ← F.sampleExp n d
    let pkW := F.encode d ((α : ZMod (F.order d)) • F.generator d)
    let (ct₀, state) ← A.choose n (d, pkW)
    if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
      let v₁ ← F.sampleExp n d
      let e₁ ← F.sampleExp n d
      let ct₁ : WordElGamalCiphertext :=
        ⟨F.encode d ((v₁ : ZMod (F.order d)) • F.generator d),
          F.encode d ((e₁ : ZMod (F.order d)) • F.generator d)⟩
      let proof ← reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩
      A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩
    else
      return false

/-- Typed `DDH` distinguisher built from `WordEqualPlaintextsReencryptAdversary`: shifts `ct₀` by
`(u₁, u₂)` and simulates the interactive transcript without a witness. -/
@[expose] noncomputable def equalPlaintextsReencryptToDDH
    (A : WordEqualPlaintextsReencryptAdversary F) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher := fun n d pk u₁ u₂ => do
  let pkW := F.encode d pk
  let (ct₀, state) ← A.choose n (d, pkW)
  if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
    let ct₁ : WordElGamalCiphertext :=
      ⟨F.add (d, ct₀.v, F.encode d u₁), F.add (d, ct₀.e, F.encode d u₂)⟩
    let proof ← reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩
    A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩
  else
    return false

@[fun_prop] private theorem computableInPolyTime_bits_mod {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {c : α → ℕ} (hd : ComputableInPolyTime d enc F.encDesc)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => (c a % F.order (d a)).bits) enc encBits :=
  (ComputableInPolyTime.binary_mod' hc
    (F.toPrimeOrderGroupFamily.computableInPolyTime_order_comp hd)).encoding_comp

/-- `equalPlaintextsReencryptToDDH` preserves uniform strict PPT. -/
theorem isPPT_equalPlaintextsReencryptToDDH {A : WordEqualPlaintextsReencryptAdversary F}
    (hA : A.IsPPT) : (F.equalPlaintextsReencryptToDDH A).IsPPT := by
  rcases hA with ⟨_, _⟩
  realize_ppt [DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith, equalPlaintextsReencryptToDDH,
    reencryptSimProof]

private theorem encScalar_sub_val_mod (d : F.Desc) (β : ZMod (F.order d)) :
    ((F.order d - β.val) % F.order d).bits = F.encScalar d (-β) := by
  simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply]
  congr 1
  by_cases h0 : β = 0
  · simp [h0]
  · have : NeZero β := ⟨h0⟩
    rw [ZMod.val_neg_of_ne_zero β,
      Nat.mod_eq_of_lt (Nat.sub_lt (F.prime_order d).pos (ZMod.val_pos.mpr h0))]

private theorem reencryptProof_closeTo (n : ℕ) (d : F.Desc)
    (pk : F.Carrier d) (ct₀ : F.Carrier d × F.Carrier d) (β : ℕ) :
    let βZ : ZMod (F.order d) := β
    let pkW := F.encode d pk
    let ct₀W : WordElGamalCiphertext := ⟨F.encode d ct₀.1, F.encode d ct₀.2⟩
    let ct₁ : F.Carrier d × F.Carrier d := (ct₀.1 + βZ • F.generator d, ct₀.2 + βZ • pk)
    let ct₁W : WordElGamalCiphertext := ⟨F.encode d ct₁.1, F.encode d ct₁.2⟩
    CloseTo
      (ProbComp.eval (reencryptHonestProof F n d ⟨pkW, ct₀W, ct₁W⟩ (F.order d - β % F.order d)))
      (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀W, ct₁W⟩))
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro βZ pkW ct₀W ct₁ ct₁W
  simp only [reencryptHonestProof, reencryptSimProof, pmf_norm]
  peel_binds c
  have hc : F.equalPlaintextsEncoding.challenge (n, d) (c : ZMod (F.order d)) =
      (c % F.order d).bits := by
    simp [equalPlaintextsEncoding, Encoding.withStatement, chaumPedersenEncoding, encScalar,
      ZMod.val_natCast]
  rw [show encWordEqualPlaintextsStatement ⟨pkW, ct₀W, ct₁W⟩ =
    F.equalPlaintextsEncoding.statement (n, d) (pk, ct₀, ct₁) from rfl,
    ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  convert (F.closeTo_transcript_equalPlaintextsProbFamily_simulator (n, d)
    (equalPlaintextsRelation_reencrypt (F.generator d) pk ct₀ βZ) (c : ZMod (F.order d))).map
    fun tz => WordEqualPlaintextsProof.mk (F.encode d tz.1.1) (F.encode d tz.1.2)
      (c % F.order d).bits (F.encScalar d tz.2) using 1
  · rw [F.eval_equalPlaintextsCommitWord (n, d) (-βZ) (pk, ct₀, ct₁), PMF.bind_map,
      ← PMF.bind_pure_comp]
    simp only [equalPlaintextsCommit, equalPlaintextsProbFamily, linearProbFamily,
      SigmaProtocol.transcript, SigmaProtocol.comap, chaumPedersenProbFamily, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, r⟩ => ?_)
    simp only [equalPlaintextsEncoding, Encoding.withStatement, chaumPedersenEncoding,
      encodeEmbedding, Function.Embedding.coeFn_mk, Prod.map_apply, undelimit_encProd,
      dropDelimited_encProd, ← ZMod.val_natCast (n := F.order d) β, encScalar_sub_val_mod]
    rw [← hc, F.schnorrRespondBits_equalPlaintexts (n, d) (-(β : ZMod (F.order d))) (pk, ct₀, ct₁)
      r (c : ZMod (F.order d))]
    rfl
  · rw [← hc, F.eval_equalPlaintextsSimulateWord, PMF.bind_map, ← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, _⟩ => ?_)
    simp only [Function.comp_def, Prod.map_apply, equalPlaintextsEncoding, Encoding.withStatement,
      chaumPedersenEncoding, encodeEmbedding, Function.Embedding.coeFn_mk, undelimit_encProd,
      dropDelimited_encProd]

private noncomputable def reencryptSimBody (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) (pk : F.Carrier d) (u₁ u₂ : F.Carrier d) : Game :=
  let pkW := F.encode d pk
  (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
    if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
      let ct₁ : WordElGamalCiphertext :=
        ⟨F.add (d, ct₀.v, F.encode d u₁), F.add (d, ct₀.e, F.encode d u₂)⟩
      (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩)).bind fun proof =>
        ProbComp.eval (A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩)
    else
      PMF.pure false

private theorem reencryptReal_simHop_le (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        let pk := (α : ZMod (F.order d)) • F.generator d
        let pkW := F.encode d pk
        (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
          if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
            (ProbComp.eval (F.sampleExp n d)).bind fun β =>
              let ct₁ : WordElGamalCiphertext :=
                ⟨F.add (d, ct₀.v, F.encode d ((β : ZMod (F.order d)) • F.generator d)),
                  F.add (d, ct₀.e, F.encode d ((β : ZMod (F.order d)) • pk))⟩
              (ProbComp.eval (reencryptHonestProof F n d ⟨pkW, ct₀, ct₁⟩
                (F.order d - β % F.order d))).bind fun proof =>
                  ProbComp.eval (A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩)
          else
            PMF.pure false)
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleExp n d)).bind fun β =>
          reencryptSimBody F A n d ((α : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • ((α : ZMod (F.order d)) • F.generator d))) ≤
      2 / 2 ^ n := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  dsimp only [reencryptSimBody]
  peel_binds α p
  rcases p with ⟨⟨vW, eW⟩, state⟩
  split_ifs with hv
  · simp only [Bool.and_eq_true] at hv
    obtain ⟨v₀, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hv.1
    obtain ⟨e₀, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hv.2
    peel_binds β
    simp only [F.add_encode]
    exact (reencryptProof_closeTo F n d
      ((α : ZMod (F.order d)) • F.generator d) (v₀, e₀) β).bind_left _
  · rw [PMF.bind_const]
    exact (CloseTo.refl _).mono zero_le

private noncomputable def reencryptGuessTail (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) (pkW : List Bool) (ct₀ : WordElGamalCiphertext) (state : List Bool)
    (gv ge : F.Carrier d) : Game :=
  let ct₁ : WordElGamalCiphertext := ⟨F.encode d gv, F.encode d ge⟩
  (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩)).bind fun proof =>
    ProbComp.eval (A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩)

private noncomputable def reencryptSimTail (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) (exact : Bool) (α : ZMod (F.order d)) : Game :=
  let pkW := F.encode d (α • F.generator d)
  (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
    if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
      if exact then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ : ZMod (F.order d) =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ : ZMod (F.order d) =>
            reencryptGuessTail F A n d pkW ct₀ state (v₁ • F.generator d) (e₁ • F.generator d)
      else
        (ProbComp.eval (F.sampleExp n d)).bind fun v₁ =>
          (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
            reencryptGuessTail F A n d pkW ct₀ state
              ((v₁ : ZMod (F.order d)) • F.generator d)
              ((e₁ : ZMod (F.order d)) • F.generator d)
    else
      PMF.pure false

private theorem reencryptSim_ddhRandom_eq (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    ProbComp.eval
      (ddhRandomExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (F.reencryptSimTail A n d true) := by
  simp only [eval_ddhRandomExperiment, equalPlaintextsReencryptToDDH, pmf_norm,
    apply_ite ProbComp.eval]
  peel_binds α
  simp only [reencryptSimTail, ↓reduceIte]
  peel_binds p
  rcases p with ⟨⟨vW, eW⟩, state⟩
  split_ifs with hv
  · simp only [Bool.and_eq_true] at hv
    obtain ⟨v₀, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hv.1
    obtain ⟨e₀, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hv.2
    simp only [F.add_encode, add_comm v₀, add_comm e₀]
    refine (F.toPrimeOrderGroupFamily.uniform_smul_generator_add d v₀
      (fun gv => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ =>
        reencryptGuessTail F A n d _ _ state gv (e₁ • F.generator d + e₀))).trans ?_
    peel_binds v₁
    exact F.toPrimeOrderGroupFamily.uniform_smul_generator_add d e₀
      (reencryptGuessTail F A n d _ _ state (v₁ • F.generator d))
  · simp only [PMF.bind_const]

private theorem reencryptSim_sampleExp_le (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    Game.advantage
      (ProbComp.eval
        (ddhRandomExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)))
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        F.reencryptSimTail A n d false (α : ZMod (F.order d))) ≤
      3 / 2 ^ n := by
  rw [F.reencryptSim_ddhRandom_eq A n d, Game.advantage_comm]
  game_trans [(PMF.uniformOfFintype (ZMod (F.order d))).bind
    (F.reencryptSimTail A n d false)] using [
    F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d (F.reencryptSimTail A n d false),
    show Game.advantage _ _ ≤ 2 / 2 ^ n by
      peel_binds α
      simp only [reencryptSimTail, Bool.false_eq_true, ↓reduceIte]
      peel_binds p
      split_ifs
      · exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun v₁ e₁ =>
          reencryptGuessTail F A n d _ p.1 p.2 (v₁ • F.generator d) (e₁ • F.generator d)
      · simp only [Game.advantage_self, zero_le]]

/-- Concrete `DDH` reduction bound for word-level ElGamal ciphertext re-encryption accompanied by
an honest fair-coin `equalPlaintexts` proof: distinguishing real re-encryption + honest proof from
an independent random ciphertext pair + simulated proof exceeds the `DDH` advantage of
`equalPlaintextsReencryptToDDH A` by at most `7 / 2 ^ n`. -/
theorem advantage_equalPlaintextsReencrypt_le_ddh (setup : ℕ → PMF F.Desc)
    (A : WordEqualPlaintextsReencryptAdversary F) (n : ℕ) :
    Game.advantage (F.equalPlaintextsReencryptRealGame setup A n)
        (F.equalPlaintextsReencryptSimGame setup A n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.equalPlaintextsReencryptToDDH A) n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.equalPlaintextsReencryptToDDH A) n) +
        7 / 2 ^ n := by
  let D := F.equalPlaintextsReencryptToDDH A
  game_trans [F.toPrimeOrderGroupFamily.ddhRealGame setup D n,
    F.toPrimeOrderGroupFamily.ddhRandomGame setup D n] using [
    show Game.advantage _ _ ≤ 4 / 2 ^ n by
      simp only [PrimeOrderGroupFamily.ddhRealGame_eq, equalPlaintextsReencryptRealGame,
        Game.withSetup, pmf_norm, apply_ite ProbComp.eval]
      peel_binds d
      game_trans using [F.reencryptReal_simHop_le A n d, show Game.advantage _ _ ≤ 2 / 2 ^ n by
        rw [eval_ddhRealExperiment]
        simpa only [D, equalPlaintextsReencryptToDDH, reencryptSimBody, pmf_norm,
          apply_ite ProbComp.eval, smul_smul, mul_comm] using
          F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun α β =>
            reencryptSimBody F A n d (α • F.generator d) (β • F.generator d)
              (β • (α • F.generator d))],
    le_rfl,
    show Game.advantage _ _ ≤ 3 / 2 ^ n by
      simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, equalPlaintextsReencryptSimGame,
        Game.withSetup, pmf_norm, apply_ite ProbComp.eval]
      peel_binds d
      exact F.reencryptSim_sampleExp_le A n d]

/-- **Original re-encryption + interactive honest-verifier proof witness security under `DDH`**
(not cited from `[BonehShoup2023]`): for any decodable prime-order group family satisfying
`DDH setup`, no uniform strict-PPT adversary distinguishes a re-encrypted ElGamal ciphertext paired
with an interactive honest-verifier fair-coin `equalPlaintexts` transcript (`c ← sampleExp n d`, not
a Fiat–Shamir NIZK proof) from an independent random ciphertext pair paired with a simulated
transcript. -/
theorem DDH.equalPlaintextsReencrypt {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {A : WordEqualPlaintextsReencryptAdversary F} (hA : A.IsPPT) :
    Negligible fun n =>
      Game.advantage (F.equalPlaintextsReencryptRealGame setup A n)
        (F.equalPlaintextsReencryptSimGame setup A n) := by
  have := hDDH _ (F.isPPT_equalPlaintextsReencryptToDDH hA)
  negligible using F.advantage_equalPlaintextsReencrypt_le_ddh setup A

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
