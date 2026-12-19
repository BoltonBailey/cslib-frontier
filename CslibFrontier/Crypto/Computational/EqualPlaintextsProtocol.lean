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
  intro β y hxy t
  rcases y with ⟨u, ct₀, ct₁⟩
  have hinj : ∀ (x : ZMod q) (s : G × G × G),
      ((LinearMap.toSpanSingleton (ZMod q) G g).prod
        (LinearMap.toSpanSingleton (ZMod q) G s.1)) x = s.2 →
      Function.Injective ((LinearMap.toSpanSingleton (ZMod q) G g).prod
        (LinearMap.toSpanSingleton (ZMod q) G s.1)) := fun _ _ _ r₁ r₂ h =>
    smul_left_injective (ZMod q) hg (Prod.mk.inj h).1
  simpa [equalPlaintexts, chaumPedersen, SigmaProtocol.comap, equalPlaintextsTriple,
    ZMod.card] using
    linear_unpredictableCommitments_of_injective _ Prod.snd ι hinj β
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
  · have hall : ∀ x : G, x = 0 := fun x => by obtain ⟨β, rfl⟩ := hg x; simp [hgne]
    have hadm : ∀ y, admissible y = false := by
      rintro ⟨u, ct₀, ct₁⟩
      cases h : admissible (u, ct₀, ct₁)
      · rfl
      · exact False.elim (hfalse u ct₀ ct₁ h ⟨0, 0, 0,
          Prod.ext (by simp [hall _]) (by simp [hall _]),
          Prod.ext (by simp [hall _]) (by simp [hall _])⟩)
    have hzero :
        (Game.succProbability
          (fiatShamirNIZKRealExtGameOn admissible (equalPlaintexts ι g) valid A) : ℝ) = 0 := by
      simp [fiatShamirNIZKRealExtGameOn, hadm, Game.succProbability]
    rw [hzero]
    positivity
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
    dropDelimited_encProd, encBits_apply, wordSub_encode,
    equalPlaintextsTriple, chaumPedersenEncoding]
  simp only [encProd_apply, encBits_apply, encodeEmbedding,
    Function.Embedding.coeFn_mk]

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

/-- Deterministic polynomial-time word verifier for `equalPlaintexts`. -/
@[expose] def equalPlaintextsVerifyWord :
    (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool → Bool
  | (i, stmtW, rest) => F.chaumPedersenVerifyWord (i, F.equalPlaintextsTripleWord (i, stmtW), rest)

/-- `equalPlaintextsVerifyWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_equalPlaintextsVerifyWord :
    ComputableInPolyTime F.equalPlaintextsVerifyWord
      (encProd F.equalPlaintextsEncoding.index
        (encProd encBits (encProd encBits (encProd encBits encBits)))) encBool := by
  have _ := F.computableInPolyTime_chaumPedersenVerifyWord
  realize_ppt [equalPlaintextsVerifyWord, equalPlaintextsEncoding, chaumPedersenEncoding]

/-- `equalPlaintextsVerifyWord` realizes verification for `equalPlaintextsProbFamily` on
encodings. -/
theorem verifierRealizedBy_equalPlaintextsVerifyWord :
    VerifierRealizedBy F.equalPlaintextsProbFamily F.equalPlaintextsEncoding
      F.equalPlaintextsVerifyWord := by
  intro i y t c z
  simp only [equalPlaintextsVerifyWord, equalPlaintextsTripleWord_realized]
  exact F.verifierRealizedBy_chaumPedersenVerifyWord i (equalPlaintextsTriple y) t c z

/-- **Efficient verifier for `equalPlaintextsProbFamily`**, certified by
`equalPlaintextsVerifyWord`. -/
theorem efficientVerifier_equalPlaintextsProb :
    EfficientVerifier F.equalPlaintextsProbFamily F.equalPlaintextsEncoding :=
  ⟨F.equalPlaintextsVerifyWord, F.computableInPolyTime_equalPlaintextsVerifyWord,
    F.verifierRealizedBy_equalPlaintextsVerifyWord⟩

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

private theorem computationalSpecialHVZK_equalPlaintexts_ideal (setup : ℕ → PMF F.Desc) :
    ComputationalSpecialHVZK F.equalPlaintextsFamily
      (fun i β y => equalPlaintextsRelation (F.generator i.2) β y) F.equalPlaintextsEncoding
      (fun i => F.encScalar i.2) (fun n => (setup n).map (n, ·))
      F.equalPlaintextsSimulator (fun _ => 0) :=
  F.simulatorRealizedBy_equalPlaintextsSimulator.computationalSpecialHVZK_of_accepts
    (fun i => (F.efficientSpecialHVZK_equalPlaintexts_ideal.specialHVZK i))
    F.isPPT_equalPlaintextsSimulator
    (fun i y c => by rw [F.accepts_equalPlaintextsSimulator i y c, tsub_zero])
    (exists_negligible_inv_two_pow_map setup)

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
  refine
    (F.simulatorRealizedBy_equalPlaintextsSimulator.advantage_chvzkGame_le_of_closeTo_transcript
      (P' := F.equalPlaintextsProbFamily) (εP := 1 / 2 ^ n) (εS := 1 / 2 ^ n)
      (fun i => F.efficientSpecialHVZK_equalPlaintexts_ideal.specialHVZK i)
      (fun i hi β y _ c => ?_) (fun i hi => ?_) A).trans_eq ?_
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact F.closeTo_transcript_equalPlaintextsFamily (n, d) β y c
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    dsimp only
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  · ext
    push_cast
    ring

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
  (F.computationalSpecialHVZK_equalPlaintexts_ideal setup).of_closeTo_transcript
    (P' := F.equalPlaintextsProbFamily)
    (fun _ _ _ _ _ h => h)
    ⟨fun n => (1 / 2 : ℝ≥0) ^ n, negligible_geometric (by norm_num), fun n i hi β y _ c => by
      obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
      simpa only [one_div_pow] using
        F.closeTo_transcript_equalPlaintextsFamily (n, d) β y c⟩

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
      (fiatShamirNIZKRealGame (F.equalPlaintextsFamily i) valid D)
      ((Qp * (1 / 2 ^ i.1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hcommit (β : ZMod (F.order i.2))
      (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) :
      CloseTo ((F.equalPlaintextsProbFamily i).commit β y)
        ((F.equalPlaintextsFamily i).commit β y) ((1 / 2 ^ i.1 : ℝ≥0) : ℝ≥0∞) := by
    have h := ((F.closeTo_uniform_sampleExp i.1 i.2).symm).map
      (fun r : ZMod (F.order i.2) => ((r • F.generator i.2, r • y.1), r))
    simp only [PMF.map_comp, Function.comp_def] at h
    simp only [equalPlaintextsProbFamily, equalPlaintextsFamily, SigmaProtocol.comap,
      chaumPedersenProbFamily, chaumPedersenFamily, chaumPedersen, linearProbFamily,
      linearProbCommit, linear, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
      LinearMap.prod_apply]
    exact h
  have hrun :
      CloseTo
        (runWith (nizkRealHandler (F.equalPlaintextsProbFamily i) valid) D [])
        (runWith (nizkRealHandler (F.equalPlaintextsFamily i) valid) D [])
        ((Qp : ℝ≥0∞) * ((1 / 2 ^ i.1 : ℝ≥0) : ℝ≥0∞)) :=
    hD.1.closeTo_runWith (ε := ((1 / 2 ^ i.1 : ℝ≥0) : ℝ≥0∞)) (fun q cache => by
      rcases q with ⟨β, y⟩ | yt
      · by_cases hv : valid β y = true
        · simp only [Sum.elim_inl, Nat.cast_one, one_mul, nizkRealHandler, hv, ↓reduceIte,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
          exact (hcommit β y).bind_left _
        · simp only [Sum.elim_inl, Nat.cast_one, one_mul, nizkRealHandler, hv, Bool.false_eq_true,
            ↓reduceIte]
          exact (CloseTo.refl _).mono zero_le
      · simp only [Sum.elim_inr, Nat.cast_zero, zero_mul]
        exact CloseTo.refl _) []
  simpa only [fiatShamirNIZKRealGame, runWith_eq_run_interpret, ← PMF.bind_pure_comp,
    Function.comp_def, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] using hrun.map Prod.fst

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
      (Game.advantage
        (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
        (fiatShamirNIZKRealGame
          (equalPlaintexts (Function.Embedding.refl _) (F.generator i.2)) valid D) : ℝ) ≤
        (Qp : ℝ) / 2 ^ i.1 := by
    change (Game.advantage _ (fiatShamirNIZKRealGame (F.equalPlaintextsFamily i) valid D) : ℝ) ≤ _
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
  by_cases h0 : β.val = 0
  · have hβ : β = 0 := by rw [← ZMod.natCast_zmod_val β, h0, Nat.cast_zero]
    simp [hβ]
  · have hlt := Nat.sub_lt (F.prime_order d).pos (Nat.pos_of_ne_zero h0)
    have hβ : β ≠ 0 := fun h => h0 (by simp [h])
    have : NeZero β := ⟨hβ⟩
    rw [Nat.mod_eq_of_lt hlt, ← ZMod.val_neg_of_ne_zero β]

private theorem reencryptProof_commitWord_eq (n : ℕ) (d : F.Desc)
    (pk : F.Carrier d) (ct₀ : F.Carrier d × F.Carrier d) (β : ZMod (F.order d)) (c : ℕ) :
    let ct₁ : F.Carrier d × F.Carrier d := (ct₀.1 + β • F.generator d, ct₀.2 + β • pk)
    (ProbComp.eval (F.equalPlaintextsCommitWord
        ((n, d), F.equalPlaintextsEncoding.statement (n, d) (pk, ct₀, ct₁)))).map (fun com =>
      WordEqualPlaintextsProof.mk (undelimit com.1) (dropDelimited com.1)
        (c % F.order d).bits
        (F.schnorrRespondBits (d, ((F.order d - β.val) % F.order d).bits, com.2,
          (c % F.order d).bits))) =
      ((F.equalPlaintextsProbFamily (n, d)).transcript (-β) (pk, ct₀, ct₁)
        (c : ZMod (F.order d))).map fun tz =>
          WordEqualPlaintextsProof.mk (F.encode d tz.1.1) (F.encode d tz.1.2)
            (c % F.order d).bits (F.encScalar d tz.2) := by
  intro ct₁
  have hc : F.equalPlaintextsEncoding.challenge (n, d) (c : ZMod (F.order d)) =
      (c % F.order d).bits := by
    simp [equalPlaintextsEncoding, Encoding.withStatement, chaumPedersenEncoding, encScalar,
      ZMod.val_natCast]
  rw [F.eval_equalPlaintextsCommitWord (n, d) (-β) (pk, ct₀, ct₁), PMF.map_comp]
  simp only [equalPlaintextsCommit, equalPlaintextsProbFamily, linearProbFamily,
    SigmaProtocol.transcript, SigmaProtocol.comap, chaumPedersenProbFamily, PMF.map_comp,
    Function.comp_def, equalPlaintextsEncoding, Encoding.withStatement,
    chaumPedersenEncoding, encodeEmbedding]
  refine congrArg (PMF.map · _) (funext fun ⟨⟨t₁, t₂⟩, r⟩ => ?_)
  simp only [Prod.map_apply, Function.Embedding.coeFn_mk, undelimit_encProd,
    dropDelimited_encProd, encScalar_sub_val_mod, ← hc]
  rw [F.schnorrRespondBits_equalPlaintexts (n, d) (-β) (pk, ct₀, ct₁) r (c : ZMod (F.order d))]
  rfl

private theorem reencryptProof_closeTo_at (n : ℕ) (d : F.Desc)
    (pk : F.Carrier d) (ct₀ : F.Carrier d × F.Carrier d) (β : ZMod (F.order d)) (c : ℕ) :
    let ct₁ : F.Carrier d × F.Carrier d := (ct₀.1 + β • F.generator d, ct₀.2 + β • pk)
    CloseTo
      ((ProbComp.eval (F.equalPlaintextsCommitWord
          ((n, d), F.equalPlaintextsEncoding.statement (n, d) (pk, ct₀, ct₁)))).map fun com =>
        WordEqualPlaintextsProof.mk (undelimit com.1) (dropDelimited com.1)
          (c % F.order d).bits
          (F.schnorrRespondBits (d, ((F.order d - β.val) % F.order d).bits, com.2,
            (c % F.order d).bits)))
      ((ProbComp.eval (F.equalPlaintextsSimulateWord
          ((n, d), F.equalPlaintextsEncoding.statement (n, d) (pk, ct₀, ct₁),
            (c % F.order d).bits))).map fun tz =>
        WordEqualPlaintextsProof.mk (undelimit tz.1) (dropDelimited tz.1)
          (c % F.order d).bits tz.2)
      (2 / 2 ^ n) := by
  intro ct₁
  have hrel : equalPlaintextsRelation (F.generator d) (-β) (pk, ct₀, ct₁) :=
    equalPlaintextsRelation_reencrypt (F.generator d) pk ct₀ β
  have hc : F.equalPlaintextsEncoding.challenge (n, d) (c : ZMod (F.order d)) =
      (c % F.order d).bits := by
    simp [equalPlaintextsEncoding, Encoding.withStatement, chaumPedersenEncoding, encScalar,
      ZMod.val_natCast]
  have hclose := (F.closeTo_transcript_equalPlaintextsProbFamily_simulator (n, d) hrel
    (c : ZMod (F.order d))).map
      (fun tz => WordEqualPlaintextsProof.mk (F.encode d tz.1.1) (F.encode d tz.1.2)
        (c % F.order d).bits (F.encScalar d tz.2))
  have hrhs :
      (ProbComp.eval (F.equalPlaintextsSimulateWord
          ((n, d), F.equalPlaintextsEncoding.statement (n, d) (pk, ct₀, ct₁),
            (c % F.order d).bits))).map (fun tz =>
          WordEqualPlaintextsProof.mk (undelimit tz.1) (dropDelimited tz.1)
            (c % F.order d).bits tz.2) =
        (ProbComp.eval (F.equalPlaintextsSimulator (n, d) (pk, ct₀, ct₁)
          (c : ZMod (F.order d)))).map fun tz =>
            WordEqualPlaintextsProof.mk (F.encode d tz.1.1) (F.encode d tz.1.2)
              (c % F.order d).bits (F.encScalar d tz.2) := by
    rw [← hc, F.eval_equalPlaintextsSimulateWord, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun ⟨⟨t₁, t₂⟩, z⟩ => ?_)
    simp only [Function.comp_def, Prod.map_apply, equalPlaintextsEncoding,
      Encoding.withStatement, chaumPedersenEncoding, encodeEmbedding, Function.Embedding.coeFn_mk,
      undelimit_encProd, dropDelimited_encProd]
  rw [reencryptProof_commitWord_eq, hrhs]
  exact hclose

private theorem reencryptProof_closeTo (n : ℕ) (d : F.Desc)
    (pk : F.Carrier d) (ct₀ : F.Carrier d × F.Carrier d) (β : ZMod (F.order d)) :
    let pkW := F.encode d pk
    let ct₀W : WordElGamalCiphertext := ⟨F.encode d ct₀.1, F.encode d ct₀.2⟩
    let ct₁ : F.Carrier d × F.Carrier d := (ct₀.1 + β • F.generator d, ct₀.2 + β • pk)
    let ct₁W : WordElGamalCiphertext := ⟨F.encode d ct₁.1, F.encode d ct₁.2⟩
    CloseTo
      (ProbComp.eval (reencryptHonestProof F n d ⟨pkW, ct₀W, ct₁W⟩ (F.order d - β.val)))
      (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀W, ct₁W⟩))
      (2 / 2 ^ n) := by
  intro pkW ct₀W ct₁ ct₁W
  simp only [reencryptHonestProof, reencryptSimProof, ProbComp.eval_bind, ProbComp.eval_pure]
  peel_binds c
  exact reencryptProof_closeTo_at F n d pk ct₀ β c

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
  have h1 :
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleExp n d)).bind fun β =>
          reencryptSimBody F A n d ((α : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • ((α : ZMod (F.order d)) • F.generator d))) =
      (ProbComp.eval (F.sampleExp n d)).bind fun α =>
        let pk := (α : ZMod (F.order d)) • F.generator d
        let pkW := F.encode d pk
        (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
          if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
            (ProbComp.eval (F.sampleExp n d)).bind fun β =>
              let ct₁ : WordElGamalCiphertext :=
                ⟨F.add (d, ct₀.v, F.encode d ((β : ZMod (F.order d)) • F.generator d)),
                  F.add (d, ct₀.e, F.encode d ((β : ZMod (F.order d)) • pk))⟩
              (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩)).bind fun proof =>
                ProbComp.eval (A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩)
          else
            PMF.pure false := by
    peel_binds α
    dsimp only [reencryptSimBody]
    peel_binds p
    by_cases hv : (F.isElem (d, p.1.v) && F.isElem (d, p.1.e)) = true <;>
      simp [hv, PMF.bind_const]
  rw [h1]
  refine Game.closeTo_iff_advantage_le.mp ?_
  peel_binds α p
  rcases p with ⟨ct₀, state⟩
  by_cases hv : (F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e)) = true
  · simp only [hv, ↓reduceIte]
    simp only [Bool.and_eq_true] at hv
    obtain ⟨v₀, _, hv₀⟩ := F.exists_decode_eq_some_of_isElem hv.1
    obtain ⟨e₀, _, he₀⟩ := F.exists_decode_eq_some_of_isElem hv.2
    peel_binds β
    have hct₀ : ct₀ = ⟨F.encode d v₀, F.encode d e₀⟩ := by
      cases ct₀; exact congrArg₂ WordElGamalCiphertext.mk hv₀.symm he₀.symm
    have hsub := reencryptProof_closeTo F n d ((α : ZMod (F.order d)) • F.generator d)
      (v₀, e₀) (β : ZMod (F.order d))
    dsimp only at hsub
    have hct₁ :
        (⟨F.add (d, ct₀.v, F.encode d ((β : ZMod (F.order d)) • F.generator d)),
            F.add (d, ct₀.e, F.encode d ((β : ZMod (F.order d)) •
              ((α : ZMod (F.order d)) • F.generator d)))⟩ : WordElGamalCiphertext) =
          ⟨F.encode d (v₀ + (β : ZMod (F.order d)) • F.generator d),
            F.encode d (e₀ + (β : ZMod (F.order d)) •
              ((α : ZMod (F.order d)) • F.generator d))⟩ := by
      simp [← hv₀, ← he₀, F.add_encode]
    have hval : (β : ZMod (F.order d)).val = β % F.order d := ZMod.val_natCast (n := F.order d) β
    rw [hct₀] at hct₁ ⊢
    rw [hct₁, ← hval]
    have hcoe : (((2 / 2 ^ n : ℝ≥0)) : ℝ≥0∞) = (2 : ℝ≥0∞) / 2 ^ n := by
      simp only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow]
    exact hcoe ▸ hsub.bind_left _
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono zero_le

private theorem eval_ddhReal_reencryptSimBody (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    ProbComp.eval
      (ddhRealExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β : ZMod (F.order d) =>
        reencryptSimBody F A n d (α • F.generator d) (β • F.generator d)
          (β • (α • F.generator d)) := by
  rw [eval_ddhRealExperiment]
  peel_binds α β
  simp only [equalPlaintextsReencryptToDDH, reencryptSimBody, ProbComp.eval_bind,
    apply_ite ProbComp.eval, ProbComp.eval_pure, smul_smul, mul_comm]

private theorem reencryptReal_sampleExp_le (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleExp n d)).bind fun β =>
          reencryptSimBody F A n d ((α : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • ((α : ZMod (F.order d)) • F.generator d)))
      (ProbComp.eval
        (ddhRealExperiment (F.order d) (F.generator d)
          (F.equalPlaintextsReencryptToDDH A n d))) ≤
      2 / 2 ^ n := by
  rw [eval_ddhReal_reencryptSimBody]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun α β =>
    reencryptSimBody F A n d (α • F.generator d) (β • F.generator d) (β • (α • F.generator d))

private noncomputable def reencryptGuessTail (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) (pkW : List Bool) (ct₀ : WordElGamalCiphertext) (state : List Bool)
    (v₁ e₁ : ZMod (F.order d)) : Game :=
  let ct₁ : WordElGamalCiphertext :=
    ⟨F.encode d (v₁ • F.generator d), F.encode d (e₁ • F.generator d)⟩
  (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩)).bind fun proof =>
    ProbComp.eval (A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩)

private theorem eval_ddhRandom_reencryptSimBody (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    ProbComp.eval
      (ddhRandomExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ : ZMod (F.order d) =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ : ZMod (F.order d) =>
          reencryptSimBody F A n d (α • F.generator d) (v₁ • F.generator d)
            (e₁ • F.generator d) := by
  rw [eval_ddhRandomExperiment]
  peel_binds α v₁ e₁
  simp only [equalPlaintextsReencryptToDDH, reencryptSimBody, ProbComp.eval_bind,
    apply_ite ProbComp.eval, ProbComp.eval_pure]

private theorem reencryptSim_ddhRandom_eq (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    ProbComp.eval
      (ddhRandomExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
      let pkW := F.encode d (α • F.generator d)
      (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
        if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ : ZMod (F.order d) =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ : ZMod (F.order d) =>
              reencryptGuessTail F A n d pkW ct₀ state v₁ e₁
        else
          PMF.pure false := by
  rw [eval_ddhRandom_reencryptSimBody]
  peel_binds α
  simp_rw [reencryptSimBody]
  peel_binds p
  rcases p with ⟨ct₀, state⟩
  by_cases hv : (F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e)) = true
  · simp only [hv, ↓reduceIte]
    simp only [Bool.and_eq_true] at hv
    obtain ⟨v₀, _, hv₀⟩ := F.exists_decode_eq_some_of_isElem hv.1
    obtain ⟨e₀, _, he₀⟩ := F.exists_decode_eq_some_of_isElem hv.2
    have hmask₁ :
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ =>
            let ct₁ : WordElGamalCiphertext :=
              ⟨F.add (d, ct₀.v, F.encode d (v₁ • F.generator d)),
                F.add (d, ct₀.e, F.encode d (e₁ • F.generator d))⟩
            (ProbComp.eval (reencryptSimProof F n d
              ⟨F.encode d (α • F.generator d), ct₀, ct₁⟩)).bind fun proof =>
              ProbComp.eval (A.guess n ⟨state, d, F.encode d (α • F.generator d),
                ct₀, ct₁, proof⟩)) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ =>
            let ct₁ : WordElGamalCiphertext :=
              ⟨F.encode d (v₁ • F.generator d),
                F.add (d, ct₀.e, F.encode d (e₁ • F.generator d))⟩
            (ProbComp.eval (reencryptSimProof F n d
              ⟨F.encode d (α • F.generator d), ct₀, ct₁⟩)).bind fun proof =>
              ProbComp.eval (A.guess n ⟨state, d, F.encode d (α • F.generator d),
                ct₀, ct₁, proof⟩) := by
      refine congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun e₁ => ?_)
      simpa only [← hv₀, F.add_encode, add_comm v₀] using
        F.toPrimeOrderGroupFamily.uniform_smul_generator_add d v₀ fun gv =>
          let ct₁ : WordElGamalCiphertext :=
            ⟨F.encode d gv, F.add (d, ct₀.e, F.encode d (e₁ • F.generator d))⟩
          (ProbComp.eval (reencryptSimProof F n d ⟨F.encode d (α • F.generator d), ct₀, ct₁⟩)).bind
            fun proof => ProbComp.eval (A.guess n ⟨state, d, F.encode d (α • F.generator d),
              ct₀, ct₁, proof⟩)
    rw [PMF.bind_comm]
    rw [hmask₁, PMF.bind_comm]
    refine congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun v₁ => ?_)
    dsimp only [reencryptGuessTail]
    simpa only [← he₀, F.add_encode, add_comm e₀] using
      F.toPrimeOrderGroupFamily.uniform_smul_generator_add d e₀ fun ge =>
        let ct₁ : WordElGamalCiphertext := ⟨F.encode d (v₁ • F.generator d), F.encode d ge⟩
        (ProbComp.eval (reencryptSimProof F n d ⟨F.encode d (α • F.generator d), ct₀, ct₁⟩)).bind
          fun proof => ProbComp.eval (A.guess n ⟨state, d, F.encode d (α • F.generator d),
            ct₀, ct₁, proof⟩)
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

private theorem reencryptSim_sampleExp_le (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    Game.advantage
      (ProbComp.eval
        (ddhRandomExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)))
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        let pkW := F.encode d ((α : ZMod (F.order d)) • F.generator d)
        (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
          if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
            (ProbComp.eval (F.sampleExp n d)).bind fun v₁ =>
              (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
                reencryptGuessTail F A n d pkW ct₀ state (v₁ : ZMod (F.order d))
                  (e₁ : ZMod (F.order d))
          else
            PMF.pure false) ≤
      3 / 2 ^ n := by
  rw [F.reencryptSim_ddhRandom_eq A n d]
  let branchProb (pkW : List Bool) (ct₀ : WordElGamalCiphertext) (state : List Bool) : Game :=
    (ProbComp.eval (F.sampleExp n d)).bind fun v₁ =>
      (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
        reencryptGuessTail F A n d pkW ct₀ state (v₁ : ZMod (F.order d)) (e₁ : ZMod (F.order d))
  let midCont (α : ZMod (F.order d)) : Game :=
    let pkW := F.encode d (α • F.generator d)
    (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
      if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then branchProb pkW ct₀ state
      else PMF.pure false
  have hα := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d midCont
  game_trans [(PMF.uniformOfFintype (ZMod (F.order d))).bind midCont] using [_, hα]
  · dsimp only [midCont]; peel_binds α p
    rcases p with ⟨ct₀, state⟩
    by_cases hv : (F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e)) = true
    · simp only [hv, ↓reduceIte]
      rw [Game.advantage_comm]
      exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun v₁ e₁ =>
        reencryptGuessTail F A n d (F.encode d (α • F.generator d)) ct₀ state v₁ e₁
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]
  · exact le_of_eq (by ring)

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
  have hr :
      Game.advantage (F.equalPlaintextsReencryptRealGame setup A n)
        (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.equalPlaintextsReencryptToDDH A) n) ≤
        4 / 2 ^ n := by
    rw [PrimeOrderGroupFamily.ddhRealGame_eq]
    unfold equalPlaintextsReencryptRealGame Game.withSetup
    peel_binds d
    simp only [ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
    game_trans using [F.reencryptReal_simHop_le A n d, F.reencryptReal_sampleExp_le A n d]
  have hs :
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.equalPlaintextsReencryptToDDH A) n)
        (F.equalPlaintextsReencryptSimGame setup A n) ≤
        3 / 2 ^ n := by
    rw [PrimeOrderGroupFamily.ddhRandomGame_eq]
    unfold equalPlaintextsReencryptSimGame Game.withSetup
    peel_binds d
    simp only [ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
    exact F.reencryptSim_sampleExp_le A n d
  game_trans using [hr, le_rfl, hs]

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
