/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BonehBoyenSig.Concrete
import CslibFrontier.Crypto.Models.AGM
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests and nonvacuity witness for Weak and Full Boneh–Boyen concrete and asymptotic security

Private tests for `CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH`,
`CslibFrontier.Crypto.Computational.BonehBoyenSig.Security`,
`CslibFrontier.Crypto.Computational.BonehBoyenSig.Concrete`, and ordinary-import exposure
for `CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly`:

* `inputReadingForger`, `inputReadingForger_isPPT`, and `qsdhAdversary_inputReadingForger_isPPT`:
  checked non-trivial input-reading `WeakForger.IsPPT` witness and `qsdhAdversary` reduction
  efficiency instantiation (`#11067`), plus concrete input-reading witnesses for
  `WithinQSDHControl`, `WithinWeakControl`, `exists_weakCma_succWithin_of_qsdhControlWithin`, and
  the degree/query-cap instantiations.
* `not_qsdhHard_const` and concrete `primeDecodablePairing` refutations: nonvacuity against fixed
  group descriptors, `WithinQSDHControl`, `WithinWeakControl`, and `ComputesOracleInTimeOn`
  via `0`-query exponent decoding.
* Ordinary-import exposure checks for `PrimeOrderGroupFamily.polyMulLinear` and
  `PrimeOrderGroupFamily.evalPowers` (`#14393`).
* Concrete input-reading PPT attack witnesses for `Cslib.Crypto.Models.AGM` (`agmSingleRelGame`,
  `agmCDHGame`, and `agmSRSPolyRelGame` with `succProbability = 1`, exercising
  `negligible_agmSRSPolyRelGame_of_qsdhHard` on `primePairing`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehBoyenSigSecurity

open Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability Probability.ControlTime
  Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Non-trivial input-reading `WeakForger.IsPPT` witness -/

/-- Non-trivial input-reading `WeakForger`: `commit` reads both `(n, d)` into its chosen message
list and serialized descriptor state, and `forge` reads `(n, pk, sigs, st)` to form both outputs. -/
private def inputReadingForger (P : PairingGroupFamily) : WeakForger P where
  State := List Bool
  encState := encBits
  commit n d := pure ([P.G₀.order d % (n + 1), 1], P.G₀.encDesc d)
  forge n pk sigs st :=
    pure (sigs.length + pk.uWord.length + st.length + n, sigs.getD 0 [] ++ pk.g₀Word)

private theorem inputReadingForger_isPPT (P : PairingGroupFamily) :
    (inputReadingForger P).IsPPT := by
  refine ⟨?_, ?_⟩
  · let encIn := encProd encUnary P.G₀.encDesc
    have hn := ComputableInPolyTime.fst encUnary P.G₀.encDesc
    have hd := ComputableInPolyTime.snd encUnary P.G₀.encDesc
    have hmod := ComputableInPolyTime.binary_mod' (P.G₀.computableInPolyTime_order_comp hd)
      (ComputableInPolyTime.unary_to_binary.comp (hn.unary_add' (.const 1)))
    have hmsgs : ComputableInPolyTime
        (fun x : ℕ × P.G₀.Desc => ([P.G₀.order x.2 % (x.1 + 1), 1] : List ℕ))
        encIn (encList encNat) :=
      hmod.cons' (.const [1])
    exact (hmsgs.prod hd.encoding_comp).isPPTOn
  · let encIn := encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) encBits))
    have hid := ComputableInPolyTime.id' (encIn := encIn)
    have hpk := hid.snd'.fst'
    have hsigs := hid.snd'.snd'.fst'
    have hst := hid.snd'.snd'.snd'
    have hlenSigs := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encBits).comp hsigs)
    have hlenU := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encBool (encL := encBits)).comp
        (encPublicKey_uWord_polyTime P hpk))
    have hlenSt := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encBool (encL := encBits)).comp hst)
    have hnBin := ComputableInPolyTime.unary_to_binary.comp hid.fst'
    have hnum := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' hlenSigs hlenU) hlenSt) hnBin
    have hword := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.listGetDWithInput hsigs (.const 0) [])
      (encPublicKey_g₀Word_polyTime P hpk)
    exact (hnum.prod hword).isPPTOn

private theorem qsdhAdversary_inputReadingForger_isPPT (P : PairingGroupFamily) :
    QSDHAdversary.IsPPT (qsdhAdversary P (fun n => n + 2) (inputReadingForger P)) :=
  isPPT_qsdhAdversary P (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (.const 2))
    (inputReadingForger_isPPT P)

/-! ### Nonvacuity of `BonehBoyenSig.QSDHHard` -/

/-- **`QSDHHard` fails for every fixed pairing group**, since `qsdhGuessGen` succeeds with constant
probability `1 / q`. -/
private theorem not_qsdhHard_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ QSDHHard P (fun _ => PMF.pure d) := by
  intro hQSDH
  have hneg := hQSDH (fun _ => 0) (PolynomiallyBounded.const 0) (qsdhGuessGen P)
    (isPPT_qsdhGuessGen P)
  have hprob : ∀ n, Game.succProbability
      (qsdhGame P (fun _ => 0) (fun _ => PMF.pure d) (qsdhGuessGen P) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ := fun n => by
    rw [Game.succProbability, qsdhGame_qsdhGuessGen_apply_true]
    simp [ENNReal.toNNReal_inv]
  simp only [hprob] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hneg

/-! ### External-module exposure witnesses (`#14373`, `#14392`, `#14393`) -/

private example :
    PrimeOrderGroupFamily.polyMulLinear 5 2 [] = [0] ∧
      PrimeOrderGroupFamily.polyMulLinear 5 2 [1, 3] = [2, 2, 3] := by
  decide

open CslibFrontierTests.Crypto.PrimeFieldGroups in
private example :
    let d5 : PrimeDesc := ⟨5, by decide⟩
    let pWords := [primeFields.encode d5 (2 : ZMod 5)]
    primeFields.evalPowers 0 d5 [] pWords = primeFields.encode d5 0 ∧
      primeFields.evalPowers 1 d5 [2] pWords = [] := by
  refine ⟨rfl, ?_⟩
  unfold PrimeOrderGroupFamily.evalPowers
  rw [List.zip_cons_cons, List.map_cons, PrimeOrderGroupFamily.cappedAddFold_cons,
    List.zip_nil_left, List.map_nil, PrimeOrderGroupFamily.cappedAddFold_nil,
    PrimeOrderGroupFamily.smul_encode, PrimeOrderGroupFamily.add_encode]
  decide

private example :
    polyProd 2 1 [0, 1] =
      PrimeOrderGroupFamily.polyMulLinear 2 1 (PrimeOrderGroupFamily.polyMulLinear 2 0 [1]) := rfl

private example : polyDivLinear 2 1 [0, 1, 1] = ([0, 1, 0], 0) := rfl

private example (P : PairingGroupFamily) (d : P.G₀.Desc) (α x : ℕ) :
    weakKeyGenPair P d α x =
      (⟨d, P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d)),
        P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))⟩, ⟨d, α, x⟩) := rfl

private example (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    weakKeyGen P n d =
      (do
        let α ← P.G₀.sampleNonzeroExp n d
        let x ← P.G₀.sampleExp n d
        return weakKeyGenPair P d α x) := rfl

private example (P : DecodablePairingGroupFamily) (pk : PublicKey P.toPairingGroupFamily)
    (m : ℕ) (σWord : List Bool) (hbad : P.isElem₀ (pk.desc, pk.g₀Word) = false) :
    weakVerifyWord P pk m σWord = false := by
  simp [weakVerifyWord, hbad]

private example (P : PairingGroupFamily) (sk : SecretKey P) (m : ℕ) :
    weakSignWord P sk m =
      let q := P.G₀.order sk.desc
      let denom := (sk.xNat + m) % q
      if denom = 0 then P.G₀.encode sk.desc 0
      else
        let inv := BinaryGcd.modInv denom q
        P.G₀.smul (sk.desc, (inv * sk.αNat) % q,
          P.G₀.encode sk.desc (P.G₀.generator sk.desc)) := rfl

private example (P : PairingGroupFamily) (deg : ℕ → ℕ) (A : WeakForger P) (n : ℕ)
    (inp : QSDHInput P) (msgs : List ℕ) (st : A.State)
    (hcommit : A.commit n inp.desc = pure (msgs, st)) (hlt : deg n < msgs.length) :
    ProbComp.eval (qsdhAdversary P deg A n inp) = PMF.pure (0, []) := by
  simp only [qsdhAdversary, hcommit, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hlt,
    ↓reduceIte]

/-! ### Concrete finite-control witnesses, transfer checks, `< 1` criteria, and refutations -/

/-- Non-trivial input-reading `FullForger`: reads `(n, pk)`, queries the signing oracle once on
`encNat (P.G₀.order pk.desc % (n + 1))`, and forms its candidate forgery from `(n, pk, reply)`. -/
private def inputReadingFullForger (P : PairingGroupFamily) : FullForger P :=
  fun n pk => do
    let reply ← List.take (pk.g₀Word.length + 1) <$>
      ProbOracleComp.query ((), encNat (P.G₀.order pk.desc % (n + 1)))
    return (n + pk.uWord.length, ⟨reply, pk.vWord.length⟩)

private theorem inputReadingFullForger_isPPT (P : PairingGroupFamily) :
    (inputReadingFullForger P).IsPPT := by
  rw [FullForger.IsPPT]
  realize_ppt [inputReadingFullForger]

private theorem isQueryBounded_inputReadingFullForger (P : PairingGroupFamily) (n : ℕ)
    (pk : FullPublicKeyWord P) :
    (inputReadingFullForger P n pk).IsQueryBounded 1 := by
  unfold inputReadingFullForger
  refine OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query (Sum.inr ((), encNat (P.G₀.order pk.desc % (n + 1)))))

-- Concrete input-reading non-vacuity witnesses for `WithinQSDHControl`, `WithinWeakControl`,
-- `exists_withinQSDHControl_qsdhAdversary`, `polynomiallyBounded_weakQSDHControlProfile`, and
-- `exists_weakCma_succWithin_of_qsdhControlWithin` firing end-to-end on `inputReadingForger`.
private example (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {LD : ℕ → ℕ} (hLD : PolynomiallyBounded LD)
    (hGroup : ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ LD n)
    {εQSDH : (ℕ → ℕ) → ℕ → ControlProfile → ℝ≥0}
    (hQSDH : ∀ deg : ℕ → ℕ, ComputableInPolyTime deg encUnary encUnary →
      Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup)
        (WithinQSDHControl P.toPairingGroupFamily) (εQSDH deg)) :
    ∃ (deg : ℕ → ℕ) (B : ControlProfile × ControlProfile),
      ComputableInPolyTime deg encUnary encUnary ∧
      PolynomiallyBounded B.1.profile ∧ PolynomiallyBounded B.2.profile ∧
      (∀ n, stepEnvelope B.1.profile (weakCommitInputLen n (LD n)) ≤ deg n) ∧
      (∀ n, WithinWeakControl P.toPairingGroupFamily n B
        (inputReadingForger P.toPairingGroupFamily)) ∧
      (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        PolynomiallyBounded (weakQSDHControlProfile kGlue sGlue c d B).profile ∧
        ∀ n, WithinQSDHControl P.toPairingGroupFamily n
          (weakQSDHControlProfile kGlue sGlue c d B)
          (qsdhAdversary P.toPairingGroupFamily deg
            (inputReadingForger P.toPairingGroupFamily))) ∧
      (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        PolynomiallyBounded (weakQSDHControlProfile kGlue sGlue c d B).profile ∧
        ∀ n, Game.succProbability
            (weakCmaGame P setup (inputReadingForger P.toPairingGroupFamily) n) ≤
          εQSDH deg n (weakQSDHControlProfile kGlue sGlue c d B) + weakCmaConcreteSlack n) := by
  obtain ⟨B, hB1, hB2, hW⟩ :=
    exists_withinWeakControl_of_isPPT (inputReadingForger_isPPT P.toPairingGroupFamily)
  have hIn : PolynomiallyBounded (fun n => weakCommitInputLen n (LD n)) :=
    (((PolynomiallyBounded.const 2).mul .id).add (.const 1)).add hLD
  obtain ⟨c₀, d₀, -, -, hcap⟩ :=
    exists_le_gluePoly ((polynomiallyBounded_stepEnvelope hB1).comp hIn)
  have hdeg : ComputableInPolyTime (gluePoly c₀ d₀) encUnary encUnary :=
    (ComputableInPolyTime.const c₀).unary_mul'
      ((ComputableInPolyTime.unary_pow d₀).comp (ComputableInPolyTime.id'.unary_add' (.const 1)))
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hred⟩ :=
    exists_withinQSDHControl_qsdhAdversary P.toPairingGroupFamily hdeg
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hSucc⟩ :=
    exists_weakCma_succWithin_of_qsdhControlWithin P hdeg
  exact ⟨gluePoly c₀ d₀, B, hdeg, hB1, hB2, hcap, hW,
    ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, polynomiallyBounded_weakQSDHControlProfile hB1 hB2,
      fun n => hred n B _ (hW n)⟩,
    ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, polynomiallyBounded_weakQSDHControlProfile hB1 hB2,
      fun n => hSucc setup hGroup (hQSDH _ hdeg) n B _ ⟨hcap n, hW n⟩⟩⟩

-- Positive hoisted-quantifier witness: one `(kGlue, sGlue, c, d)` tuple obtained once from
-- `exists_weakCma_succWithin_of_qsdhControlWithin P hdeg` applies uniformly across two distinct
-- `(setup, LD, εQSDH)` choices.
private example (P : DecodablePairingGroupFamily) {deg : ℕ → ℕ}
    (hdeg : ComputableInPolyTime deg encUnary encUnary)
    (setup₁ setup₂ : ℕ → PMF P.G₀.Desc) {LD₁ LD₂ : ℕ → ℕ}
    (hGroup₁ : ∀ n, ∀ desc ∈ (setup₁ n).support, (P.G₀.encDesc desc).length ≤ LD₁ n)
    (hGroup₂ : ∀ n, ∀ desc ∈ (setup₂ n).support, (P.G₀.encDesc desc).length ≤ LD₂ n)
    {ε₁ ε₂ : ℕ → ControlProfile → ℝ≥0}
    (hQSDH₁ : Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup₁)
      (WithinQSDHControl P.toPairingGroupFamily) ε₁)
    (hQSDH₂ : Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup₂)
      (WithinQSDHControl P.toPairingGroupFamily) ε₂) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (weakCmaGame P setup₁)
        (fun n (B : ControlProfile × ControlProfile) A =>
          stepEnvelope B.1.profile (weakCommitInputLen n (LD₁ n)) ≤ deg n ∧
            WithinWeakControl P.toPairingGroupFamily n B A)
        (fun n B =>
          ε₁ n (weakQSDHControlProfile kGlue sGlue c d B) + weakCmaConcreteSlack n) ∧
      Game.SuccWithin (weakCmaGame P setup₂)
        (fun n (B : ControlProfile × ControlProfile) A =>
          stepEnvelope B.1.profile (weakCommitInputLen n (LD₂ n)) ≤ deg n ∧
            WithinWeakControl P.toPairingGroupFamily n B A)
        (fun n B =>
          ε₂ n (weakQSDHControlProfile kGlue sGlue c d B) + weakCmaConcreteSlack n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hSucc⟩ :=
    exists_weakCma_succWithin_of_qsdhControlWithin P hdeg
  exact ⟨kGlue, sGlue, c, d, hc, hd, hSucc setup₁ hGroup₁ hQSDH₁, hSucc setup₂ hGroup₂ hQSDH₂⟩

-- Concrete instantiations of `succProbability_weakCmaGame_le_of_computesInTimeOn`,
-- `succProbability_fullSufCmaWordGame_le_of_queryBounded`, and
-- `succProbability_fullSufCmaWordGame_le_of_computesOracleInTimeOn`.
private example (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (n LD LE₀ LE₁ : ℕ)
    (hGroup : ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ LD ∧
        (∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ LE₀) ∧
        (∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ LE₁)) :
    (∃ t₁ : ℕ → ℕ, PolynomiallyBounded t₁ ∧
      let deg := fun _ : ℕ => stepEnvelope t₁ (weakCommitInputLen n LD)
      Game.succProbability (weakCmaGame P setup (inputReadingForger P.toPairingGroupFamily) n) ≤
        Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
          (qsdhAdversary P.toPairingGroupFamily deg (inputReadingForger P.toPairingGroupFamily)) n)
          + weakCmaConcreteSlack n) ∧
    (Game.succProbability
        (fullSufCmaWordGame P setup (inputReadingFullForger P.toPairingGroupFamily) n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily (fun _ => 1) setup
        (fullType1QSDHAdversary P.toPairingGroupFamily (fun _ => 1)
          (inputReadingFullForger P.toPairingGroupFamily)) n) +
      Game.succProbability (qsdhGame P.toPairingGroupFamily (fun _ => 1) setup
        (fullType2QSDHAdversary P (fun _ => 1)
          (inputReadingFullForger P.toPairingGroupFamily)) n) +
      fullCmaConcreteSlack 1
        (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal n) ∧
    (∃ tₐ : ℕ → ℕ, PolynomiallyBounded tₐ ∧
      let Qₛ := fun _ : ℕ => stepEnvelope tₐ (fullForgerInputLen n LD LE₀ LE₁)
      Game.succProbability
          (fullSufCmaWordGame P setup (inputReadingFullForger P.toPairingGroupFamily) n) ≤
        Game.succProbability (qsdhGame P.toPairingGroupFamily Qₛ setup
          (fullType1QSDHAdversary P.toPairingGroupFamily Qₛ
            (inputReadingFullForger P.toPairingGroupFamily)) n) +
        Game.succProbability (qsdhGame P.toPairingGroupFamily Qₛ setup
          (fullType2QSDHAdversary P Qₛ (inputReadingFullForger P.toPairingGroupFamily)) n) +
        fullCmaConcreteSlack (Qₛ n)
          (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal n) := by
  obtain ⟨Bw, hBw1, -, hw⟩ :=
    exists_withinWeakControl_of_isPPT (inputReadingForger_isPPT P.toPairingGroupFamily)
  obtain ⟨tf, htf, hcf⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp
    (inputReadingFullForger_isPPT P.toPairingGroupFamily)
  obtain ⟨cf, df, hfle⟩ := htf.exists_le
  refine ⟨⟨Bw.1.profile, hBw1,
    succProbability_weakCmaGame_le_of_computesInTimeOn P setup _ n
      (fun d hd => (hGroup d hd).1) (hw n).1.computesInTimeOn⟩, ?_,
    ⟨gluePoly cf df, polynomiallyBounded_gluePoly cf df,
      succProbability_fullSufCmaWordGame_le_of_computesOracleInTimeOn P _ setup _ n
        hGroup (hcf.mono hfle) le_rfl⟩⟩
  have hqb := succProbability_fullSufCmaWordGame_le_of_queryBounded (qₐ := fun _ => 1) P
    (fun _ => 1) setup (inputReadingFullForger P.toPairingGroupFamily) n hGroup
    (fun x => isQueryBounded_inputReadingFullForger P.toPairingGroupFamily x.1 x.2)
    (by simp [stepEnvelope_const])
  simpa [stepEnvelope_const] using hqb

private example : weakCmaConcreteSlack 2 < 1 ∧ fullCmaConcreteSlack 1 ((10 : ℝ≥0)⁻¹) 5 < 1 :=
  ⟨weakCmaConcreteSlack_lt_one le_rfl, fullCmaConcreteSlack_lt_one le_rfl (by decide) (by decide)⟩

section PrimeDecodableWitnesses

open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups

private def primeDecodeG1Exp : PrimeDesc × List Bool → ℕ :=
  fun p => ofBits p.2

private theorem computableInPolyTime_primeDecodeG1Exp :
    ComputableInPolyTime primeDecodeG1Exp (encProd encPrime encBits) encNat := by
  unfold primeDecodeG1Exp
  exact Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd encPrime encBits)

private theorem primeDecodeG1Exp_spec (d : PrimeDesc)
    (s : ZMod (primeDecodablePairing.G₀.order d)) :
    (primeDecodeG1Exp (d, primeDecodablePairing.G₁.encode d
        (s • primeDecodablePairing.G₁.generator d)) :
      ZMod (primeDecodablePairing.G₀.order d)) = s := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  simp only [primeDecodeG1Exp, primeDecodablePairing, DecodablePairingGroupFamily.ofDecodable,
    primeDecodableFields, primeFields, PrimeOrderGroupFamily.self, smul_eq_mul, mul_one,
    ofBits_bits, ZMod.natCast_zmod_val]

-- Concrete finite-control and oracle-time refutations (with each polynomially bounded resource
-- witness bound directly inside the refuted `Game.SuccWithin` statement) plus asymptotic
-- impossibility on `primeDecodablePairing`.
private example (deg : ℕ → ℕ) (setup : ℕ → PMF PrimeDesc) :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin (qsdhGame primeDecodablePairing.toPairingGroupFamily deg
          (fun _ => PMF.pure d7))
        (fun n r A => r = B ∧ WithinQSDHControl primeDecodablePairing.toPairingGroupFamily n r A)
        (fun _ _ => (8 : ℝ≥0)⁻¹)) ∧
    (∃ B : ControlProfile × ControlProfile,
      PolynomiallyBounded B.1.profile ∧ PolynomiallyBounded B.2.profile ∧
      ¬ Game.SuccWithin (weakCmaGame primeDecodablePairing setup)
        (fun n r A => r = B ∧ WithinWeakControl primeDecodablePairing.toPairingGroupFamily n r A)
        (fun _ _ => (1 : ℝ≥0) / 2)) ∧
    (∃ t : ℕ → ℕ, PolynomiallyBounded t ∧
      ¬ Game.SuccWithin (fullEufCmaWordGame primeDecodablePairing setup)
        (fun _ r A => r = t ∧ ComputesOracleInTimeOn
          (encProd encUnary (encFullPublicKeyWord primeDecodablePairing.toPairingGroupFamily))
          (encProd encNat encFullSigWord)
          (fun x => r (encProd encUnary
            (encFullPublicKeyWord primeDecodablePairing.toPairingGroupFamily) x).length)
          (fun x => A x.1 x.2))
        (fun _ _ => (1 : ℝ≥0) / 2)) ∧
    ¬ QSDHHard primeDecodablePairing.toPairingGroupFamily setup ∧
    ¬ WeakCMA primeDecodablePairing setup ∧
    ¬ FullEUFCMA primeDecodablePairing setup := by
  obtain ⟨Bq, hBq, hq⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_qsdhGuessGen primeDecodablePairing.toPairingGroupFamily)
  obtain ⟨Bw, hBw1, hBw2, hw⟩ := exists_withinWeakControl_of_isPPT
    (isPPT_weakZeroQueryDLogForger primeDecodablePairing.toPairingGroupFamily
      computableInPolyTime_primeDecodeG1Exp)
  obtain ⟨tf, htf, hcf⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp
    (isPPT_fullZeroQueryDLogForger primeDecodablePairing.toPairingGroupFamily
      computableInPolyTime_primeDecodeG1Exp)
  obtain ⟨cf, df, hfle⟩ := htf.exists_le
  refine ⟨⟨Bq, hBq, ?_⟩, ⟨Bw, hBw1, hBw2, ?_⟩,
    ⟨gluePoly cf df, polynomiallyBounded_gluePoly cf df, ?_⟩,
    not_qsdhHard_of_zeroQueryDLog primeDecodablePairing.toPairingGroupFamily setup
      computableInPolyTime_primeDecodeG1Exp primeDecodeG1Exp_spec,
    not_weakCma_of_zeroQueryDLog primeDecodablePairing setup
      computableInPolyTime_primeDecodeG1Exp primeDecodeG1Exp_spec,
    not_fullEufCma_of_zeroQueryDLog primeDecodablePairing setup
      computableInPolyTime_primeDecodeG1Exp primeDecodeG1Exp_spec⟩
  · refine not_qsdh_succWithin_of_guessGen primeDecodablePairing.toPairingGroupFamily deg
      (fun _ => PMF.pure d7) (n := 0) (r := Bq) ⟨rfl, hq 0⟩ ?_
    have hsum : (∑' d' : PrimeDesc, (PMF.pure d7) d' *
        ((primeDecodablePairing.G₀.order d' : ℝ≥0∞)⁻¹)).toNNReal = (7 : ℝ≥0)⁻¹ := by
      simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, d7]
    rw [hsum]
    norm_num
  · exact not_weakCma_succWithin_of_zeroQueryDLog primeDecodablePairing setup
      primeDecodeG1Exp_spec (n := 0) (r := Bw) ⟨rfl, hw 0⟩ (by norm_num)
  · exact not_fullEufCma_succWithin_of_zeroQueryDLog primeDecodablePairing setup
      primeDecodeG1Exp_spec (n := 0) (r := gluePoly cf df) ⟨rfl, hcf.mono hfle⟩ (by norm_num)

-- Concrete non-vacuity witness for hoisted `exists_weakCma_succWithin_of_qsdhControlWithin`:
-- one `(kGlue, sGlue, c, d)` tuple on `primeDecodablePairing` is reused across two provably
-- distinct setups (`d5` vs `d7`) and bounds (`ε₁ ≠ ε₂`).
private example :
    let d5 : PrimeDesc := ⟨5, by decide⟩
    let setup₁ : ℕ → PMF PrimeDesc := fun _ => PMF.pure d5
    let setup₂ : ℕ → PMF PrimeDesc := fun _ => PMF.pure d7
    let ε₁ : ℕ → ControlProfile → ℝ≥0 := fun _ _ => 1
    let ε₂ : ℕ → ControlProfile → ℝ≥0 := fun _ _ => 2
    let deg : ℕ → ℕ := fun n => n + 2
    setup₁ ≠ setup₂ ∧ ε₁ ≠ ε₂ ∧
      ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        Game.SuccWithin (weakCmaGame primeDecodablePairing setup₁)
          (fun n (B : ControlProfile × ControlProfile) A =>
            stepEnvelope B.1.profile (weakCommitInputLen n (encPrime d5).length) ≤ deg n ∧
              WithinWeakControl primeDecodablePairing.toPairingGroupFamily n B A)
          (fun n B =>
            ε₁ n (weakQSDHControlProfile kGlue sGlue c d B) + weakCmaConcreteSlack n) ∧
        Game.SuccWithin (weakCmaGame primeDecodablePairing setup₂)
          (fun n (B : ControlProfile × ControlProfile) A =>
            stepEnvelope B.1.profile (weakCommitInputLen n (encPrime d7).length) ≤ deg n ∧
              WithinWeakControl primeDecodablePairing.toPairingGroupFamily n B A)
          (fun n B =>
            ε₂ n (weakQSDHControlProfile kGlue sGlue c d B) + weakCmaConcreteSlack n) := by
  let d5 : PrimeDesc := ⟨5, by decide⟩
  have hdeg : ComputableInPolyTime (fun n => n + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (.const 2)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hSucc⟩ :=
    exists_weakCma_succWithin_of_qsdhControlWithin primeDecodablePairing hdeg
  have hSetupNe : (fun _ : ℕ => PMF.pure d5) ≠ (fun _ : ℕ => PMF.pure d7) := fun h => by
    have h0 := congrArg (fun f => f 0 d5) h
    have hne : d5 ≠ d7 := by decide
    simp only [PMF.pure_apply, ↓reduceIte, hne, one_ne_zero] at h0
  have hEpsNe : (fun (_ : ℕ) (_ : ControlProfile) => (1 : ℝ≥0)) ≠ (fun _ _ => (2 : ℝ≥0)) :=
    fun h => by
      have h0 := congrArg (fun f => f 0 ⟨0, 0, fun _ => 0⟩) h
      norm_num at h0
  have hG1 : ∀ _ : ℕ, ∀ desc ∈ (PMF.pure d5).support,
      (primeDecodablePairing.G₀.encDesc desc).length ≤ (encPrime d5).length := fun _ _ hmem =>
    (Set.mem_singleton_iff.mp (PMF.support_pure d5 ▸ hmem)) ▸ le_rfl
  have hG2 : ∀ _ : ℕ, ∀ desc ∈ (PMF.pure d7).support,
      (primeDecodablePairing.G₀.encDesc desc).length ≤ (encPrime d7).length := fun _ _ hmem =>
    (Set.mem_singleton_iff.mp (PMF.support_pure d7 ▸ hmem)) ▸ le_rfl
  exact ⟨hSetupNe, hEpsNe, kGlue, sGlue, c, d, hc, hd,
    hSucc (fun _ => PMF.pure d5) hG1 (fun _ _ _ _ => Game.succProbability_le_one _),
    hSucc (fun _ => PMF.pure d7) hG2 (εQSDH := fun _ _ => (2 : ℝ≥0))
      (fun _ _ _ _ => (Game.succProbability_le_one _).trans (by norm_num))⟩

-- Negative boundary witness for the hoisted `exists_weakCma_succWithin_of_qsdhControlWithin`
-- resource predicate (including its `stepEnvelope ≤ deg n` guard): on `primeDecodablePairing`,
-- `weakZeroQueryDLogForger` refutes the resulting `Game.SuccWithin` bound at `εQSDH = 0`
-- (where `0 + weakCmaConcreteSlack 2 = 3 / 4 < 1`).
private example (setup : ℕ → PMF PrimeDesc) (LD : ℕ → ℕ) (kGlue sGlue c d : ℕ) :
    let εQSDH : ℕ → ControlProfile → ℝ≥0 := fun _ _ => 0
    ∃ (deg : ℕ → ℕ) (Bw : ControlProfile × ControlProfile),
      ComputableInPolyTime deg encUnary encUnary ∧
      PolynomiallyBounded Bw.1.profile ∧ PolynomiallyBounded Bw.2.profile ∧
      ¬ Game.SuccWithin (weakCmaGame primeDecodablePairing setup)
        (fun n (B : ControlProfile × ControlProfile) A =>
          stepEnvelope B.1.profile (weakCommitInputLen n (LD n)) ≤ deg n ∧
            WithinWeakControl primeDecodablePairing.toPairingGroupFamily n B A)
        (fun n B =>
          εQSDH n (weakQSDHControlProfile kGlue sGlue c d B) + weakCmaConcreteSlack n) := by
  obtain ⟨Bw, hBw1, hBw2, hw⟩ := exists_withinWeakControl_of_isPPT
    (isPPT_weakZeroQueryDLogForger primeDecodablePairing.toPairingGroupFamily
      computableInPolyTime_primeDecodeG1Exp)
  let deg : ℕ → ℕ := fun _ => stepEnvelope Bw.1.profile (weakCommitInputLen 2 (LD 2))
  refine ⟨deg, Bw, ComputableInPolyTime.const _, hBw1, hBw2, ?_⟩
  exact not_weakCma_succWithin_of_zeroQueryDLog primeDecodablePairing setup
    primeDecodeG1Exp_spec (n := 2) (r := Bw) ⟨le_rfl, hw 2⟩
    (by simpa only [zero_add] using weakCmaConcreteSlack_lt_one le_rfl)

end PrimeDecodableWitnesses

section AGMAttackWitnesses

open Cslib.Crypto.Models.AGM CslibFrontierTests.Crypto.Pairing
open CslibFrontierTests.Crypto.PrimeFieldGroups

local instance (p : PrimeDesc) : NeZero p.val := ⟨p.property.ne_zero⟩

/-- Input-reading PPT algebraic single-relation adversary on `primeFields`: reads `x` from `xWord`
and outputs `[p - (x % p), 1]`, satisfying `(p - x) • 1 + 1 • x = 0` in `ZMod p`. -/
private def primeFieldsSingleRelAdversary : AGMSingleRelAdversary primeFields :=
  fun _ input => pure [input.1.val - ofBits input.2 % input.1.val, 1]

private theorem isPPT_primeFieldsSingleRelAdversary :
    primeFieldsSingleRelAdversary.IsPPT := by
  unfold AGMSingleRelAdversary.IsPPT primeFieldsSingleRelAdversary
  have hdet : ComputableInPolyTime
      (fun input : ℕ × PrimeDesc × List Bool =>
        [input.2.1.val - ofBits input.2.2 % input.2.1.val, 1])
      primeFields.encDiscreteLogInput (encList encNat) := by
    have hp := computableInPolyTime_val.comp (by realize_ppt :
      ComputableInPolyTime (fun i : ℕ × PrimeDesc × List Bool => i.2.1)
        primeFields.encDiscreteLogInput encPrime)
    have hx := Decoder.nat.computableInPolyTime.comp (by realize_ppt :
      ComputableInPolyTime (fun i : ℕ × PrimeDesc × List Bool => i.2.2)
        primeFields.encDiscreteLogInput encBits)
    have hsub := ComputableInPolyTime.binary_sub' hp (ComputableInPolyTime.binary_mod' hx hp)
    realize_ppt
  exact hdet.isPPTOn

private theorem succProbability_agmSingleRelGame_primeFields (setup : ℕ → PMF PrimeDesc) (n : ℕ) :
    Game.succProbability
      (agmSingleRelGame primeFields setup primeFieldsSingleRelAdversary n) = 1 := by
  have htrue : agmSingleRelGame primeFields setup primeFieldsSingleRelAdversary n true = 1 := by
    unfold agmSingleRelGame primeFieldsSingleRelAdversary
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    have hinner (p : PrimeDesc) (x : ZMod p.val) :
        IsNonTrivialSingleRel primeFields p (x • primeFields.generator p)
          [p.val - ofBits (primeFields.encode p (x • primeFields.generator p)) % p.val, 1] := by
      have : Fact p.val.Prime := ⟨p.property⟩
      refine ⟨rfl, ⟨1, by simp, by simp⟩, ?_⟩
      simp only [List.map_cons, List.map_nil, evalLinearRep_cons, evalLinearRep_nil_left,
        add_zero, primeFields, smul_eq_mul, mul_one, ofBits_bits, Nat.mod_eq_of_lt x.val_lt,
        Nat.cast_sub x.val_lt.le, Nat.cast_one, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub,
        one_mul, neg_add_cancel]
    rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun p _ => by
      rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ =>
        congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) (hinner p x)),
        PMF.bind_const], PMF.bind_const, PMF.pure_apply_self]
  simp [Game.succProbability, htrue]

/-- Input-reading PPT algebraic CDH adversary on `primeFields`: reads `x, y` from `(xWord, yWord)`
and outputs `⟨((x * y) % p).bits, [0, 0, x]⟩`. -/
private def primeFieldsAGMCDHAdversary : AGMCDHAdversary primeFields :=
  fun _ input =>
    let (p, xWord, yWord) := input
    pure ⟨((ofBits xWord * ofBits yWord) % p.val).bits, [0, 0, ofBits xWord]⟩

private theorem isPPT_primeFieldsAGMCDHAdversary : primeFieldsAGMCDHAdversary.IsPPT := by
  unfold AGMCDHAdversary.IsPPT primeFieldsAGMCDHAdversary
  have hdet : ComputableInPolyTime
      (fun i : ℕ × PrimeDesc × List Bool × List Bool =>
        AlgebraicWordOutput.mk ((ofBits i.2.2.1 * ofBits i.2.2.2 % i.2.1.val).bits)
          [0, 0, ofBits i.2.2.1])
      primeFields.encWordCDHInput encAlgebraicWordOutput := by
    have hp := computableInPolyTime_val.comp (by realize_ppt :
      ComputableInPolyTime (fun i : ℕ × PrimeDesc × List Bool × List Bool => i.2.1)
        primeFields.encWordCDHInput encPrime)
    have hx := Decoder.nat.computableInPolyTime.comp (by realize_ppt :
      ComputableInPolyTime (fun i : ℕ × PrimeDesc × List Bool × List Bool => i.2.2.1)
        primeFields.encWordCDHInput encBits)
    have hy := Decoder.nat.computableInPolyTime.comp (by realize_ppt :
      ComputableInPolyTime (fun i : ℕ × PrimeDesc × List Bool × List Bool => i.2.2.2)
        primeFields.encWordCDHInput encBits)
    have hword := (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hx hy) hp).encoding_comp
    realize_ppt
  exact hdet.isPPTOn

private theorem succProbability_agmCDHGame_primeFields (setup : ℕ → PMF PrimeDesc) (n : ℕ) :
    Game.succProbability (agmCDHGame primeFields setup primeFieldsAGMCDHAdversary n) = 1 := by
  have htrue : agmCDHGame primeFields setup primeFieldsAGMCDHAdversary n true = 1 := by
    unfold agmCDHGame primeFieldsAGMCDHAdversary
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    have hinner (p : PrimeDesc) (x y : ZMod (primeFields.order p)) :
        let out : AlgebraicWordOutput :=
          ⟨((ofBits (primeFields.encode p (x • primeFields.generator p)) *
              ofBits (primeFields.encode p (y • primeFields.generator p))) % p.val).bits,
            [0, 0, ofBits (primeFields.encode p (x • primeFields.generator p))]⟩
        IsValidWordAlgebraicRep primeFields p
            [primeFields.generator p, x • primeFields.generator p, y • primeFields.generator p]
            out ∧
          out.elemWord = primeFields.encode p ((x * y) • primeFields.generator p) := by
      have hword :
          ((ofBits (primeFields.encode p (x • primeFields.generator p)) *
              ofBits (primeFields.encode p (y • primeFields.generator p))) % p.val).bits =
            primeFields.encode p ((x * y) • primeFields.generator p) := by
        simp only [primeFields, smul_eq_mul, mul_one, ofBits_bits, ZMod.val_mul]
      refine ⟨?_, hword⟩
      rw [isValidWordAlgebraicRep_iff]
      refine ⟨(x * y) • primeFields.generator p, hword, rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, evalLinearRep_cons, evalLinearRep_nil_left,
        add_zero, primeFields, smul_eq_mul, mul_one, ofBits_bits, Nat.cast_zero, zero_mul,
        zero_add, ZMod.natCast_zmod_val]
    rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun p _ => by
      rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => by
        rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun y _ =>
          congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) (hinner p x y)),
          PMF.bind_const], PMF.bind_const], PMF.bind_const, PMF.pure_apply_self]
  simp [Game.succProbability, htrue]

/-- Input-reading PPT adaptive SRS polynomial-relation adversary on `primePairing`: reads `τ` from
entry `1` of `inp.powers` and emits `[p - (τ % p), 1]` (the linear polynomial `X - τ`). -/
private def primePairingSRSPolyRelAdversary : AGMSRSPolyRelAdversary primePairing :=
  fun _ inp => pure [inp.desc.val - ofBits (inp.powers.getD 1 []) % inp.desc.val, 1]

private theorem isPPT_primePairingSRSPolyRelAdversary :
    primePairingSRSPolyRelAdversary.IsPPT := by
  unfold AGMSRSPolyRelAdversary.IsPPT primePairingSRSPolyRelAdversary
  have hdet : ComputableInPolyTime
      (fun i : ℕ × QSDHInput primePairing =>
        [i.2.desc.val - ofBits (i.2.powers.getD 1 []) % i.2.desc.val, 1])
      (encProd encUnary (encQSDHInput primePairing)) (encList encNat) := by
    have hp := computableInPolyTime_val.comp (by realize_ppt :
      ComputableInPolyTime (fun i : ℕ × QSDHInput primePairing => i.2.desc)
        (encProd encUnary (encQSDHInput primePairing)) encPrime)
    have htau := Decoder.nat.computableInPolyTime.comp (by realize_ppt :
      ComputableInPolyTime (fun i : ℕ × QSDHInput primePairing => i.2.powers.getD 1 [])
        (encProd encUnary (encQSDHInput primePairing)) encBits)
    have hsub := ComputableInPolyTime.binary_sub' hp (ComputableInPolyTime.binary_mod' htau hp)
    realize_ppt
  exact hdet.isPPTOn

private theorem succProbability_agmSRSPolyRelGame_primePairing (deg : ℕ → ℕ)
    (setup : ℕ → PMF PrimeDesc) (n : ℕ) (hdeg : 1 ≤ deg n) :
    Game.succProbability
      (agmSRSPolyRelGame primePairing deg setup primePairingSRSPolyRelAdversary n) = 1 := by
  have htrue :
      agmSRSPolyRelGame primePairing deg setup primePairingSRSPolyRelAdversary n true = 1 := by
    unfold agmSRSPolyRelGame primePairingSRSPolyRelAdversary
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    have hinner (p : PrimeDesc) (τ : ZMod p.val) :
        IsValidSRSPolyRel primePairing p (deg n) τ
          [p.val - ofBits ((primePairing.G₀.powerTable p (deg n) τ).getD 1 []) % p.val, 1] := by
      have : Fact p.val.Prime := ⟨p.property⟩
      have h1lt : 1 < (primePairing.G₀.powerTable p (deg n) τ).length := by
        rw [PrimeOrderGroupFamily.length_powerTable]
        omega
      have htau : ofBits ((primePairing.G₀.powerTable p (deg n) τ).getD 1 []) % p.val = τ.val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1lt, Option.getD_some,
          PrimeOrderGroupFamily.getElem_powerTable]
        simp only [primePairing, PairingGroupFamily.ofSmulGenerator, primeFields, pow_one,
          smul_eq_mul, mul_one, ofBits_bits, Nat.mod_eq_of_lt τ.val_lt]
      rw [htau]
      refine ⟨by simp; omega, fun h0 => ?_, ?_⟩
      · have hc1 := congrArg (fun f : Polynomial (ZMod p.val) => f.coeff 1) h0
        simp only [Polynomial.coeff_ofCoeffList, Polynomial.coeff_zero, List.map_cons,
          List.map_nil, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_one] at hc1
        exact one_ne_zero hc1
      · simp only [Polynomial.eval_ofCoeffList, List.map_cons, List.map_nil,
          Polynomial.evalCoeffList_cons, Polynomial.evalCoeffList_nil, Nat.cast_one, mul_zero,
          add_zero, mul_one, Nat.cast_sub τ.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val,
          zero_sub, neg_add_cancel]
    rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun p _ => by
      rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun τ _ =>
        congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) (hinner p τ)),
        PMF.bind_const], PMF.bind_const, PMF.pure_apply_self]
  simp [Game.succProbability, htrue]

/-- Concrete AGM attack and non-vacuity witnesses: input-reading PPT adversaries break
`agmSingleRelGame`, `agmCDHGame`, and `agmSRSPolyRelGame` with probability `1`, and
`negligible_agmSRSPolyRelGame_of_qsdhHard` refutes `QSDHHard primePairing setup`. -/
private example (setup : ℕ → PMF PrimeDesc) (n : ℕ) :
    primeFieldsSingleRelAdversary.IsPPT ∧
    Game.succProbability
      (agmSingleRelGame primeFields setup primeFieldsSingleRelAdversary n) = 1 ∧
    primeFieldsAGMCDHAdversary.IsPPT ∧
    Game.succProbability (agmCDHGame primeFields setup primeFieldsAGMCDHAdversary n) = 1 ∧
    primePairingSRSPolyRelAdversary.IsPPT ∧
    Game.succProbability
      (agmSRSPolyRelGame primePairing (fun _ => 1) setup primePairingSRSPolyRelAdversary n) = 1 ∧
    ¬ QSDHHard primePairing setup := by
  refine ⟨isPPT_primeFieldsSingleRelAdversary, succProbability_agmSingleRelGame_primeFields setup n,
    isPPT_primeFieldsAGMCDHAdversary, succProbability_agmCDHGame_primeFields setup n,
    isPPT_primePairingSRSPolyRelAdversary,
    succProbability_agmSRSPolyRelGame_primePairing (fun _ => 1) setup n le_rfl, ?_⟩
  intro hQSDH
  have hneg := negligible_agmSRSPolyRelGame_of_qsdhHard hQSDH (Cslib.PolynomiallyBounded.const 1)
    isPPT_primePairingSRSPolyRelAdversary
  simp_rw [succProbability_agmSRSPolyRelGame_primePairing (fun _ => 1) setup _ le_rfl] at hneg
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) hneg

end AGMAttackWitnesses

end CslibFrontierTests.Crypto.BonehBoyenSigSecurity
