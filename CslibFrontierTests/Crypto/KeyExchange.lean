/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Computability.Complexity.Classes.Hierarchy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Computational.KeyExchange.KeyGuessing
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# Key-Exchange Protocol, Encoding, and Key-Guessing Tests

Consolidated key-exchange tests including `enc_structure` layout checks and key-guessing bounds.
-/

section

noncomputable section

namespace CslibFrontierTests.Crypto.KeyExchange

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/- ### Word layouts -/

/-- An honest-execution outcome is encoded as its framed transcript, framed Alice key, and Bob
key. -/
example {T : Type} {K : T → Type} (encT : T ↪ List Bool) (encK : (t : T) → K t ↪ List Bool)
    (outcome : KeyExchange.Outcome T K) :
    KeyExchange.encOutcome encT encK outcome =
      encProd encT (encProd encBits encBits)
        (outcome.transcript,
          (encK outcome.transcript outcome.aliceKey, encK outcome.transcript outcome.bobKey)) :=
  rfl

/-- A view is encoded as its framed transcript followed by the word of its key. -/
example {T : Type} {K : T → Type} (encT : T ↪ List Bool) (encK : (t : T) → K t ↪ List Bool)
    (view : KeyExchange.View T K) :
    KeyExchange.encView encT encK view =
      encProd encT encBits (view.transcript, encK view.transcript view.key) :=
  rfl

/-- For a constant key encoding, the eavesdropper input has the words of the untyped layout
`(1ⁿ, (transcript, key))`. -/
example {T K : Type} (encT : T ↪ List Bool) (encK : K ↪ List Bool) (n : ℕ)
    (view : KeyExchange.View T fun _ => K) :
    KeyExchange.encEavInput encT (fun _ => encK) (n, view) =
      encProd encUnary (encProd encT encK) (n, (view.transcript, view.key)) :=
  rfl

/-- A Diffie–Hellman transcript has the words of `(d, hA, hB)` with encoded shares. -/
example (F : PrimeOrderGroupFamily) (transcript : F.DHTranscript) :
    F.encDHTranscript transcript = encProd F.encDesc (encProd encBits encBits)
      (transcript.groupParameters, F.encode _ transcript.aliceShare,
        F.encode _ transcript.bobShare) :=
  rfl

/- ### Diffie–Hellman -/

/-- Schnorr subgroup of order `11` in `(ZMod 23)ˣ` with generator `2`. -/
private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def setup23 (_n : ℕ) : PMF schnorrGroups.Desc := PMF.pure d23

/-- Honest Diffie–Hellman executions over `d23` always agree on Alice's and Bob's keys, in both
the fair-coin and ideal-sampling protocols. -/
example : (schnorrGroups.dhKeyExchangeProb setup23).Correct ∧
    (schnorrGroups.dhKeyExchange setup23).Correct :=
  ⟨schnorrGroups.dhKeyExchangeProb_correct setup23, schnorrGroups.dhKeyExchange_correct setup23⟩

/-- Fair-coin Diffie–Hellman execution over `schnorrGroups` is uniform strict PPT on `(1ⁿ, d)`. -/
example :
    IsPPTOn (encProd encUnary schnorrGroups.encDesc)
      (KeyExchange.encOutcome schnorrGroups.encDHTranscript schnorrGroups.encDHKey)
      (fun input => schnorrGroups.dhExecutionProb input.1 input.2) :=
  schnorrGroups.isPPTOn_dhExecutionProb (.fst _ _) (.snd _ _)

/- The typed eavesdropper class contains every word-level eavesdropper that reads the encoded
transcript `(d, hA, hB)` and key, so the typed theorem gives the word-level statement. -/

section WordLevel

variable {F : PrimeOrderGroupFamily}

/-- A word-level eavesdropper as a typed one: encode the view, then run it. -/
private def ofWords
    (adversary : ℕ → (F.Desc × List Bool × List Bool) × List Bool → ProbComp Bool) :
    KeyExchange.Eavesdropper F.DHTranscript F.DHKey :=
  fun n view => adversary n
    ((view.transcript.groupParameters, F.encode _ view.transcript.aliceShare,
      F.encode _ view.transcript.bobShare), F.encode _ view.key)

open scoped KeyExchange PrimeOrderGroupFamily in
private theorem isPPT_ofWords
    {adversary : ℕ → (F.Desc × List Bool × List Bool) × List Bool → ProbComp Bool}
    (hA : IsPPTOn (encProd encUnary (encProd (encProd F.encDesc (encProd encBits encBits)) encBits))
      encBool fun input => adversary input.1 input.2) :
    (ofWords adversary).IsPPT F.encDHTranscript F.encDHKey := by
  have hkey : ComputableInPolyTime
      (fun input : ℕ × KeyExchange.View F.DHTranscript F.DHKey =>
        F.encode input.2.transcript.groupParameters input.2.key)
      (KeyExchange.encEavInput F.encDHTranscript F.encDHKey) encBits :=
    KeyExchange.encView_key_polyTime F.encDHTranscript F.encDHKey (.snd _ _)
  exact hA.preprocess (prepare := fun input : ℕ × KeyExchange.View F.DHTranscript F.DHKey =>
    (input.1, ((input.2.transcript.groupParameters, F.encode _ input.2.transcript.aliceShare,
      F.encode _ input.2.transcript.bobShare), F.encode _ input.2.key))) (by fun_prop)

/-- The word-level real experiment with fair-coin exponents `sampleExp n d`. -/
private def wordRealGameProb (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → (F.Desc × List Bool × List Bool) × List Bool → ProbComp Bool) (n : ℕ) :
    Game := do
  let d ← setup n
  let x ← ProbComp.eval (F.sampleExp n d)
  let y ← ProbComp.eval (F.sampleExp n d)
  ProbComp.eval (adversary n
    ((d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
      F.encode d ((y : ZMod (F.order d)) • F.generator d)),
      F.encode d ((x : ZMod (F.order d)) • ((y : ZMod (F.order d)) • F.generator d))))

/-- The word-level ideal experiment with fair-coin public shares and an encoded uniform key. -/
private def wordIdealGameProb (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → (F.Desc × List Bool × List Bool) × List Bool → ProbComp Bool) (n : ℕ) :
    Game := do
  let d ← setup n
  let x ← ProbComp.eval (F.sampleExp n d)
  let y ← ProbComp.eval (F.sampleExp n d)
  let z ← PMF.uniformOfFintype (ZMod (F.order d))
  ProbComp.eval (adversary n
    ((d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
      F.encode d ((y : ZMod (F.order d)) • F.generator d)),
      F.encode d (z • F.generator d)))

/-- Under DDH, every word-level PPT eavesdropper on the encoded transcript and key has negligible
advantage between the fair-coin word games. -/
example {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {adversary : ℕ → (F.Desc × List Bool × List Bool) × List Bool → ProbComp Bool}
    (hA : IsPPTOn (encProd encUnary (encProd (encProd F.encDesc (encProd encBits encBits)) encBits))
      encBool fun input => adversary input.1 input.2) :
    Negligible fun n =>
      Game.advantage (wordRealGameProb setup adversary n)
        (wordIdealGameProb setup adversary n) := by
  have hreal : ∀ n, wordRealGameProb setup adversary n =
      (F.dhKeyExchangeProb setup).realGame (ofWords adversary) n := fun n => by
    simp only [wordRealGameProb, KeyExchange.realGame, Game.withSetup, KeyExchange.realView,
      PrimeOrderGroupFamily.dhKeyExchangeProb, PrimeOrderGroupFamily.dhExecutionProb, ofWords,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
  have hideal : ∀ n, wordIdealGameProb setup adversary n =
      (F.dhKeyExchangeProb setup).idealGame (fun _ => F.dhIdealKey) (ofWords adversary) n :=
    fun n => by
      simp only [wordIdealGameProb, KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView,
        PrimeOrderGroupFamily.dhKeyExchangeProb, PrimeOrderGroupFamily.dhExecutionProb,
        PrimeOrderGroupFamily.dhIdealKey, ofWords, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
        Function.comp_def]
  simpa only [hreal, hideal] using
    PrimeOrderGroupFamily.DDH.dhKeyExchangeProb_eavSecure hDDH (ofWords adversary)
      (isPPT_ofWords hA)

end WordLevel

/-- In the man-in-the-middle execution on `d23`, the adversary shares keys with both parties
while Alice's and Bob's views match the eavesdropper's view of honest executions. -/
example :
    (∀ o ∈ (schnorrGroups.dhMitmExecution d23).support,
      o.adversaryAliceKey = o.aliceView.key ∧ o.adversaryBobKey = o.bobView.key) ∧
    (schnorrGroups.dhMitmExecution d23).map PrimeOrderGroupFamily.DHMitmOutcome.aliceView =
      KeyExchange.realView (schnorrGroups.dhExecution d23) ∧
    (schnorrGroups.dhMitmExecution d23).map PrimeOrderGroupFamily.DHMitmOutcome.bobView =
      KeyExchange.realView (schnorrGroups.dhExecution d23) :=
  ⟨schnorrGroups.dhMitmExecution_keys d23, schnorrGroups.map_aliceView_dhMitmExecution d23,
    schnorrGroups.map_bobView_dhMitmExecution d23⟩

/-- Over a setup law the attack draws the group first, and Alice's view still has the law of the
eavesdropper's view of an honest execution. -/
example (setup : ℕ → PMF schnorrGroups.Desc) (n : ℕ) :
    ((setup n).bind schnorrGroups.dhMitmExecution).map
        PrimeOrderGroupFamily.DHMitmOutcome.aliceView =
      KeyExchange.realView ((schnorrGroups.dhKeyExchange setup).execute n) := by
  simp only [PMF.map_bind, PrimeOrderGroupFamily.map_aliceView_dhMitmExecution,
    PrimeOrderGroupFamily.dhKeyExchange, KeyExchange.realView, PMF.monad_bind_eq_bind,
    PMF.bind_bind]

/- ### The XOR protocol -/

/-- The XOR key-exchange protocol is correct, yet `xorEavesdropper` achieves advantage `≥ 1/2`
at `n = 8`, refuting `EavSecureBits`. -/
example : KeyExchange.xorKeyExchange.Correct ∧
    (1 / 2 : ℝ≥0) ≤ Game.advantage
      (KeyExchange.xorKeyExchange.realGame KeyExchange.xorEavesdropper 8)
      (KeyExchange.xorKeyExchange.idealGame (fun n _ => BitString.uniformList n)
        KeyExchange.xorEavesdropper 8) ∧
    ¬ KeyExchange.xorKeyExchange.EavSecureBits KeyExchange.encXorTranscript :=
  ⟨KeyExchange.xorKeyExchange_correct,
    KeyExchange.half_le_advantage_xorEavesdropper (by norm_num),
    KeyExchange.not_eavSecureBits_xorKeyExchange⟩

/- ### Public-key EAV-to-CPA -/

/-- Public-key eavesdropping security (`WordINDCPA`) lifts to multi-query encryption-oracle CPA
security (`WordINDCPAOracle`) when honest encryption is uniform strict PPT. -/
example {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (henc : IsPPTOn Encryption.encEncryptInput encBits (fun p => encrypt p.1 p.2.1 p.2.2))
    (hcpa : Encryption.WordINDCPA keyGen encrypt) :
    Encryption.WordINDCPAOracle keyGen encrypt :=
  Encryption.WordINDCPA.wordINDCPAOracle henc hcpa

end CslibFrontierTests.Crypto.KeyExchange

end

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.KeyExchangeKeyGuessing

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
  CslibFrontierTests.Crypto.PrimeOrderGroupFixture Turing.MultiTapeTM
open scoped ENNReal NNReal

open KeyExchange

/- ### Mutually inverse Diffie–Hellman / CDH adversary maps -/

example (F : PrimeOrderGroupFamily) (A : F.CDHAdversary) :
    F.dhToCDHAdversary (F.cdhToDHKeyGuesser A) = A :=
  rfl

example (F : PrimeOrderGroupFamily) (A : KeyGuesser F.DHTranscript F.DHKey) :
    F.cdhToDHKeyGuesser (F.dhToCDHAdversary A) = A :=
  rfl

/- ### Fixed-group Diffie–Hellman nonvacuity and concrete PPT witness -/

example (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ¬ (F.dhKeyExchangeProb fun _ => PMF.pure d).AnonKESecure F.encDHTranscript F.encDHKey := by
  intro h
  have hdl := ((F.dhKeyExchangeProb_anonKESecure_iff_cdh _ h.2.1).mp h).discreteLog
    (guessZero F) (guessZero_isPPT F)
  simp only [succProbability_discreteLogGame_guessZero] at hdl
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)) hdl

example :
    KeyGuesser.IsPPT schnorrGroups.encDHTranscript schnorrGroups.encDHKey
      (fun _ t => pure (t.aliceShare + t.bobShare)) := by
  open scoped PrimeOrderGroupFamily in
  have hcmp : ComputableInPolyTime
      (fun input : ℕ × schnorrGroups.DHTranscript =>
        schnorrGroups.encDHKey input.2 (input.2.aliceShare + input.2.bobShare))
      (encProd encUnary schnorrGroups.encDHTranscript) encBits := by
    fun_prop
  simpa [KeyGuesser.IsPPT] using hcmp.isPPTOn

/- ### Attacking the 3-message XOR protocol -/

private def xorKeyGuesser : KeyGuesser KeyExchange.XorTranscript fun _ => List Bool :=
  fun _ t => pure t.xorAll

private theorem isPPT_xorKeyGuesser :
    xorKeyGuesser.IsPPT KeyExchange.encXorTranscript fun _ => encBits := by
  have hrec : ComputableInPolyTime (fun input : ℕ × KeyExchange.XorTranscript =>
      input.2.xorAll) (encProd encUnary KeyExchange.encXorTranscript) encBits := by
    unfold KeyExchange.XorTranscript.xorAll
    fun_prop
  exact hrec.isPPTOn

private theorem anonKEGame_xorKeyGuesser (n : ℕ) :
    KeyExchange.xorKeyExchange.anonKEGame xorKeyGuesser n = PMF.pure true := by
  rw [← KeyExchange.realGame_xorEavesdropper n]
  simp only [anonKEGame, KeyExchange.realGame, Game.withSetup, KeyExchange.realView, xorKeyGuesser,
    KeyExchange.xorEavesdropper, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  exact congrArg _ (funext fun outcome => congrArg PMF.pure (decide_eq_decide.mpr eq_comm))

example : ¬ KeyExchange.xorKeyExchange.AnonKESecure KeyExchange.encXorTranscript
    fun _ => encBits := by
  intro h
  have hneg := h.2.2 xorKeyGuesser isPPT_xorKeyGuesser
  simp only [Game.succProbability, anonKEGame_xorKeyGuesser, PMF.pure_apply, ite_true,
    ENNReal.toNNReal_one] at hneg
  exact not_negligible_const one_ne_zero hneg

-- Empty guess spaces invalidate a security claim even outside the transcript support.
example {T : Type} {K : T → Type} [∀ t, DecidableEq (K t)]
    (protocol : KeyExchange T K) (encT : T ↪ List Bool) (encK : (t : T) → K t ↪ List Bool)
    (t : T) (empty : IsEmpty (K t)) : ¬ protocol.AnonKESecure encT encK := by
  rintro ⟨⟨A, _⟩, _⟩
  obtain ⟨k, _⟩ := (ProbComp.eval (A 0 t)).support_nonempty
  exact empty.false k

/- ### Satisfying instance: half-leaking protocol -/

private noncomputable def halfLeakKE :
    KeyExchange (List Bool) fun _ => List Bool × List Bool where
  execute n := do
    let leftHalf ← BitString.uniformList n
    let rightHalf ← BitString.uniformList n
    return ⟨leftHalf, (leftHalf, rightHalf), (leftHalf, rightHalf)⟩

private theorem halfLeakKE_anonKESecure :
    halfLeakKE.AnonKESecure encBits fun _ => encProd encBits encBits := by
  refine ⟨⟨fun _ _ => pure ([], []), ?_⟩,
    KeyEncodingRecognizable.of_decoder encBits (Decoder.pair Decoder.bits Decoder.bits), ?_⟩
  · refine (ComputableInPolyTime.const (encProd encBits encBits ([], []))).isPPTOn.congr
      fun _ => ?_
    simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  intro A _
  refine negligible_of_le negligible_one_div_two_pow fun n => ?_
  have hle : halfLeakKE.anonKEGame A n true ≤ (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ENNReal) := by
    simp only [KeyExchange.anonKEGame, Game.withSetup, halfLeakKE,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply]
    calc
      ∑' x : List Bool, (BitString.uniformList n x) *
          ((BitString.uniformList n).bind fun y =>
            (ProbComp.eval (A n x)).bind fun g => PMF.pure (decide (g = (x, y)))) true
          ≤ ∑' x : List Bool,
              (BitString.uniformList n x) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ENNReal) := by
            refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ zero_le
            rw [PMF.bind_comm, PMF.bind_apply]
            calc
              ∑' g : List Bool × List Bool, ProbComp.eval (A n x) g *
                  ((BitString.uniformList n).bind fun y => PMF.pure (decide (g = (x, y)))) true
                  ≤ ∑' g : List Bool × List Bool,
                      ProbComp.eval (A n x) g * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ENNReal) := by
                    refine tsum_le_tsum fun g => mul_le_mul_of_nonneg_left ?_ zero_le
                    by_cases hg : g.1 = x
                    · have hsub :
                          ((BitString.uniformList n).bind fun y =>
                            PMF.pure (decide (g = (x, y)))) true =
                          (BitString.uniformList n).bind (fun y => PMF.pure (decide (g.2 = y)))
                            true := by
                        congr 1; ext y; simp [Prod.ext_iff, hg]
                      rw [hsub, PMF.bind_pure_decide_eq_apply_true]
                      simpa using BitString.uniformList_apply_le n g.2
                    · have hzero :
                          ((BitString.uniformList n).bind fun y =>
                            PMF.pure (decide (g = (x, y)))) true = 0 := by
                        simp [Prod.ext_iff, hg]
                      simp [hzero]
              _ = (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ENNReal) := by
                    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ = (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ENNReal) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
    ENNReal.toNNReal_mono ENNReal.coe_ne_top hle

example :
    halfLeakKE.Correct ∧
      halfLeakKE.AnonKESecure encBits fun _ => encProd encBits encBits :=
  ⟨fun n outcome h => by
    simp only [halfLeakKE, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl,
   halfLeakKE_anonKESecure⟩

/- ### Negative witness: plaintext-leaking protocol with a non-recognizable subtype key space -/

private abbrev subtypeKey (P : List Bool → Bool) (t : List Bool × Fin 3) : Type :=
  { i : Fin 3 // i = 0 ∨ i = if P t.1 then 1 else 2 }

private def encLeakTranscript : (List Bool × Fin 3) ↪ List Bool :=
  encProd encBits (Fin.valEmbedding.trans encNat)

private def encSubtypeKey (P : List Bool → Bool) (t : List Bool × Fin 3) :
    subtypeKey P t ↪ List Bool :=
  (Function.Embedding.subtype _).trans (Fin.valEmbedding.trans encNat)

private noncomputable def leakSubtypeKE (P : List Bool → Bool) :
    KeyExchange (List Bool × Fin 3) (subtypeKey P) where
  execute n :=
    let k : subtypeKey P (encNat n, if P (encNat n) then 1 else 2) :=
      ⟨if P (encNat n) then 1 else 2, Or.inr rfl⟩
    PMF.pure ⟨(encNat n, k.val), k, k⟩

/-- A correct plaintext-leaking protocol over a non-recognizable subtype key space containing a
trivial PPT-computable dummy key `0`: the inhabitedness guard holds, yet `KeyEncodingRecognizable`
fails (via `Cslib.Complexity.diagonal_notMem_P`) and `AnonKESecure` is refuted. -/
example :
    (leakSubtypeKE Cslib.Complexity.diagonal).Correct ∧
      (∃ A : KeyGuesser (List Bool × Fin 3) (subtypeKey Cslib.Complexity.diagonal),
        A.IsPPT encLeakTranscript (encSubtypeKey Cslib.Complexity.diagonal)) ∧
      ¬ KeyEncodingRecognizable encLeakTranscript (encSubtypeKey Cslib.Complexity.diagonal) ∧
      ¬ (leakSubtypeKE Cslib.Complexity.diagonal).AnonKESecure encLeakTranscript
        (encSubtypeKey Cslib.Complexity.diagonal) := by
  have hcorr : (leakSubtypeKE Cslib.Complexity.diagonal).Correct := by
    intro n outcome ho
    simp only [leakSubtypeKE, PMF.support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
  have hdum : ∃ A : KeyGuesser (List Bool × Fin 3) (subtypeKey Cslib.Complexity.diagonal),
      A.IsPPT encLeakTranscript (encSubtypeKey Cslib.Complexity.diagonal) := by
    refine ⟨fun _ _ => pure ⟨0, Or.inl rfl⟩,
      (ComputableInPolyTime.const (encNat 0)).isPPTOn.congr fun _ => ?_⟩
    simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hnotrec :
      ¬ KeyEncodingRecognizable encLeakTranscript (encSubtypeKey Cslib.Complexity.diagonal) := by
    rintro ⟨isKey, hisKey, hmem⟩
    let f : List Bool → Bool := fun w => isKey ((w, (0 : Fin 3)), encNat 1)
    have hf : ComputableInPolyTime f encBits encBool :=
      hisKey.comp ((ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (0 : Fin 3))).prod
        (ComputableInPolyTime.const (encNat 1)))
    refine Cslib.Complexity.diagonal_notMem_P ⟨f, hf, fun w => ?_⟩
    simp only [Set.mem_ofPred_eq, f, hmem]
    constructor
    · intro hd
      exact ⟨⟨1, Or.inr (by simp [hd])⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, hval⟩
      have hx1 : x.val = 1 := encNat.injective hval
      cases hd : Cslib.Complexity.diagonal w
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hx
        rcases hx with rfl | rfl <;> simp at hx1
      · rfl
  exact ⟨hcorr, hdum, hnotrec, fun hsec => hnotrec hsec.2.1⟩

/-- Via `AnonKESecure.negligible_word`, `leakSubtypeKE P` fails `AnonKESecure` for every predicate
`P : List Bool → Bool` (even decidable ones) because echoing the transcript's second coordinate
recovers the encoded key with probability `1`. -/
example (P : List Bool → Bool) :
    ¬ (leakSubtypeKE P).AnonKESecure encLeakTranscript (encSubtypeKey P) := by
  intro hsec
  let echo : ℕ → (List Bool × Fin 3) → ProbComp (List Bool) :=
    fun _ t => pure (encNat t.2.val)
  have hecho : IsPPTOn (encProd encUnary encLeakTranscript) encBits
      (fun input => echo input.1 input.2) :=
    (((ComputableInPolyTime.snd encBits (Fin.valEmbedding.trans encNat)).comp
      (.snd encUnary encLeakTranscript)).encoding_comp).isPPTOn
  have hneg := hsec.negligible_word echo hecho
  have hone : ∀ n, Game.succProbability (Game.withSetup ((leakSubtypeKE P).execute n)
      fun outcome => do
        let guess ← echo n outcome.transcript
        return decide (guess = encSubtypeKey P outcome.transcript outcome.aliceKey)) = 1 := by
    intro n
    simp only [leakSubtypeKE, Game.withSetup, echo, encSubtypeKey, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype, Fin.valEmbedding_apply, decide_true, Game.succProbability,
      PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  exact not_negligible_const one_ne_zero (hneg.congr hone)

/- ### Necessity of `Correct` for Alice-key / Bob-key equivalence -/

private noncomputable def splitKE : KeyExchange Unit fun _ => Bool where
  execute _ := PMF.pure ⟨(), true, false⟩

example : ¬ splitKE.Correct := fun h => by
  have := h 0 ⟨(), true, false⟩ (by simp [splitKE])
  simp at this

example (n : ℕ) :
    splitKE.anonKEGame (fun _ _ => pure false) n = PMF.pure false ∧
    (Game.withSetup (splitKE.execute n) fun outcome => do
        let guess ← (pure false : ProbComp Bool)
        return decide (guess = outcome.bobKey)) = PMF.pure true := by
  constructor <;> simp [splitKE, anonKEGame, Game.withSetup]

end CslibFrontierTests.Crypto.KeyExchangeKeyGuessing

end
