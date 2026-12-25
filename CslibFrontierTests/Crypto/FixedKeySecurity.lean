/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping
import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.HomomorphicExample

/-!
Tests of the explicit circular experiment and fixed-key security reduction. Plaintext leakage
fails the circular premise, including when the ciphertext marginal hides it but the public key
reveals it. A message-discarding algorithm inhabits the security and native hypotheses, but
explicitly fails correctness; it is not a secure cryptosystem example.
-/

namespace CslibFrontierTests.Crypto.FixedKeySecurity

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Homomorphic Cslib.Probability
open Turing.MultiTapeTM

private def keyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [true])

private def leak (_ : ℕ) (_ : List Bool) (bit : Bool) : ProbComp (List Bool) := pure [bit]

private def readSelf (_ : ℕ) (word : List Bool) : ProbComp Bool :=
  pure (((FixedKey.publicKeyDecoder.decode word).2.headD []).headD false)

private theorem readSelf_ppt : IsPPT encBool readSelf := by
  have hdecode := FixedKey.publicKeyDecoder.computableInPolyTime
  dsimp only [FixedKey.encPublicKey, Encryption.encCircularPublicKey] at hdecode
  have hread : ComputableInPolyTime
      (fun word => ((FixedKey.publicKeyDecoder.decode word).2.headD []).headD false)
      encBits encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      ((ComputableInPolyTime.headD (encA := encBits) []).comp hdecode.snd')
  exact hread.isPPTOn.preprocess (ComputableInPolyTime.snd encUnary encBits)

private theorem eval_readSelf (real : Bool) (n : ℕ) :
    distinguishingGame
      ((ProbComp.eval (Encryption.circularPublicKey keyGen leak real n)).map
        Encryption.encCircularPublicKey) (readSelf n) = PMF.pure real := by
  cases real <;>
    simp [distinguishingGame_eq_bind, Encryption.circularPublicKey, keyGen, leak, readSelf,
      ProbComp.eval_pure, FixedKey.publicKeyDecoder.decode_enc]

-- The circular definition rejects the real-versus-zero leakage with advantage exactly one.
theorem not_circularSecure_leak : ¬ Encryption.CircularSecure keyGen leak := by
  intro hcircular
  have hnegligible := hcircular readSelf readSelf_ppt
  simp only [eval_readSelf] at hnegligible
  have hone : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
    simp [Game.advantage, Game.succProbability]
  rw [hone] at hnegligible
  exact not_negligible_const one_ne_zero hnegligible

-- The ciphertext marginal alone hides the experiment bit, while its correlation with the
-- public key reveals it. This fixture is deliberately insecure and checks joint visibility.
private noncomputable def maskedKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) :=
  (fun bit => ([bit], [true])) <$> ProbComp.uniform Bool

private def maskedEncrypt (_ : ℕ) (pk : List Bool) (bit : Bool) : ProbComp (List Bool) :=
  pure [pk.headD false ^^ bit]

private def readJoint (_ : ℕ) (word : List Bool) : ProbComp Bool :=
  let artifact := FixedKey.publicKeyDecoder.decode word
  pure (artifact.1.headD false ^^ (artifact.2.headD []).headD false)

private theorem readJoint_ppt : IsPPT encBool readJoint := by
  have hdecode := FixedKey.publicKeyDecoder.computableInPolyTime
  dsimp only [FixedKey.encPublicKey, Encryption.encCircularPublicKey] at hdecode
  have hpublic := (ComputableInPolyTime.headD (encA := encBool)
    (encL := encBits) false).comp hdecode.fst'
  have hcipher := (ComputableInPolyTime.headD (encA := encBool)
    (encL := encBits) false).comp
    ((ComputableInPolyTime.headD (encA := encBits) []).comp hdecode.snd')
  have hread : ComputableInPolyTime
      (fun word => (FixedKey.publicKeyDecoder.decode word).1.headD false ^^
        ((FixedKey.publicKeyDecoder.decode word).2.headD []).headD false)
      encBits encBool := by fun_prop
  exact hread.isPPTOn.preprocess (ComputableInPolyTime.snd encUnary encBits)

private theorem eval_masked (real : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.circularPublicKey maskedKeyGen maskedEncrypt real n) =
      (PMF.uniformOfFintype Bool).map (fun bit => ([bit], [[bit ^^ real]])) := by
  cases real <;>
    simp [Encryption.circularPublicKey, maskedKeyGen, maskedEncrypt, PMF.map, Function.comp_def]

example (n : ℕ) :
    (ProbComp.eval (Encryption.circularPublicKey maskedKeyGen maskedEncrypt true n)).map
      Prod.snd =
    (ProbComp.eval (Encryption.circularPublicKey maskedKeyGen maskedEncrypt false n)).map
      Prod.snd := by
  simp only [eval_masked, PMF.map_comp, Function.comp_def]
  ext ciphertexts
  by_cases hfalse : ciphertexts = [[false]] <;>
    by_cases htrue : ciphertexts = [[true]] <;>
    simp [PMF.map_apply, tsum_fintype, hfalse, htrue]

private theorem eval_readJoint (real : Bool) (n : ℕ) :
    distinguishingGame
      ((ProbComp.eval (Encryption.circularPublicKey maskedKeyGen maskedEncrypt real n)).map
        Encryption.encCircularPublicKey) (readJoint n) = PMF.pure real := by
  rw [eval_masked]
  simp [distinguishingGame_eq_bind, readJoint, FixedKey.publicKeyDecoder.decode_enc, PMF.map,
    Function.comp_def]

example : ¬ Encryption.CircularSecure maskedKeyGen maskedEncrypt := by
  intro hcircular
  have hnegligible := hcircular readJoint readJoint_ppt
  simp only [eval_readJoint] at hnegligible
  have hone : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
    simp [Game.advantage, Game.succProbability]
  rw [hone] at hnegligible
  exact not_negligible_const one_ne_zero hnegligible

private def forgetful : Scheme where
  keyGen := keyGen
  encrypt _ _ _ := pure []
  decrypt _ _ _ := false
  evaluate _ _ _ _ := pure []
  permitted _ _ := True

private theorem forgetful_secure : Encryption.INDCPA forgetful.keyGen forgetful.encrypt := by
  intro adversary _
  have heq (n : ℕ) :
      ProbComp.eval (Encryption.game forgetful.keyGen forgetful.encrypt adversary false n) =
      ProbComp.eval (Encryption.game forgetful.keyGen forgetful.encrypt adversary true n) := by
    simp [Encryption.game, Encryption.gameOn, forgetful]
  simpa only [heq, Game.advantage_self] using negligible_zero

private theorem forgetful_circular : Encryption.CircularSecure
    forgetful.keyGen forgetful.encrypt := by
  have heq (n : ℕ) :
      ProbComp.eval (Encryption.circularPublicKey forgetful.keyGen forgetful.encrypt true n) =
      ProbComp.eval (Encryption.circularPublicKey forgetful.keyGen forgetful.encrypt false n) := by
    simp [Encryption.circularPublicKey, forgetful, keyGen]
  simp only [Encryption.CircularSecure, heq]
  exact ComputationallyIndistinguishable.refl _

private theorem keyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) forgetful.keyGen := by
  change IsPPTOn encUnary (encProd encBits encBits) (fun _ : ℕ => pure ([], [true]))
  ppt

private theorem encrypt_ppt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => forgetful.encrypt p.1 p.2.1 p.2.2) := by
  dsimp only [forgetful]
  ppt

private theorem secret_width (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (forgetful.keyGen n)).support) : keys.2.length = 1 := by
  have heq : keys = ([], [true]) := by simpa [forgetful, keyGen] using hkeys
  simp [heq]

private def forgetfulCircuits : DecryptionCircuits forgetful (fun _ => 1) (fun _ => 0) where
  circuit _ := Circuit.oneGate (.const false) Fin.elim0
  correct _ _ _ _ _ := by simp [Circuit.eval_oneGate, Boolean.interpretation, forgetful]

-- All security premises have concrete inhabitants. The actual output scheme is used.
example : Encryption.INDCPA (FixedKey.scheme forgetfulCircuits).keyGen
    (FixedKey.scheme forgetfulCircuits).encrypt :=
  FixedKey.indCPA_scheme forgetfulCircuits forgetful_secure forgetful_circular keyGen_ppt
    encrypt_ppt secret_width

-- This fixture cannot satisfy correctness: its ciphertext discards the challenge bit.
example : ¬ forgetful.Correct := by
  intro hcorrect
  have h := hcorrect.decrypt_encrypt 0 ([], [true]) (by simp [forgetful, keyGen])
    true [] (by simp [forgetful])
  simp [forgetful] at h

-- Malformed state is still a valid input to the certified guessing stage.
private def stateful : Encryption.Adversary where
  choose _ pk := pure { msg₀ := pk.headD false, msg₁ := !(pk.headD false), state := pk }
  guess _ state ciphertext := pure (ciphertext.headD false ^^ state.headD false)

private theorem stateful_ppt : stateful.IsPPT := by
  open scoped Encryption in
  constructor <;> dsimp only [stateful] <;> ppt

example : (FixedKey.zeroAdversary forgetful stateful).IsPPT :=
  FixedKey.isPPT_zeroAdversary encrypt_ppt stateful_ppt keyGen_ppt

example (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game forgetful.keyGen forgetful.encrypt
      (FixedKey.zeroAdversary forgetful stateful) bit n) = PMF.pure false := by
  rw [FixedKey.eval_zeroAdversary forgetful stateful bit n 1 (secret_width n)]
  simp [Encryption.circularPublicKey, FixedKey.publicKeyGame, forgetful, keyGen, stateful,
    FixedKey.encPublicKey, Encryption.encCircularPublicKey, encProd, encBits_apply, encList,
    delimit]

-- Non-vacuity and concrete refutation witnesses for the finite-control transfer.
private theorem forgetful_hcirc :
    Game.IndistinguishableWithin
      (fun D n => distinguishingGame ((ProbComp.eval
        (Encryption.circularPublicKey forgetful.keyGen forgetful.encrypt true n)).map
          Encryption.encCircularPublicKey) (D n))
      (fun D n => distinguishingGame ((ProbComp.eval
        (Encryption.circularPublicKey forgetful.keyGen forgetful.encrypt false n)).map
          Encryption.encCircularPublicKey) (D n))
      WithinDistinguisherControl (fun _ _ => 0) := by
  intro n B D _
  simp [distinguishingGame, Game.withSetup, Encryption.circularPublicKey, forgetful, keyGen]

private theorem forgetful_hbase :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (Encryption.game forgetful.keyGen forgetful.encrypt
        adversary false n))
      (fun adversary n => ProbComp.eval (Encryption.game forgetful.keyGen forgetful.encrypt
        adversary true n))
      (Encryption.WithinStageControl encBool) (fun _ _ => 0) := by
  intro n B adv _
  simp [Encryption.game, Encryption.gameOn, forgetful]

example :
    ∃ _kCirc _sCirc cCirc dCirc _kZero _sZero cZero dZero : ℕ,
      1 ≤ cCirc ∧ 1 ≤ dCirc ∧ 1 ≤ cZero ∧ 1 ≤ dZero ∧
        Game.IndistinguishableWithin
          (fun adversary n => ProbComp.eval (Encryption.game
            (FixedKey.scheme forgetfulCircuits).keyGen
            (FixedKey.scheme forgetfulCircuits).encrypt adversary false n))
          (fun adversary n => ProbComp.eval (Encryption.game
            (FixedKey.scheme forgetfulCircuits).keyGen
            (FixedKey.scheme forgetfulCircuits).encrypt adversary true n))
          (Encryption.WithinStageControl encBool)
          fun _ _ => 2 * (0 : NNReal) + 0 := by
  obtain ⟨kCirc, sCirc, cCirc, dCirc, kZero, sZero, cZero, dZero,
      hcCirc, hdCirc, hcZero, hdZero, hconc⟩ :=
    FixedKey.indistinguishableWithin_scheme keyGen_ppt encrypt_ppt secret_width forgetfulCircuits
  exact ⟨kCirc, sCirc, cCirc, dCirc, kZero, sZero, cZero, dZero,
    hcCirc, hdCirc, hcZero, hdZero, hconc forgetful_hcirc forgetful_hbase⟩

example : Encryption.INDCPA (FixedKey.scheme forgetfulCircuits).keyGen
    (FixedKey.scheme forgetfulCircuits).encrypt :=
  FixedKey.indCPA_scheme_of_controlWithin keyGen_ppt encrypt_ppt secret_width forgetfulCircuits
    forgetful_hcirc (fun _ _ => negligible_zero) forgetful_hbase (fun _ _ _ => negligible_zero)

example :
    ¬ Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (Encryption.game (FixedKey.keyGen FixedKey.baseLeakScheme)
        (FixedKey.encrypt FixedKey.baseLeakScheme) adversary false n))
      (fun adversary n => ProbComp.eval (Encryption.game (FixedKey.keyGen FixedKey.baseLeakScheme)
        (FixedKey.encrypt FixedKey.baseLeakScheme) adversary true n))
      (Encryption.WithinStageControl encBool) (fun _ _ => (1 / 2 : NNReal)) :=
  FixedKey.not_indistinguishableWithin_baseLeakScheme fun _ _ _ => ⟨0, by norm_num⟩

/-! ### Canonical public-key framing, width validation, and `PolyTime` regression tests -/

section CanonicalFramingRegressions

open CslibFrontierTests.HomomorphicExample

private def delimitMalleated : List Bool → List Bool
  | [] => [true]
  | b :: w => true :: b :: delimitMalleated w

private theorem delimitMalleated_spec (w : List Bool) :
    delimitMalleated w ≠ delimit w ∧
      undelimit (delimitMalleated w) = w ∧
      dropDelimited (delimitMalleated w) = [] ∧
      frames (delimitMalleated w) = [w] := by
  have hcore :
      delimitMalleated w ≠ delimit w ∧
        undelimit (delimitMalleated w) = w ∧
        dropDelimited (delimitMalleated w) = [] := by
    induction w with
    | nil => exact ⟨by decide, rfl, rfl⟩
    | cons b u ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨fun h => ?_, ?_, ?_⟩
      · simp only [delimitMalleated, delimit_cons, List.cons.injEq, true_and] at h
        exact h1 h
      · simp only [delimitMalleated, undelimit_true_cons_cons, h2]
      · simp only [delimitMalleated, dropDelimited_true_cons_cons, h3]
  obtain ⟨h1, h2, h3⟩ := hcore
  have hne : delimitMalleated w ≠ [] := by cases w <;> simp [delimitMalleated]
  refine ⟨h1, h2, h3, ?_⟩
  rw [frames_of_ne_nil hne, h2, h3, frames_nil]

private theorem frames_encList_append_malleated (pre : List (List Bool)) (last : List Bool) :
    frames (encList encBits pre ++ delimitMalleated last) = pre ++ [last] := by
  induction pre with
  | nil => simp [(delimitMalleated_spec last).2.2.2]
  | cons x xs ih =>
    rw [encList_cons, encBits_apply, List.append_assoc, frames_delimit_append, ih, List.cons_append]

private def malleateWordList (ws : List (List Bool)) (hne : ws ≠ []) : List Bool :=
  encList encBits ws.dropLast ++ delimitMalleated (ws.getLast hne)

private theorem validPublicKey_delimitMalleated (pk₀ : List Bool) :
    FixedKey.validPublicKey (delimitMalleated pk₀) = false := by
  obtain ⟨hne, hund, hdrop, _⟩ := delimitMalleated_spec pk₀
  rw [Bool.eq_false_iff]
  intro h
  rw [FixedKey.validPublicKey, beq_iff_eq] at h
  have hdec : FixedKey.publicKeyDecoder.decode (delimitMalleated pk₀) = (pk₀, []) := by
    change (undelimit (delimitMalleated pk₀),
        (frames (dropDelimited (delimitMalleated pk₀))).map id) = (pk₀, [])
    simp only [hund, hdrop, frames_nil, List.map_nil]
  rw [hdec] at h
  simp only [FixedKey.encPublicKey, Encryption.encCircularPublicKey, encProd_apply, encBits_apply,
    encList_nil, List.append_nil] at h
  exact hne h.symm

private theorem validPublicKey_malleateWordList (pk₀ : List Bool)
    (encryptedKey : List (List Bool)) (hne : encryptedKey ≠ []) :
    FixedKey.validPublicKey (delimit pk₀ ++ malleateWordList encryptedKey hne) = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [FixedKey.validPublicKey, beq_iff_eq] at h
  have hsplit : encryptedKey = encryptedKey.dropLast ++ [encryptedKey.getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have hframes : frames (malleateWordList encryptedKey hne) = encryptedKey := by
    simp only [malleateWordList, frames_encList_append_malleated]
    exact hsplit.symm
  have hdec : FixedKey.publicKeyDecoder.decode
      (delimit pk₀ ++ malleateWordList encryptedKey hne) = (pk₀, encryptedKey) := by
    change (undelimit _, (frames (dropDelimited _)).map id) = (pk₀, encryptedKey)
    simp only [undelimit_delimit_append, dropDelimited_delimit_append, hframes, List.map_id]
  rw [hdec] at h
  have henc : FixedKey.encPublicKey (pk₀, encryptedKey) =
      delimit pk₀ ++ (encList encBits encryptedKey.dropLast ++
        delimit (encryptedKey.getLast hne)) := by
    conv_lhs => rw [hsplit]
    simp [FixedKey.encPublicKey, Encryption.encCircularPublicKey, encProd_apply, encBits_apply,
      encList_append]
  rw [henc, malleateWordList] at h
  exact (delimitMalleated_spec _).1
    (List.append_cancel_left (List.append_cancel_left h)).symm

-- Exact image characterization of `validPublicKey` on empty, singleton, and canonical words.
example : FixedKey.validPublicKey [] = false ∧
    FixedKey.validPublicKey [true] = false ∧
    (FixedKey.validPublicKey [false] = true ↔
      ∃ pk₀ encryptedKey, FixedKey.encPublicKey (pk₀, encryptedKey) = [false]) ∧
    FixedKey.validPublicKey [false] = true :=
  ⟨by decide +kernel, by decide +kernel, FixedKey.validPublicKey_eq_true_iff [false],
    by decide +kernel⟩

-- Universal trailing-bit rejection in `FixedKey.decrypt` (closes Exploit 1).
example {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (n : ℕ) (sk ct tail : List Bool)
    (hct : ct.length = ciphertextWidth n) (htail : tail ≠ []) :
    FixedKey.decrypt D n sk (ct ++ tail) = false := by
  refine FixedKey.decrypt_eq_false_of_length_ne D n (Or.inr ?_)
  have hpos : 0 < tail.length := List.length_pos_iff.mpr htail
  rw [List.length_append, hct]
  omega

-- Universal secret/ciphertext boundary rejection in `FixedKey.decrypt` (closes Exploit 2).
example {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (n : ℕ) (sk ct : List Bool) :
    (0 < secretWidth n → FixedKey.decrypt D n [] (sk ++ ct) = false) ∧
    (0 < ciphertextWidth n → FixedKey.decrypt D n (sk ++ ct) [] = false) :=
  ⟨fun hpos => FixedKey.decrypt_eq_false_of_length_ne D n (Or.inl (by simp; omega)),
    fun hpos => FixedKey.decrypt_eq_false_of_length_ne D n (Or.inr (by simp; omega))⟩

-- Concrete positive vs negative separation on `decryptionCircuits` (`secretWidth = 1`,
-- `ciphertextWidth = 2`), plus zero-width `(0, 0)` edge case via `decrypt_eq_true_iff`.
example :
    FixedKey.decrypt decryptionCircuits 0 [true] [false, false] = true ∧
    FixedKey.decrypt decryptionCircuits 0 [true] [false, false, false] = false ∧
    FixedKey.decrypt decryptionCircuits 0 [] [true, false, false] = false ∧
    FixedKey.decrypt decryptionCircuits 0 [true, false, false] [] = false := by
  decide +kernel

private def zeroWidthScheme : Scheme where
  keyGen _ := pure ([], [])
  encrypt _ _ _ := pure []
  decrypt _ _ _ := true
  evaluate _ _ _ _ := pure []
  permitted _ _ := True

private def zeroWidthCircuits : DecryptionCircuits zeroWidthScheme (fun _ => 0) (fun _ => 0) where
  circuit _ := Circuit.oneGate (.const true) Fin.elim0
  correct _ _ _ _ _ := by simp [Circuit.eval_oneGate, Boolean.interpretation, zeroWidthScheme]

example :
    (FixedKey.decrypt zeroWidthCircuits 0 [] [] = true ↔
      ([] : List Bool).length = 0 ∧ ([] : List Bool).length = 0 ∧
        (zeroWidthCircuits.circuit 0).eval Boolean.interpretation
          (BitString.ofList 0 []) 0 = true) ∧
    FixedKey.decrypt zeroWidthCircuits 0 [] [] = true ∧
    FixedKey.decrypt zeroWidthCircuits 0 [false] [] = false ∧
    FixedKey.decrypt zeroWidthCircuits 0 [] [false] = false :=
  ⟨FixedKey.decrypt_eq_true_iff zeroWidthCircuits 0 [] [],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Universal rejection of same-length `delimitMalleated` and empty `pk` in `FixedKey.encrypt`
-- (closes Exploit 3), plus concrete separation from canonical `[false]` and `encPublicKey`.
example (E : Scheme) (n : ℕ) (bit : Bool) (pk₀ : List Bool) :
    FixedKey.encrypt E n (delimitMalleated pk₀) bit = pure [] ∧
    FixedKey.encrypt E n [] bit = pure [] :=
  ⟨FixedKey.encrypt_of_validPublicKey_eq_false E n (validPublicKey_delimitMalleated pk₀) bit,
    FixedKey.encrypt_of_validPublicKey_eq_false E n rfl bit⟩

example :
    ProbComp.eval (FixedKey.encrypt tagged 0 [] true) = PMF.pure [] ∧
    ProbComp.eval (FixedKey.encrypt tagged 0 [false] true) = PMF.pure [true, false] ∧
    ProbComp.eval (FixedKey.encrypt tagged 0 (delimitMalleated [true]) true) = PMF.pure [] ∧
    ProbComp.eval (FixedKey.encrypt tagged 0 (FixedKey.encPublicKey ([true], [])) true) =
      PMF.pure [false, false] := by
  refine ⟨by simp [FixedKey.encrypt_of_validPublicKey_eq_false tagged 0
      (rfl : FixedKey.validPublicKey [] = false)],
    ?_,
    by simp [FixedKey.encrypt_of_validPublicKey_eq_false tagged 0
      (validPublicKey_delimitMalleated [true])],
    by simp [tagged]⟩
  change ProbComp.eval (FixedKey.encrypt tagged 0 (FixedKey.encPublicKey ([], [])) true) =
    PMF.pure [true, false]
  simp [tagged]

-- Universal rejection of same-length malleated `encryptedKey` framing and arity mismatch in
-- `FixedKey.evaluate` (closes Exploit 4), plus concrete separation on `tagged`.
example {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (n : ℕ) (pk₀ : List Bool) (encryptedKey : List (List Bool)) (hne : encryptedKey ≠ [])
    (c : Σ m, Circuit Boolean.signature m 1) (inputs : List (List Bool)) :
    FixedKey.evaluate D n (delimit pk₀ ++ malleateWordList encryptedKey hne) c inputs =
      pure [] :=
  FixedKey.evaluate_of_invalid D n c
    (Or.inl (validPublicKey_malleateWordList pk₀ encryptedKey hne))

example {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (n : ℕ) (pk : List Bool) (c : Σ m, Circuit Boolean.signature m 1)
    (inputs : List (List Bool)) (hlen : inputs.length ≠ c.1) :
    FixedKey.evaluate D n pk c inputs = pure [] :=
  FixedKey.evaluate_of_invalid D n c (Or.inr hlen)

private def constTrue0 : Circuit Boolean.signature 0 1 :=
  Circuit.oneGate (.const true) Fin.elim0

example :
    let pk := FixedKey.encPublicKey ([true], [[false, false]])
    let pk' := delimit [true] ++ malleateWordList [[false, false]] (by decide)
    ProbComp.eval (FixedKey.evaluate decryptionCircuits 0 pk' ⟨0, constTrue0⟩ []) =
      PMF.pure [] ∧
    ProbComp.eval (FixedKey.evaluate decryptionCircuits 0 pk ⟨0, constTrue0⟩ [[false, false]]) =
      PMF.pure [] ∧
    ProbComp.eval (FixedKey.evaluate decryptionCircuits 0 pk ⟨0, constTrue0⟩ []) =
      PMF.pure [false, true] := by
  intro pk pk'
  have hmal : FixedKey.validPublicKey pk' = false :=
    validPublicKey_malleateWordList [true] [[false, false]] (by decide)
  refine ⟨by simp [FixedKey.evaluate_of_invalid decryptionCircuits 0 (pk := pk') ⟨0, constTrue0⟩
      (inputs := []) (Or.inl hmal)],
    by simp [FixedKey.evaluate_of_invalid decryptionCircuits 0 (pk := pk) ⟨0, constTrue0⟩
      (inputs := [[false, false]]) (Or.inr (by decide))], ?_⟩
  have hcompile : Boolean.Layered.compile 0 constTrue0.code =
      ([[.const false, .const true, .const false],
        [.copy 1, .const false, .const false]], [0]) := rfl
  have hdepth : Boolean.depthCode 0 constTrue0.code = 1 := by decide +kernel
  simp [pk, FixedKey.evaluate_encPublicKey_of_length_eq, FixedKey.evaluateCircuit, hdepth,
    Scheme.evaluateCircuit, hcompile, Scheme.evaluateLayers, Scheme.evaluateLayerStep,
    OracleComp.iterate, Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh,
    Scheme.encryptBits, tagged, evaluatedBit, decryptionCircuits, eval_xorCircuit, decode,
    BitString.ofList]

-- Polynomial-time certificates for `validPublicKey`, derived widths, `decrypt`, and `scheme`.
example : ComputableInPolyTime FixedKey.validPublicKey encBits encBool :=
  FixedKey.computableInPolyTime_validPublicKey ComputableInPolyTime.id'

example :
    ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary ∧
    ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary ∧
    ComputableInPolyTime
      (fun ((n, sk, c) : ℕ × List Bool × List Bool) =>
        (FixedKey.scheme decryptionCircuits).decrypt n sk c)
      (encProd encUnary (encProd encBits encBits)) encBool ∧
    IsPPTOn encUnary (encProd encBits encBits) (FixedKey.scheme decryptionCircuits).keyGen ∧
    IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
      (fun (n, pk, bit) => (FixedKey.scheme decryptionCircuits).encrypt n pk bit) ∧
    IsPPTOn
      (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
      encBits
      (fun (n, pk, C, cts) => (FixedKey.scheme decryptionCircuits).evaluate n pk C cts) := by
  have hsec := FixedKey.computableInPolyTime_secretWidth HomomorphicExample.keyGen_ppt
    tagged_width.secret_length
  have hciph := FixedKey.computableInPolyTime_ciphertextWidth
    decryptionCircuits circuits_poly hsec
  exact ⟨hsec, hciph,
    FixedKey.computableInPolyTime_scheme_decrypt decryptionCircuits circuits_poly hsec,
    FixedKey.isPPTOn_scheme_keyGen HomomorphicExample.keyGen_ppt HomomorphicExample.encrypt_ppt
      decryptionCircuits,
    FixedKey.isPPTOn_scheme_encrypt HomomorphicExample.encrypt_ppt decryptionCircuits,
    FixedKey.isPPTOn_scheme_evaluate HomomorphicExample.encrypt_ppt decryptionCircuits
      circuits_poly evaluate_ppt⟩

end CanonicalFramingRegressions

end CslibFrontierTests.Crypto.FixedKeySecurity
