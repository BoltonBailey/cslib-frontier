/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Init
public import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
public import CslibFrontier.Crypto.Computational.Encryption.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# KEM–DEM hybrid public-key encryption

Key Encapsulation Mechanisms (KEMs), Data Encapsulation Mechanisms (DEMs), and KEM–DEM hybrid
public-key encryption (`hybridEncrypt`, `hybridDecrypt`) following [BonehShoup2023], §2.2
(Attack Game 2.1 and Definition 2.2, p. 16) and Exercise 11.9 (pp. 460–461), and
[CramerShoup2003], §7.1.2 (pp. 38–39). `KEMINDCPA` gives the distinguisher `(pk, (k, ctKem))`
(stronger than Exercise 11.9's omitted-`pk` game, under which part (b) fails; see `KEMINDCPA`).
Both `advantage_hybridGame_le_two_mul` and `advantage_hybridGame_le` bridge word-level algorithms
to `KEMDEM`, complemented by unconditional single-bit and word OTP DEM instantiations.

## Main definitions

* `kemRealGameWith`, `kemIdealGameWith`, `encKEMChallenge`, `decKEMChallenge`, `kemRealGame`,
  `kemIdealGame`, `KEMINDCPA`: KEM experiments, challenge codec, and IND-CPA security.
* `demKeyGameOn`, `demKeyGame`, `demGameOn`, `demGame`, `DEMOneTimeKeyINDCPAOn`,
  `DEMOneTimeINDCPAOn`, `DEMOneTimeINDCPA`, `DEMOneTimeWordINDCPA`: one-time DEM games and security.
* `hybridEncrypt`, `hybridDecrypt`, `wordKEM`, `wordCipher`, `AdversaryOf.toHybridTwoStage`,
  `hybridToKEMDistinguisher`, `hybridToKEMHiddenBitDistinguisher`, `hybridToDEMAdversary`:
  KEM–DEM construction, typed bridges, and uniform reductions.
* `otpEncrypt`, `otpDecrypt`, `otpKeyWordEncrypt`, `otpKeyWordDecrypt`, `otpWordEncrypt`,
  `otpWordDecrypt`: one-time pad DEM instantiations.

## Main results

* `hybridDecrypt_hybridEncrypt`, `advantage_hybridGame_le`, `advantage_hybridGame_le_two_mul`,
  `KEMINDCPA.hybrid_indcpa`, `KEMINDCPA.hybrid_indcpaOn`: correctness, concrete reductions, and
  asymptotic security (Exercise 11.9(a)–(b)).
* `demOneTimeINDCPA_otpEncrypt`, `demOneTimeKeyINDCPA_otpKeyWordEncrypt`,
  `KEMINDCPA.hybrid_otpEncrypt_indcpa`, `KEMINDCPA.hybrid_otpWordEncrypt_indcpa`: unconditional
  OTP DEM security and KEM-to-PKE corollaries.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], §2.2 (p. 16) and Exercise 11.9 (pp. 460–461).
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], §7.1.2 (pp. 38–39).
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

attribute [local enc_simps]
  encProd_apply encBits_apply undelimit_delimit_append dropDelimited_delimit_append

/-! ### Key Encapsulation Mechanisms -/

section KEM

variable (keyLen : ℕ → ℕ)
  (keyGen : ℕ → ProbComp (List Bool × List Bool))
  (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))

/-- Shared real KEM experiment: generate keys and encapsulate, then run `next` on
`(sk, pk, key, ct)`. -/
def kemRealGameWith
    (next : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp Bool)
    (n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let encapsulated ← encaps n keys.1
  next n keys.2 keys.1 encapsulated.1 encapsulated.2

/-- Shared ideal KEM experiment replacing only the encapsulated key with a uniform `keyLen n`-bit
word. -/
noncomputable def kemIdealGameWith
    (next : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp Bool)
    (n : ℕ) : ProbComp Bool :=
  kemRealGameWith keyGen encaps (fun n sk pk _ ct => do
    let kIdeal ← BitString.sampleList (keyLen n)
    next n sk pk kIdeal ct) n

/-- Encoding of a KEM distinguisher's input `(pk, (k, ctKem))` as nested framed pairs. -/
abbrev encKEMChallenge : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Total polynomial-time decoder for `encKEMChallenge` (`(pk, (k, ctKem))`). -/
def decKEMChallenge : Decoder encKEMChallenge :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)

/-- `decKEMChallenge.decode` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decKEMChallenge :
    ComputableInPolyTime decKEMChallenge.decode encBits
      (encProd encBits (encProd encBits encBits)) :=
  decKEMChallenge.computableInPolyTime

/-- Real experiment of `KEMINDCPA` ([CramerShoup2003] §7.1.2 without decryption queries;
[BonehShoup2023] Exercise 11.9 Experiment `0` with `pk` given). -/
def kemRealGame (distinguisher : Distinguisher) (n : ℕ) : ProbComp Bool :=
  kemRealGameWith keyGen encaps (fun n _ pk k ct =>
    distinguisher n (encKEMChallenge (pk, (k, ct)))) n

/-- Ideal experiment of `KEMINDCPA`, replacing the encapsulated key with a uniform `keyLen n`-bit
key while keeping `pk` and `ctKem`. -/
noncomputable def kemIdealGame (distinguisher : Distinguisher) (n : ℕ) : ProbComp Bool :=
  kemIdealGameWith keyLen keyGen encaps (fun n _ pk k ct =>
    distinguisher n (encKEMChallenge (pk, (k, ct)))) n

/-- IND-CPA security for a Key Encapsulation Mechanism with `pk` given to the distinguisher
([CramerShoup2003] §7.1.2 without decryption queries, stronger than [BonehShoup2023] Exercise 11.9
which omits `pk` and falsifies part (b) via `keyGen` outputting `pk = sk` and `encaps` returning
`(pk, [])`). -/
def KEMINDCPA : Prop :=
  Game.Indistinguishable
    (fun D n => ProbComp.eval (kemRealGame keyGen encaps D n))
    (fun D n => ProbComp.eval (kemIdealGame keyLen keyGen encaps D n))
    (IsPPT encBool)

end KEM

/-- The real KEM IND-CPA experiment is uniform strict PPT when `keyGen`, `encaps`, and
`distinguisher` are. -/
@[fun_prop]
theorem isPPTOn_kemRealGame {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    {distinguisher : Distinguisher} (hdist : IsPPT encBool distinguisher)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    IsPPTOn input encBool (fun a => kemRealGame keyGen encaps distinguisher (n a)) := by
  realize_ppt [kemRealGame, kemRealGameWith]

/-- The ideal KEM IND-CPA experiment is uniform strict PPT when `keyLen`, `keyGen`, `encaps`, and
`distinguisher` are. -/
@[fun_prop]
theorem isPPTOn_kemIdealGame {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    {distinguisher : Distinguisher} (hdist : IsPPT encBool distinguisher)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    IsPPTOn input encBool (fun a => kemIdealGame keyLen keyGen encaps distinguisher (n a)) := by
  realize_ppt [kemIdealGame, kemIdealGameWith, kemRealGameWith]

/-! ### One-Time Symmetric Encryption (DEM) -/

section DEMGames

variable {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool) (keyLen : ℕ → ℕ)
  (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
  (adversary : AdversaryOf Msg) (bit : Bool)

/-- One-time symmetric chosen-plaintext experiment over `Msg` with admissibility `valid` and key
length `keyLen` ([BonehShoup2023], Section 2.2, Attack Game 2.1, p. 16). -/
noncomputable def demKeyGameOn (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList (keyLen n)
  let choice ← adversary.choose n []
  if valid n [] choice.msg₀ choice.msg₁ then
    let ciphertext ← encryptSym n k (if bit then choice.msg₁ else choice.msg₀)
    adversary.guess n choice.state ciphertext
  else
    return false

/-- Unrestricted one-time symmetric experiment at key length `keyLen`. -/
noncomputable abbrev demKeyGame (n : ℕ) : ProbComp Bool :=
  demKeyGameOn (fun _ _ _ _ => true) keyLen encryptSym adversary bit n

/-- Normalized (`n`-bit key) one-time symmetric experiment with admissibility `valid`. -/
noncomputable abbrev demGameOn (n : ℕ) : ProbComp Bool :=
  demKeyGameOn valid (fun m => m) encryptSym adversary bit n

/-- Unrestricted `n`-bit key one-time symmetric experiment. -/
noncomputable abbrev demGame (n : ℕ) : ProbComp Bool :=
  demGameOn (fun _ _ _ _ => true) encryptSym adversary bit n

/-- At `keyLen n = n`, `demKeyGameOn` is definitionally `demGameOn`. -/
theorem demKeyGameOn_id (n : ℕ) :
    demKeyGameOn valid (fun m => m) encryptSym adversary bit n =
      demGameOn valid encryptSym adversary bit n :=
  rfl

/-- Whenever `keyLen n = n`, `demKeyGameOn` at `n` coincides with `demGameOn`. -/
theorem demKeyGameOn_eq_demGameOn_of_eq {n : ℕ} (h : keyLen n = n) :
    demKeyGameOn valid keyLen encryptSym adversary bit n =
      demGameOn valid encryptSym adversary bit n := by
  simp only [demKeyGameOn, demGameOn, h]

/-- Running unrestricted `demKeyGame` on `adversary.restrict valid` matches `demKeyGameOn valid`. -/
@[enc_simps]
theorem eval_demKeyGame_restrict (n : ℕ) :
    ProbComp.eval (demKeyGame keyLen encryptSym (adversary.restrict valid) bit n) =
      ProbComp.eval (demKeyGameOn valid keyLen encryptSym adversary bit n) := by
  simp only [demKeyGame, demKeyGameOn, AdversaryOf.restrict, ↓reduceIte, apply_ite ProbComp.eval,
    pmf_norm]
  congr 1 with k : 1
  congr 1 with choice : 1
  cases valid n [] choice.msg₀ choice.msg₁ <;> simp [PMF.bind_const]

/-- Running unrestricted `demGame` on `adversary.restrict valid` matches `demGameOn valid`. -/
theorem eval_demGame_restrict (n : ℕ) :
    ProbComp.eval (demGame encryptSym (adversary.restrict valid) bit n) =
      ProbComp.eval (demGameOn valid encryptSym adversary bit n) :=
  eval_demKeyGame_restrict valid (fun m => m) encryptSym adversary bit n

end DEMGames

/-- `demKeyGameOn valid keyLen` is uniform strict PPT when its components are. -/
@[fun_prop]
theorem isPPTOn_demKeyGameOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {keyLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun p => encryptSym p.1 p.2.1 p.2.2))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool
      (fun a => demKeyGameOn valid keyLen encryptSym adversary (bit a) (n a)) := by
  realize_ppt [demKeyGameOn]

/-- `demKeyGame keyLen` is uniform strict PPT when its components are. -/
@[fun_prop]
theorem isPPTOn_demKeyGame {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun p => encryptSym p.1 p.2.1 p.2.2))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool (fun a => demKeyGame keyLen encryptSym adversary (bit a) (n a)) :=
  isPPTOn_demKeyGameOn (ComputableInPolyTime.const true) hkeyLen hencrypt hadversary hn hbit

/-- `demGameOn valid` is uniform strict PPT when its components are. -/
@[fun_prop]
theorem isPPTOn_demGameOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool (fun a => demGameOn valid encryptSym adversary (bit a) (n a)) :=
  isPPTOn_demKeyGameOn hvalid ComputableInPolyTime.id' hencrypt hadversary hn hbit

/-- `demGame` is uniform strict PPT when its components are. -/
@[fun_prop]
theorem isPPTOn_demGame {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool (fun a => demGame encryptSym adversary (bit a) (n a)) :=
  isPPTOn_demKeyGame ComputableInPolyTime.id' hencrypt hadversary hn hbit

section DEMSecurity

variable {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
  (encMsg : Msg ↪ List Bool) (keyLen : ℕ → ℕ)
  (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))

/-- One-time symmetric IND-CPA / semantic security over `encMsg` with admissibility `valid` and key
length `keyLen` ([BonehShoup2023], Section 2.2, Attack Game 2.1 and Definition 2.2, p. 16). -/
def DEMOneTimeKeyINDCPAOn : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (demKeyGameOn valid keyLen encryptSym adversary false n))
    (fun adversary n => ProbComp.eval (demKeyGameOn valid keyLen encryptSym adversary true n))
    (AdversaryOf.IsPPT encMsg)

/-- One-time symmetric IND-CPA at key-length function `keyLen` with every challenge pair
admissible: semantic security, [BonehShoup2023], Attack Game 2.1 and Definition 2.2 (p. 16), with
a uniform `keyLen n`-bit key and every pair of messages admitted as a challenge in place of the
source's rule that the two messages have the same length. The notion is generic in the message type
`Msg`. It is exactly the source's notion when all messages of `Msg` have one length. At `List Bool`
it is strictly stronger, so it is not the source's notion there; `DEMOneTimeKeyWordINDCPA` is. -/
abbrev DEMOneTimeKeyINDCPAOf : Prop :=
  DEMOneTimeKeyINDCPAOn (fun _ _ _ _ => true) encMsg keyLen encryptSym

/-- Normalized (`n`-bit key) one-time symmetric IND-CPA / semantic security over message encoding
`encMsg` with challenge-pair admissibility predicate `valid` ([BonehShoup2023], Section 2.2, Attack
Game 2.1, p. 16, and Definition 2.2): `DEMOneTimeKeyINDCPAOn` specialized to `keyLen n = n`. -/
abbrev DEMOneTimeINDCPAOn : Prop :=
  DEMOneTimeKeyINDCPAOn valid encMsg (fun n => n) encryptSym

/-- Normalized (`n`-bit key) one-time symmetric IND-CPA with every challenge pair admissible:
semantic security, [BonehShoup2023], Attack Game 2.1 and Definition 2.2 (p. 16), with a uniform
`n`-bit key and every pair of messages admitted as a challenge in place of the source's rule that
the two messages have the same length. The notion is generic in the message type `Msg`. It is
exactly the source's notion when all messages of `Msg` have one length. At `List Bool` it is
strictly stronger, so it is not the source's notion there; `DEMOneTimeWordINDCPA` is. -/
abbrev DEMOneTimeINDCPAOf : Prop :=
  DEMOneTimeINDCPAOn (fun _ _ _ _ => true) encMsg encryptSym

/-- At `keyLen n = n`, `DEMOneTimeKeyINDCPAOn` is definitionally `DEMOneTimeINDCPAOn`. -/
theorem demOneTimeKeyINDCPAOn_id :
    DEMOneTimeKeyINDCPAOn valid encMsg (fun n => n) encryptSym ↔
      DEMOneTimeINDCPAOn valid encMsg encryptSym :=
  Iff.rfl

end DEMSecurity

/-- One-time symmetric IND-CPA for single-bit encryption at key length `keyLen`. -/
abbrev DEMOneTimeKeyINDCPA (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Bool → ProbComp (List Bool)) : Prop :=
  DEMOneTimeKeyINDCPAOf encBool keyLen encryptSym

/-- One-time symmetric IND-CPA for bit-word encryption at key length `keyLen` under Attack Game
2.1's equal-length rule ([BonehShoup2023], Section 2.2, p. 16). -/
abbrev DEMOneTimeKeyWordINDCPA (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  DEMOneTimeKeyINDCPAOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits keyLen encryptSym

/-- Normalized (`n`-bit key) one-time symmetric IND-CPA for single-bit encryption. -/
abbrev DEMOneTimeINDCPA (encryptSym : ℕ → List Bool → Bool → ProbComp (List Bool)) : Prop :=
  DEMOneTimeINDCPAOf encBool encryptSym

/-- Normalized (`n`-bit key) one-time symmetric IND-CPA for bit-word encryption under Attack Game
2.1's equal-length rule ([BonehShoup2023], Section 2.2, p. 16). -/
abbrev DEMOneTimeWordINDCPA
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  DEMOneTimeINDCPAOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encryptSym

/-- Unrestricted one-time symmetric IND-CPA implies security under every polynomial-time
admissibility predicate. -/
theorem DEMOneTimeKeyINDCPAOf.demOneTimeKeyINDCPAOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {keyLen : ℕ → ℕ}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (h : DEMOneTimeKeyINDCPAOf encMsg keyLen encryptSym)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool) :
    DEMOneTimeKeyINDCPAOn valid encMsg keyLen encryptSym := fun adversary hadversary => by
  simpa only [enc_simps] using h (adversary.restrict valid) (hadversary.restrict hvalid)

/-- Unrestricted `n`-bit key one-time symmetric IND-CPA implies security under every
polynomial-time admissibility predicate. -/
theorem DEMOneTimeINDCPAOf.demOneTimeINDCPAOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (h : DEMOneTimeINDCPAOf encMsg encryptSym)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool) :
    DEMOneTimeINDCPAOn valid encMsg encryptSym :=
  DEMOneTimeKeyINDCPAOf.demOneTimeKeyINDCPAOn h hvalid

/-- Whenever `keyLen n = n` for all `n`, `DEMOneTimeINDCPAOn` implies `DEMOneTimeKeyINDCPAOn`. -/
theorem DEMOneTimeINDCPAOn.demOneTimeKeyINDCPAOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {keyLen : ℕ → ℕ}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (h : DEMOneTimeINDCPAOn valid encMsg encryptSym) (hkeyLen : ∀ n, keyLen n = n) :
    DEMOneTimeKeyINDCPAOn valid encMsg keyLen encryptSym := fun adversary hadversary => by
  simpa only [fun n => demKeyGameOn_eq_demGameOn_of_eq valid keyLen encryptSym adversary false
    (hkeyLen n),
    fun n => demKeyGameOn_eq_demGameOn_of_eq valid keyLen encryptSym adversary true
    (hkeyLen n)] using h adversary hadversary

/-! ### Hybrid Encryption Construction and Correctness -/

/-- KEM–DEM hybrid encryption ([BonehShoup2023], Exercise 11.9): encapsulate `(k, ctKem)`,
encrypt `msg` under `k`, and frame `(ctKem, ctDem)` via `encProd encBits encBits`. -/
def hybridEncrypt {Msg : Type} (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (n : ℕ) (pk : List Bool) (msg : Msg) : ProbComp (List Bool) := do
  let encapsulated ← encaps n pk
  let ctDem ← encryptSym n encapsulated.1 msg
  return encProd encBits encBits (encapsulated.2, ctDem)

section HybridDecrypt

variable {Msg : Type} (ctSpace : ℕ → List Bool → Bool)
  (decaps : ℕ → List Bool → List Bool → Option (List Bool))
  (decryptSym : ℕ → List Bool → List Bool → Option Msg) (n : ℕ) (sk : List Bool)

/-- Deterministic KEM–DEM hybrid decryption ([BonehShoup2023], Exercises 11.9 and 12.5): reject
noncanonical encodings and KEM ciphertexts outside `ctSpace`, then decapsulate and decrypt. -/
def hybridDecrypt (ct : List Bool) : Option Msg :=
  if encProd encBits encBits (undelimit ct, dropDelimited ct) == ct &&
      ctSpace n (undelimit ct) then do
    let k ← decaps n sk (undelimit ct)
    decryptSym n k (dropDelimited ct)
  else
    none

/-- Malformed ciphertext-pair encodings are rejected before either component is used. -/
theorem hybridDecrypt_of_not_canonical (ct : List Bool)
    (hct : encProd encBits encBits (undelimit ct, dropDelimited ct) ≠ ct) :
    hybridDecrypt ctSpace decaps decryptSym n sk ct = none := by
  simp only [hybridDecrypt, beq_false_of_ne hct, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Ciphertexts whose KEM projection lies outside `ctSpace` are rejected without decapsulating. -/
theorem hybridDecrypt_of_ctSpace_eq_false (ct : List Bool)
    (hct : ctSpace n (undelimit ct) = false) :
    hybridDecrypt ctSpace decaps decryptSym n sk ct = none := by
  simp only [hybridDecrypt, hct, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Decryption of a canonical pair checks `ctSpace`, decapsulates the KEM component, and decrypts
the DEM component. -/
theorem hybridDecrypt_encProd (ctKem ctDem : List Bool) :
    hybridDecrypt ctSpace decaps decryptSym n sk (encProd encBits encBits (ctKem, ctDem)) =
      if ctSpace n ctKem then do
        let k ← decaps n sk ctKem
        decryptSym n k ctDem
      else
        none := by
  simp [hybridDecrypt, enc_simps]

end HybridDecrypt

/-- Hybrid encryption is uniform strict PPT when encapsulation and symmetric encryption are. -/
@[fun_prop]
theorem isPPTOn_hybridEncrypt {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, msg⟩ => hybridEncrypt encaps encryptSym n pk msg) := by
  realize_ppt [hybridEncrypt]

/-- Hybrid decryption is computable in polynomial time when `ctSpace`, `decaps`, and `decryptSym`
are. -/
@[fun_prop]
theorem computableInPolyTime_hybridDecrypt {Msg : Type} {encMsg : Msg ↪ List Bool}
    {ctSpace : ℕ → List Bool → Bool}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {decryptSym : ℕ → List Bool → List Bool → Option Msg}
    (hctSpace : ComputableInPolyTime (fun ⟨n, ctKem⟩ => ctSpace n ctKem)
      (encProd encUnary encBits) encBool)
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ctKem⟩ => decaps n sk ctKem)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hdecryptSym : ComputableInPolyTime (fun ⟨n, k, ctDem⟩ => decryptSym n k ctDem)
      (encKeyedInput encBits) (encSilentOption encMsg)) :
    ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => hybridDecrypt ctSpace decaps decryptSym n sk ct)
      (encKeyedInput encBits) (encSilentOption encMsg) := by
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      encProd encBits encBits (undelimit p.2.2, dropDelimited p.2.2))
      (encKeyedInput encBits) encBits := ComputableInPolyTime.encoding_comp (by realize_ppt)
  realize_ppt [hybridDecrypt]

/-- **Hybrid decryption correctness**: supported encapsulations in `ctSpace` that decapsulate to
`some k`, combined with supported DEM decryptions to `some msg`, recover `some msg`. -/
theorem hybridDecrypt_hybridEncrypt {Msg : Type}
    {ctSpace : ℕ → List Bool → Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decryptSym : ℕ → List Bool → List Bool → Option Msg}
    {n : ℕ} {pk sk ct : List Bool} {msg : Msg}
    (hctSpace : ∀ k ctKem, (k, ctKem) ∈ (ProbComp.eval (encaps n pk)).support →
      ctSpace n ctKem = true)
    (hkem : ∀ k ctKem, (k, ctKem) ∈ (ProbComp.eval (encaps n pk)).support →
      decaps n sk ctKem = some k)
    (hdem : ∀ k ctDem, (∃ ctKem, (k, ctKem) ∈ (ProbComp.eval (encaps n pk)).support) →
      ctDem ∈ (ProbComp.eval (encryptSym n k msg)).support →
      decryptSym n k ctDem = some msg)
    (hct : ct ∈ (ProbComp.eval (hybridEncrypt encaps encryptSym n pk msg)).support) :
    hybridDecrypt ctSpace decaps decryptSym n sk ct = some msg := by
  supp_cases hct [hybridEncrypt] with ⟨⟨k, ctKem⟩, hkc, ctDem, hdemSupp, rfl⟩
  rw [hybridDecrypt_encProd, ite_eq_left (hctSpace k ctKem hkc), hkem k ctKem hkc]
  exact hdem k ctDem ⟨ctKem, hkc⟩ hdemSupp

/-! ### The word-level hybrid as an instance of the typed hybrid -/

/-- Word-level KEM at parameter `n` as a typed `KEM` (swapping `(key, ct)` to `(ct, key)`). -/
def wordKEM (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ) :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := keyGen n
  encaps pk := Prod.swap <$> encaps n pk
  decaps := decaps n

/-- Word-level symmetric encryption at parameter `n` as a typed `Cipher`. -/
def wordCipher {Msg : Type} (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (n : ℕ) :
    Cipher (List Bool) Msg (List Bool) where
  encrypt := encryptSym n
  decrypt := decryptSym n

/-- Two-stage adversary played by `adversary` against the typed hybrid at parameter `n`. -/
def AdversaryOf.toHybridTwoStage {Msg : Type} (adversary : AdversaryOf Msg) (n : ℕ) :
    TwoStage (List Bool) (MessagePair Msg) (List Bool × List Bool) Bool (List Bool) where
  choose := (adversary.toTwoStage n).choose
  guess state ct := adversary.guess n state (encProd encBits encBits ct)

/-! ### Reductions and Asymptotic Security for the Corrected Exercise 11.9(b) -/

/-- Direct per-bit KEM distinguisher $D_{\mathrm{kem}, b}$ for the two-distinguisher variant of
the corrected [BonehShoup2023], Exercise 11.9(b), invoking `KEM.hybridDistinguisher`. -/
def hybridToKEMDistinguisher {Msg : Type}
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) : Distinguisher := fun n challenge =>
  let pk := undelimit challenge
  let rest := dropDelimited challenge
  let k := undelimit rest
  let ctKem := dropDelimited rest
  KEM.hybridDistinguisher (wordCipher encryptSym (fun _ _ _ => none) n)
    (fun _ _ => true) (adversary.toHybridTwoStage n) bit ⟨pk, ctKem, k⟩

/-- Single hidden-bit KEM distinguisher $\mathcal{B}_{\mathrm{kem}}$ for the corrected
[BonehShoup2023], Exercise 11.9(b). -/
noncomputable def hybridToKEMHiddenBitDistinguisher {Msg : Type}
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) : Distinguisher := fun n challenge => do
  let pk := undelimit challenge
  let rest := dropDelimited challenge
  let k := undelimit rest
  let ctKem := dropDelimited rest
  let choice ← adversary.choose n pk
  let bit ← ProbComp.uniform Bool
  let ctDem ← encryptSym n k (if bit then choice.msg₁ else choice.msg₀)
  let guess ← adversary.guess n choice.state (encProd encBits encBits (ctKem, ctDem))
  return guess ^^ bit

/-- Two-stage DEM adversary $\mathcal{B}_{\mathrm{s}}$ for the corrected [BonehShoup2023],
Exercise 11.9(b), invoking `KEM.hybridCipherAdversary`. -/
def hybridToDEMAdversary {Msg : Type} (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (adversary : AdversaryOf Msg) : AdversaryOf Msg where
  choose n _ := do
    let res ← ((wordKEM keyGen encaps (fun _ _ _ => none) n).hybridCipherAdversary
      (adversary.toHybridTwoStage n)).choose ()
    return ⟨res.1, encProd encBits encBits res.2⟩
  guess n state ctDem :=
    ((wordKEM keyGen encaps (fun _ _ _ => none) n).hybridCipherAdversary
      (adversary.toHybridTwoStage n)).guess (undelimit state, dropDelimited state) ctDem

/-- Evaluation law of `hybridToKEMDistinguisher` on arbitrary word challenges. -/
@[simp] theorem eval_hybridToKEMDistinguisher {Msg : Type}
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) (challenge : List Bool) :
    ProbComp.eval (hybridToKEMDistinguisher encryptSym adversary bit n challenge) =
      (ProbComp.eval (adversary.choose n (undelimit challenge))).bind fun choice =>
        (ProbComp.eval (encryptSym n (undelimit (dropDelimited challenge))
          (if bit then choice.msg₁ else choice.msg₀))).bind fun ctDem =>
          ProbComp.eval (adversary.guess n choice.state
            (encProd encBits encBits (dropDelimited (dropDelimited challenge), ctDem))) := by
  cases bit <;>
    simp only [hybridToKEMDistinguisher, KEM.hybridDistinguisher, wordCipher,
      AdversaryOf.toHybridTwoStage, AdversaryOf.toTwoStage, eval_lrExperiment, ↓reduceIte,
      Bool.false_eq_true, MessagePair.select_false, MessagePair.select_true, pmf_norm]

/-- Evaluation law of the message-selection stage of `hybridToDEMAdversary`. -/
@[simp] theorem eval_hybridToDEMAdversary_choose {Msg : Type}
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (adversary : AdversaryOf Msg) (n : ℕ) (pk : List Bool) :
    ProbComp.eval ((hybridToDEMAdversary keyGen encaps adversary).choose n pk) =
      (ProbComp.eval (keyGen n)).bind fun keys =>
        (ProbComp.eval (adversary.choose n keys.1)).bind fun choice =>
          (ProbComp.eval (encaps n keys.1)).bind fun encapsulated =>
            PMF.pure ⟨choice.toMessagePair,
              encProd encBits encBits (encapsulated.2, choice.state)⟩ := by
  simp only [hybridToDEMAdversary, KEM.hybridCipherAdversary, wordKEM,
    AdversaryOf.toHybridTwoStage, AdversaryOf.toTwoStage, Prod.fst_swap, pmf_norm]

/-- `hybridToKEMDistinguisher` is uniform strict PPT whenever `encryptSym` and `adversary` are. -/
theorem isPPT_hybridToKEMDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {adversary : AdversaryOf Msg}
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg))
    (hadversary : AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    IsPPT encBool (hybridToKEMDistinguisher encryptSym adversary bit) :=
  (by realize_ppt : IsPPT encBool fun n challenge => do
    let choice ← adversary.choose n (undelimit challenge)
    let ctDem ← encryptSym n (undelimit (dropDelimited challenge))
      (if bit then choice.msg₁ else choice.msg₀)
    adversary.guess n choice.state
      (encProd encBits encBits (dropDelimited (dropDelimited challenge), ctDem))).congr fun n ch =>
    by simp only [eval_hybridToKEMDistinguisher, ProbComp.eval_bind]

/-- `hybridToKEMHiddenBitDistinguisher` is uniform strict PPT whenever `encryptSym` and `adversary`
are. -/
theorem isPPT_hybridToKEMHiddenBitDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {adversary : AdversaryOf Msg}
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg))
    (hadversary : AdversaryOf.IsPPT encMsg adversary) :
    IsPPT encBool (hybridToKEMHiddenBitDistinguisher encryptSym adversary) := by
  realize_ppt [hybridToKEMHiddenBitDistinguisher]

/-- `hybridToDEMAdversary` is uniform strict PPT whenever `keyGen`, `encaps`, and `adversary`
are. -/
theorem isPPT_hybridToDEMAdversary {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {adversary : AdversaryOf Msg}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hadversary : AdversaryOf.IsPPT encMsg adversary) :
    AdversaryOf.IsPPT encMsg (hybridToDEMAdversary keyGen encaps adversary) :=
  ⟨(by realize_ppt : IsPPT (encChoiceOut encMsg) fun n _ => do
      let keys ← keyGen n
      let choice ← adversary.choose n keys.1
      let encapsulated ← encaps n keys.1
      return ⟨choice.toMessagePair,
        encProd encBits encBits (encapsulated.2, choice.state)⟩).congr fun n pk =>
      by simp only [eval_hybridToDEMAdversary_choose, ProbComp.eval_bind, ProbComp.eval_pure],
    by realize_ppt [hybridToDEMAdversary, KEM.hybridCipherAdversary,
      AdversaryOf.toHybridTwoStage]⟩

section WordHybrid

variable {Msg : Type} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
  {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
  {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}

/-- The word-level hybrid experiment is the typed hybrid experiment of `wordKEM` and `wordCipher`
played by `adversary.toHybridTwoStage n`. -/
theorem eval_game_hybridEncrypt (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (adversary : AdversaryOf Msg)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary bit n) =
      ProbComp.eval (((wordKEM keyGen encaps decaps n).hybrid
        (wordCipher encryptSym decryptSym n)).cpaExperiment (fun _ _ _ => true)
          (adversary.toHybridTwoStage n) bit) := by
  cases bit <;>
    simp only [game, gameOn, PKE.cpaExperiment, KEM.hybrid, wordKEM, wordCipher,
      AdversaryOf.toHybridTwoStage, AdversaryOf.toTwoStage, hybridEncrypt, ↓reduceIte,
      Bool.false_eq_true, eval_lrExperiment, Prod.fst_swap, Prod.snd_swap, MessagePair.select_false,
      MessagePair.select_true, pmf_norm]

/-- The real word-level KEM experiment matches the typed KEM experiment when distinguishers agree
on framed challenges. -/
theorem eval_kemRealGame_eq_cpaExperiment
    (decaps : ℕ → List Bool → List Bool → Option (List Bool)) (sampleKey : ProbComp (List Bool))
    {distinguisher : Distinguisher}
    {D : KEM.Challenge (List Bool) (List Bool) (List Bool) → ProbComp Bool} {n : ℕ}
    (hD : ∀ pk ct key, ProbComp.eval
      (distinguisher n (encKEMChallenge (pk, (key, ct)))) =
        ProbComp.eval (D ⟨pk, ct, key⟩)) :
    ProbComp.eval (kemRealGame keyGen encaps distinguisher n) =
      ProbComp.eval ((wordKEM keyGen encaps decaps n).cpaExperiment sampleKey D false) := by
  simp only [kemRealGame, kemRealGameWith, KEM.cpaExperiment, wordKEM, Bool.false_eq_true,
    ↓reduceIte, Prod.fst_swap, Prod.snd_swap, hD, pmf_norm]

/-- The ideal word-level KEM experiment matches the typed KEM experiment when distinguishers agree
on framed challenges. -/
theorem eval_kemIdealGame_eq_cpaExperiment (keyLen : ℕ → ℕ)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool)) {distinguisher : Distinguisher}
    {D : KEM.Challenge (List Bool) (List Bool) (List Bool) → ProbComp Bool} {n : ℕ}
    (hD : ∀ pk ct key, ProbComp.eval
      (distinguisher n (encKEMChallenge (pk, (key, ct)))) =
        ProbComp.eval (D ⟨pk, ct, key⟩)) :
    ProbComp.eval (kemIdealGame keyLen keyGen encaps distinguisher n) =
      ProbComp.eval ((wordKEM keyGen encaps decaps n).cpaExperiment
        (BitString.sampleList (keyLen n)) D true) := by
  simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, KEM.cpaExperiment, wordKEM,
    ↓reduceIte, Prod.fst_swap, hD, pmf_norm]

/-- On a framed challenge, `hybridToKEMDistinguisher` equals `KEM.hybridDistinguisher`. -/
theorem eval_hybridToKEMDistinguisher_encKEMChallenge
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (adversary : AdversaryOf Msg)
    (bit : Bool) (n : ℕ) (pk ct key : List Bool) :
    ProbComp.eval (hybridToKEMDistinguisher encryptSym adversary bit n
      (encKEMChallenge (pk, (key, ct)))) =
      ProbComp.eval (KEM.hybridDistinguisher (wordCipher encryptSym decryptSym n)
        (fun _ _ => true) (adversary.toHybridTwoStage n) bit ⟨pk, ct, key⟩) := by
  cases bit <;>
    simp only [hybridToKEMDistinguisher, KEM.hybridDistinguisher, wordCipher,
      AdversaryOf.toHybridTwoStage, AdversaryOf.toTwoStage, enc_simps, ↓reduceIte,
      eval_lrExperiment, MessagePair.select_false, MessagePair.select_true,
      pmf_norm]

/-- On a framed challenge, `hybridToKEMHiddenBitDistinguisher` has the law of
`KEM.hybridHiddenBitDistinguisher`. -/
theorem eval_hybridToKEMHiddenBitDistinguisher_encKEMChallenge
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (adversary : AdversaryOf Msg) (n : ℕ)
    (pk ct key : List Bool) :
    ProbComp.eval (hybridToKEMHiddenBitDistinguisher encryptSym adversary n
      (encKEMChallenge (pk, (key, ct)))) =
      ProbComp.eval (KEM.hybridHiddenBitDistinguisher (wordCipher encryptSym decryptSym n)
        (fun _ _ => true) (adversary.toHybridTwoStage n) ⟨pk, ct, key⟩) := by
  simp only [hybridToKEMHiddenBitDistinguisher, KEM.hybridHiddenBitDistinguisher,
    KEM.hybridDistinguisher, wordCipher, AdversaryOf.toHybridTwoStage, AdversaryOf.toTwoStage,
    enc_simps, ↓reduceIte, eval_lrExperiment, ProbComp.eval_uniform, MessagePair.select,
    Bool.cond_eq_ite, pmf_norm]
  pmf_swap

/-- The one-time experiment of `hybridToDEMAdversary` is the typed experiment of
`KEM.hybridCipherAdversary`. -/
theorem eval_demKeyGame_eq_oneTimeExperiment (keyLen : ℕ → ℕ)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (adversary : AdversaryOf Msg)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (demKeyGame keyLen encryptSym (hybridToDEMAdversary keyGen encaps adversary) bit n) =
      ProbComp.eval ((wordCipher encryptSym decryptSym n).oneTimeExperiment
        (BitString.sampleList (keyLen n)) (fun _ _ => true)
        ((wordKEM keyGen encaps decaps n).hybridCipherAdversary (adversary.toHybridTwoStage n))
        bit) := by
  cases bit <;>
    simp only [demKeyGame, demKeyGameOn, Cipher.oneTimeExperiment, hybridToDEMAdversary,
      KEM.hybridCipherAdversary, wordKEM, wordCipher, AdversaryOf.toHybridTwoStage,
      AdversaryOf.toTwoStage, enc_simps, ↓reduceIte, Bool.false_eq_true, eval_lrExperiment,
      Prod.fst_swap, MessagePair.select_false, MessagePair.select_true, pmf_norm]

end WordHybrid

section HybridBounds

variable {Msg : Type} (keyLen : ℕ → ℕ)
  (keyGen : ℕ → ProbComp (List Bool × List Bool))
  (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
  (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
  (adversary : AdversaryOf Msg) (n : ℕ)

/-- **Quantitative KEM–DEM reduction via two per-bit KEM distinguishers** (corrected
[BonehShoup2023], Exercise 11.9(b), §11.8, pp. 460–461, instantiating `KEM.advantage_hybrid_le`). -/
theorem advantage_hybridGame_le :
    Game.advantage (ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary false n))
      (ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary true n)) ≤
      Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen encaps (hybridToKEMDistinguisher encryptSym adversary false) n))
        (ProbComp.eval (kemIdealGame keyLen keyGen encaps
          (hybridToKEMDistinguisher encryptSym adversary false) n)) +
      Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen encaps (hybridToKEMDistinguisher encryptSym adversary true) n))
        (ProbComp.eval (kemIdealGame keyLen keyGen encaps
          (hybridToKEMDistinguisher encryptSym adversary true) n)) +
      Game.advantage
        (ProbComp.eval
          (demKeyGame keyLen encryptSym (hybridToDEMAdversary keyGen encaps adversary) false n))
        (ProbComp.eval (demKeyGame keyLen encryptSym
          (hybridToDEMAdversary keyGen encaps adversary) true n)) := by
  let decaps : ℕ → List Bool → List Bool → Option (List Bool) := fun _ _ _ => none
  let decryptSym : ℕ → List Bool → List Bool → Option Msg := fun _ _ _ => none
  simp only [eval_game_hybridEncrypt decaps decryptSym,
    eval_kemRealGame_eq_cpaExperiment decaps (BitString.sampleList (keyLen n))
      (eval_hybridToKEMDistinguisher_encKEMChallenge decryptSym adversary _ n),
    eval_kemIdealGame_eq_cpaExperiment keyLen decaps
      (eval_hybridToKEMDistinguisher_encKEMChallenge decryptSym adversary _ n),
    eval_demKeyGame_eq_oneTimeExperiment keyLen decaps decryptSym]
  exact KEM.advantage_hybrid_le _ _ _ _ _

/-- **Quantitative KEM–DEM reduction via a single hidden-bit KEM distinguisher** (corrected
[BonehShoup2023], Exercise 11.9(b), §11.8, pp. 460–461). -/
theorem advantage_hybridGame_le_two_mul :
    Game.advantage (ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary false n))
      (ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary true n)) ≤
      2 * Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen encaps (hybridToKEMHiddenBitDistinguisher encryptSym adversary) n))
        (ProbComp.eval (kemIdealGame keyLen keyGen encaps
          (hybridToKEMHiddenBitDistinguisher encryptSym adversary) n)) +
      Game.advantage
        (ProbComp.eval
          (demKeyGame keyLen encryptSym (hybridToDEMAdversary keyGen encaps adversary) false n))
        (ProbComp.eval (demKeyGame keyLen encryptSym
          (hybridToDEMAdversary keyGen encaps adversary) true n)) := by
  let decaps : ℕ → List Bool → List Bool → Option (List Bool) := fun _ _ _ => none
  let decryptSym : ℕ → List Bool → List Bool → Option Msg := fun _ _ _ => none
  simp only [eval_game_hybridEncrypt decaps decryptSym,
    eval_kemRealGame_eq_cpaExperiment decaps (BitString.sampleList (keyLen n))
      (eval_hybridToKEMHiddenBitDistinguisher_encKEMChallenge decryptSym adversary n),
    eval_kemIdealGame_eq_cpaExperiment keyLen decaps
      (eval_hybridToKEMHiddenBitDistinguisher_encKEMChallenge decryptSym adversary n),
    eval_demKeyGame_eq_oneTimeExperiment keyLen decaps decryptSym]
  exact KEM.advantage_hybrid_le_two_mul _ _ _ _ _

end HybridBounds

/-- IND-CPA security of KEM–DEM hybrid encryption from `KEMINDCPA` (corrected [BonehShoup2023],
Exercise 11.9(b), §11.8, pp. 460–461; see `KEMINDCPA` for why `pk` is needed). -/
theorem KEMINDCPA.hybrid_indcpa {keyLen : ℕ → ℕ} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hkem : KEMINDCPA keyLen keyGen encaps)
    (hdem : DEMOneTimeKeyINDCPAOf encMsg keyLen encryptSym)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    INDCPAOf encMsg keyGen (hybridEncrypt encaps encryptSym) := by
  intro adversary hadversary
  have _ (b : Bool) := hkem (hybridToKEMDistinguisher encryptSym adversary b)
    (isPPT_hybridToKEMDistinguisher hencryptSym hadversary b)
  have hdemAdv := hdem (hybridToDEMAdversary keyGen encaps adversary)
    (isPPT_hybridToDEMAdversary hkeyGen hencaps hadversary)
  negligible using advantage_hybridGame_le keyLen keyGen encaps encryptSym adversary

/-- When `valid` ignores the public key, unrestricted `demKeyGame` on the DEM adversary built from
`adversary.restrict valid` matches `demKeyGameOn valid`. -/
theorem eval_demKeyGame_hybridToDEMAdversary_restrict {Msg : Type} (keyLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (hpk : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (demKeyGame keyLen encryptSym
        (hybridToDEMAdversary keyGen encaps (adversary.restrict valid)) bit n) =
      ProbComp.eval (demKeyGameOn valid keyLen encryptSym
        (hybridToDEMAdversary keyGen encaps (adversary.restrict valid)) bit n) := by
  simp only [demKeyGame, demKeyGameOn, ↓reduceIte, ProbComp.eval_bind,
    eval_hybridToDEMAdversary_choose]
  simp only [hybridToDEMAdversary, KEM.hybridCipherAdversary, AdversaryOf.toHybridTwoStage,
    AdversaryOf.restrict, apply_ite ProbComp.eval, enc_simps, pmf_norm]
  congr 1 with k : 1
  congr 1 with keys : 1
  congr 1 with choice : 1
  rw [hpk n keys.1]
  cases valid n [] choice.msg₀ choice.msg₁ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, PMF.bind_const]

/-- IND-CPA security of KEM–DEM hybrid encryption under a public-key-independent admissibility
predicate `valid` (corrected [BonehShoup2023], Exercise 11.9(b), §11.8, pp. 460–461). -/
theorem KEMINDCPA.hybrid_indcpaOn {keyLen : ℕ → ℕ} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hkem : KEMINDCPA keyLen keyGen encaps)
    (hdem : DEMOneTimeKeyINDCPAOn valid encMsg keyLen encryptSym)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hpk : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    INDCPAOn valid encMsg keyGen (hybridEncrypt encaps encryptSym) := by
  intro adversary hadversary
  have hA' := hadversary.restrict hvalid
  have _ (b : Bool) := hkem (hybridToKEMDistinguisher encryptSym (adversary.restrict valid) b)
    (isPPT_hybridToKEMDistinguisher hencryptSym hA' b)
  have hdemAdv := hdem (hybridToDEMAdversary keyGen encaps (adversary.restrict valid))
    (isPPT_hybridToDEMAdversary hkeyGen hencaps hA')
  have hle (n : ℕ) := advantage_hybridGame_le keyLen keyGen encaps encryptSym
    (adversary.restrict valid) n
  simp only [eval_game_restrict,
    eval_demKeyGame_hybridToDEMAdversary_restrict keyLen valid hpk] at hle
  negligible using hle

/-! ### Non-vacuous One-Time Pad DEMs -/

/-- One-time pad single-bit symmetric encryption: XOR `k.headD false` with `bit`. -/
def otpEncrypt (_ : ℕ) (k : List Bool) (bit : Bool) : ProbComp (List Bool) :=
  pure [k.headD false ^^ bit]

/-- One-time pad single-bit symmetric decryption: XOR `k.headD false` with `ct.headD false`. -/
def otpDecrypt (_ : ℕ) (k ct : List Bool) : Bool :=
  k.headD false ^^ ct.headD false

/-- One-time pad decryption inverts one-time pad encryption on every supported ciphertext. -/
theorem otpDecrypt_otpEncrypt (n : ℕ) (k : List Bool) (bit : Bool) :
    otpDecrypt n k [k.headD false ^^ bit] = bit :=
  Bool.bne_self_left (k.headD false) bit

/-- One-time pad encryption is uniform strict PPT. -/
@[fun_prop]
theorem isPPTOn_otpEncrypt :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, bit⟩ => otpEncrypt n k bit) := by
  realize_ppt [otpEncrypt]

/-- One-time pad decryption is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_otpDecrypt :
    ComputableInPolyTime (fun ⟨n, k, ct⟩ => otpDecrypt n k ct) (encKeyedInput encBits) encBool := by
  realize_ppt [otpDecrypt]

/-- For `1 ≤ n`, a uniform `n`-bit key masks the challenge bit perfectly in `demGame otpEncrypt`. -/
theorem eval_demGame_otpEncrypt_false_eq_true {n : ℕ} (hn : 1 ≤ n) (adversary : Adversary) :
    ProbComp.eval (demGame otpEncrypt adversary false n) =
      ProbComp.eval (demGame otpEncrypt adversary true n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [demGame, demGameOn, demKeyGameOn, otpEncrypt, BitString.eval_sampleList,
    BitString.uniformList_succ, List.headD_cons, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  pmf_hoist (BitString.uniformList m)
  pmf_hoist (ProbComp.eval (adversary.choose (m + 1) _))
  pmf_swap with choice tail
  ext out
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, tsum_bool]
  cases choice.msg₀ <;> cases choice.msg₁ <;>
    simp only [Bool.bne_true, Bool.bne_false, Bool.not_true, Bool.not_false, add_comm]

/-- For `1 ≤ n`, every adversary has exact advantage `0` in `demGame otpEncrypt`. -/
theorem advantage_demGame_otpEncrypt_eq_zero {n : ℕ} (hn : 1 ≤ n) (adversary : Adversary) :
    Game.advantage (ProbComp.eval (demGame otpEncrypt adversary false n))
      (ProbComp.eval (demGame otpEncrypt adversary true n)) = 0 := by
  rw [eval_demGame_otpEncrypt_false_eq_true hn adversary, Game.advantage_self]

/-- **The one-time pad is unconditionally one-time IND-CPA secure**
(`DEMOneTimeINDCPA otpEncrypt`). -/
theorem demOneTimeINDCPA_otpEncrypt : DEMOneTimeINDCPA otpEncrypt := fun adversary _ c => by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [advantage_demGame_otpEncrypt_eq_zero hn adversary, mul_zero]

/-- Combining any `KEMINDCPA` KEM with the single-bit OTP DEM yields `INDCPA` public-key
encryption. -/
theorem KEMINDCPA.hybrid_otpEncrypt_indcpa
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkem : KEMINDCPA (fun n => n) keyGen encaps)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2)) :
    INDCPA keyGen (hybridEncrypt encaps otpEncrypt) :=
  hkem.hybrid_indcpa demOneTimeINDCPA_otpEncrypt hkeyGen hencaps isPPTOn_otpEncrypt

/-- One-time pad `keyLen n`-bit word symmetric encryption via `BitString.listXor`. -/
def otpKeyWordEncrypt (keyLen : ℕ → ℕ) (n : ℕ) (k m : List Bool) : ProbComp (List Bool) :=
  pure (BitString.listXor (keyLen n) [k, m])

/-- One-time pad `keyLen n`-bit word symmetric decryption via `BitString.listXor`. -/
def otpKeyWordDecrypt (keyLen : ℕ → ℕ) (n : ℕ) (k ct : List Bool) : List Bool :=
  BitString.listXor (keyLen n) [k, ct]

/-- One-time pad word decryption at key length `keyLen` inverts encryption on `keyLen n`-bit
words. -/
theorem otpKeyWordDecrypt_otpKeyWordEncrypt (keyLen : ℕ → ℕ) (n : ℕ) (k : List Bool)
    {m : List Bool} (hm : m.length = keyLen n) :
    otpKeyWordDecrypt keyLen n k (BitString.listXor (keyLen n) [k, m]) = m :=
  BitString.listXor_pair_self_left_of_length k hm

/-- `otpKeyWordEncrypt keyLen` is uniform strict PPT whenever `keyLen` is unary polytime. -/
@[fun_prop]
theorem isPPTOn_otpKeyWordEncrypt {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun p => otpKeyWordEncrypt keyLen p.1 p.2.1 p.2.2) := by
  realize_ppt [otpKeyWordEncrypt]

/-- `otpKeyWordDecrypt keyLen` is computable in polynomial time whenever `keyLen` is unary
polytime. -/
@[fun_prop]
theorem computableInPolyTime_otpKeyWordDecrypt {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => otpKeyWordDecrypt keyLen p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  realize_ppt [otpKeyWordDecrypt]

/-- A uniform `keyLen n`-bit key masks any challenge word perfectly in
`demKeyGame keyLen (otpKeyWordEncrypt keyLen)`. -/
theorem eval_demKeyGame_otpKeyWordEncrypt_false_eq_true (keyLen : ℕ → ℕ) (n : ℕ)
    (adversary : WordAdversary) :
    ProbComp.eval (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary false n) =
      ProbComp.eval (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary true n) := by
  have hpad (msg state : List Bool) :
      (BitString.uniformList (keyLen n)).bind (fun k =>
        ProbComp.eval (adversary.guess n state (BitString.listXor (keyLen n) [k, msg]))) =
      (BitString.uniformList (keyLen n)).bind (fun ct =>
        ProbComp.eval (adversary.guess n state ct)) := by
    simpa only [PMF.bind_map, Function.comp_def] using
      congrArg (fun law : PMF (List Bool) => law.bind (ProbComp.eval ∘ adversary.guess n state))
        (BitString.uniformList_map_listXor (keyLen n) msg)
  simp only [demKeyGame, demKeyGameOn, ↓reduceIte, otpKeyWordEncrypt, BitString.eval_sampleList,
    Bool.false_eq_true, pmf_norm]
  pmf_hoist (adversary.choose n []).eval
  congr 1 with choice : 1
  exact (hpad choice.msg₀ choice.state).trans (hpad choice.msg₁ choice.state).symm

/-- Every word adversary has exact advantage `0` in
`demKeyGame keyLen (otpKeyWordEncrypt keyLen)`. -/
theorem advantage_demKeyGame_otpKeyWordEncrypt_eq_zero (keyLen : ℕ → ℕ) (n : ℕ)
    (adversary : WordAdversary) :
    Game.advantage
      (ProbComp.eval (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary false n))
      (ProbComp.eval (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary true n)) = 0 := by
  rw [eval_demKeyGame_otpKeyWordEncrypt_false_eq_true keyLen n adversary, Game.advantage_self]

/-- **The `keyLen n`-bit word one-time pad is unconditionally one-time IND-CPA secure.** -/
theorem demOneTimeKeyINDCPA_otpKeyWordEncrypt (keyLen : ℕ → ℕ) :
    DEMOneTimeKeyINDCPAOf encBits keyLen (otpKeyWordEncrypt keyLen) := fun adversary _ => by
  simp only [advantage_demKeyGame_otpKeyWordEncrypt_eq_zero]
  negligible

/-- **The `keyLen n`-bit word one-time pad satisfies equal-length word DEM security.** -/
theorem demOneTimeKeyWordINDCPA_otpKeyWordEncrypt (keyLen : ℕ → ℕ) :
    DEMOneTimeKeyWordINDCPA keyLen (otpKeyWordEncrypt keyLen) :=
  (demOneTimeKeyINDCPA_otpKeyWordEncrypt keyLen).demOneTimeKeyINDCPAOn (by realize_ppt)

/-- One-time pad `n`-bit word symmetric encryption (`keyLen n = n`). -/
abbrev otpWordEncrypt (n : ℕ) (k m : List Bool) : ProbComp (List Bool) :=
  otpKeyWordEncrypt (fun m => m) n k m

/-- One-time pad `n`-bit word symmetric decryption (`keyLen n = n`). -/
abbrev otpWordDecrypt (n : ℕ) (k ct : List Bool) : List Bool :=
  otpKeyWordDecrypt (fun m => m) n k ct

/-- One-time pad word decryption inverts encryption on `n`-bit plaintext words. -/
theorem otpWordDecrypt_otpWordEncrypt {n : ℕ} (k : List Bool) {m : List Bool}
    (hm : m.length = n) :
    otpWordDecrypt n k (BitString.listXor n [k, m]) = m :=
  otpKeyWordDecrypt_otpKeyWordEncrypt (fun m => m) n k hm

/-- One-time pad word encryption is uniform strict PPT. -/
@[fun_prop]
theorem isPPTOn_otpWordEncrypt :
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, k, m⟩ => otpWordEncrypt n k m) :=
  isPPTOn_otpKeyWordEncrypt ComputableInPolyTime.id'

/-- One-time pad word decryption is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_otpWordDecrypt :
    ComputableInPolyTime (fun ⟨n, k, ct⟩ => otpWordDecrypt n k ct) (encKeyedInput encBits)
      encBits :=
  computableInPolyTime_otpKeyWordDecrypt ComputableInPolyTime.id'

/-- A uniform `n`-bit key masks any challenge word perfectly in `demGame otpWordEncrypt`. -/
theorem eval_demGame_otpWordEncrypt_false_eq_true (n : ℕ) (adversary : WordAdversary) :
    ProbComp.eval (demGame otpWordEncrypt adversary false n) =
      ProbComp.eval (demGame otpWordEncrypt adversary true n) :=
  eval_demKeyGame_otpKeyWordEncrypt_false_eq_true (fun m => m) n adversary

/-- Every word adversary has exact advantage `0` in `demGame otpWordEncrypt`. -/
theorem advantage_demGame_otpWordEncrypt_eq_zero (n : ℕ) (adversary : WordAdversary) :
    Game.advantage (ProbComp.eval (demGame otpWordEncrypt adversary false n))
      (ProbComp.eval (demGame otpWordEncrypt adversary true n)) = 0 :=
  advantage_demKeyGame_otpKeyWordEncrypt_eq_zero (fun m => m) n adversary

/-- **The `n`-bit word one-time pad is unconditionally one-time IND-CPA secure.** -/
theorem demOneTimeINDCPA_otpWordEncrypt : DEMOneTimeINDCPAOf encBits otpWordEncrypt :=
  demOneTimeKeyINDCPA_otpKeyWordEncrypt (fun m => m)

/-- **The `n`-bit word one-time pad satisfies equal-length word DEM security.** -/
theorem demOneTimeWordINDCPA_otpWordEncrypt : DEMOneTimeWordINDCPA otpWordEncrypt :=
  demOneTimeKeyWordINDCPA_otpKeyWordEncrypt (fun m => m)

/-- Combining any `KEMINDCPA` KEM with the `n`-bit word OTP DEM yields `WordINDCPA` encryption. -/
theorem KEMINDCPA.hybrid_otpWordEncrypt_indcpa
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkem : KEMINDCPA (fun n => n) keyGen encaps)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2)) :
    WordINDCPA keyGen (hybridEncrypt encaps otpWordEncrypt) :=
  hkem.hybrid_indcpaOn demOneTimeWordINDCPA_otpWordEncrypt (by realize_ppt) (fun _ _ _ _ => rfl)
    hkeyGen hencaps isPPTOn_otpWordEncrypt

end Cslib.Crypto.Encryption
