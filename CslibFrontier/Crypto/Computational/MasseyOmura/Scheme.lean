/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.UnitSampling
public import CslibFrontier.Crypto.Protocols.MasseyOmura
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Massey–Omura three-pass protocol over prime-order groups

This module lifts the fixed-group algebraic core in
`CslibFrontier/Crypto/Protocols/MasseyOmura.lean` to a strict-PPT word-level three-pass protocol
with key generation and local pass-1 masking over any `PrimeOrderGroupFamily` and subgroup- and
non-identity-validated wire transitions over any `DecodablePrimeOrderGroupFamily`.

## Source attribution and modeling differences

Figure 1 and the detailed description of [MasseyOmura1986] (U.S. Patent 4,567,600, issued
January 28, 1986) describe the three-pass inverse-exponent algebra in a finite-field multiplicative
embodiment (`GF(2^m)*`, preferring prime `2^m - 1`), assuming message headers identify the sender,
excluding both field `0` and field `1` (the multiplicative identity), and using approximately
equidistributed paired exponent generation. That algebraic core maps directly to
`Protocols.MasseyOmura.run` and `Protocols.MasseyOmura.decrypt_run`
(`masseyOmuraRun_encode_eq_protocols`, `masseyOmuraDecrypt_run`).
Relative to that patent embodiment, this formalization makes three explicit choices:
1. **Decodable prime-order group families (`DecodablePrimeOrderGroupFamily`) with canonical
   non-identity wire validation**: working in additive `F.Carrier d` of prime order `q = F.order d`
   ensures every nonzero residue modulo `q` is invertible and eliminates the composite-order
   quadratic-residuosity and subgroup leaks documented in
   `CslibFrontier/Crypto/Protocols/MasseyOmura.lean`. Here the additive group identity `0`
   corresponds to multiplicative field `1`: incoming wire transitions (`masseyOmuraPass2`,
   `masseyOmuraPass3`, and `masseyOmuraDecrypt`) enforce canonical subgroup membership
   `F.isElem (d, w)` and non-identity `w != F.encode d 0`, rejecting (`none`) malformed,
   out-of-subgroup (e.g. small-subgroup torsion), zero-residue, and identity words while completing
   with certainty on every nonzero group element `m ≠ 0` (`masseyOmuraDecrypt_run`,
   `masseyOmuraExec_complete`, `masseyOmuraRun_zero`).
2. **Bounded clamped exponent draws (`masseyOmuraKeyGen`)**: instead of the patent's approximately
   equidistributed paired exponent generation, key generation draws an independent bounded modular
   exponent `r ← F.sampleExp n d`, clamps non-units to `1` via `Cslib.Crypto.unitOrOne`, and
   computes the exact modular inverse `BinaryGcd.modInv e q`. Every generated `MasseyOmuraKeyPair`
   satisfies `encExp * decExp ≡ 1 [MOD q]` with certainty, giving zero decryption error on every
   nonzero plaintext.
3. **Unauthenticated channel**: omitting sender-identifying message headers exposes two structural
   boundaries:
   * **Identity rejection vs. nonzero pass-1 separation (`masseyOmuraRun_zero`,
     `masseyOmuraTranscript_pass1_ne_zero`)**: encrypting the group identity `0` emits
     `pass1 = F.encode d 0` and is deterministically rejected (`none`) at pass 2, whereas every
     nonzero plaintext `m ≠ 0` produces a valid three-pass transcript `some t` with
     `t.pass1 ≠ F.encode d 0`.
   * **Active man-in-the-middle attack (`masseyOmuraMitM`, `masseyOmuraMitM_recovers_exact`)**:
     without entity authentication, a strict-PPT active adversary that intercepts Alice's pass 1
     (`c₁`), plays Bob using its own valid key pair `(eM, dM)`, receives Alice's pass 3 (`c₃'`),
     and applies `dM` recovers every nonzero plaintext `m ≠ 0` (`some (F.encode d m)`) with
     probability `1` (and observes `none` at `m = 0`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraKeyPairs`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOKeyPairs`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOTranscript`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraExecOutput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOExecOutput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraMitMReply`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOMitMReply`: named protocol records and their
  `enc_structure` encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraSampleKeys`: deterministic key-pair derivation,
  strict-PPT key generation, and shared Alice/Bob session key sampling.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraPass1`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraPass2`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraPass3`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraRun`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraDecrypt`: word-level three-pass protocol
  steps with canonical subgroup and non-identity validation on incoming wire messages.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraTranscript`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraExec`: randomized strict-PPT transcript
  generation and full three-pass execution built on `masseyOmuraSampleKeys`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraMitMChallenge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraMitMRecover`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraMitM`: strict-PPT active
  man-in-the-middle attack against unauthenticated Massey-Omura.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyPair_modEq_one`: every derived key pair is a
  valid modular inverse modulo `F.order d`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraPass2_eq_none_iff`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraPass3_eq_none_iff`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraDecrypt_eq_none_iff`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraPass2_encode`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraPass3_encode`: exact subgroup and
  non-identity rejection characterizations and canonical-encoding reductions.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraSampleKeys`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.computableInPolyTime_masseyOmuraPass2`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.computableInPolyTime_masseyOmuraPass3`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.computableInPolyTime_masseyOmuraRun`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.computableInPolyTime_masseyOmuraDecrypt`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_masseyOmuraTranscript`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_masseyOmuraExec`: polynomial-time and
  uniform strict-PPT certificates.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraRun_encode_eq_protocols`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraRun_encode_eq`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraDecrypt_run`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraExec_complete`: bridge to
  `Protocols.MasseyOmura.decrypt_run` and exact completeness across all group elements.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraRun_zero`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraTranscript_pass1_ne_zero`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_masseyOmuraTranscript_decide_pass1_eq_zero`:
  identity rejection and non-identity first-pass separation.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_masseyOmuraMitMChallenge`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.masseyOmuraMitM_recovers_exact`: uniform strict-PPT
  challenge certificate and exact plaintext recovery by an active man-in-the-middle adversary.

## References

* [J. L. Massey, J. K. Omura, *Method and Apparatus for Maintaining the Privacy of Digital Messages
  Conveyed by Public Transmission* (U.S. Patent 4,567,600, Fig. 1)][MasseyOmura1986].
-/

public section

namespace Cslib.Crypto

private lemma zmod_mul_eq_one_of_modEq (F : PrimeOrderGroupFamily) (d : F.Desc) {e k : ℕ}
    (h : e * k ≡ 1 [MOD F.order d]) :
    (e : ZMod (F.order d)) * (k : ZMod (F.order d)) = 1 := by
  rw [← Nat.cast_mul, ← Nat.cast_one (R := ZMod (F.order d))]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

private lemma zmod_ne_zero_of_modEq_one (F : PrimeOrderGroupFamily) (d : F.Desc) {e k : ℕ}
    (h : e * k ≡ 1 [MOD F.order d]) :
    (e : ZMod (F.order d)) ≠ 0 := by
  have h1 := zmod_mul_eq_one_of_modEq F d h
  intro h0
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

namespace PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MasseyOmura (Transcript)

/-! ### Named protocol records and `enc_structure` encodings -/

/-- A Massey–Omura exponent key pair `(encExp, decExp)`: encryption exponent `encExp` paired with
its modular-inverse decryption exponent `decExp`. -/
structure MasseyOmuraKeyPair where
  /-- Encryption exponent applied on pass 1 (Alice) or pass 2 (Bob). -/
  encExp : ℕ
  /-- Decryption exponent applied on pass 3 (Alice) or final decryption (Bob). -/
  decExp : ℕ
  deriving DecidableEq

/-- Encoding of `MasseyOmuraKeyPair` as the framed pair `(encExp, decExp)` of binary natural
numbers (`encMOKeyPair_apply`). -/
enc_structure encMOKeyPair : MasseyOmuraKeyPair where
  encExp : encNat, decExp : encNat

/-- Independent Massey–Omura key pairs sampled for Alice and Bob in one three-pass session. -/
structure MasseyOmuraKeyPairs where
  /-- Alice's exponent key pair `(eA, dA)`. -/
  alice : MasseyOmuraKeyPair
  /-- Bob's exponent key pair `(eB, dB)`. -/
  bob : MasseyOmuraKeyPair
  deriving DecidableEq

/-- Encoding of `MasseyOmuraKeyPairs` as the framed pair `(alice, bob)` of `encMOKeyPair`
(`encMOKeyPairs_apply`). -/
enc_structure encMOKeyPairs : MasseyOmuraKeyPairs where
  alice : encMOKeyPair, bob : encMOKeyPair

/-- Encoding of a three-pass word transcript `⟨pass1, pass2, pass3⟩` as the right-nested framed
triple `(pass1, (pass2, pass3))` of bit strings (`encMOTranscript_apply`). -/
enc_structure encMOTranscript : Transcript (List Bool) where
  pass1 : encBits, pass2 : encBits, pass3 : encBits

/-- Output of a full word-level Massey–Omura execution: public three-pass `transcript` together
with Bob's decrypted `plaintext` word. -/
structure MasseyOmuraExecOutput where
  /-- Public three-pass word transcript `⟨pass1, pass2, pass3⟩`. -/
  transcript : Transcript (List Bool)
  /-- Bob's decrypted plaintext word from pass 3. -/
  plaintext : List Bool
  deriving DecidableEq

/-- Encoding of `MasseyOmuraExecOutput` as the framed pair `(transcript, plaintext)`
(`encMOExecOutput_apply`). -/
enc_structure encMOExecOutput : MasseyOmuraExecOutput where
  transcript : encMOTranscript, plaintext : encBits

/-- Output of active man-in-the-middle phase 1: spoofed `pass2` word sent to Alice together with
the attacker's private decryption exponent `decExp`. -/
structure MasseyOmuraMitMReply where
  /-- Spoofed pass-2 word `eM • pass1` returned to Alice. -/
  pass2 : List Bool
  /-- Attacker's private decryption exponent `dM` retained for pass 3. -/
  decExp : ℕ
  deriving DecidableEq

/-- Encoding of `MasseyOmuraMitMReply` as the framed pair `(pass2, decExp)`
(`encMOMitMReply_apply`). -/
enc_structure encMOMitMReply : MasseyOmuraMitMReply where
  pass2 : encBits, decExp : encNat

variable (F : PrimeOrderGroupFamily)

/-! ### Key generation and local masking / recovery steps -/

/-- Derive a valid `MasseyOmuraKeyPair` modulo `F.order d` from raw randomness `r`: non-units are
clamped to `1` via `Cslib.Crypto.unitOrOne`, and `decExp` is the modular inverse of `encExp` modulo
`F.order d`. -/
@[expose] def masseyOmuraKeyPair (d : F.Desc) (r : ℕ) : MasseyOmuraKeyPair :=
  let e := unitOrOne (F.order d) r
  ⟨e, BinaryGcd.modInv e (F.order d)⟩

/-- Casting the encryption exponent `(F.masseyOmuraKeyPair d r).encExp` into `ZMod (F.order d)`
replaces `0` by `1` and preserves every nonzero residue. -/
theorem masseyOmuraKeyPair_encExp_cast (d : F.Desc) (r : ℕ) :
    ((F.masseyOmuraKeyPair d r).encExp : ZMod (F.order d)) =
      if (r : ZMod (F.order d)) = 0 then 1 else (r : ZMod (F.order d)) := by
  unfold masseyOmuraKeyPair unitOrOne
  by_cases h2 : (r : ZMod (F.order d)) = 0
  · have hdvd : F.order d ∣ r := (ZMod.natCast_eq_zero_iff r (F.order d)).mp h2
    have hgcd : Nat.gcd r (F.order d) ≠ 1 := by
      rw [Nat.gcd_eq_right hdvd]; exact (F.prime_order d).ne_one
    simp [h2, hgcd]
  · have hndvd : ¬ F.order d ∣ r := (ZMod.natCast_eq_zero_iff r (F.order d)).not.mp h2
    have hcop : Nat.gcd r (F.order d) = 1 :=
      ((F.prime_order d).coprime_iff_not_dvd.mpr hndvd).symm
    simp [h2, hcop]

/-- The encryption exponent of `masseyOmuraKeyPair` is always coprime to the group order. -/
theorem masseyOmuraKeyPair_coprime (d : F.Desc) (r : ℕ) :
    (F.masseyOmuraKeyPair d r).encExp.Coprime (F.order d) :=
  coprime_unitOrOne (F.order d) r

/-- The encryption and decryption exponents of `masseyOmuraKeyPair` are modular inverses modulo
`F.order d`. -/
theorem masseyOmuraKeyPair_modEq_one (d : F.Desc) (r : ℕ) :
    (F.masseyOmuraKeyPair d r).encExp * (F.masseyOmuraKeyPair d r).decExp ≡ 1 [MOD F.order d] :=
  BinaryGcd.mul_modInv_modEq_one (F.prime_order d).pos (F.masseyOmuraKeyPair_coprime d r)

variable {F} in
/-- `masseyOmuraKeyPair` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraKeyPair {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {r : α → ℕ} (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => F.masseyOmuraKeyPair (d a) (r a)) enc encMOKeyPair := by
  have _ := @computableInPolyTime_unitOrOne
  realize_ppt [masseyOmuraKeyPair]

/-- Strict-PPT key generation for Massey–Omura over `F.Carrier d`: sample an approximate uniform
exponent via `F.sampleExp n d` and derive a guaranteed-invertible `MasseyOmuraKeyPair`. -/
@[expose] noncomputable def masseyOmuraKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp MasseyOmuraKeyPair := do
  let r ← F.sampleExp n d
  return F.masseyOmuraKeyPair d r

variable {F} in
/-- `masseyOmuraKeyGen` is uniform strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate] theorem isPPTOn_masseyOmuraKeyGen {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encMOKeyPair (fun a => F.masseyOmuraKeyGen (n a) (d a)) := by
  realize_ppt [masseyOmuraKeyGen]

/-- Every key pair in the support of `masseyOmuraKeyGen` satisfies
`key.encExp * key.decExp ≡ 1 [MOD F.order d]`. -/
theorem masseyOmuraKeyGen_modEq_one (n : ℕ) (d : F.Desc) {key : MasseyOmuraKeyPair}
    (h : key ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support) :
    key.encExp * key.decExp ≡ 1 [MOD F.order d] := by
  supp_cases h [masseyOmuraKeyGen] with ⟨r, _, rfl⟩
  exact F.masseyOmuraKeyPair_modEq_one d r

/-- Every key pair in the support of `masseyOmuraKeyGen` has nonzero encryption exponent modulo
`F.order d`. -/
theorem masseyOmuraKeyGen_encExp_ne_zero (n : ℕ) (d : F.Desc) {key : MasseyOmuraKeyPair}
    (h : key ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support) :
    (key.encExp : ZMod (F.order d)) ≠ 0 :=
  zmod_ne_zero_of_modEq_one F d (F.masseyOmuraKeyGen_modEq_one n d h)

/-- Shared Alice/Bob key sampling for one Massey-Omura session: independently draw valid key pairs
for Alice and Bob via `masseyOmuraKeyGen`. -/
@[expose] noncomputable def masseyOmuraSampleKeys (n : ℕ) (d : F.Desc) :
    ProbComp MasseyOmuraKeyPairs := do
  let alice ← F.masseyOmuraKeyGen n d
  let bob ← F.masseyOmuraKeyGen n d
  return ⟨alice, bob⟩

variable {F} in
/-- `masseyOmuraSampleKeys` is uniform strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate] theorem isPPTOn_masseyOmuraSampleKeys {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encMOKeyPairs (fun a => F.masseyOmuraSampleKeys (n a) (d a)) := by
  realize_ppt [masseyOmuraSampleKeys]

/-- Pass 1 (Alice → Bob): mask the encoded plaintext word with Alice's encryption exponent `eA`.
The input `msgWord` is assumed to be a canonical group encoding `F.encode d m` (as in
`masseyOmuraRun_encode_eq` and `masseyOmuraDecrypt_run`). -/
@[expose] def masseyOmuraPass1 (d : F.Desc) (eA : ℕ) (msgWord : List Bool) : List Bool :=
  F.smul (d, eA, msgWord)

/-- Active man-in-the-middle phase 2: upon receiving Alice's pass 3 (`pass3`), the attacker
applies its own decryption exponent `dM` to recover the plaintext word. -/
@[expose] def masseyOmuraMitMRecover (d : F.Desc) (dM : ℕ) (pass3 : List Bool) : List Bool :=
  F.smul (d, dM, pass3)

variable {F} in
/-- The active man-in-the-middle recovery phase is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraMitMRecover {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dM : α → ℕ} {pass3 : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdM : ComputableInPolyTime dM enc encNat)
    (hp₃ : ComputableInPolyTime pass3 enc encBits) :
    ComputableInPolyTime (fun a => F.masseyOmuraMitMRecover (d a) (dM a) (pass3 a)) enc encBits :=
  by unfold masseyOmuraMitMRecover; fun_prop

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MasseyOmura (Transcript)

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Subgroup- and non-identity-validated three-pass transitions -/

/-- Pass 2 (Bob → Alice): validate that `pass1` is a canonical non-identity subgroup element
(`F.isElem (d, pass1)` and `pass1 ≠ F.encode d 0`) and mask it with Bob's encryption exponent `eB`,
returning `none` otherwise. -/
@[expose] def masseyOmuraPass2 (d : F.Desc) (eB : ℕ) (pass1 : List Bool) : Option (List Bool) :=
  if F.isElem (d, pass1) && (pass1 != F.encode d 0) then
    some (F.smul (d, eB, pass1))
  else
    none

/-- Pass 3 (Alice → Bob): validate that `pass2` is a canonical non-identity subgroup element
(`F.isElem (d, pass2)` and `pass2 ≠ F.encode d 0`) and remove Alice's mask using Alice's decryption
exponent `dA`, returning `none` otherwise. -/
@[expose] def masseyOmuraPass3 (d : F.Desc) (dA : ℕ) (pass2 : List Bool) : Option (List Bool) :=
  if F.isElem (d, pass2) && (pass2 != F.encode d 0) then
    some (F.smul (d, dA, pass2))
  else
    none

/-- Deterministic word-level three-pass protocol run producing `some ⟨c₁, c₂, c₃⟩` when all
incoming wire messages pass canonical non-identity subgroup validation, and `none` otherwise. -/
@[expose] def masseyOmuraRun (d : F.Desc) (eA eB dA : ℕ) (msgWord : List Bool) :
    Option (Transcript (List Bool)) :=
  let c₁ := F.masseyOmuraPass1 d eA msgWord
  (F.masseyOmuraPass2 d eB c₁).elim none fun c₂ =>
    (F.masseyOmuraPass3 d dA c₂).map fun c₃ => ⟨c₁, c₂, c₃⟩

/-- Bob's final decryption step on pass 3 using his decryption exponent `dB`, returning `none`
unless `t.pass3` is a canonical non-identity subgroup element (`F.isElem (d, t.pass3)` and
`t.pass3 ≠ F.encode d 0`). -/
@[expose] def masseyOmuraDecrypt (d : F.Desc) (dB : ℕ) (t : Transcript (List Bool)) :
    Option (List Bool) :=
  if F.isElem (d, t.pass3) && (t.pass3 != F.encode d 0) then
    some (F.smul (d, dB, t.pass3))
  else
    none

/-- `masseyOmuraPass2` rejects (`none`) if and only if `pass1` fails `F.isElem` or equals
`F.encode d 0`. -/
theorem masseyOmuraPass2_eq_none_iff (d : F.Desc) (eB : ℕ) (pass1 : List Bool) :
    F.masseyOmuraPass2 d eB pass1 = none ↔ F.isElem (d, pass1) = false ∨ pass1 = F.encode d 0 := by
  unfold masseyOmuraPass2
  cases F.isElem (d, pass1) <;> by_cases h0 : pass1 = F.encode d 0 <;> simp [h0]

/-- `masseyOmuraPass3` rejects (`none`) if and only if `pass2` fails `F.isElem` or equals
`F.encode d 0`. -/
theorem masseyOmuraPass3_eq_none_iff (d : F.Desc) (dA : ℕ) (pass2 : List Bool) :
    F.masseyOmuraPass3 d dA pass2 = none ↔ F.isElem (d, pass2) = false ∨ pass2 = F.encode d 0 := by
  unfold masseyOmuraPass3
  cases F.isElem (d, pass2) <;> by_cases h0 : pass2 = F.encode d 0 <;> simp [h0]

/-- `masseyOmuraDecrypt` rejects (`none`) if and only if `t.pass3` fails `F.isElem` or equals
`F.encode d 0`. -/
theorem masseyOmuraDecrypt_eq_none_iff (d : F.Desc) (dB : ℕ) (t : Transcript (List Bool)) :
    F.masseyOmuraDecrypt d dB t = none ↔
      F.isElem (d, t.pass3) = false ∨ t.pass3 = F.encode d 0 := by
  unfold masseyOmuraDecrypt
  cases F.isElem (d, t.pass3) <;> by_cases h0 : t.pass3 = F.encode d 0 <;> simp [h0]

/-- On a canonically encoded group element `F.encode d x`, `masseyOmuraPass2` rejects `x = 0` with
`none` and otherwise returns `some (F.encode d ((eB : ZMod (F.order d)) • x))`. -/
@[simp] theorem masseyOmuraPass2_encode (d : F.Desc) (eB : ℕ) (x : F.Carrier d) :
    F.masseyOmuraPass2 d eB (F.encode d x) =
      if x = 0 then none else some (F.encode d ((eB : ZMod (F.order d)) • x)) := by
  by_cases hx : x = 0
  · subst hx; simp [masseyOmuraPass2]
  · have hne : F.encode d x ≠ F.encode d 0 := fun h => hx (F.encode_injective d h)
    simp [masseyOmuraPass2, hx, hne, F.smul_encode]

/-- On a canonically encoded group element `F.encode d x`, `masseyOmuraPass3` rejects `x = 0` with
`none` and otherwise returns `some (F.encode d ((dA : ZMod (F.order d)) • x))`. -/
@[simp] theorem masseyOmuraPass3_encode (d : F.Desc) (dA : ℕ) (x : F.Carrier d) :
    F.masseyOmuraPass3 d dA (F.encode d x) =
      if x = 0 then none else some (F.encode d ((dA : ZMod (F.order d)) • x)) := by
  by_cases hx : x = 0
  · subst hx; simp [masseyOmuraPass3]
  · have hne : F.encode d x ≠ F.encode d 0 := fun h => hx (F.encode_injective d h)
    simp [masseyOmuraPass3, hx, hne, F.smul_encode]

variable {F} in
/-- `masseyOmuraPass2` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraPass2 {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {eB : α → ℕ} {pass1 : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (heB : ComputableInPolyTime eB enc encNat)
    (hp₁ : ComputableInPolyTime pass1 enc encBits) :
    ComputableInPolyTime (fun a => F.masseyOmuraPass2 (d a) (eB a) (pass1 a))
      enc (encSilentOption encBits) := by
  have _ := F.computableInPolyTime_encode_zero hd
  realize_ppt [masseyOmuraPass2]

variable {F} in
/-- `masseyOmuraPass3` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraPass3 {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dA : α → ℕ} {pass2 : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdA : ComputableInPolyTime dA enc encNat)
    (hp₂ : ComputableInPolyTime pass2 enc encBits) :
    ComputableInPolyTime (fun a => F.masseyOmuraPass3 (d a) (dA a) (pass2 a))
      enc (encSilentOption encBits) := by
  have _ := F.computableInPolyTime_encode_zero hd
  realize_ppt [masseyOmuraPass3]

variable {F} in
/-- `masseyOmuraRun` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraRun {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {eA eB dA : α → ℕ} {msgWord : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (heA : ComputableInPolyTime eA enc encNat)
    (heB : ComputableInPolyTime eB enc encNat) (hdA : ComputableInPolyTime dA enc encNat)
    (hm : ComputableInPolyTime msgWord enc encBits) :
    ComputableInPolyTime (fun a => F.masseyOmuraRun (d a) (eA a) (eB a) (dA a) (msgWord a))
      enc (encSilentOption encMOTranscript) := by
  realize_ppt [masseyOmuraRun, masseyOmuraPass1]

variable {F} in
/-- `masseyOmuraDecrypt` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraDecrypt {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dB : α → ℕ} {t : α → Transcript (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdB : ComputableInPolyTime dB enc encNat)
    (ht : ComputableInPolyTime t enc encMOTranscript) :
    ComputableInPolyTime (fun a => F.masseyOmuraDecrypt (d a) (dB a) (t a))
      enc (encSilentOption encBits) := by
  have _ := F.computableInPolyTime_encode_zero hd
  realize_ppt [masseyOmuraDecrypt]

private lemma natCast_smul_eq_toAdd_pow (d : F.Desc) (k : ℕ) (x : F.Carrier d) :
    (k : ZMod (F.order d)) • x = Multiplicative.toAdd (Multiplicative.ofAdd x ^ k) := by
  rw [toAdd_pow, toAdd_ofAdd, Nat.cast_smul_eq_nsmul]

/-- **Bridge to `Protocols.MasseyOmura.run`**: on an encoded group element `F.encode d m`, the
validated word-level run returns `none` when `(eA : ZMod (F.order d)) = 0`,
`(eB : ZMod (F.order d)) = 0`, or `m = 0`, and otherwise returns `some` of the field-wise encodings
of `Protocols.MasseyOmura.run` in `Multiplicative (F.Carrier d)` (matching [MasseyOmura1986],
Fig. 1). -/
theorem masseyOmuraRun_encode_eq_protocols (d : F.Desc) (eA eB dA : ℕ) (m : F.Carrier d) :
    let t := Protocols.MasseyOmura.run eA eB dA (Multiplicative.ofAdd m)
    F.masseyOmuraRun d eA eB dA (F.encode d m) =
      if (eA : ZMod (F.order d)) = 0 ∨ (eB : ZMod (F.order d)) = 0 ∨ m = 0 then none
      else some
        ⟨F.encode d (Multiplicative.toAdd t.pass1),
         F.encode d (Multiplicative.toAdd t.pass2),
         F.encode d (Multiplicative.toAdd t.pass3)⟩ := by
  dsimp only [masseyOmuraRun, masseyOmuraPass1, Protocols.MasseyOmura.run]
  rw [F.smul_encode, F.masseyOmuraPass2_encode]
  by_cases heA : (eA : ZMod (F.order d)) = 0
  · simp [heA]
  · by_cases hm : m = 0
    · simp [hm]
    · have hc₁ : (eA : ZMod (F.order d)) • m ≠ 0 := smul_ne_zero heA hm
      simp only [hc₁, ↓reduceIte, Option.elim_some, F.masseyOmuraPass3_encode, smul_eq_zero,
        heA, hm, or_false]
      by_cases heB : (eB : ZMod (F.order d)) = 0
      · simp [heB]
      · simp only [heB, ↓reduceIte, false_or, Option.map_some, F.natCast_smul_eq_toAdd_pow,
          ofAdd_toAdd]

/-- Algebraic form of the validated word-level transcript when Alice's key pair satisfies
`eA * dA ≡ 1 [MOD F.order d]`: returns `none` when `(eB : ZMod (F.order d)) = 0` or `m = 0`, and
otherwise `some ⟨eA • m, (eA * eB) • m, eB • m⟩`. -/
theorem masseyOmuraRun_encode_eq (d : F.Desc) {eA dA : ℕ} (eB : ℕ)
    (hA : eA * dA ≡ 1 [MOD F.order d]) (m : F.Carrier d) :
    F.masseyOmuraRun d eA eB dA (F.encode d m) =
      if (eB : ZMod (F.order d)) = 0 ∨ m = 0 then none
      else some
        ⟨F.encode d ((eA : ZMod (F.order d)) • m),
         F.encode d (((eA : ZMod (F.order d)) * (eB : ZMod (F.order d))) • m),
         F.encode d ((eB : ZMod (F.order d)) • m)⟩ := by
  have heA : (eA : ZMod (F.order d)) ≠ 0 :=
    zmod_ne_zero_of_modEq_one F.toPrimeOrderGroupFamily d hA
  have hinv : (dA : ZMod (F.order d)) * (eA : ZMod (F.order d)) = 1 := by
    rw [mul_comm]; exact zmod_mul_eq_one_of_modEq F.toPrimeOrderGroupFamily d hA
  dsimp only [masseyOmuraRun, masseyOmuraPass1]
  rw [F.smul_encode, F.masseyOmuraPass2_encode]
  by_cases hm : m = 0
  · simp [hm]
  · have hc₁ : (eA : ZMod (F.order d)) • m ≠ 0 := smul_ne_zero heA hm
    simp only [hc₁, ↓reduceIte, Option.elim_some, F.masseyOmuraPass3_encode, smul_eq_zero,
      hm, or_false]
    by_cases heB : (eB : ZMod (F.order d)) = 0
    · simp [heB]
    · simp only [heB, ↓reduceIte, Option.map_some, smul_smul]
      refine congrArg some (congrArg₂ (Transcript.mk _) ?_ ?_)
      · rw [mul_comm]
      · rw [← mul_assoc, mul_comm (dA : ZMod (F.order d)), mul_assoc, hinv, mul_one]

/-- **Exact decryption correctness**: whenever Alice and Bob hold valid modular-inverse key pairs
modulo `F.order d`, Bob's validated word-level decryption rejects `m = 0` (`none`) and recovers
`some (F.encode d m)` for every nonzero group element `m ≠ 0`, proved via
`Protocols.MasseyOmura.decrypt_run`. -/
theorem masseyOmuraDecrypt_run (d : F.Desc) {eA dA eB dB : ℕ}
    (hA : eA * dA ≡ 1 [MOD F.order d]) (hB : eB * dB ≡ 1 [MOD F.order d]) (m : F.Carrier d) :
    (F.masseyOmuraRun d eA eB dA (F.encode d m)).bind (F.masseyOmuraDecrypt d dB) =
      if m = 0 then none else some (F.encode d m) := by
  by_cases hm : m = 0
  · subst hm; simp [F.masseyOmuraRun_encode_eq d eB hA]
  · have heA := zmod_ne_zero_of_modEq_one F.toPrimeOrderGroupFamily d hA
    have heB := zmod_ne_zero_of_modEq_one F.toPrimeOrderGroupFamily d hB
    have hcard : Nat.card (Multiplicative (F.Carrier d)) = F.order d := by
      rw [Nat.card_congr Multiplicative.toAdd, F.card_carrier d]
    have hdec := Protocols.MasseyOmura.decrypt_run
      (Protocols.MasseyOmura.validKey_of_modEq_card (hcard.symm ▸ hA))
      (Protocols.MasseyOmura.validKey_of_modEq_card (hcard.symm ▸ hB))
      (Multiplicative.ofAdd m)
    have hrun := F.masseyOmuraRun_encode_eq_protocols d eA eB dA m
    simp only [heA, heB, hm, or_self, ↓reduceIte] at hrun
    have hc₃ : F.encode d (Multiplicative.toAdd
        (Protocols.MasseyOmura.run eA eB dA (Multiplicative.ofAdd m)).pass3) ≠ F.encode d 0 :=
      fun h => hm <| by
        have h1 : (Protocols.MasseyOmura.run eA eB dA (Multiplicative.ofAdd m)).pass3 = 1 :=
          Multiplicative.toAdd.injective (F.encode_injective d h)
        simpa [Protocols.MasseyOmura.decrypt, h1] using (congrArg Multiplicative.toAdd hdec).symm
    rw [hrun, ite_eq_right hm, Option.bind_some]
    simp only [masseyOmuraDecrypt, F.isElem_encode, Bool.true_and, bne_iff_ne, ne_eq, hc₃,
      not_false_eq_true, ↓reduceIte, F.smul_encode, F.natCast_smul_eq_toAdd_pow, ofAdd_toAdd]
    exact congrArg (fun x => some (F.encode d x))
      (by simpa [Protocols.MasseyOmura.decrypt] using congrArg Multiplicative.toAdd hdec)

/-! ### Randomized protocol execution -/

/-- Randomized strict-PPT three-pass transcript generation: sample Alice and Bob's session keys via
`masseyOmuraSampleKeys` and run the validated three passes on `msgWord`. -/
@[expose] noncomputable def masseyOmuraTranscript (n : ℕ) (d : F.Desc) (msgWord : List Bool) :
    ProbComp (Option (Transcript (List Bool))) := do
  let keys ← F.masseyOmuraSampleKeys n d
  return F.masseyOmuraRun d keys.alice.encExp keys.bob.encExp keys.alice.decExp msgWord

/-- Full randomized strict-PPT execution of the Massey-Omura protocol returning `some ⟨t, pt⟩`
with the public transcript and Bob's decrypted word when validation succeeds, and `none`
otherwise. For completeness (`masseyOmuraExec_complete`), `msgWord` is assumed to be a canonical
group encoding `F.encode d m`. -/
@[expose] noncomputable def masseyOmuraExec (n : ℕ) (d : F.Desc) (msgWord : List Bool) :
    ProbComp (Option MasseyOmuraExecOutput) := do
  let keys ← F.masseyOmuraSampleKeys n d
  return (F.masseyOmuraRun d keys.alice.encExp keys.bob.encExp keys.alice.decExp msgWord).elim
    none fun t => (F.masseyOmuraDecrypt d keys.bob.decExp t).map fun pt => ⟨t, pt⟩

variable {F} in
/-- `masseyOmuraTranscript` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_masseyOmuraTranscript {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {msgWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hm : ComputableInPolyTime msgWord enc encBits) :
    IsPPTOn enc (encSilentOption encMOTranscript)
      (fun a => F.masseyOmuraTranscript (n a) (d a) (msgWord a)) := by
  realize_ppt [masseyOmuraTranscript]

variable {F} in
/-- `masseyOmuraExec` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_masseyOmuraExec {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {msgWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hm : ComputableInPolyTime msgWord enc encBits) :
    IsPPTOn enc (encSilentOption encMOExecOutput)
      (fun a => F.masseyOmuraExec (n a) (d a) (msgWord a)) := by
  realize_ppt [masseyOmuraExec]

/-- **Exact completeness of randomized execution**: for every security parameter `n`, group
parameters `d`, and group element `m : F.Carrier d`, every supported outcome `out?` of
`masseyOmuraExec` rejects `m = 0` (`none`) and recovers `some (F.encode d m)` for every nonzero
`m ≠ 0`. -/
theorem masseyOmuraExec_complete (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    {out? : Option MasseyOmuraExecOutput}
    (hout : out? ∈ (ProbComp.eval (F.masseyOmuraExec n d (F.encode d m))).support) :
    out?.map MasseyOmuraExecOutput.plaintext =
      if m = 0 then none else some (F.encode d m) := by
  supp_cases hout [masseyOmuraExec, masseyOmuraSampleKeys] with ⟨_, ⟨keyA, hA, keyB, hB, rfl⟩, rfl⟩
  have hmap : ∀ (r? : Option (Transcript (List Bool)))
      (f : Transcript (List Bool) → Option (List Bool)),
      (r?.elim none fun t => (f t).map fun pt => (⟨t, pt⟩ : MasseyOmuraExecOutput)).map
        MasseyOmuraExecOutput.plaintext = r?.bind f := by
    rintro (_ | t) f
    · rfl
    · dsimp only [Option.elim_some, Option.bind_some]
      cases f t <;> rfl
  rw [hmap]
  exact F.masseyOmuraDecrypt_run d
    (F.masseyOmuraKeyGen_modEq_one n d hA) (F.masseyOmuraKeyGen_modEq_one n d hB) m

/-! ### Structural boundaries: identity rejection and active MitM attack -/

/-- **Identity rejection**: running the validated three-pass protocol on the group identity `0`
sends `pass1 = F.encode d 0` and is rejected (`none`) at pass 2 for every triple of exponents
`(eA, eB, dA)`. -/
@[simp] theorem masseyOmuraRun_zero (d : F.Desc) (eA eB dA : ℕ) :
    F.masseyOmuraRun d eA eB dA (F.encode d 0) = none := by
  simp [masseyOmuraRun, masseyOmuraPass1, F.smul_encode]

/-- Every outcome in the support of `masseyOmuraTranscript` on a nonzero plaintext `m ≠ 0` succeeds
(`some t`) with `t.pass1 ≠ F.encode d 0`. -/
theorem masseyOmuraTranscript_pass1_ne_zero (n : ℕ) (d : F.Desc) {m : F.Carrier d} (hm : m ≠ 0)
    {t? : Option (Transcript (List Bool))}
    (ht : t? ∈ (ProbComp.eval (F.masseyOmuraTranscript n d (F.encode d m))).support) :
    ∃ t : Transcript (List Bool), t? = some t ∧ t.pass1 ≠ F.encode d 0 := by
  supp_cases ht [masseyOmuraTranscript, masseyOmuraSampleKeys] with
    ⟨_, ⟨keyA, hA, keyB, hB, rfl⟩, rfl⟩
  have heA := F.masseyOmuraKeyGen_encExp_ne_zero n d hA
  have heB := F.masseyOmuraKeyGen_encExp_ne_zero n d hB
  rw [F.masseyOmuraRun_encode_eq d keyB.encExp (F.masseyOmuraKeyGen_modEq_one n d hA) m]
  simp only [heB, hm, or_self, ↓reduceIte, Option.some.injEq, exists_eq_left']
  exact fun heq => smul_ne_zero heA hm (F.encode_injective d heq)

/-- Testing whether a `masseyOmuraTranscript` on any nonzero plaintext `m ≠ 0` either aborted or
emitted `pass1 = F.encode d 0` returns `false` with probability `1`. -/
theorem eval_masseyOmuraTranscript_decide_pass1_eq_zero (n : ℕ) (d : F.Desc)
    {m : F.Carrier d} (hm : m ≠ 0) :
    ((ProbComp.eval (F.masseyOmuraTranscript n d (F.encode d m))).bind fun t? =>
      PMF.pure (t?.elim true fun t => decide (t.pass1 = F.encode d 0))) = PMF.pure false := by
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun t? ht => ?_).trans
    (PMF.bind_const _ _)
  obtain ⟨t, rfl, hne⟩ := F.masseyOmuraTranscript_pass1_ne_zero n d hm ht
  simp [hne]

/-- Active man-in-the-middle phase 1: upon intercepting Alice's pass 1 (`pass1`), the attacker
generates its own valid `MasseyOmuraKeyPair` and runs `masseyOmuraPass2`, returning
`some ⟨eM • pass1, dM⟩` when `pass1` is a canonical non-identity subgroup element and `none`
otherwise. -/
@[expose] noncomputable def masseyOmuraMitMChallenge (n : ℕ) (d : F.Desc) (pass1 : List Bool) :
    ProbComp (Option MasseyOmuraMitMReply) := do
  let keyM ← F.masseyOmuraKeyGen n d
  return (F.masseyOmuraPass2 d keyM.encExp pass1).map fun c₂ => ⟨c₂, keyM.decExp⟩

/-- Full active man-in-the-middle interaction against Alice with key pair `(eA, dA)` on `msgWord`:
Alice sends pass 1, the MitM impersonates Bob using `masseyOmuraMitMChallenge`, Alice validates and
unblinds with `masseyOmuraPass3`, and the MitM recovers the plaintext with
`masseyOmuraMitMRecover`. -/
@[expose] noncomputable def masseyOmuraMitM (n : ℕ) (d : F.Desc) (eA dA : ℕ)
    (msgWord : List Bool) :
    ProbComp (Option (List Bool)) := do
  let c₁ := F.masseyOmuraPass1 d eA msgWord
  let mitm? ← F.masseyOmuraMitMChallenge n d c₁
  return mitm?.elim none fun mitm =>
    (F.masseyOmuraPass3 d dA mitm.pass2).map fun c₃' =>
      F.masseyOmuraMitMRecover d mitm.decExp c₃'

variable {F} in
/-- The active man-in-the-middle challenge phase is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_masseyOmuraMitMChallenge {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {pass1 : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hp₁ : ComputableInPolyTime pass1 enc encBits) :
    IsPPTOn enc (encSilentOption encMOMitMReply)
      (fun a => F.masseyOmuraMitMChallenge (n a) (d a) (pass1 a)) := by
  realize_ppt [masseyOmuraMitMChallenge]

/-- **Exact active man-in-the-middle recovery**: for every valid Alice key pair
`eA * dA ≡ 1 [MOD F.order d]` and every plaintext `m : F.Carrier d`, the strict-PPT active MitM
attacker recovers `some (F.encode d m)` with probability `1` whenever `m ≠ 0` (and observes `none`
at `m = 0`). -/
theorem masseyOmuraMitM_recovers_exact (n : ℕ) (d : F.Desc) {eA dA : ℕ}
    (hA : eA * dA ≡ 1 [MOD F.order d]) (m : F.Carrier d) :
    ProbComp.eval (F.masseyOmuraMitM n d eA dA (F.encode d m)) =
      PMF.pure (if m = 0 then none else some (F.encode d m)) := by
  simp only [masseyOmuraMitM, masseyOmuraMitMChallenge, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _
    (fun _ => PMF.pure (if m = 0 then none else some (F.encode d m))) fun keyM hM => ?_).trans
    (PMF.bind_const _ _)
  have hstep : ((F.masseyOmuraPass2 d keyM.encExp
        (F.masseyOmuraPass1 d eA (F.encode d m))).map
          fun c₂ => (⟨c₂, keyM.decExp⟩ : MasseyOmuraMitMReply)).elim none
      (fun mitm => (F.masseyOmuraPass3 d dA mitm.pass2).map
        fun c₃' => F.masseyOmuraMitMRecover d mitm.decExp c₃') =
      (F.masseyOmuraRun d eA keyM.encExp dA (F.encode d m)).map
        fun t => F.masseyOmuraMitMRecover d keyM.decExp t.pass3 := by
    dsimp only [masseyOmuraRun]
    cases F.masseyOmuraPass2 d keyM.encExp (F.masseyOmuraPass1 d eA (F.encode d m)) with
    | none => rfl
    | some c₂ =>
      dsimp only [Option.map_some, Option.elim_some]
      cases F.masseyOmuraPass3 d dA c₂ <;> rfl
  rw [hstep, F.masseyOmuraRun_encode_eq d keyM.encExp hA m]
  by_cases hm : m = 0
  · simp [hm]
  · have heM := F.masseyOmuraKeyGen_encExp_ne_zero n d hM
    have hinv : (keyM.decExp : ZMod (F.order d)) * (keyM.encExp : ZMod (F.order d)) = 1 := by
      rw [mul_comm]
      exact zmod_mul_eq_one_of_modEq F.toPrimeOrderGroupFamily d
        (F.masseyOmuraKeyGen_modEq_one n d hM)
    simp [heM, hm, masseyOmuraMitMRecover, F.smul_encode, smul_smul, hinv]

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
