/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Verifier
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Protocols.OPRF.Scheme
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Module

/-!
# Uniform strict-PPT word-level operations for RFC 9497 OPRF, VOPRF, and POPRF

This module provides uniform deterministic polynomial-time (`ComputableInPolyTime`) and strict
fair-coin probabilistic polynomial-time (`IsPPTOn`) word-level implementations of the prime-order
group and batched Chaum–Pedersen DLEQ operations of IRTF RFC 9497 (*Oblivious Pseudorandom Functions
(OPRFs) Using Prime-Order Groups*, Davidson, Faz-Hernandez, Sullivan, and Wood, December 2023,
Sections 2.1, 2.2.1-2.2.2, 3.1, 3.2, and 3.3.1-3.3.3) over a `DecodablePrimeOrderGroupFamily`:

* **Nonzero canonical element and server key-pair validation (`wordCheckNonzero`,
  `wordCheckKeyPair`):** `wordCheckNonzero` checks both canonical group membership
  (`F.isElem (d, w)`) and identity-element rejection (`w ≠ F.encode d 0`), realizing RFC 9497's
  `DeserializeElement` identity check on bit strings; `wordCheckKeyPair` (over any
  `PrimeOrderGroupFamily`) checks that the server secret scalar is nonzero modulo `F.order d` and
  that `pkWord` matches the canonical public key `sk • g` (IRTF RFC 9497, Sections 2.1 and 3.2).
* **OPRF / VOPRF blinding, blind evaluation, and unblinding (`wordBlind`, `wordBlindEvaluate`,
  `wordUnblind`):** reuses `Cslib.Crypto.Protocols.OPRF.oprfBlind1Word`, `oprfUnblind1Word`, and
  `PrimeOrderGroupFamily.sampleNonzeroExp` while enforcing nonzero canonical element checks,
  nonzero server-key validation (`sk % F.order d ≠ 0`), and nonzero blinding-scalar inversion
  guards, with exact end-to-end word correctness (`wordUnblind_wordBlindEvaluate_wordBlind`).
* **POPRF tweaked keys and evaluation (`wordPoprfTweakedKey`, `wordPoprfTweakedPK`,
  `wordPoprfBlindEvaluate`):** computes `(sk + h3) % q`, `pk + h3 • g`, and
  `(sk + h3)⁻¹ • blinded` with explicit zero-key (`sk % F.order d = 0`), zero-tweak
  (`(sk + h3) % q = 0`), and identity-element abort guards (`none`), proved algebraically faithful
  (`wordUnblind_wordPoprfBlindEvaluate_wordBlind`).
* **Batched Chaum–Pedersen DLEQ word operations (`wordComputeComposites`, `wordDleqCommit`,
  `wordDleqRespond`, `wordDleqReconstruct`, `wordDleqVerify`, `wordDleqSimulate`):** computes
  composites `(M, Z) = (∑ d_i • C_i, ∑ d_i • D_i)` via `PrimeOrderGroupFamily.groupMsmWord` with
  length and group-membership validation (unconditionally `ComputableInPolyTime` on arbitrary
  inputs), and layers RFC 9497's subtraction sign convention (`s = r - c * sk`, corresponding to
  challenge negation `-c`), `F.isElem`-gated `Option` outputs, `enc_structure` records, and binary
  `ℕ` scalars on top of the existing Chaum–Pedersen protocol in
  `CslibFrontier.Crypto.Computational.ChaumPedersenProtocol` and
  `CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Verifier`. On canonical encodings,
  explicit bridge lemmas connect `wordDleqCommit`, `wordDleqRespond`, `wordDleqVerify`, and
  `wordDleqSimulate` to `PrimeOrderGroupFamily.chaumPedersenCommit`, `chaumPedersenProbFamily`,
  `schnorrRespondBits`, `chaumPedersenVerifyWord`, and `chaumPedersenSimulator`, directly
  transporting completeness (`wordDleqVerify_wordDleqRespond_wordDleqCommit`), special soundness
  (`wordDleqVerify_specialSoundness`), and `2 / 2 ^ n` statistical special HVZK
  (`closeTo_wordDleqTranscript_wordDleqSimulate`).

## Scope

This module certifies the uniform word-level group and DLEQ operations, their algebraic
faithfulness on canonical encodings, and the Chaum–Pedersen bridge to
`PrimeOrderGroupFamily.chaumPedersenProbFamily`. Hash-to-group, hash-to-scalar, Fiat–Shamir
challenge recomputation, and interactive UC protocol composition over programmable random oracles
are tracked separately under `#17987`.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordCheckNonzero`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordCheckKeyPair`: canonical nonzero group-element
  membership test and RFC 9497 server key-pair validation (`sk ≠ 0 mod q` and `pkWord = sk • g`).
* `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordBlind`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordBlindEvaluate`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordUnblind`: RFC 9497 `OPRF`/`VOPRF` word-level
  blinding, evaluation, and unblinding.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordPoprfTweakedKey`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordPoprfTweakedPK`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordPoprfBlindEvaluate`: RFC 9497 `POPRF`
  word-level tweaked key derivation and blind evaluation.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.WordCompositePair`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.encWordCompositePair`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.WordDleqCommitment`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.encWordDleqCommitment`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.WordDleqCommitState`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.encWordDleqCommitState`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.WordDleqSimTranscript`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.encWordDleqSimTranscript`: domain records and
  `enc_structure` wire encodings for batched DLEQ operations.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordComputeComposites`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqCommit`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqRespond`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqReconstruct`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqVerify`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqSimulate`: word-level batched DLEQ
  operations.

## Main results

* `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordCheckNonzero_eq_true_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordCheckNonzero`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordCheckKeyPair_eq_true_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordCheckKeyPair`:
  characterizations and polynomial-time certificates for nonzero group-element and server key-pair
  validation.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordUnblind_wordBlindEvaluate_wordBlind`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.isPPTOn_wordBlind`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordBlindEvaluate`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordUnblind`:
  algebraic faithfulness and efficiency certificates for `OPRF`/`VOPRF` word operations.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordPoprfTweakedPK_smul_generator`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordPoprfBlindEvaluate_encode`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordUnblind_wordPoprfBlindEvaluate_wordBlind`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordPoprfTweakedKey`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordPoprfTweakedPK`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordPoprfBlindEvaluate`:
  algebraic faithfulness and efficiency certificates for `POPRF` word operations.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordComputeComposites_ofFn`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqVerify_eq_true_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqVerify_wordDleqRespond_wordDleqCommit`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.eval_wordDleqCommit_eq_chaumPedersenCommit`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqRespond_eq_chaumPedersen_respond_val`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.encNat_wordDleqRespond_eq_schnorrRespondBits`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqVerify_encode_iff_chaumPedersen_accepts`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqVerify_encode_eq_chaumPedersenVerifyWord`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqVerify_specialSoundness`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.eval_wordDleqSimulate_eq_chaumPedersenSimulator`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.wordDleqVerify_wordDleqSimulate`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.closeTo_wordDleqTranscript_wordDleqSimulate`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordComputeComposites`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.isPPTOn_wordDleqCommit`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordDleqRespond`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordDleqReconstruct`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.computableInPolyTime_wordDleqVerify`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT.isPPTOn_wordDleqSimulate`:
  algebraic faithfulness, completeness, Chaum–Pedersen protocol bridges, special soundness,
  `2 / 2 ^ n` statistical special HVZK, and efficiency certificates for batched DLEQ word
  operations.

## References

* A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IRTF RFC 9497, December 2023, Section 2.1 (Prime-Order Group),
  Sections 2.2.1-2.2.2 (Proof Generation and Verification), Section 3.1 (Configuration), Section
  3.2 (Key Generation and Context Setup), and Sections 3.3.1-3.3.3 (OPRF, VOPRF, and POPRF
  Protocols).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.6.3 (pp. 454–456) and Section 19.5.2 (pp. 777–778):
  background for Diffie–Hellman OPRF and Chaum–Pedersen DLEQ (formalized in
  `CslibFrontier.Crypto.Computational.ChaumPedersenProtocol` and
  `CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Verifier`).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.OPRF Turing.MultiTapeTM
open scoped ENNReal

/-! ### Nonzero canonical group-element validation -/

/-- Check whether `w` is the canonical encoding of a nonzero group element in `F.Carrier d`
(`F.isElem (d, w)` and `w ≠ F.encode d 0`), realizing RFC 9497's `DeserializeElement`
identity-element rejection at the word level (IRTF RFC 9497, Section 2.1). -/
@[expose] def wordCheckNonzero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (w : List Bool) : Bool :=
  F.isElem (d, w) && decide (w ≠ F.encode d 0)

/-- On any canonically encoded group element `F.encode d x`, `wordCheckNonzero` decides `x ≠ 0`. -/
@[simp, scoped grind =]
theorem wordCheckNonzero_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : F.Carrier d) :
    wordCheckNonzero F d (F.encode d x) = decide (x ≠ 0) := by
  simp only [wordCheckNonzero, F.isElem_encode, Bool.true_and, ne_eq,
    (F.encode_injective d).eq_iff]

/-- `wordCheckNonzero F d w = true` if and only if `w` is the canonical encoding of a nonzero
element of `F.Carrier d`. -/
theorem wordCheckNonzero_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (w : List Bool) :
    wordCheckNonzero F d w = true ↔ ∃ x : F.Carrier d, x ≠ 0 ∧ w = F.encode d x := by
  simp only [wordCheckNonzero, Bool.and_eq_true, F.isElem_eq_true_iff, Set.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, rfl⟩, hne⟩
    exact ⟨x, fun h0 => hne (h0 ▸ rfl), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, fun h0 => hx (F.encode_injective d h0)⟩

/-- `wordCheckNonzero` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordCheckNonzero {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {w : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => wordCheckNonzero F (d a) (w a)) encIn encBool := by
  have _ : ComputableInPolyTime (fun a => F.encode (d a) 0) encIn encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  polytime [wordCheckNonzero]

private theorem mod_order_eq_zero_iff (F : PrimeOrderGroupFamily) (d : F.Desc) (k : ℕ) :
    k % F.order d = 0 ↔ (k : ZMod (F.order d)) = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ZMod.natCast_eq_zero_iff]

/-- Check whether `(sk, pkWord)` is a valid RFC 9497 server key pair: `sk % F.order d ≠ 0` and
`pkWord` equals the canonical encoding `F.smul (d, sk, F.encode d (F.generator d))` (IRTF RFC
9497, Sections 2.1 and 3.2). Since `F.order d` is prime and `F.generator d ≠ 0`, for any
`DecodablePrimeOrderGroupFamily` `F'`, `wordCheckKeyPair F'.toPrimeOrderGroupFamily d sk pkWord`
being `true` automatically implies `wordCheckNonzero F' d pkWord = true`. -/
@[expose] def wordCheckKeyPair (F : PrimeOrderGroupFamily) (d : F.Desc) (sk : ℕ)
    (pkWord : List Bool) : Bool :=
  decide (sk % F.order d ≠ 0) && decide (pkWord = F.smul (d, sk, F.encode d (F.generator d)))

/-- `wordCheckKeyPair F d sk pkWord = true` if and only if `(sk : ZMod (F.order d)) ≠ 0` and
`pkWord = F.encode d ((sk : ZMod (F.order d)) • F.generator d)`. -/
@[simp]
theorem wordCheckKeyPair_eq_true_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    (sk : ℕ) (pkWord : List Bool) :
    wordCheckKeyPair F d sk pkWord = true ↔
      (sk : ZMod (F.order d)) ≠ 0 ∧
        pkWord = F.encode d ((sk : ZMod (F.order d)) • F.generator d) := by
  simp only [wordCheckKeyPair, Bool.and_eq_true, decide_eq_true_eq, F.smul_encode, ne_eq,
    mod_order_eq_zero_iff]

/-- `wordCheckKeyPair` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordCheckKeyPair {F : PrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {sk : γ → ℕ}
    {pkWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encNat)
    (hpk : ComputableInPolyTime pkWord encIn encBits) :
    ComputableInPolyTime (fun a => wordCheckKeyPair F (d a) (sk a) (pkWord a))
      encIn encBool := by
  polytime [wordCheckKeyPair]

/-! ### OPRF / VOPRF blinding, blind evaluation, and unblinding -/

/-- Fair-coin word-level RFC 9497 `Blind` (shared across `OPRF`, `VOPRF`, and `POPRF`; IRTF
RFC 9497, Sections 3.3.1-3.3.3): reject invalid or identity element
words via `wordCheckNonzero`, and otherwise draw a nonzero blinding scalar via
`PrimeOrderGroupFamily.sampleNonzeroExp` and return `some ⟨r, r • hWord⟩` via
`Cslib.Crypto.Protocols.OPRF.oprfBlind1Word`. -/
@[expose] noncomputable def wordBlind (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (hWord : List Bool) : ProbComp (Option OPRF1BlindState) :=
  if wordCheckNonzero F d hWord then
    some <$> oprfBlind1Word F.toPrimeOrderGroupFamily n d hWord
  else
    pure none

/-- When `wordCheckNonzero F d hWord = false` (including `hWord = F.encode d 0` or any non-group
word), `wordBlind` aborts deterministically with `pure none`. -/
@[simp, scoped grind =]
theorem wordBlind_of_wordCheckNonzero_false {F : DecodablePrimeOrderGroupFamily} (n : ℕ)
    {d : F.Desc} {hWord : List Bool} (h : wordCheckNonzero F d hWord = false) :
    wordBlind F n d hWord = pure none := by
  simp only [wordBlind, h, Bool.false_eq_true, ↓reduceIte]

/-- `wordBlind` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_wordBlind {F : DecodablePrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {hWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hh : ComputableInPolyTime hWord encIn encBits) :
    IsPPTOn encIn (encOption encOPRF1BlindState) (fun a => wordBlind F (n a) (d a) (hWord a)) := by
  ppt [wordBlind]

/-- Word-level RFC 9497 `OPRF.BlindEvaluate` (`mode = 0x00`, and the evaluation step of `VOPRF`
`mode = 0x01`; IRTF RFC 9497, Sections 2.1, 3.1, 3.2, and 3.3.1-3.3.2): reject zero server keys
(`sk % F.order d = 0`) and invalid or identity element words via `wordCheckNonzero`, and otherwise
return `some (F.smul (d, sk, blindedWord))`. -/
@[expose] def wordBlindEvaluate (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (sk : ℕ)
    (blindedWord : List Bool) : Option (List Bool) :=
  if decide (sk % F.order d ≠ 0) && wordCheckNonzero F d blindedWord then
    some (F.smul (d, sk, blindedWord))
  else
    none

/-- `wordBlindEvaluate` aborts with `none` if and only if `sk % F.order d = 0` or
`wordCheckNonzero F d blindedWord = false`. -/
@[simp, scoped grind =]
theorem wordBlindEvaluate_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (sk : ℕ)
    (blindedWord : List Bool) :
    wordBlindEvaluate F d sk blindedWord = none ↔
      sk % F.order d = 0 ∨ wordCheckNonzero F d blindedWord = false := by
  unfold wordBlindEvaluate
  by_cases hsk : sk % F.order d = 0 <;> cases wordCheckNonzero F d blindedWord <;> simp [hsk]

/-- On a canonically encoded element `F.encode d x`, `wordBlindEvaluate` rejects
`(sk : ZMod (F.order d)) = 0` or `x = 0` with `none` and otherwise encodes
`(sk : ZMod (F.order d)) • x`. -/
@[simp, scoped grind =]
theorem wordBlindEvaluate_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (sk : ℕ)
    (x : F.Carrier d) :
    wordBlindEvaluate F d sk (F.encode d x) =
      if (sk : ZMod (F.order d)) = 0 ∨ x = 0 then none
      else some (F.encode d ((sk : ZMod (F.order d)) • x)) := by
  by_cases hsk : (sk : ZMod (F.order d)) = 0
  · simp [wordBlindEvaluate, (mod_order_eq_zero_iff F.toPrimeOrderGroupFamily d sk).mpr hsk, hsk]
  · have hmodne : sk % F.order d ≠ 0 :=
      mt (mod_order_eq_zero_iff F.toPrimeOrderGroupFamily d sk).mp hsk
    by_cases hx : x = 0 <;> simp [wordBlindEvaluate, hmodne, hsk, hx, F.smul_encode]

/-- `wordBlindEvaluate` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordBlindEvaluate {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {sk : γ → ℕ}
    {blindedWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encNat)
    (hb : ComputableInPolyTime blindedWord encIn encBits) :
    ComputableInPolyTime (fun a => wordBlindEvaluate F (d a) (sk a) (blindedWord a))
      encIn (encOption encBits) := by
  polytime [wordBlindEvaluate]

/-- Word-level RFC 9497 unblinding (`blind⁻¹ • evaluatedWord`; IRTF RFC 9497, Sections
3.3.1-3.3.3): reject malformed element words
(`¬ F.isElem (d, evaluatedWord)`) or zero blinding scalars (`blind % F.order d = 0`) with `none`,
and otherwise return `some (oprfUnblind1Word F.toPrimeOrderGroupFamily d blind evaluatedWord)`.

Note: `wordUnblind` checks `F.isElem` only and therefore accepts `F.encode d 0` (the group
identity); callers enforcing RFC 9497's identity rejection on received evaluated elements apply
`wordCheckNonzero` at deserialization before unblinding. -/
@[expose] def wordUnblind (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (blind : ℕ)
    (evaluatedWord : List Bool) : Option (List Bool) :=
  if F.isElem (d, evaluatedWord) && decide (blind % F.order d ≠ 0) then
    some (oprfUnblind1Word F.toPrimeOrderGroupFamily d blind evaluatedWord)
  else
    none

/-- `wordUnblind` aborts with `none` if and only if `evaluatedWord` fails `F.isElem` or
`blind % F.order d = 0`. -/
@[simp, scoped grind =]
theorem wordUnblind_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (blind : ℕ)
    (evaluatedWord : List Bool) :
    wordUnblind F d blind evaluatedWord = none ↔
      F.isElem (d, evaluatedWord) = false ∨ blind % F.order d = 0 := by
  unfold wordUnblind
  cases F.isElem (d, evaluatedWord) <;> by_cases hb : blind % F.order d = 0 <;> simp [hb]

/-- On a canonically encoded element `F.encode d y`, `wordUnblind` returns `none` when
`(blind : ZMod (F.order d)) = 0` and otherwise encodes `(blind : ZMod (F.order d))⁻¹ • y`. -/
@[simp, scoped grind =]
theorem wordUnblind_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (blind : ℕ)
    (y : F.Carrier d) :
    wordUnblind F d blind (F.encode d y) =
      if (blind : ZMod (F.order d)) = 0 then none
      else some (F.encode d ((blind : ZMod (F.order d))⁻¹ • y)) := by
  have hmod := mod_order_eq_zero_iff F.toPrimeOrderGroupFamily d blind
  by_cases hb : (blind : ZMod (F.order d)) = 0
  · simp [wordUnblind, hmod.mpr hb, hb]
  · have hmodne : blind % F.order d ≠ 0 := mt hmod.mp hb
    simp only [wordUnblind, F.isElem_encode, Bool.true_and, hmodne, ne_eq, not_false_eq_true,
      decide_true, ↓reduceIte, hb, oprfUnblind1Word_encode hb, Units.smul_def,
      Units.val_inv_eq_inv_val, coe_expToUnit_of_ne_zero hb]

/-- `wordUnblind` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordUnblind {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {blind : γ → ℕ}
    {evaluatedWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hblind : ComputableInPolyTime blind encIn encNat)
    (heval : ComputableInPolyTime evaluatedWord encIn encBits) :
    ComputableInPolyTime (fun a => wordUnblind F (d a) (blind a) (evaluatedWord a))
      encIn (encOption encBits) := by
  polytime [wordUnblind]

/-- Every supported outcome of `wordBlind F n d (F.encode d h)` on a nonzero element `h ≠ 0` is
`some ⟨r, F.encode d ((r : ZMod (F.order d)) • h)⟩` for a nonzero scalar `r` (`1 ≤ r < F.order d`,
`(r : ZMod (F.order d)) ≠ 0`). -/
theorem exists_of_mem_support_wordBlind {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {h : F.Carrier d} (hh : h ≠ 0) {opt : Option OPRF1BlindState}
    (hopt : opt ∈ (ProbComp.eval (wordBlind F n d (F.encode d h))).support) :
    ∃ r : ℕ, 1 ≤ r ∧ r < F.order d ∧ (r : ZMod (F.order d)) ≠ 0 ∧
      opt = some ⟨r, F.encode d ((r : ZMod (F.order d)) • h)⟩ := by
  have hnz : wordCheckNonzero F d (F.encode d h) = true := by simp [hh]
  simp only [wordBlind, hnz, ↓reduceIte, oprfBlind1Word, ProbComp.eval_map,
    PMF.mem_support_map_iff] at hopt
  rcases hopt with ⟨_, ⟨ρ, hρsup, rfl⟩, rfl⟩
  obtain ⟨h1, hlt⟩ := F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp n d hρsup
  exact ⟨ρ, h1, hlt, F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n d hρsup,
    by simp [F.smul_encode]⟩

/-- **End-to-end word-level correctness of RFC 9497 `OPRF`/`VOPRF` blinding, blind evaluation, and
unblinding**: for any nonzero server key `(sk : ZMod (F.order d)) ≠ 0` and any nonzero hashed
element `h ≠ 0`, every supported outcome of `wordBlind F n d (F.encode d h)` succeeds through
`wordBlindEvaluate` and `wordUnblind` to recover `F.encode d ((sk : ZMod (F.order d)) • h)`. -/
theorem wordUnblind_wordBlindEvaluate_wordBlind (F : DecodablePrimeOrderGroupFamily)
    {n : ℕ} {d : F.Desc} {sk : ℕ} (hsk : (sk : ZMod (F.order d)) ≠ 0)
    {h : F.Carrier d} (hh : h ≠ 0)
    {opt : Option OPRF1BlindState}
    (hopt : opt ∈ (ProbComp.eval (wordBlind F n d (F.encode d h))).support) :
    (do
      let st ← opt
      let evalWord ← wordBlindEvaluate F d sk st.requestWord
      wordUnblind F d st.blindExp evalWord) =
      some (F.encode d ((sk : ZMod (F.order d)) • h)) := by
  obtain ⟨ρ, -, -, hρne, rfl⟩ := exists_of_mem_support_wordBlind hh hopt
  have hρh : (ρ : ZMod (F.order d)) • h ≠ 0 := smul_ne_zero hρne hh
  simp only [Option.bind_eq_bind, Option.bind_some, wordBlindEvaluate_encode, hsk, hρh,
    or_self, ↓reduceIte, wordUnblind_encode, ite_eq_right hρne, smul_smul]
  congr 2
  rw [mul_comm (ρ : ZMod (F.order d))⁻¹, mul_assoc, mul_inv_cancel₀ hρne, mul_one]

/-! ### POPRF tweaked key, tweaked public key, and blind evaluation -/

/-- Word-level RFC 9497 `POPRF` (`mode = 0x02`) tweaked secret key `(sk + h3) % F.order d`
(IRTF RFC 9497, Sections 3.1 and 3.3.3). -/
@[expose] def wordPoprfTweakedKey (F : PrimeOrderGroupFamily) (d : F.Desc) (sk h3 : ℕ) : ℕ :=
  (sk + h3) % F.order d

/-- `wordPoprfTweakedKey` is always strictly less than `F.order d`. -/
theorem wordPoprfTweakedKey_lt (F : PrimeOrderGroupFamily) (d : F.Desc) (sk h3 : ℕ) :
    wordPoprfTweakedKey F d sk h3 < F.order d :=
  Nat.mod_lt _ (F.prime_order d).pos

/-- Casting `wordPoprfTweakedKey` into `ZMod (F.order d)` yields `(sk : ZMod q) + h3`. -/
@[simp, scoped grind =]
theorem wordPoprfTweakedKey_cast (F : PrimeOrderGroupFamily) (d : F.Desc) (sk h3 : ℕ) :
    ((wordPoprfTweakedKey F d sk h3 : ℕ) : ZMod (F.order d)) =
      (sk : ZMod (F.order d)) + (h3 : ZMod (F.order d)) := by
  simp only [wordPoprfTweakedKey, ZMod.natCast_mod, Nat.cast_add]

/-- `wordPoprfTweakedKey` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordPoprfTweakedKey {F : PrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {sk h3 : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encNat)
    (hh3 : ComputableInPolyTime h3 encIn encNat) :
    ComputableInPolyTime (fun a => wordPoprfTweakedKey F (d a) (sk a) (h3 a)) encIn encNat := by
  polytime [wordPoprfTweakedKey]

/-- Word-level RFC 9497 `POPRF` (`mode = 0x02`) tweaked public key `pkWord + h3 • g`
(IRTF RFC 9497, Sections 3.1 and 3.3.3). -/
@[expose] def wordPoprfTweakedPK (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (h3 : ℕ) : List Bool :=
  F.add (d, pkWord, F.smul (d, h3, F.encode d (F.generator d)))

/-- On an encoded public key `F.encode d pk`, `wordPoprfTweakedPK` encodes
`pk + (h3 : ZMod (F.order d)) • F.generator d`. -/
@[simp, scoped grind =]
theorem wordPoprfTweakedPK_encode (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pk : F.Carrier d) (h3 : ℕ) :
    wordPoprfTweakedPK F d (F.encode d pk) h3 =
      F.encode d (pk + (h3 : ZMod (F.order d)) • F.generator d) := by
  simp only [wordPoprfTweakedPK, F.smul_encode, F.add_encode]

/-- On an honest public key `pk = sk • g`, `wordPoprfTweakedPK` matches the tweaked secret key
`wordPoprfTweakedKey F d sk h3 • g`. -/
theorem wordPoprfTweakedPK_smul_generator (F : PrimeOrderGroupFamily) (d : F.Desc)
    (sk h3 : ℕ) :
    wordPoprfTweakedPK F d (F.encode d ((sk : ZMod (F.order d)) • F.generator d)) h3 =
      F.encode d (((wordPoprfTweakedKey F d sk h3 : ℕ) : ZMod (F.order d)) • F.generator d) := by
  rw [wordPoprfTweakedPK_encode, wordPoprfTweakedKey_cast, add_smul]

/-- For an honest public key `pk = sk • g`, `wordCheckNonzero` accepts `wordPoprfTweakedPK` if and
only if the server's `wordPoprfTweakedKey` is nonzero. -/
theorem wordCheckNonzero_wordPoprfTweakedPK_smul_generator (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (sk h3 : ℕ) :
    wordCheckNonzero F d
        (wordPoprfTweakedPK F.toPrimeOrderGroupFamily d
          (F.encode d ((sk : ZMod (F.order d)) • F.generator d)) h3) =
      decide (wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3 ≠ 0) := by
  rw [wordPoprfTweakedPK_smul_generator, wordCheckNonzero_encode]
  have hlt := wordPoprfTweakedKey_lt F.toPrimeOrderGroupFamily d sk h3
  have hiff :
      ((wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3 : ℕ) : ZMod (F.order d)) •
          F.generator d ≠ 0 ↔
        wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3 ≠ 0 := by
    rw [ne_eq, ne_eq, smul_eq_zero, or_iff_left (F.generator_ne_zero d),
      ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hlt]
  simp only [hiff]

/-- `wordPoprfTweakedPK` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordPoprfTweakedPK {F : PrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {pkWord : γ → List Bool} {h3 : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pkWord encIn encBits)
    (hh3 : ComputableInPolyTime h3 encIn encNat) :
    ComputableInPolyTime (fun a => wordPoprfTweakedPK F (d a) (pkWord a) (h3 a)) encIn encBits := by
  polytime [wordPoprfTweakedPK]

/-- Word-level RFC 9497 `POPRF.BlindEvaluate` (`mode = 0x02`; IRTF RFC 9497, Sections 2.1, 3.1,
3.2, and 3.3.3): compute `tk = (sk + h3) % F.order d`, return `none` on zero server key
(`sk % F.order d = 0`), zero tweak (`tk = 0`), or invalid/identity `blindedWord`, and otherwise
return `some (tk⁻¹ • blindedWord)`. -/
@[expose] def wordPoprfBlindEvaluate (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk h3 : ℕ) (blindedWord : List Bool) : Option (List Bool) :=
  let tk := wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3
  if decide (sk % F.order d ≠ 0) && decide (tk ≠ 0) && wordCheckNonzero F d blindedWord then
    some (F.smul (d, invExpNat F.toPrimeOrderGroupFamily d tk, blindedWord))
  else
    none

/-- `wordPoprfBlindEvaluate` returns `none` if and only if the server key is zero modulo
`F.order d`, the tweaked key is zero, or `blindedWord` fails `wordCheckNonzero`. -/
@[simp, scoped grind =]
theorem wordPoprfBlindEvaluate_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk h3 : ℕ) (blindedWord : List Bool) :
    wordPoprfBlindEvaluate F d sk h3 blindedWord = none ↔
      sk % F.order d = 0 ∨ wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3 = 0 ∨
        wordCheckNonzero F d blindedWord = false := by
  unfold wordPoprfBlindEvaluate
  by_cases hsk : sk % F.order d = 0 <;>
    by_cases htk : wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3 = 0 <;>
    cases wordCheckNonzero F d blindedWord <;>
    simp [hsk, htk]

/-- On a canonically encoded element `F.encode d x`, `wordPoprfBlindEvaluate` returns `none` when
`(sk : ZMod q) = 0`, `(sk : ZMod q) + h3 = 0`, or `x = 0`, and otherwise encodes
`((sk : ZMod q) + h3)⁻¹ • x`. -/
@[simp, scoped grind =]
theorem wordPoprfBlindEvaluate_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk h3 : ℕ) (x : F.Carrier d) :
    wordPoprfBlindEvaluate F d sk h3 (F.encode d x) =
      if (sk : ZMod (F.order d)) = 0 ∨ (sk : ZMod (F.order d)) + (h3 : ZMod (F.order d)) = 0 ∨
          x = 0 then none
      else some (F.encode d (((sk : ZMod (F.order d)) + (h3 : ZMod (F.order d)))⁻¹ • x)) := by
  have htk_iff :
      wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3 = 0 ↔
        (sk : ZMod (F.order d)) + (h3 : ZMod (F.order d)) = 0 := by
    rw [wordPoprfTweakedKey, mod_order_eq_zero_iff, Nat.cast_add]
  by_cases hsk : (sk : ZMod (F.order d)) = 0
  · simp [wordPoprfBlindEvaluate, (mod_order_eq_zero_iff F.toPrimeOrderGroupFamily d sk).mpr hsk,
      hsk]
  · have hsk_nat : sk % F.order d ≠ 0 :=
      mt (mod_order_eq_zero_iff F.toPrimeOrderGroupFamily d sk).mp hsk
    by_cases htk : (sk : ZMod (F.order d)) + (h3 : ZMod (F.order d)) = 0
    · simp [wordPoprfBlindEvaluate, htk_iff.mpr htk, htk]
    · have htk_nat : wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3 ≠ 0 :=
        mt htk_iff.mp htk
      have htk_cast :
          ((wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3 : ℕ) : ZMod (F.order d)) ≠ 0 := by
        rwa [wordPoprfTweakedKey_cast]
      by_cases hx : x = 0
      · simp [wordPoprfBlindEvaluate, hx]
      · simp only [wordPoprfBlindEvaluate, hsk_nat, htk_nat, ne_eq, not_false_eq_true, decide_true,
          wordCheckNonzero_encode, hx, Bool.and_self, ↓reduceIte, F.smul_encode,
          natCast_invExpNat htk_cast, wordPoprfTweakedKey_cast, hsk, htk, or_self]

/-- `wordPoprfBlindEvaluate` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordPoprfBlindEvaluate {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {sk h3 : γ → ℕ}
    {blindedWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encNat)
    (hh3 : ComputableInPolyTime h3 encIn encNat)
    (hb : ComputableInPolyTime blindedWord encIn encBits) :
    ComputableInPolyTime
      (fun a => wordPoprfBlindEvaluate F (d a) (sk a) (h3 a) (blindedWord a))
      encIn (encOption encBits) := by
  polytime [wordPoprfBlindEvaluate]

/-- **End-to-end word-level correctness of RFC 9497 `POPRF` (`mode = 0x02`) blinding, tweaked
evaluation, and unblinding**: whenever `(sk : ZMod q) ≠ 0`, `(sk : ZMod q) + h3 ≠ 0`, and
`h ≠ 0`, every supported outcome of `wordBlind F n d (F.encode d h)` succeeds through
`wordPoprfBlindEvaluate` and `wordUnblind` to recover `F.encode d (((sk : ZMod q) + h3)⁻¹ • h)`. -/
theorem wordUnblind_wordPoprfBlindEvaluate_wordBlind (F : DecodablePrimeOrderGroupFamily)
    {n : ℕ} {d : F.Desc} {sk h3 : ℕ}
    (hsk : (sk : ZMod (F.order d)) ≠ 0)
    (htk : (sk : ZMod (F.order d)) + (h3 : ZMod (F.order d)) ≠ 0)
    {h : F.Carrier d} (hh : h ≠ 0)
    {opt : Option OPRF1BlindState}
    (hopt : opt ∈ (ProbComp.eval (wordBlind F n d (F.encode d h))).support) :
    (do
      let st ← opt
      let evalWord ← wordPoprfBlindEvaluate F d sk h3 st.requestWord
      wordUnblind F d st.blindExp evalWord) =
      some (F.encode d (((sk : ZMod (F.order d)) + (h3 : ZMod (F.order d)))⁻¹ • h)) := by
  obtain ⟨ρ, -, -, hρne, rfl⟩ := exists_of_mem_support_wordBlind hh hopt
  have hρh : (ρ : ZMod (F.order d)) • h ≠ 0 := smul_ne_zero hρne hh
  simp only [Option.bind_eq_bind, Option.bind_some, wordPoprfBlindEvaluate_encode,
    hsk, htk, hρh, or_self, ↓reduceIte, wordUnblind_encode, ite_eq_right hρne, smul_smul]
  congr 2
  rw [mul_comm (ρ : ZMod (F.order d))⁻¹, mul_assoc, mul_inv_cancel₀ hρne, mul_one]

/-! ### Batched Chaum–Pedersen DLEQ word records and operations -/

/-- Encoded composite group elements `(M, Z) = (∑ d_i • C_i, ∑ d_i • D_i)` for RFC 9497's batched
Chaum–Pedersen DLEQ proof. -/
@[ext] structure WordCompositePair where
  /-- Encoded composite base element `M = ∑ d_i • C_i`. -/
  compositeBase : List Bool
  /-- Encoded composite evaluated element `Z = ∑ d_i • D_i`. -/
  compositeEval : List Bool
  deriving DecidableEq

/-- Encoding of `WordCompositePair`: framed `compositeBase` followed by `compositeEval`
(`encWordCompositePair_apply`). -/
enc_structure encWordCompositePair : WordCompositePair where
  compositeBase : encBits, compositeEval : encBits

/-- Encoded commitment pair `(t2, t3) = (r • g, r • M)` in RFC 9497's batched Chaum–Pedersen DLEQ
proof. -/
@[ext] structure WordDleqCommitment where
  /-- Encoded generator commitment `t2 = r • g`. -/
  t2 : List Bool
  /-- Encoded composite commitment `t3 = r • M`. -/
  t3 : List Bool
  deriving DecidableEq

/-- Encoding of `WordDleqCommitment`: framed `t2` followed by `t3`
(`encWordDleqCommitment_apply`). -/
enc_structure encWordDleqCommitment : WordDleqCommitment where
  t2 : encBits, t3 : encBits

/-- Prover commitment state for RFC 9497's batched Chaum–Pedersen DLEQ protocol: the nonce scalar
and encoded commitment pair `(r • g, r • M)`. -/
@[ext] structure WordDleqCommitState where
  /-- Commitment nonce scalar `r < F.order d`. -/
  nonce : ℕ
  /-- Encoded commitment pair `(r • g, r • M)`. -/
  commitment : WordDleqCommitment
  deriving DecidableEq

/-- Encoding of `WordDleqCommitState`: framed binary `nonce` followed by `encWordDleqCommitment`
(`encWordDleqCommitState_apply`). -/
enc_structure encWordDleqCommitState : WordDleqCommitState where
  nonce : encNat, commitment : encWordDleqCommitment

/-- Simulated transcript `(commitment, response)` produced by `wordDleqSimulate` for a given
challenge `c`. -/
@[ext] structure WordDleqSimTranscript where
  /-- Reconstructed commitment pair `(s • g + c • pk, s • M + c • Z)`. -/
  commitment : WordDleqCommitment
  /-- Simulated response scalar `s < F.order d`. -/
  response : ℕ
  deriving DecidableEq

/-- Encoding of `WordDleqSimTranscript`: framed `encWordDleqCommitment` followed by binary
`response` (`encWordDleqSimTranscript_apply`). -/
enc_structure encWordDleqSimTranscript : WordDleqSimTranscript where
  commitment : encWordDleqCommitment, response : encNat

/-- Word-level RFC 9497 `ComputeComposites`: given composite weights `coeffs`, base element words
`cs`, and evaluated element words `ds`, verify that all three lists have equal length and that
every word in `cs` and `ds` passes `F.isElem`, returning `some ⟨∑ d_i • C_i, ∑ d_i • D_i⟩` via
`PrimeOrderGroupFamily.groupMsmWord`, or `none` on length mismatch or invalid group words
(IRTF RFC 9497, Sections 2.2.1-2.2.2). -/
@[expose] def wordComputeComposites (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (coeffs : List ℕ) (cs ds : List (List Bool)) : Option WordCompositePair :=
  if decide (coeffs.length = cs.length ∧ cs.length = ds.length) &&
      cs.all (fun w => F.isElem (d, w)) && ds.all (fun w => F.isElem (d, w)) then
    some ⟨F.toPrimeOrderGroupFamily.groupMsmWord d coeffs cs,
          F.toPrimeOrderGroupFamily.groupMsmWord d coeffs ds⟩
  else
    none

/-- `wordComputeComposites` returns `none` if and only if the list lengths do not match or some
word in `cs` or `ds` fails `F.isElem`. -/
@[simp, scoped grind =]
theorem wordComputeComposites_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (coeffs : List ℕ) (cs ds : List (List Bool)) :
    wordComputeComposites F d coeffs cs ds = none ↔
      ¬ (coeffs.length = cs.length ∧ cs.length = ds.length) ∨
        (∃ w ∈ cs, F.isElem (d, w) = false) ∨
        (∃ w ∈ ds, F.isElem (d, w) = false) := by
  unfold wordComputeComposites
  by_cases hlen : coeffs.length = cs.length ∧ cs.length = ds.length <;>
    cases hcs : cs.all (fun w => F.isElem (d, w)) <;>
    cases hds : ds.all (fun w => F.isElem (d, w)) <;>
    simp_all [List.all_eq_true, List.all_eq_false]

/-- On equal-length vectors of weights `coeffs : Fin k → ℕ` and canonically encoded elements
`cs, ds : Fin k → F.Carrier d`, `wordComputeComposites` computes the exact encoded linear
combinations `(∑ i, coeffs i • cs i, ∑ i, coeffs i • ds i)`. -/
theorem wordComputeComposites_ofFn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {k : ℕ}
    (coeffs : Fin k → ℕ) (cs ds : Fin k → F.Carrier d) :
    wordComputeComposites F d (List.ofFn coeffs)
        (List.ofFn fun i => F.encode d (cs i))
        (List.ofFn fun i => F.encode d (ds i)) =
      some ⟨F.encode d (∑ i : Fin k, (coeffs i : ZMod (F.order d)) • cs i),
            F.encode d (∑ i : Fin k, (coeffs i : ZMod (F.order d)) • ds i)⟩ := by
  have hall (f : Fin k → F.Carrier d) :
      (List.ofFn fun i => F.encode d (f i)).all (fun w => F.isElem (d, w)) = true := by
    rw [List.all_eq_true]
    intro w hw
    rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
    exact F.isElem_encode d (f i)
  have hmsm (f : Fin k → F.Carrier d) :
      F.toPrimeOrderGroupFamily.groupMsmWord d (List.ofFn coeffs)
          (List.ofFn fun i => F.encode d (f i)) =
        F.encode d (∑ i : Fin k, (coeffs i : ZMod (F.order d)) • f i) := by
    rw [F.toPrimeOrderGroupFamily.groupMsmWord_ofFn_nat]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  simp only [wordComputeComposites, List.length_ofFn, and_self, decide_true, hall cs, hall ds,
    Bool.and_self, ↓reduceIte, hmsm cs, hmsm ds]

/-- Replace every non-group word in `ws` with `F.encode d 0` so `groupMsmWord` runs with an
unconditional polynomial word-length bound before gating on `ws.all (F.isElem (d, ·))`. -/
private def sanitizeGroupWords (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ws : List (List Bool)) : List (List Bool) :=
  ws.map fun w => if F.isElem (d, w) then w else F.encode d 0

private theorem sanitizeGroupWords_eq_of_all {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {ws : List (List Bool)} (hall : ws.all (fun w => F.isElem (d, w)) = true) :
    sanitizeGroupWords F d ws = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [sanitizeGroupWords, List.map_cons, hall.1, ↓reduceIte]
    exact congrArg (List.cons w) (ih hall.2)

private theorem mem_range_of_mem_sanitizeGroupWords {F : DecodablePrimeOrderGroupFamily}
    {d : F.Desc} {ws : List (List Bool)} {e : List Bool}
    (he : e ∈ sanitizeGroupWords F d ws) : e ∈ Set.range (F.encode d) := by
  rcases List.mem_map.mp he with ⟨w, _, rfl⟩
  by_cases h : F.isElem (d, w) = true
  · rw [ite_eq_left h]
    exact (F.isElem_eq_true_iff d w).mp h
  · rw [ite_eq_right h]
    exact ⟨0, rfl⟩

private theorem computableInPolyTime_sanitizeGroupWords {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {ws : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun a => sanitizeGroupWords F (d a) (ws a)) encIn (encList encBits) := by
  have hstep : ComputableInPolyTime
      (fun p : F.Desc × List Bool => if F.isElem (p.1, p.2) then p.2 else F.encode p.1 0)
      (encProd F.encDesc encBits) encBits := by
    have hzero : ComputableInPolyTime
        (fun p : F.Desc × List Bool => F.encode p.1 0)
        (encProd F.encDesc encBits) encBits :=
      PrimeOrderGroupFamily.computableInPolyTime_encode_zero (by polytime)
    exact (F.computableInPolyTime_isElem.ite (ComputableInPolyTime.snd F.encDesc encBits)
      hzero).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWith hstep hd hws

private theorem computableInPolyTime_all_isElem_and_sanitizedMsm
    {F : DecodablePrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {coeffs : γ → List ℕ} {ws : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hcoeffs : ComputableInPolyTime coeffs encIn (encList encNat))
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun a => (ws a).all fun w => F.isElem (d a, w)) encIn encBool ∧
    ComputableInPolyTime
      (fun a => F.toPrimeOrderGroupFamily.groupMsmWord (d a) (coeffs a)
        (sanitizeGroupWords F (d a) (ws a))) encIn encBits :=
  ⟨ComputableInPolyTime.allWith F.computableInPolyTime_isElem hd hws,
   F.toPrimeOrderGroupFamily.computableInPolyTime_groupMsmWord_on hd hcoeffs
     (computableInPolyTime_sanitizeGroupWords hd hws)
     (fun _ _ he => mem_range_of_mem_sanitizeGroupWords he)⟩

/-- `wordComputeComposites` is unconditionally computable in polynomial time on all candidate
input lists (including malformed group words). -/
@[fun_prop]
theorem computableInPolyTime_wordComputeComposites {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc}
    {coeffs : γ → List ℕ} {cs ds : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hcoeffs : ComputableInPolyTime coeffs encIn (encList encNat))
    (hcs : ComputableInPolyTime cs encIn (encList encBits))
    (hds : ComputableInPolyTime ds encIn (encList encBits)) :
    ComputableInPolyTime
      (fun a => wordComputeComposites F (d a) (coeffs a) (cs a) (ds a))
      encIn (encOption encWordCompositePair) := by
  have ⟨_, _⟩ := computableInPolyTime_all_isElem_and_sanitizedMsm hd hcoeffs hcs
  have ⟨_, _⟩ := computableInPolyTime_all_isElem_and_sanitizedMsm hd hcoeffs hds
  have hsan : ComputableInPolyTime
      (fun a =>
        if decide ((coeffs a).length = (cs a).length ∧ (cs a).length = (ds a).length) &&
            (cs a).all (fun w => F.isElem (d a, w)) &&
            (ds a).all (fun w => F.isElem (d a, w)) then
          some (WordCompositePair.mk
            (F.toPrimeOrderGroupFamily.groupMsmWord (d a) (coeffs a)
              (sanitizeGroupWords F (d a) (cs a)))
            (F.toPrimeOrderGroupFamily.groupMsmWord (d a) (coeffs a)
              (sanitizeGroupWords F (d a) (ds a))))
        else none)
      encIn (encOption encWordCompositePair) := by polytime
  exact hsan.of_enc_eq fun a => by
    unfold wordComputeComposites
    by_cases h1 : (coeffs a).length = (cs a).length <;>
      by_cases h2 : (cs a).length = (ds a).length <;>
      cases hc : (cs a).all (fun w => F.isElem (d a, w)) <;>
      cases hds' : (ds a).all (fun w => F.isElem (d a, w)) <;>
      simp [h1, h2, hc, hds', sanitizeGroupWords_eq_of_all]

/-- Fair-coin word-level commitment step for RFC 9497's batched Chaum–Pedersen DLEQ prover
(IRTF RFC 9497, Section 2.2.1): validate
`F.isElem (d, compositeBase)` (returning `pure none` on invalid words), draw a fair-coin nonce
`r ← F.sampleExp n d` (within statistical distance `1 / 2 ^ n` of uniform on `ZMod (F.order d)`),
and return `some ⟨r, ⟨r • g, r • compositeBase⟩⟩`.

Note: `sampleExp n d` allows the residue `0` (matching
`PrimeOrderGroupFamily.chaumPedersenCommit` and yielding exact pushforward compatibility for the
`2 / 2 ^ n` statistical special-HVZK bound), whereas RFC 9497's `RandomScalar` is described as
nonzero (IRTF RFC 9497, Section 2.1). -/
@[expose] noncomputable def wordDleqCommit (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (compositeBase : List Bool) : ProbComp (Option WordDleqCommitState) :=
  if F.isElem (d, compositeBase) then
    (fun r => some ⟨r, ⟨F.smul (d, r, F.encode d (F.generator d)),
      F.smul (d, r, compositeBase)⟩⟩) <$> F.toPrimeOrderGroupFamily.sampleExp n d
  else
    pure none

/-- On any invalid word (`F.isElem (d, compositeBase) = false`), `wordDleqCommit` aborts with
`pure none`. -/
@[simp, scoped grind =]
theorem wordDleqCommit_of_isElem_false {F : DecodablePrimeOrderGroupFamily} (n : ℕ) {d : F.Desc}
    {compositeBase : List Bool} (h : F.isElem (d, compositeBase) = false) :
    wordDleqCommit F n d compositeBase = pure none := by
  simp only [wordDleqCommit, h, Bool.false_eq_true, ↓reduceIte]

/-- On a canonically encoded composite base `F.encode d M`, `wordDleqCommit` is the pushforward of
`PrimeOrderGroupFamily.chaumPedersenCommit` on `(M, pk, Z)` through `WordDleqCommitState`
encoding (with `r.val < F.order d` as the canonical natural nonce). -/
theorem eval_wordDleqCommit_eq_chaumPedersenCommit
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (β : ZMod (F.order d)) (M pk Z : F.Carrier d) :
    ProbComp.eval (wordDleqCommit F n d (F.encode d M)) =
      (ProbComp.eval (F.toPrimeOrderGroupFamily.chaumPedersenCommit (n, d) β (M, pk, Z))).map
        fun ((t2, t3), r) => some ⟨r.val, ⟨F.encode d t2, F.encode d t3⟩⟩ := by
  simp only [wordDleqCommit, F.isElem_encode, ↓reduceIte,
    PrimeOrderGroupFamily.chaumPedersenCommit, PrimeOrderGroupFamily.linearProbCommit,
    ProbComp.eval_map, PMF.map_comp, Function.comp_def, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.toSpanSingleton_apply, F.smul_encode]
  refine PMF.map_congr_on_support _ _ _ fun r hr => ?_
  rw [ZMod.val_natCast_of_lt (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hr)]

/-- `wordDleqCommit` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_wordDleqCommit {F : DecodablePrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc} {compositeBase : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hm : ComputableInPolyTime compositeBase encIn encBits) :
    IsPPTOn encIn (encOption encWordDleqCommitState)
      (fun a => wordDleqCommit F (n a) (d a) (compositeBase a)) := by
  ppt [wordDleqCommit]

/-- Word-level RFC 9497 DLEQ response `s = (r - c * sk) mod F.order d` in RFC 9497's subtraction
sign convention (IRTF RFC 9497, Section 2.2.1),
computed via `PrimeOrderGroupFamily.subModNat`. -/
@[expose] def wordDleqRespond (F : PrimeOrderGroupFamily) (d : F.Desc) (sk r c : ℕ) : ℕ :=
  PrimeOrderGroupFamily.subModNat (F.order d) r (c * sk)

/-- `wordDleqRespond` is always strictly less than `F.order d`. -/
theorem wordDleqRespond_lt (F : PrimeOrderGroupFamily) (d : F.Desc) (sk r c : ℕ) :
    wordDleqRespond F d sk r c < F.order d :=
  Nat.mod_lt _ (F.prime_order d).pos

/-- Casting `wordDleqRespond` into `ZMod (F.order d)` yields `(r : ZMod q) - c * sk`. -/
@[simp, scoped grind =]
theorem wordDleqRespond_cast (F : PrimeOrderGroupFamily) (d : F.Desc) (sk r c : ℕ) :
    ((wordDleqRespond F d sk r c : ℕ) : ZMod (F.order d)) =
      (r : ZMod (F.order d)) - (c : ZMod (F.order d)) * (sk : ZMod (F.order d)) := by
  rw [wordDleqRespond, PrimeOrderGroupFamily.subModNat, ZMod.natCast_add_sub_mod_eq_sub,
    ZMod.natCast_mod, Nat.cast_mul]

/-- `wordDleqRespond` computes the canonical natural representative `< F.order d` of the response
of `PrimeOrderGroupFamily.chaumPedersenProbFamily` at the negated challenge `-c` (connecting RFC
9497's subtraction sign `r - c * sk` to Boneh–Shoup's addition sign `r + (-c) * sk`). -/
theorem wordDleqRespond_eq_chaumPedersen_respond_val
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (M pk Z : F.Carrier d) (sk r c : ℕ) :
    wordDleqRespond F d sk r c =
      ((F.chaumPedersenProbFamily (n, d)).respond (sk : ZMod (F.order d)) (M, pk, Z)
        (r : ZMod (F.order d)) (-(c : ZMod (F.order d)))).val := by
  have hcast : ((wordDleqRespond F d sk r c : ℕ) : ZMod (F.order d)) =
      (F.chaumPedersenProbFamily (n, d)).respond (sk : ZMod (F.order d)) (M, pk, Z)
        (r : ZMod (F.order d)) (-(c : ZMod (F.order d))) := by
    simp only [wordDleqRespond_cast, PrimeOrderGroupFamily.chaumPedersenProbFamily,
      PrimeOrderGroupFamily.linearProbFamily, Function.Embedding.refl_apply, smul_eq_mul,
      neg_mul, sub_eq_add_neg]
  rw [← hcast, ZMod.val_natCast_of_lt (wordDleqRespond_lt F d sk r c)]

/-- In binary encoding, `wordDleqRespond` agrees with `PrimeOrderGroupFamily.schnorrRespondBits`
at the negated challenge `-c`. -/
theorem encNat_wordDleqRespond_eq_schnorrRespondBits
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (sk r c : ℕ) :
    encNat (wordDleqRespond F d sk r c) =
      F.schnorrRespondBits (d, F.encScalar d (sk : ZMod (F.order d)),
        F.encScalar d (r : ZMod (F.order d)),
        F.chaumPedersenEncoding.challenge (n, d) (-(c : ZMod (F.order d)))) := by
  rw [F.schnorrRespondBits_chaumPedersen (n, d) (sk : ZMod (F.order d)) (0, 0, 0)
    (r : ZMod (F.order d)) (-(c : ZMod (F.order d))),
    wordDleqRespond_eq_chaumPedersen_respond_val F n d 0 0 0 sk r c]
  rfl

/-- `wordDleqRespond` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordDleqRespond {F : PrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {sk r c : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun a => wordDleqRespond F (d a) (sk a) (r a) (c a)) encIn encNat := by
  polytime [wordDleqRespond]

/-- Reconstruct the RFC 9497 DLEQ commitment pair `(s • g + c • pk, s • M + c • Z)` on valid
canonical group words, returning `none` if `pkWord`, `comp.compositeBase`, or `comp.compositeEval`
fails `F.isElem` (IRTF RFC 9497, Section 2.2.2). -/
@[expose] def wordDleqReconstruct (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (comp : WordCompositePair) (c s : ℕ) : Option WordDleqCommitment :=
  if F.isElem (d, pkWord) && F.isElem (d, comp.compositeBase) &&
      F.isElem (d, comp.compositeEval) then
    some ⟨F.add (d, F.smul (d, s, F.encode d (F.generator d)), F.smul (d, c, pkWord)),
          F.add (d, F.smul (d, s, comp.compositeBase), F.smul (d, c, comp.compositeEval))⟩
  else
    none

/-- `wordDleqReconstruct` returns `none` if and only if `pkWord`, `comp.compositeBase`, or
`comp.compositeEval` fails `F.isElem`. -/
@[simp, scoped grind =]
theorem wordDleqReconstruct_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (comp : WordCompositePair) (c s : ℕ) :
    wordDleqReconstruct F d pkWord comp c s = none ↔
      F.isElem (d, pkWord) = false ∨ F.isElem (d, comp.compositeBase) = false ∨
        F.isElem (d, comp.compositeEval) = false := by
  unfold wordDleqReconstruct
  cases F.isElem (d, pkWord) <;> cases F.isElem (d, comp.compositeBase) <;>
    cases F.isElem (d, comp.compositeEval) <;> simp

/-- On canonically encoded `(pk, M, Z)`, `wordDleqReconstruct` produces
`some ⟨F.encode d (s • g + c • pk), F.encode d (s • M + c • Z)⟩`. -/
@[simp, scoped grind =]
theorem wordDleqReconstruct_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk M Z : F.Carrier d) (c s : ℕ) :
    wordDleqReconstruct F d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩ c s =
      some ⟨F.encode d ((s : ZMod (F.order d)) • F.generator d + (c : ZMod (F.order d)) • pk),
            F.encode d ((s : ZMod (F.order d)) • M + (c : ZMod (F.order d)) • Z)⟩ := by
  simp only [wordDleqReconstruct, F.isElem_encode, Bool.and_self, ↓reduceIte, F.smul_encode,
    F.add_encode]

/-- `wordDleqReconstruct` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordDleqReconstruct {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {pkWord : γ → List Bool}
    {comp : γ → WordCompositePair} {c s : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pkWord encIn encBits)
    (hcomp : ComputableInPolyTime comp encIn encWordCompositePair)
    (hc : ComputableInPolyTime c encIn encNat)
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime
      (fun a => wordDleqReconstruct F (d a) (pkWord a) (comp a) (c a) (s a))
      encIn (encOption encWordDleqCommitment) := by
  polytime [wordDleqReconstruct]

/-- Word-level verification of an RFC 9497 batched Chaum–Pedersen DLEQ transcript `(comm, c, s)`
against public key `pkWord` and composite pair `comp = ⟨M, Z⟩` (IRTF RFC 9497, Section 2.2.2):
checks that `pkWord`, `M`, `Z` pass `F.isElem` and that the
reconstructed commitment `(s • g + c • pk, s • M + c • Z)` equals `comm` (which automatically
forces `comm.t2` and `comm.t3` to be canonical group encodings).

Note: `wordDleqVerify` compares the reconstructed commitment directly against a supplied commitment
pair `comm` (interactive Sigma-protocol verification), whereas RFC 9497's non-interactive
Fiat–Shamir verifier recomputes the challenge scalar `c` by hashing the reconstructed commitment
pair (IRTF RFC 9497, Section 2.2.2). -/
@[expose] def wordDleqVerify (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (comp : WordCompositePair) (comm : WordDleqCommitment)
    (c s : ℕ) : Bool :=
  match wordDleqReconstruct F d pkWord comp c s with
  | none => false
  | some recComm => decide (recComm.t2 = comm.t2 ∧ recComm.t3 = comm.t3)

/-- On canonically encoded `(pk, M, Z, t2, t3)`, `wordDleqVerify` decides the exact algebraic
Chaum–Pedersen equations `s • g + c • pk = t2 ∧ s • M + c • Z = t3`. -/
@[simp, scoped grind =]
theorem wordDleqVerify_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk M Z t2 t3 : F.Carrier d) (c s : ℕ) :
    wordDleqVerify F d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
        ⟨F.encode d t2, F.encode d t3⟩ c s =
      decide ((s : ZMod (F.order d)) • F.generator d + (c : ZMod (F.order d)) • pk = t2 ∧
        (s : ZMod (F.order d)) • M + (c : ZMod (F.order d)) • Z = t3) := by
  simp only [wordDleqVerify, wordDleqReconstruct_encode, (F.encode_injective d).eq_iff]

/-- Complete characterization of `wordDleqVerify` on arbitrary candidate words: acceptance holds if
and only if all five words (`pkWord`, `comp.compositeBase`, `comp.compositeEval`, `comm.t2`,
`comm.t3`) are canonical encodings of group elements satisfying both RFC 9497 DLEQ equations. -/
theorem wordDleqVerify_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (comp : WordCompositePair) (comm : WordDleqCommitment) (c s : ℕ) :
    wordDleqVerify F d pkWord comp comm c s = true ↔
      ∃ pk M Z t2 t3 : F.Carrier d,
        pkWord = F.encode d pk ∧
        comp = ⟨F.encode d M, F.encode d Z⟩ ∧
        comm = ⟨F.encode d t2, F.encode d t3⟩ ∧
        (s : ZMod (F.order d)) • F.generator d + (c : ZMod (F.order d)) • pk = t2 ∧
        (s : ZMod (F.order d)) • M + (c : ZMod (F.order d)) • Z = t3 := by
  constructor
  · intro h
    have hne : wordDleqReconstruct F d pkWord comp c s ≠ none := fun hnone => by
      simp [wordDleqVerify, hnone] at h
    rw [ne_eq, wordDleqReconstruct_eq_none_iff] at hne
    push Not at hne
    rcases (F.isElem_eq_true_iff d pkWord).mp (Bool.eq_true_of_not_eq_false hne.1) with ⟨pk, rfl⟩
    cases comp with
    | mk mb me =>
      rcases (F.isElem_eq_true_iff d mb).mp (Bool.eq_true_of_not_eq_false hne.2.1) with ⟨M, rfl⟩
      rcases (F.isElem_eq_true_iff d me).mp (Bool.eq_true_of_not_eq_false hne.2.2) with ⟨Z, rfl⟩
      simp only [wordDleqVerify, wordDleqReconstruct_encode, decide_eq_true_eq] at h
      exact ⟨pk, M, Z, _, _, rfl, rfl, WordDleqCommitment.ext h.1.symm h.2.symm, rfl, rfl⟩
  · rintro ⟨pk, M, Z, t2, t3, rfl, rfl, rfl, ht2, ht3⟩
    simp [ht2, ht3]

/-- On canonically encoded `(pk, M, Z, t2, t3)`, `wordDleqVerify` accepts if and only if
`PrimeOrderGroupFamily.chaumPedersenProbFamily` accepts the statement `(M, pk, Z)` and commitment
`(t2, t3)` at the negated challenge `-c` and response `s`. -/
theorem wordDleqVerify_encode_iff_chaumPedersen_accepts
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pk M Z t2 t3 : F.Carrier d) (c s : ℕ) :
    wordDleqVerify F d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
        ⟨F.encode d t2, F.encode d t3⟩ c s = true ↔
      (F.toPrimeOrderGroupFamily.chaumPedersenProbFamily (n, d)).Accepts
        (M, pk, Z) (t2, t3) (-(c : ZMod (F.order d))) (s : ZMod (F.order d)) := by
  rw [wordDleqVerify_encode, decide_eq_true_eq,
    PrimeOrderGroupFamily.chaumPedersenProbFamily,
    PrimeOrderGroupFamily.linearProbFamily_accepts_iff]
  simp only [LinearMap.prod_apply, Function.prod_apply, LinearMap.toSpanSingleton_apply,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Function.Embedding.refl_apply, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq]

/-- On canonically encoded `(pk, M, Z, t2, t3)`, `wordDleqVerify` agrees with
`PrimeOrderGroupFamily.chaumPedersenVerifyWord` on statement `(M, pk, Z)` at the negated
challenge `-c`. -/
theorem wordDleqVerify_encode_eq_chaumPedersenVerifyWord
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pk M Z t2 t3 : F.Carrier d) (c s : ℕ) :
    wordDleqVerify F d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
        ⟨F.encode d t2, F.encode d t3⟩ c s =
      F.toPrimeOrderGroupFamily.chaumPedersenVerifyWord F.toCanonicalElemMembership
        ((n, d),
          F.toPrimeOrderGroupFamily.chaumPedersenEncoding.statement (n, d) (M, pk, Z),
          F.toPrimeOrderGroupFamily.chaumPedersenEncoding.commitment (n, d) (t2, t3),
          F.toPrimeOrderGroupFamily.chaumPedersenEncoding.challenge (n, d)
            (-(c : ZMod (F.order d))),
          F.toPrimeOrderGroupFamily.chaumPedersenEncoding.response (n, d)
            (s : ZMod (F.order d))) := by
  rw [Bool.eq_iff_iff, wordDleqVerify_encode_iff_chaumPedersen_accepts F n d pk M Z t2 t3 c s,
    F.toPrimeOrderGroupFamily.verifierRealizedBy_chaumPedersenVerifyWord
      F.toCanonicalElemMembership
      (n, d) (M, pk, Z) (t2, t3) (-(c : ZMod (F.order d))) (s : ZMod (F.order d))]
  rfl

/-- **Special soundness of `wordDleqVerify`**: two accepting transcripts `(comm, c, s)` and
`(comm, c', s')` with distinct challenges modulo `F.order d` yield a witness extracted by
`PrimeOrderGroupFamily.chaumPedersenExtract` satisfying `β • g = pk` and `β • M = Z`, transported
directly from `PrimeOrderGroupFamily.efficientSpecialSoundness_chaumPedersenProb` under challenge
negation. -/
theorem wordDleqVerify_specialSoundness (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {pk M Z t2 t3 : F.Carrier d} {c s c' s' : ℕ}
    (hc : (c : ZMod (F.order d)) ≠ (c' : ZMod (F.order d)))
    (h1 : wordDleqVerify F d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
      ⟨F.encode d t2, F.encode d t3⟩ c s = true)
    (h2 : wordDleqVerify F d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
      ⟨F.encode d t2, F.encode d t3⟩ c' s' = true) :
    let β := F.toPrimeOrderGroupFamily.chaumPedersenExtract (0, d) (M, pk, Z) (t2, t3)
      (-(c : ZMod (F.order d))) (s : ZMod (F.order d))
      (-(c' : ZMod (F.order d))) (s' : ZMod (F.order d))
    β • F.generator d = pk ∧ β • M = Z :=
  F.toPrimeOrderGroupFamily.efficientSpecialSoundness_chaumPedersenProb.specialSoundness
    (0, d) (M, pk, Z) (t2, t3) _ _ _ _ (fun h => hc (neg_inj.mp h))
    ((wordDleqVerify_encode_iff_chaumPedersen_accepts F 0 d pk M Z t2 t3 c s).mp h1)
    ((wordDleqVerify_encode_iff_chaumPedersen_accepts F 0 d pk M Z t2 t3 c' s').mp h2)

/-- `wordDleqVerify` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordDleqVerify {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {pkWord : γ → List Bool}
    {comp : γ → WordCompositePair} {comm : γ → WordDleqCommitment} {c s : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pkWord encIn encBits)
    (hcomp : ComputableInPolyTime comp encIn encWordCompositePair)
    (hcomm : ComputableInPolyTime comm encIn encWordDleqCommitment)
    (hc : ComputableInPolyTime c encIn encNat)
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime
      (fun a => wordDleqVerify F (d a) (pkWord a) (comp a) (comm a) (c a) (s a))
      encIn encBool := by
  have hrec : ComputableInPolyTime
      (fun a => wordDleqReconstruct F (d a) (pkWord a) (comp a) (c a) (s a))
      encIn (encOption encWordDleqCommitment) := by polytime
  have hsome : ComputableInPolyTime (fun a => some (comm a))
      encIn (encOption encWordDleqCommitment) :=
    (ComputableInPolyTime.optionSome encWordDleqCommitment).comp hcomm
  exact (ComputableInPolyTime.decide_eq' hrec hsome).of_enc_eq fun a => by
    cases h : wordDleqReconstruct F (d a) (pkWord a) (comp a) (c a) (s a) <;>
      simp [wordDleqVerify, h, WordDleqCommitment.ext_iff]

/-- **End-to-end word-level completeness of RFC 9497 batched Chaum–Pedersen DLEQ**: for any valid
batch `ds i = sk • cs i` and any weights `coeffs : Fin k → ℕ`, `wordComputeComposites` succeeds
with `comp`, and every commitment state produced by the fair-coin prover `wordDleqCommit` paired
with `wordDleqRespond` is accepted by `wordDleqVerify` against `pk = sk • g`. -/
theorem wordDleqVerify_wordDleqRespond_wordDleqCommit (F : DecodablePrimeOrderGroupFamily)
    {n : ℕ} {d : F.Desc} (sk c : ℕ) {k : ℕ} (coeffs : Fin k → ℕ)
    (cs ds : Fin k → F.Carrier d)
    (hvalid : ∀ i : Fin k, ds i = (sk : ZMod (F.order d)) • cs i) :
    ∃ comp,
      wordComputeComposites F d (List.ofFn coeffs)
          (List.ofFn fun i => F.encode d (cs i))
          (List.ofFn fun i => F.encode d (ds i)) = some comp ∧
      ∀ opt ∈ (ProbComp.eval (wordDleqCommit F n d comp.compositeBase)).support,
        ∃ st, opt = some st ∧
          wordDleqVerify F d (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
            comp st.commitment c
            (wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c) = true := by
  let M : F.Carrier d := ∑ i : Fin k, (coeffs i : ZMod (F.order d)) • cs i
  let Z : F.Carrier d := ∑ i : Fin k, (coeffs i : ZMod (F.order d)) • ds i
  have hZM : Z = (sk : ZMod (F.order d)) • M := by
    simp only [M, Z, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hvalid i, smul_comm]
  refine ⟨⟨F.encode d M, F.encode d Z⟩, wordComputeComposites_ofFn F d coeffs cs ds, ?_⟩
  intro opt hopt
  simp only [wordDleqCommit, F.isElem_encode, ↓reduceIte] at hopt
  supp_cases hopt with ⟨r, _, rfl⟩
  refine ⟨⟨r, ⟨F.smul (d, r, F.encode d (F.generator d)), F.smul (d, r, F.encode d M)⟩⟩, rfl, ?_⟩
  simp only [F.smul_encode, wordDleqVerify_encode, wordDleqRespond_cast, hZM, decide_eq_true_eq]
  constructor <;> module

/-- Fair-coin word-level special-HVZK simulator for RFC 9497's batched Chaum–Pedersen DLEQ proof
(IRTF RFC 9497, Sections 2.2.1-2.2.2): on valid group words
`(pkWord, comp)` and challenge `c`, sample `s ← F.sampleExp n d` and output
`some ⟨⟨s • g + c • pk, s • M + c • Z⟩, s⟩`; return `pure none` if any word fails `F.isElem`.
See `wordDleqVerify_wordDleqSimulate` (zero acceptance error) and
`closeTo_wordDleqTranscript_wordDleqSimulate` (`2 / 2 ^ n` statistical special HVZK
against the fair-coin prover). -/
@[expose] noncomputable def wordDleqSimulate (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (pkWord : List Bool) (comp : WordCompositePair) (c : ℕ) :
    ProbComp (Option WordDleqSimTranscript) :=
  if F.isElem (d, pkWord) && F.isElem (d, comp.compositeBase) &&
      F.isElem (d, comp.compositeEval) then
    (fun s => some ⟨⟨F.add (d, F.smul (d, s, F.encode d (F.generator d)), F.smul (d, c, pkWord)),
      F.add (d, F.smul (d, s, comp.compositeBase), F.smul (d, c, comp.compositeEval))⟩, s⟩) <$>
      F.toPrimeOrderGroupFamily.sampleExp n d
  else
    pure none

/-- On canonically encoded `(pk, M, Z)`, `wordDleqSimulate` is the pushforward of
`PrimeOrderGroupFamily.chaumPedersenSimulator` on `(M, pk, Z)` at the negated challenge `-c`
through `WordDleqSimTranscript` encoding. -/
theorem eval_wordDleqSimulate_eq_chaumPedersenSimulator
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pk M Z : F.Carrier d) (c : ℕ) :
    ProbComp.eval
        (wordDleqSimulate F n d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩ c) =
      (ProbComp.eval (F.toPrimeOrderGroupFamily.chaumPedersenSimulator (n, d) (M, pk, Z)
          (-(c : ZMod (F.order d))))).map
        fun ((t2, t3), z) => some ⟨⟨F.encode d t2, F.encode d t3⟩, z.val⟩ := by
  simp only [wordDleqSimulate, F.isElem_encode, Bool.and_self, ↓reduceIte,
    PrimeOrderGroupFamily.chaumPedersenSimulator, ProbComp.eval_map, PMF.map_comp,
    Function.comp_def, F.smul_encode, F.add_encode, neg_smul, sub_neg_eq_add]
  refine PMF.map_congr_on_support _ _ _ fun s hs => ?_
  rw [ZMod.val_natCast_of_lt (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hs)]

/-- `wordDleqSimulate` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_wordDleqSimulate {F : DecodablePrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc} {pkWord : γ → List Bool}
    {comp : γ → WordCompositePair} {c : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pkWord encIn encBits)
    (hcomp : ComputableInPolyTime comp encIn encWordCompositePair)
    (hc : ComputableInPolyTime c encIn encNat) :
    IsPPTOn encIn (encOption encWordDleqSimTranscript)
      (fun a => wordDleqSimulate F (n a) (d a) (pkWord a) (comp a) (c a)) := by
  ppt [wordDleqSimulate]

/-- Every simulated transcript in the support of `wordDleqSimulate` on valid group words
`(pk, M, Z)` is accepted by `wordDleqVerify` (exact acceptance error `0`). -/
theorem wordDleqVerify_wordDleqSimulate (F : DecodablePrimeOrderGroupFamily) {n : ℕ} {d : F.Desc}
    (pk M Z : F.Carrier d) (c : ℕ) {opt : Option WordDleqSimTranscript}
    (hopt : opt ∈ (ProbComp.eval
      (wordDleqSimulate F n d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩ c)).support) :
    ∃ tr, opt = some tr ∧
      wordDleqVerify F d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩ tr.commitment c tr.response =
        true := by
  simp only [wordDleqSimulate, F.isElem_encode, Bool.and_self, ↓reduceIte] at hopt
  supp_cases hopt with ⟨s, _, rfl⟩
  exact ⟨_, rfl, by simp [F.smul_encode, F.add_encode]⟩

/-- **Statistical special HVZK of `wordDleqSimulate`**: on every valid witness-statement pair
`pk = sk • g` and `Z = sk • M` and every challenge `c`, the honest word-level transcript produced
by `wordDleqCommit` paired with `wordDleqRespond` is within statistical distance `2 / 2 ^ n` of
`wordDleqSimulate` (`1 / 2 ^ n` from the prover's `sampleExp` commitment nonce and `1 / 2 ^ n`
from the simulator's `sampleExp` response), transported directly from
`PrimeOrderGroupFamily.closeTo_transcript_chaumPedersenProbFamily_simulator` under challenge
negation `-c`. -/
theorem closeTo_wordDleqTranscript_wordDleqSimulate
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (sk c : ℕ)
    {pk M Z : F.Carrier d}
    (hpk : (sk : ZMod (F.order d)) • F.generator d = pk)
    (hZM : (sk : ZMod (F.order d)) • M = Z) :
    CloseTo
      ((ProbComp.eval (wordDleqCommit F n d (F.encode d M))).map
        (Option.map fun st =>
          ⟨st.commitment, wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c⟩))
      (ProbComp.eval
        (wordDleqSimulate F n d (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩ c))
      (2 / 2 ^ n) := by
  let encTr : (F.Carrier d × F.Carrier d) × ZMod (F.order d) → Option WordDleqSimTranscript :=
    fun ((t2, t3), z) => some ⟨⟨F.encode d t2, F.encode d t3⟩, z.val⟩
  have hhonest :
      (ProbComp.eval (wordDleqCommit F n d (F.encode d M))).map
          (Option.map fun st =>
            ⟨st.commitment, wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c⟩) =
        ((F.toPrimeOrderGroupFamily.chaumPedersenProbFamily (n, d)).transcript
          (sk : ZMod (F.order d)) (M, pk, Z) (-(c : ZMod (F.order d)))).map encTr := by
    rw [eval_wordDleqCommit_eq_chaumPedersenCommit F n d (sk : ZMod (F.order d)) M pk Z,
      PMF.map_comp, SigmaProtocol.transcript, PMF.map_comp]
    refine congrArg (PMF.map · _) ?_
    funext ⟨⟨t2, t3⟩, r⟩
    simp only [Function.comp_apply, Option.map_some, encTr]
    congr 2
    rw [wordDleqRespond_eq_chaumPedersen_respond_val F.toPrimeOrderGroupFamily n d
      M pk Z sk r.val c, ZMod.natCast_zmod_val]
  rw [hhonest, eval_wordDleqSimulate_eq_chaumPedersenSimulator]
  exact (F.toPrimeOrderGroupFamily.closeTo_transcript_chaumPedersenProbFamily_simulator
    (n, d) ⟨hpk, hZM⟩ (-(c : ZMod (F.order d)))).map encTr

end Cslib.Crypto.Protocols.OPRF.RFC9497.WordPPT
