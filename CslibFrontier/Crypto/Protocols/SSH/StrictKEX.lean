/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Protocols.SSH.ChaCha20Poly1305
public import CslibFrontier.Crypto.Protocols.SSH.Wire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# SSH Binary-Packet Prefix-Truncation Integrity, Terrapin Counterexample, and Strict KEX Immunity

This module formalizes the SSH transport binary-packet prefix-truncation integrity game, a minimal
defensive counterexample for the Terrapin attack (CVE-2023-48795; Bäumer, Brinkmann, and Schwenk,
USENIX Security 2024 / `arXiv:2312.12422v2`, Sections 4.1-4.4 and 8, printed/PDF pp. 6-11, 15-16)
when Strict KEX is omitted, and a concrete + uniform
strict oracle-PPT reduction proving that Strict KEX (`kex-strict-*-v00@openssh.com`) eliminates
prefix-truncation attacks under standard nonce-based ciphertext integrity
(`Cslib.Crypto.NonceCipher.CiphertextIntegrity`, [BonehShoup2023], Section 9.5, Attack Game 9.3,
printed p. 379).

## Model and scope

* **Deterministic transport model**: `encryptPostNewKeys` and `decryptPostNewKeys` model
  post-`SSH_MSG_NEWKEYS` encryption and decryption over any `NonceCipher K M Unit C (Fin (2 ^ 32))`
  (directly instantiated on OpenSSH `sshChaChaNonceCipher`) with 32-bit wrapping sequence numbers.
* **Terrapin (CVE-2023-48795) defensive counterexample**:
  `terrapin_legacy_prefix_truncation_counterexample` and `terrapin_legacy_sshChaCha_counterexample`
  prove that in `TransportMode.legacy`, injecting a single `SSH_MSG_IGNORE` packet before
  `SSH_MSG_NEWKEYS` shifts the receiver's post-`NEWKEYS` starting sequence number by `+1`, so
  dropping the first post-`NEWKEYS` packet (e.g., `SSH_MSG_EXT_INFO`) preserves sequence-number
  parity and passes AEAD/MAC verification unconditionally for every `NonceCipher.Correct` cipher.
  At the game level, the explicit uniform strict oracle-PPT adversary `terrapinLegacyWordAttack`
  wins `sshPrefixTruncGame .legacy` with exact probability `1`
  (`succProbability_sshPrefixTruncGame_terrapin_eq_one`,
  `not_sshPrefixTruncSecure_legacy`).
* **Strict KEX immunity reduction**: under `TransportMode.strictKex`,
  `strictKex_prefixTruncation_yields_fresh_forgery` extracts a fresh single-packet AEAD forgery via
  `findFirstCiphertextMismatch` whenever the receiver accepts a desynchronized or prefix-truncated
  post-`NEWKEYS` stream. At the word level, `strictKexToCIAdversary` (certified `IsOraclePPT` by
  `isOraclePPT_strictKexToCIAdversary`) reduces `sshPrefixTruncGame .strictKex` 1-to-1 to
  `NonceCipher.ciGame` (`succProbability_sshPrefixTruncGame_strictKex_le`,
  `sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity`).
* **Model boundaries (fixed negotiation and single epoch)**:
  - *Downgrade-free `KEXINIT` negotiation assumed*: `sshPrefixTruncGame` fixes the same
    `TransportMode` (determined by `strictKexNegotiated clientKexAlgs serverKexAlgs`) for
    both sender and receiver. Active stripping of `kex-strict-*-v00@openssh.com` from
    `SSH_MSG_KEXINIT` is outside this game and relies on host-key authentication of the exchange
    hash `H` covering both `KEXINIT` payloads.
  - *Single initial-KEX epoch (no rekeying)*: `sshPrefixTruncOracle` and `sshPrefixTruncWins`
    cover initial key exchange up to the first `SSH_MSG_NEWKEYS` (`msgNewKeys ∉ claim.initRx`)
    followed by a single post-`NEWKEYS` symmetric-key epoch (`< 2 ^ 32` packets) without
    subsequent rekeying (rekey `SSH_MSG_NEWKEYS` sequence-number resets are modeled in
    `Wire.stepDirection`).

## Main definitions

* `Cslib.Crypto.Protocols.SSH.encryptPostNewKeys`, `decryptPostNewKeys`,
  `honestPostNewKeysRecords`: deterministic post-`NEWKEYS` packet stream encryption, decryption,
  and nonce-record log.
* `Cslib.Crypto.Protocols.SSH.findFirstCiphertextMismatch`: computable extractor locating the
  first index where a delivered ciphertext stream diverges from the honest stream.
* `Cslib.Crypto.Protocols.SSH.PrefixTruncClaim`, `encPrefixTruncClaim`,
  `SSHPrefixTruncState`, `sshPrefixTruncOracle`, `sshPrefixTruncWins`, `sshPrefixTruncGame`,
  `SSHPrefixTruncSecure`: adaptive word-level binary-packet prefix-truncation integrity game and
  asymptotic security predicate.
* `Cslib.Crypto.Protocols.SSH.terrapinLegacyWordAttack`: explicit uniform strict oracle-PPT
  Terrapin counterexample witness in legacy mode.
* `Cslib.Crypto.Protocols.SSH.strictKexToCIHandler`, `strictKexToCIAdversary`: explicit uniform
  strict oracle-PPT reduction from Strict KEX prefix-truncation integrity to
  `NonceCipher.CiphertextIntegrity`.

## Main results

* `Cslib.Crypto.Protocols.SSH.decryptPostNewKeys_encryptPostNewKeys`: honest round-trip.
* `Cslib.Crypto.Protocols.SSH.terrapin_legacy_prefix_truncation_counterexample`,
  `terrapin_legacy_sshChaCha_counterexample`: deterministic defensive Terrapin (CVE-2023-48795)
  counterexample theorems for arbitrary `NonceCipher.Correct` ciphers and concrete OpenSSH
  `chacha20-poly1305@openssh.com`.
* `Cslib.Crypto.Protocols.SSH.strictKex_prefixTruncation_yields_fresh_forgery`: deterministic
  forgery extraction under Strict KEX.
* `Cslib.Crypto.Protocols.SSH.isOraclePPT_terrapinLegacyWordAttack`,
  `succProbability_sshPrefixTruncGame_terrapin_eq_one`, `not_sshPrefixTruncSecure_legacy`:
  exact probability-1 attack and asymptotic refutation of prefix-truncation security in legacy mode.
* `Cslib.Crypto.Protocols.SSH.isOraclePPT_strictKexToCIAdversary`,
  `succProbability_sshPrefixTruncGame_strictKex_le`,
  `sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity`: certified 1-to-1 reduction proving
  Strict KEX prefix-truncation immunity from `NonceCipher.CiphertextIntegrity`.

## References

* F. Bäumer, M. Brinkmann, and J. Schwenk, *Terrapin Attack: Breaking SSH Channel Integrity By
  Sequence Number Manipulation*, USENIX Security 2024, CVE-2023-48795; locators verified in
  `arXiv:2312.12422v2` (2024-05-07), Sections 4.1-4.4 (Table 1, printed/PDF pp. 6-11) and
  Section 8 (Suggested Countermeasures: Sequence Number Reset / strict kex, printed/PDF pp. 15-16).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.5, Attack Game 9.3 and Definition 9.8, printed p. 379.
-/

public section

namespace Cslib.Crypto.Protocols.SSH

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open Cslib.Crypto.NonceCipher (EncQuery Forgery IntCtxtState encEncQuery encForgery
  encQueryCodec decodeEncQuery intCtxtOracle intCtxtWins intCtxtWins_some intCtxtExperiment
  eval_intCtxtExperiment ciGame CiphertextIntegrity CiphertextLengthLE
  take_encSilentOption_some_of_le)
open scoped NNReal Cslib.Crypto.NonceCipher

/-! ### 1. Deterministic post-`NEWKEYS` stream model and Terrapin counterexample -/

section Deterministic

variable {K M C : Type}

/-- Encrypt a post-`NEWKEYS` message stream `ms` starting from 32-bit sequence number `baseSeq`. -/
@[expose] def encryptPostNewKeys (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (ms : List M) : List C :=
  ms.mapIdx fun i m => E.encrypt k m () (postNewKeysSeq baseSeq i)

/-- Auxiliary sequential decryption loop for post-`NEWKEYS` ciphertexts starting at `baseSeq`. -/
@[expose] def decryptPostNewKeysAux (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) : ℕ → List C → Option (List M)
  | _, [] => some []
  | idx, c :: cs =>
    (E.decrypt k c () (postNewKeysSeq baseSeq idx)).bind fun m =>
      (decryptPostNewKeysAux E k baseSeq (idx + 1) cs).map (m :: ·)

/-- Decrypt a post-`NEWKEYS` ciphertext stream starting from 32-bit sequence number `baseSeq`,
aborting with `none` on the first AEAD/MAC verification failure. -/
@[expose] def decryptPostNewKeys (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (cs : List C) : Option (List M) :=
  decryptPostNewKeysAux E k baseSeq 0 cs

/-- Honest `(ciphertext, (), seqno)` record list emitted by `encryptPostNewKeys`. -/
@[expose] def honestPostNewKeysRecords (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (ms : List M) : List (Forgery C Unit (Fin (2 ^ 32))) :=
  ms.mapIdx fun i m =>
    ⟨E.encrypt k m () (postNewKeysSeq baseSeq i), (), postNewKeysSeq baseSeq i⟩

/-- `encryptPostNewKeys` preserves packet count. -/
@[simp, scoped grind =]
theorem length_encryptPostNewKeys (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (ms : List M) :
    (encryptPostNewKeys E k baseSeq ms).length = ms.length := by
  simp [encryptPostNewKeys]

private theorem decryptPostNewKeysAux_shift (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) : ∀ (idx : ℕ) (cs : List C),
      decryptPostNewKeysAux E k baseSeq idx cs =
        decryptPostNewKeysAux E k ((baseSeq + idx) % 2 ^ 32) 0 cs
  | _, [] => rfl
  | idx, c :: cs => by
    have hseq : postNewKeysSeq baseSeq idx =
        postNewKeysSeq ((baseSeq + idx) % 2 ^ 32) 0 := by
      apply Fin.ext
      simp only [postNewKeysSeq, Nat.add_zero, Nat.mod_mod]
    have hnext : ((baseSeq + idx) % 2 ^ 32 + 1) % 2 ^ 32 = (baseSeq + (idx + 1)) % 2 ^ 32 := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    simp only [decryptPostNewKeysAux, hseq]
    cases E.decrypt k c () (postNewKeysSeq ((baseSeq + idx) % 2 ^ 32) 0) with
    | none => rfl
    | some m =>
      rw [decryptPostNewKeysAux_shift E k baseSeq (idx + 1) cs,
        decryptPostNewKeysAux_shift E k ((baseSeq + idx) % 2 ^ 32) 1 cs, hnext]

private theorem encryptPostNewKeys_cons (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (m : M) (ms : List M) :
    encryptPostNewKeys E k baseSeq (m :: ms) =
      E.encrypt k m () (postNewKeysSeq baseSeq 0) ::
        encryptPostNewKeys E k ((baseSeq + 1) % 2 ^ 32) ms := by
  simp only [encryptPostNewKeys, List.mapIdx_cons, List.cons.injEq, true_and]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_mapIdx]
  congr 1
  exact (legacy_terrapin_seq_alignment baseSeq i).symm

/-- **Honest post-`NEWKEYS` stream round-trip**: for every `NonceCipher.Correct` cipher `E`,
decrypting `encryptPostNewKeys E k baseSeq ms` starting at `baseSeq` recovers `some ms`. -/
theorem decryptPostNewKeys_encryptPostNewKeys {E : NonceCipher K M Unit C (Fin (2 ^ 32))}
    (hCorr : E.Correct) (k : K) (baseSeq : ℕ) (ms : List M) :
    decryptPostNewKeys E k baseSeq (encryptPostNewKeys E k baseSeq ms) = some ms := by
  induction ms generalizing baseSeq with
  | nil => rfl
  | cons m ms ih =>
    rw [encryptPostNewKeys_cons, decryptPostNewKeys, decryptPostNewKeysAux, hCorr]
    simp only [Option.bind_some]
    rw [decryptPostNewKeysAux_shift, show decryptPostNewKeysAux E k ((baseSeq + 1) % 2 ^ 32) 0 _ =
      decryptPostNewKeys E k ((baseSeq + 1) % 2 ^ 32) _ from rfl, ih]
    rfl

private theorem decryptPostNewKeys_of_prefix {E : NonceCipher K M Unit C (Fin (2 ^ 32))}
    (hCorr : E.Correct) (k : K) (baseSeq : ℕ) (ms : List M) (cs' : List C)
    (hpre : cs' <+: encryptPostNewKeys E k baseSeq ms) :
    decryptPostNewKeys E k baseSeq cs' = some (ms.take cs'.length) := by
  induction cs' generalizing baseSeq ms with
  | nil => rfl
  | cons c cs' ih =>
    cases ms with
    | nil =>
      simp only [encryptPostNewKeys, List.mapIdx_nil, List.prefix_nil, reduceCtorEq] at hpre
    | cons m ms =>
      rw [encryptPostNewKeys_cons, List.cons_prefix_cons] at hpre
      obtain ⟨rfl, htail⟩ := hpre
      rw [decryptPostNewKeys, decryptPostNewKeysAux, hCorr]
      simp only [Option.bind_some]
      rw [decryptPostNewKeysAux_shift]
      change (decryptPostNewKeys E k ((baseSeq + 1) % 2 ^ 32) cs').map (m :: ·) = _
      rw [ih ((baseSeq + 1) % 2 ^ 32) ms htail]
      rfl

/-- **Defensive Terrapin (CVE-2023-48795) prefix-truncation counterexample**:
When Strict KEX is omitted (`TransportMode.legacy`), an active intermediary that injects one
`SSH_MSG_IGNORE` packet before `SSH_MSG_NEWKEYS` shifts the receiver's post-`NEWKEYS` sequence
number from `3` to `4`, and dropping the first post-`NEWKEYS` ciphertext (e.g., `SSH_MSG_EXT_INFO`)
yields a stream whose remaining packets verify and decrypt to `some tailMsgs` under **every**
`NonceCipher.Correct` cipher `E` and key `k`. -/
theorem terrapin_legacy_prefix_truncation_counterexample
    {E : NonceCipher K M Unit C (Fin (2 ^ 32))} (hCorr : E.Correct) (k : K)
    (extInfo : M) (tailMsgs : List M) :
    let initTx := [msgKexInit, msgKexHybridInit, msgNewKeys]
    let initRx := [msgKexInit, msgKexHybridInit, msgIgnore, msgNewKeys]
    runDirection (DirectionState.init .legacy) initTx =
        some { mode := .legacy, phase := .postNewKeys, seq := 3 } ∧
      runDirection (DirectionState.init .legacy) initRx =
        some { mode := .legacy, phase := .postNewKeys, seq := 4 } ∧
      decryptPostNewKeys E k 4 ((encryptPostNewKeys E k 3 (extInfo :: tailMsgs)).drop 1) =
        some tailMsgs := by
  refine ⟨by decide, by decide, ?_⟩
  rw [encryptPostNewKeys_cons, List.drop_succ_cons, List.drop_zero]
  simpa only [show (3 + 1) % 2 ^ 32 = 4 by decide] using
    decryptPostNewKeys_encryptPostNewKeys hCorr k 4 tailMsgs

/-- **Concrete OpenSSH `chacha20-poly1305@openssh.com` Terrapin counterexample**: specializing
`terrapin_legacy_prefix_truncation_counterexample` directly to `sshChaChaNonceCipher` for any
64-byte OpenSSH key `key`. -/
theorem terrapin_legacy_sshChaCha_counterexample (key : OpenSSHChaChaKey)
    (extInfo : OpenSSHPacketPlaintext) (tailMsgs : List OpenSSHPacketPlaintext) :
    decryptPostNewKeys sshChaChaNonceCipher key 4
        ((encryptPostNewKeys sshChaChaNonceCipher key 3 (extInfo :: tailMsgs)).drop 1) =
      some tailMsgs :=
  (terrapin_legacy_prefix_truncation_counterexample correct_sshChaChaNonceCipher key
    extInfo tailMsgs).2.2

/-- Locate the first index `j` where `deliveredCs` differs from `honestCs` (or extends past the
end of `honestCs`), returning `some (deliveredCs[j], j)` or `none` iff `deliveredCs <+: honestCs`.
-/
@[expose] def findFirstCiphertextMismatch [DecidableEq C] (honestCs deliveredCs : List C) :
    Option (C × ℕ) :=
  deliveredCs.zipIdx.find? fun p => decide (honestCs[p.2]? ≠ some p.1)

/-- `findFirstCiphertextMismatch` returns `none` if and only if `deliveredCs` is a prefix of
`honestCs`. -/
theorem findFirstCiphertextMismatch_eq_none_iff [DecidableEq C] (honestCs deliveredCs : List C) :
    findFirstCiphertextMismatch honestCs deliveredCs = none ↔ deliveredCs <+: honestCs := by
  simp only [findFirstCiphertextMismatch, List.find?_eq_none, List.mem_zipIdx_iff_getElem?,
    decide_eq_true_eq, not_not]
  constructor
  · intro hall
    have hlen : deliveredCs.length ≤ honestCs.length := by
      by_contra hlt
      have hgt : honestCs.length < deliveredCs.length := Nat.lt_of_not_ge hlt
      have hmem := hall (deliveredCs[honestCs.length], honestCs.length) (by simp [hgt])
      simp only [List.getElem?_eq_none_iff.mpr le_rfl, reduceCtorEq] at hmem
    refine ⟨honestCs.drop deliveredCs.length, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    by_cases hdi : i < deliveredCs.length
    · have hget := hall (deliveredCs[i], i) (by simp [hdi])
      rw [List.getElem_append_left hdi]
      have hhi : i < honestCs.length := lt_of_lt_of_le hdi hlen
      rw [List.getElem?_eq_getElem hhi, Option.some.injEq] at hget
      exact hget.symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hdi), List.getElem_drop]
      congr 1
      omega
  · rintro ⟨tail, rfl⟩ ⟨c, j⟩ hget
    have hj : j < deliveredCs.length := (List.getElem?_eq_some_iff.mp hget).1
    have hc : deliveredCs[j] = c := (List.getElem?_eq_some_iff.mp hget).2
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hc]

/-- Whenever `findFirstCiphertextMismatch honestCs deliveredCs = some (c', j)`, index `j` is in
bounds, `deliveredCs[j] = c'`, and `honestCs[j]? ≠ some c'`. -/
theorem findFirstCiphertextMismatch_eq_some [DecidableEq C] {honestCs deliveredCs : List C}
    {c' : C} {j : ℕ} (h : findFirstCiphertextMismatch honestCs deliveredCs = some (c', j)) :
    ∃ (hj : j < deliveredCs.length), deliveredCs[j] = c' ∧ honestCs[j]? ≠ some c' := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  have hj : j < deliveredCs.length := (List.getElem?_eq_some_iff.mp hmem).1
  have hc : deliveredCs[j] = c' := (List.getElem?_eq_some_iff.mp hmem).2
  exact ⟨hj, hc, decide_eq_true_eq.mp hpred⟩

private theorem decryptPostNewKeysAux_getElem_isSome {E : NonceCipher K M Unit C (Fin (2 ^ 32))}
    {k : K} {baseSeq : ℕ} :
    ∀ {idx : ℕ} {cs : List C} {ms : List M} (_ : decryptPostNewKeysAux E k baseSeq idx cs = some ms)
      {j : ℕ} (hj : j < cs.length),
      (E.decrypt k cs[j] () (postNewKeysSeq baseSeq (idx + j))).isSome = true
  | _, [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | idx, c :: cs, ms, h, 0, _ => by
    simp only [decryptPostNewKeysAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨m, hdec, _⟩ := h
    simp only [Nat.add_zero, List.getElem_cons_zero, hdec, Option.isSome_some]
  | idx, c :: cs, ms, h, j + 1, hj => by
    simp only [decryptPostNewKeysAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, hrest, _⟩ := h
    have ih := decryptPostNewKeysAux_getElem_isSome hrest (Nat.lt_of_succ_lt_succ hj)
    simpa only [List.getElem_cons_succ, show idx + 1 + j = idx + (j + 1) by omega] using ih

/-- **Deterministic Strict KEX prefix-truncation immunity (forgery extraction)**:
Under `TransportMode.strictKex`, for any `NonceCipher.Correct` cipher `E` and any accepted traces
`preTx`, `preRx` ending in `SSH_MSG_NEWKEYS` (whether initial key exchange or subsequent rekeying),
if the receiver accepts a post-`NEWKEYS` message stream `ms'` that is not a prefix of the sender's
stream `ms`, then `findFirstCiphertextMismatch` yields a fresh `(ct, (), seqno)` forgery that was
never emitted by the sender and passes `E.decrypt`. -/
theorem strictKex_prefixTruncation_yields_fresh_forgery [DecidableEq C]
    {E : NonceCipher K M Unit C (Fin (2 ^ 32))} (hCorr : E.Correct) (k : K)
    {preTx preRx : List Byte} {stTx stRx : DirectionState}
    (hTx : runDirection (DirectionState.init .strictKex) (preTx ++ [msgNewKeys]) = some stTx)
    (hRx : runDirection (DirectionState.init .strictKex) (preRx ++ [msgNewKeys]) = some stRx)
    {ms ms' : List M} {cs' : List C} (hms : ms.length ≤ 2 ^ 32) (hcs' : cs'.length < 2 ^ 32)
    (hdec : decryptPostNewKeys E k stRx.seq cs' = some ms')
    (hne : ms' ≠ ms.take ms'.length) :
    ∃ (c' : C) (j : ℕ),
      findFirstCiphertextMismatch (encryptPostNewKeys E k stTx.seq ms) cs' = some (c', j) ∧
        Forgery.mk c' () (postNewKeysSeq 0 j) ∉ honestPostNewKeysRecords E k stTx.seq ms ∧
        (E.decrypt k c' () (postNewKeysSeq 0 j)).isSome = true := by
  have hstTx := strictKex_run_ending_newKeys_seq_zero hTx
  have hstRx := strictKex_run_ending_newKeys_seq_zero hRx
  subst hstTx hstRx
  have hnotPre : ¬ (cs' <+: encryptPostNewKeys E k 0 ms) := by
    intro hpre
    have hmsEq := decryptPostNewKeys_of_prefix hCorr k 0 ms cs' hpre
    rw [hdec, Option.some.injEq] at hmsEq
    have hlenEq : ms'.length = cs'.length := by
      have hle : cs'.length ≤ ms.length := by
        have := List.IsPrefix.length_le hpre
        rwa [length_encryptPostNewKeys] at this
      rw [hmsEq, List.length_take, min_eq_left hle]
    exact hne (by rw [hlenEq]; exact hmsEq)
  cases hfind : findFirstCiphertextMismatch (encryptPostNewKeys E k 0 ms) cs' with
  | none => exact absurd ((findFirstCiphertextMismatch_eq_none_iff _ _).mp hfind) hnotPre
  | some p =>
    rcases p with ⟨c', j⟩
    obtain ⟨hj, hcj, hneAt⟩ := findFirstCiphertextMismatch_eq_some hfind
    refine ⟨c', j, rfl, ?_, ?_⟩
    · intro hmem
      rw [honestPostNewKeysRecords, List.mem_iff_getElem] at hmem
      obtain ⟨i, hi, hforg⟩ := hmem
      have hiMs : i < ms.length := by simpa only [List.length_mapIdx] using hi
      rw [List.getElem_mapIdx] at hforg
      have hseqEq : postNewKeysSeq 0 i = postNewKeysSeq 0 j := by
        simpa only [Forgery.mk.injEq] using (congrArg Forgery.nonce hforg)
      have hij : i = j := by
        have hval := congrArg Fin.val hseqEq
        simp only [postNewKeysSeq, Nat.zero_add] at hval
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hiMs hms), Nat.mod_eq_of_lt (lt_trans hj hcs')] at hval
        exact hval
      subst hij
      have hctEq : E.encrypt k ms[i] () (postNewKeysSeq 0 i) = c' :=
        congrArg Forgery.ct hforg
      have hget : (encryptPostNewKeys E k 0 ms)[i]? = some c' := by
        simp only [encryptPostNewKeys, List.getElem?_mapIdx, List.getElem?_eq_getElem hiMs,
          Option.map_some, hctEq]
      exact hneAt hget
    · have hisSome := decryptPostNewKeysAux_getElem_isSome hdec hj
      simpa only [Nat.zero_add, hcj] using hisSome

end Deterministic

/-! ### 2. Word-level binary-packet prefix-truncation game and certified reductions -/

/-- Candidate receiver delivery submitted by a prefix-truncation adversary: an initial-KEX message
trace `initRx` (before `SSH_MSG_NEWKEYS`) and a list of post-`NEWKEYS` ciphertexts `rxCts`. -/
@[ext]
structure PrefixTruncClaim where
  /-- Initial-KEX message codes delivered to the receiver prior to `SSH_MSG_NEWKEYS`. -/
  initRx : List Byte
  /-- Post-`NEWKEYS` ciphertexts delivered to the receiver. -/
  rxCts : List (List Bool)
  deriving DecidableEq

/-- Framed tuple encoding of `PrefixTruncClaim`. -/
enc_structure encPrefixTruncClaim : PrefixTruncClaim where
  initRx : encByteList, rxCts : (encList encBits)

/-- Challenger state for the word-level adaptive binary-packet prefix-truncation game. -/
structure SSHPrefixTruncState where
  /-- Sender direction state tracking initial-KEX phase and 32-bit sequence number. -/
  txState : DirectionState
  /-- Reversed log of post-`NEWKEYS` plaintexts emitted by the sender. -/
  txMsgsRev : List (List Bool)
  deriving DecidableEq

/-- Adaptive two-channel oracle for `sshPrefixTruncGame`:
* Channel `false`: step the sender's initial-KEX `DirectionState` by one byte decoded via `decByte`,
  returning `[true]` on acceptance and `[false]` on rejection (no-op once in `.postNewKeys`).
* Channel `true`: once in `.postNewKeys`, if `validMsg msg` and `txMsgsRev.length < 2 ^ 32`,
  encrypt `msg` with empty AD `[]` and sequence-bound nonce `seqNonce st.txState.seq`, advance
  `txState.seq := seqNext st.txState.seq`, record `msg`, and return
  `encSilentOption encBits (some ct)`; otherwise return `[]`. -/
@[expose] def sshPrefixTruncOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg : List Bool → Bool) (seqNonce : ℕ → List Bool) (k : List Bool)
    (req : Bool × List Bool) : StateT SSHPrefixTruncState ProbComp (List Bool)
  | st =>
    if !req.1 then
      if st.txState.phase == .postNewKeys then
        pure (encBool false, st)
      else
        match decByte req.2 with
        | none => pure (encBool false, st)
        | some code =>
          match stepDirection st.txState code with
          | none => pure (encBool false, st)
          | some st' => pure (encBool true, { st with txState := st' })
    else
      if st.txState.phase == .postNewKeys && validMsg req.2 &&
          decide (st.txMsgsRev.length < 2 ^ 32) then
        let ct := E.encrypt k req.2 [] (seqNonce st.txState.seq)
        let st' : SSHPrefixTruncState :=
          { txState := { st.txState with seq := seqNext st.txState.seq }
            txMsgsRev := req.2 :: st.txMsgsRev }
        pure (encSilentOption encBits (some ct), st')
      else
        pure ([], st)

/-- Sequential post-`NEWKEYS` receiver decryption on word ciphertexts using `seqNonce`. -/
@[expose] def decryptPostNewKeysWordAux
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (seqNonce : ℕ → List Bool) (k : List Bool) (baseSeq : ℕ) :
    ℕ → List (List Bool) → Option (List (List Bool))
  | _, [] => some []
  | idx, c :: cs =>
    (E.decrypt k c [] (seqNonce ((baseSeq + idx) % 2 ^ 32))).bind fun m =>
      (decryptPostNewKeysWordAux E seqNonce k baseSeq (idx + 1) cs).map (m :: ·)

/-- Winning condition of `sshPrefixTruncGame`:
1. Sender reached `.postNewKeys` (`st.txState.phase == .postNewKeys`);
2. Adversary outputs `some claim` with `msgNewKeys ∉ claim.initRx` and
   `claim.rxCts.length < 2 ^ 32`;
3. Receiver accepts `claim.initRx ++ [msgNewKeys]` under `mode`, reaching `rxState`;
4. Receiver decrypts `claim.rxCts` from `rxState.seq` to `some rxMsgs`;
5. `rxMsgs ≠ st.txMsgsRev.reverse.take rxMsgs.length` (prefix truncation or desynchronization). -/
@[expose] def sshPrefixTruncWins (mode : TransportMode)
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (seqNonce : ℕ → List Bool) (k : List Bool)
    (opt : Option PrefixTruncClaim) (st : SSHPrefixTruncState) : Bool :=
  match opt with
  | none => false
  | some claim =>
    if st.txState.phase == .postNewKeys && decide (msgNewKeys ∉ claim.initRx) &&
        decide (claim.rxCts.length < 2 ^ 32) then
      match runDirection (DirectionState.init mode) (claim.initRx ++ [msgNewKeys]) with
      | none => false
      | some rxState =>
        match decryptPostNewKeysWordAux E seqNonce k rxState.seq 0 claim.rxCts with
        | none => false
        | some rxMsgs => decide (rxMsgs ≠ st.txMsgsRev.reverse.take rxMsgs.length)
    else
      false

/-- Word-level adaptive binary-packet prefix-truncation integrity experiment under a fixed shared
transport mode `mode` (`TransportMode.legacy` or `TransportMode.strictKex`, assuming downgrade-free
`KEXINIT` negotiation via `strictKexNegotiated` and single-epoch post-`NEWKEYS` execution
without rekeying). -/
@[expose] def sshPrefixTruncGame (mode : TransportMode)
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg : List Bool → Bool) (seqNonce : ℕ → List Bool)
    (adversary : FunctionOracleComp Bool (Option PrefixTruncClaim)) : ProbComp Bool := do
  let k ← sampleKey
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (sshPrefixTruncOracle E validMsg seqNonce k))
      adversary).run ⟨DirectionState.init mode, []⟩
  return sshPrefixTruncWins mode E seqNonce k out st

/-- Output distribution of `sshPrefixTruncGame` via `ProbOracleComp.runWith`. -/
theorem eval_sshPrefixTruncGame (mode : TransportMode)
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg : List Bool → Bool) (seqNonce : ℕ → List Bool)
    (adversary : FunctionOracleComp Bool (Option PrefixTruncClaim)) :
    ProbComp.eval (sshPrefixTruncGame mode E sampleKey validMsg seqNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (sshPrefixTruncOracle E validMsg seqNonce k q st))
          adversary ⟨DirectionState.init mode, []⟩).map
            fun (out, st) => sshPrefixTruncWins mode E seqNonce k out st := by
  simp only [sshPrefixTruncGame, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

/-- Asymptotic uniform strict oracle-PPT binary-packet prefix-truncation security under transport
mode `mode`. -/
@[expose] def SSHPrefixTruncSecure (mode : TransportMode)
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool)) (validMsg : ℕ → List Bool → Bool)
    (seqNonce : ℕ → ℕ → List Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval
      (sshPrefixTruncGame mode (E n) (sampleKey n) (validMsg n) (seqNonce n) (A n [])))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encSilentOption encPrefixTruncClaim))

/-! ### 3. Explicit strict-PPT Terrapin counterexample in legacy mode (negative witness) -/

/-- Explicit uniform strict oracle-PPT Terrapin (CVE-2023-48795) adversary in legacy mode:
given two distinct valid post-`NEWKEYS` message schedules `extInfoMsg` and `nextMsg`, it steps the
sender through `[KEXINIT, KEX_HYBRID_INIT, NEWKEYS]`, requests encryption of `extInfoMsg` (seq 3)
and `nextMsg` (seq 4), injects one `SSH_MSG_IGNORE` into `initRx` (shifting receiver seq to 4),
and delivers only the second ciphertext (`nextMsg`), truncating `extInfoMsg`. -/
@[expose] noncomputable def terrapinLegacyWordAttack
    (extInfoMsg nextMsg : ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ) :
    ℕ → List Bool → FunctionOracleComp Bool (Option PrefixTruncClaim) :=
  fun n _ => do
    let _ ← List.take 1 <$> ProbOracleComp.query (false, encByte msgKexInit)
    let _ ← List.take 1 <$> ProbOracleComp.query (false, encByte msgKexHybridInit)
    let _ ← List.take 1 <$> ProbOracleComp.query (false, encByte msgNewKeys)
    let _ ← List.take (ctBound n (extInfoMsg n).length + 1) <$>
      ProbOracleComp.query (true, extInfoMsg n)
    let reply1 ← List.take (ctBound n (nextMsg n).length + 1) <$>
      ProbOracleComp.query (true, nextMsg n)
    return ((Decoder.option Decoder.bits).decode reply1).map fun ct1 =>
      { initRx := [msgKexInit, msgKexHybridInit, msgIgnore]
        rxCts := [ct1] }

/-- **Uniform strict oracle-PPT certificate** for `terrapinLegacyWordAttack`. -/
theorem isOraclePPT_terrapinLegacyWordAttack
    {extInfoMsg nextMsg : ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hext : ComputableInPolyTime extInfoMsg encUnary encBits)
    (hnext : ComputableInPolyTime nextMsg encUnary encBits)
    (hct : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT (encSilentOption encPrefixTruncClaim)
      (terrapinLegacyWordAttack extInfoMsg nextMsg ctBound) := by
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  realize_ppt [terrapinLegacyWordAttack]

/-- **Exact probability-1 Terrapin (CVE-2023-48795) game win in legacy mode**:
for any `NonceCipher.Correct` cipher `E`, valid distinct messages `extInfoMsg n ≠ nextMsg n`, and
ciphertext length bound `ctBound n`, `terrapinLegacyWordAttack` wins `sshPrefixTruncGame .legacy`
with exact probability `1`. -/
theorem succProbability_sshPrefixTruncGame_terrapin_eq_one
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg : List Bool → Bool) (seqNonce : ℕ → List Bool)
    (extInfoMsg nextMsg : ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hCorr : E.Correct)
    (hextV : validMsg (extInfoMsg n) = true) (hnextV : validMsg (nextMsg n) = true)
    (hne : nextMsg n ≠ extInfoMsg n)
    (hctLen : ∀ k ∈ (ProbComp.eval sampleKey).support,
      (E.encrypt k (nextMsg n) [] (seqNonce 4)).length ≤ ctBound n (nextMsg n).length) :
    Game.succProbability
        (ProbComp.eval (sshPrefixTruncGame .legacy E sampleKey validMsg seqNonce
          (terrapinLegacyWordAttack extInfoMsg nextMsg ctBound n []))) = 1 := by
  have heval : ProbComp.eval (sshPrefixTruncGame .legacy E sampleKey validMsg seqNonce
      (terrapinLegacyWordAttack extInfoMsg nextMsg ctBound n [])) = PMF.pure true := by
    rw [eval_sshPrefixTruncGame]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
    have htake1 : List.take (ctBound n (nextMsg n).length + 1)
        (encSilentOption encBits (some (E.encrypt k (nextMsg n) [] (seqNonce 4)))) =
        encSilentOption encBits (some (E.encrypt k (nextMsg n) [] (seqNonce 4))) :=
      take_encSilentOption_some_of_le (hctLen k hk)
    have hdec1 : (Decoder.option Decoder.bits).decode
        (encSilentOption encBits (some (E.encrypt k (nextMsg n) [] (seqNonce 4)))) =
        some (E.encrypt k (nextMsg n) [] (seqNonce 4)) :=
      (Decoder.option Decoder.bits).decode_enc _
    have hrunInit : runDirection { mode := .legacy, phase := .preKexInit, seq := 0 }
        [msgKexInit, msgKexHybridInit, msgIgnore, msgNewKeys] =
        some { mode := .legacy, phase := .postNewKeys, seq := 4 } := by decide
    have hnoNk : msgNewKeys ∉ [msgKexInit, msgKexHybridInit, msgIgnore] := by decide
    have hdec2 : decryptPostNewKeysWordAux E seqNonce k 4 0
        [E.encrypt k (nextMsg n) [] (seqNonce 4)] = some [nextMsg n] := by
      rw [decryptPostNewKeysWordAux, Nat.add_zero, show 4 % 2 ^ 32 = 4 by decide, hCorr]
      rfl
    simp only [terrapinLegacyWordAttack, runWith_norm, pmf_norm, sshPrefixTruncOracle,
      DirectionState.init, decByte_encByte, stepDirection, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, seqNext, seqMod, hextV, hnextV,
      show (KexPhase.preKexInit == KexPhase.postNewKeys) = false by decide,
      show (KexPhase.inInitialKex == KexPhase.postNewKeys) = false by decide,
      show (msgKexHybridInit == msgNewKeys) = false by decide,
      show isInitialKexPayloadMsg msgKexHybridInit = true by decide,
      show (0 + 1) % 2 ^ 32 = 1 by decide, show (1 + 1) % 2 ^ 32 = 2 by decide,
      show (2 + 1) % 2 ^ 32 = 3 by decide, show (3 + 1) % 2 ^ 32 = 4 by decide,
      show (4 + 1) % 2 ^ 32 = 5 by decide,
      List.length_nil, List.length_cons, show (0 : ℕ) < 2 ^ 32 by decide,
      show (1 : ℕ) < 2 ^ 32 by decide, decide_true, Bool.and_self, htake1, hdec1, Option.map_some,
      sshPrefixTruncWins, hnoNk, hrunInit, hdec2, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero, ne_eq,
      List.cons.injEq, and_true, hne, not_false_eq_true]
  rw [heval]
  exact Game.succProbability_pure_true

/-- **Asymptotic refutation of legacy SSH prefix-truncation security (Terrapin CVE-2023-48795)**:
no `NonceCipher.Correct` cipher family achieves `SSHPrefixTruncSecure .legacy` whenever there exist
two polynomial-time distinct valid message schedules `extInfoMsg` and `nextMsg`. -/
theorem not_sshPrefixTruncSecure_legacy
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg : ℕ → List Bool → Bool}
    {seqNonce : ℕ → ℕ → List Bool} {extInfoMsg nextMsg : ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hCorr : ∀ n, (E n).Correct)
    (hextP : ComputableInPolyTime extInfoMsg encUnary encBits)
    (hnextP : ComputableInPolyTime nextMsg encUnary encBits)
    (hctP : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hextV : ∀ n, validMsg n (extInfoMsg n) = true)
    (hnextV : ∀ n, validMsg n (nextMsg n) = true)
    (hne : ∀ n, nextMsg n ≠ extInfoMsg n)
    (hctLen : ∀ n, ∀ k ∈ (ProbComp.eval (sampleKey n)).support,
      ((E n).encrypt k (nextMsg n) [] (seqNonce n 4)).length ≤ ctBound n (nextMsg n).length) :
    ¬ SSHPrefixTruncSecure .legacy E sampleKey validMsg seqNonce := by
  intro hSec
  have hNeg := hSec (terrapinLegacyWordAttack extInfoMsg nextMsg ctBound)
    (isOraclePPT_terrapinLegacyWordAttack hextP hnextP hctP)
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (hNeg.congr fun n => ?_)
  rw [Game.advantage_pure_false, succProbability_sshPrefixTruncGame_terrapin_eq_one
    (E n) (sampleKey n) (validMsg n) (seqNonce n) extInfoMsg nextMsg ctBound n
    (hCorr n) (hextV n) (hnextV n) (hne n) (hctLen n)]

/-! ### 4. Certified Strict KEX immunity reduction to `NonceCipher.CiphertextIntegrity` -/

/-- Direct indexed lookup of the `j`-th sent ciphertext inside the reversed `strictKexToCIHandler`
log (`[some ct_{k-1}, …, some ct_0, none, none]`): returns `some ct_j` for `j < k` and `none`
otherwise. -/
@[expose] def honestCtAt (log : List (Option (List Bool))) (j : ℕ) : Option (List Bool) :=
  if j + 2 < log.length then
    (log[log.length - 3 - j]?).getD none
  else
    none

/-- Locate the first `(c', j)` in `rxCts` disagreeing with `honestCtAt log j`. -/
@[expose] def findLogMismatch (log : List (Option (List Bool))) (rxCts : List (List Bool)) :
    Option (List Bool × ℕ) :=
  rxCts.zipIdx.find? fun p => decide (honestCtAt log p.2 ≠ some p.1)

/-- Compact `List (Option (List Bool))` stateful handler simulating `sshPrefixTruncOracle` in
`TransportMode.strictKex` using the `NonceCipher.ciGame` encryption oracle:
* `log = []` represents `.preKexInit`;
* `log = [none]` represents `.inInitialKex`;
* `2 ≤ log.length` represents `.postNewKeys` with `seq = log.length - 2` and reversed ciphertexts
  stored as `some ct` entries above the two `none` markers.
Every call either leaves `log` unchanged or prepends one entry (`none` or `some ct`). -/
@[expose] noncomputable def strictKexToCIHandler (validMsg : List Bool → Bool)
    (seqNonce : ℕ → List Bool) (ctBound : ℕ → ℕ) (req : Bool × List Bool) :
    StateT (List (Option (List Bool))) (FunctionOracleComp Unit) (List Bool) :=
  fun log =>
    if !req.1 then
      if log.length == 0 then
        match decByte req.2 with
        | some code =>
          if code == msgKexInit then pure (encBool true, none :: log)
          else pure (encBool false, log)
        | none => pure (encBool false, log)
      else if log.length == 1 then
        match decByte req.2 with
        | some code =>
          if code == msgNewKeys then pure (encBool true, none :: log)
          else if isInitialKexPayloadMsg code then pure (encBool true, log)
          else pure (encBool false, log)
        | none => pure (encBool false, log)
      else
        pure (encBool false, log)
    else
      if decide (2 ≤ log.length) && validMsg req.2 &&
          decide (log.length - 2 < 2 ^ 32) then
        let seq := log.length - 2
        let qWord := delimit req.2 ++ delimit [] ++ seqNonce seq
        (fun reply =>
          match (Decoder.option Decoder.bits).decode reply with
          | some ct => (encSilentOption encBits (some ct), some ct :: log)
          | none => ([], log)) <$>
          (List.take (ctBound req.2.length + 1) <$>
            ProbOracleComp.query ((), qWord))
      else
        pure ([], log)

/-- Construct an empty-AD SSH single-packet forgery `(ct, [], seqNonce n j)` from a mismatch
pair. -/
@[expose] def mkSSHForgery (seqNonce : ℕ → ℕ → List Bool) (n : ℕ) (pair : List Bool × ℕ) :
    Forgery (List Bool) (List Bool) (List Bool) :=
  ⟨pair.1, [], seqNonce n pair.2⟩

/-- Explicit uniform strict oracle-PPT reduction from Strict KEX binary-packet prefix-truncation
integrity to single-forgery `NonceCipher.CiphertextIntegrity`: runs `adversary n []` against
`strictKexToCIHandler` and, when `adversary` outputs `some claim`, locates the first ciphertext
mismatch via `findLogMismatch`. -/
@[expose] noncomputable def strictKexToCIAdversary (validMsg : ℕ → List Bool → Bool)
    (seqNonce : ℕ → ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool (Option PrefixTruncClaim)) :
    ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let (out, log) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (strictKexToCIHandler (validMsg n) (seqNonce n) (ctBound n)))
        (adversary n [])).run []
    return (out.bind fun claim =>
      (findLogMismatch log claim.rxCts).map (mkSSHForgery seqNonce n))

private theorem computableInPolyTime_honestCtAt :
    ComputableInPolyTime
      (fun p : List (Option (List Bool)) × ℕ => honestCtAt p.1 p.2)
      (encProd (encList (encSilentOption encBits)) encUnary) (encSilentOption encBits) := by
  have hget : ComputableInPolyTime
      (fun p : List (Option (List Bool)) × ℕ => p.1[p.1.length - 3 - p.2]?)
      (encProd (encList (encSilentOption encBits)) encUnary)
      (encSilentOption (encSilentOption encBits)) :=
    ComputableInPolyTime.getElem? (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun p : List (Option (List Bool)) × ℕ => (p.1[p.1.length - 3 - p.2]?).getD none)
      (encProd (encList (encSilentOption encBits)) encUnary)
      (encSilentOption encBits) :=
    (OptionEncoding.getD (none : Option (List Bool))).computableInPolyTime.comp hget
  realize_ppt [honestCtAt]

private theorem computableInPolyTime_findLogMismatch :
    ComputableInPolyTime
      (fun p : List (Option (List Bool)) × List (List Bool) => findLogMismatch p.1 p.2)
      (encProd (encList (encSilentOption encBits)) (encList encBits))
      (encSilentOption (encProd encBits encUnary)) := by
  have _ := computableInPolyTime_honestCtAt
  have htest : ComputableInPolyTime
      (fun ((log, _), (ct, j)) => decide (honestCtAt log j ≠ some ct))
      (encProd (encProd (encList (encSilentOption encBits)) (encList encBits))
        (encProd encBits encUnary)) encBool := by
    realize_ppt
  have hfind := ComputableInPolyTime.findWithInput
    (list := fun q : List (Option (List Bool)) × List (List Bool) => q.2.zipIdx)
    (test := fun q (p : List Bool × ℕ) => decide (honestCtAt q.1 p.2 ≠ some p.1))
    (by realize_ppt) htest
  exact hfind

private theorem strictKexToCIHandler_cons_step
    (validMsg : ℕ → List Bool → Bool) (seqNonce : ℕ → ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ)
    (a : ℕ × List Bool) (req : Bool × List Bool) (log : List (Option (List Bool)))
    (result : List Bool × List (Option (List Bool)))
    (hres : result ∈ OracleComp.support
      (strictKexToCIHandler (validMsg a.1) (seqNonce a.1) (ctBound a.1) req log)) :
    result.2 = log ∨
      ∃ e, result.2 = e :: log ∧
        (encSilentOption encBits e).length ≤ ctBound a.1 req.2.length + 2 := by
  unfold strictKexToCIHandler at hres
  split_ifs at hres with hch h0 h1 hcond
  · cases hdec : decByte req.2 with
    | none =>
      simp only [hdec] at hres
      supp_cases hres
      exact Or.inl rfl
    | some code =>
      simp only [hdec] at hres
      split_ifs at hres
      · supp_cases hres
        exact Or.inr ⟨none, rfl, by simp⟩
      · supp_cases hres
        exact Or.inl rfl
  · cases hdec : decByte req.2 with
    | none =>
      simp only [hdec] at hres
      supp_cases hres
      exact Or.inl rfl
    | some code =>
      simp only [hdec] at hres
      split_ifs at hres
      · supp_cases hres
        exact Or.inr ⟨none, rfl, by simp⟩
      · supp_cases hres
        exact Or.inl rfl
      · supp_cases hres
        exact Or.inl rfl
  · supp_cases hres
    exact Or.inl rfl
  · supp_cases hres with ⟨reply, ⟨raw, _, rfl⟩, rfl⟩
    cases htake : List.take (ctBound a.1 req.2.length + 1) raw with
    | nil =>
      simp only [Decoder.option, List.isEmpty_nil, ↓reduceIte]
      exact Or.inl trivial
    | cons b bs =>
      simp only [Decoder.option, Decoder.bits, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.tail_cons]
      refine Or.inr ⟨some bs, rfl, ?_⟩
      have hlen : (b :: bs).length ≤ ctBound a.1 req.2.length + 1 :=
        htake ▸ List.length_take_le _ _
      enc_len at hlen ⊢
  · supp_cases hres
    exact Or.inl rfl

/-- **Uniform strict oracle-PPT certificate** for `strictKexToCIAdversary`. -/
theorem isOraclePPT_strictKexToCIAdversary
    {validMsg : ℕ → List Bool → Bool} {seqNonce : ℕ → ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hvalidP : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hseqP : ComputableInPolyTime (fun p : ℕ × ℕ => seqNonce p.1 p.2)
      (encProd encUnary encUnary) encBits)
    (hctP : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Bool (Option PrefixTruncClaim)}
    (hAdv : IsOraclePPT (encSilentOption encPrefixTruncClaim) adversary) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (strictKexToCIAdversary validMsg seqNonce ctBound adversary) := by
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  have _ := computableInPolyTime_findLogMismatch
  have hhandler : IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) encBool (encList (encSilentOption encBits)))
      (encProd encBits (encList (encSilentOption encBits)))
      (fun ((caller, req, log) : (ℕ × List Bool) × (Bool × List Bool) ×
          List (Option (List Bool))) =>
        strictKexToCIHandler (validMsg caller.1) (seqNonce caller.1) (ctBound caller.1)
          req log) := by
    realize_ppt [strictKexToCIHandler, encHandlerCall, isInitialKexPayloadMsg]
  have hbound : PolyBounded
      (fun p : (ℕ × List Bool) × List Bool =>
        (encProd (encProd encUnary encBits) encBits p).length)
      (fun ((n, _), w) => ctBound n w.length + 2) := by
    have hpb : ComputableInPolyTime
        (fun ((n, _), w) => ctBound n w.length + 2)
        (encProd (encProd encUnary encBits) encBits) encUnary := by
      realize_ppt
    simpa only [encUnary_apply, List.length_replicate] using hpb.polyBounded_length
  have _ := hAdv.run_interpret_preprocess_open_of_cons_le
    (input := encProd encUnary encBits) (operationEncoding := encBool)
    (entryEncoding := encSilentOption encBits)
    (handler := fun caller : ℕ × List Bool =>
      strictKexToCIHandler (validMsg caller.1) (seqNonce caller.1) (ctBound caller.1))
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => [])
    (entryBound := fun caller query => ctBound caller.1 query.length + 2)
    (by realize_ppt) hhandler (by realize_ppt) hbound
    (strictKexToCIHandler_cons_step validMsg seqNonce ctBound)
  realize_ppt [strictKexToCIAdversary, mkSSHForgery]

private def wordCipherOfSeqNonce
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (seqNonce : ℕ → List Bool) :
    NonceCipher (List Bool) (List Bool) Unit (List Bool) (Fin (2 ^ 32)) where
  encrypt k m _ j := E.encrypt k m [] (seqNonce j.val)
  decrypt k c _ j := E.decrypt k c [] (seqNonce j.val)

private theorem decryptPostNewKeysWordAux_eq_aux
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (seqNonce : ℕ → List Bool) (k : List Bool) (baseSeq : ℕ) :
    ∀ idx cs, decryptPostNewKeysWordAux E seqNonce k baseSeq idx cs =
      decryptPostNewKeysAux (wordCipherOfSeqNonce E seqNonce) k baseSeq idx cs
  | _, [] => rfl
  | idx, c :: cs => by
    simp only [decryptPostNewKeysWordAux, decryptPostNewKeysAux, wordCipherOfSeqNonce,
      postNewKeysSeq, decryptPostNewKeysWordAux_eq_aux E seqNonce k baseSeq (idx + 1) cs]

private def StrictKexInv (st : SSHPrefixTruncState) : Prop :=
  st.txState.mode = .strictKex ∧
  (st.txState.phase ≠ .postNewKeys → st.txMsgsRev = []) ∧
  (st.txState.phase = .postNewKeys →
    st.txMsgsRev.length ≤ 2 ^ 32 ∧ st.txState.seq = st.txMsgsRev.length % 2 ^ 32)

private def strictKexRep
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (seqNonce : ℕ → List Bool) (k : List Bool) (st : SSHPrefixTruncState) :
    List (Option (List Bool)) × IntCtxtState (List Bool) (List Bool) (List Bool) :=
  match st.txState.phase with
  | .preKexInit => ([], ⟨true, [], []⟩)
  | .inInitialKex => ([none], ⟨true, [], []⟩)
  | .postNewKeys =>
    let ms := st.txMsgsRev.reverse
    let log := (ms.mapIdx fun i m => some (E.encrypt k m [] (seqNonce i))).reverse ++ [none, none]
    let seen := (List.range ms.length).reverse.map seqNonce
    let ciLog := (ms.mapIdx fun i m =>
      Forgery.mk (E.encrypt k m [] (seqNonce i)) [] (seqNonce i)).reverse
    (log, ⟨true, seen, ciLog⟩)

private theorem honestCtAt_reverse_append_two (cs : List (List Bool)) (j : ℕ) :
    honestCtAt ((cs.map some).reverse ++ [none, none]) j = cs[j]? := by
  have hlen : ((cs.map some).reverse ++ [none, none]).length = cs.length + 2 := by simp
  by_cases hj : j < cs.length
  · have hidx : cs.length - 1 - j < (cs.map some).length := by simp; omega
    have hidxR : ((cs.map some).reverse ++ [none, none]).length - 3 - j = cs.length - 1 - j := by
      omega
    simp only [honestCtAt, show j + 2 < ((cs.map some).reverse ++ [none, none]).length by omega,
      ↓reduceIte, hidxR]
    rw [List.getElem?_append_left (by simpa using hidx), List.getElem?_reverse hidx]
    simp only [List.length_map, show cs.length - 1 - (cs.length - 1 - j) = j by omega,
      List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  · simp only [honestCtAt,
      show ¬ (j + 2 < ((cs.map some).reverse ++ [none, none]).length) by omega,
      ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hj)]

private theorem strictKexToCI_wins_of_prefixTruncWins
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validNonce : List Bool → Bool} {seqNonce : ℕ → List Bool} {k : List Bool}
    (hCorr : E.Correct)
    (hseqValid : ∀ j < 2 ^ 32, validNonce (seqNonce j) = true)
    (hseqInj : ∀ i j, i < 2 ^ 32 → j < 2 ^ 32 → seqNonce i = seqNonce j → i = j)
    {out : Option PrefixTruncClaim} {st : SSHPrefixTruncState} (hinv : StrictKexInv st)
    (hwin : sshPrefixTruncWins .strictKex E seqNonce k out st = true) :
    let rep := strictKexRep E seqNonce k st
    E.intCtxtWins validNonce k
      (out.bind fun claim =>
        (findLogMismatch rep.1 claim.rxCts).map fun p => ⟨p.1, [], seqNonce p.2⟩) rep.2 = true := by
  cases out with
  | none => simp [sshPrefixTruncWins] at hwin
  | some claim =>
    simp only [sshPrefixTruncWins] at hwin
    split_ifs at hwin with hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨hphase, _⟩, hrxLen⟩ := hcond
    cases hrx : runDirection (DirectionState.init .strictKex) (claim.initRx ++ [msgNewKeys]) with
    | none => simp [hrx] at hwin
    | some rxState =>
      simp only [hrx] at hwin
      have hrxZero := strictKex_run_ending_newKeys_seq_zero hrx
      subst hrxZero
      cases hdec : decryptPostNewKeysWordAux E seqNonce k 0 0 claim.rxCts with
      | none => simp [hdec] at hwin
      | some rxMsgs =>
        simp only [hdec, decide_eq_true_eq] at hwin
        obtain ⟨hmsLen, _⟩ := hinv.2.2 hphase
        set ms := st.txMsgsRev.reverse
        have hmsLe : ms.length ≤ 2 ^ 32 := by simpa only [ms, List.length_reverse] using hmsLen
        have hdecW : decryptPostNewKeys (wordCipherOfSeqNonce E seqNonce) k 0 claim.rxCts =
            some rxMsgs :=
          (decryptPostNewKeysWordAux_eq_aux E seqNonce k 0 0 claim.rxCts).symm.trans hdec
        obtain ⟨c', j, hfind, hnotRec, hisSome⟩ :=
          strictKex_prefixTruncation_yields_fresh_forgery (E := wordCipherOfSeqNonce E seqNonce)
            (fun k m _ j => hCorr k m [] (seqNonce j.val)) k (preTx := [msgKexInit])
            (stTx := { mode := .strictKex, phase := .postNewKeys, seq := 0 }) (by decide) hrx
            hmsLe hrxLen hdecW hwin
        obtain ⟨hj, _, _⟩ := findFirstCiphertextMismatch_eq_some hfind
        have hjLt : j < 2 ^ 32 := lt_trans hj hrxLen
        have hlogMap : (ms.mapIdx fun i m => some (E.encrypt k m [] (seqNonce i))) =
            (encryptPostNewKeys (wordCipherOfSeqNonce E seqNonce) k 0 ms).map some :=
          List.ext_getElem (by simp [encryptPostNewKeys]) fun i hi _ => by
            simp only [encryptPostNewKeys, wordCipherOfSeqNonce, List.getElem_mapIdx,
              List.getElem_map, postNewKeysSeq, Nat.zero_add,
              Nat.mod_eq_of_lt (lt_of_lt_of_le (by simpa using hi) hmsLe)]
        have hfindEq :
            findLogMismatch (strictKexRep E seqNonce k st).1 claim.rxCts = some (c', j) := by
          rw [← hfind]
          simp only [findLogMismatch, findFirstCiphertextMismatch, strictKexRep, hphase]
          rw [show (st.txMsgsRev.reverse.mapIdx fun i m => some (E.encrypt k m [] (seqNonce i))) =
            (encryptPostNewKeys (wordCipherOfSeqNonce E seqNonce) k 0 ms).map some from hlogMap]
          simp only [honestCtAt_reverse_append_two]
        have hnotIn : Forgery.mk c' [] (seqNonce j) ∉ (strictKexRep E seqNonce k st).2.log := by
          simp only [strictKexRep, hphase]
          rw [List.mem_reverse, List.mem_iff_getElem]
          rintro ⟨i, hi, hforg⟩
          have hiMs : i < ms.length := by simpa only [List.length_mapIdx] using hi
          rw [List.getElem_mapIdx] at hforg
          have hji : j = i := hseqInj j i hjLt (lt_of_lt_of_le hiMs hmsLe)
            (congrArg Forgery.nonce hforg).symm
          subst hji
          exact hnotRec (List.mem_iff_getElem.mpr
            ⟨j, by simpa [honestPostNewKeysRecords] using hiMs, by
              simp only [honestPostNewKeysRecords, List.getElem_mapIdx, wordCipherOfSeqNonce,
                postNewKeysSeq, Nat.zero_add, Nat.mod_eq_of_lt hjLt, Forgery.mk.injEq, and_true]
              exact congrArg Forgery.ct hforg⟩)
        simp only [wordCipherOfSeqNonce, postNewKeysSeq, Nat.zero_add,
          Nat.mod_eq_of_lt hjLt] at hisSome
        simp only [Option.bind_some, hfindEq, Option.map_some, intCtxtWins_some,
          hseqValid j hjLt, decide_eq_true hnotIn, hisSome]
        simp [strictKexRep, hphase]

private noncomputable def ciWordOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (k : List Bool) :
    Unit × List Bool → StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
  encQueryCodec.functionOracle (m := StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF)
    fun q s => ProbComp.eval (E.intCtxtOracle validMsg validNonce k q s)

private noncomputable def strictKexComposedOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (seqNonce : ℕ → List Bool) (ctBound : ℕ → ℕ)
    (k : List Bool) (q : Bool × List Bool)
    (state : List (Option (List Bool)) × IntCtxtState (List Bool) (List Bool) (List Bool)) :
    PMF (List Bool × List (Option (List Bool)) ×
      IntCtxtState (List Bool) (List Bool) (List Bool)) :=
  (ProbOracleComp.runWith (ciWordOracle E validMsg validNonce k)
    ((strictKexToCIHandler validMsg seqNonce ctBound q).run state.1) state.2).map
    fun ⟨⟨a, b⟩, c⟩ => (a, b, c)

private theorem strictKexInv_preserve
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg : List Bool → Bool) (seqNonce : ℕ → List Bool) (k : List Bool)
    (q : Bool × List Bool) (st : SSHPrefixTruncState) (hinv : StrictKexInv st)
    (ans : List Bool) (st' : SSHPrefixTruncState)
    (hmem : (ans, st') ∈
      (ProbComp.eval (sshPrefixTruncOracle E validMsg seqNonce k q st)).support) :
    StrictKexInv st' := by
  obtain ⟨hmode, hpre, hpost⟩ := hinv
  rcases q with ⟨ch, w⟩
  unfold sshPrefixTruncOracle at hmem
  cases ch with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hmem
    cases hphase : st.txState.phase with
    | postNewKeys =>
      simp only [hphase, beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hmem.2 ▸ ⟨hmode, hpre, hpost⟩
    | preKexInit | inInitialKex =>
      simp only [hphase, reduceCtorEq, beq_iff_eq, ↓reduceIte] at hmem
      cases hdec : decByte w with
      | none =>
        simp only [hdec, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hmem
        exact hmem.2 ▸ ⟨hmode, hpre, hpost⟩
      | some code =>
        simp only [hdec] at hmem
        cases hstep : stepDirection st.txState code with
        | none =>
          simp only [hstep, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at hmem
          exact hmem.2 ▸ ⟨hmode, hpre, hpost⟩
        | some tx' =>
          simp only [hstep, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          have hrev : st.txMsgsRev = [] := hpre (by simp [hphase])
          unfold stepDirection at hstep
          simp only [hphase, hmode] at hstep
          split_ifs at hstep <;> simp only [Option.some.injEq] at hstep
          all_goals
            subst hstep
            exact ⟨by simp, fun _ => hrev, fun h => by simp [hrev] at h ⊢⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    split_ifs at hmem with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨hphase, _⟩, hlt⟩ := hcond
      obtain ⟨_, hseq⟩ := hpost hphase
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      refine ⟨hmode, fun hne => absurd hphase hne, fun _ => ?_⟩
      simp only [List.length_cons, seqNext, seqMod, hseq, Nat.mod_eq_of_lt hlt]
      exact ⟨Nat.succ_le_of_lt hlt, trivial⟩
    · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      exact hmem.2 ▸ ⟨hmode, hpre, hpost⟩

private theorem strictKexRep_step
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ProbComp (List Bool)} {validMsg validNonce : List Bool → Bool}
    {seqNonce : ℕ → List Bool} {ctBound : ℕ → ℕ}
    (hseqValid : ∀ j < 2 ^ 32, validNonce (seqNonce j) = true)
    (hseqInj : ∀ i j, i < 2 ^ 32 → j < 2 ^ 32 → seqNonce i = seqNonce j → i = j)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce ctBound)
    {k : List Bool} (hk : k ∈ (ProbComp.eval sampleKey).support)
    (q : Bool × List Bool) (st : SSHPrefixTruncState) (hinv : StrictKexInv st) :
    (ProbComp.eval (sshPrefixTruncOracle E validMsg seqNonce k q st)).map
        (fun (a, s') => (a, strictKexRep E seqNonce k s')) =
      strictKexComposedOracle E validMsg validNonce seqNonce ctBound k q
        (strictKexRep E seqNonce k st) := by
  obtain ⟨hmode, hpre, hpost⟩ := hinv
  rcases q with ⟨ch, w⟩
  unfold sshPrefixTruncOracle strictKexComposedOracle strictKexToCIHandler
  cases ch with
  | false =>
    cases hphase : st.txState.phase with
    | postNewKeys => simp [strictKexRep, StateT.run, hphase, runWith_norm]
    | preKexInit =>
      cases decByte w with
      | none => simp [strictKexRep, StateT.run, hphase, runWith_norm]
      | some code =>
        by_cases hki : code = msgKexInit <;>
          simp [strictKexRep, StateT.run, hphase, stepDirection, hmode, hki, runWith_norm]
    | inInitialKex =>
      have hrev : st.txMsgsRev = [] := hpre (by simp [hphase])
      cases decByte w with
      | none => simp [strictKexRep, StateT.run, hphase, runWith_norm]
      | some code =>
        by_cases hnk : code = msgNewKeys
        · simp [strictKexRep, StateT.run, hphase, stepDirection, hmode, hrev, hnk, runWith_norm]
        · by_cases hpay : isInitialKexPayloadMsg code = true <;>
            simp [strictKexRep, StateT.run, hphase, stepDirection, hmode, hnk, hpay, runWith_norm]
  | true =>
    cases hphase : st.txState.phase with
    | preKexInit | inInitialKex => simp [strictKexRep, StateT.run, hphase, runWith_norm]
    | postNewKeys =>
      obtain ⟨_, hseq⟩ := hpost hphase
      set cts := st.txMsgsRev.reverse.mapIdx fun i m => some (E.encrypt k m [] (seqNonce i))
      have hge2 : 2 ≤ (cts.reverse ++ [none, none]).length := by simp
      have hsub : (cts.reverse ++ [none, none]).length - 2 = st.txMsgsRev.length := by simp [cts]
      by_cases hvalid : validMsg w = true ∧ st.txMsgsRev.length < 2 ^ 32
      · obtain ⟨hvm, hlt⟩ := hvalid
        have hseqEq : st.txState.seq = st.txMsgsRev.length := by rw [hseq, Nat.mod_eq_of_lt hlt]
        have hfresh : seqNonce st.txMsgsRev.length ∉
            (List.range st.txMsgsRev.length).reverse.map seqNonce := by
          simp only [List.mem_map, List.mem_reverse, List.mem_range, not_exists, not_and]
          exact fun j hj heq => Nat.ne_of_lt hj (hseqInj j _ (lt_trans hj hlt) hlt heq)
        have hqDec : encQueryCodec.decodeQuery
            ((), delimit w ++ delimit [] ++ seqNonce st.txMsgsRev.length) =
            some ⟨w, [], seqNonce st.txMsgsRev.length⟩ := by
          rw [List.append_assoc]
          exact NonceCipher.decodeEncQuery_encEncQuery ⟨w, [], seqNonce st.txMsgsRev.length⟩
        have htake := take_encSilentOption_some_of_le (hct k hk w []
          (seqNonce st.txMsgsRev.length) hvm (hseqValid st.txMsgsRev.length hlt))
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hphase, beq_self_eq_true, hvm,
          hlt, decide_true, Bool.and_self, hseqEq, strictKexRep, cts, hge2, hsub, StateT.run,
          Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ciWordOracle,
          ProbComp.eval_pure, PMF.pure_map]
        rw [encQueryCodec.functionOracle_stateT_of_some _ hqDec]
        simp only [intCtxtOracle, hvm, hseqValid st.txMsgsRev.length hlt, List.length_reverse,
          hfresh, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte, pmf_norm,
          encQueryCodec, Prod.map_apply, id_eq, htake, (Decoder.option Decoder.bits).decode_enc,
          List.reverse_cons, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil,
          List.reverse_append, List.reverse_nil, List.nil_append, List.cons_append,
          List.length_append, List.length_singleton, List.range_succ, List.map_cons, Nat.zero_add]
      · simp only [strictKexRep, StateT.run, hphase, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, cts, hge2, hsub, decide_true, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq, hvalid, runWith_norm, ProbComp.eval_pure, PMF.pure_map]

/-- **Concrete 1-to-1 Strict KEX prefix-truncation immunity bound**:
for every `NonceCipher.Correct` cipher `E`, valid injective sequence-number nonce map `seqNonce`,
ciphertext length bound `ctBound n`, and adaptive adversary `adversary`, the winning probability
in `sshPrefixTruncGame .strictKex` is at most the single-forgery `INT-CTXT` winning probability of
`strictKexToCIAdversary` in `NonceCipher.ciGame`. -/
theorem succProbability_sshPrefixTruncGame_strictKex_le
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (seqNonce : ℕ → ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool (Option PrefixTruncClaim)) (n : ℕ)
    (hCorr : E.Correct)
    (hseqValid : ∀ j < 2 ^ 32, validNonce (seqNonce n j) = true)
    (hseqInj : ∀ i j, i < 2 ^ 32 → j < 2 ^ 32 → seqNonce n i = seqNonce n j → i = j)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctBound n)) :
    Game.succProbability
        (ProbComp.eval (sshPrefixTruncGame .strictKex E sampleKey validMsg (seqNonce n)
          (adversary n []))) ≤
      Game.succProbability
        (ProbComp.eval (E.ciGame sampleKey validMsg validNonce
          (strictKexToCIAdversary (fun _ => validMsg) seqNonce ctBound adversary n []))) := by
  apply Game.succProbability_mono
  rw [eval_sshPrefixTruncGame, ciGame, eval_intCtxtExperiment, strictKexToCIAdversary]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun k hk => ?_
  rw [encQueryCodec.runWith_adapt, ProbOracleComp.runWith_bind]
  change _ ≤ ((ProbOracleComp.runWith (ciWordOracle E validMsg validNonce k) _ _).bind _).map _ true
  rw [ProbOracleComp.runWith_run_interpret]
  let sshO := fun q s => ProbComp.eval (sshPrefixTruncOracle E validMsg (seqNonce n) k q s)
  let st₀ : SSHPrefixTruncState := ⟨DirectionState.init .strictKex, []⟩
  have hinv₀ : StrictKexInv st₀ :=
    ⟨rfl, fun _ => rfl, fun h => by simp [st₀, DirectionState.init] at h⟩
  have hinvRun := ProbOracleComp.runWith_invariant sshO StrictKexInv
    (strictKexInv_preserve E validMsg (seqNonce n) k) (adversary n []) st₀ hinv₀
  have hsim := ProbOracleComp.runWith_map_state_of_invariant sshO
    (strictKexComposedOracle E validMsg validNonce (seqNonce n) (ctBound n) k)
    (strictKexRep E (seqNonce n) k) StrictKexInv
    (strictKexInv_preserve E validMsg (seqNonce n) k)
    (strictKexRep_step hseqValid hseqInj hct hk) (adversary n []) st₀ hinv₀
  change _ ≤ (((ProbOracleComp.runWith
      (strictKexComposedOracle E validMsg validNonce (seqNonce n) (ctBound n) k)
      (adversary n []) (strictKexRep E (seqNonce n) k st₀)).map
      (fun ⟨a, b, c⟩ => ((a, b), c))).bind _).map _ true
  rw [← hsim]
  simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, runWith_norm, PMF.pure_map,
    Function.comp_def]
  change (ProbOracleComp.runWith sshO (adversary n []) st₀).bind _ true ≤
    (ProbOracleComp.runWith sshO (adversary n []) st₀).bind _ true
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st⟩ hmem => ?_
  by_cases hw : sshPrefixTruncWins .strictKex E (seqNonce n) k out st = true
  · have hw' : E.intCtxtWins validNonce k
        (out.bind fun a =>
          Option.map (mkSSHForgery seqNonce n)
            (findLogMismatch (strictKexRep E (seqNonce n) k st).1 a.rxCts))
        (strictKexRep E (seqNonce n) k st).2 = true :=
      strictKexToCI_wins_of_prefixTruncWins hCorr hseqValid hseqInj (hinvRun out st hmem) hw
    simp only [Function.comp_apply, hw, hw', le_rfl]
  · simp [Bool.eq_false_iff.mpr hw]

/-- **Asymptotic Strict KEX prefix-truncation immunity theorem**:
under standard `NonceCipher.CiphertextIntegrity` ([BonehShoup2023], Section 9.5, Attack Game 9.3,
printed p. 379), every `NonceCipher.Correct` cipher family with polynomial-time valid injective
32-bit sequence-number nonces and ciphertext length bound achieves `SSHPrefixTruncSecure .strictKex`
against all uniform strict oracle-PPT adversaries, in the fixed-negotiation (downgrade-free
`KEXINIT` via exchange-hash authentication) single-epoch (no-rekeying) model. -/
theorem sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {seqNonce : ℕ → ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hCorr : ∀ n, (E n).Correct)
    (hvalidP : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hseqP : ComputableInPolyTime (fun p : ℕ × ℕ => seqNonce p.1 p.2)
      (encProd encUnary encUnary) encBits)
    (hctP : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hseqValid : ∀ n, ∀ j < 2 ^ 32, validNonce n (seqNonce n j) = true)
    (hseqInj : ∀ n i j, i < 2 ^ 32 → j < 2 ^ 32 → seqNonce n i = seqNonce n j → i = j)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hCI : CiphertextIntegrity E sampleKey validMsg validNonce) :
    SSHPrefixTruncSecure .strictKex E sampleKey validMsg seqNonce := by
  refine Game.Indistinguishable.of_negligible_succProbability fun adversary hAdv => ?_
  have hNeg := hCI.negligible
    (strictKexToCIAdversary validMsg seqNonce ctBound adversary)
    (isOraclePPT_strictKexToCIAdversary hvalidP hseqP hctP hAdv)
  refine negligible_of_le hNeg fun n => ?_
  simpa only [strictKexToCIAdversary] using
    succProbability_sshPrefixTruncGame_strictKex_le (E n) (sampleKey n) (validMsg n) (validNonce n)
      seqNonce ctBound adversary n (hCorr n) (hseqValid n) (hseqInj n) (hct n)

end Cslib.Crypto.Protocols.SSH
