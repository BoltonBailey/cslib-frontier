/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Protocols.HashSig.Common
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindSum
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Winternitz One-Time Signatures Plus (WOTS+, RFC 8391 Section 3.1)

This module formalizes the RFC 8391 Section 3.1 WOTS+ one-time signature scheme over
`List Cslib.Crypto.Byte`, together with its concrete one-time `EUF-CMA` security reduction,
fixed-parameter `IsPPTOn` efficiency certificates, and a checked two-query key-reuse attack:

1. **Parameters, checksum, and incomparability:** `WOTSParams` (general `n > 0`, `logW ∣ 8`,
   covering `w ∈ {4, 16}` as well as `w ∈ {2, 256}`), `wotsMsgDigits` (reusing
   `Cslib.Crypto.SLHDSA.base2b`), `wotsChecksum`, `wotsChecksumBytes`, `msgWithChecksum`, and
   checksum incomparability (`exists_msgWithChecksum_lt`,
   `exists_msgBytesWithChecksum_lt`).
2. **Keyed and bitmasked chaining and scheme completeness:** `WOTSHashSpec`, `chainStep` (reusing
   `Cslib.Crypto.xorBytes` and `encodeADRS`), `chain`, `wotsGenPK`,
   `wotsSign`, `wotsPKFromSig`, `wotsVerify`, and honest completeness (`wotsVerify_wotsSign`).
3. **One-time `EUF-CMA` reduction:** explicit two-stage game (`wotsOneTimeEufCmaGame`),
   seed-dependent iterated-chain single-step inversion game and reduction
   (`wotsChainInversionGame`, `wotsChainInverter`), seed-dependent iterated-chain second-preimage
   game and reduction (`wotsChainSecondPreimageGame`, `wotsChainSecondPreimageFinder`; for `t ≥ 1`
   the target node is a `t`-fold `seed`-dependent iterate and `(seed, sk)` is given to the solver,
   so the corresponding hardness assumption is not implied by commit-before-key `TCR` or
   seed-independent `M-SPR`: it implies `t = 0` `M-SPR`, and is incomparable with commit-before-key
   `TCR` and full-level `M-SPR`), concrete bound (`wotsPlus_oneTime_eufCma_bound`), and
   fixed-parameter `IsPPTOn` certificates (`isPPTOn_wotsChainInverter`,
   `isPPTOn_wotsChainSecondPreimageFinder`).
4. **Checked state-reuse attack witness (`wotsPlus_reuse_attack_advantage_one`):** an explicit
   two-query chosen-message adversary querying `zeroMsg` (`0x00^n`) and `maxMsg` (`0xff^n`) under
   the same WOTS+ key recovers the full secret key and deterministically forges a valid signature on
   `freshMsg` (`0x01 || 0x00^{n-1}`) with exact `Game.succProbability = 1` and `Game.advantage = 1`
   against `PMF.pure false`.

## References

* A. Huelsing, D. Butin, S. Gazdag, J. Rijneveld, and A. Mohaisen, *XMSS: eXtended Merkle
  Signature Scheme*, IETF RFC 8391 (May 2018), Sections 2.5–2.6 and 3.1.
* [NIST, *Stateless Hash-Based Digital Signature Standard*, Sections 4.4 and 5][NISTFIPS205]
  (for the shared `base2b` bit-slicing layer).
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.BitString Cslib.Crypto
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. RFC 8391 Section 3.1 parameters, checksum, and incomparability -/

/-- RFC 8391 Section 3.1.1 WOTS+ parameter set (`n > 0`, `logW ∣ 8`, covering `w ∈ {4, 16}` as well
as `w ∈ {2, 256}`). -/
structure WOTSParams where
  /-- Message-digest and hash-element length `n` in bytes (`0 < n`). -/
  n : ℕ
  /-- Bit width `log₂(w)` per base-`w` digit (`logW ∈ {1, 2, 4, 8}`). -/
  logW : ℕ
  /-- Positive byte length. -/
  n_pos : 0 < n
  /-- Positive digit width. -/
  logW_pos : 0 < logW
  /-- Digit width divides 8 so `base_w` aligns cleanly with bytes. -/
  logW_dvd_eight : logW ∣ 8
  /-- Total chain count fits inside the 32-bit RFC 8391 `chainAddress` word. -/
  len_lt : (8 * n / logW) +
    (Nat.log (2 ^ logW) ((8 * n / logW) * (2 ^ logW - 1)) + 1) < 2 ^ 32

namespace WOTSParams

/-- Winternitz parameter `w = 2 ^ logW` (`w ∈ {4, 16}` in RFC 8391 Section 3.1.1). -/
@[expose] def w (p : WOTSParams) : ℕ := 2 ^ p.logW

/-- Number of message chains `len₁ = 8 * n / logW` (RFC 8391 Section 3.1.1). -/
@[expose] def len₁ (p : WOTSParams) : ℕ := 8 * p.n / p.logW

/-- Number of checksum chains `len₂ = ⌊log_w(len₁ * (w - 1))⌋ + 1` (RFC 8391 Section 3.1.1). -/
@[expose] def len₂ (p : WOTSParams) : ℕ := Nat.log p.w (p.len₁ * (p.w - 1)) + 1

/-- Total number of WOTS+ chains `len = len₁ + len₂` (RFC 8391 Section 3.1.1). -/
abbrev len (p : WOTSParams) : ℕ := p.len₁ + p.len₂

/-- `2 ≤ p.w` for every WOTS+ parameter set. -/
theorem two_le_w (p : WOTSParams) : 2 ≤ p.w := by
  have := p.logW_pos
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ p.logW := Nat.pow_le_pow_right (by decide) this

private theorem logW_le_eight (p : WOTSParams) : p.logW ≤ 8 :=
  Nat.le_of_dvd (by decide) p.logW_dvd_eight

private theorem w_le_256 (p : WOTSParams) : p.w ≤ 256 :=
  Nat.pow_le_pow_right (by decide) p.logW_le_eight

/-- `p.len₁ * p.logW = 8 * p.n`. -/
theorem len₁_mul_logW (p : WOTSParams) : p.len₁ * p.logW = 8 * p.n :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_left p.logW_dvd_eight p.n)

/-- `0 < p.len₁`. -/
theorem len₁_pos (p : WOTSParams) : 0 < p.len₁ := by
  have hm := p.len₁_mul_logW
  have hn := p.n_pos
  by_contra h
  have h0 : p.len₁ = 0 := by omega
  rw [h0, Nat.zero_mul] at hm
  omega

/-- `0 < p.len`. -/
theorem len_pos (p : WOTSParams) : 0 < p.len :=
  Nat.add_pos_left p.len₁_pos _

/-- `0 < p.w - 1`. -/
theorem w_sub_one_pos (p : WOTSParams) : 0 < p.w - 1 := by
  have := p.two_le_w
  omega

/-- Number of bytes needed to serialize the left-aligned checksum (`⌈len₂ * logW / 8⌉`). -/
@[expose] def csumBytes (p : WOTSParams) : ℕ := (p.len₂ * p.logW) ⌈/⌉ 8

/-- Left-shift bit padding for the checksum (`8 * csumBytes - len₂ * logW`, RFC 8391 Sections
3.1.5-3.1.6, Algorithms 5-6). -/
@[expose] def csumShift (p : WOTSParams) : ℕ := 8 * p.csumBytes - p.len₂ * p.logW

private theorem len₂_mul_logW_add_csumShift (p : WOTSParams) :
    p.len₂ * p.logW + p.csumShift = 8 * p.csumBytes := by
  have hle : p.len₂ * p.logW ≤ 8 * p.csumBytes := by
    have h := (ceilDiv_le_iff_le_mul (by decide : 0 < 8)).mp (le_refl p.csumBytes)
    linarith
  unfold csumShift
  omega

/-- Any chain position `x ≤ p.w - 1` fits strictly below `2 ^ 32`. -/
theorem chain_bound (p : WOTSParams) {x : ℕ} (h : x ≤ p.w - 1) : x < 2 ^ 32 := by
  have hw := p.w_le_256
  omega

/-- Standard RFC 8391 `WOTS+` parameter set with `n = 32, w = 16` (`len₁ = 64, len₂ = 3,
len = 67`). -/
@[expose] def sha256W16 : WOTSParams :=
  ⟨32, 4, by decide, by decide, by decide, by decide⟩

/-- Standard RFC 8391 `WOTS+` parameter set with `n = 32, w = 4` (`len₁ = 128, len₂ = 5,
len = 133`). -/
@[expose] def sha256W4 : WOTSParams :=
  ⟨32, 2, by decide, by decide, by decide, by decide⟩

end WOTSParams

private example :
    WOTSParams.sha256W16.w = 16 ∧ WOTSParams.sha256W16.len₁ = 64 ∧
      WOTSParams.sha256W16.len₂ = 3 ∧ WOTSParams.sha256W16.len = 67 ∧
    WOTSParams.sha256W4.w = 4 ∧ WOTSParams.sha256W4.len₁ = 128 ∧
      WOTSParams.sha256W4.len₂ = 5 ∧ WOTSParams.sha256W4.len = 133 := by
  decide

/-- Extract `params.len₁` base-`w` message digits from an `n`-byte message (`base_w`, RFC 8391
Algorithm 1). -/
@[expose] def wotsMsgDigits (params : WOTSParams) (msg : List Byte) (h : msg.length = params.n) :
    Fin params.len₁ → Fin params.w :=
  SLHDSA.base2b msg params.logW params.len₁ (by
    unfold SLHDSA.Base2bInput
    rw [params.len₁_mul_logW, h, ceilDiv_le_iff_le_mul (by decide : 0 < 8), Nat.mul_comm])

/-- RFC 8391 Sections 3.1.5-3.1.6 (Algorithms 5-6) WOTS+ complement checksum
`∑_{i=0}^{len₁-1} (w - 1 - msg[i])`. -/
@[expose] def wotsChecksum (params : WOTSParams) (d : Fin params.len₁ → Fin params.w) : ℕ :=
  ∑ i : Fin params.len₁, (params.w - 1 - (d i).val)

/-- The WOTS+ checksum fits strictly inside `params.w ^ params.len₂`. -/
theorem wotsChecksum_lt (params : WOTSParams) (d : Fin params.len₁ → Fin params.w) :
    wotsChecksum params d < params.w ^ params.len₂ :=
  complementChecksum_lt params.two_le_w d

/-- Left-shifted big-endian byte encoding of the WOTS+ checksum (RFC 8391 Algorithm 5/6). -/
@[expose] def wotsChecksumBytes (params : WOTSParams) (d : Fin params.len₁ → Fin params.w) :
    List Byte :=
  (natToFixedBytesBE params.csumBytes (wotsChecksum params d * 2 ^ params.csumShift)).toList

/-- Base-`w` digits of the WOTS+ checksum extracted via `base_w` (RFC 8391 Algorithm 5/6). -/
@[expose] def wotsChecksumDigits (params : WOTSParams) (d : Fin params.len₁ → Fin params.w) :
    Fin params.len₂ → Fin params.w :=
  SLHDSA.base2b (wotsChecksumBytes params d) params.logW params.len₂ (by
    unfold SLHDSA.Base2bInput wotsChecksumBytes
    rw [FixedBytes.length_toList]
    exact le_refl _)

/-- The weighted base-`w` sum of `wotsChecksumDigits` recovers `wotsChecksum` exactly. -/
theorem sum_wotsChecksumDigits (params : WOTSParams) (d : Fin params.len₁ → Fin params.w) :
    ∑ j : Fin params.len₂, (wotsChecksumDigits params d j).val *
        params.w ^ (params.len₂ - 1 - j.val) = wotsChecksum params d := by
  have hc : wotsChecksum params d < 2 ^ (params.len₂ * params.logW) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact wotsChecksum_lt params d
  exact sum_base2b_natToFixedBytesBE hc params.len₂_mul_logW_add_csumShift _

/-- Full `len = len₁ + len₂` base-`w` digit vector `(msg || csum)` for a message digit vector
`d`. -/
@[expose] def msgWithChecksum (params : WOTSParams) (d : Fin params.len₁ → Fin params.w) :
    Fin params.len → Fin params.w :=
  Fin.append d (wotsChecksumDigits params d)

/-- Full `len = len₁ + len₂` base-`w` digit vector for an `n`-byte message `msg`. -/
@[expose] def msgBytesWithChecksum (params : WOTSParams) (msg : List Byte)
    (h : msg.length = params.n) : Fin params.len → Fin params.w :=
  msgWithChecksum params (wotsMsgDigits params msg h)

/-- **WOTS+ checksum incomparability (digit vectors)**: for any two distinct valid base-`w` message
vectors `m₁ ≠ m₂`, there exists a chain position `i` where `msgWithChecksum` on `m₂` is strictly
smaller than `msgWithChecksum` on `m₁`. -/
theorem exists_msgWithChecksum_lt (params : WOTSParams)
    {m₁ m₂ : Fin params.len₁ → Fin params.w} (hne : m₁ ≠ m₂) :
    ∃ i : Fin params.len,
      (msgWithChecksum params m₂ i).val < (msgWithChecksum params m₁ i).val :=
  exists_append_lt_of_checksum hne
    (sum_wotsChecksumDigits params m₁) (sum_wotsChecksumDigits params m₂)

/-- **WOTS+ checksum incomparability (byte messages)**: for any two distinct `n`-byte messages
`m₁ ≠ m₂`, there exists a chain position `i` where `msgBytesWithChecksum` on `m₂` is strictly
smaller than `msgBytesWithChecksum` on `m₁`. -/
theorem exists_msgBytesWithChecksum_lt (params : WOTSParams)
    {m₁ m₂ : List Byte} (h₁ : m₁.length = params.n) (h₂ : m₂.length = params.n) (hne : m₁ ≠ m₂) :
    ∃ i : Fin params.len,
      (msgBytesWithChecksum params m₂ h₂ i).val < (msgBytesWithChecksum params m₁ h₁ i).val := by
  refine exists_msgWithChecksum_lt params fun h => hne ?_
  exact base2b_injective_of_mul_eq (h₁.trans h₂.symm)
    (by rw [params.len₁_mul_logW, h₁]) h

/-! ### 2. Keyed and bitmasked WOTS+ chaining, keygen, signing, verification, and completeness -/

/-- Abstract RFC 8391 Section 3.1.1 WOTS+ hash primitives (`F` and `PRF`) with exact `n`-byte
output lengths. -/
structure WOTSHashSpec where
  /-- Output and key byte length `n`. -/
  n : ℕ
  /-- Keyed chaining function `F(KEY, M)` mapping `n`-byte `KEY` and `n`-byte `M` to `n` bytes. -/
  f : List Byte → List Byte → List Byte
  /-- Pseudorandom function `PRF(SEED, ADRS)` mapping `n`-byte `SEED` and 32-byte `ADRS` to `n`
  bytes. -/
  prf : List Byte → List Byte → List Byte
  /-- `f` outputs `n` bytes on `n`-byte inputs. -/
  f_length : ∀ key msg, key.length = n → msg.length = n → (f key msg).length = n
  /-- `prf` outputs `n` bytes on an `n`-byte key and a 32-byte encoded `ADRS`. -/
  prf_length : ∀ key adrs, key.length = n → adrs.length = 32 → (prf key adrs).length = n

/-- Single keyed and bitmasked WOTS+ chaining step (RFC 8391 Algorithm 2): derives
`KEY = PRF(SEED, ADRS[km=0])` and `BM = PRF(SEED, ADRS[km=1])` at hash address `pos`, then outputs
`F(KEY, x ⊕ BM)`. -/
@[expose] def chainStep (spec : WOTSHashSpec) (seed : List Byte) (adrs : ADRS)
    (pos : Fin (2 ^ 32)) (x : List Byte) : List Byte :=
  let a := adrs.setHashAddress pos
  let key := spec.prf seed (encodeADRS (a.setKeyAndMask 0))
  let bm := spec.prf seed (encodeADRS (a.setKeyAndMask 1))
  spec.f key (xorBytes x bm)

/-- `chainStep` preserves `spec.n`-byte length whenever `seed` and `x` have length `spec.n`. -/
@[simp, scoped grind =] theorem chainStep_length (spec : WOTSHashSpec) {seed x : List Byte}
    (hseed : seed.length = spec.n) (hx : x.length = spec.n) (adrs : ADRS) (pos : Fin (2 ^ 32)) :
    (chainStep spec seed adrs pos x).length = spec.n := by
  refine spec.f_length _ _ (spec.prf_length _ _ hseed (encodeADRS_length _)) ?_
  rw [xorBytes_length, hx, spec.prf_length _ _ hseed (encodeADRS_length _), min_self]

/-- RFC 8391 Algorithm 2 (`chain(X, start, steps, SEED, ADRS)`): iterates `chainStep` for hash
addresses `start, ..., start + steps - 1`. -/
@[expose] def chain (spec : WOTSHashSpec) (x : List Byte) (start steps : ℕ)
    (seed : List Byte) (adrs : ADRS) (h : start + steps < 2 ^ 32) : List Byte :=
  match steps with
  | 0 => x
  | s + 1 =>
      chainStep spec seed adrs ⟨start + s, by omega⟩
        (chain spec x start s seed adrs (by omega))

/-- A zero-step chain is the identity. -/
@[simp, scoped grind =] theorem chain_zero (spec : WOTSHashSpec) (x : List Byte) (start : ℕ)
    (seed : List Byte) (adrs : ADRS) (h : start + 0 < 2 ^ 32) :
    chain spec x start 0 seed adrs h = x := rfl

private theorem chain_succ (spec : WOTSHashSpec) (x : List Byte) (start s : ℕ)
    (seed : List Byte) (adrs : ADRS) (h : start + (s + 1) < 2 ^ 32) :
    chain spec x start (s + 1) seed adrs h =
      chainStep spec seed adrs ⟨start + s, by omega⟩
        (chain spec x start s seed adrs (by omega)) := rfl

/-- Adjacent WOTS+ chain segments compose identically. -/
theorem chain_add (spec : WOTSHashSpec) (x : List Byte) (start s t : ℕ)
    (seed : List Byte) (adrs : ADRS) (h : start + (s + t) < 2 ^ 32) :
    chain spec (chain spec x start s seed adrs (by omega)) (start + s) t seed adrs (by omega) =
      chain spec x start (s + t) seed adrs h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [chain_succ, ih (by omega)]
    refine Eq.trans ?_ (chain_succ spec x start (s + t) seed adrs h).symm
    simp only [Nat.add_assoc]

/-- `chain` preserves `spec.n`-byte length whenever `seed` and `x` have length `spec.n`. -/
theorem chain_length (spec : WOTSHashSpec) {x seed : List Byte}
    (hx : x.length = spec.n) (hseed : seed.length = spec.n) (start steps : ℕ)
    (adrs : ADRS) (h : start + steps < 2 ^ 32) :
    (chain spec x start steps seed adrs h).length = spec.n := by
  induction steps with
  | zero => exact hx
  | succ s ih => exact chainStep_length spec hseed (ih (by omega)) _ _

/-- Set the chain address in `adrs` to `i : Fin params.len`. -/
@[expose] def wotsChainADRS (params : WOTSParams) (adrs : ADRS) (i : Fin params.len) : ADRS :=
  adrs.setChainAddress ⟨i.val, lt_trans i.isLt params.len_lt⟩

/-- RFC 8391 Algorithm 4 (`WOTS_genPK`): chains every secret-key block `sk i` for `w - 1` steps. -/
@[expose] def wotsGenPK (spec : WOTSHashSpec) (params : WOTSParams)
    (sk : Fin params.len → List Byte) (seed : List Byte) (adrs : ADRS) :
    Fin params.len → List Byte := fun i =>
  chain spec (sk i) 0 (params.w - 1) seed (wotsChainADRS params adrs i)
    (params.chain_bound (by omega))

/-- RFC 8391 Algorithm 5 (`WOTS_sign`): chains each `sk i` by the corresponding `msg || csum`
digit. -/
@[expose] def wotsSign (spec : WOTSHashSpec) (params : WOTSParams)
    (sk : Fin params.len → List Byte) (msg : List Byte) (hmsg : msg.length = params.n)
    (seed : List Byte) (adrs : ADRS) : Fin params.len → List Byte := fun i =>
  let d := (msgBytesWithChecksum params msg hmsg i).val
  chain spec (sk i) 0 d seed (wotsChainADRS params adrs i)
    (params.chain_bound (by have := (msgBytesWithChecksum params msg hmsg i).isLt; omega))

/-- RFC 8391 Algorithm 6 (`WOTS_pkFromSig`): finishes each chain from `sig i` for the remaining
`w - 1 - d` steps. -/
@[expose] def wotsPKFromSig (spec : WOTSHashSpec) (params : WOTSParams)
    (sig : Fin params.len → List Byte) (msg : List Byte) (hmsg : msg.length = params.n)
    (seed : List Byte) (adrs : ADRS) : Fin params.len → List Byte := fun i =>
  let d := (msgBytesWithChecksum params msg hmsg i).val
  chain spec (sig i) d (params.w - 1 - d) seed (wotsChainADRS params adrs i)
    (params.chain_bound (by have := (msgBytesWithChecksum params msg hmsg i).isLt; omega))

/-- Total WOTS+ verifier: checks `msg.length = params.n`, every signature block has length
`params.n`, and `wotsPKFromSig` matches `pk`. -/
@[expose] def wotsVerify (spec : WOTSHashSpec) (params : WOTSParams)
    (pk : Fin params.len → List Byte) (msg : List Byte)
    (sig : Fin params.len → List Byte) (seed : List Byte) (adrs : ADRS) : Bool :=
  if hmsg : msg.length = params.n then
    decide ((∀ i : Fin params.len, (sig i).length = params.n) ∧
      wotsPKFromSig spec params sig msg hmsg seed adrs = pk)
  else
    false

private theorem wotsSign_length (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n)
    {sk : Fin params.len → List Byte} (hsk : ∀ i, (sk i).length = params.n)
    {msg seed : List Byte} (hmsg : msg.length = params.n) (hseed : seed.length = params.n)
    (adrs : ADRS) (i : Fin params.len) :
    (wotsSign spec params sk msg hmsg seed adrs i).length = params.n :=
  (chain_length spec (by rw [hspec]; exact hsk i) (by rw [hspec]; exact hseed) 0 _
    (wotsChainADRS params adrs i) _).trans hspec

/-- `wotsSign` depends on the message bytes only, independent of the length proof. -/
theorem wotsSign_congr_msg (spec : WOTSHashSpec) (params : WOTSParams)
    (sk : Fin params.len → List Byte) {m₁ m₂ : List Byte}
    (h₁ : m₁.length = params.n) (h₂ : m₂.length = params.n) (heq : m₁ = m₂)
    (seed : List Byte) (adrs : ADRS) :
    wotsSign spec params sk m₁ h₁ seed adrs = wotsSign spec params sk m₂ h₂ seed adrs := by
  subst heq; rfl

/-- `wotsPKFromSig` depends on the message bytes only, independent of the length proof. -/
theorem wotsPKFromSig_congr_msg (spec : WOTSHashSpec) (params : WOTSParams)
    (sig : Fin params.len → List Byte) {m₁ m₂ : List Byte}
    (h₁ : m₁.length = params.n) (h₂ : m₂.length = params.n) (heq : m₁ = m₂)
    (seed : List Byte) (adrs : ADRS) :
    wotsPKFromSig spec params sig m₁ h₁ seed adrs =
      wotsPKFromSig spec params sig m₂ h₂ seed adrs := by
  subst heq; rfl

/-- Reconstructing the WOTS+ public key from an honest `wotsSign` signature recovers `wotsGenPK`
without requiring length side conditions on `seed` or `sk`. -/
theorem wotsPKFromSig_wotsSign (spec : WOTSHashSpec) (params : WOTSParams)
    (sk : Fin params.len → List Byte) {msg : List Byte} (hmsg : msg.length = params.n)
    (seed : List Byte) (adrs : ADRS) :
    wotsPKFromSig spec params (wotsSign spec params sk msg hmsg seed adrs) msg hmsg seed adrs =
      wotsGenPK spec params sk seed adrs := by
  funext i
  simp only [wotsPKFromSig, wotsSign, wotsGenPK]
  have hd : (msgBytesWithChecksum params msg hmsg i).val ≤ params.w - 1 := by
    have := (msgBytesWithChecksum params msg hmsg i).isLt; omega
  have hsum : (msgBytesWithChecksum params msg hmsg i).val +
      (params.w - 1 - (msgBytesWithChecksum params msg hmsg i).val) = params.w - 1 := by omega
  have hadd := chain_add spec (sk i) 0 (msgBytesWithChecksum params msg hmsg i).val
    (params.w - 1 - (msgBytesWithChecksum params msg hmsg i).val) seed
    (wotsChainADRS params adrs i) (params.chain_bound (by omega))
  simpa only [Nat.zero_add, hsum] using hadd

/-- `wotsVerify` returns `true` whenever `msg` and every signature element have length `params.n`
and `wotsPKFromSig` reproduces `pk`. -/
theorem wotsVerify_of_pkFromSig_eq {spec : WOTSHashSpec} {params : WOTSParams}
    {pk : Fin params.len → List Byte} {msg : List Byte} {hmsg : msg.length = params.n}
    {sig : Fin params.len → List Byte} {seed : List Byte} {adrs : ADRS}
    (hpk : wotsPKFromSig spec params sig msg hmsg seed adrs = pk)
    (hsig : ∀ i, (sig i).length = params.n) :
    wotsVerify spec params pk msg sig seed adrs = true := by
  simp only [wotsVerify, hmsg, ↓reduceDIte, decide_eq_true_eq]
  exact ⟨hsig, hpk⟩

/-- **WOTS+ completeness**: every honest signature produced by `wotsSign` verifies under
`wotsVerify`. -/
theorem wotsVerify_wotsSign (spec : WOTSHashSpec) (params : WOTSParams) (hspec : spec.n = params.n)
    {sk : Fin params.len → List Byte} (hsk : ∀ i, (sk i).length = params.n)
    {msg seed : List Byte} (hmsg : msg.length = params.n) (hseed : seed.length = params.n)
    (adrs : ADRS) :
    wotsVerify spec params (wotsGenPK spec params sk seed adrs) msg
      (wotsSign spec params sk msg hmsg seed adrs) seed adrs = true :=
  wotsVerify_of_pkFromSig_eq (wotsPKFromSig_wotsSign spec params sk hmsg seed adrs)
    (wotsSign_length spec params hspec hsk hmsg hseed adrs)

/-! ### 3. One-time EUF-CMA reduction for WOTS+ (explicit reductions + PPT witnesses) -/

/-- Typed `FixedBytes`-level WOTS+ chaining wrapper preserving `FixedBytes params.n`. -/
@[expose] def wotsChainFixed (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (x : FixedBytes params.n) (start steps : ℕ)
    (seed : FixedBytes params.n) (adrs : ADRS) (h : start + steps < 2 ^ 32) :
    FixedBytes params.n :=
  FixedBytes.ofListExact (chain spec x.toList start steps seed.toList adrs h)
    ((chain_length spec (by rw [FixedBytes.length_toList, hspec])
      (by rw [FixedBytes.length_toList, hspec]) start steps adrs h).trans hspec)

/-- `toList` of `wotsChainFixed` equals `chain`. -/
@[simp] theorem toList_wotsChainFixed (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (x : FixedBytes params.n) (start steps : ℕ)
    (seed : FixedBytes params.n) (adrs : ADRS) (h : start + steps < 2 ^ 32) :
    (wotsChainFixed spec params hspec x start steps seed adrs h).toList =
      chain spec x.toList start steps seed.toList adrs h :=
  FixedBytes.toList_ofListExact _ _

/-- Typed `FixedBytes`-level WOTS+ key generation (`wotsGenPK` on `FixedBytes params.n`). -/
@[expose] def wotsGenPKFixed (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (sk : Fin params.len → FixedBytes params.n)
    (seed : FixedBytes params.n) (adrs : ADRS) : Fin params.len → FixedBytes params.n := fun i =>
  wotsChainFixed spec params hspec (sk i) 0 (params.w - 1) seed (wotsChainADRS params adrs i)
    (params.chain_bound (by omega))

/-- Typed `FixedBytes`-level WOTS+ signing (`wotsSign` on `FixedBytes params.n`). -/
@[expose] def wotsSignFixed (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (sk : Fin params.len → FixedBytes params.n)
    (msg seed : FixedBytes params.n) (adrs : ADRS) :
    Fin params.len → FixedBytes params.n := fun i =>
  let d := (msgBytesWithChecksum params msg.toList (FixedBytes.length_toList msg) i).val
  wotsChainFixed spec params hspec (sk i) 0 d seed (wotsChainADRS params adrs i)
    (params.chain_bound (by
      have := (msgBytesWithChecksum params msg.toList (FixedBytes.length_toList msg) i).isLt
      omega))

/-- A two-stage one-time chosen-message forger against WOTS+: `chooseMsg` selects one `n`-byte
message and saved state from `(pk, seed)`, and `forge` outputs `(m*, σ*)` after receiving the
honest signature `σ₁`. -/
structure WOTSOneTimeForger (params : WOTSParams) (State : Type) where
  /-- Stage 1: given `(pk, seed)`, choose a message `m₁` to be signed and save `state`. -/
  chooseMsg : (Fin params.len → FixedBytes params.n) → FixedBytes params.n →
    ProbComp (FixedBytes params.n × State)
  /-- Stage 2: given `(pk, seed, state, σ₁)`, output a forgery `(m*, σ*)`. -/
  forge : (Fin params.len → FixedBytes params.n) → FixedBytes params.n → State →
    (Fin params.len → FixedBytes params.n) →
    ProbComp (FixedBytes params.n × (Fin params.len → FixedBytes params.n))

/-- Fixed-parameter `IsPPTOn` admissibility for both stages of a `WOTSOneTimeForger` at fixed
`params`. -/
structure WOTSOneTimeForger.IsPPT {params : WOTSParams} {State : Type}
    (encState : State ↪ List Bool) (A : WOTSOneTimeForger params State) : Prop where
  /-- Stage 1 is strict PPT on `(pk, seed)`. -/
  chooseMsg : IsPPTOn (encProd (encFixedBytesVec params.len params.n) (encFixedBytes params.n))
    (encProd (encFixedBytes params.n) encState) (fun p => A.chooseMsg p.1 p.2)
  /-- Stage 2 is strict PPT on `(pk, seed, state, σ₁)`. -/
  forge : IsPPTOn
    (encProd (encFixedBytesVec params.len params.n)
      (encProd (encFixedBytes params.n)
        (encProd encState (encFixedBytesVec params.len params.n))))
    (encProd (encFixedBytes params.n) (encFixedBytesVec params.len params.n))
    (fun p => A.forge p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- One-time EUF-CMA experiment for WOTS+ at fixed `adrs`. Samples uniform `seed` and `sk`,
answers `A`'s single `n`-byte signing query `m₁`, and accepts iff `A` outputs a fresh `m* ≠ m₁`
whose signature verifies under `wotsVerify`. -/
@[expose] noncomputable def wotsOneTimeEufCmaGame (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (adrs : ADRS) {State : Type}
    (A : WOTSOneTimeForger params State) : Game :=
  ProbComp.eval do
    let seed ← sampleFixedBytes params.n
    let sk ← sampleFixedBytesVec params.len params.n
    let pk := wotsGenPKFixed spec params hspec sk seed adrs
    let (m₁, st) ← A.chooseMsg pk seed
    let σ₁ := wotsSignFixed spec params hspec sk m₁ seed adrs
    let (mStar, σStar) ← A.forge pk seed st σ₁
    return decide (mStar ≠ m₁) &&
      wotsVerify spec params (toByteListVec pk) mStar.toList (toByteListVec σStar) seed.toList adrs

/-- Challenge input for the WOTS+ chain-step inversion game: `(seed, chainIdx, stepIdx, target)`
where `target = chain(sk₀, 0, stepIdx + 1)`. -/
structure WOTSInversionChallenge (params : WOTSParams) where
  /-- Public seed `SEED`. -/
  seed : FixedBytes params.n
  /-- Target chain index `i`. -/
  chainIdx : Fin params.len
  /-- Target step index `k` (`target` sits at height `k + 1`). -/
  stepIdx : Fin (params.w - 1)
  /-- Target node `chain(sk₀, 0, k + 1)`. -/
  target : FixedBytes params.n
  deriving DecidableEq

/-- Framed encoding of `WOTSInversionChallenge`. -/
enc_structure encWOTSInversionChallenge (params : WOTSParams) : WOTSInversionChallenge params where
  seed : (encFixedBytes params.n),
  chainIdx : (encFinEnum (Fin params.len)),
  stepIdx : (encFinEnum (Fin (params.w - 1))),
  target : (encFixedBytes params.n)

private theorem finite_wotsInversionChallenge (params : WOTSParams) :
    Finite (WOTSInversionChallenge params) :=
  Finite.of_injective
    (fun ch : WOTSInversionChallenge params => (ch.seed, ch.chainIdx, ch.stepIdx, ch.target))
    fun a b h => by cases a; cases b; simp_all

/-- Seed-dependent iterated-chain single-step inversion game for WOTS+: given
`(seed, i, k, chain(sk₀, 0, k + 1))` for uniform `seed`, `i`, `k`, and `sk₀` (where for `k ≥ 1`
the target sits on a `(k + 1)`-fold `seed`-dependent `chainStep` iterate), output any `n`-byte
preimage `u` with `chainStep(seed, adrs_i, k, u) = target`. -/
@[expose] noncomputable def wotsChainInversionGame (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (adrs : ADRS)
    (B : WOTSInversionChallenge params → ProbComp (FixedBytes params.n)) : Game :=
  letI : Nonempty (Fin params.len) := ⟨⟨0, params.len_pos⟩⟩
  letI : Nonempty (Fin (params.w - 1)) := ⟨⟨0, params.w_sub_one_pos⟩⟩
  ProbComp.eval do
    let seed ← sampleFixedBytes params.n
    let i ← ProbComp.uniform (Fin params.len)
    let k ← ProbComp.uniform (Fin (params.w - 1))
    let sk₀ ← sampleFixedBytes params.n
    let target := wotsChainFixed spec params hspec sk₀ 0 (k.val + 1) seed
      (wotsChainADRS params adrs i) (params.chain_bound (by omega))
    let u ← B ⟨seed, i, k, target⟩
    return decide (chainStep spec seed.toList (wotsChainADRS params adrs i)
      ⟨k.val, params.chain_bound (by omega)⟩ u.toList = target.toList)

/-- Candidate iterated-chain second preimage for WOTS+ chains: `(chainIdx, stepIdx, altInput)`. -/
structure WOTSChainSecondPreimageClaim (params : WOTSParams) where
  /-- Chain index `i`. -/
  chainIdx : Fin params.len
  /-- Step index `t < w - 1`. -/
  stepIdx : Fin (params.w - 1)
  /-- Alternative `n`-byte input `y ≠ x_{i,t}` colliding under `chainStep`. -/
  altInput : FixedBytes params.n
  deriving DecidableEq

/-- Framed encoding of `WOTSChainSecondPreimageClaim`. -/
enc_structure encWOTSChainSecondPreimageClaim (params : WOTSParams) :
    WOTSChainSecondPreimageClaim params where
  chainIdx : (encFinEnum (Fin params.len)),
  stepIdx : (encFinEnum (Fin (params.w - 1))),
  altInput : (encFixedBytes params.n)

/-- Seed-dependent iterated-chain second-preimage game for WOTS+ chains (with
`hspec : spec.n = params.n` preventing spurious mask-truncation length mismatches): given uniform
`seed` and uniform secret chain starts `sk`, find `(i, t, y)` with `y ≠ x_{i,t}` and
`chainStep(y) = chainStep(x_{i,t})` where `x_{i,t} = chain(sk[i], 0, t, seed, adrs_i)`.
Note that for `t ≥ 1`, `x_{i,t}` already depends on `seed` and `B` receives `(seed, sk)`, so the
corresponding hardness assumption is not implied by commit-before-key `TCR` or seed-independent
`M-SPR` (it implies `t = 0` `M-SPR`, and is incomparable with commit-before-key `TCR` and
full-level `M-SPR`). -/
@[expose] noncomputable def wotsChainSecondPreimageGame (spec : WOTSHashSpec) (params : WOTSParams)
    (_hspec : spec.n = params.n) (adrs : ADRS)
    (B : FixedBytes params.n × (Fin params.len → FixedBytes params.n) →
      ProbComp (WOTSChainSecondPreimageClaim params)) : Game :=
  ProbComp.eval do
    let seed ← sampleFixedBytes params.n
    let sk ← sampleFixedBytesVec params.len params.n
    let claim ← B (seed, sk)
    let a := wotsChainADRS params adrs claim.chainIdx
    let xt := chain spec (sk claim.chainIdx).toList 0 claim.stepIdx.val seed.toList a
      (params.chain_bound (by omega))
    let pos : Fin (2 ^ 32) := ⟨claim.stepIdx.val, params.chain_bound (by omega)⟩
    return decide (claim.altInput.toList ≠ xt ∧
      chainStep spec seed.toList a pos claim.altInput.toList =
        chainStep spec seed.toList a pos xt)

/-- Find the first step `t ∈ [start, start + steps)` where `y` and `x` differ yet map to the same
next node under `chainStep`. -/
@[expose] def findChainCollision (spec : WOTSHashSpec) (seed : List Byte) (adrs : ADRS)
    (x y : List Byte) (start steps : ℕ) (_ : start + steps < 2 ^ 32) :
    Option (ℕ × List Byte) :=
  (findIterChainCollision (extendStep (chainStep spec seed adrs)) x y start steps).map
    fun (t, _, yt) => (t, yt)

private theorem chain_eq_iterChain (spec : WOTSHashSpec) (x : List Byte) (start steps : ℕ)
    (seed : List Byte) (adrs : ADRS) (h : start + steps < 2 ^ 32) :
    chain spec x start steps seed adrs h =
      iterChain (extendStep (chainStep spec seed adrs)) x start steps := by
  induction steps with
  | zero => rfl
  | succ s ih =>
    simp only [chain, iterChain, extendStep_of_lt _ (show start + s < 2 ^ 32 by omega), ih]

/-- Explicit WOTS+ chain-step inversion reduction `B_inv(A)`: samples independent starts for all
other chains, plants `ch.target` at `(ch.chainIdx, ch.stepIdx + 1)`, runs `A`, and whenever `A`
queries `m₁` at height `ch.stepIdx + 1` and forges backwards on `ch.chainIdx`, advances
`σ*[ch.chainIdx]` to height `ch.stepIdx` to invert `chainStep`. -/
@[expose] noncomputable def wotsChainInverter (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (adrs : ADRS) {State : Type}
    (A : WOTSOneTimeForger params State) :
    WOTSInversionChallenge params → ProbComp (FixedBytes params.n) := fun ch => do
  let otherSK ← sampleFixedBytesVec params.len params.n
  let pk := Function.update (wotsGenPKFixed spec params hspec otherSK ch.seed adrs) ch.chainIdx
    (wotsChainFixed spec params hspec ch.target (ch.stepIdx.val + 1)
      (params.w - 1 - (ch.stepIdx.val + 1)) ch.seed (wotsChainADRS params adrs ch.chainIdx)
      (params.chain_bound (by omega)))
  let (m₁, st) ← A.chooseMsg pk ch.seed
  let d₁ := msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁)
  if (d₁ ch.chainIdx).val = ch.stepIdx.val + 1 then
    let σ₁ := Function.update (wotsSignFixed spec params hspec otherSK m₁ ch.seed adrs)
      ch.chainIdx ch.target
    let (mStar, σStar) ← A.forge pk ch.seed st σ₁
    let dStar :=
      (msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar) ch.chainIdx).val
    return (if hlt : dStar ≤ ch.stepIdx.val then
      wotsChainFixed spec params hspec (σStar ch.chainIdx) dStar (ch.stepIdx.val - dStar)
        ch.seed (wotsChainADRS params adrs ch.chainIdx) (params.chain_bound (by omega))
    else zeroFixedBytes params.n)
  else return zeroFixedBytes params.n

/-- Deterministic WOTS+ iterated-chain second-preimage extractor from
`(seed, sk, m₁, m*, σ*)`. -/
@[expose] def wotsExtractChainSecondPreimage (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (adrs : ADRS) (seed : FixedBytes params.n)
    (sk : Fin params.len → FixedBytes params.n) (m₁ mStar : FixedBytes params.n)
    (σStar : Fin params.len → FixedBytes params.n) : WOTSChainSecondPreimageClaim params :=
  let fallback : WOTSChainSecondPreimageClaim params :=
    ⟨⟨0, params.len_pos⟩, ⟨0, params.w_sub_one_pos⟩, zeroFixedBytes params.n⟩
  let d₁ := msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁)
  let dStar := msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar)
  match firstBackwardsDigit d₁ dStar with
  | none => fallback
  | some i =>
    let a := wotsChainADRS params adrs i
    let xAt := (wotsSignFixed spec params hspec sk m₁ seed adrs i).toList
    let yAt := chain spec (σStar i).toList (dStar i).val ((d₁ i).val - (dStar i).val) seed.toList a
      (params.chain_bound (by have := (d₁ i).isLt; have := (dStar i).isLt; omega))
    match findChainCollision spec seed.toList a xAt yAt (d₁ i).val (params.w - 1 - (d₁ i).val)
        (params.chain_bound (by have := (d₁ i).isLt; omega)) with
    | some (t, yt) =>
        if ht : t < params.w - 1 then
          if hlen : yt.length = params.n then ⟨i, ⟨t, ht⟩, FixedBytes.ofListExact yt hlen⟩
          else fallback
        else fallback
    | none => fallback

/-- Explicit WOTS+ iterated-chain second-preimage reduction `B_sp(A)`: runs `A` with the
challenger's `(seed, sk)` and applies `wotsExtractChainSecondPreimage` to extract a colliding chain
step. -/
@[expose] def wotsChainSecondPreimageFinder (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (adrs : ADRS) {State : Type}
    (A : WOTSOneTimeForger params State) :
    FixedBytes params.n × (Fin params.len → FixedBytes params.n) →
      ProbComp (WOTSChainSecondPreimageClaim params) := fun ⟨seed, sk⟩ => do
  let pk := wotsGenPKFixed spec params hspec sk seed adrs
  let (m₁, st) ← A.chooseMsg pk seed
  let σ₁ := wotsSignFixed spec params hspec sk m₁ seed adrs
  let (mStar, σStar) ← A.forge pk seed st σ₁
  return wotsExtractChainSecondPreimage spec params hspec adrs seed sk m₁ mStar σStar

/-- **Soundness of `wotsExtractChainSecondPreimage`**: whenever a valid WOTS+ signature `σStar` on
`mStar` has a backwards digit at the first backwards index `i₀` and diverges from the honest chain
at height `d₁(i₀)`, `wotsExtractChainSecondPreimage` outputs a winning iterated-chain second
preimage. -/
private theorem wotsExtractChainSecondPreimage_wins_of_diverging {spec : WOTSHashSpec}
    {params : WOTSParams} {hspec : spec.n = params.n} {adrs : ADRS}
    {seed m₁ mStar : FixedBytes params.n} {sk σStar : Fin params.len → FixedBytes params.n}
    (hver : wotsVerify spec params (toByteListVec (wotsGenPKFixed spec params hspec sk seed adrs))
      mStar.toList (toByteListVec σStar) seed.toList adrs = true)
    {i₀ : Fin params.len}
    (hfind : firstBackwardsDigit
      (msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁))
      (msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar)) = some i₀)
    (hlt : (msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar) i₀).val <
      (msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁) i₀).val)
    (hdiv : chain spec (σStar i₀).toList
        (msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar) i₀).val
        ((msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁) i₀).val -
          (msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar) i₀).val)
        seed.toList (wotsChainADRS params adrs i₀)
        (params.chain_bound (by
          have := (msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁) i₀).isLt
          have :=
            (msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar) i₀).isLt
          omega)) ≠
      (wotsSignFixed spec params hspec sk m₁ seed adrs i₀).toList) :
    let claim := wotsExtractChainSecondPreimage spec params hspec adrs seed sk m₁ mStar σStar
    let a := wotsChainADRS params adrs claim.chainIdx
    let xt := chain spec (sk claim.chainIdx).toList 0 claim.stepIdx.val seed.toList a
      (params.chain_bound (by omega))
    let pos : Fin (2 ^ 32) := ⟨claim.stepIdx.val, params.chain_bound (by omega)⟩
    claim.altInput.toList ≠ xt ∧
      chainStep spec seed.toList a pos claim.altInput.toList =
        chainStep spec seed.toList a pos xt := by
  simp only [wotsVerify, FixedBytes.length_toList, ↓reduceDIte, decide_eq_true_eq] at hver
  set d₁ := (msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁) i₀).val
  set dStar := (msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar) i₀).val
  set a := wotsChainADRS params adrs i₀
  set step := extendStep (chainStep spec seed.toList a)
  have hd₁_lt := (msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁) i₀).isLt
  have hlen : ∀ b : FixedBytes params.n, b.toList.length = spec.n :=
    fun b => (FixedBytes.length_toList b).trans hspec.symm
  have hP := extendStep_preserves (f := chainStep spec seed.toList a)
    (P := fun b => b.length = spec.n) (fun p _ hb => chainStep_length spec (hlen seed) hb a p)
  have hxEq : (wotsSignFixed spec params hspec sk m₁ seed adrs i₀).toList =
      iterChain step (sk i₀).toList 0 d₁ := by
    simp only [wotsSignFixed, toList_wotsChainFixed, chain_eq_iterChain, step, a, d₁]
  obtain ⟨t, xt, yt, hlo, hhi, hfc, hxt, hyt, hytNe, hytStep⟩ :=
    findIterChainCollision_spec
      (by simpa only [chain_eq_iterChain, hxEq] using hdiv)
      (iterChain_same_end (Nat.le_of_lt hlt) (Nat.le_sub_one_of_lt hd₁_lt) (by
        simpa only [wotsPKFromSig, toByteListVec, wotsGenPKFixed, toList_wotsChainFixed,
          chain_eq_iterChain] using congrFun hver.2 i₀))
  have hytLen : yt.length = spec.n := hyt ▸
    iterChain_preserves hP (iterChain_preserves hP (hlen _) dStar (d₁ - dStar)) d₁ (t - d₁)
  have hclaim : wotsExtractChainSecondPreimage spec params hspec adrs seed sk m₁ mStar σStar =
      WOTSChainSecondPreimageClaim.mk i₀ ⟨t, by omega⟩
        (FixedBytes.ofListExact yt (hytLen.trans hspec)) := by
    simp only [wotsExtractChainSecondPreimage, findChainCollision, hfind, hxEq, chain_eq_iterChain]
    dsimp only [step, a, d₁, dStar] at hfc ⊢
    simp only [hfc, Option.map_some, show t < params.w - 1 by omega, hytLen.trans hspec,
      ↓reduceDIte]
  rw [hxt, iterChain_zero_sub step _ hlo, ← chain_eq_iterChain (h := params.chain_bound (by omega))]
    at hytNe hytStep
  simp only [extendStep_of_lt _ (params.chain_bound (x := t) (by omega))] at hytStep
  simpa only [hclaim, FixedBytes.toList_ofListExact] using ⟨hytNe, hytStep⟩

private def wotsInvHit (spec : WOTSHashSpec) (params : WOTSParams) (adrs : ADRS)
    (seed : FixedBytes params.n) (sk : Fin params.len → FixedBytes params.n)
    (i : Fin params.len) (k : Fin (params.w - 1)) (mStar : FixedBytes params.n)
    (σStar : Fin params.len → FixedBytes params.n) : Bool :=
  let dStar := (msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar) i).val
  if hlt : dStar ≤ k.val then
    decide (chainStep spec seed.toList (wotsChainADRS params adrs i)
        ⟨k.val, params.chain_bound (by omega)⟩
        (chain spec (σStar i).toList dStar (k.val - dStar) seed.toList
          (wotsChainADRS params adrs i) (params.chain_bound (by omega))) =
      chain spec (sk i).toList 0 (k.val + 1) seed.toList (wotsChainADRS params adrs i)
        (params.chain_bound (by omega)))
  else
    decide (chainStep spec seed.toList (wotsChainADRS params adrs i)
        ⟨k.val, params.chain_bound (by omega)⟩ (zeroFixedBytes params.n).toList =
      chain spec (sk i).toList 0 (k.val + 1) seed.toList (wotsChainADRS params adrs i)
        (params.chain_bound (by omega)))

private theorem eval_wotsChainInversionGame_wotsChainInverter (spec : WOTSHashSpec)
    {params : WOTSParams} (hspec : spec.n = params.n) (adrs : ADRS) {State : Type}
    (A : WOTSOneTimeForger params State) :
    letI : Nonempty (Fin params.len) := ⟨⟨0, params.len_pos⟩⟩
    letI : Nonempty (Fin (params.w - 1)) := ⟨⟨0, params.w_sub_one_pos⟩⟩
    wotsChainInversionGame spec params hspec adrs (wotsChainInverter spec params hspec adrs A) =
    ProbComp.eval (do
      let seed ← sampleFixedBytes params.n
      let sk ← sampleFixedBytesVec params.len params.n
      let pk := wotsGenPKFixed spec params hspec sk seed adrs
      let (m₁, st) ← A.chooseMsg pk seed
      let i ← ProbComp.uniform (Fin params.len)
      let k ← ProbComp.uniform (Fin (params.w - 1))
      if (msgBytesWithChecksum params m₁.toList
          (FixedBytes.length_toList m₁) i).val = k.val + 1 then
        let σ₁ := wotsSignFixed spec params hspec sk m₁ seed adrs
        let (mStar, σStar) ← A.forge pk seed st σ₁
        return wotsInvHit spec params adrs seed sk i k mStar σStar
      else
        return decide (chainStep spec seed.toList (wotsChainADRS params adrs i)
            ⟨k.val, params.chain_bound (by omega)⟩ (zeroFixedBytes params.n).toList =
          chain spec (sk i).toList 0 (k.val + 1) seed.toList (wotsChainADRS params adrs i)
            (params.chain_bound (by omega)))) := by
  let : Nonempty (Fin params.len) := ⟨⟨0, params.len_pos⟩⟩
  let : Nonempty (Fin (params.w - 1)) := ⟨⟨0, params.w_sub_one_pos⟩⟩
  simp only [wotsChainInversionGame, wotsChainInverter, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform]
  refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
  pmf_hoist (PMF.uniformOfFintype (Fin (params.w - 1)))
  pmf_hoist (PMF.uniformOfFintype (Fin params.len))
  simp only [PMF.bind_bind]
  refine eval_uniform_pair_sampleVec_update fun i k sk₀ otherSK => ?_
  set sk := Function.update otherSK i sk₀
  set target := wotsChainFixed spec params hspec sk₀ 0 (k.val + 1) seed
    (wotsChainADRS params adrs i) (params.chain_bound (by omega))
  have hupd : ∀ {f : Fin params.len → FixedBytes params.n} {v}
      (g : Fin params.len → FixedBytes params.n),
      v.toList = (g i).toList → (∀ j, j ≠ i → f j = g j) → Function.update f i v = g :=
    fun g hv hne => funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact FixedBytes.toList_injective (by simpa only [Function.update_self] using hv)
      · simp only [Function.update_of_ne hj, hne j hj]
  rw [hupd (wotsGenPKFixed spec params hspec sk seed adrs) (by
      simpa only [wotsGenPKFixed, sk, target, Function.update_self, toList_wotsChainFixed,
        Nat.zero_add, show k.val + 1 + (params.w - 1 - (k.val + 1)) = params.w - 1 by omega] using
        chain_add spec sk₀.toList 0 (k.val + 1) (params.w - 1 - (k.val + 1)) seed.toList
          (wotsChainADRS params adrs i) (params.chain_bound (by omega)))
    (fun j hj => by simp only [wotsGenPKFixed, sk, Function.update_of_ne hj])]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨m₁, st⟩ _ => ?_
  by_cases hhit : (msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁) i).val =
      k.val + 1
  · simp only [hhit, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
    rw [hupd (wotsSignFixed spec params hspec sk m₁ seed adrs) (by
        simp only [wotsSignFixed, sk, target, Function.update_self, toList_wotsChainFixed, hhit])
      (fun j hj => by simp only [wotsSignFixed, sk, Function.update_of_ne hj])]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨mStar, σStar⟩ _ => ?_
    by_cases hlt : (msgBytesWithChecksum params mStar.toList
        (FixedBytes.length_toList mStar) i).val ≤ k.val <;>
      simp only [hlt, ↓reduceDIte, wotsInvHit, PMF.pure_bind, target, toList_wotsChainFixed, sk,
        Function.update_self]
  · simp only [hhit, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, target, toList_wotsChainFixed,
      sk, Function.update_self]

/-- **Concrete WOTS+ one-time EUF-CMA reduction**: for every two-stage one-time forger `A`,
the probability of forging a fresh WOTS+ signature is bounded by `len * (w - 1)` times the
iterated-chain single-step inversion probability of `wotsChainInverter A` plus the iterated-chain
second-preimage probability of `wotsChainSecondPreimageFinder A`. -/
theorem wotsPlus_oneTime_eufCma_bound (spec : WOTSHashSpec) {params : WOTSParams}
    (hspec : spec.n = params.n) (adrs : ADRS) {State : Type}
    (A : WOTSOneTimeForger params State) :
    Game.succProbability (wotsOneTimeEufCmaGame spec params hspec adrs A) ≤
      ((params.len * (params.w - 1) : ℕ) : ℝ≥0) *
        Game.succProbability (wotsChainInversionGame spec params hspec adrs
          (wotsChainInverter spec params hspec adrs A)) +
      Game.succProbability (wotsChainSecondPreimageGame spec params hspec adrs
        (wotsChainSecondPreimageFinder spec params hspec adrs A)) := by
  let : Nonempty (Fin params.len) := ⟨⟨0, params.len_pos⟩⟩
  let : Nonempty (Fin (params.w - 1)) := ⟨⟨0, params.w_sub_one_pos⟩⟩
  refine succProbability_le_natMul_add ?_
  rw [eval_wotsChainInversionGame_wotsChainInverter]
  simp only [wotsOneTimeEufCmaGame, wotsChainSecondPreimageGame, wotsChainSecondPreimageFinder,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_le_mul_add _ _ _ _ _ _ fun seed =>
    PMF.bind_apply_le_mul_add _ _ _ _ _ _ fun sk =>
      PMF.bind_apply_le_mul_add _ _ _ _ _ _ fun ⟨m₁, st⟩ => ?_
  simp_rw [apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_pure_le_double_fin_guard_add (k := params.len) (m := params.w - 1) _ _ _ _ _ _
    fun ⟨mStar, σStar⟩ hwin => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
  obtain ⟨i₀, hfind, hlt₀⟩ := exists_firstBackwardsDigit_eq_some
    (exists_msgBytesWithChecksum_lt params (FixedBytes.length_toList m₁)
      (FixedBytes.length_toList mStar) fun h => hwin.1 (FixedBytes.toList_injective h.symm))
  set d₁ := (msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁) i₀).val
  set dStar := (msgBytesWithChecksum params mStar.toList (FixedBytes.length_toList mStar) i₀).val
  have hd₁_lt := (msgBytesWithChecksum params m₁.toList (FixedBytes.length_toList m₁) i₀).isLt
  by_cases heq : chain spec (σStar i₀).toList dStar (d₁ - dStar)
      seed.toList (wotsChainADRS params adrs i₀) (params.chain_bound (by omega)) =
      (wotsSignFixed spec params hspec sk m₁ seed adrs i₀).toList
  · refine Or.inl ⟨i₀, ⟨d₁ - 1, by omega⟩, by change d₁ = d₁ - 1 + 1; omega, ?_⟩
    simp only [wotsInvHit, dStar, show dStar ≤ d₁ - 1 by omega, ↓reduceDIte, decide_eq_true_eq,
      chain_eq_iterChain]
    have hstep := iterChain_step_of_eq hlt₀
      (by simpa only [chain_eq_iterChain, wotsSignFixed, toList_wotsChainFixed] using heq)
    rw [extendStep_of_lt _ (params.chain_bound (by omega))] at hstep
    simpa only [d₁, dStar] using hstep
  · exact Or.inr
      (decide_eq_true (wotsExtractChainSecondPreimage_wins_of_diverging hwin.2 hfind hlt₀ heq))

/-- **Fixed-parameter `IsPPTOn` efficiency certificate for `wotsChainInverter`**.
For fixed `params`, the finite-domain WOTS+ chaining, public-key, and signing maps are certified
via `ComputableInPolyTime.of_finite` (lookup-table / non-uniform in `params`), combined with the
adversary's fixed-parameter `IsPPTOn` certificate `hA`. -/
theorem isPPTOn_wotsChainInverter (spec : WOTSHashSpec) {params : WOTSParams}
    (hspec : spec.n = params.n) (adrs : ADRS) {State : Type} {encState : State ↪ List Bool}
    {A : WOTSOneTimeForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encWOTSInversionChallenge params) (encFixedBytes params.n)
      (wotsChainInverter spec params hspec adrs A) := by
  have := finite_wotsInversionChallenge params
  have := isPPTOn_sampleFixedBytesVec (encWOTSInversionChallenge params) params.len params.n
  have := hA.chooseMsg
  have := hA.forge
  have : ComputableInPolyTime
      (fun p : WOTSInversionChallenge params × (Fin params.len → FixedBytes params.n) =>
        Function.update (wotsGenPKFixed spec params hspec p.2 p.1.seed adrs) p.1.chainIdx
          (wotsChainFixed spec params hspec p.1.target (p.1.stepIdx.val + 1)
            (params.w - 1 - (p.1.stepIdx.val + 1)) p.1.seed
            (wotsChainADRS params adrs p.1.chainIdx) (params.chain_bound (by omega))))
      (encProd (encWOTSInversionChallenge params) (encFixedBytesVec params.len params.n))
      (encFixedBytesVec params.len params.n) := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : WOTSInversionChallenge params × (Fin params.len → FixedBytes params.n) ×
          FixedBytes params.n =>
        Function.update (wotsSignFixed spec params hspec p.2.1 p.2.2 p.1.seed adrs)
          p.1.chainIdx p.1.target)
      (encProd (encWOTSInversionChallenge params)
        (encProd (encFixedBytesVec params.len params.n) (encFixedBytes params.n)))
      (encFixedBytesVec params.len params.n) := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : WOTSInversionChallenge params × FixedBytes params.n =>
        decide ((msgBytesWithChecksum params p.2.toList (FixedBytes.length_toList p.2)
          p.1.chainIdx).val = p.1.stepIdx.val + 1))
      (encProd (encWOTSInversionChallenge params) (encFixedBytes params.n)) encBool :=
    ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : WOTSInversionChallenge params × FixedBytes params.n ×
          (Fin params.len → FixedBytes params.n) =>
        if hlt : (msgBytesWithChecksum params p.2.1.toList
            (FixedBytes.length_toList p.2.1) p.1.chainIdx).val ≤ p.1.stepIdx.val then
          wotsChainFixed spec params hspec (p.2.2 p.1.chainIdx)
            (msgBytesWithChecksum params p.2.1.toList (FixedBytes.length_toList p.2.1)
              p.1.chainIdx).val
            (p.1.stepIdx.val - (msgBytesWithChecksum params p.2.1.toList
              (FixedBytes.length_toList p.2.1) p.1.chainIdx).val)
            p.1.seed (wotsChainADRS params adrs p.1.chainIdx) (params.chain_bound (by omega))
        else zeroFixedBytes params.n)
      (encProd (encWOTSInversionChallenge params)
        (encProd (encFixedBytes params.n) (encFixedBytesVec params.len params.n)))
      (encFixedBytes params.n) := ComputableInPolyTime.of_finite _
  unfold wotsChainInverter
  dsimp only
  realize_ppt

/-- **Fixed-parameter `IsPPTOn` efficiency certificate for `wotsChainSecondPreimageFinder`**.
For fixed `params`, the finite-domain WOTS+ keygen, signing, and collision-extraction maps are
certified via `ComputableInPolyTime.of_finite` (non-uniform in `params`), combined with the
adversary's fixed-parameter `IsPPTOn` certificate `hA`. -/
theorem isPPTOn_wotsChainSecondPreimageFinder (spec : WOTSHashSpec) {params : WOTSParams}
    (hspec : spec.n = params.n) (adrs : ADRS) {State : Type} {encState : State ↪ List Bool}
    {A : WOTSOneTimeForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encProd (encFixedBytes params.n) (encFixedBytesVec params.len params.n))
      (encWOTSChainSecondPreimageClaim params)
      (wotsChainSecondPreimageFinder spec params hspec adrs A) := by
  have := hA.chooseMsg
  have := hA.forge
  have : ComputableInPolyTime
      (fun p : FixedBytes params.n × (Fin params.len → FixedBytes params.n) =>
        wotsGenPKFixed spec params hspec p.2 p.1 adrs)
      (encProd (encFixedBytes params.n) (encFixedBytesVec params.len params.n))
      (encFixedBytesVec params.len params.n) := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : FixedBytes params.n × (Fin params.len → FixedBytes params.n) × FixedBytes params.n =>
        wotsSignFixed spec params hspec p.2.1 p.2.2 p.1 adrs)
      (encProd (encFixedBytes params.n)
        (encProd (encFixedBytesVec params.len params.n) (encFixedBytes params.n)))
      (encFixedBytesVec params.len params.n) := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : FixedBytes params.n × (Fin params.len → FixedBytes params.n) ×
          FixedBytes params.n × FixedBytes params.n × (Fin params.len → FixedBytes params.n) =>
        wotsExtractChainSecondPreimage spec params hspec adrs p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd (encFixedBytes params.n) (encProd (encFixedBytesVec params.len params.n)
        (encProd (encFixedBytes params.n)
          (encProd (encFixedBytes params.n) (encFixedBytesVec params.len params.n)))))
      (encWOTSChainSecondPreimageClaim params) := ComputableInPolyTime.of_finite _
  unfold wotsChainSecondPreimageFinder
  dsimp only
  realize_ppt

private theorem encodeADRS_getD_27 (a : ADRS) :
    (encodeADRS a).getD 27 0 = (u32Bytes a.word6).getD 3 0 := by
  unfold encodeADRS
  rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem encodeADRS_getD_31 (a : ADRS) :
    (encodeADRS a).getD 31 0 = (u32Bytes a.keyAndMask).getD 3 0 := by
  unfold encodeADRS
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- `pos = 1` separation witness for `wotsChainSecondPreimageGame` vs. seed-independent `pos = 1`
second-preimage resistance (`pos = 0` collapses `x 1` to `seed 1` by design): at `n = 2, w = 4`, an
explicit `WOTSHashSpec` has zero 2-byte second preimages at `pos = 1` for every seed-independent
target `x` with `x 1 ≠ seed 1`, yet `wotsChainSecondPreimageGame` is won with
`Game.succProbability = 1` at `t = 1` because `x_{0, 1}` already embeds `seed 1`. -/
private example (adrs : ADRS) :
    let params : WOTSParams := ⟨2, 2, by decide, by decide, by decide, by decide⟩
    ∃ (spec : WOTSHashSpec) (hspec : spec.n = params.n)
        (B : FixedBytes params.n × (Fin params.len → FixedBytes params.n) →
          ProbComp (WOTSChainSecondPreimageClaim params)),
      (∀ (seed x y : FixedBytes 2), x 1 ≠ seed 1 → y ≠ x →
        chainStep spec seed.toList (wotsChainADRS params adrs ⟨0, params.len_pos⟩) 1 y.toList ≠
          chainStep spec seed.toList (wotsChainADRS params adrs ⟨0, params.len_pos⟩) 1 x.toList) ∧
      Game.succProbability (wotsChainSecondPreimageGame spec params hspec adrs B) = 1 := by
  intro params
  let spec : WOTSHashSpec := ⟨2,
    fun k x => if k.getD 0 0 == 0 then [x.getD 0 0, k.getD 1 0]
      else if x.getD 1 0 == k.getD 1 0 then [0, k.getD 1 0] else [x.getD 0 0, x.getD 1 0],
    fun s a => if a.getD 31 0 != 0 then [0, 0]
      else if a.getD 27 0 == 0 then [0, s.getD 1 0] else [1, s.getD 1 0],
    fun _ _ _ _ => by split_ifs <;> rfl, fun _ _ _ _ => by split_ifs <;> rfl⟩
  have hxor0 (u v : Byte) : xorBytes [u, v] [0, 0] = [u, v] := by simp [xorBytes, xorByte]
  have hstep0 (a : ADRS) (seed : FixedBytes 2) (u0 u1 : Byte) (h0 : 0 < 2 ^ 32) :
      chainStep spec [seed 0, seed 1] a ⟨0, h0⟩ [u0, u1] = [u0, seed 1] := by
    simp only [chainStep, spec, encodeADRS_getD_31, encodeADRS_getD_27, ADRS.setKeyAndMask,
      ADRS.setHashAddress]
    simp [show (u32Bytes 0)[3] = 0 by decide, show (u32Bytes 1)[3] = 1 by decide, hxor0]
  have hstep1 (a : ADRS) (seed : FixedBytes 2) (u0 u1 : Byte) (t : Fin (2 ^ 32)) (ht : t = 1) :
      chainStep spec [seed 0, seed 1] a t [u0, u1] =
        if u1 = seed 1 then [0, seed 1] else [u0, u1] := by
    subst ht
    simp only [chainStep, spec, encodeADRS_getD_31, encodeADRS_getD_27, ADRS.setKeyAndMask,
      ADRS.setHashAddress]
    simp [show (u32Bytes 0)[3] = 0 by decide, show (u32Bytes 1)[3] = 1 by decide, hxor0]
  have hneB (b : Byte) : xorByte b 1 ≠ b := fun h => by
    have hv := congrArg (fun c : Byte => b.val ^^^ c.val) h
    simp [xorByte, ← Nat.xor_assoc, Nat.xor_self] at hv
  have hfb2 (v : FixedBytes 2) : v.toList = [v 0, v 1] := rfl
  let B : FixedBytes 2 × (Fin params.len → FixedBytes 2) →
      ProbComp (WOTSChainSecondPreimageClaim params) := fun ⟨seed, sk⟩ =>
    pure ⟨⟨0, params.len_pos⟩, ⟨1, by decide⟩,
      fun j => if j = 0 then xorByte (sk ⟨0, params.len_pos⟩ 0) 1 else seed 1⟩
  refine ⟨spec, rfl, B, fun seed x y hx hne => ?_, ?_⟩
  · rw [hfb2 seed, hfb2 y, hfb2 x, hstep1 _ _ _ _ 1 rfl, hstep1 _ _ _ _ 1 rfl]
    by_cases hy1 : y 1 = seed 1
    · simp [hx, hy1, Ne.symm hx]
    · simp only [hx, hy1, ↓reduceIte, ne_eq, List.cons.injEq, and_true]
      exact fun ⟨h0, h1⟩ => hne (funext fun i => match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1)
  · have hone : wotsChainSecondPreimageGame spec params rfl adrs B = PMF.pure true := by
      simp only [wotsChainSecondPreimageGame, B, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun seed _ =>
        (PMF.bind_congr_on_support _ _ _ fun sk _ => ?_).trans
          (PMF.bind_const _ (PMF.pure true))).trans (PMF.bind_const _ (PMF.pure true))
      refine congrArg PMF.pure (decide_eq_true ?_)
      change [xorByte (sk ⟨0, params.len_pos⟩ 0) 1, seed 1] ≠ _ ∧ _
      rw [hfb2 seed, hfb2 (sk ⟨0, params.len_pos⟩), hfb2 _]
      simp only [chain, Nat.add_zero, hstep0, hstep1 _ _ _ _ ⟨1, _⟩ rfl]
      simp [hneB]
    simp only [Game.succProbability, hone, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- Negative `hspec` witness: when `spec.n = 1 ≠ 2 = params.n`, `xorBytes` truncates 2-byte inputs
to `1` byte even when `spec.f` is injective on 1-byte inputs, explaining why
`wotsChainSecondPreimageGame` requires `hspec : spec.n = params.n`. -/
private example (adrs : ADRS) :
    ∃ (badSpec : WOTSHashSpec), badSpec.n = 1 ∧
      (∀ a b : List Byte, a.length = 1 → b.length = 1 → badSpec.f [0] a = badSpec.f [0] b → a = b) ∧
      [0, 1] ≠ ([0] : List Byte) ∧
      chainStep badSpec [0, 0] adrs 1 [0, 1] = chainStep badSpec [0, 0] adrs 1 [0] := by
  refine ⟨⟨1, fun _ x => [x.headD 0], fun _ _ => [0],
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl, fun a b ha hb h => ?_, by decide, rfl⟩
  rcases a with _ | ⟨x, _ | _⟩
  · cases ha
  · rcases b with _ | ⟨y, _ | _⟩
    · cases hb
    · simpa using h
    · cases hb
  · cases ha

/-! ### 4. Checked WOTS+ state-reuse attack witness (exact advantage = 1) -/

/-- All-`0x00` `n`-byte message (`0^n`): every base-`w` message digit is `0`. -/
@[expose] def zeroMsg (n : ℕ) : List Byte := List.replicate n 0

/-- All-`0xff` `n`-byte message (`0xff^n`): every base-`w` message digit is `w - 1` and checksum is
`0`. -/
@[expose] def maxMsg (n : ℕ) : List Byte := List.replicate n 0xff

/-- Third fresh `n`-byte message (`0x01 || 0x00^{n-1}`), distinct from both `zeroMsg n` and
`maxMsg n` whenever `0 < n`. -/
@[expose] def freshMsg (n : ℕ) : List Byte := (1 : Byte) :: List.replicate (n - 1) 0

/-- `zeroMsg n` has length `n`. -/
@[simp, scoped grind =] theorem zeroMsg_length (n : ℕ) : (zeroMsg n).length = n :=
  List.length_replicate

/-- `maxMsg n` has length `n`. -/
@[simp, scoped grind =] theorem maxMsg_length (n : ℕ) : (maxMsg n).length = n :=
  List.length_replicate

/-- `freshMsg n` has length `n` whenever `0 < n`. -/
@[simp, scoped grind =] theorem freshMsg_length {n : ℕ} (hn : 0 < n) :
    (freshMsg n).length = n := by
  simp only [freshMsg, List.length_cons, List.length_replicate]
  omega

/-- `freshMsg n` differs from `zeroMsg n` for every `n : ℕ`. -/
theorem freshMsg_ne_zeroMsg (n : ℕ) : freshMsg n ≠ zeroMsg n := by
  cases n with
  | zero => decide
  | succ m =>
    intro h
    exact absurd (congrArg Fin.val (List.cons.inj h).1) (by decide)

/-- `freshMsg n` differs from `maxMsg n` for every `n : ℕ`. -/
theorem freshMsg_ne_maxMsg (n : ℕ) : freshMsg n ≠ maxMsg n := by
  cases n with
  | zero => decide
  | succ m =>
    intro h
    exact absurd (congrArg Fin.val (List.cons.inj h).1) (by decide)

private theorem bytesToBitsBE_replicate (n : ℕ) (b : Byte) :
    bytesToBitsBE (List.replicate n b) = (List.replicate n (byteBitsBE b)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, bytesToBitsBE, List.flatten_cons, ih]

private theorem byteBitsBE_zero : byteBitsBE (0 : Byte) = List.replicate 8 false := by decide

private theorem byteBitsBE_max : byteBitsBE (0xff : Byte) = List.replicate 8 true := by decide

/-- Every base-`w` message digit of the all-zero `n`-byte message `zeroMsg params.n` is `0`. -/
theorem wotsMsgDigits_zeroMsg (params : WOTSParams) (i : Fin params.len₁) :
    (wotsMsgDigits params (zeroMsg params.n) (zeroMsg_length params.n) i).val = 0 := by
  simp only [wotsMsgDigits, SLHDSA.base2b_val, zeroMsg, bytesToBitsBE_replicate, byteBitsBE_zero,
    List.flatten_replicate_replicate]
  rw [List.drop_replicate, List.take_replicate, binaryValue_replicate_false]

private theorem wotsMsgDigits_maxMsg (params : WOTSParams) (i : Fin params.len₁) :
    (wotsMsgDigits params (maxMsg params.n) (maxMsg_length params.n) i).val = params.w - 1 := by
  have hlen : (((bytesToBitsBE (maxMsg params.n)).drop (i.val * params.logW)).take
      params.logW).length = params.logW :=
    SLHDSA.length_base2b_chunk (maxMsg params.n) params.logW params.len₁
      (by
        unfold SLHDSA.Base2bInput
        rw [params.len₁_mul_logW, maxMsg_length, ceilDiv_le_iff_le_mul (by decide : 0 < 8),
          Nat.mul_comm]) i
  have hbits : bytesToBitsBE (maxMsg params.n) = List.replicate (params.n * 8) true := by
    simp only [maxMsg, bytesToBitsBE_replicate, byteBitsBE_max, List.flatten_replicate_replicate]
  rw [hbits, List.drop_replicate, List.take_replicate, List.length_replicate] at hlen
  simp only [wotsMsgDigits, SLHDSA.base2b_val, hbits, List.drop_replicate, List.take_replicate,
    hlen]
  have hv := binaryValue_replicate_true params.logW
  unfold WOTSParams.w
  omega

private theorem wotsChecksum_maxMsg (params : WOTSParams) :
    wotsChecksum params (wotsMsgDigits params (maxMsg params.n) (maxMsg_length params.n)) = 0 := by
  simp only [wotsChecksum, wotsMsgDigits_maxMsg, Nat.sub_self, Finset.sum_const_zero]

/-- Every base-`w` checksum digit of the all-`0xff` `n`-byte message `maxMsg params.n` is `0`. -/
theorem wotsChecksumDigits_maxMsg (params : WOTSParams) (j : Fin params.len₂) :
    (wotsChecksumDigits params
      (wotsMsgDigits params (maxMsg params.n) (maxMsg_length params.n)) j).val = 0 := by
  have hsum := sum_wotsChecksumDigits params
    (wotsMsgDigits params (maxMsg params.n) (maxMsg_length params.n))
  rw [wotsChecksum_maxMsg] at hsum
  have hterm :
      (wotsChecksumDigits params
        (wotsMsgDigits params (maxMsg params.n) (maxMsg_length params.n)) j).val *
        params.w ^ (params.len₂ - 1 - j.val) = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq hsum)
  have hpos : 0 < params.w ^ (params.len₂ - 1 - j.val) :=
    Nat.pow_pos (by have := params.two_le_w; omega)
  exact (Nat.mul_eq_zero.mp hterm).resolve_right (Nat.ne_of_gt hpos)

/-- Reassembling `sk` from two WOTS+ signatures on `zeroMsg` and `maxMsg` recovers `sk` exactly. -/
theorem wotsRecoverSK_zero_max (spec : WOTSHashSpec) (params : WOTSParams)
    (sk : Fin params.len → List Byte) (seed : List Byte) (adrs : ADRS) :
    (fun i : Fin params.len =>
      if i.val < params.len₁ then
        wotsSign spec params sk (zeroMsg params.n) (zeroMsg_length params.n) seed adrs i
      else
        wotsSign spec params sk (maxMsg params.n) (maxMsg_length params.n) seed adrs i) = sk := by
  funext i
  by_cases hi : i.val < params.len₁
  · simp only [hi, ↓reduceIte, wotsSign, msgBytesWithChecksum, msgWithChecksum]
    have hzero : (Fin.append
        (wotsMsgDigits params (zeroMsg params.n) (zeroMsg_length params.n))
        (wotsChecksumDigits params
          (wotsMsgDigits params (zeroMsg params.n) (zeroMsg_length params.n))) i).val = 0 := by
      have heq : i = Fin.castAdd params.len₂ ⟨i.val, hi⟩ := Fin.ext rfl
      rw [heq, Fin.append_left, wotsMsgDigits_zeroMsg]
    simp only [hzero, chain_zero]
  · simp only [hi, ↓reduceIte, wotsSign, msgBytesWithChecksum, msgWithChecksum]
    have hzero : (Fin.append
        (wotsMsgDigits params (maxMsg params.n) (maxMsg_length params.n))
        (wotsChecksumDigits params
          (wotsMsgDigits params (maxMsg params.n) (maxMsg_length params.n))) i).val = 0 := by
      have hj : i.val - params.len₁ < params.len₂ := by
        have := i.isLt; dsimp only [WOTSParams.len] at this; omega
      have heq : i = Fin.natAdd params.len₁ ⟨i.val - params.len₁, hj⟩ :=
        Fin.ext (by dsimp only [Fin.natAdd]; omega)
      rw [heq, Fin.append_right, wotsChecksumDigits_maxMsg]
    simp only [hzero, chain_zero]

/-- Two-query WOTS+ key-reuse adversary querying the same one-time key on `msg₀` and `msg₁`. -/
structure WOTSTwoQueryForger (params : WOTSParams) where
  /-- First chosen message `m₀`. -/
  msg₀ : List Byte
  /-- Second chosen message `m₁`. -/
  msg₁ : List Byte
  /-- Forgery algorithm receiving `(pk, seed, σ₀, σ₁)` and outputting `(m*, σ*)`. -/
  forge : (Fin params.len → List Byte) → List Byte →
    (Fin params.len → List Byte) → (Fin params.len → List Byte) →
    List Byte × (Fin params.len → List Byte)

/-- Two-query WOTS+ key-reuse game (modeling catastrophic one-time key reuse). -/
@[expose] noncomputable def wotsTwoQueryReuseGame (spec : WOTSHashSpec) (params : WOTSParams)
    (adrs : ADRS) (A : WOTSTwoQueryForger params) : Game :=
  ProbComp.eval do
    let seed ← sampleFixedBytes params.n
    let sk ← sampleFixedBytesVec params.len params.n
    let pk := wotsGenPK spec params (toByteListVec sk) seed.toList adrs
    if h₀ : A.msg₀.length = params.n then
      if h₁ : A.msg₁.length = params.n then
        let σ₀ := wotsSign spec params (toByteListVec sk) A.msg₀ h₀ seed.toList adrs
        let σ₁ := wotsSign spec params (toByteListVec sk) A.msg₁ h₁ seed.toList adrs
        let (mStar, σStar) := A.forge pk seed.toList σ₀ σ₁
        return decide (mStar ≠ A.msg₀ ∧ mStar ≠ A.msg₁) &&
          wotsVerify spec params pk mStar σStar seed.toList adrs
      else return false
    else return false

/-- Explicit deterministic WOTS+ state-reuse attacker: queries `zeroMsg` (revealing
`sk[0..len₁-1]`) and `maxMsg` (revealing `sk[len₁..len-1]`), reassembles `sk`, and signs the fresh
message `freshMsg params.n`. -/
@[expose] def wotsReuseAttacker (spec : WOTSHashSpec) (params : WOTSParams) (adrs : ADRS) :
    WOTSTwoQueryForger params where
  msg₀ := zeroMsg params.n
  msg₁ := maxMsg params.n
  forge _ seed σ₀ σ₁ :=
    let skRec : Fin params.len → List Byte := fun i =>
      if i.val < params.len₁ then σ₀ i else σ₁ i
    (freshMsg params.n,
      wotsSign spec params skRec (freshMsg params.n) (freshMsg_length params.n_pos) seed adrs)

/-- **Checked WOTS+ state-reuse attack witness**: querying the same WOTS+ key on two chosen
messages (`zeroMsg` and `maxMsg`) allows `wotsReuseAttacker` to deterministically forge a valid
signature on the fresh message `freshMsg` with exact success probability `1` and `Game.advantage`
`1` against `PMF.pure false`. -/
theorem wotsPlus_reuse_attack_advantage_one (spec : WOTSHashSpec) (params : WOTSParams)
    (hspec : spec.n = params.n) (adrs : ADRS) :
    Game.succProbability
        (wotsTwoQueryReuseGame spec params adrs (wotsReuseAttacker spec params adrs)) = 1 ∧
      Game.advantage
        (wotsTwoQueryReuseGame spec params adrs (wotsReuseAttacker spec params adrs))
        (PMF.pure false) = 1 := by
  have hone :
      wotsTwoQueryReuseGame spec params adrs (wotsReuseAttacker spec params adrs) =
        PMF.pure true := by
    simp only [wotsTwoQueryReuseGame, wotsReuseAttacker, zeroMsg_length, maxMsg_length, ↓reduceDIte,
      ProbComp.eval_bind, ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun seed _ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    refine (PMF.bind_congr_on_support _ _ _ fun sk _ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    rw [wotsRecoverSK_zero_max spec params (toByteListVec sk) seed.toList adrs]
    have hver := wotsVerify_wotsSign spec params hspec (sk := toByteListVec sk)
      (fun i => FixedBytes.length_toList (sk i)) (freshMsg_length params.n_pos)
      (FixedBytes.length_toList seed) adrs
    have hne0 := freshMsg_ne_zeroMsg params.n
    have hne1 := freshMsg_ne_maxMsg params.n
    simp only [hne0, hne1, ne_eq, not_false_eq_true, and_self, decide_true, hver, Bool.and_self]
  refine ⟨?_, ?_⟩
  · simp only [Game.succProbability, hone, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  · simp only [Game.advantage_pure_false, Game.succProbability, hone, PMF.pure_apply, ↓reduceIte,
      ENNReal.toNNReal_one]

end Cslib.Crypto.Protocols.HashSig
