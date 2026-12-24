/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.HashSig.Common
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindSum
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Leighton-Micali One-Time Signatures (LM-OTS, RFC 8554 Section 4)

This module formalizes the RFC 8554 Section 4 LM-OTS one-time signature scheme over
`List Cslib.Crypto.Byte`, together with its concrete one-time `EUF-CMA` security reduction and
fixed-parameter strict-PPT efficiency certificates:

1. **Parameters & domain separation:** `LMOTSParams` (`w ∈ {1, 2, 4, 8}`, including standard
   `LMOTS_SHA256_N32_W4` and `LMOTS_SHA256_N32_W8`), constants `lmotsDPblc`, `lmotsDMesg`,
   `lmsDLeaf`, `lmsDIntr`, and `(I, q, i, j)` chain-input injectivity (`lmotsChainInput_injective`).
2. **Algorithms, completeness, and checksum incomparability:** `lmotsChecksum`, `lmotsGenPK`,
   `lmotsSign`, `lmotsPKFromSig`, `lmotsVerify` (enforcing the RFC 8554 16-byte identifier check
   `lmotsVerify_eq_false_of_ident_length_ne`), honest completeness (`lmotsVerify_lmotsSign`), and
   checksum incomparability (`exists_lmotsMsgWithChecksum_lt`).
3. **One-time `EUF-CMA` reduction:** explicit two-stage game (`lmotsOneTimeEufCmaGame`), explicit
   chain-inversion reduction (`lmotsChainInverter`), explicit hash-collision reduction
   (`lmotsCollisionFinder`), concrete bound (`lmots_oneTime_eufCma_bound`), and strict-PPT
   certificates (`isPPTOn_lmotsChainInverter`, `isPPTOn_lmotsCollisionFinder`).

## References

* D. McGrew, M. Curcio, and S. Fluhrer, *Leighton-Micali Hash-Based Signatures*, IETF RFC 8554
  (April 2019), Sections 3.1 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. RFC 8554 Section 4 domain separation, parameters, and hash chains -/

/-- RFC 8554 Section 4.3 domain separation constant `D_PBLC = 0x8080`. -/
@[expose] def lmotsDPblc : List Byte := [0x80, 0x80]

/-- RFC 8554 Section 4.5 domain separation constant `D_MESG = 0x8181`. -/
@[expose] def lmotsDMesg : List Byte := [0x81, 0x81]

/-- RFC 8554 Section 5.3 domain separation constant `D_LEAF = 0x8282`. -/
@[expose] def lmsDLeaf : List Byte := [0x82, 0x82]

/-- RFC 8554 Section 5.3 domain separation constant `D_INTR = 0x8383`. -/
@[expose] def lmsDIntr : List Byte := [0x83, 0x83]

/-- RFC 8554 Section 4.1 LM-OTS parameter set (`w ∈ {1, 2, 4, 8}` bits per digit, 16-bit checksum
field). -/
structure LMOTSParams where
  /-- Hash output length `n` in bytes (`0 < n`). -/
  n : ℕ
  /-- Winternitz bit width `w ∈ {1, 2, 4, 8}` (`w ∣ 8`). -/
  w : ℕ
  /-- Positive byte length. -/
  n_pos : 0 < n
  /-- Positive bit width. -/
  w_pos : 0 < w
  /-- Bit width divides 8 so `coef` extracts whole sub-byte fields. -/
  w_dvd_eight : w ∣ 8
  /-- Checksum digits fit inside the 16-bit RFC 8554 checksum field (`v * w ≤ 16`). -/
  ls_valid : (Nat.log (2 ^ w) ((8 * n / w) * (2 ^ w - 1)) + 1) * w ≤ 16
  /-- Total chain count `p = u + v` fits in 16 bits (`u16str(i)`). -/
  p_lt : (8 * n / w) + (Nat.log (2 ^ w) ((8 * n / w) * (2 ^ w - 1)) + 1) < 2 ^ 16

namespace LMOTSParams

/-- Radix `2 ^ w` of LM-OTS digits. -/
@[expose] def base (p : LMOTSParams) : ℕ := 2 ^ p.w

/-- Number of message hash digits `u = 8 * n / w` (RFC 8554 Section 4.1). -/
@[expose] def u (p : LMOTSParams) : ℕ := 8 * p.n / p.w

/-- Number of checksum digits `v = ⌊log_{2^w}(u * (2^w - 1))⌋ + 1` (RFC 8554 Section 4.1). -/
@[expose] def v (p : LMOTSParams) : ℕ := Nat.log p.base (p.u * (p.base - 1)) + 1

/-- Total number of LM-OTS chains `p = u + v` (RFC 8554 Section 4.1). -/
abbrev chains (p : LMOTSParams) : ℕ := p.u + p.v

/-- Left shift `ls = 16 - v * w` applied to the 16-bit checksum (RFC 8554 Section 4.4). -/
@[expose] def ls (p : LMOTSParams) : ℕ := 16 - p.v * p.w

/-- `2 ≤ p.base`. -/
theorem two_le_base (p : LMOTSParams) : 2 ≤ p.base := by
  have := p.w_pos
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ p.w := Nat.pow_le_pow_right (by decide) this

/-- `p.base ≤ 256`. -/
theorem base_le_256 (p : LMOTSParams) : p.base ≤ 256 :=
  Nat.pow_le_pow_right (by decide) (Nat.le_of_dvd (by decide) p.w_dvd_eight)

/-- `p.u * p.w = 8 * p.n`. -/
theorem u_mul_w (p : LMOTSParams) : p.u * p.w = 8 * p.n :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_left p.w_dvd_eight p.n)

/-- `p.v * p.w + p.ls = 16`. -/
theorem v_mul_w_add_ls (p : LMOTSParams) : p.v * p.w + p.ls = 16 := by
  have := p.ls_valid
  unfold ls v base u
  omega

/-- `0 < p.chains`. -/
theorem chains_pos (p : LMOTSParams) : 0 < p.chains := by
  have hmul := p.u_mul_w
  have hn := p.n_pos
  have hu : 0 < p.u := by
    by_contra h
    have h0 : p.u = 0 := by omega
    rw [h0, Nat.zero_mul] at hmul
    omega
  exact Nat.add_pos_left hu _

/-- `0 < p.base - 1`. -/
theorem base_sub_one_pos (p : LMOTSParams) : 0 < p.base - 1 := by
  have := p.two_le_base
  omega

/-- Any LM-OTS chain position `x ≤ p.base - 1` fits strictly below `2 ^ 8`. -/
theorem chain_bound (p : LMOTSParams) {x : ℕ} (h : x ≤ p.base - 1) : x < 2 ^ 8 := by
  have hb := p.base_le_256
  have h2 := p.two_le_base
  omega

/-- Standard RFC 8554 Table 1 `LMOTS_SHA256_N32_W4` (`n = 32, w = 4, p = 67, ls = 4`). -/
@[expose] def sha256N32W4 : LMOTSParams :=
  ⟨32, 4, by decide, by decide, by decide, by decide, by decide⟩

/-- Standard RFC 8554 Table 1 `LMOTS_SHA256_N32_W8` (`n = 32, w = 8, p = 34, ls = 0`). -/
@[expose] def sha256N32W8 : LMOTSParams :=
  ⟨32, 8, by decide, by decide, by decide, by decide, by decide⟩

end LMOTSParams

private example :
    LMOTSParams.sha256N32W4.u = 64 ∧ LMOTSParams.sha256N32W4.v = 3 ∧
      LMOTSParams.sha256N32W4.chains = 67 ∧ LMOTSParams.sha256N32W4.ls = 4 ∧
    LMOTSParams.sha256N32W8.u = 32 ∧ LMOTSParams.sha256N32W8.v = 2 ∧
      LMOTSParams.sha256N32W8.chains = 34 ∧ LMOTSParams.sha256N32W8.ls = 0 := by
  decide

/-- Hash function interface for RFC 8554 LM-OTS and LMS (`H : List Byte → List Byte` with fixed
`n`-byte output). -/
structure LMOTSHashSpec where
  /-- Digest byte length `n`. -/
  n : ℕ
  /-- Hash function `H`. -/
  h : List Byte → List Byte
  /-- Every digest has exact length `n`. -/
  h_length : ∀ x, (h x).length = n

attribute [simp, scoped grind =] LMOTSHashSpec.h_length

/-- RFC 8554 `(I, q, i, j)` domain-separated chain hash input
`I || u32str(q) || u16str(i) || u8str(j) || tmp`. -/
@[expose] def lmotsChainInput (ident : List Byte) (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16))
    (j : Byte) (tmp : List Byte) : List Byte :=
  ident ++ u32Bytes q ++ u16Bytes i ++ [j] ++ tmp

/-- **LM-OTS `(I, q, i, j)` domain separation**: on equal-length identifiers `I₁`, `I₂` (in
particular, 16-byte RFC 8554 identifiers), `lmotsChainInput` uniquely determines
`(I, q, i, j, tmp)`. -/
theorem lmotsChainInput_injective {ident₁ ident₂ tmp₁ tmp₂ : List Byte}
    (hI : ident₁.length = ident₂.length)
    {q₁ q₂ : Fin (2 ^ 32)} {i₁ i₂ : Fin (2 ^ 16)} {j₁ j₂ : Byte}
    (h : lmotsChainInput ident₁ q₁ i₁ j₁ tmp₁ = lmotsChainInput ident₂ q₂ i₂ j₂ tmp₂) :
    ident₁ = ident₂ ∧ q₁ = q₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ tmp₁ = tmp₂ := by
  unfold lmotsChainInput at h
  have hpre : (ident₁ ++ u32Bytes q₁ ++ u16Bytes i₁ ++ [j₁]).length =
      (ident₂ ++ u32Bytes q₂ ++ u16Bytes i₂ ++ [j₂]).length := by
    simp only [List.length_append, hI, u32Bytes_length, u16Bytes_length,
      List.length_singleton]
  obtain ⟨h, htmp⟩ := List.append_inj h hpre
  obtain ⟨h, hj⟩ := List.append_inj' h (by simp)
  obtain ⟨h, hi⟩ := List.append_inj' h (by simp)
  obtain ⟨hI, hq⟩ := List.append_inj' h (by simp)
  exact ⟨hI, u32Bytes_injective hq, u16Bytes_injective hi, (List.cons.inj hj).1, htmp⟩

/-- Single RFC 8554 LM-OTS chain step at `(I, q, i, j)`. -/
@[expose] def lmotsChainStep (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) (j : Byte) (x : List Byte) : List Byte :=
  spec.h (lmotsChainInput ident q i j x)

/-- RFC 8554 LM-OTS hash chain iterating `lmotsChainStep` from `start` for `steps` steps. -/
@[expose] def lmotsChain (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) (x : List Byte) (start steps : ℕ) (h : start + steps < 2 ^ 8) :
    List Byte :=
  match steps with
  | 0 => x
  | s + 1 =>
      lmotsChainStep spec ident q i ⟨start + s, by omega⟩
        (lmotsChain spec ident q i x start s (by omega))

/-- Zero LM-OTS chain steps is the identity. -/
@[simp, scoped grind =] theorem lmotsChain_zero (spec : LMOTSHashSpec) (ident : List Byte)
    (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16)) (x : List Byte) (start : ℕ) (h : start + 0 < 2 ^ 8) :
    lmotsChain spec ident q i x start 0 h = x := rfl

private theorem lmotsChain_succ (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) (x : List Byte) (start s : ℕ) (h : start + (s + 1) < 2 ^ 8) :
    lmotsChain spec ident q i x start (s + 1) h =
      lmotsChainStep spec ident q i ⟨start + s, by omega⟩
        (lmotsChain spec ident q i x start s (by omega)) := rfl

/-- Adjacent LM-OTS chain segments compose identically. -/
theorem lmotsChain_add (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) (x : List Byte) (start s t : ℕ) (h : start + (s + t) < 2 ^ 8) :
    lmotsChain spec ident q i (lmotsChain spec ident q i x start s (by omega))
      (start + s) t (by omega) = lmotsChain spec ident q i x start (s + t) h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lmotsChain_succ, ih (by omega)]
    refine Eq.trans ?_ (lmotsChain_succ spec ident q i x start (s + t) h).symm
    simp only [Nat.add_assoc]

/-- `lmotsChain` outputs `spec.n` bytes whenever `x` has length `spec.n`. -/
theorem lmotsChain_length (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) {x : List Byte} (hx : x.length = spec.n) (start steps : ℕ)
    (h : start + steps < 2 ^ 8) :
    (lmotsChain spec ident q i x start steps h).length = spec.n := by
  cases steps with
  | zero => exact hx
  | succ s => exact spec.h_length _

/-- Proof-irrelevance and step-count congruence for `lmotsChain`. -/
theorem lmotsChain_congr_args (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (i : Fin (2 ^ 16)) {x₁ x₂ : List Byte} (hx : x₁ = x₂)
    {s₁ s₂ k₁ k₂ : ℕ} (hs : s₁ = s₂) (hk : k₁ = k₂)
    (h₁ : s₁ + k₁ < 2 ^ 8) (h₂ : s₂ + k₂ < 2 ^ 8) :
    lmotsChain spec ident q i x₁ s₁ k₁ h₁ = lmotsChain spec ident q i x₂ s₂ k₂ h₂ := by
  subst hx; subst hs; subst hk; rfl

/-! ### 2. Checksum, incomparability, keygen, signing, verification, and completeness -/

/-- Extract the `u` message-hash digits `coef(Q, i, w)` from an `n`-byte digest `Q` (RFC 8554
Section 3.1.3). -/
@[expose] def lmotsDigestDigits (params : LMOTSParams) (Q : List Byte) (hQ : Q.length = params.n) :
    Fin params.u → Fin params.base :=
  SLHDSA.base2b Q params.w params.u (by
    unfold SLHDSA.Base2bInput
    rw [params.u_mul_w, hQ, ceilDiv_le_iff_le_mul (by decide : 0 < 8), Nat.mul_comm])

/-- RFC 8554 Section 4.4 raw LM-OTS complement checksum
`∑_{i=0}^{u-1} (2^w - 1 - coef(Q, i, w))`. -/
@[expose] def lmotsRawChecksum (params : LMOTSParams) (d : Fin params.u → Fin params.base) : ℕ :=
  ∑ i : Fin params.u, (params.base - 1 - (d i).val)

/-- The raw LM-OTS checksum fits strictly inside `params.base ^ params.v`. -/
theorem lmotsRawChecksum_lt (params : LMOTSParams) (d : Fin params.u → Fin params.base) :
    lmotsRawChecksum params d < params.base ^ params.v :=
  complementChecksum_lt params.two_le_base d

/-- RFC 8554 Section 4.4 shifted 16-bit LM-OTS checksum `rawChecksum * 2 ^ ls`. -/
@[expose] def lmotsChecksum (params : LMOTSParams) (Q : List Byte) (hQ : Q.length = params.n) : ℕ :=
  lmotsRawChecksum params (lmotsDigestDigits params Q hQ) * 2 ^ params.ls

/-- The shifted LM-OTS checksum fits strictly inside 16 bits (`< 2 ^ 16`). -/
theorem lmotsChecksum_lt (params : LMOTSParams) {Q : List Byte} (hQ : Q.length = params.n) :
    lmotsChecksum params Q hQ < 2 ^ 16 := by
  unfold lmotsChecksum
  have hraw : lmotsRawChecksum params (lmotsDigestDigits params Q hQ) < 2 ^ (params.v * params.w) :=
    by rw [Nat.mul_comm, Nat.pow_mul]; exact lmotsRawChecksum_lt params _
  have hbits := params.v_mul_w_add_ls
  rw [← hbits, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right hraw (Nat.two_pow_pos params.ls)

/-- 2-byte big-endian encoding of the RFC 8554 LM-OTS checksum (`u16str(Cksm(Q))`). -/
@[expose] def lmotsChecksumBytes (params : LMOTSParams) (Q : List Byte)
    (hQ : Q.length = params.n) : List Byte :=
  u16Bytes ⟨lmotsChecksum params Q hQ, lmotsChecksum_lt params hQ⟩

/-- Checksum digits extracted from `lmotsChecksumBytes` via `base2b`. -/
@[expose] def lmotsChecksumDigits (params : LMOTSParams) (Q : List Byte)
    (hQ : Q.length = params.n) : Fin params.v → Fin params.base :=
  SLHDSA.base2b (lmotsChecksumBytes params Q hQ) params.w params.v (by
    unfold SLHDSA.Base2bInput lmotsChecksumBytes u16Bytes
    rw [FixedBytes.length_toList, ceilDiv_le_iff_le_mul (by decide : 0 < 8)]
    have := params.ls_valid
    unfold LMOTSParams.v LMOTSParams.base LMOTSParams.u
    omega)

/-- The weighted base-`2^w` sum of `lmotsChecksumDigits` recovers `lmotsRawChecksum`. -/
theorem sum_lmotsChecksumDigits (params : LMOTSParams) {Q : List Byte} (hQ : Q.length = params.n) :
    ∑ j : Fin params.v, (lmotsChecksumDigits params Q hQ j).val *
        params.base ^ (params.v - 1 - j.val) =
      lmotsRawChecksum params (lmotsDigestDigits params Q hQ) := by
  have hc : lmotsRawChecksum params (lmotsDigestDigits params Q hQ) < 2 ^ (params.v * params.w) :=
    by rw [Nat.mul_comm, Nat.pow_mul]; exact lmotsRawChecksum_lt params _
  exact sum_base2b_natToFixedBytesBE (numBytes := 2) hc params.v_mul_w_add_ls _

/-- Full `p = u + v` LM-OTS digit vector for an `n`-byte digest `Q` (RFC 8554 Algorithm 3/4b). -/
@[expose] def lmotsMsgWithChecksum (params : LMOTSParams) (Q : List Byte)
    (hQ : Q.length = params.n) : Fin params.chains → Fin params.base :=
  Fin.append (lmotsDigestDigits params Q hQ) (lmotsChecksumDigits params Q hQ)

/-- Digest-equality congruence for `lmotsMsgWithChecksum`. -/
theorem lmotsMsgWithChecksum_congr (params : LMOTSParams) {Q₁ Q₂ : List Byte}
    (h₁ : Q₁.length = params.n) (h₂ : Q₂.length = params.n) (heq : Q₁ = Q₂) :
    lmotsMsgWithChecksum params Q₁ h₁ = lmotsMsgWithChecksum params Q₂ h₂ := by
  subst heq; rfl

private theorem lmotsMsgWithChecksum_ofListExact (params : LMOTSParams)
    {Q : List Byte} (h₁ : Q.length = params.n)
    (h₃ : (FixedBytes.ofListExact Q h₁).toList.length = params.n) :
    lmotsMsgWithChecksum params (FixedBytes.ofListExact Q h₁).toList h₃ =
      lmotsMsgWithChecksum params Q h₁ :=
  lmotsMsgWithChecksum_congr params h₃ h₁ (FixedBytes.toList_ofListExact Q h₁)

/-- **LM-OTS checksum incomparability**: for any two distinct `n`-byte digests `Q₁ ≠ Q₂`, there
exists a chain index `i : Fin params.chains` where `lmotsMsgWithChecksum` on `Q₂` is strictly
smaller than `lmotsMsgWithChecksum` on `Q₁`. -/
theorem exists_lmotsMsgWithChecksum_lt (params : LMOTSParams)
    {Q₁ Q₂ : List Byte} (h₁ : Q₁.length = params.n) (h₂ : Q₂.length = params.n) (hne : Q₁ ≠ Q₂) :
    ∃ i : Fin params.chains,
      (lmotsMsgWithChecksum params Q₂ h₂ i).val < (lmotsMsgWithChecksum params Q₁ h₁ i).val := by
  refine exists_append_lt_of_checksum ?_
    (sum_lmotsChecksumDigits params h₁) (sum_lmotsChecksumDigits params h₂)
  intro h
  exact hne (base2b_injective_of_mul_eq (h₁.trans h₂.symm)
    (by rw [params.u_mul_w, h₁]) h)

/-- RFC 8554 Algorithm 3 randomized message hash
`Q = H(I || u32str(q) || D_MESG || C || msg)`. -/
@[expose] def lmotsMessageHash (spec : LMOTSHashSpec) (ident : List Byte) (q : Fin (2 ^ 32))
    (C msg : List Byte) : List Byte :=
  spec.h (ident ++ u32Bytes q ++ lmotsDMesg ++ C ++ msg)

/-- `lmotsMessageHash` always produces `spec.n` bytes. -/
@[simp, scoped grind =] theorem lmotsMessageHash_length (spec : LMOTSHashSpec) (ident : List Byte)
    (q : Fin (2 ^ 32)) (C msg : List Byte) :
    (lmotsMessageHash spec ident q C msg).length = spec.n :=
  spec.h_length _

/-- RFC 8554 Algorithm 1 public-key compression hash
`K = H(I || u32str(q) || D_PBLC || y[0] || ... || y[p-1])`. -/
@[expose] def lmotsPublicKeyHash (spec : LMOTSHashSpec) (params : LMOTSParams)
    (ident : List Byte) (q : Fin (2 ^ 32)) (ys : Fin params.chains → List Byte) : List Byte :=
  spec.h (ident ++ u32Bytes q ++ lmotsDPblc ++ (List.ofFn ys).flatten)

/-- `lmotsPublicKeyHash` always produces `spec.n` bytes. -/
@[simp, scoped grind =] theorem lmotsPublicKeyHash_length (spec : LMOTSHashSpec)
    (params : LMOTSParams) (ident : List Byte) (q : Fin (2 ^ 32))
    (ys : Fin params.chains → List Byte) :
    (lmotsPublicKeyHash spec params ident q ys).length = spec.n :=
  spec.h_length _

/-- RFC 8554 Section 4.5 LM-OTS signature: the `n`-byte randomizer `C` and `p` chain values `y`. -/
@[ext]
structure LMOTSSignature (params : LMOTSParams) where
  /-- Per-signature `n`-byte randomizer `C`. -/
  c : List Byte
  /-- The `p` chain values `y[0], ..., y[p - 1]`. -/
  y : Fin params.chains → List Byte
  deriving DecidableEq

/-- Compute the `p` chain end values `y[i] = chain(x[i], 0, 2^w - 1)` for RFC 8554 Algorithm 1. -/
@[expose] def lmotsChainEnds (spec : LMOTSHashSpec) (params : LMOTSParams) (ident : List Byte)
    (q : Fin (2 ^ 32)) (sk : Fin params.chains → List Byte) : Fin params.chains → List Byte :=
  fun i =>
    lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i) 0 (params.base - 1)
      (params.chain_bound (by omega))

/-- RFC 8554 Algorithm 1 (`LM-OTS` public key `K`). -/
@[expose] def lmotsGenPK (spec : LMOTSHashSpec) (params : LMOTSParams) (ident : List Byte)
    (q : Fin (2 ^ 32)) (sk : Fin params.chains → List Byte) : List Byte :=
  lmotsPublicKeyHash spec params ident q (lmotsChainEnds spec params ident q sk)

/-- RFC 8554 Algorithm 3 (`LM-OTS` signing given randomizer `C`). -/
@[expose] def lmotsSign (spec : LMOTSHashSpec) (params : LMOTSParams) (hspec : spec.n = params.n)
    (ident : List Byte) (q : Fin (2 ^ 32)) (sk : Fin params.chains → List Byte)
    (C msg : List Byte) : LMOTSSignature params :=
  let Q := lmotsMessageHash spec ident q C msg
  let hQ : Q.length = params.n := (spec.h_length _).trans hspec
  ⟨C, fun i =>
    let a := (lmotsMsgWithChecksum params Q hQ i).val
    lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i) 0 a
      (params.chain_bound (by have := (lmotsMsgWithChecksum params Q hQ i).isLt; omega))⟩

/-- Reconstruct the `p` chain end values from signature chain values `ys` and an `n`-byte
message digest `Q` (RFC 8554 Algorithm 4b). -/
@[expose] def lmotsReconstructEndsOfDigest (spec : LMOTSHashSpec) (params : LMOTSParams)
    (ident : List Byte) (q : Fin (2 ^ 32)) (ys : Fin params.chains → List Byte)
    (Q : List Byte) (hQ : Q.length = params.n) : Fin params.chains → List Byte :=
  let d := lmotsMsgWithChecksum params Q hQ
  fun i =>
    lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (ys i) (d i).val
      (params.base - 1 - (d i).val) (params.chain_bound (by have := (d i).isLt; omega))

/-- `lmotsReconstructEndsOfDigest` is invariant under wrapping the `n`-byte digest `Q` in
`FixedBytes.ofListExact`. -/
theorem lmotsReconstructEndsOfDigest_ofListExact (spec : LMOTSHashSpec)
    (params : LMOTSParams) (ident : List Byte) (q : Fin (2 ^ 32))
    (ys : Fin params.chains → List Byte) {Q : List Byte} (hQ : Q.length = params.n) :
    lmotsReconstructEndsOfDigest spec params ident q ys (FixedBytes.ofListExact Q hQ).toList
        (FixedBytes.length_toList _) =
      lmotsReconstructEndsOfDigest spec params ident q ys Q hQ := by
  funext i
  have hdig := congrArg (fun f => (f i).val)
    (lmotsMsgWithChecksum_ofListExact params hQ (FixedBytes.length_toList _))
  exact lmotsChain_congr_args spec ident q _ rfl hdig
    (congrArg (params.base - 1 - ·) hdig) _ _

/-- Reconstruct the `p` chain end values from an LM-OTS signature (RFC 8554 Algorithm 4b). -/
@[expose] def lmotsReconstructEnds (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sig : LMOTSSignature params) (msg : List Byte) : Fin params.chains → List Byte :=
  lmotsReconstructEndsOfDigest spec params ident q sig.y
    (lmotsMessageHash spec ident q sig.c msg) ((spec.h_length _).trans hspec)

/-- RFC 8554 Algorithm 4b: reconstruct the LM-OTS public-key candidate `Kc` from `(sig, msg)`. -/
@[expose] def lmotsPKFromSig (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sig : LMOTSSignature params) (msg : List Byte) : List Byte :=
  lmotsPublicKeyHash spec params ident q
    (lmotsReconstructEnds spec params hspec ident q sig msg)

/-- RFC 8554 Section 4.6 Algorithm 4a: verify an LM-OTS signature against public key `K` and
mandatory 16-byte key/tree identifier `I` (`ident.length = 16`). -/
@[expose] def lmotsVerify (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (pk msg : List Byte) (sig : LMOTSSignature params) : Bool :=
  decide (ident.length = 16 ∧ sig.c.length = params.n ∧
    (∀ i : Fin params.chains, (sig.y i).length = params.n) ∧
    lmotsPKFromSig spec params hspec ident q sig msg = pk)

/-- **LM-OTS 16-byte identifier check (RFC 8554 Section 4.2 / Algorithm 4a)**: `lmotsVerify`
rejects whenever `ident.length ≠ 16`. -/
theorem lmotsVerify_eq_false_of_ident_length_ne (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) {ident : List Byte} (hident : ident.length ≠ 16)
    (q : Fin (2 ^ 32)) (pk msg : List Byte) (sig : LMOTSSignature params) :
    lmotsVerify spec params hspec ident q pk msg sig = false := by
  simp [lmotsVerify, hident]

private theorem lmotsReconstructEnds_lmotsSign (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → List Byte) (C msg : List Byte) :
    lmotsReconstructEnds spec params hspec ident q
      (lmotsSign spec params hspec ident q sk C msg) msg =
      lmotsChainEnds spec params ident q sk := by
  funext i
  simp only [lmotsReconstructEnds, lmotsReconstructEndsOfDigest, lmotsSign, lmotsChainEnds]
  set Q := lmotsMessageHash spec ident q C msg
  have hQ : Q.length = params.n := (spec.h_length _).trans hspec
  have ha : (lmotsMsgWithChecksum params Q hQ i).val ≤ params.base - 1 := by
    have := (lmotsMsgWithChecksum params Q hQ i).isLt; omega
  have hsum : (lmotsMsgWithChecksum params Q hQ i).val +
      (params.base - 1 - (lmotsMsgWithChecksum params Q hQ i).val) = params.base - 1 := by omega
  have hadd := lmotsChain_add spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i) 0
    (lmotsMsgWithChecksum params Q hQ i).val
    (params.base - 1 - (lmotsMsgWithChecksum params Q hQ i).val)
    (params.chain_bound (by omega))
  simpa only [Nat.zero_add, hsum] using hadd

/-- **LM-OTS completeness**: for every 16-byte identifier `ident` (`ident.length = 16`), every
honest signature produced by `lmotsSign` verifies under `lmotsVerify`. -/
theorem lmotsVerify_lmotsSign (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) {ident : List Byte} (hident : ident.length = 16) (q : Fin (2 ^ 32))
    {sk : Fin params.chains → List Byte} (hsk : ∀ i, (sk i).length = params.n)
    {C : List Byte} (hC : C.length = params.n) (msg : List Byte) :
    lmotsVerify spec params hspec ident q (lmotsGenPK spec params ident q sk) msg
      (lmotsSign spec params hspec ident q sk C msg) = true := by
  simp only [lmotsVerify, lmotsPKFromSig, lmotsGenPK,
    lmotsReconstructEnds_lmotsSign, decide_eq_true_eq]
  refine ⟨hident, hC, fun i => ?_, trivial⟩
  simp only [lmotsSign]
  exact (lmotsChain_length spec ident q _ (by rw [hspec]; exact hsk i) 0 _ _).trans hspec

/-- Positive and negative 16-byte identifier witnesses for `lmotsVerify` (RFC 8554 Section 4.2 /
Algorithm 4a): on `LMOTSParams.sha256N32W8`, an honest signature under a 16-byte `I` verifies,
whereas even an honestly computed signature under a 15-byte or 17-byte `I` is rejected. -/
private example (spec : LMOTSHashSpec) (hspec : spec.n = LMOTSParams.sha256N32W8.n)
    (q : Fin (2 ^ 32)) (msg : List Byte) :
    let params := LMOTSParams.sha256N32W8
    let sk : Fin params.chains → List Byte := fun _ => List.replicate params.n 0
    let c : List Byte := List.replicate params.n 0
    let okIdent : List Byte := List.replicate 16 0x42
    let shortIdent : List Byte := List.replicate 15 0x42
    let longIdent : List Byte := List.replicate 17 0x42
    lmotsVerify spec params hspec okIdent q (lmotsGenPK spec params okIdent q sk) msg
      (lmotsSign spec params hspec okIdent q sk c msg) = true ∧
    lmotsVerify spec params hspec shortIdent q (lmotsGenPK spec params shortIdent q sk) msg
      (lmotsSign spec params hspec shortIdent q sk c msg) = false ∧
    lmotsVerify spec params hspec longIdent q (lmotsGenPK spec params longIdent q sk) msg
      (lmotsSign spec params hspec longIdent q sk c msg) = false :=
  ⟨lmotsVerify_lmotsSign spec _ hspec (by simp) q (fun _ => by simp) (by simp) msg,
   lmotsVerify_eq_false_of_ident_length_ne spec _ hspec (by simp) q _ msg _,
   lmotsVerify_eq_false_of_ident_length_ne spec _ hspec (by simp) q _ msg _⟩

/-! ### 3. One-time EUF-CMA reduction for LM-OTS (explicit reductions + PPT witnesses) -/

/-- Typed `FixedBytes`-level LM-OTS signature (`C` and `p` chain elements of length `params.n`). -/
@[ext]
structure LMOTSFixedSig (params : LMOTSParams) where
  /-- Per-signature `n`-byte randomizer `C`. -/
  c : FixedBytes params.n
  /-- The `p` chain values `y[0], ..., y[p - 1]`. -/
  y : Fin params.chains → FixedBytes params.n
  deriving DecidableEq

/-- Framed encoding of `LMOTSFixedSig`. -/
enc_structure encLMOTSFixedSig (params : LMOTSParams) : LMOTSFixedSig params where
  c : (encFixedBytes params.n), y : (encFixedBytesVec params.chains params.n)

/-- `LMOTSFixedSig params` is finite for every fixed parameter set `params`. -/
theorem finite_lmotsFixedSig (params : LMOTSParams) : Finite (LMOTSFixedSig params) :=
  Finite.of_injective (fun s : LMOTSFixedSig params => (s.c, s.y))
    fun a b h => by cases a; cases b; simp_all

/-- Convert an `LMOTSFixedSig` to a byte-list `LMOTSSignature`. -/
@[expose] def LMOTSFixedSig.toByteSig {params : LMOTSParams} (s : LMOTSFixedSig params) :
    LMOTSSignature params :=
  ⟨s.c.toList, toByteListVec s.y⟩

/-- Typed `FixedBytes`-level LM-OTS chaining wrapper. -/
@[expose] def lmotsChainFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16))
    (x : FixedBytes params.n) (start steps : ℕ) (h : start + steps < 2 ^ 8) :
    FixedBytes params.n :=
  FixedBytes.ofListExact (lmotsChain spec ident q i x.toList start steps h)
    ((lmotsChain_length spec ident q i
      (by rw [FixedBytes.length_toList, hspec]) start steps h).trans hspec)

private theorem lmotsChainFixed_congr_args (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16))
    (x : FixedBytes params.n) {s₁ s₂ t₁ t₂ : ℕ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (h₁ : s₁ + t₁ < 2 ^ 8) (h₂ : s₂ + t₂ < 2 ^ 8) :
    lmotsChainFixed spec params hspec ident q i x s₁ t₁ h₁ =
      lmotsChainFixed spec params hspec ident q i x s₂ t₂ h₂ := by
  subst hs; subst ht; rfl

/-- `toList` of `lmotsChainFixed` equals `lmotsChain`. -/
@[simp] theorem toList_lmotsChainFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16))
    (x : FixedBytes params.n) (start steps : ℕ) (h : start + steps < 2 ^ 8) :
    (lmotsChainFixed spec params hspec ident q i x start steps h).toList =
      lmotsChain spec ident q i x.toList start steps h :=
  FixedBytes.toList_ofListExact _ _

/-- Typed `FixedBytes`-level LM-OTS public key `K`. -/
@[expose] def lmotsGenPKFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → FixedBytes params.n) : FixedBytes params.n :=
  FixedBytes.ofListExact (lmotsGenPK spec params ident q (toByteListVec sk))
    ((spec.h_length _).trans hspec)

/-- Typed `FixedBytes`-level LM-OTS signing given `C` and arbitrary `msg : List Byte`. -/
@[expose] def lmotsSignFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → FixedBytes params.n) (C : FixedBytes params.n) (msg : List Byte) :
    LMOTSFixedSig params :=
  let Q := lmotsMessageHash spec ident q C.toList msg
  let hQ : Q.length = params.n := (spec.h_length _).trans hspec
  ⟨C, fun i =>
    let a := (lmotsMsgWithChecksum params Q hQ i).val
    lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i) 0 a
      (params.chain_bound (by have := (lmotsMsgWithChecksum params Q hQ i).isLt; omega))⟩

/-- Two-stage one-time chosen-message forger against LM-OTS on arbitrary `List Byte` messages. -/
structure LMOTSOneTimeForger (params : LMOTSParams) (State : Type) where
  /-- Stage 1: given public key `K`, choose a message `m₁` to be signed and save `state`. -/
  chooseMsg : FixedBytes params.n → ProbComp (List Byte × State)
  /-- Stage 2: given `(K, state, σ₁)`, output a forgery `(m*, σ*)`. -/
  forge : FixedBytes params.n → State → LMOTSFixedSig params →
    ProbComp (List Byte × LMOTSFixedSig params)

/-- Uniform strict-PPT admissibility for both stages of an `LMOTSOneTimeForger`. -/
structure LMOTSOneTimeForger.IsPPT {params : LMOTSParams} {State : Type}
    (encState : State ↪ List Bool) (A : LMOTSOneTimeForger params State) : Prop where
  /-- Stage 1 is strict PPT on `K`. -/
  chooseMsg : IsPPTOn (encFixedBytes params.n) (encProd encByteString encState) A.chooseMsg
  /-- Stage 2 is strict PPT on `(K, state, σ₁)`. -/
  forge : IsPPTOn
    (encProd (encFixedBytes params.n) (encProd encState (encLMOTSFixedSig params)))
    (encProd encByteString (encLMOTSFixedSig params))
    (fun p => A.forge p.1 p.2.1 p.2.2)

/-- One-time EUF-CMA experiment for LM-OTS at `(I, q)`. -/
@[expose] noncomputable def lmotsOneTimeEufCmaGame (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    (A : LMOTSOneTimeForger params State) : Game :=
  ProbComp.eval do
    let sk ← sampleFixedBytesVec params.chains params.n
    let C₁ ← sampleFixedBytes params.n
    let pk := lmotsGenPKFixed spec params hspec ident q sk
    let (m₁, st) ← A.chooseMsg pk
    let σ₁ := lmotsSignFixed spec params hspec ident q sk C₁ m₁
    let (mStar, σStar) ← A.forge pk st σ₁
    return decide (mStar ≠ m₁) &&
      lmotsVerify spec params hspec ident q pk.toList mStar σStar.toByteSig

/-- Challenge input for the LM-OTS chain-step inversion game: `(chainIdx, stepIdx, target)`. -/
structure LMOTSInversionChallenge (params : LMOTSParams) where
  /-- Target chain index `i`. -/
  chainIdx : Fin params.chains
  /-- Target step index `k` (`target` sits at height `k + 1`). -/
  stepIdx : Fin (params.base - 1)
  /-- Target node `lmotsChain(sk₀, 0, k + 1)`. -/
  target : FixedBytes params.n
  deriving DecidableEq

/-- Framed encoding of `LMOTSInversionChallenge`. -/
enc_structure encLMOTSInversionChallenge (params : LMOTSParams) :
    LMOTSInversionChallenge params where
  chainIdx : (encFinEnum (Fin params.chains)),
  stepIdx : (encFinEnum (Fin (params.base - 1))),
  target : (encFixedBytes params.n)

private theorem finite_lmotsInversionChallenge (params : LMOTSParams) :
    Finite (LMOTSInversionChallenge params) :=
  Finite.of_injective
    (fun ch : LMOTSInversionChallenge params => (ch.chainIdx, ch.stepIdx, ch.target))
    fun a b h => by cases a; cases b; simp_all

/-- LM-OTS single-step chain inversion game at `(I, q)`. -/
@[expose] noncomputable def lmotsChainInversionGame (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (B : LMOTSInversionChallenge params → ProbComp (FixedBytes params.n)) : Game :=
  letI : Nonempty (Fin params.chains) := ⟨⟨0, params.chains_pos⟩⟩
  letI : Nonempty (Fin (params.base - 1)) := ⟨⟨0, params.base_sub_one_pos⟩⟩
  ProbComp.eval do
    let i ← ProbComp.uniform (Fin params.chains)
    let k ← ProbComp.uniform (Fin (params.base - 1))
    let sk₀ ← sampleFixedBytes params.n
    let target := lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
      sk₀ 0 (k.val + 1) (params.chain_bound (by omega))
    let u ← B ⟨i, k, target⟩
    return decide (lmotsChainStep spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
      ⟨k.val, params.chain_bound (by omega)⟩ u.toList = target.toList)

/-- Candidate hash collision pair `(first, second)` for `LMOTSHashSpec.h`. -/
structure LMOTSHashCollision where
  /-- First hash input `x₁`. -/
  first : List Byte
  /-- Second hash input `x₂`. -/
  second : List Byte
  deriving DecidableEq

/-- Framed encoding of `LMOTSHashCollision`. -/
enc_structure encLMOTSHashCollision : LMOTSHashCollision where
  first : encByteString, second : encByteString

/-- Scheme-independent plain collision-resistance (`CR`) game for `LMOTSHashSpec`: run `B ()` and
check whether it outputs two distinct inputs `x₁ ≠ x₂` with `spec.h x₁ = spec.h x₂`. -/
@[expose] noncomputable def lmotsHashCollisionGame (spec : LMOTSHashSpec)
    (B : Unit → ProbComp LMOTSHashCollision) : Game :=
  ProbComp.eval do
    let col ← B ()
    return decide (col.first ≠ col.second ∧ spec.h col.first = spec.h col.second)

/-- Find the first step `t ∈ [start, start + steps)` where two LM-OTS chain values differ yet hash
to the same next node. -/
@[expose] def findLMOTSChainCollision (spec : LMOTSHashSpec) (ident : List Byte)
    (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16)) (x y : List Byte) (start steps : ℕ)
    (_ : start + steps < 2 ^ 8) : Option (ℕ × List Byte × List Byte) :=
  findIterChainCollision (extendStep (lmotsChainStep spec ident q i)) x y start steps

private theorem lmotsChain_eq_iterChain (spec : LMOTSHashSpec) (ident : List Byte)
    (q : Fin (2 ^ 32)) (i : Fin (2 ^ 16)) (x : List Byte) (start steps : ℕ)
    (h : start + steps < 2 ^ 8) :
    lmotsChain spec ident q i x start steps h =
      iterChain (extendStep (lmotsChainStep spec ident q i)) x start steps := by
  induction steps with
  | zero => rfl
  | succ s ih =>
    simp only [lmotsChain, iterChain, extendStep_of_lt _ (show start + s < 2 ^ 8 by omega), ih]

/-- Explicit LM-OTS chain-step inversion reduction `B_inv(A)`. -/
@[expose] noncomputable def lmotsChainInverter (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    (A : LMOTSOneTimeForger params State) :
    LMOTSInversionChallenge params → ProbComp (FixedBytes params.n) := fun ch => do
  let otherSK ← sampleFixedBytesVec params.chains params.n
  let C₁ ← sampleFixedBytes params.n
  let ends : Fin params.chains → List Byte :=
    Function.update (lmotsChainEnds spec params ident q (toByteListVec otherSK)) ch.chainIdx
      (lmotsChain spec ident q ⟨ch.chainIdx.val, lt_trans ch.chainIdx.isLt params.p_lt⟩
        ch.target.toList (ch.stepIdx.val + 1) (params.base - 1 - (ch.stepIdx.val + 1))
        (params.chain_bound (by omega)))
  let pk : FixedBytes params.n :=
    FixedBytes.ofListExact (lmotsPublicKeyHash spec params ident q ends)
      ((lmotsPublicKeyHash_length ..).trans hspec)
  let (m₁, st) ← A.chooseMsg pk
  let Q₁ := FixedBytes.ofListExact (lmotsMessageHash spec ident q C₁.toList m₁)
    ((lmotsMessageHash_length ..).trans hspec)
  let d₁ := lmotsMsgWithChecksum params Q₁.toList (FixedBytes.length_toList Q₁)
  if (d₁ ch.chainIdx).val = ch.stepIdx.val + 1 then
    let σ₁ : LMOTSFixedSig params :=
      ⟨C₁, Function.update (lmotsSignFixed spec params hspec ident q otherSK C₁ m₁).y
        ch.chainIdx ch.target⟩
    let (mStar, σStar) ← A.forge pk st σ₁
    let QStar := FixedBytes.ofListExact (lmotsMessageHash spec ident q σStar.c.toList mStar)
      ((lmotsMessageHash_length ..).trans hspec)
    let dStar := (lmotsMsgWithChecksum params QStar.toList (FixedBytes.length_toList QStar)
      ch.chainIdx).val
    return (if hlt : dStar ≤ ch.stepIdx.val then
      lmotsChainFixed spec params hspec ident q
        ⟨ch.chainIdx.val, lt_trans ch.chainIdx.isLt params.p_lt⟩
        (σStar.y ch.chainIdx) dStar (ch.stepIdx.val - dStar) (params.chain_bound (by omega))
    else zeroFixedBytes params.n)
  else return zeroFixedBytes params.n

/-- Non-message-hash branch of `lmotsExtractCollision`, factored over the fixed-size digests
`(Q₁, Q*)` so fixed-parameter PPT certification reuses the exact same definition. -/
@[expose] def lmotsExtractNonMsgCollision (spec : LMOTSHashSpec) (params : LMOTSParams)
    (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → FixedBytes params.n) (σStar : LMOTSFixedSig params)
    (Q₁ QStar : FixedBytes params.n) : LMOTSHashCollision :=
  let endsHonest := lmotsChainEnds spec params ident q (toByteListVec sk)
  let d₁ := lmotsMsgWithChecksum params Q₁.toList (FixedBytes.length_toList Q₁)
  let dStar := lmotsMsgWithChecksum params QStar.toList (FixedBytes.length_toList QStar)
  let endsForged := lmotsReconstructEndsOfDigest spec params ident q (toByteListVec σStar.y)
    QStar.toList (FixedBytes.length_toList QStar)
  if endsForged ≠ endsHonest then
    ⟨ident ++ u32Bytes q ++ lmotsDPblc ++ (List.ofFn endsForged).flatten,
     ident ++ u32Bytes q ++ lmotsDPblc ++ (List.ofFn endsHonest).flatten⟩
  else
    match firstBackwardsDigit d₁ dStar with
    | none => ⟨[], []⟩
    | some i =>
      let i16 : Fin (2 ^ 16) := ⟨i.val, lt_trans i.isLt params.p_lt⟩
      let xAt := lmotsChain spec ident q i16 (sk i).toList 0 (d₁ i).val
        (params.chain_bound (by have := (d₁ i).isLt; omega))
      let yAt := lmotsChain spec ident q i16 (σStar.y i).toList (dStar i).val
        ((d₁ i).val - (dStar i).val)
        (params.chain_bound (by have := (d₁ i).isLt; have := (dStar i).isLt; omega))
      match findLMOTSChainCollision spec ident q i16 xAt yAt (d₁ i).val
          (params.base - 1 - (d₁ i).val)
          (params.chain_bound (by have := (d₁ i).isLt; omega)) with
      | some (t, xt, yt) =>
          if ht : t < 2 ^ 8 then
            ⟨lmotsChainInput ident q i16 ⟨t, ht⟩ yt, lmotsChainInput ident q i16 ⟨t, ht⟩ xt⟩
          else ⟨[], []⟩
      | none => ⟨[], []⟩

/-- Deterministic LM-OTS hash collision extractor from `(sk, C₁, m₁, m*, σ*)`: handles
message-hash collision, `D_PBLC` public-key compression collision, and chain-step divergence. -/
@[expose] def lmotsExtractCollision (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (sk : Fin params.chains → FixedBytes params.n) (C₁ : FixedBytes params.n)
    (m₁ mStar : List Byte) (σStar : LMOTSFixedSig params) : LMOTSHashCollision :=
  let Q₁ := FixedBytes.ofListExact (lmotsMessageHash spec ident q C₁.toList m₁)
    ((lmotsMessageHash_length ..).trans hspec)
  let QStar := FixedBytes.ofListExact (lmotsMessageHash spec ident q σStar.c.toList mStar)
    ((lmotsMessageHash_length ..).trans hspec)
  if QStar = Q₁ then
    ⟨ident ++ u32Bytes q ++ lmotsDMesg ++ σStar.c.toList ++ mStar,
     ident ++ u32Bytes q ++ lmotsDMesg ++ C₁.toList ++ m₁⟩
  else
    lmotsExtractNonMsgCollision spec params ident q sk σStar Q₁ QStar

/-- Explicit LM-OTS collision-resistance (`CR`) reduction `B_cr(A)`. -/
@[expose] noncomputable def lmotsCollisionFinder (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    (A : LMOTSOneTimeForger params State) : Unit → ProbComp LMOTSHashCollision := fun _ => do
  let sk ← sampleFixedBytesVec params.chains params.n
  let C₁ ← sampleFixedBytes params.n
  let pk := lmotsGenPKFixed spec params hspec ident q sk
  let (m₁, st) ← A.chooseMsg pk
  let σ₁ := lmotsSignFixed spec params hspec ident q sk C₁ m₁
  let (mStar, σStar) ← A.forge pk st σ₁
  return lmotsExtractCollision spec params hspec ident q sk C₁ m₁ mStar σStar

private theorem fixedBytes_ofListExact_eq_iff {n : ℕ} {a b : List Byte}
    (ha : a.length = n) (hb : b.length = n) :
    FixedBytes.ofListExact a ha = FixedBytes.ofListExact b hb ↔ a = b :=
  ⟨fun h => by simpa only [FixedBytes.toList_ofListExact] using congrArg FixedBytes.toList h,
   fun h => FixedBytes.toList_injective (by simp only [FixedBytes.toList_ofListExact, h])⟩

private theorem lmotsExtractCollision_wins_of_collision_case {spec : LMOTSHashSpec}
    {params : LMOTSParams} {hspec : spec.n = params.n} {ident : List Byte} {q : Fin (2 ^ 32)}
    {sk : Fin params.chains → FixedBytes params.n} (C₁ : FixedBytes params.n)
    {m₁ mStar : List Byte} {σStar : LMOTSFixedSig params} (hne : mStar ≠ m₁)
    (hver : lmotsVerify spec params hspec ident q
      (lmotsGenPKFixed spec params hspec ident q sk).toList mStar σStar.toByteSig = true)
    (hcase :
      let Q₁ := lmotsMessageHash spec ident q C₁.toList m₁
      let QStar := lmotsMessageHash spec ident q σStar.c.toList mStar
      QStar = Q₁ ∨
        lmotsReconstructEnds spec params hspec ident q σStar.toByteSig mStar ≠
          lmotsChainEnds spec params ident q (toByteListVec sk) ∨
        ∃ i₀, firstBackwardsDigit
          (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec))
          (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec)) = some i₀ ∧
          (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec) i₀).val <
            (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i₀).val ∧
          lmotsChain spec ident q ⟨i₀.val, lt_trans i₀.isLt params.p_lt⟩ (σStar.y i₀).toList
            (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec) i₀).val
            ((lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i₀).val -
              (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec) i₀).val)
            (params.chain_bound (by
              have := (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i₀).isLt
              have := (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec) i₀).isLt
              omega)) ≠
            ((lmotsSignFixed spec params hspec ident q sk C₁ m₁).y i₀).toList) :
    let col := lmotsExtractCollision spec params hspec ident q sk C₁ m₁ mStar σStar
    col.first ≠ col.second ∧ spec.h col.first = spec.h col.second := by
  set Q₁ := lmotsMessageHash spec ident q C₁.toList m₁
  set QStar := lmotsMessageHash spec ident q σStar.c.toList mStar
  set endsHonest := lmotsChainEnds spec params ident q (toByteListVec sk)
  set endsForged := lmotsReconstructEnds spec params hspec ident q σStar.toByteSig mStar
  have hpkEq : lmotsPublicKeyHash spec params ident q endsForged =
      lmotsPublicKeyHash spec params ident q endsHonest := by
    have hv := of_decide_eq_true (by simpa only [lmotsVerify, lmotsPKFromSig] using hver)
    exact hv.2.2.2.trans (FixedBytes.toList_ofListExact _ _)
  by_cases hQ : QStar = Q₁
  · simp only [lmotsExtractCollision, fixedBytes_ofListExact_eq_iff, show QStar = Q₁ from hQ,
      ↓reduceIte, Q₁, QStar]
    exact ⟨fun h => hne (List.append_inj h (by simp only [List.length_append,
      FixedBytes.length_toList])).2, hQ⟩
  · have hQ' : lmotsMessageHash spec ident q σStar.c.toList mStar ≠
        lmotsMessageHash spec ident q C₁.toList m₁ := hQ
    simp only [lmotsExtractCollision, lmotsExtractNonMsgCollision, fixedBytes_ofListExact_eq_iff,
      hQ', ↓reduceIte, lmotsMsgWithChecksum_ofListExact, lmotsReconstructEndsOfDigest_ofListExact]
    by_cases hEnds : endsForged ≠ endsHonest
    · have hEnds' : lmotsReconstructEndsOfDigest spec params ident q (toByteListVec σStar.y)
          (lmotsMessageHash spec ident q σStar.c.toList mStar)
          ((lmotsMessageHash_length ..).trans hspec) ≠
          lmotsChainEnds spec params ident q (toByteListVec sk) := hEnds
      rw [ite_eq_left_iff.mpr fun h => absurd hEnds' h]
      refine ⟨fun h => hEnds (List.ofFn_injective (List.eq_iff_flatten_eq.mpr
        ⟨List.append_cancel_left h, ?_⟩)), hpkEq⟩
      simp only [List.map_ofFn, Function.comp_def]
      congr 1; funext i
      exact (lmotsChain_length spec ident q _ (by simp [LMOTSFixedSig.toByteSig, toByteListVec,
        hspec]) _ _ _).trans (lmotsChain_length spec ident q _ (by simp [toByteListVec,
        hspec]) _ _ _).symm
    · push Not at hEnds
      rcases hcase with h1 | h2 | ⟨i₀, hfind, hlt, hdiv⟩
      · exact absurd h1 hQ
      · exact absurd hEnds h2
      · set i16 : Fin (2 ^ 16) := ⟨i₀.val, lt_trans i₀.isLt params.p_lt⟩
        set d₁ := (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i₀).val
        set dStar := (lmotsMsgWithChecksum params QStar ((spec.h_length _).trans hspec) i₀).val
        set step := extendStep (lmotsChainStep spec ident q i16)
        have hd₁_lt := (lmotsMsgWithChecksum params Q₁ ((spec.h_length _).trans hspec) i₀).isLt
        have hEndI := congrFun hEnds i₀
        simp only [endsForged, endsHonest, lmotsReconstructEnds, lmotsReconstructEndsOfDigest,
          lmotsChainEnds, LMOTSFixedSig.toByteSig, toByteListVec, lmotsChain_eq_iterChain] at hEndI
        obtain ⟨t, xt, yt, hlo, hhi, hfc, _, _, hdiff, hstep⟩ :=
          findIterChainCollision_spec
            (by simpa only [lmotsSignFixed, toList_lmotsChainFixed, lmotsChain_eq_iterChain]
              using hdiv)
            (iterChain_same_end (Nat.le_of_lt hlt) (Nat.le_sub_one_of_lt hd₁_lt) hEndI)
        have ht8 : t < 2 ^ 8 := by have := params.base_le_256; omega
        have hEnds' : ¬ lmotsReconstructEndsOfDigest spec params ident q (toByteListVec σStar.y)
            (lmotsMessageHash spec ident q σStar.c.toList mStar)
            ((lmotsMessageHash_length ..).trans hspec) ≠
            lmotsChainEnds spec params ident q (toByteListVec sk) := not_not.mpr hEnds
        simp only [hEnds', ↓reduceIte, hfind, findLMOTSChainCollision, lmotsChain_eq_iterChain]
        dsimp only [step, i16, d₁, dStar, Q₁, QStar] at hfc hstep ⊢
        simp only [hfc, ht8, ↓reduceDIte, extendStep_of_lt _ ht8] at hstep ⊢
        exact ⟨fun h => hdiff (List.append_cancel_left h), hstep⟩

private def lmotsInvHit (spec : LMOTSHashSpec) (params : LMOTSParams) (hspec : spec.n = params.n)
    (ident : List Byte) (q : Fin (2 ^ 32)) (sk : Fin params.chains → FixedBytes params.n)
    (i : Fin params.chains) (k : Fin (params.base - 1)) (mStar : List Byte)
    (σStar : LMOTSFixedSig params) : Bool :=
  let QStar := lmotsMessageHash spec ident q σStar.c.toList mStar
  let hQStar : QStar.length = params.n := (spec.h_length _).trans hspec
  let dStar := (lmotsMsgWithChecksum params QStar hQStar i).val
  let i16 : Fin (2 ^ 16) := ⟨i.val, lt_trans i.isLt params.p_lt⟩
  let target := lmotsChain spec ident q i16 (sk i).toList 0 (k.val + 1)
    (params.chain_bound (by omega))
  if hlt : dStar ≤ k.val then
    decide (lmotsChainStep spec ident q i16 ⟨k.val, params.chain_bound (by omega)⟩
      (lmotsChain spec ident q i16 (σStar.y i).toList dStar (k.val - dStar)
        (params.chain_bound (by omega))) = target)
  else
    decide (lmotsChainStep spec ident q i16 ⟨k.val, params.chain_bound (by omega)⟩
      (zeroFixedBytes params.n).toList = target)

private theorem eval_lmotsChainInversionGame_lmotsChainInverter (spec : LMOTSHashSpec)
    {params : LMOTSParams} (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    {State : Type} (A : LMOTSOneTimeForger params State) :
    letI : Nonempty (Fin params.chains) := ⟨⟨0, params.chains_pos⟩⟩
    letI : Nonempty (Fin (params.base - 1)) := ⟨⟨0, params.base_sub_one_pos⟩⟩
    lmotsChainInversionGame spec params hspec ident q
      (lmotsChainInverter spec params hspec ident q A) =
    ProbComp.eval (do
      let sk ← sampleFixedBytesVec params.chains params.n
      let C₁ ← sampleFixedBytes params.n
      let pk := lmotsGenPKFixed spec params hspec ident q sk
      let (m₁, st) ← A.chooseMsg pk
      let i ← ProbComp.uniform (Fin params.chains)
      let k ← ProbComp.uniform (Fin (params.base - 1))
      let Q₁ := lmotsMessageHash spec ident q C₁.toList m₁
      let hQ₁ : Q₁.length = params.n := (spec.h_length _).trans hspec
      if (lmotsMsgWithChecksum params Q₁ hQ₁ i).val = k.val + 1 then
        let σ₁ := lmotsSignFixed spec params hspec ident q sk C₁ m₁
        let (mStar, σStar) ← A.forge pk st σ₁
        return lmotsInvHit spec params hspec ident q sk i k mStar σStar
      else
        return decide (lmotsChainStep spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
          ⟨k.val, params.chain_bound (by omega)⟩ (zeroFixedBytes params.n).toList =
          lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ (sk i).toList 0 (k.val + 1)
            (params.chain_bound (by omega)))) := by
  let : Nonempty (Fin params.chains) := ⟨⟨0, params.chains_pos⟩⟩
  let : Nonempty (Fin (params.base - 1)) := ⟨⟨0, params.base_sub_one_pos⟩⟩
  simp only [lmotsChainInversionGame, lmotsChainInverter, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform]
  pmf_hoist (PMF.uniformOfFintype (Fin (params.base - 1)))
  pmf_hoist (PMF.uniformOfFintype (Fin params.chains))
  simp only [PMF.bind_bind]
  refine eval_uniform_pair_sampleVec_update fun i k sk₀ otherSK => ?_
  set sk := Function.update otherSK i sk₀
  set target := lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
    sk₀ 0 (k.val + 1) (params.chain_bound (by omega))
  set ends' := Function.update (lmotsChainEnds spec params ident q (toByteListVec otherSK)) i
    (lmotsChain spec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩ target.toList (k.val + 1)
      (params.base - 1 - (k.val + 1)) (params.chain_bound (by omega)))
  have hends : ends' = lmotsChainEnds spec params ident q (toByteListVec sk) := funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa only [ends', Function.update_self, lmotsChainEnds, toByteListVec, sk, target,
        toList_lmotsChainFixed, Nat.zero_add,
        show k.val + 1 + (params.base - 1 - (k.val + 1)) = params.base - 1 by omega] using
        lmotsChain_add spec ident q ⟨j.val, lt_trans j.isLt params.p_lt⟩ sk₀.toList 0 (k.val + 1)
          (params.base - 1 - (k.val + 1)) (params.chain_bound (by omega))
    · simp only [ends', Function.update_of_ne hj, lmotsChainEnds, toByteListVec, sk]
  have hpk : FixedBytes.ofListExact (lmotsPublicKeyHash spec params ident q ends')
      ((lmotsPublicKeyHash_length ..).trans hspec) = lmotsGenPKFixed spec params hspec ident q sk :=
    FixedBytes.toList_injective (by
      simp only [lmotsGenPKFixed, lmotsGenPK, FixedBytes.toList_ofListExact, hends]
      exact (FixedBytes.toList_ofListExact _ _).symm)
  rw [hpk]
  refine PMF.bind_congr_on_support _ _ _ fun C₁ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨m₁, st⟩ _ => ?_
  simp only [lmotsMsgWithChecksum_ofListExact]
  by_cases hhit : (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q C₁.toList m₁)
      ((spec.h_length _).trans hspec) i).val = k.val + 1
  · simp only [hhit, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
    rw [show (⟨C₁, Function.update (lmotsSignFixed spec params hspec ident q otherSK C₁ m₁).y i
        target⟩ : LMOTSFixedSig params) = lmotsSignFixed spec params hspec ident q sk C₁ m₁ from
      LMOTSFixedSig.ext rfl (funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · exact FixedBytes.toList_injective (by
            simp only [Function.update_self, lmotsSignFixed, sk, target, toList_lmotsChainFixed,
              hhit])
        · simp only [Function.update_of_ne hj, lmotsSignFixed, sk])]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨mStar, σStar⟩ _ => ?_
    by_cases hlt : (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q σStar.c.toList mStar)
        ((lmotsMessageHash_length ..).trans hspec) i).val ≤ k.val <;>
      simp only [hlt, ↓reduceDIte, lmotsInvHit, PMF.pure_bind, target, toList_lmotsChainFixed, sk,
        Function.update_self, lmotsMsgWithChecksum_ofListExact]
  · simp only [hhit, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, target, toList_lmotsChainFixed,
      sk, Function.update_self]

/-- **Concrete LM-OTS one-time EUF-CMA reduction**: for every two-stage one-time forger `A`,
forging probability is bounded by `p * (2^w - 1)` times the chain-step inversion probability of
`lmotsChainInverter A` plus the plain collision-resistance (`CR`) probability of
`lmotsCollisionFinder A`. -/
theorem lmots_oneTime_eufCma_bound (spec : LMOTSHashSpec) {params : LMOTSParams}
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    (A : LMOTSOneTimeForger params State) :
    Game.succProbability (lmotsOneTimeEufCmaGame spec params hspec ident q A) ≤
      ((params.chains * (params.base - 1) : ℕ) : ℝ≥0) *
        Game.succProbability (lmotsChainInversionGame spec params hspec ident q
          (lmotsChainInverter spec params hspec ident q A)) +
      Game.succProbability (lmotsHashCollisionGame spec
        (lmotsCollisionFinder spec params hspec ident q A)) := by
  let : Nonempty (Fin params.chains) := ⟨⟨0, params.chains_pos⟩⟩
  let : Nonempty (Fin (params.base - 1)) := ⟨⟨0, params.base_sub_one_pos⟩⟩
  refine succProbability_le_natMul_add ?_
  rw [eval_lmotsChainInversionGame_lmotsChainInverter]
  simp only [lmotsOneTimeEufCmaGame, lmotsHashCollisionGame, lmotsCollisionFinder,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_le_mul_add _ _ _ _ _ _ fun sk =>
    PMF.bind_apply_le_mul_add _ _ _ _ _ _ fun C₁ =>
      PMF.bind_apply_le_mul_add _ _ _ _ _ _ fun ⟨m₁, st⟩ => ?_
  simp_rw [apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_pure_le_double_fin_guard_add (k := params.chains) (m := params.base - 1) _ _ _ _
    _ _ fun ⟨mStar, σStar⟩ hwin => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
  set Q₁ := lmotsMessageHash spec ident q C₁.toList m₁
  set QStar := lmotsMessageHash spec ident q σStar.c.toList mStar
  by_cases hQ : QStar = Q₁
  · exact Or.inr (decide_eq_true
      (lmotsExtractCollision_wins_of_collision_case C₁ hwin.1 hwin.2 (Or.inl hQ)))
  · by_cases hEnds : lmotsReconstructEnds spec params hspec ident q σStar.toByteSig mStar ≠
        lmotsChainEnds spec params ident q (toByteListVec sk)
    · exact Or.inr (decide_eq_true
        (lmotsExtractCollision_wins_of_collision_case C₁ hwin.1 hwin.2 (Or.inr (Or.inl hEnds))))
    · obtain ⟨i₀, hfind, hlt₀⟩ := exists_firstBackwardsDigit_eq_some
        (exists_lmotsMsgWithChecksum_lt params ((lmotsMessageHash_length ..).trans hspec)
          ((lmotsMessageHash_length ..).trans hspec) (Ne.symm hQ))
      set d₁ := (lmotsMsgWithChecksum params Q₁ ((lmotsMessageHash_length ..).trans hspec) i₀).val
      set dStar :=
        (lmotsMsgWithChecksum params QStar ((lmotsMessageHash_length ..).trans hspec) i₀).val
      have hd₁_lt :=
        (lmotsMsgWithChecksum params Q₁ ((lmotsMessageHash_length ..).trans hspec) i₀).isLt
      have hlt₀' : dStar < d₁ := hlt₀
      by_cases heq : lmotsChain spec ident q ⟨i₀.val, lt_trans i₀.isLt params.p_lt⟩
          (σStar.y i₀).toList dStar (d₁ - dStar) (params.chain_bound (by omega)) =
          ((lmotsSignFixed spec params hspec ident q sk C₁ m₁).y i₀).toList
      · refine Or.inl ⟨i₀, ⟨d₁ - 1, by omega⟩, by change d₁ = d₁ - 1 + 1; omega, ?_⟩
        have hstep := iterChain_step_of_eq hlt₀'
          (by simpa only [lmotsChain_eq_iterChain, lmotsSignFixed, toList_lmotsChainFixed, d₁, Q₁]
            using heq)
        have hle : (lmotsMsgWithChecksum params (lmotsMessageHash spec ident q σStar.c.toList mStar)
            ((spec.h_length _).trans hspec) i₀).val ≤ d₁ - 1 := by change dStar ≤ d₁ - 1; omega
        simp only [lmotsInvHit, hle, ↓reduceDIte, decide_eq_true_eq, lmotsChain_eq_iterChain]
        simpa only [d₁, dStar, Q₁, QStar,
          extendStep_of_lt _ (params.chain_bound (x := d₁ - 1) (by omega))] using hstep
      · exact Or.inr (decide_eq_true (lmotsExtractCollision_wins_of_collision_case C₁ hwin.1 hwin.2
          (Or.inr (Or.inr ⟨i₀, hfind, hlt₀, heq⟩))))

/-- `lmotsMessageHash` wrapped into `FixedBytes params.n` is polynomial-time computable in
`(C, msg)` whenever `spec.h` is polynomial-time computable on arbitrary byte strings. -/
theorem computableInPolyTime_lmotsMessageHashFixed (spec : LMOTSHashSpec)
    (params : LMOTSParams) (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (hH : ComputableInPolyTime spec.h encByteString encByteString) :
    ComputableInPolyTime
      (fun p : FixedBytes params.n × List Byte =>
        FixedBytes.ofListExact (lmotsMessageHash spec ident q p.1.toList p.2)
          ((lmotsMessageHash_length ..).trans hspec))
      (encProd (encFixedBytes params.n) encByteString) (encFixedBytes params.n) := by
  have htoList := computableInPolyTime_fixedBytes_toList params.n
  have hhash : ComputableInPolyTime
      (fun p : FixedBytes params.n × List Byte => lmotsMessageHash spec ident q p.1.toList p.2)
      (encProd (encFixedBytes params.n) encByteString) encByteString := by
    unfold lmotsMessageHash
    have h1 := htoList.comp (ComputableInPolyTime.fst (encFixedBytes params.n) encByteString)
    exact hH.comp (by realize_ppt)
  exact computableInPolyTime_ofListExact hhash fun _ => (lmotsMessageHash_length ..).trans hspec

/-- `lmotsSignFixed` is polynomial-time computable in `(sk, C, msg)` for fixed `params` when
`spec.h` is polytime on arbitrary byte strings (the fixed-size chain mapping uses
`ComputableInPolyTime.of_finite`). -/
theorem computableInPolyTime_lmotsSignFixed (spec : LMOTSHashSpec) (params : LMOTSParams)
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32))
    (hH : ComputableInPolyTime spec.h encByteString encByteString) :
    ComputableInPolyTime
      (fun p : ((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) × List Byte =>
        lmotsSignFixed spec params hspec ident q p.1.1 p.1.2 p.2)
      (encProd (encProd (encFixedBytesVec params.chains params.n) (encFixedBytes params.n))
        encByteString) (encLMOTSFixedSig params) := by
  have hQ := computableInPolyTime_lmotsMessageHashFixed spec params hspec ident q hH
  have hfin : ComputableInPolyTime
      (fun r : ((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) ×
          FixedBytes params.n =>
        (⟨r.1.2, fun i =>
          let a := (lmotsMsgWithChecksum params r.2.toList (FixedBytes.length_toList r.2) i).val
          lmotsChainFixed spec params hspec ident q ⟨i.val, lt_trans i.isLt params.p_lt⟩
            (r.1.1 i) 0 a
            (params.chain_bound (by
              have := (lmotsMsgWithChecksum params r.2.toList
                (FixedBytes.length_toList r.2) i).isLt; omega))⟩ : LMOTSFixedSig params))
      (encProd (encProd (encFixedBytesVec params.chains params.n) (encFixedBytes params.n))
        (encFixedBytes params.n)) (encLMOTSFixedSig params) := ComputableInPolyTime.of_finite _
  have hK : ComputableInPolyTime
      (fun p : ((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) × List Byte =>
        p.1)
      (encProd (encProd (encFixedBytesVec params.chains params.n) (encFixedBytes params.n))
        encByteString)
      (encProd (encFixedBytesVec params.chains params.n) (encFixedBytes params.n)) := by realize_ppt
  have hCM : ComputableInPolyTime
      (fun p : ((Fin params.chains → FixedBytes params.n) × FixedBytes params.n) × List Byte =>
        (p.1.2, p.2))
      (encProd (encProd (encFixedBytesVec params.chains params.n) (encFixedBytes params.n))
        encByteString) (encProd (encFixedBytes params.n) encByteString) := by realize_ppt
  exact (hfin.comp (hK.prod (hQ.comp hCM))).of_enc_eq fun p =>
    congrArg (encLMOTSFixedSig params) (by
      simp only [Function.comp_def, lmotsSignFixed]
      refine LMOTSFixedSig.ext rfl (funext fun i => ?_)
      have hdig := congrArg (fun f => (f i).val) (lmotsMsgWithChecksum_ofListExact params
        ((lmotsMessageHash_length spec ident q p.1.2.toList p.2).trans hspec)
        (FixedBytes.length_toList _))
      exact lmotsChainFixed_congr_args spec params hspec ident q _ (p.1.1 i) rfl hdig.symm _ _)

/-- **Fixed-parameter strict-PPT efficiency certificate for `lmotsChainInverter`**: requires
`spec.h` polytime on arbitrary `List Byte` messages (`hH`) and `A.IsPPT`. For fixed `params`,
fixed-size chain/public-key maps use `ComputableInPolyTime.of_finite` (non-uniform in `params`). -/
theorem isPPTOn_lmotsChainInverter (spec : LMOTSHashSpec) {params : LMOTSParams}
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    {encState : State ↪ List Bool}
    (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {A : LMOTSOneTimeForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encLMOTSInversionChallenge params) (encFixedBytes params.n)
      (lmotsChainInverter spec params hspec ident q A) := by
  have := finite_lmotsInversionChallenge params
  have := finite_lmotsFixedSig params
  have := isPPTOn_sampleFixedBytesVec (encLMOTSInversionChallenge params) params.chains params.n
  have := isPPTOn_sampleFixedBytes
    (encProd (encLMOTSInversionChallenge params) (encFixedBytesVec params.chains params.n)) params.n
  have := hA.chooseMsg
  have := hA.forge
  have := computableInPolyTime_lmotsMessageHashFixed spec params hspec ident q hH
  have := computableInPolyTime_lmotsSignFixed spec params hspec ident q hH
  have : ComputableInPolyTime (fun s : LMOTSFixedSig params => s.c)
      (encLMOTSFixedSig params) (encFixedBytes params.n) := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : LMOTSInversionChallenge params × (Fin params.chains → FixedBytes params.n) =>
        FixedBytes.ofListExact
          (lmotsPublicKeyHash spec params ident q
            (Function.update (lmotsChainEnds spec params ident q (toByteListVec p.2)) p.1.chainIdx
              (lmotsChain spec ident q ⟨p.1.chainIdx.val, lt_trans p.1.chainIdx.isLt params.p_lt⟩
                p.1.target.toList (p.1.stepIdx.val + 1) (params.base - 1 - (p.1.stepIdx.val + 1))
                (params.chain_bound (by omega)))))
          ((lmotsPublicKeyHash_length ..).trans hspec))
      (encProd (encLMOTSInversionChallenge params) (encFixedBytesVec params.chains params.n))
      (encFixedBytes params.n) := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : LMOTSInversionChallenge params × FixedBytes params.n =>
        decide ((lmotsMsgWithChecksum params p.2.toList (FixedBytes.length_toList p.2)
          p.1.chainIdx).val = p.1.stepIdx.val + 1))
      (encProd (encLMOTSInversionChallenge params) (encFixedBytes params.n)) encBool :=
    ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : LMOTSInversionChallenge params × FixedBytes params.n × LMOTSFixedSig params =>
        (⟨p.2.1, Function.update p.2.2.y p.1.chainIdx p.1.target⟩ : LMOTSFixedSig params))
      (encProd (encLMOTSInversionChallenge params)
        (encProd (encFixedBytes params.n) (encLMOTSFixedSig params)))
      (encLMOTSFixedSig params) := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : LMOTSInversionChallenge params × LMOTSFixedSig params × FixedBytes params.n =>
        if hlt : (lmotsMsgWithChecksum params p.2.2.toList (FixedBytes.length_toList p.2.2)
            p.1.chainIdx).val ≤ p.1.stepIdx.val then
          lmotsChainFixed spec params hspec ident q
            ⟨p.1.chainIdx.val, lt_trans p.1.chainIdx.isLt params.p_lt⟩
            (p.2.1.y p.1.chainIdx)
            (lmotsMsgWithChecksum params p.2.2.toList (FixedBytes.length_toList p.2.2)
              p.1.chainIdx).val
            (p.1.stepIdx.val - (lmotsMsgWithChecksum params p.2.2.toList
              (FixedBytes.length_toList p.2.2) p.1.chainIdx).val)
            (params.chain_bound (by omega))
        else zeroFixedBytes params.n)
      (encProd (encLMOTSInversionChallenge params)
        (encProd (encLMOTSFixedSig params) (encFixedBytes params.n)))
      (encFixedBytes params.n) := ComputableInPolyTime.of_finite _
  unfold lmotsChainInverter
  dsimp only
  realize_ppt

/-- **Fixed-parameter strict-PPT efficiency certificate for `lmotsCollisionFinder`**: requires
`spec.h` polytime on arbitrary `List Byte` messages (`hH`) and `A.IsPPT`. For fixed `params`,
fixed-size chain/public-key/extraction maps use `ComputableInPolyTime.of_finite` (non-uniform in
`params`). -/
theorem isPPTOn_lmotsCollisionFinder (spec : LMOTSHashSpec) {params : LMOTSParams}
    (hspec : spec.n = params.n) (ident : List Byte) (q : Fin (2 ^ 32)) {State : Type}
    {encState : State ↪ List Bool}
    (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {A : LMOTSOneTimeForger params State} (hA : A.IsPPT encState) :
    IsPPTOn encUnit encLMOTSHashCollision
      (lmotsCollisionFinder spec params hspec ident q A) := by
  have := finite_lmotsFixedSig params
  have := isPPTOn_sampleFixedBytesVec encUnit params.chains params.n
  have := isPPTOn_sampleFixedBytes
    (encProd encUnit (encFixedBytesVec params.chains params.n)) params.n
  have := hA.chooseMsg
  have := hA.forge
  have := computableInPolyTime_fixedBytes_toList params.n
  have := computableInPolyTime_lmotsMessageHashFixed spec params hspec ident q hH
  have := computableInPolyTime_lmotsSignFixed spec params hspec ident q hH
  have : ComputableInPolyTime (fun sk : Fin params.chains → FixedBytes params.n =>
      lmotsGenPKFixed spec params hspec ident q sk)
      (encFixedBytesVec params.chains params.n) (encFixedBytes params.n) :=
    ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime (fun s : LMOTSFixedSig params => s.c)
      (encLMOTSFixedSig params) (encFixedBytes params.n) := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime (fun p : FixedBytes params.n × FixedBytes params.n =>
      decide (p.1 = p.2))
      (encProd (encFixedBytes params.n) (encFixedBytes params.n)) encBool :=
    ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun p : (Fin params.chains → FixedBytes params.n) × LMOTSFixedSig params ×
          FixedBytes params.n × FixedBytes params.n =>
        lmotsExtractNonMsgCollision spec params ident q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encFixedBytesVec params.chains params.n)
        (encProd (encLMOTSFixedSig params)
          (encProd (encFixedBytes params.n) (encFixedBytes params.n))))
      encLMOTSHashCollision := ComputableInPolyTime.of_finite _
  unfold lmotsCollisionFinder lmotsExtractCollision
  dsimp only
  realize_ppt

/-- Game-level 16-byte identifier boundary witness: when `ident.length ≠ 16`, `lmotsVerify` rejects
every candidate forgery, so `lmotsOneTimeEufCmaGame` has `Game.succProbability = 0` for every
adversary `A`. -/
private example (spec : LMOTSHashSpec) (params : LMOTSParams) (hspec : spec.n = params.n)
    {ident : List Byte} (hident : ident.length ≠ 16) (q : Fin (2 ^ 32)) {State : Type}
    (A : LMOTSOneTimeForger params State) :
    Game.succProbability (lmotsOneTimeEufCmaGame spec params hspec ident q A) = 0 := by
  have hzero : lmotsOneTimeEufCmaGame spec params hspec ident q A = PMF.pure false := by
    simp only [lmotsOneTimeEufCmaGame,
      lmotsVerify_eq_false_of_ident_length_ne spec params hspec hident, Bool.and_false,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  simp [Game.succProbability, hzero]

end Cslib.Crypto.Protocols.HashSig
