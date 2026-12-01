/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# KP800 state layout, domain separation, and ideal-permutation commitment bounds for VOLE-ACT

This module formalizes the `100`-byte (`800`-bit) single-permutation, truncated-output `Keccak-p`
(`KP800`) input-block layouts specified in [*VOLE-ACT*][VOLEACT2026] (`#kp800-commitment` and
`#kp800-tag`) and specializes the generic ideal-permutation commitment bounds from
`Cslib.Crypto.Protocols.Commitment.IdealPerm` to both the draft's fixed-slot encoding and a
contiguous-packed parameter-family variant.

## Commitment and tag state encodings

A `KP800` state `FixedBytes 100` (`800` bits) splits via `kp800StateSplitEquiv` into a `32`-byte
(`256`-bit) output digest `FixedBytes 32` and a `68`-byte (`544`-bit) discarded tail
`FixedBytes 68`. This file treats two distinct `100`-byte commitment block layouts:

* **Draft fixed-slot layout (`comSlotBytes`, `comSlotState`, `kp800ComSlotPermSpec`)**: matches
  [VOLEACT2026] `#kp800-commitment` for any configuration satisfying `rLen ≤ 25` and
  `variableBytes ≤ 68` (including `kp800ComDefault` with `rLen = 16` and `kp800ComUpgrade20` with
  `rLen = 20`). It places `r` in a `25`-byte slot followed by `(ctx, t, nf)` in a `68`-byte slot:
  `"rata" || ver || "c0" || r || 0^(25 - rLen) || ctx || t || nf || 0^(68 - variableBytes)`.
  Whenever `rLen < 25`, `25 - rLen` zero bytes sit between `r` and `ctx`.
* **Contiguous budget-family layout (`comBudgetBytes`, `comBudgetState`,
  `kp800ComBudgetPermSpec`)**: packs all fields before a single trailing zero block,
  `"rata" || ver || "c0" || r || ctx || t || nf || 0^padLen`, allowing hypothetical re-layouts with
  `rLen > 25` (such as `kp800ComRelayout26` and `kp800ComRelayout32`). For `rLen < 25` with a
  nonzero `ctx` byte, `comSlotState` and `comBudgetState` are distinct byte blocks
  (`comSlotState_ne_comBudgetState`), while both valid-input subsets have cardinality
  `2 ^ (8 * (rLen + variableBytes))` (`card_validComSlotStates`, `card_validComBudgetStates`).
* **Draft tag input layout (`tagBytes`, `tagState`)**: matches [VOLEACT2026] `#kp800-tag` for any
  refund byte length `L ≤ 36`:
  `"rata" || ver || "t0" || 0^25 || c || x || 0^(36 - L)` for `c : FixedBytes 32` and
  `x : FixedBytes L`. The draft's tag output is the first `m_uov` bytes of the final state rather
  than the `32`-byte digest used by `kp800StateSplitEquiv`, and this module proves no security
  bound for `Tag`.

## Scope and gaps

* **Static hiding only**: `kp800ComSlot_idealPerm_hiding_le` and
  `kp800ComBudget_idealPerm_hiding_le` quantify `m₀, m₁ : ComInput` before `π` is sampled or
  queried; adaptive message choices depending on permutation queries are out of scope.
* **Target-preimage resistance, not collision binding**:
  `kp800ComSlot_idealPerm_targetPreimage_le` and `kp800ComBudget_idealPerm_targetPreimage_le` bound
  the probability of finding a valid input mapping to a fixed digest `cStar` chosen before
  queries, with denominator `|State| - (Q_fwd + Q_inv + 1)`. Collision binding (producing any two
  distinct openings sharing a digest, e.g. via `~2^128` birthday search on a `256`-bit digest) is
  not addressed.
* **No `Tag` security bound and no concrete permutation**: this module proves injectivity and
  commitment/tag domain separation for `tagState`, without proving a security bound for `Tag`.
  Concrete `Keccak-p[800]` permutations, PPT resource bounds, and zero-knowledge soundness are not
  formalized here, and `kp800_rLen_lt_or_padLen_lt` is purely combinatorial byte arithmetic.

## Main definitions

* `Cslib.Crypto.AnonymousToken.ComBudgetConfig`: byte-length budget partitioning a `100`-byte
  commitment input block (`7`-byte prefix, `r`, `nf`, `ctx`, `t`, and padding).
* `Cslib.Crypto.AnonymousToken.kp800ComDefault`,
  `Cslib.Crypto.AnonymousToken.kp800ComUpgrade20`,
  `Cslib.Crypto.AnonymousToken.kp800ComRelayout26`,
  `Cslib.Crypto.AnonymousToken.kp800ComRelayout32`: representative `100`-byte parameter choices.
* `Cslib.Crypto.AnonymousToken.kp800DstCom`, `Cslib.Crypto.AnonymousToken.kp800DstTag`:
  `7`-byte domain-separation prefixes `"rata" || ver || "c0"` and `"rata" || ver || "t0"`.
* `Cslib.Crypto.AnonymousToken.ComInput`: message tuple `(ctx, t, nf)` committed by `KP800`.
* `Cslib.Crypto.AnonymousToken.comSlotBytes`, `Cslib.Crypto.AnonymousToken.comSlotState`: draft
  fixed-slot commitment block encoding (`rLen ≤ 25`, `variableBytes ≤ 68`).
* `Cslib.Crypto.AnonymousToken.comBudgetBytes`, `Cslib.Crypto.AnonymousToken.comBudgetState`:
  contiguous trailing-pad commitment block encoding for arbitrary `ComBudgetConfig`.
* `Cslib.Crypto.AnonymousToken.tagBytes`, `Cslib.Crypto.AnonymousToken.tagState`: KP800 tag input
  block `"rata" || ver || "t0" || 0^25 || c || x || 0^(36 - L)` (`L ≤ 36`).
* `Cslib.Crypto.AnonymousToken.kp800StateSplitEquiv`: equivalence splitting `FixedBytes 100` into
  `FixedBytes 32 × FixedBytes 68`.
* `Cslib.Crypto.AnonymousToken.kp800ComSlotPermSpec`,
  `Cslib.Crypto.AnonymousToken.kp800ComBudgetPermSpec`: `PermCommitmentSpec` instantiations for
  the draft fixed-slot and generalized budget-family encodings.

## Main results

* `Cslib.Crypto.AnonymousToken.comSlotState_inj`,
  `Cslib.Crypto.AnonymousToken.comBudgetState_inj`,
  `Cslib.Crypto.AnonymousToken.tagState_inj`: injectivity of all three input encodings.
* `Cslib.Crypto.AnonymousToken.comSlotState_ne_tagState`,
  `Cslib.Crypto.AnonymousToken.comBudgetState_ne_tagState`: domain separation between commitment
  and tag blocks (`'c' ≠ 't'` at byte `5`).
* `Cslib.Crypto.AnonymousToken.comSlotState_ne_comBudgetState`: layout separation when `rLen < 25`
  and `ctx` begins with a nonzero byte.
* `Cslib.Crypto.AnonymousToken.card_validComSlotStates`,
  `Cslib.Crypto.AnonymousToken.card_validComBudgetStates`,
  `Cslib.Crypto.AnonymousToken.card_validTagStates`: exact valid input-set cardinalities.
* `Cslib.Crypto.AnonymousToken.kp800ComSlot_idealPerm_hiding_le`,
  `Cslib.Crypto.AnonymousToken.kp800ComSlot_idealPerm_targetPreimage_le`: static hiding and
  fixed-target preimage bounds for the draft fixed-slot layout.
* `Cslib.Crypto.AnonymousToken.kp800ComBudget_idealPerm_hiding_le`,
  `Cslib.Crypto.AnonymousToken.kp800ComBudget_idealPerm_targetPreimage_le`: static hiding and
  fixed-target preimage bounds for the generalized budget-family layout.
* `Cslib.Crypto.AnonymousToken.kp800_rLen_lt_or_padLen_lt`: under `nfLen = 24`,
  `ctxLen = 16`, `lLen = 8`, any `ComBudgetConfig` satisfies `rLen < 32 ∨ padLen < 16`.

## References

* [*VOLE-ACT*][VOLEACT2026], KP800 Commitment (`#kp800-commitment`) and KP800 Tag (`#kp800-tag`).
-/

public section

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.Commitment.IdealPerm
open Probability OracleComp RandomPermutation
open scoped ENNReal NNReal

/-- Byte-length budget partitioning a `100`-byte (`800`-bit) `KP800` commitment input block into a
`7`-byte DST/version header (`"rata" || ver || "c0"`), opening `r`, variable fields `(ctx, t, nf)`,
and total zero-padding `padLen`. -/
structure ComBudgetConfig where
  /-- Protocol version byte `ver` appearing at index `4` of the `7`-byte DST header. -/
  ver : Byte := 0
  /-- Length in bytes of the commitment opening `r`. -/
  rLen : ℕ
  /-- Length in bytes of the nullifier `nf`. -/
  nfLen : ℕ
  /-- Length in bytes of the context string `ctx`. -/
  ctxLen : ℕ
  /-- Length in bytes of the tag or credit-value field `t`. -/
  lLen : ℕ
  /-- Total number of zero-padding bytes in the `100`-byte commitment block. -/
  padLen : ℕ
  /-- Exact `100`-byte (`800`-bit) block conservation invariant. -/
  htotal : 7 + rLen + nfLen + ctxLen + lLen + padLen = 100

/-- Number of variable-field bytes (`nfLen + ctxLen + lLen`) placed in the `68`-byte slot of the
draft `KP800` commitment layout. -/
@[expose] def ComBudgetConfig.variableBytes (cfg : ComBudgetConfig) : ℕ :=
  cfg.nfLen + cfg.ctxLen + cfg.lLen

/-- Number of reserved constant bytes (`7`-byte DST header plus `padLen` zero-padding bytes). -/
@[expose] def ComBudgetConfig.fixedBytes (cfg : ComBudgetConfig) : ℕ :=
  7 + cfg.padLen

/-- Number of reserved constant bits (`8 * fixedBytes`). -/
@[expose] def ComBudgetConfig.fixedBits (cfg : ComBudgetConfig) : ℕ :=
  8 * cfg.fixedBytes

/-- Number of opening bits (`8 * rLen`). -/
@[expose] def ComBudgetConfig.hidingBits (cfg : ComBudgetConfig) : ℕ :=
  8 * cfg.rLen

/-- Default `KP800` commitment parameters from `[VOLEACT2026]` (`rLen = 16`, `nfLen = 24`,
`ctxLen = 16`, `lLen = 8`, `padLen = 29`). -/
@[expose] def kp800ComDefault : ComBudgetConfig where
  ver := 0
  rLen := 16
  nfLen := 24
  ctxLen := 16
  lLen := 8
  padLen := 29
  htotal := rfl

/-- In-slot `KP800` commitment variant widening the opening to `rLen = 20` bytes (`160` bits)
within the draft's `25`-byte opening slot. -/
@[expose] def kp800ComUpgrade20 : ComBudgetConfig where
  ver := 0
  rLen := 20
  nfLen := 24
  ctxLen := 16
  lLen := 8
  padLen := 25
  htotal := rfl

/-- Hypothetical re-layout widening the opening to `rLen = 26` bytes (`208` bits), exceeding the
draft's `25`-byte opening slot (`padLen = 19`). -/
@[expose] def kp800ComRelayout26 : ComBudgetConfig where
  ver := 0
  rLen := 26
  nfLen := 24
  ctxLen := 16
  lLen := 8
  padLen := 19
  htotal := rfl

/-- Hypothetical re-layout widening the opening to `rLen = 32` bytes (`256` bits), exceeding the
draft's `25`-byte opening slot and leaving `padLen = 13` padding bytes. -/
@[expose] def kp800ComRelayout32 : ComBudgetConfig where
  ver := 0
  rLen := 32
  nfLen := 24
  ctxLen := 16
  lLen := 8
  padLen := 13
  htotal := rfl

/-- Under `nfLen = 24`, `ctxLen = 16`, `lLen = 8` (`rLen + padLen = 45`), any `100`-byte `KP800`
commitment configuration satisfies either `rLen < 32` (`< 256` opening bits) or `padLen < 16`
(`< 128` zero-padding bits), because `32 + 16 = 48 > 45`. -/
theorem kp800_rLen_lt_or_padLen_lt (cfg : ComBudgetConfig)
    (hnf : cfg.nfLen = 24) (hctx : cfg.ctxLen = 16) (hl : cfg.lLen = 8) :
    cfg.rLen < 32 ∨ cfg.padLen < 16 := by
  have h := cfg.htotal
  omega

/-- `7`-byte `KP800` domain-separation prefix `"rata" || ver || tag || "0"`. -/
@[expose] def kp800DstBytes (ver tag : Byte) : List Byte :=
  [0x72, 0x61, 0x74, 0x61, ver, tag, 0x30]

/-- `7`-byte `KP800` commitment DST `"rata" || ver || "c0"`. -/
@[expose] def kp800DstCom (ver : Byte) : List Byte :=
  kp800DstBytes ver 0x63

/-- `7`-byte `KP800` tag DST `"rata" || ver || "t0"`. -/
@[expose] def kp800DstTag (ver : Byte) : List Byte :=
  kp800DstBytes ver 0x74

private lemma length_kp800DstBytes (ver tag : Byte) :
    (kp800DstBytes ver tag).length = 7 := rfl

private lemma fixedBytes_append_inj {n : ℕ} (X₁ X₂ : FixedBytes n) (A₁ A₂ : List Byte)
    (h : X₁.toList ++ A₁ = X₂.toList ++ A₂) : X₁ = X₂ ∧ A₁ = A₂ := by
  obtain ⟨hX, hA⟩ := List.append_inj h (by simp [FixedBytes.length_toList])
  exact ⟨List.ofFn_injective hX, hA⟩

/-- Message inputs `(ctx, t, nf)` committed inside a `KP800` commitment block. -/
structure ComInput (ctxLen lLen nfLen : ℕ) where
  /-- Context string `ctx`. -/
  ctx : FixedBytes ctxLen
  /-- Tag or credit-value field `t`. -/
  t : FixedBytes lLen
  /-- Nullifier `nf`. -/
  nf : FixedBytes nfLen
  deriving DecidableEq

/-- Draft fixed-slot `KP800` commitment byte list (`#kp800-commitment`):
`"rata" || ver || "c0" || r || 0^(25 - rLen) || ctx || t || nf || 0^(68 - variableBytes)`. -/
@[expose] def comSlotBytes (cfg : ComBudgetConfig) (r : FixedBytes cfg.rLen)
    (ctx : FixedBytes cfg.ctxLen) (t : FixedBytes cfg.lLen)
    (nf : FixedBytes cfg.nfLen) : List Byte :=
  kp800DstCom cfg.ver ++ r.toList ++ List.replicate (25 - cfg.rLen) 0 ++
    ctx.toList ++ t.toList ++ nf.toList ++ List.replicate (68 - cfg.variableBytes) 0

/-- Any draft fixed-slot `KP800` commitment block with `rLen ≤ 25` and `variableBytes ≤ 68` has
exact length `100` bytes. -/
theorem length_comSlotBytes (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68)
    (r : FixedBytes cfg.rLen) (ctx : FixedBytes cfg.ctxLen)
    (t : FixedBytes cfg.lLen) (nf : FixedBytes cfg.nfLen) :
    (comSlotBytes cfg r ctx t nf).length = 100 := by
  simp only [comSlotBytes, kp800DstCom, length_kp800DstBytes, FixedBytes.length_toList,
    List.length_append, List.length_replicate, ComBudgetConfig.variableBytes] at *
  omega

/-- Draft fixed-slot `KP800` commitment permutation state in `FixedBytes 100`. -/
@[expose] def comSlotState (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68)
    (r : FixedBytes cfg.rLen) (ctx : FixedBytes cfg.ctxLen)
    (t : FixedBytes cfg.lLen) (nf : FixedBytes cfg.nfLen) : FixedBytes 100 :=
  FixedBytes.ofListExact (comSlotBytes cfg r ctx t nf)
    (length_comSlotBytes cfg hr hv r ctx t nf)

/-- `comSlotState` is jointly injective in `(r, ctx, t, nf)` when `rLen ≤ 25` and
`variableBytes ≤ 68`. -/
theorem comSlotState_inj (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68)
    (r₁ r₂ : FixedBytes cfg.rLen) (ctx₁ ctx₂ : FixedBytes cfg.ctxLen)
    (t₁ t₂ : FixedBytes cfg.lLen) (nf₁ nf₂ : FixedBytes cfg.nfLen)
    (h : comSlotState cfg hr hv r₁ ctx₁ t₁ nf₁ = comSlotState cfg hr hv r₂ ctx₂ t₂ nf₂) :
    r₁ = r₂ ∧ ctx₁ = ctx₂ ∧ t₁ = t₂ ∧ nf₁ = nf₂ := by
  have hlist : comSlotBytes cfg r₁ ctx₁ t₁ nf₁ = comSlotBytes cfg r₂ ctx₂ t₂ nf₂ := by
    simpa [comSlotState, FixedBytes.toList_ofListExact] using congrArg FixedBytes.toList h
  simp only [comSlotBytes, List.append_assoc] at hlist
  replace hlist := List.append_cancel_left hlist
  obtain ⟨hrEq, hlist⟩ := fixedBytes_append_inj r₁ r₂ _ _ hlist
  replace hlist := List.append_cancel_left hlist
  obtain ⟨hctx, hlist⟩ := fixedBytes_append_inj ctx₁ ctx₂ _ _ hlist
  obtain ⟨ht, hlist⟩ := fixedBytes_append_inj t₁ t₂ _ _ hlist
  obtain ⟨hnf, _⟩ := fixedBytes_append_inj nf₁ nf₂ _ _ hlist
  exact ⟨hrEq, hctx, ht, hnf⟩

/-- Generalized contiguous-packed `KP800` commitment byte list for arbitrary `ComBudgetConfig`:
`"rata" || ver || "c0" || r || ctx || t || nf || 0^padLen`. -/
@[expose] def comBudgetBytes (cfg : ComBudgetConfig) (r : FixedBytes cfg.rLen)
    (ctx : FixedBytes cfg.ctxLen) (t : FixedBytes cfg.lLen)
    (nf : FixedBytes cfg.nfLen) : List Byte :=
  kp800DstCom cfg.ver ++ r.toList ++ ctx.toList ++ t.toList ++ nf.toList ++
    List.replicate cfg.padLen 0

/-- Any generalized `KP800` commitment byte list has exact length `100` bytes. -/
theorem length_comBudgetBytes (cfg : ComBudgetConfig) (r : FixedBytes cfg.rLen)
    (ctx : FixedBytes cfg.ctxLen) (t : FixedBytes cfg.lLen)
    (nf : FixedBytes cfg.nfLen) :
    (comBudgetBytes cfg r ctx t nf).length = 100 := by
  have htotal := cfg.htotal
  simp only [comBudgetBytes, kp800DstCom, length_kp800DstBytes, FixedBytes.length_toList,
    List.length_append, List.length_replicate]
  omega

/-- Generalized contiguous-packed `KP800` commitment permutation state in `FixedBytes 100`. -/
@[expose] def comBudgetState (cfg : ComBudgetConfig) (r : FixedBytes cfg.rLen)
    (ctx : FixedBytes cfg.ctxLen) (t : FixedBytes cfg.lLen)
    (nf : FixedBytes cfg.nfLen) : FixedBytes 100 :=
  FixedBytes.ofListExact (comBudgetBytes cfg r ctx t nf) (length_comBudgetBytes cfg r ctx t nf)

/-- `comBudgetState` is jointly injective in `(r, ctx, t, nf)` for every `ComBudgetConfig`. -/
theorem comBudgetState_inj (cfg : ComBudgetConfig)
    (r₁ r₂ : FixedBytes cfg.rLen) (ctx₁ ctx₂ : FixedBytes cfg.ctxLen)
    (t₁ t₂ : FixedBytes cfg.lLen) (nf₁ nf₂ : FixedBytes cfg.nfLen)
    (h : comBudgetState cfg r₁ ctx₁ t₁ nf₁ = comBudgetState cfg r₂ ctx₂ t₂ nf₂) :
    r₁ = r₂ ∧ ctx₁ = ctx₂ ∧ t₁ = t₂ ∧ nf₁ = nf₂ := by
  have hlist : comBudgetBytes cfg r₁ ctx₁ t₁ nf₁ = comBudgetBytes cfg r₂ ctx₂ t₂ nf₂ := by
    simpa [comBudgetState, FixedBytes.toList_ofListExact] using congrArg FixedBytes.toList h
  simp only [comBudgetBytes, List.append_assoc] at hlist
  replace hlist := List.append_cancel_left hlist
  obtain ⟨hrEq, hlist⟩ := fixedBytes_append_inj r₁ r₂ _ _ hlist
  obtain ⟨hctx, hlist⟩ := fixedBytes_append_inj ctx₁ ctx₂ _ _ hlist
  obtain ⟨ht, hlist⟩ := fixedBytes_append_inj t₁ t₂ _ _ hlist
  obtain ⟨hnf, _⟩ := fixedBytes_append_inj nf₁ nf₂ _ _ hlist
  exact ⟨hrEq, hctx, ht, hnf⟩

/-- When `rLen < 25` and `ctx` has a nonzero first byte, `comSlotState` and `comBudgetState`
differ because `comSlotState` places zero padding between `r` and `ctx`. -/
theorem comSlotState_ne_comBudgetState (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68)
    (hlt : cfg.rLen < 25) (hctxPos : 0 < cfg.ctxLen)
    (r : FixedBytes cfg.rLen) (ctx : FixedBytes cfg.ctxLen)
    (t : FixedBytes cfg.lLen) (nf : FixedBytes cfg.nfLen)
    (hnz : ctx ⟨0, hctxPos⟩ ≠ 0) :
    comSlotState cfg hr hv r ctx t nf ≠ comBudgetState cfg r ctx t nf := by
  intro heq
  have hlist : comSlotBytes cfg r ctx t nf = comBudgetBytes cfg r ctx t nf := by
    simpa [comSlotState, comBudgetState, FixedBytes.toList_ofListExact] using
      congrArg FixedBytes.toList heq
  simp only [comSlotBytes, comBudgetBytes, List.append_assoc] at hlist
  replace hlist := List.append_cancel_left hlist
  obtain ⟨_, htail⟩ := fixedBytes_append_inj r r _ _ hlist
  have h0 := congrArg (fun l : List Byte => l[0]?) htail
  have hpos : 0 < (List.replicate (25 - cfg.rLen) (0 : Byte)).length := by simp; omega
  have hctx_len : 0 < ctx.toList.length := by simpa [FixedBytes.length_toList] using hctxPos
  rw [List.getElem?_append_left hpos, List.getElem?_append_left hctx_len] at h0
  rw [List.getElem?_eq_getElem hpos, List.getElem?_eq_getElem hctx_len] at h0
  simp only [Option.some.injEq, List.getElem_replicate, FixedBytes.toList,
    List.getElem_ofFn] at h0
  exact hnz h0.symm

/-- `KP800` tag input byte list (`[VOLEACT2026]`, `#kp800-tag`):
`"rata" || ver || "t0" || 0^25 || c || <x>_L || 0^(36 - L)`. -/
@[expose] def tagBytes (ver : Byte) {L : ℕ}
    (c : FixedBytes 32) (x : FixedBytes L) : List Byte :=
  kp800DstTag ver ++ List.replicate 25 0 ++ c.toList ++ x.toList ++ List.replicate (36 - L) 0

/-- Any `KP800` tag block with `L ≤ 36` has exact length `100` bytes
(`7 + 25 + 32 + L + (36 - L) = 100`). -/
theorem length_tagBytes (ver : Byte) {L : ℕ} (hL : L ≤ 36)
    (c : FixedBytes 32) (x : FixedBytes L) :
    (tagBytes ver c x).length = 100 := by
  simp only [tagBytes, kp800DstTag, length_kp800DstBytes, FixedBytes.length_toList,
    List.length_append, List.length_replicate]
  omega

/-- `KP800` tag permutation state in `FixedBytes 100`. -/
@[expose] def tagState (ver : Byte) {L : ℕ} (hL : L ≤ 36)
    (c : FixedBytes 32) (x : FixedBytes L) : FixedBytes 100 :=
  FixedBytes.ofListExact (tagBytes ver c x) (length_tagBytes ver hL c x)

/-- `tagState` is jointly injective in `(c, x)` when `L ≤ 36`. -/
theorem tagState_inj (ver : Byte) {L : ℕ} (hL : L ≤ 36)
    (c₁ c₂ : FixedBytes 32) (x₁ x₂ : FixedBytes L)
    (h : tagState ver hL c₁ x₁ = tagState ver hL c₂ x₂) :
    c₁ = c₂ ∧ x₁ = x₂ := by
  have hlist : tagBytes ver c₁ x₁ = tagBytes ver c₂ x₂ := by
    simpa [tagState, FixedBytes.toList_ofListExact] using congrArg FixedBytes.toList h
  simp only [tagBytes, List.append_assoc] at hlist
  replace hlist := List.append_cancel_left hlist
  replace hlist := List.append_cancel_left hlist
  obtain ⟨hcEq, hlist⟩ := fixedBytes_append_inj c₁ c₂ _ _ hlist
  obtain ⟨hxEq, _⟩ := fixedBytes_append_inj x₁ x₂ _ _ hlist
  exact ⟨hcEq, hxEq⟩

private lemma dstCom_append_ne_dstTag_append (ver₁ ver₂ : Byte) (tail₁ tail₂ : List Byte) :
    kp800DstCom ver₁ ++ tail₁ ≠ kp800DstTag ver₂ ++ tail₂ := by
  intro heq
  have h5 := congrArg (fun l : List Byte => l[5]?) heq
  simp [kp800DstCom, kp800DstTag, kp800DstBytes] at h5

/-- Commitment blocks in the draft slot layout are disjoint from all `KP800` tag blocks at byte
index `5` (`'c' ≠ 't'`). -/
theorem comSlotState_ne_tagState (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68)
    (r : FixedBytes cfg.rLen) (ctx : FixedBytes cfg.ctxLen)
    (t : FixedBytes cfg.lLen) (nf : FixedBytes cfg.nfLen)
    (ver₂ : Byte) {L : ℕ} (hL : L ≤ 36)
    (c : FixedBytes 32) (x : FixedBytes L) :
    comSlotState cfg hr hv r ctx t nf ≠ tagState ver₂ hL c x := by
  intro heq
  have hlist : comSlotBytes cfg r ctx t nf = tagBytes ver₂ c x := by
    simpa [comSlotState, tagState, FixedBytes.toList_ofListExact] using
      congrArg FixedBytes.toList heq
  simp only [comSlotBytes, tagBytes, List.append_assoc] at hlist
  exact dstCom_append_ne_dstTag_append cfg.ver ver₂ _ _ hlist

/-- Generalized commitment blocks are disjoint from all `KP800` tag blocks at byte index `5`
(`'c' ≠ 't'`). -/
theorem comBudgetState_ne_tagState (cfg : ComBudgetConfig)
    (r : FixedBytes cfg.rLen) (ctx : FixedBytes cfg.ctxLen)
    (t : FixedBytes cfg.lLen) (nf : FixedBytes cfg.nfLen)
    (ver₂ : Byte) {L : ℕ} (hL : L ≤ 36)
    (c : FixedBytes 32) (x : FixedBytes L) :
    comBudgetState cfg r ctx t nf ≠ tagState ver₂ hL c x := by
  intro heq
  have hlist : comBudgetBytes cfg r ctx t nf = tagBytes ver₂ c x := by
    simpa [comBudgetState, tagState, FixedBytes.toList_ofListExact] using
      congrArg FixedBytes.toList heq
  simp only [comBudgetBytes, tagBytes, List.append_assoc] at hlist
  exact dstCom_append_ne_dstTag_append cfg.ver ver₂ _ _ hlist

/-- Equivalence splitting a `100`-byte `KP800` state into its `32`-byte digest prefix and `68`-byte
discarded tail. -/
@[expose] def kp800StateSplitEquiv : FixedBytes 100 ≃ FixedBytes 32 × FixedBytes 68 where
  toFun x := (fun i => x ⟨i.val, by omega⟩, fun i => x ⟨32 + i.val, by omega⟩)
  invFun p i := if hi : i.val < 32 then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - 32, by omega⟩
  left_inv x := by
    funext i
    by_cases hi : i.val < 32
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [Fin.isLt, ↓reduceDIte]
    · have hnot : ¬ (32 + i.val < 32) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

private theorem card_kp800State : Fintype.card (FixedBytes 100) = 2 ^ 800 := by
  rw [FixedBytes.card]

private theorem card_kp800Tail : Fintype.card (FixedBytes 68) = 2 ^ 544 := by
  rw [FixedBytes.card]

/-- `PermCommitmentSpec` for the draft fixed-slot `KP800` commitment encoding (`comSlotState`). -/
@[expose] def kp800ComSlotPermSpec (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68) :
    PermCommitmentSpec (ComInput cfg.ctxLen cfg.lLen cfg.nfLen) (FixedBytes cfg.rLen)
      (FixedBytes 32) (FixedBytes 68) (FixedBytes 100) where
  stateEquiv := kp800StateSplitEquiv
  encode m r := comSlotState cfg hr hv r m.ctx m.t m.nf
  encode_inj _ _ _ h := (comSlotState_inj cfg hr hv _ _ _ _ _ _ _ _ h).1

/-- `PermCommitmentSpec` for the generalized contiguous-packed `KP800` commitment encoding
(`comBudgetState`). -/
@[expose] def kp800ComBudgetPermSpec (cfg : ComBudgetConfig) :
    PermCommitmentSpec (ComInput cfg.ctxLen cfg.lLen cfg.nfLen) (FixedBytes cfg.rLen)
      (FixedBytes 32) (FixedBytes 68) (FixedBytes 100) where
  stateEquiv := kp800StateSplitEquiv
  encode m r := comBudgetState cfg r m.ctx m.t m.nf
  encode_inj _ _ _ h := (comBudgetState_inj cfg _ _ _ _ _ _ _ _ h).1

/-- Finset of all valid draft fixed-slot `KP800` commitment input blocks in `FixedBytes 100`. -/
noncomputable def validComSlotStates (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68) : Finset (FixedBytes 100) :=
  (Finset.univ : Finset (FixedBytes cfg.rLen × FixedBytes cfg.ctxLen × FixedBytes cfg.lLen ×
    FixedBytes cfg.nfLen)).image fun ⟨r, ctx, t, nf⟩ => comSlotState cfg hr hv r ctx t nf

/-- Finset of all valid generalized `KP800` commitment input blocks in `FixedBytes 100`. -/
noncomputable def validComBudgetStates (cfg : ComBudgetConfig) : Finset (FixedBytes 100) :=
  (Finset.univ : Finset (FixedBytes cfg.rLen × FixedBytes cfg.ctxLen × FixedBytes cfg.lLen ×
    FixedBytes cfg.nfLen)).image fun ⟨r, ctx, t, nf⟩ => comBudgetState cfg r ctx t nf

/-- Finset of all valid `KP800` tag input blocks in `FixedBytes 100` for refund length `L ≤ 36`. -/
noncomputable def validTagStates (ver : Byte) {L : ℕ} (hL : L ≤ 36) :
    Finset (FixedBytes 100) :=
  (Finset.univ : Finset (FixedBytes 32 × FixedBytes L)).image fun ⟨c, x⟩ =>
    tagState ver hL c x

private lemma card_validComImage {rLen ctxLen lLen nfLen : ℕ}
    {f : FixedBytes rLen × FixedBytes ctxLen × FixedBytes lLen × FixedBytes nfLen →
      FixedBytes 100}
    (hinj : Function.Injective f) :
    (Finset.univ.image f).card = 2 ^ (8 * (rLen + (nfLen + ctxLen + lLen))) := by
  rw [Finset.card_image_of_injective _ hinj]
  simp only [Finset.card_univ, Fintype.card_prod, FixedBytes.card, ← pow_add]
  congr 1
  ring

/-- Exact cardinality `2 ^ (8 * (rLen + variableBytes))` of valid draft fixed-slot `KP800`
commitment input states. -/
theorem card_validComSlotStates (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68) :
    (validComSlotStates cfg hr hv).card = 2 ^ (8 * (cfg.rLen + cfg.variableBytes)) := by
  refine card_validComImage ?_
  rintro ⟨r₁, ctx₁, t₁, nf₁⟩ ⟨r₂, ctx₂, t₂, nf₂⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := comSlotState_inj cfg hr hv r₁ r₂ ctx₁ ctx₂ t₁ t₂ nf₁ nf₂ h
  rfl

/-- Exact cardinality `2 ^ (8 * (rLen + variableBytes))` of valid generalized `KP800` commitment
input states. -/
theorem card_validComBudgetStates (cfg : ComBudgetConfig) :
    (validComBudgetStates cfg).card = 2 ^ (8 * (cfg.rLen + cfg.variableBytes)) := by
  refine card_validComImage ?_
  rintro ⟨r₁, ctx₁, t₁, nf₁⟩ ⟨r₂, ctx₂, t₂, nf₂⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := comBudgetState_inj cfg r₁ r₂ ctx₁ ctx₂ t₁ t₂ nf₁ nf₂ h
  rfl

/-- When `rLen ≤ 25` and `variableBytes ≤ 68`, the valid state sets of `comSlotState` and
`comBudgetState` have the exact same cardinality `2 ^ (8 * (rLen + variableBytes))`. -/
theorem card_validComSlotStates_eq_card_validComBudgetStates (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68) :
    (validComSlotStates cfg hr hv).card = (validComBudgetStates cfg).card :=
  (card_validComSlotStates cfg hr hv).trans (card_validComBudgetStates cfg).symm

/-- Exact cardinality `2 ^ (8 * (32 + L))` of valid `KP800` tag input states. -/
theorem card_validTagStates (ver : Byte) {L : ℕ} (hL : L ≤ 36) :
    (validTagStates ver hL).card = 2 ^ (8 * (32 + L)) := by
  rw [validTagStates, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_prod, FixedBytes.card, ← pow_add, ← Nat.mul_add]
  · rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ h
    obtain ⟨rfl, rfl⟩ := tagState_inj ver hL c₁ c₂ x₁ x₂ h
    rfl

private lemma kp800_hiding_rewrite (cfg : ComBudgetConfig)
    (spec : PermCommitmentSpec (ComInput cfg.ctxLen cfg.lLen cfg.nfLen) (FixedBytes cfg.rLen)
      (FixedBytes 32) (FixedBytes 68) (FixedBytes 100))
    (m₀ m₁ : ComInput cfg.ctxLen cfg.lLen cfg.nfLen)
    (A : FixedBytes 32 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool)
    {Q : ℕ} (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld spec m₀ A) (permComHidingWorld spec m₁ A) ≤
      2 * (Q : ℝ≥0) * (((2 ^ (8 * cfg.rLen) : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 544 : ℕ) : ℝ≥0)⁻¹) := by
  have h := permComHiding_advantage_le spec m₀ m₁ A hQ
  rwa [FixedBytes.card, card_kp800Tail] at h

/-- Bidirectional ideal-permutation static hiding bound for the draft fixed-slot `KP800`
commitment encoding: any `Q`-query adversary has advantage at most
`2 * Q * ((2 ^ (8 * rLen))⁻¹ + (2 ^ 544)⁻¹)` for fixed `(m₀, m₁)` chosen before queries. -/
theorem kp800ComSlot_idealPerm_hiding_le (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68)
    (m₀ m₁ : ComInput cfg.ctxLen cfg.lLen cfg.nfLen)
    (A : FixedBytes 32 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool)
    {Q : ℕ} (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld (kp800ComSlotPermSpec cfg hr hv) m₀ A)
        (permComHidingWorld (kp800ComSlotPermSpec cfg hr hv) m₁ A) ≤
      2 * (Q : ℝ≥0) * (((2 ^ (8 * cfg.rLen) : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 544 : ℕ) : ℝ≥0)⁻¹) :=
  kp800_hiding_rewrite cfg (kp800ComSlotPermSpec cfg hr hv) m₀ m₁ A hQ

/-- Bidirectional ideal-permutation static hiding bound for the generalized `KP800` commitment
encoding (`comBudgetState`), covering parameter re-layouts with `rLen > 25` as well. -/
theorem kp800ComBudget_idealPerm_hiding_le (cfg : ComBudgetConfig)
    (m₀ m₁ : ComInput cfg.ctxLen cfg.lLen cfg.nfLen)
    (A : FixedBytes 32 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool)
    {Q : ℕ} (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld (kp800ComBudgetPermSpec cfg) m₀ A)
        (permComHidingWorld (kp800ComBudgetPermSpec cfg) m₁ A) ≤
      2 * (Q : ℝ≥0) * (((2 ^ (8 * cfg.rLen) : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 544 : ℕ) : ℝ≥0)⁻¹) :=
  kp800_hiding_rewrite cfg (kp800ComBudgetPermSpec cfg) m₀ m₁ A hQ

private lemma kp800_targetPreimage_rewrite (cfg : ComBudgetConfig)
    (Valid : Finset (FixedBytes 100))
    (hValid : Valid.card = 2 ^ (8 * (cfg.rLen + cfg.variableBytes)))
    (cStar : FixedBytes 32)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability (permComTargetPreimageGame kp800StateSplitEquiv Valid cStar A) :
        ℝ≥0∞) ≤
      (((Q_fwd + 1 : ℕ) : ℝ≥0∞) * ((2 ^ 544 : ℕ) : ℝ≥0∞) +
        (Q_inv : ℝ≥0∞) * ((2 ^ (8 * (cfg.rLen + cfg.variableBytes)) : ℕ) : ℝ≥0∞)) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := permComTargetPreimage_succProbability_le kp800StateSplitEquiv Valid cStar A hFwd hInv
  rwa [card_kp800Tail, card_kp800State, hValid] at h

/-- Bidirectional ideal-permutation fixed-target preimage bound for the draft fixed-slot `KP800`
commitment encoding: any adversary making `Q_fwd` forward and `Q_inv` inverse queries outputs a
valid input hitting a fixed digest `cStar` with probability at most
`((Q_fwd + 1) * 2^544 + Q_inv * 2^(8 * (rLen + variableBytes))) / (2^800 - (Q_fwd + Q_inv + 1))`.
This does not address collision binding. -/
theorem kp800ComSlot_idealPerm_targetPreimage_le (cfg : ComBudgetConfig)
    (hr : cfg.rLen ≤ 25) (hv : cfg.variableBytes ≤ 68) (cStar : FixedBytes 32)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability (permComTargetPreimageGame kp800StateSplitEquiv
        (validComSlotStates cfg hr hv) cStar A) : ℝ≥0∞) ≤
      (((Q_fwd + 1 : ℕ) : ℝ≥0∞) * ((2 ^ 544 : ℕ) : ℝ≥0∞) +
        (Q_inv : ℝ≥0∞) * ((2 ^ (8 * (cfg.rLen + cfg.variableBytes)) : ℕ) : ℝ≥0∞)) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0∞)⁻¹ :=
  kp800_targetPreimage_rewrite cfg (validComSlotStates cfg hr hv)
    (card_validComSlotStates cfg hr hv) cStar A hFwd hInv

/-- Bidirectional ideal-permutation fixed-target preimage bound for the generalized `KP800`
commitment encoding (`comBudgetState`), covering `rLen > 25` parameter re-layouts as well. This
does not address collision binding. -/
theorem kp800ComBudget_idealPerm_targetPreimage_le (cfg : ComBudgetConfig)
    (cStar : FixedBytes 32)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability (permComTargetPreimageGame kp800StateSplitEquiv
        (validComBudgetStates cfg) cStar A) : ℝ≥0∞) ≤
      (((Q_fwd + 1 : ℕ) : ℝ≥0∞) * ((2 ^ 544 : ℕ) : ℝ≥0∞) +
        (Q_inv : ℝ≥0∞) * ((2 ^ (8 * (cfg.rLen + cfg.variableBytes)) : ℕ) : ℝ≥0∞)) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0∞)⁻¹ :=
  kp800_targetPreimage_rewrite cfg (validComBudgetStates cfg)
    (card_validComBudgetStates cfg) cStar A hFwd hInv

end Cslib.Crypto.AnonymousToken
