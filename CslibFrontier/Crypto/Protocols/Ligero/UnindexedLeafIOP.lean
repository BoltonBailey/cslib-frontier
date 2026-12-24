/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM.UnindexedLeaf
public import CslibFrontier.Crypto.Protocols.Ligero.ComposedIOPSound
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod

/-!
# Un-Indexed Salted Composed Sumcheck + Ligero IOP and BCS ROM Soundness

Wraps `composedSumcheckLigeroIOP` in a tagless, un-indexed salted oracle alphabet
`UnindexedSaltedSym` whose Round-0 leaves carry `(nonce, col)` encoded directly as
`nonce || colEnc.encode col` (no column index and no domain-separation prefix tag), relying
purely on fixed-width length separation (`UnindexedLeafCodec`, built on
`CslibFrontier.Crypto.Protocols.BCS.ROM.UnindexedLeaf`). This advances #643 by providing the
codec, completeness, and BCS ROM knowledge-soundness interface for un-indexed salted Ligero
commitments.

An inline private example at the end of the file checks `canonicalUnindexedCodec` over `ZMod 11`
(`μ = 1`, `n = 2`, `k = 1`, `d = 1`, `e = 0`, `rRep = 2`, `t = 3`, `nonceBits = 4`, `σ = 16`):
perfect honest-ROM completeness with colliding nonces (`fun _ => 0`) and a nonzero blinding mask,
internal-node length separation, a non-vacuous `0 < RHS < 1` instantiation of
`unindexedSaltedIOP_bcs_rom_bound`, and an overlong-path prover (`path.length = d + 1`) checking
unconditional soundness instantiation and zero-query rejection.

## Scope

* **Soundness and completeness only:** this file proves codec injectivity, internal-node length
  separation, honest-ROM completeness, and straight-line BCS ROM knowledge soundness. The
  zero-knowledge / hidden-leaf overlay lift (which combines `UnindexedLeafCodec.encProdNode_ne`
  with `LengthSafeMT` and `closeTo_runWith_unindexedOverlayBCS`) is left to a follow-up module.
* **No column-index requirement for soundness:** `unindexedSaltedIOP_rbr_knowledgeSoundness`
  reduces directly to `composedSumcheckLigeroIOP_rbr_knowledgeSoundness` by stripping nonces, so
  soundness holds with zero loss even when a malicious prover repeats `(nonce, col)` across
  distinct columns.
* **Knowledge-soundness predicate:** uses `IOPDeterministicRoundByRoundKnowledgeSoundness`, a
  strictly stronger deterministic-extraction special case than general probabilistic or
  state-restoration knowledge soundness (open in #6042 and #5293).
* **Codec separation:** `UnindexedLeafCodec.encProdNode_ne` separates Round-0 leaves from
  delimited `encProd encBits encBits` internal Merkle nodes (length `3 * σ + 1`), exposed via
  `encUnindexedSym_leaf_ne_encProdNode`; `unindexedSaltedIOP_bcs_rom_bound` itself only needs
  `decUnindexedSym_leftInverse`, and `unindexedSaltedIOP_bcsHonestROMGame_eq_pure_true` holds for
  any symbol encoder `encSym`.

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.ligeroHonestCol`: honest Round-0 Ligero column symbol at index `i`.
* `Cslib.Crypto.Protocols.Ligero.UnindexedSaltedSym`, `stripUnindexedSym`: un-indexed salted oracle
  alphabet and nonce-stripping projection.
* `Cslib.Crypto.Protocols.Ligero.UnindexedLeafCodec`, `UnindexedLeafCodec.leafLen`,
  `canonicalUnindexedCodec`, `encUnindexedSym`, `decUnindexedSym`: length-separated fixed-width
  codec and its classical left inverse.
* `Cslib.Crypto.Protocols.Ligero.unindexedSaltedIOP`, `stripUnindexedTable`,
  `stripUnindexedPrefix`, `unindexedIopExtract`: salted `(μ + 3)`-round `PublicCoinIOP` and
  computable straight-line Round-0 extractor.

## Main results

* `Cslib.Crypto.Protocols.Ligero.encUnindexedSym_pub_len_ne`,
  `encUnindexedSym_leaf_ne_encProdNode`, `encUnindexedSym_injective`,
  `decUnindexedSym_leftInverse`: length separation, injectivity, and left-inversion.
* `Cslib.Crypto.Protocols.Ligero.unindexedSaltedIOP_bcsHonestROMGame_eq_pure_true`: perfect
  lazy-ROM BCS completeness for arbitrary blinding masks, symbol encoder, and nonce vector.
* `Cslib.Crypto.Protocols.Ligero.unindexedSaltedIOP_rbr_knowledgeSoundness`,
  `unindexedSaltedIOP_bcs_rom_bound`: deterministic RBR and BCS ROM knowledge soundness with
  discharged verifier Merkle query cost `q_V = (μ + 1 + t) * (d + 1)`.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016],
  TCC 2016 (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 25, Section 25.1 Construction 25.1.1 (printed pp. 274-275,
  PDF pp. 290-291) and Chapter 26, Section 26.1 Theorem 26.1.1 (printed pp. 288-289, PDF
  pp. 304-305; direct-approach Lemma 26.1.2 on printed p. 289 / PDF p. 305).
* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Cslib Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.OracleComp
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Un-indexed salted alphabet and length-separated codec -/

section Codec

/-- Honest Round-0 Ligero column symbol at index `i` from blinding masks `masks` and witness `V`. -/
@[expose] def ligeroHonestCol {F : Type} {m n rRep : ℕ} (masks : LigeroBlinding F n rRep)
    (V : Fin m → Fin n → F) (i : Fin n) : LigeroColSym F m rRep :=
  { uLdt := fun r => masks.uLdt r i
    uDot := fun r => masks.uDot r i
    uQuad := fun r => masks.uQuad r i
    uWit := fun row => V row i }

/-- Un-indexed salted oracle alphabet: Round-0 leaves carry `(nonce, col)` without a column index
or domain-tag prefix. -/
inductive UnindexedSaltedSym (F : Type) (dSc m n rRep nonceBits : ℕ) where
  /-- Un-indexed salted Round-0 column leaf `(nonce, col)`. -/
  | leafCol (nonce : BitString nonceBits) (col : LigeroColSym F m rRep)
  /-- Public oracle symbol (padding leaf, Sumcheck polynomial, sync, or Ligero response). -/
  | pubSym (s : ComposedOracleSym F dSc m n rRep)
  deriving DecidableEq

/-- Strip the leaf nonce from an `UnindexedSaltedSym`. -/
@[expose] def stripUnindexedSym {F : Type} {dSc m n rRep nonceBits : ℕ} :
    UnindexedSaltedSym F dSc m n rRep nonceBits → ComposedOracleSym F dSc m n rRep
  | .leafCol _ col => .colSym col
  | .pubSym s => s

/-- Length-separated fixed-width codec for `UnindexedSaltedSym` at digest bit length `σ`.
Round-0 leaves are encoded as raw `nonce || colEnc.encode col` (length `nonceBits + colBits`),
disjoint in length from both delimited `3 * σ + 1` internal Merkle-node preimages and
public-symbol encodings. -/
structure UnindexedLeafCodec (F : Type) (dSc m n rRep nonceBits σ : ℕ) where
  /-- Fixed bit width of an encoded `LigeroColSym`. -/
  colBits : ℕ
  /-- Fixed bit width of an encoded public `ComposedOracleSym`. -/
  pubBits : ℕ
  /-- Injective fixed-width column encoder. -/
  colEnc : FixedWidthEncoder (LigeroColSym F m rRep) colBits
  /-- Injective fixed-width public-symbol encoder. -/
  pubEnc : FixedWidthEncoder (ComposedOracleSym F dSc m n rRep) pubBits
  /-- Delimited `encProd` internal-node length separation: `nonceBits + colBits ≠ 3 * σ + 1`. -/
  encProdNode_ne : nonceBits + colBits ≠ 3 * σ + 1
  /-- Public-symbol length separation from Round-0 leaf preimages. -/
  pub_len_ne : pubBits ≠ nonceBits + colBits

/-- Exact bit length `nonceBits + colBits` of every un-indexed Round-0 leaf preimage. -/
@[expose] def UnindexedLeafCodec.leafLen {F : Type} {dSc m n rRep nonceBits σ : ℕ}
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) : ℕ :=
  nonceBits + codec.colBits

/-- Canonical length-separated `UnindexedLeafCodec` for any finite type `F` and arbitrary
`(dSc, m, n, rRep, nonceBits, σ)`, using `Nat.clog 2` bit widths padded so that
`3 * σ + 1 < leafLen < pubBits` (hence also `2 * σ < leafLen`). -/
@[expose] noncomputable def canonicalUnindexedCodec (F : Type) [Fintype F]
    (dSc m n rRep nonceBits σ : ℕ) : UnindexedLeafCodec F dSc m n rRep nonceBits σ :=
  let cb := max (Nat.clog 2 (Fintype.card (LigeroColSym F m rRep))) (3 * σ + 2)
  let pb := max (Nat.clog 2 (Fintype.card (ComposedOracleSym F dSc m n rRep))) (nonceBits + cb + 1)
  { colBits := cb
    pubBits := pb
    colEnc := fintypeFixedWidthEncoder _ cb <|
      (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    pubEnc := fintypeFixedWidthEncoder _ pb <|
      (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    encProdNode_ne := by dsimp only [cb]; omega
    pub_len_ne := by dsimp only [pb]; omega }

/-- Tagless, un-indexed bit-list encoder for `UnindexedSaltedSym`: Round-0 leaves map directly to
`encUnindexedLeaf codec.colEnc nonce col` with no column index and no prefix tag. -/
@[expose] def encUnindexedSym {F : Type} {dSc m n rRep nonceBits σ : ℕ}
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) :
    UnindexedSaltedSym F dSc m n rRep nonceBits → List Bool
  | .leafCol nonce col => encUnindexedLeaf codec.colEnc nonce col
  | .pubSym s => codec.pubEnc.encode s

/-- Every encoded public symbol has length distinct from `codec.leafLen`. -/
theorem encUnindexedSym_pub_len_ne {F : Type} {dSc m n rRep nonceBits σ : ℕ}
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ)
    (s : ComposedOracleSym F dSc m n rRep) :
    (encUnindexedSym codec (.pubSym s)).length ≠ codec.leafLen := by
  dsimp only [encUnindexedSym, UnindexedLeafCodec.leafLen]
  rw [codec.pubEnc.encode_length]
  exact codec.pub_len_ne

/-- Every encoded Round-0 leaf is distinct from every delimited `encProd` internal Merkle-node
preimage over `σ`-bit child digests. -/
theorem encUnindexedSym_leaf_ne_encProdNode {F : Type} {dSc m n rRep nonceBits σ : ℕ}
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ)
    (nonce : BitString nonceBits) (col : LigeroColSym F m rRep) {l r : List Bool}
    (hl : l.length = σ) (hr : r.length = σ) :
    encUnindexedSym codec (.leafCol nonce col) ≠ encProd encBits encBits (l, r) :=
  encUnindexedLeaf_ne_encProdNode codec.colEnc codec.encProdNode_ne nonce col hl hr

/-- `encUnindexedSym` is injective purely from fixed-width framing and length separation. -/
theorem encUnindexedSym_injective {F : Type} {dSc m n rRep nonceBits σ : ℕ}
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) :
    Function.Injective (encUnindexedSym codec) := by
  rintro (⟨r₁, c₁⟩ | s₁) (⟨r₂, c₂⟩ | s₂) h
  · rcases encUnindexedLeaf_inj codec.colEnc h with ⟨rfl, rfl⟩
    rfl
  · exact absurd h (encUnindexedLeaf_ne_of_length_ne codec.colEnc r₁ c₁
      (encUnindexedSym_pub_len_ne codec s₂))
  · exact absurd h.symm (encUnindexedLeaf_ne_of_length_ne codec.colEnc r₂ c₂
      (encUnindexedSym_pub_len_ne codec s₁))
  · exact congrArg UnindexedSaltedSym.pubSym (codec.pubEnc.encode_injective h)

/-- Classical left inverse of `encUnindexedSym` (defaulting to `.pubSym .syncSym` off range). -/
@[expose] noncomputable def decUnindexedSym {F : Type} {dSc m n rRep nonceBits σ : ℕ}
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (bs : List Bool) :
    UnindexedSaltedSym F dSc m n rRep nonceBits :=
  Function.extend (encUnindexedSym codec) id (fun _ => .pubSym .syncSym) bs

/-- `decUnindexedSym` is a left inverse of `encUnindexedSym`. -/
theorem decUnindexedSym_leftInverse {F : Type} {dSc m n rRep nonceBits σ : ℕ}
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) :
    Function.LeftInverse (decUnindexedSym codec) (encUnindexedSym codec) := fun s =>
  (encUnindexedSym_injective codec).extend_apply id _ s

end Codec

/-! ### Un-indexed salted composed IOP, completeness, and BCS ROM soundness -/

section IOPAndSoundness

/-- Un-indexed salted `(μ + 3)`-round `PublicCoinIOP`: Round-0 leaves carry `(nonce, col)` with no
column index, wrapping `composedSumcheckLigeroIOP`. The verifier (`queries` and `decide`) is
independent of `masks` and `nonces`. -/
@[expose] noncomputable def unindexedSaltedIOP {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t nonceBits : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep) (nonces : Fin n → BitString nonceBits) :
    PublicCoinIOP (μ + 3) d (ComposedStmt F μ dSc m nLin nQuad w n k α) (Fin m → Fin n → F)
      (UnindexedSaltedSym F dSc m n rRep nonceBits) (ComposedChal F m nLin nQuad n rRep t) where
  proveRound j x V prev idx :=
    if j.val = 0 then
      if h : idx.val < n then
        .leafCol (nonces ⟨idx.val, h⟩) (ligeroHonestCol masks V ⟨idx.val, h⟩)
      else .pubSym .syncSym
    else .pubSym ((composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
      (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks
      ).proveRound j x V prev idx)
  queries := (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
    (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd).queries
  decide x chals ans := (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
    (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd
    ).decide x chals (ans.map stripUnindexedSym)

/-- Perfect `bcsVerifyROM` completeness for `unindexedSaltedIOP` under any symbol encoder `encSym`,
any valid blinding masks `masks`, and any nonce vector `nonces` (even when distinct columns share a
nonce). -/
theorem unindexedSaltedIOP_bcsHonestROMGame_eq_pure_true {F : Type} [Field F] [DecidableEq F]
    [Fintype F] {μ dSc m nLin nQuad w n k d rRep t nonceBits : ℕ} {α : Fin n → F} [NeZero n]
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (encSym : UnindexedSaltedSym F dSc m n rRep nonceBits → List Bool)
    (hnd : n ≤ 2 ^ d) (masks : LigeroBlinding F n rRep)
    (nonces : Fin n → BitString nonceBits) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (V : Fin m → Fin n → F) (hV : composedRel x V)
    (hmasks : ∀ ρ, ValidLigeroMasks (x.derivedLigero ρ (MvPolynomial.eval ρ (x.scPoly V))) masks)
    (σ : ℕ) :
    bcsHonestROMGame (unindexedSaltedIOP (t := t) α hnd masks nonces) encSym x V σ =
      PMF.pure true := by
  refine bcsHonestROMGame_eq_pure_true
    (rel := fun x' V' => composedRel x' V' ∧
      ∀ ρ, ValidLigeroMasks (x'.derivedLigero ρ (MvPolynomial.eval ρ (x'.scPoly V'))) masks)
    (fun x' V' ⟨hV', hm'⟩ chals => ?_) encSym ⟨hV, hmasks⟩ σ
  have hstrip : (iopAnswers (unindexedSaltedIOP α hnd masks nonces) x' chals
      (iopProverOracles (unindexedSaltedIOP α hnd masks nonces) x' V' chals)).map
        stripUnindexedSym =
      iopAnswers (composedSumcheckLigeroIOP α hnd masks) x' chals
        (iopProverOracles (composedSumcheckLigeroIOP α hnd masks) x' V' chals) := by
    dsimp only [iopAnswers, iopProverOracles, unindexedSaltedIOP]
    rw [List.map_map]
    congr 1
    funext ⟨j, idx⟩
    dsimp only [Function.comp_apply]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte, composedSumcheckLigeroIOP, ↓reduceDIte]
      by_cases hi : idx.val < n <;>
        simp only [hi, ↓reduceDIte, stripUnindexedSym, ligeroHonestCol]
    · simp only [h0, ↓reduceIte, stripUnindexedSym]
  change (composedSumcheckLigeroIOP α hnd).decide x' chals _ = true
  rw [hstrip]
  exact composedSumcheckLigeroIOP_complete_of_masks α hnd masks x' V' hV' hm' chals

/-- Strip leaf nonces pointwise from an `UnindexedSaltedSym` oracle table. -/
@[expose] def stripUnindexedTable {F : Type} {dSc m n rRep nonceBits d : ℕ}
    (π : OracleTable d (UnindexedSaltedSym F dSc m n rRep nonceBits)) :
    OracleTable d (ComposedOracleSym F dSc m n rRep) :=
  fun idx => stripUnindexedSym (π idx)

/-- Strip leaf nonces from every oracle table in an un-indexed transcript prefix. -/
@[expose] def stripUnindexedPrefix {F : Type} {dSc m nLin nQuad n rRep t nonceBits d : ℕ}
    (pref : List (OracleTable d (UnindexedSaltedSym F dSc m n rRep nonceBits) ×
      ComposedChal F m nLin nQuad n rRep t)) :
    List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t) :=
  pref.map fun p => (stripUnindexedTable p.1, p.2)

/-- Computable straight-line Round-0 witness extractor for `unindexedSaltedIOP`. -/
@[expose] def unindexedIopExtract {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep nonceBits : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d) (e : ℕ)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (oracles : Fin (μ + 3) → OracleTable d (UnindexedSaltedSym F dSc m n rRep nonceBits)) :
    Fin m → Fin n → F :=
  composedIopExtract hnd e x (fun j => stripUnindexedTable (oracles j))

/-- Deterministic round-by-round knowledge soundness for `unindexedSaltedIOP`, reduced directly
from `composedSumcheckLigeroIOP_rbr_knowledgeSoundness` by stripping leaf nonces (zero soundness
loss even when a malicious prover reuses the same `(nonce, col)` across distinct columns). -/
theorem unindexedSaltedIOP_rbr_knowledgeSoundness {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e nonceBits : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep) (nonces : Fin n → BitString nonceBits) :
    IOPDeterministicRoundByRoundKnowledgeSoundness
      (unindexedSaltedIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin) (nQuad := nQuad)
        (w := w) (k := k) (t := t) α hnd masks nonces)
      composedRel (unindexedIopExtract hnd e)
      (fun x pref => composedDoomed hα he hnd x (stripUnindexedPrefix pref))
      (fun x pref π c => composedGoodStep hα he hnd x
        (stripUnindexedPrefix pref) (stripUnindexedTable π) c) := by
  have hks := composedSumcheckLigeroIOP_rbr_knowledgeSoundness (F := F) (μ := μ) (dSc := dSc)
    (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) (e := e)
    hα he hnd
  refine ⟨hks.init_doomed, fun x pref π c hd hg => ?_, fun x oracles chals hd hacc => ?_⟩
  · simpa only [stripUnindexedPrefix, List.map_append, List.map_singleton] using
      hks.step_doomed x (stripUnindexedPrefix pref) (stripUnindexedTable π) c hd hg
  · refine hks.extract_of_doomed x (fun j => stripUnindexedTable (oracles j)) chals ?_ ?_
    · simpa only [stripUnindexedPrefix, List.map_ofFn, Function.comp_def] using hd
    · dsimp only [iopVerify, iopAnswers, unindexedSaltedIOP] at hacc ⊢
      rwa [List.map_map] at hacc

/-- BCS ROM knowledge-soundness bound for un-indexed, tagless `H(nonce || col)` under any
length-separated `UnindexedLeafCodec`, for any deterministic `OracleComp` prover `P` with no
restriction on proof opening path lengths, discharging the verifier Merkle query cost
`q_V = (μ + 1 + t) * (d + 1)` unconditionally via
`isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count` (after [BenSassonChiesaSpooner2016]
(locator not verified) and [ChiesaYogev2024], Chapter 25 Construction 25.1.1, printed pp.
274-275 / PDF pp. 290-291, and Chapter 26 Section 26.1 Theorem 26.1.1, printed pp. 288-289 /
PDF pp. 304-305). -/
theorem unindexedSaltedIOP_bcs_rom_bound {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e nonceBits σ : ℕ} [NeZero n] {α : Fin n → F}
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ)
    (hα : Function.Injective α) (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e)
    (hnd : n ≤ 2 ^ d)
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (masks : LigeroBlinding F n rRep) (nonces : Fin n → BitString nonceBits)
    {P : OracleComp
        (BCSROMSpec (ComposedStmt F μ dSc m nLin nQuad w n k α)
          (ComposedChal F m nLin nQuad n rRep t))
        (ComposedStmt F μ dSc m nLin nQuad w n k α ×
          BCSProof (μ + 3) (UnindexedSaltedSym F dSc m n rRep nonceBits))}
    {t_MT t_FS : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS) :
    let q_V : ℕ := (μ + 1 + t) * (d + 1)
    let ε_rbr : ℝ≥0∞ :=
      max ((dSc : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
        (max (((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep)
          ((((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
            (n : ℝ≥0∞)) ^ t))
    bcsKnowledgeSoundnessGame (unindexedSaltedIOP (t := t) α hnd masks nonces)
        composedRel (unindexedIopExtract hnd e) (encUnindexedSym codec) (decUnindexedSym codec)
        (.pubSym .syncSym) P σ true ≤
      ((t_FS + (μ + 3) : ℕ) : ℝ≥0∞) *
          (ε_rbr + ((t_FS + (μ + 3) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / Fintype.card (ComposedChal F m nLin nQuad n rRep t))) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + (μ + 3) * (t_FS + (μ + 3)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMKnowledgeSoundness_bound_of_prover_verifier
    (unindexedSaltedIOP_rbr_knowledgeSoundness hα he hnd masks nonces)
    (fun x pref π hd => composedSumcheckLigeroIOP_rbr_escape_le hα hk he hSdeg hnd x
      (stripUnindexedPrefix pref) (stripUnindexedTable π) hd)
    (decUnindexedSym_leftInverse codec) (.pubSym .syncSym) σ hMT hFS fun x prf _ =>
      isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count _ (encUnindexedSym codec) x prf
        (fun chals => le_of_eq (composedSumcheckLigeroIOP_queries_length α hnd
          (zeroBlinding F n rRep) x chals))

end IOPAndSoundness

/-! ### Inline non-vacuity check -/

section NonVacuity

private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev z11Alpha : Fin 2 → ZMod 11 := ![0, 1]

private lemma z11_const_mem_rs (a : ZMod 11) : (fun _ : Fin 2 => a) ∈ reedSolomon z11Alpha 1 :=
  mem_reedSolomon.mpr ⟨Polynomial.C a, lt_of_le_of_lt Polynomial.degree_C_le (by decide),
    funext fun _ => Polynomial.eval_C⟩

private noncomputable def z11Stmt : ComposedStmt (ZMod 11) 1 1 1 1 0 1 2 1 z11Alpha where
  scPoly V := MvPolynomial.C (V 0 0) * MvPolynomial.X (0 : Fin 1)
  hScDeg _ _ j := by
    fin_cases j
    exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans <| by
      rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; simp
  claimedSum := 1
  baseRel _ := True
  derivedLigero ρ claim :=
    { A := fun _ _ _ => ρ 0, hA := fun _ _ => z11_const_mem_rs (ρ 0), b := fun _ => claim
      xRow := Fin.elim0, yRow := Fin.elim0, zRow := Fin.elim0
      slotEval := fun _ => LinearMap.proj (0 : Fin 2) }
  hBind _ _ _ hRel := ⟨trivial, by
    have hc := hRel.2.1 0
    simp only [LigeroFullStmt.verTarget, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, LinearMap.proj_apply] at hc
    simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm] using hc⟩
  hComplete _ hVrs _ _ _ := ⟨hVrs, fun c => by
    fin_cases c
    simp only [LigeroFullStmt.verTarget, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, LinearMap.proj_apply, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_comm], fun q => Fin.elim0 q⟩

private noncomputable local instance :
    DecidableEq (ComposedStmt (ZMod 11) 1 1 1 1 0 1 2 1 z11Alpha) :=
  Classical.decEq _

-- Concrete check over `ZMod 11` with `canonicalUnindexedCodec`, colliding nonces `fun _ => 0`, and
-- nonzero blinding mask `uLdt = 1`: honest-ROM completeness, internal-node length separation, and
-- `0 < RHS < 1` for `unindexedSaltedIOP_bcs_rom_bound`.
private example :
    let hnd : 2 ≤ 2 ^ 1 := by decide
    let codec := canonicalUnindexedCodec (ZMod 11) 1 1 2 2 4 16
    let masks : LigeroBlinding (ZMod 11) 2 2 :=
      { uLdt := fun _ _ => 1, uDot := fun _ _ => 0, uQuad := fun _ _ => 0 }
    let nonces : Fin 2 → BitString 4 := fun _ => 0
    let V : Fin 1 → Fin 2 → ZMod 11 := fun _ _ => 1
    let iop := unindexedSaltedIOP (μ := 1) (dSc := 1) (m := 1) (nLin := 1) (nQuad := 0)
      (w := 1) (k := 1) (t := 3) z11Alpha hnd masks nonces
    let P0 : OracleComp
        (BCSROMSpec (ComposedStmt (ZMod 11) 1 1 1 1 0 1 2 1 z11Alpha)
          (ComposedChal (ZMod 11) 1 1 0 2 2 3))
        (ComposedStmt (ZMod 11) 1 1 1 1 0 1 2 1 z11Alpha ×
          BCSProof 4 (UnindexedSaltedSym (ZMod 11) 1 1 2 2 4)) :=
      pure (z11Stmt, { roots := fun _ => [], openings := [] })
    bcsHonestROMGame iop (encUnindexedSym codec) z11Stmt V 16 = PMF.pure true ∧
      encUnindexedSym codec (.leafCol 0 (ligeroHonestCol masks V 0)) ≠
        encProd encBits encBits (List.replicate 16 false, List.replicate 16 false) ∧
      ∃ rhs : ℝ≥0∞,
        bcsKnowledgeSoundnessGame iop composedRel (unindexedIopExtract hnd 0)
          (encUnindexedSym codec) (decUnindexedSym codec) (.pubSym .syncSym) P0 16 true ≤ rhs ∧
        0 < rhs ∧ rhs < 1 := by
  intro hnd codec masks nonces V iop P0
  have hα : Function.Injective z11Alpha := by decide
  have hV : composedRel z11Stmt V := by
    refine ⟨fun _ => z11_const_mem_rs 1, ?_, trivial⟩
    unfold Cslib.Interactive.Sumcheck.partialSum Cslib.Interactive.Sumcheck.point
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b : Bool => if b then (1 : ZMod 11) else 0) fun f => by
        simp [z11Stmt, V, Equiv.funUnique_apply], Fintype.sum_bool]
    simp [z11Stmt]
  have hmasks : ∀ ρ, ValidLigeroMasks
      (z11Stmt.derivedLigero ρ (MvPolynomial.eval ρ (z11Stmt.scPoly V))) masks :=
    fun _ => ⟨fun _ => z11_const_mem_rs 1, fun _ => ⟨Submodule.zero_mem _, map_zero _⟩,
      fun _ => ⟨Submodule.zero_mem _, fun _ => map_zero _⟩⟩
  have hb := unindexedSaltedIOP_bcs_rom_bound (e := 0) (P := P0) codec hα (by decide) (by decide)
    (by decide) hnd masks nonces (IsCostBounded.pure _ 0) (IsCostBounded.pure _ 0)
  have hj : johnsonThreshold 2 1 = 2 := by
    have h1 : johnsonThreshold 2 1 ≤ 2 := johnsonThreshold_le_iff.mpr (by decide)
    have h2 : ¬ johnsonThreshold 2 1 ≤ 1 := johnsonThreshold_le_iff.not.mpr (by decide)
    omega
  have hchal : 88 ≤ Fintype.card (ComposedChal (ZMod 11) 1 1 0 2 2 3) := by
    let inj : ZMod 11 × (Fin 3 → Fin 2) → ComposedChal (ZMod 11) 1 1 0 2 2 3 :=
      fun p => ⟨p.1, fun _ => ⟨0, 0, Fin.elim0⟩, p.2⟩
    have hinj : Function.Injective inj := fun _ _ h =>
      Prod.ext (congrArg ComposedChal.scChal h) (congrArg ComposedChal.colQuery h)
    simpa [ZMod.card] using Fintype.card_le_of_injective inj hinj
  refine ⟨unindexedSaltedIOP_bcsHonestROMGame_eq_pure_true (encUnindexedSym codec) hnd masks nonces
      z11Stmt V hV hmasks 16,
    encUnindexedSym_leaf_ne_encProdNode codec 0 _ List.length_replicate List.length_replicate,
    _, hb, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 10 * (46 * (1 / 2 ^ 16))) (le_add_left le_rfl)
  · have hcinv : (1 : ℝ≥0∞) / Fintype.card (ComposedChal (ZMod 11) 1 1 0 2 2 3) ≤ 1 / 88 := by
      gcongr; exact_mod_cast hchal
    have hnn : (4 : NNReal) * (max (1 / 11) (max ((2 / 11) ^ 2) ((1 / 2) ^ 3)) + 4 * (1 / 88)) +
        10 * (46 * (1 / 2 ^ 16)) < 1 := by
      rw [max_eq_right (by rw [← NNReal.coe_le_coe]; norm_num :
            ((2 / 11 : NNReal) ^ 2) ≤ (1 / 2) ^ 3),
        max_eq_right (by rw [← NNReal.coe_le_coe]; norm_num :
            (1 / 11 : NNReal) ≤ (1 / 2) ^ 3)]
      norm_num
    have hnum : (4 : ℝ≥0∞) * (max (1 / 11) (max ((2 / 11) ^ 2) ((1 / 2) ^ 3)) + 4 * (1 / 88)) +
        10 * (46 * (1 / 2 ^ 16)) < 1 := by
      simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_max, ENNReal.coe_pow,
        ENNReal.coe_div (by norm_num : (11 : NNReal) ≠ 0),
        ENNReal.coe_div (by norm_num : (2 : NNReal) ≠ 0),
        ENNReal.coe_div (by norm_num : (88 : NNReal) ≠ 0),
        ENNReal.coe_div (by norm_num : (2 : NNReal) ^ 16 ≠ 0),
        ENNReal.coe_ofNat, ENNReal.coe_one] using ENNReal.coe_lt_coe.mpr hnn
    refine lt_of_le_of_lt ?_ hnum
    simp only [ZMod.card, hj, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      Nat.cast_one, Nat.cast_ofNat]
    gcongr
    exact_mod_cast (by decide : max (max 1 0) 1 ≤ 1)

-- Overlong-path witness (`d = 1`, `path.length = d + 1 = 2`): instantiates
-- `unindexedSaltedIOP_bcs_rom_bound` with no opening-path-length restriction and verifies that
-- `bcsVerifyOpeningsProg` rejects immediately with `0` Merkle hash queries (both for a single
-- overlong opening and for a query-count-matched list of overlong openings).
private example :
    let hnd : 2 ≤ 2 ^ 1 := by decide
    let codec := canonicalUnindexedCodec (ZMod 11) 1 1 2 2 4 16
    let masks : LigeroBlinding (ZMod 11) 2 2 :=
      { uLdt := fun _ _ => 1, uDot := fun _ _ => 0, uQuad := fun _ _ => 0 }
    let nonces : Fin 2 → BitString 4 := fun _ => 0
    let iop := unindexedSaltedIOP (μ := 1) (dSc := 1) (m := 1) (nLin := 1) (nQuad := 0)
      (w := 1) (k := 1) (t := 3) z11Alpha hnd masks nonces
    let prfOver : BCSProof 4 (UnindexedSaltedSym (ZMod 11) 1 1 2 2 4) :=
      { roots := fun _ => [], openings := [⟨.pubSym .syncSym, List.replicate 2 []⟩] }
    let POver : OracleComp
        (BCSROMSpec (ComposedStmt (ZMod 11) 1 1 1 1 0 1 2 1 z11Alpha)
          (ComposedChal (ZMod 11) 1 1 0 2 2 3))
        (ComposedStmt (ZMod 11) 1 1 1 1 0 1 2 1 z11Alpha ×
          BCSProof 4 (UnindexedSaltedSym (ZMod 11) 1 1 2 2 4)) :=
      pure (z11Stmt, prfOver)
    let prfMatched : BCSProof 4 (UnindexedSaltedSym (ZMod 11) 1 1 2 2 4) :=
      { roots := fun _ => []
        openings := List.replicate 5 ⟨.pubSym .syncSym, List.replicate 2 []⟩ }
    (∃ op ∈ prfOver.openings, 1 < op.path.length) ∧
      (∀ chals,
        bcsVerifyOpeningsProg iop (encUnindexedSym codec) z11Stmt prfOver chals = pure false ∧
        IsQueryBounded
          (bcsVerifyOpeningsProg iop (encUnindexedSym codec) z11Stmt prfOver chals) 0) ∧
      (∀ chals,
        bcsVerifyOpeningsProg iop (encUnindexedSym codec) z11Stmt prfMatched chals = pure false ∧
        IsQueryBounded
          (bcsVerifyOpeningsProg iop (encUnindexedSym codec) z11Stmt prfMatched chals) 0) ∧
      ∃ rhs : ℝ≥0∞,
        bcsKnowledgeSoundnessGame iop composedRel (unindexedIopExtract hnd 0)
          (encUnindexedSym codec) (decUnindexedSym codec) (.pubSym .syncSym) POver 16 true ≤
          rhs := by
  intro hnd codec masks nonces iop prfOver POver prfMatched
  have hα : Function.Injective z11Alpha := by decide
  have hlen : ∀ chals, (iop.queries z11Stmt chals).length = 5 := fun chals =>
    composedSumcheckLigeroIOP_queries_length z11Alpha hnd (zeroBlinding (ZMod 11) 2 2) z11Stmt
      chals
  refine ⟨⟨⟨.pubSym .syncSym, List.replicate 2 []⟩, by simp [prfOver], by simp⟩,
    fun chals => ?_, fun chals => ?_, _,
    unindexedSaltedIOP_bcs_rom_bound (e := 0) (P := POver) codec hα (by decide) (by decide)
      (by decide) hnd masks nonces (IsCostBounded.pure _ 0) (IsCostBounded.pure _ 0)⟩
  · have hprog : bcsVerifyOpeningsProg iop (encUnindexedSym codec) z11Stmt prfOver chals =
        pure false := by
      simp [bcsVerifyOpeningsProg, prfOver, hlen chals]
    exact ⟨hprog, hprog ▸ IsCostBounded.pure false 0⟩
  · have hprog : bcsVerifyOpeningsProg iop (encUnindexedSym codec) z11Stmt prfMatched chals =
        pure false := by
      have hmap : ∀ (qs : List (Fin 4 × Fin (2 ^ 1))) (k : ℕ)
          (op : MerkleOpening (UnindexedSaltedSym (ZMod 11) 1 1 2 2 4)),
          op.path.length ≠ 1 →
          (qs.zip (List.replicate k op)).mapM
            (fun ((_, idx), ⟨val, path⟩) =>
              merkleVerifyProg 1 ([] : List Bool) idx.val (encUnindexedSym codec val) path) =
            pure (List.replicate (min qs.length k) false) := by
        intro qs
        induction qs with
        | nil => intro k _ _; simp
        | cons _ _ ih =>
          intro k op hne
          cases k with
          | zero => simp
          | succ k =>
            rw [List.replicate_succ, List.zip_cons_cons, List.mapM_cons, ih k op hne]
            simp only [merkleVerifyProg, hne, false_and, ↓reduceIte, pure_bind, List.length_cons,
              Nat.add_min_add_right, List.replicate_succ]
      unfold bcsVerifyOpeningsProg
      simp only [prfMatched, List.length_replicate, hlen chals, ↓reduceIte]
      rw [hmap (iop.queries z11Stmt chals) 5 _ (by decide), hlen chals]
      simp
    exact ⟨hprog, hprog ▸ IsCostBounded.pure false 0⟩

end NonVacuity

end Cslib.Crypto.Protocols.Ligero
