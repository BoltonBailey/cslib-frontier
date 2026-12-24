/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Hash.HashThenPRFWord
public import CslibFrontier.Crypto.Protocols.Hash.SequenceHash
public import CslibFrontier.Crypto.Protocols.Hash.SequenceHashPolyTime
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Probabilistic Security Games and Reductions for `SequenceHash` and `SequenceMAC`

Probabilistic security games and uniform PPT reductions for [C2SPSequenceHash] (v1.0.0):

1. **Game 1 — CRHF (`collisionGameFor`):** wires `extractSequenceCollision` (`SequenceFunction`,
   `SequenceHash`, `SequenceMAC`, and cross-mode separation per [C2SPSequenceHash] v1.0.0, Sections
   "Support functions and general requirements", "Function indicators", "Header blocks", and
   "SequenceHash and SequenceMAC specification") into `Cslib.Crypto.collisionGameFor` over strict
   canonical encodings (`PartialDecoder`) with an arbitrary `setup : ℕ → PMF Param` (omitting
   optional short-hash warnings and hash-specific aggregate input-length caps), proving zero-loss
   bounds, strict-PPT certificates, and asymptotic `CollisionResistantForOn` transfers.
2. **Game 2 - `SequenceMAC` PRF & `EUF-CMA` MAC (concrete reduction bounds):** models `SequenceMAC`
   in the two-key NMAC / deterministic hash-then-PRF setting where `(HInner, keyInner)` computes
   `sequenceMACOuterBody` (enforcing the mandatory `32 ≤ keyInner.length` key-length check of
   [C2SPSequenceHash]) and an independent uniform outer key evaluates `outerF` into `[Fintype
   Digest]` strictly on canonical fixed-length `SequenceMAC` outer-hash bodies
   (`validOuterBodyWord b L`: exact byte length `outerBodyLen b L` and leading
   `"SEQHSH_O" || EncodeMSBF(F_SEQMAC)` prefix, preventing Merkle-Damgard length-extension
   distinguishers against `outerF`; matching `sequenceMAC` identically on the diagonal
   `keyOuter = keyInner`, with strict inner-vs-outer disjointness via `innerInput_ne_outerInput`;
   collapsing to one key without a related-key/KDF PRF assumption is outside scope). Proves
   concrete fixed-instance bounds `prfAdvantage_sequenceMAC_le` (outer PRF + inner CRHF),
   `succProbability_sequenceMACEufCmaGame_le` (PRF + `1 / Fintype.card Digest`), and their
   end-to-end composition, with uniform PPT/oracle-PPT certificates and checked game-evaluation /
   negative attack witnesses on `BitString 4`.

## References

* [O. Wright, S. Arciszewski, *SequenceHash and SequenceMAC*, v1.0.0][C2SPSequenceHash].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023],
  Section 6.3 (Theorem 6.2, PRF-to-MAC), Section 7.3 (hash-then-PRF paradigm), and Section 8.1
  (Attack Game 8.1 and Definitions 8.1–8.2, collision resistance).
-/

public section

namespace Cslib.Crypto.Protocols.Hash.SequenceHash

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Hash Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Game 1: CRHF security games and reductions -/

section CRHF

variable {Param : Type} {encParam : Param ↪ List Bool} (setup : ℕ → PMF Param)
  (H : Param → HashSpec)

/-- Underlying byte-oriented hash family `H d` lifted to canonical `encByteList`-encoded words. -/
@[expose] def underlyingHashWord (d : Param) (w : List Bool) : List Byte :=
  match partialDecByteList.decode w with | some bs => (H d).hash bs | none => []

/-- Validity test for canonical `encByteList`-encoded inputs to the underlying hash `H`. -/
@[expose] def validBytesWord (w : List Bool) : Bool := (partialDecByteList.decode w).isSome

/-- Canonical `collisionGameFor` experiment for the underlying hash family `H`. -/
noncomputable abbrev underlyingCollisionGame
    (adversary : CollisionFinderFor Param) (n : ℕ) : Game :=
  collisionGameFor setup (underlyingHashWord H) (fun _ _ w => validBytesWord w) adversary n

/-- Generalized `SequenceFunction` lifted to canonical `encSequenceInput`-encoded words. -/
@[expose] def sequenceFunctionWord (d : Param) (w : List Bool) : Option (List Byte) :=
  (partialDecSequenceInput.decode w).bind fun q =>
    sequenceFunction (H d) q.key q.custom q.indicator q.items

/-- Validity test for `SequenceFunction` words: canonical encoding whose evaluation succeeds. -/
@[expose] def validSequenceWord (_ : ℕ) (d : Param) (w : List Bool) : Bool :=
  (sequenceFunctionWord H d w).isSome

/-- Validity test restricting `validSequenceWord` to `SequenceHash`. -/
@[expose] def validSequenceHashWord (n : ℕ) (d : Param) (w : List Bool) : Bool :=
  match partialDecSequenceInput.decode w with
  | some q => validSequenceWord H n d w && (q.indicator == .seqHash) && q.key.isEmpty
  | none => false

/-- Validity test restricting `validSequenceWord` to `SequenceMAC` (`32 ≤ key.length`). -/
@[expose] def validSequenceMACWord (n : ℕ) (d : Param) (w : List Bool) : Bool :=
  match partialDecSequenceInput.decode w with
  | some q => validSequenceWord H n d w && (q.indicator == .seqMAC) && decide (32 ≤ q.key.length)
  | none => false

/-- Validity test admitting both `SequenceHash` and `SequenceMAC` in one cross-mode game. -/
@[expose] def validSequenceHashMACWord (n : ℕ) (d : Param) (w : List Bool) : Bool :=
  validSequenceHashWord H n d w || validSequenceMACWord H n d w

/-- Canonical `collisionGameFor` experiment for generalized `SequenceFunction`. -/
noncomputable abbrev sequenceCollisionGame (adversary : CollisionFinderFor Param) (n : ℕ) : Game :=
  collisionGameFor setup (sequenceFunctionWord H) (validSequenceWord H) adversary n

/-- Canonical `collisionGameFor` experiment for `SequenceHash`. -/
noncomputable abbrev sequenceHashCollisionGame (adversary : CollisionFinderFor Param) (n : ℕ) :
    Game :=
  collisionGameFor setup (sequenceFunctionWord H) (validSequenceHashWord H) adversary n

/-- Canonical `collisionGameFor` experiment for cross-mode `SequenceHash` / `SequenceMAC`. -/
noncomputable abbrev sequenceHashMACCollisionGame (adversary : CollisionFinderFor Param) (n : ℕ) :
    Game :=
  collisionGameFor setup (sequenceFunctionWord H) (validSequenceHashMACWord H) adversary n

/-- Explicit collision-extraction map from two encoded `SequenceInput` words to `H`-inputs. -/
@[expose] def extractSequenceCollisionWord (Hspec : HashSpec) (w₁ w₂ : List Bool) :
    List Bool × List Bool :=
  match partialDecSequenceInput.decode w₁, partialDecSequenceInput.decode w₂ with
  | some q₁, some q₂ =>
    let p := extractSequenceCollision Hspec q₁.key q₁.custom q₁.indicator q₁.items
      q₂.key q₂.custom q₂.indicator q₂.items
    (encByteList p.1, encByteList p.2)
  | _, _ => ([], [])

/-- Explicit collision-finding reduction from `SequenceFunction`/`SequenceHash`/`SequenceMAC`
collisions to underlying `H`-collisions. -/
@[expose] def sequenceToUnderlyingCollisionFinder
    (adversary : CollisionFinderFor Param) : CollisionFinderFor Param := fun n d => do
  let pair ← adversary n d
  return extractSequenceCollisionWord (H d) pair.1 pair.2

/-- Strict-PPT certificate for `sequenceToUnderlyingCollisionFinder`. -/
theorem isPPTOn_sequenceToUnderlyingCollisionFinder {H : Param → HashSpec}
    (hBlock : ComputableInPolyTime (fun d => (H d).blockSize) encParam encUnary)
    (hDigest : ComputableInPolyTime (fun d => (H d).digestLen) encParam encUnary)
    (hHash : ComputableInPolyTime (fun p : Param × List Byte => (H p.1).hash p.2)
      (encParamBytes encParam) encByteList)
    {adversary : CollisionFinderFor Param}
    (hAdv : IsPPTOn (encParamWith encParam) encWordPair (fun p => adversary p.1 p.2)) :
    IsPPTOn (encParamWith encParam) encWordPair
      (fun p => sequenceToUnderlyingCollisionFinder H adversary p.1 p.2) := by
  let ext : Param × SequenceInput × SequenceInput → List Bool × List Bool := fun p =>
    let r := extractSequenceCollision (H p.1) p.2.1.key p.2.1.custom p.2.1.indicator p.2.1.items
      p.2.2.key p.2.2.custom p.2.2.indicator p.2.2.items
    (encByteList r.1, encByteList r.2)
  have _ : ComputableInPolyTime ext (encParamSeqPair encParam) encWordPair :=
    computableInPolyTime_extractSequenceCollision hBlock hHash hDigest
  have _ := partialDecSequenceInput.computable
  have _ : ComputableInPolyTime
      (fun x : (ℕ × Param) × (List Bool × List Bool) =>
        extractSequenceCollisionWord (H x.1.2) x.2.1 x.2.2)
      (encProd (encParamWith encParam) encWordPair) encWordPair := by
    change ComputableInPolyTime (fun x : (ℕ × Param) × (List Bool × List Bool) =>
      match partialDecSequenceInput.decode x.2.1, partialDecSequenceInput.decode x.2.2 with
      | some q₁, some q₂ => ext (x.1.2, q₁, q₂) | _, _ => ([], [])) _ _
    option_match_to_elim
    polytime
  realize_ppt [sequenceToUnderlyingCollisionFinder]

private theorem validSequenceWord_of_hash {H : Param → HashSpec} {n : ℕ} {d : Param}
    {w : List Bool} (h : validSequenceHashWord H n d w = true) :
    validSequenceWord H n d w = true := by
  unfold validSequenceHashWord at h
  cases hd : partialDecSequenceInput.decode w <;> simp_all

private theorem validSequenceWord_of_hashMAC {H : Param → HashSpec} {n : ℕ} {d : Param}
    {w : List Bool} (h : validSequenceHashMACWord H n d w = true) :
    validSequenceWord H n d w = true := by
  rcases Bool.or_eq_true_iff.mp h with hh | hm
  · exact validSequenceWord_of_hash hh
  · unfold validSequenceMACWord at hm
    cases hd : partialDecSequenceInput.decode w <;> simp_all

private theorem isCollisionFor_extractSequenceCollisionWord {H : Param → HashSpec} {d : Param}
    (hHlen : ∀ x, ((H d).hash x).length = (H d).digestLen)
    (hLb : (H d).digestLen ≤ (H d).blockSize) {n : ℕ} {w₁ w₂ : List Bool}
    (hcol : isCollisionFor (sequenceFunctionWord H) (validSequenceWord H) n d w₁ w₂ = true) :
    let p := extractSequenceCollisionWord (H d) w₁ w₂
    isCollisionFor (underlyingHashWord H) (fun _ _ w => validBytesWord w) n d p.1 p.2 = true := by
  rw [isCollisionFor_eq_true_iff] at hcol ⊢
  obtain ⟨hv₁, hv₂, hne, heq⟩ := hcol
  simp only [validSequenceWord, sequenceFunctionWord, Option.isSome_iff_exists] at hv₁ hv₂
  obtain ⟨d₁, hd₁⟩ := hv₁
  obtain ⟨d₂, hd₂⟩ := hv₂
  obtain ⟨q₁, hq₁, hs₁⟩ := Option.bind_eq_some_iff.mp hd₁
  obtain ⟨q₂, hq₂, hs₂⟩ := Option.bind_eq_some_iff.mp hd₂
  obtain rfl : d₁ = d₂ := Option.some.inj (hd₁.symm.trans (heq.trans hd₂))
  have hqne : (q₁.key, q₁.custom, q₁.indicator, q₁.items) ≠
      (q₂.key, q₂.custom, q₂.indicator, q₂.items) := by
    intro h
    apply hne
    have hqeq : q₁ = q₂ := by
      cases q₁
      cases q₂
      simp_all
    rw [← (partialDecSequenceInput.decode_eq_some_iff w₁ q₁).mp hq₁,
        ← (partialDecSequenceInput.decode_eq_some_iff w₂ q₂).mp hq₂, hqeq]
  obtain ⟨hpne, hpcol⟩ := extractSequenceCollision_spec hHlen hLb hqne hs₁ hs₂
  simp only [extractSequenceCollisionWord, hq₁, hq₂, validBytesWord, underlyingHashWord,
    PartialDecoder.decode_enc, Option.isSome_some, true_and]
  exact ⟨fun h => hpne (encByteList.injective h), hpcol⟩

section CRHFBounds

variable (hHlen : ∀ d, ∀ x, ((H d).hash x).length = (H d).digestLen)
  (hLb : ∀ d, (H d).digestLen ≤ (H d).blockSize)
include hHlen hLb

/-- **Zero-loss CRHF Game Reduction for `SequenceFunction`**. -/
theorem succProbability_sequenceCollisionGame_le (adversary : CollisionFinderFor Param) (n : ℕ) :
    Game.succProbability (sequenceCollisionGame setup H adversary n) ≤
      Game.succProbability (underlyingCollisionGame setup H
        (sequenceToUnderlyingCollisionFinder H adversary) n) := by
  apply Game.succProbability_mono
  simp only [sequenceCollisionGame, underlyingCollisionGame, collisionGameFor, Game.withSetup,
    collisionExperiment, sequenceToUnderlyingCollisionFinder, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_apply_mono_on_support _ _ fun d _ =>
    PMF.map_true_mono _ fun pair _ hcol =>
      isCollisionFor_extractSequenceCollisionWord (hHlen d) (hLb d) hcol

private theorem succProbability_collisionGameFor_of_valid_sub {valid : ℕ → Param → List Bool → Bool}
    (hsub : ∀ n d w, valid n d w = true → validSequenceWord H n d w = true)
    (adversary : CollisionFinderFor Param) (n : ℕ) :
    Game.succProbability (collisionGameFor setup (sequenceFunctionWord H) valid adversary n) ≤
      Game.succProbability (underlyingCollisionGame setup H
        (sequenceToUnderlyingCollisionFinder H adversary) n) := by
  refine (Game.succProbability_mono ?_).trans
    (succProbability_sequenceCollisionGame_le setup H hHlen hLb adversary n)
  simp only [sequenceCollisionGame, collisionGameFor, Game.withSetup, collisionExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun d _ => PMF.map_true_mono _ fun pair _ hcol => ?_
  rw [isCollisionFor_eq_true_iff] at hcol ⊢
  exact ⟨hsub n d pair.1 hcol.1, hsub n d pair.2 hcol.2.1, hcol.2.2⟩

/-- **Zero-loss CRHF Game Reduction for `SequenceHash`**. -/
theorem succProbability_sequenceHashCollisionGame_le (adversary : CollisionFinderFor Param)
    (n : ℕ) :
    Game.succProbability (sequenceHashCollisionGame setup H adversary n) ≤
      Game.succProbability (underlyingCollisionGame setup H
        (sequenceToUnderlyingCollisionFinder H adversary) n) :=
  succProbability_collisionGameFor_of_valid_sub setup H hHlen hLb
    (fun _ _ _ hw => validSequenceWord_of_hash hw) adversary n

/-- **Zero-loss Cross-Mode CRHF Game Reduction (`SequenceHash` vs `SequenceMAC`)**. -/
theorem succProbability_sequenceHashMACCollisionGame_le (adversary : CollisionFinderFor Param)
    (n : ℕ) :
    Game.succProbability (sequenceHashMACCollisionGame setup H adversary n) ≤
      Game.succProbability (underlyingCollisionGame setup H
        (sequenceToUnderlyingCollisionFinder H adversary) n) :=
  succProbability_collisionGameFor_of_valid_sub setup H hHlen hLb
    (fun _ _ _ hw => validSequenceWord_of_hashMAC hw) adversary n

end CRHFBounds

section CRHFTransfer

variable {setup : ℕ → PMF Param} {H : Param → HashSpec}
  (hCR : CollisionResistantForOn encParam setup (underlyingHashWord H)
    (fun _ _ w => validBytesWord w))
  (hBlock : ComputableInPolyTime (fun d => (H d).blockSize) encParam encUnary)
  (hDigest : ComputableInPolyTime (fun d => (H d).digestLen) encParam encUnary)
  (hHash : ComputableInPolyTime (fun p : Param × List Byte => (H p.1).hash p.2)
    (encParamBytes encParam) encByteList)
  (hHlen : ∀ d, ∀ x, ((H d).hash x).length = (H d).digestLen)
  (hLb : ∀ d, (H d).digestLen ≤ (H d).blockSize)
include hCR hBlock hDigest hHash hHlen hLb

/-- **Asymptotic `CollisionResistantForOn` Transfer for `SequenceFunction`**. -/
theorem collisionResistantForOn_sequenceFunction :
    CollisionResistantForOn encParam setup (sequenceFunctionWord H) (validSequenceWord H) :=
  CollisionResistantForOn.of_negligible fun adversary hPPT =>
    negligible_of_le (hCR.negligible _ (isPPTOn_sequenceToUnderlyingCollisionFinder
      hBlock hDigest hHash hPPT)) fun n =>
      succProbability_sequenceCollisionGame_le setup H hHlen hLb adversary n

/-- **Asymptotic `CollisionResistantForOn` Transfer for `SequenceHash`**. -/
theorem collisionResistantForOn_sequenceHash :
    CollisionResistantForOn encParam setup (sequenceFunctionWord H) (validSequenceHashWord H) :=
  (collisionResistantForOn_sequenceFunction hCR hBlock hDigest hHash hHlen hLb).mono <|
    Filter.Eventually.of_forall fun _ _ _ _ hw => validSequenceWord_of_hash hw

/-- **Asymptotic Cross-Mode `CollisionResistantForOn` Transfer (`SequenceHash`/`SequenceMAC`)**. -/
theorem collisionResistantForOn_sequenceHashMAC :
    CollisionResistantForOn encParam setup (sequenceFunctionWord H) (validSequenceHashMACWord H) :=
  (collisionResistantForOn_sequenceFunction hCR hBlock hDigest hHash hHlen hLb).mono <|
    Filter.Eventually.of_forall fun _ _ _ _ hw => validSequenceWord_of_hashMAC hw

end CRHFTransfer
end CRHF

/-! ### Game 2: `SequenceMAC` hash-then-PRF and `EUF-CMA` MAC security games -/

/-- The outer hash body of `SequenceMAC` after `K_O`, enforcing the mandatory `32 ≤ keyInner.length`
key-length check of [C2SPSequenceHash] (`none` when `keyInner.length < 32`). -/
@[expose] def sequenceMACOuterBody (H : HashSpec) (keyInner : List Byte) (q : CustomItems) :
    Option (List Byte) :=
  if keyInner.length < 32 then none else outerBody H ⟨keyInner, q.custom, .seqMAC, q.items⟩

/-- **Diagonal Agreement with `sequenceMAC`**: prepending `K_O` to `sequenceMACOuterBody H key q`
and hashing with `H` recovers `sequenceMAC H key q.custom q.items` identically for all keys
(including rejecting short keys `key.length < 32` with `none`). -/
theorem sequenceMAC_eq_outerBody (H : HashSpec) (key : List Byte) (q : CustomItems) :
    sequenceMAC H key q.custom q.items =
      (sequenceMACOuterBody H key q).map
        (fun body => H.hash (deriveBlock H.hash H.blockSize 0xaa key ++ body)) := by
  by_cases hlt : key.length < 32
  · simp [sequenceMAC, sequenceMACOuterBody, hlt]
  · simp only [sequenceMAC, sequenceMACOuterBody, hlt, ↓reduceIte, sequenceFunction,
      outerInput_eq_map_outerBody H ⟨key, q.custom, .seqMAC, q.items⟩, Option.map_map,
      Function.comp_def]

/-- **Inner-Collision Extraction from Matching `SequenceMAC` Outer Bodies**: distinct `CustomItems`
colliding on `sequenceMACOuterBody` yield an `H`-collision; on one-block keys and customizers,
both sides are `innerInput`s strictly disjoint from every `outerInput`. -/
theorem extractSequenceMACInnerCollision_spec {H : HashSpec}
    (hHlen : ∀ x, (H.hash x).length = H.digestLen) (hLb : H.digestLen ≤ H.blockSize)
    {keyInner : List Byte} {q₁ q₂ : CustomItems} {body : List Byte} (hne : q₁ ≠ q₂)
    (h₁ : sequenceMACOuterBody H keyInner q₁ = some body)
    (h₂ : sequenceMACOuterBody H keyInner q₂ = some body) :
    let p := extractSequenceCollision H keyInner q₁.custom .seqMAC q₁.items
      keyInner q₂.custom .seqMAC q₂.items
    p.1 ≠ p.2 ∧ H.hash p.1 = H.hash p.2 ∧
      (keyInner.length ≤ H.blockSize → q₁.custom.length ≤ H.blockSize →
        ∀ key' custom' F' items' out', outerInput H key' custom' F' items' = some out' →
          p.1 ≠ out' ∧ p.2 ≠ out') := by
  have hnotlt : ¬ keyInner.length < 32 := by
    intro hlt; simp [sequenceMACOuterBody, hlt] at h₁
  have hb₁ : outerBody H ⟨keyInner, q₁.custom, .seqMAC, q₁.items⟩ = some body := by
    simpa [sequenceMACOuterBody, hnotlt] using h₁
  have hb₂ : outerBody H ⟨keyInner, q₂.custom, .seqMAC, q₂.items⟩ = some body := by
    simpa [sequenceMACOuterBody, hnotlt] using h₂
  have ho₁ : outerInput H keyInner q₁.custom .seqMAC q₁.items =
      some (deriveBlock H.hash H.blockSize 0xaa keyInner ++ body) := by
    rw [outerInput_eq_map_outerBody H ⟨keyInner, q₁.custom, .seqMAC, q₁.items⟩, hb₁]; rfl
  have ho₂ : outerInput H keyInner q₂.custom .seqMAC q₂.items =
      some (deriveBlock H.hash H.blockSize 0xaa keyInner ++ body) := by
    rw [outerInput_eq_map_outerBody H ⟨keyInner, q₂.custom, .seqMAC, q₂.items⟩, hb₂]; rfl
  have htuple : (keyInner, q₁.custom, FunctionIndicator.seqMAC, q₁.items) ≠
      (keyInner, q₂.custom, FunctionIndicator.seqMAC, q₂.items) := by
    intro h
    apply hne
    cases q₁
    cases q₂
    simp_all
  let d := H.hash (deriveBlock H.hash H.blockSize 0xaa keyInner ++ body)
  obtain ⟨hpne, hpcol⟩ := extractSequenceCollision_spec (d := d) hHlen hLb htuple
    (by simp [sequenceFunction, ho₁, d]) (by simp [sequenceFunction, ho₂, d])
  refine ⟨hpne, hpcol, fun hkey hcust key' custom' F' items' out' hout' => ?_⟩
  have hHle : ∀ x, (H.hash x).length ≤ H.blockSize := fun x => (hHlen x).le.trans hLb
  obtain ⟨_, hceq, _, _, in₁, in₂, hi₁, hi₂, _⟩ :=
    outerInput_injective_of_le hHle hkey hcust ho₁ ho₂
  have hp : extractSequenceCollision H keyInner q₁.custom .seqMAC q₁.items
      keyInner q₂.custom .seqMAC q₂.items = (in₁, in₂) := by
    rw [extractSequenceCollision, ho₁, ho₂]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hceq, hi₁, hi₂]
  rw [hp]
  exact ⟨innerInput_ne_outerInput hHle hi₁ hout', innerInput_ne_outerInput hHle hi₂ hout'⟩

/-- Validity predicate for canonical `CustomItems` words whose `sequenceMACOuterBody` succeeds. -/
@[expose] def validSequenceMACBodyWord (H : HashSpec) (keyInner : List Byte) (w : List Bool) :
    Bool := ((partialDecCustomItems.decode w).bind (sequenceMACOuterBody H keyInner)).isSome

/-- Map a canonical `CustomItems` word to the `encByteList`-encoded `sequenceMACOuterBody`. -/
@[expose] def sequenceMACBodyWord (H : HashSpec) (keyInner : List Byte) (w : List Bool) :
    List Bool :=
  match (partialDecCustomItems.decode w).bind (sequenceMACOuterBody H keyInner) with
  | some body => encByteList body | none => []

/-- Extract encoded `H`-collision words from two canonical `CustomItems` words. -/
@[expose] def extractMACInnerPairWord (HInner : HashSpec) (keyInner : List Byte)
    (w₁ w₂ : List Bool) : List Bool × List Bool :=
  match partialDecCustomItems.decode w₁, partialDecCustomItems.decode w₂ with
  | some q₁, some q₂ =>
    let p := extractSequenceCollision HInner keyInner q₁.custom .seqMAC q₁.items
      keyInner q₂.custom .seqMAC q₂.items
    (encByteList p.1, encByteList p.2)
  | _, _ => ([], [])

/-- Fixed byte length of every `sequenceMACOuterBody` for block size `b` and digest length `L`:
`len(HeaderO) + b + 16 + 16 + L`. -/
@[expose] def outerBodyLen (b L : ℕ) : ℕ :=
  (pad b (List.replicate 56 0)).length + b + 32 + L

/-- Fixed 24-byte prefix `"SEQHSH_O" || EncodeMSBF(F_SEQMAC)` of every `SequenceMAC` outer
hash body. -/
@[expose] def seqMACOuterPrefix : List Byte :=
  headerOPrefix ++ List.replicate 15 0x00 ++ [0x01]

/-- Validity predicate for canonical `encByteList`-encoded `SequenceMAC` outer-hash bodies:
exact byte length `outerBodyLen b L` and leading `seqMACOuterPrefix`. -/
@[expose] def validOuterBodyWord (b L : ℕ) (w : List Bool) : Bool :=
  match partialDecByteList.decode w with
  | some bs => decide (bs.length = outerBodyLen b L ∧ bs.take 24 = seqMACOuterPrefix)
  | none => false

/-- Every `sequenceMACOuterBody` output under fixed-length `H` (`H.digestLen ≤ H.blockSize`) has
exact byte length `outerBodyLen H.blockSize H.digestLen` and leading `seqMACOuterPrefix`. -/
theorem sequenceMACOuterBody_length_and_prefix {H : HashSpec}
    (hHlen : ∀ x, (H.hash x).length = H.digestLen) (hLb : H.digestLen ≤ H.blockSize)
    {keyInner : List Byte} {q : CustomItems} {body : List Byte}
    (h : sequenceMACOuterBody H keyInner q = some body) :
    body.length = outerBodyLen H.blockSize H.digestLen ∧
      body.take 24 = seqMACOuterPrefix := by
  have hnotlt : ¬ keyInner.length < 32 := fun hlt => by simp [sequenceMACOuterBody, hlt] at h
  simp only [sequenceMACOuterBody, hnotlt, ↓reduceIte, outerBody, headerO, Bind.bind, Option.bind,
    Pure.pure] at h
  have hf1 : i2osp 16 FunctionIndicator.seqMAC.code = some (List.replicate 15 0x00 ++ [0x01]) := by
    decide
  rw [hf1] at h
  cases hs : i2osp 16 q.custom.length with
  | none => simp [hs] at h
  | some sBytes =>
    cases hk : i2osp 16 keyInner.length with
    | none => simp [hs, hk] at h
    | some kBytes =>
      cases hn : i2osp 16 q.items.length with
      | none => simp [hs, hk, hn] at h
      | some nBytes =>
        cases hl : i2osp 16 H.digestLen with
        | none => simp [hs, hk, hn, hl] at h
        | some lBytes =>
          cases hi : innerInput H keyInner .seqMAC q.items with
          | none => simp [hs, hk, hn, hl, hi] at h
          | some inn =>
            simp only [hs, hk, hn, hl, hi, Option.some.injEq] at h
            subst h
            let raw := headerOPrefix ++ (List.replicate 15 0x00 ++ [0x01]) ++ sBytes ++ kBytes
            have hrawLen : raw.length = 56 := by
              simp only [raw, headerOPrefix, List.length_append, List.length_cons, List.length_nil,
                List.length_replicate, i2osp_length hs, i2osp_length hk]
            have hhdrLen : (pad H.blockSize raw).length =
                (pad H.blockSize (List.replicate 56 0)).length :=
              pad_length_eq_of_length_eq (by simp [hrawLen])
            have hderLen : (deriveBlock H.hash H.blockSize 0x00 q.custom).length = H.blockSize :=
              deriveBlock_length 0x00 q.custom fun _ => (hHlen _).le.trans hLb
            have hpad56 : 56 ≤ (pad H.blockSize raw).length := by
              have := congrArg List.length (take_pad H.blockSize raw)
              simp only [List.length_take, hrawLen] at this
              omega
            refine ⟨?_, ?_⟩
            · simp only [outerBodyLen, List.length_append, hhdrLen, hderLen, i2osp_length hn,
                i2osp_length hl, hHlen, raw]
            · have h24 : (pad H.blockSize raw).take 24 = seqMACOuterPrefix := by
                have hcomp : ((pad H.blockSize raw).take raw.length).take 24 =
                    (pad H.blockSize raw).take 24 := by rw [List.take_take, hrawLen]; rfl
                rw [← hcomp, take_pad]
                have hpreLen : seqMACOuterPrefix.length = 24 := by decide
                have hrawEq : raw = seqMACOuterPrefix ++ (sBytes ++ kBytes) := by
                  simp only [raw, seqMACOuterPrefix, List.append_assoc]
                rw [hrawEq, List.take_append_of_le_length (by omega), ← hpreLen, List.take_length]
              simpa only [raw, List.append_assoc] using
                (List.take_append_of_le_length (l₁ := pad H.blockSize raw)
                  (l₂ := deriveBlock H.hash H.blockSize 0x00 q.custom ++
                    (nBytes ++ (lBytes ++ H.hash inn))) (by omega)).trans h24

section SequenceMACGames

variable {OuterKey Digest : Type} [Fintype OuterKey] [Nonempty OuterKey]
  [Fintype Digest] [Nonempty Digest]

/-- Real PRF experiment for `outerF : OuterKey → List Byte → Digest` restricted to canonical
`SequenceMAC` outer-hash bodies (`validOuterBodyWord b L`). -/
noncomputable abbrev outerPRFRealGame (b L : ℕ) (outerF : OuterKey → List Byte → Digest)
    (encDigest : Digest ↪ List Bool) (A : FunctionOracleComp Unit Bool) : ProbComp Bool :=
  wordPRFRealGame (fun k w =>
    match partialDecByteList.decode w with
    | some bs =>
      if bs.length = outerBodyLen b L ∧ bs.take 24 = seqMACOuterPrefix then some (outerF k bs)
      else none
    | none => none) encDigest A
/-- Ideal PRF experiment on canonical `SequenceMAC` outer-hash bodies (`validOuterBodyWord b L`)
returning lazy uniform `Digest` values. -/
noncomputable abbrev outerPRFIdealGame (b L : ℕ) (encDigest : Digest ↪ List Bool)
    (A : FunctionOracleComp Unit Bool) : ProbComp Bool :=
  wordPRFIdealGame (validOuterBodyWord b L) encDigest A
/-- PRF distinguishing advantage of `A` against the outer keyed function `outerF` on
`validOuterBodyWord b L`. -/
noncomputable abbrev outerPRFAdvantage (b L : ℕ) (outerF : OuterKey → List Byte → Digest)
    (encDigest : Digest ↪ List Bool) (A : FunctionOracleComp Unit Bool) : ℝ≥0 :=
  wordPRFAdvantage (fun k w =>
    match partialDecByteList.decode w with
    | some bs =>
      if bs.length = outerBodyLen b L ∧ bs.take 24 = seqMACOuterPrefix then some (outerF k bs)
      else none
    | none => none) (validOuterBodyWord b L) encDigest A
/-- Real PRF experiment for `SequenceMAC` (inner hash composed with uniform outer PRF key). -/
noncomputable abbrev sequenceMACPRFRealGame (HInner : HashSpec) (keyInner : List Byte)
    (outerF : OuterKey → List Byte → Digest) (encDigest : Digest ↪ List Bool)
    (A : FunctionOracleComp Unit Bool) : ProbComp Bool :=
  wordPRFRealGame (fun k w => ((partialDecCustomItems.decode w).bind
    (sequenceMACOuterBody HInner keyInner)).map (outerF k)) encDigest A
/-- Ideal PRF experiment for `SequenceMAC`: lazy uniform `Digest` oracle on `CustomItems`. -/
noncomputable abbrev sequenceMACPRFIdealGame (HInner : HashSpec) (keyInner : List Byte)
    (encDigest : Digest ↪ List Bool) (A : FunctionOracleComp Unit Bool) : ProbComp Bool :=
  wordPRFIdealGame (validSequenceMACBodyWord HInner keyInner) encDigest A
/-- PRF distinguishing advantage of `A` against `SequenceMAC`. -/
noncomputable abbrev sequenceMACPRFAdvantage (HInner : HashSpec) (keyInner : List Byte)
    (outerF : OuterKey → List Byte → Digest) (encDigest : Digest ↪ List Bool)
    (A : FunctionOracleComp Unit Bool) : ℝ≥0 :=
  wordPRFAdvantage (fun k w => ((partialDecCustomItems.decode w).bind
    (sequenceMACOuterBody HInner keyInner)).map (outerF k))
    (validSequenceMACBodyWord HInner keyInner) encDigest A
/-- Hop-1 reduction forwarding valid `CustomItems` queries through `sequenceMACOuterBody`. -/
abbrev sequenceMACToOuterPRFAdversary (HInner : HashSpec) (keyInner : List Byte) (replyCap : ℕ)
    (A : FunctionOracleComp Unit Bool) : FunctionOracleComp Unit Bool :=
  wordHashToPRFAdversary (validSequenceMACBodyWord HInner keyInner)
    (sequenceMACBodyWord HInner keyInner) replyCap A
/-- Hop-2 collision finder extracting an `HInner`-collision from colliding `CustomItems` queries. -/
noncomputable abbrev sequenceMACInnerCollisionFinder (HInner : HashSpec) (keyInner : List Byte)
    (encDigest : Digest ↪ List Bool) (A : FunctionOracleComp Unit Bool) :
    ProbComp (List Bool × List Bool) :=
  wordHashCollisionFinder (validSequenceMACBodyWord HInner keyInner)
    (sequenceMACBodyWord HInner keyInner) (extractMACInnerPairWord HInner keyInner) encDigest A
/-- Adaptive chosen-message forgery (`EUF-CMA`) game for `SequenceMAC`. -/
noncomputable abbrev sequenceMACEufCmaGame (HInner : HashSpec) (keyInner : List Byte)
    (outerF : OuterKey → List Byte → Digest) (encDigest : Digest ↪ List Bool)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) : ProbComp Bool :=
  wordMacEufCmaGame (fun k w => ((partialDecCustomItems.decode w).bind
    (sequenceMACOuterBody HInner keyInner)).map (outerF k))
    (validSequenceMACBodyWord HInner keyInner) encDigest forger
/-- Explicit PRF distinguisher built from an adaptive `SequenceMAC` MAC forger. -/
abbrev sequenceMACForgerToPRFDistinguisher (HInner : HashSpec) (keyInner : List Byte)
    (replyCap : ℕ) (forger : FunctionOracleComp Unit (List Bool × List Bool)) :
    FunctionOracleComp Unit Bool :=
  wordMacForgerToPRFDistinguisher (validSequenceMACBodyWord HInner keyInner) replyCap forger

end SequenceMACGames

section SequenceMACPolyTime

variable {α : Type} {encIn : α ↪ List Bool} {HInner : α → HashSpec} {keyInner : α → List Byte}
  (hBlock : ComputableInPolyTime (fun a => (HInner a).blockSize) encIn encUnary)
  (hDigest : ComputableInPolyTime (fun a => (HInner a).digestLen) encIn encUnary)
  (hHash : ComputableInPolyTime (fun p : α × List Byte => (HInner p.1).hash p.2)
    (encParamBytes encIn) encByteList)
  (hKey : ComputableInPolyTime keyInner encIn encByteList)
include hBlock hDigest hHash hKey

private theorem computableInPolyTime_sequenceMACBodyOpt :
    ComputableInPolyTime (fun p : α × List Bool =>
      (partialDecCustomItems.decode p.2).bind (sequenceMACOuterBody (HInner p.1) (keyInner p.1)))
      (encProd encIn encBits) (encSilentOption encByteList) := by
  have houter : ComputableInPolyTime
      (fun p : α × CustomItems =>
        outerBody (HInner p.1) ⟨keyInner p.1, p.2.custom, .seqMAC, p.2.items⟩)
      (encProd encIn encCustomItems) (encSilentOption encByteList) :=
    (computableInPolyTime_outerBody hBlock hHash hDigest).comp
      (by
        have _ := hKey
        polytime : ComputableInPolyTime
          (fun p : α × CustomItems => (p.1, ⟨keyInner p.1, p.2.custom, .seqMAC, p.2.items⟩))
          (encProd encIn encCustomItems) (encParamSeqInput encIn))
  let bodyFn : α × CustomItems → Option (List Byte) :=
    fun p => sequenceMACOuterBody (HInner p.1) (keyInner p.1) p.2
  have _ : ComputableInPolyTime bodyFn (encProd encIn encCustomItems)
      (encSilentOption encByteList) := by
    have _ := hKey
    change ComputableInPolyTime (fun p : α × CustomItems =>
      if (keyInner p.1).length < 32 then none
      else outerBody (HInner p.1) ⟨keyInner p.1, p.2.custom, .seqMAC, p.2.items⟩) _ _
    exact ComputableInPolyTime.ite_decide
      (by polytime : ComputableInPolyTime (fun p : α × CustomItems =>
        decide ((keyInner p.1).length < 32)) (encProd encIn encCustomItems) encBool)
      (.const none) houter
  have _ := partialDecCustomItems.computable
  change ComputableInPolyTime (fun p : α × List Bool =>
    (partialDecCustomItems.decode p.2).bind fun q => bodyFn (p.1, q)) _ _
  option_match_to_elim
  polytime

private theorem computableInPolyTime_validSequenceMACBodyWord :
    ComputableInPolyTime
      (fun p : α × List Bool => validSequenceMACBodyWord (HInner p.1) (keyInner p.1) p.2)
      (encProd encIn encBits) encBool := by
  have _ := computableInPolyTime_sequenceMACBodyOpt hBlock hDigest hHash hKey
  unfold validSequenceMACBodyWord
  polytime

private theorem computableInPolyTime_sequenceMACBodyWord :
    ComputableInPolyTime
      (fun p : α × List Bool => sequenceMACBodyWord (HInner p.1) (keyInner p.1) p.2)
      (encProd encIn encBits) encBits := by
  let opt : α × List Bool → Option (List Byte) := fun p =>
    (partialDecCustomItems.decode p.2).bind (sequenceMACOuterBody (HInner p.1) (keyInner p.1))
  have _ : ComputableInPolyTime opt (encProd encIn encBits) (encSilentOption encByteList) :=
    computableInPolyTime_sequenceMACBodyOpt hBlock hDigest hHash hKey
  have _ : ComputableInPolyTime (fun bs : List Byte => encByteList bs) encByteList encBits :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  change ComputableInPolyTime (fun p : α × List Bool =>
    match opt p with | some b => encByteList b | none => []) _ _
  option_match_to_elim
  polytime

/-- Strict oracle-PPT certificate for `sequenceMACToOuterPRFAdversary`, intended for downstream
asymptotic `SequenceMAC` PRF/MAC security composition (#18171). -/
theorem isOraclePPTOn_sequenceMACToOuterPRFAdversary {replyCap : α → ℕ}
    (hCap : ComputableInPolyTime replyCap encIn encUnary)
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encIn encBool A) :
    IsOraclePPTOn encIn encBool (fun a =>
      sequenceMACToOuterPRFAdversary (HInner a) (keyInner a) (replyCap a) (A a)) :=
  isOraclePPTOn_wordHashToPRFAdversary
    (computableInPolyTime_validSequenceMACBodyWord hBlock hDigest hHash hKey)
    (computableInPolyTime_sequenceMACBodyWord hBlock hDigest hHash hKey) hCap hA

/-- Strict-PPT certificate for `sequenceMACInnerCollisionFinder`, intended for downstream
asymptotic `SequenceMAC` PRF/MAC security composition (#18171). -/
theorem isPPTOn_sequenceMACInnerCollisionFinder {Digest : Type} [Fintype Digest] [Nonempty Digest]
    {encDigest : Digest ↪ List Bool}
    (hSample : IsPPTOn encIn encBits (fun _ => encDigest <$> ProbComp.uniform Digest))
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encIn encBool A) :
    IsPPTOn encIn encWordPair (fun a =>
      sequenceMACInnerCollisionFinder (HInner a) (keyInner a) encDigest (A a)) := by
  have hExt : ComputableInPolyTime (fun p : α × List Bool × List Bool =>
      extractMACInnerPairWord (HInner p.1) (keyInner p.1) p.2.1 p.2.2)
      (encProd encIn encWordPair) encWordPair := by
    let ext : α × CustomItems × CustomItems → List Bool × List Bool := fun p =>
      let r := extractSequenceCollision (HInner p.1) (keyInner p.1) p.2.1.custom .seqMAC p.2.1.items
        (keyInner p.1) p.2.2.custom .seqMAC p.2.2.items
      (encByteList r.1, encByteList r.2)
    have _ : ComputableInPolyTime ext (encProd encIn (encProd encCustomItems encCustomItems))
        encWordPair :=
      (computableInPolyTime_extractSequenceCollision hBlock hHash hDigest).comp
        (by
          have _ := hKey
          polytime : ComputableInPolyTime
            (fun p : α × CustomItems × CustomItems =>
              (p.1, ⟨keyInner p.1, p.2.1.custom, .seqMAC, p.2.1.items⟩,
                ⟨keyInner p.1, p.2.2.custom, .seqMAC, p.2.2.items⟩))
            (encProd encIn (encProd encCustomItems encCustomItems)) (encParamSeqPair encIn))
    have _ := partialDecCustomItems.computable
    change ComputableInPolyTime (fun p : α × List Bool × List Bool =>
      match partialDecCustomItems.decode p.2.1, partialDecCustomItems.decode p.2.2 with
      | some q₁, some q₂ => ext (p.1, q₁, q₂) | _, _ => ([], [])) _ _
    option_match_to_elim
    polytime
  exact isPPTOn_wordHashCollisionFinder
    (computableInPolyTime_validSequenceMACBodyWord hBlock hDigest hHash hKey)
    (computableInPolyTime_sequenceMACBodyWord hBlock hDigest hHash hKey) hExt hSample hA

end SequenceMACPolyTime

section SequenceMACSecurity

variable {OuterKey Digest : Type} [Fintype OuterKey] [Nonempty OuterKey]
  [Fintype Digest] [Nonempty Digest]
  (HInner : HashSpec) (keyInner : List Byte)
  (outerF : OuterKey → List Byte → Digest) (encDigest : Digest ↪ List Bool)

/-- **Hash-then-PRF Security Reduction for `SequenceMAC`**: bounds `sequenceMACPRFAdvantage` by
`outerPRFAdvantage` on `validOuterBodyWord HInner.blockSize HInner.digestLen` of
`sequenceMACToOuterPRFAdversary` (Hop 1) plus the `HInner`-collision probability of
`sequenceMACInnerCollisionFinder` in `underlyingCollisionGame` (Hop 2). -/
theorem prfAdvantage_sequenceMAC_le
    (hHlen : ∀ x, (HInner.hash x).length = HInner.digestLen)
    (hLb : HInner.digestLen ≤ HInner.blockSize)
    {replyCap : ℕ} (hcap : ∀ d : Digest, (encDigest d).length ≤ replyCap)
    (A : FunctionOracleComp Unit Bool) :
    sequenceMACPRFAdvantage HInner keyInner outerF encDigest A ≤
      outerPRFAdvantage HInner.blockSize HInner.digestLen outerF encDigest
        (sequenceMACToOuterPRFAdversary HInner keyInner replyCap A) +
      Game.succProbability (underlyingCollisionGame (fun _ => PMF.pure ()) (fun _ => HInner)
        (fun _ _ => sequenceMACInnerCollisionFinder HInner keyInner encDigest A) 0) := by
  refine prfAdvantage_wordHashThenPRF_le
    (fun k w => ((partialDecCustomItems.decode w).bind
      (sequenceMACOuterBody HInner keyInner)).map (outerF k))
    (fun k w => match partialDecByteList.decode w with
      | some bs =>
        if bs.length = outerBodyLen HInner.blockSize HInner.digestLen ∧
            bs.take 24 = seqMACOuterPrefix then some (outerF k bs) else none
      | none => none)
    (validSequenceMACBodyWord HInner keyInner)
    (validOuterBodyWord HInner.blockSize HInner.digestLen)
    (sequenceMACBodyWord HInner keyInner)
    (underlyingHashWord fun _ => HInner) (fun _ _ w => validBytesWord w)
    (extractMACInnerPairWord HInner keyInner) encDigest ?_ ?_ hcap ?_ A
  · intro w hv
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨_, _, hmb⟩ := Option.bind_eq_some_iff.mp hb
    have hspec := sequenceMACOuterBody_length_and_prefix hHlen hLb hmb
    simp [sequenceMACBodyWord, hb, validOuterBodyWord, hspec.1, hspec.2]
  · intro k w
    unfold validSequenceMACBodyWord sequenceMACBodyWord
    cases h : (partialDecCustomItems.decode w).bind (sequenceMACOuterBody HInner keyInner) with
    | none => simp
    | some b =>
      obtain ⟨_, _, hmb⟩ := Option.bind_eq_some_iff.mp h
      have hspec := sequenceMACOuterBody_length_and_prefix hHlen hLb hmb
      simp [hspec.1, hspec.2]
  · intro w₁ w₂ hv₁ hv₂ hwne hbe
    obtain ⟨b₁, hb₁⟩ := Option.isSome_iff_exists.mp hv₁
    obtain ⟨b₂, hb₂⟩ := Option.isSome_iff_exists.mp hv₂
    obtain ⟨q₁, hq₁, hmb₁⟩ := Option.bind_eq_some_iff.mp hb₁
    obtain ⟨q₂, hq₂, hmb₂⟩ := Option.bind_eq_some_iff.mp hb₂
    have hbeq : b₁ = b₂ :=
      encByteList.injective (by simpa [sequenceMACBodyWord, hb₁, hb₂] using hbe)
    subst hbeq
    have hqne : q₁ ≠ q₂ := fun h => hwne <| by
      rw [← (partialDecCustomItems.decode_eq_some_iff w₁ q₁).mp hq₁,
          ← (partialDecCustomItems.decode_eq_some_iff w₂ q₂).mp hq₂, h]
    obtain ⟨hpne, hpcol, _⟩ := extractSequenceMACInnerCollision_spec hHlen hLb hqne hmb₁ hmb₂
    simp only [extractMACInnerPairWord, hq₁, hq₂, isCollisionFor_eq_true_iff, validBytesWord,
      underlyingHashWord, PartialDecoder.decode_enc, Option.isSome_some, true_and]
    exact ⟨fun h => hpne (encByteList.injective h), hpcol⟩

/-- Strict oracle-PPT certificate for `sequenceMACForgerToPRFDistinguisher`, intended for
downstream asymptotic `SequenceMAC` PRF/MAC security composition (#18171). -/
theorem isOraclePPT_sequenceMACForgerToPRFDistinguisher {replyCap : ℕ}
    (hHash : ComputableInPolyTime HInner.hash encByteList encByteList)
    {forger : Forger} (hForger : IsOraclePPT encWordPair forger) :
    IsOraclePPT encBool (fun n _ =>
      sequenceMACForgerToPRFDistinguisher HInner keyInner replyCap (forger n [])) := by
  have hval : ComputableInPolyTime (fun w : List Bool => validSequenceMACBodyWord HInner keyInner w)
      encBits encBool := by
    have _ := computableInPolyTime_validSequenceMACBodyWord (encIn := encUnary)
      (HInner := fun _ : ℕ => HInner) (keyInner := fun _ : ℕ => keyInner)
      (by polytime) (by polytime) (by have _ := hHash; polytime) (by polytime)
    change ComputableInPolyTime
      (fun w : List Bool => validSequenceMACBodyWord HInner keyInner ((0 : ℕ), w).2) encBits encBool
    polytime
  exact isOraclePPT_wordMacForgerToPRFDistinguisher hval hForger

/-- **PRF-to-MAC (`EUF-CMA`) Reduction for `SequenceMAC`**: forging succeeds at most as often as
`sequenceMACForgerToPRFDistinguisher` distinguishes `SequenceMAC` plus `1 / Fintype.card Digest`. -/
theorem succProbability_sequenceMACEufCmaGame_le {replyCap : ℕ}
    (hcap : ∀ d : Digest, (encDigest d).length ≤ replyCap)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) :
    Game.succProbability (ProbComp.eval
      (sequenceMACEufCmaGame HInner keyInner outerF encDigest forger)) ≤
      sequenceMACPRFAdvantage HInner keyInner outerF encDigest
        (sequenceMACForgerToPRFDistinguisher HInner keyInner replyCap forger) +
      (1 : ℝ≥0) / (Fintype.card Digest : ℝ≥0) :=
  succProbability_wordMacEufCmaGame_le _ _ encDigest (fun k w hv => by
    unfold validSequenceMACBodyWord at hv
    cases h : (partialDecCustomItems.decode w).bind (sequenceMACOuterBody HInner keyInner) <;>
      simp_all) hcap forger

/-- **End-to-End `SequenceMAC` EUF-CMA Security from Outer-PRF + Inner-CRHF**. -/
theorem succProbability_sequenceMACEufCmaGame_le_outerPRF_add_crhf
    (hHlen : ∀ x, (HInner.hash x).length = HInner.digestLen)
    (hLb : HInner.digestLen ≤ HInner.blockSize)
    {replyCap : ℕ} (hcap : ∀ d : Digest, (encDigest d).length ≤ replyCap)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) :
    let D := sequenceMACForgerToPRFDistinguisher HInner keyInner replyCap forger
    Game.succProbability (ProbComp.eval
      (sequenceMACEufCmaGame HInner keyInner outerF encDigest forger)) ≤
      outerPRFAdvantage HInner.blockSize HInner.digestLen outerF encDigest
        (sequenceMACToOuterPRFAdversary HInner keyInner replyCap D) +
      Game.succProbability (underlyingCollisionGame (fun _ => PMF.pure ()) (fun _ => HInner)
        (fun _ _ => sequenceMACInnerCollisionFinder HInner keyInner encDigest D) 0) +
      (1 : ℝ≥0) / (Fintype.card Digest : ℝ≥0) := by
  intro D
  exact (succProbability_sequenceMACEufCmaGame_le HInner keyInner outerF encDigest hcap forger
    ).trans (add_le_add (prfAdvantage_sequenceMAC_le HInner keyInner outerF encDigest hHlen hLb hcap
      D) le_rfl)

end SequenceMACSecurity

/-! ### Concrete finite non-vacuity and negative attack witnesses (`BitString 4`) -/

private def witnessInnerHash : HashSpec := ⟨fun bs => List.replicate 4 (bs.headD 0), 64, 4⟩

private example :
    (∀ x, (witnessInnerHash.hash x).length = witnessInnerHash.digestLen) ∧
    witnessInnerHash.digestLen ≤ witnessInnerHash.blockSize ∧
    ((1 : ℝ≥0) / (Fintype.card (BitString 4) : ℝ≥0) < 1) ∧
    (∀ d : BitString 4, (List.ofFn d).length ≤ 4) ∧
    (∀ key q,
      sequenceMAC witnessInnerHash key q.custom q.items =
        (sequenceMACOuterBody witnessInnerHash key q).map fun body =>
          witnessInnerHash.hash (deriveBlock witnessInnerHash.hash 64 0xaa key ++ body)) := by
  refine ⟨fun _ => List.length_replicate, by decide, ?_, fun d => by simp,
    fun key q => sequenceMAC_eq_outerBody witnessInnerHash key q⟩
  norm_num [Fintype.card_pi]

private example :
    let q₁ : SequenceInput := ⟨[], [], .seqHash, [[0]]⟩
    let q₂ : SequenceInput := ⟨[], [], .seqHash, [[1]]⟩
    let adv : CollisionFinderFor Unit := fun _ _ => pure (encSequenceInput q₁, encSequenceInput q₂)
    let setup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let H : Unit → HashSpec := fun _ => witnessInnerHash
    Game.succProbability (sequenceCollisionGame setup H adv 0) = 1 ∧
      Game.succProbability (sequenceHashCollisionGame setup H adv 0) = 1 ∧
      Game.succProbability (sequenceHashMACCollisionGame setup H adv 0) = 1 ∧
      Game.succProbability (underlyingCollisionGame setup H
        (sequenceToUnderlyingCollisionFinder H adv) 0) = 1 ∧
      ¬ CollisionResistantForOn encUnit setup (sequenceFunctionWord H)
        (validSequenceHashWord H) := by
  intro q₁ q₂ adv setup H
  have hcol : ∀ n, isCollisionFor (sequenceFunctionWord H) (validSequenceHashWord H) n ()
      (encSequenceInput q₁) (encSequenceInput q₂) = true := fun _ => by
    rw [isCollisionFor_eq_true_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [validSequenceHashWord, validSequenceWord, sequenceFunctionWord,
        PartialDecoder.decode_enc]
      decide
    · simp only [validSequenceHashWord, validSequenceWord, sequenceFunctionWord,
        PartialDecoder.decode_enc]
      decide
    · intro h
      have h' := congrArg SequenceInput.items (encSequenceInput.injective h)
      simp [q₁, q₂] at h'
    · simp only [sequenceFunctionWord, PartialDecoder.decode_enc]
      decide
  have hprob {v : ℕ → Unit → List Bool → Bool} (hv : ∀ n w, validSequenceHashWord H n () w = true →
      v n () w = true) (n : ℕ) :
      Game.succProbability (collisionGameFor setup (sequenceFunctionWord H) v adv n) = 1 := by
    have hc : isCollisionFor (sequenceFunctionWord H) v n () (encSequenceInput q₁)
        (encSequenceInput q₂) = true := by
      have h0 := (isCollisionFor_eq_true_iff ..).mp (hcol n)
      exact (isCollisionFor_eq_true_iff ..).mpr ⟨hv n _ h0.1, hv n _ h0.2.1, h0.2.2⟩
    simp only [collisionGameFor, Game.withSetup, collisionExperiment, setup, adv,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hc, Game.succProbability,
      PMF.pure_apply_self, ENNReal.toNNReal_one]
  have hprobHash := hprob fun _ _ h => h
  have hprobUnd : Game.succProbability (underlyingCollisionGame setup H
      (sequenceToUnderlyingCollisionFinder H adv) 0) = 1 :=
    le_antisymm (Game.succProbability_le_one _) ((hprobHash 0).symm.le.trans
      (succProbability_sequenceHashCollisionGame_le setup H (fun _ _ => List.length_replicate)
        (fun _ => by decide) adv 0))
  exact ⟨hprob (fun _ _ => validSequenceWord_of_hash) 0, hprobHash 0,
    hprob (fun _ _ h => by simp [validSequenceHashMACWord, h]) 0, hprobUnd,
    not_collisionResistantForOn_of_le_succProbability one_ne_zero adv (by realize_ppt)
      fun n => (hprobHash n).symm.le⟩

private example :
    let key32 : List Byte := List.replicate 32 7
    let m₀ : List Bool := encCustomItems ⟨[], []⟩
    let out₀ : BitString 4 := fun _ => false
    let outerF : Unit → List Byte → BitString 4 := fun _ _ => out₀
    let forger₀ : FunctionOracleComp Unit (List Bool × List Bool) :=
      pure (m₀, encBitString 4 out₀)
    let dist₁ : FunctionOracleComp Unit Bool :=
      ProbOracleComp.query ((), m₀) >>= fun r => pure (decide (r = encBitString 4 out₀))
    validSequenceMACBodyWord witnessInnerHash (List.replicate 31 7) m₀ = false ∧
      Game.succProbability (ProbComp.eval
        (sequenceMACEufCmaGame witnessInnerHash key32 outerF (encBitString 4) forger₀)) = 1 ∧
      sequenceMACPRFAdvantage witnessInnerHash key32 outerF (encBitString 4) dist₁ =
        (15 : ℝ≥0) / 16 := by
  intro key32 m₀ out₀ outerF forger₀ dist₁
  have hvalid : validSequenceMACBodyWord witnessInnerHash key32 m₀ = true := by
    simp only [validSequenceMACBodyWord, m₀, PartialDecoder.decode_enc]
    decide
  have hshort : validSequenceMACBodyWord witnessInnerHash (List.replicate 31 7) m₀ = false := by
    simp only [validSequenceMACBodyWord, m₀, PartialDecoder.decode_enc]
    decide
  obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp hvalid
  have htag : ∀ k : Unit, ((partialDecCustomItems.decode m₀).bind
      (sequenceMACOuterBody witnessInnerHash key32)).map (outerF k) = some out₀ := fun _ => by
    rw [hb₀]
    rfl
  refine ⟨hshort, succProbability_wordMacEufCmaGame_const hvalid htag, ?_⟩
  rw [sequenceMACPRFAdvantage, wordPRFAdvantage_const_query hvalid htag]
  have hcard : Fintype.card (BitString 4) = 16 := by simp [Fintype.card_pi]
  rw [hcard]
  exact tsub_eq_of_eq_add (by norm_num)

private example :
    let shaShape : HashSpec := ⟨fun _ => List.replicate 32 0xab, 64, 32⟩
    let outerF : Unit → List Byte → BitString 4 := fun _ _ _ => false
    let askEmpty (w : List Bool) : FunctionOracleComp Unit Bool :=
      ProbOracleComp.query ((), w) >>= fun r => pure (decide (r = []))
    outerBodyLen 64 32 = 192 ∧
      (∃ body, sequenceMACOuterBody shaShape (List.replicate 32 7) ⟨[], [[0x01]]⟩ = some body ∧
        body.length = 192 ∧
        validOuterBodyWord 64 32 (encByteList body) = true ∧
        validOuterBodyWord 64 32 (encByteList (List.replicate 192 0)) = false ∧
        ∀ bs ∈ [[], body ++ List.replicate 65 0],
          validOuterBodyWord 64 32 (encByteList bs) = false ∧
          ProbComp.eval (outerPRFRealGame 64 32 outerF (encBitString 4)
            (askEmpty (encByteList bs))) = PMF.pure true ∧
          ProbComp.eval (outerPRFIdealGame 64 32 (encBitString 4)
            (askEmpty (encByteList bs))) = PMF.pure true) := by
  intro shaShape outerF askEmpty
  have hlen192 : outerBodyLen 64 32 = 192 := by decide
  obtain ⟨body, hb⟩ := Option.isSome_iff_exists.mp
    (show (sequenceMACOuterBody shaShape (List.replicate 32 7) ⟨[], [[0x01]]⟩).isSome = true by
      decide)
  obtain ⟨hblen, hbpre⟩ := sequenceMACOuterBody_length_and_prefix (H := shaShape)
    (fun _ => List.length_replicate) (by decide) hb
  have hblen192 : body.length = 192 := hblen.trans hlen192
  have hacc : validOuterBodyWord 64 32 (encByteList body) = true := by
    simp only [validOuterBodyWord, PartialDecoder.decode_enc, hblen192, hlen192, hbpre, and_self,
      decide_true]
  have hrejPre : validOuterBodyWord 64 32 (encByteList (List.replicate 192 0)) = false := by
    have hne : (List.replicate 192 (0 : Byte)).take 24 ≠ seqMACOuterPrefix := by
      rw [List.take_replicate]; decide
    simp only [validOuterBodyWord, PartialDecoder.decode_enc, hne, and_false, decide_false]
  have hrej {bs : List Byte} (hbad : bs.length ≠ outerBodyLen 64 32) :
      validOuterBodyWord 64 32 (encByteList bs) = false ∧
      ProbComp.eval (outerPRFRealGame 64 32 outerF (encBitString 4)
        (askEmpty (encByteList bs))) = PMF.pure true ∧
      ProbComp.eval (outerPRFIdealGame 64 32 (encBitString 4)
        (askEmpty (encByteList bs))) = PMF.pure true := by
    have hnot : ¬ (bs.length = outerBodyLen 64 32 ∧ bs.take 24 = seqMACOuterPrefix) :=
      fun h => hbad h.1
    have hvf : validOuterBodyWord 64 32 (encByteList bs) = false := by
      simp only [validOuterBodyWord, PartialDecoder.decode_enc, decide_eq_false_iff_not]; exact hnot
    refine ⟨hvf, ?_, ?_⟩
    · simp only [outerPRFRealGame, wordPRFRealGame, askEmpty, PartialDecoder.decode_enc, hnot,
        ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_run,
        OracleComp.interpret_bind, ProbOracleComp.interpret_query, OracleComp.interpret_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, decide_true, PMF.pure_bind, PMF.bind_const]
    · simp only [outerPRFIdealGame, wordPRFIdealGame, askEmpty, ProbComp.eval_map,
        ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, cachedSamplerOracle, hvf, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_bind, decide_true, PMF.pure_map]
  refine ⟨hlen192, body, hb, hblen192, hacc, hrejPre, fun bs hbs => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
  rcases hbs with rfl | rfl
  · exact hrej (by simp [hlen192])
  · exact hrej (by simp [hlen192, hblen192])

end Cslib.Crypto.Protocols.Hash.SequenceHash
