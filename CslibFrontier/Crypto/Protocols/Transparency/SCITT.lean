/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Transparency.Common
import Mathlib.Data.List.GetD

/-!
# RFC 9942 SCITT Merkle Mountain Range (MMR) Receipts & Peak-Bagging Counterexample

This module formalizes an original clean-core append-only Merkle Mountain Range (MMR) verifiable
data structure and receipt model inspired by IETF SCITT / COSE Receipts (`RFC 9942`, exact wire
format / CBOR-COSE section numbers: locator not verified), rather than a wire-format transcription
of CBOR/COSE envelopes. It defines and proves:

1. **Domain- and height-separated MMR hashing:**
   * Empty MMR: `H []`
   * Leaf (`0x00`): reuses `TLog.leafHashInput` / `TLog.leafHash` (`0x00 || x`)
   * Mountain interior node (`0x01`): `0x01 || encNatBytes height || toBytes l || toBytes r`
   * Peak-bagging interior node (`0x02`):
     `0x02 || encNatBytes height || toBytes peak || toBytes acc`
   * Peak-bagging terminal peak (`0x03`): `0x03 || encNatBytes height || toBytes peak`
2. **Append-only peak forest (`mmrMerge`, `mmrPeaksRev`, `mmrPeaks`, `mmrBagPeaks`, `mmrRoot`):**
   incremental right-to-left merging maintains strictly decreasing peak heights matching the unique
   binary decomposition of `leaves.length`, with each peak equal to the exact perfect binary
   mountain root `mmrPerfectRoot` of its contiguous `2 ^ height`-leaf slice
   (`mmrPeaks_strictlyDecreasing`, `mmrPeakSize_mmrPeaks`, `mmrPeaks_digest_eq_perfectRoot`).
3. **Inclusion and consistency receipts (`MMRInclusionReceipt`, `verifyMMRInclusion`,
   `MMRConsistencyReceipt`, `verifyMMRConsistency`):** complete receipt generation and verification
   for both single-leaf inclusion into bagged MMR roots (`verifyMMRInclusion_mmrInclusionReceipt`)
   and append-only prefix consistency between two bagged MMR roots
   (`verifyMMRConsistency_mmrConsistencyReceipt`).
4. **Defensive counterexample (`unequalHeightPeakBagging_equivocation_counterexample`):** proves
   universally for *every* hash function `H` (including injective `H`, requiring zero collisions)
   that bagging MMR peaks with untagged internal hashing (`unsafeBagPeaks`, omitting height and
   bagging domain separation) lets an adversary exhibit two distinct strictly-decreasing-height peak
   forests (`size = 4` with heights `[2]` vs `size = 3` with unequal heights `[1, 0]`) sharing the
   exact same bagged root `R` and passing untagged inclusion verification for leaf `0` under both
   sizes. Contrasted with `mmrBagPeaks_injective_of_hash_injective`, proving that the domain- and
   height-separated `mmrBagPeaks` completely eliminates this equivocation class.
5. **Explicit deterministic collision extractors (`extractMMRBagCollision`,
   `extractMMRAscentCollision`, `extractMMRPerfectLeafCollision`, `extractMMRInclusionCollision`,
   `extractMMRConsistencyCollision`):** every forged SCITT MMR inclusion receipt or equivocating
   MMR consistency receipt explicitly yields an `H`-collision `(u, v)` (`u ≠ v ∧ H u = H v`).
   Probabilistic security games and certified strict-PPT CRHF reductions live in
   `CslibFrontier.Crypto.Protocols.Transparency.SCITTSecurity`.

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.MMRPeak`,
  `Cslib.Crypto.Protocols.Transparency.MMRInclusionReceipt`,
  `Cslib.Crypto.Protocols.Transparency.MMRPeakAscent`,
  `Cslib.Crypto.Protocols.Transparency.MMRConsistencyReceipt`: SCITT MMR peak and receipt records.
* `Cslib.Crypto.Protocols.Transparency.mmrNodeInput`,
  `Cslib.Crypto.Protocols.Transparency.mmrNodeHash`,
  `Cslib.Crypto.Protocols.Transparency.mmrBagNodeInput`,
  `Cslib.Crypto.Protocols.Transparency.mmrBagNodeHash`,
  `Cslib.Crypto.Protocols.Transparency.mmrBagTailInput`,
  `Cslib.Crypto.Protocols.Transparency.mmrBagTailHash`: domain- and height-separated MMR hashing.
* `Cslib.Crypto.Protocols.Transparency.mmrPerfectRoot`,
  `Cslib.Crypto.Protocols.Transparency.mmrFoldAscent`,
  `Cslib.Crypto.Protocols.Transparency.mmrPerfectSubtreePath`: perfect-mountain roots, general
  ascent folding, and subtree path generation.
* `Cslib.Crypto.Protocols.Transparency.mmrMerge`, `Cslib.Crypto.Protocols.Transparency.mmrPeaks`,
  `Cslib.Crypto.Protocols.Transparency.mmrBagPeaks`, `Cslib.Crypto.Protocols.Transparency.mmrRoot`:
  append-only peak forest and height-tagged peak-bagged MMR root.
* `Cslib.Crypto.Protocols.Transparency.mmrInclusionReceipt`,
  `Cslib.Crypto.Protocols.Transparency.verifyMMRInclusion`,
  `Cslib.Crypto.Protocols.Transparency.mmrConsistencyReceipt`,
  `Cslib.Crypto.Protocols.Transparency.verifyMMRConsistency`: inclusion and consistency receipt
  generators and verifiers.
* `Cslib.Crypto.Protocols.Transparency.unsafeBagPeaks`,
  `Cslib.Crypto.Protocols.Transparency.unsafeVerifyMMRInclusion`: naive untagged MMR peak bagger
  and verifier for the defensive counterexample.
* `Cslib.Crypto.Protocols.Transparency.extractMMRBagCollision`,
  `Cslib.Crypto.Protocols.Transparency.extractMMRAscentCollision`,
  `Cslib.Crypto.Protocols.Transparency.extractMMRPerfectLeafCollision`,
  `Cslib.Crypto.Protocols.Transparency.extractMMRInclusionCollision`,
  `Cslib.Crypto.Protocols.Transparency.extractMMRConsistencyCollision`: explicit deterministic
  collision extractors.

## Main results

* `Cslib.Crypto.Protocols.Transparency.mmrPeaks_strictlyDecreasing`,
  `Cslib.Crypto.Protocols.Transparency.mmrPeakSize_mmrPeaks`,
  `Cslib.Crypto.Protocols.Transparency.mmrPeaks_digest_eq_perfectRoot`: exact structural invariants
  of incremental MMR peak forests.
* `Cslib.Crypto.Protocols.Transparency.verifyMMRInclusion_mmrInclusionReceipt`,
  `Cslib.Crypto.Protocols.Transparency.verifyMMRConsistency_mmrConsistencyReceipt`: completeness of
  SCITT MMR inclusion and consistency receipts.
* `Cslib.Crypto.Protocols.Transparency.unequalHeightPeakBagging_equivocation_counterexample`,
  `Cslib.Crypto.Protocols.Transparency.mmrBagPeaks_injective_of_hash_injective`: defensive
  unequal-height peak-bagging trap counterexample and positive injectivity under domain/height
  separation.
* `Cslib.Crypto.Protocols.Transparency.extractMMRBagCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.extractMMRInclusionCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.extractMMRConsistencyCollision_spec`: deterministic
  collision-extraction soundness for peak bagging, inclusion receipts, and consistency receipts.

## References

* H. Birkholz, A. Delignat-Lavaud, C. Fournet, A. Deshpande, S. Lasker, *An Architecture for
  Trustworthy and Transparent Digital Supply Chains* / *COSE Receipts* (IETF SCITT / RFC 9942,
  locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto.Protocols.TLog

/-! ### MMR peak records and domain/height-separated hashing -/

/-- A single perfect-binary-mountain peak in a Merkle Mountain Range: its height `height` (covering
`2 ^ height` leaves) and root digest `digest`. -/
@[ext]
structure MMRPeak (D : Type) where
  /-- Mountain height (`0` for a single leaf, `h` for `2 ^ h` leaves). -/
  height : ℕ
  /-- Root digest of the height-`height` perfect binary mountain. -/
  digest : D
  deriving DecidableEq, Repr, Inhabited

/-- Domain- and height-separated MMR mountain interior node preimage:
`0x01 || encNatBytes height || toBytes l || toBytes r`. -/
@[expose] def mmrNodeInput {D : Type} (toBytes : D → List UInt8) (height : ℕ) (l r : D) :
    List UInt8 :=
  0x01 :: (encNatBytes height ++ toBytes l ++ toBytes r)

/-- Domain- and height-separated MMR mountain interior node hash. -/
@[expose] def mmrNodeHash {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (height : ℕ) (l r : D) : D :=
  H (mmrNodeInput toBytes height l r)

/-- Domain- and height-separated MMR peak-bagging interior node preimage:
`0x02 || encNatBytes height || toBytes peak || toBytes acc`. -/
@[expose] def mmrBagNodeInput {D : Type} (toBytes : D → List UInt8) (height : ℕ)
    (peak acc : D) : List UInt8 :=
  0x02 :: (encNatBytes height ++ toBytes peak ++ toBytes acc)

/-- Domain- and height-separated MMR peak-bagging interior node hash. -/
@[expose] def mmrBagNodeHash {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (height : ℕ) (peak acc : D) : D :=
  H (mmrBagNodeInput toBytes height peak acc)

/-- Domain- and height-separated MMR terminal-peak commitment preimage:
`0x03 || encNatBytes height || toBytes peak`. -/
@[expose] def mmrBagTailInput {D : Type} (toBytes : D → List UInt8) (height : ℕ)
    (peak : D) : List UInt8 :=
  0x03 :: (encNatBytes height ++ toBytes peak)

/-- Domain- and height-separated MMR terminal-peak commitment hash. -/
@[expose] def mmrBagTailHash {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (height : ℕ) (peak : D) : D :=
  H (mmrBagTailInput toBytes height peak)

/-- Injectivity of `mmrNodeInput` under `DigestPairInjective`. -/
theorem mmrNodeInput_inj {D : Type} {H : List UInt8 → D} {toBytes : D → List UInt8}
    (hpair : DigestPairInjective H toBytes) {h₁ h₂ : ℕ} {l₁ r₁ l₂ r₂ : D}
    (hmatch :
      (∃ x, (toBytes l₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes l₂).length = (toBytes (H y)).length) ∨
      (∃ x, (toBytes r₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes r₂).length = (toBytes (H y)).length))
    (heq : mmrNodeInput toBytes h₁ l₁ r₁ = mmrNodeInput toBytes h₂ l₂ r₂) :
    h₁ = h₂ ∧ l₁ = l₂ ∧ r₁ = r₂ := by
  have htail := List.tail_eq_of_cons_eq heq
  rw [List.append_assoc, List.append_assoc] at htail
  obtain ⟨hh, hlr⟩ := encNatBytes_prefix_inj htail
  obtain ⟨hl, hr⟩ := hpair hmatch hlr
  exact ⟨hh, hl, hr⟩

/-- Injectivity of `mmrBagNodeInput` under `DigestPairInjective`. -/
theorem mmrBagNodeInput_inj {D : Type} {H : List UInt8 → D} {toBytes : D → List UInt8}
    (hpair : DigestPairInjective H toBytes) {h₁ h₂ : ℕ} {p₁ a₁ p₂ a₂ : D}
    (hmatch :
      (∃ x, (toBytes p₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes p₂).length = (toBytes (H y)).length) ∨
      (∃ x, (toBytes a₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes a₂).length = (toBytes (H y)).length))
    (heq : mmrBagNodeInput toBytes h₁ p₁ a₁ = mmrBagNodeInput toBytes h₂ p₂ a₂) :
    h₁ = h₂ ∧ p₁ = p₂ ∧ a₁ = a₂ := by
  have htail := List.tail_eq_of_cons_eq heq
  rw [List.append_assoc, List.append_assoc] at htail
  obtain ⟨hh, hpa⟩ := encNatBytes_prefix_inj htail
  obtain ⟨hp, ha⟩ := hpair hmatch hpa
  exact ⟨hh, hp, ha⟩

/-- Injectivity of `mmrBagTailInput` whenever `toBytes` is injective. -/
theorem mmrBagTailInput_inj {D : Type} {toBytes : D → List UInt8}
    (hinj : Function.Injective toBytes) {h₁ h₂ : ℕ} {p₁ p₂ : D}
    (heq : mmrBagTailInput toBytes h₁ p₁ = mmrBagTailInput toBytes h₂ p₂) :
    h₁ = h₂ ∧ p₁ = p₂ := by
  obtain ⟨hh, hp⟩ := encNatBytes_prefix_inj (List.tail_eq_of_cons_eq heq)
  exact ⟨hh, hinj hp⟩

/-! ### Perfect binary mountains, ascent folding, and subtree paths -/

/-- Exact root digest of a height-`h` perfect binary mountain over `xs` (intended
`xs.length = 2 ^ h`). -/
@[expose] def mmrPerfectRoot {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → List (List UInt8) → D
  | 0, xs => leafHash H (xs.getD 0 [])
  | h + 1, xs =>
    mmrNodeHash H toBytes (h + 1)
      (mmrPerfectRoot H toBytes h (xs.take (2 ^ h)))
      (mmrPerfectRoot H toBytes h (xs.drop (2 ^ h)))

/-- Height-`0` perfect mountain over a singleton `[x]` hashes to `leafHash H x`. -/
@[simp, scoped grind =]
theorem mmrPerfectRoot_zero_singleton {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (x : List UInt8) : mmrPerfectRoot H toBytes 0 [x] = leafHash H x := rfl

/-- Splitting a concatenated `2 ^ h + 2 ^ h` leaf list into left and right perfect mountains. -/
theorem mmrPerfectRoot_append {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {h : ℕ} {xs ys : List (List UInt8)} (hx : xs.length = 2 ^ h) :
    mmrPerfectRoot H toBytes (h + 1) (xs ++ ys) =
      mmrNodeHash H toBytes (h + 1)
        (mmrPerfectRoot H toBytes h xs) (mmrPerfectRoot H toBytes h ys) := by
  simp only [mmrPerfectRoot, ← hx, List.take_left, List.drop_left]

/-- Every `mmrPerfectRoot` is an `H`-output. -/
theorem mmrPerfectRoot_is_hash {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (h : ℕ) (xs : List (List UInt8)) : ∃ w, mmrPerfectRoot H toBytes h xs = H w := by
  cases h with
  | zero => exact ⟨leafHashInput (xs.getD 0 []), rfl⟩
  | succ h => exact ⟨mmrNodeInput toBytes (h + 1) _ _, rfl⟩

/-- Fold a starting digest `cur` at height `startH` and subtree index `idx` upward through sibling
digests `path`, incrementing the domain-separated height tag at every step. -/
@[expose] def mmrFoldAscent {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → ℕ → D → List D → D
  | _, _, cur, [] => cur
  | h, idx, cur, sib :: rest =>
    let next :=
      if idx % 2 = 0 then mmrNodeHash H toBytes (h + 1) cur sib
      else mmrNodeHash H toBytes (h + 1) sib cur
    mmrFoldAscent H toBytes (h + 1) (idx / 2) next rest

/-- Folding an empty ascent path returns the starting digest unchanged. -/
@[simp, scoped grind =]
theorem mmrFoldAscent_nil {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (h idx : ℕ) (cur : D) : mmrFoldAscent H toBytes h idx cur [] = cur := rfl

/-- Appending a top sibling digest to an ascent path performs one final height-tagged merge at
`h + path.length + 1`. -/
theorem mmrFoldAscent_append_singleton {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (h idx : ℕ) (cur : D) (path : List D) (sib : D) :
    mmrFoldAscent H toBytes h idx cur (path ++ [sib]) =
      if (idx / 2 ^ path.length) % 2 = 0 then
        mmrNodeHash H toBytes (h + path.length + 1) (mmrFoldAscent H toBytes h idx cur path) sib
      else
        mmrNodeHash H toBytes (h + path.length + 1) sib
          (mmrFoldAscent H toBytes h idx cur path) := by
  induction path generalizing h idx cur with
  | nil => simp [mmrFoldAscent]
  | cons s rest ih =>
    simp only [List.cons_append, mmrFoldAscent, List.length_cons]
    rw [ih (h + 1) (idx / 2)]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show h + 1 + rest.length + 1 =
      h + (rest.length + 1) + 1 by omega]

/-- Canonical sibling path from the `subIdx`-th height-`targetH` subtree inside a height-`peakH`
perfect binary mountain `xs` (`targetH ≤ peakH`, `xs.length = 2 ^ peakH`) up to the peak. -/
@[expose] def mmrPerfectSubtreePath {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → ℕ → ℕ → List (List UInt8) → List D
  | 0, _, _, _ => []
  | peakH + 1, targetH, subIdx, xs =>
    if peakH + 1 ≤ targetH then []
    else
      let half := 2 ^ (peakH - targetH)
      if subIdx < half then
        mmrPerfectSubtreePath H toBytes peakH targetH subIdx (xs.take (2 ^ peakH)) ++
          [mmrPerfectRoot H toBytes peakH (xs.drop (2 ^ peakH))]
      else
        mmrPerfectSubtreePath H toBytes peakH targetH (subIdx - half) (xs.drop (2 ^ peakH)) ++
          [mmrPerfectRoot H toBytes peakH (xs.take (2 ^ peakH))]

/-- Exact length of `mmrPerfectSubtreePath`: `peakH - targetH`. -/
@[simp, scoped grind =]
theorem length_mmrPerfectSubtreePath {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (peakH targetH subIdx : ℕ) (xs : List (List UInt8)) :
    (mmrPerfectSubtreePath H toBytes peakH targetH subIdx xs).length = peakH - targetH := by
  induction peakH generalizing subIdx xs with
  | zero => simp [mmrPerfectSubtreePath]
  | succ peakH ih =>
    unfold mmrPerfectSubtreePath
    by_cases hle : peakH + 1 ≤ targetH
    · rw [ite_eq_left hle]
      simp only [List.length_nil]
      omega
    · rw [ite_eq_right hle]
      dsimp only
      split_ifs <;> simp only [List.length_append, List.length_singleton, ih] <;> omega

private theorem mmrFoldAscent_mod_eq {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (k h0 a b : ℕ) (c : D) (ps : List D),
      ps.length = k → a % 2 ^ k = b % 2 ^ k →
      mmrFoldAscent H toBytes h0 a c ps = mmrFoldAscent H toBytes h0 b c ps
  | 0, _, _, _, _, [], _, _ => rfl
  | 0, _, _, _, _, _ :: _, hps, _ => by simp at hps
  | _ + 1, _, _, _, _, [], hps, _ => by simp at hps
  | k + 1, h0, a, b, c, s :: rest, hps, hmod => by
    simp only [mmrFoldAscent]
    have hbit : a % 2 = b % 2 := by
      have h1 := congrArg (· % 2) hmod
      rw [Nat.pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at h1
      exact h1
    have hdiv_mod : (a / 2) % 2 ^ k = (b / 2) % 2 ^ k := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
        Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ, hmod]
    rw [hbit]
    exact mmrFoldAscent_mod_eq H toBytes k (h0 + 1) (a / 2) (b / 2) _ rest (by simpa using hps)
      hdiv_mod

/-- **Completeness of `mmrPerfectSubtreePath`**: folding the `subIdx`-th height-`targetH` subtree
root along `mmrPerfectSubtreePath` recovers `mmrPerfectRoot H toBytes peakH xs`. -/
theorem mmrFoldAscent_mmrPerfectSubtreePath {D : Type} (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (peakH targetH subIdx : ℕ) (xs : List (List UInt8)),
      targetH ≤ peakH → subIdx < 2 ^ (peakH - targetH) → xs.length = 2 ^ peakH →
      mmrFoldAscent H toBytes targetH subIdx
        (mmrPerfectRoot H toBytes targetH ((xs.drop (subIdx * 2 ^ targetH)).take (2 ^ targetH)))
        (mmrPerfectSubtreePath H toBytes peakH targetH subIdx xs) =
        mmrPerfectRoot H toBytes peakH xs
  | 0, targetH, subIdx, xs, hle, hsub, hlen => by
    obtain rfl : targetH = 0 := by omega
    obtain rfl : subIdx = 0 := by simpa using hsub
    simp [mmrPerfectSubtreePath, List.take_of_length_le (by omega : xs.length ≤ 1)]
  | peakH + 1, targetH, subIdx, xs, hle, hsub, hlen => by
    by_cases heq : peakH + 1 = targetH
    · subst heq
      obtain rfl : subIdx = 0 := by simpa using hsub
      simp [mmrPerfectSubtreePath, List.take_of_length_le hlen.le]
    · have hlt : targetH ≤ peakH := by omega
      have hnot : ¬ peakH + 1 ≤ targetH := by omega
      have hhalf_mul : 2 ^ (peakH - targetH) * 2 ^ targetH = 2 ^ peakH := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hlt]
      have hsub_exp : peakH + 1 - targetH = (peakH - targetH) + 1 := by omega
      have hsub2 : subIdx < 2 * 2 ^ (peakH - targetH) := by
        rw [hsub_exp, Nat.pow_succ'] at hsub
        exact hsub
      unfold mmrPerfectSubtreePath
      rw [ite_eq_right hnot]
      dsimp only
      by_cases hside : subIdx < 2 ^ (peakH - targetH)
      · rw [ite_eq_left hside, mmrFoldAscent_append_singleton, length_mmrPerfectSubtreePath]
        have hdiv0 : subIdx / 2 ^ (peakH - targetH) = 0 := Nat.div_eq_of_lt hside
        have hslice : ((xs.take (2 ^ peakH)).drop (subIdx * 2 ^ targetH)).take (2 ^ targetH) =
            (xs.drop (subIdx * 2 ^ targetH)).take (2 ^ targetH) := by
          rw [List.drop_take, List.take_take]
          have hbound : subIdx * 2 ^ targetH + 2 ^ targetH ≤ 2 ^ peakH := by
            have := Nat.mul_le_mul_right (2 ^ targetH)
              (show subIdx + 1 ≤ 2 ^ (peakH - targetH) by omega)
            rw [Nat.add_mul, Nat.one_mul, hhalf_mul] at this
            exact this
          rw [Nat.min_eq_left (by omega)]
        have htakeLen : (xs.take (2 ^ peakH)).length = 2 ^ peakH := by
          rw [List.length_take, hlen, Nat.min_eq_left (Nat.pow_le_pow_right Nat.two_pos (by omega))]
        rw [hdiv0, Nat.zero_mod, ite_eq_left rfl,
          show targetH + (peakH - targetH) + 1 = peakH + 1 by omega, ← hslice,
          mmrFoldAscent_mmrPerfectSubtreePath H toBytes peakH targetH subIdx (xs.take (2 ^ peakH))
            hlt hside htakeLen]
        rfl
      · rw [ite_eq_right hside, mmrFoldAscent_append_singleton, length_mmrPerfectSubtreePath]
        have hdiv1 : subIdx / 2 ^ (peakH - targetH) = 1 := by
          have hpos := Nat.two_pow_pos (peakH - targetH)
          exact le_antisymm
            (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega)))
            ((Nat.le_div_iff_mul_le hpos).mpr (by omega))
        have hslice : ((xs.drop (2 ^ peakH)).drop
              ((subIdx - 2 ^ (peakH - targetH)) * 2 ^ targetH)).take (2 ^ targetH) =
            (xs.drop (subIdx * 2 ^ targetH)).take (2 ^ targetH) := by
          rw [List.drop_drop, ← hhalf_mul, ← Nat.add_mul,
            Nat.add_sub_of_le (by omega : 2 ^ (peakH - targetH) ≤ subIdx)]
        have hdropLen : (xs.drop (2 ^ peakH)).length = 2 ^ peakH := by
          rw [List.length_drop, hlen, Nat.pow_succ']
          omega
        rw [hdiv1, ite_eq_right (by decide : ¬ (1 : ℕ) % 2 = 0),
          show targetH + (peakH - targetH) + 1 = peakH + 1 by omega, ← hslice]
        have hrec := mmrFoldAscent_mmrPerfectSubtreePath H toBytes peakH targetH
          (subIdx - 2 ^ (peakH - targetH)) (xs.drop (2 ^ peakH)) hlt (by omega) hdropLen
        have hfold_eq : mmrFoldAscent H toBytes targetH subIdx
            (mmrPerfectRoot H toBytes targetH
              (((xs.drop (2 ^ peakH)).drop ((subIdx - 2 ^ (peakH - targetH)) * 2 ^ targetH)).take
                (2 ^ targetH)))
            (mmrPerfectSubtreePath H toBytes peakH targetH (subIdx - 2 ^ (peakH - targetH))
              (xs.drop (2 ^ peakH))) =
          mmrFoldAscent H toBytes targetH (subIdx - 2 ^ (peakH - targetH))
            (mmrPerfectRoot H toBytes targetH
              (((xs.drop (2 ^ peakH)).drop ((subIdx - 2 ^ (peakH - targetH)) * 2 ^ targetH)).take
                (2 ^ targetH)))
            (mmrPerfectSubtreePath H toBytes peakH targetH (subIdx - 2 ^ (peakH - targetH))
              (xs.drop (2 ^ peakH))) := by
          refine mmrFoldAscent_mod_eq H toBytes (peakH - targetH) targetH subIdx
            (subIdx - 2 ^ (peakH - targetH)) _ _ (length_mmrPerfectSubtreePath ..) ?_
          conv_lhs =>
            rw [show subIdx = (subIdx - 2 ^ (peakH - targetH)) + 2 ^ (peakH - targetH) by omega]
          exact Nat.add_mod_right _ _
        rw [hfold_eq, hrec]
        rfl

/-! ### Append-only MMR peak forest and height-tagged peak bagging -/

/-- Total leaf count covered by a peak list: `∑ p ∈ peaks, 2 ^ p.height`. -/
@[expose] def mmrPeakSize {D : Type} (peaks : List (MMRPeak D)) : ℕ :=
  peaks.foldl (fun acc p => acc + 2 ^ p.height) 0

/-- Empty peak list covers `0` leaves. -/
@[simp, scoped grind =]
theorem mmrPeakSize_nil {D : Type} : mmrPeakSize ([] : List (MMRPeak D)) = 0 := rfl

private theorem foldl_add_pow_shift {D : Type} (peaks : List (MMRPeak D)) (a : ℕ) :
    peaks.foldl (fun acc p => acc + 2 ^ p.height) a = a + mmrPeakSize peaks := by
  induction peaks generalizing a with
  | nil => simp [mmrPeakSize]
  | cons p rest ih =>
    simp only [mmrPeakSize, List.foldl_cons, Nat.zero_add]
    rw [ih (a + 2 ^ p.height), ih (2 ^ p.height)]
    omega

/-- Cons equation for `mmrPeakSize`. -/
@[simp, scoped grind =]
theorem mmrPeakSize_cons {D : Type} (p : MMRPeak D) (rest : List (MMRPeak D)) :
    mmrPeakSize (p :: rest) = 2 ^ p.height + mmrPeakSize rest := by
  simpa [mmrPeakSize] using foldl_add_pow_shift rest (2 ^ p.height)

/-- Append equation for `mmrPeakSize`. -/
@[simp, scoped grind =]
theorem mmrPeakSize_append {D : Type} (a b : List (MMRPeak D)) :
    mmrPeakSize (a ++ b) = mmrPeakSize a + mmrPeakSize b := by
  induction a with
  | nil => simp
  | cons p rest ih => simp [ih, Nat.add_assoc]

/-- Leaf starting offset of peak `idx` in a peak list: `mmrPeakSize (peaks.take idx)`. -/
@[expose] def mmrPeakOffset {D : Type} (peaks : List (MMRPeak D)) (idx : ℕ) : ℕ :=
  mmrPeakSize (peaks.take idx)

private theorem mmrPeakOffset_add_pow_le {D : Type} (peaks : List (MMRPeak D)) {j : ℕ}
    (hj : j < peaks.length) :
    mmrPeakOffset peaks j + 2 ^ peaks[j].height ≤ mmrPeakSize peaks := by
  have hsp : peaks = peaks.take j ++ peaks[j] :: peaks.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  conv_rhs => rw [hsp, mmrPeakSize_append, mmrPeakSize_cons]
  simp only [mmrPeakOffset]
  omega

/-- Check that peak heights in a left-to-right peak list are strictly decreasing. -/
@[expose] def strictlyDecreasingHeights {D : Type} : List (MMRPeak D) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => decide (q.height < p.height) && strictlyDecreasingHeights (q :: rest)

/-- `strictlyDecreasingHeights` on empty and singleton lists is `true`. -/
@[simp, scoped grind =]
theorem strictlyDecreasingHeights_nil {D : Type} :
    strictlyDecreasingHeights ([] : List (MMRPeak D)) = true := rfl

/-- `strictlyDecreasingHeights` on a singleton peak list is `true`. -/
@[simp, scoped grind =]
theorem strictlyDecreasingHeights_singleton {D : Type} (p : MMRPeak D) :
    strictlyDecreasingHeights [p] = true := rfl

private theorem strictlyDecreasingHeights_mem_le {D : Type} :
    ∀ (u : MMRPeak D) (l : List (MMRPeak D)),
      strictlyDecreasingHeights (u :: l) = true → ∀ x ∈ u :: l, x.height ≤ u.height
  | _, [], _, x, hx => by simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
  | u, v :: l, hv, x, hx => by
    simp only [strictlyDecreasingHeights, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact (strictlyDecreasingHeights_mem_le v l hv.2 x hx').trans hv.1.le

private theorem strictlyDecreasingHeights_tail {D : Type} {a : MMRPeak D}
    {tl : List (MMRPeak D)} (h : strictlyDecreasingHeights (a :: tl) = true) :
    strictlyDecreasingHeights tl = true ∧ ∀ x ∈ tl, x.height < a.height := by
  cases tl with
  | nil => exact ⟨rfl, by simp⟩
  | cons b tl' =>
    simp only [strictlyDecreasingHeights, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.2, fun x hx => lt_of_le_of_lt (strictlyDecreasingHeights_mem_le b tl' h.2 x hx) h.1⟩

private theorem strictlyDecreasingHeights_append_left {D : Type} :
    ∀ (a b : List (MMRPeak D)),
      strictlyDecreasingHeights (a ++ b) = true → strictlyDecreasingHeights a = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: y :: tl, b, h => by
    simp only [List.cons_append, strictlyDecreasingHeights, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, strictlyDecreasingHeights_append_left (y :: tl) b h.2⟩

private theorem strictlyDecreasingHeights_lt_last {D : Type} :
    ∀ (a : List (MMRPeak D)) (t : MMRPeak D),
      strictlyDecreasingHeights (a ++ [t]) = true → ∀ q ∈ a, t.height < q.height
  | [], _, _, _, h => by simp at h
  | [x], t, h, q, hq => by
    simp only [List.singleton_append, strictlyDecreasingHeights, Bool.and_eq_true,
      decide_eq_true_eq, and_true] at h
    simp only [List.mem_singleton] at hq
    subst hq
    exact h
  | x :: y :: tl, t, h, q, hq => by
    simp only [List.cons_append, strictlyDecreasingHeights, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact lt_trans (strictlyDecreasingHeights_lt_last (y :: tl) t h.2 y (by simp)) h.1
    · exact strictlyDecreasingHeights_lt_last (y :: tl) t h.2 q hq'

private theorem strictlyDecreasingHeights_drop {D : Type} :
    ∀ (l : List (MMRPeak D)) (k : ℕ),
      strictlyDecreasingHeights l = true → strictlyDecreasingHeights (l.drop k) = true
  | l, 0, h => h
  | [], _ + 1, _ => rfl
  | [_], _ + 1, _ => by simp
  | _ :: b :: tl, k + 1, h => by
    simp only [strictlyDecreasingHeights, Bool.and_eq_true] at h
    simpa using strictlyDecreasingHeights_drop (b :: tl) k h.2

/-- Upper bound on the leaf count of a strictly-decreasing peak list whose head height is at most
`h`: `mmrPeakSize peaks < 2 ^ (h + 1)`. -/
theorem mmrPeakSize_lt_of_strictlyDecreasing {D : Type} :
    ∀ (peaks : List (MMRPeak D)) (h : ℕ),
      strictlyDecreasingHeights peaks = true →
      (∀ p ∈ peaks, p.height ≤ h) →
      mmrPeakSize peaks < 2 ^ (h + 1)
  | [], h, _, _ => Nat.two_pow_pos (h + 1)
  | [p], h, _, hle => by
    have hp : p.height ≤ h := hle p (by simp)
    have h1 : 2 ^ p.height ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos hp
    simp only [mmrPeakSize_cons, mmrPeakSize_nil, Nat.add_zero]
    rw [Nat.pow_succ']
    have := Nat.two_pow_pos h
    omega
  | p :: q :: rest, h, hdec, hle => by
    simp only [strictlyDecreasingHeights, Bool.and_eq_true, decide_eq_true_eq] at hdec
    have hp : p.height ≤ h := hle p (by simp)
    have htail_le : ∀ r ∈ q :: rest, r.height ≤ q.height :=
      strictlyDecreasingHeights_mem_le q rest hdec.2
    have htail_lt := mmrPeakSize_lt_of_strictlyDecreasing (q :: rest) q.height hdec.2 htail_le
    have hq_pow : 2 ^ (q.height + 1) ≤ 2 ^ p.height :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    have hp_pow : 2 ^ p.height ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos hp
    have hcons : mmrPeakSize (p :: q :: rest) = 2 ^ p.height + mmrPeakSize (q :: rest) :=
      mmrPeakSize_cons p (q :: rest)
    rw [hcons, Nat.pow_succ']
    omega

/-- **Uniqueness of binary mountain heights**: two strictly-decreasing peak forests covering the
same total leaf count have identical height sequences. -/
theorem heights_eq_of_strictlyDecreasing_size {D : Type} :
    ∀ {p₁ p₂ : List (MMRPeak D)},
      strictlyDecreasingHeights p₁ = true → strictlyDecreasingHeights p₂ = true →
      mmrPeakSize p₁ = mmrPeakSize p₂ →
      p₁.map MMRPeak.height = p₂.map MMRPeak.height
  | [], [], _, _, _ => rfl
  | [], q :: _, _, _, hsz => by
    simp only [mmrPeakSize_nil, mmrPeakSize_cons] at hsz
    have := Nat.two_pow_pos q.height
    omega
  | p :: _, [], _, _, hsz => by
    simp only [mmrPeakSize_nil, mmrPeakSize_cons] at hsz
    have := Nat.two_pow_pos p.height
    omega
  | p :: r₁, q :: r₂, hd₁, hd₂, hsz => by
    obtain ⟨hr₁, hlt₁⟩ := strictlyDecreasingHeights_tail hd₁
    obtain ⟨hr₂, hlt₂⟩ := strictlyDecreasingHeights_tail hd₂
    have heq_h : p.height = q.height := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbound := mmrPeakSize_lt_of_strictlyDecreasing (p :: r₁) p.height hd₁
          (strictlyDecreasingHeights_mem_le p r₁ hd₁)
        have hpow : 2 ^ (p.height + 1) ≤ 2 ^ q.height :=
          Nat.pow_le_pow_right Nat.two_pos (by omega)
        have hsz' : mmrPeakSize (p :: r₁) = 2 ^ q.height + mmrPeakSize r₂ := by
          simpa only [mmrPeakSize_cons] using hsz
        omega
      · have hbound := mmrPeakSize_lt_of_strictlyDecreasing (q :: r₂) q.height hd₂
          (strictlyDecreasingHeights_mem_le q r₂ hd₂)
        have hpow : 2 ^ (q.height + 1) ≤ 2 ^ p.height :=
          Nat.pow_le_pow_right Nat.two_pos (by omega)
        have hsz' : 2 ^ p.height + mmrPeakSize r₁ = mmrPeakSize (q :: r₂) := by
          simpa only [mmrPeakSize_cons] using hsz
        omega
    rw [List.map_cons, List.map_cons, heq_h]
    congr 1
    simp only [mmrPeakSize_cons, heq_h, Nat.add_left_cancel_iff] at hsz
    exact heights_eq_of_strictlyDecreasing_size hr₁ hr₂ hsz

/-- Incremental right-to-left peak merge on a reversed peak stack (head = rightmost/shortest peak):
while the top peak has the same height as `p`, pop and merge via `mmrNodeHash` at `height + 1`. -/
@[expose] def mmrMerge {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    List (MMRPeak D) → MMRPeak D → List (MMRPeak D)
  | [], p => [p]
  | top :: rest, p =>
    if top.height = p.height then
      mmrMerge H toBytes rest
        ⟨p.height + 1, mmrNodeHash H toBytes (p.height + 1) top.digest p.digest⟩
    else
      p :: top :: rest

/-- Reversed MMR peak stack built incrementally by appending leaves left-to-right. -/
@[expose] def mmrPeaksRev {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) : List (MMRPeak D) :=
  leaves.foldl (fun acc x => mmrMerge H toBytes acc ⟨0, leafHash H x⟩) []

/-- Left-to-right MMR peak forest (tallest/oldest peak first, shortest/newest peak last). -/
@[expose] def mmrPeaks {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) : List (MMRPeak D) :=
  (mmrPeaksRev H toBytes leaves).reverse

/-- Height- and domain-separated right-to-left MMR peak bagging:
`[] ↦ H []`, `[p] ↦ H(0x03 || encNatBytes p.height || toBytes p.digest)`, and
`p :: q :: rest ↦ H(0x02 || encNatBytes p.height || toBytes p.digest || toBytes (bag (q :: rest)))`
for multi-peak forests. -/
@[expose] def mmrBagPeaks {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    List (MMRPeak D) → D
  | [] => H []
  | [p] => mmrBagTailHash H toBytes p.height p.digest
  | p :: q :: rest =>
    mmrBagNodeHash H toBytes p.height p.digest (mmrBagPeaks H toBytes (q :: rest))

/-- Top-level byte preimage hashed by `mmrBagPeaks`. -/
@[expose] def mmrBagInput {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    List (MMRPeak D) → List UInt8
  | [] => []
  | [p] => mmrBagTailInput toBytes p.height p.digest
  | p :: q :: rest => mmrBagNodeInput toBytes p.height p.digest (mmrBagPeaks H toBytes (q :: rest))

/-- Hashing `mmrBagInput` recovers `mmrBagPeaks`. -/
theorem hash_mmrBagInput {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (peaks : List (MMRPeak D)) : H (mmrBagInput H toBytes peaks) = mmrBagPeaks H toBytes peaks := by
  match peaks with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- Bagged SCITT MMR root commitment over `leaves`. -/
@[expose] def mmrRoot {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) : D :=
  mmrBagPeaks H toBytes (mmrPeaks H toBytes leaves)

/-- Structural invariant characterizing an exact MMR peak forest over `leaves`: strictly decreasing
heights, total size `leaves.length`, and every peak equals `mmrPerfectRoot` of its leaf slice. -/
private def PeaksMatch {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (peaks : List (MMRPeak D)) (leaves : List (List UInt8)) : Prop :=
  strictlyDecreasingHeights peaks = true ∧
  mmrPeakSize peaks = leaves.length ∧
  ∀ j (hj : j < peaks.length),
    peaks[j].digest =
      mmrPerfectRoot H toBytes peaks[j].height
        ((leaves.drop (mmrPeakOffset peaks j)).take (2 ^ peaks[j].height))

private theorem strictlyDecreasingHeights_append_singleton {D : Type}
    {peaks : List (MMRPeak D)} {p : MMRPeak D}
    (hdec : strictlyDecreasingHeights peaks = true)
    (hlt : ∀ q ∈ peaks, p.height < q.height) :
    strictlyDecreasingHeights (peaks ++ [p]) = true := by
  induction peaks with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.singleton_append, strictlyDecreasingHeights, Bool.and_eq_true,
        decide_eq_true_eq, and_true]
      exact hlt a (by simp)
    | cons b tl =>
      simp only [strictlyDecreasingHeights, Bool.and_eq_true, decide_eq_true_eq] at hdec
      simp only [List.cons_append, strictlyDecreasingHeights, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hdec.1, ih hdec.2 fun q hq => hlt q (List.mem_cons_of_mem a hq)⟩

private theorem peaksMatch_snoc {D : Type} {H : List UInt8 → D} {toBytes : D → List UInt8}
    {peaks : List (MMRPeak D)} {L R : List (List UInt8)} {p : MMRPeak D}
    (hm : PeaksMatch H toBytes peaks L)
    (hlt : ∀ q ∈ peaks, p.height < q.height)
    (hRlen : R.length = 2 ^ p.height)
    (hRdig : p.digest = mmrPerfectRoot H toBytes p.height R) :
    PeaksMatch H toBytes (peaks ++ [p]) (L ++ R) := by
  obtain ⟨hdec, hsz, hdig⟩ := hm
  refine ⟨strictlyDecreasingHeights_append_singleton hdec hlt, ?_, ?_⟩
  · simp [hsz, hRlen]
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hltj : j < peaks.length
    · rw [List.getElem_append_left hltj]
      have hoff : mmrPeakOffset (peaks ++ [p]) j = mmrPeakOffset peaks j := by
        simp [mmrPeakOffset, List.take_append_of_le_length hltj.le]
      rw [hoff, hdig j hltj]
      have hbound : mmrPeakOffset peaks j + 2 ^ peaks[j].height ≤ L.length :=
        hsz ▸ mmrPeakOffset_add_pow_le peaks hltj
      have hdrop_le : mmrPeakOffset peaks j ≤ L.length := Nat.le_of_add_right_le hbound
      rw [List.drop_append_of_le_length hdrop_le,
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · obtain rfl : j = peaks.length := by omega
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have hoff : mmrPeakOffset (peaks ++ [p]) peaks.length = L.length := by
        simp [mmrPeakOffset, List.take_append_of_le_length le_rfl, hsz]
      rw [hoff, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
        List.take_of_length_le hRlen.le, hRdig]

private theorem mmrMerge_match {D : Type} {H : List UInt8 → D} {toBytes : D → List UInt8} :
    ∀ (peaksRev : List (MMRPeak D)) (L R : List (List UInt8)) (p : MMRPeak D),
      PeaksMatch H toBytes peaksRev.reverse L →
      (∀ q ∈ peaksRev, p.height ≤ q.height) →
      R.length = 2 ^ p.height →
      p.digest = mmrPerfectRoot H toBytes p.height R →
      PeaksMatch H toBytes (mmrMerge H toBytes peaksRev p).reverse (L ++ R)
  | [], L, R, p, hm, _, hRlen, hRdig => by
    have hLnil : L = [] := List.eq_nil_of_length_eq_zero hm.2.1.symm
    subst hLnil
    simpa [mmrMerge] using peaksMatch_snoc (peaks := []) (L := []) (R := R) (p := p)
      ⟨rfl, rfl, by simp⟩ (by simp) hRlen hRdig
  | top :: rest, L, R, p, hm, hge, hRlen, hRdig => by
    unfold mmrMerge
    by_cases heq : top.height = p.height
    · rw [ite_eq_left heq]
      have hrev : (top :: rest).reverse = rest.reverse ++ [top] := List.reverse_cons
      rw [hrev] at hm
      obtain ⟨hdec, hsz, hdig⟩ := hm
      have htop_len : 2 ^ top.height ≤ L.length := by
        rw [← hsz, mmrPeakSize_append, mmrPeakSize_cons]
        omega
      let L₁ := L.take (mmrPeakSize rest.reverse)
      let L₂ := L.drop (mmrPeakSize rest.reverse)
      have hL1_len : L₁.length = mmrPeakSize rest.reverse := by
        rw [List.length_take, ← hsz, mmrPeakSize_append]
        omega
      have hL2_len : L₂.length = 2 ^ p.height := by
        rw [List.length_drop, ← hsz, mmrPeakSize_append, mmrPeakSize_cons, mmrPeakSize_nil, heq]
        omega
      have hrest_dec : strictlyDecreasingHeights rest.reverse = true :=
        strictlyDecreasingHeights_append_left rest.reverse [top] hdec
      have hrest_gt : ∀ q ∈ rest, p.height + 1 ≤ q.height := by
        intro q hq
        have := strictlyDecreasingHeights_lt_last rest.reverse top hdec q (List.mem_reverse.mpr hq)
        omega
      have hrest_match : PeaksMatch H toBytes rest.reverse L₁ := by
        refine ⟨hrest_dec, hL1_len.symm, fun j hj => ?_⟩
        have hj' : j < (rest.reverse ++ [top]).length := by
          rw [List.length_append, List.length_singleton]; omega
        have hd := hdig j hj'
        rw [List.getElem_append_left hj] at hd
        have hoff : mmrPeakOffset (rest.reverse ++ [top]) j = mmrPeakOffset rest.reverse j := by
          simp [mmrPeakOffset, List.take_append_of_le_length hj.le]
        rw [hoff] at hd
        have hbound : mmrPeakOffset rest.reverse j + 2 ^ rest.reverse[j].height ≤
            mmrPeakSize rest.reverse := mmrPeakOffset_add_pow_le rest.reverse hj
        rw [hd, show L₁ = L.take (mmrPeakSize rest.reverse) from rfl, List.drop_take,
          List.take_take, Nat.min_eq_left (by omega)]
      have htop_dig : top.digest = mmrPerfectRoot H toBytes p.height L₂ := by
        have hj' : rest.reverse.length < (rest.reverse ++ [top]).length := by simp
        have hd := hdig rest.reverse.length hj'
        rw [List.getElem_append_right le_rfl] at hd
        simp only [Nat.sub_self, List.getElem_cons_zero] at hd
        have hoff : mmrPeakOffset (rest.reverse ++ [top]) rest.reverse.length =
            mmrPeakSize rest.reverse := by
          simp [mmrPeakOffset]
        rw [hoff, heq] at hd
        rw [hd, List.take_of_length_le hL2_len.le]
      have hmerge_len : (L₂ ++ R).length = 2 ^ (p.height + 1) := by
        rw [List.length_append, hL2_len, hRlen, Nat.pow_succ']
        omega
      have hmerge_dig : mmrNodeHash H toBytes (p.height + 1) top.digest p.digest =
          mmrPerfectRoot H toBytes (p.height + 1) (L₂ ++ R) := by
        rw [mmrPerfectRoot_append H toBytes hL2_len, htop_dig, hRdig]
      have hL_eq : L ++ R = L₁ ++ (L₂ ++ R) := by
        rw [← List.append_assoc, List.take_append_drop]
      rw [hL_eq]
      exact mmrMerge_match rest L₁ (L₂ ++ R)
        ⟨p.height + 1, mmrNodeHash H toBytes (p.height + 1) top.digest p.digest⟩
        hrest_match hrest_gt hmerge_len hmerge_dig
    · rw [ite_eq_right heq, List.reverse_cons]
      have hlt_all : ∀ q ∈ (top :: rest).reverse, p.height < q.height := by
        intro q hq
        rw [List.mem_reverse] at hq
        rcases List.mem_cons.mp hq with hqt | hq'
        · subst hqt
          have := hge q (by simp)
          omega
        · have hdec := hm.1
          rw [List.reverse_cons] at hdec
          have hqt := strictlyDecreasingHeights_lt_last rest.reverse top hdec q
            (List.mem_reverse.mpr hq')
          have := hge top (by simp)
          omega
      exact peaksMatch_snoc hm hlt_all hRlen hRdig

private theorem mmrPeaks_match {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) : PeaksMatch H toBytes (mmrPeaks H toBytes leaves) leaves := by
  induction leaves using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, by simp [mmrPeaks, mmrPeaksRev]⟩
  | append_singleton xs x ih =>
    simp only [mmrPeaks, mmrPeaksRev, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact mmrMerge_match (mmrPeaksRev H toBytes xs) xs [x] ⟨0, leafHash H x⟩ ih
      (fun _ _ => Nat.zero_le _) rfl rfl

/-- `mmrPeaks` always has strictly decreasing mountain heights. -/
theorem mmrPeaks_strictlyDecreasing {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) :
    strictlyDecreasingHeights (mmrPeaks H toBytes leaves) = true :=
  (mmrPeaks_match H toBytes leaves).1

/-- Total leaf count of `mmrPeaks H toBytes leaves` equals `leaves.length`. -/
@[simp, scoped grind =]
theorem mmrPeakSize_mmrPeaks {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) :
    mmrPeakSize (mmrPeaks H toBytes leaves) = leaves.length :=
  (mmrPeaks_match H toBytes leaves).2.1

/-- Every peak `j` of `mmrPeaks H toBytes leaves` equals the exact `mmrPerfectRoot` of its
contiguous `2 ^ height`-leaf slice starting at `mmrPeakOffset`. -/
theorem mmrPeaks_digest_eq_perfectRoot {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) {j : ℕ} (hj : j < (mmrPeaks H toBytes leaves).length) :
    (mmrPeaks H toBytes leaves)[j].digest =
      mmrPerfectRoot H toBytes (mmrPeaks H toBytes leaves)[j].height
        ((leaves.drop (mmrPeakOffset (mmrPeaks H toBytes leaves) j)).take
          (2 ^ (mmrPeaks H toBytes leaves)[j].height)) :=
  (mmrPeaks_match H toBytes leaves).2.2 j hj

/-! ### SCITT MMR inclusion receipts and completeness -/

/-- A SCITT MMR inclusion receipt binding a leaf at global position `index` to a bagged MMR root:
the covering peak index `peakIndex`, the mountain sibling path `mountainPath`, and the peak forest
`peaks`. -/
@[ext]
structure MMRInclusionReceipt (D : Type) where
  /-- Index of the mountain peak containing the target leaf. -/
  peakIndex : ℕ
  /-- Sibling hashes from the leaf up to `peaks[peakIndex]`. -/
  mountainPath : List D
  /-- Full left-to-right peak forest whose bagged commitment equals the receipt root. -/
  peaks : List (MMRPeak D)
  deriving DecidableEq, Repr, Inhabited

/-- Verify a SCITT MMR inclusion receipt binding `leaf` at zero-based position `index` in an MMR of
`size` leaves to the height- and domain-separated bagged root `root`. -/
@[expose] def verifyMMRInclusion {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (index size : ℕ) (leaf : List UInt8)
    (receipt : MMRInclusionReceipt D) (root : D) : Bool :=
  strictlyDecreasingHeights receipt.peaks &&
    (mmrPeakSize receipt.peaks == size) &&
    if hp : receipt.peakIndex < receipt.peaks.length then
      let pk := receipt.peaks[receipt.peakIndex]
      let off := mmrPeakOffset receipt.peaks receipt.peakIndex
      decide (off ≤ index ∧ index < off + 2 ^ pk.height) &&
        (receipt.mountainPath.length == pk.height) &&
        (mmrFoldAscent H toBytes 0 (index - off) (leafHash H leaf) receipt.mountainPath ==
          pk.digest) &&
        (mmrBagPeaks H toBytes receipt.peaks == root)
    else false

/-- Find the unique peak index containing global leaf position `index` in a peak list. -/
@[expose] def mmrFindPeakIndex {D : Type} : List (MMRPeak D) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | p :: rest, idx, acc =>
    if idx < 2 ^ p.height then acc
    else mmrFindPeakIndex rest (idx - 2 ^ p.height) (acc + 1)

private theorem mmrFindPeakIndex_spec {D : Type} :
    ∀ (peaks : List (MMRPeak D)) (idx acc : ℕ), idx < mmrPeakSize peaks →
      let k := mmrFindPeakIndex peaks idx acc - acc
      mmrFindPeakIndex peaks idx acc ≥ acc ∧
      ∃ hk : k < peaks.length,
        mmrPeakOffset peaks k ≤ idx ∧
        idx < mmrPeakOffset peaks k + 2 ^ peaks[k].height
  | [], idx, _, h => by simp at h
  | p :: rest, idx, acc, h => by
    unfold mmrFindPeakIndex
    by_cases hlt : idx < 2 ^ p.height
    · rw [ite_eq_left hlt]
      refine ⟨le_rfl, ?_⟩
      simp [mmrPeakOffset, hlt]
    · rw [ite_eq_right hlt]
      simp only [mmrPeakSize_cons] at h
      have ih := mmrFindPeakIndex_spec rest (idx - 2 ^ p.height) (acc + 1) (by omega)
      dsimp only at ih ⊢
      obtain ⟨hge, hk, hoff_le, hoff_gt⟩ := ih
      have hsub : mmrFindPeakIndex rest (idx - 2 ^ p.height) (acc + 1) - acc =
          (mmrFindPeakIndex rest (idx - 2 ^ p.height) (acc + 1) - (acc + 1)) + 1 := by omega
      rw [hsub]
      refine ⟨by omega, by simp; omega, ?_, ?_⟩
      · simp only [mmrPeakOffset, List.take_succ_cons, mmrPeakSize_cons]
        simp only [mmrPeakOffset] at hoff_le
        omega
      · simp only [mmrPeakOffset, List.take_succ_cons, mmrPeakSize_cons, List.getElem_cons_succ]
        simp only [mmrPeakOffset] at hoff_gt
        omega

/-- Generate the canonical SCITT MMR inclusion receipt for leaf `index` in `leaves`. -/
@[expose] def mmrInclusionReceipt {D : Type} [Inhabited D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) (index : ℕ) :
    MMRInclusionReceipt D :=
  let peaks := mmrPeaks H toBytes leaves
  let pIdx := mmrFindPeakIndex peaks index 0
  let pk := peaks.getD pIdx default
  let off := mmrPeakOffset peaks pIdx
  let slice := (leaves.drop off).take (2 ^ pk.height)
  let path := mmrPerfectSubtreePath H toBytes pk.height 0 (index - off) slice
  { peakIndex := pIdx, mountainPath := path, peaks }

private theorem mmrPeak_leaf_ascent {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) {pIdx index : ℕ}
    (hp : pIdx < (mmrPeaks H toBytes leaves).length)
    (hoff_le : mmrPeakOffset (mmrPeaks H toBytes leaves) pIdx ≤ index)
    (hoff_gt : index < mmrPeakOffset (mmrPeaks H toBytes leaves) pIdx +
      2 ^ (mmrPeaks H toBytes leaves)[pIdx].height)
    (hi : index < leaves.length) :
    mmrFoldAscent H toBytes 0 (index - mmrPeakOffset (mmrPeaks H toBytes leaves) pIdx)
      (leafHash H leaves[index])
      (mmrPerfectSubtreePath H toBytes (mmrPeaks H toBytes leaves)[pIdx].height 0
        (index - mmrPeakOffset (mmrPeaks H toBytes leaves) pIdx)
        ((leaves.drop (mmrPeakOffset (mmrPeaks H toBytes leaves) pIdx)).take
          (2 ^ (mmrPeaks H toBytes leaves)[pIdx].height))) =
      (mmrPeaks H toBytes leaves)[pIdx].digest := by
  set peaks := mmrPeaks H toBytes leaves
  set off := mmrPeakOffset peaks pIdx
  change index < off + 2 ^ peaks[pIdx].height at hoff_gt
  have hbound : off + 2 ^ peaks[pIdx].height ≤ leaves.length :=
    mmrPeakSize_mmrPeaks H toBytes leaves ▸ mmrPeakOffset_add_pow_le peaks hp
  set slice := (leaves.drop off).take (2 ^ peaks[pIdx].height)
  have hslice_len : slice.length = 2 ^ peaks[pIdx].height := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hleaf_eq : ((slice.drop ((index - off) * 2 ^ 0)).take (2 ^ 0)) = [leaves[index]] := by
    simp only [Nat.pow_zero, Nat.mul_one]
    rw [List.drop_eq_getElem_cons (by omega : index - off < slice.length)]
    simp only [List.take_succ_cons, List.take_zero, slice, List.getElem_take, List.getElem_drop]
    congr 2
    omega
  have hasc := mmrFoldAscent_mmrPerfectSubtreePath H toBytes peaks[pIdx].height 0 (index - off)
    slice (Nat.zero_le _) (by simpa using (by omega : index - off < 2 ^ peaks[pIdx].height))
    hslice_len
  rwa [hleaf_eq, mmrPerfectRoot_zero_singleton,
    ← mmrPeaks_digest_eq_perfectRoot H toBytes leaves hp] at hasc

/-- **Completeness of SCITT MMR inclusion receipts**: for every log `leaves` and valid index
`index < leaves.length`, `mmrInclusionReceipt` verifies against `mmrRoot H toBytes leaves`. -/
theorem verifyMMRInclusion_mmrInclusionReceipt {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (leaves : List (List UInt8)) {index : ℕ}
    (hi : index < leaves.length) :
    verifyMMRInclusion H toBytes index leaves.length leaves[index]
      (mmrInclusionReceipt H toBytes leaves index) (mmrRoot H toBytes leaves) = true := by
  set peaks := mmrPeaks H toBytes leaves
  have hsz : mmrPeakSize peaks = leaves.length := mmrPeakSize_mmrPeaks H toBytes leaves
  set pIdx := mmrFindPeakIndex peaks index 0
  have hfind := mmrFindPeakIndex_spec peaks index 0 (hsz.symm ▸ hi)
  dsimp only [Nat.sub_zero] at hfind
  obtain ⟨_, hp_lt, hoff_le, hoff_gt⟩ := hfind
  change pIdx < peaks.length at hp_lt
  change mmrPeakOffset peaks pIdx ≤ index at hoff_le
  change index < mmrPeakOffset peaks pIdx + 2 ^ peaks[pIdx].height at hoff_gt
  have hasc : mmrFoldAscent H toBytes 0 (index - mmrPeakOffset peaks pIdx)
      (leafHash H leaves[index])
      (mmrPerfectSubtreePath H toBytes peaks[pIdx].height 0 (index - mmrPeakOffset peaks pIdx)
        ((leaves.drop (mmrPeakOffset peaks pIdx)).take (2 ^ peaks[pIdx].height))) =
      peaks[pIdx].digest := mmrPeak_leaf_ascent H toBytes leaves hp_lt hoff_le hoff_gt hi
  have hdec : strictlyDecreasingHeights peaks = true := mmrPeaks_strictlyDecreasing H toBytes leaves
  unfold verifyMMRInclusion mmrInclusionReceipt mmrRoot
  dsimp only
  simp only [show mmrPeaks H toBytes leaves = peaks from rfl,
    show mmrFindPeakIndex peaks index 0 = pIdx from rfl,
    hdec, hsz, beq_self_eq_true, Bool.true_and, Bool.and_true, hp_lt, ↓reduceDIte,
    List.getD_eq_getElem peaks default hp_lt, decide_eq_true (And.intro hoff_le hoff_gt),
    length_mmrPerfectSubtreePath, Nat.sub_zero]
  exact beq_iff_eq.mpr hasc

/-! ### SCITT MMR append-only consistency receipts and completeness -/

/-- One old-peak ascent step inside an MMR consistency receipt: the target new peak index and the
sibling path ascending from the old peak to that new peak. -/
@[ext]
structure MMRPeakAscent (D : Type) where
  /-- Index of the covering peak in `newPeaks`. -/
  targetPeakIndex : ℕ
  /-- Sibling hashes from the old peak height up to the covering new peak height. -/
  path : List D
  deriving DecidableEq, Repr, Inhabited

/-- A SCITT MMR consistency receipt certifying that `oldSize`/`oldRoot` is an append-only prefix of
`newSize`/`newRoot`: both peak forests and one `MMRPeakAscent` per old peak. -/
@[ext]
structure MMRConsistencyReceipt (D : Type) where
  /-- Claimed peak forest of the earlier MMR. -/
  oldPeaks : List (MMRPeak D)
  /-- Claimed peak forest of the later MMR. -/
  newPeaks : List (MMRPeak D)
  /-- One ascent proof per peak of `oldPeaks` into a covering peak of `newPeaks`. -/
  ascentPaths : List (MMRPeakAscent D)
  deriving DecidableEq, Repr, Inhabited

/-- Verify one old-peak ascent proof `asc` for old peak `oldPk` at leaf offset `oldOff` inside
`newPeaks`. -/
@[expose] def verifyMMRPeakAscent {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (newPeaks : List (MMRPeak D))
    (oldOff : ℕ) (oldPk : MMRPeak D) (asc : MMRPeakAscent D) : Bool :=
  if hq : asc.targetPeakIndex < newPeaks.length then
    let newPk := newPeaks[asc.targetPeakIndex]
    let newOff := mmrPeakOffset newPeaks asc.targetPeakIndex
    decide (oldPk.height ≤ newPk.height ∧
      newOff ≤ oldOff ∧
      oldOff + 2 ^ oldPk.height ≤ newOff + 2 ^ newPk.height ∧
      (oldOff - newOff) % 2 ^ oldPk.height = 0) &&
      (asc.path.length == newPk.height - oldPk.height) &&
      (mmrFoldAscent H toBytes oldPk.height ((oldOff - newOff) / 2 ^ oldPk.height)
        oldPk.digest asc.path == newPk.digest)
  else false

/-- Verify a SCITT MMR append-only consistency receipt between `(oldSize, oldRoot)` and
`(newSize, newRoot)`. -/
@[expose] def verifyMMRConsistency {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (oldSize newSize : ℕ) (oldRoot newRoot : D)
    (receipt : MMRConsistencyReceipt D) : Bool :=
  decide (oldSize ≤ newSize) &&
    strictlyDecreasingHeights receipt.oldPeaks &&
    strictlyDecreasingHeights receipt.newPeaks &&
    (mmrPeakSize receipt.oldPeaks == oldSize) &&
    (mmrPeakSize receipt.newPeaks == newSize) &&
    (mmrBagPeaks H toBytes receipt.oldPeaks == oldRoot) &&
    (mmrBagPeaks H toBytes receipt.newPeaks == newRoot) &&
    (receipt.ascentPaths.length == receipt.oldPeaks.length) &&
    (List.range receipt.oldPeaks.length).all fun j =>
      if hj : j < receipt.oldPeaks.length then
        if ha : j < receipt.ascentPaths.length then
          verifyMMRPeakAscent H toBytes receipt.newPeaks
            (mmrPeakOffset receipt.oldPeaks j) receipt.oldPeaks[j] receipt.ascentPaths[j]
        else false
      else false

/-- Every offset `mmrPeakOffset peaks j` in a strictly-decreasing peak list is divisible by
`2 ^ peaks[j].height`. -/
private theorem dvd_mmrPeakOffset {D : Type} :
    ∀ (peaks : List (MMRPeak D)) (j : ℕ) (hj : j < peaks.length),
      strictlyDecreasingHeights peaks = true →
      2 ^ peaks[j].height ∣ mmrPeakOffset peaks j
  | [], _, hj, _ => by simp at hj
  | p :: rest, 0, _, _ => by simp [mmrPeakOffset]
  | p :: rest, j + 1, hj, hdec => by
    have hrest_dec : strictlyDecreasingHeights rest = true := by
      cases rest with
      | nil => rfl
      | cons q tl =>
        simp only [strictlyDecreasingHeights, Bool.and_eq_true] at hdec
        exact hdec.2
    have hgt : (rest[j]'(by simpa using hj)).height < p.height :=
      (strictlyDecreasingHeights_tail hdec).2 _ (List.getElem_mem _)
    have hdvd_head : 2 ^ (rest[j]'(by simpa using hj)).height ∣ 2 ^ p.height :=
      Nat.pow_dvd_pow 2 hgt.le
    have hdvd_tail := dvd_mmrPeakOffset rest j (by simpa using hj) hrest_dec
    simp only [mmrPeakOffset, List.take_succ_cons, mmrPeakSize_cons, List.getElem_cons_succ]
    exact Nat.dvd_add hdvd_head hdvd_tail

/-- Generate the canonical SCITT MMR consistency receipt from `oldLeaves` to `newLeaves`
(intended `oldLeaves <+: newLeaves`). -/
@[expose] def mmrConsistencyReceipt {D : Type} [Inhabited D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (oldLeaves newLeaves : List (List UInt8)) :
    MMRConsistencyReceipt D :=
  let oldPeaks := mmrPeaks H toBytes oldLeaves
  let newPeaks := mmrPeaks H toBytes newLeaves
  let ascentPaths := (List.range oldPeaks.length).map fun j =>
    let oldPk := oldPeaks.getD j default
    let oldOff := mmrPeakOffset oldPeaks j
    let tIdx := mmrFindPeakIndex newPeaks oldOff 0
    let newPk := newPeaks.getD tIdx default
    let newOff := mmrPeakOffset newPeaks tIdx
    let slice := (newLeaves.drop newOff).take (2 ^ newPk.height)
    let subIdx := (oldOff - newOff) / 2 ^ oldPk.height
    { targetPeakIndex := tIdx,
      path := mmrPerfectSubtreePath H toBytes newPk.height oldPk.height subIdx slice }
  { oldPeaks, newPeaks, ascentPaths }

private theorem mmrPeak_subslice_ascent {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) {tIdx oldOff h : ℕ}
    (ht : tIdx < (mmrPeaks H toBytes leaves).length)
    (hle_h : h ≤ (mmrPeaks H toBytes leaves)[tIdx].height)
    (hoff_le : mmrPeakOffset (mmrPeaks H toBytes leaves) tIdx ≤ oldOff)
    (hend : oldOff + 2 ^ h ≤ mmrPeakOffset (mmrPeaks H toBytes leaves) tIdx +
      2 ^ (mmrPeaks H toBytes leaves)[tIdx].height)
    (hmod0 : (oldOff - mmrPeakOffset (mmrPeaks H toBytes leaves) tIdx) % 2 ^ h = 0) :
    mmrFoldAscent H toBytes h ((oldOff - mmrPeakOffset (mmrPeaks H toBytes leaves) tIdx) / 2 ^ h)
      (mmrPerfectRoot H toBytes h ((leaves.drop oldOff).take (2 ^ h)))
      (mmrPerfectSubtreePath H toBytes (mmrPeaks H toBytes leaves)[tIdx].height h
        ((oldOff - mmrPeakOffset (mmrPeaks H toBytes leaves) tIdx) / 2 ^ h)
        ((leaves.drop (mmrPeakOffset (mmrPeaks H toBytes leaves) tIdx)).take
          (2 ^ (mmrPeaks H toBytes leaves)[tIdx].height))) =
      (mmrPeaks H toBytes leaves)[tIdx].digest := by
  set peaks := mmrPeaks H toBytes leaves
  set newOff := mmrPeakOffset peaks tIdx
  change h ≤ peaks[tIdx].height at hle_h
  change oldOff + 2 ^ h ≤ newOff + 2 ^ peaks[tIdx].height at hend
  set newSlice := (leaves.drop newOff).take (2 ^ peaks[tIdx].height)
  set subIdx := (oldOff - newOff) / 2 ^ h
  have hnew_end : newOff + 2 ^ peaks[tIdx].height ≤ leaves.length :=
    mmrPeakSize_mmrPeaks H toBytes leaves ▸ mmrPeakOffset_add_pow_le peaks ht
  have hns_len : newSlice.length = 2 ^ peaks[tIdx].height := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hsub_lt : subIdx < 2 ^ (peaks[tIdx].height - h) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hle_h]
    omega
  have hsub_mul : subIdx * 2 ^ h = oldOff - newOff := by
    have hdm := Nat.div_add_mod (oldOff - newOff) (2 ^ h)
    rw [hmod0, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm
  have hsub_eq : (newSlice.drop (subIdx * 2 ^ h)).take (2 ^ h) =
      (leaves.drop oldOff).take (2 ^ h) := by
    rw [hsub_mul]
    simp only [newSlice, List.drop_take, List.drop_drop, List.take_take]
    rw [show newOff + (oldOff - newOff) = oldOff by omega,
      Nat.min_eq_left (by omega : 2 ^ h ≤ 2 ^ peaks[tIdx].height - (oldOff - newOff))]
  have hasc := mmrFoldAscent_mmrPerfectSubtreePath H toBytes peaks[tIdx].height h subIdx
    newSlice hle_h hsub_lt hns_len
  rwa [hsub_eq, ← mmrPeaks_digest_eq_perfectRoot H toBytes leaves ht] at hasc

private theorem oldPeak_contained_in_newPeak {D : Type} {oldPeaks newPeaks : List (MMRPeak D)}
    (hdecOld : strictlyDecreasingHeights oldPeaks = true)
    (hdecNew : strictlyDecreasingHeights newPeaks = true)
    (hleSize : mmrPeakSize oldPeaks ≤ mmrPeakSize newPeaks)
    {j : ℕ} (hj : j < oldPeaks.length) :
    let oldPk := oldPeaks[j]
    let oldOff := mmrPeakOffset oldPeaks j
    let tIdx := mmrFindPeakIndex newPeaks oldOff 0
    ∃ ht : tIdx < newPeaks.length,
      let newPk := newPeaks[tIdx]
      let newOff := mmrPeakOffset newPeaks tIdx
      oldPk.height ≤ newPk.height ∧
      newOff ≤ oldOff ∧
      oldOff + 2 ^ oldPk.height ≤ newOff + 2 ^ newPk.height ∧
      (oldOff - newOff) % 2 ^ oldPk.height = 0 := by
  intro oldPk oldOff tIdx
  have hold_end : oldOff + 2 ^ oldPk.height ≤ mmrPeakSize oldPeaks :=
    mmrPeakOffset_add_pow_le oldPeaks hj
  have hold_lt : oldOff < mmrPeakSize newPeaks := by have := Nat.two_pow_pos oldPk.height; omega
  obtain ⟨_, ht, hnewOff_le, hnewOff_gt⟩ := by
    simpa only [Nat.sub_zero] using mmrFindPeakIndex_spec newPeaks oldOff 0 hold_lt
  refine ⟨ht, ?_⟩
  set newPk := newPeaks[tIdx]
  set newOff := mmrPeakOffset newPeaks tIdx
  have hdvdOld : 2 ^ oldPk.height ∣ oldOff := dvd_mmrPeakOffset oldPeaks j hj hdecOld
  have hdvdNew : 2 ^ newPk.height ∣ newOff := dvd_mmrPeakOffset newPeaks tIdx ht hdecNew
  have hle_h : oldPk.height ≤ newPk.height := by
    by_contra hgt
    have ⟨k, hk⟩ := Nat.dvd_sub ((Nat.pow_dvd_pow 2 (by omega : newPk.height ≤ oldPk.height)).trans
      hdvdOld) hdvdNew
    have heqOff : oldOff = newOff := by
      cases k with
      | zero => omega
      | succ k' =>
        have : 2 ^ newPk.height ≤ oldOff - newOff := by rw [hk, Nat.mul_succ]; omega
        omega
    have hnew_rem : mmrPeakSize newPeaks = newOff + 2 ^ newPk.height +
        mmrPeakSize (newPeaks.drop (tIdx + 1)) := by
      have hsp : newPeaks = newPeaks.take tIdx ++ newPk :: newPeaks.drop (tIdx + 1) := by
        rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
      conv_lhs => rw [hsp, mmrPeakSize_append, mmrPeakSize_cons]
      simp only [newOff, mmrPeakOffset]; omega
    have hrem_lt : mmrPeakSize (newPeaks.drop (tIdx + 1)) < 2 ^ newPk.height := by
      cases hdrop : newPeaks.drop (tIdx + 1) with
      | nil => exact Nat.two_pow_pos newPk.height
      | cons r rl =>
        have hdrop_dec := strictlyDecreasingHeights_drop newPeaks tIdx hdecNew
        rw [List.drop_eq_getElem_cons ht, hdrop] at hdrop_dec
        simp only [strictlyDecreasingHeights, Bool.and_eq_true, decide_eq_true_eq] at hdrop_dec
        have hlt_r := mmrPeakSize_lt_of_strictlyDecreasing (r :: rl) r.height hdrop_dec.2
          (strictlyDecreasingHeights_mem_le r rl hdrop_dec.2)
        have hgt_r : r.height < newPk.height := hdrop_dec.1
        have := Nat.pow_le_pow_right Nat.two_pos (show r.height + 1 ≤ newPk.height by omega)
        omega
    have hpow2 : 2 * 2 ^ newPk.height ≤ 2 ^ oldPk.height := by
      rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  have hmod0 : (oldOff - newOff) % 2 ^ oldPk.height = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdvdOld ((Nat.pow_dvd_pow 2 hle_h).trans hdvdNew))
  have hend : oldOff + 2 ^ oldPk.height ≤ newOff + 2 ^ newPk.height := by
    have hq_lt : (oldOff - newOff) / 2 ^ oldPk.height < 2 ^ (newPk.height - oldPk.height) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hle_h]; omega
    have hmul_le := Nat.mul_le_mul_right (2 ^ oldPk.height) (Nat.succ_le_of_lt hq_lt)
    rw [← Nat.pow_add, Nat.sub_add_cancel hle_h, Nat.succ_eq_add_one, Nat.add_mul,
      Nat.one_mul] at hmul_le
    have hdm := Nat.div_add_mod (oldOff - newOff) (2 ^ oldPk.height)
    rw [hmod0, Nat.add_zero, Nat.mul_comm] at hdm
    omega
  exact ⟨hle_h, hnewOff_le, hend, hmod0⟩

/-- **Completeness of SCITT MMR consistency receipts**: for every append-only extension
`oldLeaves <+: newLeaves`, `mmrConsistencyReceipt` verifies between `mmrRoot oldLeaves` and
`mmrRoot newLeaves`. -/
theorem verifyMMRConsistency_mmrConsistencyReceipt {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) {oldLeaves newLeaves : List (List UInt8)}
    (hpre : oldLeaves <+: newLeaves) :
    verifyMMRConsistency H toBytes oldLeaves.length newLeaves.length
      (mmrRoot H toBytes oldLeaves) (mmrRoot H toBytes newLeaves)
      (mmrConsistencyReceipt H toBytes oldLeaves newLeaves) = true := by
  set oldPeaks := mmrPeaks H toBytes oldLeaves
  set newPeaks := mmrPeaks H toBytes newLeaves
  have hszOld : mmrPeakSize oldPeaks = oldLeaves.length := mmrPeakSize_mmrPeaks H toBytes oldLeaves
  have hszNew : mmrPeakSize newPeaks = newLeaves.length := mmrPeakSize_mmrPeaks H toBytes newLeaves
  have hdecOld : strictlyDecreasingHeights oldPeaks = true :=
    mmrPeaks_strictlyDecreasing H toBytes oldLeaves
  have hdecNew : strictlyDecreasingHeights newPeaks = true :=
    mmrPeaks_strictlyDecreasing H toBytes newLeaves
  unfold verifyMMRConsistency mmrConsistencyReceipt mmrRoot
  dsimp only
  simp only [show mmrPeaks H toBytes oldLeaves = oldPeaks from rfl,
    show mmrPeaks H toBytes newLeaves = newPeaks from rfl,
    decide_eq_true hpre.length_le, hdecOld, hdecNew, hszOld, hszNew, beq_self_eq_true,
    List.length_map, List.length_range, Bool.true_and, List.all_eq_true, List.mem_range]
  intro j hj
  simp only [hj, ↓reduceDIte, List.getElem_map, List.getElem_range]
  set oldOff := mmrPeakOffset oldPeaks j
  set tIdx := mmrFindPeakIndex newPeaks oldOff 0
  obtain ⟨ht, hle_h, hoff_le, hend, hmod0⟩ :=
    oldPeak_contained_in_newPeak hdecOld hdecNew
      (by rw [hszOld, hszNew]; exact hpre.length_le) hj
  change tIdx < newPeaks.length at ht
  change oldPeaks[j].height ≤ newPeaks[tIdx].height at hle_h
  change mmrPeakOffset newPeaks tIdx ≤ oldOff at hoff_le
  change oldOff + 2 ^ oldPeaks[j].height ≤
    mmrPeakOffset newPeaks tIdx + 2 ^ newPeaks[tIdx].height at hend
  change (oldOff - mmrPeakOffset newPeaks tIdx) % 2 ^ oldPeaks[j].height = 0 at hmod0
  have hslice_eq : (newLeaves.drop oldOff).take (2 ^ oldPeaks[j].height) =
      (oldLeaves.drop oldOff).take (2 ^ oldPeaks[j].height) := by
    obtain ⟨suffix, rfl⟩ := hpre
    have hold_end : oldOff + 2 ^ oldPeaks[j].height ≤ oldLeaves.length :=
      hszOld ▸ mmrPeakOffset_add_pow_le oldPeaks hj
    rw [List.drop_append_of_le_length (Nat.le_of_add_right_le hold_end),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have hasc : mmrFoldAscent H toBytes oldPeaks[j].height
      ((oldOff - mmrPeakOffset newPeaks tIdx) / 2 ^ oldPeaks[j].height)
      (mmrPerfectRoot H toBytes oldPeaks[j].height
        ((newLeaves.drop oldOff).take (2 ^ oldPeaks[j].height)))
      (mmrPerfectSubtreePath H toBytes newPeaks[tIdx].height oldPeaks[j].height
        ((oldOff - mmrPeakOffset newPeaks tIdx) / 2 ^ oldPeaks[j].height)
        ((newLeaves.drop (mmrPeakOffset newPeaks tIdx)).take (2 ^ newPeaks[tIdx].height))) =
      newPeaks[tIdx].digest :=
    mmrPeak_subslice_ascent H toBytes newLeaves ht hle_h hoff_le hend hmod0
  rw [hslice_eq, ← mmrPeaks_digest_eq_perfectRoot H toBytes oldLeaves hj] at hasc
  unfold verifyMMRPeakAscent
  dsimp only
  simp only [List.getD_eq_getElem oldPeaks default hj, ht, ↓reduceDIte,
    List.getD_eq_getElem newPeaks default ht,
    decide_eq_true (And.intro hle_h (And.intro hoff_le (And.intro hend hmod0))),
    length_mmrPerfectSubtreePath, beq_self_eq_true, Bool.true_and]
  exact beq_iff_eq.mpr hasc

/-! ### Defensive counterexample: the unequal-height MMR peak-bagging trap -/

/-- Naive MMR peak bagger that combines peaks right-to-left using untagged `TLog.nodeHash`
(`0x01 || l || r`), omitting both peak-bagging domain separation (`0x02`/`0x03`) and mountain height
tags. -/
@[expose] def unsafeBagPeaks {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    List (MMRPeak D) → D
  | [] => H []
  | [p] => p.digest
  | p :: q :: rest => TLog.nodeHash H toBytes p.digest (unsafeBagPeaks H toBytes (q :: rest))

/-- Naive untagged mountain ascent fold using `TLog.nodeHash` without height separation. -/
@[expose] def unsafeMMRFoldAscent {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → D → List D → D
  | _, cur, [] => cur
  | idx, cur, sib :: rest =>
    let next :=
      if idx % 2 = 0 then TLog.nodeHash H toBytes cur sib
      else TLog.nodeHash H toBytes sib cur
    unsafeMMRFoldAscent H toBytes (idx / 2) next rest

/-- Naive MMR inclusion receipt verifier using `unsafeMMRFoldAscent` and `unsafeBagPeaks` (omitting
height and peak-bagging domain separation). -/
@[expose] def unsafeVerifyMMRInclusion {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (index size : ℕ) (leaf : List UInt8)
    (receipt : MMRInclusionReceipt D) (root : D) : Bool :=
  strictlyDecreasingHeights receipt.peaks &&
    (mmrPeakSize receipt.peaks == size) &&
    if hp : receipt.peakIndex < receipt.peaks.length then
      let pk := receipt.peaks[receipt.peakIndex]
      let off := mmrPeakOffset receipt.peaks receipt.peakIndex
      decide (off ≤ index ∧ index < off + 2 ^ pk.height) &&
        (receipt.mountainPath.length == pk.height) &&
        (unsafeMMRFoldAscent H toBytes (index - off) (leafHash H leaf) receipt.mountainPath ==
          pk.digest) &&
        (unsafeBagPeaks H toBytes receipt.peaks == root)
    else false

/-- **Defensive counterexample — unequal-height MMR peak-bagging trap**: for *every* hash function
`H` (including collision-free/injective `H`, requiring zero hash collisions) and *any* 4 leaves
`a, b, c, d`, omitting height and peak-bagging domain separation lets two distinct strictly-
decreasing-height peak forests (`size = 4` with heights `[2]` vs `size = 3` with unequal heights
`[1, 0]`) bag to the **exact same root `R`**, so leaf `a` at index `0` passes
`unsafeVerifyMMRInclusion` against `R` under both `size = 4` and `size = 3` (with internal subtree
`nodeHash (leafHash c) (leafHash d)` masquerading as a height-`0` peak). -/
theorem unequalHeightPeakBagging_equivocation_counterexample {D : Type} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (a b c d : List UInt8) :
    let pL := TLog.nodeHash H toBytes (leafHash H a) (leafHash H b)
    let pR := TLog.nodeHash H toBytes (leafHash H c) (leafHash H d)
    let R := TLog.nodeHash H toBytes pL pR
    let peaks₄ : List (MMRPeak D) := [⟨2, R⟩]
    let peaks₃ : List (MMRPeak D) := [⟨1, pL⟩, ⟨0, pR⟩]
    strictlyDecreasingHeights peaks₄ = true ∧
    strictlyDecreasingHeights peaks₃ = true ∧
    mmrPeakSize peaks₄ = 4 ∧
    mmrPeakSize peaks₃ = 3 ∧
    unsafeBagPeaks H toBytes peaks₄ = R ∧
    unsafeBagPeaks H toBytes peaks₃ = R ∧
    unsafeVerifyMMRInclusion H toBytes 0 4 a ⟨0, [leafHash H b, pR], peaks₄⟩ R = true ∧
    unsafeVerifyMMRInclusion H toBytes 0 3 a ⟨0, [leafHash H b], peaks₃⟩ R = true := by
  intro pL pR R peaks₄ peaks₃
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [unsafeVerifyMMRInclusion, unsafeMMRFoldAscent, unsafeBagPeaks, peaks₄, mmrPeakOffset,
      mmrPeakSize, strictlyDecreasingHeights, pL, pR, R]
  · simp [unsafeVerifyMMRInclusion, unsafeMMRFoldAscent, unsafeBagPeaks, peaks₃, mmrPeakOffset,
      mmrPeakSize, strictlyDecreasingHeights, pL, pR, R]

/-! ### Explicit deterministic collision extractors for safe SCITT MMR receipts -/

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from two
distinct peak lists `peaks₁ ≠ peaks₂` with equal safe bagged root `mmrBagPeaks`. -/
@[expose] def extractMMRBagCollision {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    List (MMRPeak D) → List (MMRPeak D) → Option (List UInt8 × List UInt8)
  | peaks₁, peaks₂ =>
    if mmrBagPeaks H toBytes peaks₁ ≠ mmrBagPeaks H toBytes peaks₂ then none
    else
      let u := mmrBagInput H toBytes peaks₁
      let v := mmrBagInput H toBytes peaks₂
      if u ≠ v then some (u, v)
      else
        match peaks₁, peaks₂ with
        | _ :: q₁ :: r₁, _ :: q₂ :: r₂ =>
          extractMMRBagCollision H toBytes (q₁ :: r₁) (q₂ :: r₂)
        | _, _ => none

/-- **Peak-bagging collision extraction soundness**: any two distinct peak lists `peaks₁ ≠ peaks₂`
with equal safe `mmrBagPeaks` yield an explicit `H`-collision under
`DigestPairInjective H toBytes`. -/
theorem extractMMRBagCollision_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes) :
    ∀ {peaks₁ peaks₂ : List (MMRPeak D)},
      peaks₁ ≠ peaks₂ →
      mmrBagPeaks H toBytes peaks₁ = mmrBagPeaks H toBytes peaks₂ →
      ∃ u v, extractMMRBagCollision H toBytes peaks₁ peaks₂ = some (u, v) ∧ u ≠ v ∧ H u = H v
  | peaks₁, peaks₂, hne, heq => by
    unfold extractMMRBagCollision
    rw [ite_eq_right (not_not.mpr heq)]
    by_cases huv : mmrBagInput H toBytes peaks₁ ≠ mmrBagInput H toBytes peaks₂
    · rw [ite_eq_left huv]
      exact ⟨_, _, rfl, huv, by simpa only [hash_mmrBagInput] using heq⟩
    · rw [ite_eq_right huv]
      have huv_eq : mmrBagInput H toBytes peaks₁ = mmrBagInput H toBytes peaks₂ := not_not.mp huv
      match peaks₁, peaks₂ with
      | [], [] => exact absurd rfl hne
      | [], [_] => exact absurd huv_eq (by simp [mmrBagInput, mmrBagTailInput])
      | [], _ :: _ :: _ => exact absurd huv_eq (by simp [mmrBagInput, mmrBagNodeInput])
      | [_], [] => exact absurd huv_eq (by simp [mmrBagInput, mmrBagTailInput])
      | [p₁], [p₂] =>
        obtain ⟨hh, hd⟩ :=
          mmrBagTailInput_inj (injective_toBytes_of_digestPairInjective hpair) huv_eq
        exact absurd (congrArg (· :: []) (MMRPeak.ext hh hd)) hne
      | [_], _ :: _ :: _ =>
        have hbyte : (0x03 : UInt8) = 0x02 := List.head_eq_of_cons_eq huv_eq
        exact absurd hbyte (by decide)
      | _ :: _ :: _, [] => exact absurd huv_eq (by simp [mmrBagInput, mmrBagNodeInput])
      | _ :: _ :: _, [_] =>
        have hbyte : (0x02 : UInt8) = 0x03 := List.head_eq_of_cons_eq huv_eq
        exact absurd hbyte (by decide)
      | p₁ :: q₁ :: r₁, p₂ :: q₂ :: r₂ =>
        simp only [mmrBagInput] at huv_eq
        obtain ⟨hh, hp, ha⟩ := mmrBagNodeInput_inj hpair
          (Or.inr ⟨⟨mmrBagInput H toBytes (q₁ :: r₁),
              congrArg (List.length ∘ toBytes) (hash_mmrBagInput H toBytes (q₁ :: r₁)).symm⟩,
            ⟨mmrBagInput H toBytes (q₂ :: r₂),
              congrArg (List.length ∘ toBytes)
                (hash_mmrBagInput H toBytes (q₂ :: r₂)).symm⟩⟩) huv_eq
        have hp_eq : p₁ = p₂ := MMRPeak.ext hh hp
        have htail_ne : q₁ :: r₁ ≠ q₂ :: r₂ := fun ht => hne (by rw [hp_eq, ht])
        exact extractMMRBagCollision_spec hpair htail_ne ha

/-- **Elimination of the unequal-height peak-bagging trap**: when `H` is injective and
`DigestPairInjective H toBytes` holds, `mmrBagPeaks` is injective on `List (MMRPeak D)`. -/
theorem mmrBagPeaks_injective_of_hash_injective {D : Type} {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hH : Function.Injective H)
    (hpair : DigestPairInjective H toBytes) :
    Function.Injective (mmrBagPeaks H toBytes) := by
  classical
  intro p₁ p₂ heq
  by_contra hne
  obtain ⟨u, v, _, huv, hHuv⟩ := extractMMRBagCollision_spec hpair hne heq
  exact huv (hH hHuv)

/-- Accumulator state for the bottom-up mountain ascent collision extractor
`extractMMRAscentCollision`. -/
structure MMRAscentColState (D : Type) where
  /-- Current height in the mountain. -/
  height : ℕ
  /-- Current node index at `height`. -/
  idx : ℕ
  /-- Current digest along the first ascent path. -/
  d₁ : D
  /-- Current digest along the second ascent path. -/
  d₂ : D
  /-- First collision discovered along the ascent, if any. -/
  found : Option (List UInt8 × List UInt8)

/-- Single fold step of `extractMMRAscentCollision` over one pair of sibling digests `(s₁, s₂)`. -/
@[expose] def mmrAscentColStep {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (st : MMRAscentColState D) (ps : D × D) : MMRAscentColState D :=
  if st.found.isSome then st
  else
    let u₁ := if st.idx % 2 = 0 then mmrNodeInput toBytes (st.height + 1) st.d₁ ps.1
              else mmrNodeInput toBytes (st.height + 1) ps.1 st.d₁
    let u₂ := if st.idx % 2 = 0 then mmrNodeInput toBytes (st.height + 1) st.d₂ ps.2
              else mmrNodeInput toBytes (st.height + 1) ps.2 st.d₂
    let n₁ := H u₁
    let n₂ := H u₂
    let col := if u₁ ≠ u₂ ∧ n₁ = n₂ then some (u₁, u₂) else none
    ⟨st.height + 1, st.idx / 2, n₁, n₂, col⟩

/-- Bottom-up collision extractor for two mountain ascent paths `path₁`, `path₂` of equal length
starting from differing `H`-outputs `d₁ ≠ d₂` (or differing leaf preimages `u₁ ≠ u₂`) that converge
to the same peak digest. -/
@[expose] def extractMMRAscentCollision {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (startH idx : ℕ) (d₁ d₂ : D) (path₁ path₂ : List D) :
    Option (List UInt8 × List UInt8) :=
  ((path₁.zip path₂).foldl (mmrAscentColStep H toBytes) ⟨startH, idx, d₁, d₂, none⟩).found

private theorem foldl_ascentColStep_found_some {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (pairs : List (D × D)) (st : MMRAscentColState D)
    {col : List UInt8 × List UInt8} (h : st.found = some col) :
    (pairs.foldl (mmrAscentColStep H toBytes) st).found = some col := by
  induction pairs generalizing st with
  | nil => exact h
  | cons p rest ih =>
    simp only [List.foldl_cons, mmrAscentColStep, h, Option.isSome_some, ↓reduceIte]
    exact ih _ h

/-- **Soundness of `extractMMRAscentCollision`**: if two equal-length sibling paths climb from
distinct `H`-outputs `d₁ ≠ d₂` at `(startH, idx)` to the same peak digest, then
`extractMMRAscentCollision` explicitly returns an `H`-collision. -/
theorem extractMMRAscentCollision_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes) :
    ∀ (p₁ p₂ : List D) (h idx : ℕ) (d₁ d₂ : D),
      p₁.length = p₂.length →
      (∃ w₁, d₁ = H w₁) → (∃ w₂, d₂ = H w₂) → d₁ ≠ d₂ →
      mmrFoldAscent H toBytes h idx d₁ p₁ = mmrFoldAscent H toBytes h idx d₂ p₂ →
      ∃ u v, extractMMRAscentCollision H toBytes h idx d₁ d₂ p₁ p₂ = some (u, v) ∧
        u ≠ v ∧ H u = H v
  | [], [], h, idx, d₁, d₂, _, _, _, hne, heq => absurd heq hne
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | s₁ :: t₁, s₂ :: t₂, h, idx, d₁, d₂, hlen, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, hne, heq => by
    unfold extractMMRAscentCollision
    simp only [List.zip_cons_cons, List.foldl_cons, mmrAscentColStep, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    simp only [mmrFoldAscent] at heq
    set u₁ := if idx % 2 = 0 then mmrNodeInput toBytes (h + 1) d₁ s₁
              else mmrNodeInput toBytes (h + 1) s₁ d₁
    set u₂ := if idx % 2 = 0 then mmrNodeInput toBytes (h + 1) d₂ s₂
              else mmrNodeInput toBytes (h + 1) s₂ d₂
    have hu_ne : u₁ ≠ u₂ := by
      by_cases heven : idx % 2 = 0
      · simp only [u₁, u₂, heven, ↓reduceIte]
        exact fun hEq => hne (mmrNodeInput_inj hpair
          (Or.inl ⟨⟨w₁, congrArg (List.length ∘ toBytes) hw₁⟩,
            ⟨w₂, congrArg (List.length ∘ toBytes) hw₂⟩⟩) hEq).2.1
      · simp only [u₁, u₂, heven, ↓reduceIte]
        exact fun hEq => hne (mmrNodeInput_inj hpair
          (Or.inr ⟨⟨w₁, congrArg (List.length ∘ toBytes) hw₁⟩,
            ⟨w₂, congrArg (List.length ∘ toBytes) hw₂⟩⟩) hEq).2.2
    have heq' : mmrFoldAscent H toBytes (h + 1) (idx / 2) (H u₁) t₁ =
        mmrFoldAscent H toBytes (h + 1) (idx / 2) (H u₂) t₂ := by
      by_cases heven : idx % 2 = 0 <;>
        simpa only [u₁, u₂, heven, ↓reduceIte, mmrNodeHash] using heq
    by_cases hH : H u₁ = H u₂
    · refine ⟨u₁, u₂, ?_, hu_ne, hH⟩
      exact foldl_ascentColStep_found_some H toBytes (t₁.zip t₂) _ (by simp [hu_ne, hH])
    · have hnone : (if u₁ ≠ u₂ ∧ H u₁ = H u₂ then some (u₁, u₂) else none) = none := by
        simp [hH]
      rw [hnone]
      exact extractMMRAscentCollision_spec hpair t₁ t₂ (h + 1) (idx / 2) (H u₁) (H u₂)
        (by simpa using hlen) ⟨_, rfl⟩ ⟨_, rfl⟩ hH heq'

/-- Deterministically extract an explicit hash collision from two distinct `2 ^ h`-leaf slices
`xs ≠ ys` sharing the same `mmrPerfectRoot`. -/
@[expose] def extractMMRPerfectLeafCollision {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ℕ → List (List UInt8) → List (List UInt8) → Option (List UInt8 × List UInt8)
  | 0, xs, ys =>
    let u := leafHashInput (xs.getD 0 [])
    let v := leafHashInput (ys.getD 0 [])
    if u ≠ v ∧ H u = H v then some (u, v) else none
  | h + 1, xs, ys =>
    let xl := xs.take (2 ^ h)
    let xr := xs.drop (2 ^ h)
    let yl := ys.take (2 ^ h)
    let yr := ys.drop (2 ^ h)
    let u := mmrNodeInput toBytes (h + 1) (mmrPerfectRoot H toBytes h xl)
      (mmrPerfectRoot H toBytes h xr)
    let v := mmrNodeInput toBytes (h + 1) (mmrPerfectRoot H toBytes h yl)
      (mmrPerfectRoot H toBytes h yr)
    if u ≠ v then if H u = H v then some (u, v) else none
    else if xl ≠ yl then extractMMRPerfectLeafCollision H toBytes h xl yl
    else extractMMRPerfectLeafCollision H toBytes h xr yr

/-- **Soundness of `extractMMRPerfectLeafCollision`**: two distinct `2 ^ h`-leaf slices with equal
`mmrPerfectRoot` yield an explicit `H`-collision. -/
theorem extractMMRPerfectLeafCollision_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes) :
    ∀ (h : ℕ) {xs ys : List (List UInt8)},
      xs.length = 2 ^ h → ys.length = 2 ^ h → xs ≠ ys →
      mmrPerfectRoot H toBytes h xs = mmrPerfectRoot H toBytes h ys →
      ∃ u v, extractMMRPerfectLeafCollision H toBytes h xs ys = some (u, v) ∧ u ≠ v ∧ H u = H v
  | 0, xs, ys, hx, hy, hne, heq => by
    match xs, ys with
    | [x], [y] =>
      have hxy : x ≠ y := fun e => hne (congrArg (· :: []) e)
      have huv : leafHashInput x ≠ leafHashInput y := leafHashInput_injective.ne hxy
      have hH : H (leafHashInput x) = H (leafHashInput y) := heq
      exact ⟨leafHashInput x, leafHashInput y,
        by simp [extractMMRPerfectLeafCollision, huv, hH], huv, hH⟩
    | [], _ | _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _ => simp at hx hy
  | h + 1, xs, ys, hx, hy, hne, heq => by
    unfold extractMMRPerfectLeafCollision
    dsimp only
    set xl := xs.take (2 ^ h)
    set xr := xs.drop (2 ^ h)
    set yl := ys.take (2 ^ h)
    set yr := ys.drop (2 ^ h)
    set u := mmrNodeInput toBytes (h + 1) (mmrPerfectRoot H toBytes h xl)
      (mmrPerfectRoot H toBytes h xr)
    set v := mmrNodeInput toBytes (h + 1) (mmrPerfectRoot H toBytes h yl)
      (mmrPerfectRoot H toBytes h yr)
    have hH : H u = H v := heq
    by_cases huv : u ≠ v
    · exact ⟨u, v, by rw [ite_eq_left huv, ite_eq_left hH], huv, hH⟩
    · rw [ite_eq_right huv]
      obtain ⟨_, hl_eq, hr_eq⟩ := mmrNodeInput_inj hpair
        (Or.inl ⟨let ⟨w, hw⟩ := mmrPerfectRoot_is_hash H toBytes h xl; ⟨w, by rw [hw]⟩,
          let ⟨w, hw⟩ := mmrPerfectRoot_is_hash H toBytes h yl; ⟨w, by rw [hw]⟩⟩) (not_not.mp huv)
      have hxl : xl.length = 2 ^ h := by
        rw [List.length_take, hx, Nat.min_eq_left (Nat.pow_le_pow_right Nat.two_pos (by omega))]
      have hyl : yl.length = 2 ^ h := by
        rw [List.length_take, hy, Nat.min_eq_left (Nat.pow_le_pow_right Nat.two_pos (by omega))]
      have hxr : xr.length = 2 ^ h := by rw [List.length_drop, hx, Nat.pow_succ']; omega
      have hyr : yr.length = 2 ^ h := by rw [List.length_drop, hy, Nat.pow_succ']; omega
      by_cases hneL : xl ≠ yl
      · rw [ite_eq_left hneL]
        exact extractMMRPerfectLeafCollision_spec hpair h hxl hyl hneL hl_eq
      · rw [ite_eq_right hneL]
        have hneR : xr ≠ yr := fun hR => hne (by
          rw [← List.take_append_drop (2 ^ h) xs, ← List.take_append_drop (2 ^ h) ys]
          change xl ++ xr = yl ++ yr
          rw [not_not.mp hneL, hR])
        exact extractMMRPerfectLeafCollision_spec hpair h hxr hyr hneR hr_eq

/-- Deterministically extract an explicit hash collision from a forged SCITT MMR inclusion receipt
opening `leaves[index]` to `forgedLeaf ≠ leaves[index]` against `mmrRoot H toBytes leaves`. -/
@[expose] def extractMMRInclusionCollision {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) (index : ℕ)
    (forgedLeaf : List UInt8) (receipt : MMRInclusionReceipt D) :
    Option (List UInt8 × List UInt8) :=
  let honestPeaks := mmrPeaks H toBytes leaves
  if receipt.peaks ≠ honestPeaks then
    extractMMRBagCollision H toBytes receipt.peaks honestPeaks
  else if receipt.peakIndex < honestPeaks.length then
    let pk := honestPeaks.getD receipt.peakIndex default
    let off := mmrPeakOffset honestPeaks receipt.peakIndex
    if off ≤ index ∧ index < off + 2 ^ pk.height then
      let realLeaf := leaves.getD index []
      let u₁ := leafHashInput forgedLeaf
      let u₂ := leafHashInput realLeaf
      let d₁ := H u₁
      let d₂ := H u₂
      if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂)
      else
        let slice := (leaves.drop off).take (2 ^ pk.height)
        let honestPath := mmrPerfectSubtreePath H toBytes pk.height 0 (index - off) slice
        extractMMRAscentCollision H toBytes 0 (index - off) d₁ d₂ receipt.mountainPath honestPath
    else none
  else none

/-- **Soundness of SCITT MMR inclusion receipts**: any verified MMR inclusion receipt opening
`leaves[index]` to `forgedLeaf ≠ leaves[index]` against `mmrRoot leaves` explicitly yields an
`H`-collision. -/
theorem extractMMRInclusionCollision_spec {D : Type} [DecidableEq D] [Inhabited D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {leaves : List (List UInt8)} {index : ℕ} (hi : index < leaves.length)
    {forgedLeaf : List UInt8} {receipt : MMRInclusionReceipt D}
    (hver : verifyMMRInclusion H toBytes index leaves.length forgedLeaf receipt
      (mmrRoot H toBytes leaves) = true)
    (hne : forgedLeaf ≠ leaves[index]) :
    ∃ u v, extractMMRInclusionCollision H toBytes leaves index forgedLeaf receipt =
      some (u, v) ∧ u ≠ v ∧ H u = H v := by
  unfold verifyMMRInclusion mmrRoot at hver
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  obtain ⟨⟨_, _⟩, hbody⟩ := hver
  split_ifs at hbody with hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody
  obtain ⟨⟨⟨⟨hoff_le, hoff_gt⟩, hplen⟩, hasc⟩, hbag⟩ := hbody
  unfold extractMMRInclusionCollision
  dsimp only
  set honestPeaks := mmrPeaks H toBytes leaves
  by_cases hpk_ne : receipt.peaks ≠ honestPeaks
  · rw [ite_eq_left hpk_ne]
    exact extractMMRBagCollision_spec hpair hpk_ne hbag
  · rw [ite_eq_right hpk_ne]
    have hpk_eq : receipt.peaks = honestPeaks := not_not.mp hpk_ne
    have hp' : receipt.peakIndex < honestPeaks.length := hpk_eq ▸ hp
    rw [ite_eq_left hp', List.getD_eq_getElem honestPeaks default hp']
    set pk := honestPeaks[receipt.peakIndex]
    set off := mmrPeakOffset honestPeaks receipt.peakIndex
    have hoff_le' : off ≤ index := by simpa only [hpk_eq] using hoff_le
    have hoff_gt' : index < off + 2 ^ pk.height := by simpa only [hpk_eq] using hoff_gt
    rw [ite_eq_left ⟨hoff_le', hoff_gt'⟩, List.getD_eq_getElem leaves [] hi]
    have hu_ne : leafHashInput forgedLeaf ≠ leafHashInput leaves[index] :=
      leafHashInput_injective.ne hne
    by_cases hH : leafHash H forgedLeaf = leafHash H leaves[index]
    · have hH' : H (leafHashInput forgedLeaf) = H (leafHashInput leaves[index]) := hH
      exact ⟨leafHashInput forgedLeaf, leafHashInput leaves[index],
        by simp [hu_ne, hH'], hu_ne, hH⟩
    · have hcond : ¬ (leafHashInput forgedLeaf ≠ leafHashInput leaves[index] ∧
          H (leafHashInput forgedLeaf) = H (leafHashInput leaves[index])) := fun h => hH h.2
      rw [ite_eq_right hcond]
      have hplen' : receipt.mountainPath.length = pk.height := by simpa only [hpk_eq] using hplen
      have hasc' : mmrFoldAscent H toBytes 0 (index - off) (leafHash H forgedLeaf)
          receipt.mountainPath = pk.digest := by simpa only [hpk_eq] using hasc
      have hhonest := mmrPeak_leaf_ascent H toBytes leaves hp' hoff_le' hoff_gt' hi
      exact extractMMRAscentCollision_spec hpair receipt.mountainPath _ 0 (index - off)
        (leafHash H forgedLeaf) (leafHash H leaves[index])
        (by rw [hplen', length_mmrPerfectSubtreePath, Nat.sub_zero])
        ⟨_, rfl⟩ ⟨_, rfl⟩ hH (hasc'.trans hhonest.symm)

/-- Per-peak collision probe used by `extractMMRConsistencyCollision`. -/
@[expose] def mmrConsistencyPeakCheck {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (L₁ L₂ : List (List UInt8)) (p₁ p₂ : List (MMRPeak D))
    (receipt : MMRConsistencyReceipt D) (j : ℕ) : Option (List UInt8 × List UInt8) :=
  let oldPk := p₁.getD j default
  let oldOff := mmrPeakOffset p₁ j
  let s₁ := (L₁.drop oldOff).take (2 ^ oldPk.height)
  let s₂ := (L₂.drop oldOff).take (2 ^ oldPk.height)
  if s₁ = s₂ then none
  else if oldPk.digest = mmrPerfectRoot H toBytes oldPk.height s₂ then
    extractMMRPerfectLeafCollision H toBytes oldPk.height s₁ s₂
  else
    let asc := receipt.ascentPaths.getD j default
    if asc.targetPeakIndex < p₂.length then
      let newPk := p₂.getD asc.targetPeakIndex default
      let newOff := mmrPeakOffset p₂ asc.targetPeakIndex
      if oldPk.height ≤ newPk.height ∧ newOff ≤ oldOff ∧
          oldOff + 2 ^ oldPk.height ≤ newOff + 2 ^ newPk.height then
        let newSlice := (L₂.drop newOff).take (2 ^ newPk.height)
        let subIdx := (oldOff - newOff) / 2 ^ oldPk.height
        let honestPath :=
          mmrPerfectSubtreePath H toBytes newPk.height oldPk.height subIdx newSlice
        extractMMRAscentCollision H toBytes oldPk.height subIdx
          oldPk.digest (mmrPerfectRoot H toBytes oldPk.height s₂) asc.path honestPath
      else none
    else none

/-- Deterministically extract an explicit hash collision from a verified SCITT MMR consistency
receipt between `L₁` and `L₂` when `L₁` is not a prefix of `L₂`. -/
@[expose] def extractMMRConsistencyCollision {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ : List (List UInt8))
    (receipt : MMRConsistencyReceipt D) : Option (List UInt8 × List UInt8) :=
  if L₂.length < L₁.length then none
  else
    let p₁ := mmrPeaks H toBytes L₁
    let p₂ := mmrPeaks H toBytes L₂
    if receipt.oldPeaks ≠ p₁ then
      extractMMRBagCollision H toBytes receipt.oldPeaks p₁
    else if receipt.newPeaks ≠ p₂ then
      extractMMRBagCollision H toBytes receipt.newPeaks p₂
    else
      (List.range p₁.length).findSome?
        (mmrConsistencyPeakCheck H toBytes L₁ L₂ p₁ p₂ receipt)

private theorem exists_differing_peak_slice {D : Type} [Inhabited D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) {L₁ L₂ : List (List UInt8)}
    (hle : L₁.length ≤ L₂.length) (hne : L₁ ≠ L₂.take L₁.length) :
    let p₁ := mmrPeaks H toBytes L₁
    ∃ j < p₁.length,
      (L₁.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height) ≠
        (L₂.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height) := by
  intro p₁
  have htake_len : (L₂.take L₁.length).length = L₁.length := by
    rw [List.length_take, Nat.min_eq_left hle]
  have hex_i : ∃ i, ∃ hi : i < L₁.length, L₁[i] ≠ (L₂.take L₁.length)[i]'(htake_len.symm ▸ hi) := by
    by_contra hall
    push Not at hall
    exact hne (List.ext_getElem htake_len.symm fun i h₁ h₂ => hall i h₁)
  obtain ⟨i, hi, hne_i⟩ := hex_i
  rw [List.getElem_take] at hne_i
  have hsz := mmrPeakSize_mmrPeaks H toBytes L₁
  set j := mmrFindPeakIndex p₁ i 0
  have hfind := mmrFindPeakIndex_spec p₁ i 0 (hsz.symm ▸ hi)
  dsimp only [Nat.sub_zero] at hfind
  obtain ⟨_, hj, hoff_le, hoff_gt⟩ := hfind
  change j < p₁.length at hj
  change mmrPeakOffset p₁ j ≤ i at hoff_le
  change i < mmrPeakOffset p₁ j + 2 ^ p₁[j].height at hoff_gt
  refine ⟨j, hj, fun hslice => hne_i ?_⟩
  have hgetD : p₁.getD j default = p₁[j] := List.getD_eq_getElem p₁ default hj
  have hbound : mmrPeakOffset p₁ j + 2 ^ p₁[j].height ≤ L₁.length :=
    hsz ▸ mmrPeakOffset_add_pow_le p₁ hj
  rw [hgetD] at hslice
  have hk_lt : i - mmrPeakOffset p₁ j < 2 ^ p₁[j].height := by omega
  have hlen1 : ((L₁.drop (mmrPeakOffset p₁ j)).take (2 ^ p₁[j].height)).length =
      2 ^ p₁[j].height := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hlen2 : ((L₂.drop (mmrPeakOffset p₁ j)).take (2 ^ p₁[j].height)).length =
      2 ^ p₁[j].height := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hget := congrArg (fun l => l[i - mmrPeakOffset p₁ j]?) hslice
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
  have hval := Option.some.inj hget
  simp only [List.getElem_take, List.getElem_drop,
    show mmrPeakOffset p₁ j + (i - mmrPeakOffset p₁ j) = i by omega] at hval
  exact hval

private theorem mmrConsistency_peak_collision {D : Type} [DecidableEq D] [Inhabited D]
    {H : List UInt8 → D} {toBytes : D → List UInt8}
    (hpair : DigestPairInjective H toBytes)
    {L₁ L₂ : List (List UInt8)} {receipt : MMRConsistencyReceipt D}
    (hle : L₁.length ≤ L₂.length)
    (halen : receipt.ascentPaths.length = (mmrPeaks H toBytes L₁).length)
    {j : ℕ} (hj : j < (mmrPeaks H toBytes L₁).length)
    (hasc_ok : verifyMMRPeakAscent H toBytes (mmrPeaks H toBytes L₂)
      (mmrPeakOffset (mmrPeaks H toBytes L₁) j) (mmrPeaks H toBytes L₁)[j]
      (receipt.ascentPaths[j]'(halen.symm ▸ hj)) = true)
    (hdiff : (L₁.drop (mmrPeakOffset (mmrPeaks H toBytes L₁) j)).take
        (2 ^ ((mmrPeaks H toBytes L₁).getD j default).height) ≠
      (L₂.drop (mmrPeakOffset (mmrPeaks H toBytes L₁) j)).take
        (2 ^ ((mmrPeaks H toBytes L₁).getD j default).height)) :
    ∃ u v,
      mmrConsistencyPeakCheck H toBytes L₁ L₂ (mmrPeaks H toBytes L₁) (mmrPeaks H toBytes L₂)
        receipt j = some (u, v) ∧ u ≠ v ∧ H u = H v := by
  unfold mmrConsistencyPeakCheck
  dsimp only
  set p₁ := mmrPeaks H toBytes L₁
  set p₂ := mmrPeaks H toBytes L₂
  set oldPk := p₁.getD j default
  set oldOff := mmrPeakOffset p₁ j
  set s₁ := (L₁.drop oldOff).take (2 ^ oldPk.height)
  set s₂ := (L₂.drop oldOff).take (2 ^ oldPk.height)
  have hgetOld : oldPk = p₁[j] := List.getD_eq_getElem p₁ default hj
  have hgetAsc : receipt.ascentPaths.getD j default = receipt.ascentPaths[j]'(halen.symm ▸ hj) :=
    List.getD_eq_getElem receipt.ascentPaths default (halen.symm ▸ hj)
  rw [ite_eq_right hdiff]
  have hold_end : oldOff + 2 ^ oldPk.height ≤ L₁.length := by
    rw [hgetOld]
    exact mmrPeakSize_mmrPeaks H toBytes L₁ ▸ mmrPeakOffset_add_pow_le p₁ hj
  have hs1_len : s₁.length = 2 ^ oldPk.height := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hs2_len : s₂.length = 2 ^ oldPk.height := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hdig1 : oldPk.digest = mmrPerfectRoot H toBytes oldPk.height s₁ := by
    simpa only [hgetOld, s₁, oldOff] using mmrPeaks_digest_eq_perfectRoot H toBytes L₁ hj
  by_cases hroot_eq : oldPk.digest = mmrPerfectRoot H toBytes oldPk.height s₂
  · rw [ite_eq_left hroot_eq]
    exact extractMMRPerfectLeafCollision_spec hpair oldPk.height hs1_len hs2_len hdiff
      (hdig1.symm.trans hroot_eq)
  · rw [ite_eq_right hroot_eq]
    unfold verifyMMRPeakAscent at hasc_ok
    split_ifs at hasc_ok with hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hasc_ok
    obtain ⟨⟨⟨hle_h, hoff_le, hend, hmod0⟩, hplen⟩, hfold⟩ := hasc_ok
    set asc := receipt.ascentPaths[j]'(halen.symm ▸ hj)
    have hgetNew : p₂.getD asc.targetPeakIndex default = p₂[asc.targetPeakIndex] :=
      List.getD_eq_getElem p₂ default hq
    rw [hgetAsc, ite_eq_left hq, hgetNew]
    set newPk := p₂[asc.targetPeakIndex]
    set newOff := mmrPeakOffset p₂ asc.targetPeakIndex
    have hle_h' : oldPk.height ≤ newPk.height := hgetOld ▸ hle_h
    have hend' : oldOff + 2 ^ oldPk.height ≤ newOff + 2 ^ newPk.height := hgetOld ▸ hend
    have hmod0' : (oldOff - newOff) % 2 ^ oldPk.height = 0 := hgetOld ▸ hmod0
    rw [ite_eq_left ⟨hle_h', hoff_le, hend'⟩]
    have hhonest := mmrPeak_subslice_ascent H toBytes L₂ hq hle_h' hoff_le hend' hmod0'
    have hfold' : mmrFoldAscent H toBytes oldPk.height ((oldOff - newOff) / 2 ^ oldPk.height)
        oldPk.digest asc.path = newPk.digest := by
      simpa only [hgetOld] using hfold
    have hplen' : asc.path.length = newPk.height - oldPk.height := by
      simpa only [hgetOld] using hplen
    exact extractMMRAscentCollision_spec hpair asc.path _ oldPk.height
      ((oldOff - newOff) / 2 ^ oldPk.height) oldPk.digest (mmrPerfectRoot H toBytes oldPk.height s₂)
      (by rw [hplen', length_mmrPerfectSubtreePath])
      (hdig1 ▸ mmrPerfectRoot_is_hash H toBytes oldPk.height s₁)
      (mmrPerfectRoot_is_hash H toBytes oldPk.height s₂)
      hroot_eq (hfold'.trans hhonest.symm)

/-- **Soundness of SCITT MMR consistency receipts**: any verified MMR consistency receipt between
`L₁` and `L₂` when `L₁ ≠ L₂.take L₁.length` explicitly yields an `H`-collision. -/
theorem extractMMRConsistencyCollision_spec {D : Type} [DecidableEq D] [Inhabited D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {L₁ L₂ : List (List UInt8)} {receipt : MMRConsistencyReceipt D}
    (hver : verifyMMRConsistency H toBytes L₁.length L₂.length
      (mmrRoot H toBytes L₁) (mmrRoot H toBytes L₂) receipt = true)
    (hne : L₁ ≠ L₂.take L₁.length) :
    ∃ u v, extractMMRConsistencyCollision H toBytes L₁ L₂ receipt = some (u, v) ∧
      u ≠ v ∧ H u = H v := by
  unfold verifyMMRConsistency mmrRoot at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hver
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hle, _⟩, _⟩, _⟩, _⟩, hbag₁⟩, hbag₂⟩, halen⟩, hall⟩ := hver
  unfold extractMMRConsistencyCollision
  rw [ite_eq_right (by omega : ¬ L₂.length < L₁.length)]
  dsimp only
  set p₁ := mmrPeaks H toBytes L₁
  set p₂ := mmrPeaks H toBytes L₂
  by_cases hp1_ne : receipt.oldPeaks ≠ p₁
  · rw [ite_eq_left hp1_ne]
    exact extractMMRBagCollision_spec hpair hp1_ne hbag₁
  · rw [ite_eq_right hp1_ne]
    by_cases hp2_ne : receipt.newPeaks ≠ p₂
    · rw [ite_eq_left hp2_ne]
      exact extractMMRBagCollision_spec hpair hp2_ne hbag₂
    · rw [ite_eq_right hp2_ne]
      have hp1 : receipt.oldPeaks = p₁ := not_not.mp hp1_ne
      have hp2 : receipt.newPeaks = p₂ := not_not.mp hp2_ne
      have halen' : receipt.ascentPaths.length = p₁.length := hp1 ▸ halen
      let f := mmrConsistencyPeakCheck H toBytes L₁ L₂ p₁ p₂ receipt
      have hf_spec : ∀ j < p₁.length,
          ∀ uv, f j = some uv → uv.1 ≠ uv.2 ∧ H uv.1 = H uv.2 := by
        intro j hj uv hfj
        have hdiff : (L₁.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height) ≠
            (L₂.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height) := by
          intro heq
          dsimp only [f, mmrConsistencyPeakCheck] at hfj
          rw [ite_eq_left heq] at hfj
          simp at hfj
        have hasc_ok : verifyMMRPeakAscent H toBytes p₂ (mmrPeakOffset p₁ j) p₁[j]
            (receipt.ascentPaths[j]'(halen'.symm ▸ hj)) = true := by
          have h1 := hall j (hp1.symm ▸ hj)
          simp only [hp1, hp2, halen'] at h1
          simp only [hj, ↓reduceDIte] at h1
          exact h1
        obtain ⟨u, v, huv, hne', hH'⟩ :=
          mmrConsistency_peak_collision hpair hle halen' hj hasc_ok hdiff
        change f j = some (u, v) at huv
        rw [huv] at hfj
        cases hfj
        exact ⟨hne', hH'⟩
      obtain ⟨j₀, hj₀, hdiff₀⟩ := exists_differing_peak_slice H toBytes hle hne
      change j₀ < p₁.length at hj₀
      have hasc₀ : verifyMMRPeakAscent H toBytes p₂ (mmrPeakOffset p₁ j₀) p₁[j₀]
          (receipt.ascentPaths[j₀]'(halen'.symm ▸ hj₀)) = true := by
        have h1 := hall j₀ (hp1.symm ▸ hj₀)
        simp only [hp1, hp2, halen'] at h1
        simp only [hj₀, ↓reduceDIte] at h1
        exact h1
      obtain ⟨u₀, v₀, hf₀, _, _⟩ :=
        mmrConsistency_peak_collision hpair hle halen' hj₀ hasc₀ hdiff₀
      cases hres : (List.range p₁.length).findSome? f with
      | none =>
        have hnone := List.findSome?_eq_none_iff.mp hres j₀ (List.mem_range.mpr hj₀)
        change f j₀ = some (u₀, v₀) at hf₀
        rw [hf₀] at hnone
        simp at hnone
      | some uv =>
        obtain ⟨j, hj_mem, hfj⟩ := List.exists_of_findSome?_eq_some hres
        obtain ⟨hne', hH'⟩ := hf_spec j (List.mem_range.mp hj_mem) uv hfj
        exact ⟨uv.1, uv.2, rfl, hne', hH'⟩

end Cslib.Crypto.Protocols.Transparency
