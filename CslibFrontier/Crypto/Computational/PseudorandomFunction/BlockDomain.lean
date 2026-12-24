/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime

/-!
# Domains of bounded block words

`boundedBlockWordValid` recognizes aligned words under a cap at a scheduled width.
`nonemptyBlockWordValid` additionally requires at least one bit. These validators
supply the query domains and polynomial-time guards for several word PRF constructions.
The append laws extend either domain by a whole block at the next cap.
`IsBlockExtendableOn` says that a common block extension preserves collisions.
-/

public section

namespace Cslib.Crypto.PRF

open Turing.MultiTapeTM
open Cslib.Encoding (encProd)

/-- Test whether a word consists of at most the prescribed number of complete blocks.
The empty word is valid at every width. It is the only valid word at width zero. -/
@[expose] def boundedBlockWordValid (blockWidth maxBlocks : ℕ → ℕ) (n : ℕ)
    (word : List Bool) : Bool :=
  (word.length % blockWidth n == 0) && decide (word.length ≤ maxBlocks n * blockWidth n)

/-- A valid bounded block word is aligned and respects the bit-length limit. -/
theorem boundedBlockWordValid_spec {width ℓ : ℕ → ℕ} {n : ℕ} {word : List Bool} :
    boundedBlockWordValid width ℓ n word = true ↔
      width n ∣ word.length ∧ word.length ≤ ℓ n * width n := by
  simp only [boundedBlockWordValid, Nat.dvd_iff_mod_eq_zero, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]

/-- The number of whole blocks in an accepted word is at most the cap. -/
theorem boundedBlockWordValid_blockCount_le {width ℓ : ℕ → ℕ} {n : ℕ} {word : List Bool}
    (h : boundedBlockWordValid width ℓ n word = true) : word.length / width n ≤ ℓ n :=
  Nat.div_le_of_le_mul ((boundedBlockWordValid_spec.mp h).2.trans_eq (Nat.mul_comm _ _))

/-- Bounded block validity is decidable in polynomial time from unary width and cap schedules. -/
theorem computableInPolyTime_boundedBlockWordValid {width ℓ : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime (fun p => boundedBlockWordValid width ℓ p.1 p.2)
      (encProd encUnary encBits) encBool := by
  polytime [boundedBlockWordValid]

/-- Test whether a word is nonempty and consists of at most the prescribed number of complete
blocks. This is the variable-length CBC-MAC prefix-free domain when `blockWidth := id`
([BonehShoup2023], v0.6, §6.4, printed p. 225). -/
@[expose] def nonemptyBlockWordValid (blockWidth maxBlocks : ℕ → ℕ) (n : ℕ)
    (word : List Bool) : Bool :=
  decide (0 < word.length) && boundedBlockWordValid blockWidth maxBlocks n word

/-- Nonempty bounded block validity specifies the length, alignment and cap conditions. -/
theorem nonemptyBlockWordValid_spec {width ℓ : ℕ → ℕ} {n : ℕ} {word : List Bool} :
    nonemptyBlockWordValid width ℓ n word = true ↔
      0 < word.length ∧ width n ∣ word.length ∧ word.length ≤ ℓ n * width n := by
  simp only [nonemptyBlockWordValid, Bool.and_eq_true, decide_eq_true_eq,
    boundedBlockWordValid_spec]

/-- A word of the full permitted length is valid when the width and cap are positive. -/
theorem nonemptyBlockWordValid_of_length_eq {width ℓ : ℕ → ℕ} {n : ℕ}
    (hwidth : 0 < width n) (hcap : 0 < ℓ n) (word : List Bool)
    (hlen : word.length = ℓ n * width n) : nonemptyBlockWordValid width ℓ n word = true := by
  rw [nonemptyBlockWordValid_spec, hlen]
  exact ⟨Nat.mul_pos hcap hwidth, Nat.dvd_of_mod_eq_zero (Nat.mul_mod_left _ _), le_rfl⟩

/-- Nonempty bounded block validity is polynomial-time decidable for unary width and cap
schedules. -/
theorem computableInPolyTime_nonemptyBlockWordValid {width ℓ : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime (fun p => nonemptyBlockWordValid width ℓ p.1 p.2)
      (encProd encUnary encBits) encBool := by
  have hBounded := computableInPolyTime_boundedBlockWordValid hWidth hℓ
  polytime [nonemptyBlockWordValid]

/-- Appending a whole block preserves alignment and increases the required block cap by one. -/
theorem boundedBlockWordValid_append {width ℓ : ℕ → ℕ} {n : ℕ} {word block : List Bool}
    (hAligned : width n ∣ word.length) (hBlocks : word.length ≤ ℓ n * width n)
    (hBlock : block.length = width n) :
    boundedBlockWordValid width (fun k => ℓ k + 1) n (word ++ block) = true := by
  simp only [boundedBlockWordValid_spec, List.length_append, hBlock, Nat.add_mul, Nat.one_mul]
  exact ⟨dvd_add hAligned (dvd_refl _), Nat.add_le_add_right hBlocks _⟩

/-- Appending a block of positive width gives a nonempty word valid at the next block cap. -/
theorem nonemptyBlockWordValid_append {width ℓ : ℕ → ℕ} {n : ℕ}
    {word block : List Bool} (hPositive : 0 < width n)
    (hw : boundedBlockWordValid width ℓ n word = true) (hb : block.length = width n) :
    nonemptyBlockWordValid width (fun k => ℓ k + 1) n (word ++ block) = true := by
  obtain ⟨halign, hlen⟩ := boundedBlockWordValid_spec.mp hw
  have hNonempty : 0 < (word ++ block).length := by
    rw [List.length_append, hb]
    exact hPositive.trans_le (Nat.le_add_left _ _)
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true hNonempty, boundedBlockWordValid_append halign hlen hb⟩

/-- Block extendability as in Definition 6.4 of [BonehShoup2023], v0.6, §6.5, printed p. 232.
Appending the same whole block to two valid messages that collide preserves their collision.
The validity test describes the smaller domain, before appending the block. -/
@[expose] def IsBlockExtendableOn (blockWidth : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (family : List Bool → List Bool → List Bool) : Prop :=
  ∀ ⦃key left right block⦄, valid key.length left = true → valid key.length right = true →
    block.length = blockWidth key.length → family key left = family key right →
    family key (left ++ block) = family key (right ++ block)

end Cslib.Crypto.PRF
