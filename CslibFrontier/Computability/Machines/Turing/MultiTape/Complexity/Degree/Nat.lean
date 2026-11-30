/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer.Copy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Foundations.Data.Nat.Bits

/-!
# Linear-Time Binary Arithmetic Primitives on Multi-Tape Turing Machines

Extends linear-time multi-tape Turing machine computability (`ComputableInDegree`) on binary
natural numbers (`encNat`) with halving (`· / 2`), parity (`· % 2 = 1`), doubling (`2 * ·`),
saturating subtraction (`a - b`), and binary bit-length (`fun n => n.bits.length`).

Comparison (`natLt`, `natLe`, `natEq`) and addition/disjunction (`natAdd`, `natOr`) already live
in `Internal.BinaryComparison` and `Internal.BinaryAddition`. Here subtraction improves the time
degree over the quadratic `ComputableInO.natSub` by running a single borrow-propagating
`ZipTransducer`, normalizing via `ComputableInO.bitsToNat`, and guarding underflow with
`ComputableInDegree.natLe`.

## Main results

* `Turing.MultiTapeTM.ComputableInDegree.natDiv2`: halving `n / 2` in degree `(1, 1)`.
* `Turing.MultiTapeTM.ComputableInDegree.natMod2`: parity `decide (n % 2 = 1)` in degree `(1, 0)`.
* `Turing.MultiTapeTM.ComputableInDegree.natMul2`: doubling `2 * n` in degree `(1, 1)`.
* `Turing.MultiTapeTM.ComputableInDegree.natSub`: saturating subtraction `a - b` in degree `(1, 1)`.
* `Turing.MultiTapeTM.ComputableInDegree.natBitLen`: binary bit-length `n.bits.length` in degree
  `(1, 1)`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInDegree

/-- Halving `n / 2` on binary naturals in linear time and work space (`1 1`). -/
theorem natDiv2 : ComputableInDegree (· / 2) encNat encNat 1 1 :=
  (Internal.DecoderWords.tail_degree.comp
    (of_eq (f := Nat.bits) (encIn := encNat) (encMid := encBits) fun _ => rfl)).mono.of_enc_eq
    fun n => by
      rw [encNat_apply, encBits_apply, Function.comp_apply, ← Nat.div2_bits_eq_tail, Nat.div2_val]

/-- Parity `decide (n % 2 = 1)` on binary naturals in linear time and constant output degree
(`1 0`). -/
theorem natMod2 :
    ComputableInDegree (fun n : ℕ => decide (n % 2 = 1)) encNat encBool 1 0 := by
  have h11 : ComputableInDegree (fun n : ℕ => decide (n % 2 = 1)) encNat encBool 1 1 :=
    (Internal.DecoderWords.bool_degree.comp
      (of_eq (f := Nat.bits) (encIn := encNat) (encMid := encBits) fun _ => rfl)).mono.of_enc_eq
      fun n => by
        congr 1
        rw [Function.comp_apply]
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · rfl
          · rw [Nat.bit0_bits m hm.ne']
            simp
        · rw [Nat.bit1_bits]
          simp
  exact ⟨h11.1, (DegreeBounded.const 1).mono fun _ => by simp⟩

private def mul2Transducer : Transducer Bool Bool where
  q₀ := true
  step
    | true, b => (false, [false, b])
    | false, b => (false, [b])
  final _ := []
  length_step_le q _ := by cases q <;> simp
  length_final_le _ := by simp

/-- Doubling `2 * n` on binary naturals in linear time and work space (`1 1`). -/
theorem natMul2 : ComputableInDegree (2 * ·) encNat encNat 1 1 :=
  of_transducer mul2Transducer fun n => by
    rw [encNat_apply, encNat_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [Nat.bit0_bits n hn.ne']
      cases hbits : n.bits with
      | nil => exact absurd (Nat.bits_eq_nil_iff.mp hbits) hn.ne'
      | cons b bs =>
        rw [Transducer.run_cons]
        change false :: b :: bs = [false, b] ++ mul2Transducer.run false bs
        rw [Transducer.run_eq_self mul2Transducer false (fun _ => rfl) rfl bs]
        rfl

/-- Little-endian binary subtraction zip transducer with borrow propagation. -/
private def subZip : ZipTransducer Bool where
  q₀ := false
  step borrow x :=
    let a := x.1.getD false
    let b := x.2.getD false
    (BinarySub.borrow borrow a b, [a ^^ (b ^^ borrow)])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma ofBits_run_subZip (borrow : Bool) (u v : List Bool)
    (hle : ofBits v + borrow.toNat ≤ ofBits u) :
    ofBits (subZip.run borrow u v) = ofBits u - (ofBits v + borrow.toNat) := by
  induction u generalizing borrow v with
  | nil =>
    have hvb : ofBits v = 0 ∧ borrow = false := by
      rw [show ofBits [] = 0 from rfl] at hle
      cases borrow
      · exact ⟨by simp only [Bool.toNat_false] at hle; omega, rfl⟩
      · simp only [Bool.toNat_true] at hle; omega
    obtain ⟨hv0, rfl⟩ := hvb
    clear hle
    simp only [ofBits, List.foldr_nil, Nat.zero_sub]
    induction v with
    | nil => simp [subZip]
    | cons b v ih =>
      simp only [ofBits, List.foldr_cons, Nat.bit_val] at hv0
      obtain ⟨rfl, hv0'⟩ : b = false ∧ ofBits v = 0 := by
        cases b
        · exact ⟨rfl, by simp only [Bool.toNat_false] at hv0; simp only [ofBits]; omega⟩
        · simp only [Bool.toNat_true] at hv0; omega
      rw [ZipTransducer.run_nil_cons]
      change List.foldr Nat.bit 0 (false :: subZip.run false [] v) = 0
      simp only [List.foldr_cons, Nat.bit_val, Bool.toNat_false, ih hv0']
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      change ofBits ((a ^^ (false ^^ borrow)) ::
          subZip.run (BinarySub.borrow borrow a false) u []) =
        ofBits (a :: u) - (ofBits [] + borrow.toNat)
      have hle' : ofBits [] + (BinarySub.borrow borrow a false).toNat ≤ ofBits u := by
        simp only [ofBits, List.foldr_cons, List.foldr_nil, Nat.bit_val] at hle ⊢
        cases a <;> cases borrow <;> simp [BinarySub.borrow] at hle ⊢; omega
      simp only [ofBits, List.foldr_cons, List.foldr_nil, Nat.bit_val] at hle ⊢
      have hih := ih (BinarySub.borrow borrow a false) [] hle'
      simp only [ofBits, List.foldr_nil] at hih
      rw [hih]
      cases a <;> cases borrow <;> simp [BinarySub.borrow] at hle ⊢; omega
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      change ofBits ((a ^^ (b ^^ borrow)) :: subZip.run (BinarySub.borrow borrow a b) u v) =
        ofBits (a :: u) - (ofBits (b :: v) + borrow.toNat)
      have hle' : ofBits v + (BinarySub.borrow borrow a b).toNat ≤ ofBits u := by
        simp only [ofBits, List.foldr_cons, Nat.bit_val] at hle ⊢
        cases a <;> cases b <;> cases borrow <;> simp [BinarySub.borrow] at hle ⊢ <;> omega
      simp only [ofBits, List.foldr_cons, Nat.bit_val] at hle ⊢
      have hih := ih (BinarySub.borrow borrow a b) v hle'
      simp only [ofBits] at hih
      rw [hih]
      cases a <;> cases b <;> cases borrow <;> simp [BinarySub.borrow] at hle ⊢ <;> omega

/-- Saturating subtraction `a - b` on binary naturals in linear time and work space (`1 1`). -/
theorem natSub :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 - p.2) (encPair encNat encNat) encNat 1 1 := by
  have hraw : ComputableInDegree (fun p : ℕ × ℕ => subZip.run false p.1.bits p.2.bits)
      (encPair encNat encNat) encBits 1 1 :=
    subZip.computableInDegree fun _ => rfl
  have hnorm : ComputableInDegree ofBits encBits encNat 1 1 :=
    ComputableInO.bitsToNat.computableInDegree ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl
  have hdiff : ComputableInDegree (fun p : ℕ × ℕ => ofBits (subZip.run false p.1.bits p.2.bits))
      (encPair encNat encNat) encNat 1 1 :=
    (hnorm.comp hraw).mono
  have hleSwap : ComputableInDegree (fun p : ℕ × ℕ => decide (p.2 ≤ p.1))
      (encPair encNat encNat) encBool 1 1 :=
    (natLe.comp ((snd encNat encNat).prod (fst encNat encNat))).mono
  refine (ite_le hleSwap hdiff (const 0) (by decide) (by decide)).of_enc_eq fun p => ?_
  congr 1
  by_cases hle : p.2 ≤ p.1
  · rw [decide_eq_true hle, ite_eq_left rfl, ofBits_run_subZip]
    · simp [ofBits]
    · simpa [ofBits] using hle
  · rw [decide_eq_false hle, ite_eq_right Bool.false_ne_true]
    omega

/-- Binary bit-length `fun n => n.bits.length` in linear time and work space (`1 1`), from
`Turing.MultiTapeTM.ComputableInO.lengthNat`. -/
theorem natBitLen : ComputableInDegree (fun n : ℕ => n.bits.length) encNat encNat 1 1 :=
  ((ComputableInO.lengthNat.comp_enc encNat).computableInDegree
    ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl).of_enc_eq fun n => by
    simp only [encNat_apply]

end Turing.MultiTapeTM.ComputableInDegree
