/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySubtraction
import Mathlib.Tactic.Linarith
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer

/-! # Binary subtraction and comparison

Subtraction runs `Turing.MultiTapeTM.BinarySub.zipTransducer`, which propagates the borrow through
both operands in lockstep, least significant digit first.

Comparison is computed by one zip transducer (`Turing.MultiTapeTM.ZipTransducer`) that reads both
operands in lockstep, least significant digit first, and remembers whether the digits read so far
compare as less than (or as less than or equal); equality by one that remembers whether they agree.
The comparisons run in linear time and in work space linear in the first operand.

## Main results

* `Turing.MultiTapeTM.ComputableInDegree.natSub`: truncated subtraction in linear time.
* `Turing.MultiTapeTM.computableInTimeAndSpace_natLt`: strict comparison within
  `3 * (encPair encNat encNat p).length + 1` steps and `(encNat p.1).length + 2` work-tape cells.
* `Turing.MultiTapeTM.computableInTimeAndSpace_natLe`,
  `Turing.MultiTapeTM.computableInTimeAndSpace_natEq`: non-strict comparison and equality
  within the same bounds.
* `Turing.MultiTapeTM.ComputableInDegree.natLt`, `.natLe`, `.natEq`: their linear
  forms.
* `ComputableInO.natLt`: strict comparison in quadratic time and linear charged space.
-/

@[expose] public section
namespace Turing.MultiTapeTM

/-- Comparison as a zip transducer. The state records whether the digits read so far, which are
the low-order digits, compare as less than; a differing digit overrides it. Started in `false` it
decides `<`, started in `true` it decides `≤`. -/
def BinaryCompare.zipTransducer (q₀ : Bool) : ZipTransducer Bool where
  q₀ := q₀
  step c x := (if x.1.getD false = x.2.getD false then c else x.2.getD false, [])
  final c := [c]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem BinaryCompare.run_zipTransducer (q₀ c : Bool) (u v : List Bool) :
    (BinaryCompare.zipTransducer q₀).run c u v =
      [decide (ofBits u < ofBits v ∨ ofBits u = ofBits v ∧ c = true)] := by
  induction u generalizing v c with
  | nil =>
    induction v generalizing c with
    | nil => cases c <;> simp [BinaryCompare.zipTransducer, ofBits]
    | cons b v ih =>
      rw [ZipTransducer.run_nil_cons, ih]
      simp only [BinaryCompare.zipTransducer, ofBits, List.foldr_cons, List.foldr_nil,
        Nat.bit_val, List.nil_append, List.cons.injEq, and_true, decide_eq_decide]
      cases b <;> cases c <;> simp <;> omega
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil, ih]
      simp only [BinaryCompare.zipTransducer, ofBits, List.foldr_cons, List.foldr_nil,
        Nat.bit_val, List.nil_append, List.cons.injEq, and_true, decide_eq_decide]
      cases a <;> cases c <;> simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons, ih]
      simp only [BinaryCompare.zipTransducer, ofBits, List.foldr_cons, Nat.bit_val,
        List.nil_append,
        List.cons.injEq, and_true, decide_eq_decide]
      cases a <;> cases b <;> cases c <;> simp <;> omega

private lemma ofBits_bits (n : ℕ) : ofBits n.bits = n := Nat.foldr_bit_bits n

private lemma encBool_natLt (p : ℕ × ℕ) :
    encBool (decide (p.1 < p.2)) =
      (BinaryCompare.zipTransducer false).run false (encNat p.1) (encNat p.2) := by
  rw [encBool_apply, encNat_apply, encNat_apply, BinaryCompare.run_zipTransducer,
    ofBits_bits, ofBits_bits]
  simp

private lemma encBool_natLe (p : ℕ × ℕ) :
    encBool (decide (p.1 ≤ p.2)) =
      (BinaryCompare.zipTransducer true).run true (encNat p.1) (encNat p.2) := by
  rw [encBool_apply, encNat_apply, encNat_apply, BinaryCompare.run_zipTransducer,
    ofBits_bits, ofBits_bits]
  simp [Nat.le_iff_lt_or_eq]

/-- **Binary comparison in linear time.** One zip transducer decides `a < b` from
`encPair encNat encNat (a, b)` within `3 * (encPair encNat encNat p).length + 1` steps and
`(encNat p.1).length + 2` work-tape cells. -/
public theorem computableInTimeAndSpace_natLt :
    ComputableInTimeAndSpace (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair encNat encNat) encBool
      (fun p => 3 * (encPair encNat encNat p).length + 1) (fun p => (encNat p.1).length + 2) :=
  (BinaryCompare.zipTransducer false).computableInTimeAndSpace encBool_natLt

/-- Binary comparison in linear time and work space, from `computableInTimeAndSpace_natLt`. -/
public theorem ComputableInDegree.natLt :
    ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool 1 1 :=
  (BinaryCompare.zipTransducer false).computableInDegree encBool_natLt

/-- **Non-strict binary comparison in linear time.** One zip transducer decides `a ≤ b` from
`encPair encNat encNat (a, b)` within `3 * (encPair encNat encNat p).length + 1` steps and
`(encNat p.1).length + 2` work-tape cells. -/
public theorem computableInTimeAndSpace_natLe :
    ComputableInTimeAndSpace (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encPair encNat encNat) encBool
      (fun p => 3 * (encPair encNat encNat p).length + 1) (fun p => (encNat p.1).length + 2) :=
  (BinaryCompare.zipTransducer true).computableInTimeAndSpace encBool_natLe

/-- Non-strict binary comparison in linear time and work space, from
`computableInTimeAndSpace_natLe`. -/
public theorem ComputableInDegree.natLe :
    ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encPair encNat encNat) encBool 1 1 :=
  (BinaryCompare.zipTransducer true).computableInDegree encBool_natLe

/-- Equality as a zip transducer; the state records whether all digits read so far agree. -/
private def eqZip : ZipTransducer Bool where
  q₀ := true
  step c x := (c && x.1.getD false == x.2.getD false, [])
  final c := [c]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma run_eqZip (c : Bool) (u v : List Bool) :
    eqZip.run c u v = [decide (c = true ∧ ofBits u = ofBits v)] := by
  induction u generalizing v c with
  | nil =>
    induction v generalizing c with
    | nil => cases c <;> simp [eqZip, ofBits]
    | cons b v ih =>
      rw [ZipTransducer.run_nil_cons, ih]
      cases b <;> cases c <;> simp [eqZip, ofBits, Nat.bit_val, eq_comm]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil, ih]
      cases a <;> cases c <;> simp [eqZip, ofBits, Nat.bit_val]
    | cons b v =>
      rw [ZipTransducer.run_cons_cons, ih]
      cases a <;> cases b <;> cases c <;> simp [eqZip, ofBits, Nat.bit_val] <;> omega

private lemma encBool_natEq (p : ℕ × ℕ) :
    encBool (decide (p.1 = p.2)) = eqZip.run eqZip.q₀ (encNat p.1) (encNat p.2) := by
  rw [encBool_apply, encNat_apply, encNat_apply, run_eqZip, ofBits_bits, ofBits_bits]
  simp [eqZip]

/-- **Binary equality in linear time.** One zip transducer decides `a = b` from
`encPair encNat encNat (a, b)` within `3 * (encPair encNat encNat p).length + 1` steps and
`(encNat p.1).length + 2` work-tape cells. -/
public theorem computableInTimeAndSpace_natEq :
    ComputableInTimeAndSpace (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair encNat encNat) encBool
      (fun p => 3 * (encPair encNat encNat p).length + 1) (fun p => (encNat p.1).length + 2) :=
  eqZip.computableInTimeAndSpace encBool_natEq

/-- Binary equality in linear time and work space, from `computableInTimeAndSpace_natEq`. -/
public theorem ComputableInDegree.natEq :
    ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encNat encNat) encBool 1 1 :=
  eqZip.computableInDegree encBool_natEq

namespace ComputableInDegree

/-- **Truncated binary subtraction in linear time.** One zip transducer subtracts digit by digit,
`bitsToNat` drops the leading zeros, and `natLt` guards against underflow. -/
public theorem natSub : ComputableInDegree (fun p : ℕ × ℕ => p.1 - p.2) (encPair encNat encNat)
    encNat 1 1 := by
  have hdiff := (ComputableInO.bitsToNat.computableInDegree (d := 1) (e := 1) ⟨1, fun _ => by simp⟩
    ⟨1, fun _ => by simp⟩ le_rfl).comp
    (BinarySub.zipTransducer.computableInDegree
      (f := fun p : ℕ × ℕ => BinarySub.zipTransducer.run false p.1.bits p.2.bits)
      (enc₁ := encNat) (enc₂ := encNat) (encOut := encBits) fun _ => rfl)
  exact ((ite natLt ((const 0).restrict _) ((hdiff.mono (d' := 1) (e' := 1)).restrict _)).mono
    (d' := 1) (e' := 1)).of_enc_eq fun p => congrArg encNat (BinarySub.sub_eq_ite_zipTransducer ..)

end ComputableInDegree

end Turing.MultiTapeTM

namespace Turing.MultiTapeTM.ComputableInO

/-- **The strict order in binary**, from the linear zip-transducer certificate
`Turing.MultiTapeTM.computableInTimeAndSpace_natLt`. -/
public theorem natLt :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair encNat encNat) encBool
      (fun p => ((encPair encNat encNat p).length + 1) ^ 2)
      fun p => (encPair encNat encNat p).length + 1 :=
  (of_linear ComputableInDegree.natLt).mono 1
    (fun p => by have := Nat.le_self_pow two_ne_zero ((encPair encNat encNat p).length + 1); omega)
    (fun _ => by omega)

end Turing.MultiTapeTM.ComputableInO
