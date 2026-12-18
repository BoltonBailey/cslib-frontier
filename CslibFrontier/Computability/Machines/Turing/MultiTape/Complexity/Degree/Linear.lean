/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.FunProp

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordMachines -- shake: keep
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Linear-degree Boolean, unary, and binary arithmetic rules for `ComputableInDegree`

Compositional `@[fun_prop]` rules for `ComputableInDegree` usable directly by the `degree` tactic
(`CslibFrontier/Tactic/Degree.lean`), covering Boolean connectives, propositional `ite`, binary
addition, predecessor, comparisons, unary bit-length and constant multiplication, binary
bit-slicing, power-of-two shifts, and bit indexing, and whether every bit of a raw word passes a
fixed test.

## Main results

* `Turing.MultiTapeTM.ComputableInDegree.boolAnd_le`, `.boolOr_le`, `.ite_decide_le`: Boolean
  connectives and propositional branching.
* `Turing.MultiTapeTM.ComputableInDegree.bitsAll_le`: whether every bit of a computed raw word
  passes a fixed test.
* `Turing.MultiTapeTM.ComputableInDegree.natAdd_le`, `.natPred_le`, `.natEq_le`, `.natLt_le`,
  `.natLe_le`: binary addition, predecessor, and comparisons.
* `Turing.MultiTapeTM.ComputableInDegree.natSizeUnary_le`, `.unaryMulConst_le`: unary bit-length
  and multiplication by a fixed constant.
* `Turing.MultiTapeTM.ComputableInDegree.modTwoPowNat_le`, `.shiftRightNat_le`,
  `.shiftLeftNat_le`, `.natTestBit_le`: binary bit-slicing, power-of-two shifts, and bit indexing.
-/

public section

namespace Turing.MultiTapeTM.ComputableInDegree

private theorem boolOut_zero {α : Type*} {encIn : α ↪ List Bool} {f : α → Bool} {d e : ℕ}
    (h : ComputableInDegree f encIn encBool d e) :
    ComputableInDegree f encIn encBool d 0 :=
  ⟨h.1, (DegreeBounded.const 1).mono fun _ => by simp⟩

/-- Boolean conjunction of computed Booleans at requested degrees. -/
@[fun_prop]
theorem boolAnd_le {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool} {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encBool df ef)
    (hg : ComputableInDegree g encIn encBool dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : 0 ≤ e) :
    ComputableInDegree (fun a => f a && g a) encIn encBool d e :=
  ((of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun p : Bool × Bool => p.1 && p.2).comp (hf.prod hg)).mono
    (by simp only [Nat.mul_one]; exact hd) (by simp only [Nat.mul_zero]; exact he)

/-- Boolean disjunction of computed Booleans at requested degrees. -/
@[fun_prop]
theorem boolOr_le {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool} {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encBool df ef)
    (hg : ComputableInDegree g encIn encBool dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : 0 ≤ e) :
    ComputableInDegree (fun a => f a || g a) encIn encBool d e :=
  ((of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun p : Bool × Bool => p.1 || p.2).comp (hf.prod hg)).mono
    (by simp only [Nat.mul_one]; exact hd) (by simp only [Nat.mul_zero]; exact he)

/-- Branching on a decidable proposition whose decision is computed at requested degrees. -/
@[fun_prop]
theorem ite_decide_le {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {p : α → Prop} [∀ a, Decidable (p a)] {f g : α → β} {dc ec df ef dg eg d e : ℕ}
    (hc : ComputableInDegree (fun a => decide (p a)) encIn encBool dc ec)
    (hf : ComputableInDegree f encIn encOut df ef)
    (hg : ComputableInDegree g encIn encOut dg eg)
    (hd : max dc (max df dg) ≤ d) (he : max ef eg ≤ e) :
    ComputableInDegree (fun a => if p a then f a else g a) encIn encOut d e := by
  simpa only [decide_eq_true_eq] using ite_le hc hf hg hd he

private theorem bitsAll_base (p : Bool → Bool) :
    ComputableInDegree (fun word : List Bool => word.all p) encBits encBool 1 0 := by
  have hfold (word : List Bool) (b : Bool) :
      word.foldl (fun b u => b && p u) b = (b && word.all p) := by
    induction word generalizing b with
    | nil => simp
    | cons u us ih => simp [ih, Bool.and_assoc]
  exact ((ComputableInOWithOutput.foldl_bits_finite encBool (fun b u => b && p u)
    true).computableInDegree (DegreeBounded.self : DegreeBounded List.length List.length 1)
    (DegreeBounded.const (d := 0) 0) (by decide)).of_enc_eq fun word => by
      rw [hfold, Bool.true_and]

/-- Whether every bit of a computed raw word passes a fixed test `p`, at requested degrees. -/
@[fun_prop]
theorem bitsAll_le {α : Type*} {encIn : α ↪ List Bool} (p : Bool → Bool) {f : α → List Bool}
    {df ef d e : ℕ} (hf : ComputableInDegree f encIn encBits df ef)
    (hd : max df ef ≤ d) (he : 0 ≤ e) :
    ComputableInDegree (fun a => (f a).all p) encIn encBool d e :=
  ((bitsAll_base p).comp hf).mono (by simp only [Nat.mul_one]; exact hd)
    (by simp only [Nat.mul_zero]; exact he)

/-- Binary addition of computed natural numbers at requested degrees. -/
@[fun_prop]
theorem natAdd_le {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ} {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hg : ComputableInDegree g encIn encNat dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : max ef eg ≤ e) :
    ComputableInDegree (fun a => f a + g a) encIn encNat d e :=
  (natAdd.comp (hf.prod hg)).mono (by simp only [Nat.mul_one]; exact hd)
    (by simp only [Nat.mul_one]; exact he)

/-- Binary predecessor of a computed natural number at requested degrees. -/
@[fun_prop]
theorem natPred_le {α : Type*} {encIn : α ↪ List Bool} {f : α → ℕ} {df ef d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hd : max df ef ≤ d) (he : ef ≤ e) :
    ComputableInDegree (fun a => f a - 1) encIn encNat d e :=
  (natPred.comp hf).mono (by simp only [Nat.mul_one]; exact hd)
    (by simp only [Nat.mul_one]; exact he)

/-- Binary equality of computed natural numbers at requested degrees. -/
@[fun_prop]
theorem natEq_le {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ} {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hg : ComputableInDegree g encIn encNat dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : 0 ≤ e) :
    ComputableInDegree (fun a => decide (f a = g a)) encIn encBool d e :=
  ((boolOut_zero natEq).comp (hf.prod hg)).mono
    (by simp only [Nat.mul_one]; exact hd) (by simp only [Nat.mul_zero]; exact he)

/-- Binary strict inequality of computed natural numbers at requested degrees. -/
@[fun_prop]
theorem natLt_le {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ} {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hg : ComputableInDegree g encIn encNat dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : 0 ≤ e) :
    ComputableInDegree (fun a => decide (f a < g a)) encIn encBool d e :=
  ((boolOut_zero natLt).comp (hf.prod hg)).mono
    (by simp only [Nat.mul_one]; exact hd) (by simp only [Nat.mul_zero]; exact he)

/-- Binary weak inequality of computed natural numbers at requested degrees. -/
@[fun_prop]
theorem natLe_le {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ} {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hg : ComputableInDegree g encIn encNat dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : 0 ≤ e) :
    ComputableInDegree (fun a => decide (f a ≤ g a)) encIn encBool d e :=
  ((boolOut_zero natLe).comp (hf.prod hg)).mono
    (by simp only [Nat.mul_one]; exact hd) (by simp only [Nat.mul_zero]; exact he)

private theorem natSizeUnary_base : ComputableInDegree Nat.size encNat encUnary 1 1 :=
  ((ComputableInOWithOutput.lengthUnary.comp_enc encNat).computableInDegree
    DegreeBounded.self DegreeBounded.self le_rfl).of_enc_eq fun n => by
    rw [encUnary_apply, encUnary_apply, encNat_apply, Nat.size_eq_bits_len]

/-- Binary bit-length `Nat.size` in unary (`encNat → encUnary`) at requested degrees. -/
@[fun_prop]
theorem natSizeUnary_le {α : Type*} {encIn : α ↪ List Bool} {f : α → ℕ} {df ef d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hd : max df ef ≤ d) (he : ef ≤ e) :
    ComputableInDegree (fun a => Nat.size (f a)) encIn encUnary d e :=
  (natSizeUnary_base.comp hf).mono (by simp only [Nat.mul_one]; exact hd)
    (by simp only [Nat.mul_one]; exact he)

private theorem unaryMulConst_base (k : ℕ) :
    ComputableInDegree (fun m : ℕ => k * m) encUnary encUnary 1 1 := by
  induction k with
  | zero =>
    simpa only [Nat.zero_mul] using
      (by degree : ComputableInDegree (fun _ : ℕ => 0) encUnary encUnary 1 1)
  | succ k ih =>
    simpa only [Nat.succ_mul] using
      (by degree : ComputableInDegree (fun m : ℕ => k * m + m) encUnary encUnary 1 1)

/-- Multiplying a unary natural number by a fixed constant `k` at requested degrees. -/
@[fun_prop]
theorem unaryMulConst_le {α : Type*} {encIn : α ↪ List Bool} (k : ℕ) {f : α → ℕ}
    {df ef d e : ℕ} (hf : ComputableInDegree f encIn encUnary df ef)
    (hd : max df ef ≤ d) (he : ef ≤ e) :
    ComputableInDegree (fun a => k * f a) encIn encUnary d e :=
  ((unaryMulConst_base k).comp hf).mono (by simp only [Nat.mul_one]; exact hd)
    (by simp only [Nat.mul_one]; exact he)

private theorem natToUnary_of_le {α : Type*} {encIn : α ↪ List Bool} {f : α → ℕ} {C : ℕ}
    (hf : ComputableInDegree f encIn encNat 1 1)
    (hle : ∀ a, f a ≤ C * (encIn a).length + C) :
    ComputableInDegree f encIn encUnary 1 1 := by
  have hcomp := ComputableInOWithOutput.natToUnary.comp hf.inO_one
  have hbound : DegreeBounded (fun a => (encIn a).length)
      (fun a => (encIn a).length + f a) 1 :=
    ⟨C + 1, fun a => by
      have h1 := hle a
      dsimp only
      rw [pow_one, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
      omega⟩
  exact hcomp.computableInDegree hbound hbound le_rfl

private theorem ofBits_take_bits (n k : ℕ) : ofBits (n.bits.take k) = n % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [ofBits_eq_lsbValue, Cslib.BitString.testBit_lsbValue, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp only [hi, decide_true, Bool.true_and, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hi, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
    rfl
  · rw [decide_eq_false hi, Bool.false_and, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [List.length_take]; omega), Option.getD_none]

private theorem modTwoPowNat_base :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 % 2 ^ p.2) (encProd encNat encUnary) encNat 1 1 := by
  have hofBits : ComputableInDegree ofBits encBits encNat 1 1 :=
    ComputableInOWithOutput.bitsToNat.computableInDegree DegreeBounded.self DegreeBounded.self
      le_rfl
  have htake : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits.take p.2)
      (encProd encNat encUnary) encBits 1 1 :=
    bitsTake.of_encIn_eq (fun p : ℕ × ℕ => (p.1.bits, p.2)) fun _ => rfl
  exact ((hofBits.comp htake).mono (d' := 1) (e' := 1) (by decide) (by decide)).of_enc_eq
    fun p => by simp only [Function.comp_apply, ofBits_take_bits]

/-- Remainder modulo `2 ^ k` (`f a % 2 ^ g a`) for binary `f` and unary `g` at requested degrees. -/
@[fun_prop]
theorem modTwoPowNat_le {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hg : ComputableInDegree g encIn encUnary dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : max ef eg ≤ e) :
    ComputableInDegree (fun a => f a % 2 ^ g a) encIn encNat d e :=
  (modTwoPowNat_base.comp (hf.prod hg)).mono (by simp only [Nat.mul_one]; exact hd)
    (by simp only [Nat.mul_one]; exact he)

private theorem shiftRightNat_base :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 / 2 ^ p.2) (encProd encNat encUnary) encNat 1 1 := by
  have hdrop : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits.drop p.2)
      (encProd encNat encUnary) encBits 1 1 :=
    bitsDrop.of_encIn_eq (fun p : ℕ × ℕ => (p.1.bits, p.2)) fun _ => rfl
  exact hdrop.of_enc_eq fun p => by
    rw [encNat_apply, encBits_apply, ← Nat.shiftRight_eq_div_pow, Nat.bits_shiftRight]

/-- Right shift (`f a / 2 ^ g a`) for binary `f` and unary `g` at requested degrees. -/
@[fun_prop]
theorem shiftRightNat_le {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hg : ComputableInDegree g encIn encUnary dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : max ef eg ≤ e) :
    ComputableInDegree (fun a => f a / 2 ^ g a) encIn encNat d e :=
  (shiftRightNat_base.comp (hf.prod hg)).mono (by simp only [Nat.mul_one]; exact hd)
    (by simp only [Nat.mul_one]; exact he)

private theorem bits_mul_two_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (n * 2 ^ k).bits = List.replicate k false ++ n.bits := by
  induction k with
  | zero => simp only [pow_zero, Nat.mul_one, List.replicate_zero, List.nil_append]
  | succ k ih =>
    have hne : n * 2 ^ k ≠ 0 := Nat.mul_ne_zero hn (Nat.ne_of_gt (by positivity))
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n * 2 ^ k) 2, Nat.bit0_bits _ hne, ih,
      List.replicate_succ, List.cons_append]

private theorem shiftLeftNat_base :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 * 2 ^ p.2) (encProd encNat encUnary) encNat 1 1 := by
  have hc : ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 = 0))
      (encProd encNat encUnary) encBool 1 1 := by
    degree
  have hrep : ComputableInDegree (fun k : ℕ => List.replicate k false) encUnary encBits 1 1 :=
    of_transducer (Internal.WordMachines.mapT fun _ => false) fun k => by
      rw [show (Internal.WordMachines.mapT fun _ => false).q₀ = () from rfl,
        Internal.WordMachines.mapT_run, encUnary_apply, encBits_apply, List.map_replicate]
  let encPos := (Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.1 = 0) = false).trans
    (encProd encNat encUnary)
  have hpos_rep : ComputableInDegree (fun q : {p : ℕ × ℕ // decide (p.1 = 0) = false} =>
      List.replicate q.val.2 false) encPos encBits 1 1 :=
    (hrep.comp ((snd encNat encUnary).restrict _)).mono (d' := 1) (e' := 1) (by decide) (by decide)
  have hpos_x : ComputableInDegree (fun q : {p : ℕ × ℕ // decide (p.1 = 0) = false} => q.val.1)
      encPos encNat 1 1 :=
    (fst encNat encUnary).restrict _
  have hpos : ComputableInDegree ((fun p : ℕ × ℕ => p.1 * 2 ^ p.2) ∘ Subtype.val)
      encPos encNat 1 1 :=
    (hpos_rep.append hpos_x fun q => by
      have hne : q.val.1 ≠ 0 := by
        have hq := q.property
        simp only [decide_eq_false_iff_not] at hq
        exact hq
      rw [Function.comp_apply, encNat_apply, encBits_apply, encNat_apply,
        bits_mul_two_pow hne]).mono (d' := 1) (e' := 1) (by decide) (by decide)
  have hzero : ComputableInDegree ((fun _ : ℕ × ℕ => (0 : ℕ)) ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.1 = 0) = true).trans
        (encProd encNat encUnary)) encNat 1 0 :=
    (const 0).restrict _
  have hite := (hc.ite hzero hpos).mono (d' := 1) (e' := 1) (by decide) (by decide)
  exact hite.of_enc_eq fun p => by
    by_cases hp : p.1 = 0 <;> simp only [hp, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, Nat.zero_mul]

/-- Left shift (`f a * 2 ^ g a`) for binary `f` and unary `g` at requested degrees. -/
@[fun_prop]
theorem shiftLeftNat_le {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hg : ComputableInDegree g encIn encUnary dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : max ef eg ≤ e) :
    ComputableInDegree (fun a => f a * 2 ^ g a) encIn encNat d e :=
  (shiftLeftNat_base.comp (hf.prod hg)).mono (by simp only [Nat.mul_one]; exact hd)
    (by simp only [Nat.mul_one]; exact he)

private theorem natTestBit_base :
    ComputableInDegree (fun p : ℕ × ℕ => p.1.testBit p.2) (encProd encNat encNat) encBool 1 0 := by
  have hlenNat : ComputableInDegree (fun l : List Bool => l.length) encBits encNat 1 1 :=
    ComputableInOWithOutput.lengthNat.computableInDegree DegreeBounded.self DegreeBounded.self
      le_rfl
  have hbitsA : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits)
      (encProd encNat encNat) encBits 1 1 :=
    (fst encNat encNat).of_enc_eq fun _ => rfl
  have hlenA : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits.length)
      (encProd encNat encNat) encNat 1 1 :=
    (hlenNat.comp hbitsA).mono (d' := 1) (e' := 1) (by decide) (by decide)
  have hc : ComputableInDegree (fun p : ℕ × ℕ => decide (p.2 < p.1.bits.length))
      (encProd encNat encNat) encBool 1 1 := by
    degree
  let S := {p : ℕ × ℕ // decide (p.2 < p.1.bits.length) = true}
  let encS : S ↪ List Bool :=
    (Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.2 < p.1.bits.length) = true).trans
      (encProd encNat encNat)
  have hb_unary : ComputableInDegree (fun q : S => q.val.2) encS encUnary 1 1 :=
    natToUnary_of_le (C := 1) ((snd encNat encNat).restrict _) fun q => by
      have hlt : q.val.2 < q.val.1.bits.length := of_decide_eq_true q.property
      have hlen : q.val.1.bits.length ≤ (encProd encNat encNat q.val).length := by
        enc_len [encNat_apply]
      change q.val.2 ≤ 1 * (encProd encNat encNat q.val).length + 1
      omega
  have hthen : ComputableInDegree
      ((fun p : ℕ × ℕ => (p.1.bits.drop p.2).headD false) ∘ Subtype.val) encS encBool 1 1 := by
    have hdrop : ComputableInDegree (fun q : S => q.val.1.bits.drop q.val.2) encS encBits 1 1 :=
      (bitsDrop.comp ((hbitsA.restrict _).prod hb_unary)).mono
        (d' := 1) (e' := 1) (by decide) (by decide)
    exact (((headD (enc₁ := encBool) (enc := encBits) false).comp hdrop).mono
      (d' := 1) (e' := 1) (by decide) (by decide)).of_enc_eq fun _ => rfl
  have helse : ComputableInDegree ((fun _ : ℕ × ℕ => false) ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.2 < p.1.bits.length) = false).trans
        (encProd encNat encNat)) encBool 1 0 :=
    (const false).restrict _
  have hite := boolOut_zero ((hc.ite hthen helse).mono (d' := 1) (e' := 1) (by decide) (by decide))
  refine hite.of_enc_eq fun ⟨a, b⟩ => ?_
  congr 1
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  change a.bits[b]?.getD false = _
  by_cases hlt : b < a.bits.length
  · rw [decide_eq_true hlt, ite_eq_left rfl, List.headD_eq_head?_getD, List.head?_drop]
  · rw [decide_eq_false hlt, ite_eq_right (by decide),
      List.getElem?_eq_none (Nat.not_lt.mp hlt), Option.getD_none]

/-- Binary `Nat.testBit` (`(f a).testBit (g a)`) at requested degrees. -/
@[fun_prop]
theorem natTestBit_le {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    {df ef dg eg d e : ℕ}
    (hf : ComputableInDegree f encIn encNat df ef)
    (hg : ComputableInDegree g encIn encNat dg eg)
    (hd : max (max df dg) (max ef eg) ≤ d) (he : 0 ≤ e) :
    ComputableInDegree (fun a => (f a).testBit (g a)) encIn encBool d e :=
  (natTestBit_base.comp (hf.prod hg)).mono (by simp only [Nat.mul_one]; exact hd)
    (by simp only [Nat.mul_zero]; exact he)

end Turing.MultiTapeTM.ComputableInDegree
