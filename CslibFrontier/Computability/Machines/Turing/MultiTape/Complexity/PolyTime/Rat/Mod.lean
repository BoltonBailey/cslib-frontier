/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time modular reduction and denominator coprimality on rationals

Shared scalar modular reduction `Turing.MultiTapeTM.ratToMod` for reducing rational numbers
`q : ℚ` modulo a runtime natural modulus `m` via `Turing.MultiTapeTM.BinaryGcd.modInv`, together
with its exact `ZMod m` correspondence (`ratToMod_eq_val`, `natCast_ratToMod`) and polynomial-time
certificates for both binary (`encNat`) and unary (`encUnary`) moduli.

## Main definitions

* `Turing.MultiTapeTM.ratToMod`: modular reduction `(q.num mod m) * q.den⁻¹ mod m` in `ℕ` using
  `BinaryGcd.modInv`.

## Main results

* `Turing.MultiTapeTM.ratToMod_zero`, `Turing.MultiTapeTM.ratToMod_lt`: zero preservation and
  canonical range bound `< m`.
* `Turing.MultiTapeTM.ratToMod_eq_val`, `Turing.MultiTapeTM.natCast_ratToMod`: exact agreement with
  `(q.num : ZMod m) * (q.den : ZMod m)⁻¹` whenever `Nat.Coprime q.den m`.
* `Turing.MultiTapeTM.ComputableInPolyTime.ratToMod_binary`, `.ratToMod_binary'`,
  `.ratToMod_unary`, `.ratToMod_unary'`: polynomial-time certificates for `ratToMod` under binary
  and unary moduli.
* `Turing.MultiTapeTM.ComputableInPolyTime.ratDenCoprime_binary`, `.ratDenCoprime_binary'`,
  `.ratDenCoprime_unary`, `.ratDenCoprime_unary'`: polynomial-time denominator coprimality checks
  `decide (Nat.gcd q.den m = 1)` under binary and unary moduli.
* `Turing.MultiTapeTM.ComputableInPolyTime.modInv_unary`, `.modInv_unary'`: polynomial-time
  modular inverse `BinaryGcd.modInv a (max p 1)` under unary encodings via bounded conversion.
-/

public section

namespace Turing.MultiTapeTM

/-- Reduce a rational number `q : ℚ` modulo `m : ℕ` as `(q.num mod m) * q.den⁻¹ mod m` using
`BinaryGcd.modInv`. -/
@[expose] def ratToMod (m : ℕ) (q : ℚ) : ℕ :=
  ((q.num % (m : ℤ)).toNat * BinaryGcd.modInv q.den m) % m

/-- `ratToMod m 0 = 0`. -/
theorem ratToMod_zero (m : ℕ) : ratToMod m 0 = 0 := by
  simp [ratToMod]

/-- For every positive modulus `m`, `ratToMod m q < m`. -/
theorem ratToMod_lt {m : ℕ} (hm : 0 < m) (q : ℚ) : ratToMod m q < m :=
  Nat.mod_lt _ hm

/-- For `NeZero m` and `Nat.Coprime q.den m`, `ratToMod m q` equals the canonical natural-number
representative `((q.num : ZMod m) * (q.den : ZMod m)⁻¹).val`. -/
theorem ratToMod_eq_val {m : ℕ} [NeZero m] {q : ℚ} (hcop : Nat.Coprime q.den m) :
    ratToMod m q = ((q.num : ZMod m) * (q.den : ZMod m)⁻¹).val := by
  rw [ratToMod, ← ZMod.val_intCast, Int.toNat_natCast,
    BinaryGcd.modInv_eq_zmod_inv_val (NeZero.pos m) hcop, ZMod.val_mul]

/-- For `NeZero m` and `Nat.Coprime q.den m`, `ratToMod m q` casts to
`(q.num : ZMod m) * (q.den : ZMod m)⁻¹` in `ZMod m`. -/
theorem natCast_ratToMod {m : ℕ} [NeZero m] {q : ℚ} (hcop : Nat.Coprime q.den m) :
    (ratToMod m q : ZMod m) = (q.num : ZMod m) * (q.den : ZMod m)⁻¹ := by
  rw [ratToMod_eq_val hcop, ZMod.natCast_zmod_val]

namespace ComputableInPolyTime

attribute [local fun_prop] binary_mod' binary_gcd' binary_modInv' in
/-- Reducing a binary rational `q` modulo a binary natural `m` is computable in polynomial time. -/
@[fun_prop]
theorem ratToMod_binary :
    ComputableInPolyTime (fun p : ℕ × ℚ => ratToMod p.1 p.2) (encProd encNat encRat) encNat := by
  polytime [ratToMod]

/-- Composition rule for `ratToMod` with binary modulus and binary rational inputs. -/
@[fun_prop]
theorem ratToMod_binary' {α : Type} {encIn : α ↪ List Bool} {m : α → ℕ} {q : α → ℚ}
    (hm : ComputableInPolyTime m encIn encNat) (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => ratToMod (m x) (q x)) encIn encNat :=
  ratToMod_binary.comp (hm.prod hq)

/-- Reducing a binary rational `q` modulo `max p 1` with unary `p` and unary output is computable
in polynomial time via bounded binary-to-unary conversion. -/
@[fun_prop]
theorem ratToMod_unary :
    ComputableInPolyTime (fun x : ℕ × ℚ => ratToMod (max x.1 1) x.2)
      (encProd encUnary encRat) encUnary := by
  have hmax_un : ComputableInPolyTime (fun x : ℕ × ℚ => max x.1 1)
      (encProd encUnary encRat) encUnary := by
    polytime
  have hbin : ComputableInPolyTime (fun x : ℕ × ℚ => ratToMod (max x.1 1) x.2)
      (encProd encUnary encRat) encNat :=
    ratToMod_binary' (unary_to_binary.comp hmax_un) (snd encUnary encRat)
  exact binary_to_unary_bounded hbin hmax_un fun x =>
    (ratToMod_lt (by omega : 0 < max x.1 1) x.2).le

/-- Composition rule for `ratToMod (max p 1) q` with unary modulus and unary output. -/
@[fun_prop]
theorem ratToMod_unary' {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {q : α → ℚ}
    (hp : ComputableInPolyTime p encIn encUnary) (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => ratToMod (max (p x) 1) (q x)) encIn encUnary :=
  ratToMod_unary.comp (hp.prod hq)

attribute [local fun_prop] binary_gcd' in
/-- Testing denominator coprimality `decide (Nat.gcd q.den m = 1)` for a binary modulus `m` is
computable in polynomial time. -/
@[fun_prop]
theorem ratDenCoprime_binary :
    ComputableInPolyTime (fun p : ℕ × ℚ => decide (Nat.gcd p.2.den p.1 = 1))
      (encProd encNat encRat) encBool := by
  polytime

/-- Composition rule for denominator coprimality `decide (Nat.gcd q.den m = 1)` with binary `m`. -/
@[fun_prop]
theorem ratDenCoprime_binary' {α : Type} {encIn : α ↪ List Bool} {m : α → ℕ} {q : α → ℚ}
    (hm : ComputableInPolyTime m encIn encNat) (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => decide (Nat.gcd (q x).den (m x) = 1)) encIn encBool :=
  ratDenCoprime_binary.comp (hm.prod hq)

/-- Testing denominator coprimality `decide (Nat.gcd q.den p = 1)` for a unary modulus `p` is
computable in polynomial time. -/
@[fun_prop]
theorem ratDenCoprime_unary :
    ComputableInPolyTime (fun x : ℕ × ℚ => decide (Nat.gcd x.2.den x.1 = 1))
      (encProd encUnary encRat) encBool :=
  ratDenCoprime_binary' (unary_to_binary.comp (fst encUnary encRat)) (snd encUnary encRat)

/-- Composition rule for denominator coprimality `decide (Nat.gcd q.den p = 1)` with unary `p`. -/
@[fun_prop]
theorem ratDenCoprime_unary' {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {q : α → ℚ}
    (hp : ComputableInPolyTime p encIn encUnary) (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => decide (Nat.gcd (q x).den (p x) = 1)) encIn encBool :=
  ratDenCoprime_unary.comp (hp.prod hq)

/-- Computing `BinaryGcd.modInv a (max p 1)` with unary inputs and unary output is computable in
polynomial time via bounded binary-to-unary conversion. -/
@[fun_prop]
theorem modInv_unary :
    ComputableInPolyTime (fun x : ℕ × ℕ => BinaryGcd.modInv x.1 (max x.2 1))
      (encProd encUnary encUnary) encUnary := by
  have hmax_un : ComputableInPolyTime (fun x : ℕ × ℕ => max x.2 1)
      (encProd encUnary encUnary) encUnary := by
    polytime
  have hbin : ComputableInPolyTime (fun x : ℕ × ℕ => BinaryGcd.modInv x.1 (max x.2 1))
      (encProd encUnary encUnary) encNat :=
    binary_modInv' (unary_to_binary.comp (fst encUnary encUnary)) (unary_to_binary.comp hmax_un)
  exact binary_to_unary_bounded hbin hmax_un fun x =>
    (BinaryGcd.modInv_lt (by omega : 0 < max x.2 1)).le

/-- Composition rule for unary `BinaryGcd.modInv a (max p 1)`. -/
@[fun_prop]
theorem modInv_unary' {α : Type} {encIn : α ↪ List Bool} {a p : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => BinaryGcd.modInv (a x) (max (p x) 1)) encIn encUnary :=
  modInv_unary.comp (ha.prod hp)

end ComputableInPolyTime

end Turing.MultiTapeTM
