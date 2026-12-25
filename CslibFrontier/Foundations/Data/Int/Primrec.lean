/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/Primrec/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Computability.Primrec.Basic

/-!
# Primitive recursiveness of integer operations

## Main results

* `Cslib.ForMathlib.Primrec.int_natCast`: casting `ℕ → ℤ` is primitive recursive.
* `Cslib.ForMathlib.Primrec.int_neg`: integer negation is primitive recursive.
* `Cslib.ForMathlib.Primrec.int_sub`: integer subtraction is primitive recursive.
-/

public section

namespace Cslib.ForMathlib.Primrec

/-- Casting a natural number to `ℤ` is primitive recursive. -/
theorem int_natCast : Primrec (Nat.cast : ℕ → ℤ) :=
  _root_.Primrec.encode_iff.mp
    ((_root_.Primrec.nat_mul.comp (.const 2) .id).of_eq fun _ => rfl)

/-- Integer negation is primitive recursive. -/
theorem int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  refine _root_.Primrec.encode_iff.mp (_root_.Primrec.of_eq (f := fun z : ℤ =>
    if Encodable.encode z = 0 then 0 else
      bif (Encodable.encode z).bodd then Encodable.encode z + 1 else Encodable.encode z - 1)
    ?_ fun z => ?_)
  · exact _root_.Primrec.ite
      (_root_.Primrec.eq.comp _root_.Primrec.encode (.const 0))
      (.const 0)
      (_root_.Primrec.cond (_root_.Primrec.nat_bodd.comp _root_.Primrec.encode)
        (_root_.Primrec.succ.comp _root_.Primrec.encode)
        (_root_.Primrec.pred.comp _root_.Primrec.encode))
  · cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
        change (if 2 * (k + 1) = 0 then 0 else
          bif (2 * (k + 1)).bodd then 2 * (k + 1) + 1 else 2 * (k + 1) - 1) = 2 * k + 1
        have hb : (2 * (k + 1)).bodd = false := by simp
        simp [hb]
        omega
    | negSucc k =>
      change (if 2 * k + 1 = 0 then 0 else
        bif (2 * k + 1).bodd then 2 * k + 1 + 1 else 2 * k + 1 - 1) = 2 * (k + 1)
      simp
      omega

private theorem int_toNat : Primrec Int.toNat := by
  refine (_root_.Primrec.cond (_root_.Primrec.nat_bodd.comp _root_.Primrec.encode)
    (.const 0) (_root_.Primrec.nat_div2.comp _root_.Primrec.encode)).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    change (bif (2 * n).bodd then 0 else (2 * n).div2) = n
    have hb : (2 * n).bodd = false := by simp
    simp [hb, Nat.div2_val]
  | negSucc k =>
    change (bif (2 * k + 1).bodd then 0 else (2 * k + 1).div2) = 0
    simp

private theorem natCast_sub_natCast : Primrec₂ fun a b : ℕ => (a : ℤ) - b := by
  refine _root_.Primrec.encode_iff.mp (_root_.Primrec.of_eq (f := fun p : ℕ × ℕ =>
    if p.2 ≤ p.1 then 2 * (p.1 - p.2) else 2 * (p.2 - p.1 - 1) + 1) ?_ fun ⟨a, b⟩ => ?_)
  · have hsub : Primrec fun p : ℕ × ℕ => p.2 - p.1 := _root_.Primrec.nat_sub.comp .snd .fst
    exact _root_.Primrec.ite (_root_.Primrec.nat_le.comp .snd .fst)
      (_root_.Primrec.nat_mul.comp (.const 2) (_root_.Primrec.nat_sub.comp .fst .snd))
      (_root_.Primrec.succ.comp (_root_.Primrec.nat_mul.comp (.const 2)
        (_root_.Primrec.nat_sub.comp hsub (.const 1))))
  · dsimp only
    split_ifs with h
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      have hsub : ((b + c : ℕ) : ℤ) - (b : ℤ) = (c : ℤ) := by omega
      rw [Nat.add_sub_cancel_left, hsub]
      rfl
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp h)
      have : (a : ℤ) - ((a + c + 1 : ℕ) : ℤ) = Int.negSucc c := by
        rw [Int.negSucc_eq]
        omega
      rw [this, show a + c + 1 - a - 1 = c by omega]
      rfl

/-- Integer subtraction is primitive recursive. -/
theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  refine (natCast_sub_natCast.comp
    (_root_.Primrec.nat_add.comp (int_toNat.comp .fst) (int_toNat.comp (int_neg.comp .snd)))
    (_root_.Primrec.nat_add.comp (int_toNat.comp (int_neg.comp .fst))
      (int_toNat.comp .snd))).of_eq fun ⟨x, y⟩ => ?_
  dsimp only
  omega

end Cslib.ForMathlib.Primrec
