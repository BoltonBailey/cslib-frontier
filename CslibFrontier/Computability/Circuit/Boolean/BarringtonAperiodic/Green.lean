/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.AperiodicMonoid
import Mathlib.Algebra.Group.Opposite
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Elementary finite semigroup Green's relations and trivial `H`-classes

Elementary finite semigroup structure lemmas underlying the ideal-stratified forward simulation in
the Barrington–Thérien characterization of `AC⁰` [BarringtonTherien1988]:

* In any finite monoid, equal two-sided ideals plus left (or right) divisibility force equal
  principal left (or right) ideals (`green_left_eq_of_ideal_eq_and_dvd`,
  `green_right_eq_of_ideal_eq_and_dvd`).
* In any aperiodic monoid, Green's `H`-classes are singletons
  (`hClass_subsingleton_of_isAperiodic`).

## Main results

* `Cslib.BranchingPrograms.green_left_eq_of_ideal_eq_and_dvd`,
  `Cslib.BranchingPrograms.green_right_eq_of_ideal_eq_and_dvd`: finite semigroup one-sided ideal
  stabilization inside a two-sided `J`-class.
* `Cslib.BranchingPrograms.hClass_subsingleton_of_isAperiodic`: triviality of Green's `H`-classes
  in an aperiodic monoid.

## References

* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of NC¹*,
  JACM 35(4):941–952, 1988][BarringtonTherien1988]
-/

public section

namespace Cslib.BranchingPrograms

variable {M : Type*} [Monoid M]

/-- Every element of a finite monoid has a positive idempotent power `b ^ k * b ^ k = b ^ k`. -/
private theorem exists_idempotent_pow [Finite M] (b : M) :
    ∃ k : ℕ, 0 < k ∧ b ^ k * b ^ k = b ^ k := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => b ^ (n + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  let p : ℕ := j - i
  have hstep (n : ℕ) (hn : i + 1 ≤ n) : b ^ (n + p) = b ^ n := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show i + 1 + r + p = j + 1 + r by omega, pow_add, ← hij, ← pow_add]
  have hmul (t n : ℕ) (hn : i + 1 ≤ n) : b ^ (n + t * p) = b ^ n := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, hstep (n + t * p) (by omega), ih]
  refine ⟨(i + 1) * p, Nat.mul_pos (Nat.succ_pos i) (by omega), ?_⟩
  rw [← pow_add]
  exact hmul (i + 1) ((i + 1) * p) (Nat.le_mul_of_pos_right (i + 1) (by omega))

/-- **Finite semigroup left-ideal stabilization (`J`-class + left divisibility ⇒ `L`-class)**:
if `x` is a left multiple of `y` and `x, y` generate the same two-sided ideal in a finite monoid,
then `x` and `y` generate the same principal left ideal. -/
theorem green_left_eq_of_ideal_eq_and_dvd [Finite M] {x y : M}
    (hleft : ∃ u : M, x = u * y)
    (hideal : ∀ m : M, (∃ a b : M, m = a * x * b) ↔ (∃ a b : M, m = a * y * b)) :
    ∀ m : M, (∃ u : M, m = u * x) ↔ (∃ u : M, m = u * y) := by
  obtain ⟨u, hux⟩ := hleft
  obtain ⟨a, b, hyab⟩ := (hideal y).2 ⟨1, 1, by simp⟩
  let c : M := a * u
  have hcyb : c * y * b = y := by rw [show c * y = a * x by simp [c, hux, mul_assoc], ← hyab]
  have hpow (k : ℕ) : c ^ k * y * b ^ k = y := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc c ^ (k + 1) * y * b ^ (k + 1)
          = c ^ k * (c * y * b) * b ^ k := by
            rw [pow_succ, pow_succ']
            simp only [mul_assoc]
        _ = y := by rw [hcyb, ih]
  obtain ⟨k, hk_pos, hbk⟩ := exists_idempotent_pow b
  have hyb : y * b ^ k = y := by
    rw [← hpow k, mul_assoc, mul_assoc, hbk, ← mul_assoc, hpow k]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hwy : y = (c ^ k' * a) * x := by
    calc y = c ^ (k' + 1) * y * b ^ (k' + 1) := (hpow (k' + 1)).symm
      _ = (c ^ k' * a) * (x * b ^ (k' + 1)) := by
        rw [pow_succ]
        simp only [c, hux, mul_assoc]
      _ = (c ^ k' * a) * x := by
        rw [show x * b ^ (k' + 1) = x by rw [hux, mul_assoc, ← Nat.succ_eq_add_one, hyb]]
  exact fun m => ⟨fun ⟨t, ht⟩ => ⟨t * u, by rw [ht, hux, mul_assoc]⟩,
    fun ⟨t, ht⟩ => ⟨t * (c ^ k' * a), by rw [ht, hwy, ← mul_assoc]⟩⟩

/-- **Finite semigroup right-ideal stabilization (`J`-class + right divisibility ⇒ `R`-class)**:
dual of `green_left_eq_of_ideal_eq_and_dvd`. -/
theorem green_right_eq_of_ideal_eq_and_dvd [Finite M] {x y : M}
    (hright : ∃ v : M, x = y * v)
    (hideal : ∀ m : M, (∃ a b : M, m = a * x * b) ↔ (∃ a b : M, m = a * y * b)) :
    ∀ m : M, (∃ v : M, m = x * v) ↔ (∃ v : M, m = y * v) := by
  obtain ⟨v, hv⟩ := hright
  have : Finite Mᵐᵒᵖ := Finite.of_equiv M MulOpposite.opEquiv
  have hop_ideal (z m : Mᵐᵒᵖ) :
      (∃ a b : Mᵐᵒᵖ, m = a * z * b) ↔ ∃ a b : M, m.unop = a * z.unop * b := by
    refine ⟨fun ⟨a, b, h⟩ =>
        ⟨b.unop, a.unop, by simpa [mul_assoc] using congrArg MulOpposite.unop h⟩,
      fun ⟨a, b, h⟩ => ⟨MulOpposite.op b, MulOpposite.op a,
        MulOpposite.unop_injective (by simpa [mul_assoc] using h)⟩⟩
  have hL := green_left_eq_of_ideal_eq_and_dvd (M := Mᵐᵒᵖ)
    (x := MulOpposite.op x) (y := MulOpposite.op y)
    ⟨MulOpposite.op v, by rw [hv, MulOpposite.op_mul]⟩
    (fun m => by
      rw [hop_ideal, hop_ideal, MulOpposite.unop_op, MulOpposite.unop_op]
      exact hideal _)
  have hop_left (z m : M) :
      (∃ v : M, m = z * v) ↔ ∃ u : Mᵐᵒᵖ, MulOpposite.op m = u * MulOpposite.op z :=
    ⟨fun ⟨v, hv⟩ => ⟨MulOpposite.op v, by rw [hv, MulOpposite.op_mul]⟩,
      fun ⟨u, hu⟩ => ⟨u.unop, by simpa using congrArg MulOpposite.unop hu⟩⟩
  intro m
  rw [hop_left, hop_left]
  exact hL (MulOpposite.op m)

/-- **`H`-class triviality for aperiodic monoids** [BarringtonTherien1988]:
in an aperiodic monoid, two elements generating the same principal left ideal and the same
principal right ideal are equal. -/
theorem hClass_subsingleton_of_isAperiodic (hM : IsAperiodicMonoid M) {x y : M}
    (hL : ∀ m : M, (∃ u : M, m = u * x) ↔ (∃ u : M, m = u * y))
    (hR : ∀ m : M, (∃ v : M, m = x * v) ↔ (∃ v : M, m = y * v)) :
    x = y := by
  obtain ⟨u, hux⟩ := (hL x).1 ⟨1, (one_mul x).symm⟩
  obtain ⟨u', hu'y⟩ := (hL y).2 ⟨1, (one_mul y).symm⟩
  obtain ⟨v', hv'x⟩ := (hR x).1 ⟨1, (mul_one x).symm⟩
  have hcomm (k : ℕ) : u ^ k * y = y * v' ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, ← hux, hv'x, pow_succ', mul_assoc]
  have hstep (k : ℕ) : u' * (u ^ (k + 1) * y) = u ^ k * y := by
    rw [pow_succ', mul_assoc, hcomm k, ← mul_assoc u, ← hux, ← mul_assoc, ← hu'y, ← hcomm k]
  have hcancel (t k : ℕ) : u' ^ t * (u ^ (t + k) * y) = u ^ k * y := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, mul_assoc, show t + 1 + k = t + k + 1 by omega, hstep (t + k), ih]
  obtain ⟨t, ht⟩ := hM u
  calc x = u ^ 1 * y := by rw [pow_one, ← hux]
    _ = u' ^ t * (u ^ (t + 1) * y) := (hcancel t 1).symm
    _ = u' ^ t * (u ^ (t + 0) * y) := by rw [ht, Nat.add_zero]
    _ = u ^ 0 * y := hcancel t 0
    _ = y := by rw [pow_zero, one_mul]

end Cslib.BranchingPrograms
