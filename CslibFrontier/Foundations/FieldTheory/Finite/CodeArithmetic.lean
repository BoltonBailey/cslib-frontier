/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Karn Seth, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Tactic.NatLog

/-!
# Kernel arithmetic on binary polynomial codes

A natural number `m` codes the binary polynomial `Cslib.polyOfCode m`, whose coefficient of
`X ^ i` is bit `i` of `m`; addition is `xor`, multiplication by `X ^ k` a left shift
(`Cslib.polyOfCode_xor`, `Cslib.polyOfCode_shiftLeft`), and the degree of a nonzero code is
`Nat.log2`. These operations are evaluated by the kernel with GMP, so this file adds the
remainder and the modular power of codes as loops that `decide +kernel` runs fast, each with its
meaning in `(ZMod 2)[X]`.

The loops are structural recursions on an explicit number of rounds (*fuel*), since the kernel does
not unfold well-founded recursion such as `Cslib.clmul`'s. `Cslib.clmulFuel` takes the fuel from
its caller, and computes `Cslib.clmul` only when the fuel is large enough
(`Cslib.clmulFuel_eq_clmul`; with no fuel, `clmulFuel 0 1 1 = 0`). The wrappers
`Cslib.mulCode`, `Cslib.modCode` and `Cslib.powModCode` choose fuel that suffices for every
argument.

**Relation to `BinaryPolynomial.lean`.** `Cslib.modBits` and `Cslib.modMulBits` in
`CslibFrontier/Foundations/FieldTheory/Finite/BinaryPolynomial.lean` already compute remainders
and products modulo a binary polynomial, on coefficient lists (`List Bool`), one list operation
per coefficient. The codes here keep the whole polynomial in one natural number, so that a
reduction step is one `xor` and one shift, which the kernel performs with GMP on the whole number
at once. The order checks of `Cslib.checkOrder` reduce modulo polynomials of degree `23` in the
tests, with powers up to `2 ^ 23 - 1`. The two representations are not unified here; `modBits`
keeps its clients.

## Main definitions

* `Cslib.clmulFuel`: carryless multiplication by structural recursion.
* `Cslib.mulCode`, `Cslib.modCode`, `Cslib.powModCode`: product, remainder and modular power of
  codes.

## Main results

* `Cslib.clmulFuel_eq_clmul`: enough rounds compute `Cslib.clmul`.
* `Cslib.polyOfCode_modCode`: `modCode` is the remainder `Polynomial.modByMonic`.
* `Cslib.mk_polyOfCode_powModCode`, `Cslib.powModCode_eq_one_iff`: `powModCode b e p` is
  `b ^ e` modulo `p`, and it is `1` exactly when `b ^ e = 1` in `AdjoinRoot (polyOfCode p)`.
* `Cslib.BinaryField.val_equivFin_zero`, `Cslib.BinaryField.val_equivFin_one` and
  `Cslib.BinaryField.val_equivFin_root`: coordinates of zero, one and the residue of `X`.
  The last has code 2 only in degrees above one.
* `Cslib.BinaryField.val_equivFin_add`, `Cslib.BinaryField.val_equivFin_mul` and
  `Cslib.BinaryField.val_equivFin_pow`: field operations in polynomial coordinates.
  `Cslib.BinaryField.val_equivFin_mul_root` specializes multiplication by the root to
  one left shift and a conditional XOR.
  `Cslib.BinaryField.val_equivFin_mul_of_reduce` also permits specialized reduction algorithms.
  The addition and general reduction lemmas come from `RabinCertificate`.
-/

@[expose] public section

namespace Cslib

open Polynomial

/-- Carryless multiplication in `fuel` rounds, by structural recursion so that the kernel
evaluates it. -/
def clmulFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if b = 0 then 0
    else (if b % 2 = 1 then a else 0) ^^^ (clmulFuel fuel a (b / 2) <<< 1)

/-- `clmulFuel fuel a b` agrees with `clmul a b` whenever `b < 2 ^ fuel`. -/
theorem clmulFuel_eq_clmul : ∀ (fuel a b : ℕ), b < 2 ^ fuel → clmulFuel fuel a b = clmul a b
  | 0, a, b, hb => by
    have hb0 : b = 0 := by omega
    subst hb0
    simp [clmulFuel]
  | fuel + 1, a, b, hb => by
    rcases eq_or_ne b 0 with rfl | hne
    · simp [clmulFuel]
    · have hb_div : b / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hb
        omega
      rw [clmulFuel, clmul, ite_eq_right hne, ite_eq_right hne,
        clmulFuel_eq_clmul fuel a (b / 2) hb_div]

/-- **The carryless product** of two codes, with enough rounds for `b`. -/
def mulCode (a b : ℕ) : ℕ := clmulFuel (b.log2 + 1) a b

/-- `mulCode` is the product of polynomials. -/
theorem polyOfCode_mulCode (a b : ℕ) :
    polyOfCode (mulCode a b) = polyOfCode a * polyOfCode b := by
  rw [mulCode, clmulFuel_eq_clmul _ _ _ Nat.lt_log2_self, polyOfCode_clmul]

private theorem testBit_eq_false_of_log2_lt {m i : ℕ} (h : m.log2 < i) : m.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right two_pos h))

/-! ### Remainder -/

/-- The remainder in `fuel` rounds: while `a` has degree at least that of `p`, cancel its leading
term by adding a shift of `p`. -/
def modCodeAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, p =>
    if a < 2 ^ p.log2 then a else modCodeAux fuel (a ^^^ (p <<< (a.log2 - p.log2))) p

/-- **The remainder** of the code `a` modulo the code `p`. -/
def modCode (a p : ℕ) : ℕ := modCodeAux (a.log2 + 1) a p

/-- Cancelling the leading term lowers the degree: XOR with the code `p` shifted to the leading
position of `a` leaves a code of degree below that of `a`. This is one step of binary long
division. -/
theorem xor_shiftLeft_lt {a p : ℕ} (hp : p ≠ 0) (ha : 2 ^ p.log2 ≤ a) :
    a ^^^ (p <<< (a.log2 - p.log2)) < 2 ^ a.log2 := by
  have ha0 : a ≠ 0 := by have := Nat.one_le_two_pow (n := p.log2); omega
  have hle : p.log2 ≤ a.log2 := (Nat.le_log2 ha0).2 ha
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · rw [Nat.testBit_log2 ha0, show a.log2 - (a.log2 - p.log2) = p.log2 by omega,
      Nat.testBit_log2 hp]
    simp
  · rw [testBit_eq_false_of_log2_lt hi]
    by_cases hk : a.log2 - p.log2 ≤ i
    · rw [testBit_eq_false_of_log2_lt (show p.log2 < i - (a.log2 - p.log2) by omega)]
      simp
    · simp [hk]

private theorem modCodeAux_lt {p : ℕ} (hp : p ≠ 0) (fuel : ℕ) :
    ∀ a, a < 2 ^ (fuel + p.log2) → modCodeAux fuel a p < 2 ^ p.log2 := by
  induction fuel with
  | zero => intro a ha; simpa [modCodeAux] using ha
  | succ fuel ih =>
    intro a ha
    rw [modCodeAux]
    split_ifs with h
    · exact h
    · have ha0 : a ≠ 0 := by have := Nat.one_le_two_pow (n := p.log2); omega
      have : a.log2 < fuel + 1 + p.log2 := by nat_log
      have := xor_shiftLeft_lt hp (by omega : 2 ^ p.log2 ≤ a)
      exact ih _ (by nat_log)

private theorem dvd_modCodeAux (p fuel : ℕ) :
    ∀ a, polyOfCode p ∣ polyOfCode (modCodeAux fuel a p) - polyOfCode a := by
  induction fuel with
  | zero => intro a; simp [modCodeAux]
  | succ fuel ih =>
    intro a
    rw [modCodeAux]
    split_ifs
    · simp
    · have h := ih (a ^^^ (p <<< (a.log2 - p.log2)))
      rw [polyOfCode_xor, polyOfCode_shiftLeft] at h
      rw [show polyOfCode (modCodeAux fuel (a ^^^ (p <<< (a.log2 - p.log2))) p) - polyOfCode a =
          (polyOfCode (modCodeAux fuel (a ^^^ (p <<< (a.log2 - p.log2))) p) -
            (polyOfCode a + X ^ (a.log2 - p.log2) * polyOfCode p)) +
            X ^ (a.log2 - p.log2) * polyOfCode p by ring]
      exact dvd_add h (dvd_mul_left _ _)

/-- The remainder is reduced: below `2 ^ p.log2`, so of degree below that of `p`. -/
theorem modCode_lt {p : ℕ} (hp : p ≠ 0) (a : ℕ) : modCode a p < 2 ^ p.log2 :=
  modCodeAux_lt hp _ a (by nat_log)

/-- The remainder differs from `a` by a multiple of `p`. -/
theorem dvd_polyOfCode_modCode_sub (a p : ℕ) :
    polyOfCode p ∣ polyOfCode (modCode a p) - polyOfCode a :=
  dvd_modCodeAux p _ a

/-- A code of degree below that of `p` is its own remainder. -/
theorem modCode_of_lt {a p : ℕ} (ha : a < 2 ^ p.log2) : modCode a p = a := by
  rw [modCode, modCodeAux, ite_eq_left ha]

/-- **`modCode` is the remainder of polynomials**, for a nonzero modulus. -/
theorem polyOfCode_modCode {p : ℕ} (hp : p ≠ 0) (a : ℕ) :
    polyOfCode (modCode a p) = polyOfCode a %ₘ polyOfCode p := by
  have hp' : polyOfCode p ≠ 0 := (polyOfCode_ne_zero_and_natDegree hp).1
  have hm := monic_of_ne_zero hp'
  rw [← modByMonic_eq_of_dvd_sub hm (dvd_polyOfCode_modCode_sub a p),
    (modByMonic_eq_self_iff hm).2]
  rw [degree_eq_natDegree hp', natDegree_polyOfCode hp, ← Nat.log2_eq_log_two]
  exact degree_polyOfCode_lt (modCode_lt hp a)

/-- In `AdjoinRoot (polyOfCode p)`, a code and its remainder modulo `p` agree. -/
@[simp] theorem mk_polyOfCode_modCode (a p : ℕ) :
    AdjoinRoot.mk (polyOfCode p) (polyOfCode (modCode a p)) =
      AdjoinRoot.mk (polyOfCode p) (polyOfCode a) :=
  AdjoinRoot.mk_eq_mk.2 (dvd_polyOfCode_modCode_sub a p)

/-- A reduced code that is `1` in `AdjoinRoot (polyOfCode p)` is `1`, for `p` of degree at
least `1`. -/
theorem eq_one_of_mk_polyOfCode_eq_one {p r : ℕ} (hp : 1 ≤ p.log2) (hr : r < 2 ^ p.log2)
    (h : AdjoinRoot.mk (polyOfCode p) (polyOfCode r) = 1) : r = 1 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  rw [← map_one (AdjoinRoot.mk (polyOfCode p)), AdjoinRoot.mk_eq_mk] at h
  have hdeg : (polyOfCode r - 1).degree < (polyOfCode p).degree := by
    rw [degree_eq_natDegree (polyOfCode_ne_zero_and_natDegree hp0).1, natDegree_polyOfCode hp0,
      ← Nat.log2_eq_log_two]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_polyOfCode_lt hr) ?_)
    exact lt_of_le_of_lt degree_one_le (by exact_mod_cast hp)
  have h0 := eq_zero_of_dvd_of_degree_lt h hdeg
  rw [sub_eq_zero, ← polyOfCode_one] at h0
  exact polyOfCode_injective h0

/-! ### Modular powers -/

/-- Square and multiply in `fuel` rounds, reducing modulo `p`. -/
def powModCodeAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, b, e, p =>
    modCode (mulCode (if e % 2 = 1 then b else 1)
      (powModCodeAux fuel (modCode (mulCode b b) p) (e >>> 1) p)) p

/-- **The power `b ^ e` modulo `p`** of binary polynomial codes, by square and multiply. -/
def powModCode (b e p : ℕ) : ℕ := modCode (powModCodeAux (e.log2 + 1) (modCode b p) e p) p

private theorem mk_powModCodeAux (p fuel : ℕ) : ∀ b e, e < 2 ^ fuel →
    AdjoinRoot.mk (polyOfCode p) (polyOfCode (powModCodeAux fuel b e p)) =
      AdjoinRoot.mk (polyOfCode p) (polyOfCode b) ^ e := by
  induction fuel with
  | zero =>
    intro b e he
    obtain rfl : e = 0 := by omega
    simp [powModCodeAux, polyOfCode_one]
  | succ fuel ih =>
    intro b e he
    rw [powModCodeAux, mk_polyOfCode_modCode, polyOfCode_mulCode, map_mul,
      ih _ _ (by rw [Nat.shiftRight_one]; omega), mk_polyOfCode_modCode, polyOfCode_mulCode,
      map_mul, ← sq, ← pow_mul, Nat.shiftRight_one]
    conv_rhs => rw [← Nat.mod_add_div e 2, pow_add]
    split_ifs with h
    · rw [h, pow_one]
    · rw [show e % 2 = 0 by omega, pow_zero, polyOfCode_one, map_one]

/-- **`powModCode b e p` is `b ^ e` modulo `p`.** -/
theorem mk_polyOfCode_powModCode (b e p : ℕ) :
    AdjoinRoot.mk (polyOfCode p) (polyOfCode (powModCode b e p)) =
      AdjoinRoot.mk (polyOfCode p) (polyOfCode b) ^ e := by
  rw [powModCode, mk_polyOfCode_modCode, mk_powModCodeAux _ _ _ _ Nat.lt_log2_self,
    mk_polyOfCode_modCode]

/-- **`powModCode b e p = 1` exactly when `b ^ e = 1` modulo `p`**, for `p` of degree at
least `1`. -/
theorem powModCode_eq_one_iff {p : ℕ} (hp : 1 ≤ p.log2) (b e : ℕ) :
    powModCode b e p = 1 ↔ AdjoinRoot.mk (polyOfCode p) (polyOfCode b) ^ e = 1 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  rw [← mk_polyOfCode_powModCode]
  constructor
  · intro h; rw [h, polyOfCode_one, map_one]
  · exact eq_one_of_mk_polyOfCode_eq_one hp (modCode_lt hp0 _)

namespace BinaryField

@[simp] theorem val_equivFin_zero {w : ℕ} (hw : w ≠ 0) : (equivFin hw 0).val = 0 := by
  simpa only [polyOfCode_zero, map_zero] using
    val_equivFin_mk_polyOfCode hw (Nat.two_pow_pos w)

@[simp] theorem val_equivFin_one {w : ℕ} (hw : w ≠ 0) : (equivFin hw 1).val = 1 := by
  simpa only [polyOfCode_one, map_one] using
    val_equivFin_mk_polyOfCode hw (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hw)

/-- The residue of `X` occupies bit one when the extension degree exceeds one. -/
theorem val_equivFin_root {w : ℕ} (hw : 1 < w) :
    (equivFin (by omega : w ≠ 0) (AdjoinRoot.root (leastIrreducible w))).val = 2 := by
  have h : 2 < 2 ^ w := by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) hw
  simpa only [polyOfCode_two, AdjoinRoot.mk_X] using
    val_equivFin_mk_polyOfCode (by omega : w ≠ 0) h

/-- Addition in `BinaryField n` corresponds to bitwise XOR on `BinaryField.equivFin` coordinates. -/
theorem val_equivFin_add {n : ℕ} (hn : n ≠ 0) (x y : BinaryField n) :
    (BinaryField.equivFin hn (x + y)).val =
      (BinaryField.equivFin hn x).val ^^^ (BinaryField.equivFin hn y).val := by
  change (BitString.equivFin n (BinaryField.equivBits hn (x + y))).val = _
  rw [map_add, BitString.val_equivFin_add]
  rfl

/-- Multiplication in `BinaryField n` corresponds to carryless multiplication `clmul` followed by
any valid code reduction `red` modulo `leastIrreducible n` on `2 * n`-bit products. -/
theorem val_equivFin_mul_of_reduce {n : ℕ} (hn : n ≠ 0) (red : ℕ → ℕ)
    (hred_lt : ∀ c, c < 2 ^ (2 * n) → red c < 2 ^ n)
    (hred_mk : ∀ c, c < 2 ^ (2 * n) →
      AdjoinRoot.mk (leastIrreducible n) (polyOfCode (red c)) =
        AdjoinRoot.mk (leastIrreducible n) (polyOfCode c))
    (x y : BinaryField n) :
    (BinaryField.equivFin hn (x * y)).val =
      red (clmul (BinaryField.equivFin hn x).val (BinaryField.equivFin hn y).val) := by
  have hprod :
      clmul (BinaryField.equivFin hn x).val (BinaryField.equivFin hn y).val < 2 ^ (2 * n) :=
    clmul_lt_two_pow_two_mul (BinaryField.equivFin hn x).isLt (BinaryField.equivFin hn y).isLt
  have hlt : red (clmul (BinaryField.equivFin hn x).val (BinaryField.equivFin hn y).val) < 2 ^ n :=
    hred_lt _ hprod
  conv_lhs =>
    rw [← BinaryField.mk_polyOfCode_val_equivFin hn x,
      ← BinaryField.mk_polyOfCode_val_equivFin hn y]
  rw [← map_mul, ← polyOfCode_clmul, ← hred_mk _ hprod,
    BinaryField.val_equivFin_mk_polyOfCode hn hlt]

variable {w p : ℕ} (hw : w ≠ 0) (hp : leastIrreducible w = polyOfCode p)

include hw hp in
private theorem modulus_log2 : p ≠ 0 ∧ p.log2 = w := by
  have hn : p ≠ 0 := by
    rintro rfl
    exact (irreducible_leastIrreducible w).ne_zero (hp.trans polyOfCode_zero)
  refine ⟨hn, ?_⟩
  rw [Nat.log2_eq_log_two, ← natDegree_polyOfCode hn, ← hp, natDegree_leastIrreducible hw]

include hw hp in
private theorem modCode_lt_width (a : ℕ) : modCode a p < 2 ^ w := by
  obtain ⟨hn, he⟩ := modulus_log2 hw hp
  exact he ▸ modCode_lt hn a

include hw hp in
private theorem shift_xor_lt {a : ℕ} (ha : a < 2 ^ w) :
    (a <<< 1) ^^^ (if a.testBit (w - 1) then p else 0) < 2 ^ w := by
  have top : (a <<< 1).testBit w = a.testBit (w - 1) := by
    rw [Nat.testBit_shiftLeft, decide_eq_true (show w ≥ 1 by omega), Bool.true_and]
  rw [← top]
  by_cases h : a <<< 1 < 2 ^ w
  · simpa [Nat.testBit_lt_two_pow h] using h
  have hs : a <<< 1 < 2 ^ (w + 1) := by
    rw [Nat.shiftLeft_eq, pow_succ]
    omega
  have hl := Nat.le_of_not_lt h
  have hnz := (lt_of_lt_of_le (Nat.two_pow_pos w) hl).ne'
  have he := (Nat.log2_eq_iff hnz).mpr ⟨hl, hs⟩
  obtain ⟨hn, hw'⟩ := modulus_log2 hw hp
  rw [ite_eq_left (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hl hs)]
  simpa [he, hw'] using xor_shiftLeft_lt hn (hw'.symm ▸ hl : 2 ^ p.log2 ≤ a <<< 1)

include hp in
/-- Multiplication by the polynomial basis root shifts the coordinates left once.
If the high bit was set, XOR with the modulus cancels the resulting degree-`w` term. -/
theorem val_equivFin_mul_root (x : BinaryField w) :
    let a := (equivFin hw x).val
    (equivFin hw (x * AdjoinRoot.root (leastIrreducible w))).val =
      (a <<< 1) ^^^ (if a.testBit (w - 1) then p else 0) := by
  have hc : AdjoinRoot.mk (leastIrreducible w)
      (polyOfCode (if (equivFin hw x).val.testBit (w - 1) then p else 0)) = 0 := by
    split
    · rw [← hp, AdjoinRoot.mk_self]
    · rw [polyOfCode_zero, map_zero]
  simpa only [polyOfCode_xor, map_add, hc, add_zero, polyOfCode_shiftLeft, pow_one,
    map_mul, AdjoinRoot.mk_X, mk_polyOfCode_val_equivFin, mul_comm] using
    val_equivFin_mk_polyOfCode hw (shift_xor_lt hw hp (equivFin hw x).isLt)

include hp in
/-- With a known modulus code, the coordinates of a product are obtained by
carryless multiplication followed by ordinary polynomial reduction. -/
theorem val_equivFin_mul (x y : BinaryField w) :
    (equivFin hw (x * y)).val =
      modCode (mulCode (equivFin hw x).val (equivFin hw y).val) p := by
  rw [mulCode, clmulFuel_eq_clmul _ _ _ Nat.lt_log2_self]
  exact val_equivFin_mul_of_reduce hw (fun a => modCode a p)
    (fun a _ => modCode_lt_width hw hp a)
    (fun a _ => by rw [hp, mk_polyOfCode_modCode]) x y

include hp in
/-- Modular exponentiation on codes computes powers in the canonical binary field. -/
theorem val_equivFin_pow (x : BinaryField w) (n : ℕ) :
    (equivFin hw (x ^ n)).val = powModCode (equivFin hw x).val n p := by
  have h (a : ℕ) : AdjoinRoot.mk (leastIrreducible w) (polyOfCode (powModCode a n p)) =
      AdjoinRoot.mk (leastIrreducible w) (polyOfCode a) ^ n := by
    rw [← map_pow, hp, map_pow, mk_polyOfCode_powModCode]
  have small : powModCode (equivFin hw x).val n p < 2 ^ w := modCode_lt_width hw hp _
  simpa only [h, mk_polyOfCode_val_equivFin] using val_equivFin_mk_polyOfCode hw small

end BinaryField

end Cslib
