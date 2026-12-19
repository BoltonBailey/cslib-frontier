/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.CircleSTARK.CircleGroup
public import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.NormNum

/-!
# Mersenne-31 (`p = 2^31 - 1`) Circle Group Instantiation

This module instantiates the Circle STARK base field `M31 = ZMod (2^31 - 1)` and its smooth
power-of-two circle group `CirclePoint M31` of exact order `2 ^ 31`, certifying primality of
`2 ^ 31 - 1` via Mathlib's Lucas–Lehmer test (`lucas_lehmer_sufficiency`) and exhibiting the
canonical generator `m31Generator = (2, 1268011823)` of proved exact order `2 ^ 31` together with
exact-order subgroup generators `m31SubgroupGen n` for every `n ≤ 31`
([HabockLevitPapini2024], locator not verified).

## Main definitions

* `Cslib.Crypto.Protocols.CircleSTARK.mersenne31`: the Mersenne prime `2 ^ 31 - 1 = 2147483647`.
* `Cslib.Crypto.Protocols.CircleSTARK.M31`: the prime field `ZMod mersenne31`.
* `Cslib.Crypto.Protocols.CircleSTARK.m31Generator`: canonical generator `(2, 1268011823)` of
  `CirclePoint M31`.
* `Cslib.Crypto.Protocols.CircleSTARK.m31SubgroupGen`: exact-order `2 ^ n` subgroup generator
  `m31Generator ^ (2 ^ (31 - n))` for every `n ≤ 31`.

## Main results

* `Cslib.Crypto.Protocols.CircleSTARK.prime_mersenne31`: kernel-verified primality of `2 ^ 31 - 1`.
* `Cslib.Crypto.Protocols.CircleSTARK.card_circlePoint_m31`: `|CirclePoint M31| = 2 ^ 31`.
* `Cslib.Crypto.Protocols.CircleSTARK.orderOf_m31Generator`: `orderOf m31Generator = 2 ^ 31`.
* `Cslib.Crypto.Protocols.CircleSTARK.zpowers_m31Generator`: `m31Generator` generates the entire
  circle group `CirclePoint M31`.
* `Cslib.Crypto.Protocols.CircleSTARK.orderOf_m31SubgroupGen`: for every `n ≤ 31`,
  `orderOf (m31SubgroupGen n) = 2 ^ n`.

## References

* [U. Haböck, D. Levit, S. Papini, *Circle STARKs*][HabockLevitPapini2024] (IACR Cryptology
  ePrint Archive, Paper 2024/278, locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.CircleSTARK

/-- The Mersenne-31 prime `p = 2 ^ 31 - 1 = 2147483647`. -/
def mersenne31 : ℕ :=
  mersenne 31

@[simp, scoped grind =]
theorem mersenne31_eq : mersenne31 = 2 ^ 31 - 1 := rfl

theorem mersenne31_val : mersenne31 = 2147483647 := rfl

theorem mersenne31_mod_four : mersenne31 % 4 = 3 := by decide

/-- **Kernel-verified primality of Mersenne-31 (`2 ^ 31 - 1`)** via the Lucas–Lehmer test. -/
theorem prime_mersenne31 : Nat.Prime mersenne31 :=
  lucas_lehmer_sufficiency 31 (by decide) (by norm_num)

/-- The Mersenne-31 prime field `𝔽_{2^31 - 1} = ZMod (2^31 - 1)`. -/
abbrev M31 : Type :=
  ZMod mersenne31

instance fact_prime_mersenne31 : Fact (Nat.Prime mersenne31) :=
  ⟨prime_mersenne31⟩

/-- `(2 : M31) ≠ 0`. -/
theorem two_ne_zero_m31 : (2 : M31) ≠ 0 :=
  CirclePoint.two_ne_zero_zmod mersenne31_mod_four

/-- `-1` is not a square in `M31`. -/
theorem no_sq_eq_neg_one_m31 (r : M31) : r ^ 2 ≠ -1 :=
  CirclePoint.no_sq_eq_neg_one_zmod mersenne31_mod_four r

/-- **Exact order of the Mersenne-31 circle group:** `|C(M31)| = 2 ^ 31`
([HabockLevitPapini2024], locator not verified). -/
theorem card_circlePoint_m31 : Fintype.card (CirclePoint M31) = 2 ^ 31 := by
  rw [CirclePoint.card_circlePoint_zmod mersenne31_mod_four]
  decide

/-- Natural-number `x`-coordinate doubling step `x ↦ (2 * x² + (p - 1)) % p` over `M31`, matching
`CirclePoint.piX` on `ZMod mersenne31` for fast kernel reduction. -/
private def piXNatM31 (x : ℕ) : ℕ :=
  (2 * x * x + (mersenne31 - 1)) % mersenne31

private theorem cast_mersenne31_sub_one : ((mersenne31 - 1 : ℕ) : M31) = -1 := by
  have h1 : mersenne31 - 1 + 1 = mersenne31 := by decide
  have h2 : ((mersenne31 - 1 : ℕ) : M31) + 1 = 0 := by
    calc ((mersenne31 - 1 : ℕ) : M31) + 1
        = ((mersenne31 - 1 + 1 : ℕ) : M31) := by rw [Nat.cast_add, Nat.cast_one]
      _ = ((mersenne31 : ℕ) : M31) := by rw [h1]
      _ = 0 := ZMod.natCast_self mersenne31
  exact eq_neg_of_add_eq_zero_left h2

private theorem piXNatM31_cast (x : ℕ) :
    ((piXNatM31 x : ℕ) : M31) = CirclePoint.piX (x : M31) := by
  simp only [piXNatM31, CirclePoint.piX, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, cast_mersenne31_sub_one]
  ring

private theorem piXNatM31_iterate_cast (k x : ℕ) :
    ((piXNatM31^[k] x : ℕ) : M31) = CirclePoint.piX^[k] (x : M31) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, piXNatM31_cast]

/-- Canonical generator `(2, 1268011823)` of the Mersenne-31 circle group `CirclePoint M31`
([HabockLevitPapini2024], locator not verified). -/
def m31Generator : CirclePoint M31 :=
  ⟨(2 : M31), (1268011823 : M31), by
    have hnat : (2 * 2 + 1268011823 * 1268011823) % mersenne31 = 1 % mersenne31 := by decide
    have hcast : (((2 * 2 + 1268011823 * 1268011823 : ℕ) : M31)) = ((1 : ℕ) : M31) := by
      rw [← ZMod.natCast_mod, hnat, ZMod.natCast_mod]
    simpa only [sq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast⟩

@[simp, scoped grind =]
theorem m31Generator_x : m31Generator.x = (2 : M31) := rfl

@[simp, scoped grind =]
theorem m31Generator_y : m31Generator.y = (1268011823 : M31) := rfl

/-- Squaring `m31Generator` `30` times reaches `(-1, 0) = negOne`. -/
theorem m31Generator_pow_2_30 : m31Generator ^ (2 ^ 30) = CirclePoint.negOne := by
  refine (CirclePoint.x_eq_neg_one_iff _).mp ?_
  rw [CirclePoint.pow_two_pow_x, m31Generator_x]
  have hcast : (2 : M31) = ((2 : ℕ) : M31) := by norm_num
  rw [hcast, ← piXNatM31_iterate_cast 30 2]
  have hval : piXNatM31^[30] 2 = mersenne31 - 1 := by decide
  rw [hval, cast_mersenne31_sub_one]

/-- **Exact order of `m31Generator`:** `orderOf m31Generator = 2 ^ 31`. -/
theorem orderOf_m31Generator : orderOf m31Generator = 2 ^ 31 := by
  have hdvd : orderOf m31Generator ∣ 2 ^ 31 := by
    simpa only [card_circlePoint_m31] using orderOf_dvd_card (x := m31Generator)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hk_not_le : ¬ k ≤ 30 := by
    intro hle
    have hpow : m31Generator ^ (2 ^ 30) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hk_eq ▸ Nat.pow_dvd_pow 2 hle)
    exact CirclePoint.negOne_ne_one two_ne_zero_m31 (m31Generator_pow_2_30.symm.trans hpow)
  have hk31 : k = 31 := by omega
  rw [hk_eq, hk31]

/-- **`m31Generator` generates the full Mersenne-31 circle group `CirclePoint M31`.** -/
theorem zpowers_m31Generator : Subgroup.zpowers m31Generator = ⊤ := by
  refine Subgroup.eq_top_of_card_eq _ ?_
  rw [Nat.card_zpowers, orderOf_m31Generator, Nat.card_eq_fintype_card, card_circlePoint_m31]

/-- Generator `m31Generator ^ (2 ^ (31 - n))` of the unique subgroup of order `2 ^ n` (`n ≤ 31`)
in `CirclePoint M31`. -/
def m31SubgroupGen (n : ℕ) : CirclePoint M31 :=
  m31Generator ^ (2 ^ (31 - n))

/-- For every `n ≤ 31`, `m31SubgroupGen n` has exact order `2 ^ n`. -/
theorem orderOf_m31SubgroupGen {n : ℕ} (hn : n ≤ 31) :
    orderOf (m31SubgroupGen n) = 2 ^ n := by
  rw [m31SubgroupGen, orderOf_pow' _ (Nat.two_pow_pos _).ne', orderOf_m31Generator]
  have hdvd : 2 ^ (31 - n) ∣ 2 ^ 31 := Nat.pow_dvd_pow 2 (Nat.sub_le 31 n)
  rw [Nat.gcd_eq_right hdvd, Nat.pow_div (Nat.sub_le 31 n) (by omega : 0 < 2)]
  congr 1
  omega

end Cslib.Crypto.Protocols.CircleSTARK
