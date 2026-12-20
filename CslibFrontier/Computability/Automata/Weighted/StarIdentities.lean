/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.OmegaContinuous

/-!
# Star identities in ω-continuous semirings

For the star `a* = ∑ aʲ` of an ω-continuous semiring (`scalarStar`), where the infinite sums are
suprema of finite partial sums: the quasi-inverse `a⁺` and the expansions of
[Kuich, Theorem 2.2][Kuich1997] in the ω-continuous case (`scalarPlus_eq_mul_scalarStar`,
`scalarStar_eq_one_add_scalarPlus`, `scalarStar_eq_sum_add_pow_mul`), and the computation
rules of [Kuich, Theorem 2.4][Kuich1997]:

* (i) `as + b ≤ s` implies `a*b ≤ s`, and `sa + b ≤ s` implies `ba* ≤ s`
  (`scalarStar_mul_le_of_mul_add_le`, `mul_scalarStar_le_of_add_mul_le`);
* (ii) `(ab)*a = a(ba)*` (`scalarStar_mul_mul`);
* (iii) `(a + b)* = a*(ba*)* = (a*b)*a*` (`scalarStar_add`, `scalarStar_add'`);
* (iv) `(a + b)* = (a + ba*b)*(1 + ba*)` (`scalarStar_add_eq_mul`).

Kuich states Theorem 2.2 for every complete semiring with its given infinite sums. Those sums
need not be suprema of partial sums: in his Example 2.2(ii) the star of `1/2` is `∞`, while the
supremum of its partial sums is `2`. The results here are only the ω-continuous specialization
of Theorem 2.2; the complete-semiring statement is not formalized and remains open. Theorem 2.4
is stated by Kuich for ω-continuous semirings, which is the setting here.

Item (i) is already in the `OmegaContinuous` module. The first equality of (iii) is the
empty-word coefficient of the series identity `Series.fullStar_add`, and (ii) gives the other
factor order. Item (iv) is derived from (i)–(iii) as in the Handbook, using the identity
`c* = (cc)*(1 + c)` instead of splitting the sum into even and odd powers.
-/

public section

namespace Cslib.Automata.Weighted

variable {F : Type*} [OmegaContinuousSemiring F]

/-! ### Theorem 2.4 (ii) -/

/-- **Theorem 2.4 (ii)** [Kuich1997]: `(ab)*a = a(ba)*`. -/
theorem scalarStar_mul_mul (a b : F) : scalarStar (a * b) * a = a * scalarStar (b * a) := by
  rw [scalarStar_eq_ωSum, scalarStar_eq_ωSum, ωSum_mul, mul_ωSum]
  exact congrArg ωSum (funext (mul_pow_mul a b))

/-! ### Theorem 2.2, ω-continuous case -/

/-- The quasi-inverse `a⁺ = ∑_{j ≥ 1} aʲ`. -/
noncomputable def scalarPlus (a : F) : F := ωSum fun n => a ^ (n + 1)

/-- **Theorem 2.2 (i), ω-continuous case** [Kuich1997]: `a⁺ = aa*`. Kuich states it for all
complete semirings; this is the specialization to ω-continuous ones. -/
theorem scalarPlus_eq_mul_scalarStar (a : F) : scalarPlus a = a * scalarStar a := by
  rw [scalarPlus, scalarStar_eq_ωSum, mul_ωSum]
  exact congrArg ωSum (funext fun n => pow_succ' a n)

/-- **Theorem 2.2 (i), ω-continuous case** [Kuich1997]: `a⁺ = a*a`. Kuich states it for all
complete semirings; this is the specialization to ω-continuous ones. -/
theorem scalarPlus_eq_scalarStar_mul (a : F) : scalarPlus a = scalarStar a * a := by
  rw [scalarPlus, scalarStar_eq_ωSum, ωSum_mul]
  exact congrArg ωSum (funext fun n => pow_succ a n)

/-- **Theorem 2.2 (ii), ω-continuous case** [Kuich1997]: `a* = 1 + a⁺`. Kuich states it for all
complete semirings; this is the specialization to ω-continuous ones. -/
theorem scalarStar_eq_one_add_scalarPlus (a : F) : scalarStar a = 1 + scalarPlus a := by
  rw [scalarPlus_eq_mul_scalarStar, one_add_mul_scalarStar]

/-- **Theorem 2.2 (iii), ω-continuous case** [Kuich1997]: `a* = ∑_{0 ≤ j ≤ n} aʲ + aⁿ⁺¹a*`.
Kuich states it for all complete semirings; this is the specialization to ω-continuous ones. -/
theorem scalarStar_eq_sum_add_pow_mul (a : F) (n : ℕ) :
    scalarStar a = ∑ j ∈ Finset.range (n + 1), a ^ j + a ^ (n + 1) * scalarStar a := by
  induction n with
  | zero => rw [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_add_mul_scalarStar]
  | succ n ih =>
    conv_lhs => rw [ih]
    conv_lhs => rw [← one_add_mul_scalarStar a]
    rw [mul_add, mul_one, Finset.sum_range_succ (n := n + 1), add_assoc, ← _root_.mul_assoc,
      ← pow_succ]

/-- **Theorem 2.2 (iii), ω-continuous case** [Kuich1997]: `a* = ∑_{0 ≤ j ≤ n} aʲ + a*aⁿ⁺¹`.
Kuich states it for all complete semirings; this is the specialization to ω-continuous ones. -/
theorem scalarStar_eq_sum_add_mul_pow (a : F) (n : ℕ) :
    scalarStar a = ∑ j ∈ Finset.range (n + 1), a ^ j + scalarStar a * a ^ (n + 1) := by
  have h : Commute (scalarStar a) a := by
    change scalarStar a * a = a * scalarStar a
    simpa only [mul_one, one_mul] using scalarStar_mul_mul a 1
  rw [(h.pow_right (n + 1)).eq, ← scalarStar_eq_sum_add_pow_mul]

/-! ### Theorem 2.4 (iii) and (iv) -/

/-- **Theorem 2.4 (iii)** [Kuich1997]: `(a + b)* = a*(ba*)*`. This is the empty-word coefficient
of the series identity `Series.fullStar_add` for the constant series `a` and `b`. -/
theorem scalarStar_add (a b : F) :
    scalarStar (a + b) = scalarStar a * scalarStar (b * scalarStar a) := by
  have h := congrFun (Series.fullStar_add (Ω := Empty) (fun _ => a) (fun _ => b)) []
  rwa [Series.fullStar_nil, Series.mul_nil, Series.fullStar_nil, Series.fullStar_nil,
    Series.mul_nil, Series.fullStar_nil] at h

/-- **Theorem 2.4 (iii)** [Kuich1997]: `(a + b)* = (a*b)*a*`. -/
theorem scalarStar_add' (a b : F) :
    scalarStar (a + b) = scalarStar (scalarStar a * b) * scalarStar a := by
  rw [scalarStar_add, scalarStar_mul_mul]

/-- `c* = (cc)*(1 + c)`: the star splits into even and odd powers. -/
theorem scalarStar_eq_scalarStar_mul_self_mul (c : F) :
    scalarStar c = scalarStar (c * c) * (1 + c) := by
  apply le_antisymm
  · have h : c * (scalarStar (c * c) * (1 + c)) + 1 ≤ scalarStar (c * c) * (1 + c) := by
      refine le_of_eq ?_
      have hc : c * scalarStar (c * c) = scalarStar (c * c) * c := (scalarStar_mul_mul c c).symm
      rw [← _root_.mul_assoc, hc, mul_add, mul_one, add_assoc, _root_.mul_assoc,
        add_comm (scalarStar (c * c) * (c * c)) 1, one_add_scalarStar_mul, mul_add, mul_one,
        add_comm]
    simpa only [mul_one] using scalarStar_mul_le_of_mul_add_le h
  · have h : c * c * scalarStar c + (1 + c) ≤ scalarStar c := by
      refine le_of_eq ?_
      have e : scalarStar c = 1 + c * (1 + c * scalarStar c) := by
        rw [one_add_mul_scalarStar, one_add_mul_scalarStar]
      conv_rhs => rw [e]
      rw [mul_add, mul_one, ← _root_.mul_assoc]
      abel
    exact scalarStar_mul_le_of_mul_add_le h

/-- **Theorem 2.4 (iv)** [Kuich1997]: `(a + b)* = (a + ba*b)*(1 + ba*)`. -/
theorem scalarStar_add_eq_mul (a b : F) :
    scalarStar (a + b) =
      scalarStar (a + b * scalarStar a * b) * (1 + b * scalarStar a) := by
  rw [scalarStar_add' a b, scalarStar_add' a (b * scalarStar a * b),
    scalarStar_eq_scalarStar_mul_self_mul (scalarStar a * b)]
  simp only [_root_.mul_assoc, mul_add, add_mul, mul_one]

end Cslib.Automata.Weighted
