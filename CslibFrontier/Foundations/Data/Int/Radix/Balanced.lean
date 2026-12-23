/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Balanced base-`b` decomposition of integers

`Cslib.Radix.intDecomp b d x` splits an integer `x` into `d` limbs in base `b`, least significant
first. Each limb below the top one is the centered residue `ZMod.valMinAbs` of the running quotient
modulo `b`, which for `b ≠ 0` lies in `(-b / 2, b / 2]`; the top limb stores the quotient that
remains. For `1 ≤ d` the weighted sum of the limbs is therefore always `x`, and for `2 ≤ b` the
top limb of a decomposition into `d + 1` limbs is `0` exactly when `x` is a weighted sum of `d`
balanced digits.

## Main definitions

* `Cslib.Radix.intDecomp`: balanced base-`b` decomposition of an integer into `d` limbs.
* `Cslib.Radix.intDecompLimbBound`: a bound on every limb of the decomposition of an integer of
  absolute value at most `M`.

## Main results

* `Cslib.Radix.intDecomp_recomp`: for `1 ≤ d`, `∑ ℓ, b ^ ℓ * intDecomp b d x ℓ = x`.
* `Cslib.Radix.intDecomp_abs_le`: every limb is at most `intDecompLimbBound b d M` in absolute
  value when `|x| ≤ M` and `1 ≤ b`.
* `Cslib.Radix.intDecomp_castSucc_mem_Ioc`, `Cslib.Radix.abs_intDecomp_castSucc_le`: for
  `b ≠ 0`, twice a limb below the top one lies in `(-b, b]`, so its absolute value is at most
  `b / 2`.
* `Cslib.Radix.intDecomp_last_eq_zero_iff`: for `2 ≤ b`, the top limb of `intDecomp b (d + 1) x`
  is `0` if and only if
  `-((b - 1) / 2) * (b ^ d - 1) ≤ (b - 1) * x ≤ (b / 2) * (b ^ d - 1)`.
-/

public section

namespace Cslib.Radix

private theorem dvd_sub_valMinAbs (b : ℕ) (x : ℤ) :
    (b : ℤ) ∣ x - (x : ZMod b).valMinAbs :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp
    (by simp only [Int.cast_sub, ZMod.coe_valMinAbs, sub_self])

/-- Balanced base-`b` decomposition of an integer `x` into `d` limbs using `ZMod.valMinAbs`,
storing the remaining quotient in the top limb so reconstruction holds unconditionally for all
`d ≥ 1`. -/
@[expose] def intDecomp (b : ℕ) : (d : ℕ) → ℤ → Fin d → ℤ
  | 0, _ => Fin.elim0
  | 1, x => fun _ => x
  | d + 2, x =>
    let r := (x : ZMod b).valMinAbs
    Fin.cons r (intDecomp b (d + 1) ((x - r) / (b : ℤ)))

/-- Unconditional reconstruction for `intDecomp` whenever `1 ≤ d` (including `b = 0`, where
`ZMod 0 = ℤ` and `valMinAbs` is the identity). -/
theorem intDecomp_recomp (b : ℕ) : ∀ (d : ℕ) (_ : 1 ≤ d) (x : ℤ),
    (∑ ℓ : Fin d, (b : ℤ) ^ ℓ.val * intDecomp b d x ℓ) = x
  | 0, hd, _ => by omega
  | 1, _, x => by simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, intDecomp]
  | d + 2, _, x => by
    rw [Fin.sum_univ_succ]
    set r := (x : ZMod b).valMinAbs
    have htail : (∑ i : Fin (d + 1), (b : ℤ) ^ i.succ.val * intDecomp b (d + 2) x i.succ) =
        (b : ℤ) * ∑ i : Fin (d + 1),
          (b : ℤ) ^ i.val * intDecomp b (d + 1) ((x - r) / (b : ℤ)) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [intDecomp, Fin.cons_succ, Fin.val_succ, pow_succ', mul_assoc, r]
    rw [htail, intDecomp_recomp b (d + 1) (Nat.succ_pos d) _]
    simp only [Fin.val_zero, pow_zero, one_mul, intDecomp, Fin.cons_zero]
    have hmul : (b : ℤ) * ((x - r) / (b : ℤ)) = x - r :=
      Int.mul_ediv_cancel' (dvd_sub_valMinAbs b x)
    change r + (b : ℤ) * ((x - r) / (b : ℤ)) = x
    linarith

/-- Per-limb `ℓ_∞` upper bound for `intDecomp b d x` given `|x| ≤ M`. -/
@[expose] def intDecompLimbBound (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, M => M
  | d + 2, M => max (b / 2) (intDecompLimbBound b (d + 1) ((M + b / 2) / b))

/-- Every limb of `intDecomp b d x` has absolute value at most `intDecompLimbBound b d M` when
`1 ≤ b`. -/
theorem intDecomp_abs_le {b : ℕ} (hb : 1 ≤ b) : ∀ (d M : ℕ) {x : ℤ}, |x| ≤ (M : ℤ) →
    ∀ ℓ : Fin d, |intDecomp b d x ℓ| ≤ (intDecompLimbBound b d M : ℤ)
  | 0, _, _, _, ℓ => ℓ.elim0
  | 1, _, _, hx, _ => by simpa only [intDecomp, intDecompLimbBound] using hx
  | d + 2, M, x, hx, ℓ => by
    have : NeZero b := ⟨by omega⟩
    have hr_le : |(x : ZMod b).valMinAbs| ≤ ((b / 2 : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast ZMod.natAbs_valMinAbs_le (x : ZMod b)
    refine Fin.cases ?_ (fun i => ?_) ℓ
    · simp only [intDecomp, Fin.cons_zero, intDecompLimbBound, Nat.cast_max]
      exact hr_le.trans (le_max_left _ _)
    · simp only [intDecomp, Fin.cons_succ, intDecompLimbBound, Nat.cast_max]
      set r := (x : ZMod b).valMinAbs
      have hmul : (b : ℤ) * ((x - r) / (b : ℤ)) = x - r :=
        Int.mul_ediv_cancel' (dvd_sub_valMinAbs b x)
      have habs_mul : (b : ℤ) * |(x - r) / (b : ℤ)| ≤ ((M + b / 2 : ℕ) : ℤ) := by
        calc (b : ℤ) * |(x - r) / (b : ℤ)|
            = |(b : ℤ) * ((x - r) / (b : ℤ))| := by rw [abs_mul, Int.abs_natCast]
          _ = |x - r| := by rw [hmul]
          _ ≤ |x| + |r| := abs_sub x r
          _ ≤ (M : ℤ) + ((b / 2 : ℕ) : ℤ) := add_le_add hx hr_le
          _ = ((M + b / 2 : ℕ) : ℤ) := by push_cast; rfl
      have hq_le : |(x - r) / (b : ℤ)| ≤ (((M + b / 2) / b : ℕ) : ℤ) := by
        rw [show (((M + b / 2) / b : ℕ) : ℤ) = ((M + b / 2 : ℕ) : ℤ) / (b : ℤ) by norm_cast]
        exact (Int.le_ediv_iff_mul_le (by exact_mod_cast (show 0 < b by omega))).mpr
          (by rwa [mul_comm])
      exact (intDecomp_abs_le hb (d + 1) ((M + b / 2) / b) hq_le i).trans (le_max_right _ _)

/-- For `b ≠ 0`, twice a limb of `intDecomp b (d + 1) x` below the top one lies in `(-b, b]`: the
limb is a centered residue modulo `b`, and a tie is resolved to `b / 2`, not to `-(b / 2)`. -/
theorem intDecomp_castSucc_mem_Ioc (b : ℕ) [NeZero b] :
    ∀ (d : ℕ) (x : ℤ) (j : Fin d), intDecomp b (d + 1) x j.castSucc * 2 ∈ Set.Ioc (-(b : ℤ)) b
  | 0, _, j => j.elim0
  | d + 1, x, j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [intDecomp, Fin.castSucc_zero, Fin.cons_zero] using
        ZMod.valMinAbs_mem_Ioc (x : ZMod b)
    · simpa only [intDecomp, Fin.castSucc_succ, Fin.cons_succ] using
        intDecomp_castSucc_mem_Ioc b d _ i

/-- For `b ≠ 0`, every limb of `intDecomp b (d + 1) x` below the top one has absolute value at
most `b / 2`. -/
theorem abs_intDecomp_castSucc_le (b : ℕ) [NeZero b] (d : ℕ) (x : ℤ) (j : Fin d) :
    |intDecomp b (d + 1) x j.castSucc| ≤ (b / 2 : ℕ) := by
  have h := Set.mem_Ioc.mp (intDecomp_castSucc_mem_Ioc b d x j)
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- For `2 ≤ b`, the top limb of `intDecomp b (d + 1) x` is `0` if and only if `x` lies in the
range of sums of `d` balanced base-`b` digits:
`-((b - 1) / 2) * (b ^ d - 1) ≤ (b - 1) * x ≤ (b / 2) * (b ^ d - 1)`. -/
theorem intDecomp_last_eq_zero_iff {b : ℕ} (hb : 2 ≤ b) (d : ℕ) (x : ℤ) :
    intDecomp b (d + 1) x (Fin.last d) = 0 ↔
      -((((b - 1) / 2 : ℕ) : ℤ) * ((b : ℤ) ^ d - 1)) ≤ ((b : ℤ) - 1) * x ∧
        ((b : ℤ) - 1) * x ≤ ((b / 2 : ℕ) : ℤ) * ((b : ℤ) ^ d - 1) := by
  have : NeZero b := ⟨by omega⟩
  have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
  have hgeom : ∑ j : Fin d, (b : ℤ) ^ j.val * ((b : ℤ) - 1) = (b : ℤ) ^ d - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (b : ℤ) ^ j * ((b : ℤ) - 1)), ← Finset.sum_mul,
      geom_sum_mul]
  have hdig (j : Fin d) : -(((b - 1) / 2 : ℕ) : ℤ) ≤ intDecomp b (d + 1) x j.castSucc ∧
      intDecomp b (d + 1) x j.castSucc ≤ ((b / 2 : ℕ) : ℤ) := by
    have h := Set.mem_Ioc.mp (intDecomp_castSucc_mem_Ioc b d x j)
    constructor <;> omega
  have hw (j : Fin d) : (0 : ℤ) ≤ (b : ℤ) ^ j.val * ((b : ℤ) - 1) :=
    mul_nonneg (by positivity) hb1.le
  have hlo : -((((b - 1) / 2 : ℕ) : ℤ) * ((b : ℤ) ^ d - 1)) ≤
      ((b : ℤ) - 1) * ∑ j : Fin d, (b : ℤ) ^ j.val * intDecomp b (d + 1) x j.castSucc := by
    rw [← hgeom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => by
      linarith [mul_le_mul_of_nonneg_left (hdig j).1 (hw j)]
  have hhi : ((b : ℤ) - 1) * ∑ j : Fin d, (b : ℤ) ^ j.val * intDecomp b (d + 1) x j.castSucc ≤
      ((b / 2 : ℕ) : ℤ) * ((b : ℤ) ^ d - 1) := by
    rw [← hgeom, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      linarith [mul_le_mul_of_nonneg_left (hdig j).2 (hw j)]
  have hrec := intDecomp_recomp b (d + 1) d.succ_pos x
  rw [Fin.sum_univ_castSucc] at hrec
  simp only [Fin.val_castSucc, Fin.val_last] at hrec
  constructor
  · intro h0
    rw [h0, mul_zero, add_zero] at hrec
    exact hrec ▸ ⟨hlo, hhi⟩
  · rintro ⟨h1, h2⟩
    have hP : (0 : ℤ) < ((b : ℤ) - 1) * (b : ℤ) ^ d := mul_pos hb1 (by positivity)
    have hsplit : (((b / 2 : ℕ) : ℤ) + (((b - 1) / 2 : ℕ) : ℤ)) * ((b : ℤ) ^ d - 1) =
        ((b : ℤ) - 1) * ((b : ℤ) ^ d - 1) := by
      rw [show ((b / 2 : ℕ) : ℤ) + (((b - 1) / 2 : ℕ) : ℤ) = (b : ℤ) - 1 by omega]
    have hx : ((b : ℤ) - 1) * x =
        ((b : ℤ) - 1) * ∑ j : Fin d, (b : ℤ) ^ j.val * intDecomp b (d + 1) x j.castSucc +
          ((b : ℤ) - 1) * (b : ℤ) ^ d * intDecomp b (d + 1) x (Fin.last d) := by
      linear_combination (1 - (b : ℤ)) * hrec
    have hlt : intDecomp b (d + 1) x (Fin.last d) < 1 :=
      lt_of_mul_lt_mul_left (by linarith) hP.le
    have hgt : -1 < intDecomp b (d + 1) x (Fin.last d) :=
      lt_of_mul_lt_mul_left (by linarith) hP.le
    omega

end Cslib.Radix
