/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.HardSchedule
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
import Mathlib.Order.Iterate

/-!
# Two-Sided Ackermann Comparison Bounds for `hardRank`

This module compares the primitive-recursive schedule parameter `hardRank k d` against the diagonal
Ackermann hierarchy `Nat.ackermann` from both sides, supplying the arithmetic inequalities behind
the bounds `k + 1 ≤ α(hardOpCount k q, hardSize k q)` and `α(m, n) ≤ k + 2` for
`Nat.log 2 n ≤ hardRank k (4 ^ (k - 1) * (m / n))` proved in
`CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound`.

## Main results

* `Cslib.DataStructure.DisjointSet.LowerBound.hardRank_lt_ackermann_upper`: upper growth bound
  `hardRank k d < Nat.ackermann (k + 1) (2 * d + 2)`.
* `Cslib.DataStructure.DisjointSet.LowerBound.two_mul_four_pow_lt_ackermann`: exponential density
  bound `2 * (4 ^ k * q) + 3 ≤ Nat.ackermann (k + 2) (q + 1)`.
* `Cslib.DataStructure.DisjointSet.LowerBound.hardParams_div`: exact ratio
  `hardOpCount k q / hardSize k q = q`.
* `Cslib.DataStructure.DisjointSet.LowerBound.ackermann_two_le_hardRank`,
  `Cslib.DataStructure.DisjointSet.LowerBound.ackermann_le_hardRank_ge_three`: lower growth bounds
  comparing `Nat.ackermann k j` against `hardRank k`.

## Implementation notes

All inequalities are proved purely in `ℕ` using `calc` blocks and monotone iteration lemmas from
`Mathlib.Order.Iterate`, without `Real`, `Complex`, or noncomputable axioms.

## References

* [Tarjan1977]
* [Tarjan1979]
* [TarjanVanLeeuwen1984]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.DisjointSet.LowerBound

/-! ### Upper comparison: `hardRank` vs. `Nat.ackermann` -/

/-- For `k ≥ 2`, `Nat.ackermann k (j + 1)` strictly exceeds `2 * Nat.ackermann k j + 2`. -/
theorem two_mul_ackermann_lt_succ {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    2 * Nat.ackermann k j + 2 < Nat.ackermann k (j + 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hstep : Nat.ackermann (k' + 1) (Nat.ackermann (k' + 2) j + 1) ≤
      Nat.ackermann (k' + 2) (j + 1) := by
    conv_rhs => rw [Nat.ackermann_succ, Function.iterate_succ_apply']
    exact Nat.ackermann_monotone_right (k' + 1)
      ((Nat.ackermann_strictMono_right (k' + 1)).iterate (j + 1) (Nat.lt_succ_self j))
  have h1 : 2 * (Nat.ackermann (k' + 2) j + 1) + 1 ≤
      Nat.ackermann (k' + 1) (Nat.ackermann (k' + 2) j + 1) := by
    simpa only [Nat.ackermann_one] using
      Nat.ackermann_monotone_left (Nat.ackermann (k' + 2) j + 1)
        (Nat.succ_le_succ (Nat.zero_le k'))
  omega

private theorem self_le_two_pow_pred_add_two : ∀ s : ℕ, 2 ≤ s → s ≤ 2 ^ (s - 1) + 2
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, _ => by decide
  | s + 3, _ => by
    have ih : s + 2 ≤ 2 ^ (s + 1) + 2 := self_le_two_pow_pred_add_two (s + 2) (by omega)
    have hpos : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ 2 (by decide)
    have hp : 2 ^ (s + 2) = 2 ^ (s + 1) * 2 := Nat.pow_succ 2 (s + 1)
    change s + 3 ≤ 2 ^ (s + 2) + 2
    omega

/-- Upper bound `hardRank k d < Nat.ackermann (k + 1) (2 * d + 2)`. -/
theorem hardRank_lt_ackermann_upper :
    ∀ (k d : ℕ), hardRank k d < Nat.ackermann (k + 1) (2 * d + 2)
  | 0, d => by
    rw [hardRank_zero, Nat.ackermann_one]
    omega
  | 1, d => by
    have hlt : 2 * d + 2 < Nat.ackermann 2 (2 * d + 2) := Nat.lt_ackermann 2 (2 * d + 2)
    rw [hardRank_one]
    change 2 * d < Nat.ackermann 2 (2 * d + 2)
    omega
  | k + 2, d => by
    -- Bound `hardRank (k + 2) t` by the `(2 * t)`-fold iterate of `Nat.ackermann (k + 2)` at `2`.
    have ihk := hardRank_lt_ackermann_upper (k + 1)
    have hiter : ∀ t : ℕ, hardRank (k + 2) t ≤ (Nat.ackermann (k + 2))^[2 * t] 2 := by
      intro t
      induction t with
      | zero => simp only [hardRank_succ_succ_zero, Nat.mul_zero, Function.iterate_zero_apply,
          le_refl]
      | succ t iht =>
        set s := hardRank (k + 2) t
        have hs : 2 ≤ s := two_le_hardRank_succ_succ k t
        set x := 2 ^ (s - 2)
        have h2x : 2 * x = 2 ^ (s - 1) := by
          calc 2 * x = 2 ^ (s - 2 + 1) := Nat.pow_succ'.symm
            _ = 2 ^ (s - 1) := congrArg (2 ^ ·) (by omega)
        have hstep1 : 2 * x + 3 ≤ Nat.ackermann (k + 2) s := by
          have ha2 : Nat.ackermann 2 s ≤ Nat.ackermann (k + 2) s :=
            Nat.ackermann_monotone_left s (by omega)
          rw [Nat.ackermann_two] at ha2
          have hpow : 2 ^ (s + 1) = 4 * 2 ^ (s - 1) := by
            calc 2 ^ (s + 1) = 2 ^ (2 + (s - 1)) := congrArg (2 ^ ·) (by omega)
              _ = 4 * 2 ^ (s - 1) := Nat.pow_add 2 2 (s - 1)
          have hp1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ 2 (by decide)
          have hmul : 12 * 2 ^ (s - 1) ≤ 2 ^ (s + 1) * (s + 1) := by
            calc 12 * 2 ^ (s - 1) = 4 * 2 ^ (s - 1) * 3 := by omega
              _ ≤ 4 * 2 ^ (s - 1) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 ^ (s + 1) * (s + 1) := by rw [hpow]
          omega
        have hs_le : s ≤ Nat.ackermann (k + 2) (2 * x + 2) :=
          ((self_le_two_pow_pred_add_two s hs).trans (by omega)).trans
            (Nat.le_of_lt (Nat.lt_ackermann (k + 2) (2 * x + 2)))
        have hsum : s + hardRank (k + 1) x ≤ Nat.ackermann (k + 2) (2 * x + 3) := by
          have hrk : hardRank (k + 1) x < Nat.ackermann (k + 2) (2 * x + 2) := ihk x
          have hdouble : 2 * Nat.ackermann (k + 2) (2 * x + 2) + 2 <
              Nat.ackermann (k + 2) (2 * x + 3) :=
            two_mul_ackermann_lt_succ (k := k + 2) (by omega) (2 * x + 2)
          omega
        have hstep2 : s + hardRank (k + 1) x ≤ (Nat.ackermann (k + 2))^[2] s :=
          hsum.trans (Nat.ackermann_monotone_right (k + 2) hstep1)
        rw [hardRank_succ_succ_succ, Nat.mul_succ, Nat.add_comm (2 * t) 2,
          Function.iterate_add_apply]
        exact hstep2.trans (((Nat.ackermann_monotone_right (k + 2)).iterate 2) iht)
    -- Step from `2 * d` iterates at `2` to `2 * d + 3` iterates at `2 * d + 2`.
    have hmono : (Nat.ackermann (k + 2))^[2 * d] 2 ≤
        (Nat.ackermann (k + 2))^[2 * d] (2 * d + 2) :=
      ((Nat.ackermann_monotone_right (k + 2)).iterate (2 * d)) (by omega)
    have hlt_it : (Nat.ackermann (k + 2))^[2 * d] (2 * d + 2) <
        Nat.ackermann (k + 3) (2 * d + 2) := by
      rw [Nat.ackermann_succ]
      exact (Nat.ackermann_strictMono_right (k + 2)).strictMono_iterate_of_lt_map
        (Nat.lt_ackermann (k + 2) (2 * d + 2)) (by omega)
    exact ((hiter d).trans hmono).trans_lt hlt_it

/-- Single-step Ackermann composition: `x ≤ A(k, q + 1)` implies `A(k, x) ≤ A(k + 1, q + 1)`. -/
theorem ackermann_apply_le_succ {k q x : ℕ}
    (hx : x ≤ Nat.ackermann k (q + 1)) :
    Nat.ackermann k x ≤ Nat.ackermann (k + 1) (q + 1) :=
  (Nat.ackermann_monotone_right k hx).trans
    (Function.monotone_iterate_of_id_le
      (fun y => Nat.le_of_lt (Nat.lt_ackermann k y)) (by omega : 2 ≤ q + 2) (q + 1))

private theorem eight_mul_le_ackermann_two {x : ℕ} (hx : 2 ≤ x) :
    8 * x + 7 ≤ Nat.ackermann 2 x := by
  rw [Nat.ackermann_two]
  have hpow : 2 ^ 3 ≤ 2 ^ (x + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : 2 ^ 3 * (x + 1) ≤ 2 ^ (x + 1) * (x + 1) := Nat.mul_le_mul_right _ hpow
  omega

/-- Exponential density bound `2 * (4 ^ k * q) + 3 ≤ Nat.ackermann (k + 2) (q + 1)`. -/
theorem two_mul_four_pow_lt_ackermann (q : ℕ) :
    ∀ k : ℕ, 2 * (4 ^ k * q) + 3 ≤ Nat.ackermann (k + 2) (q + 1)
  | 0 => by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · decide
    · have h8 := eight_mul_le_ackermann_two (x := q + 1) (by omega)
      simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
      omega
  | k + 1 => by
    set X := 2 * (4 ^ k * q) + 3
    have ih : X ≤ Nat.ackermann (k + 2) (q + 1) := two_mul_four_pow_lt_ackermann q k
    have hstep : 8 * X + 7 ≤ Nat.ackermann (k + 3) (q + 1) :=
      (eight_mul_le_ackermann_two (by omega)).trans
        ((Nat.ackermann_monotone_left X (by omega)).trans (ackermann_apply_le_succ ih))
    have hexp : 4 ^ (k + 1) * q = 4 * (4 ^ k * q) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    change 2 * (4 ^ (k + 1) * q) + 3 ≤ Nat.ackermann (k + 3) (q + 1)
    omega

/-- The query-to-element ratio `hardOpCount k q / hardSize k q` equals `q`. -/
theorem hardParams_div (k q : ℕ) :
    hardOpCount k q / hardSize k q = q := by
  have hN : 1 ≤ hardSize k q := Nat.one_le_pow _ 2 (by decide)
  unfold hardOpCount
  rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-! ### Lower comparison: `Nat.ackermann` vs. `hardRank` -/

private theorem two_mul_add_two_le_pow : ∀ s : ℕ, 6 ≤ s → 2 * s + 2 ≤ 2 ^ (s - 2)
  | 6, _ => by decide
  | s + 7, _ => by
    have ih : 2 * (s + 6) + 2 ≤ 2 ^ (s + 4) := two_mul_add_two_le_pow (s + 6) (by omega)
    calc 2 * (s + 7) + 2 ≤ 2 * (2 * (s + 6) + 2) := by omega
      _ ≤ 2 * 2 ^ (s + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (s + 5) := Nat.pow_succ'.symm

private theorem hardRank_two_two : hardRank 2 2 = 12 := by
  simp [hardRank_succ_succ_succ, hardRank_succ_succ_zero, hardRank_one]

/-- Level-2 lower comparison: `Nat.ackermann 2 j ≤ hardRank 2 (j + 2)`. -/
theorem ackermann_two_le_hardRank : ∀ j : ℕ, Nat.ackermann 2 j ≤ hardRank 2 (j + 2)
  | 0 => by
    rw [hardRank_two_two, Nat.ackermann_two]
    decide
  | j + 1 => by
    have ih := ackermann_two_le_hardRank j
    set s := hardRank 2 (j + 2)
    have hs6 : 6 ≤ s := by
      have hm : hardRank 2 2 ≤ s := hardRank_mono_right 2 (by omega)
      rw [hardRank_two_two] at hm
      omega
    have h4s : 4 * s ≤ hardRank 2 (j + 3) := by
      have hp := two_mul_add_two_le_pow s hs6
      have hstep : hardRank 2 (j + 3) = s + 2 * 2 ^ (s - 2) :=
        (hardRank_succ_succ_succ 0 (j + 2)).trans (by rw [hardRank_one])
      omega
    cases j with
    | zero =>
      have ha1 : Nat.ackermann 2 1 = 7 := by decide
      exact (ha1.trans_le (by omega : 7 ≤ 4 * s)).trans h4s
    | succ j' =>
      have ha : Nat.ackermann 2 (j' + 2) ≤ 4 * Nat.ackermann 2 (j' + 1) := by
        rw [Nat.ackermann_two, Nat.ackermann_two]
        have hp : 4 ≤ 2 ^ (j' + 2) := by
          calc (4 : ℕ) = 2 ^ 2 := rfl
            _ ≤ 2 ^ (j' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow : 2 ^ (j' + 3) * (j' + 3) = 2 ^ (j' + 2) * (2 * j' + 6) := by
          rw [Nat.pow_succ 2 (j' + 2), Nat.mul_assoc]
          congr 1
        have hd : 2 ^ (j' + 2) * (4 * (j' + 2)) =
            2 ^ (j' + 2) * (2 * j' + 6) + 2 ^ (j' + 2) * (2 * j' + 2) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        have hrem : 4 ≤ 2 ^ (j' + 2) * (2 * j' + 2) :=
          hp.trans (Nat.le_mul_of_pos_right _ (by omega))
        have hrhs : 4 * (2 ^ (j' + 2) * (j' + 2) - 1) =
            2 ^ (j' + 2) * (4 * (j' + 2)) - 4 := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc,
            Nat.mul_comm 4 (2 ^ (j' + 2)), Nat.mul_assoc]
        change 2 ^ (j' + 3) * (j' + 3) - 1 ≤ 4 * (2 ^ (j' + 2) * (j' + 2) - 1)
        rw [hpow, hrhs]
        omega
      exact ha.trans ((Nat.mul_le_mul_left 4 ih).trans h4s)

/-- Level-`(k + 3)` lower comparison: `Nat.ackermann (k + 3) j ≤ hardRank (k + 3) (2 * j + 2)`. -/
theorem ackermann_le_hardRank_ge_three :
    ∀ (k : ℕ) (j : ℕ), Nat.ackermann (k + 3) j ≤ hardRank (k + 3) (2 * j + 2)
  | k => by
    -- Pull back the induction hypothesis at level `k + 2` and establish linear base growth.
    have hprev : ∀ x : ℕ, Nat.ackermann (k + 2) x ≤ hardRank (k + 2) (2 * x + 2) := by
      cases k with
      | zero =>
        exact fun x => (ackermann_two_le_hardRank x).trans (hardRank_mono_right 2 (by omega))
      | succ k' => exact ackermann_le_hardRank_ge_three k'
    have h6 : 6 ≤ hardRank (k + 3) 1 := by
      have h := two_mul_le_hardRank (k := k + 3) (d := 1) (Nat.le_refl 1)
      omega
    have hgrow : ∀ t : ℕ, t + 6 ≤ hardRank (k + 3) (t + 1) := by
      intro t
      induction t with
      | zero => exact h6
      | succ t iht =>
        have hstep : hardRank (k + 3) (t + 2) =
            hardRank (k + 3) (t + 1) + hardRank (k + 2) (2 ^ (hardRank (k + 3) (t + 1) - 2)) :=
          hardRank_succ_succ_succ (k + 1) (t + 1)
        have hpos : 1 ≤ hardRank (k + 2) (2 ^ (hardRank (k + 3) (t + 1) - 2)) := by
          have := two_mul_le_hardRank (k := k + 2)
            (d := 2 ^ (hardRank (k + 3) (t + 1) - 2))
            (Nat.one_le_pow _ 2 (by decide))
          omega
        change t + 1 + 6 ≤ hardRank (k + 3) (t + 2)
        omega
    -- Show each increment of `d` advances `hardRank (k + 3)` by at least one `ackermann (k + 2)`.
    have hone : ∀ t : ℕ, 1 ≤ t →
        Nat.ackermann (k + 2) (hardRank (k + 3) t) ≤ hardRank (k + 3) (t + 1) := by
      intro t ht
      set s := hardRank (k + 3) t
      have hs6 : 6 ≤ s := h6.trans (hardRank_mono_right (k + 3) ht)
      rw [hardRank_succ_succ_succ]
      calc Nat.ackermann (k + 2) s
          ≤ hardRank (k + 2) (2 * s + 2) := hprev s
        _ ≤ hardRank (k + 2) (2 ^ (s - 2)) :=
            hardRank_mono_right (k + 2) (two_mul_add_two_le_pow s hs6)
        _ ≤ s + hardRank (k + 2) (2 ^ (s - 2)) := Nat.le_add_left _ _
    have hiter : ∀ (t m : ℕ), 1 ≤ t →
        (Nat.ackermann (k + 2))^[m] (hardRank (k + 3) t) ≤ hardRank (k + 3) (t + m) := by
      intro t m ht
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Nat.add_succ]
        exact ((Nat.ackermann_monotone_right (k + 2)) ihm).trans (hone (t + m) (by omega))
    intro j
    rw [Nat.ackermann_succ]
    calc (Nat.ackermann (k + 2))^[j + 1] j
        ≤ (Nat.ackermann (k + 2))^[j + 1] (hardRank (k + 3) (j + 1)) :=
          ((Nat.ackermann_monotone_right (k + 2)).iterate (j + 1))
            (le_trans (by omega) (hgrow j))
      _ ≤ hardRank (k + 3) ((j + 1) + (j + 1)) := hiter (j + 1) (j + 1) (by omega)
      _ = hardRank (k + 3) (2 * j + 2) := congrArg (hardRank (k + 3)) (by omega)

end Cslib.DataStructure.DisjointSet.LowerBound
