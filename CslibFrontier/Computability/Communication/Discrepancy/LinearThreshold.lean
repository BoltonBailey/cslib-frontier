/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Probability.PMF
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy Bounds for Linear Threshold Gates and Majority-of-Threshold Circuits

This module bounds the correlation of arbitrary real-weight linear threshold predicates with a
two-party Boolean function `g : X → Y → Bool` in terms of the distributional discrepancy
`discrepancy ν g`, and deduces a discriminator-lemma lower bound on the size of depth-2
majority-of-threshold circuits.

Sorting Alice's inputs `X` (of cardinality `2 ^ K`) by her linear contribution reduces any
separable real threshold predicate `θ ≤ A x + B y` to a `K`-bit integer comparison, whose
indicator decomposes into `K + 1` disjoint prefix-equality events. Expanding each equality in the
Fourier basis splits its signed expectation into at most four combinatorial rectangles per Fourier
character, yielding a `(8 * K + 9) * discrepancy ν g` correlation bound without weight rounding.
Combining this with a uniform pointwise margin for `Cslib.majority` gives a general size lower
bound for majority-of-threshold circuits.

The discriminator-lemma reduction from majority-of-threshold circuits to threshold-gate
correlation follows [Hajnal et al.][HMPST1993]; the `(8 * K + 9) * discrepancy ν g` bound for
separable real linear threshold gates is proved via a self-contained Fourier-rectangle argument
(in the spirit of Nisan's 1993 communication and discrepancy bounds for threshold gates).

## Main results

* `Cslib.Communication.abs_sum_mul_signVal_ltf_le`: correlation of any separable real
  threshold gate on `X × Y` (`|X| = 2 ^ K`) with `g` under `ν` is at most
  `(8 * K + 9) * discrepancy ν g`.
* `Cslib.Communication.half_le_signVal_majority_mul_sum_sub_half`: uniform pointwise
  margin `1 / 2` for `Cslib.majority S` across all `S : ℕ`.
* `Cslib.Communication.one_le_majOfLtf_size_mul_discrepancy`: discriminator-lemma size
  lower bound for depth-2 majority-of-threshold circuits from discrepancy.

## References

* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold circuits of bounded
  depth*][HMPST1993]
-/

public section

namespace Cslib.Communication

open Finset Cslib Cslib.BitString Cslib.Communication Cslib.Circuits.Boolean.WeightedThreshold
open scoped BigOperators

/-- Fourier-rectangle bound for an equality predicate restricted to local subsets `p` and `q`:
`|𝔼_ν[g(x, y) * 1_{p x ∧ q y ∧ u x = v y}]| ≤ 4 * discrepancy ν g`. -/
private theorem abs_sum_mul_indicator_eq_le {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (g : X → Y → Bool) (m : ℕ)
    (u : X → BitString m) (v : Y → BitString m)
    (p : X → Prop) (q : Y → Prop) [DecidablePred p] [DecidablePred q] :
    |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
      (if p x ∧ q y ∧ u x = v y then (1 : ℝ) else 0)| ≤ 4 * discrepancy ν g := by
  classical
  have hind : ∀ (x : X) (y : Y),
      (if p x ∧ q y ∧ u x = v y then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ S : Finset (Fin m),
          (if p x then chi ℝ S (u x) else 0) * (if q y then chi ℝ S (v y) else 0) := by
    intro x y
    by_cases hpx : p x <;> by_cases hqy : q y
    · simp only [hpx, hqy, true_and, ↓reduceIte]
      rw [sum_chi_mul_chi, Fintype.card_fin]
      by_cases huv : u x = v y
      · simp only [huv, ↓reduceIte]
        exact (inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0)).symm
      · simp [huv]
    · simp [hpx, hqy]
    · simp [hpx, hqy]
    · simp [hpx, hqy]
  have hswap :
      ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
        (if p x ∧ q y ∧ u x = v y then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ S : Finset (Fin m),
        ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          ((if p x then chi ℝ S (u x) else 0) * (if q y then chi ℝ S (v y) else 0)) := by
    simp_rw [hind]
    rw [Finset.mul_sum]
    trans (∑ x : X, ∑ S : Finset (Fin m), ∑ y : Y,
      ((2 : ℝ) ^ m)⁻¹ * ((ν (x, y)).toReal * signVal (g x y) *
        ((if p x then chi ℝ S (u x) else 0) * (if q y then chi ℝ S (v y) else 0))))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
  have hS_le : ∀ S : Finset (Fin m),
      |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
        ((if p x then chi ℝ S (u x) else 0) * (if q y then chi ℝ S (v y) else 0))| ≤
      4 * discrepancy ν g := fun S => by
    let A₁ : Finset X := Finset.univ.filter fun x => p x ∧ chi ℝ S (u x) = 1
    let A₂ : Finset X := Finset.univ.filter fun x => p x ∧ chi ℝ S (u x) = -1
    let B₁ : Finset Y := Finset.univ.filter fun y => q y ∧ chi ℝ S (v y) = 1
    let B₂ : Finset Y := Finset.univ.filter fun y => q y ∧ chi ℝ S (v y) = -1
    have hchi_pm : ∀ w : BitString m, chi ℝ S w = 1 ∨ chi ℝ S w = -1 := fun w => by
      have hsq : chi ℝ S w ^ 2 = 1 := by
        rw [sq, chi_mul_chi, symmDiff_self, Finset.bot_eq_empty, chi_empty]
      exact sq_eq_one_iff.1 hsq
    have hA_eq : ∀ x : X, (if p x then chi ℝ S (u x) else 0) =
        (if x ∈ A₁ then (1 : ℝ) else 0) - (if x ∈ A₂ then 1 else 0) := fun x => by
      by_cases hpx : p x
      · rcases hchi_pm (u x) with h1 | h1 <;> simp [A₁, A₂, hpx, h1] <;> norm_num
      · simp [A₁, A₂, hpx]
    have hB_eq : ∀ y : Y, (if q y then chi ℝ S (v y) else 0) =
        (if y ∈ B₁ then (1 : ℝ) else 0) - (if y ∈ B₂ then 1 else 0) := fun y => by
      by_cases hqy : q y
      · rcases hchi_pm (v y) with h1 | h1 <;> simp [B₁, B₂, hqy, h1] <;> norm_num
      · simp [B₁, B₂, hqy]
    let R (A : Finset X) (B : Finset Y) : ℝ :=
      ∑ x ∈ A, ∑ y ∈ B, (ν (x, y)).toReal * signVal (g x y)
    have hR_ind : ∀ (A : Finset X) (B : Finset Y),
        R A B = ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          ((if x ∈ A then (1 : ℝ) else 0) * (if y ∈ B then 1 else 0)) := fun A B => by
      dsimp only [R]
      trans (∑ x : X, if x ∈ A then ∑ y ∈ B, (ν (x, y)).toReal * signVal (g x y) else 0)
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceIte, one_mul]
          trans (∑ y : Y, if y ∈ B then (ν (x, y)).toReal * signVal (g x y) else 0)
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          · refine Finset.sum_congr rfl fun y _ => by by_cases hy : y ∈ B <;> simp [hy]
        · simp [hx]
    have h4 : ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          ((if p x then chi ℝ S (u x) else 0) * (if q y then chi ℝ S (v y) else 0)) =
        (R A₁ B₁ - R A₁ B₂) - (R A₂ B₁ - R A₂ B₂) := by
      rw [hR_ind A₁ B₁, hR_ind A₁ B₂, hR_ind A₂ B₁, hR_ind A₂ B₂]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hA_eq x, hB_eq y]; ring
    rw [h4]
    have h11 : |R A₁ B₁| ≤ discrepancy ν g := abs_sum_le_discrepancy ν g A₁ B₁
    have h12 : |R A₁ B₂| ≤ discrepancy ν g := abs_sum_le_discrepancy ν g A₁ B₂
    have h21 : |R A₂ B₁| ≤ discrepancy ν g := abs_sum_le_discrepancy ν g A₂ B₁
    have h22 : |R A₂ B₂| ≤ discrepancy ν g := abs_sum_le_discrepancy ν g A₂ B₂
    calc |(R A₁ B₁ - R A₁ B₂) - (R A₂ B₁ - R A₂ B₂)|
        ≤ |R A₁ B₁ - R A₁ B₂| + |R A₂ B₁ - R A₂ B₂| := abs_sub _ _
      _ ≤ (|R A₁ B₁| + |R A₁ B₂|) + (|R A₂ B₁| + |R A₂ B₂|) :=
          add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ 4 * discrepancy ν g := by linarith
  rw [hswap, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹)]
  calc ((2 : ℝ) ^ m)⁻¹ * |∑ S : Finset (Fin m),
          ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
            ((if p x then chi ℝ S (u x) else 0) * (if q y then chi ℝ S (v y) else 0))|
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ S : Finset (Fin m),
          |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
            ((if p x then chi ℝ S (u x) else 0) * (if q y then chi ℝ S (v y) else 0))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ _S : Finset (Fin m), (4 * discrepancy ν g) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => hS_le S) (by positivity)
    _ = 4 * discrepancy ν g := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
          inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0), one_mul]

/-- Binary-prefix disjoint decomposition of `1_{b ≤ a}` on `{0, ..., 2 ^ K - 1}`. -/
private theorem indicator_le_decomp :
    ∀ (K a b : ℕ), a < 2 ^ K → b < 2 ^ K →
      (if b ≤ a then (1 : ℝ) else 0) =
        (if a = b then (1 : ℝ) else 0) +
          ∑ l : Fin K,
            if a / 2 ^ (l.val + 1) = b / 2 ^ (l.val + 1) ∧
                (a / 2 ^ l.val) % 2 = 1 ∧ (b / 2 ^ l.val) % 2 = 0 then (1 : ℝ) else 0
  | 0, a, b, ha, hb => by
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; simp
  | K + 1, a, b, ha, hb => by
    have ha' : a / 2 < 2 ^ K := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa [pow_succ] using ha
    have hb' : b / 2 < 2 ^ K := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa [pow_succ] using hb
    have ih := indicator_le_decomp K (a / 2) (b / 2) ha' hb'
    rw [Fin.sum_univ_succ]
    have hshift : ∀ j : Fin K,
        (a / 2 ^ (j.succ.val + 1) = b / 2 ^ (j.succ.val + 1) ∧
          (a / 2 ^ j.succ.val) % 2 = 1 ∧ (b / 2 ^ j.succ.val) % 2 = 0) ↔
        ((a / 2) / 2 ^ (j.val + 1) = (b / 2) / 2 ^ (j.val + 1) ∧
          ((a / 2) / 2 ^ j.val) % 2 = 1 ∧ ((b / 2) / 2 ^ j.val) % 2 = 0) := fun j => by
      have h1 : ∀ n m : ℕ, n / 2 ^ (m + 1) = (n / 2) / 2 ^ m := fun n m => by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      simp only [Fin.val_succ, h1]
    have htail :
        (∑ j : Fin K,
          if a / 2 ^ (j.succ.val + 1) = b / 2 ^ (j.succ.val + 1) ∧
              (a / 2 ^ j.succ.val) % 2 = 1 ∧ (b / 2 ^ j.succ.val) % 2 = 0 then (1 : ℝ) else 0) =
        (if b / 2 ≤ a / 2 then (1 : ℝ) else 0) - (if a / 2 = b / 2 then 1 else 0) := by
      have hrew : (∑ j : Fin K,
            if a / 2 ^ (j.succ.val + 1) = b / 2 ^ (j.succ.val + 1) ∧
                (a / 2 ^ j.succ.val) % 2 = 1 ∧ (b / 2 ^ j.succ.val) % 2 = 0 then (1 : ℝ) else 0) =
          ∑ j : Fin K,
            if (a / 2) / 2 ^ (j.val + 1) = (b / 2) / 2 ^ (j.val + 1) ∧
                ((a / 2) / 2 ^ j.val) % 2 = 1 ∧ ((b / 2) / 2 ^ j.val) % 2 = 0 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ => by simp only [hshift j]
      linarith
    rw [htail]
    simp only [Fin.val_zero, zero_add, pow_one, pow_zero, Nat.div_one]
    rcases lt_trichotomy (a / 2) (b / 2) with hlt | heq | hgt
    · have h1 : ¬ b ≤ a := by omega
      have h2 : a ≠ b := by omega
      have h3 : ¬ b / 2 ≤ a / 2 := by omega
      have h4 : a / 2 ≠ b / 2 := by omega
      simp [h1, h2, h3, h4]
    · have hle_div : b / 2 ≤ a / 2 := by omega
      have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
      have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
      rcases ha_mod with ha0 | ha1 <;> rcases hb_mod with hb0 | hb1
      · have hab : a = b := by omega
        simp [hab, hb0]
      · have hnot : ¬ b ≤ a := by omega
        have hne : a ≠ b := by omega
        simp [heq, hnot, hne, ha0, hb1]
      · have hle : b ≤ a := by omega
        have hne : a ≠ b := by omega
        simp [heq, hle, hne, ha1, hb0]
      · have hab : a = b := by omega
        simp [hab, hb1]
    · have h1 : b ≤ a := by omega
      have h2 : a ≠ b := by omega
      have h3 : b / 2 ≤ a / 2 := by omega
      have h4 : a / 2 ≠ b / 2 := by omega
      simp [h1, h2, h3, h4]

/-- **Linear-threshold correlation bound via discrepancy**: for finite `X, Y` with `|X| = 2 ^ K`,
any distribution `ν` on `X × Y`, any `g : X → Y → Bool`, and any separable real linear threshold
predicate `θ ≤ A x + B y`,
`|𝔼_ν[g(x, y) * signVal (decide (θ ≤ A x + B y))]| ≤ (8 * K + 9) * discrepancy ν g`. -/
theorem abs_sum_mul_signVal_ltf_le {X Y : Type*} [Fintype X] [Fintype Y]
    {K : ℕ} (hcard : Fintype.card X = 2 ^ K) (ν : PMF (X × Y)) (g : X → Y → Bool)
    (A : X → ℝ) (B : Y → ℝ) (θ : ℝ) :
    |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
      signVal (decide (θ ≤ A x + B y))| ≤ (8 * (K : ℝ) + 9) * discrepancy ν g := by
  classical
  let e0 : X ≃ Fin (2 ^ K) := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  let σ : Equiv.Perm (Fin (2 ^ K)) := Tuple.sort (A ∘ e0.symm)
  let rank : X ≃ Fin (2 ^ K) := e0.trans σ.symm
  have hmono : Monotone (A ∘ rank.symm) := by
    have h := Tuple.monotone_sort (A ∘ e0.symm)
    intro i j hij
    exact h hij
  let cut (y : Y) : ℕ :=
    if h : (Finset.univ.filter fun i : Fin (2 ^ K) => θ ≤ A (rank.symm i) + B y).Nonempty then
      ((Finset.univ.filter fun i : Fin (2 ^ K) => θ ≤ A (rank.symm i) + B y).min' h).val
    else 2 ^ K
  have hcut_iff : ∀ (x : X) (y : Y),
      (θ ≤ A x + B y) ↔ (cut y < 2 ^ K ∧ cut y ≤ (rank x).val) := fun x y => by
    let S := Finset.univ.filter fun i : Fin (2 ^ K) => θ ≤ A (rank.symm i) + B y
    by_cases hne : S.Nonempty
    · have hcut_eq : cut y = (S.min' hne).val := by simp [cut, S, hne]
      rw [hcut_eq]
      constructor
      · intro hθ
        refine ⟨(S.min' hne).isLt, ?_⟩
        have hmem : rank x ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hθ⟩
        exact Fin.le_def.1 (Finset.min'_le S (rank x) hmem)
      · rintro ⟨-, hle⟩
        have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
        have hmin_θ : θ ≤ A (rank.symm (S.min' hne)) + B y := (Finset.mem_filter.1 hmin_mem).2
        have hA_le : A (rank.symm (S.min' hne)) ≤ A x := by
          have := hmono (Fin.le_def.2 hle)
          simpa using this
        linarith
    · have hcut_eq : cut y = 2 ^ K := by simp [cut, S, hne]
      rw [hcut_eq]
      constructor
      · intro hθ
        exfalso
        exact hne ⟨rank x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hθ⟩⟩
      · rintro ⟨hlt, -⟩; exact (lt_irrefl _ hlt).elim
  let bVal (y : Y) : ℕ := if cut y < 2 ^ K then cut y else 0
  have hbVal_lt : ∀ y : Y, bVal y < 2 ^ K := fun y => by
    dsimp only [bVal]
    split_ifs with h
    · exact h
    · exact Nat.pow_pos (by decide)
  have hind_eq : ∀ (x : X) (y : Y),
      (if θ ≤ A x + B y then (1 : ℝ) else 0) =
        (if cut y < 2 ^ K ∧ (rank x).val = bVal y then (1 : ℝ) else 0) +
          ∑ l : Fin K,
            if ((rank x).val / 2 ^ l.val) % 2 = 1 ∧
                (cut y < 2 ^ K ∧ (bVal y / 2 ^ l.val) % 2 = 0) ∧
                (rank x).val / 2 ^ (l.val + 1) = bVal y / 2 ^ (l.val + 1) then (1 : ℝ) else 0 := by
    intro x y
    by_cases hcy : cut y < 2 ^ K
    · have hbv : bVal y = cut y := by simp [bVal, hcy]
      have h1 : (if θ ≤ A x + B y then (1 : ℝ) else 0) =
          if bVal y ≤ (rank x).val then (1 : ℝ) else 0 := by
        have hiff : (θ ≤ A x + B y) ↔ (bVal y ≤ (rank x).val) := by
          rw [hcut_iff, hbv]; simp [hcy]
        simp only [hiff]
      rw [h1, indicator_le_decomp K (rank x).val (bVal y) (rank x).isLt (hbVal_lt y)]
      congr 1
      · simp [hcy]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hiff : ((rank x).val / 2 ^ (l.val + 1) = bVal y / 2 ^ (l.val + 1) ∧
            ((rank x).val / 2 ^ l.val) % 2 = 1 ∧ (bVal y / 2 ^ l.val) % 2 = 0) ↔
            (((rank x).val / 2 ^ l.val) % 2 = 1 ∧ (cut y < 2 ^ K ∧ (bVal y / 2 ^ l.val) % 2 = 0) ∧
              (rank x).val / 2 ^ (l.val + 1) = bVal y / 2 ^ (l.val + 1)) := by
          tauto
        simp only [hiff]
    · have hnot : ¬ (θ ≤ A x + B y) := by rw [hcut_iff]; tauto
      simp [hnot, hcy]
  let emb (m : ℕ) : Fin (2 ^ m) ≃ BitString m :=
    Fintype.equivOfCardEq (by simp [Fintype.card_fin, Fintype.card_bool])
  have hdiv_lt (l : Fin K) {a : ℕ} (ha : a < 2 ^ K) :
      a / 2 ^ (l.val + 1) < 2 ^ (K - (l.val + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← pow_add,
      Nat.sub_add_cancel (by omega)]
    exact ha
  let prefX (l : Fin K) (x : X) : BitString (K - (l.val + 1)) :=
    emb (K - (l.val + 1)) ⟨(rank x).val / 2 ^ (l.val + 1), hdiv_lt l (rank x).isLt⟩
  let prefY (l : Fin K) (y : Y) : BitString (K - (l.val + 1)) :=
    emb (K - (l.val + 1)) ⟨bVal y / 2 ^ (l.val + 1), hdiv_lt l (hbVal_lt y)⟩
  have hind_bound :
      |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
        (if θ ≤ A x + B y then (1 : ℝ) else 0)| ≤ ((K : ℝ) + 1) * (4 * discrepancy ν g) := by
    have hsplit :
        ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          (if θ ≤ A x + B y then (1 : ℝ) else 0) =
        (∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          (if True ∧ cut y < 2 ^ K ∧
              emb K (rank x) = emb K ⟨bVal y, hbVal_lt y⟩ then (1 : ℝ) else 0)) +
        ∑ l : Fin K,
          ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
            (if ((rank x).val / 2 ^ l.val) % 2 = 1 ∧
                (cut y < 2 ^ K ∧ (bVal y / 2 ^ l.val) % 2 = 0) ∧
                prefX l x = prefY l y then (1 : ℝ) else 0) := by
      have hterm0 : ∀ x y,
          (True ∧ cut y < 2 ^ K ∧ emb K (rank x) = emb K ⟨bVal y, hbVal_lt y⟩) ↔
          (cut y < 2 ^ K ∧ (rank x).val = bVal y) := fun x y => by
        simp only [true_and, (emb K).injective.eq_iff, Fin.ext_iff]
      have hterml : ∀ (l : Fin K) x y,
          (((rank x).val / 2 ^ l.val) % 2 = 1 ∧ (cut y < 2 ^ K ∧ (bVal y / 2 ^ l.val) % 2 = 0) ∧
            prefX l x = prefY l y) ↔
          (((rank x).val / 2 ^ l.val) % 2 = 1 ∧ (cut y < 2 ^ K ∧ (bVal y / 2 ^ l.val) % 2 = 0) ∧
            (rank x).val / 2 ^ (l.val + 1) = bVal y / 2 ^ (l.val + 1)) := fun l x y => by
        simp only [prefX, prefY, (emb (K - (l.val + 1))).injective.eq_iff, Fin.ext_iff]
      simp_rw [hterm0, hterml]
      simp_rw [hind_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      trans (∑ x : X, ∑ l : Fin K, ∑ y : Y,
        (ν (x, y)).toReal * signVal (g x y) *
          (if ((rank x).val / 2 ^ l.val) % 2 = 1 ∧ (cut y < 2 ^ K ∧ (bVal y / 2 ^ l.val) % 2 = 0) ∧
              (rank x).val / 2 ^ (l.val + 1) = bVal y / 2 ^ (l.val + 1) then (1 : ℝ) else 0))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hsplit]
    have h0 := abs_sum_mul_indicator_eq_le ν g K
      (fun x => emb K (rank x)) (fun y => emb K ⟨bVal y, hbVal_lt y⟩)
      (fun _ => True) (fun y => cut y < 2 ^ K)
    have hl : ∀ l : Fin K,
        |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          (if ((rank x).val / 2 ^ l.val) % 2 = 1 ∧
              (cut y < 2 ^ K ∧ (bVal y / 2 ^ l.val) % 2 = 0) ∧
              prefX l x = prefY l y then (1 : ℝ) else 0)| ≤ 4 * discrepancy ν g := fun l =>
      abs_sum_mul_indicator_eq_le ν g (K - (l.val + 1)) (prefX l) (prefY l)
        (fun x => ((rank x).val / 2 ^ l.val) % 2 = 1)
        (fun y => cut y < 2 ^ K ∧ (bVal y / 2 ^ l.val) % 2 = 0)
    calc _ ≤ |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
                (if True ∧ cut y < 2 ^ K ∧
                    emb K (rank x) = emb K ⟨bVal y, hbVal_lt y⟩ then (1 : ℝ) else 0)| +
              ∑ l : Fin K, |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
                (if ((rank x).val / 2 ^ l.val) % 2 = 1 ∧
                    (cut y < 2 ^ K ∧ (bVal y / 2 ^ l.val) % 2 = 0) ∧
                    prefX l x = prefY l y then (1 : ℝ) else 0)| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ 4 * discrepancy ν g + ∑ _l : Fin K, (4 * discrepancy ν g) :=
          add_le_add h0 (Finset.sum_le_sum fun l _ => hl l)
      _ = ((K : ℝ) + 1) * (4 * discrepancy ν g) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsign_rew :
      ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) * signVal (decide (θ ≤ A x + B y)) =
      (∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y)) -
        2 * ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          (if θ ≤ A x + B y then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : θ ≤ A x + B y
    · simp only [h, decide_true, signVal_true, ↓reduceIte]; ring
    · simp only [h, decide_false, signVal_false, ↓reduceIte]; ring
  rw [hsign_rew]
  have hfull : |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y)| ≤ discrepancy ν g :=
    abs_sum_le_discrepancy ν g Finset.univ Finset.univ
  calc _ ≤ |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y)| +
            |2 * ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
              (if θ ≤ A x + B y then (1 : ℝ) else 0)| := abs_sub _ _
    _ = |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y)| +
          2 * |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
            (if θ ≤ A x + B y then (1 : ℝ) else 0)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ discrepancy ν g + 2 * (((K : ℝ) + 1) * (4 * discrepancy ν g)) := by linarith
    _ = (8 * (K : ℝ) + 9) * discrepancy ν g := by ring

/-- Pointwise margin for `Cslib.majority`: for every `S : ℕ` (even, odd, or zero) and every
`v : BitString S`, `1 / 2 ≤ signVal (Cslib.majority S v) * ((∑ k, signVal (v k)) - 1 / 2)`. -/
theorem half_le_signVal_majority_mul_sum_sub_half {S : ℕ} (v : BitString S) :
    (1 / 2 : ℝ) ≤ signVal (Cslib.majority S v) * ((∑ k : Fin S, signVal (v k)) - 1 / 2) := by
  rw [BitString.sum_signVal_eq_sub_two_mul_weight]
  cases hm : Cslib.majority S v
  · have hlt : BitString.weight v < (S + 1) / 2 := by
      by_contra hge
      have ht : Cslib.majority S v = true := Cslib.majority_eq_true_iff.2 (not_lt.1 hge)
      rw [ht] at hm; exact Bool.noConfusion hm
    have hnat : 2 * BitString.weight v + 1 ≤ S := by omega
    have hR : 2 * (BitString.weight v : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hnat
    rw [signVal_false, one_mul]; linarith
  · have hge : (S + 1) / 2 ≤ BitString.weight v := Cslib.majority_eq_true_iff.1 hm
    have hnat : S ≤ 2 * BitString.weight v := by omega
    have hR : (S : ℝ) ≤ 2 * (BitString.weight v : ℝ) := by exact_mod_cast hnat
    rw [signVal_true, neg_one_mul]; linarith

/-- **Discriminator-lemma lower bound for majority-of-threshold circuits**: if a majority of `S`
real-weight linear threshold gates on `mA + mB` bits computes `g` on `BitString mA × BitString mB`,
then for every distribution `ν`, `1 ≤ (1 + 2 * S * (8 * mA + 9)) * discrepancy ν g`. -/
theorem one_le_majOfLtf_size_mul_discrepancy {mA mB S : ℕ}
    (g : BitString mA → BitString mB → Bool)
    (weights : Fin S → Fin (mA + mB) → ℝ) (thresholds : Fin S → ℝ)
    (hC : ∀ u : BitString (mA + mB),
      Cslib.majority S (fun k => ltfEval (weights k) (thresholds k) u) =
        g (fun i => u (Fin.castAdd mB i)) (fun j => u (Fin.natAdd mA j)))
    (ν : PMF (BitString mA × BitString mB)) :
    1 ≤ (1 + 2 * (S : ℝ) * (8 * (mA : ℝ) + 9)) * discrepancy ν g := by
  have hC_xy (x : BitString mA) (y : BitString mB) :
      Cslib.majority S (fun k => ltfEval (weights k) (thresholds k) (Fin.append x y)) = g x y := by
    simpa only [Fin.append_left, Fin.append_right] using hC (Fin.append x y)
  have hltf_split (k : Fin S) (x : BitString mA) (y : BitString mB) :
      ltfEval (weights k) (thresholds k) (Fin.append x y) =
        decide (thresholds k ≤
          (∑ i : Fin mA, weights k (Fin.castAdd mB i) * (x i).toNat) +
          (∑ j : Fin mB, weights k (Fin.natAdd mA j) * (y j).toNat)) := by
    unfold ltfEval
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have hpt : ∀ x y,
      (1 / 2 : ℝ) ≤ signVal (g x y) *
        ((∑ k : Fin S, signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))) - 1 / 2) :=
    fun x y => by
      rw [← hC_xy x y]
      exact half_le_signVal_majority_mul_sum_sub_half _
  have havg : (1 / 2 : ℝ) ≤
      ∑ x : BitString mA, ∑ y : BitString mB, (ν (x, y)).toReal *
        (signVal (g x y) *
          ((∑ k : Fin S,
            signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))) - 1 / 2)) := by
    calc (1 / 2 : ℝ) = ∑ x : BitString mA, ∑ y : BitString mB, (ν (x, y)).toReal * (1 / 2) := by
          simp_rw [← Finset.sum_mul]
          rw [← Fintype.sum_prod_type',
            show (∑ p : BitString mA × BitString mB, (ν p).toReal) = 1 from
              Cslib.Probability.PMF.sum_toReal ν, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hpt x y) ENNReal.toReal_nonneg
  have hexp :
      ∑ x : BitString mA, ∑ y : BitString mB, (ν (x, y)).toReal *
        (signVal (g x y) *
          ((∑ k : Fin S,
            signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))) - 1 / 2)) =
      (∑ k : Fin S, ∑ x : BitString mA, ∑ y : BitString mB,
        (ν (x, y)).toReal * signVal (g x y) *
          signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))) -
      (1 / 2 : ℝ) * ∑ x : BitString mA, ∑ y : BitString mB,
        (ν (x, y)).toReal * signVal (g x y) := by
    have hsplit : ∀ x y,
        (ν (x, y)).toReal * (signVal (g x y) *
          ((∑ k : Fin S,
            signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))) - 1 / 2)) =
        (∑ k : Fin S, (ν (x, y)).toReal * signVal (g x y) *
          signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))) -
        (1 / 2 : ℝ) * ((ν (x, y)).toReal * signVal (g x y)) := fun x y => by
      rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    · trans (∑ x : BitString mA, ∑ k : Fin S, ∑ y : BitString mB,
        (ν (x, y)).toReal * signVal (g x y) *
          signVal (ltfEval (weights k) (thresholds k) (Fin.append x y)))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · exact Finset.sum_comm
    · simp_rw [← Finset.mul_sum]
  have hcardA : Fintype.card (BitString mA) = 2 ^ mA := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have hk_bound : ∀ k : Fin S,
      |∑ x : BitString mA, ∑ y : BitString mB,
        (ν (x, y)).toReal * signVal (g x y) *
          signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))| ≤
      (8 * (mA : ℝ) + 9) * discrepancy ν g := fun k => by
    simp_rw [hltf_split k]
    exact abs_sum_mul_signVal_ltf_le hcardA ν g
      (fun x => ∑ i : Fin mA, weights k (Fin.castAdd mB i) * (x i).toNat)
      (fun y => ∑ j : Fin mB, weights k (Fin.natAdd mA j) * (y j).toNat)
      (thresholds k)
  have hfull : |∑ x : BitString mA, ∑ y : BitString mB,
      (ν (x, y)).toReal * signVal (g x y)| ≤ discrepancy ν g :=
    abs_sum_le_discrepancy ν g Finset.univ Finset.univ
  have hhalf_le : (1 / 2 : ℝ) ≤
      ((S : ℝ) * (8 * (mA : ℝ) + 9) + 1 / 2) * discrepancy ν g := by
    calc (1 / 2 : ℝ)
        ≤ (∑ k : Fin S, ∑ x : BitString mA, ∑ y : BitString mB,
              (ν (x, y)).toReal * signVal (g x y) *
                signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))) -
            (1 / 2 : ℝ) * ∑ x : BitString mA, ∑ y : BitString mB,
              (ν (x, y)).toReal * signVal (g x y) := by rwa [← hexp]
      _ ≤ |(∑ k : Fin S, ∑ x : BitString mA, ∑ y : BitString mB,
              (ν (x, y)).toReal * signVal (g x y) *
                signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))) -
            (1 / 2 : ℝ) * ∑ x : BitString mA, ∑ y : BitString mB,
              (ν (x, y)).toReal * signVal (g x y)| := le_abs_self _
      _ ≤ |∑ k : Fin S, ∑ x : BitString mA, ∑ y : BitString mB,
              (ν (x, y)).toReal * signVal (g x y) *
                signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))| +
            |(1 / 2 : ℝ) * ∑ x : BitString mA, ∑ y : BitString mB,
              (ν (x, y)).toReal * signVal (g x y)| := abs_sub _ _
      _ ≤ (∑ k : Fin S, |∑ x : BitString mA, ∑ y : BitString mB,
              (ν (x, y)).toReal * signVal (g x y) *
                signVal (ltfEval (weights k) (thresholds k) (Fin.append x y))|) +
            (1 / 2 : ℝ) * |∑ x : BitString mA, ∑ y : BitString mB,
              (ν (x, y)).toReal * signVal (g x y)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
      _ ≤ (∑ _k : Fin S, ((8 * (mA : ℝ) + 9) * discrepancy ν g)) +
            (1 / 2 : ℝ) * discrepancy ν g :=
          add_le_add (Finset.sum_le_sum fun k _ => hk_bound k)
            (mul_le_mul_of_nonneg_left hfull (by norm_num))
      _ = ((S : ℝ) * (8 * (mA : ℝ) + 9) + 1 / 2) * discrepancy ν g := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

end Cslib.Communication
