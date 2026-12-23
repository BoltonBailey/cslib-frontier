/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.KloostermanWeilBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Modular Inverses in Short Intervals via Weil Kloosterman Bounds

This module proves equidistribution of modular inverses `x ↦ c * x⁻¹` between short modular
intervals `modInterval a₀ L, modInterval b₀ M ⊆ ZMod p` for every prime `p` (including `p = 2`),
combining the discrete Fourier `L¹` bound for modular intervals with Weil's `2 √p` Kloosterman
bound from `KloostermanWeilBound`.

## Main results

* `Cslib.NumberTheory.modInterval`: modular interval `(range L).image (fun k => a₀ + k)` in
  `ZMod p`.
* `Cslib.NumberTheory.abs_card_inv_mem_interval_sub_le`: equidistribution bound
  `|#{x ∈ modInterval a₀ L | x ≠ 0 ∧ c * x⁻¹ ∈ modInterval b₀ M} - L * M / p| ≤
    2 * √p * (1 + log p) ^ 2 + 1`.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. 53, 2004, Ch. 11.
-/

public section

namespace Cslib.NumberTheory

open Finset
open scoped BigOperators

/-- Modular interval `{a₀, a₀ + 1, …, a₀ + L - 1}` in `ZMod n`. -/
@[expose] def modInterval {n : ℕ} (a₀ : ZMod n) (L : ℕ) : Finset (ZMod n) :=
  (range L).image fun k : ℕ => a₀ + (k : ZMod n)

section ModInvShortInterval

variable {p : ℕ} [Fact p.Prime]

private theorem injOn_add_natCast_range (c₀ : ZMod p) {K : ℕ}
    (hK : K ≤ p) : Set.InjOn (fun k : ℕ => c₀ + (k : ZMod p)) ↑(range K) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [← ZMod.val_natCast_of_lt ((mem_range.mp hk₁).trans_le hK),
    ← ZMod.val_natCast_of_lt ((mem_range.mp hk₂).trans_le hK), add_left_cancel heq]

private theorem card_modInterval (a₀ : ZMod p) {L : ℕ} (hL : L ≤ p) :
    #(modInterval a₀ L) = L := by
  rw [modInterval, card_image_of_injOn (injOn_add_natCast_range a₀ hL), card_range]

private theorem norm_one_sub_exp_two_mul_I {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    ‖(1 : ℂ) - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.sin θ := by
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (hpi.trans (by linarith only [Real.pi_pos]))
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (1 : ℂ) - ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) =
      ((1 - Real.cos (2 * θ) : ℝ) : ℂ) + ((-Real.sin (2 * θ) : ℝ) : ℂ) * Complex.I by
        push_cast
        ring,
    Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination Real.cos_sq_add_sin_sq (2 * θ) - 2 * Real.cos_two_mul_eq_one_sub θ

private theorem sum_norm_interval_fourier_le (a₀ : ZMod p) {L : ℕ} (hL : L ≤ p) :
    (∑ s ∈ (univ : Finset (ZMod p)).erase 0,
        ‖∑ x ∈ modInterval a₀ L, ZMod.stdAddChar (-s * x)‖) ≤
      (p : ℝ) * (1 + Real.log p) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hgeom : ∀ s : ZMod p, s ≠ 0 →
      ‖∑ x ∈ modInterval a₀ L, ZMod.stdAddChar (-s * x)‖ ≤
        2 / ‖(1 : ℂ) - ZMod.stdAddChar (-s)‖ := fun s hs0 => by
    rw [modInterval, sum_image (injOn_add_natCast_range a₀ hL),
      sum_congr rfl (g := fun k => ZMod.stdAddChar (-s * a₀) * (ZMod.stdAddChar (-s)) ^ k)
        fun k _ => by
          rw [mul_add, ZMod.stdAddChar.map_add_eq_mul, ← ZMod.stdAddChar.map_nsmul_eq_pow,
            nsmul_eq_mul, mul_comm (k : ZMod p)],
      ← mul_sum, norm_mul, addChar_norm_one, one_mul]
    have hζ_ne1 : ZMod.stdAddChar (-s) ≠ 1 := fun h1 => neg_ne_zero.mpr hs0
      (ZMod.injective_stdAddChar (h1.trans ZMod.stdAddChar.map_zero_eq_one.symm))
    refine (le_div_iff₀' (norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne1.symm))).mpr ?_
    rw [← norm_mul, mul_comm, geom_sum_mul_neg]
    exact (norm_sub_le _ _).trans_eq
      (by rw [norm_one, norm_pow, addChar_norm_one, one_pow, one_add_one_eq_two])
  rcases hp.eq_two_or_odd' with rfl | ⟨k, hk⟩
  · rw [show (univ : Finset (ZMod 2)).erase 0 = {1} from eq_singleton_iff_unique_mem.mpr
      ⟨mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩, fun x hx => ZMod.val_injective 2
        (Nat.le_antisymm (Nat.le_of_lt_succ x.val_lt)
          (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp (mem_erase.mp hx).1)))⟩, sum_singleton]
    have hstd1 : ZMod.stdAddChar (-(1 : ZMod 2)) = -1 := by
      simpa [mul_assoc, Complex.exp_pi_mul_I] using ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
    have hle1 : ‖∑ x ∈ modInterval a₀ L, ZMod.stdAddChar (-1 * x)‖ ≤ 1 :=
      (hgeom 1 one_ne_zero).trans_eq (by
        rw [hstd1]
        norm_num)
    have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    push_cast
    linarith only [hle1, hlog2]
  · let m : ℕ := (p - 1) / 2
    have hm_pos : 1 ≤ m :=
      Nat.div_pos (Nat.le_sub_one_of_lt (lt_of_le_of_ne hp.two_le (by omega))) zero_lt_two
    let pmMap (rb : ℕ × Bool) : ZMod p := if rb.2 then (rb.1 : ZMod p) else -(rb.1 : ZMod p)
    have hsub : (univ : Finset (ZMod p)).erase 0 ⊆
        ((Icc 1 m) ×ˢ (univ : Finset Bool)).image pmMap := fun s hs => by
      have hsv1 : 1 ≤ s.val := Nat.pos_of_ne_zero fun h =>
        (mem_erase.mp hs).1 ((ZMod.val_eq_zero s).mp h)
      have hsv_lt := s.val_lt
      rw [mem_image]
      by_cases hle : s.val ≤ m
      · exact ⟨(s.val, true), mem_product.mpr ⟨mem_Icc.mpr ⟨hsv1, hle⟩, mem_univ _⟩,
          ZMod.natCast_zmod_val s⟩
      · refine ⟨(p - s.val, false), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_univ _⟩,
          ?_⟩
        simp only [pmMap, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hsv_lt.le,
          CharP.cast_eq_zero (ZMod p) p, zero_sub, neg_neg, ZMod.natCast_zmod_val s]
    have hsin : ∀ r ∈ Icc 1 m, ∀ b : Bool,
        ‖∑ x ∈ modInterval a₀ L, ZMod.stdAddChar (-pmMap (r, b) * x)‖ ≤
          (p : ℝ) / (2 * (r : ℝ)) := fun r hr b => by
      obtain ⟨hr1, hrm⟩ := mem_Icc.mp hr
      have hr_ne0 : (r : ZMod p) ≠ 0 :=
        mt (ZMod.natCast_eq_zero_iff r p).mp (Nat.not_dvd_of_pos_of_lt hr1 (by omega))
      have hpm_ne : pmMap (r, b) ≠ 0 := by
        cases b <;> simp only [pmMap, Bool.false_eq_true, ↓reduceIte, neg_ne_zero, hr_ne0, ne_eq,
          not_false_eq_true]
      let θ : ℝ := Real.pi * (r : ℝ) / (p : ℝ)
      have hθ_nn : 0 ≤ θ := by positivity
      have hθ_le : θ ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : r * 2 ≤ p)) Real.pi_pos.le
      have hpos_r : ‖(1 : ℂ) - ZMod.stdAddChar (r : ZMod p)‖ = 2 * Real.sin θ := by
        rw [← Int.cast_natCast (R := ZMod p), ZMod.stdAddChar_coe (N := p) (r : ℤ),
          show 2 * (Real.pi : ℂ) * Complex.I * ((r : ℤ) : ℂ) / (p : ℂ) =
            ((2 * θ : ℝ) : ℂ) * Complex.I by
              push_cast [θ]
              ring]
        exact norm_one_sub_exp_two_mul_I hθ_nn hθ_le
      have hdenom : ‖(1 : ℂ) - ZMod.stdAddChar (-pmMap (r, b))‖ = 2 * Real.sin θ := by
        cases b
        · simpa only [pmMap, Bool.false_eq_true, ↓reduceIte, neg_neg] using hpos_r
        · rw [show -pmMap (r, true) = -(r : ZMod p) from rfl, ← norm_star, star_sub,
            star_one, ← starRingEnd_apply, ← AddChar.map_neg_eq_conj, neg_neg, hpos_r]
      have hjordan : 4 * (r : ℝ) / (p : ℝ) ≤ 2 * Real.sin θ := by
        have hsin := Real.mul_le_sin hθ_nn hθ_le
        rw [show 4 * (r : ℝ) / (p : ℝ) = 2 * (2 / Real.pi * θ) by
          dsimp only [θ]
          field_simp [Real.pi_pos.ne', hp_pos.ne']
          norm_num]
        linarith only [hsin]
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      refine (hgeom _ hpm_ne).trans ((div_le_div_of_nonneg_left zero_le_two (by positivity)
        (hdenom ▸ hjordan)).trans_eq ?_)
      field_simp [hp_pos.ne', hr_pos.ne']
      norm_num
    refine ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans
      (sum_image_le_of_nonneg fun _ _ => norm_nonneg _)).trans
        ((sum_le_sum fun rb hrb => hsin rb.1 (mem_product.mp hrb).1 rb.2).trans ?_)
    rw [sum_product, sum_congr rfl (g := fun r : ℕ => (p : ℝ) * (r : ℝ)⁻¹) fun r _ => by
      rw [Fintype.sum_bool]
      dsimp only
      ring, ← mul_sum,
      show (∑ r ∈ Icc 1 m, (r : ℝ)⁻¹) = (harmonic m : ℝ) by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        exact sum_congr rfl fun r _ => by rw [Rat.cast_inv, Rat.cast_natCast]]
    exact mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log m).trans (add_le_add le_rfl
      (Real.log_le_log (Nat.cast_pos.mpr hm_pos) (by exact_mod_cast (by omega : m ≤ p))))) hp_pos.le

private theorem card_inv_mem_finset_fourier (I J : Finset (ZMod p)) (c : ZMod p) :
    ((p : ℂ) ^ 2) * ((#{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J} : ℕ) : ℂ) =
      ∑ s : ZMod p, ∑ t : ZMod p,
        (∑ u ∈ I, ZMod.stdAddChar (-s * u)) * (∑ v ∈ J, ZMod.stdAddChar (-t * v)) *
          kloostermanSum ZMod.stdAddChar s (t * c) := by
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hN_u : #{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J} =
      #{x : (ZMod p)ˣ | (x : ZMod p) ∈ I ∧ c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J} :=
    card_bij (fun x hx => Units.mk0 x (mem_filter.mp hx).2.1)
      (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).1, by
        simpa only [Units.val_inv_eq_inv_val, Units.val_mk0] using (mem_filter.mp hx).2.2⟩)
      (fun _ _ _ _ => congrArg Units.val)
      (fun u hu => ⟨(u : ZMod p), mem_filter.mpr ⟨(mem_filter.mp hu).2.1, u.ne_zero, by
        simpa only [Units.val_inv_eq_inv_val] using (mem_filter.mp hu).2.2⟩, Units.ext rfl⟩)
  symm
  dsimp only [kloostermanSum]
  rw [show (∑ s : ZMod p, ∑ t : ZMod p,
        (∑ u ∈ I, ψ (-s * u)) * (∑ v ∈ J, ψ (-t * v)) *
          ∑ x : (ZMod p)ˣ, ψ (s * (x : ZMod p) + t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      ∑ x : (ZMod p)ˣ,
        (∑ u ∈ I, ∑ s : ZMod p, ψ (s * ((x : ZMod p) - u))) *
          (∑ v ∈ J, ∑ t : ZMod p, ψ (t * (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) - v))) by
    simp_rw [fun s t => show (∑ u ∈ I, ψ (-s * u)) * (∑ v ∈ J, ψ (-t * v)) *
        ∑ x : (ZMod p)ˣ, ψ (s * (x : ZMod p) + t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      ∑ x : (ZMod p)ˣ, ((∑ u ∈ I, ψ (-s * u)) * ψ (s * (x : ZMod p))) *
        ((∑ v ∈ J, ψ (-t * v)) * ψ (t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) by
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by
            rw [ψ.map_add_eq_mul]
            ring]
    rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [← mul_sum]
    rw [← sum_mul]
    refine congrArg₂ (· * ·) ?_ ?_ <;>
    · simp_rw [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
        rw [← ψ.map_add_eq_mul]
        exact congrArg ψ (by ring)]
  simp only [ψ, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), Nat.cast_ite,
    Nat.cast_zero, sub_eq_zero, ZMod.card, Finset.sum_ite_eq]
  have hind : ∀ x : (ZMod p)ˣ,
      (if (x : ZMod p) ∈ I then (p : ℂ) else 0) *
          (if c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J then (p : ℂ) else 0) =
        if (x : ZMod p) ∈ I ∧ c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J
        then (p : ℂ) ^ 2 else 0 := fun x => by
    by_cases h1 : (x : ZMod p) ∈ I <;> by_cases h2 : c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, sq]
  simp_rw [hind, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hN_u, mul_comm]

private theorem sum_erase_zero_fourier_finset (S : Finset (ZMod p)) :
    (∑ s ∈ (univ : Finset (ZMod p)).erase 0, ∑ u ∈ S, ZMod.stdAddChar (-s * u)) =
      (if (0 : ZMod p) ∈ S then (p : ℂ) else 0) - (#S : ℂ) := by
  have hsplit := add_sum_erase univ (fun s : ZMod p => ∑ u ∈ S, ZMod.stdAddChar (-s * u))
    (mem_univ 0)
  rw [show (∑ u ∈ S, ZMod.stdAddChar (-(0 : ZMod p) * u)) = (#S : ℂ) by
      simp [ZMod.stdAddChar.map_zero_eq_one],
    show (∑ s : ZMod p, ∑ u ∈ S, ZMod.stdAddChar (-s * u)) =
        if (0 : ZMod p) ∈ S then (p : ℂ) else 0 by
      rw [sum_comm, sum_congr rfl (g := fun u => if u = 0 then (p : ℂ) else 0) fun u _ => by
        rw [sum_congr rfl fun s _ => congrArg ZMod.stdAddChar (by ring : -s * u = s * (-u)),
          AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), Nat.cast_ite, Nat.cast_zero,
          ZMod.card]
        exact if_congr neg_eq_zero rfl rfl, Finset.sum_ite_eq']] at hsplit
  linear_combination hsplit

/-- Weil modular-inverse equidistribution in short intervals: for every prime `p` (including
`p = 2`), every `c ≠ 0`, and all modular intervals `I = modInterval a₀ L`, `J = modInterval b₀ M`
of lengths `L, M ≤ p`,
`|#{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J} - L * M / p| ≤ 2 * √p * (1 + log p) ^ 2 + 1`. -/
theorem abs_card_inv_mem_interval_sub_le {c : ZMod p} (hc : c ≠ 0)
    (a₀ b₀ : ZMod p) {L M : ℕ} (hL : L ≤ p) (hM : M ≤ p) :
    |(#{x ∈ modInterval a₀ L | x ≠ 0 ∧ c * x⁻¹ ∈ modInterval b₀ M} : ℝ) - (L * M : ℝ) / p| ≤
      2 * Real.sqrt p * (1 + Real.log p) ^ 2 + 1 := by
  let I := modInterval a₀ L
  let J := modInterval b₀ M
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne_C : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcard_I : #I = L := card_modInterval a₀ hL
  have hcard_J : #J = M := card_modInterval b₀ hM
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hψ : ψ ≠ 1 := fun h =>
    ZMod.isPrimitive_stdAddChar p (one_ne_zero : (1 : ZMod p) ≠ 0) (by rwa [AddChar.mulShift_one])
  let N_cnt : ℕ := #{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J}
  let fI (s : ZMod p) : ℂ := ∑ u ∈ I, ψ (-s * u)
  let fJ (t : ZMod p) : ℂ := ∑ v ∈ J, ψ (-t * v)
  let nzZ : Finset (ZMod p) := univ.erase 0
  have hfI_0 : fI 0 = (L : ℂ) := by simp [fI, ψ, ZMod.stdAddChar.map_zero_eq_one, hcard_I]
  have hfJ_0 : fJ 0 = (M : ℂ) := by simp [fJ, ψ, ZMod.stdAddChar.map_zero_eq_one, hcard_J]
  have hK00 : kloostermanSum ψ 0 0 = ((p - 1 : ℕ) : ℂ) := by
    simp only [kloostermanSum, zero_mul, add_zero, ψ.map_zero_eq_one, sum_const, card_univ,
      Fintype.card_units, ZMod.card, nsmul_eq_mul, mul_one]
  let errZero : ℝ := ((L : ℝ) * (M : ℝ)) / ((p : ℝ) ^ 2) -
    (if (0 : ZMod p) ∈ J then (L : ℝ) / (p : ℝ) else 0) -
    (if (0 : ZMod p) ∈ I then (M : ℝ) / (p : ℝ) else 0)
  have herr_abs : |errZero| ≤ 1 := by
    rw [show errZero = ((L : ℝ) / (p : ℝ)) * ((M : ℝ) / (p : ℝ)) -
      (if (0 : ZMod p) ∈ J then (L : ℝ) / (p : ℝ) else 0) -
      (if (0 : ZMod p) ∈ I then (M : ℝ) / (p : ℝ) else 0) by
        simp only [errZero, sq, div_mul_div_comm], abs_le]
    obtain ⟨h1, h2, h3, h4⟩ := (⟨(div_le_one hp_pos).mpr (Nat.cast_le.mpr hL),
      div_nonneg (Nat.cast_nonneg L) hp_pos.le, (div_le_one hp_pos).mpr (Nat.cast_le.mpr hM),
      div_nonneg (Nat.cast_nonneg M) hp_pos.le⟩ : _ ∧ _ ∧ _ ∧ _)
    split_ifs <;> constructor <;> nlinarith only [h1, h2, h3, h4]
  have hdecomp : ((p : ℂ) ^ 2) * (((N_cnt : ℝ) - ((L * M : ℝ) / (p : ℝ)) - errZero : ℝ) : ℂ) =
      ∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c) := by
    have hs0 : (∑ t : ZMod p, fI 0 * fJ t * kloostermanSum ψ 0 (t * c)) =
        (L : ℂ) * (M : ℂ) * ((p - 1 : ℕ) : ℂ) -
          (L : ℂ) * ((if (0 : ZMod p) ∈ J then (p : ℂ) else 0) - (M : ℂ)) := by
      rw [← add_sum_erase univ _ (mem_univ (0 : ZMod p)), zero_mul, hK00, hfI_0, hfJ_0,
        sum_congr rfl (g := fun t => -((L : ℂ) * fJ t)) fun t ht => by
          rw [kloostermanSum_zero_left (ZMod p) hψ (mul_ne_zero (mem_erase.mp ht).1 hc)]
          ring, sum_neg_distrib, ← mul_sum, sum_erase_zero_fourier_finset J, hcard_J]
      ring
    have hsnz : (∑ s ∈ nzZ, ∑ t : ZMod p, fI s * fJ t * kloostermanSum ψ s (t * c)) =
        -(M : ℂ) * ((if (0 : ZMod p) ∈ I then (p : ℂ) else 0) - (L : ℂ)) +
          ∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c) := by
      rw [sum_congr rfl
        (g := fun s => -(M : ℂ) * fI s + ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c))
        fun s hs => by
          rw [← add_sum_erase univ _ (mem_univ (0 : ZMod p)), zero_mul, kloostermanSum_comm ψ s 0,
            kloostermanSum_zero_left (ZMod p) hψ (mem_erase.mp hs).1, hfJ_0]
          ring,
        sum_add_distrib, ← mul_sum, sum_erase_zero_fourier_finset I, hcard_I]
    have hp2_div : ∀ x : ℂ, (p : ℂ) ^ 2 * (x / (p : ℂ)) = (p : ℂ) * x := fun x => by
      rw [sq, mul_assoc, mul_div_cancel₀ _ hp_ne_C]
    dsimp only [N_cnt, errZero]
    conv_lhs =>
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast, apply_ite (Complex.ofReal : ℝ → ℂ), Complex.ofReal_zero,
        mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hp_ne_C), mul_ite, mul_zero, hp2_div, mul_assoc]
    rw [card_inv_mem_finset_fourier I J c,
      ← add_sum_erase univ (fun s => ∑ t, fI s * fJ t * kloostermanSum ψ s (t * c)) (mem_univ 0),
      hs0, hsnz, Nat.cast_sub hp.pos, Nat.cast_one]
    split_ifs <;> ring
  have hnorm := congrArg norm hdecomp
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have htail : (p : ℝ) ^ 2 * |(N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) - errZero| ≤
      (p : ℝ) ^ 2 * (2 * Real.sqrt p * (1 + Real.log p) ^ 2) := by
    rw [hnorm]
    have h1 : ‖∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c)‖ ≤
        (2 * Real.sqrt p) * ((∑ s ∈ nzZ, ‖fI s‖) * (∑ t ∈ nzZ, ‖fJ t‖)) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun s hs => (norm_sum_le _ _).trans
        (sum_le_sum (g := fun t => (2 * Real.sqrt p) * (‖fI s‖ * ‖fJ t‖)) fun t _ => ?_)).trans_eq
          (by simp_rw [← mul_sum, ← sum_mul]))
      have hk := (norm_kloostermanSum_le_two_mul_sqrt (ZMod p) hψ
        (a := s) (b := t * c) (Or.inl (mem_erase.mp hs).1)).1
      rw [ZMod.card] at hk
      rw [norm_mul, norm_mul, mul_comm _ ‖kloostermanSum _ _ _‖]
      exact mul_le_mul_of_nonneg_right hk (by positivity)
    have hIJ := mul_le_mul (sum_norm_interval_fourier_le a₀ hL) (sum_norm_interval_fourier_le b₀ hM)
      (sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg hp_pos.le (add_nonneg zero_le_one
        (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))))
    exact (h1.trans (mul_le_mul_of_nonneg_left hIJ (by positivity))).trans_eq (by ring)
  have htri : |(N_cnt : ℝ) - (L * M : ℝ) / p| ≤
      |(N_cnt : ℝ) - (L * M : ℝ) / p - errZero| + |errZero| := by
    simpa only [sub_add_cancel] using abs_add_le ((N_cnt : ℝ) - (L * M : ℝ) / p - errZero) errZero
  linarith only [le_of_mul_le_mul_left htail (by positivity), htri, herr_abs]

end ModInvShortInterval

end Cslib.NumberTheory
