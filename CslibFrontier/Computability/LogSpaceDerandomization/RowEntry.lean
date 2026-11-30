/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.CopyStage
public import CslibFrontier.Computability.LogSpaceDerandomization.DenseRowRecipes
import CslibFrontier.Foundations.Analysis.RootError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Entry functions of compressed rows

The compression of a normalized row applies a scalar function to the entries, a gate to their
rank and a clipped denominator. `Matrix.RowEntry` lists what the compression argument uses of the
scalar function. The bins of the routed hierarchy matrices satisfy it with constants that do not
depend on the bin or the scale (`Matrix.exists_copyBin_rowEntry`).

## Main definitions

* `Matrix.RowEntry`: the requirements on an entry function.

## Main results

* `Matrix.exists_copyFraction_root_dist`: the copy shares have Lipschitz fourth roots.
* `Matrix.boundedRoutedBinCutoff_rowEntry`: the routed bins are entry functions.
* `Matrix.exists_copyBin_rowEntry`: the bins of the copies are entry functions with one constant.
-/

@[expose] public section

open Cslib

namespace Matrix

/-- The requirements on the entry function of a compressed row: it vanishes below a positive
threshold `e`, is constant above `T`, and has a Lipschitz fourth root bounded by `R`. -/
structure RowEntry (φ : ℝ → ℝ) (e T R L : ℝ) : Prop where
  /-- The function is nonnegative. -/
  nonneg (d : ℝ) : 0 ≤ φ d
  /-- The function vanishes up to the threshold. -/
  zero (d : ℝ) : d ≤ e → φ d = 0
  /-- The function is constant from `T` on. -/
  saturates (d d' : ℝ) : T ≤ d → T ≤ d' → φ d = φ d'
  /-- The fourth root is bounded. -/
  root_le (d : ℝ) : φ d ^ (4⁻¹ : ℝ) ≤ R
  /-- The fourth root is Lipschitz. -/
  root_dist (d d' : ℝ) : |φ d ^ (4⁻¹ : ℝ) - φ d' ^ (4⁻¹ : ℝ)| ≤ L * |d - d'|

private theorem root_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (4⁻¹ : ℝ)) ^ 4 = x :=
  Real.rpow_inv_natCast_pow hx four_ne_zero

/-- The fourth root has slope at most `c ^ (-3 / 4)` from `c` on. -/
private theorem rpow_root_dist {a b : ℝ} {c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |a ^ (4⁻¹ : ℝ) - b ^ (4⁻¹ : ℝ)| ≤ (c ^ (4⁻¹ : ℝ))⁻¹ ^ 3 * |a - b| := by
  set u := a ^ (4⁻¹ : ℝ) with hu
  set v := b ^ (4⁻¹ : ℝ) with hv
  set w := c ^ (4⁻¹ : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hc _
  have hwu : w ≤ u := Real.rpow_le_rpow hc.le ha (by norm_num)
  have hwv : w ≤ v := Real.rpow_le_rpow hc.le hb (by norm_num)
  have hab : a - b = (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by
    rw [← root_pow (hc.le.trans ha), ← root_pow (hc.le.trans hb)]; ring
  have hf : w ^ 3 ≤ u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 := by
    have := pow_le_pow_left₀ hw0.le hwu 3
    have : 0 ≤ u := hw0.le.trans hwu
    have : 0 ≤ v := hw0.le.trans hwv
    have : 0 ≤ u ^ 2 * v + u * v ^ 2 + v ^ 3 := by positivity
    linarith
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), hab, abs_mul,
    abs_of_nonneg ((pow_pos hw0 3).le.trans hf)]
  exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)

private theorem mul_dist {u v u' v' A B : ℝ} (hu : |u| ≤ A) (hv : |v'| ≤ B) :
    |u * v - u' * v'| ≤ A * |v - v'| + B * |u - u'| := by
  have h : u * v - u' * v' = u * (v - v') + v' * (u - u') := by ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

/-- The share of a copy has a Lipschitz fourth root: that of the primary copy is at least
`1 / (m + 1)`, and the others are multiples of the copy cutoff. -/
theorem exists_copyFraction_root_dist {χ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ χ t) (h1 : ∀ t, χ t ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (hχ : ∀ s t, |χ s ^ (4⁻¹ : ℝ) - χ t ^ (4⁻¹ : ℝ)| ≤ K * |s - t|)
    (m : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (j : Fin (m + 1)) (s t : ℝ),
      |copyFraction χ m s j ^ (4⁻¹ : ℝ) - copyFraction χ m t j ^ (4⁻¹ : ℝ)| ≤ L * |s - t| := by
  set c : ℝ := 1 / (m + 1) with hc
  have hc0 : 0 < c := by positivity
  have hlip (s t : ℝ) : |χ s - χ t| ≤ 4 * K * |s - t| :=
    abs_sub_le_four_mul_root_lipschitz (L := ⟨K, hK⟩) (fun z => ⟨h0 z, h1 z⟩)
      (LipschitzWith.of_dist_le_mul fun s t => by
        rw [Real.dist_eq, Real.dist_eq]; exact hχ s t) s t
  have hm : (m : ℝ) / (m + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hmc : (m : ℝ) / (m + 1) = 1 - c := by rw [hc]; field_simp; ring
  refine ⟨(c ^ (4⁻¹ : ℝ))⁻¹ ^ 3 * (4 * K) + K, by positivity, fun j s t => ?_⟩
  have hst := abs_nonneg (s - t)
  by_cases hj : j = 0
  · subst hj
    have hlow (t : ℝ) : c ≤ 1 - (m : ℝ) / (m + 1) * χ t := by
      rw [hmc]; nlinarith [h0 t, h1 t, hmc ▸ (show (0 : ℝ) ≤ m / (m + 1) by positivity)]
    simp only [copyFraction, ↓reduceIte]
    refine (rpow_root_dist hc0 (hlow s) (hlow t)).trans ?_
    have hdiff : |1 - (m : ℝ) / (m + 1) * χ s - (1 - (m : ℝ) / (m + 1) * χ t)| ≤
        4 * K * |s - t| := by
      rw [show 1 - (m : ℝ) / (m + 1) * χ s - (1 - (m : ℝ) / (m + 1) * χ t) =
        -((m : ℝ) / (m + 1) * (χ s - χ t)) by ring, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hlip s t)
    have := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ (c ^ (4⁻¹ : ℝ))⁻¹ ^ 3)
    nlinarith
  · simp only [copyFraction, hj, ↓reduceIte, div_eq_mul_inv]
    have hinv : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    have hinv1 : (((m : ℝ) + 1)⁻¹) ^ (4⁻¹ : ℝ) ≤ 1 :=
      Real.rpow_le_one hinv (inv_le_one_of_one_le₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]))
        (by norm_num)
    rw [Real.mul_rpow (h0 s) hinv, Real.mul_rpow (h0 t) hinv, ← sub_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hinv _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) hinv1).trans ((hχ s t).trans ?_)
    have : 0 ≤ (c ^ (4⁻¹ : ℝ))⁻¹ ^ 3 * (4 * K) * |s - t| := by positivity
    nlinarith

/-- A fourth root of a product of an entry `v` in `[0, B]`, a weight that vanishes for
`v ≤ 1 / 2`, and a share: the Lipschitz constants add up with the ranges. -/
private theorem entry_root_dist {B : ℝ} (hB : 1 / 2 ≤ B) {w r : ℝ → ℝ} {Kw Kr : ℝ}
    (hw0 : ∀ d, 0 ≤ w d) (hw1 : ∀ d, w d ≤ 1) (hr0 : ∀ d, 0 ≤ r d) (hr1 : ∀ d, r d ≤ 1)
    (hlow : ∀ d, d ≤ 1 / 2 → w d = 0)
    (hw : ∀ s t, |w s ^ (4⁻¹ : ℝ) - w t ^ (4⁻¹ : ℝ)| ≤ Kw * |s - t|)
    (hr : ∀ s t, |r s ^ (4⁻¹ : ℝ) - r t ^ (4⁻¹ : ℝ)| ≤ Kr * |s - t|) (s t : ℝ)
    (hs : B < s → w s = 0) (ht : B < t → w t = 0) :
    |(s * w s * r s) ^ (4⁻¹ : ℝ) - (t * w t * r t) ^ (4⁻¹ : ℝ)| ≤
      ((1 + B) * (Kw + Kr) + 2) * |s - t| := by
  have hB0 : 0 < B := by linarith
  have hKw : 0 ≤ Kw * |s - t| := (abs_nonneg _).trans (hw s t)
  have hKr : 0 ≤ Kr * |s - t| := (abs_nonneg _).trans (hr s t)
  let e (d : ℝ) : ℝ := max (1 / 2) (min B d)
  have he (d : ℝ) : 1 / 2 ≤ e d := le_max_left _ _
  have heB (d : ℝ) : e d ≤ B := max_le hB (min_le_left _ _)
  have hW0 (d : ℝ) : 0 ≤ w d ^ (4⁻¹ : ℝ) := Real.rpow_nonneg (hw0 d) _
  have hW1 (d : ℝ) : w d ^ (4⁻¹ : ℝ) ≤ 1 := Real.rpow_le_one (hw0 d) (hw1 d) (by norm_num)
  have hR0 (d : ℝ) : 0 ≤ r d ^ (4⁻¹ : ℝ) := Real.rpow_nonneg (hr0 d) _
  have hR1 (d : ℝ) : r d ^ (4⁻¹ : ℝ) ≤ 1 := Real.rpow_le_one (hr0 d) (hr1 d) (by norm_num)
  have hE0 (d : ℝ) : 0 ≤ e d ^ (4⁻¹ : ℝ) := Real.rpow_nonneg (by linarith [he d]) _
  have hEB (d : ℝ) : e d ^ (4⁻¹ : ℝ) ≤ 1 + B := by
    have h := root_pow (show 0 ≤ e d by linarith [he d])
    by_contra hlt
    have h1 : 1 ≤ e d ^ (4⁻¹ : ℝ) := by linarith
    have := le_self_pow₀ h1 (n := 4) (by norm_num)
    linarith [heB d]
  have hroot (d : ℝ) (hd : B < d → w d = 0) : (d * w d * r d) ^ (4⁻¹ : ℝ) =
      e d ^ (4⁻¹ : ℝ) * (w d ^ (4⁻¹ : ℝ) * r d ^ (4⁻¹ : ℝ)) := by
    by_cases hwd : w d = 0
    · simp [hwd]
    have h₁ : 1 / 2 < d := not_le.1 fun h => hwd (hlow d h)
    have h₂ : d ≤ B := not_lt.1 fun h => hwd (hd h)
    have hed : e d = d := by simp only [e, min_eq_right h₂, max_eq_right h₁.le]
    rw [hed, mul_assoc, Real.mul_rpow (by linarith) (mul_nonneg (hw0 d) (hr0 d)),
      Real.mul_rpow (hw0 d) (hr0 d)]
  have hed : |e s - e t| ≤ |s - t| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have hconst : ((1 / 2 : ℝ) ^ (4⁻¹ : ℝ))⁻¹ ^ 3 ≤ 2 := by
    have h0 : 0 < (1 / 2 : ℝ) ^ (4⁻¹ : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : (1 / 2 : ℝ) ^ (4⁻¹ : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h4 := root_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h3 : (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) ^ (4⁻¹ : ℝ)) ^ 3 :=
      h4.symm.le.trans (pow_le_pow_of_le_one h0.le h1 (by norm_num))
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hE : |e s ^ (4⁻¹ : ℝ) - e t ^ (4⁻¹ : ℝ)| ≤ 2 * |s - t| :=
    (rpow_root_dist (by norm_num) (he s) (he t)).trans
      (mul_le_mul hconst hed (abs_nonneg _) (by norm_num))
  have hWR := mul_dist (u := w s ^ (4⁻¹ : ℝ)) (v := r s ^ (4⁻¹ : ℝ)) (u' := w t ^ (4⁻¹ : ℝ))
    (v' := r t ^ (4⁻¹ : ℝ)) (A := 1) (B := 1) (by rw [abs_of_nonneg (hW0 s)]; exact hW1 s)
    (by rw [abs_of_nonneg (hR0 t)]; exact hR1 t)
  rw [hroot s hs, hroot t ht]
  refine (mul_dist (A := 1 + B) (B := 1) (by rw [abs_of_nonneg (hE0 s)]; exact hEB s) ?_).trans ?_
  · rw [abs_of_nonneg (mul_nonneg (hW0 t) (hR0 t))]
    exact (mul_le_of_le_one_right (hW0 t) (hR1 t)).trans (hW1 t)
  · have hbase := hWR.trans (by linarith [hw s t, hr s t] :
      _ ≤ (Kw + Kr) * |s - t|)
    have := mul_le_mul_of_nonneg_left hbase (by linarith : (0 : ℝ) ≤ 1 + B)
    nlinarith

/-- **The bins of a routed matrix are entry functions, uniformly in the bin and in the scale.**
The scales decrease by the fixed factor `q`, the weights come from a switch `χ` whose fourth root
and that of its complement are Lipschitz, and the share in atom units has a Lipschitz fourth root
with a constant `Kr` on the bin. The constants depend on neither the bin nor the scales. -/
theorem boundedRoutedBinCutoff_rowEntry {χ route : ℝ → ℝ} {b : ℕ → ℝ} {cap q K Kr : ℝ} (i : ℕ)
    (hcap : 1 / 2 ≤ cap) (hq : 2 ≤ q) (hb : ∀ i, 0 < b i) (hbq : ∀ i, b i = q * b (i + 1))
    (h0 : ∀ t, 0 ≤ χ t) (h1 : ∀ t, χ t ≤ 1) (hχ0 : ∀ t, t ≤ 1 / 2 → χ t = 0)
    (hχ1 : ∀ t, 1 ≤ t → χ t = 1) (hK : 0 ≤ K)
    (hroot : ∀ s t, |χ s ^ (4⁻¹ : ℝ) - χ t ^ (4⁻¹ : ℝ)| ≤ K * |s - t|)
    (hroot' : ∀ s t, |(1 - χ s) ^ (4⁻¹ : ℝ) - (1 - χ t) ^ (4⁻¹ : ℝ)| ≤ K * |s - t|)
    (hr0 : ∀ t, 0 ≤ route t) (hr1 : ∀ t, route t ≤ 1) (hKr : 0 ≤ Kr)
    (hroute : ∀ s t, |route (b i * s) ^ (4⁻¹ : ℝ) - route (b i * t) ^ (4⁻¹ : ℝ)| ≤
      Kr * |s - t|) :
    RowEntry (boundedRoutedBinCutoff χ b cap i route) (1 / 2) (max cap q) (1 + max cap q)
      ((1 + max cap q) * (2 * K + Kr) + 2) := by
  set B := max cap q with hB
  have hBcap : cap ≤ B := le_max_left _ _
  have hBq : q ≤ B := le_max_right _ _
  have hq0 : 0 < q := by linarith
  have hanti : Antitone b := antitone_nat_of_succ_le fun i => by
    rw [hbq i]; nlinarith [hb (i + 1)]
  have hzero (d : ℝ) (hd : d ≤ 1 / 2) : boundedRoutedBinCutoff χ b cap i route d = 0 :=
    boundedRoutedBinCutoff_eq_zero (by linarith) hχ0 hb hanti hd i route
  -- the weight of the bin in atom units and the clipped entry
  obtain ⟨w, c, hw0, hw1, hlow, hhigh, hw, hc, hsat, hH⟩ : ∃ (w c : ℝ → ℝ), (∀ d, 0 ≤ w d) ∧
      (∀ d, w d ≤ 1) ∧ (∀ d, d ≤ 1 / 2 → w d = 0) ∧ (∀ d, B < c d → w (c d) = 0) ∧
      (∀ s t, |w s ^ (4⁻¹ : ℝ) - w t ^ (4⁻¹ : ℝ)| ≤ 2 * K * |s - t|) ∧
      (∀ s t, |c s - c t| ≤ |s - t|) ∧
      (∀ s t, B ≤ s → B ≤ t → c s * w (c s) * route (b i * c s) =
        c t * w (c t) * route (b i * c t)) ∧
      ∀ d, boundedRoutedBinCutoff χ b cap i route d = c d * w (c d) * route (b i * c d) := by
    cases i with
    | zero =>
      refine ⟨χ, fun d => min cap (max 0 d), h0, h1, hχ0, fun d hd => ?_, fun s t => ?_,
        fun s t => ?_, fun s t hs ht => ?_, fun d => ?_⟩
      · exact absurd (hd.trans_le (min_le_left _ _)) (not_lt.2 hBcap)
      · exact (hroot s t).trans (by nlinarith [mul_nonneg hK (abs_nonneg (s - t))])
      · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
        exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
      · have e {d : ℝ} (hd : B ≤ d) : min cap (max 0 d) = cap :=
          min_eq_left ((hBcap.trans hd).trans (le_max_right _ _))
        simp only [e hs, e ht]
      · simp [boundedRoutedBinCutoff, routedBinCutoff, binWeight, mul_div_cancel_left₀ _ (hb 0).ne']
    | succ i =>
      have hdiv (d : ℝ) : b (i + 1) * d / b i = d / q := by
        rw [hbq i]; field_simp [(hb (i + 1)).ne', hq0.ne']
      have hω (d : ℝ) : χ d - χ (d / q) = χ d * (1 - χ (d / q)) := by
        rcases le_total d 1 with hd | hd
        · rw [hχ0 (d / q) (by rw [div_le_iff₀ hq0]; linarith)]; ring
        · rw [hχ1 d hd]; ring
      have hbin (d : ℝ) : routedBinCutoff χ b (i + 1) route d =
          d * (χ d * (1 - χ (d / q))) * route (b (i + 1) * d) := by
        simp [routedBinCutoff, binWeight, mul_div_cancel_left₀ _ (hb (i + 1)).ne', hdiv, hω]
      have hcomp (d : ℝ) : 0 ≤ 1 - χ (d / q) := by linarith [h1 (d / q)]
      have hcomp1 (d : ℝ) : 1 - χ (d / q) ≤ 1 := by linarith [h0 (d / q)]
      refine ⟨fun d => χ d * (1 - χ (d / q)), id, fun d => mul_nonneg (h0 d) (hcomp d),
        fun d => (mul_le_of_le_one_right (h0 d) (hcomp1 d)).trans (h1 d),
        fun d hd => by simp [hχ0 d hd], fun d hd => ?_, fun s t => ?_, fun s t => le_rfl,
        fun s t hs ht => ?_, fun d => ?_⟩
      · have : 1 ≤ d / q := by rw [le_div_iff₀ hq0]; linarith [show B < d from hd]
        simp [hχ1 _ this]
      · rw [Real.mul_rpow (h0 s) (hcomp s), Real.mul_rpow (h0 t) (hcomp t)]
        have h₁ := mul_dist (u := χ s ^ (4⁻¹ : ℝ)) (v := (1 - χ (s / q)) ^ (4⁻¹ : ℝ))
          (u' := χ t ^ (4⁻¹ : ℝ)) (v' := (1 - χ (t / q)) ^ (4⁻¹ : ℝ)) (A := 1) (B := 1)
          (by rw [abs_of_nonneg (Real.rpow_nonneg (h0 s) _)]
              exact Real.rpow_le_one (h0 s) (h1 s) (by norm_num))
          (by rw [abs_of_nonneg (Real.rpow_nonneg (hcomp t) _)]
              exact Real.rpow_le_one (hcomp t) (hcomp1 t) (by norm_num))
        have h₂ : |s / q - t / q| ≤ |s - t| := by
          rw [← sub_div, abs_div, abs_of_pos hq0]
          exact div_le_self (abs_nonneg _) (by linarith)
        have h₃ := (hroot' (s / q) (t / q)).trans (mul_le_mul_of_nonneg_left h₂ hK)
        have h₄ := hroot s t
        linarith
      · have e {d : ℝ} (hd : B ≤ d) : 1 - χ (d / q) = 0 := by
          rw [hχ1 _ (by rw [le_div_iff₀ hq0]; linarith)]; ring
        simp [e hs, e ht]
      · by_cases hd : d < 0
        · simp [boundedRoutedBinCutoff, hd, hχ0 d (by linarith)]
        · simp only [boundedRoutedBinCutoff, Nat.succ_ne_zero, ↓reduceIte, hd, id, hbin]
  have hnonneg (d : ℝ) : 0 ≤ boundedRoutedBinCutoff χ b cap i route d := by
    by_cases hwd : w (c d) = 0
    · simp [hH, hwd]
    · have : 1 / 2 < c d := not_le.1 fun h => hwd (hlow _ h)
      rw [hH]
      exact mul_nonneg (mul_nonneg (by linarith) (hw0 _)) (hr0 _)
  refine ⟨hnonneg, hzero, fun d d' hd hd' => ?_, fun d => ?_, fun d d' => ?_⟩
  · rw [hH, hH, hsat d d' hd hd']
  · have hle : boundedRoutedBinCutoff χ b cap i route d ≤ B := by
      rw [hH]
      by_cases hwd : w (c d) = 0
      · simp only [hwd, mul_zero, zero_mul]; linarith
      · have h₁ : 1 / 2 < c d := not_le.1 fun h => hwd (hlow _ h)
        have h₂ : c d ≤ B := not_lt.1 fun h => hwd (hhigh d h)
        exact (mul_le_of_le_one_right (mul_nonneg (by linarith) (hw0 _)) (hr1 _)).trans
          ((mul_le_of_le_one_right (by linarith) (hw1 _)).trans h₂)
    by_contra hlt
    have h₁ : 1 ≤ boundedRoutedBinCutoff χ b cap i route d ^ (4⁻¹ : ℝ) := by linarith
    have := le_self_pow₀ h₁ (n := 4) (by norm_num)
    rw [root_pow (hnonneg d)] at this
    linarith
  · rw [hH, hH]
    refine (entry_root_dist (B := B) (by linarith) hw0 hw1 (fun _ => hr0 _) (fun _ => hr1 _) hlow
      hw hroute _ _ (hhigh d) (hhigh d')).trans
      (mul_le_mul_of_nonneg_left (hc d d') ?_)
    have : 0 ≤ 1 + B := by linarith
    positivity

/-- **The bins of a copy of a hierarchy matrix are entry functions with one constant.** The copy
share at rate `f` is evaluated on bins of scale at most `Λ` times the rate, and the scales
decrease by the fixed factor `q`. The constant depends on the two switches, the number of copies,
the cap, `q` and `Λ`, but on neither the bin, the copy, the scales nor the rate. -/
theorem exists_copyBin_rowEntry {χ χc : ℝ → ℝ} {cap q K Λ : ℝ} (m : ℕ)
    (hcap : 1 / 2 ≤ cap) (hq : 2 ≤ q) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ)
    (h0 : ∀ t, 0 ≤ χ t) (h1 : ∀ t, χ t ≤ 1) (hχ0 : ∀ t, t ≤ 1 / 2 → χ t = 0)
    (hχ1 : ∀ t, 1 ≤ t → χ t = 1)
    (hroot : ∀ s t, |χ s ^ (4⁻¹ : ℝ) - χ t ^ (4⁻¹ : ℝ)| ≤ K * |s - t|)
    (hroot' : ∀ s t, |(1 - χ s) ^ (4⁻¹ : ℝ) - (1 - χ t) ^ (4⁻¹ : ℝ)| ≤ K * |s - t|)
    (hc0 : ∀ t, 0 ≤ χc t) (hc1 : ∀ t, χc t ≤ 1)
    (hcroot : ∀ s t, |χc s ^ (4⁻¹ : ℝ) - χc t ^ (4⁻¹ : ℝ)| ≤ K * |s - t|) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : ℕ → ℝ) (f : ℝ) (i : ℕ) (j : Fin (m + 1)), 0 < f → (∀ i, 0 < b i) →
      (∀ i, b i = q * b (i + 1)) → b i ≤ Λ * f →
      RowEntry (boundedRoutedBinCutoff χ b cap i
        fun w => copyFraction (fun t => χc (t / f)) m w j) (1 / 2) (max cap q)
        (1 + max cap q) L := by
  obtain ⟨L, hL, hshare⟩ := exists_copyFraction_root_dist hc0 hc1 hK hcroot m
  have hcap0 : 0 ≤ 1 + max cap q := by linarith [le_max_left cap q]
  refine ⟨(1 + max cap q) * (2 * K + L * Λ) + 2, by positivity, fun b f i j hf hb hbq hbf => ?_⟩
  have hdiv (w : ℝ) : copyFraction (fun t => χc (t / f)) m w j = copyFraction χc m (w / f) j :=
    rfl
  refine boundedRoutedBinCutoff_rowEntry i hcap hq hb hbq h0 h1 hχ0 hχ1 hK hroot hroot'
    (fun t => copyFraction_nonneg (hc0 _) (hc1 _) j)
    (fun t => copyFraction_le_one (hc0 _) (hc1 _) j) (by positivity) fun s t => ?_
  rw [hdiv, hdiv]
  refine (hshare j _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hf, abs_of_pos (hb i), div_le_iff₀ hf]
  nlinarith [mul_le_mul_of_nonneg_right hbf (abs_nonneg (s - t))]

end Matrix
