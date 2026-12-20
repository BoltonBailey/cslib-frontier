/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.Capacity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.ExtremalLength.BaseBounds

/-!
# Landen steps for the capacity of a two-slit ring

The two-slit ring `T(s)` is the condenser with plates `[0, s]` and `[1, ∞]` on the real axis
(`Complex.twoSlitCap s`; in the notation of #10482, milestone 6, `s = κ ^ 2`). Landen steps
give finite bounds on its capacity by transporting the elementary estimates of
`BaseBounds.lean` to different inner plates.

The Landen step is the degree-2 rational map `z ↦ m_t(z) ^ 2`, where
`m_t(z) = (-(1 + t) z + 2 t) / ((1 + t) z - 2)` is the Möbius map of `BaseBounds.lean`. It sends
`[0, 4 t / (1 + t) ^ 2]` into `[0, t ^ 2]`, `[1, ∞)` into `[1, ∞)` apart from one pole, and `∞`
to `1`, so the pull-back lemma `Cslib.ForMathlib.Complex.condenserCap_le_mul_of_rational` gives

  `twoSlitCap (4 t / (1 + t) ^ 2) ≤ 2 * twoSlitCap (t ^ 2)`

(`twoSlitCap_le_two_mul`). This gives an upper bound at the larger inner plate in terms of the
smaller one and a lower bound at the smaller plate in terms of the larger one.

The iterated bounds are stated in a **rational-parameter form** with no square roots. A chain is a
list of rational parameters `t`. Each step rounds in the safe direction by monotonicity of the
capacity in the inner plate (`twoSlitCap_mono`), and the side conditions are a Boolean check on
`ℚ`, decidable by the kernel:

* **lower bound** (`ofReal_div_two_pow_le_twoSlitCap`): if `upChainOk s ts`, then after
  `n = ts.length` up-steps `s ↦ 4 t / (1 + t) ^ 2` (with `t ^ 2 ≤ s`) ending at `e = upEnd s ts`,
  the semicircle bound gives `(2 / π) log ((1 + e) / (1 - e)) / 2 ^ n ≤ twoSlitCap s`;
* **upper bound** (`twoSlitCap_le_two_pow_mul`): if `downChainOk s ts b`, then after
  `m = ts.length` down-steps `s ↦ t ^ 2` (with `s ≤ 4 t / (1 + t) ^ 2`) and a final annulus step
  with parameter `b`, `twoSlitCap s ≤ 2 ^ m * (2 π / log (1 / b))`.

`le_mul_of_twoSlitCap_le_mul` combines them with a capacity comparison
`twoSlitCap s ≤ d * twoSlitCap s'`, the form in which the pull-back lemma bounds the degree of a
filter.

## Main definitions

* `Complex.twoSlitCap s`: the capacity of the two-slit ring with plates `[0, s]` and `[1, ∞]`.
* `Complex.upChainOk`, `Complex.upEnd`, `Complex.downChainOk`: the rational Landen chains.

## Main results

* `Complex.twoSlitCap_le_two_mul`: the Landen step.
* `Complex.ofReal_div_two_pow_le_twoSlitCap`: the iterated lower bound.
* `Complex.twoSlitCap_le_two_pow_mul`: the iterated upper bound.
* `Complex.le_mul_of_twoSlitCap_le_mul`: the resulting real inequality for a degree `d`.

## Implementation notes

The one-sided capacity inequality is an original application of the condenser pull-back lemma
inspired by [Ahlfors, §4-8, p. 63][Ahlfors2010], where squaring relates two curve families in
the unit disk. The finite bounds depend on the chosen rational parameters. For example, repeating
`t = 1 / 4` from `s = 16 / 25` gives up-chains whose lower bounds tend to zero, while repeating
it from `s = 1 / 16` with `b = 1 / 60` gives down-chains whose upper bounds double at each step.
-/

public section

open Set Filter Topology Real Polynomial
open scoped ENNReal

namespace Complex

open Cslib.ForMathlib.Complex

/-- The capacity of the **two-slit ring** with plates `[0, s]` and `[1, ∞]` on the real axis. -/
@[expose] noncomputable def twoSlitCap (s : ℝ) : ℝ≥0∞ :=
  condenserCap (((↑) : ℝ → ℂ) '' Icc 0 s) (((↑) : ℝ → ℂ) '' Ici 1)

/-- The capacity of the two-slit ring grows with the inner plate. -/
theorem twoSlitCap_mono {s s' : ℝ} (h : s ≤ s') : twoSlitCap s ≤ twoSlitCap s' :=
  condenserCap_mono (image_mono (Icc_subset_Icc le_rfl h)) le_rfl

/-- The numerator `(-(1 + t) X + 2 t) ^ 2` of the Landen map `m_t ^ 2`. -/
private noncomputable def landenNum (t : ℝ) : ℂ[X] := mobiusNum t ^ 2

/-- The denominator `((1 + t) X - 2) ^ 2` of the Landen map `m_t ^ 2`. -/
private noncomputable def landenDen (t : ℝ) : ℂ[X] := mobiusDen t ^ 2

/-- The Landen map is the square of the Möbius map `m_t`. -/
private theorem eval_landen (t : ℝ) (z : ℂ) :
    (landenNum t).eval z / (landenDen t).eval z =
      ((mobiusNum t).eval z / (mobiusDen t).eval z) ^ 2 := by
  rw [landenNum, landenDen, eval_pow, eval_pow, div_pow]

/-- **The one-sided Landen step.** For `0 < t < 1`, the degree-2 map `m_t ^ 2` sends the
plates of the two-slit ring with inner plate `[0, 4 t / (1 + t) ^ 2]` into the corresponding
plates of the ring with inner plate `[0, t ^ 2]`. The condenser pull-back lemma gives
`twoSlitCap (4 t / (1 + t) ^ 2) ≤ 2 * twoSlitCap (t ^ 2)`. -/
theorem twoSlitCap_le_two_mul {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    twoSlitCap (4 * t / (1 + t) ^ 2) ≤ 2 * twoSlitCap (t ^ 2) := by
  have hpdeg : (landenNum t).natDegree ≤ 2 :=
    (natDegree_pow_le_of_le 2 (natDegree_mobiusNum_le t)).trans (by norm_num)
  have hqdeg : (landenDen t).natDegree ≤ 2 :=
    (natDegree_pow_le_of_le 2 (natDegree_mobiusDen_le t)).trans (by norm_num)
  have hcast : ∀ x : ℝ, (landenNum t).eval (x : ℂ) / (landenDen t).eval (x : ℂ) =
      ((((-(1 + t) * x + 2 * t) / ((1 + t) * x - 2)) ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [eval_landen, eval_mobius_ofReal]
    push_cast; ring
  have hmul := condenserCap_le_mul_of_rational (E := ((↑) : ℝ → ℂ) '' Icc 0 (t ^ 2))
    (F := ((↑) : ℝ → ℂ) '' Ici 1) (E' := ((↑) : ℝ → ℂ) '' Icc 0 (4 * t / (1 + t) ^ 2))
    (F' := ((↑) : ℝ → ℂ) '' Ici 1) two_ne_zero hpdeg hqdeg ?_ ?_ ?_ ?_
  · simpa [twoSlitCap] using hmul
  · intro z hq
    rw [landenDen, eval_pow, pow_eq_zero_iff two_ne_zero] at hq
    rw [landenNum, eval_pow]
    exact pow_ne_zero 2 (eval_mobiusNum_ne_zero ht1.ne hq)
  · rintro _ ⟨x, ⟨hx0, hx⟩, rfl⟩
    obtain ⟨hd, hab⟩ := abs_mobius_le ht0.le ht1 hx0 hx
    refine ⟨?_, ?_⟩
    · rw [landenDen, eval_pow, eval_mobiusDen]
      exact pow_ne_zero 2 (by exact_mod_cast hd.ne)
    · rw [hcast]
      refine ⟨_, ⟨sq_nonneg _, ?_⟩, rfl⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hd : (1 + t) * x - 2 = 0
    · left
      rw [landenDen, eval_pow, eval_mobiusDen]
      exact pow_eq_zero_iff two_ne_zero |>.mpr (by exact_mod_cast hd)
    · right
      rw [hcast]
      refine ⟨_, ?_, rfl⟩
      rw [mem_Ici, ← sq_abs]
      exact one_le_pow₀ (one_le_abs_mobius (by linarith) ht1.le hx hd)
  · have h := (tendsto_mobius_cocompact (t := t) (by linarith)).pow 2
    rw [show ((-1 : ℂ)) ^ 2 = ((1 : ℝ) : ℂ) by norm_num] at h
    refine (h.congr fun z => (eval_landen t z).symm).mono_right ?_
    exact (nhds_le_nhdsSet (mem_image_of_mem _ (show (1 : ℝ) ∈ Ici 1 from le_rfl))).trans
      le_sup_left

/-! ### Rational Landen chains -/

/-- The **up-chain** check for a lower bound on `twoSlitCap s`. Each parameter `t` of the list
must satisfy `0 < t < 1` and `t ^ 2 ≤ s`; the next inner plate is `4 t / (1 + t) ^ 2`. The final
inner plate must lie in `(0, 1)`. -/
@[expose] def upChainOk : ℚ → List ℚ → Bool
  | s, [] => decide (0 < s) && decide (s < 1)
  | s, t :: ts => decide (0 < t) && decide (t < 1) && decide (t ^ 2 ≤ s) &&
      upChainOk (4 * t / (1 + t) ^ 2) ts

/-- The final inner plate `[0, upEnd s ts]` of an up-chain. -/
@[expose] def upEnd : ℚ → List ℚ → ℚ
  | s, [] => s
  | _, t :: ts => upEnd (4 * t / (1 + t) ^ 2) ts

/-- The **down-chain** check for an upper bound on `twoSlitCap s`. Each parameter `t` of the list
must satisfy `0 < t < 1` and `s ≤ 4 t / (1 + t) ^ 2`; the next inner plate is `t ^ 2`. The final
annulus parameter `b` must satisfy `0 < b < 1` and `s ≤ 4 b / (1 + b) ^ 2` for the last plate. -/
@[expose] def downChainOk : ℚ → List ℚ → ℚ → Bool
  | s, [], b => decide (0 < b) && decide (b < 1) && decide (s ≤ 4 * b / (1 + b) ^ 2)
  | s, t :: ts, b => decide (0 < t) && decide (t < 1) && decide (s ≤ 4 * t / (1 + t) ^ 2) &&
      downChainOk (t ^ 2) ts b

/-- **The iterated lower bound.** If `upChainOk s ts`, then after `n = ts.length` Landen up-steps
the semicircle bound at the final inner plate `e = upEnd s ts` gives
`(2 / π) log ((1 + e) / (1 - e)) / 2 ^ n ≤ twoSlitCap s`. -/
theorem ofReal_div_two_pow_le_twoSlitCap (s : ℚ) (ts : List ℚ) (h : upChainOk s ts = true) :
    ENNReal.ofReal (2 / π * Real.log ((1 + (upEnd s ts : ℝ)) / (1 - upEnd s ts)) /
      2 ^ ts.length) ≤ twoSlitCap s := by
  induction ts generalizing s with
  | nil =>
    simp only [upChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [upEnd, List.length_nil, pow_zero, div_one]
    exact ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit (by exact_mod_cast h.1.le)
      (by exact_mod_cast h.2)
  | cons t ts ih =>
    simp only [upChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ht0, ht1⟩, hts⟩, hrest⟩ := h
    have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
    have ht1' : (t : ℝ) < 1 := by exact_mod_cast ht1
    have hstep := twoSlitCap_le_two_mul ht0' ht1'
    have hih := ih _ hrest
    simp only [upEnd, List.length_cons]
    set L := 2 / π * Real.log ((1 + (upEnd (4 * t / (1 + t) ^ 2) ts : ℝ)) /
      (1 - upEnd (4 * t / (1 + t) ^ 2) ts)) with hL
    push_cast at hih
    calc ENNReal.ofReal (L / 2 ^ (ts.length + 1))
        = ENNReal.ofReal (L / 2 ^ ts.length) / 2 := by
          rw [show (2 : ℝ) ^ (ts.length + 1) = 2 ^ ts.length * 2 from pow_succ _ _, ← div_div,
            ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
      _ ≤ twoSlitCap (4 * t / (1 + t) ^ 2) / 2 := by gcongr
      _ ≤ twoSlitCap ((t : ℝ) ^ 2) :=
          ENNReal.div_le_of_le_mul (by rw [mul_comm (twoSlitCap _)]; exact hstep)
      _ ≤ twoSlitCap s := twoSlitCap_mono (by exact_mod_cast hts)

/-- **The iterated upper bound.** If `downChainOk s ts b`, then after `m = ts.length` Landen
down-steps and the annulus bound with parameter `b`,
`twoSlitCap s ≤ 2 ^ m * (2 π / log (1 / b))`. -/
theorem twoSlitCap_le_two_pow_mul (s : ℚ) (ts : List ℚ) (b : ℚ)
    (h : downChainOk s ts b = true) :
    twoSlitCap s ≤ 2 ^ ts.length * ENNReal.ofReal (2 * π / Real.log (1 / (b : ℝ))) := by
  induction ts generalizing s with
  | nil =>
    simp only [downChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb0, hb1⟩, hs⟩ := h
    simp only [List.length_nil, pow_zero, one_mul]
    refine (twoSlitCap_mono (s' := 4 * b / (1 + b) ^ 2) (by exact_mod_cast hs)).trans ?_
    exact condenserCap_twoSlit_le (by exact_mod_cast hb0) (by exact_mod_cast hb1)
  | cons t ts ih =>
    simp only [downChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ht0, ht1⟩, hs⟩, hrest⟩ := h
    have hih := ih _ hrest
    push_cast at hih
    calc twoSlitCap s ≤ twoSlitCap (4 * t / (1 + t) ^ 2) :=
          twoSlitCap_mono (by exact_mod_cast hs)
      _ ≤ 2 * twoSlitCap ((t : ℝ) ^ 2) :=
          twoSlitCap_le_two_mul (by exact_mod_cast ht0) (by exact_mod_cast ht1)
      _ ≤ 2 * (2 ^ ts.length * ENNReal.ofReal (2 * π / Real.log (1 / (b : ℝ)))) := by
          gcongr
      _ = 2 ^ (t :: ts).length * ENNReal.ofReal (2 * π / Real.log (1 / (b : ℝ))) := by
          rw [List.length_cons, pow_succ, mul_comm (2 ^ ts.length : ℝ≥0∞) 2, mul_assoc]

/-- **The degree bound from two Landen chains.** If the two-slit rings satisfy
`twoSlitCap s ≤ d * twoSlitCap s'` (as the pull-back lemma gives for a map of degree `d`), an
up-chain bounds `twoSlitCap s` from below and a down-chain bounds `twoSlitCap s'` from above, then
`(2 / π) log ((1 + e) / (1 - e)) / 2 ^ n ≤ d * (2 ^ m * (2 π / log (1 / b)))` as real numbers. -/
theorem le_mul_of_twoSlitCap_le_mul {s s' : ℚ} {d : ℝ≥0∞} (hd : d ≠ ⊤)
    (hcap : twoSlitCap s ≤ d * twoSlitCap s') (ts us : List ℚ) (b : ℚ)
    (hup : upChainOk s ts = true) (hdown : downChainOk s' us b = true) :
    2 / π * Real.log ((1 + (upEnd s ts : ℝ)) / (1 - upEnd s ts)) / 2 ^ ts.length ≤
      d.toReal * (2 ^ us.length * (2 * π / Real.log (1 / (b : ℝ)))) := by
  have hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1 := by
    have : ∀ s : ℚ, ∀ us : List ℚ, downChainOk s us b = true → 0 < b ∧ b < 1 := by
      intro s us
      induction us generalizing s with
      | nil =>
        simp only [downChainOk, Bool.and_eq_true, decide_eq_true_eq]
        exact fun h => h.1
      | cons t us ih =>
        simp only [downChainOk, Bool.and_eq_true, decide_eq_true_eq]
        exact fun h => ih _ h.2
    obtain ⟨h0, h1⟩ := this s' us hdown
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have hU : 0 ≤ 2 * π / Real.log (1 / (b : ℝ)) :=
    div_nonneg (by positivity) (Real.log_nonneg (by rw [le_div_iff₀ hb.1]; linarith))
  have h := ((ofReal_div_two_pow_le_twoSlitCap s ts hup).trans hcap).trans
    (mul_le_mul_right (twoSlitCap_le_two_pow_mul s' us b hdown) d)
  rw [← ENNReal.ofReal_toReal hd, show (2 : ℝ≥0∞) ^ us.length = ENNReal.ofReal (2 ^ us.length) by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

end Complex
