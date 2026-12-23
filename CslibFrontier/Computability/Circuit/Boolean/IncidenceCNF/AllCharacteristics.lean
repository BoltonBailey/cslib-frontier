/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Dichotomy
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.NoPorts
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# The exponential bound for the incidence-graph 2-CNF from the bounds of its two cases

This file does not prove Theorem 1 of the manuscript of #8623
[Anonymous, Theorem 1][Anonymous2026MonotoneCNF]. It proves the last step of its proof in every
characteristic: the `2 ^ (N ^ δ)` bound follows from the bound of the ports case
(`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or from the bound of the no-ports case, both taken as
hypotheses. In a characteristic without ports, the proof of Theorem 1 bounds the dictionaries of
small factors that a syntactically multilinear circuit provides for every Vandermonde minor table
[Anonymous, Section 9][Anonymous2026MonotoneCNF]; here that bound is
`Cslib.Circuits.NoPortsDictionaryBound`, proved from the sources of
`Cslib.Circuits.DictionarySources` by `Cslib.Circuits.noPortsDictionaryBound_of_dictionarySources`.

With `d ≈ √n / 4` sites of `a ≈ d ^ (α / 2)` columns and factors of `t = ⌊d ^ α⌋` columns, a
circuit with `s` gates and `log s < d ^ (α / 3)` gives, through the dictionary lemma and
Corollary 8 (`Cslib.Circuits.IncidenceCNF.exists_vandermondeDictionaryRepresentable`), a dictionary
whose bound fails for every large `d`. So `log s ≥ d ^ (α / 3) = Ω(n ^ (α / 6))`, and circuits need
`2 ^ (N ^ δ)` gates for some `δ > 0` (`Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bounds`).
The exponent is not optimized: the manuscript chooses `d ≈ n / (2 a)` and gets
`log s = Ω(N ^ (α / (6 + 3 α)))`.

This is not Theorem 1: the bounds of the two cases are steps of its proof taken as hypotheses (see
`Cslib.Circuits.IncidenceCNF.PortsHCBound` and `Cslib.Circuits.DictionarySources`), and the case
split on ports is left to the layer that proves them. For an infinite field without library field
ports, the no-ports bound is proved in
`CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`; the ports case remains open
under #8623.

## Main results

* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bounds`: the `2 ^ (N ^ δ)` bound from the
  ports bound or the dictionary bound (a step of Theorem 1, not Theorem 1).
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_isDeterministicDecomposable_of_bounds`: the
  same step for deterministic decomposable circuits (a step of Corollary 2, not Corollary 2).

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorem 1 and Section 9][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open Filter Real

/-! ### Asymptotics -/

/-- `C log x ^ k ≤ c (x ^ β) ^ m` for every large `x`, when `c, β > 0` and `m > 0`. -/
private theorem eventually_mul_log_pow_le (C : ℝ) (k : ℕ) {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) : ∀ᶠ x : ℝ in atTop, C * log x ^ k ≤ c * (x ^ β) ^ m := by
  filter_upwards [Real.eventually_mul_log_rpow_le_rpow (C / c) k (mul_pos hβ (Nat.cast_pos.mpr hm)),
    eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [rpow_natCast, rpow_mul_natCast (by linarith), div_mul_eq_mul_div, div_le_iff₀ hc] at hx
  linarith

/-- `log (x a) ≤ 2 log x` for `0 < a ≤ x`. -/
private theorem log_mul_le_two_mul_log {x a : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    log (x * a) ≤ 2 * log x := by
  have hx0 : 0 < x := ha.trans_le hax
  real_log [hax]

/-- **The comparison fails for small circuits.** For `α, c > 0`, `Y = x ^ (α / 6)` and every large
`x`: if `Y ^ 3 ≤ a ≤ x`, `0 ≤ Q < 3 Y ^ 2` and `ℓ ≤ 1 + 4 x a / Y ^ 4`, then
`Q (x + (1 + x / a) log (x a)² + √(log (2 x)) ℓ) < c x a`. -/
private theorem eventually_lt_bound {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ a Q ℓ : ℝ, (x ^ (α / 6)) ^ 3 ≤ a → a ≤ x → 0 ≤ Q →
      Q < 3 * (x ^ (α / 6)) ^ 2 → ℓ ≤ 1 + 4 * x * a / (x ^ (α / 6)) ^ 4 →
        Q * (x + (1 + x / a) * log (x * a) ^ 2 + √(log (2 * x)) * ℓ) < c * x * a := by
  have hβ : 0 < α / 6 := by positivity
  filter_upwards [eventually_mul_log_pow_le 12 0 hc hβ one_pos,
    eventually_mul_log_pow_le 96 2 hc hβ (by norm_num : 0 < 4),
    eventually_mul_log_pow_le 96 1 hc hβ two_pos, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with x h1 h2 h3 hlx hx1 a Q ℓ ha hax hQ0 hQ hℓ
  set Y := x ^ (α / 6)
  simp only [pow_zero, pow_one, mul_one] at h1 h3
  have hY : 1 ≤ Y := one_le_rpow hx1 hβ.le
  have hY3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have hY4 : Y ^ 4 ≤ x * a := by
    nlinarith [mul_le_mul ha (ha.trans hax) (by positivity) ha0.le, pow_le_pow_right₀ hY
      (by norm_num : 4 ≤ 6)]
  -- The three summands.
  have hT1 : Q * x < c * x * a / 4 := by
    nlinarith [mul_lt_mul_of_pos_right hQ hx0, mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ Y ^ 2 * x), mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ c * x)]
  have hT2 : Q * ((1 + x / a) * log (x * a) ^ 2) ≤ c * x * a / 4 := by
    have hxa : 1 ≤ x / a := (one_le_div ha0).mpr hax
    have hf : (1 + x / a) * log (x * a) ^ 2 ≤ 8 * x * log x ^ 2 / a := by
      calc (1 + x / a) * log (x * a) ^ 2 ≤ (2 * (x / a)) * (2 * log x) ^ 2 :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (log_nonneg (by nlinarith))
              (log_mul_le_two_mul_log ha0 hax) 2) (sq_nonneg _) (by linarith)
        _ = 8 * x * log x ^ 2 / a := by ring
    calc Q * ((1 + x / a) * log (x * a) ^ 2) ≤ 3 * Y ^ 2 * (8 * x * log x ^ 2 / a) :=
          mul_le_mul hQ.le hf (by positivity) (by positivity)
      _ = 24 * x * Y ^ 2 * log x ^ 2 / a := by ring
      _ ≤ c * x * a / 4 := by
          rw [div_le_iff₀ ha0]
          nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x * Y ^ 2),
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2)
              (by positivity : 0 ≤ c * x)]
  have hT3 : Q * (√(log (2 * x)) * ℓ) ≤ c * x * a / 2 := by
    have hs : √(log (2 * x)) ≤ 2 * log x := by
      rw [Real.sqrt_le_left (by linarith), log_mul two_ne_zero hx0.ne']
      nlinarith [log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
    have hr : 0 ≤ 4 * x * a / Y ^ 4 := by positivity
    calc Q * (√(log (2 * x)) * ℓ) ≤ Q * (√(log (2 * x)) * (1 + 4 * x * a / Y ^ 4)) := by
          gcongr
      _ ≤ 3 * Y ^ 2 * (2 * log x * (1 + 4 * x * a / Y ^ 4)) := by
          gcongr
      _ = 6 * Y ^ 2 * log x + 24 * (x * a) * log x / Y ^ 2 := by field_simp; ring
      _ ≤ c * x * a / 4 + c * x * a / 4 := by
          gcongr ?_ + ?_
          · nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Y ^ 2)]
          · rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ x * a)]
      _ = c * x * a / 2 := by ring
  have e : Q * (x + (1 + x / a) * log (x * a) ^ 2 + √(log (2 * x)) * ℓ) =
      Q * x + Q * ((1 + x / a) * log (x * a) ^ 2) + Q * (√(log (2 * x)) * ℓ) := by ring
  linarith

/-! ### The no-ports case -/

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- **The counts of the dictionary of a circuit.** A syntactically multilinear circuit over a
subfield `F` of an infinite field `K` with `s` gates computing the 2-CNF on `n` vertices gives, for
`2 m + 1 ≤ n` and `0 < t`, one dictionary of factors of at most `t` columns for every Vandermonde
minor table on `m` columns, with `D ≤ U²` labels and `L ≤ U ^ (2 ⌊m / t⌋)` products, where
`U = 27 n² (s + 1)` (the counts of `exists_vandermondeDictionaryRepresentable`), stated as
`log D ≤ 2 log U` and `log (2 L) ≤ log 2 + 2 ⌊m / t⌋ log U`. -/
private theorem exists_vandermondeDictionaryRepresentable_log_le [Infinite K] {n m t : ℕ}
    (A : Circuit (arithSignature F) (n + n.choose 2) 1) (hA : A.IsSyntacticallyMultilinear)
    (hf : A.ComputesMultilinear (fn n)) (hm : 2 * m + 1 ≤ n) (ht : 0 < t) :
    ∃ D L : ℕ, log D ≤ 2 * log (27 * (n : ℝ) ^ 2 * (A.size + 1)) ∧
      log (2 * L) ≤ log 2 + (2 * (m / t) : ℕ) * log (27 * (n : ℝ) ^ 2 * (A.size + 1)) ∧
        VandermondeDictionaryRepresentable K m t D L := by
  let g : VdmV m ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by rw [card_vdmV]; exact hm))
  obtain ⟨D, hD, L, hL, hrep⟩ :=
    exists_vandermondeDictionaryRepresentable (K := K) (inputEquiv n) A hA hf g ht
  have hP : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
  have hs0 : (0 : ℝ) ≤ A.size := Nat.cast_nonneg _
  have hU : 0 ≤ log (27 * (n : ℝ) ^ 2 * (A.size + 1)) := log_nonneg (by nlinarith)
  refine ⟨D, L, ?_, ?_, hrep⟩
  · rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, Nat.cast_zero, log_zero]; positivity
    have h1 : D ≤ (n ^ 2 + A.size) * (A.size + 1) + n ^ 2 := hD.trans (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (add_choose_two_le_sq n) _))
      ((show m ≤ n by omega).trans (Nat.le_self_pow two_ne_zero n)))
    have hDU : (D : ℝ) ≤ (27 * (n : ℝ) ^ 2 * (A.size + 1)) ^ 2 := by
      calc (D : ℝ) ≤ ((n : ℝ) ^ 2 + A.size) * (A.size + 1) + (n : ℝ) ^ 2 := by exact_mod_cast h1
        _ ≤ 3 * ((n : ℝ) ^ 2 * (A.size + 1) ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_right hP
              (by positivity : (0 : ℝ) ≤ A.size ^ 2 + A.size)]
        _ ≤ 27 ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (A.size + 1) ^ 2) := by gcongr; linarith
        _ = _ := by ring
    real_log [hDU]
  · rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero, log_zero]; positivity
    rw [log_mul two_ne_zero (by positivity), ← log_pow]
    gcongr
    calc (L : ℝ) ≤ (2 * A.size + 2) ^ (2 * (m / t)) := by exact_mod_cast hL
      _ ≤ _ := by gcongr; nlinarith [mul_le_mul_of_nonneg_right hP hs0]

/-- **The no-ports case in every characteristic**, from the dictionary bound over an infinite
field `K`: for some `γ, κ > 0` and every large `n`, every syntactically multilinear circuit over a
subfield `F` of `K` with `s` gates computing the multilinear representative of the 2-CNF on `n`
vertices has `κ n ^ γ log 2 ≤ log (27 n² (s + 1))`, so `log s = Ω(n ^ γ)`. With `d = 2 ⌊√n / 8⌋`
sites, `Y = d ^ (α / 6)`, `a = 2 ⌈Y³ / 2⌉` columns per site and factors of `t = ⌊Y⁶⌋` columns, a
circuit with `log (27 n² (s + 1)) < Y²` gives a dictionary that `eventually_lt_bound` rules out. -/
private theorem exists_log_le_of_noPortsDictionaryBound (h : NoPortsDictionaryBound K) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1, A.IsSyntacticallyMultilinear →
        A.ComputesMultilinear (fn n) →
          κ * (n : ℝ) ^ γ * log 2 ≤ log (27 * (n : ℝ) ^ 2 * (A.size + 1)) := by
  obtain ⟨hinf, κ₀, hκ₀, c, hc, hb⟩ := h
  have := hinf
  obtain ⟨α, hα, hα2, hαη⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ α + α / 3 < κ₀ :=
    ⟨min (1 / 2) (κ₀ / 2), lt_min (by norm_num) (by positivity), min_le_left _ _,
      by linarith [min_le_right (1 / 2 : ℝ) (κ₀ / 2)]⟩
  have hβ : 0 < α / 6 := by positivity
  have hl2 : (1 : ℝ) / 2 ≤ log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)]
  -- The conditions on the number `x = d` of sites, with `Y = x ^ (α / 6)`.
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp ((hb α (α / 3) 4 hα (by positivity) hαη).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((eventually_lt_bound hα hc).and
      ((eventually_mul_log_pow_le 800 1 one_pos hβ three_pos).and
        ((eventually_mul_log_pow_le 2 0 one_pos hβ (by norm_num : 0 < 6)).and
          (eventually_ge_atTop 4))))))
  refine ⟨α / 6, hβ, 1 / (8 ^ (α / 3) * log 2), by positivity, ?_⟩
  filter_upwards [eventually_floor_sqrt d₀] with n ⟨hr₀, hr2, hrn, hrn'⟩ A hA hf
  set r := ⌊(n : ℝ) ^ (1 / 2 : ℝ) / 8⌋₊
  clear_value r
  set d := 2 * r with hd
  obtain ⟨hbd, hcore, h800, hY6', hx4⟩ := hd₀ d (by omega)
  set x : ℝ := (d : ℝ) with hx
  set Y := x ^ (α / 6) with hYdef
  clear_value d x Y
  simp only [pow_one, pow_zero, mul_one, one_mul] at h800 hY6'
  have hx0 : 0 < x := by linarith
  have hY1 : 1 ≤ Y := hYdef ▸ one_le_rpow (by linarith) hβ.le
  have hY2 : Y ^ 2 = x ^ (α / 3) := by
    rw [hYdef, ← rpow_mul_natCast hx0.le]; congr 1; push_cast; ring
  have hY6 : Y ^ 6 = x ^ α := by rw [hYdef, ← rpow_mul_natCast hx0.le]; congr 1; push_cast; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by nlinarith)
  have h2x : 2 * x ≤ 27 * (n : ℝ) ^ 2 * (A.size + 1) := by
    rw [hx]
    cast_nlinarith [show d ≤ n by nlinarith, le_self_pow₀ hn1 two_ne_zero]
  generalize hU : 27 * (n : ℝ) ^ 2 * (A.size + 1) = U at h2x ⊢
  -- The goal follows from `Y ^ 2 ≤ log U`, since `x ≥ √n / 8`.
  suffices hσ : Y ^ 2 ≤ log U by
    have hxn : (n : ℝ) ^ (1 / 2 : ℝ) / 8 ≤ x := by rw [hx, hd]; cast_linarith
    have hl20 : log 2 ≠ 0 := by positivity
    calc 1 / (8 ^ (α / 3) * log 2) * (n : ℝ) ^ (α / 6) * log 2
        = (n : ℝ) ^ ((1 / 2 : ℝ) * (α / 3)) / 8 ^ (α / 3) := by
          rw [show (1 / 2 : ℝ) * (α / 3) = α / 6 by ring]; field_simp
      _ = ((n : ℝ) ^ (1 / 2 : ℝ) / 8) ^ (α / 3) := by
          rw [div_rpow (by positivity) (by norm_num), rpow_mul (Nat.cast_nonneg n)]
      _ ≤ Y ^ 2 := hY2 ▸ rpow_le_rpow (by positivity) hxn (by linarith)
      _ ≤ log U := hσ
  by_contra hlt
  push Not at hlt
  -- The columns of a site, `a = 2 ⌈Y³ / 2⌉`, and the factors, `t = ⌊Y⁶⌋`.
  set a := 2 * ⌈Y ^ 3 / 2⌉₊ with ha
  have ha1 : Y ^ 3 ≤ a := by push_cast [ha]; linarith [Nat.le_ceil (Y ^ 3 / 2)]
  have hax : (a : ℝ) ≤ x := by
    have hY3 : Y ^ 3 ≤ √x := by
      rw [hYdef, ← rpow_mul_natCast hx0.le, sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by cast_linarith)
    have hs2 : 2 ≤ √x := by nlinarith [sq_sqrt hx0.le, sqrt_nonneg x]
    have := Nat.ceil_lt_add_one (div_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ Y) 3) two_pos.le)
    push_cast [ha]
    nlinarith [sq_sqrt hx0.le, mul_nonneg (sub_nonneg.2 hs2) (sqrt_nonneg x)]
  clear_value a
  have had : a ≤ d := by exact_mod_cast hx ▸ hax
  have ha0 : 0 < a := Nat.cast_pos.mp ((pow_pos (by linarith) 3).trans_le ha1)
  have hdn : 2 * (d * a) + 1 ≤ n := by nlinarith [Nat.mul_le_mul_left d had]
  set t := ⌊Y ^ 6⌋₊
  have ht1 : (t : ℝ) ≤ x ^ α := hY6 ▸ Nat.floor_le (by positivity)
  have ht2 : Y ^ 6 / 2 ≤ t := by linarith [Nat.lt_floor_add_one (Y ^ 6)]
  have ht0 : 0 < t := Nat.cast_pos.mp (by linarith : (0 : ℝ) < t)
  clear_value t
  -- The dictionary: `Q = log (2 x D) < 3 Y²`, `log₂ D ≤ 4 Y²` and `log (2 L) ≤ 1 + 4 x a / Y⁴`.
  obtain ⟨D, L, hD, hL, hrep⟩ :=
    exists_vandermondeDictionaryRepresentable_log_le (K := K) A hA hf hdn ht0
  rw [hU] at hD hL
  have h400 : 400 * log (x * a) ≤ a := by
    linarith [log_mul_le_two_mul_log (Nat.cast_pos.mpr ha0) hax]
  have hQ0 : 0 ≤ log (2 * x * D) := hx ▸ (by exact_mod_cast Real.log_natCast_nonneg (2 * d * D))
  have hQ : log (2 * x * D) < 3 * Y ^ 2 := by
    rcases Nat.eq_zero_or_pos D with hD0 | hDpos
    · rw [hD0, Nat.cast_zero, mul_zero, log_zero]; positivity
    rw [log_mul (by positivity) (Nat.cast_pos.mpr hDpos).ne']
    linarith [log_le_log (by positivity) h2x]
  have hlogb : logb 2 D ≤ 4 * x ^ (α / 3) := by
    rw [logb, div_le_iff₀ (by positivity), ← hY2]
    linarith [mul_le_mul_of_nonneg_left hl2 (sq_nonneg Y)]
  have hℓ : log (2 * L) ≤ 1 + 4 * x * a / Y ^ 4 := by
    have hk : ((2 * (d * a / t) : ℕ) : ℝ) * Y ^ 6 ≤ 4 * x * a := by
      rw [hx]
      cast_nlinarith [Nat.div_mul_le_self (d * a) t, ht2]
    have hkY : ((2 * (d * a / t) : ℕ) : ℝ) * log U ≤ 4 * x * a / Y ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ ((2 * (d * a / t) : ℕ) : ℝ) * Y ^ 2 * Y ^ 4 := by gcongr
        _ ≤ 4 * x * a := by linarith
    linarith [log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have := hbd a t D L (hd ▸ even_two_mul r) (ha ▸ even_two_mul _) ha0 had h400 ht1 hlogb hrep
  linarith [hcore a _ _ ha1 hax hQ0 hQ hℓ]

/-! ### The main theorem -/

/-- **The exponential bound in every characteristic, from either case of ports.** This is not
Theorem 1 of [Anonymous][Anonymous2026MonotoneCNF]: it assumes, for an infinite field `K`, the
Hamiltonian cycle bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the
dictionary bound of the no-ports case (`Cslib.Circuits.NoPortsDictionaryBound`, from the sources of
`Cslib.Circuits.DictionarySources`), steps of its proof. For an infinite field without library
field ports, the no-ports bound is proved in
`CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`; the ports case remains open
under #8623. From either, for some `δ > 0` and every large `n`, every
syntactically multilinear arithmetic circuit over a subfield `F` of `K` computing the multilinear
representative of the incidence-graph 2-CNF on `N = n + n (n - 1) / 2` bits has at least
`2 ^ (N ^ δ)` gates. -/
theorem exists_rpow_le_size_of_bounds (F K : Type) [Field F] [Field K] [Algebra F K] [Infinite K]
    (h : PortsHCBound K ∨ NoPortsDictionaryBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size := by
  rcases h with hp | hn
  · exact exists_rpow_le_size_of_bound F K (Or.inl hp)
  · obtain ⟨γ, hγ, κ, hκ, hb⟩ := exists_log_le_of_noPortsDictionaryBound (F := F) hn
    refine ⟨γ / 4, by positivity, ?_⟩
    filter_upwards [hb, eventually_rpow_le_of_log hκ (by positivity : (0 : ℝ) < γ / 4)
      (by linarith : 2 * (γ / 4) < γ)] with n h1 h2 A hA hf
    exact h2 A.size (h1 A hA hf)

/-- **Deterministic decomposable circuits, from either case bound.** This is not Corollary 2 of
[Anonymous][Anonymous2026MonotoneCNF]: it assumes, for an infinite field `K` of any characteristic,
the Hamiltonian cycle bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the
dictionary bound of the no-ports case (`Cslib.Circuits.NoPortsDictionaryBound`), steps of the proof
of Theorem 1. For an infinite field without library field ports, the no-ports bound is proved in
`CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`; the ports case remains open
under #8623. From either, for some `δ > 0` and every large `n`, a Boolean deterministic
decomposable circuit computing the 2-CNF on `N = n + n (n - 1) / 2` bits has at least
`2 ^ (N ^ δ) / 4` gates. -/
theorem exists_rpow_le_size_of_isDeterministicDecomposable_of_bounds (K : Type) [Field K]
    [Infinite K] (h : PortsHCBound K ∨ NoPortsDictionaryBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Circuit Boolean.signature (n + n.choose 2) 1,
      c.IsDeterministicDecomposable → (∀ z, c.eval Boolean.interpretation z 0 = fn n z) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 4 * c.size := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size_of_bounds K K h
  exact ⟨δ, hδ, rpow_le_size_of_isDeterministicDecomposable_of_rpow_le K h⟩

end Cslib.Circuits.IncidenceCNF
