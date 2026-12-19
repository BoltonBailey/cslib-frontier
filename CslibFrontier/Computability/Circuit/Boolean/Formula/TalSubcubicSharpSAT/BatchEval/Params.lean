/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic parameter regime and Håstad shrinkage instantiation for Tal `#FormulaSAT`

Defines the large-`n` parameter regime `TalParamsOK`, proves its eventual existence for every
`q ≥ 17` (`exists_talParamsOK`), and instantiates Håstad's shrinkage theorem at
`p = 1 / 2 ^ talA n` into the integer-constant form `exists_tal_hastad_shrinkage_const`.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Finset Function
open scoped BigOperators

/-- Bundled large-`n` parameter inequalities ensuring every round of `shrinkRound` satisfies
Håstad shrinkage, McDiarmid concentration, and final radix-sort deduplication bounds. -/
structure TalParamsOK (q C_nat n : ℕ) : Prop where
  hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64
  h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
  halpha : (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) ≤ 1 / 2
  h84C : 84 * C_nat ≤ 2 ^ (talA n / (4 * q))
  h2a4 : (2 ^ talA n) ^ 4 ≤ (talK n) ^ 2
  hm1 : 1 ≤ Nat.nthRoot q n
  hstop_lt_n : 8 * 2 ^ talA n * talStop q n < n
  hstop_rpow : ((8 * 2 ^ talA n * talStop q n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / (4 * q : ℝ))
  hmargin : (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * q : ℝ)) + 64 ≤
    (Nat.nthRoot q (n ^ (q - 10)) : ℝ)
  hdedup : (2 * talM q n + 5) ^ (2 * Nat.nthRoot q (n ^ (q - 10)) + 1) * 2 ^ talM q n ≤
    2 ^ (n - talM q n)

private theorem le_two_pow_of_log_succ_le {c k : ℕ} (h : Nat.log 2 (c + 1) + 1 ≤ k) :
    c ≤ 2 ^ k :=
  ((Nat.lt_succ_self c).trans (Nat.lt_pow_succ_log_self one_lt_two _)).le.trans
    (Nat.pow_le_pow_right (by decide) h)

private theorem eventually_talK_ge (K₀ : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, K₀ ≤ talK n := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 <|
    Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 2 1 1
      (K := (32 * K₀ : ℝ) + 1) (ε := 1 / 2) (by positivity) (by norm_num)
  refine Filter.eventually_atTop.2 ⟨2 ^ (max L₀ 1), fun n hn => ?_⟩
  set ℓ := Nat.log 2 (n + 4)
  have hℓ_ge : max L₀ 1 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (hn.trans (by omega))
  have h1 := hL₀ ℓ ((le_max_left _ _).trans hℓ_ge)
  simp only [pow_one, Nat.cast_one] at h1
  have hsqrt : (ℓ : ℝ) ^ ((1 : ℝ) / 2) ≤ (ℓ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (le_max_right L₀ 1).trans hℓ_ge)
      (by norm_num)).trans_eq (Real.rpow_one _)
  have hle_nat : K₀ * (32 * (Nat.log 2 (ℓ + 2) + 1)) ≤ ℓ := by
    exact_mod_cast (by nlinarith only [h1.trans hsqrt,
        show (0 : ℝ) ≤ (Nat.log 2 (ℓ + 2) : ℝ) + 1 by positivity] :
      (K₀ : ℝ) * (32 * ((Nat.log 2 (ℓ + 2) : ℝ) + 1)) ≤ (ℓ : ℝ))
  exact ((Nat.le_div_iff_mul_le (by positivity)).2 hle_nat).trans (le_max_right _ _)

private theorem eventually_talA_ge (A₀ : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, A₀ ≤ talA n := by
  filter_upwards [eventually_talK_ge (2 ^ (3 * A₀ + 3))] with n hk
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  exact (show A₀ ≤ 3 * Nat.log 2 (talK n) / 8 by omega).trans (le_max_right _ _)

private theorem talM_cast_le_rpow {q n : ℕ} (hq : 1 ≤ q) :
    (talM q n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) := by
  have h1 : (Nat.nthRoot q n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
    simpa only [one_div] using Nat.cast_nthRoot_le_rpow q n (by omega)
  exact (by simp [talM] : (talM q n : ℝ) = (Nat.nthRoot q n : ℝ) ^ 2).trans_le <|
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans_eq <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      ring

private theorem nthRoot_pow_sub_ten_bounds {q n : ℕ} (hq : 10 ≤ q) :
    (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) - 1 ≤ (Nat.nthRoot q (n ^ (q - 10)) : ℝ) ∧
    (Nat.nthRoot q (n ^ (q - 10)) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) := by
  have heq : ((q - 10 : ℕ) : ℝ) / (q : ℝ) = 1 - 10 / (q : ℝ) := by
    rw [Nat.cast_sub hq]
    push_cast
    field_simp
  rw [← Nat.floor_rpow_div_natCast_eq_nthRoot_pow (q - 10) q n (by omega), heq]
  exact ⟨by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)))],
    Nat.floor_le (by positivity)⟩

private theorem eventually_talK_table_cap_le :
    ∀ᶠ n : ℕ in Filter.atTop, (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64 := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64), eventually_talK_ge (2 ^ 20)] with n hn64 hk20
  set ℓ := Nat.log 2 (n + 4)
  set d := 32 * (Nat.log 2 (ℓ + 2) + 1)
  have hkd : talK n * d ≤ ℓ :=
    (show talK n = ℓ / d from max_eq_right <| Nat.pos_of_ne_zero fun h0 => by
      have : talK n = 1 := by simp [talK, h0]
      omega) ▸ Nat.div_mul_le_self ℓ d
  have hbase_lt : 2 * (2 * talK n) + 5 ≤ 2 ^ (Nat.log 2 (ℓ + 2) + 1) :=
    (show 2 * (2 * talK n) + 5 ≤ ℓ + 2 by nlinarith [show 32 ≤ d by omega]).trans
      (Nat.lt_pow_succ_log_self one_lt_two (ℓ + 2)).le
  exact (Nat.pow_le_pow_left hbase_lt _).trans <| (pow_mul 2 _ _).symm.trans_le <|
    (Nat.pow_le_pow_right (by decide)
      (by nlinarith [show d = 32 * (Nat.log 2 (ℓ + 2) + 1) from rfl])).trans
      ((Nat.pow_log_le_self 2 (by omega)).trans (by omega))

private theorem eventually_talM_dedup_le {q : ℕ} (hq : 17 ≤ q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 * talM q n + 5) ^ (2 * Nat.nthRoot q (n ^ (q - 10)) + 1) * 2 ^ talM q n ≤
        2 ^ (n - talM q n) := by
  have hq17 : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ev_log1 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 1
    (K := 6) (ε := 10 / (q : ℝ)) (by norm_num) (by positivity)
  have hsub10 : (0 : ℝ) < 1 - 10 / (q : ℝ) :=
    sub_pos.2 <| (div_lt_one (by positivity)).2 (by linarith)
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64), ev_log1,
    Cslib.eventually_mul_rpow_le_rpow (a := (2 : ℝ) / q) (b := 1)
      ((div_lt_one (by positivity)).2 (by linarith)) 14] with n hn64 hlog1 hr2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htalM_rpow := talM_cast_le_rpow (q := q) (n := n) (by omega)
  have hr2q : 2 * (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) + 5 ≤ (n : ℝ) / 2 := by
    rw [Real.rpow_one] at hr2
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
    linarith
  set M := Nat.nthRoot q (n ^ (q - 10))
  have hm_le_half : 2 * talM q n ≤ n := by
    exact_mod_cast (show ((2 * talM q n : ℕ) : ℝ) ≤ (n : ℝ) by cast_linarith)
  have hbase_pow : 2 * talM q n + 5 ≤ 2 ^ (Nat.log 2 n + 1) :=
    (show 2 * talM q n + 5 ≤ n by
      exact_mod_cast (show ((2 * talM q n + 5 : ℕ) : ℝ) ≤ (n : ℝ) by cast_linarith)).trans
      (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hprod_le : (Nat.log 2 n + 1) * (2 * M + 1) + 2 * talM q n ≤ n := by
    simp only [Nat.add_zero, pow_one, Nat.cast_one] at hlog1
    have hM_rpow := (nthRoot_pow_sub_ten_bounds (q := q) (n := n) (by omega)).2
    have hge10 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hsub10.le
    have h1 : 6 * ((Nat.log 2 n : ℝ) + 1) * (2 * (M : ℝ) + 1) ≤ 3 * (n : ℝ) :=
      (mul_le_mul hlog1 (by linarith : 2 * (M : ℝ) + 1 ≤ 3 * (n : ℝ) ^ ((1 : ℝ) - 10 / q))
        (by positivity) (by positivity)).trans_eq <| by
        rw [mul_left_comm, ← Real.rpow_add hn_pos,
          show (10 : ℝ) / q + (1 - 10 / q) = 1 by ring, Real.rpow_one]
    exact_mod_cast (show (((Nat.log 2 n + 1) * (2 * M + 1) + 2 * talM q n : ℕ) : ℝ) ≤ (n : ℝ) by
      cast_linarith)
  exact Nat.le_of_mul_le_mul_left
    (calc 2 ^ talM q n * ((2 * talM q n + 5) ^ (2 * M + 1) * 2 ^ talM q n)
        = (2 * talM q n + 5) ^ (2 * M + 1) * 2 ^ (2 * talM q n) := by
            rw [two_mul, pow_add]
            ring
      _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ (2 * M + 1) * 2 ^ (2 * talM q n) := by gcongr
      _ = 2 ^ ((Nat.log 2 n + 1) * (2 * M + 1) + 2 * talM q n) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hprod_le
      _ = 2 ^ talM q n * 2 ^ (n - talM q n) := by rw [← pow_add, Nat.add_sub_of_le (by omega)])
    (Nat.two_pow_pos _)

private theorem eventually_talStop_rpow {q : ℕ} (hq : 1 ≤ q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((8 * 2 ^ talA n * talStop q n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / (4 * q : ℝ)) := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 4 0 6 (K := 3200)
      (ε := 1 / (4 * (q : ℝ))) (by norm_num) (by positivity)] with n hn1 hlog6
  have hklog := (Nat.le_mul_of_pos_left (talK n) (by decide : 0 < 2)).trans (two_mul_talK_le_log n)
  have hnat_le : 8 * 2 ^ talA n * talStop q n ≤ 3200 * (Nat.log 2 (n + 4)) ^ 6 * talM q n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (two_pow_talA_le n))).trans <|
      (show 8 * (2 * talK n) * (200 * talM q n * talK n ^ 5) = 3200 * talK n ^ 6 * talM q n by
        ring).trans_le (by gcongr)
  refine (by exact_mod_cast hnat_le : _ ≤
      (3200 * (Nat.log 2 (n + 4) : ℝ) ^ 6) * (talM q n : ℝ)).trans <|
    (mul_le_mul (by simpa only [Nat.cast_zero, add_zero] using hlog6)
      (talM_cast_le_rpow hq) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < n),
    show (1 : ℝ) / (4 * q) + 2 / q = 9 / (4 * q) by ring]

/-- Existence of a threshold `N₀` above which `TalParamsOK q C_nat n` holds for all `n ≥ N₀`. -/
theorem exists_talParamsOK {q C_nat : ℕ} (hq : 17 ≤ q) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, TalParamsOK q C_nat n := by
  have hq17 : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsub10 : (0 : ℝ) < 1 - 10 / (q : ℝ) :=
    sub_pos.2 <| (div_lt_one (by positivity)).2 (by linarith)
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64), eventually_talK_ge (2 ^ 20),
    eventually_talA_ge (max (Nat.log 2 (12 * C_nat + 1) + 4)
      (4 * q * (Nat.log 2 (84 * C_nat + 1) + 1))),
    eventually_talK_table_cap_le, eventually_talM_dedup_le hq,
    eventually_talStop_rpow (q := q) (by omega),
    Cslib.eventually_mul_rpow_le_rpow (a := (1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * q : ℝ))
      (b := (1 : ℝ) - 10 / (q : ℝ)) (by linarith [show (0 : ℝ) < 3 / (4 * (q : ℝ)) by positivity])
      2,
    Cslib.eventually_mul_rpow_le_rpow (a := 0) (b := (1 : ℝ) - 10 / (q : ℝ)) hsub10 130] with
      n hn64 hk20 ha_big hcap hdedup hstop_rpow hr34 hr10
  have hlogK20 : 20 ≤ Nat.log 2 (talK n) := Nat.le_log_of_pow_le (by decide) hk20
  have ha_eq : talA n = 3 * Nat.log 2 (talK n) / 8 := max_eq_right (by omega)
  have h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) := by
    have hnat : 9 * (2 ^ talA n) ^ 2 ≤ talK n := by
      have h1 := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 2 * talA n + 4 ≤ Nat.log 2 (talK n) by omega)
      rw [pow_add, pow_mul'] at h1
      exact (show 9 * (2 ^ talA n) ^ 2 ≤ _ by omega).trans
        (h1.trans (Nat.pow_log_le_self 2 (by omega)))
    rw [one_div, Real.inv_rpow (by positivity), ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hrpow : (2 ^ talA n : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤ (2 ^ talA n : ℝ) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow)
        (sub_le_self (2 : ℝ) (by positivity))).trans_eq (Real.rpow_natCast _ 2)
    nlinarith [show (9 : ℝ) * (2 ^ talA n : ℝ) ^ 2 ≤ talK n by exact_mod_cast hnat]
  have halpha : (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) ≤ 1 / 2 := by
    have : talA n / (2 * q) ≤ talA n / 2 := Nat.div_le_div_left (by omega) (by decide)
    have := (le_max_left _ _).trans ha_big
    rw [div_le_iff₀ (by positivity)]
    cast_linarith [le_two_pow_of_log_succ_le (c := 12 * C_nat)
      (k := 2 * talA n - (talA n / (2 * q) + 1)) (by omega)]
  have h2a4 : (2 ^ talA n) ^ 4 ≤ (talK n) ^ 2 := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show talA n * 4 ≤ Nat.log 2 (talK n) * 2 by omega)
    rw [pow_mul, pow_mul] at h1
    exact h1.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2)
  have hmargin : (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * q : ℝ)) + 64 ≤
      (Nat.nthRoot q (n ^ (q - 10)) : ℝ) := by
    simp only [Real.rpow_zero, mul_one] at hr10
    linarith [(nthRoot_pow_sub_ten_bounds (q := q) (n := n) (by omega)).1]
  have hstop_lt : 8 * 2 ^ talA n * talStop q n < n := by
    exact_mod_cast hstop_rpow.trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n))
        ((div_lt_one (by positivity)).2 (by linarith))).trans_eq (Real.rpow_one _))
  exact ⟨hcap, h9k, halpha,
    le_two_pow_of_log_succ_le <|
      (Nat.le_div_iff_mul_le (by omega)).2 (Nat.mul_comm _ _ ▸ (le_max_right _ _).trans ha_big),
    h2a4, (Nat.le_nthRoot_iff (by omega)).2 ((Nat.one_pow q).symm ▸ by omega),
    hstop_lt, hstop_rpow, hmargin, hdedup⟩

/-- Instantiate Håstad's shrinkage bound (`Hastad.expected_formulaSize_restrict_le`) at restriction
probability `p = 1 / 2 ^ talA n` into the integer-constant `p ^ (2 - 1 / (2 * q))` bound required
by `talSharpSAT`. -/
theorem exists_tal_hastad_shrinkage_const {q : ℕ} (hq : 1 ≤ q) :
    ∃ C_nat : ℕ, 1 ≤ C_nat ∧
      ∀ {n : ℕ} (G : DMFormula n),
        ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
          ((C_nat : ℝ) / 2 - 1 / 2) *
            (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
            (G.leafSize : ℝ) + 3 := by
  set δ : ℝ := 1 / (2 * (q : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_r : ℝ := 24000 / (δ * Real.log 2) ^ 2 + 1
  refine ⟨2 * Nat.ceil C_r + 2, by omega, fun {n} G => ?_⟩
  set a : ℕ := talA n
  have ha1 : 1 ≤ a := le_max_left _ _
  set p : ℝ := 1 / (2 ^ a : ℝ)
  have hp0 : 0 < p := by positivity
  have h2a_ge2 : (2 : ℝ) ≤ (2 ^ a : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) 2
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hsh := Hastad.expected_formulaSize_restrict_le (p := p) hp0 hp1 G.toFormula
  rw [rpExpect, show G.toFormula.eval interpretation = G.eval from
    funext (DMFormula.eval_toFormula G), DMFormula.leafSize_toFormula] at hsh
  set L : ℝ := (G.leafSize : ℝ)
  set M : ℝ := Real.logb 2 (max 2 (min (1 / p) L))
  have hM_ge1 : 1 ≤ M := by
    simpa [M, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (le_max_left 2 (min (1 / p) L))
  have hM_le_a : M ≤ (a : ℝ) := by
    simpa [M, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (lt_of_lt_of_le (by norm_num) (le_max_left 2 _))
        (max_le h2a_ge2 ((min_le_left _ _).trans_eq (by simp [p])))
  have hM_prod : M * Real.sqrt M ≤ (a : ℝ) ^ 2 := by
    have : Real.sqrt M ≤ M := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    nlinarith
  have ha_sq_le : (a : ℝ) ^ 2 ≤ (2 / (δ * Real.log 2) ^ 2) * (2 ^ a : ℝ) ^ δ := by
    set x : ℝ := (a : ℝ) * δ * Real.log 2
    have hx0 : 0 ≤ x := by positivity
    have hexp_eq : Real.exp x = (2 ^ a : ℝ) ^ δ := by
      rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_mul (by norm_num),
        Real.rpow_def_of_pos (by norm_num), show Real.log 2 * ((a : ℝ) * δ) = x by ring]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [Real.quadratic_le_exp_of_nonneg hx0, hexp_eq, hx0,
      show x ^ 2 / 2 = ((δ * Real.log 2) ^ 2 / 2) * (a : ℝ) ^ 2 by ring]
  have hp_rpow : p ^ 2 * (2 ^ a : ℝ) ^ δ = p ^ ((2 : ℝ) - δ) := by
    have hinv : (2 ^ a : ℝ) ^ δ = p ^ (-δ) := by
      rw [Real.rpow_neg hp0.le, ← Real.inv_rpow hp0.le]
      simp [p]
    rw [hinv, ← Real.rpow_natCast p 2, ← Real.rpow_add hp0, Nat.cast_ofNat, ← sub_eq_add_neg]
  have hterm1 : 12000 * p ^ 2 * L * M * Real.sqrt M ≤
      (24000 / (δ * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) * L :=
    (show 12000 * p ^ 2 * L * M * Real.sqrt M = 12000 * p ^ 2 * L * (M * Real.sqrt M) by ring)
      ▸ (mul_le_mul_of_nonneg_left (hM_prod.trans ha_sq_le) (by positivity)).trans_eq <| by
        rw [← hp_rpow]
        ring
  have hterm2 : 2 * p * Real.sqrt L ≤ p ^ ((2 : ℝ) - δ) * L + 3 := by
    have hp2_le : p ^ 2 ≤ p ^ ((2 : ℝ) - δ) :=
      (Real.rpow_natCast p 2).symm ▸ Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by cast_linarith)
    nlinarith [sq_nonneg (p * Real.sqrt L - 1), Real.sq_sqrt (Nat.cast_nonneg G.leafSize),
      mul_pow p (Real.sqrt L) 2, mul_le_mul_of_nonneg_right hp2_le (Nat.cast_nonneg G.leafSize)]
  have hCr_mul : C_r * (p ^ ((2 : ℝ) - δ) * L) ≤
      (((2 * Nat.ceil C_r + 2 : ℕ) : ℝ) / 2 - 1 / 2) * (p ^ ((2 : ℝ) - δ) * L) :=
    mul_le_mul_of_nonneg_right (by cast_linarith [Nat.le_ceil C_r]) (by positivity)
  linarith [show C_r * (p ^ ((2 : ℝ) - δ) * L) =
      (24000 / (δ * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) * L + p ^ ((2 : ℝ) - δ) * L by
    dsimp only [C_r]
    ring]

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
