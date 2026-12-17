/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic

import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.HammingAndRepetition
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Lloyd
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.LloydRoots
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Perfect-Code Divisibility, Lloyd Root Symmetry, and Root-Gap Lower Bounds

This module proves the structural root-geometry bounds for nontrivial binary `e`-perfect codes
(`q = 2, e ≥ 2, n ≥ 2e + 2`) used in the binary Tietäväinen–van Lint elimination:

1. **Steiner divisibility (`binary_perfectCode_succ_dvd_succ`):** `e + 1 ∣ n + 1` via the
   induced Steiner system `S(e + 1, 2e + 1, n)` of minimum-weight codewords.
2. **Root symmetry (`binary_lloyd_roots_symm`):** `x₀ + x_{e-1} = n + 1`.
3. **Binary Krawtchouk difference equation and root-gap structure:** consecutive roots of
   `K_e(y; m, 2)` cannot be at distance `1` (`binary_krawtchouk_no_gap1`) or `2`
   (`binary_krawtchouk_no_gap2`), and any gap of `3` satisfies `(m - (a + 1))(a + 2) = (m - 2e)^2`
   (`binary_krawtchouk_gap3_quad`), leaving at most two gaps of `3` and forcing `6e + 5 ≤ n` for
   `e ≥ 4` (`binary_roots_gaps_and_n_ge`).
4. **Centered extreme-root bound (`binary_root_centered_bound`):**
   `(x_{e-1} - (n + 1)/2)^2 < (e - 1)(n + 1 - e)` from the binary 3-term Krawtchouk recurrence.

## Main results

* `Cslib.Code.TietavainenGolay.binary_perfectCode_succ_dvd_succ`: `e + 1 ∣ n + 1` for every
  binary `e`-perfect code with `n ≥ e`.
* `Cslib.Code.TietavainenGolay.binary_lloyd_roots_symm`: symmetry `x₀ + x_{e-1} = n + 1`.
* `Cslib.Code.TietavainenGolay.binary_roots_gaps_and_n_ge`: `6e + 5 ≤ n` for `e ≥ 4`.
* `Cslib.Code.TietavainenGolay.binary_root_centered_bound`: sharp centered upper bound on the
  largest binary Lloyd root.

## Implementation notes

* The Krawtchouk root-gap laws (`binary_krawtchouk_no_gap1`, `binary_krawtchouk_no_gap2`,
  `binary_krawtchouk_gap3_quad`, `binary_krawtchouk_gap3_card_le_two`) are factored as standalone
  lemmas so `binary_roots_gaps_and_n_ge` cleanly compares the pair-sum variance identity against
  either `≥ 4` spacing or `≤ 2` exceptional gaps of `3`.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Steiner Divisibility and Symmetry of Binary Lloyd Roots -/

/-- Every binary `e`-perfect code of length `n ≥ e` satisfies `e + 1 ∣ n + 1`, via the
induced Steiner system `S(e + 1, 2e + 1, n)` of weight-`(2e + 1)` codewords after translating a
codeword to `0`. -/
lemma binary_perfectCode_succ_dvd_succ {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} (hq : Fintype.card α = 2) (hen : e ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    e + 1 ∣ n + 1 := by
  -- Transport `C` to `ZMod 2` and translate so that `0 ∈ C0`.
  have eqv : α ≃ ZMod 2 := Fintype.equivOfCardEq (by rw [hq, ZMod.card])
  obtain ⟨_, hC2_perf⟩ := isPerfectCode_equiv_alphabet eqv hC
  let C2 : Finset (Fin n → ZMod 2) := C.image (fun c i => eqv (c i))
  obtain ⟨c₀, ⟨hc₀C2, _⟩, _⟩ := hC2_perf 0
  let C0 : Finset (Fin n → ZMod 2) := C2.image (fun c => c + c₀)
  have h0_mem : (0 : Fin n → ZMod 2) ∈ C0 := by
    refine Finset.mem_image.mpr ⟨c₀, hc₀C2, ?_⟩
    funext i
    exact CharTwo.add_self_eq_zero (c₀ i)
  have hC0_perf : IsPerfectCode e C0 := by
    have hinv : ∀ x : Fin n → ZMod 2, (x + c₀) + c₀ = x := fun x => by
      funext i
      simp only [Pi.add_apply]
      calc x i + c₀ i + c₀ i = x i + (c₀ i + c₀ i) := add_assoc _ _ _
        _ = x i := by rw [CharTwo.add_self_eq_zero, add_zero]
    have hdist_add : ∀ x y : Fin n → ZMod 2, codeWordDist (x + c₀) (y + c₀) = codeWordDist x y := by
      intro x y
      unfold codeWordDist
      congr 1
      ext i
      simp
    intro z
    obtain ⟨c, ⟨hcC2, hdzc⟩, huniq⟩ := hC2_perf (z + c₀)
    refine ⟨c + c₀, ⟨Finset.mem_image_of_mem _ hcC2, ?_⟩, ?_⟩
    · rw [← hdist_add z (c + c₀), hinv c]
      exact hdzc
    · rintro y ⟨hy, hzy⟩
      obtain ⟨c', hc'C2, rfl⟩ := Finset.mem_image.mp hy
      rw [← hdist_add z (c' + c₀), hinv c'] at hzy
      rw [huniq c' ⟨hc'C2, hzy⟩]
  -- Supports of weight-`(2e + 1)` codewords in `C0` form a Steiner system `S(e + 1, 2e + 1, n)`.
  let supp : (Fin n → ZMod 2) → Finset (Fin n) := fun c => univ.filter fun i => c i ≠ 0
  let W : Finset (Finset (Fin n)) :=
    (C0.filter fun c => codeWordWeight c = 2 * e + 1).image supp
  have hS : IsSteinerSystem (e + 1) (2 * e + 1) n W := by
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp hc).right
    · intro T hTcard
      let z : Fin n → ZMod 2 := fun i => if i ∈ T then 1 else 0
      have hwt_z : codeWordWeight z = e + 1 := by
        unfold codeWordWeight
        have hfilt : (univ.filter fun i : Fin n => z i ≠ 0) = T := by
          ext i
          simp only [mem_filter, mem_univ, true_and, z]
          by_cases hi : i ∈ T <;> simp [hi]
        rw [hfilt, hTcard]
      obtain ⟨c, ⟨hcC0, hdzc⟩, _⟩ := hC0_perf z
      have hc_ne0 : c ≠ 0 := by
        intro h0
        rw [h0, codeWordDist_zero, hwt_z] at hdzc
        omega
      have hmin : 2 * e + 1 ≤ codeWordWeight c := by
        rw [← codeWordDist_zero]
        exact minDist_of_isPerfectCode hC0_perf hcC0 h0_mem hc_ne0
      have hmax : codeWordWeight c ≤ 2 * e + 1 := by
        have htri := codeWordDist_triangle c z 0
        rw [codeWordDist_zero, codeWordDist_zero, codeWordDist_comm c z] at htri
        omega
      have hwc : codeWordWeight c = 2 * e + 1 := by omega
      have hTsub : T ⊆ supp c := by
        have hadd := codeWordWeight_add_zmod2 z c
        have hdz := codeWordDist_zmod2_eq_weight_add z c
        have hinter_ge : e + 1 ≤ (univ.filter fun i : Fin n => z i ≠ 0 ∧ c i ≠ 0).card := by
          omega
        have hinter_eq : (univ.filter fun i : Fin n => z i ≠ 0 ∧ c i ≠ 0) =
            (univ.filter fun i : Fin n => z i ≠ 0) :=
          Finset.eq_of_subset_of_card_le
            (fun i hi => Finset.mem_filter.mpr ⟨mem_univ i, (Finset.mem_filter.mp hi).right.left⟩)
            (by
              change codeWordWeight z ≤ _
              omega)
        intro i hiT
        have hzi : i ∈ univ.filter fun k : Fin n => z k ≠ 0 := by simp [z, hiT]
        rw [← hinter_eq] at hzi
        exact Finset.mem_filter.mpr ⟨mem_univ i, (Finset.mem_filter.mp hzi).right.right⟩
      refine ⟨supp c, ⟨Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC0, hwc⟩, rfl⟩, hTsub⟩, ?_⟩
      rintro B ⟨hB, hTB⟩
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hB
      rcases Finset.mem_filter.mp hc₂ with ⟨hc₂C0, hwc₂⟩
      by_contra hne
      have hcne : c₂ ≠ c := fun h => hne (by rw [h])
      have hmin2 := minDist_of_isPerfectCode hC0_perf hc₂C0 hcC0 hcne
      have hadd := codeWordWeight_add_zmod2 c₂ c
      have hdz := codeWordDist_zmod2_eq_weight_add c₂ c
      have hinter : e + 1 ≤ (univ.filter fun i : Fin n => c₂ i ≠ 0 ∧ c i ≠ 0).card := by
        rw [← hTcard]
        exact Finset.card_le_card fun i hi =>
          Finset.mem_filter.mpr ⟨mem_univ i,
            (Finset.mem_filter.mp (hTB hi)).right, (Finset.mem_filter.mp (hTsub hi)).right⟩
      omega
  -- Fixing an `e`-subset `E`, the blocks containing `E` partition `univ \ E` into `(e + 1)`-sets.
  obtain ⟨E, _, hEcard⟩ := Finset.exists_subset_card_eq
    (show e ≤ (univ : Finset (Fin n)).card by
      rw [Finset.card_univ, Fintype.card_fin]
      omega)
  let ℋ : Finset (Finset (Fin n)) := W.filter fun B => E ⊆ B
  have hpart : univ \ E = ℋ.biUnion fun B => B \ E := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, ℋ, mem_filter]
    constructor
    · intro hxE
      have hcard_ins : (insert x E).card = e + 1 := by
        rw [Finset.card_insert_of_notMem hxE, hEcard]
      obtain ⟨B, ⟨hBW, hsub⟩, _⟩ := hS.right (insert x E) hcard_ins
      exact ⟨B, ⟨hBW, (Finset.subset_insert x E).trans hsub⟩,
        hsub (Finset.mem_insert_self x E), hxE⟩
    · rintro ⟨_, _, _, hxE⟩
      exact hxE
  have hdisj : Set.PairwiseDisjoint (ℋ : Set (Finset (Fin n))) (fun B => B \ E) := by
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_sdiff.mp hx₁ with ⟨hxB₁, hxE⟩
    rcases Finset.mem_sdiff.mp hx₂ with ⟨hxB₂, _⟩
    have hcard_ins : (insert x E).card = e + 1 := by
      rw [Finset.card_insert_of_notMem hxE, hEcard]
    obtain ⟨B, _, huniq⟩ := hS.right (insert x E) hcard_ins
    have h1 := Finset.mem_filter.mp hB₁
    have h2 := Finset.mem_filter.mp hB₂
    exact hne ((huniq B₁ ⟨h1.left, Finset.insert_subset hxB₁ h1.right⟩).trans
      (huniq B₂ ⟨h2.left, Finset.insert_subset hxB₂ h2.right⟩).symm)
  have hcard_eq : n - e = ℋ.card * (e + 1) := by
    have h1 : (univ \ E).card = n - e := by
      rw [Finset.card_sdiff_of_subset (subset_univ E), Finset.card_univ, Fintype.card_fin, hEcard]
    rw [← h1, hpart, Finset.card_biUnion hdisj]
    have hterm : ∀ B ∈ ℋ, (B \ E).card = e + 1 := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBW, hEB⟩
      rw [Finset.card_sdiff_of_subset hEB, hS.left B hBW, hEcard]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  refine ⟨ℋ.card + 1, ?_⟩
  have hn1 : n + 1 = (n - e) + (e + 1) := by omega
  rw [hn1, hcard_eq]
  ring

private lemma monicKraw_two_symm (m j : ℕ) (y : ℚ) :
    (monicKraw 2 m j).eval ((m : ℚ) - y) = (-1 : ℚ) ^ j * (monicKraw 2 m j).eval y := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp [monicKraw_zero]
    | succ j =>
      cases j with
      | zero =>
        rw [monicKraw_one (by omega) m]
        unfold muK
        simp
        ring
      | succ j =>
        rw [monicKraw_three_term (by omega) m j]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        rw [ih (j + 1) (by omega), ih j (by omega)]
        have hmu : muK 2 m (j + 1) = (m : ℚ) / 2 := by
          unfold muK
          ring
        rw [hmu, pow_succ (-1 : ℚ) (j + 1), pow_succ (-1 : ℚ) j]
        ring

/-- Symmetry of the extreme binary Lloyd roots: `x₀ + x_{e-1} = n + 1`. -/
lemma binary_lloyd_roots_symm {n e : ℕ} (he : 1 ≤ e) (hn : 1 ≤ n) {x : Fin e → ℕ}
    (hx_mono : StrictMono x)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    x ⟨0, by omega⟩ + x ⟨e - 1, by omega⟩ = n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hroot_iff : ∀ r : ℚ, (lloydPoly 2 (m + 1) e).eval r = 0 ↔ ∃ i : Fin e, (x i : ℚ) = r := by
    intro r
    have hev := congr_arg (Polynomial.eval r) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod] at hev
    have hL : (-1 : ℚ) ^ e * (e.factorial : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero e (by norm_num)) (by positivity)
    have hR : (2 : ℚ) ^ e ≠ 0 := by positivity
    constructor
    · intro h0
      rw [h0, mul_zero] at hev
      have hp0 := (mul_eq_zero.mp hev.symm).resolve_left hR
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp0
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      have hp0 : ∏ j : Fin e, (Polynomial.X - Polynomial.C (x j : ℚ)).eval (x i : ℚ) = 0 :=
        Finset.prod_eq_zero (mem_univ i) (by simp)
      rw [hp0, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left hL
  have hsymm_root : ∀ i : Fin e, ∃ j : Fin e, (x j : ℚ) = ((m + 2 : ℕ) : ℚ) - (x i : ℚ) := by
    intro i
    apply (hroot_iff _).mp
    have hi0 : (lloydPoly 2 (m + 1) e).eval (x i : ℚ) = 0 := (hroot_iff _).mpr ⟨i, rfl⟩
    rw [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hi0 ⊢
    have hmon0 : (monicKraw 2 m e).eval ((x i : ℚ) - 1) = 0 := by
      unfold monicKraw
      rw [Polynomial.eval_mul, hi0, mul_zero]
    have hsym := monicKraw_two_symm m e ((x i : ℚ) - 1)
    rw [hmon0, mul_zero] at hsym
    have heq_arg : ((m + 2 : ℕ) : ℚ) - (x i : ℚ) - 1 = (m : ℚ) - ((x i : ℚ) - 1) := by
      push_cast
      ring
    rw [heq_arg]
    unfold monicKraw at hsym
    rw [Polynomial.eval_mul, Polynomial.eval_C] at hsym
    have hc_ne : (-1 : ℚ) ^ e * (e.factorial : ℚ) * ((2 : ℚ) ^ e)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero e (by norm_num)) (by positivity))
        (inv_ne_zero (by positivity))
    exact (mul_eq_zero.mp hsym).resolve_left hc_ne
  obtain ⟨j₁, hj₁⟩ := hsymm_root ⟨0, by omega⟩
  obtain ⟨j₂, hj₂⟩ := hsymm_root ⟨e - 1, by omega⟩
  have hle1 : (x j₁ : ℚ) ≤ (x ⟨e - 1, by omega⟩ : ℚ) := by
    exact_mod_cast (fin_strictMono_ends hx_mono j₁).right
  have hle2 : (x ⟨0, by omega⟩ : ℚ) ≤ (x j₂ : ℚ) := by
    exact_mod_cast (fin_strictMono_ends hx_mono j₂).left
  have hq_eq : (x ⟨0, by omega⟩ : ℚ) + (x ⟨e - 1, by omega⟩ : ℚ) = ((m + 2 : ℕ) : ℚ) := by
    linarith
  exact_mod_cast hq_eq

/-! ### Binary Krawtchouk Difference Equation and Pair-Sum Identities -/

section DifferenceAndPairSums

private lemma binary_krawtchouk_diff_eq {m y e : ℕ} (hy1 : 1 ≤ y) (hym : y + 1 ≤ m) (hem : e ≤ m) :
    ((m - y : ℕ) : ℚ) * (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((y + 1 : ℕ) : ℚ) +
      (y : ℚ) * (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((y - 1 : ℕ) : ℚ) =
      ((m : ℚ) - 2 * (e : ℚ)) * (Polynomial.krawtchoukPoly ℚ 2 m e).eval (y : ℚ) := by
  let G : ℕ → Polynomial ℚ := fun w => (1 + Polynomial.X) ^ (m - w) * (1 - Polynomial.X) ^ w
  have hG_coeff : ∀ w ≤ m,
      (G w).coeff e = (Polynomial.krawtchoukPoly ℚ 2 m e).eval (w : ℚ) := by
    intro w hw
    have hgf := Polynomial.krawtchoukPoly_genfun (2 : ℚ) hw
    have h2sub1 : (2 : ℚ) - 1 = 1 := by norm_num
    have hG_eq : G w = ∑ k ∈ range (m + 1),
        Polynomial.C ((Polynomial.krawtchoukPoly ℚ 2 m k).eval (w : ℚ)) * Polynomial.X ^ k := by
      rw [hgf]
      simp only [G, h2sub1, map_one, one_mul]
    rw [hG_eq, Polynomial.finsetSum_coeff, Finset.sum_eq_single e]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro k _ hne
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne, ite_false, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hem)) h
  have hdiff_poly :
      Polynomial.C ((m - y : ℕ) : ℚ) * G (y + 1) + Polynomial.C (y : ℚ) * G (y - 1) =
        Polynomial.C (m : ℚ) * G y - 2 * Polynomial.X * Polynomial.derivative (G y) := by
    have hder : Polynomial.derivative (G y) =
        Polynomial.C ((m - y : ℕ) : ℚ) * (1 + Polynomial.X) ^ (m - y - 1) * (1 - Polynomial.X) ^ y -
        Polynomial.C (y : ℚ) * (1 + Polynomial.X) ^ (m - y) * (1 - Polynomial.X) ^ (y - 1) := by
      unfold G
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
      have hd1 : Polynomial.derivative (1 + Polynomial.X : Polynomial ℚ) = 1 := by simp
      have hd2 : Polynomial.derivative (1 - Polynomial.X : Polynomial ℚ) = -1 := by simp
      rw [hd1, hd2]
      simp only [Polynomial.C_eq_natCast]
      ring
    rw [hder]
    unfold G
    have hsub1 : m - (y + 1) = m - y - 1 := by omega
    have hsub2 : m - y - 1 + 2 = m - (y - 1) := by omega
    have hsub3 : y - 1 + 2 = y + 1 := by omega
    have hpA1 : (1 + Polynomial.X : Polynomial ℚ) ^ (m - y) =
        (1 + Polynomial.X) ^ (m - y - 1) * (1 + Polynomial.X) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpA2 : (1 + Polynomial.X : Polynomial ℚ) ^ (m - (y - 1)) =
        (1 + Polynomial.X) ^ (m - y - 1) * (1 + Polynomial.X) ^ 2 := by
      rw [← pow_add, hsub2]
    have hpB1 : (1 - Polynomial.X : Polynomial ℚ) ^ y =
        (1 - Polynomial.X) ^ (y - 1) * (1 - Polynomial.X) := by
      rw [← pow_succ, Nat.sub_add_cancel hy1]
    have hpB2 : (1 - Polynomial.X : Polynomial ℚ) ^ (y + 1) =
        (1 - Polynomial.X) ^ (y - 1) * (1 - Polynomial.X) ^ 2 := by
      rw [← pow_add, hsub3]
    have hcast_m : Polynomial.C (m : ℚ) =
        Polynomial.C ((m - y : ℕ) : ℚ) + Polynomial.C (y : ℚ) := by
      rw [← map_add, Nat.cast_sub (by omega)]
      congr 1
      ring
    rw [hsub1, hpA1, hpA2, hpB1, hpB2, hcast_m]
    ring
  have hc := congr_arg (fun P : Polynomial ℚ => P.coeff e) hdiff_poly
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    hG_coeff (y + 1) hym, hG_coeff (y - 1) (by omega), hG_coeff y (by omega)] at hc
  have hXder : (2 * Polynomial.X * Polynomial.derivative (G y)).coeff e =
      2 * (e : ℚ) * (G y).coeff e := by
    have hC2 : (2 : Polynomial ℚ) = Polynomial.C 2 := rfl
    rw [mul_assoc, hC2, Polynomial.coeff_C_mul]
    cases e with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  rw [hXder, hG_coeff y (by omega)] at hc
  linarith

private lemma sum_fin_lt_succ (k : ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin (k + 1), ∑ j ∈ univ.filter (fun j : Fin (k + 1) => i.val < j.val),
      f (j.val - i.val) =
    (∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val), f (j.val - i.val)) +
    ∑ t ∈ range k, f (t + 1) := by
  have hsplit : ∑ i : Fin (k + 1), ∑ j ∈ univ.filter (fun j : Fin (k + 1) => i.val < j.val),
      f (j.val - i.val) =
      (∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val), f (j.val - i.val)) +
      ∑ i : Fin k, f (k - i.val) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j ∈ univ.filter (fun j : Fin (k + 1) => (Fin.last k).val < j.val),
        f (j.val - (Fin.last k).val) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have h1 := (Finset.mem_filter.mp hj).right
      have h2 := j.isLt
      simp only [Fin.val_last] at h1
      omega
    rw [hlast, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc]
    have hfilt : (univ.filter fun j : Fin (k + 1) => i.val < j.val) =
        insert (Fin.last k)
          ((univ.filter fun j : Fin k => i.val < j.val).image Fin.castSucc) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
      constructor
      · intro hij
        have hjlt := j.isLt
        by_cases hj : j.val = k
        · exact Or.inl (Fin.ext hj)
        · exact Or.inr ⟨⟨j.val, by omega⟩, hij, Fin.ext rfl⟩
      · rintro (rfl | ⟨j', hj', rfl⟩)
        · exact i.isLt
        · exact hj'
    have hnotmem : Fin.last k ∉
        (univ.filter fun j : Fin k => i.val < j.val).image Fin.castSucc := by
      intro hm
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hm
      have hval := congr_arg Fin.val hj'
      dsimp at hval
      omega
    rw [hfilt, Finset.sum_insert hnotmem,
      Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective k h), add_comm]
    rfl
  rw [hsplit]
  congr 1
  refine Finset.sum_bij (fun i _ => k - 1 - i.val) ?_ ?_ ?_ ?_
  · intro i _
    have hi := i.isLt
    exact Finset.mem_range.mpr (by omega)
  · intro a _ b _ h
    have ha := a.isLt
    have hb := b.isLt
    ext
    omega
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    refine ⟨⟨k - 1 - t, by omega⟩, mem_univ _, ?_⟩
    dsimp only
    omega
  · intro i _
    have hi := i.isLt
    congr 1
    omega

private lemma binary_pair_sum_d2 (k : ℕ) :
    12 * ∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val),
      (j.val - i.val) ^ 2 = k ^ 2 * (k ^ 2 - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsq_sum : ∀ r : ℕ, 6 * ∑ i ∈ range r, (i + 1) ^ 2 = r * (r + 1) * (2 * r + 1) := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, mul_add, ihr]
        ring
    rw [sum_fin_lt_succ k (fun d => d ^ 2), mul_add, ih]
    have h6 := hsq_sum k
    cases k with
    | zero => simp
    | succ r =>
      have h1 : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow 2 (r + 1) (Nat.succ_pos r)
      have h2 : 1 ≤ (r + 2) ^ 2 := Nat.one_le_pow 2 (r + 2) (Nat.succ_pos (r + 1))
      zify [h1, h2] at h6 ⊢
      calc ((r : ℤ) + 1) ^ 2 * (((r : ℤ) + 1) ^ 2 - 1) +
              12 * ∑ x ∈ range (r + 1), ((x : ℤ) + 1) ^ 2
          = ((r : ℤ) + 1) ^ 2 * (((r : ℤ) + 1) ^ 2 - 1) +
              2 * (6 * ∑ x ∈ range (r + 1), ((x : ℤ) + 1) ^ 2) := by ring
        _ = ((r : ℤ) + 1) ^ 2 * (((r : ℤ) + 1) ^ 2 - 1) +
              2 * (((r : ℤ) + 1) * ((r : ℤ) + 1 + 1) * (2 * ((r : ℤ) + 1) + 1)) := by rw [h6]
        _ = ((r : ℤ) + 1 + 1) ^ 2 * (((r : ℤ) + 1 + 1) ^ 2 - 1) := by ring

private lemma binary_pair_sum_gap3_lb (k : ℕ) (hk : 1 ≤ k) :
    12 * ∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val),
      (if j.val - i.val = 1 then 9 else (4 * (j.val - i.val) - 2) ^ 2) +
      (k - 1) * (16 * k ^ 2 + 8 * k) =
    (k - 1) * (16 * k ^ 3 + 60) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ r =>
      have hih := ih (by omega)
      have htail : 3 * ∑ t ∈ range (r + 1),
          (if t + 1 = 1 then 9 else (4 * (t + 1) - 2) ^ 2) =
          16 * (r + 1) ^ 3 - 4 * (r + 1) + 15 := by
        have hgen : ∀ s : ℕ, 3 * ∑ t ∈ range (s + 1),
            (if t + 1 = 1 then 9 else (4 * (t + 1) - 2) ^ 2) =
            16 * (s + 1) ^ 3 - 4 * (s + 1) + 15 := by
          intro s
          induction s with
          | zero => decide
          | succ s ihs =>
            rw [Finset.sum_range_succ, mul_add, ihs]
            have hne : ¬ s + 1 + 1 = 1 := by omega
            simp only [hne, ite_false]
            have hsub : 4 * (s + 1 + 1) - 2 = 4 * s + 6 := by omega
            rw [hsub]
            have hle1 : 4 * (s + 1) ≤ 16 * (s + 1) ^ 3 := by
              have hpow : s + 1 ≤ (s + 1) ^ 3 := Nat.le_self_pow (by decide) _
              omega
            have hle2 : 4 * (s + 2) ≤ 16 * (s + 2) ^ 3 := by
              have hpow : s + 2 ≤ (s + 2) ^ 3 := Nat.le_self_pow (by decide) _
              omega
            zify [hle1, hle2]
            ring
        exact hgen r
      rw [sum_fin_lt_succ (r + 1) (fun d => if d = 1 then 9 else (4 * d - 2) ^ 2), mul_add]
      have h1 : 12 * ∑ t ∈ range (r + 1),
          (if t + 1 = 1 then 9 else (4 * (t + 1) - 2) ^ 2) =
          4 * (16 * (r + 1) ^ 3 - 4 * (r + 1) + 15) := by omega
      rw [h1]
      simp only [Nat.add_sub_cancel] at hih ⊢
      have hler : 4 * (r + 1) ≤ 16 * (r + 1) ^ 3 := by
        have hpow : r + 1 ≤ (r + 1) ^ 3 := Nat.le_self_pow (by decide) _
        omega
      zify [hler] at hih ⊢
      rw [eq_sub_of_add_eq hih]
      ring

private lemma binary_roots_var_pair_sum {m e : ℕ} (he : 2 ≤ e) (hm : 2 * e + 1 ≤ m)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 (m + 1) e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
      (x j - x i) ^ 2 = e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) := by
  have hvar := (lloyd_roots_vieta_and_var (by omega : 1 ≤ 2) (by omega) (by omega) hsplit).right
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  have he0 : (e : ℚ) ≠ 0 := by positivity
  have hsum_mu : (e : ℚ) * μ = ∑ i : Fin e, (x i : ℚ) := mul_div_cancel₀ _ he0
  -- Rewrite `2e * ∑ (x_i - μ)^2` as the ordered pair sum `2 * ∑_{i < j} (x_j - x_i)^2`.
  have hlagrange :
      2 * (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        ∑ i : Fin e, ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
    have hL : ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        (∑ i : Fin e, (x i : ℚ) ^ 2) - (e : ℚ) * μ ^ 2 := by
      have h1 : ∀ i : Fin e, ((x i : ℚ) - μ) ^ 2 = (x i : ℚ) ^ 2 - 2 * μ * (x i : ℚ) + μ ^ 2 :=
        fun i => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hsum_mu]
      ring
    have hR : ∑ i : Fin e, ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        2 * (e : ℚ) * (∑ i : Fin e, (x i : ℚ) ^ 2) - 2 * (∑ i : Fin e, (x i : ℚ)) ^ 2 := by
      have h1 : ∀ i j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
          (x j : ℚ) ^ 2 - 2 * (x j : ℚ) * (x i : ℚ) + (x i : ℚ) ^ 2 := fun i j => by ring
      simp_rw [h1]
      have hinner : ∀ i : Fin e,
          ∑ j : Fin e, ((x j : ℚ) ^ 2 - 2 * (x j : ℚ) * (x i : ℚ) + (x i : ℚ) ^ 2) =
          (∑ j : Fin e, (x j : ℚ) ^ 2) - 2 * (x i : ℚ) * (∑ j : Fin e, (x j : ℚ)) +
            (e : ℚ) * (x i : ℚ) ^ 2 := by
        intro i
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hL, hR, ← hsum_mu]
    ring
  have hpair_symm :
      ∑ i : Fin e, ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        2 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
          ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
    have hsplit_j : ∀ i : Fin e,
        ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        (∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val), ((x j : ℚ) - (x i : ℚ)) ^ 2) +
        (∑ j ∈ univ.filter (fun j : Fin e => j.val < i.val), ((x j : ℚ) - (x i : ℚ)) ^ 2) := by
      intro i
      rw [← Finset.sum_union]
      · symm
        refine Finset.sum_subset (subset_univ _) fun j _ hnot => ?_
        simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hnot
        have hij : j = i := Fin.ext (by omega)
        simp [hij]
      · rw [Finset.disjoint_left]
        intro j h1 h2
        have a := (Finset.mem_filter.mp h1).right
        have b := (Finset.mem_filter.mp h2).right
        omega
    simp_rw [hsplit_j, Finset.sum_add_distrib]
    have hflip : ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => j.val < i.val),
        ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
          ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hflip]
    ring
  have hcast_L : ((12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
      (x j - x i) ^ 2 : ℕ) : ℚ) =
      12 * (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
    have hsq : ∀ i : Fin e, ∀ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
        ((x j - x i : ℕ) : ℚ) ^ 2 = ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
      intro i j hj
      have hlt : i < j := (Finset.mem_filter.mp hj).right
      rw [Nat.cast_sub (hx_mono.monotone hlt.le)]
    push_cast
    have hsum_eq : ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
        ((x j - x i : ℕ) : ℚ) ^ 2 =
        ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
          ((x j : ℚ) - (x i : ℚ)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hsq i j hj
    rw [hsum_eq]
    linarith only [hlagrange, hpair_symm]
  have hcast_R : ((e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) : ℕ) : ℚ) =
      12 * (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
    have h1 : 1 ≤ e := by omega
    have h2 : 2 * e ≤ 3 * (m + 1) := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have hv4 : 48 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        (e : ℚ) * ((e : ℚ) - 1) * (12 * ((m : ℚ) + 1 - (e : ℚ)) + 4 * ((e : ℚ) + 1)) := by
      cast_linarith [hvar]
    symm
    calc 12 * (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2
        = (e : ℚ) / 4 * (48 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2) := by ring
      _ = (e : ℚ) / 4 * ((e : ℚ) * ((e : ℚ) - 1) *
            (12 * ((m : ℚ) + 1 - (e : ℚ)) + 4 * ((e : ℚ) + 1))) := by rw [hv4]
      _ = (e : ℚ) ^ 2 * ((e : ℚ) - 1) * (3 * ((m : ℚ) + 1) - 2 * (e : ℚ) + 1) := by ring
  exact_mod_cast (hcast_L.trans hcast_R.symm)

end DifferenceAndPairSums

/-! ### Binary Krawtchouk Root-Gap Theorems and Length Lower Bound `6e + 5 ≤ n` -/

section RootGapBounds

/-- A binary Krawtchouk polynomial `K_e(y; m, 2)` with `e ≤ m` cannot have two consecutive
integer roots `a` and `a + 1`. -/
private lemma binary_krawtchouk_no_gap1 {m e : ℕ} (hem : e ≤ m) :
    ∀ a : ℕ, a + 1 ≤ m →
      (Polynomial.krawtchoukPoly ℚ 2 m e).eval (a : ℚ) = 0 →
      (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 1 : ℕ) : ℚ) = 0 → False := by
  have hKe_zero_ne : (Polynomial.krawtchoukPoly ℚ 2 m e).eval 0 ≠ 0 := by
    rw [Polynomial.eval_krawtchoukPoly_zero]
    have hpos : 0 < m.choose e := Nat.choose_pos hem
    positivity
  intro a
  induction a with
  | zero =>
    intro _ h0 _
    rw [Nat.cast_zero] at h0
    exact hKe_zero_ne h0
  | succ a ih =>
    intro ham h1 h2
    have hde := binary_krawtchouk_diff_eq (m := m) (y := a + 1) (e := e) (by omega) ham hem
    rw [h1, h2, mul_zero, zero_add, mul_zero] at hde
    have ha1_ne : ((a + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h0 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval (a : ℚ) = 0 := by
      simpa using (mul_eq_zero.mp hde).resolve_left ha1_ne
    exact ih (by omega) h0 h1

/-- For `2e < m`, a binary Krawtchouk polynomial `K_e(y; m, 2)` cannot have two integer roots at
distance `2`. -/
private lemma binary_krawtchouk_no_gap2 {m e a : ℕ} (hm : 2 * e < m) (ham : a + 2 ≤ m)
    (h0 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval (a : ℚ) = 0)
    (h2 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 2 : ℕ) : ℚ) = 0) : False := by
  have hde := binary_krawtchouk_diff_eq (m := m) (y := a + 1) (e := e)
    (by omega) (by omega) (by omega)
  have ha2 : a + 1 + 1 = a + 2 := by omega
  have ha0 : a + 1 - 1 = a := by omega
  rw [ha2, ha0, h0, h2, mul_zero, mul_zero, add_zero] at hde
  have hm2e : ((m : ℚ) - 2 * (e : ℚ)) ≠ 0 :=
    ne_of_gt (by cast_linarith [hm])
  have h1 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 1 : ℕ) : ℚ) = 0 :=
    (mul_eq_zero.mp hde.symm).resolve_left hm2e
  exact binary_krawtchouk_no_gap1 (by omega) a (by omega) h0 h1

/-- Any pair of roots `(a, a + 3)` of `K_e(y; m, 2)` at gap `3` satisfies the quadratic equation
`(m - (a + 1)) * (a + 2) = (m - 2e)^2`. -/
private lemma binary_krawtchouk_gap3_quad {m e a : ℕ} (hm : 2 * e < m) (ham : a + 3 ≤ m)
    (h0 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval (a : ℚ) = 0)
    (h3 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 3 : ℕ) : ℚ) = 0) :
    (m - (a + 1)) * (a + 2) = (m - 2 * e) ^ 2 := by
  have hd1 := binary_krawtchouk_diff_eq (m := m) (y := a + 1) (e := e)
    (by omega) (by omega) (by omega)
  have hd2 := binary_krawtchouk_diff_eq (m := m) (y := a + 2) (e := e)
    (by omega) (by omega) (by omega)
  have ha0 : a + 1 - 1 = a := by omega
  have ha2 : a + 1 + 1 = a + 2 := by omega
  have ha3 : a + 2 + 1 = a + 3 := by omega
  have ha1 : a + 2 - 1 = a + 1 := by omega
  rw [ha0, ha2, h0, mul_zero, add_zero] at hd1
  rw [ha3, ha1, h3, mul_zero, zero_add] at hd2
  have hne1 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 1 : ℕ) : ℚ) ≠ 0 :=
    fun h => binary_krawtchouk_no_gap1 (by omega) a (by omega) h0 h
  have hne2 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 2 : ℕ) : ℚ) ≠ 0 :=
    fun h => binary_krawtchouk_no_gap1 (by omega) (a + 2) ham h h3
  have hprod_eq :
      (((m - (a + 1) : ℕ) : ℚ) * ((a + 2 : ℕ) : ℚ)) *
        ((Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 1 : ℕ) : ℚ) *
          (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 2 : ℕ) : ℚ)) =
      (((m : ℚ) - 2 * (e : ℚ)) ^ 2) *
        ((Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 1 : ℕ) : ℚ) *
          (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 2 : ℕ) : ℚ)) := by
    have hm12 := congr_arg₂ (· * ·) hd1 hd2
    linarith [hm12]
  have hq_eq : ((m - (a + 1) : ℕ) : ℚ) * ((a + 2 : ℕ) : ℚ) = ((m : ℚ) - 2 * (e : ℚ)) ^ 2 :=
    mul_right_cancel₀ (mul_ne_zero hne1 hne2) hprod_eq
  have h2em : 2 * e ≤ m := by omega
  have hcast : (((m - (a + 1)) * (a + 2) : ℕ) : ℚ) = (((m - 2 * e) ^ 2 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h2em, Nat.cast_mul, Nat.cast_ofNat]
    exact hq_eq
  exact_mod_cast hcast

/-- At most `2` consecutive gaps among the binary Lloyd roots can equal `3`, because any gap of `3`
is pinned to a root of the quadratic `(m - (a + 1)) * (a + 2) = (m - 2e)^2`. -/
private lemma binary_krawtchouk_gap3_card_le_two {m e : ℕ} (he : 4 ≤ e) (hm : 2 * e + 1 ≤ m)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hy_ge1 : ∀ i : Fin e, 1 ≤ x i - 1) (hy_le : ∀ i : Fin e, x i - 1 ≤ m - 1)
    (hKe_root : ∀ i : Fin e, (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((x i - 1 : ℕ) : ℚ) = 0) :
    (univ.filter fun k : Fin (e - 1) =>
      x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 3).card ≤ 2 := by
  let B3 : Finset (Fin (e - 1)) :=
    univ.filter fun k => x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 3
  change B3.card ≤ 2
  by_contra hgt
  have h3 : 3 ≤ B3.card := by omega
  obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by omega : 0 < B3.card)
  have h2c : 2 ≤ (B3.erase k₁).card := by
    rw [Finset.card_erase_of_mem hk₁]
    omega
  obtain ⟨k₂, hk₂'⟩ := Finset.card_pos.mp (by omega : 0 < (B3.erase k₁).card)
  rcases Finset.mem_erase.mp hk₂' with ⟨h21, hk₂⟩
  have h1c : 1 ≤ ((B3.erase k₁).erase k₂).card := by
    rw [Finset.card_erase_of_mem hk₂']
    omega
  obtain ⟨k₃, hk₃'⟩ := Finset.card_pos.mp (by omega : 0 < ((B3.erase k₁).erase k₂).card)
  rcases Finset.mem_erase.mp hk₃' with ⟨h32, hk₃''⟩
  rcases Finset.mem_erase.mp hk₃'' with ⟨h31, hk₃⟩
  have hq_k : ∀ k ∈ B3,
      (m - (x ⟨k.val, by omega⟩ - 1 + 1)) * (x ⟨k.val, by omega⟩ - 1 + 2) = (m - 2 * e) ^ 2 := by
    intro k hk
    have heq3 := (Finset.mem_filter.mp hk).right
    have ha3 : x ⟨k.val + 1, by omega⟩ - 1 = (x ⟨k.val, by omega⟩ - 1) + 3 := by
      have hge := hy_ge1 ⟨k.val, by omega⟩
      omega
    have hy1 := hy_le ⟨k.val + 1, by omega⟩
    exact binary_krawtchouk_gap3_quad (by omega) (by omega)
      (hKe_root ⟨k.val, by omega⟩) (ha3 ▸ hKe_root ⟨k.val + 1, by omega⟩)
  have hsum_pair : ∀ {u v : ℕ}, u ≠ v → u + 1 ≤ m → v + 1 ≤ m →
      (m - (u + 1)) * (u + 2) = (m - (v + 1)) * (v + 2) → u + v + 3 = m := by
    intro u v huv hum hvm heq
    zify [hum, hvm] at heq ⊢
    have hfac : ((u : ℤ) - (v : ℤ)) * ((m : ℤ) - (u : ℤ) - (v : ℤ) - 3) = 0 := by linarith
    have hne : (u : ℤ) - (v : ℤ) ≠ 0 := by
      intro h
      apply huv
      omega
    linarith [(mul_eq_zero.mp hfac).resolve_left hne]
  have ha_ne : ∀ {u v : Fin (e - 1)}, u ≠ v →
      x ⟨u.val, by omega⟩ - 1 ≠ x ⟨v.val, by omega⟩ - 1 := by
    intro u v huv h
    have hxe : x ⟨u.val, by omega⟩ = x ⟨v.val, by omega⟩ := by
      have h1 := hy_ge1 ⟨u.val, by omega⟩
      have h2 := hy_ge1 ⟨v.val, by omega⟩
      omega
    exact huv (Fin.ext (congr_arg (Fin.val (n := e)) (hx_mono.injective hxe)))
  have hyk1 := hy_le ⟨k₁.val, by omega⟩
  have hyk2 := hy_le ⟨k₂.val, by omega⟩
  have hyk3 := hy_le ⟨k₃.val, by omega⟩
  have hs12 := hsum_pair (ha_ne h21.symm) (by omega) (by omega)
    ((hq_k k₁ hk₁).trans (hq_k k₂ hk₂).symm)
  have hs13 := hsum_pair (ha_ne h31.symm) (by omega) (by omega)
    ((hq_k k₁ hk₁).trans (hq_k k₃ hk₃).symm)
  exact ha_ne h32.symm (by omega)

/-- Telescoping sum of consecutive differences along a strictly increasing sequence
`x : Fin e → ℕ`. -/
private lemma sum_consec_diffs_eq {e : ℕ} {x : Fin e → ℕ} (hx_mono : StrictMono x)
    {i j : Fin e} (hij : i.val < j.val) :
    ∑ k ∈ (univ.filter fun k : Fin (e - 1) => i.val ≤ k.val ∧ k.val < j.val),
      (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) = x j - x i := by
  have hilt := i.isLt
  have hjlt := j.isLt
  have hgen : ∀ (d : ℕ) (hd : i.val + d < e),
      ∑ k ∈ (univ.filter fun k : Fin (e - 1) => i.val ≤ k.val ∧ k.val < i.val + d),
        (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) =
      x ⟨i.val + d, hd⟩ - x i := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hempty : (univ.filter fun k : Fin (e - 1) =>
          i.val ≤ k.val ∧ k.val < i.val + 0) = ∅ := by
        ext k
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        omega
      rw [hempty, Finset.sum_empty]
      have hi_eq : (⟨i.val + 0, hd⟩ : Fin e) = i := Fin.ext (show i.val + 0 = i.val by omega)
      rw [hi_eq, Nat.sub_self]
    | succ d ih =>
      intro hlt_e
      let s1 : Finset (Fin (e - 1)) := univ.filter fun k => i.val ≤ k.val ∧ k.val < i.val + d
      let s2 : Finset (Fin (e - 1)) :=
        univ.filter fun k => i.val ≤ k.val ∧ k.val < i.val + (d + 1)
      have hs_ins : s2 = insert ⟨i.val + d, by omega⟩ s1 := by
        ext k
        have hklt := k.isLt
        simp only [s1, s2, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      have hnotm : (⟨i.val + d, by omega⟩ : Fin (e - 1)) ∉ s1 := by
        simp only [s1, mem_filter, mem_univ, true_and, not_and, not_lt]
        omega
      change ∑ k ∈ s2, (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) = _
      rw [hs_ins, Finset.sum_insert hnotm, ih (by omega)]
      have hm1 : x i ≤ x ⟨i.val + d, by omega⟩ :=
        hx_mono.monotone (show i ≤ (⟨i.val + d, by omega⟩ : Fin e) by
          change i.val ≤ i.val + d
          omega)
      have hm2 : x ⟨i.val + d, by omega⟩ ≤ x ⟨i.val + (d + 1), by omega⟩ :=
        hx_mono.monotone (show (⟨i.val + d, by omega⟩ : Fin e) ≤ ⟨i.val + (d + 1), by omega⟩ by
          change i.val + d ≤ i.val + (d + 1)
          omega)
      have hidx : (⟨i.val + d + 1, by omega⟩ : Fin e) = ⟨i.val + (d + 1), by omega⟩ :=
        Fin.ext (show i.val + d + 1 = i.val + (d + 1) by omega)
      dsimp only
      rw [hidx]
      omega
  have hd_eq : i.val + (j.val - i.val) = j.val := by omega
  have h := hgen (j.val - i.val) (by omega)
  have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin e) = j := Fin.ext hd_eq
  have hseg_eq : (univ.filter fun k : Fin (e - 1) => i.val ≤ k.val ∧ k.val < j.val) =
      univ.filter fun k : Fin (e - 1) => i.val ≤ k.val ∧ k.val < i.val + (j.val - i.val) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, hd_eq]
  rw [hseg_eq, h, hj_eq]

/-- For every split binary Lloyd polynomial `lloydPoly 2 n e` with `e ≥ 4` and `n ≥ 2e + 2`,
root-gap spacing forces `6e + 5 ≤ n`. -/
lemma binary_roots_gaps_and_n_ge {n e : ℕ} (he : 4 ≤ e) (hn : 2 * e + 2 ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    6 * e + 5 ≤ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_ge : 2 * e + 1 ≤ m := by omega
  have hx_root : ∀ i : Fin e, (lloydPoly 2 (m + 1) e).eval (x i : ℚ) = 0 := fun i => by
    have hev := congr_arg (Polynomial.eval (x i : ℚ)) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Finset.prod_eq_zero (mem_univ i) (by simp), mul_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left
      (mul_ne_zero (pow_ne_zero e (by norm_num)) (by positivity))
  have hx_pos : ∀ i : Fin e, 1 ≤ x i := fun i => by
    by_contra hlt
    have h0 : x i = 0 := by omega
    have hr := hx_root i
    rw [h0, Nat.cast_zero, lloydPoly_eval_zero, Finset.sum_range_succ'] at hr
    have hnn : (0 : ℚ) ≤ ∑ j ∈ range e, ((m + 1).choose (j + 1) : ℚ) * ((2 : ℚ) - 1) ^ (j + 1) :=
      Finset.sum_nonneg fun j _ => by positivity
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_ofNat, pow_zero, mul_one] at hr
    linarith
  -- Shift the roots by `1` to obtain roots `x i - 1 ∈ {1, …, m - 1}` of `K_e(y; m, 2)`.
  have hKe_root : ∀ i : Fin e,
      (Polynomial.krawtchoukPoly ℚ 2 m e).eval (((x i - 1 : ℕ) : ℚ)) = 0 := fun i => by
    have h0 := hx_root i
    rw [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Nat.cast_ofNat] at h0
    rwa [Nat.cast_sub (hx_pos i), Nat.cast_one]
  have hy_ge1 : ∀ i : Fin e, 1 ≤ x i - 1 := fun i => by
    by_contra hlt
    have hr := hKe_root i
    have hx0 : x i - 1 = 0 := by omega
    rw [hx0, Nat.cast_zero, Polynomial.eval_krawtchoukPoly_zero] at hr
    have hpos : 0 < m.choose e := Nat.choose_pos (by omega)
    exact (by positivity : ((m.choose e : ℚ) * ((2 : ℚ) - 1) ^ e) ≠ 0) hr
  have hy_le : ∀ i : Fin e, x i - 1 ≤ m - 1 := fun i => by
    have hsym := binary_lloyd_roots_symm (by omega) (by omega) hx_mono hsplit
    have h0 := hy_ge1 ⟨0, by omega⟩
    have hi_le := (fin_strictMono_ends hx_mono i).right
    omega
  -- Every consecutive root gap is at least `3`.
  have hgap_ge3 : ∀ k : Fin (e - 1),
      3 ≤ x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ := fun k => by
    let i1 : Fin e := ⟨k.val, by omega⟩
    let i2 : Fin e := ⟨k.val + 1, by omega⟩
    have hlt : x i1 < x i2 := hx_mono (show i1 < i2 from Nat.lt_succ_self k.val)
    have h1 := hy_ge1 i1
    have h2 := hy_le i2
    change 3 ≤ x i2 - x i1
    by_contra hsmall
    rcases (by omega : x i2 - x i1 = 1 ∨ x i2 - x i1 = 2) with hg1 | hg2
    · exact binary_krawtchouk_no_gap1 (by omega) (x i1 - 1) (by omega)
        (hKe_root i1) ((show x i2 - 1 = (x i1 - 1) + 1 by omega) ▸ hKe_root i2)
    · exact binary_krawtchouk_no_gap2 (by omega) (by omega)
        (hKe_root i1) ((show x i2 - 1 = (x i1 - 1) + 2 by omega) ▸ hKe_root i2)
  have he_var_nat := binary_roots_var_pair_sum (by omega) hm_ge hx_mono hsplit
  by_cases hn_big : 4 * e + 3 ≤ m + 1
  · -- Regime `n ≥ 4e + 3`: AM-GM forbids gap `3`, so every gap is `≥ 4`, forcing `n ≥ 6e + 5`.
    have hgap4 : ∀ k : Fin (e - 1),
        4 ≤ x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ := fun k => by
      have hg3 := hgap_ge3 k
      by_contra hlt
      let a := x ⟨k.val, by omega⟩ - 1
      have h1 := hy_ge1 ⟨k.val, by omega⟩
      have h2 := hy_le ⟨k.val + 1, by omega⟩
      have hq3 := binary_krawtchouk_gap3_quad (by omega) (by omega)
        (hKe_root ⟨k.val, by omega⟩)
        ((show x ⟨k.val + 1, by omega⟩ - 1 = a + 3 by omega) ▸ hKe_root ⟨k.val + 1, by omega⟩)
      have ham : 4 * (m - (a + 1)) * (a + 2) ≤ (m + 1) ^ 2 := by
        zify [show a + 1 ≤ m by omega]
        have hsq := sq_nonneg ((m : ℤ) - ((a : ℤ) + 1) - ((a : ℤ) + 2))
        have hid : ((m : ℤ) + 1) ^ 2 - 4 * ((m : ℤ) - ((a : ℤ) + 1)) * ((a : ℤ) + 2) =
            ((m : ℤ) - ((a : ℤ) + 1) - ((a : ℤ) + 2)) ^ 2 := by
          ring
        linarith only [hsq, hid]
      have hsq_le : (2 * (m - 2 * e)) ^ 2 ≤ (m + 1) ^ 2 := by
        rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide, ← hq3, ← mul_assoc]
        exact ham
      have hlin := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq_le
      omega
    have hdiff_ge4 : ∀ i j : Fin e, i.val < j.val → 4 * (j.val - i.val) ≤ x j - x i := by
      intro i j hij
      have htel := sum_consec_diffs_eq hx_mono hij
      have hcard := Fin.card_filter_val_Ico (n := e - 1) (a := i.val) (b := j.val) (by omega)
      have hsum4 : 4 * (j.val - i.val) ≤
          ∑ k ∈ (univ.filter fun k : Fin (e - 1) => i.val ≤ k.val ∧ k.val < j.val),
            (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) := by
        calc 4 * (j.val - i.val)
            = ∑ _k ∈ (univ.filter fun k : Fin (e - 1) => i.val ≤ k.val ∧ k.val < j.val), 4 := by
              rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun k _ => hgap4 k
      omega
    have hlb_sum : 16 * (e ^ 2 * (e ^ 2 - 1)) ≤
        12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val), (x j - x i) ^ 2 := by
      rw [← binary_pair_sum_d2 e, mul_left_comm 16 12, Finset.mul_sum]
      refine Nat.mul_le_mul_left 12 (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hsq := Nat.pow_le_pow_left (hdiff_ge4 i j (Finset.mem_filter.mp hj).right) 2
      have hmul : (4 * (j.val - i.val)) ^ 2 = 16 * (j.val - i.val) ^ 2 := by ring
      exact hmul ▸ hsq
    rw [he_var_nat] at hlb_sum
    have h2 : 1 ≤ e ^ 2 := Nat.one_le_pow 2 e (by omega)
    zify [show 1 ≤ e by omega, h2, show 2 * e ≤ 3 * (m + 1) by omega] at hlb_sum he
    have he_pos : (0 : ℤ) < (e : ℤ) ^ 2 * ((e : ℤ) - 1) :=
      mul_pos (pow_pos (by linarith only [he]) 2) (by linarith only [he])
    have hfac : (e : ℤ) ^ 2 * ((e : ℤ) - 1) * (16 * ((e : ℤ) + 1)) ≤
        (e : ℤ) ^ 2 * ((e : ℤ) - 1) * (3 * ((m : ℤ) + 1) - 2 * (e : ℤ) + 1) := by
      have hid : 16 * ((e : ℤ) ^ 2 * ((e : ℤ) ^ 2 - 1)) =
          (e : ℤ) ^ 2 * ((e : ℤ) - 1) * (16 * ((e : ℤ) + 1)) := by
        ring
      rwa [hid] at hlb_sum
    have hle := le_of_mul_le_mul_left hfac he_pos
    omega
  · -- Regime `n ≤ 4e + 2`: at most `2` gaps equal `3`, violating the pair-sum variance identity.
    exfalso
    let B3 : Finset (Fin (e - 1)) :=
      univ.filter fun k => x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 3
    have hB3_le2 : B3.card ≤ 2 :=
      binary_krawtchouk_gap3_card_le_two he hm_ge hx_mono hy_ge1 hy_le hKe_root
    have hdiff_lb : ∀ i j : Fin e, i.val < j.val →
        (if j.val - i.val = 1 then 9 else (4 * (j.val - i.val) - 2) ^ 2) ≤ (x j - x i) ^ 2 := by
      intro i j hij
      by_cases h1 : j.val - i.val = 1
      · simp only [h1, ite_true]
        have hg := hgap_ge3 ⟨i.val, by omega⟩
        have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext (show j.val = i.val + 1 by omega)
        have hg' : 3 ≤ x j - x i := by simpa only [← hj_eq] using hg
        simpa using Nat.pow_le_pow_left hg' 2
      · simp only [h1, ite_false]
        let seg : Finset (Fin (e - 1)) := univ.filter fun k => i.val ≤ k.val ∧ k.val < j.val
        have hseg_card : seg.card = j.val - i.val := Fin.card_filter_val_Ico (by omega)
        have hstep_lb : ∀ k ∈ seg,
            (if k ∈ B3 then 3 else 4) ≤ x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ := by
          intro k _
          have hg3 := hgap_ge3 k
          by_cases hk : k ∈ B3
          · simpa [hk] using hg3
          · have hne3 : x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ ≠ 3 := fun h =>
              hk (Finset.mem_filter.mpr ⟨mem_univ k, h⟩)
            simp only [hk, ite_false]
            omega
        have hsum_lb : 4 * (j.val - i.val) - 2 ≤ x j - x i := by
          have h1s := (Finset.sum_le_sum hstep_lb).trans_eq (sum_consec_diffs_eq hx_mono hij)
          have hcount : ∑ k ∈ seg, (if k ∈ B3 then 3 else 4) + (seg ∩ B3).card = 4 * seg.card := by
            have hinter : (seg ∩ B3).card = ∑ k ∈ seg, if k ∈ B3 then 1 else 0 := by
              rw [← Finset.card_filter, Finset.inter_comm]
              congr 1
              ext k
              simp only [mem_inter, mem_filter, and_comm]
            rw [hinter, ← Finset.sum_add_distrib,
              Finset.sum_congr rfl (fun k _ => by split_ifs <;> rfl :
                ∀ k ∈ seg, (if k ∈ B3 then 3 else 4) + (if k ∈ B3 then 1 else 0) = 4),
              Finset.sum_const, smul_eq_mul, mul_comm]
          have hinter_le2 : (seg ∩ B3).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans hB3_le2
          omega
        exact Nat.pow_le_pow_left hsum_lb 2
    have hlb_nat :
        12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
          (if j.val - i.val = 1 then 9 else (4 * (j.val - i.val) - 2) ^ 2) ≤
        e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) := by
      rw [← he_var_nat]
      exact Nat.mul_le_mul_left 12 (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j hj => hdiff_lb i j (Finset.mem_filter.mp hj).right)
    have hcl := binary_pair_sum_gap3_lb e (by omega)
    have hmax_var : e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) ≤
        e ^ 2 * (e - 1) * (10 * e + 7) := Nat.mul_le_mul_left _ (by omega)
    have hcontra : (e - 1) * (16 * e ^ 3 + 60) ≤
        e ^ 2 * (e - 1) * (10 * e + 7) + (e - 1) * (16 * e ^ 2 + 8 * e) := by omega
    have hdiv : 16 * e ^ 3 + 60 ≤ e ^ 2 * (10 * e + 7) + (16 * e ^ 2 + 8 * e) := by
      have hfac : (e - 1) * (16 * e ^ 3 + 60) ≤
          (e - 1) * (e ^ 2 * (10 * e + 7) + (16 * e ^ 2 + 8 * e)) := by
        calc (e - 1) * (16 * e ^ 3 + 60)
            ≤ e ^ 2 * (e - 1) * (10 * e + 7) + (e - 1) * (16 * e ^ 2 + 8 * e) := hcontra
          _ = (e - 1) * (e ^ 2 * (10 * e + 7) + (16 * e ^ 2 + 8 * e)) := by ring
      exact Nat.le_of_mul_le_mul_left hfac (by omega)
    zify at he hdiv
    set d : ℤ := (e : ℤ) - 4
    have hd : 0 ≤ d := by
      dsimp only [d]
      linarith only [he]
    have hpoly : (16 * (e : ℤ) ^ 3 + 60) -
        ((e : ℤ) ^ 2 * (10 * (e : ℤ) + 7) + (16 * (e : ℤ) ^ 2 + 8 * (e : ℤ))) =
        6 * d ^ 3 + 49 * d ^ 2 + 96 * d + 44 := by
      dsimp only [d]
      ring
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd 3
    linarith only [hdiv, hpoly, hd, hd2, hd3]

/-- Centered bound on the largest binary Lloyd root:
`(x_{e-1} - (n + 1)/2)^2 < (e - 1)(n + 1 - e)`. -/
lemma binary_root_centered_bound {n e : ℕ} (he : 2 ≤ e) (hn : 2 * e + 1 ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    ((x ⟨e - 1, by omega⟩ : ℚ) - ((n + 1 : ℕ) : ℚ) / 2) ^ 2 <
      ((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set s : ℚ := (x ⟨e - 1, by omega⟩ : ℚ) - ((m + 2 : ℕ) : ℚ) / 2
  have hs_pos : 0 < s := by
    have hsym := binary_lloyd_roots_symm (by omega) (by omega) hx_mono hsplit
    have h0e : (⟨0, by omega⟩ : Fin e) < ⟨e - 1, by omega⟩ := by
      change 0 < e - 1
      omega
    have hlt : x ⟨0, by omega⟩ < x ⟨e - 1, by omega⟩ := hx_mono h0e
    simp only [s]
    cast_linarith [hsym, hlt]
  by_contra hge
  push Not at hge
  -- Show by induction on `k ≤ e - 1` that `p(k) = monicKraw 2 m k (m/2 + s)` stays strictly
  -- positive, contradicting `p(e) = 0`.
  let p : ℕ → ℚ := fun k => (monicKraw 2 m k).eval ((m : ℚ) / 2 + s)
  have hp0 : p 0 = 1 := by simp [p, monicKraw_zero]
  have hp1 : p 1 = s := by
    simp only [p, monicKraw_one (by omega : 1 ≤ 2) m, muK, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hprec : ∀ k : ℕ, p (k + 2) =
      s * p (k + 1) - ((k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) / 4) * p k := by
    intro k
    dsimp only [p]
    rw [monicKraw_three_term (by omega : 1 ≤ 2) m k, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C]
    have hmu : muK 2 m (k + 1) = (m : ℚ) / 2 := by
      unfold muK
      ring
    have hbe : betaK 2 m (k + 1) = (k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) / 4 := by
      unfold betaK
      push_cast
      ring
    rw [hmu, hbe]
    ring
  have hind : ∀ k : ℕ, k ≤ e - 1 → 0 < p k ∧ 0 < p (k + 1) ∧ (s / 2) * p k < p (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hp0, hp1]
      exact ⟨by norm_num, hs_pos, by linarith⟩
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hcoef : (k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) ≤ s ^ 2 := by
        have hnat : (k + 1) * (m - k) ≤ (e - 1) * (m + 2 - e) := by
          zify [show k ≤ m by omega, show 1 ≤ e by omega, show e ≤ m + 2 by omega]
          have h1 : 0 ≤ ((e : ℤ) - 1) - ((k : ℤ) + 1) := by omega
          have h2 : 0 ≤ (m : ℤ) + 1 - ((e : ℤ) - 1) - ((k : ℤ) + 1) := by omega
          have hid : ((e : ℤ) - 1) * ((m : ℤ) + 2 - (e : ℤ)) -
              ((k : ℤ) + 1) * ((m : ℤ) - (k : ℤ)) =
              (((e : ℤ) - 1) - ((k : ℤ) + 1)) *
                ((m : ℤ) + 1 - ((e : ℤ) - 1) - ((k : ℤ) + 1)) := by
            ring
          exact sub_nonneg.mp (hid.symm ▸ mul_nonneg h1 h2)
        have hq_nat : ((k + 1 : ℚ)) * ((m : ℚ) - (k : ℚ)) ≤
            ((e - 1 : ℕ) : ℚ) * ((m + 2 - e : ℕ) : ℚ) := by
          have hq' : (((k + 1) * (m - k) : ℕ) : ℚ) ≤ (((e - 1) * (m + 2 - e) : ℕ) : ℚ) := by
            exact_mod_cast hnat
          push_cast [Nat.cast_sub (show k ≤ m by omega)] at hq'
          exact hq'
        exact hq_nat.trans hge
      have hpk_pos : 0 < p k := hih.left
      have hstep : (s / 2) * p (k + 1) < p (k + 2) := by
        rw [hprec k]
        have h1 : ((k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) / 4) * p k ≤ (s ^ 2 / 4) * p k :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef (by norm_num)) hpk_pos.le
        have h2 : (s ^ 2 / 4) * p k < (s / 2) * p (k + 1) := by
          have hmul := mul_lt_mul_of_pos_left hih.right.right (half_pos hs_pos)
          have hsq : (s / 2) * ((s / 2) * p k) = (s ^ 2 / 4) * p k := by ring
          rwa [hsq] at hmul
        linarith only [h1, h2]
      exact ⟨hih.right.left,
        lt_trans (mul_pos (half_pos hs_pos) hih.right.left) hstep, hstep⟩
  have hpe_pos : 0 < p e := by
    have h := (hind (e - 1) le_rfl).right.left
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hpe_zero : p e = 0 := by
    have hev := congr_arg (Polynomial.eval (x ⟨e - 1, by omega⟩ : ℚ)) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Finset.prod_eq_zero (mem_univ ⟨e - 1, by omega⟩) (by simp),
      mul_zero] at hev
    have hr : (lloydPoly 2 (m + 1) e).eval (x ⟨e - 1, by omega⟩ : ℚ) = 0 :=
      (mul_eq_zero.mp hev).resolve_left
        (mul_ne_zero (pow_ne_zero e (by norm_num)) (by positivity))
    rw [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hr
    have harg : (m : ℚ) / 2 + s = (x ⟨e - 1, by omega⟩ : ℚ) - 1 := by
      simp only [s]
      push_cast
      ring
    simp only [p, harg, monicKraw, Polynomial.eval_mul, hr, mul_zero]
  linarith

end RootGapBounds

end Cslib.Code.TietavainenGolay
