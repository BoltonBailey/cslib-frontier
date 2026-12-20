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
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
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
  -- Transport `C` to `ZMod 2` and translate a codeword `c₀` to `0`.
  have eqv : α ≃ ZMod 2 := Fintype.equivOfCardEq (by rw [hq, ZMod.card])
  obtain ⟨_, hC2_perf⟩ := isPerfectCode_equiv_alphabet eqv hC
  let C2 : Finset (Fin n → ZMod 2) := C.image (fun c i => eqv (c i))
  obtain ⟨c₀, ⟨hc₀C2, _⟩, _⟩ := hC2_perf 0
  let C0 : Finset (Fin n → ZMod 2) := C2.image (· + c₀)
  have h0_mem : (0 : Fin n → ZMod 2) ∈ C0 :=
    Finset.mem_image.mpr ⟨c₀, hc₀C2, funext fun i => CharTwo.add_self_eq_zero (c₀ i)⟩
  have hdist_tr : ∀ x y : Fin n → ZMod 2, codeWordDist x (y + c₀) = codeWordDist (x + c₀) y :=
    fun _ y => by rw [codeWordDist_zmod2_eq_weight_add, codeWordDist_zmod2_eq_weight_add,
      add_comm y c₀, ← add_assoc]
  have hC0_perf : IsPerfectCode e C0 := fun z => by
    obtain ⟨c, ⟨hcC2, hdzc⟩, huniq⟩ := hC2_perf (z + c₀)
    refine ⟨c + c₀, ⟨Finset.mem_image_of_mem _ hcC2, by rwa [hdist_tr]⟩, ?_⟩
    rintro _ ⟨hy, hzy⟩
    obtain ⟨c', hc'C2, rfl⟩ := Finset.mem_image.mp hy
    rw [huniq c' ⟨hc'C2, by rwa [← hdist_tr]⟩]
  -- Fixing an `e`-subset `E`, supports of weight-`(2e + 1)` codewords containing `E` partition
  -- `univ \ E` into `(e + 1)`-sets.
  obtain ⟨E, _, hEcard⟩ := Finset.exists_subset_card_eq
    (show e ≤ (univ : Finset (Fin n)).card by simpa using hen)
  let supp : (Fin n → ZMod 2) → Finset (Fin n) := fun c => univ.filter fun i => c i ≠ 0
  let ℋ : Finset (Fin n → ZMod 2) := C0.filter fun c => codeWordWeight c = 2 * e + 1 ∧ E ⊆ supp c
  have hpart : univ \ E = ℋ.biUnion fun c => supp c \ E := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, ℋ, mem_filter]
    refine ⟨fun hxE => ?_, fun ⟨_, _, _, hxE⟩ => hxE⟩
    let z : Fin n → ZMod 2 := fun i => if i ∈ insert x E then 1 else 0
    have hsupp_z : supp z = insert x E := by
      ext i
      simp only [supp, mem_filter, mem_univ, true_and, z]
      split_ifs with h <;> simp [h]
    have hwt_z : codeWordWeight z = e + 1 := by
      rw [show codeWordWeight z = (supp z).card from rfl, hsupp_z,
        Finset.card_insert_of_notMem hxE, hEcard]
    obtain ⟨c, ⟨hcC0, hdzc⟩, _⟩ := hC0_perf z
    have hmin := (codeWordDist_zero c).symm ▸ minDist_of_isPerfectCode hC0_perf hcC0 h0_mem
      (fun h0 => by
        rw [h0, codeWordDist_zero, hwt_z] at hdzc
        omega)
    have htri := codeWordDist_triangle c z 0
    rw [codeWordDist_zero, codeWordDist_zero, codeWordDist_comm c z] at htri
    have hwc : codeWordWeight c = 2 * e + 1 := by omega
    have hadd := codeWordWeight_add_zmod2 z c
    have hdz := codeWordDist_zmod2_eq_weight_add z c
    have hsub : insert x E ⊆ supp c := by
      have hinter_eq : (univ.filter fun i => z i ≠ 0 ∧ c i ≠ 0) = supp z :=
        Finset.eq_of_subset_of_card_le
          (fun _ hi => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
          (by
            change codeWordWeight z ≤ _
            omega)
      intro i hi
      exact Finset.mem_filter.mpr ⟨mem_univ i,
        (Finset.mem_filter.mp (hinter_eq.symm ▸ hsupp_z.symm ▸ hi)).2.2⟩
    exact ⟨c, ⟨hcC0, hwc, (Finset.subset_insert x E).trans hsub⟩,
      hsub (Finset.mem_insert_self x E), hxE⟩
  have hdisj : Set.PairwiseDisjoint (ℋ : Set (Fin n → ZMod 2)) (fun c => supp c \ E) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_filter.mp hc₁ with ⟨hc₁C0, hw₁, hE₁⟩
    rcases Finset.mem_filter.mp hc₂ with ⟨hc₂C0, hw₂, hE₂⟩
    rcases Finset.mem_sdiff.mp hx₁ with ⟨hx₁s, hxE⟩
    have hmin2 := minDist_of_isPerfectCode hC0_perf hc₁C0 hc₂C0 hne
    have hadd := codeWordWeight_add_zmod2 c₁ c₂
    have hdz := codeWordDist_zmod2_eq_weight_add c₁ c₂
    have hinter : e + 1 ≤ (univ.filter fun i => c₁ i ≠ 0 ∧ c₂ i ≠ 0).card := by
      rw [← hEcard, ← Finset.card_insert_of_notMem hxE]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨mem_univ i,
        (Finset.mem_filter.mp (Finset.insert_subset hx₁s hE₁ hi)).2,
        (Finset.mem_filter.mp (Finset.insert_subset (Finset.mem_sdiff.mp hx₂).1 hE₂ hi)).2⟩
    omega
  have hcard_eq : (univ \ E).card = ℋ.card * (e + 1) := by
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun c hc => ?_,
      Finset.sum_const, smul_eq_mul]
    rcases Finset.mem_filter.mp hc with ⟨_, hwc, hEc⟩
    rw [Finset.card_sdiff_of_subset hEc, show (supp c).card = 2 * e + 1 from hwc, hEcard]
    omega
  rw [Finset.card_sdiff_of_subset (subset_univ E), Finset.card_univ, Fintype.card_fin,
    hEcard] at hcard_eq
  exact ⟨ℋ.card + 1, by linarith [Nat.sub_add_cancel hen]⟩

private lemma krawtchoukPoly_two_symm (m : ℕ) : ∀ (j : ℕ) (y : ℚ),
    (Polynomial.krawtchoukPoly ℚ 2 m j).eval ((m : ℚ) - y) =
      (-1 : ℚ) ^ j * (Polynomial.krawtchoukPoly ℚ 2 m j).eval y
  | 0, _ => by simp
  | 1, y => by
    simp only [Polynomial.krawtchoukPoly_one, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, pow_one]
    ring
  | j + 2, y => by
    have h1 := congr_arg (Polynomial.eval ((m : ℚ) - y))
      (Polynomial.krawtchoukPoly_three_term (2 : ℚ) m j)
    have h2 := congr_arg (Polynomial.eval y)
      (Polynomial.krawtchoukPoly_three_term (2 : ℚ) m j)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      krawtchoukPoly_two_symm m (j + 1) y, krawtchoukPoly_two_symm m j y, pow_succ] at h1 h2 ⊢
    apply mul_left_cancel₀ (by positivity : ((j : ℚ) + 2) ≠ 0)
    rw [show (-1 : ℚ) ^ j * -1 * -1 = (-1 : ℚ) ^ j by ring, mul_left_comm, h1, h2]
    ring

private lemma binary_lloyd_root_iff {m e : ℕ} {x : Fin e → ℕ}
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 (m + 1) e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)))
    (r : ℚ) :
    (Polynomial.krawtchoukPoly ℚ 2 m e).eval (r - 1) = 0 ↔ ∃ i : Fin e, (x i : ℚ) = r := by
  have hev := congr_arg (Polynomial.eval r) hsplit
  simp only [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Nat.cast_ofNat] at hev
  have hL : (-1 : ℚ) ^ e * (e.factorial : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero e (by norm_num)) (by positivity)
  have hR : (2 : ℚ) ^ e ≠ 0 := by positivity
  rw [← mul_eq_zero_iff_left hL, hev, mul_eq_zero_iff_left hR, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Symmetry of the extreme binary Lloyd roots: `x₀ + x_{e-1} = n + 1`. -/
lemma binary_lloyd_roots_symm {n e : ℕ} (he : 1 ≤ e) (hn : 1 ≤ n) {x : Fin e → ℕ}
    (hx_mono : StrictMono x)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    x ⟨0, by omega⟩ + x ⟨e - 1, by omega⟩ = n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsymm_root : ∀ i : Fin e, ∃ j : Fin e, (x j : ℚ) = ((m + 2 : ℕ) : ℚ) - (x i : ℚ) := by
    intro i
    have harg : ((m + 2 : ℕ) : ℚ) - (x i : ℚ) - 1 = (m : ℚ) - ((x i : ℚ) - 1) := by
      push_cast
      ring
    rw [← binary_lloyd_root_iff hsplit, harg, krawtchoukPoly_two_symm,
      (binary_lloyd_root_iff hsplit _).mpr ⟨i, rfl⟩, mul_zero]
  obtain ⟨j₁, hj₁⟩ := hsymm_root ⟨0, by omega⟩
  obtain ⟨j₂, hj₂⟩ := hsymm_root ⟨e - 1, by omega⟩
  have hle1 : (x j₁ : ℚ) ≤ (x ⟨e - 1, by omega⟩ : ℚ) := by
    exact_mod_cast (fin_strictMono_ends hx_mono j₁).right
  have hle2 : (x ⟨0, by omega⟩ : ℚ) ≤ (x j₂ : ℚ) := by
    exact_mod_cast (fin_strictMono_ends hx_mono j₂).left
  exact_mod_cast
    (by linarith : (x ⟨0, by omega⟩ : ℚ) + (x ⟨e - 1, by omega⟩ : ℚ) = ((m + 2 : ℕ) : ℚ))

/-! ### Binary Krawtchouk Difference Equation and Pair-Sum Identities -/

section DifferenceAndPairSums

private lemma binary_krawtchouk_diff_eq {m y e : ℕ} (hy1 : 1 ≤ y) (hym : y + 1 ≤ m) (hem : e ≤ m) :
    ((m - y : ℕ) : ℚ) * (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((y + 1 : ℕ) : ℚ) +
      (y : ℚ) * (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((y - 1 : ℕ) : ℚ) =
      ((m : ℚ) - 2 * (e : ℚ)) * (Polynomial.krawtchoukPoly ℚ 2 m e).eval (y : ℚ) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hy1
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hym
  set m' := a + (b + 1 + 1)
  let G : ℕ → Polynomial ℚ := fun w => (1 + Polynomial.X) ^ (m' - w) * (1 - Polynomial.X) ^ w
  have hG_coeff : ∀ w ≤ m',
      (G w).coeff e = (Polynomial.krawtchoukPoly ℚ 2 m' e).eval (w : ℚ) := fun w hw => by
    have hG_eq : G w = ∑ k ∈ range (m' + 1),
        Polynomial.C ((Polynomial.krawtchoukPoly ℚ 2 m' k).eval (w : ℚ)) * Polynomial.X ^ k := by
      simpa [G, show (2 : ℚ) - 1 = 1 by norm_num] using
        (Polynomial.krawtchoukPoly_genfun (2 : ℚ) hw).symm
    rw [hG_eq, Polynomial.finsetSum_coeff]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hem)]
  have hdiff_poly :
      Polynomial.C ((m' - (b + 1) : ℕ) : ℚ) * G (b + 1 + 1) +
        Polynomial.C ((b + 1 : ℕ) : ℚ) * G b =
      Polynomial.C (m' : ℚ) * G (b + 1) - 2 * Polynomial.X * Polynomial.derivative (G (b + 1)) := by
    have hsub : m' - (b + 1) = a + 1 ∧ m' - (b + 1 + 1) = a ∧ m' - b = a + 2 := by omega
    simp only [G, hsub.1, hsub.2.1, hsub.2.2, m']
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_add, zero_sub, Nat.add_sub_cancel, Polynomial.C_eq_natCast,
      pow_succ]
    push_cast
    ring
  have hc := congr_arg (fun P : Polynomial ℚ => P.coeff e) hdiff_poly
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, mul_assoc, show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl,
    Polynomial.coeff_C_mul, hG_coeff (b + 1 + 1) (by omega), hG_coeff b (by omega),
    hG_coeff (b + 1) (by omega)] at hc
  have hXder : (Polynomial.X * Polynomial.derivative (G (b + 1))).coeff e =
      (e : ℚ) * (Polynomial.krawtchoukPoly ℚ 2 m' e).eval ((b + 1 : ℕ) : ℚ) := by
    rw [← hG_coeff (b + 1) (by omega)]
    cases e with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  rw [hXder] at hc
  simp only [Nat.add_sub_cancel]
  linarith

private lemma sum_fin_lt_succ (k : ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin (k + 1), ∑ j ∈ univ.filter (fun j : Fin (k + 1) => i.val < j.val),
      f (j.val - i.val) =
    (∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val), f (j.val - i.val)) +
    ∑ t ∈ range k, f (t + 1) := by
  simp_rw [Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, not_lt.mpr (Nat.le_of_lt_succ (Fin.isLt _)), ite_false,
    Finset.sum_const_zero, add_zero]
  simp_rw [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.isLt, ite_true]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => f (k - i)),
    ← Finset.sum_range_reflect (fun t => f (t + 1))]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.mem_range.mp ht
  congr 1
  omega

private lemma binary_pair_sum_d2 (k : ℕ) :
    12 * ∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val),
      (j.val - i.val) ^ 2 = k ^ 2 * (k ^ 2 - 1) := by
  have hsq : ∀ r : ℕ, 6 * ∑ i ∈ range r, (i + 1) ^ 2 = r * (r + 1) * (2 * r + 1) := fun r => by
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ, mul_add, ihr]
      ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_fin_lt_succ k (· ^ 2), mul_add, ih]
    cases k with
    | zero => simp
    | succ r =>
      have h6 := hsq (r + 1)
      zify [Nat.one_le_pow 2 (r + 1) (Nat.succ_pos r),
        Nat.one_le_pow 2 (r + 2) (Nat.succ_pos (r + 1))] at h6 ⊢
      nlinarith

private lemma binary_pair_sum_gap3_lb (k : ℕ) (hk : 1 ≤ k) :
    12 * ∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val),
      (if j.val - i.val = 1 then 9 else (4 * (j.val - i.val) - 2) ^ 2) +
      (k - 1) * (16 * k ^ 2 + 8 * k) =
    (k - 1) * (16 * k ^ 3 + 60) := by
  have htail : ∀ s : ℕ, 3 * ∑ t ∈ range (s + 1),
      (if t + 1 = 1 then 9 else (4 * (t + 1) - 2) ^ 2) + 4 * (s + 1) =
      16 * (s + 1) ^ 3 + 15 := fun s => by
    induction s with
    | zero => decide
    | succ s ihs =>
      rw [Finset.sum_range_succ, mul_add]
      simp only [show ¬ s + 1 + 1 = 1 by omega, ite_false,
        show 4 * (s + 1 + 1) - 2 = 4 * s + 6 by omega]
      zify at ihs ⊢
      linarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_fin_lt_succ (r + 1) (fun d => if d = 1 then 9 else (4 * d - 2) ^ 2), mul_add]
    have ht := htail r
    simp only [Nat.add_sub_cancel] at ih ⊢
    zify at ih ht ⊢
    linarith

private lemma binary_roots_var_pair_sum {m e : ℕ} (he : 2 ≤ e) (hm : 2 * e + 1 ≤ m)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 (m + 1) e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
      (x j - x i) ^ 2 = e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) := by
  have hvar := (lloyd_roots_vieta_and_var (by omega : 1 ≤ 2) (by omega) (by omega) hsplit).right
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  have hsum_mu : (e : ℚ) * μ = ∑ i : Fin e, (x i : ℚ) := mul_div_cancel₀ _ (by positivity)
  have he_card : (e : ℚ) = ((univ : Finset (Fin e)).card : ℚ) := by simp
  have hlagrange :
      2 * (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        ∑ i : Fin e, ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
    have h1 : ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        (∑ i : Fin e, (x i : ℚ) ^ 2) - 2 * μ * (∑ i : Fin e, (x i : ℚ)) + (e : ℚ) * μ ^ 2 := by
      simp_rw [sub_sq]
      rw [he_card]
      sum_ring
    have hR : ∑ i : Fin e, ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        2 * (e : ℚ) * (∑ i : Fin e, (x i : ℚ) ^ 2) - 2 * (∑ i : Fin e, (x i : ℚ)) ^ 2 := by
      simp_rw [sub_sq]
      rw [he_card]
      sum_ring
    rw [h1, hR, ← hsum_mu]
    ring
  have hpair_symm :
      ∑ i : Fin e, ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        2 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
          ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
    simp_rw [Finset.sum_filter]
    have hflip : ∑ i : Fin e, ∑ j : Fin e,
        (if j.val < i.val then ((x j : ℚ) - (x i : ℚ)) ^ 2 else 0) =
        ∑ i : Fin e, ∑ j : Fin e, (if i.val < j.val then ((x j : ℚ) - (x i : ℚ)) ^ 2 else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [two_mul]
    nth_rw 1 [← hflip]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1 h2
    · omega
    · ring
    · ring
    · rw [Fin.ext (by omega : i.val = j.val)]
      ring
  have hq : ((12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
      (x j - x i) ^ 2 : ℕ) : ℚ) =
      ((e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub (show 1 ≤ e by omega), Nat.cast_sub (show 2 * e ≤ 3 * (m + 1) by omega)]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      rw [Nat.cast_sub (hx_mono.monotone (Finset.mem_filter.mp hj).2.le)]]
    have hv4 : 48 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        (e : ℚ) * ((e : ℚ) - 1) * (12 * ((m : ℚ) + 1 - (e : ℚ)) + 4 * ((e : ℚ) + 1)) := by
      cast_linarith [hvar]
    calc 12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
            ((x j : ℚ) - (x i : ℚ)) ^ 2
        = (e : ℚ) / 4 * (48 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2) := by
          linarith only [hlagrange, hpair_symm]
      _ = (e : ℚ) / 4 * ((e : ℚ) * ((e : ℚ) - 1) *
            (12 * ((m : ℚ) + 1 - (e : ℚ)) + 4 * ((e : ℚ) + 1))) := by rw [hv4]
      _ = (e : ℚ) ^ 2 * ((e : ℚ) - 1) * (3 * ((m : ℚ) + 1) - 2 * (e : ℚ) + 1) := by ring
  exact_mod_cast hq

end DifferenceAndPairSums

/-! ### Binary Krawtchouk Root-Gap Theorems and Length Lower Bound `6e + 5 ≤ n` -/

section RootGapBounds

/-- A binary Krawtchouk polynomial `K_e(y; m, 2)` with `e ≤ m` cannot have two consecutive
integer roots `a` and `a + 1`. -/
private lemma binary_krawtchouk_no_gap1 {m e : ℕ} (hem : e ≤ m) :
    ∀ a : ℕ, a + 1 ≤ m →
      (Polynomial.krawtchoukPoly ℚ 2 m e).eval (a : ℚ) = 0 →
      (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 1 : ℕ) : ℚ) = 0 → False := by
  intro a
  induction a with
  | zero =>
    intro _ h0 _
    rw [Nat.cast_zero, Polynomial.eval_krawtchoukPoly_zero] at h0
    have hpos : 0 < m.choose e := Nat.choose_pos hem
    exact (by positivity : (m.choose e : ℚ) * ((2 : ℚ) - 1) ^ e ≠ 0) h0
  | succ a ih =>
    intro ham h1 h2
    have hde := binary_krawtchouk_diff_eq (m := m) (y := a + 1) (e := e) (by omega) ham hem
    rw [h1, h2, mul_zero, zero_add, mul_zero, Nat.add_sub_cancel] at hde
    exact ih (by omega) ((mul_eq_zero.mp hde).resolve_left (by positivity)) h1

/-- For `2e < m`, a binary Krawtchouk polynomial `K_e(y; m, 2)` cannot have two integer roots at
distance `2`. -/
private lemma binary_krawtchouk_no_gap2 {m e a : ℕ} (hm : 2 * e < m) (ham : a + 2 ≤ m)
    (h0 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval (a : ℚ) = 0)
    (h2 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 2 : ℕ) : ℚ) = 0) : False := by
  have hde := binary_krawtchouk_diff_eq (m := m) (y := a + 1) (e := e)
    (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel, show a + 1 + 1 = a + 2 by omega, h0, h2, mul_zero, mul_zero,
    add_zero] at hde
  have h1 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 1 : ℕ) : ℚ) = 0 :=
    (mul_eq_zero.mp hde.symm).resolve_left (ne_of_gt (by cast_linarith [hm]))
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
  rw [Nat.add_sub_cancel, show a + 1 + 1 = a + 2 by omega, h0, mul_zero, add_zero] at hd1
  rw [show a + 2 - 1 = a + 1 by omega, show a + 2 + 1 = a + 3 by omega, h3, mul_zero,
    zero_add] at hd2
  have hne1 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 1 : ℕ) : ℚ) ≠ 0 :=
    fun h => binary_krawtchouk_no_gap1 (by omega) a (by omega) h0 h
  have hne2 : (Polynomial.krawtchoukPoly ℚ 2 m e).eval ((a + 2 : ℕ) : ℚ) ≠ 0 :=
    fun h => binary_krawtchouk_no_gap1 (by omega) (a + 2) ham h h3
  have hq : ((m - (a + 1) : ℕ) : ℚ) * ((a + 2 : ℕ) : ℚ) = ((m : ℚ) - 2 * (e : ℚ)) ^ 2 :=
    mul_right_cancel₀ (mul_ne_zero hne1 hne2) (by
      have hm12 := congr_arg₂ (· * ·) hd1 hd2
      linarith [hm12])
  exact_mod_cast (by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 2 * e ≤ m by omega), Nat.cast_mul,
      Nat.cast_ofNat]
    exact hq : (((m - (a + 1)) * (a + 2) : ℕ) : ℚ) = (((m - 2 * e) ^ 2 : ℕ) : ℚ))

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
  obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < B3.card)
  have hq_k : ∀ k ∈ B3,
      (m - (x ⟨k.val, by omega⟩ - 1 + 1)) * (x ⟨k.val, by omega⟩ - 1 + 2) = (m - 2 * e) ^ 2 := by
    intro k hk
    have heq3 := (Finset.mem_filter.mp hk).right
    have hge := hy_ge1 ⟨k.val, by omega⟩
    have hy1 := hy_le ⟨k.val + 1, by omega⟩
    exact binary_krawtchouk_gap3_quad (by omega) (by omega)
      (hKe_root ⟨k.val, by omega⟩)
      ((show x ⟨k.val + 1, by omega⟩ - 1 = (x ⟨k.val, by omega⟩ - 1) + 3 by omega) ▸
        hKe_root ⟨k.val + 1, by omega⟩)
  have hsum_pair : ∀ {u v : ℕ}, u ≠ v → u + 1 ≤ m → v + 1 ≤ m →
      (m - (u + 1)) * (u + 2) = (m - (v + 1)) * (v + 2) → u + v + 3 = m := by
    intro u v huv hum hvm heq
    zify [hum, hvm] at heq ⊢
    have hfac : ((u : ℤ) - v) * (m - u - v - 3) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> omega
  have ha_ne : ∀ {u v : Fin (e - 1)}, u ≠ v →
      x ⟨u.val, by omega⟩ - 1 ≠ x ⟨v.val, by omega⟩ - 1 := by
    intro u v huv h
    have h1 := hy_ge1 ⟨u.val, by omega⟩
    have h2 := hy_ge1 ⟨v.val, by omega⟩
    have hxe : x ⟨u.val, by omega⟩ = x ⟨v.val, by omega⟩ := by omega
    exact huv (Fin.ext (congr_arg (Fin.val (n := e)) (hx_mono.injective hxe)))
  have hyk1 := hy_le ⟨k₁.val, by omega⟩
  have hyk2 := hy_le ⟨k₂.val, by omega⟩
  have hyk3 := hy_le ⟨k₃.val, by omega⟩
  have hs12 := hsum_pair (ha_ne h12) (by omega) (by omega) ((hq_k k₁ hk₁).trans (hq_k k₂ hk₂).symm)
  have hs13 := hsum_pair (ha_ne h13) (by omega) (by omega) ((hq_k k₁ hk₁).trans (hq_k k₃ hk₃).symm)
  exact ha_ne h23 (by omega)

/-- Lower bound on `x j - x i` when every consecutive gap is `≥ 3`, counting gaps equal to `3`. -/
private lemma consec_gap4_sub_card_le {e : ℕ} {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hgap3 : ∀ k : Fin (e - 1), 3 ≤ x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩)
    {i j : Fin e} (hij : i.val < j.val) :
    4 * (j.val - i.val) ≤
      (x j - x i) + (univ.filter fun k : Fin (e - 1) =>
        x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 3).card := by
  let B3 : Finset (Fin (e - 1)) :=
    univ.filter fun k => x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 3
  have hgen : ∀ (d : ℕ) (hd : i.val + d < e),
      4 * d ≤ (x ⟨i.val + d, hd⟩ - x i) + (B3.filter fun k => k.val < i.val + d).card := fun d => by
    induction d with
    | zero => exact fun _ => Nat.zero_le _
    | succ d ih =>
      intro hlt
      have hih := ih (by omega)
      rw [show (⟨i.val + (d + 1), hlt⟩ : Fin e) = ⟨i.val + d + 1, by omega⟩ from
        Fin.ext (Nat.add_assoc _ _ _).symm]
      have hg := hgap3 ⟨i.val + d, by omega⟩
      have hm1 : x i ≤ x ⟨i.val + d, by omega⟩ := hx_mono.monotone (by simp [Fin.le_def])
      have hm2 : x ⟨i.val + d, by omega⟩ ≤ x ⟨i.val + d + 1, by omega⟩ :=
        hx_mono.monotone (by simp [Fin.le_def])
      have hsub : (B3.filter fun k => k.val < i.val + d) ⊆
          (B3.filter fun k => k.val < i.val + (d + 1)) := fun _ hk =>
        Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hk).1, Nat.lt_succ_of_lt (Finset.mem_filter.mp hk).2⟩
      dsimp only at hg
      by_cases hk : (⟨i.val + d, by omega⟩ : Fin (e - 1)) ∈ B3
      · have hlt_c := Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_filter.mpr ⟨hk, Nat.lt_succ_self _⟩, hsub⟩)
        rw [Finset.card_insert_of_notMem (by simp)] at hlt_c
        omega
      · have hne3 : x ⟨i.val + d + 1, by omega⟩ - x ⟨i.val + d, by omega⟩ ≠ 3 :=
          fun h => hk (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
        have hle_c := Finset.card_le_card hsub
        omega
  have h := hgen (j.val - i.val) (by omega)
  have hcard_le : (B3.filter fun k => k.val < i.val + (j.val - i.val)).card ≤ B3.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [show (⟨i.val + (j.val - i.val), by omega⟩ : Fin e) = j from
    Fin.ext (show i.val + (j.val - i.val) = j.val by omega)] at h
  change 4 * (j.val - i.val) ≤ (x j - x i) + B3.card
  omega

/-- For every split binary Lloyd polynomial `lloydPoly 2 n e` with `e ≥ 4` and `n ≥ 2e + 2`,
root-gap spacing forces `6e + 5 ≤ n`. -/
lemma binary_roots_gaps_and_n_ge {n e : ℕ} (he : 4 ≤ e) (hn : 2 * e + 2 ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    6 * e + 5 ≤ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_ge : 2 * e + 1 ≤ m := by omega
  have hx_ge2 : ∀ i : Fin e, 2 ≤ x i := fun i => by
    by_contra hlt
    have hr := (binary_lloyd_root_iff hsplit (x i : ℚ)).mpr ⟨i, rfl⟩
    rcases (by omega : x i = 0 ∨ x i = 1) with h0 | h1
    · have hll : (lloydPoly 2 (m + 1) e).eval 0 = 0 := by
        simpa [lloydPoly_eq_krawtchouk_comp, h0] using hr
      exact (Finset.sum_pos' (fun _ _ => by positivity)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos e), by norm_num⟩).ne'
        (lloydPoly_eval_zero 2 (m + 1) e ▸ hll)
    · rw [h1, Nat.cast_one, sub_self, Polynomial.eval_krawtchoukPoly_zero] at hr
      exact (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by norm_num)).ne' hr
  have hKe_root : ∀ i : Fin e,
      (Polynomial.krawtchoukPoly ℚ 2 m e).eval (((x i - 1 : ℕ) : ℚ)) = 0 := fun i => by
    simpa only [Nat.cast_sub (Nat.le_of_succ_le (hx_ge2 i)), Nat.cast_one] using
      (binary_lloyd_root_iff hsplit (x i : ℚ)).mpr ⟨i, rfl⟩
  have hy_ge1 : ∀ i : Fin e, 1 ≤ x i - 1 := fun i => Nat.le_sub_one_of_lt (hx_ge2 i)
  have hy_le : ∀ i : Fin e, x i - 1 ≤ m - 1 := fun i => by
    have hsym := binary_lloyd_roots_symm (by omega) (by omega) hx_mono hsplit
    have h0 := hx_ge2 ⟨0, by omega⟩
    have hi_le := (fin_strictMono_ends hx_mono i).right
    omega
  have hgap_ge3 : ∀ k : Fin (e - 1),
      3 ≤ x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ := fun k => by
    have hlt : x ⟨k.val, by omega⟩ < x ⟨k.val + 1, by omega⟩ := hx_mono (by simp [Fin.lt_def])
    have h1 := hy_ge1 ⟨k.val, by omega⟩
    have h2 := hy_le ⟨k.val + 1, by omega⟩
    by_contra hsmall
    rcases (by omega : x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 1 ∨
        x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 2) with hg1 | hg2
    · exact binary_krawtchouk_no_gap1 (by omega) (x ⟨k.val, by omega⟩ - 1) (by omega) (hKe_root _)
        ((show x ⟨k.val + 1, by omega⟩ - 1 = (x ⟨k.val, by omega⟩ - 1) + 1 by omega) ▸ hKe_root _)
    · exact binary_krawtchouk_no_gap2 (by omega) (by omega) (hKe_root _)
        ((show x ⟨k.val + 1, by omega⟩ - 1 = (x ⟨k.val, by omega⟩ - 1) + 2 by omega) ▸ hKe_root _)
  have he_var_nat := binary_roots_var_pair_sum (by omega) hm_ge hx_mono hsplit
  let B3 : Finset (Fin (e - 1)) :=
    univ.filter fun k => x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 3
  by_cases hn_big : 4 * e + 3 ≤ m + 1
  · -- Regime `n ≥ 4e + 3`: AM-GM forbids gap `3`, so every gap is `≥ 4`, forcing `n ≥ 6e + 5`.
    have hB3_0 : B3.card = 0 :=
      Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun k _ hg3 => by
      set a := x ⟨k.val, by omega⟩ - 1
      have h1 := hy_ge1 ⟨k.val, by omega⟩
      have h2 := hy_le ⟨k.val + 1, by omega⟩
      have hq3 := binary_krawtchouk_gap3_quad (by omega) (by omega) (hKe_root ⟨k.val, by omega⟩)
        ((show x ⟨k.val + 1, by omega⟩ - 1 = a + 3 by omega) ▸ hKe_root ⟨k.val + 1, by omega⟩)
      change (m - (a + 1)) * (a + 2) = (m - 2 * e) ^ 2 at hq3
      zify [show a + 1 ≤ m by omega, show 2 * e ≤ m by omega] at hq3 hn_big
      nlinarith [sq_nonneg ((m : ℤ) - 2 * a - 3)]
    have hlb_sum : 16 * (e ^ 2 * (e ^ 2 - 1)) ≤ e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) := by
      rw [← he_var_nat, ← binary_pair_sum_d2 e, mul_left_comm 16 12, Finset.mul_sum]
      refine Nat.mul_le_mul_left 12 (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hdiff := consec_gap4_sub_card_le hx_mono hgap_ge3 (Finset.mem_filter.mp hj).2
      change 4 * (j.val - i.val) ≤ (x j - x i) + B3.card at hdiff
      exact (show (4 * (j.val - i.val)) ^ 2 = 16 * (j.val - i.val) ^ 2 by ring) ▸
        Nat.pow_le_pow_left (by omega : 4 * (j.val - i.val) ≤ x j - x i) 2
    zify [show 1 ≤ e by omega, Nat.one_le_pow 2 e (by omega),
      show 2 * e ≤ 3 * (m + 1) by omega] at hlb_sum he
    have hle := le_of_mul_le_mul_left
      (by nlinarith : (e : ℤ) ^ 2 * ((e : ℤ) - 1) * (16 * (e + 1)) ≤
        (e : ℤ) ^ 2 * ((e : ℤ) - 1) * (3 * ((m : ℤ) + 1) - 2 * e + 1))
      (mul_pos (pow_pos (by omega : (0 : ℤ) < e) 2) (by omega))
    omega
  · -- Regime `n ≤ 4e + 2`: at most `2` gaps equal `3`, violating the pair-sum variance identity.
    exfalso
    have hB3_le2 : B3.card ≤ 2 :=
      binary_krawtchouk_gap3_card_le_two he hm_ge hx_mono hy_ge1 hy_le hKe_root
    have hdiff_lb : ∀ i j : Fin e, i.val < j.val →
        (if j.val - i.val = 1 then 9 else (4 * (j.val - i.val) - 2) ^ 2) ≤ (x j - x i) ^ 2 := by
      intro i j hij
      split_ifs with h1
      · have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext (show j.val = i.val + 1 by omega)
        exact (by decide : 3 ^ 2 = 9) ▸ Nat.pow_le_pow_left
          (by simpa only [← hj_eq] using hgap_ge3 ⟨i.val, by omega⟩) 2
      · have hdiff := consec_gap4_sub_card_le hx_mono hgap_ge3 hij
        change 4 * (j.val - i.val) ≤ (x j - x i) + B3.card at hdiff
        exact Nat.pow_le_pow_left (by omega : 4 * (j.val - i.val) - 2 ≤ x j - x i) 2
    have hlb : 12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
        (if j.val - i.val = 1 then 9 else (4 * (j.val - i.val) - 2) ^ 2) ≤
        e ^ 2 * (e - 1) * (10 * e + 7) :=
      (he_var_nat ▸ Nat.mul_le_mul_left 12 (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j hj => hdiff_lb i j (Finset.mem_filter.mp hj).2)).trans
      (Nat.mul_le_mul_left _ (by omega : 3 * (m + 1) - 2 * e + 1 ≤ 10 * e + 7))
    have hdiv := Nat.le_of_mul_le_mul_left
      (by nlinarith [binary_pair_sum_gap3_lb e (by omega)] : (e - 1) * (16 * e ^ 3 + 60) ≤
        (e - 1) * (e ^ 2 * (10 * e + 7) + (16 * e ^ 2 + 8 * e))) (by omega)
    zify at he hdiv
    nlinarith [sq_nonneg ((e : ℤ) - 4),
      mul_nonneg (show (0 : ℤ) ≤ e - 4 by omega) (sq_nonneg ((e : ℤ) - 4))]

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
    have hlt : x ⟨0, by omega⟩ < x ⟨e - 1, by omega⟩ := hx_mono (by
      simp only [Fin.lt_def]
      omega)
    simp only [s]
    cast_linarith [hsym, hlt]
  by_contra hge
  push Not at hge
  let p : ℕ → ℚ := fun k => (monicKraw 2 m k).eval ((m : ℚ) / 2 + s)
  have hprec : ∀ k : ℕ, p (k + 2) =
      s * p (k + 1) - ((k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) / 4) * p k := fun k => by
    simp only [p, monicKraw_three_term (by omega : 1 ≤ 2) m k, muK, betaK, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    ring
  have hind : ∀ k : ℕ, k ≤ e - 1 →
      0 < p k ∧ 0 < p (k + 1) ∧ (s / 2) * p k < p (k + 1) := fun k => by
    induction k with
    | zero =>
      intro _
      have hp0 : p 0 = 1 := by simp [p, monicKraw_zero]
      have hp1 : p 1 = s := by
        simp only [p, monicKraw_one (by omega : 1 ≤ 2) m, muK, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [hp0, hp1]
      exact ⟨by norm_num, hs_pos, by linarith⟩
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hcoef : (k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) ≤ s ^ 2 := by
        have hq : ((e - 1 : ℕ) : ℚ) * ((m + 2 - e : ℕ) : ℚ) - (k + 1 : ℚ) * ((m : ℚ) - k) =
            ((e : ℚ) - 1 - (k + 1)) * ((m : ℚ) + 1 - (e - 1) - (k + 1)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          ring
        have h1 : (0 : ℚ) ≤ (e : ℚ) - 1 - (k + 1) := by cast_linarith [show k + 2 ≤ e by omega]
        have h2 : (0 : ℚ) ≤ (m : ℚ) + 1 - (e - 1) - (k + 1) := by
          cast_linarith [show e + k + 1 ≤ m + 2 by omega]
        nlinarith
      have hstep : (s / 2) * p (k + 1) < p (k + 2) := by
        rw [hprec k]
        nlinarith [hih.1, hih.2.2]
      exact ⟨hih.2.1, lt_trans (mul_pos (half_pos hs_pos) hih.2.1) hstep, hstep⟩
  have hpe_pos : 0 < p e := by
    have h := (hind (e - 1) le_rfl).2.1
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hpe_zero : p e = 0 := by
    have hr := (binary_lloyd_root_iff hsplit (x ⟨e - 1, by omega⟩ : ℚ)).mpr ⟨⟨e - 1, by omega⟩, rfl⟩
    have harg : (m : ℚ) / 2 + s = (x ⟨e - 1, by omega⟩ : ℚ) - 1 := by
      simp only [s]
      push_cast
      ring
    simp only [p, harg, monicKraw, Polynomial.eval_mul, Nat.cast_ofNat, hr, mul_zero]
  linarith

end RootGapBounds

end Cslib.Code.TietavainenGolay
