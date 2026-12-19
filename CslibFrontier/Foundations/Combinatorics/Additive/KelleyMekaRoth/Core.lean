/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.TorusBohrSet
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Finset.Holder
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Core Analytic, Averaging, and Bohr-Dilation Layer for Kelley–Meka Roth

Layer-A definitions and lemmas for uniform `Finset` averages (`avg`), tuple powers (`piPow`),
relative densities (`dens`), `2`-dilation on odd-modulus `Vec n M` (`halfG`, `twiceG`), Bourgain
regular Bohr scale bounds, and `Lᵖ` / `log₂` helper inequalities.
-/

public section

namespace Cslib.Combinatorics.Additive.KelleyMeka

open Finset Real TorusBohr
open scoped BigOperators

section BasicDefs

variable {ι κ α : Type*}

/-- Uniform real average `(1 / |s|) * ∑ x ∈ s, f x` over a finite set. -/
@[expose] noncomputable def avg (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (1 / (s.card : ℝ)) * ∑ i ∈ s, f i

/-- Cartesian `k`-th power `S^k` as a `Finset (Fin k → α)`. -/
@[expose] def piPow (k : ℕ) (S : Finset α) : Finset (Fin k → α) :=
  Fintype.piFinset fun _ : Fin k => S

/-- Relative density `|A| / |B|` as a real number. -/
@[expose] noncomputable def dens (A B : Finset α) : ℝ :=
  (A.card : ℝ) / (B.card : ℝ)

/-- Lower-clamped Bohr rank `max 1 |Γ|` used in Bourgain regularity radii. -/
@[expose] noncomputable def maxRank (Γ : Finset α) : ℝ :=
  max (1 : ℝ) (Γ.card : ℝ)

/-- `maxRank Γ` is at least `1`. -/
lemma one_le_maxRank (Γ : Finset α) : 1 ≤ maxRank Γ := le_max_left 1 _

/-- `Γ.card` is at most `maxRank Γ`. -/
lemma card_le_maxRank (Γ : Finset α) : (Γ.card : ℝ) ≤ maxRank Γ := le_max_right 1 _

/-- `maxRank Γ` is strictly positive. -/
lemma maxRank_pos (Γ : Finset α) : 0 < maxRank Γ := lt_of_lt_of_le zero_lt_one (one_le_maxRank Γ)

/-- Membership in the tuple power `piPow k S`. -/
@[simp]
lemma mem_piPow {k : ℕ} {S : Finset α} {x : Fin k → α} :
    x ∈ piPow k S ↔ ∀ i : Fin k, x i ∈ S := Fintype.mem_piFinset

/-- Cardinality of `piPow k S`. -/
@[simp]
lemma card_piPow (k : ℕ) (S : Finset α) : (piPow k S).card = S.card ^ k := by
  rw [piPow, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

/-- Real cardinality of `piPow k S`. -/
lemma card_piPow_real (k : ℕ) (S : Finset α) : ((piPow k S).card : ℝ) = (S.card : ℝ) ^ k := by
  rw [card_piPow, Nat.cast_pow]

/-- Nonemptiness of `piPow k S` when `S` is nonempty. -/
lemma piPow_nonempty (k : ℕ) {S : Finset α} (hS : S.Nonempty) : (piPow k S).Nonempty :=
  let ⟨s₀, hs₀⟩ := hS
  ⟨fun _ => s₀, mem_piPow.mpr fun _ => hs₀⟩

/-- `dens A B` is nonnegative. -/
lemma dens_nonneg (A B : Finset α) : 0 ≤ dens A B := by
  dsimp only [dens]
  positivity

/-- `dens A B ≤ 1` when `A ⊆ B` and `B` is nonempty. -/
lemma dens_le_one {A B : Finset α} (hAB : A ⊆ B) (hB : B.Nonempty) : dens A B ≤ 1 := by
  rw [dens, div_le_one (Nat.cast_pos.mpr hB.card_pos)]
  exact_mod_cast card_le_card hAB

/-- Strict positivity of `dens A B` implies `A.Nonempty`. -/
lemma nonempty_of_dens_pos {A B : Finset α} (h : 0 < dens A B) : A.Nonempty :=
  card_pos.mp (Nat.pos_of_ne_zero fun h0 => by simp [dens, h0] at h)

/-- `dens A B` is positive when `A` and `B` are nonempty. -/
lemma dens_pos {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) : 0 < dens A B :=
  div_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)

/-- Monotonicity of `dens` in its first argument. -/
lemma dens_mono_left {A₁ A₂ B : Finset α} (h : A₁ ⊆ A₂) : dens A₁ B ≤ dens A₂ B :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (Nat.cast_nonneg _)

/-- `avg` of a constant over a nonempty set equals that constant. -/
lemma avg_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  have hs_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [avg, sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hs_ne, one_mul]

/-- `avg` preserves congruence on `s`. -/
lemma avg_congr {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i = g i) : avg s f = avg s g := by
  rw [avg, avg, sum_congr rfl h]

/-- `avg` distributes over addition. -/
lemma avg_add (s : Finset ι) (f g : ι → ℝ) : avg s (fun i => f i + g i) = avg s f + avg s g := by
  rw [avg, avg, avg, sum_add_distrib, mul_add]

/-- `avg` distributes over subtraction. -/
lemma avg_sub (s : Finset ι) (f g : ι → ℝ) : avg s (fun i => f i - g i) = avg s f - avg s g := by
  rw [avg, avg, avg, sum_sub_distrib, mul_sub]

/-- `avg` commutes with left scalar multiplication. -/
lemma avg_mul_left (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    avg s (fun i => c * f i) = c * avg s f := by
  rw [avg, avg, ← mul_sum, mul_left_comm]

/-- `avg` over a Cartesian product equals the iterated average. -/
lemma avg_product (s : Finset ι) (t : Finset κ) (f : ι × κ → ℝ) :
    avg (s ×ˢ t) f = avg s fun a => avg t fun b => f (a, b) := by
  simp only [avg, card_product, Nat.cast_mul, sum_product, ← mul_sum, ← mul_assoc,
    one_div_mul_one_div]

/-- Double `avg` over `s × s` equals the double sum divided by `|s|^2`. -/
lemma avg_double_eq_div_sq (s : Finset ι) (f : ι → ι → ℝ) :
    avg s (fun a => avg s fun b => f a b) = (∑ a ∈ s, ∑ b ∈ s, f a b) / (s.card : ℝ) ^ 2 := by
  simp only [avg]
  rw [← mul_sum, ← mul_assoc, one_div_mul_one_div, ← sq, one_div_mul_eq_div]

/-- `avg` commutes over two finite sets (Fubini). -/
lemma avg_comm (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ) :
    avg s (fun a => avg t fun b => f a b) = avg t (fun b => avg s fun a => f a b) := by
  simp only [avg, ← mul_sum, mul_left_comm (1 / (s.card : ℝ))]
  rw [sum_comm]

/-- `avg` over an injective image reindexes to the preimage. -/
lemma avg_image [DecidableEq κ] (s : Finset ι) {e : ι → κ} (he : Function.Injective e) (f : κ → ℝ) :
    avg (s.image e) f = avg s (fun i => f (e i)) := by
  rw [avg, avg, card_image_of_injective s he, sum_image (fun _ _ _ _ h => he h)]

/-- `avg` is nonnegative for nonnegative functions. -/
lemma avg_nonneg {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ avg s f :=
  mul_nonneg (by positivity) (sum_nonneg hf)

/-- `avg` is strictly positive for strictly positive functions on nonempty sets. -/
lemma avg_pos {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) : 0 < avg s f :=
  mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hs.card_pos)) (sum_pos hf hs)

/-- Pointwise monotonicity of `avg`. -/
lemma avg_mono {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i ≤ g i) : avg s f ≤ avg s g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

/-- Triangle inequality for `avg`. -/
lemma abs_avg_le (s : Finset ι) (f : ι → ℝ) : |avg s f| ≤ avg s (fun i => |f i|) := by
  rw [avg, avg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (s.card : ℝ))]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs f s) (by positivity)

/-- Upper bound `avg s f ≤ c` from a pointwise bound on nonempty `s`. -/
lemma avg_le_const {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {c : ℝ} (h : ∀ i ∈ s, f i ≤ c) :
    avg s f ≤ c := (avg_mono h).trans_eq (avg_const hs c)

/-- Strict upper bound `avg s f < c` from a pointwise strict bound on nonempty `s`. -/
lemma avg_lt_const {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {c : ℝ} (h : ∀ i ∈ s, f i < c) :
    avg s f < c :=
  (mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty hs h)
    (one_div_pos.mpr (Nat.cast_pos.mpr hs.card_pos))).trans_eq (avg_const hs c)

/-- Strict lower bound `c < avg s f` from a pointwise strict lower bound on nonempty `s`. -/
lemma const_lt_avg {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {c : ℝ} (h : ∀ i ∈ s, c < f i) :
    c < avg s f :=
  (avg_const hs c).symm.trans_lt (mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty hs h)
    (one_div_pos.mpr (Nat.cast_pos.mpr hs.card_pos)))

/-- Pigeonhole principle for `avg`: if `c ≤ avg s f` then some `i ∈ s` satisfies `c ≤ f i`. -/
lemma exists_ge_of_avg_ge {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {c : ℝ} (h : c ≤ avg s f) :
    ∃ i ∈ s, c ≤ f i := by
  by_contra hno
  push Not at hno
  exact not_lt_of_ge h (avg_lt_const hs hno)

/-- Strict pigeonhole principle for `avg`: if `c < avg s f` then some `i ∈ s` has `c < f i`. -/
lemma exists_gt_of_avg_gt {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {c : ℝ} (h : c < avg s f) :
    ∃ i ∈ s, c < f i := by
  by_contra hno
  push Not at hno
  exact not_le_of_gt h (avg_le_const hs hno)

/-- Markov's inequality for `avg`: if `0 ≤ f` on `s` and `avg s f ≤ (1 / 2) * c` with `0 < c`,
then at least half of `s` satisfies `f i ≤ c`. -/
lemma card_filter_le_ge_half_of_avg_le {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {c : ℝ} (hc : 0 < c) (havg : avg s f ≤ (1 / 2 : ℝ) * c) [DecidablePred fun i => f i ≤ c] :
    (1 / 2 : ℝ) * (s.card : ℝ) ≤ ((s.filter fun i => f i ≤ c).card : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hbad := s.card_filter_mul_le_sum (fun i => ¬f i ≤ c) f hf fun _ _ h => (lt_of_not_ge h).le
  rw [avg, one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos), mul_right_comm] at havg
  have hB := le_of_mul_le_mul_right (hbad.trans havg) hc
  cast_linarith [s.card_filter_add_card_filter_not (fun i => f i ≤ c)]

/-! ### `Lᵖ`, Hölder, Minkowski, Jensen, and `log₂` Inequalities -/

private lemma expect_eq_avg (s : Finset ι) (f : ι → ℝ) : Finset.expect s f = avg s f := by
  rw [Finset.expect_eq_sum_div_card, avg, one_div_mul_eq_div]

/-- Hölder's inequality in `avg` form. -/
lemma avg_holder (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    avg s (fun i => f i * g i) ≤
      (avg s fun i => f i ^ p) ^ (1 / p) * (avg s fun i => g i ^ q) ^ (1 / q) := by
  simpa only [expect_eq_avg] using Finset.expect_mul_le_rpow_mul_rpow s hf hg hpq

/-- Minkowski's triangle inequality for `avg`-based `Lᵖ` norms. -/
lemma minkowski_avg {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (avg s fun i => |f i + g i| ^ p) ^ (1 / p) ≤
      (avg s fun i => |f i| ^ p) ^ (1 / p) + (avg s fun i => |g i| ^ p) ^ (1 / p) := by
  have hc_nn : (0 : ℝ) ≤ 1 / (s.card : ℝ) := by positivity
  simp only [avg]
  rw [Real.mul_rpow hc_nn (sum_nonneg fun _ _ => by positivity),
    Real.mul_rpow hc_nn (sum_nonneg fun _ _ => by positivity),
    Real.mul_rpow hc_nn (sum_nonneg fun _ _ => by positivity), ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.Lp_add_le s f g hp) (by positivity)

/-- Jensen's inequality `|avg s f| ^ p ≤ avg s (|f| ^ p)` for natural exponents `p`. -/
lemma jensen_pow_avg {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (p : ℕ) :
    |avg s f| ^ p ≤ avg s (fun i => |f i| ^ p) := by
  have hj := Real.pow_arith_mean_le_arith_mean_pow s (fun _ => 1 / (s.card : ℝ)) (fun i => |f i|)
    (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')])
    (fun _ _ => abs_nonneg _) p
  rw [← mul_sum, ← mul_sum] at hj
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_avg_le s f) p).trans hj

/-- Lift a strict `Lᵖ` average lower bound `a ^ p < avg s (f ^ p)` to `L^q` for `1 ≤ p ≤ q`. -/
lemma power_mean_lift_gt {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {a : ℝ} (ha : 0 ≤ a) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hgt : a ^ p < avg s fun i => f i ^ p) : a ^ q < avg s fun i => f i ^ q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact hgt
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhol := Finset.expect_rpow_le_rpow_mul_rpow s hf (div_pos hp_pos hq_pos)
    ((div_lt_one hq_pos).mpr (by exact_mod_cast hlt)) hq_pos.le le_rfl
  rw [mul_zero, add_zero, div_mul_cancel₀ _ hq_pos.ne'] at hhol
  simp only [Real.rpow_zero, Finset.expect_const hs, Real.one_rpow, mul_one,
    expect_eq_avg, Real.rpow_natCast] at hhol
  have hr := Real.rpow_lt_rpow (pow_nonneg ha p) (hgt.trans_le hhol) (div_pos hq_pos hp_pos)
  rwa [← Real.rpow_natCast a p, ← Real.rpow_mul ha, mul_div_cancel₀ _ hp_pos.ne', Real.rpow_natCast,
    ← Real.rpow_mul (avg_nonneg fun i hi => pow_nonneg (hf i hi) q),
    div_mul_div_cancel₀ hq_pos.ne', div_self hp_pos.ne', Real.rpow_one] at hr

/-- Minkowski shift-removal: if `avg s ((f + c) ^ p) > (a + c) ^ p` for nonnegative `f, a, c`,
then `avg s (f ^ p) > a ^ p`. -/
lemma avg_pow_gt_of_add_const_gt {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {p : ℕ} (hp : 1 ≤ p)
    (hgt : (a + c) ^ p < avg s fun i => (f i + c) ^ p) : a ^ p < avg s fun i => f i ^ p := by
  have hp_ne : p ≠ 0 := by omega
  have hmink := minkowski_avg hs f (fun _ => c) (by exact_mod_cast hp : (1 : ℝ) ≤ (p : ℝ))
  rw [avg_const hs, abs_of_nonneg hc, Real.rpow_natCast, one_div,
    Real.pow_rpow_inv_natCast hc hp_ne] at hmink
  have hlhs_gt : a + c < (avg s fun i => |f i + c| ^ (p : ℝ)) ^ (p : ℝ)⁻¹ := by
    rw [avg_congr fun i hi => by rw [abs_of_nonneg (add_nonneg (hf i hi) hc), Real.rpow_natCast]]
    simpa only [Real.pow_rpow_inv_natCast (add_nonneg ha hc) hp_ne] using
      Real.rpow_lt_rpow (by positivity) hgt (by positivity : (0 : ℝ) < (p : ℝ)⁻¹)
  have hpow := pow_lt_pow_left₀ (by linarith : a < (avg s fun i => |f i| ^ (p : ℝ)) ^ (p : ℝ)⁻¹)
    ha hp_ne
  rw [Real.rpow_inv_natCast_pow (avg_nonneg fun _ _ => by positivity) hp_ne] at hpow
  exact hpow.trans_eq (avg_congr fun i hi => by rw [abs_of_nonneg (hf i hi), Real.rpow_natCast])

end BasicDefs

/-- Elementary inequality `log₂ x < x` for `x > 0`. -/
lemma logb_two_lt_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x < x := by
  have hhalf := Real.log_le_sub_one_of_pos (div_pos hx zero_lt_two)
  rw [Real.log_div hx.ne' two_ne_zero] at hhalf
  rw [Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two)]
  nlinarith only [Real.log_two_gt_d9, Real.log_two_lt_d9, hhalf, hx]

/-- Elementary numeric bound `log₂ 200 < 8`. -/
lemma logb_200_lt_eight : Real.logb 2 200 < 8 := by
  simpa only [Real.logb_two_pow, Nat.cast_ofNat] using
    Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 200) (by norm_num : (200 : ℝ) < 2 ^ 8)

/-- `log₂(2 ^ k * x) = k + log₂ x` for `x > 0`. -/
lemma logb_two_pow_mul {k : ℕ} {x : ℝ} (hx : 0 < x) :
    Real.logb 2 ((2 : ℝ) ^ k * x) = (k : ℝ) + Real.logb 2 x := by
  rw [Real.logb_mul (by positivity) hx.ne', Real.logb_two_pow]

/-- Splitting identity `log₂(a / c) = log₂(a / b) + log₂(b / c)` for positive reals. -/
lemma logb_div_eq_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.logb 2 (a / c) = Real.logb 2 (a / b) + Real.logb 2 (b / c) := by
  rw [← Real.logb_mul (div_pos ha hb).ne' (div_pos hb hc).ne', div_mul_div_cancel₀ hb.ne']

/-- Splitting identity `log₂(1 / b) = log₂(1 / a) + log₂(a / b)` for positive reals. -/
lemma logb_one_div_eq_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logb 2 (1 / b) = Real.logb 2 (1 / a) + Real.logb 2 (a / b) :=
  logb_div_eq_add one_pos ha hb

/-- For `0 < α ≤ 1`, `1 ≤ log₂(2 / α)`. -/
lemma one_le_logb_two_div {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1) :
    (1 : ℝ) ≤ Real.logb 2 (2 / α) := by
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two two_pos ((le_div_iff₀ hα_pos).mpr (by linarith))

/-- Pure `log₂` bound for a geometric density chain `(1 / 2) * (y / 2) ^ k ≤ x`. -/
lemma logb_div_le_of_pow_lb {c x y : ℝ} {k : ℕ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hlb : (1 / 2 : ℝ) * (y / 2) ^ k ≤ x) :
    Real.logb 2 (c / x) ≤ Real.logb 2 (2 * c) + (k : ℝ) * Real.logb 2 (2 / y) := by
  have hdiv : c / x ≤ (2 * c) * (2 / y) ^ k := by
    rw [div_le_iff₀ hx]
    have hcan : (2 * c) * (2 / y) ^ k * ((1 / 2 : ℝ) * (y / 2) ^ k) = c := by
      have h1 : (2 / y) ^ k * (y / 2) ^ k = 1 := by
        rw [← mul_pow, show (2 / y) * (y / 2) = 1 by field_simp [hy.ne'], one_pow]
      linear_combination c * h1
    exact hcan.symm.trans_le (mul_le_mul_of_nonneg_left hlb (by positivity))
  exact (Real.logb_le_logb_of_le one_lt_two (div_pos hc hx) hdiv).trans_eq
    (by rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow])

/-- Ratio upper bound `a / b ≤ 2 * c` from a half-scale lower bound `(1 / c) * a / 2 ≤ b`. -/
lemma div_le_two_mul_of_half_div_le {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hlo : (1 / c) * a / 2 ≤ b) : a / b ≤ 2 * c := by
  rw [div_le_iff₀ hb, show a = (2 * c) * ((1 / c) * a / 2) by field_simp [hc.ne']]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

/-- Binomial lower bound `8 ^ m ≤ (8 * m).choose m`. -/
lemma eight_pow_le_choose_eight_mul (m : ℕ) : 8 ^ m ≤ (8 * m).choose m := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos m)
  rw [mul_comm ((8 * m).choose m), ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, show 8 ^ m * m.factorial = ∏ i ∈ range m, (8 * (m - i)) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, card_range,
        ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => by
    have := mem_range.mp hi
    omega

/-- Conjugate-exponent identity `(α⁻¹ ^ q * α) ^ (1 / q) = (1 / α) ^ (1 / p)`. -/
lemma rpow_inv_mul_holder {α p q : ℝ} (hα : 0 < α) (hpq : p.HolderConjugate q) :
    (α⁻¹ ^ q * α) ^ (1 / q) = (1 / α) ^ (1 / p) := by
  have hinv_nn : (0 : ℝ) ≤ α⁻¹ := inv_nonneg.mpr hα.le
  rw [Real.mul_rpow (Real.rpow_nonneg hinv_nn q) hα.le, ← Real.rpow_mul hinv_nn,
    mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one]
  have hconj : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  calc α⁻¹ * α ^ (1 / q) = α ^ ((-1 : ℝ) + 1 / q) := by rw [Real.rpow_add hα, Real.rpow_neg_one]
    _ = (α ^ (-1 : ℝ)) ^ (1 / p) := by
        rw [← Real.rpow_mul hα.le]
        congr 1
        linarith
    _ = (1 / α) ^ (1 / p) := by rw [Real.rpow_neg_one, ← one_div]

/-- Even logarithmic exponent `p = 2 * ⌈log₂(2 / α)⌉` satisfies `2 ≤ p` and
`(1 / α) ^ (1 / p) ≤ √2`. -/
lemma rpow_one_div_le_sqrt_two {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1) :
    let p : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α))
    2 ≤ p ∧ (1 / α) ^ (1 / (p : ℝ)) ≤ Real.sqrt 2 := by
  dsimp only
  set p : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α))
  have hceil1 : 1 ≤ Nat.ceil (Real.logb 2 (2 / α)) := by
    exact_mod_cast (one_le_logb_two_div hα_pos hα_le1).trans (Nat.le_ceil _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by omega, ?_⟩
  rw [Real.sqrt_eq_rpow]
  have hα_ge : 1 / α ≤ (2 : ℝ) ^ ((p : ℝ) / 2) := by
    rw [show (p : ℝ) / 2 = (Nat.ceil (Real.logb 2 (2 / α)) : ℝ) by
      dsimp only [p]
      push_cast
      ring]
    exact (div_le_div_of_nonneg_right one_le_two hα_pos.le).trans
      ((Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)))
  refine (Real.rpow_le_rpow (by positivity) hα_ge (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul zero_le_two]
  congr 1
  field_simp [hp_pos.ne']

/-! ### `2`-Dilation and Regular Bohr Scale Helpers on `Vec n M` -/

private def halfMod (M : ℕ) : ZMod M := (((M + 1) / 2 : ℕ) : ZMod M)

private lemma two_mul_halfMod {M : ℕ} (hodd : Odd M) : (2 : ZMod M) * halfMod M = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  dsimp only [halfMod]
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega,
    show (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) by
        push_cast
        ring,
    Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

section VecOps

variable {n M : ℕ}

/-- Coordinatewise halving `x ↦ (1/2) x` on `Vec n M`. -/
def halfG (x : Vec n M) : Vec n M := fun i => halfMod M * x i

/-- Doubling map `x ↦ x + x` on `Vec n M`. -/
@[expose] def twiceG (x : Vec n M) : Vec n M := x + x

/-- `twiceG` is additive. -/
@[simp]
lemma twiceG_add (x y : Vec n M) : twiceG (x + y) = twiceG x + twiceG y := by
  dsimp only [twiceG]
  abel

private lemma halfG_twiceG (hodd : Odd M) (x : Vec n M) : halfG (twiceG x) = x := by
  ext i
  simp only [halfG, twiceG, Pi.add_apply, ← two_mul, ← mul_assoc, mul_comm (halfMod M) 2,
    two_mul_halfMod hodd, one_mul]

private lemma twiceG_halfG (hodd : Odd M) (x : Vec n M) : twiceG (halfG x) = x := by
  ext i
  simp only [halfG, twiceG, Pi.add_apply, ← two_mul, ← mul_assoc, two_mul_halfMod hodd, one_mul]

/-- `halfG` is injective for odd `M`. -/
lemma halfG_injective (hodd : Odd M) : Function.Injective (halfG (n := n) (M := M)) :=
  Function.LeftInverse.injective (twiceG_halfG hodd)

/-- `twiceG` is injective for odd `M`. -/
lemma twiceG_injective (hodd : Odd M) : Function.Injective (twiceG (n := n) (M := M)) :=
  Function.LeftInverse.injective (halfG_twiceG hodd)

private lemma innerG_halfG_left (γ x : Vec n M) : innerG (halfG γ) x = innerG γ (halfG x) :=
  sum_congr rfl fun _ _ => by
    dsimp only [halfG]
    ring

private lemma innerG_halfG_twiceG (hodd : Odd M) (γ x : Vec n M) :
    innerG (halfG γ) (twiceG x) = innerG γ x := by
  rw [innerG_halfG_left, halfG_twiceG hodd]

/-- Translation preserves `ThreeAPFree`. -/
lemma threeAPFree_image_sub {A : Finset (Vec n M)} (hfree : ThreeAPFree (A : Set (Vec n M)))
    (x₀ : Vec n M) : ThreeAPFree ((A.image (· - x₀) : Finset (Vec n M)) : Set (Vec n M)) := by
  convert hfree.vadd_set (a := -x₀) using 1
  ext y
  simp only [mem_coe, mem_image, Set.mem_vadd_set, vadd_eq_add, sub_eq_neg_add]

/-- Shift duality for relative density. -/
lemma dens_inter_image_sub (A B : Finset (Vec n M)) (x₀ : Vec n M) :
    dens (A.image (· - x₀) ∩ B) B = dens (A ∩ B.image (· + x₀)) B := by
  classical
  dsimp only [dens]
  congr 1
  exact_mod_cast (by
    rw [← card_image_of_injective (A.image (· - x₀) ∩ B) (add_left_injective x₀)]
    congr 1
    ext z
    simp only [mem_image, mem_inter]
    exact ⟨fun ⟨y, ⟨⟨a, ha, hay⟩, hyB⟩, hz⟩ => ⟨by rwa [← hz, ← hay, sub_add_cancel], y, hyB, hz⟩,
      fun ⟨hzA, y, hyB, hz⟩ => ⟨y, ⟨⟨z, hzA, by rw [← hz, add_sub_cancel_right]⟩, hyB⟩, hz⟩⟩)

variable [NeZero M]

/-- Exact `2`-dilation of a Bohr set: `twiceG '' bohr Γ ρ = bohr (halfG '' Γ) ρ`. -/
@[simp]
lemma image_twiceG_bohr (hodd : Odd M) (Γ : Finset (Vec n M)) (ρ : ℝ) :
    (bohr Γ ρ).image twiceG = bohr (Γ.image halfG) ρ := by
  ext y
  simp only [mem_image, mem_bohr]
  exact ⟨fun ⟨x, hx, hy⟩ δ ⟨γ, hγ, hδ⟩ => by
      rw [← hδ, ← hy, innerG_halfG_twiceG hodd]
      exact hx γ hγ,
    fun hy => ⟨halfG y, fun γ hγ => by
      have := hy (halfG γ) ⟨γ, hγ, rfl⟩
      rwa [innerG_halfG_left] at this, twiceG_halfG hodd y⟩⟩

/-- Regularity is preserved under `Γ ↦ Γ.image halfG`. -/
lemma isRegularBohr_image_halfG (hodd : Odd M) {Γ : Finset (Vec n M)} {ρ : ℝ}
    (hreg : IsRegularBohr Γ ρ) : IsRegularBohr (Γ.image halfG) ρ := by
  have hcard : (Γ.image halfG).card = Γ.card := card_image_of_injective _ (halfG_injective hodd)
  have hcb (r : ℝ) : (bohr (Γ.image halfG) r).card = (bohr Γ r).card := by
    rw [← image_twiceG_bohr hodd, card_image_of_injective _ (twiceG_injective hodd)]
  refine ⟨hreg.left, hreg.right.left, fun κ hκ => ?_⟩
  rw [hcard] at hκ ⊢
  simp only [hcb]
  exact hreg.right.right κ hκ

/-- `2`-dilation inclusion `bohr (Γ.image halfG) ρ ⊆ bohr Γ (2 * ρ)`. -/
lemma bohr_image_halfG_subset (hodd : Odd M) (Γ : Finset (Vec n M)) (ρ : ℝ) :
    bohr (Γ.image halfG) ρ ⊆ bohr Γ (2 * ρ) := fun u hu => mem_bohr.mpr fun γ hγ => by
  have hhalf := (mem_bohr.mp hu) (halfG γ) (mem_image_of_mem halfG hγ)
  have htwice : innerG γ u = innerG (halfG γ) u + innerG (halfG γ) u := by
    rw [← innerG_add_right]
    exact (innerG_halfG_twiceG hodd γ u).symm
  rw [htwice]
  exact (torusNorm_add_le _ _).trans (by linarith)

/-- Real cardinality of `bohr Γ ρ` is strictly positive for `0 ≤ ρ`. -/
lemma card_bohr_pos (Γ : Finset (Vec n M)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : ℝ) < ((bohr Γ ρ).card : ℝ) := Nat.cast_pos.mpr (bohr_nonempty Γ hρ).card_pos

/-- Standard Bourgain regularity parameter bounds for `η = c / (200 * maxRank Γ)` with
`0 ≤ c ≤ 2`. -/
lemma regularBohr_eta_bounds {α : Type*} (Γ : Finset α) {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    let η : ℝ := c / (200 * maxRank Γ)
    0 ≤ η ∧ η ≤ 1 / (100 * maxRank Γ) ∧ 200 * (Γ.card : ℝ) * η ≤ c ∧ η ≤ 1 := by
  dsimp only
  have hD_pos := maxRank_pos Γ
  have hD_ge1 := one_le_maxRank Γ
  refine ⟨by positivity,
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hc2, hD_pos]), ?_,
    (div_le_one (by positivity)).mpr (by nlinarith only [hc2, hD_ge1])⟩
  rw [show 200 * (Γ.card : ℝ) * (c / (200 * maxRank Γ)) = ((Γ.card : ℝ) / maxRank Γ) * c by
    field_simp [hD_pos.ne']]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hD_pos).mpr (card_le_maxRank Γ)) hc0).trans_eq
    (one_mul c)

/-- Unified regular-Bohr volume and two-sided shell bound for `δ ≤ (c / (200 * maxRank Γ)) * ρ`. -/
lemma regularBohr_card_add_sub_le {Γ : Finset (Vec n M)} {ρ δ c : ℝ} (hreg : IsRegularBohr Γ ρ)
    (hδ : 0 ≤ δ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hhi : δ ≤ (c / (200 * maxRank Γ)) * ρ) :
    ((bohr Γ (ρ + δ)).card : ℝ) ≤ (1 + c / 2) * ((bohr Γ ρ).card : ℝ) ∧
    ((bohr Γ (ρ + δ) \ bohr Γ (ρ - δ)).card : ℝ) ≤ c * ((bohr Γ ρ).card : ℝ) := by
  have hB_pos := card_bohr_pos Γ hreg.left.le
  obtain ⟨_, hη_reg, h200_le, _⟩ := regularBohr_eta_bounds Γ hc0 hc2
  set κ : ℝ := δ / ρ
  have hκ_nn : 0 ≤ κ := div_nonneg hδ hreg.left.le
  have hκ_hi : κ ≤ c / (200 * maxRank Γ) := (div_le_iff₀ hreg.left).mpr hhi
  have hrp := hreg.right.right κ (by
    rw [abs_of_nonneg hκ_nn]
    exact hκ_hi.trans hη_reg)
  have hrm := hreg.right.right (-κ) (by
    rw [abs_neg, abs_of_nonneg hκ_nn]
    exact hκ_hi.trans hη_reg)
  rw [show (1 + κ) * ρ = ρ + δ by
      dsimp only [κ]
      field_simp [hreg.left.ne'],
    abs_of_nonneg hκ_nn] at hrp
  rw [show (1 + -κ) * ρ = ρ - δ by
      dsimp only [κ]
      field_simp [hreg.left.ne']
      ring,
    abs_neg, abs_of_nonneg hκ_nn] at hrm
  have hsub : bohr Γ (ρ - δ) ⊆ bohr Γ (ρ + δ) := bohr_mono Γ (by linarith)
  have hsc : ((bohr Γ (ρ + δ) \ bohr Γ (ρ - δ)).card : ℝ) =
      ((bohr Γ (ρ + δ)).card : ℝ) - ((bohr Γ (ρ - δ)).card : ℝ) := by
    rw [card_sdiff, inter_eq_left.mpr hsub, Nat.cast_sub (card_le_card hsub)]
  have h100 : 100 * (Γ.card : ℝ) * κ * ((bohr Γ ρ).card : ℝ) ≤ (c / 2) * ((bohr Γ ρ).card : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hκ_hi (by positivity)).trans h200_le) hB_pos.le]
  constructor <;> linarith only [(abs_le.mp hrp).right, (abs_le.mp hrm).left, h100, hsc]

/-- Regular-Bohr `5 / 4` dilation volume bound. -/
lemma regularBohr_card_add_lt_five_fourth {Γ : Finset (Vec n M)} {ρ ρ' c : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hρ' : 0 < ρ') (hc : 0 < c)
    (hhi : c * ρ' ≤ (1 / (4 * 200 * maxRank Γ)) * ρ) :
    ((bohr Γ (ρ + c * ρ')).card : ℝ) < (5 / 4 : ℝ) * ((bohr Γ ρ).card : ℝ) := by
  have hB_pos := card_bohr_pos Γ hreg.left.le
  have hle := (regularBohr_card_add_sub_le hreg (mul_nonneg hc.le hρ'.le) (c := 1 / 4)
    (by norm_num) (by norm_num) (hhi.trans_eq (by ring))).left
  linarith

/-- Existence of a regular sub-Bohr scale in `[η * ρ / 2, η * ρ]` for
`η = 1 / (c * 200 * maxRank Γ)`. -/
lemma exists_regularBohr_div_mul_200 (Γ : Finset (Vec n M)) {ρ c : ℝ} (hreg : IsRegularBohr Γ ρ)
    (hc : 1 ≤ c) :
    let η : ℝ := 1 / (c * 200 * maxRank Γ)
    ∃ ρ', (η * ρ / 2 ≤ ρ' ∧ ρ' ≤ η * ρ) ∧ IsRegularBohr Γ ρ' := by
  dsimp only
  have hD_ge1 := one_le_maxRank Γ
  have hD_pos := maxRank_pos Γ
  have hη_le1 : 1 / (c * 200 * maxRank Γ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [hc, hD_ge1]
  exact exists_isRegularBohr Γ (mul_pos (one_div_pos.mpr (by positivity)) hreg.left)
    ((mul_le_of_le_one_left hreg.left.le hη_le1).trans hreg.right.left)

end VecOps

/-- Numeric helper: `(1 - 2^{-21}) * α < x` implies `(7 / 8) * α < x` for `α > 0`. -/
lemma seven_eighths_lt_of_one_sub_pow21 {α x : ℝ} (hα : 0 < α)
    (hx : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < x) : (7 / 8 : ℝ) * α < x :=
  (mul_lt_mul_of_pos_right (by norm_num : (7 / 8 : ℝ) < 1 - (2 : ℝ) ^ (-21 : ℤ)) hα).trans hx

end Cslib.Combinatorics.Additive.KelleyMeka
