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
  ⟨fun _ => hS.choose, mem_piPow.mpr fun _ => hS.choose_spec⟩

/-- `dens A B` is nonnegative. -/
lemma dens_nonneg (A B : Finset α) : 0 ≤ dens A B :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `dens A B ≤ 1` when `A ⊆ B` and `B` is nonempty. -/
lemma dens_le_one {A B : Finset α} (hAB : A ⊆ B) (hB : B.Nonempty) : dens A B ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr hB.card_pos)).mpr (Nat.cast_le.mpr (card_le_card hAB))

/-- Strict positivity of `dens A B` implies `A.Nonempty`. -/
lemma nonempty_of_dens_pos {A B : Finset α} (h : 0 < dens A B) : A.Nonempty :=
  card_pos.mp (Nat.pos_of_ne_zero fun h0 => by simp [dens, h0] at h)

/-- `dens A B` is positive when `A` and `B` are nonempty. -/
lemma dens_pos {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) : 0 < dens A B :=
  div_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)

/-- Monotonicity of `dens` in its first argument. -/
lemma dens_mono_left {A₁ A₂ B : Finset α} (h : A₁ ⊆ A₂) : dens A₁ B ≤ dens A₂ B :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (Nat.cast_nonneg _)

private lemma expect_eq_avg (s : Finset ι) (f : ι → ℝ) : Finset.expect s f = avg s f := by
  rw [Finset.expect_eq_sum_div_card, avg, one_div_mul_eq_div]

/-- `avg` of a constant over a nonempty set equals that constant. -/
lemma avg_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  simpa only [expect_eq_avg] using Finset.expect_const hs c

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
  simpa only [expect_eq_avg] using Finset.expect_product' s t (fun a b => f (a, b))

/-- Double `avg` over `s × s` equals the double sum divided by `|s|^2`. -/
lemma avg_double_eq_div_sq (s : Finset ι) (f : ι → ι → ℝ) :
    avg s (fun a => avg s fun b => f a b) = (∑ a ∈ s, ∑ b ∈ s, f a b) / (s.card : ℝ) ^ 2 := by
  simp only [avg, one_div_mul_eq_div, ← sum_div, div_div, ← sq]

/-- `avg` commutes over two finite sets (Fubini). -/
lemma avg_comm (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ) :
    avg s (fun a => avg t fun b => f a b) = avg t (fun b => avg s fun a => f a b) := by
  simpa only [expect_eq_avg] using Finset.expect_comm (s := s) (t := t) (f := f)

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
    avg s f < c := (mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty hs h)
  (one_div_pos.mpr (Nat.cast_pos.mpr hs.card_pos))).trans_eq (avg_const hs c)

/-- Strict lower bound `c < avg s f` from a pointwise strict lower bound on nonempty `s`. -/
lemma const_lt_avg {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {c : ℝ} (h : ∀ i ∈ s, c < f i) :
    c < avg s f := (avg_const hs c).symm.trans_lt (mul_lt_mul_of_pos_left
  (sum_lt_sum_of_nonempty hs h) (one_div_pos.mpr (Nat.cast_pos.mpr hs.card_pos)))

/-- Pigeonhole principle for `avg`: if `c ≤ avg s f` then some `i ∈ s` satisfies `c ≤ f i`. -/
lemma exists_ge_of_avg_ge {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {c : ℝ} (h : c ≤ avg s f) :
    ∃ i ∈ s, c ≤ f i :=
  by_contra fun hno => h.not_gt (avg_lt_const hs fun i hi => lt_of_not_ge fun hc => hno ⟨i, hi, hc⟩)

/-- Strict pigeonhole principle for `avg`: if `c < avg s f` then some `i ∈ s` has `c < f i`. -/
lemma exists_gt_of_avg_gt {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {c : ℝ} (h : c < avg s f) :
    ∃ i ∈ s, c < f i :=
  by_contra fun hno => h.not_ge (avg_le_const hs fun i hi => le_of_not_gt fun hc => hno ⟨i, hi, hc⟩)

/-- Markov's inequality for `avg`: if `0 ≤ f` on `s` and `avg s f ≤ (1 / 2) * c` with `0 < c`,
then at least half of `s` satisfies `f i ≤ c`. -/
lemma card_filter_le_ge_half_of_avg_le {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {c : ℝ} (hc : 0 < c) (havg : avg s f ≤ (1 / 2 : ℝ) * c) [DecidablePred fun i => f i ≤ c] :
    (1 / 2 : ℝ) * (s.card : ℝ) ≤ ((s.filter fun i => f i ≤ c).card : ℝ) :=
  s.eq_empty_or_nonempty.elim (fun h => by simp [h]) fun hs => by
    rw [avg, one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos), mul_right_comm] at havg
    cast_linarith [le_of_mul_le_mul_right ((s.card_filter_mul_le_sum (fun i => ¬f i ≤ c) f hf
      fun _ _ h => (lt_of_not_ge h).le).trans havg) hc, s.card_filter_add_card_filter_not (f · ≤ c)]

/-! ### `Lᵖ`, Hölder, Minkowski, Jensen, and `log₂` Inequalities -/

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
  have hnn (u : ι → ℝ) : 0 ≤ ∑ i ∈ s, |u i| ^ p := sum_nonneg fun _ _ => by positivity
  simp only [avg, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 / (s.card : ℝ)) (hnn _), ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.Lp_add_le s f g hp) (by positivity)

/-- Jensen's inequality `|avg s f| ^ p ≤ avg s (|f| ^ p)` for natural exponents `p`. -/
lemma jensen_pow_avg {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (p : ℕ) :
    |avg s f| ^ p ≤ avg s (fun i => |f i| ^ p) :=
  (pow_le_pow_left₀ (abs_nonneg _) (abs_avg_le s f) p).trans <| by
    simpa only [avg, ← mul_sum] using Real.pow_arith_mean_le_arith_mean_pow s
      (fun _ => 1 / (s.card : ℝ)) (|f ·|) (fun _ _ => by positivity)
      (by simp [Nat.cast_ne_zero.mpr hs.card_pos.ne']) (fun _ _ => abs_nonneg _) p

/-- Lift a strict `Lᵖ` average lower bound `a ^ p < avg s (f ^ p)` to `L^q` for `1 ≤ p ≤ q`. -/
lemma power_mean_lift_gt {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {a : ℝ} (ha : 0 ≤ a) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hgt : a ^ p < avg s fun i => f i ^ p) : a ^ q < avg s fun i => f i ^ q := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ p) ^ ((q : ℝ) / p) = x ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_div_cancel₀ _ hp0.ne', Real.rpow_natCast]
  exact ((hpow a ha ▸ Real.rpow_lt_rpow (pow_nonneg ha p) hgt
    (div_pos (hp0.trans_le (Nat.cast_le.mpr hpq)) hp0)).trans_le (by
      simpa only [avg, ← mul_sum] using Real.rpow_arith_mean_le_arith_mean_rpow s
        (fun _ => 1 / (s.card : ℝ)) (fun i => f i ^ p) (fun _ _ => by positivity)
        (by simp [Nat.cast_ne_zero.mpr hs.card_pos.ne']) (fun i hi => pow_nonneg (hf i hi) p)
        ((one_le_div hp0).mpr (Nat.cast_le.mpr hpq)))).trans_eq
    (avg_congr fun i hi => hpow (f i) (hf i hi))

/-- Minkowski shift-removal: if `avg s ((f + c) ^ p) > (a + c) ^ p` for nonnegative `f, a, c`,
then `avg s (f ^ p) > a ^ p`. -/
lemma avg_pow_gt_of_add_const_gt {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {p : ℕ} (hp : 1 ≤ p)
    (hgt : (a + c) ^ p < avg s fun i => (f i + c) ^ p) : a ^ p < avg s fun i => f i ^ p := by
  have hp_ne : p ≠ 0 := by omega
  have hmink := minkowski_avg hs f (fun _ => c) (Nat.one_le_cast.mpr hp)
  simp only [avg_const hs, abs_of_nonneg hc, Real.rpow_natCast, one_div,
    Real.pow_rpow_inv_natCast hc hp_ne,
    avg_congr fun i hi => congrArg (· ^ p) (abs_of_nonneg (add_nonneg (hf i hi) hc)),
    avg_congr fun i hi => congrArg (· ^ p) (abs_of_nonneg (hf i hi))] at hmink
  exact Real.rpow_inv_natCast_pow (avg_nonneg fun i hi => pow_nonneg (hf i hi) p) hp_ne ▸
    pow_lt_pow_left₀ (by linarith [(Real.pow_rpow_inv_natCast (add_nonneg ha hc) hp_ne ▸
      Real.rpow_lt_rpow (by positivity) hgt (by positivity) :
        a + c < (avg s fun i => (f i + c) ^ p) ^ (p : ℝ)⁻¹)]) ha hp_ne

end BasicDefs

/-- Elementary inequality `log₂ x < x` for `x > 0`. -/
lemma logb_two_lt_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x < x := by
  rw [Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two)]
  nlinarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_div hx.ne' two_ne_zero ▸ Real.log_le_sub_one_of_pos (half_pos hx), hx]

/-- Elementary numeric bound `log₂ 200 < 8`. -/
lemma logb_200_lt_eight : Real.logb 2 200 < 8 :=
  (Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)).mpr (by norm_num)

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
  exact (Real.logb_le_logb_of_le one_lt_two (div_pos hc hx) ((div_le_iff₀ hx).mpr <|
    (show c = (2 * c) * (2 / y) ^ k * ((1 / 2 : ℝ) * (y / 2) ^ k) by
      rw [div_pow, div_pow]
      field_simp [hy.ne']).trans_le (mul_le_mul_of_nonneg_left hlb (by positivity)))).trans_eq
    (by rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow])

/-- Ratio upper bound `a / b ≤ 2 * c` from a half-scale lower bound `(1 / c) * a / 2 ≤ b`. -/
lemma div_le_two_mul_of_half_div_le {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hlo : (1 / c) * a / 2 ≤ b) : a / b ≤ 2 * c := by
  rw [div_le_iff₀ hb, show a = (2 * c) * ((1 / c) * a / 2) by field_simp [hc.ne']]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

/-- Binomial lower bound `8 ^ m ≤ (8 * m).choose m`. -/
lemma eight_pow_le_choose_eight_mul (m : ℕ) : 8 ^ m ≤ (8 * m).choose m :=
  Nat.le_of_mul_le_mul_right (by
    rw [mul_comm ((8 * m).choose m), ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range,
      show 8 ^ m = ∏ _ ∈ range m, 8 by simp, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => by grind) (Nat.factorial_pos m)

/-- Conjugate-exponent identity `(α⁻¹ ^ q * α) ^ (1 / q) = (1 / α) ^ (1 / p)`. -/
lemma rpow_inv_mul_holder {α p q : ℝ} (hα : 0 < α) (hpq : p.HolderConjugate q) :
    (α⁻¹ ^ q * α) ^ (1 / q) = (1 / α) ^ (1 / p) := by
  rw [Real.mul_rpow (by positivity) hα.le, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one, one_div α, Real.inv_rpow hα.le,
    ← Real.rpow_neg_one, ← Real.rpow_add hα, ← Real.rpow_neg hα.le]
  exact congrArg (α ^ ·) (by linarith [hpq.one_div_add_one_div])

/-- Even logarithmic exponent `p = 2 * ⌈log₂(2 / α)⌉` satisfies `2 ≤ p` and
`(1 / α) ^ (1 / p) ≤ √2`. -/
lemma rpow_one_div_le_sqrt_two {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1) :
    let p : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α))
    2 ≤ p ∧ (1 / α) ^ (1 / (p : ℝ)) ≤ Real.sqrt 2 := by
  have hk : 1 ≤ Nat.ceil (Real.logb 2 (2 / α)) :=
    Nat.one_le_cast.mp <| (one_le_logb_two_div hα_pos hα_le1).trans (Nat.le_ceil _)
  exact ⟨by omega, Real.sqrt_eq_rpow 2 ▸ ((Real.rpow_le_rpow (by positivity)
    ((div_le_div_of_nonneg_right one_le_two hα_pos.le).trans
      ((Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _))))
    (by positivity)).trans_eq <| (Real.rpow_mul zero_le_two ..).symm.trans <|
      congrArg ((2 : ℝ) ^ ·) (by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_one_div, mul_comm (2 : ℝ), div_mul_eq_div_div,
          div_self (Nat.cast_ne_zero.mpr (by omega))]))⟩

/-! ### `2`-Dilation and Regular Bohr Scale Helpers on `Vec n M` -/

private def halfMod (M : ℕ) : ZMod M := (((M + 1) / 2 : ℕ) : ZMod M)

private lemma two_mul_halfMod {M : ℕ} (hodd : Odd M) : (2 : ZMod M) * halfMod M = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  have : ((2 * (k + 1) : ℕ) : ZMod (2 * k + 1)) = 1 := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one]
  simpa [halfMod, show (2 * k + 1 + 1) / 2 = k + 1 by omega] using this

section VecOps

variable {n M : ℕ}

/-- Coordinatewise halving `x ↦ (1/2) x` on `Vec n M`. -/
def halfG (x : Vec n M) : Vec n M := fun i => halfMod M * x i

/-- Doubling map `x ↦ x + x` on `Vec n M`. -/
@[expose] def twiceG (x : Vec n M) : Vec n M := x + x

/-- `twiceG` is additive. -/
@[simp]
lemma twiceG_add (x y : Vec n M) : twiceG (x + y) = twiceG x + twiceG y :=
  add_add_add_comm x y x y

private lemma halfG_twiceG (hodd : Odd M) (x : Vec n M) : halfG (twiceG x) = x := funext fun _ => by
  simp only [halfG, twiceG, Pi.add_apply, ← two_mul, ← mul_assoc, mul_comm (halfMod M) 2,
    two_mul_halfMod hodd, one_mul]

private lemma twiceG_halfG (hodd : Odd M) (x : Vec n M) : twiceG (halfG x) = x := funext fun _ => by
  simp only [halfG, twiceG, Pi.add_apply, ← two_mul, ← mul_assoc, two_mul_halfMod hodd, one_mul]

/-- `halfG` is injective for odd `M`. -/
lemma halfG_injective (hodd : Odd M) : Function.Injective (halfG (n := n) (M := M)) :=
  Function.LeftInverse.injective (twiceG_halfG hodd)

/-- `twiceG` is injective for odd `M`. -/
lemma twiceG_injective (hodd : Odd M) : Function.Injective (twiceG (n := n) (M := M)) :=
  Function.LeftInverse.injective (halfG_twiceG hodd)

private lemma innerG_halfG_left (γ x : Vec n M) : innerG (halfG γ) x = innerG γ (halfG x) :=
  sum_congr rfl fun _ _ => (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

private lemma innerG_halfG_twiceG (hodd : Odd M) (γ x : Vec n M) :
    innerG (halfG γ) (twiceG x) = innerG γ x := by
  rw [innerG_halfG_left, halfG_twiceG hodd]

/-- Translation preserves `ThreeAPFree`. -/
lemma threeAPFree_image_sub {A : Finset (Vec n M)} (hfree : ThreeAPFree (A : Set (Vec n M)))
    (x₀ : Vec n M) : ThreeAPFree ((A.image (· - x₀) : Finset (Vec n M)) : Set (Vec n M)) := by
  convert hfree.vadd_set (a := -x₀) using 1
  exact Set.ext fun _ => by
    simp only [mem_coe, mem_image, Set.mem_vadd_set, vadd_eq_add, sub_eq_neg_add]

/-- Shift duality for relative density. -/
lemma dens_inter_image_sub (A B : Finset (Vec n M)) (x₀ : Vec n M) :
    dens (A.image (· - x₀) ∩ B) B = dens (A ∩ B.image (· + x₀)) B := by
  classical
  exact congrArg (fun k : ℕ => (k : ℝ) / (B.card : ℝ)) <|
    (card_image_of_injective _ (add_left_injective x₀)).symm.trans <|
      congrArg card (Finset.ext fun _ => by simp [sub_eq_iff_eq_add])

variable [NeZero M]

/-- Exact `2`-dilation of a Bohr set: `twiceG '' bohr Γ ρ = bohr (halfG '' Γ) ρ`. -/
@[simp]
lemma image_twiceG_bohr (hodd : Odd M) (Γ : Finset (Vec n M)) (ρ : ℝ) :
    (bohr Γ ρ).image twiceG = bohr (Γ.image halfG) ρ := Finset.ext fun y => by
  simp only [mem_image, mem_bohr]
  exact ⟨fun ⟨x, hx, hy⟩ _ ⟨γ, hγ, hδ⟩ => hδ ▸ hy ▸ innerG_halfG_twiceG hodd γ x ▸ hx γ hγ,
    fun hy => ⟨halfG y, fun γ hγ => innerG_halfG_left γ y ▸ hy _ ⟨γ, hγ, rfl⟩,
      twiceG_halfG hodd y⟩⟩

/-- Regularity is preserved under `Γ ↦ Γ.image halfG`. -/
lemma isRegularBohr_image_halfG (hodd : Odd M) {Γ : Finset (Vec n M)} {ρ : ℝ}
    (hreg : IsRegularBohr Γ ρ) : IsRegularBohr (Γ.image halfG) ρ := by
  simpa only [IsRegularBohr, card_image_of_injective _ (halfG_injective hodd),
    fun r => (card_image_of_injective _ (twiceG_injective hodd)).symm.trans
      (congrArg card (image_twiceG_bohr hodd Γ r))] using hreg

/-- `2`-dilation inclusion `bohr (Γ.image halfG) ρ ⊆ bohr Γ (2 * ρ)`. -/
lemma bohr_image_halfG_subset (hodd : Odd M) (Γ : Finset (Vec n M)) (ρ : ℝ) :
    bohr (Γ.image halfG) ρ ⊆ bohr Γ (2 * ρ) := fun u hu => mem_bohr.mpr fun γ hγ =>
  (innerG_halfG_twiceG hodd γ u ▸ innerG_add_right (halfG γ) u u ▸ torusNorm_add_le _ _).trans
    (by linarith [mem_bohr.mp hu (halfG γ) (mem_image_of_mem halfG hγ)])

/-- Real cardinality of `bohr Γ ρ` is strictly positive for `0 ≤ ρ`. -/
lemma card_bohr_pos (Γ : Finset (Vec n M)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : ℝ) < ((bohr Γ ρ).card : ℝ) := Nat.cast_pos.mpr (bohr_nonempty Γ hρ).card_pos

/-- Standard Bourgain regularity parameter bounds for `η = c / (200 * maxRank Γ)` with
`0 ≤ c ≤ 2`. -/
lemma regularBohr_eta_bounds {α : Type*} (Γ : Finset α) {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    let η : ℝ := c / (200 * maxRank Γ)
    0 ≤ η ∧ η ≤ 1 / (100 * maxRank Γ) ∧ 200 * (Γ.card : ℝ) * η ≤ c ∧ η ≤ 1 :=
  have hD := maxRank_pos Γ
  ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith),
    (mul_div_assoc' (200 * (Γ.card : ℝ)) c (200 * maxRank Γ)).symm ▸
      (div_le_iff₀ (by positivity)).mpr (by nlinarith only [card_le_maxRank Γ, hc0]),
    (div_le_one (by positivity)).mpr (by nlinarith [one_le_maxRank Γ])⟩

/-- Unified regular-Bohr volume and two-sided shell bound for `δ ≤ (c / (200 * maxRank Γ)) * ρ`. -/
lemma regularBohr_card_add_sub_le {Γ : Finset (Vec n M)} {ρ δ c : ℝ} (hreg : IsRegularBohr Γ ρ)
    (hδ : 0 ≤ δ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hhi : δ ≤ (c / (200 * maxRank Γ)) * ρ) :
    ((bohr Γ (ρ + δ)).card : ℝ) ≤ (1 + c / 2) * ((bohr Γ ρ).card : ℝ) ∧
    ((bohr Γ (ρ + δ) \ bohr Γ (ρ - δ)).card : ℝ) ≤ c * ((bohr Γ ρ).card : ℝ) := by
  obtain ⟨_, hη_reg, h200, _⟩ := regularBohr_eta_bounds Γ hc0 hc2
  have hκ : |δ / ρ| ≤ c / (200 * maxRank Γ) :=
    (abs_of_nonneg (div_nonneg hδ hreg.1.le)).trans_le ((div_le_iff₀ hreg.1).mpr hhi)
  have hrp := hreg.2.2 (δ / ρ) (hκ.trans hη_reg)
  have hrm := hreg.2.2 (-(δ / ρ)) ((abs_neg _).trans_le (hκ.trans hη_reg))
  simp only [add_mul, sub_mul, one_mul, div_mul_cancel₀ δ hreg.1.ne', ← sub_eq_add_neg,
    abs_neg] at hrp hrm
  have h100 : 100 * (Γ.card : ℝ) * |δ / ρ| ≤ c / 2 := by
    nlinarith only [h200, hκ, Nat.cast_nonneg (α := ℝ) Γ.card]
  have hsub : bohr Γ (ρ - δ) ⊆ bohr Γ (ρ + δ) := bohr_mono Γ (by linarith)
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  constructor <;>
    nlinarith only [(abs_le.mp hrp).2, (abs_le.mp hrm).1, h100, (card_bohr_pos Γ hreg.1.le).le]

/-- Regular-Bohr `5 / 4` dilation volume bound. -/
lemma regularBohr_card_add_lt_five_fourth {Γ : Finset (Vec n M)} {ρ ρ' c : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hρ' : 0 < ρ') (hc : 0 < c)
    (hhi : c * ρ' ≤ (1 / (4 * 200 * maxRank Γ)) * ρ) :
    ((bohr Γ (ρ + c * ρ')).card : ℝ) < (5 / 4 : ℝ) * ((bohr Γ ρ).card : ℝ) := by
  linarith only [card_bohr_pos Γ hreg.1.le, (regularBohr_card_add_sub_le hreg (by positivity)
    (c := 1 / 4) (by norm_num) (by norm_num) (hhi.trans_eq (by ring))).1]

/-- Existence of a regular sub-Bohr scale in `[η * ρ / 2, η * ρ]` for
`η = 1 / (c * 200 * maxRank Γ)`. -/
lemma exists_regularBohr_div_mul_200 (Γ : Finset (Vec n M)) {ρ c : ℝ} (hreg : IsRegularBohr Γ ρ)
    (hc : 1 ≤ c) :
    let η : ℝ := 1 / (c * 200 * maxRank Γ)
    ∃ ρ', (η * ρ / 2 ≤ ρ' ∧ ρ' ≤ η * ρ) ∧ IsRegularBohr Γ ρ' :=
  have hD := one_le_maxRank Γ
  exists_isRegularBohr Γ (mul_pos (one_div_pos.mpr (by positivity)) hreg.1)
    ((mul_le_of_le_one_left hreg.1.le ((div_le_one (by positivity)).mpr (by nlinarith))).trans
      hreg.2.1)

end VecOps

/-- Numeric helper: `(1 - 2^{-21}) * α < x` implies `(7 / 8) * α < x` for `α > 0`. -/
lemma seven_eighths_lt_of_one_sub_pow21 {α x : ℝ} (hα : 0 < α)
    (hx : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < x) : (7 / 8 : ℝ) * α < x :=
  (mul_lt_mul_of_pos_right (by norm_num : (7 / 8 : ℝ) < 1 - (2 : ℝ) ^ (-21 : ℤ)) hα).trans hx

end Cslib.Combinatorics.Additive.KelleyMeka
