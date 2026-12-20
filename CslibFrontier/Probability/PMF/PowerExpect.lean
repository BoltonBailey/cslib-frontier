/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power-Moment Jensen, Product, and Affine Unit-Score Expectation Bounds for `PMF`

Reusable real-valued expectation inequalities for bounded unit-interval scores (`0 ≤ f x ≤ 1`)
under discrete probability distributions `PMF α`, including iterated `2 ^ k` / `4 ^ r` Jensen
inequalities, 4-fold `PMF.iid` product-moment inequalities, and Boolean conjunction probabilities.

## Main results

* `Cslib.Probability.PMF.summable_toReal_mul_unit`: summability for real expectations of
  `[0, 1]`-valued scores.
* `Cslib.Probability.PMF.tsum_toReal_mul_le_affine_of_unit`: affine pointwise-on-support upper
  bound for unit-interval scores.
* `Cslib.Probability.PMF.pow_two_pow_tsum_le`, `Cslib.Probability.PMF.pow_four_pow_tsum_le`,
  `Cslib.Probability.PMF.pow_four_pow_bind_bool_le`,
  `Cslib.Probability.PMF.pow_four_pow_bind_bool_min_le`,
  `Cslib.Probability.PMF.pow_four_pow_bind_bool_le_expect`,
  `Cslib.Probability.PMF.sum_pow_four_pow_succ_le_iid_bool`: iterated `2 ^ k` and `4 ^ r` Jensen and
  4-ary i.i.d. product-splitting inequalities.
* `Cslib.Probability.PMF.toReal_bind_bool_and`, `Cslib.Probability.PMF.toReal_bind_and4`:
  Boolean-conjunction expectation helpers.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

/-- Any `[0, 1]`-valued score on `μ.support` is summable against `(μ x).toReal`. -/
theorem summable_toReal_mul_unit {α : Type*} (μ : PMF α) {f : α → ℝ}
    (hf0 : ∀ x ∈ μ.support, 0 ≤ f x) (hf1 : ∀ x ∈ μ.support, f x ≤ 1) :
    Summable fun x => (μ x).toReal * f x :=
  summable_toReal_mul_of_abs_le _ _ (C := 1) fun x hx =>
    (abs_of_nonneg (hf0 x hx)).trans_le (hf1 x hx)

/-- Affine pointwise-on-support expectation bound for `[0, 1]`-valued scores. -/
theorem tsum_toReal_mul_le_affine_of_unit {α : Type*} (μ : PMF α) {a b : ℝ} {f g : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (h : ∀ x ∈ μ.support, f x ≤ a + b * g x) :
    (∑' x, (μ x).toReal * f x) ≤ a + b * ∑' x, (μ x).toReal * g x :=
  tsum_toReal_mul_le_affine_of_support μ
    (summable_toReal_mul_unit μ (fun x _ => hf0 x) (fun x _ => hf1 x))
    (summable_toReal_mul_unit μ (fun x _ => hg0 x) (fun x _ => hg1 x)) h

/-- Iterated Jensen inequality `(E[g]) ^ (2 ^ k) ≤ E[g ^ (2 ^ k)]` for `g : α → [0, 1]`. -/
theorem pow_two_pow_tsum_le {α : Type*} (μ : PMF α) (k : ℕ) {g : α → ℝ}
    (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) :
    (∑' a, (μ a).toReal * g a) ^ (2 ^ k) ≤ ∑' a, (μ a).toReal * g a ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ (k + 1) = 2 ^ k * 2 by ring, pow_mul]
    have hsq := sq_tsum_toReal_mul_le μ (C := 1) (f := fun a => g a ^ (2 ^ k)) fun a _ =>
      (abs_of_nonneg (pow_nonneg (hg0 a) _)).trans_le (pow_le_one₀ (hg0 a) (hg1 a))
    exact (pow_le_pow_left₀ (pow_nonneg (tsum_nonneg fun a =>
      mul_nonneg ENNReal.toReal_nonneg (hg0 a)) _) ih 2).trans
      (hsq.trans_eq (tsum_congr fun a => by rw [← pow_mul]))

/-- Iterated `4 ^ r`-th-moment Jensen inequality `(E[g]) ^ (4 ^ r) ≤ E[g ^ (4 ^ r)]` for
`g : α → [0, 1]`. -/
theorem pow_four_pow_tsum_le {α : Type*} (μ : PMF α) (r : ℕ) {g : α → ℝ}
    (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) :
    (∑' a, (μ a).toReal * g a) ^ (4 ^ r) ≤ ∑' a, (μ a).toReal * g a ^ (4 ^ r) := by
  rw [show (4 : ℕ) ^ r = 2 ^ (2 * r) by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
  exact pow_two_pow_tsum_le μ (2 * r) hg0 hg1

private theorem pow_four_pow_tsum_le_add {α : Type*} (μ : PMF α) (k : ℕ) {f g : α → ℝ} {c : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (h : ∀ x ∈ μ.support, f x ^ (4 ^ k) ≤ g x + c) :
    (∑' x, (μ x).toReal * f x) ^ (4 ^ k) ≤ (∑' x, (μ x).toReal * g x) + c :=
  (pow_four_pow_tsum_le μ k hf0 hf1).trans <| by
    simpa only [one_mul, add_comm c] using tsum_toReal_mul_le_affine_of_unit μ (a := c) (b := 1)
      (f := fun x => f x ^ (4 ^ k)) (g := g)
      (fun x => pow_nonneg (hf0 x) _) (fun x => pow_le_one₀ (hf0 x) (hf1 x)) hg0 hg1
      fun x hx => by simpa only [one_mul, add_comm c] using h x hx

/-- Iterated `4 ^ k` Jensen bound for `PMF.bind` expectations over `PMF Bool` branches. -/
theorem pow_four_pow_bind_bool_le {α : Type*} (μ : PMF α) (k : ℕ)
    (f g : α → PMF Bool) {c : ℝ}
    (h : ∀ x ∈ μ.support, ((f x) true).toReal ^ (4 ^ k) ≤ ((g x) true).toReal + c) :
    (((μ.bind f) true).toReal) ^ (4 ^ k) ≤ ((μ.bind g) true).toReal + c := by
  rw [bind_apply_toReal_tsum, bind_apply_toReal_tsum]
  exact pow_four_pow_tsum_le_add μ k (fun _ => ENNReal.toReal_nonneg)
    (fun _ => toReal_apply_le_one _ true) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => toReal_apply_le_one _ true) h

/-- Capped `min 1 C ≤ err` form of `pow_four_pow_bind_bool_le`. -/
theorem pow_four_pow_bind_bool_min_le {α : Type*} (μ : PMF α) (k : ℕ)
    (f g : α → PMF Bool) {C err : ℝ} (hmin : min 1 C ≤ err)
    (h : ∀ x ∈ μ.support, ((f x) true).toReal ^ (4 ^ k) ≤ ((g x) true).toReal + C) :
    (((μ.bind f) true).toReal) ^ (4 ^ k) ≤ ((μ.bind g) true).toReal + err := by
  by_cases h1 : 1 ≤ C
  · exact (pow_le_one₀ ENNReal.toReal_nonneg (toReal_apply_le_one _ true)).trans
      (le_add_of_nonneg_of_le ENNReal.toReal_nonneg ((min_eq_left h1).symm.trans_le hmin))
  · exact pow_four_pow_bind_bool_le μ k f g fun x hx =>
      (h x hx).trans (add_le_add le_rfl ((min_eq_right (le_of_not_ge h1)).symm.trans_le hmin))

/-- Variable-slack form of `pow_four_pow_bind_bool_le` for `[0, 1]`-valued `c : α → ℝ`. -/
theorem pow_four_pow_bind_bool_le_expect {α : Type*} (μ : PMF α) (k : ℕ)
    (f g : α → PMF Bool) {c : α → ℝ}
    (hc0 : ∀ x ∈ μ.support, 0 ≤ c x) (hc1 : ∀ x ∈ μ.support, c x ≤ 1)
    (h : ∀ x ∈ μ.support, ((f x) true).toReal ^ (4 ^ k) ≤ ((g x) true).toReal + c x) :
    (((μ.bind f) true).toReal) ^ (4 ^ k) ≤
      ((μ.bind g) true).toReal + ∑' x, (μ x).toReal * c x := by
  rw [bind_apply_toReal_tsum, bind_apply_toReal_tsum]
  have hg := summable_toReal_mul_unit μ (f := fun x => ((g x) true).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) fun _ _ => toReal_apply_le_one _ true
  have hc := summable_toReal_mul_unit μ hc0 hc1
  refine (pow_four_pow_tsum_le μ k (fun _ => ENNReal.toReal_nonneg)
    (fun _ => toReal_apply_le_one _ true)).trans ((tsum_toReal_mul_mono_support μ
      (summable_toReal_mul_unit μ (fun _ _ => pow_nonneg ENNReal.toReal_nonneg _)
        fun _ _ => pow_le_one₀ ENNReal.toReal_nonneg (toReal_apply_le_one _ true))
      (by simpa only [mul_add] using hg.add hc) h).trans_eq ?_)
  simpa only [mul_add] using hg.tsum_add hc

/-- Probability that two independent Boolean experiments both output `true`. -/
theorem toReal_bind_bool_and (μ ν : PMF Bool) :
    ((μ.bind fun a => ν.bind fun b => PMF.pure (a && b)) true).toReal =
      (μ true).toReal * (ν true).toReal := by
  simpa only [id_eq, PMF.map_id, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (bind_and_apply_true μ ν id id)

/-- Probability that four independent Boolean experiments all output `true`. -/
theorem toReal_bind_and4 (b0 b1 b2 b3 : PMF Bool) :
    ((b0.bind fun x0 => b1.bind fun x1 => b2.bind fun x2 =>
      b3.bind fun x3 => PMF.pure (x0 && x1 && x2 && x3)) true).toReal =
      (b0 true).toReal * (b1 true).toReal * (b2 true).toReal * (b3 true).toReal := by
  rw [← toReal_bind_bool_and b0 b1, ← toReal_bind_bool_and _ b2, ← toReal_bind_bool_and _ b3]
  simp only [PMF.bind_bind, PMF.pure_bind]

private theorem prod4_sub_le {a b : Fin 4 → ℝ} {e : ℝ} (he : 0 ≤ e)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) (h : ∀ i, a i ≤ b i + e) :
    (∏ i : Fin 4, a i) ≤ (∏ i : Fin 4, b i) + 4 * e := by
  suffices ∀ s : Finset (Fin 4), (∏ i ∈ s, a i) ≤ (∏ i ∈ s, b i) + s.card * e by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    push_cast
    have hpa0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i _ => ha0 i
    have hpa1 : ∏ i ∈ s, a i ≤ 1 := Finset.prod_le_one₀ (fun i _ => ha0 i) (fun i _ => ha1 i)
    calc a x * ∏ i ∈ s, a i ≤ (b x + e) * ∏ i ∈ s, a i := mul_le_mul_of_nonneg_right (h x) hpa0
      _ = b x * ∏ i ∈ s, a i + e * ∏ i ∈ s, a i := add_mul _ _ _
      _ ≤ b x * (∏ i ∈ s, b i + s.card * e) + e * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ih (hb0 x)) (mul_le_mul_of_nonneg_left hpa1 he)
      _ ≤ b x * ∏ i ∈ s, b i + (s.card + 1) * e := by
          nlinarith [hb1 x, mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) he]

private theorem sum_pow_four_pow_succ_le_iid {α : Type*} [Fintype α] (μ : PMF α) (r : ℕ) {errR : ℝ}
    (herrR : 0 ≤ errR) {brRun brTree : α → ℝ}
    (hbr0 : ∀ x, 0 ≤ brRun x) (hbr1 : ∀ x, brRun x ≤ 1)
    (hbt0 : ∀ x, 0 ≤ brTree x) (hbt1 : ∀ x, brTree x ≤ 1)
    (hbranch : ∀ x, brRun x ^ (4 ^ r) ≤ brTree x + errR) :
    (∑ x : α, (μ x).toReal * brRun x) ^ (4 ^ (r + 1)) ≤
      (∑ f : Fin 4 → α, ((iid μ 4) f).toReal * ∏ i : Fin 4, brTree (f i)) + 4 * errR := by
  have hJ : (∑ x : α, (μ x).toReal * brRun x) ^ (4 ^ r) ≤
      ∑ x : α, (μ x).toReal * brRun x ^ (4 ^ r) := by
    simpa only [tsum_fintype] using pow_four_pow_tsum_le μ r hbr0 hbr1
  have hstep1 : (∑ x : α, (μ x).toReal * brRun x) ^ (4 ^ (r + 1)) ≤
      ∑ f : Fin 4 → α, ((iid μ 4) f).toReal * ∏ i, brRun (f i) ^ (4 ^ r) := by
    rw [show (4 : ℕ) ^ (r + 1) = 4 ^ r * 4 by ring, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg ENNReal.toReal_nonneg (hbr0 x)) _) hJ 4).trans_eq ?_
    rw [Finset.sum_pow', Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun f _ => by
      simp only [iid_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  refine hstep1.trans ((Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
    (prod4_sub_le herrR (fun i => pow_nonneg (hbr0 (f i)) _)
      (fun i => pow_le_one₀ (hbr0 (f i)) (hbr1 (f i))) (fun i => hbt0 (f i))
      (fun i => hbt1 (f i)) fun i => hbranch (f i)) ENNReal.toReal_nonneg).trans_eq ?_)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]

/-- For a finite-type distribution `μ`, lift a pointwise `4 ^ r` bound
`((brRun x) true).toReal ^ 4 ^ r ≤ ((brTree x) true).toReal + errR` on `PMF Bool` branch
families to a `4 ^ (r + 1)` bound against the 4-fold `iid` product of `brTree`, incurring
slack `4 * errR`. -/
theorem sum_pow_four_pow_succ_le_iid_bool {α : Type*} [Fintype α] (μ : PMF α) (r : ℕ)
    {errR : ℝ} (herrR : 0 ≤ errR) (brRun brTree : α → PMF Bool)
    (hbranch : ∀ x, ((brRun x) true).toReal ^ (4 ^ r) ≤ ((brTree x) true).toReal + errR) :
    (∑ x : α, (μ x).toReal * ((brRun x) true).toReal) ^ (4 ^ (r + 1)) ≤
      (∑ f : Fin 4 → α, ((iid μ 4) f).toReal *
        ∏ i : Fin 4, ((brTree (f i)) true).toReal) + 4 * errR :=
  sum_pow_four_pow_succ_le_iid μ r herrR
    (brRun := fun x => ((brRun x) true).toReal) (brTree := fun x => ((brTree x) true).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => toReal_apply_le_one _ true)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => toReal_apply_le_one _ true) hbranch

end Cslib.Probability.PMF
