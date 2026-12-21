/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Real-valued expectations and weighted $L^2$ geometry under discrete distributions

Basic calculus for finite real-valued expectations `expect p f = ∑ a, (p a).toReal * f a` and
infinite real-valued expectations `∑' a, (p a).toReal * f a` under `p : PMF α`, together with the
weighted inner product `PMF.inner`, $L^2(p)$ norm `PMF.l2Norm`, relative density `PMF.relDensity`,
Cauchy–Schwarz, and Jensen / triangle / positive-negative decomposition inequalities for bounded
scores.

## Main definitions

* `Cslib.Probability.PMF.expect`: real-valued expectation `∑ a, (p a).toReal * f a` under a finite
  `PMF`.
* `Cslib.Probability.PMF.inner`: $L^2(p)$ inner product `∑ a, (p a).toReal * (f a * g a)`.
* `Cslib.Probability.PMF.l2Norm`: $L^2(p)$ norm `√(expect p (fun a => f a ^ 2))`.
* `Cslib.Probability.PMF.relDensity`: relative density `(q a).toReal / (p a).toReal - 1`.

## Main results

* `Cslib.Probability.PMF.apply_eq_zero_of_support_subset`: support inclusion transfers zero mass.
* `Cslib.Probability.PMF.expect_const`, `.expect_add`, `.expect_sub`, `.expect_mul_const`,
  `.expect_sum`, `.expect_ite_const`: linearity and indicator laws for `expect`.
* `Cslib.Probability.PMF.sum_toReal_mul_const`, `.sum_toReal_mul_nonneg`,
  `.sum_toReal_mul_le_of_support`, `.le_sum_toReal_mul_of_support`, `.sum_toReal_mul_one_sub`,
  `.abs_sum_toReal_mul_le_of_support`: finite expectation bounds.
* `Cslib.Probability.PMF.inner_sq_le`, `.abs_inner_le_l2Norm`,
  `.expect_sub_eq_inner_relDensity`, `.inner_relDensity_self_eq`: weighted $L^2(p)$ Cauchy–Schwarz
  and expectation-difference identities.
* `Cslib.Probability.PMF.tsum_toReal_mul_nonneg`, `.tsum_toReal_mul_mono_support`,
  `.tsum_toReal_mul_le_of_support`, `.tsum_toReal_mul_affine`,
  `.tsum_toReal_mul_le_affine_of_support`: support-restricted monotonicity and affine laws for
  summable real scores on arbitrary types.
* `Cslib.Probability.PMF.summable_toReal_mul_of_abs_le`, `.abs_tsum_toReal_mul_le`,
  `.abs_tsum_toReal_mul_sub_le`, `.sq_tsum_toReal_mul_le`, `.tsum_toReal_mul_eq_pos_sub_neg`,
  `.tsum_toReal_mul_abs_eq_pos_add_neg`: summability, triangle, Jensen, and positive/negative-part
  identities for bounded real scores on arbitrary types.
* `Cslib.Probability.PMF.tsum_bind_toReal_mul`, `.tsum_map_toReal_mul`: finite-support tower law
  and pushforward identity for real expectations under `PMF.bind` and `PMF.map`.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators ENNReal

variable {α : Type*}

/-- If `q.support ⊆ p.support` and `p x = 0`, then `q x = 0`. -/
theorem apply_eq_zero_of_support_subset {p q : PMF α} (hsupp : q.support ⊆ p.support)
    {x : α} (hx : p x = 0) : q x = 0 :=
  (q.apply_eq_zero_iff x).mpr fun hmem => (p.apply_eq_zero_iff x).mp hx (hsupp hmem)

/-! ### Finite real expectations -/

/-- Expectation `∑ x, (p x).toReal * f x` of a real-valued function under a finite `PMF`. -/
@[expose] noncomputable def expect [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * f x

/-- The expectation of a constant function is that constant. -/
theorem expect_const [Fintype α] (p : PMF α) (c : ℝ) : expect p (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Additivity of finite `PMF` expectation. -/
theorem expect_add [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun x => f x + g x) = expect p f + expect p g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

/-- Finite `PMF` expectation preserves subtraction. -/
theorem expect_sub [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun x => f x - g x) = expect p f - expect p g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

/-- Pulling a right constant factor out of a finite `PMF` expectation. -/
theorem expect_mul_const [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    expect p (fun x => f x * c) = expect p f * c := by
  simp only [expect, Finset.sum_mul, mul_assoc]

/-- Finite `PMF` expectation commutes with finite sums. -/
theorem expect_sum {ι : Type*} [Fintype α] (s : Finset ι) (p : PMF α) (f : ι → α → ℝ) :
    expect p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect p (f i) :=
  (Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _).trans Finset.sum_comm

/-- Expectation of a scaled indicator function under a finite distribution. -/
theorem expect_ite_const [Fintype α] (p : PMF α) (q : α → Prop) [DecidablePred q] (c : ℝ) :
    expect p (fun x => if q x then c else 0) = (∑ x : α, if q x then (p x).toReal else 0) * c := by
  simp only [expect, Finset.sum_mul, mul_ite, mul_zero, ite_mul, zero_mul]

/-- The finite real expectation of a constant score is that constant. -/
theorem sum_toReal_mul_const [Fintype α] (p : PMF α) (c : ℝ) :
    ∑ a, (p a).toReal * c = c :=
  expect_const p c

/-- A real score nonnegative on `p.support` has nonnegative finite expectation. -/
theorem sum_toReal_mul_nonneg [Fintype α] (p : PMF α) {f : α → ℝ}
    (h : ∀ a ∈ p.support, 0 ≤ f a) :
    0 ≤ ∑ a, (p a).toReal * f a := by
  simpa only [mul_zero, Finset.sum_const_zero] using sum_toReal_mul_mono_support p h

/-- A real score bounded above by `c` on `p.support` has finite expectation at most `c`. -/
theorem sum_toReal_mul_le_of_support [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ p.support, f a ≤ c) :
    ∑ a, (p a).toReal * f a ≤ c :=
  (sum_toReal_mul_mono_support p h).trans_eq (sum_toReal_mul_const p c)

/-- A real score bounded below by `c` on `p.support` has finite expectation at least `c`. -/
theorem le_sum_toReal_mul_of_support [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ p.support, c ≤ f a) :
    c ≤ ∑ a, (p a).toReal * f a :=
  (sum_toReal_mul_const p c).symm.trans_le (sum_toReal_mul_mono_support p h)

/-- The finite real expectation of `1 - f` is one minus the expectation of `f`. -/
theorem sum_toReal_mul_one_sub [Fintype α] (p : PMF α) (f : α → ℝ) :
    ∑ a, (p a).toReal * (1 - f a) = 1 - ∑ a, (p a).toReal * f a := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal]

/-- A real score with `|f a| ≤ c` on `p.support` has finite expectation of absolute value
at most `c`. -/
theorem abs_sum_toReal_mul_le_of_support [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ p.support, |f a| ≤ c) :
    |∑ a, (p a).toReal * f a| ≤ c :=
  ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])).trans (sum_toReal_mul_le_of_support p h)

/-! ### Weighted $L^2$ inner product, norm, and relative density -/

/-- The $L^2(p)$ inner product `∑ x, (p x).toReal * (f x * g x)` weighted by `p`. -/
@[expose] protected noncomputable def inner [Fintype α] (p : PMF α) (f g : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * (f x * g x)

/-- The $L^2(p)$ norm `√(expect p (fun x => f x ^ 2))`. -/
@[expose] protected noncomputable def l2Norm [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  Real.sqrt (expect p (fun x => f x ^ 2))

/-- The relative density `(q x).toReal / (p x).toReal - 1` of `q` with respect to `p`. -/
@[expose] protected noncomputable def relDensity (p q : PMF α) (x : α) : ℝ :=
  (q x).toReal / (p x).toReal - 1

/-- The $L^2(p)$ self-inner-product equals the second moment `expect p (fun x => f x ^ 2)`. -/
theorem inner_self_eq_expect_sq [Fintype α] (p : PMF α) (f : α → ℝ) :
    PMF.inner p f f = expect p (fun x => f x ^ 2) := by
  simp only [PMF.inner, expect, sq]

/-- The $L^2(p)$ norm is nonnegative. -/
theorem l2Norm_nonneg [Fintype α] (p : PMF α) (f : α → ℝ) : 0 ≤ PMF.l2Norm p f :=
  Real.sqrt_nonneg _

/-- The square of the $L^2(p)$ norm is the second moment. -/
theorem l2Norm_sq [Fintype α] (p : PMF α) (f : α → ℝ) :
    PMF.l2Norm p f ^ 2 = expect p (fun x => f x ^ 2) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

/-- Characterization of unit $L^2(p)$ norm. -/
theorem l2Norm_eq_one_iff [Fintype α] (p : PMF α) (f : α → ℝ) :
    PMF.l2Norm p f = 1 ↔ expect p (fun x => f x ^ 2) = 1 :=
  ⟨fun h => by rw [← l2Norm_sq, h, one_pow], fun h => by rw [PMF.l2Norm, h, Real.sqrt_one]⟩

/-- Cauchy–Schwarz inequality in $L^2(p)$. -/
theorem inner_sq_le [Fintype α] (p : PMF α) (f g : α → ℝ) :
    PMF.inner p f g ^ 2 ≤ PMF.inner p f f * PMF.inner p g g := by
  have h (u v : α → ℝ) (x : α) :
      (√(p x).toReal * u x) * (√(p x).toReal * v x) = (p x).toReal * (u x * v x) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  simpa only [PMF.inner, sq, h] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => √(p x).toReal * f x) (fun x => √(p x).toReal * g x)

/-- Norm form of Cauchy–Schwarz in $L^2(p)$: `|⟨f, g⟩_p| ≤ ‖f‖_p · ‖g‖_p`. -/
theorem abs_inner_le_l2Norm [Fintype α] (p : PMF α) (f g : α → ℝ) :
    |PMF.inner p f g| ≤ PMF.l2Norm p f * PMF.l2Norm p g := by
  rw [PMF.l2Norm, PMF.l2Norm, ← Real.sqrt_mul (show 0 ≤ expect p (f · ^ 2) from
    sum_toReal_mul_nonneg p fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (by simpa only [inner_self_eq_expect_sq] using inner_sq_le p f g)

/-- Difference of expectations between `q` and `p` as an $L^2(p)$ inner product with the relative
density `PMF.relDensity p q`, assuming `q.support ⊆ p.support`. -/
theorem expect_sub_eq_inner_relDensity [Fintype α] {p q : PMF α}
    (hsupp : q.support ⊆ p.support) (g : α → ℝ) :
    expect q g - expect p g = PMF.inner p g (PMF.relDensity p q) := by
  simp only [expect, PMF.inner, PMF.relDensity, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => if hx : p x = 0 then by
    simp [hx, apply_eq_zero_of_support_subset hsupp hx]
  else by field_simp [(ENNReal.toReal_pos hx (p.apply_ne_top x)).ne']

/-- Squared $L^2(p)$ norm of the relative density equals the `p.support`-restricted sum
`∑ x, if p x = 0 then 0 else ((q x).toReal - (p x).toReal) ^ 2 / (p x).toReal` (which agrees with
the Pearson $\chi^2$ divergence when `q.support ⊆ p.support`). -/
theorem inner_relDensity_self_eq [Fintype α] (p q : PMF α) :
    PMF.inner p (PMF.relDensity p q) (PMF.relDensity p q) =
      ∑ x, if p x = 0 then 0 else ((q x).toReal - (p x).toReal) ^ 2 / (p x).toReal := by
  refine Finset.sum_congr rfl fun x _ => if hx : p x = 0 then by simp [hx] else by
    simp only [PMF.relDensity, hx, ↓reduceIte]
    field_simp [(ENNReal.toReal_pos hx (p.apply_ne_top x)).ne']

/-! ### Infinite (`tsum`) real expectations -/

private theorem toReal_mul_le_of_support (p : PMF α) {a : α} {x y : ℝ}
    (h : a ∈ p.support → x ≤ y) : (p a).toReal * x ≤ (p a).toReal * y := by
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h ha) ENNReal.toReal_nonneg
  · simp [(p.apply_eq_zero_iff a).mpr ha]

/-- Any score bounded in absolute value on `p.support` is summable against `(p a).toReal`. -/
theorem summable_toReal_mul_of_abs_le (p : PMF α) (f : α → ℝ) {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    Summable fun a => (p a).toReal * f a :=
  Summable.of_norm_bounded ((summable_toReal p).mul_right C) fun a => by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
      toReal_mul_le_of_support p (hC a)

/-- A real score nonnegative on `p.support` has nonnegative expectation on any ambient type. -/
theorem tsum_toReal_mul_nonneg (p : PMF α) {f : α → ℝ}
    (h : ∀ a ∈ p.support, 0 ≤ f a) :
    0 ≤ ∑' a, (p a).toReal * f a :=
  tsum_nonneg fun a => by simpa only [mul_zero] using toReal_mul_le_of_support p (h a)

/-- Summable real expectations are monotone under pointwise inequalities on `p.support`. -/
theorem tsum_toReal_mul_mono_support (p : PMF α) {f g : α → ℝ}
    (hf : Summable fun a => (p a).toReal * f a)
    (hg : Summable fun a => (p a).toReal * g a)
    (h : ∀ a ∈ p.support, f a ≤ g a) :
    ∑' a, (p a).toReal * f a ≤ ∑' a, (p a).toReal * g a :=
  hf.tsum_le_tsum (fun a => toReal_mul_le_of_support p (h a)) hg

/-- A summable real score bounded above by `c` on `p.support` has expectation at most `c`. -/
theorem tsum_toReal_mul_le_of_support (p : PMF α) {f : α → ℝ} {c : ℝ}
    (hf : Summable fun a => (p a).toReal * f a)
    (h : ∀ a ∈ p.support, f a ≤ c) :
    ∑' a, (p a).toReal * f a ≤ c :=
  (tsum_toReal_mul_mono_support p hf ((summable_toReal p).mul_right c) h).trans_eq
    (by rw [tsum_mul_right, tsum_toReal, one_mul])

/-- Affine linearity of real expectations on arbitrary types. -/
theorem tsum_toReal_mul_affine (p : PMF α) (a b : ℝ) {f : α → ℝ}
    (hf : Summable fun x => (p x).toReal * f x) :
    (∑' x, (p x).toReal * (a + b * f x)) = a + b * ∑' x, (p x).toReal * f x := by
  simpa only [mul_add, mul_left_comm _ b, tsum_mul_right, tsum_toReal, one_mul, tsum_mul_left] using
    ((summable_toReal p).mul_right a).tsum_add (hf.mul_left b)

/-- Pointwise affine upper bounds on `p.support` survive averaging over any discrete
distribution. -/
theorem tsum_toReal_mul_le_affine_of_support (p : PMF α) {a b : ℝ} {f g : α → ℝ}
    (hf : Summable fun x => (p x).toReal * f x)
    (hg : Summable fun x => (p x).toReal * g x)
    (h : ∀ x ∈ p.support, f x ≤ a + b * g x) :
    (∑' x, (p x).toReal * f x) ≤ a + b * ∑' x, (p x).toReal * g x := by
  refine (tsum_toReal_mul_mono_support p hf ?_ h).trans_eq (tsum_toReal_mul_affine p a b hg)
  simpa [mul_add, mul_left_comm _ b] using ((summable_toReal p).mul_right a).add (hg.mul_left b)

/-- Triangle inequality for the `tsum` real expectation of a score bounded on `p.support`. -/
theorem abs_tsum_toReal_mul_le (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    |∑' a, (p a).toReal * f a| ≤ ∑' a, (p a).toReal * |f a| := by
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
    norm_tsum_le_tsum_norm (f := fun a => (p a).toReal * f a) <| by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
        summable_toReal_mul_of_abs_le p (|f ·|) fun a ha => (abs_abs _).trans_le (hC a ha)

/-- Deviation of a bounded score's expectation from a constant `c` is bounded by the expected
absolute deviation `∑' a, (p a).toReal * |f a - c|`. -/
theorem abs_tsum_toReal_mul_sub_le (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) (c : ℝ) :
    |(∑' a, (p a).toReal * f a) - c| ≤ ∑' a, (p a).toReal * |f a - c| := by
  have hsub := tsum_toReal_mul_affine p (-c) 1 (summable_toReal_mul_of_abs_le p f hC)
  simp only [one_mul, neg_add_eq_sub] at hsub
  exact hsub ▸ abs_tsum_toReal_mul_le p (C := C + |c|) fun a ha => by
    linarith [abs_sub (f a) c, hC a ha]

/-- Jensen's inequality `E[f]² ≤ E[f²]` for a real score bounded on `p.support`. -/
theorem sq_tsum_toReal_mul_le (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    (∑' a, (p a).toReal * f a) ^ 2 ≤ ∑' a, (p a).toReal * f a ^ 2 := by
  set e := ∑' a, (p a).toReal * f a
  have hf2 : Summable fun a => (p a).toReal * -(f a ^ 2) :=
    summable_toReal_mul_of_abs_le p (fun a => -(f a ^ 2)) (C := C ^ 2) fun a ha => by
      simpa only [abs_neg, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hC a ha) 2
  have hle := tsum_toReal_mul_le_affine_of_support p (a := e ^ 2) (b := -2 * e) hf2
    (summable_toReal_mul_of_abs_le p f hC) fun a _ => by nlinarith [sq_nonneg (f a - e)]
  simp only [mul_neg, tsum_neg] at hle
  linarith

private theorem summable_toReal_mul_posPart (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) : Summable fun a => (p a).toReal * max (f a) 0 :=
  summable_toReal_mul_of_abs_le p (max (f ·) 0) fun a ha =>
    (abs_of_nonneg (le_max_right _ _)).trans_le <|
      (max_le (le_abs_self _) (abs_nonneg _)).trans (hC a ha)

/-- Positive-negative decomposition of the `tsum` expectation of a score bounded on `p.support`:
`E[f] = E[max f 0] - E[max (-f) 0]`. -/
theorem tsum_toReal_mul_eq_pos_sub_neg (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    ∑' a, (p a).toReal * f a =
      (∑' a, (p a).toReal * max (f a) 0) - ∑' a, (p a).toReal * max (-f a) 0 := by
  rw [← (summable_toReal_mul_posPart p hC).tsum_sub
    (summable_toReal_mul_posPart p (f := (-f ·)) fun a ha => (abs_neg _).trans_le (hC a ha))]
  exact tsum_congr fun a =>
    (congrArg ((p a).toReal * ·) (posPart_sub_negPart (f a)).symm).trans (mul_sub ..)

/-- Positive-negative decomposition of the `tsum` absolute expectation of a real score bounded on
`p.support`: `E[|f|] = E[max f 0] + E[max (-f) 0]`. -/
theorem tsum_toReal_mul_abs_eq_pos_add_neg (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    ∑' a, (p a).toReal * |f a| =
      (∑' a, (p a).toReal * max (f a) 0) + ∑' a, (p a).toReal * max (-f a) 0 := by
  rw [← (summable_toReal_mul_posPart p hC).tsum_add
    (summable_toReal_mul_posPart p (f := (-f ·)) fun a ha => (abs_neg _).trans_le (hC a ha))]
  exact tsum_congr fun a =>
    (congrArg ((p a).toReal * ·) (posPart_add_negPart (f a)).symm).trans (mul_add ..)

/-- Finite-support tower law for real expectations under `PMF.bind`: if `p.support` is finite and
every `f a` on `p.support` has finite support, then
`∑' b, ((p.bind f) b).toReal * g b = ∑' a, (p a).toReal * ∑' b, (f a b).toReal * g b`. -/
theorem tsum_bind_toReal_mul {β : Type*} (p : PMF α) (hp : p.support.Finite)
    (f : α → PMF β) (hf : ∀ a ∈ p.support, (f a).support.Finite) (g : β → ℝ) :
    ∑' b, ((p.bind f) b).toReal * g b =
      ∑' a, (p a).toReal * ∑' b, (f a b).toReal * g b := by
  classical
  have hfin : (p.bind f).support.Finite := (PMF.support_bind p f).symm ▸ hp.biUnion hf
  have htsum_s (φ : α → ℝ) : ∑' a, (p a).toReal * φ a = ∑ a ∈ hp.toFinset, (p a).toReal * φ a :=
    tsum_eq_sum fun a ha => by simp [(p.apply_eq_zero_iff a).mpr (mt hp.mem_toFinset.mpr ha)]
  have htsum_t (q : PMF β) (hq : ∀ b ∈ q.support, b ∈ hfin.toFinset) :
      ∑' b, (q b).toReal * g b = ∑ b ∈ hfin.toFinset, (q b).toReal * g b :=
    tsum_eq_sum fun b hb => by simp [(q.apply_eq_zero_iff b).mpr fun h => hb (hq b h)]
  rw [htsum_t (p.bind f) (fun _ => hfin.mem_toFinset.mpr), htsum_s]
  simp_rw [bind_apply_toReal_tsum, htsum_s, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a ha => by
    rw [← Finset.mul_sum, htsum_t (f a) fun _ hb => hfin.mem_toFinset.mpr <|
      (PMF.support_bind p f).symm ▸ Set.mem_biUnion (hp.mem_toFinset.mp ha) hb]

/-- Finite-support pushforward identity for real expectations under `PMF.map`: if `p.support` is
finite, then `∑' b, ((p.map f) b).toReal * g b = ∑' a, (p a).toReal * g (f a)`. -/
theorem tsum_map_toReal_mul {β : Type*} (p : PMF α) (hp : p.support.Finite)
    (f : α → β) (g : β → ℝ) :
    ∑' b, ((p.map f) b).toReal * g b = ∑' a, (p a).toReal * g (f a) := by
  refine (tsum_bind_toReal_mul p hp (PMF.pure ∘ f)
    (fun _ _ => by simp) g).trans (tsum_congr fun a => congrArg _ ?_)
  rw [Function.comp_apply, tsum_eq_single (f a) fun b hb => by simp [PMF.pure_apply, hb]]
  simp

end Cslib.Probability.PMF
