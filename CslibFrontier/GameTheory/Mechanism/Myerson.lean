/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.SingleParameter
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.MeasureTheory.Integral.DyadicThresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Myerson's Lemma

Myerson's Lemma characterizes DSIC mechanisms in single-parameter environments
([Roughgarden2013CS364A], Lecture 3, Theorem 4.3; [Myerson1981]):

* (a) an allocation rule is implementable if and only if it is monotone;
* (b) for a monotone allocation rule there is exactly one payment rule making it DSIC with a
  bidder who bids `0` paying `0`;
* (c) that payment rule is `pᵢ(b) = bᵢ xᵢ(b) − ∫₀^{bᵢ} xᵢ(z, b₋ᵢ) dz`.

We prove the lemma for arbitrary monotone allocation rules, not only piecewise-constant or
differentiable ones: the integral is Mathlib's interval integral, and monotone functions are
interval integrable. Roughgarden states the formula as `∫₀^{bᵢ} z · x'ᵢ(z, b₋ᵢ) dz`
(Lecture 3, (7)), or as a sum over jumps for piecewise-constant rules (Lecture 3, (6)); the form
used here is the integration-by-parts version, which needs no differentiability.

The uniqueness proof makes Roughgarden's limiting argument precise. DSIC gives the payment
difference sandwich `z (x(y) − x(z)) ≤ p(y) − p(z) ≤ y (x(y) − x(z))` (Lecture 3, (4)); in terms
of the truthful utility `u(v) = v x(v) − p(v)` and the integral `I(v) = ∫₀^v x`, both `u(y) − u(z)`
and `I(y) − I(z)` lie in `[(y − z) x(z), (y − z) x(y)]`. Summing over a uniform partition of
`[0, b]` into `N` pieces bounds `|(u − I)(b) − (u − I)(0)|` by `b (x(b) − x(0)) / N`, so `u − I` is
constant on `[0, b]`.

## Main definitions

* `SingleParameter.myersonPayment`: the payment formula `bᵢ xᵢ(b) − ∫₀^{bᵢ} xᵢ(z, b₋ᵢ) dz`.
* `SingleParameter.myerson`: the mechanism pairing an allocation rule with this payment rule.

## Main results

* `SingleParameter.IsTruthfulOn.utility_sub_utility_eq_integral`,
  `SingleParameter.isTruthfulOn_of_utility_sub_utility_eq_integral`: one-dimensional envelope /
  payment identity and its converse on arbitrary intervals `[a, b] ⊆ s`.
* `SingleParameter.Mechanism.IsDSIC.payment_eq`: the payment identity: every DSIC payment rule is
  `pᵢ(b) = pᵢ(0, b₋ᵢ) + myersonPayment x b i` on nonnegative bid profiles.
* `SingleParameter.myerson_isDSIC`: monotone allocation rules are DSIC with Myerson's payments.
* `SingleParameter.isImplementable_iff_isMonotone`: Myerson's Lemma (a).
* `SingleParameter.Mechanism.IsDSIC.payment_eq_myersonPayment`: Myerson's Lemma (b) and (c).
* `SingleParameter.myerson_isNormalized`, `SingleParameter.utility_myerson`,
  `SingleParameter.myerson_isIR`, `SingleParameter.myersonPayment_nonneg`,
  `SingleParameter.myersonPayment_le`: the Myerson mechanism is normalized, and a truthful
  bidder's utility is `∫₀^{bᵢ} xᵢ`, so the mechanism is individually rational when allocations are
  nonnegative. For monotone rules `0 ≤ pᵢ(b)`, and `pᵢ(b) ≤ bᵢ xᵢ(b)` when a zero bid gets a
  nonnegative allocation (Lecture 3, (1)).

## References

* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
* [T. Roughgarden, *Twenty Lectures on Algorithmic Game Theory*][Roughgarden2016]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
-/

open MeasureTheory intervalIntegral Filter Topology

public section

namespace Cslib.GameTheory.SingleParameter

variable {ι : Type*} [DecidableEq ι]

/-- **Myerson's payment formula** ([Roughgarden2013CS364A], Lecture 3, Theorem 4.3 (c)):
`pᵢ(b) = bᵢ xᵢ(b) − ∫₀^{bᵢ} xᵢ(z, b₋ᵢ) dz`. -/
@[expose] noncomputable def myersonPayment (x : (ι → ℝ) → ι → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  b i * x b i - ∫ z in (0 : ℝ)..b i, x (Function.update b i z) i

/-- The mechanism pairing the allocation rule `x` with Myerson's payment formula. -/
@[expose] noncomputable def myerson (x : (ι → ℝ) → ι → ℝ) : Mechanism ι := ⟨x, myersonPayment x⟩

/-! ### The one-dimensional argument -/

/-- If `|φ y − φ z| ≤ (y − z)(f y − f z)` whenever `a ≤ z ≤ y ≤ b`, then `φ b = φ a`: summing
over a uniform partition of `[a, b]` into `N` pieces telescopes to
`|φ b − φ a| ≤ (b − a)(f b − f a) / N`. -/
theorem eq_of_abs_sub_le_mul_sub {φ f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ z y, a ≤ z → z ≤ y → y ≤ b → |φ y - φ z| ≤ (y - z) * (f y - f z)) :
    φ b = φ a := by
  have key (N : ℕ) (hN : 0 < N) : |φ b - φ a| ≤ (b - a) * (f b - f a) / N := by
    set d := (b - a) / N
    have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.2 hab) (by positivity)
    let t (k : ℕ) : ℝ := a + k * d
    have htN : t N = b := by simp only [t, d]; field_simp; ring
    have hstep (k : ℕ) : t (k + 1) - t k = d := by simp only [t]; push_cast; ring
    calc |φ b - φ a| = |∑ k ∈ Finset.range N, (φ (t (k + 1)) - φ (t k))| := by
          rw [Finset.sum_range_sub (fun k => φ (t k)), htN]
          simp only [t, Nat.cast_zero, zero_mul, add_zero]
      _ ≤ ∑ k ∈ Finset.range N, |φ (t (k + 1)) - φ (t k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, d * (f (t (k + 1)) - f (t k)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Finset.mem_range.1 hk
          have := h (t k) (t (k + 1))
            (by simp only [t]; linarith [mul_nonneg (Nat.cast_nonneg k) hd0])
            (by linarith [hstep k]) (by rw [← htN]; simp only [t]; gcongr)
          rwa [hstep k] at this
      _ = d * (f b - f a) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => f (t k)), htN]
          simp only [t, Nat.cast_zero, zero_mul, add_zero]
      _ = (b - a) * (f b - f a) / N := by simp only [d]; ring
  exact sub_eq_zero.1 <| abs_nonpos_iff.1 <|
    ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _)
      (eventually_atTop.2 ⟨1, key⟩)

/-- **One-dimensional envelope / payment identity on a closed interval `[a, b] ⊆ s`**:
if `(X, P)` is incentive compatible on `s` and `[a, b] ⊆ s`, then the truthful utility difference
satisfies `(b * X b - P b) - (a * X a - P a) = ∫ t in a..b, X t`. -/
theorem IsTruthfulOn.utility_sub_utility_eq_integral {X P : ℝ → ℝ} {s : Set ℝ}
    (hT : IsTruthfulOn X P s) {a b : ℝ} (hab : a ≤ b) (hs : Set.Icc a b ⊆ s) :
    (b * X b - P b) - (a * X a - P a) = ∫ t in a..b, X t := by
  have hX : MonotoneOn X (Set.Icc a b) := hT.monotoneOn.mono hs
  have hconst := eq_of_abs_sub_le_mul_sub (φ := fun v => (v * X v - P v) - ∫ t in a..v, X t)
    (f := X) hab fun z y haz hzy hyb => by
      have h1 := hT y (hs ⟨haz.trans hzy, hyb⟩) z (hs ⟨haz, hzy.trans hyb⟩)
      have h2 := hT z (hs ⟨haz, hzy.trans hyb⟩) y (hs ⟨haz.trans hzy, hyb⟩)
      obtain ⟨hI1, hI2⟩ := (hX.mono (Set.Icc_subset_Icc haz hyb)).intervalIntegral_bounds hzy
      have hsplit := integral_add_adjacent_intervals (μ := volume)
        (Set.uIcc_of_le haz ▸ hX.mono
          (Set.Icc_subset_Icc_right (hzy.trans hyb))).intervalIntegrable
        (Set.uIcc_of_le hzy ▸ hX.mono (Set.Icc_subset_Icc haz hyb)).intervalIntegrable
      rw [← hsplit, abs_le]
      constructor <;> nlinarith
  simp only [intervalIntegral.integral_same, sub_zero] at hconst
  linarith

/-- **One-dimensional sufficiency**: if `X` is monotone on an order-connected set `s` and the
truthful utility difference equals `∫ t in a..b, X t` on every `[a, b] ⊆ s`, then `(X, P)` is
incentive compatible on `s`. -/
theorem isTruthfulOn_of_utility_sub_utility_eq_integral {X P : ℝ → ℝ} {s : Set ℝ}
    (hX : MonotoneOn X s) (hs : s.OrdConnected)
    (hU : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → (b * X b - P b) - (a * X a - P a) = ∫ t in a..b, X t) :
    IsTruthfulOn X P s := by
  intro v hv w hw
  rcases le_total w v with hwv | hvw
  · have h1 := ((hX.mono (hs.out hw hv)).intervalIntegral_bounds hwv).1
    linarith [hU w hw v hv hwv]
  · have h2 := ((hX.mono (hs.out hv hw)).intervalIntegral_bounds hvw).2
    linarith [hU v hv w hw hvw]

/-! ### Myerson's Lemma -/

/-- **Payment identity.** Every DSIC payment rule agrees with Myerson's formula up to the payment
`pᵢ(0, b₋ᵢ)` of a zero bid: `pᵢ(b) = pᵢ(0, b₋ᵢ) + bᵢ xᵢ(b) − ∫₀^{bᵢ} xᵢ(z, b₋ᵢ) dz` on every
nonnegative bid profile. -/
theorem Mechanism.IsDSIC.payment_eq {M : Mechanism ι} (hM : M.IsDSIC) (i : ι) {b : ι → ℝ}
    (hb : 0 ≤ b) :
    M.payment b i = M.payment (Function.update b i 0) i + myersonPayment M.allocation b i := by
  have hU := (hM.isTruthfulOn i hb).utility_sub_utility_eq_integral (a := 0) (hb i) fun _ ht => ht.1
  simp only [Function.update_eq_self, zero_mul, zero_sub, myersonPayment] at hU ⊢
  linarith

/-- **Myerson's Lemma, sufficiency** ([Roughgarden2013CS364A], Lecture 3, Theorem 4.3 (a), "if",
and (c)): a monotone allocation rule is DSIC with Myerson's payments. The proof is the "proof by
picture" of Lecture 3, Figure 2, for arbitrary monotone rules. -/
theorem myerson_isDSIC {x : (ι → ℝ) → ι → ℝ} (hx : IsMonotone x) : (myerson x).IsDSIC := by
  intro i b v hb hv
  have hX := hx i b hb
  have hT := isTruthfulOn_of_utility_sub_utility_eq_integral
    (P := fun z => myersonPayment x (Function.update b i z) i) hX Set.ordConnected_Ici
    fun a ha c hc hac => by
      have hsplit := integral_add_adjacent_intervals (μ := volume)
        (Set.uIcc_of_le ha ▸ hX.mono (Set.ordConnected_Ici.out le_rfl ha)).intervalIntegrable
        (Set.uIcc_of_le hac ▸ hX.mono (Set.ordConnected_Ici.out ha hc)).intervalIntegrable
      simp only [myersonPayment, Function.update_self, Function.update_idem]
      linarith
  simpa only [myerson, Mechanism.utility, Function.update_eq_self] using hT v hv (b i) (hb i)

/-- **Myerson's Lemma (a)** ([Roughgarden2013CS364A], Lecture 3, Theorem 4.3 (a)): an allocation
rule is implementable if and only if it is monotone. -/
theorem isImplementable_iff_isMonotone {x : (ι → ℝ) → ι → ℝ} :
    IsImplementable x ↔ IsMonotone x :=
  ⟨IsImplementable.isMonotone, fun hx => ⟨myersonPayment x, myerson_isDSIC hx⟩⟩

/-- **Myerson's Lemma (b), (c)** ([Roughgarden2013CS364A], Lecture 3, Theorem 4.3 (b), (c)): a
DSIC mechanism in which a zero bid pays zero charges exactly Myerson's payments on every
nonnegative bid profile. Together with `myerson_isDSIC` and `myerson_isNormalized`, the payment
rule extending a monotone allocation rule to a normalized DSIC mechanism is unique. -/
theorem Mechanism.IsDSIC.payment_eq_myersonPayment {M : Mechanism ι} (hM : M.IsDSIC)
    (hN : M.IsNormalized) (i : ι) {b : ι → ℝ} (hb : 0 ≤ b) :
    M.payment b i = myersonPayment M.allocation b i := by
  rw [hM.payment_eq i hb, hN i b hb, zero_add]

/-- Myerson's payments charge a zero bid nothing. -/
theorem myerson_isNormalized (x : (ι → ℝ) → ι → ℝ) : (myerson x).IsNormalized := by
  intro i b _
  simp only [myerson, myersonPayment, Function.update_self, zero_mul,
    intervalIntegral.integral_same, sub_zero]

/-- Under Myerson's payments a truthful bidder's utility is the area `∫₀^{bᵢ} xᵢ(z, b₋ᵢ) dz` under
its allocation curve. -/
theorem utility_myerson (x : (ι → ℝ) → ι → ℝ) (i : ι) (b : ι → ℝ) :
    (myerson x).utility i (b i) b = ∫ z in (0 : ℝ)..b i, x (Function.update b i z) i := by
  simp only [Mechanism.utility, myerson, myersonPayment]
  ring

/-- With nonnegative allocations, Myerson's mechanism is individually rational. -/
theorem myerson_isIR {x : (ι → ℝ) → ι → ℝ} (hx0 : ∀ b, 0 ≤ b → 0 ≤ x b) :
    (myerson x).IsIR := by
  intro i b hb
  rw [utility_myerson]
  exact intervalIntegral.integral_nonneg (hb i) fun z hz =>
    hx0 _ (update_nonneg hb i hz.1) i

/-- For a monotone allocation rule, Myerson's payments are nonnegative
([Roughgarden2013CS364A], Lecture 3, (1)). -/
theorem myersonPayment_nonneg {x : (ι → ℝ) → ι → ℝ} (hx : IsMonotone x) {b : ι → ℝ}
    (hb : 0 ≤ b) (i : ι) : 0 ≤ myersonPayment x b i := by
  have h2 := (((hx i b hb).mono (Set.ordConnected_Ici.out le_rfl (hb i))).intervalIntegral_bounds
    (hb i)).2
  rw [Function.update_eq_self, sub_zero] at h2
  simp only [myersonPayment]
  linarith

/-- For a monotone allocation rule, Myerson's payments never exceed the bid times the allocation
([Roughgarden2013CS364A], Lecture 3, (1)), when a zero bid gets a nonnegative allocation. -/
theorem myersonPayment_le {x : (ι → ℝ) → ι → ℝ} (hx : IsMonotone x) {b : ι → ℝ}
    (hb : 0 ≤ b) (i : ι) (hx0 : 0 ≤ x (Function.update b i 0) i) :
    myersonPayment x b i ≤ b i * x b i := by
  have h1 := (((hx i b hb).mono (Set.ordConnected_Ici.out le_rfl (hb i))).intervalIntegral_bounds
    (hb i)).1
  simp only [myersonPayment, sub_zero] at h1 ⊢
  linarith [mul_nonneg (hb i) hx0]

end Cslib.GameTheory.SingleParameter
