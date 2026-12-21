/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quasipolynomial growth bounds on natural-valued functions

`Cslib.QuasipolynomiallyBounded f` expresses that `f(n) ≤ 2 ^ (a * (Nat.log 2 (n + 2) + 1) ^ p)`
for fixed natural numbers `a, p` and all `n : ℕ`. Shifting the logarithm argument by `2` and adding
`1` keeps the base strictly positive at `n = 0, 1` without side conditions.

The closure lemmas establish closure under polynomial growth, constants, sums, products, fixed
powers, and composition with quasipolynomial circuit-size envelopes
`n ↦ 2 ^ (c * (Nat.log 2 (f n + 2)) ^ k + c)`, together with eventual dominance by any stretched
exponential `2 ^ Nat.nthRoot r n` (`r > 0`).

## Main definitions

* `Cslib.QuasipolynomiallyBounded`: quasipolynomial growth `2 ^ (O((log₂(n + 2) + 1) ^ p))`.
* `Cslib.quasipolyBound`: concrete 1-parameter diagonal schedule
  `2 ^ (k * (⌊log₂(n + 2)⌋ + 1) ^ k)` for `QuasipolynomiallyBounded`.
* `Cslib.QuasiPolyBound`: for one number, the bound `a ≤ 2 ^ u ^ e`. With `u ≥ 2` these bounds are
  closed under sums, products and powers by raising the exponent, so no constants need to be
  tracked.

## Main results

* `Cslib.PolynomiallyBounded.exists_le_two_pow_log`, `Cslib.succ_pow_le_two_pow_two_mul_log`:
  polynomial bounds in terms of `2 ^ O(log₂(n + 2))`.
* `Cslib.eventually_mul_two_pow_mul_log_pow_le`, `Cslib.exists_mul_two_pow_log_pow_ge`:
  absorbing multiplicative constants and linear exponent factors into `2 ^ (log₂(n + 2)) ^ (k + 1)`.
* `Cslib.QuasipolynomiallyBounded.of_polynomiallyBounded`,
  `Cslib.QuasipolynomiallyBounded.const`, `Cslib.QuasipolynomiallyBounded.add`,
  `Cslib.QuasipolynomiallyBounded.mul`, `Cslib.QuasipolynomiallyBounded.pow`,
  `Cslib.QuasipolynomiallyBounded.comp_two_pow_log_pow`: closure rules.
* `Cslib.QuasipolynomiallyBounded.eventually_le_two_pow_log_pow`: eventual absorption into
  `2 ^ (log₂(n + 2)) ^ k`.
* `Cslib.eventually_two_pow_polylog_le_two_pow_nthRoot`,
  `Cslib.QuasipolynomiallyBounded.eventually_le_two_pow_nthRoot`: eventual dominance by
  `2 ^ Nat.nthRoot r n` for every `r > 0`.
* `Cslib.QuasipolynomiallyBounded.of_le`,
  `Cslib.QuasipolynomiallyBounded.comp`: closure under pointwise domination and under composition;
  `Cslib.QuasipolynomiallyBounded.exists_monotone`: a monotone bound of the same kind.
* `Cslib.QuasipolynomiallyBounded.exists_le_two_pow_log_succ`,
  `Cslib.QuasipolynomiallyBounded.of_le_two_pow_log_succ`: the bound with `log₂ n` in place of
  `log₂ (n + 2)`, in both directions.
* `Cslib.QuasipolynomiallyBounded.exists_le_mul_two_pow_nthRoot`: a multiple of
  `2 ^ Nat.nthRoot r n` bounds the function at every `n`.
* `Cslib.quasipolyBound_mono`, `Cslib.QuasipolynomiallyBounded.exists_le_quasipolyBound`:
  monotonicity and pointwise absorption into the 1-parameter schedule `quasipolyBound`.
-/

public section

namespace Cslib

open Filter

/-- A natural-valued function is quasipolynomially bounded when
`f n ≤ 2 ^ (a * (log₂(n + 2) + 1) ^ p)` for fixed `a, p : ℕ` and all `n : ℕ`. -/
@[expose] def QuasipolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ a p : ℕ, ∀ n, f n ≤ 2 ^ (a * (Nat.log 2 (n + 2) + 1) ^ p)

/-- Every polynomial power `(n + 1) ^ d` is bounded by `2 ^ (2 * d * Nat.log 2 (n + 2))`. -/
theorem succ_pow_le_two_pow_two_mul_log (n d : ℕ) :
    (n + 1) ^ d ≤ 2 ^ (2 * d * Nat.log 2 (n + 2)) := by
  have h1 : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos Nat.one_lt_two (by omega)
  have h2 : n + 1 ≤ 2 ^ (2 * Nat.log 2 (n + 2)) :=
    ((Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega))
  simpa only [← pow_mul, mul_right_comm] using Nat.pow_le_pow_left h2 d

/-- Every polynomially bounded function is bounded by `2 ^ (c * Nat.log 2 (n + 2) + c)` for a
fixed `c : ℕ`. -/
theorem PolynomiallyBounded.exists_le_two_pow_log {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c : ℕ, ∀ n, f n ≤ 2 ^ (c * Nat.log 2 (n + 2) + c) := by
  obtain ⟨c, k, hle⟩ := polynomiallyBounded_iff_le.1 hf
  refine ⟨c + 2 * k, fun n => (hle n).trans ?_⟩
  exact ((Nat.mul_le_mul Nat.lt_two_pow_self.le (succ_pow_le_two_pow_two_mul_log n k)).trans_eq
    (pow_add 2 _ _).symm).trans (Nat.pow_le_pow_right Nat.two_pos (by nlinarith))

/-- `log₂ (n + 2) ≤ log₂ n + 1`. -/
theorem log_add_two_le (n : ℕ) : Nat.log 2 (n + 2) ≤ Nat.log 2 n + 1 := by
  have := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have := Nat.lt_two_pow_self (n := Nat.log 2 n + 1)
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by grind [Nat.pow_succ]))

/-- Eventual absorption: any `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` is eventually bounded by
`2 ^ ((Nat.log 2 (n + 2)) ^ (k + 1))`. -/
theorem eventually_mul_two_pow_mul_log_pow_le (c d k : ℕ) :
    ∀ᶠ n in atTop, c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ 2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) := by
  filter_upwards [eventually_ge_atTop (2 ^ (c + d + 1))] with n hn
  have hlog : c + d + 1 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
  have h1 : 1 ≤ (Nat.log 2 (n + 2)) ^ k := Nat.one_le_pow k _ (by omega)
  refine Nat.mul_pow_le_pow_of_add_le le_rfl ?_
  rw [pow_succ]
  nlinarith [Nat.le_mul_of_pos_right c h1]

private theorem exists_le_mul_two_pow_of_eventually {f e : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, f n ≤ 2 ^ e n) : ∃ C, ∀ n, f n ≤ C * 2 ^ e n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨(Finset.range N).sup f + 1, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · nlinarith [Finset.le_sup (f := f) (Finset.mem_range.2 hn), Nat.one_le_two_pow (n := e n)]
  · exact (hN n hn).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- Uniform absorption: any `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` is bounded at every `n` by
`C * 2 ^ ((Nat.log 2 (n + 2)) ^ (k + 1))`. -/
theorem exists_mul_two_pow_log_pow_ge (c d k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ,
      c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ C * 2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) :=
  exists_le_mul_two_pow_of_eventually (eventually_mul_two_pow_mul_log_pow_le c d k)

private theorem mul_log_add_two_succ_pow_le (a n k : ℕ) :
    a * (Nat.log 2 (n + 2) + 1) ^ k ≤ a * 2 ^ k * (Nat.log 2 (n + 2)) ^ k := by
  have := Nat.log_pos Nat.one_lt_two (by omega : 2 ≤ n + 2)
  exact (Nat.mul_le_mul_left a ((Nat.pow_le_pow_left (by omega) k).trans_eq (mul_pow ..))).trans_eq
    (mul_assoc ..).symm

private theorem pow_log_mono_params {a a' p p' n : ℕ} (ha : a ≤ a') (hp : p ≤ p') :
    2 ^ (a * (Nat.log 2 (n + 2) + 1) ^ p) ≤ 2 ^ (a' * (Nat.log 2 (n + 2) + 1) ^ p') :=
  Nat.pow_le_pow_right Nat.two_pos
    (Nat.mul_le_mul ha (Nat.pow_le_pow_right (Nat.succ_pos _) hp))

/-- Concrete 1-parameter quasipolynomial schedule `2 ^ (k * (⌊log₂(n + 2)⌋ + 1) ^ k)`: the
diagonal witness family (`a = p = k`) for `Cslib.QuasipolynomiallyBounded`, complementary to the
per-number predicate `Cslib.QuasiPolyBound`. -/
@[expose] def quasipolyBound (k n : ℕ) : ℕ :=
  2 ^ (k * (Nat.log 2 (n + 2) + 1) ^ k)

/-- `quasipolyBound k` is monotone in `n`. -/
theorem quasipolyBound_mono (k : ℕ) : Monotone (quasipolyBound k) := fun _ _ hxy =>
  Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left k
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (Nat.add_le_add_right hxy 2))) k))

/-- Every quasipolynomially bounded function is pointwise bounded by `quasipolyBound k` for some
`k`. -/
theorem QuasipolynomiallyBounded.exists_le_quasipolyBound {f : ℕ → ℕ}
    (hf : QuasipolynomiallyBounded f) : ∃ k : ℕ, ∀ n : ℕ, f n ≤ quasipolyBound k n :=
  let ⟨a, p, ha⟩ := hf
  ⟨max a p, fun n => (ha n).trans (pow_log_mono_params (le_max_left a p) (le_max_right a p))⟩

namespace QuasipolynomiallyBounded

/-- Every quasipolynomially bounded function is eventually bounded by
`2 ^ (Nat.log 2 (n + 2)) ^ k` for some `k`. -/
theorem eventually_le_two_pow_log_pow {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) :
    ∃ k : ℕ, ∀ᶠ n in atTop, f n ≤ 2 ^ (Nat.log 2 (n + 2)) ^ k := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨p + 1, ?_⟩
  filter_upwards [eventually_mul_two_pow_mul_log_pow_le 1 (a * 2 ^ p) p] with n hn
  exact (ha n).trans ((Nat.pow_le_pow_right Nat.two_pos (mul_log_add_two_succ_pow_le a n p)).trans
    (by simpa only [one_mul] using hn))

/-- Every polynomially bounded function is quasipolynomially bounded. -/
theorem of_polynomiallyBounded {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    QuasipolynomiallyBounded f :=
  let ⟨c, hle⟩ := hf.exists_le_two_pow_log
  ⟨c, 1, fun n => by simpa only [pow_one, mul_add, mul_one] using hle n⟩

/-- Constant functions are quasipolynomially bounded. -/
theorem const (C : ℕ) : QuasipolynomiallyBounded (fun _ => C) :=
  of_polynomiallyBounded (by fun_prop)

/-- Pointwise sums of quasipolynomially bounded functions are quasipolynomially bounded. -/
theorem add {f g : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (hg : QuasipolynomiallyBounded g) :
    QuasipolynomiallyBounded (fun n => f n + g n) := by
  rcases hf, hg with ⟨⟨af, pf, hfa⟩, ⟨ag, pg, hga⟩⟩
  exact ⟨af + ag + 1, max pf pg, fun n => Nat.add_le_two_pow_add_add_one_mul
    (Nat.one_le_pow _ _ (Nat.succ_pos _))
    ((hfa n).trans (pow_log_mono_params le_rfl (le_max_left _ _)))
    ((hga n).trans (pow_log_mono_params le_rfl (le_max_right _ _)))⟩

/-- Pointwise products of quasipolynomially bounded functions are quasipolynomially bounded. -/
theorem mul {f g : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (hg : QuasipolynomiallyBounded g) :
    QuasipolynomiallyBounded (fun n => f n * g n) := by
  rcases hf, hg with ⟨⟨af, pf, hfa⟩, ⟨ag, pg, hga⟩⟩
  exact ⟨af + ag, max pf pg, fun n => Nat.mul_le_two_pow_add_mul
    ((hfa n).trans (pow_log_mono_params le_rfl (le_max_left _ _)))
    ((hga n).trans (pow_log_mono_params le_rfl (le_max_right _ _)))⟩

/-- Fixed powers of quasipolynomially bounded functions are quasipolynomially bounded. -/
theorem pow {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (e : ℕ) :
    QuasipolynomiallyBounded (fun n => (f n) ^ e) := by
  obtain ⟨a, p, ha⟩ := hf
  exact ⟨a * e, p, fun n =>
    (Nat.pow_le_pow_left (ha n) e).trans_eq (by rw [← Nat.pow_mul, Nat.mul_right_comm])⟩

/-- Composing a quasipolynomial circuit-size envelope `m ↦ 2 ^ (cE * (log₂(m + 2)) ^ kE + cE)` with
a quasipolynomially bounded function remains quasipolynomially bounded. -/
theorem comp_two_pow_log_pow {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (cE kE : ℕ) :
    QuasipolynomiallyBounded (fun n => 2 ^ (cE * (Nat.log 2 (f n + 2)) ^ kE + cE)) := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨cE * (a + 1) ^ kE + cE, p * kE, fun n => Nat.pow_le_pow_right Nat.two_pos ?_⟩
  set L := Nat.log 2 (n + 2) + 1
  have hlog : Nat.log 2 (f n + 2) ≤ a * L ^ p + 1 := by
    simpa only [Nat.log_pow Nat.one_lt_two] using
      (log_add_two_le (f n)).trans (Nat.add_le_add_right (Nat.log_mono_right (ha n)) 1)
  have h1 : Nat.log 2 (f n + 2) ≤ (a + 1) * L ^ p := by nlinarith [Nat.one_le_pow p L (by omega)]
  nlinarith [Nat.pow_le_pow_mul_pow_of_le_mul_pow h1 kE, Nat.one_le_pow (p * kE) L (by omega)]

end QuasipolynomiallyBounded

/-- Every quasipolynomial bound `2 ^ (C * (log₂(n + 2) + 1) ^ K)` is eventually dominated by
`2 ^ Nat.nthRoot r n` for any `r > 0`. -/
theorem eventually_two_pow_polylog_le_two_pow_nthRoot {r : ℕ} (hr : 0 < r) (C K : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      2 ^ (C * (Nat.log 2 (n + 2) + 1) ^ K) ≤ 2 ^ Nat.nthRoot r n := by
  filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 K
    (K := (C + 1 : ℝ)) (by positivity) (by positivity : (0 : ℝ) < (r : ℝ)⁻¹)] with n hln
  refine Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ).mp ?_))
  push_cast at hln ⊢
  nlinarith [one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))))
    (n := K), Real.rpow_lt_natCast_nthRoot_add_one r n hr.ne']

/-- Every quasipolynomially bounded function is eventually at most `2 ^ Nat.nthRoot r n` for any
`r > 0`. -/
theorem QuasipolynomiallyBounded.eventually_le_two_pow_nthRoot {f : ℕ → ℕ}
    (hf : QuasipolynomiallyBounded f) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, f n ≤ 2 ^ Nat.nthRoot r n :=
  let ⟨a, p, ha⟩ := hf
  (eventually_two_pow_polylog_le_two_pow_nthRoot hr a p).mono fun n hn => (ha n).trans hn

namespace QuasipolynomiallyBounded

/-- A function below a quasipolynomially bounded function is quasipolynomially bounded. -/
theorem of_le {f g : ℕ → ℕ} (hg : QuasipolynomiallyBounded g) (h : ∀ n, f n ≤ g n) :
    QuasipolynomiallyBounded f :=
  hg.elim fun a ⟨q, hga⟩ => ⟨a, q, fun n => (h n).trans (hga n)⟩

/-- A quasipolynomially bounded function is below a monotone quasipolynomially bounded one. -/
theorem exists_monotone {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) :
    ∃ t : ℕ → ℕ, Monotone t ∧ QuasipolynomiallyBounded t ∧ ∀ n, f n ≤ t n :=
  let ⟨k, hk⟩ := hf.exists_le_quasipolyBound
  ⟨quasipolyBound k, quasipolyBound_mono k, ⟨k, k, fun _ => le_rfl⟩, hk⟩

/-- A quasipolynomial bound with the logarithm of `n` rather than of `n + 2`:
`f n ≤ 2 ^ (c * (log₂ n + 1) ^ k)` for some `c` and `k`. -/
theorem exists_le_two_pow_log_succ {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) :
    ∃ c k : ℕ, ∀ n, f n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ k) := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨a * 2 ^ p, p, fun n => (ha n).trans (Nat.pow_le_pow_right Nat.two_pos ?_)⟩
  have h : (Nat.log 2 (n + 2) + 1) ^ p ≤ 2 ^ p * (Nat.log 2 n + 1) ^ p :=
    (Nat.pow_le_pow_left (by linarith [log_add_two_le n]) p).trans_eq (mul_pow ..)
  exact (Nat.mul_le_mul_left a h).trans_eq (mul_assoc ..).symm

/-- The converse of `exists_le_two_pow_log_succ`. -/
theorem of_le_two_pow_log_succ {f : ℕ → ℕ} {c k : ℕ}
    (h : ∀ n, f n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ k)) : QuasipolynomiallyBounded f :=
  ⟨c, k, fun n => (h n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right n 2))) k)))⟩

/-- A quasipolynomially bounded function of a quasipolynomially bounded one is quasipolynomially
bounded. -/
theorem comp {f g : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (hg : QuasipolynomiallyBounded g) :
    QuasipolynomiallyBounded fun n => f (g n) :=
  let ⟨a, k, ha⟩ := hf
  of_le (comp_two_pow_log_pow hg (a * 2 ^ k) k) fun n => (ha (g n)).trans <|
    Nat.pow_le_pow_right Nat.two_pos ((mul_log_add_two_succ_pow_le a (g n) k).trans
      (Nat.le_add_right _ _))

/-- A quasipolynomially bounded function is below a multiple of `2 ^ Nat.nthRoot r n` at every
`n`, for every `r > 0`. -/
theorem exists_le_mul_two_pow_nthRoot {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) {r : ℕ}
    (hr : 0 < r) : ∃ C, ∀ n, f n ≤ C * 2 ^ Nat.nthRoot r n :=
  exists_le_mul_two_pow_of_eventually (hf.eventually_le_two_pow_nthRoot hr)

end QuasipolynomiallyBounded

/-- `QuasiPolyBound u a e` says `a ≤ 2 ^ u ^ e`: `a` is quasi-polynomial of degree `e` in `u`. -/
@[expose] def QuasiPolyBound (u a e : ℕ) : Prop := a ≤ 2 ^ u ^ e

namespace QuasiPolyBound

variable {u a b e e₁ e₂ : ℕ}

/-- Twice the larger of two powers of `u ≥ 2` is below the next power. -/
private theorem pow_max_facts (hu : 2 ≤ u) (e₁ e₂ : ℕ) :
    u ^ e₁ ≤ u ^ max e₁ e₂ ∧ u ^ e₂ ≤ u ^ max e₁ e₂ ∧
      2 * u ^ max e₁ e₂ ≤ u ^ (max e₁ e₂ + 1) :=
  ⟨Nat.pow_le_pow_right (by omega) (le_max_left _ _),
    Nat.pow_le_pow_right (by omega) (le_max_right _ _),
    (Nat.mul_le_mul_right _ hu).trans_eq (by rw [Nat.pow_succ, Nat.mul_comm])⟩

/-- Raising the exponent preserves a bound. -/
theorem mono (hu : 2 ≤ u) (h : QuasiPolyBound u a e₁) (he : e₁ ≤ e₂) :
    QuasiPolyBound u a e₂ :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) he))

/-- A product of bounded numbers is bounded. -/
theorem mul (hu : 2 ≤ u) (ha : QuasiPolyBound u a e₁) (hb : QuasiPolyBound u b e₂) :
    QuasiPolyBound u (a * b) (max e₁ e₂ + 1) := by
  obtain ⟨h1, h2, h3⟩ := pow_max_facts hu e₁ e₂
  exact ((Nat.mul_le_mul ha hb).trans_eq (pow_add 2 _ _).symm).trans
    (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- A sum of bounded numbers is bounded. -/
theorem add (hu : 2 ≤ u) (ha : QuasiPolyBound u a e₁) (hb : QuasiPolyBound u b e₂) :
    QuasiPolyBound u (a + b) (max e₁ e₂ + 1) := by
  obtain ⟨h1, h2, h3⟩ := pow_max_facts hu e₁ e₂
  have h4 : 1 ≤ u ^ max e₁ e₂ := Nat.one_le_pow _ _ (by omega)
  exact (Nat.add_le_two_pow_max_succ ha hb).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- A power of a bounded number is bounded. -/
theorem pow (hu : 2 ≤ u) (ha : QuasiPolyBound u a e) (d : ℕ) :
    QuasiPolyBound u (a ^ d) (e + d) :=
  ((Nat.pow_le_pow_left ha d).trans_eq (by rw [← pow_mul, mul_comm])).trans
    (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_pow_le_pow_of_add_le hu (by omega)))

/-- A constant is bounded. -/
theorem const (hu : 2 ≤ u) (c : ℕ) : QuasiPolyBound u c c :=
  ((Nat.lt_two_pow_self (n := c)).le).trans (Nat.pow_le_pow_right (by norm_num)
    ((Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left hu c)))

/-- A multiple of a quasi-polynomial bound is bounded. -/
theorem of_le_mul (hu : 2 ≤ u) {c : ℕ} (h : a ≤ c * 2 ^ u ^ e) :
    QuasiPolyBound u a (e + c) := by
  have hc : c + 1 ≤ u ^ c := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hu c)
  refine h.trans (Nat.mul_pow_le_pow_of_add_le le_rfl ?_)
  nlinarith [Nat.mul_le_mul_right (u ^ e) hc, pow_add u e c, Nat.one_le_pow e u (by omega)]

end QuasiPolyBound

end Cslib
