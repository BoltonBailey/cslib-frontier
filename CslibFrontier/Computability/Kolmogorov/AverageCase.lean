/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AverageCase
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Probability.Entropy.BitString
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Computability.Kolmogorov.TimeBounded.Counting
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealLog

/-!
# Average-case hardness building blocks for time-bounded Kolmogorov complexity (`K^t`)

This module formalizes the $K^t$-specific counting, generator upper-bound, and threshold
distinguisher lemmas from [Y. Liu and R. Pass, *On One-Way Functions and Kolmogorov
Complexity*][LiuPass2020]. Generic mild average-case hardness definitions and bridges live in
`CslibFrontier.Computability.Complexity.AverageCase`, and reusable BitString Shannon-entropy bounds
live in `CslibFrontier.Probability.Entropy.BitString`. All section, theorem, lemma, and page
locators
follow the full version `arXiv:2009.11514v1` (and ECCC TR20-052).

## Main results

* `Cslib.Kolmogorov.mildlyHardOnAverageENat_timeBounded_iff`,
  `Cslib.Kolmogorov.mildlyHardOnAverageIOENat_timeBounded_iff`:
  equivalence between `ℕ∞`-valued `timeBounded t` hardness and `ℕ`-valued guarded
  `timeBoundedNat t` hardness whenever `∀ n, n + 1 ≤ t n`.
* `Cslib.Kolmogorov.exists_timeBounded_generator_le`: for any length-nondecreasing
  polynomial-time generator $G : \{0, 1\}^* \to \{0, 1\}^*$, there exist a polynomial $p_G$ and a
  constant $c$ such that for all $t \ge p_G$ and all $z$, $K^t(G(z)) \le |z| + c$
  ([Liu and Pass, Proof of Theorem 5.2, Equation (3), §5.2, pp. 11–12 of
  arXiv:2009.11514v1][LiuPass2020]). It specializes
  `Cslib.Kolmogorov.exists_timeBounded_of_computableInPolyTime`
  (`CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime`), which allows any encoded input
  type.
* `Cslib.Kolmogorov.sum_uniform_timeBounded_lt_le`: counting bound on the fraction of $n$-bit
  strings with $K^t(x) < n - k$
  ([Liu and Pass, Proof of Theorem 5.2, Equation (2), §5.2, p. 11 of
  arXiv:2009.11514v1][LiuPass2020]).
* `Cslib.Kolmogorov.uniformList_threshold_accept_ge`,
  `Cslib.Kolmogorov.generator_threshold_accept_le`:
  acceptance bounds for the Theorem 5.2 threshold distinguisher on $U_m$ and on an
  entropy-preserving generator distribution $p_G$
  ([Liu and Pass, Proof of Theorem 5.2, Claims 1–2, §5.2, p. 12 of
  arXiv:2009.11514v1][LiuPass2020]).

## References

* [Y. Liu, R. Pass, *On One-way Functions and Kolmogorov Complexity*][LiuPass2020],
  full version `arXiv:2009.11514v1` (Section 5.2).
-/

public section

namespace Cslib.Kolmogorov

open Filter Cslib.Complexity Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped BigOperators ENNReal

/-! ### Equivalence between `timeBounded` (`ℕ∞`) and `timeBoundedNat` (`ℕ`) hardness -/

private theorem natCast_eq_timeBounded_iff {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n)
    (v : ℕ) (x : List Bool) :
    ((v : ℕ∞) = timeBounded t x) ↔
      (v = timeBoundedNat t x (timeBounded_ne_top (ht x.length))) := by
  rw [← natCast_timeBoundedNat (timeBounded_ne_top (ht x.length)), ENat.natCast_inj]

/-- Whenever `∀ n, n + 1 ≤ t n`, `MildlyHardOnAverageENat (timeBounded t)` is equivalent to
`MildlyHardOnAverage` of the guarded `ℕ`-valued `timeBoundedNat t`. -/
theorem mildlyHardOnAverageENat_timeBounded_iff {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n) :
    MildlyHardOnAverageENat (timeBounded t) ↔
      MildlyHardOnAverage (fun x => timeBoundedNat t x (timeBounded_ne_top (ht x.length))) := by
  rw [MildlyHardOnAverageENat,
    and_iff_right (.of_forall fun _ x _ => timeBounded_ne_top (ht x.length))]
  simp only [MildlyHardOnAverage, natCast_eq_timeBounded_iff ht]

/-- Whenever `∀ n, n + 1 ≤ t n`, `MildlyHardOnAverageIOENat (timeBounded t)` is equivalent to
`MildlyHardOnAverageIO` of the guarded `ℕ`-valued `timeBoundedNat t`. -/
theorem mildlyHardOnAverageIOENat_timeBounded_iff {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n) :
    MildlyHardOnAverageIOENat (timeBounded t) ↔
      MildlyHardOnAverageIO (fun x => timeBoundedNat t x (timeBounded_ne_top (ht x.length))) := by
  rw [MildlyHardOnAverageIOENat,
    and_iff_right (.of_forall fun _ x _ => timeBounded_ne_top (ht x.length))]
  simp only [MildlyHardOnAverageIO, natCast_eq_timeBounded_iff ht]

/-! ### Generator $K^t$ upper bound
([Liu and Pass, Proof of Theorem 5.2, Eq. (3), §5.2, pp. 11–12 of arXiv:2009.11514v1][LiuPass2020])
-/

/-- **[Liu and Pass, Proof of Theorem 5.2, Equation (3), §5.2, pp. 11–12 of
arXiv:2009.11514v1][LiuPass2020]:
Outputs of a polynomial-time generator have $K^t(G(z)) \le |z| + O(1)$.**
For any polynomial-time generator $G : \{0, 1\}^* \to \{0, 1\}^*$ that does not shrink its input
($|z| \le |G(z)|$), there exist a polynomial $p_G$ (with $n + 1 \le p_G(n)$) and a constant $c$
such that for every time bound $t$ dominating $p_G$ and every seed $z \in \{0, 1\}^*$,
$K^t(G(z)) \le |z| + c$. -/
theorem exists_timeBounded_generator_le {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits)
    (hstretch : ∀ z : List Bool, z.length ≤ (G z).length) :
    ∃ (pG : Polynomial ℕ) (c : ℕ),
      (∀ n, n + 1 ≤ pG.eval n) ∧
      Monotone pG.eval ∧
      ∀ {t : ℕ → ℕ}, (∀ m, pG.eval m ≤ t m) → ∀ z : List Bool,
        timeBounded t (G z) ≤ (z.length + c : ℕ) := by
  obtain ⟨pG, c, hpG_ge, hpG_mono, hbound⟩ := exists_timeBounded_of_computableInPolyTime hG
  exact ⟨pG, c, hpG_ge, hpG_mono, fun {t} ht z =>
    hbound z ((hpG_mono (hstretch z)).trans (ht (G z).length))⟩

/-- Natural-number version of `exists_timeBounded_generator_le` for `timeBoundedNat`. -/
theorem timeBoundedNat_generator_le {G : List Bool → List Bool} {pG : Polynomial ℕ} {c : ℕ}
    (hpG : ∀ n, n + 1 ≤ pG.eval n)
    (hbound : ∀ {t : ℕ → ℕ}, (∀ m, pG.eval m ≤ t m) → ∀ z : List Bool,
      timeBounded t (G z) ≤ (z.length + c : ℕ))
    {t : ℕ → ℕ} (ht : ∀ m, pG.eval m ≤ t m) (z : List Bool) :
    timeBoundedNat t (G z) (timeBounded_ne_top ((hpG _).trans (ht _))) ≤ z.length + c :=
  (timeBoundedNat_le_iff _).mpr (hbound ht z)

/-- Fewer than `2 ^ r` bitstrings of length `n` have `timeBounded t (List.ofFn x) < r`, for any
step-bound function `t` (without assuming `n + 1 ≤ t n`, since `⊤ < (r : ℕ)` is false). -/
theorem card_filter_timeBounded_lt (t : ℕ → ℕ) (n r : ℕ) :
    ((Finset.univ : Finset (BitString n)).filter fun x =>
      timeBounded t (List.ofFn x) < (r : ℕ)).card < 2 ^ r := by
  obtain _ | s := r
  · simp
  refine (Finset.card_le_card fun x hx => ?_).trans_lt
    (card_filter_timeBoundedAt_le_lt (fun _ _ h => List.ofFn_inj.mp h) (t n) s)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [timeBounded_eq_timeBoundedAt, List.length_ofFn] at hx
  exact Order.le_of_lt_add_one (by simpa only [Nat.cast_add, Nat.cast_one] using hx)

/-- **[Liu and Pass, Proof of Theorem 5.2, Equation (2), §5.2, p. 11 of
arXiv:2009.11514v1][LiuPass2020]:
Probability that a random $n$-bit string has $K^t(x) < n - k$ is at most $2^{-k}$.** -/
theorem sum_uniform_timeBounded_lt_le (t : ℕ → ℕ) (n k : ℕ) :
    (∑ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal *
      if timeBounded t (List.ofFn x) < ((n - k : ℕ) : ℕ∞) then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(k : ℝ)) := by
  by_cases hkn : k ≤ n
  · simp only [sum_uniformOfFintype_toReal_mul_eq_div, Finset.sum_boole, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    calc (((Finset.univ : Finset (BitString n)).filter fun x =>
            timeBounded t (List.ofFn x) < ((n - k : ℕ) : ℕ∞)).card : ℝ) / (2 : ℝ) ^ n
        ≤ (2 : ℝ) ^ (n - k) / (2 : ℝ) ^ n := by
          gcongr
          exact_mod_cast (card_filter_timeBounded_lt t n (n - k)).le
      _ = (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [← Real.rpow_natCast 2 (n - k), Nat.cast_sub hkn]
          real_log
  · have hsub : n - k = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp only [hsub, Nat.cast_zero, show ∀ a : ℕ∞, ¬ a < 0 from fun _ => not_lt_bot, ↓reduceIte,
      mul_zero, Finset.sum_const_zero]
    positivity

private theorem pmf_map_true_le_one_sub_of_imp_false {α : Type*} (q : PMF α) (P Q : α → Bool)
    (hdisj : ∀ v, P v = true → Q v = false) :
    ((q.map P) true).toReal ≤ 1 - ((q.map Q) true).toReal := by
  ennreal_to_real using map_not_true q Q ▸
    map_true_mono q (E := P) (F := fun a => !Q a) fun v _ hv => by simp [hdisj v hv]

/-- **[Liu and Pass, Proof of Theorem 5.2, Claim 1, §5.2, p. 12 of arXiv:2009.11514v1][LiuPass2020]:
Acceptance probability of the threshold distinguisher on the uniform distribution $U_m$.** Stated
directly on `ℕ∞`-valued `timeBounded t` so infeasible budgets (`⊤`) never satisfy the approximation
predicate. -/
theorem uniformList_threshold_accept_ge (t : ℕ → ℕ) (m k g_err : ℕ) (q : List Bool → PMF ℕ) :
    (((BitString.uniformList m).bind fun y =>
        (q y).map fun v =>
          decide (timeBounded t y ≤ (v + g_err : ℕ) ∧ (v : ℕ∞) ≤ timeBounded t y)) true).toReal -
      (2 : ℝ) ^ (-(k : ℝ)) ≤
    (((BitString.uniformList m).bind fun y =>
        (q y).map fun v => decide (m - k - g_err ≤ v)) true).toReal := by
  let approx (y : List Bool) :=
    (q y).map fun v => decide (timeBounded t y ≤ (v + g_err : ℕ) ∧ (v : ℕ∞) ≤ timeBounded t y)
  let accept (y : List Bool) := (q y).map fun v => decide (m - k - g_err ≤ v)
  have hpoint (x : BitString m) : (approx (List.ofFn x) true).toReal ≤
      (accept (List.ofFn x) true).toReal +
        if timeBounded t (List.ofFn x) < ((m - k : ℕ) : ℕ∞) then (1 : ℝ) else 0 := by
    split_ifs with hlt
    · linarith [toReal_apply_le_one (approx (List.ofFn x)) true,
        ENNReal.toReal_nonneg (a := accept (List.ofFn x) true)]
    · rw [add_zero]
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (map_true_mono _ fun v _ hv => ?_)
      simp only [decide_eq_true_eq] at hv ⊢
      have hge : ((m - k : ℕ) : ℕ∞) ≤ (v + g_err : ℕ) := (not_lt.mp hlt).trans hv.1
      have hnat : m - k ≤ v + g_err := ENat.natCast_le_natCast.mp hge
      omega
  have hsum : ∑ x : BitString m, (PMF.uniformOfFintype (BitString m) x).toReal *
        (approx (List.ofFn x) true).toReal ≤
      (∑ x : BitString m, (PMF.uniformOfFintype (BitString m) x).toReal *
        (accept (List.ofFn x) true).toReal) +
      ∑ x : BitString m, (PMF.uniformOfFintype (BitString m) x).toReal *
        if timeBounded t (List.ofFn x) < ((m - k : ℕ) : ℕ∞) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_add]
    gcongr
    exact hpoint x
  have hbind (f : List Bool → PMF Bool) : (((BitString.uniformList m).bind f) true).toReal =
      ∑ x : BitString m, (PMF.uniformOfFintype (BitString m) x).toReal *
        (f (List.ofFn x) true).toReal := by
    simp only [BitString.uniformList, PMF.bind_map, bind_apply_toReal, Function.comp_apply]
  linarith [hbind approx, hbind accept, sum_uniform_timeBounded_lt_le t m k]

/-- **[Liu and Pass, Proof of Theorem 5.2, Claim 2, §5.2, p. 12 of arXiv:2009.11514v1][LiuPass2020]:
Acceptance probability of the threshold distinguisher on an entropy-preserving generator
distribution $p_G$.** Stated directly on `ℕ∞`-valued `timeBounded t` so infeasible budgets (`⊤`) can
neither satisfy `hlow` vacuously nor match the approximation predicate. -/
theorem generator_threshold_accept_le {t : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    {pG : PMF (BitString m)} {B : ℝ} (hB3 : 3 ≤ B) (hent : B ≤ entropy pG)
    (k g_err : ℕ)
    (hlow : ∀ x ∈ pG.support, timeBounded t (List.ofFn x) < ((m - k - g_err : ℕ) : ℕ∞))
    (q : List Bool → PMF ℕ) :
    ((((pG.map List.ofFn).bind fun y =>
        (q y).map fun v => decide (m - k - g_err ≤ v)) true).toReal) ≤
      1 - 1 / (m : ℝ) + (2 : ℝ) ^ ((m : ℝ) - (B - 3)) *
        (1 - (((BitString.uniformList m).bind fun y =>
          (q y).map fun v =>
            decide (timeBounded t y ≤ (v + g_err : ℕ) ∧ (v : ℕ∞) ≤ timeBounded t y))
              true).toReal) := by
  let approx (y : List Bool) :=
    (q y).map fun v => decide (timeBounded t y ≤ (v + g_err : ℕ) ∧ (v : ℕ∞) ≤ timeBounded t y)
  let accept (y : List Bool) := (q y).map fun v => decide (m - k - g_err ≤ v)
  let fail (x : BitString m) : ℝ := 1 - (approx (List.ofFn x) true).toReal
  have hfail_nonneg (x : BitString m) : 0 ≤ fail x := sub_nonneg.mpr (toReal_apply_le_one _ _)
  let S : Finset (BitString m) :=
    Finset.univ.filter fun x => (pG x).toReal ≤ (2 : ℝ) ^ (-(B - 3))
  have hS_sum : ∑ x ∈ S, (pG x).toReal * (accept (List.ofFn x) true).toReal ≤
      (2 : ℝ) ^ (-(B - 3)) * ∑ x : BitString m, fail x := by
    calc ∑ x ∈ S, (pG x).toReal * (accept (List.ofFn x) true).toReal
        ≤ ∑ x ∈ S, (2 : ℝ) ^ (-(B - 3)) * fail x := Finset.sum_le_sum fun x hx => by
          by_cases hsup : x ∈ pG.support
          · have h1 : (accept (List.ofFn x) true).toReal ≤ fail x :=
              pmf_map_true_le_one_sub_of_imp_false (q (List.ofFn x)) _ _ fun v hv => by
                have hlt := hlow x hsup
                simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hv ⊢
                intro happrox
                have hlt' : (v : ℕ∞) < ((m - k - g_err : ℕ) : ℕ∞) := happrox.2.trans_lt hlt
                exact not_lt_of_ge hv (ENat.natCast_lt_natCast.mp hlt')
            exact (mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg).trans
              (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hx).2 (hfail_nonneg x))
          · rw [PMF.mem_support_iff, not_not] at hsup
            simp only [hsup, ENNReal.toReal_zero, zero_mul]
            exact mul_nonneg (by positivity) (hfail_nonneg x)
      _ ≤ (2 : ℝ) ^ (-(B - 3)) * ∑ x : BitString m, fail x := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_univ_sum_of_nonneg fun x => by have := hfail_nonneg x; positivity
  have hSc_sum :
      ∑ x ∈ Sᶜ, (pG x).toReal * (accept (List.ofFn x) true).toReal ≤ 1 - 1 / (m : ℝ) := by
    have hcompl : (∑ x ∈ S, (pG x).toReal) + ∑ x ∈ Sᶜ, (pG x).toReal = 1 := by
      rw [Finset.sum_add_sum_compl, sum_toReal]
    linarith [sum_filter_mass_le_ge_of_entropy_ge hm pG hB3 hent,
      Finset.sum_le_sum fun x (_ : x ∈ Sᶜ) =>
        mul_le_of_le_one_right (ENNReal.toReal_nonneg (a := pG x))
          (toReal_apply_le_one (accept (List.ofFn x)) true)]
  have hfail_sum : (2 : ℝ) ^ (-(B - 3)) * ∑ x : BitString m, fail x =
      (2 : ℝ) ^ ((m : ℝ) - (B - 3)) *
        (1 - (((BitString.uniformList m).bind approx) true).toReal) := by
    have hbind_approx : 1 - (((BitString.uniformList m).bind approx) true).toReal =
        ((2 : ℝ) ^ m)⁻¹ * ∑ x : BitString m, fail x := by
      rw [BitString.uniformList, PMF.bind_map, uniformOfFintype_bind_apply_toReal]
      simp only [Function.comp_apply, fail, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, nsmul_eq_mul, mul_one]
      field_simp
    rw [hbind_approx, ← mul_assoc]
    congr 1
    real_log
  have hbind_pG : (((pG.map List.ofFn).bind accept) true).toReal =
      (∑ x ∈ S, (pG x).toReal * (accept (List.ofFn x) true).toReal) +
        ∑ x ∈ Sᶜ, (pG x).toReal * (accept (List.ofFn x) true).toReal := by
    rw [PMF.bind_map, bind_apply_toReal, ← Finset.sum_add_sum_compl S]
    rfl
  linarith

end Cslib.Kolmogorov
