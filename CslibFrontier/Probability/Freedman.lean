/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Azuma
public import CslibFrontier.Probability.BennettStep
public import Mathlib.Data.Fin.Tuple.Take
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Ville's maximal inequality and Freedman's martingale concentration inequality

Along a discrete sequential process `Cslib.Probability.PMF.seqProcess step` with history-dependent
transition kernels `step t : (Fin t → α) → PMF α`, this module proves:

1. **Ville's maximal supermartingale inequality** (`seqProcess_ville_le`, [Ville1939]): for any
   nonnegative `ℝ≥0∞`-valued supermartingale `Z` along `seqProcess step` and threshold `c : ℝ≥0∞`,
   stopping `Z` at the first prefix `k ≤ n` where `c ≤ Z k (Fin.take k hk h)` preserves the
   supermartingale property and yields
   `(seqProcess step n).toOuterMeasure {h | ∃ (k : ℕ) (hk : k ≤ n), c ≤ Z k (Fin.take k hk h)} * c ≤
     Z 0 Fin.elim0` on arbitrary outcome types `α` without `[Fintype α]` or `[MeasurableSpace α]`.
2. **Freedman's maximal martingale tail inequality** ([Freedman1975, Theorem (1.6)]): for any
   real-valued supermartingale `X` along `seqProcess step` whose one-step increments on supported
   transitions satisfy the *one-sided* bound `X (k + 1) (Fin.snoc h x) - X k h ≤ b` and predictable
   conditional second-moment bound `∑' x, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h)²
   ≤ V k h` (for a martingale, the exact conditional variance `Var(X_{k+1} - X_k | h)`), the
   compensated exponential process is a nonnegative supermartingale with expectation at most `1`
   (`tsum_seqProcess_freedman_exp_le_one`). Combining with Ville's maximal inequality and optimizing
   the Laplace parameter gives:
   * `seqProcess_exists_prefix_ge_and_var_le_bennett`: the sharp Poisson/Bennett bound
     `exp (-(v / b²) * klFun (1 + b ε / v))` (`b > 0, v > 0, ε ≥ 0`) on the maximal event
     `{h | ∃ (k : ℕ) (hk : k ≤ n), X 0 Fin.elim0 + ε ≤ X k (Fin.take k hk h) ∧
       seqPredVar V k (Fin.take k hk h) ≤ v}`;
   * `seqProcess_exists_prefix_ge_and_var_le`: the rational Bernstein–Freedman bound
     `exp (-ε² / (2 * (v + b ε / 3)))` for `b ≥ 0, v ≥ 0, ε ≥ 0` with `0 < v + b ε / 3`
     (covering `ε = 0` when `v > 0`, `b = 0` when `v > 0`, and `v = 0` when `b > 0, ε > 0`).
3. **Bounded-increment sequential Bernstein corollaries** (`seqProcess_bernstein_maximal_ge_le`,
   `seqProcess_bernstein_ge_le`, `seqProcess_bernstein_le_le`,
   `seqProcess_bernstein_abs_sub_ge_le`): when `|X (k + 1) (Fin.snoc h x) - X k h| ≤ b` on
   supported steps, conditional moment summability holds automatically, yielding maximal and
   fixed-time upper, lower, and two-sided sequential Bernstein bounds.

## Main definitions

* `Cslib.Probability.PMF.seqPredVar`: cumulative predictable quadratic variation
  `∑ j : Fin k, V j.1 (Fin.take j.1 j.isLt.le h)` along a prefix `h : Fin k → α`.

## Main results

* `Cslib.Probability.PMF.seqProcess_ville_le`: Ville's maximal inequality along `seqProcess`.
* `Cslib.Probability.PMF.tsum_seqProcess_freedman_exp_le_one`: Freedman's compensated exponential
  supermartingale bound.
* `Cslib.Probability.PMF.seqProcess_exists_prefix_ge_and_var_le_bennett`,
  `Cslib.Probability.PMF.seqProcess_exists_prefix_ge_and_var_le`: Freedman's maximal tail bounds in
  sharp Poisson (`klFun`) and Bernstein forms.
* `Cslib.Probability.PMF.seqProcess_bernstein_maximal_ge_le`,
  `Cslib.Probability.PMF.seqProcess_bernstein_ge_le`,
  `Cslib.Probability.PMF.seqProcess_bernstein_le_le`,
  `Cslib.Probability.PMF.seqProcess_bernstein_abs_sub_ge_le`: bounded-increment maximal and
  fixed-time upper, lower, and two-sided sequential Bernstein bounds.

## References

* [J. Ville, *Étude critique de la notion de collectif*][Ville1939]
* [D. A. Freedman, *On tail probabilities for martingales*][Freedman1975]
* [G. Bennett, *Probability inequalities for the sum of independent random variables*][Bennett1962]
-/

public section

namespace Cslib.Probability.PMF

open InformationTheory
open scoped BigOperators ENNReal

variable {α : Type*}

/-! ### Prefix projections and predictable quadratic variation -/

private theorem take_snoc_of_le {k j : ℕ} (hj : j ≤ k) (h : Fin k → α) (a : α) :
    Fin.take j (Nat.le_succ_of_le hj) (Fin.snoc (α := fun _ => α) h a) = Fin.take j hj h :=
  funext fun i => Fin.snoc_castSucc (α := fun _ => α) _ _ (Fin.castLE hj i)

private theorem mem_support_seqProcess_succ (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    {k : ℕ} {h : Fin (k + 1) → α} (hh : h ∈ (seqProcess step (k + 1)).support) :
    Fin.init h ∈ (seqProcess step k).support ∧
      h (Fin.last k) ∈ (step k (Fin.init h)).support := by
  supp_cases hh [seqProcess] with ⟨p, hp, x, hx, rfl⟩
  simpa [Fin.init_snoc, Fin.snoc_last] using ⟨hp, hx⟩

private theorem mem_support_seqProcess_take (step : ∀ t : ℕ, (Fin t → α) → PMF α) :
    ∀ {n k : ℕ} (hk : k ≤ n) {h : Fin n → α},
      h ∈ (seqProcess step n).support → Fin.take k hk h ∈ (seqProcess step k).support
  | 0, 0, _, _, hh => by simpa [Fin.take_eq_self] using hh
  | m + 1, k, hk, h, hh => by
    rcases Nat.of_le_succ hk with hkm | rfl
    · exact Fin.take_init k hkm h ▸
        mem_support_seqProcess_take step hkm (mem_support_seqProcess_succ step hh).1
    · simpa [Fin.take_eq_self] using hh

/-- Cumulative predictable quadratic variation `∑ j < k, V j (h_{≤ j})` along a trajectory prefix
`h : Fin k → α`. -/
abbrev seqPredVar (V : ∀ j : ℕ, (Fin j → α) → ℝ) (k : ℕ) (h : Fin k → α) : ℝ :=
  ∑ j : Fin k, V j.val (Fin.take j.val j.isLt.le h)

@[simp]
theorem seqPredVar_zero (V : ∀ j : ℕ, (Fin j → α) → ℝ) (h : Fin 0 → α) :
    seqPredVar V 0 h = 0 := Finset.sum_empty

@[simp]
theorem seqPredVar_snoc (V : ∀ j : ℕ, (Fin j → α) → ℝ) (k : ℕ) (h : Fin k → α) (a : α) :
    seqPredVar V (k + 1) (Fin.snoc (α := fun _ => α) h a) = seqPredVar V k h + V k h := by
  simp only [seqPredVar, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    take_snoc_of_le le_rfl, Fin.take_eq_self]
  exact congrArg (· + V k h) <|
    Finset.sum_congr rfl fun j _ => congrArg (V j.val) (take_snoc_of_le j.isLt.le h a)

/-! ### Ville's maximal supermartingale inequality -/

private noncomputable def stoppedProcess (Z : ∀ k : ℕ, (Fin k → α) → ℝ≥0∞) (c : ℝ≥0∞) :
    ∀ k : ℕ, (Fin k → α) → ℝ≥0∞
  | 0, h => Z 0 h
  | k + 1, h =>
    open Classical in
    if ∃ (j : ℕ) (hj : j ≤ k), c ≤ Z j (Fin.take j hj (Fin.init h)) then
      stoppedProcess Z c k (Fin.init h)
    else
      Z (k + 1) h

private theorem stoppedProcess_eq_of_not_exists (Z : ∀ k : ℕ, (Fin k → α) → ℝ≥0∞) (c : ℝ≥0∞) :
    ∀ {k : ℕ} (h : Fin k → α),
      (¬ ∃ (j : ℕ) (hj : j ≤ k), c ≤ Z j (Fin.take j hj h)) → stoppedProcess Z c k h = Z k h
  | 0, _, _ => rfl
  | _ + 1, h, hno => open Classical in
      ite_eq_right fun ⟨j, hj, hcj⟩ => hno ⟨j, Nat.le_succ_of_le hj, Fin.take_init j hj h ▸ hcj⟩

private theorem le_stoppedProcess_of_exists (Z : ∀ k : ℕ, (Fin k → α) → ℝ≥0∞) (c : ℝ≥0∞) :
    ∀ {k : ℕ} (h : Fin k → α),
      (∃ (j : ℕ) (hj : j ≤ k), c ≤ Z j (Fin.take j hj h)) → c ≤ stoppedProcess Z c k h
  | 0, _, ⟨0, _, hcj⟩ => by simpa [stoppedProcess, Fin.take_eq_self] using hcj
  | k + 1, h, ⟨j, hj, hcj⟩ => open Classical in by
    dsimp only [stoppedProcess]
    split_ifs with hinit
    · exact le_stoppedProcess_of_exists Z c (Fin.init h) hinit
    · rcases Nat.of_le_succ hj with hjk | rfl
      · exact (hinit ⟨j, hjk, (Fin.take_init j hjk h).symm ▸ hcj⟩).elim
      · exact Fin.take_eq_self h ▸ hcj

/-- **Ville's maximal supermartingale inequality** along `seqProcess` [Ville1939]: if
`Z : ∀ k, (Fin k → α) → ℝ≥0∞` satisfies `∑' x, step k h x * Z (k + 1) (Fin.snoc h x) ≤ Z k h` on
every supported prefix `h` (`k < n`), then for any threshold `c : ℝ≥0∞`,
`(seqProcess step n).toOuterMeasure {h | ∃ (k : ℕ) (hk : k ≤ n), c ≤ Z k (Fin.take k hk h)} * c ≤
  Z 0 Fin.elim0`. -/
theorem seqProcess_ville_le (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (Z : ∀ k : ℕ, (Fin k → α) → ℝ≥0∞) (n : ℕ)
    (hsuper : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, step k h x * Z (k + 1) (Fin.snoc h x) ≤ Z k h)
    (c : ℝ≥0∞) :
    (seqProcess step n).toOuterMeasure
        {h : Fin n → α | ∃ (k : ℕ) (hk : k ≤ n), c ≤ Z k (Fin.take k hk h)} * c ≤
      Z 0 Fin.elim0 := by
  rw [toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_right]
  refine (tsum_le_tsum fun h => ?_).trans
    (tsum_seqProcess_le_initial step (stoppedProcess Z c) n fun k hk h hh => by
      simp only [stoppedProcess, Fin.init_snoc]
      split_ifs with hex
      · rw [ENNReal.tsum_mul_right, (step k h).tsum_coe, one_mul]
      · exact stoppedProcess_eq_of_not_exists Z c h hex ▸ hsuper k hk h hh)
  by_cases hh : ∃ (k : ℕ) (hk : k ≤ n), c ≤ Z k (Fin.take k hk h)
  · simpa [hh, mul_assoc] using mul_le_mul_right (le_stoppedProcess_of_exists Z c h hh) _
  · simp [hh]

/-! ### Freedman's compensated exponential supermartingale and maximal inequality -/

private theorem freedman_step_le (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X V : ∀ k : ℕ, (Fin k → α) → ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ)
    (hd1 : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      Summable fun x : α => (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h))
    (hd2 : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      Summable fun x : α => (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2)
    (hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ≤ 0)
    (hupper : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, X (k + 1) (Fin.snoc h x) - X k h ≤ b)
    (hvar : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ V k h)
    {s : ℝ} (hs : 0 ≤ s) :
    let ψ := (Real.exp (s * b) - 1 - s * b) / b ^ 2
    ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, step k h x *
        ENNReal.ofReal (Real.exp (s * (X (k + 1) (Fin.snoc h x) - X 0 Fin.elim0) -
          ψ * seqPredVar V (k + 1) (Fin.snoc h x))) ≤
        ENNReal.ofReal (Real.exp (s * (X k h - X 0 Fin.elim0) - ψ * seqPredVar V k h)) := by
  intro ψ k hk h hh
  calc _ = ENNReal.ofReal (Real.exp (s * (X k h - X 0 Fin.elim0) - ψ * seqPredVar V k h -
        ψ * V k h)) * ∑' x : α, step k h x *
          ENNReal.ofReal (Real.exp (s * (X (k + 1) (Fin.snoc h x) - X k h))) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => ?_
        rw [seqPredVar_snoc, ← mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        exact congrArg (fun r => step k h x * ENNReal.ofReal (Real.exp r)) (by ring)
    _ ≤ _ * ENNReal.ofReal (Real.exp ((V k h / b ^ 2) * (Real.exp (s * b) - 1 - s * b))) :=
        mul_le_mul_right (tsum_mul_exp_le_bennett (step k h) _ (hd1 k hk h hh) (hd2 k hk h hh)
          (hmean k hk h hh) hb (hupper k hk h hh) (hvar k hk h hh) hs) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        exact congrArg (fun r => ENNReal.ofReal (Real.exp r)) (by grind)

/-- **Freedman's compensated exponential supermartingale bound** [Freedman1975, §1]: under
one-sided bounded conditional increments `X (k + 1) (Fin.snoc h x) - X k h ≤ b` (`b > 0`),
nonpositive conditional drift, and predictable conditional second-moment bound `V k h`, the
expected value of
`exp (s * (X n h - X 0 Fin.elim0) - ((exp (s b) - 1 - s b) / b²) * seqPredVar V n h)` is at most
`1` for every `s ≥ 0`. -/
theorem tsum_seqProcess_freedman_exp_le_one (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X V : ∀ k : ℕ, (Fin k → α) → ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ)
    (hd1 : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      Summable fun x : α => (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h))
    (hd2 : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      Summable fun x : α => (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2)
    (hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ≤ 0)
    (hupper : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, X (k + 1) (Fin.snoc h x) - X k h ≤ b)
    (hvar : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ V k h)
    {s : ℝ} (hs : 0 ≤ s) :
    ∑' h : Fin n → α, seqProcess step n h *
      ENNReal.ofReal (Real.exp (s * (X n h - X 0 Fin.elim0) -
        ((Real.exp (s * b) - 1 - s * b) / b ^ 2) * seqPredVar V n h)) ≤ 1 :=
  (tsum_seqProcess_le_initial step
    (fun k h => ENNReal.ofReal (Real.exp (s * (X k h - X 0 Fin.elim0) -
      ((Real.exp (s * b) - 1 - s * b) / b ^ 2) * seqPredVar V k h))) n
    (freedman_step_le step X V hb n hd1 hd2 hmean hupper hvar hs)).trans_eq (by simp)

/-- **Freedman's maximal martingale inequality, sharp Poisson/Bennett form**
[Freedman1975, Theorem (1.6)]: for any discrete supermartingale `X` along `seqProcess step` with
one-sided increment bound `X (k + 1) (Fin.snoc h x) - X k h ≤ b` (`b > 0`) and predictable
conditional second-moment bound `V k h`, for every `v > 0` and `ε ≥ 0`, the probability that some
prefix `k ≤ n` simultaneously reaches `X 0 Fin.elim0 + ε ≤ X k (Fin.take k hk h)` while
`seqPredVar V k (Fin.take k hk h) ≤ v` is at most `exp (-(v / b²) * klFun (1 + b ε / v))`. -/
theorem seqProcess_exists_prefix_ge_and_var_le_bennett (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X V : ∀ k : ℕ, (Fin k → α) → ℝ) {b v ε : ℝ} (hb : 0 < b) (hv : 0 < v) (hε : 0 ≤ ε) (n : ℕ)
    (hd1 : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      Summable fun x : α => (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h))
    (hd2 : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      Summable fun x : α => (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2)
    (hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ≤ 0)
    (hupper : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, X (k + 1) (Fin.snoc h x) - X k h ≤ b)
    (hvar : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ V k h) :
    ((seqProcess step n).toOuterMeasure
        {h : Fin n → α | ∃ (k : ℕ) (hk : k ≤ n),
          X 0 Fin.elim0 + ε ≤ X k (Fin.take k hk h) ∧
            seqPredVar V k (Fin.take k hk h) ≤ v}).toReal ≤
      Real.exp (-(v / b ^ 2) * klFun (1 + b * ε / v)) := by
  obtain ⟨hs, hexp_eq⟩ := Cslib.Probability.bennett_laplace_exponent_eq hb hv hε
  set s := (1 / b) * Real.log (1 + b * ε / v)
  set ψ := (Real.exp (s * b) - 1 - s * b) / b ^ 2
  have hψ_nn : 0 ≤ ψ := div_nonneg (by linarith [Real.add_one_le_exp (s * b)]) (by positivity)
  set E := {h : Fin n → α | ∃ (k : ℕ) (hk : k ≤ n),
    X 0 Fin.elim0 + ε ≤ X k (Fin.take k hk h) ∧ seqPredVar V k (Fin.take k hk h) ≤ v}
  have hm :
      (seqProcess step n).toOuterMeasure E * ENNReal.ofReal (Real.exp (s * ε - ψ * v)) ≤ 1 := by
    refine (mul_le_mul_left (MeasureTheory.measure_mono ?_) _).trans <|
      (seqProcess_ville_le step
        (fun k h => ENNReal.ofReal (Real.exp (s * (X k h - X 0 Fin.elim0) - ψ * seqPredVar V k h)))
        n (freedman_step_le step X V hb n hd1 hd2 hmean hupper hvar hs) _).trans_eq (by simp)
    exact fun _ ⟨k, hk, hX, hV⟩ => ⟨k, hk, ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
      sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) hs) (mul_le_mul_of_nonneg_left hV hψ_nn)⟩
  ennreal_to_real at hm
  rw [← hexp_eq, show (v / b ^ 2) * (Real.exp (s * b) - 1 - s * b) - s * ε = -(s * ε - ψ * v) by
    grind, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact hm

/-- **Freedman's maximal martingale inequality, Bernstein form**
[Freedman1975, Theorem (1.6)]: under the hypotheses of
`seqProcess_exists_prefix_ge_and_var_le_bennett`, for `b ≥ 0`, `v ≥ 0`, and `ε ≥ 0` with strictly
positive denominator `0 < v + b * ε / 3` (covering `ε = 0` when `v > 0`, `b = 0` when `v > 0`,
and `v = 0` when `b > 0` and `ε > 0`), the maximal probability that some prefix `k ≤ n` reaches
`X 0 Fin.elim0 + ε ≤ X k (Fin.take k hk h)` with `seqPredVar V k (Fin.take k hk h) ≤ v` is at most
`exp (-ε² / (2 * (v + b ε / 3)))`. -/
theorem seqProcess_exists_prefix_ge_and_var_le (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X V : ∀ k : ℕ, (Fin k → α) → ℝ) {b v ε : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hden : 0 < v + b * ε / 3) (n : ℕ)
    (hd1 : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      Summable fun x : α => (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h))
    (hd2 : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      Summable fun x : α => (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2)
    (hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ≤ 0)
    (hupper : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, X (k + 1) (Fin.snoc h x) - X k h ≤ b)
    (hvar : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ V k h) :
    ((seqProcess step n).toOuterMeasure
        {h : Fin n → α | ∃ (k : ℕ) (hk : k ≤ n),
          X 0 Fin.elim0 + ε ≤ X k (Fin.take k hk h) ∧
            seqPredVar V k (Fin.take k hk h) ≤ v}).toReal ≤
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have _ := hden
  rcases hε.eq_or_lt with rfl | hε_pos
  · simpa using toOuterMeasure_toReal_le_one _ _
  by_cases hbv : 0 < b ∧ 0 < v
  · exact (seqProcess_exists_prefix_ge_and_var_le_bennett step X V hbv.1 hbv.2 hε n
      hd1 hd2 hmean hupper hvar).trans
      (Cslib.Probability.exp_neg_klFun_le_exp_bernstein hbv.1 hbv.2 hε)
  rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (Set.disjoint_left.mpr ?_),
    ENNReal.toReal_zero]
  · positivity
  rintro h hh ⟨k, hk, hge, hV_le⟩
  have hle : ∀ {m} (hm : m ≤ n) {p : Fin m → α}, p ∈ (seqProcess step m).support →
      0 ≤ seqPredVar V m p ∧ (seqPredVar V m p ≤ v → X m p ≤ X 0 Fin.elim0) := by
    intro m
    induction m with
    | zero => exact fun _ p _ => ⟨by simp, fun _ => Subsingleton.elim p Fin.elim0 ▸ le_rfl⟩
    | succ m ih =>
      intro hm p hsupp
      obtain ⟨hp, hx⟩ := mem_support_seqProcess_succ step hsupp
      obtain ⟨hpred_nn, hih⟩ := ih (Nat.le_of_succ_le hm) hp
      have hsingle := Fin.snoc_init_self p ▸ ((hd2 m hm _ hp).le_tsum (p (Fin.last m))
        fun _ _ => by positivity).trans (hvar m hm _ hp)
      have hVnn : 0 ≤ V m (Fin.init p) := le_trans (by positivity) hsingle
      rw [← Fin.snoc_init_self p, seqPredVar_snoc, Fin.snoc_init_self]
      refine ⟨by linarith, fun hV => ?_⟩
      have hstep : X (m + 1) p - X m (Fin.init p) ≤ 0 := hb.eq_or_lt.elim
        (fun hb0 => by simpa only [Fin.snoc_init_self, hb0] using hupper m hm _ hp _ hx)
        fun hb' => (sq_eq_zero_iff.mp <| le_antisymm (nonpos_of_mul_nonpos_right
          (hsingle.trans (by linarith [le_antisymm (not_lt.mp fun h' => hbv ⟨hb', h'⟩) hv]))
          (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx) (PMF.apply_ne_top _ _)))
          (sq_nonneg _)).le
      linarith [hih (by linarith)]
  linarith [(hle hk (mem_support_seqProcess_take step hk hh)).2 hV_le]

/-! ### Ergonomic bounded-increment sequential Bernstein inequalities -/

/-- **Maximal sequential Bernstein inequality** for processes with two-sided bounded increments
`|X (k + 1) (Fin.snoc h x) - X k h| ≤ b` (`b ≥ 0, v ≥ 0, ε ≥ 0`, `0 < v + b * ε / 3`), requiring
no explicit `Summable` hypotheses. -/
theorem seqProcess_bernstein_maximal_ge_le (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X V : ∀ k : ℕ, (Fin k → α) → ℝ) {b v ε : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hden : 0 < v + b * ε / 3) (n : ℕ)
    (hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ≤ 0)
    (hbdd : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, |X (k + 1) (Fin.snoc h x) - X k h| ≤ b)
    (hvar : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ V k h) :
    ((seqProcess step n).toOuterMeasure
        {h : Fin n → α | ∃ (k : ℕ) (hk : k ≤ n),
          X 0 Fin.elim0 + ε ≤ X k (Fin.take k hk h) ∧
            seqPredVar V k (Fin.take k hk h) ≤ v}).toReal ≤
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) :=
  seqProcess_exists_prefix_ge_and_var_le step X V hb hv hε hden n
    (fun k hk h hh => summable_toReal_mul_of_abs_le (step k h) _ (hbdd k hk h hh))
    (fun k hk h hh => summable_toReal_mul_of_abs_le (step k h) _ (C := b ^ 2) fun x hx =>
      (abs_pow _ 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hbdd k hk h hh x hx) 2))
    hmean (fun k hk h hh x hx => (le_abs_self _).trans (hbdd k hk h hh x hx)) hvar

/-- **Sequential Bernstein inequality, upper tail**: if `X` is a supermartingale along `seqProcess`
with `|X (k + 1) (Fin.snoc h x) - X k h| ≤ b` (`b ≥ 0`), conditional second moment bounded by a
deterministic sequence `vStep k ≥ 0`, and `0 < (∑ k ∈ range n, vStep k) + b * ε / 3`, then
`X 0 Fin.elim0 + ε ≤ X n h` (`ε ≥ 0`) holds with probability at most
`exp (-ε² / (2 * ((∑ k ∈ range n, vStep k) + b ε / 3)))`. -/
theorem seqProcess_bernstein_ge_le (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X : ∀ k : ℕ, (Fin k → α) → ℝ) (vStep : ℕ → ℝ) {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) (n : ℕ)
    (hvStep : ∀ k, k < n → 0 ≤ vStep k)
    (hden : 0 < (∑ k ∈ Finset.range n, vStep k) + b * ε / 3)
    (hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ≤ 0)
    (hbdd : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, |X (k + 1) (Fin.snoc h x) - X k h| ≤ b)
    (hvar : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ vStep k) :
    ((seqProcess step n).toOuterMeasure {h : Fin n → α | X 0 Fin.elim0 + ε ≤ X n h}).toReal ≤
      Real.exp (-ε ^ 2 / (2 * ((∑ k ∈ Finset.range n, vStep k) + b * ε / 3))) := by
  exact (seqProcess_bernstein_maximal_ge_le step X (fun k _ => vStep k) hb
    (Finset.sum_nonneg fun k hk => hvStep k (Finset.mem_range.mp hk)) hε hden n hmean hbdd
    hvar).trans' (toOuterMeasure_toReal_mono _ fun h hh =>
      ⟨n, le_rfl, (Fin.take_eq_self h).symm ▸ hh, (Fin.sum_univ_eq_sum_range vStep n).le⟩)

/-- **Sequential Bernstein inequality, lower tail** for submartingales with bounded increments. -/
theorem seqProcess_bernstein_le_le (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X : ∀ k : ℕ, (Fin k → α) → ℝ) (vStep : ℕ → ℝ) {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) (n : ℕ)
    (hvStep : ∀ k, k < n → 0 ≤ vStep k)
    (hden : 0 < (∑ k ∈ Finset.range n, vStep k) + b * ε / 3)
    (hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      0 ≤ ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h))
    (hbdd : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, |X (k + 1) (Fin.snoc h x) - X k h| ≤ b)
    (hvar : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ vStep k) :
    ((seqProcess step n).toOuterMeasure {h : Fin n → α | X n h ≤ X 0 Fin.elim0 - ε}).toReal ≤
      Real.exp (-ε ^ 2 / (2 * ((∑ k ∈ Finset.range n, vStep k) + b * ε / 3))) := by
  rw [show {h : Fin n → α | X n h ≤ X 0 Fin.elim0 - ε} =
      {h : Fin n → α | -X 0 Fin.elim0 + ε ≤ -X n h} from
    congrArg Set.ofPred (funext fun _ => propext ⟨fun _ => by linarith, fun _ => by linarith⟩)]
  exact seqProcess_bernstein_ge_le step (fun k h => -X k h) vStep hb hε n hvStep hden
    (fun k hk h hh => by
      simpa only [show ∀ c a b : ℝ, c * (-a - -b) = -(c * (a - b)) from fun _ _ _ => by ring,
        tsum_neg, neg_nonpos] using hmean k hk h hh)
    (fun k hk h hh x hx => by simpa only [neg_sub_neg, abs_sub_comm] using hbdd k hk h hh x hx)
    (fun k hk h hh => by
      simpa only [show ∀ a b : ℝ, (-a - -b) ^ 2 = (a - b) ^ 2 from fun _ _ => by ring] using
        hvar k hk h hh)

/-- **Sequential Bernstein inequality, two-sided tail** for martingales with bounded increments. -/
theorem seqProcess_bernstein_abs_sub_ge_le (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X : ∀ k : ℕ, (Fin k → α) → ℝ) (vStep : ℕ → ℝ) {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) (n : ℕ)
    (hvStep : ∀ k, k < n → 0 ≤ vStep k)
    (hden : 0 < (∑ k ∈ Finset.range n, vStep k) + b * ε / 3)
    (hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) = 0)
    (hbdd : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, |X (k + 1) (Fin.snoc h x) - X k h| ≤ b)
    (hvar : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, (step k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ vStep k) :
    ((seqProcess step n).toOuterMeasure {h : Fin n → α | ε ≤ |X n h - X 0 Fin.elim0|}).toReal ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((∑ k ∈ Finset.range n, vStep k) + b * ε / 3))) := by
  linarith [toOuterMeasure_abs_sub_ge_toReal_le (seqProcess step n) (X n) (X 0 Fin.elim0) ε,
    seqProcess_bernstein_ge_le step X vStep hb hε n hvStep hden
      (fun k hk h hh => (hmean k hk h hh).le) hbdd hvar,
    seqProcess_bernstein_le_le step X vStep hb hε n hvStep hden
      (fun k hk h hh => (hmean k hk h hh).ge) hbdd hvar]

end Cslib.Probability.PMF
