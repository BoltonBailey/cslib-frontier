/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.LowerBounds
public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeWeights
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unknown-horizon doubling trick for online experts algorithms

This module formalizes the generic "guess and double" (doubling trick) reduction converting any
family of horizon-indexed online experts algorithms `H m` with `O(√m)` external regret into a
single horizon-free causal online algorithm `doublingPlay H` achieving `O(√T)` external regret for
every horizon `T : ℕ` simultaneously ([BlumMansour2007AGT, §4.3.2 note after Theorem 4.5, p. 85,
and §4.3.3 footnote 1, p. 87]).

## Construction

Rounds `t : ℕ` are partitioned into geometric epochs `k = 0, 1, 2, …` of length `2 ^ k`, where
epoch `k` covers `[2 ^ k - 1, 2 ^ (k + 1) - 1)`. Thus round `t` lies in epoch
`k = Nat.log 2 (t + 1)` at in-epoch offset `t - (2 ^ k - 1) < 2 ^ k`, and `doublingPlay H` runs a
fresh instance of `H (2 ^ k)` on the shifted epoch losses `s ↦ ℓ (2 ^ k - 1 + s)`.

* **Causality** (`isOnlineAlgorithm_doublingPlay`): if every `H m` is a causal online algorithm
  (`IsOnlineAlgorithm`), then `doublingPlay H` is a single horizon-free `IsOnlineAlgorithm`.
* **Generic `√T` black-box regret bound** (`doublingPlay_regret_le_sqrt`): if each `H m` incurs
  external regret at most `C * √m` on `[0, 1]` losses (`C ≥ 0`), zero-padding the final partial
  epoch `K = Nat.log 2 T` and summing the geometric series `∑ k ≤ K, √(2 ^ k) ≤ (2 + √2) * √(2 ^ K)`
  gives external regret at most `(2 + √2) * C * √T` for *every* `T : ℕ`.
* **Horizon-free Polynomial Weights** (`doublingMW`, `isOnlineAlgorithm_doublingMW`,
  `doublingMW_regret_le_sqrt`): instantiating `doublingPlay` with capped Polynomial Weights
  (`mw_regret_le_sqrt_of_mem_Icc`) yields a single horizon-free algorithm with external regret at
  most `(4 + 2 * √2) * √(T * ln N)` for every `T : ℕ` on `[0, 1]` losses.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.doublingPlay`: generic geometric-epoch doubling
  wrapper for a family `H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ` of horizon-indexed learners.
* `Cslib.MachineLearning.OnlineLearning.Experts.doublingMW`: horizon-free Polynomial Weights
  (`doublingPlay` instantiated with capped `mwFactor`).

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.isOnlineAlgorithm_doublingPlay`: causality of
  `doublingPlay H`.
* `Cslib.MachineLearning.OnlineLearning.Experts.doublingPlay_regret_le_sqrt`: black-box
  `(2 + √2) * C * √T` horizon-free regret bound ([BlumMansour2007AGT, §4.3.2 note, p. 85, and
  §4.3.3 footnote 1, p. 87]).
* `Cslib.MachineLearning.OnlineLearning.Experts.isOnlineAlgorithm_doublingMW`,
  `Cslib.MachineLearning.OnlineLearning.Experts.doublingMW_regret_le_sqrt`: horizon-free
  Polynomial Weights achieving `(4 + 2 * √2) * √(T * ln N)` for all `T : ℕ`.

## References

* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Real

variable {ι : Type*} [Fintype ι]

/-! ### Generic geometric-epoch doubling wrapper -/

/-- **Doubling-trick wrapper** [BlumMansour2007AGT, §4.3.2 note, p. 85, and §4.3.3 footnote 1,
p. 87]: partitions rounds into geometric epochs `k = 0, 1, 2, …` of length `2 ^ k` covering
`[2 ^ k - 1, 2 ^ (k + 1) - 1)`, running a fresh instance of `H (2 ^ k)` in epoch `k`. -/
def doublingPlay (H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) : ι → ℝ :=
  let k := Nat.log 2 (t + 1)
  let start := 2 ^ k - 1
  H (2 ^ k) (fun s => ℓ (start + s)) (t - start)

private theorem epoch_start_le (t : ℕ) : 2 ^ Nat.log 2 (t + 1) - 1 ≤ t := by
  have h := Nat.pow_log_le_self 2 (by omega : t + 1 ≠ 0)
  omega

private theorem epoch_log_eq {k r : ℕ} (hr : r < 2 ^ k) :
    Nat.log 2 ((2 ^ k - 1 + r) + 1) = k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : 2 ^ k ≤ (2 ^ k - 1 + r) + 1 := by omega
  have h2 : (2 ^ k - 1 + r) + 1 < 2 ^ (k + 1) := by
    rw [pow_succ]
    omega
  exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2))
    (Nat.le_log_of_pow_le (by decide) h1)

omit [Fintype ι] in
/-- For `r < 2 ^ k`, `doublingPlay H ℓ (2 ^ k - 1 + r)` evaluates epoch `k`'s learner `H (2 ^ k)` at
in-epoch step `r`. -/
theorem doublingPlay_epoch (H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ℓ : ℕ → ι → ℝ)
    {k r : ℕ} (hr : r < 2 ^ k) :
    doublingPlay H ℓ (2 ^ k - 1 + r) = H (2 ^ k) (fun s => ℓ (2 ^ k - 1 + s)) r := by
  simp only [doublingPlay, epoch_log_eq hr, Nat.add_sub_cancel_left]

/-- If every horizon-indexed learner `H m` is a causal online algorithm, then `doublingPlay H` is
a single horizon-free causal online algorithm. -/
theorem isOnlineAlgorithm_doublingPlay {H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hH : ∀ m, IsOnlineAlgorithm (H m)) :
    IsOnlineAlgorithm (doublingPlay H) where
  nonneg {ℓ t} hℓ i := by
    dsimp only [doublingPlay]
    have hst := epoch_start_le t
    exact (hH _).nonneg (fun s hs j => hℓ (2 ^ Nat.log 2 (t + 1) - 1 + s) (by omega) j) i
  sum_eq_one {ℓ t} hℓ := by
    dsimp only [doublingPlay]
    have hst := epoch_start_le t
    exact (hH _).sum_eq_one (fun s hs j => hℓ (2 ^ Nat.log 2 (t + 1) - 1 + s) (by omega) j)
  congr {ℓ ℓ' t} hℓ h := by
    dsimp only [doublingPlay]
    have hst := epoch_start_le t
    exact (hH _).congr
      (fun s hs j => hℓ (2 ^ Nat.log 2 (t + 1) - 1 + s) (by omega) j)
      (fun s hs => h (2 ^ Nat.log 2 (t + 1) - 1 + s) (by omega))

/-- Regret on any prefix of length `r ≤ 2 ^ k` of epoch `k` is bounded by `C * √(2 ^ k)`, via
zero-padding the remaining rounds in `[0, 1]`. -/
private theorem doublingPlay_epoch_prefix_le {H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hH : ∀ m, IsOnlineAlgorithm (H m)) {C : ℝ}
    (hreg : ∀ m (c : ℕ → ι → ℝ), (∀ s < m, ∀ i, c s i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i : ι, ∑ s ∈ range m, ∑ j, H m c s j * c s j ≤ ∑ s ∈ range m, c s i + C * √(m : ℝ))
    {ℓ : ℕ → ι → ℝ} {k r : ℕ} (hr : r ≤ 2 ^ k)
    (hℓ : ∀ s < r, ∀ i, ℓ (2 ^ k - 1 + s) i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ s ∈ range r, ∑ j, doublingPlay H ℓ (2 ^ k - 1 + s) j * ℓ (2 ^ k - 1 + s) j ≤
      ∑ s ∈ range r, ℓ (2 ^ k - 1 + s) i + C * √((2 ^ k : ℕ) : ℝ) := by
  let c : ℕ → ι → ℝ := fun s j => if s < r then ℓ (2 ^ k - 1 + s) j else 0
  have hc_mem : ∀ s < 2 ^ k, ∀ j, c s j ∈ Set.Icc (0 : ℝ) 1 := fun s _ j => by
    dsimp only [c]
    split_ifs with hs
    · exact hℓ s hs j
    · exact ⟨le_rfl, zero_le_one⟩
  have hbd := hreg (2 ^ k) c hc_mem i
  have hsplit_lhs : ∑ s ∈ range (2 ^ k), ∑ j, H (2 ^ k) c s j * c s j =
      ∑ s ∈ range r, ∑ j, doublingPlay H ℓ (2 ^ k - 1 + s) j * ℓ (2 ^ k - 1 + s) j := by
    rw [← sum_range_add_sum_Ico _ hr]
    have htail : ∑ s ∈ Ico r (2 ^ k), ∑ j, H (2 ^ k) c s j * c s j = 0 :=
      sum_eq_zero fun s hs => sum_eq_zero fun j _ => by
        have hnot : ¬ s < r := not_lt.mpr (mem_Ico.mp hs).1
        simp only [c, hnot, ↓reduceIte, mul_zero]
    rw [htail, add_zero]
    refine sum_congr rfl fun s hs => ?_
    have hs_lt : s < r := mem_range.mp hs
    have hcongr : H (2 ^ k) c s = doublingPlay H ℓ (2 ^ k - 1 + s) := by
      rw [doublingPlay_epoch H ℓ (lt_of_lt_of_le hs_lt hr)]
      exact (hH (2 ^ k)).congr (fun u hu => hc_mem u (lt_of_lt_of_le (lt_trans hu hs_lt) hr))
        fun u hu => by funext j; simp only [c, lt_trans hu hs_lt, ↓reduceIte]
    rw [hcongr]
    exact sum_congr rfl fun j _ => by simp only [c, hs_lt, ↓reduceIte]
  have hsplit_rhs : ∑ s ∈ range (2 ^ k), c s i = ∑ s ∈ range r, ℓ (2 ^ k - 1 + s) i := by
    rw [← sum_range_add_sum_Ico _ hr]
    have htail : ∑ s ∈ Ico r (2 ^ k), c s i = 0 :=
      sum_eq_zero fun s hs => by
        have hnot : ¬ s < r := not_lt.mpr (mem_Ico.mp hs).1
        simp only [c, hnot, ↓reduceIte]
    rw [htail, add_zero]
    exact sum_congr rfl fun s hs => by simp only [c, mem_range.mp hs, ↓reduceIte]
  rw [hsplit_lhs, hsplit_rhs] at hbd
  exact hbd

private theorem sum_sqrt_two_pow_le (K : ℕ) :
    ∑ k ∈ range (K + 1), √((2 ^ k : ℕ) : ℝ) ≤ (2 + √2) * √((2 ^ K : ℕ) : ℝ) := by
  induction K with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.cast_one, sqrt_one, mul_one]
    linarith [sqrt_nonneg 2]
  | succ K ih =>
    rw [sum_range_succ]
    have hstep : √((2 ^ (K + 1) : ℕ) : ℝ) = √2 * √((2 ^ K : ℕ) : ℝ) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, sqrt_mul (by norm_num)]
    have hsqrt2_sq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    have hfactor : (2 + √2) * √((2 ^ K : ℕ) : ℝ) + √((2 ^ (K + 1) : ℕ) : ℝ) =
        (2 + √2) * √((2 ^ (K + 1) : ℕ) : ℝ) := by
      calc (2 + √2) * √((2 ^ K : ℕ) : ℝ) + √((2 ^ (K + 1) : ℕ) : ℝ)
          = (2 + 2 * √2) * √((2 ^ K : ℕ) : ℝ) := by rw [hstep]; ring
        _ = (2 * √2 + √2 * √2) * √((2 ^ K : ℕ) : ℝ) := by rw [hsqrt2_sq]; ring
        _ = (2 + √2) * √((2 ^ (K + 1) : ℕ) : ℝ) := by rw [hstep]; ring
    linarith

private theorem sum_range_epoch_decomp (f : ℕ → ℝ) (K : ℕ) :
    ∑ t ∈ range (2 ^ K - 1), f t =
      ∑ k ∈ range K, ∑ s ∈ range (2 ^ k), f (2 ^ k - 1 + s) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hpos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have heq : 2 ^ (K + 1) - 1 = (2 ^ K - 1) + 2 ^ K := by rw [pow_succ]; omega
    rw [heq, sum_range_add, sum_range_succ, ih]

/-- **Generic horizon-free `√T` doubling-trick regret bound**
[BlumMansour2007AGT, §4.3.2 note, p. 85, and §4.3.3 footnote 1, p. 87]: if every horizon-indexed
causal online algorithm `H m` achieves external regret at most `C * √m` (`0 ≤ C`) on `[0, 1]`
losses, then the single horizon-free algorithm `doublingPlay H` achieves external regret at most
`(2 + √2) * C * √T` for *every* horizon `T : ℕ`. -/
theorem doublingPlay_regret_le_sqrt {H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hH : ∀ m, IsOnlineAlgorithm (H m)) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ m (c : ℕ → ι → ℝ), (∀ s < m, ∀ i, c s i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i : ι, ∑ s ∈ range m, ∑ j, H m c s j * c s j ≤ ∑ s ∈ range m, c s i + C * √(m : ℝ))
    {ℓ : ℕ → ι → ℝ} {T : ℕ} (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, ∑ j, doublingPlay H ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + (2 + √2) * C * √(T : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  set K := Nat.log 2 T
  have h2K_le : 2 ^ K ≤ T := Nat.pow_log_le_self 2 hTpos.ne'
  have hT_lt : T < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) T
  have hstart_le : 2 ^ K - 1 ≤ T := by omega
  set r := T - (2 ^ K - 1)
  have hr_le : r ≤ 2 ^ K := by rw [pow_succ] at hT_lt; omega
  have hT_eq : T = (2 ^ K - 1) + r := (Nat.add_sub_of_le hstart_le).symm
  -- Split `[0, T)` into completed epochs `0, …, K - 1` plus partial epoch `K` of length `r`:
  have hsplit (f : ℕ → ℝ) : ∑ t ∈ range T, f t =
      (∑ k ∈ range K, ∑ s ∈ range (2 ^ k), f (2 ^ k - 1 + s)) +
        ∑ s ∈ range r, f (2 ^ K - 1 + s) := by
    conv_lhs => rw [hT_eq]
    rw [sum_range_add, sum_range_epoch_decomp]
  rw [hsplit (fun t => ∑ j, doublingPlay H ℓ t j * ℓ t j), hsplit (fun t => ℓ t i)]
  have hfull : ∀ k ∈ range K,
      ∑ s ∈ range (2 ^ k), ∑ j, doublingPlay H ℓ (2 ^ k - 1 + s) j * ℓ (2 ^ k - 1 + s) j ≤
        ∑ s ∈ range (2 ^ k), ℓ (2 ^ k - 1 + s) i + C * √((2 ^ k : ℕ) : ℝ) := fun k hk => by
    have hk_lt : k < K := mem_range.mp hk
    refine doublingPlay_epoch_prefix_le hH hreg le_rfl (fun s hs j => hℓ _ ?_ j) i
    have hpow_le : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hk_lt
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ] at hpow_le
    omega
  have hlast : ∑ s ∈ range r, ∑ j, doublingPlay H ℓ (2 ^ K - 1 + s) j * ℓ (2 ^ K - 1 + s) j ≤
      ∑ s ∈ range r, ℓ (2 ^ K - 1 + s) i + C * √((2 ^ K : ℕ) : ℝ) :=
    doublingPlay_epoch_prefix_le hH hreg hr_le (fun s hs j => hℓ _ (by omega) j) i
  have hsum_full := sum_le_sum hfull
  rw [sum_add_distrib, ← mul_sum] at hsum_full
  have hgeom : C * (∑ k ∈ range K, √((2 ^ k : ℕ) : ℝ) + √((2 ^ K : ℕ) : ℝ)) ≤
      (2 + √2) * C * √(T : ℝ) := by
    rw [← sum_range_succ]
    calc C * ∑ k ∈ range (K + 1), √((2 ^ k : ℕ) : ℝ)
        ≤ C * ((2 + √2) * √((2 ^ K : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_two_pow_le K) hC
      _ = (2 + √2) * C * √((2 ^ K : ℕ) : ℝ) := by ring
      _ ≤ (2 + √2) * C * √(T : ℝ) :=
          mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast h2K_le)) (by positivity)
  linarith

/-! ### Horizon-free Polynomial Weights (`doublingMW`) -/

/-- **Horizon-free Polynomial Weights** (`doublingPlay` instantiated with capped `mwFactor`),
achieving `O(√(T ln N))` external regret for every horizon `T` without knowing `T` in advance
[BlumMansour2007AGT, §4.3.2 note, p. 85, and §4.3.3 footnote 1, p. 87]. -/
noncomputable def doublingMW : (ℕ → ι → ℝ) → ℕ → ι → ℝ :=
  doublingPlay fun m => prob (mwFactor (min √(log (Fintype.card ι) / m) (1 / 2)))

private theorem isOnlineAlgorithm_mwCapped [Nonempty ι] (m : ℕ) :
    IsOnlineAlgorithm
      (prob (mwFactor (min √(log (Fintype.card ι) / m) (1 / 2))) :
        (ℕ → ι → ℝ) → ℕ → ι → ℝ) :=
  isOnlineAlgorithm_prob (φ := mwFactor (min √(log (Fintype.card ι) / m) (1 / 2))) fun x hx => by
    rw [mwFactor_apply]
    have hnn : 0 ≤ min √(log (Fintype.card ι) / m) (1 / 2) :=
      le_min (sqrt_nonneg _) (by norm_num)
    have hle : min √(log (Fintype.card ι) / m) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    nlinarith [hx.1, hx.2]

/-- `doublingMW` is a causal horizon-free online experts algorithm. -/
theorem isOnlineAlgorithm_doublingMW [Nonempty ι] :
    IsOnlineAlgorithm (doublingMW (ι := ι)) :=
  isOnlineAlgorithm_doublingPlay isOnlineAlgorithm_mwCapped

/-- **Horizon-free external regret bound for `doublingMW`**: for every horizon `T : ℕ`, every
`[0, 1]`-valued loss sequence `ℓ`, and every expert `i`,
`∑ t < T, ⟨p t, ℓ t⟩ ≤ ∑ t < T, ℓ t i + (4 + 2 * √2) * √(T * ln N)`. -/
theorem doublingMW_regret_le_sqrt [Nonempty ι] {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, ∑ j, doublingMW ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + (4 + 2 * √2) * √(T * log (Fintype.card ι)) := by
  have hLnn : 0 ≤ log (Fintype.card ι) :=
    log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hbd := doublingPlay_regret_le_sqrt (isOnlineAlgorithm_mwCapped (ι := ι))
    (C := 2 * √(log (Fintype.card ι))) (by positivity)
    (fun m c hc k => (mw_regret_le_sqrt_of_mem_Icc hc k).trans_eq <| by
      rw [sqrt_mul (Nat.cast_nonneg m)]; ring)
    hℓ i
  refine hbd.trans_eq ?_
  rw [sqrt_mul (Nat.cast_nonneg T)]
  ring

end Cslib.MachineLearning.OnlineLearning.Experts
