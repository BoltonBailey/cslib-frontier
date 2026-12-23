/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

import CslibFrontier.Probability.JohnsonLindenstrauss
import CslibFrontier.Probability.JohnsonLindenstraussLowerBound
import CslibFrontier.Probability.JohnsonLindenstrauss.Packing
import Mathlib.Analysis.Complex.ExponentialBounds
-- `import all` so `#print axioms` resolves Mathlib's private `dist_nonneg'` leaked through
-- `PseudoMetricSpace.edist` under `backward.privateInPublic` in Lean 4.38.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs -- shake: keep

/-!
# Client tests for the Larsen–Nelson Johnson–Lindenstrauss lower bound

Two-sided `Θ(ε⁻² log n)` optimality witness pairing `exists_linearMap_forall_norm_sq_mem_Icc`
with `exists_points_le_dim_log_of_forall_norm_sq_mem_Icc`, concrete instantiations, and
`#print axioms` guards for every headline theorem across both modules.
-/

open Cslib.Probability

-- End-to-end two-sided `Θ(ε⁻² log n)` optimality witness: for every `n ≥ exp 72` and
-- `n ^ (-1 / 3) ≤ ε ≤ 1 / 24`, some `n`-point configuration in `EuclideanSpace ℝ (Fin n)`
-- embeds linearly into `⌈24 / ε² * log n⌉₊` dimensions (`JohnsonLindenstrauss.lean`), while
-- **every** (possibly nonlinear) `(1 ± ε)`-embedding requires at least `log n / (12 * 10^6 * ε²)`
-- dimensions (`JohnsonLindenstraussLowerBound.lean`).
example {n : ℕ} {ε : ℝ} (hε1 : ε ≤ 1 / 24)
    (hεn : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ε) (hn : Real.exp 72 ≤ (n : ℝ)) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin n),
      (∃ f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin ⌈24 / ε ^ 2 * Real.log n⌉₊),
        ∀ i j, ‖f (p i) - f (p j)‖ ^ 2 ∈
          Set.Icc ((1 - ε) * ‖p i - p j‖ ^ 2) ((1 + ε) * ‖p i - p j‖ ^ 2)) ∧
      (∀ {k : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)),
        (∀ i j, ‖g (p i) - g (p j)‖ ^ 2 ∈
          Set.Icc ((1 - ε) * ‖p i - p j‖ ^ 2) ((1 + ε) * ‖p i - p j‖ ^ 2)) →
        Real.log (n : ℝ) / (12 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 72) hn
  have hε0 : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hεn
  obtain ⟨p, hlb⟩ := exists_points_le_dim_log_of_forall_norm_sq_mem_Icc hε1 hεn hn
  have hub := exists_linearMap_forall_norm_sq_mem_Icc (Nat.cast_pos.1 hn_pos) p hε0 (by linarith)
    (Nat.le_ceil (24 / ε ^ 2 * Real.log n))
  exact ⟨p, hub, hlb⟩

-- Fully concrete instantiation (`n = 3 ^ 72`, `ε = 1 / 24`) discharging all side hypotheses to
-- verify non-vacuity of `exists_points_le_dim_log_of_forall_norm_sq_mem_Icc` in the kernel.
example :
    ∃ p : Fin (3 ^ 72) → EuclideanSpace ℝ (Fin (3 ^ 72)),
      ∀ {k : ℕ} (f : EuclideanSpace ℝ (Fin (3 ^ 72)) → EuclideanSpace ℝ (Fin k)),
        (∀ i j, ‖f (p i) - f (p j)‖ ^ 2 ∈
          Set.Icc ((1 - (1 / 24 : ℝ)) * ‖p i - p j‖ ^ 2)
            ((1 + (1 / 24 : ℝ)) * ‖p i - p j‖ ^ 2)) →
        Real.log ((3 ^ 72 : ℕ) : ℝ) / (12 * 10 ^ 6 * (1 / 24 : ℝ) ^ 2) ≤ (k : ℝ) := by
  have hn : Real.exp 72 ≤ ((3 ^ 72 : ℕ) : ℝ) := by
    have he3 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 72 = (Real.exp 1) ^ (72 : ℕ) := by
          rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ (3 : ℝ) ^ (72 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he3 72
      _ = ((3 ^ 72 : ℕ) : ℝ) := by norm_num
  have hεn : (((3 ^ 72 : ℕ) : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ (1 / 24 : ℝ) := by
    have hpow : (((3 ^ 72 : ℕ) : ℝ)) ^ (-(1 / 3 : ℝ)) = ((3 : ℝ) ^ (24 : ℕ))⁻¹ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show ((72 : ℕ) : ℝ) * -(1 / 3 : ℝ) = -((24 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hpow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
  exact exists_points_le_dim_log_of_forall_norm_sq_mem_Icc le_rfl hεn hn

-- Concrete distortion `ε = 1 / 24` instantiation of the `Ω(ε⁻² log (ε² n))` lower bound.
example {n : ℕ} (hn₁ : Real.exp 24 ≤ (1 / 24 : ℝ) ^ 2 * (n : ℝ))
    (hn₂ : 4 * (Real.log (10 / (1 / 24 : ℝ))) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 * (n : ℝ)) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin n),
      ∀ {k : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)),
        (∀ i j, ‖f (p i) - f (p j)‖ ^ 2 ∈
          Set.Icc ((1 - (1 / 24 : ℝ)) * ‖p i - p j‖ ^ 2)
            ((1 + (1 / 24 : ℝ)) * ‖p i - p j‖ ^ 2)) →
        Real.log ((1 / 24 : ℝ) ^ 2 * (n : ℝ)) / (4 * 10 ^ 6 * (1 / 24 : ℝ) ^ 2) ≤ (k : ℝ) :=
  exists_points_le_dim_of_forall_norm_sq_mem_Icc (by norm_num) le_rfl hn₁ hn₂

/--
info: 'Cslib.Probability.card_isSeparatedSubset_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_isSeparatedSubset_le

/--
info: 'Cslib.Probability.exists_points_le_dim_of_forall_norm_sq_mem_Icc_param' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_points_le_dim_of_forall_norm_sq_mem_Icc_param

/--
info: 'Cslib.Probability.exists_points_le_dim_of_forall_norm_sq_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_points_le_dim_of_forall_norm_sq_mem_Icc

/--
info: 'Cslib.Probability.exists_points_le_dim_log_of_forall_norm_sq_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_points_le_dim_log_of_forall_norm_sq_mem_Icc
