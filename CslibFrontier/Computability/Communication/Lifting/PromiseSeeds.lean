/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.PairAverage
public import CslibFrontier.Computability.Communication.Lifting.TripleAverage
import CslibFrontier.Computability.Communication.Lifting.SeedList
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith

/-!
# Common seeds for two families of tests

A single seed must control both the means of the first family and a sum of
squared means in each row of the second family. We add the two costs before
applying the short-list argument. The pointwise bound on each row keeps
the estimate independent of its length.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

section

variable {ι B T : Type*} [Fintype ι] [Fintype B]

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Ω]
    (fixed : Ω → Finset X) {δ : ℝ} (hδ : 0 ≤ δ)
    (havg : ∀ f : (X → Bool) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
      (𝔼 s, 𝔼 x, (𝔼 z, f ((fixed s).piecewise x z)) ^ 2) ≤ (𝔼 x, f x) ^ (1 + δ))

private noncomputable def testMean (b : Ω → X → Bool) (r : Ω × (X → Bool))
    (f : (X → Bool) → ℝ) : ℝ :=
  𝔼 z, f ((fixed r.1).piecewise (fun p => r.2 p ^^ b r.1 p) z)

include havg in
private theorem expect_sq_testMean_le (b : Ω → X → Bool) (f : (X → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (𝔼 r, testMean fixed b r f ^ 2) ≤ (𝔼 x, f x) ^ (1 + δ) := by
  rw [Fintype.expect_prod_type]
  refine le_trans ?_ (havg f hf)
  apply expect_le_expect
  intro s _
  let shift (x : X → Bool) (p : X) := x p ^^ b s p
  have hshift : Function.Involutive shift := by
    intro x
    funext p
    simp [shift]
  exact le_of_eq (Fintype.expect_equiv (hshift.toPerm shift) _ _ fun _ => rfl)

include hδ havg in
private theorem expect_sum_sq_testMean_le (b : Ω → X → Bool)
    (f : ι → (X → Bool) → ℝ) {ξ C : ℝ} (hξ : 0 < ξ)
    (hf : ∀ i x, f i x ∈ Set.Icc 0 1) (ha : ∀ i, 𝔼 x, f i x ≤ ξ)
    (hs : ∀ x, ∑ i, f i x ≤ C) :
    (𝔼 r, ∑ i, testMean fixed b r (f i) ^ 2) ≤ C * ξ ^ δ := by
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ i, (𝔼 x, f i x) * ξ ^ δ := by
      refine sum_le_sum fun i _ => (expect_sq_testMean_le fixed havg b (f i) (hf i)).trans ?_
      have hi : 0 ≤ 𝔼 x, f i x := expect_nonneg fun x _ => (hf i x).1
      rw [Real.rpow_add_of_nonneg hi zero_le_one hδ, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi (ha i) hδ) hi
    _ ≤ _ := by
      rw [← sum_mul, ← expect_sum_comm]
      exact mul_le_mul_of_nonneg_right (expect_le univ_nonempty fun x _ => hs x)
        (Real.rpow_nonneg hξ.le _)

include hδ havg in
private theorem exists_common_seeds [Nonempty Ω] (L H : Finset T) (g : T → (X → Bool) → ℝ)
    (t : T → ι → (X → Bool) → ℝ) (bits : B → Ω → X → Bool)
    {u α ξ K C : ℝ} (hu : 0 < u) (hξ : 0 < ξ) (hK : 0 < K)
    (hl : 4 * (L.card : ℝ) * α ^ (1 + δ) ≤ u ^ 2)
    (hh : 4 * K * (H.card : ℝ) * C * ξ ^ δ ≤ u ^ 2)
    (hg : ∀ T ∈ L, ∀ x, g T x ∈ Set.Icc 0 1)
    (ha : ∀ T ∈ L, 𝔼 x, g T x ≤ α)
    (ht : ∀ T ∈ H, ∀ i x, t T i x ∈ Set.Icc 0 1)
    (htξ : ∀ T ∈ H, ∀ i, 𝔼 x, t T i x ≤ ξ)
    (hs : ∀ T ∈ H, ∀ x, ∑ i, t T i x ≤ C)
    {m : ℕ} (hm : Fintype.card B < 2 ^ m) :
    ∃ (s : Fin m → Ω) (x : Fin m → X → Bool),
      ∀ b : B, ∃ k,
        (∀ T ∈ L, (𝔼 z, g T ((fixed (s k)).piecewise (fun p => x k p ^^ bits b (s k) p) z)) < u) ∧
        ∀ T ∈ H, (∑ i, (𝔼 z, t T i
          ((fixed (s k)).piecewise (fun p => x k p ^^ bits b (s k) p) z)) ^ 2) < u ^ 2 / K := by
  let light b r T := testMean fixed (bits b) r (g T) ^ 2
  let heavy b r T := ∑ i, testMean fixed (bits b) r (t T i) ^ 2
  have hl₀ b r T : 0 ≤ light b r T := sq_nonneg _
  have hh₀ b r T : 0 ≤ heavy b r T := sum_nonneg fun _ _ => sq_nonneg _
  let cost b r := (∑ T ∈ L, light b r T) + K * ∑ T ∈ H, heavy b r T
  have hc b r : 0 ≤ cost b r :=
    add_nonneg (sum_nonneg fun _ _ => hl₀ b r _)
      (mul_nonneg hK.le (sum_nonneg fun _ _ => hh₀ b r _))
  have he b : 𝔼 r, cost b r ≤ u ^ 2 / 2 := by
    have h₁ : (𝔼 r, ∑ T ∈ L, light b r T) ≤ u ^ 2 / 4 := by
      rw [expect_sum_comm]
      calc
        _ ≤ ∑ _T ∈ L, α ^ (1 + δ) := by
          refine sum_le_sum fun T hT =>
            (expect_sq_testMean_le fixed havg (bits b) (g T) (hg T hT)).trans ?_
          exact Real.rpow_le_rpow (expect_nonneg fun x _ => (hg T hT x).1) (ha T hT)
            (by positivity)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          linarith only [hl]
    have h₂ : K * (𝔼 r, ∑ T ∈ H, heavy b r T) ≤ u ^ 2 / 4 := by
      rw [expect_sum_comm]
      calc
        _ ≤ K * ∑ _T ∈ H, C * ξ ^ δ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun T hT => ?_) hK.le
          exact expect_sum_sq_testMean_le fixed hδ havg (bits b) (t T) hξ
            (ht T hT) (htξ T hT) (hs T hT)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          linarith only [hh]
    unfold cost
    rw [expect_add_distrib, ← mul_expect]
    linarith only [h₁, h₂]
  obtain ⟨p, hp⟩ := exists_low_cost_list cost hc (by positivity) he hm
  refine ⟨fun k => (p k).1, fun k => (p k).2, fun b => ?_⟩
  obtain ⟨k, hk⟩ := hp b
  unfold cost at hk
  refine ⟨k, fun T hT => ?_, fun T hT => ?_⟩
  · by_contra! hge
    apply hk.not_ge
    refine (pow_le_pow_left₀ hu.le hge 2).trans ?_
    exact le_add_of_le_of_nonneg
      (single_le_sum (f := light b (p k)) (fun _ _ => hl₀ b (p k) _) hT)
      (mul_nonneg hK.le (sum_nonneg fun _ _ => hh₀ b (p k) _))
  · rw [lt_div_iff₀ hK, mul_comm]
    refine lt_of_le_of_lt ?_ hk
    exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => hl₀ b (p k) _)
      (mul_le_mul_of_nonneg_left
        (single_le_sum (f := heavy b (p k)) (fun _ _ => hh₀ b (p k) _) hT) hK.le)

end

variable {ι B T : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]

/-- One list of seeds works for all rows. Within any row, the same seed
controls every individual test in `L` and every sum of squares in `H`. -/
theorem exists_promise_seeds (L H : Finset T) (g : T → ((ι × Fin 4) × Bool → Bool) → ℝ)
    (t : T → ι → ((ι × Fin 4) × Bool → Bool) → ℝ) (bits : B → ι × Fin 4 → Bool)
    {u α ξ K : ℝ} (hu : 0 < u) (hξ : 0 < ξ) (hK : 0 < K)
    (hl : 4 * (L.card : ℝ) * α ^ (4 / 3 : ℝ) ≤ u ^ 2)
    (hh : 4 * K * (H.card : ℝ) * 16 * ξ ^ (1 / 3 : ℝ) ≤ u ^ 2)
    (hg : ∀ T ∈ L, ∀ x, g T x ∈ Set.Icc 0 1)
    (ha : ∀ T ∈ L, 𝔼 x, g T x ≤ α)
    (ht : ∀ T ∈ H, ∀ i x, t T i x ∈ Set.Icc 0 1)
    (htξ : ∀ T ∈ H, ∀ i, 𝔼 x, t T i x ≤ ξ)
    (hs : ∀ T ∈ H, ∀ x, ∑ i, t T i x ≤ 16)
    {m : ℕ} (hm : Fintype.card B < 2 ^ m) :
    ∃ (s : Fin m → ι × Fin 4 → Bool) (x : Fin m → (ι × Fin 4) × Bool → Bool),
      ∀ b : B, ∃ k,
        (∀ T ∈ L, (𝔼 z, g T ((selected (s k)).piecewise (fun p => x k p ^^ bits b p.1) z)) < u) ∧
        ∀ T ∈ H, (∑ i, (𝔼 z, t T i
          ((selected (s k)).piecewise (fun p => x k p ^^ bits b p.1) z)) ^ 2) < u ^ 2 / K := by
  rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num] at hl
  refine exists_common_seeds selected (δ := 1 / 3) (by norm_num) ?_ L H g t
    (fun b _ p => bits b p.1) hu hξ hK hl hh hg ha ht htξ hs hm
  rw [show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num]
  exact expect_sq_pairAverage_le

/-- For triples within four-bit blocks, one free position is chosen per block.
The XOR offset may depend on this choice. All tests for a row share one seed. -/
theorem exists_triple_seeds (L H : Finset T) (g : T → (ι × Fin 4 → Bool) → ℝ)
    (t : T → ι → (ι × Fin 4 → Bool) → ℝ) (bits : B → (ι → Fin 4) → ι × Fin 4 → Bool)
    {u α ξ K : ℝ} (hu : 0 < u) (hξ : 0 < ξ) (hK : 0 < K)
    (hl : 4 * (L.card : ℝ) * α ^ (8 / 7 : ℝ) ≤ u ^ 2)
    (hh : 4 * K * (H.card : ℝ) * 4096 * ξ ^ (1 / 7 : ℝ) ≤ u ^ 2)
    (hg : ∀ T ∈ L, ∀ x, g T x ∈ Set.Icc 0 1)
    (ha : ∀ T ∈ L, 𝔼 x, g T x ≤ α)
    (ht : ∀ T ∈ H, ∀ i x, t T i x ∈ Set.Icc 0 1)
    (htξ : ∀ T ∈ H, ∀ i, 𝔼 x, t T i x ≤ ξ)
    (hs : ∀ T ∈ H, ∀ x, ∑ i, t T i x ≤ 4096)
    {m : ℕ} (hm : Fintype.card B < 2 ^ m) :
    ∃ (s : Fin m → ι → Fin 4) (x : Fin m → ι × Fin 4 → Bool),
      ∀ b : B, ∃ k,
        (∀ T ∈ L, (𝔼 z, g T
          ((tripleSelected (s k)).piecewise (fun p => x k p ^^ bits b (s k) p) z)) < u) ∧
        ∀ T ∈ H, (∑ i, (𝔼 z, t T i
          ((tripleSelected (s k)).piecewise (fun p => x k p ^^ bits b (s k) p) z)) ^ 2) <
            u ^ 2 / K := by
  rw [show (8 / 7 : ℝ) = 1 + 1 / 7 by norm_num] at hl
  refine exists_common_seeds tripleSelected (δ := 1 / 7) (by norm_num) ?_ L H g t bits
    hu hξ hK hl hh hg ha ht htξ hs hm
  rw [show (1 + 1 / 7 : ℝ) = 8 / 7 by norm_num]
  exact expect_sq_tripleAverage_le

end Cslib.Communication.Lifting
