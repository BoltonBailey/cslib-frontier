/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Data.Code.BallVolume
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The finite Gilbert–Varshamov bound over a finite field

A linear code extends by one dimension whenever the balls of a prescribed radius about
its words fail to cover the ambient space. The entropy bound on their volume then yields
a code at the rounded-up Gilbert–Varshamov dimension.

## Main results

* `Cslib.Code.exists_linearCode_of_le_entropyRate` gives the forward entropy bound.
* `Cslib.Code.exists_linearCode_invQaryEntropy` gives the inverse form of [Roth2006],
  Theorem 12.4.
-/

public section

namespace Cslib.Code

open Finset Module Real Submodule

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

private theorem exists_far_word (C : Submodule F (Fin n → F)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (1 - 1 / (Fintype.card F : ℝ)))
    (hk : (finrank F C : ℝ) < n * (1 - qaryEntropy (Fintype.card F) θ / log (Fintype.card F))) :
    ∃ x : Fin n → F, ∀ y ∈ C, ⌊θ * n⌋₊ < hammingDist y x := by
  classical
  have hn : 0 < n := by
    by_contra! h
    simp only [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hk
    exact hk.not_ge (Nat.cast_nonneg _)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let q := Fintype.card F
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hlog := log_pos hq
  have hsize : (q : ℝ) ^ finrank F C * exp (n * qaryEntropy q θ) < (q : ℝ) ^ n := by
    rw [← exp_log (zero_lt_one.trans hq), ← exp_natCast_mul, ← exp_natCast_mul,
      ← exp_add, exp_lt_exp]
    have h := mul_lt_mul_of_pos_right hk hlog
    change _ < _ * (1 - qaryEntropy q θ / log q) * log q at h
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hlog.ne'] at h
    linarith
  by_contra! h
  let B (y : C) : Finset (Fin n → F) := {x : Fin n → F | hammingDist y.val x ≤ ⌊θ * n⌋₊}
  have hcard : #(univ : Finset (Fin n → F)) ≤ ∑ y : C, #(B y) := by
    refine card_le_sum_card fun x _ => ?_
    obtain ⟨y, hy, hyx⟩ := h x
    exact ⟨⟨y, hy⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hyx⟩⟩
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  apply hsize.not_ge
  calc (q : ℝ) ^ n
    _ ≤ ∑ y : C, (#(B y) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _y : C, exp (n * qaryEntropy q θ) := by
      refine sum_le_sum fun y _ => ?_
      have hvol := card_filter_hammingDist_le_le_exp_mul_qaryEntropy
        (β := fun _ : Fin n => F) (fun _ => rfl) y.val hθ.2 (r := ⌊θ * n⌋₊) (by
          rw [Fintype.card_fin]
          exact Nat.floor_le (mul_nonneg hθ.1 (Nat.cast_nonneg _)))
      rwa [Fintype.card_fin] at hvol
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        card_linearCode_eq_pow_finrank, Nat.cast_pow]

/-- The forward Gilbert–Varshamov bound [Roth2006], Theorem 4.10 (p. 107), strengthened by
allowing the dimension `k = nR` to round up to `⌈n(1 - H_q(θ))⌉` and requiring distance
strictly greater than `θ n`. We include `θ = 0` and zero length or dimension.
The field has size `q`, and division by `log q` converts entropy from nats to base `q`. -/
theorem exists_linearCode_of_le_entropyRate {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (1 - 1 / (Fintype.card F : ℝ)))
    (hk : (k : ℝ) < n * (1 - qaryEntropy (Fintype.card F) θ / log (Fintype.card F)) + 1) :
    ∃ C : Submodule F (Fin n → F), finrank F C = k ∧
      (⌊θ * n⌋₊ : ℕ∞) < minDist (C : Set (Fin n → F)) := by
  induction k with
  | zero =>
    refine ⟨⊥, by simp, natCast_lt_minDist_iff.mpr ?_⟩
    simp
  | succ k ih =>
    rw [Nat.cast_succ, add_lt_add_iff_right] at hk
    obtain ⟨C, hC, hd⟩ := ih (by linarith)
    obtain ⟨x, hx⟩ := exists_far_word F C hθ (hC.symm ▸ hk)
    have hxC : x ∉ C := fun h => by simpa using hx x h
    refine ⟨C ⊔ F ∙ x, by rw [finrank_sup_span_singleton hxC, hC], ?_⟩
    rw [← ENat.natCast_add_one_le_iff, le_minDist_iff_hammingNorm] at hd ⊢
    intro z hz hz0
    obtain ⟨y, hy, w, hw, rfl⟩ := mem_sup.mp hz
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw
    by_cases ha : a = 0
    · simp only [ha, zero_smul, add_zero] at hz0 ⊢
      exact hd y hy hz0
    -- Normalizing the new coefficient expresses the weight as distance from the old code.
    have h := hx (-(a⁻¹ • y)) (C.neg_mem (C.smul_mem _ hy))
    rw [_root_.hammingDist_eq_hammingNorm, neg_neg] at h
    apply Nat.cast_le.mpr
    refine Nat.succ_le_of_lt (h.trans_le ?_)
    simpa only [smul_add, inv_smul_smul₀ ha] using
      (hammingNorm_smul_le_hammingNorm (k := a⁻¹) (x := y + a • x))

/-- Inverse of the base-`q` entropy on the increasing branch `[0, 1 - 1/q]`, for
`q ≥ 2` and `s ∈ [0, 1]` [Roth2006], §12.3, p. 372. -/
noncomputable def invQaryEntropy (q : ℕ) (s : ℝ) : ℝ :=
  Function.invFunOn (qaryEntropy q) (Set.Icc 0 (1 - 1 / q)) (s * log q)

/-- The inverse is characterized uniquely on its whole domain, including both endpoints. -/
theorem invQaryEntropy_eq_iff {q : ℕ} (hq : 2 ≤ q) {s θ : ℝ} (hs : s ∈ Set.Icc 0 1) :
    invQaryEntropy q s = θ ↔
      θ ∈ Set.Icc 0 (1 - 1 / (q : ℝ)) ∧ qaryEntropy q θ / log q = s := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hlog := log_pos hq'
  have hθ : 0 ≤ 1 - 1 / (q : ℝ) :=
    sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hq')).mpr hq'.le)
  rw [div_eq_iff hlog.ne']
  constructor
  · rintro rfl
    apply Function.invFunOn_pos
    apply intermediate_value_Icc hθ qaryEntropy_continuous.continuousOn
    rw [qaryEntropy_zero, qaryEntropy_one_sub_one_div hq]
    exact ⟨mul_nonneg hs.1 hlog.le, mul_le_of_le_one_left hlog.le hs.2⟩
  · rintro ⟨hmem, heq⟩
    unfold invQaryEntropy
    rw [← heq]
    exact (qaryEntropy_strictMonoOn hq).injOn.leftInvOn_invFunOn hmem

/-- **Gilbert–Varshamov bound in inverse form** [Roth2006], Theorem 12.4, p. 372.
For a finite field `F` of size `q`, parameter `r ∈ [0, 1]` and any `k ≤ ⌈rn⌉`,
there is a linear code of length `n`, dimension `k` and distance at least `H_q⁻¹(1-r) n`.
Roth takes `k = rn`. We prove strict inequality and allow zero length or dimension, when the
zero code has infinite minimum distance. At `r = 1` the inverse is zero. -/
theorem exists_linearCode_invQaryEntropy {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    (hk : (k : ℝ) < r * n + 1) :
    ∃ C : Submodule F (Fin n → F), finrank F C = k ∧
      (⌊invQaryEntropy (Fintype.card F) (1 - r) * n⌋₊ : ℕ∞) <
        minDist (C : Set (Fin n → F)) := by
  have hs : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  obtain ⟨hθ, heq⟩ := (invQaryEntropy_eq_iff (Fintype.one_lt_card (α := F)) hs).mp rfl
  refine exists_linearCode_of_le_entropyRate F hθ ?_
  rwa [heq, sub_sub_cancel, mul_comm]

end Cslib.Code
