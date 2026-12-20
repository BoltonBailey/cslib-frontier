/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.SliceSelfImprovement
import CslibFrontier.Foundations.Data.Finset.Holder

/-!
# Error budget for the low-individual-degree induction

The one-step pasting bound has a term proportional to the mean input error,
an exponential term from sampling, and additive terms depending on the ambient
verifier. This module bounds the additive terms by one common fractional power.
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Finset
open scoped BigOperators Real

/-- Sum of the fractional powers of the three branch losses and the degree-to-field-size ratio. -/
@[expose] noncomputable def inductionLossTerm (ε δ γ r : ℝ) : ℝ :=
  ε ^ (1 / 128 : ℝ) + δ ^ (1 / 128 : ℝ) + γ ^ (1 / 128 : ℝ) + r ^ (1 / 128 : ℝ)

private theorem inductionLossTerm_nonneg {ε δ γ r : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hr : 0 ≤ r) :
    0 ≤ inductionLossTerm ε δ γ r := by
  unfold inductionLossTerm
  positivity

private theorem sqrt_le_scaled {x m u u2 c b : ℝ}
    (hm : 1 ≤ m) (hu : 0 ≤ u) (hb : 0 ≤ b) (hx : x ≤ c * m * u2)
    (hbc : c ≤ b ^ 2 := by norm_num) (hsq : u2 = u ^ 2 := by ring) :
    √x ≤ b * m * u := by
  rw [Real.sqrt_le_left (by positivity), show (b * m * u) ^ 2 = b ^ 2 * m ^ 2 * u ^ 2 by ring]
  have : m ≤ m ^ 2 := by nlinarith
  exact (hsq ▸ hx).trans (by gcongr)

/-- The additive pasting terms are controlled uniformly for positive degree. -/
theorem slicePastingError_le (m : ℝ) (k : ℕ) (q ε δ γ r σ θ : ℝ)
    (hm : 1 ≤ m) (hk : 0 < k) (hrq : 1 / q ≤ r)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ≤ 1 / 2) :
    slicePastingError m k q ε δ γ r σ θ ≤
      σ / (1 - θ) + Real.exp (-(θ ^ 2 * k) / 2) +
        100000 * (k : ℝ) ^ 2 * m * inductionLossTerm ε δ γ r := by
  rcases hε, hδ, hγ, hr with ⟨⟨hε₀, hε₁⟩, ⟨hδ₀, hδ₁⟩, ⟨hγ₀, hγ₁⟩, ⟨hr₀, hr₁⟩⟩
  let s := max (max ε δ) (max γ r)
  have ⟨hεs, hδs, hγs, hrs⟩ : ε ≤ s ∧ δ ≤ s ∧ γ ≤ s ∧ r ≤ s :=
    ⟨le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hε₀.trans hεs, max_le (max_le hε₁ hδ₁) (max_le hγ₁ hr₁)⟩
  let t := s ^ (1 / 128 : ℝ)
  have ht₀ : 0 ≤ t := Real.rpow_nonneg hs.1 _
  have ht₁ : t ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by norm_num)
  have hs32 : s ^ (1 / 32 : ℝ) = t ^ 4 :=
    (congrArg (s ^ ·) (by norm_num : (1 / 32 : ℝ) = 1 / 128 * (4 : ℕ))).trans <|
      (Real.rpow_mul hs.1 _ _).trans (Real.rpow_natCast t 4)
  have hs4 : s ≤ t ^ 4 := hs32 ▸ Real.self_le_rpow_of_le_one hs.1 hs.2 (by norm_num)
  have ht42 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht₀ ht₁ (by norm_num)
  have ht21 : t ^ 2 ≤ t := by nlinarith
  have hsum : t ≤ inductionLossTerm ε δ γ r := by
    rcases max_choice (max ε δ) (max γ r) with hm' | hm' <;>
      [rcases max_choice ε δ with h' | h'; rcases max_choice γ r with h' | h'] <;>
      simpa only [t, s, hm', h', inductionLossTerm] using by
        linarith [Real.rpow_nonneg hε₀ (1 / 128 : ℝ), Real.rpow_nonneg hδ₀ (1 / 128 : ℝ),
          Real.rpow_nonneg hγ₀ (1 / 128 : ℝ), Real.rpow_nonneg hr₀ (1 / 128 : ℝ)]
  let ζ := 3000 * m * (ε ^ (1 / 32 : ℝ) + δ ^ (1 / 32 : ℝ) + r ^ (1 / 32 : ℝ))
  let c :=
    32 * (4 * √(2 * ζ) + 2 * √(64 * m * γ) + 2 * √ζ + 2 * √ζ) + 30 * ζ + 20 * ((m - 1) * r)
  have hz4 : ζ ≤ 9000 * m * t ^ 4 := by
    have h0 : (0 : ℝ) ≤ 1 / 32 := by norm_num
    nlinarith only [hm, hs32, Real.rpow_le_rpow hε₀ hεs h0,
      Real.rpow_le_rpow hδ₀ hδs h0, Real.rpow_le_rpow hr₀ hrs h0]
  have hqterm : (m - 1) * r ≤ m * t ^ 4 := by nlinarith only [hm, hr₀, hrs.trans hs4]
  have hsqrtZ : √ζ ≤ 100 * m * t ^ 2 := sqrt_le_scaled hm (by positivity) (by norm_num) hz4
  have hsqrt2Z : √(2 * ζ) ≤ 140 * m * t ^ 2 := sqrt_le_scaled hm (by positivity) (by norm_num)
    (show 2 * ζ ≤ 18000 * m * t ^ 4 by linarith only [hz4])
  have hγsqrt : √(64 * m * γ) ≤ 8 * m * t ^ 2 := sqrt_le_scaled hm (by positivity) (by norm_num)
    (show 64 * m * γ ≤ 64 * m * t ^ 4 by nlinarith only [hm, hγs.trans hs4])
  have hv' : √(8 * m * ε + 4 * δ) ≤ 4 * m * t := sqrt_le_scaled hm ht₀ (by norm_num)
    (show 8 * m * ε + 4 * δ ≤ 16 * m * t ^ 2 by
      nlinarith only [hm, ht42, hεs.trans hs4, hδs.trans hs4])
  have he : √(162 * c + 176 * ζ) ≤ 8000 * m * t := sqrt_le_scaled hm ht₀ (by norm_num)
    (show 162 * c + 176 * ζ ≤ 64000000 * m * t ^ 2 by
      dsimp only [c]
      nlinarith only [hsqrtZ, hsqrt2Z, hγsqrt, hz4, hqterm, ht42, hm])
  have hk₁ : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk₂ : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk₁]
  have hmt : 0 ≤ m * t := by positivity
  have hz' : ζ ≤ 9000 * m * t := by nlinarith only [hz4, ht42, ht21, hm]
  have hq' : (m - 1) * r ≤ m * t := by nlinarith only [hqterm, ht42, ht21, hm]
  have hsz' : √(2 * ζ) ≤ 140 * m * t := by nlinarith only [hsqrt2Z, ht21, hm]
  have hzθ : ζ / (1 - θ) ≤ 18000 * m * t :=
    (div_le_iff₀ (by linarith only [hθ])).2 (by nlinarith only [hz', hθ, hmt])
  have hchoose : (k.choose 2 : ℝ) / q ≤ (k : ℝ) ^ 2 * m * t := by
    rw [div_eq_mul_one_div, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hrq.trans <| hrs.trans
      (by nlinarith only [hs4, ht42, ht21, hm, ht₀])) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow k 2) hmt)
  dsimp only [slicePastingError]
  rw [add_div]
  calc
    _ ≤ σ / (1 - θ) + 18000 * m * t + Real.exp (-(θ ^ 2 * k) / 2) +
        3 * ((k : ℝ) ^ 2 * (140 * m * t) + (k : ℝ) ^ 2 * (8000 * m * t)) +
        3 * ((k : ℝ) ^ 2 * m * t) + m * t + 2 * (k : ℝ) ^ 2 * (9000 * m * t) +
        (3 * (k : ℝ) ^ 2) * (4 * m * t) + 2 * k * k * (8000 * m * t) := by
      gcongr
      · linarith only [(Real.sqrt_le_left (by norm_num)).mpr (by norm_num : (2 : ℝ) ≤ 2 ^ 2),
          hk₁, hk₂]
      · linarith only [hk₁, hk₂]
      · exact Nat.cast_le.mpr (Nat.sub_le k 1)
    _ ≤ σ / (1 - θ) + Real.exp (-(θ ^ 2 * k) / 2) + 100000 * (k : ℝ) ^ 2 * m * t := by
      nlinarith only [hk₁, hk₂, hmt]
    _ ≤ _ := by gcongr

/-- A closed error bound for the induction in dimension `m`. -/
@[expose] noncomputable def dimensionInductionError
    (m : ℝ) (k : ℕ) (ε δ γ r : ℝ) : ℝ :=
  m ^ 2 * (100000 * (k : ℝ) ^ 2 * m * inductionLossTerm ε δ γ r +
    Real.exp (-(k : ℝ) / (80000 * m ^ 2)))

/-- The induction budget covers the errors in the one-coordinate and degree-zero cases. -/
theorem baseError_le_dimensionInductionError {m ε δ γ r : ℝ} {k : ℕ}
    (hm : 1 ≤ m) (hk : 0 < k) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) :
    8 * m * ε + 2 * δ ≤ dimensionInductionError m k ε δ γ r := by
  rcases hε, hδ with ⟨⟨hε₀, hε₁⟩, ⟨hδ₀, hδ₁⟩⟩
  have hlin : 8 * m * ε + 2 * δ ≤ (8 * m + 2) * inductionLossTerm ε δ γ r := by
    unfold inductionLossTerm
    nlinarith only [hm, hε₀, hδ₀,
      Real.self_le_rpow_of_le_one hε₀ hε₁ (by norm_num : (1 / 128 : ℝ) ≤ 1),
      Real.self_le_rpow_of_le_one hδ₀ hδ₁ (by norm_num : (1 / 128 : ℝ) ≤ 1),
      Real.rpow_nonneg hγ (1 / 128 : ℝ), Real.rpow_nonneg hr (1 / 128 : ℝ)]
  have h1 : 1 ≤ m ^ 2 * (k : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (one_le_pow₀ (Nat.one_le_cast.mpr hk))
  unfold dimensionInductionError
  nlinarith only [hlin, mul_le_mul_of_nonneg_right
    (by nlinarith only [hm, h1] : 8 * m + 2 ≤ m ^ 2 * (100000 * (k : ℝ) ^ 2 * m))
    (inductionLossTerm_nonneg hε₀ hδ₀ hγ hr),
    Real.exp_pos (-(k : ℝ) / (80000 * m ^ 2)), sq_nonneg m]

/-- The factor from averaging restricted losses is absorbed by the ambient dimension. -/
theorem mul_expect_inductionLossTerm_le {X : Type*} [Fintype X] [Nonempty X]
    {m M ε δ γ r : ℝ} {e f g : X → ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hr : 0 ≤ r)
    (he : ∀ x, 0 ≤ e x) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h₁ : m * (𝔼 x, e x) ≤ M * ε) (h₂ : 𝔼 x, f x ≤ δ)
    (h₃ : m * (𝔼 x, g x) ≤ M * γ) :
    m * (𝔼 x, inductionLossTerm (e x) (f x) (g x) r) ≤
      M * inductionLossTerm ε δ γ r := by
  have hlp {u : X → ℝ} {c : ℝ} (hu : ∀ x, 0 ≤ u x) (h : m * (𝔼 x, u x) ≤ M * c) :=
    Fintype.mul_expect_rpow_le_of_mul_expect_le hu hm hmM (p := 1 / 128) (by norm_num)
      (by norm_num) h
  simp only [inductionLossTerm, expect_add_distrib, Fintype.expect_const]
  linarith only [hlp he h₁, hlp (c := δ) hf
      (by nlinarith [expect_nonneg (s := univ) fun x _ => hf x]),
    hlp hg h₃, mul_le_mul_of_nonneg_right hmM (Real.rpow_nonneg hr (1 / 128 : ℝ))]

/-- One recurrence step with the pasting threshold chosen for the ambient dimension. -/
theorem slicePastingError_le_dimensionInductionError {m q ε δ γ r σ : ℝ} {k : ℕ}
    (hm : 1 ≤ m) (hk : 0 < k) (hrq : 1 / q ≤ r)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hσ : σ ≤ m ^ 2 * (100000 * (k : ℝ) ^ 2 * (m + 1) * inductionLossTerm ε δ γ r +
      Real.exp (-(k : ℝ) / (80000 * m ^ 2)))) :
    slicePastingError (m + 1) k q ε δ γ r σ (1 / (200 * (m + 1))) ≤
      dimensionInductionError (m + 1) k ε δ γ r := by
  let M := m + 1
  let θ : ℝ := 1 / (200 * M)
  let b := 100000 * (k : ℝ) ^ 2 * M * inductionLossTerm ε δ γ r
  let E := Real.exp (-(k : ℝ) / (80000 * M ^ 2))
  have hθ : θ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hsampling : -(θ ^ 2 * k) / 2 = -(k : ℝ) / (80000 * M ^ 2) := by
    dsimp only [θ]
    field_simp
    ring
  have hb : 0 ≤ b := mul_nonneg (by positivity) (inductionLossTerm_nonneg hε.1 hδ.1 hγ.1 hr.1)
  have hE : Real.exp (-(k : ℝ) / (80000 * m ^ 2)) ≤ E := by
    simp only [E, neg_div]
    gcongr
    linarith
  have hscale : m ^ 2 / (1 - θ) + 1 ≤ M ^ 2 := by
    rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
    nlinarith [show θ * M = 1 / 200 by
      simp only [θ, one_div, mul_inv, inv_mul_cancel_right₀ (by positivity : M ≠ 0)]]
  refine (slicePastingError_le M k q ε δ γ r σ θ (by linarith) hk hrq hε hδ hγ hr hθ).trans ?_
  rw [hsampling]
  exact (show σ / (1 - θ) + E + b ≤ (m ^ 2 / (1 - θ) + 1) * (b + E) by
    linarith [div_le_div_of_nonneg_right (hσ.trans (by gcongr) : σ ≤ m ^ 2 * (b + E))
      (show 0 ≤ 1 - θ by linarith), mul_div_right_comm (m ^ 2) (b + E) (1 - θ)]).trans
    (mul_le_mul_of_nonneg_right hscale (by positivity))

/-- Increasing the sample count by at most a factor of 400 increases the
induction bound by at most the square of that factor. -/
theorem dimensionInductionError_pad {m ε δ γ r : ℝ} {k K : ℕ}
    (hm : 0 ≤ m) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hr : 0 ≤ r)
    (hk : k ≤ K) (hK : K ≤ 400 * k) :
    dimensionInductionError m K ε δ γ r ≤ 160000 * dimensionInductionError m k ε δ γ r := by
  unfold dimensionInductionError
  rw [mul_left_comm (160000 : ℝ)]
  gcongr
  nlinarith [show (K : ℝ) ^ 2 ≤ 160000 * (k : ℝ) ^ 2 by
      nlinarith [show (K : ℝ) ≤ 400 * k by exact_mod_cast hK],
    mul_nonneg hm (inductionLossTerm_nonneg hε hδ hγ hr),
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le (α := ℝ).mpr hk))
      (by positivity : 0 ≤ 80000 * m ^ 2)), Real.exp_pos (-(k : ℝ) / (80000 * m ^ 2))]

/-- If the field is too small for the padded sample count, the degree ratio
already makes the stated error bound at least one. -/
theorem one_le_dimensionInductionError_of_large_ratio {m ε δ γ r : ℝ} {k : ℕ}
    (hm : 1 ≤ m) (hk : 0 < k) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hr : 1 / (400 * (k : ℝ)) ≤ r) :
    1 ≤ dimensionInductionError m k ε δ γ r := by
  have hR : 1 / (400 * (k : ℝ)) ≤ inductionLossTerm ε δ γ r := by
    unfold inductionLossTerm
    linarith [(Real.self_le_rpow_of_le_one (by positivity) ((div_le_one (by positivity)).2
      (by linarith [Nat.one_le_cast (α := ℝ).mpr hk]))
      (by norm_num : (1 / 128 : ℝ) ≤ 1)).trans
      (Real.rpow_le_rpow (by positivity) hr (by norm_num)),
      show 0 ≤ ε ^ (1 / 128 : ℝ) + δ ^ (1 / 128 : ℝ) + γ ^ (1 / 128 : ℝ) by positivity]
  unfold dimensionInductionError
  have hterm : 1 ≤ 100000 * (k : ℝ) ^ 2 * m * inductionLossTerm ε δ γ r := by
    nlinarith [(div_le_iff₀' (by positivity)).mp hR,
      show 400 * (k : ℝ) ≤ 100000 * (k : ℝ) ^ 2 * m by nlinarith [Nat.one_le_cast (α := ℝ).mpr hk],
      le_trans (by positivity) hR]
  nlinarith [one_le_pow₀ hm (n := 2), Real.exp_pos (-(k : ℝ) / (80000 * m ^ 2))]

end Cslib.PCP.LowIndividualDegree
