/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.RampScheme.NestedCode
public import Mathlib.Algebra.Field.ZMod

/-!
# Ramp Secret-Sharing and Wiretap II Concrete Witnesses

Concrete non-vacuity and sharpness witnesses for
`CslibFrontier.Crypto.Protocols.SecretSharing.RampScheme` and
`CslibFrontier.Crypto.Protocols.SecretSharing.RampScheme.NestedCode`:

1. **Tight Packed Shamir `(t = 1, r = 3, n = 4)` linear ramp witness over `ZMod 7`** (`ℓ = 2`
   secrets at `![0, 1]`, `4` parties at `![2, 3, 4, 5]`):
   * `zmod7_isLinearRampScheme`: exact `IsLinearRampScheme 1 3`.
   * `zmod7_equivocation_profile`: exact linear equivocation `2 log₂ 7 → log₂ 7 → 0` across
     coalition sizes `1, 2, 3`.
   * `zmod7_yamamoto_sharp`: every party achieves `H(V_i) = log₂ 7 = H(S) / 2`, together with
     explicit witnesses of `yamamoto_max_shareEntropy_ge` and `yamamoto_card_secret_le_pow`
     (`49 ≤ 7 ^ 2`).
   * `zmod7_nonuniform_ramp`: genuinely non-uniform, positive-entropy secret prior `biasedPrior7`
     (weights `1/3` on `![3, 5]` and `2/3` on `![1, 2]`) still satisfies `IsRampScheme 1 3` with
     `0 < H(S | V_{0}) = H(S) < log₂ 49`.
   * `zmod7_not_isRampScheme_boundaries`: failing boundary witnesses `¬ IsRampScheme 2 3` and
     `¬ IsRampScheme 1 2`.
2. **Tight Packed Shamir `(t = 1, r = 4, n = 5)` linear ramp witness over `ZMod 11`** (`ℓ = 3`
   secrets at `![0, 1, 2]`, `5` parties at `![3, 4, 5, 6, 7]`):
   * `zmod11_isLinearRampScheme`: exact `IsLinearRampScheme 1 4`.
   * `zmod11_strict_intermediate_profile`: verifies two distinct intermediate coalitions (`|A| = 2`
     and `|A| = 3`, strictly between `t = 1` and `r = 4`) matching exact linear fractions
     `(2/3) H(S)` and `(1/3) H(S)` with strict chain `0 < H(S | V_{0,1,2}) < H(S | V_{0,1}) < H(S)`.
3. **Degenerate-threshold rejection regressions (`r ≤ t`)**:
   * `rampScheme_zero_gap_unguarded_collapse_rejected`: witnesses that on a constant secret
     (`H(S) = 0`) at `t = r = 2`, the unguarded reconstruction, privacy, and `0 / 0 = 0` linear
     interpolation equations all hold, yet both `IsRampScheme 2 2` and `IsLinearRampScheme 2 2`
     reject the instance.
   * `rampScheme_rejects_degenerate_thresholds`: verifies that `IsRampScheme` and
     `IsLinearRampScheme` reject `r ≤ t` (both `r = t` and `r < t`), preventing vacuous
     satisfaction and `0 / 0` collapse on constant-secret (`H(S) = 0`), high-threshold
     (`|Party| < r = t`), and concrete packed-Shamir instances.
4. **Nested Linear-Code Wiretap II witness over `ZMod 2`, `Fin 3`** (`C₂ = span {111} ≤ C₁ = ⊤`,
   so `C₂⊥` is the `[3, 2, 2]` single-parity-check code):
   * `wiretap3_isRampScheme`: `IsRampScheme 1 3` from `minDist (C₂⊥) ≥ 2` and `minDist ⊤ ≥ 1`.
   * `wiretap3_equivocation_profile`: exact Wiretap II equivocation and leakage
     `H(S) = 2`, `H(S | X_{0}) = 2`, `H(S | X_{0,1}) = 1`, `H(S | X_{0,1,2}) = 0`.
   * `wiretap3_not_isRampScheme_boundaries`: failing boundary witnesses `¬ IsRampScheme 2 3` and
     `¬ IsRampScheme 1 2`.
-/

public section

namespace CslibFrontierTests.Crypto.RampScheme

open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir

/-! ### 1. Tight Packed Shamir `(t = 1, r = 3, n = 4)` over `ZMod 7` -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Tight `(t = 1, d = 2, r = 3, n = 4, ℓ = 2)` packed Shamir parameters over `ZMod 7`. -/
@[expose] def params7 : PackedParams (ZMod 7) (Fin 2) (Fin 4) where
  privacyThreshold := 1
  degree := 2
  privacyThreshold_add_card_le := by decide
  degree_lt_card := by decide
  secretPoint := ![0, 1]
  secretPoint_injective := by decide
  partyPoint i := (i.val + 2 : ZMod 7)
  partyPoint_injective := by decide
  disjoint_points := by decide

theorem zmod7_isLinearRampScheme :
    IsLinearRampScheme 1 3
      (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
      (fun i p => packShare params7 p.1 p.2 i)
      (PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))) :=
  packedShamir_isLinearRampScheme params7 (by decide) (by decide)

theorem zmod7_equivocation_profile :
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => (fun i : ({0} : Finset (Fin 4)) => packShare params7 p.1 p.2 i, p.2)) =
      2 * Real.logb 2 7 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => (fun i : ({0, 1} : Finset (Fin 4)) => packShare params7 p.1 p.2 i, p.2)) =
      Real.logb 2 7 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => (fun i : ({0, 1, 2} : Finset (Fin 4)) => packShare params7 p.1 p.2 i, p.2)) =
      0 := by
  have hlin := zmod7_isLinearRampScheme
  have hS : PMF.entropy
      ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map Prod.snd) =
      2 * Real.logb 2 7 := by
    simpa [ZMod.card] using packedShamir_entropy_secret params7
  refine ⟨?_, ?_, ?_⟩
  · rw [hlin.privacy {0} (by decide), hS]
  · rw [hlin.linear {0, 1} (by decide) (by decide), hS]
    norm_num
    ring
  · exact hlin.reconstruct {0, 1, 2} (by decide)

theorem zmod7_yamamoto_sharp (i : Fin 4) :
    PMF.entropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => packShare params7 p.1 p.2 i) =
      Real.logb 2 7 ∧
    PMF.entropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => packShare params7 p.1 p.2 i) =
      PMF.entropy
          ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map Prod.snd) /
        2 ∧
    (∃ j : Fin 4,
      PMF.entropy
          ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map Prod.snd) /
        2 ≤
      PMF.entropy
          ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
            fun p => packShare params7 p.1 p.2 j)) ∧
    (∃ _j : Fin 4, Fintype.card (Fin 2 → ZMod 7) ≤ Fintype.card (ZMod 7) ^ 2) := by
  have h := packedShamir_yamamoto_sharp params7 (by decide) (by decide) i
  have hsharp :
      PMF.entropy
          ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
            fun p => packShare params7 p.1 p.2 i) = Real.logb 2 7 ∧
      PMF.entropy
          ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
            fun p => packShare params7 p.1 p.2 i) =
        PMF.entropy
            ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map Prod.snd) /
          2 := by
    simpa [params7, ZMod.card] using h
  have hmax :
      ∃ j : Fin 4,
        PMF.entropy
            ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map Prod.snd) /
          2 ≤
        PMF.entropy
            ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
              fun p => packShare params7 p.1 p.2 j) := by
    simpa using yamamoto_max_shareEntropy_ge (by decide) zmod7_isLinearRampScheme.toIsRampScheme
  have hS_card :
      PMF.entropy
          ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map Prod.snd) =
        Real.logb 2 (Fintype.card (Fin 2 → ZMod 7)) := by
    rw [packedShamir_entropy_secret params7, Fintype.card_fun, Nat.cast_pow, Real.logb_pow]
  have hcard : ∃ _j : Fin 4, Fintype.card (Fin 2 → ZMod 7) ≤ Fintype.card (ZMod 7) ^ 2 :=
    yamamoto_card_secret_le_pow (by decide) zmod7_isLinearRampScheme.toIsRampScheme hS_card
  exact ⟨hsharp.1, hsharp.2, hmax, hcard⟩

/-- Non-uniform, positive-entropy secret prior on `Fin 2 → ZMod 7`: puts probability `1/3` on
`![3, 5]` and `2/3` on `![1, 2]`. -/
@[expose] noncomputable def biasedPrior7 : PMF (Fin 2 → ZMod 7) :=
  (PMF.uniformOfFintype (Fin 3)).map fun k =>
    if k = 0 then (![3, 5] : Fin 2 → ZMod 7) else ![1, 2]

theorem zmod7_nonuniform_ramp :
    let P :=
      (PMF.uniformOfFintype (PackedRandomness params7)).bind fun r => biasedPrior7.map (r, ·)
    IsRampScheme 1 3
        (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
        (fun i p => packShare params7 p.1 p.2 i) P ∧
      0 < PMF.conditionalEntropy (P.map fun p =>
        (fun i : ({0} : Finset (Fin 4)) => packShare params7 p.1 p.2 i, p.2)) ∧
      PMF.conditionalEntropy (P.map fun p =>
        (fun i : ({0} : Finset (Fin 4)) => packShare params7 p.1 p.2 i, p.2)) =
        PMF.entropy (P.map Prod.snd) ∧
      PMF.entropy (P.map Prod.snd) < Real.logb 2 49 ∧
      biasedPrior7 ![3, 5] ≠ biasedPrior7 ![1, 2] := by
  intro P
  have hramp :
      IsRampScheme 1 3
        (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
        (fun i p => packShare params7 p.1 p.2 i) P :=
    packedShamir_isRampScheme_of_prior params7 (by decide) biasedPrior7
  have hS : P.map Prod.snd = biasedPrior7 := by
    simp only [P, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    exact PMF.map_id biasedPrior7
  have hpriv :
      PMF.conditionalEntropy (P.map fun p =>
        (fun i : ({0} : Finset (Fin 4)) => packShare params7 p.1 p.2 i, p.2)) =
      PMF.entropy (P.map Prod.snd) :=
    hramp.privacy {0} (by decide)
  have hne_sec : (![3, 5] : Fin 2 → ZMod 7) ≠ ![1, 2] := by decide
  have hp1 : biasedPrior7 ![3, 5] = (3 : ENNReal)⁻¹ := by
    simp [biasedPrior7, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, hne_sec]
  have hp2 : biasedPrior7 ![1, 2] = (3 : ENNReal)⁻¹ + (3 : ENNReal)⁻¹ := by
    simp [biasedPrior7, PMF.map_apply, tsum_fintype, Fin.sum_univ_three,
      PMF.uniformOfFintype_apply, hne_sec.symm]
  have h3inv : (3 : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hneq_mass : biasedPrior7 ![3, 5] ≠ biasedPrior7 ![1, 2] := by
    rw [hp1, hp2]
    intro heq
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add h3inv h3inv, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal
    linarith
  have hpos : 0 < PMF.entropy biasedPrior7 := by
    rw [PMF.entropy_eq_sum_surprisal]
    have hterm_le :
        (biasedPrior7 ![3, 5]).toReal * PMF.surprisal biasedPrior7 ![3, 5] ≤
          ∑ a : Fin 2 → ZMod 7, (biasedPrior7 a).toReal * PMF.surprisal biasedPrior7 a :=
      Finset.single_le_sum
        (fun a _ => mul_nonneg ENNReal.toReal_nonneg (PMF.surprisal_nonneg biasedPrior7 a))
        (Finset.mem_univ _)
    have hterm_pos :
        0 < (biasedPrior7 ![3, 5]).toReal * PMF.surprisal biasedPrior7 ![3, 5] := by
      rw [PMF.surprisal, hp1, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.logb_inv, neg_neg]
      exact mul_pos (by positivity) (Real.logb_pos (by norm_num) (by norm_num))
    linarith
  have hlt : PMF.entropy biasedPrior7 < Real.logb 2 49 := by
    have hle : PMF.entropy biasedPrior7 ≤ Real.logb 2 3 := by
      have h := PMF.entropy_map_le (PMF.uniformOfFintype (Fin 3))
        (fun k : Fin 3 => if k = 0 then (![3, 5] : Fin 2 → ZMod 7) else ![1, 2])
      simpa [biasedPrior7] using h
    exact lt_of_le_of_lt hle (Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num))
  exact ⟨hramp, by rwa [hpriv, hS], hpriv, by rwa [hS], hneq_mass⟩

theorem zmod7_not_isRampScheme_boundaries :
    ¬ IsRampScheme 2 3
        (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
        (fun i p => packShare params7 p.1 p.2 i)
        (PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))) ∧
    ¬ IsRampScheme 1 2
        (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
        (fun i p => packShare params7 p.1 p.2 i)
        (PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))) := by
  have hlog : (0 : ℝ) < Real.logb 2 7 := Real.logb_pos (by norm_num) (by norm_num)
  have hmid := zmod7_equivocation_profile.2.1
  have hS : PMF.entropy
      ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map Prod.snd) =
      2 * Real.logb 2 7 := by
    simpa [ZMod.card] using packedShamir_entropy_secret params7
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := h.privacy {0, 1} (by decide)
    rw [hmid, hS] at h2
    linarith
  · have h1 := h.reconstruct {0, 1} (by decide)
    rw [hmid] at h1
    linarith

/-! ### 2. Tight Packed Shamir `(t = 1, r = 4, n = 5)` over `ZMod 11` -/

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Tight `(t = 1, d = 3, r = 4, n = 5, ℓ = 3)` packed Shamir parameters over `ZMod 11`. -/
@[expose] def params11 : PackedParams (ZMod 11) (Fin 3) (Fin 5) where
  privacyThreshold := 1
  degree := 3
  privacyThreshold_add_card_le := by decide
  degree_lt_card := by decide
  secretPoint := ![0, 1, 2]
  secretPoint_injective := by decide
  partyPoint i := (i.val + 3 : ZMod 11)
  partyPoint_injective := by decide
  disjoint_points := by decide

theorem zmod11_isLinearRampScheme :
    IsLinearRampScheme 1 4
      (Prod.snd : PackedRandomness params11 × (Fin 3 → ZMod 11) → (Fin 3 → ZMod 11))
      (fun i p => packShare params11 p.1 p.2 i)
      (PMF.uniformOfFintype (PackedRandomness params11 × (Fin 3 → ZMod 11))) :=
  packedShamir_isLinearRampScheme params11 (by decide) (by decide)

theorem zmod11_strict_intermediate_profile :
    let P := PMF.uniformOfFintype (PackedRandomness params11 × (Fin 3 → ZMod 11))
    let hS := PMF.entropy (P.map Prod.snd)
    let h2 := PMF.conditionalEntropy (P.map fun p =>
      (fun i : ({0, 1} : Finset (Fin 5)) => packShare params11 p.1 p.2 i, p.2))
    let h3 := PMF.conditionalEntropy (P.map fun p =>
      (fun i : ({0, 1, 2} : Finset (Fin 5)) => packShare params11 p.1 p.2 i, p.2))
    hS = 3 * Real.logb 2 11 ∧
      h2 = (2 / 3 : ℝ) * hS ∧
      h3 = (1 / 3 : ℝ) * hS ∧
      0 < h3 ∧ h3 < h2 ∧ h2 < hS := by
  intro P hS h2 h3
  have hlin := zmod11_isLinearRampScheme
  have hS_eq : hS = 3 * Real.logb 2 11 := by
    simpa [hS, P, ZMod.card] using packedShamir_entropy_secret params11
  have h2_eq : h2 = (2 / 3 : ℝ) * hS := by
    have h := hlin.linear {0, 1} (by decide) (by decide)
    have hcard : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
    rw [hcard] at h
    simpa [h2, hS, P] using h
  have h3_eq : h3 = (1 / 3 : ℝ) * hS := by
    have h := hlin.linear {0, 1, 2} (by decide) (by decide)
    have hcard : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
    rw [hcard] at h
    simpa [h3, hS, P] using h
  have hlog : (0 : ℝ) < Real.logb 2 11 := Real.logb_pos (by norm_num) (by norm_num)
  refine ⟨hS_eq, h2_eq, h3_eq, ?_, ?_, ?_⟩ <;> linarith

/-! ### 3. Degenerate-Threshold Rejection Regressions (`r ≤ t`) -/

theorem rampScheme_zero_gap_unguarded_collapse_rejected :
    let S : Unit → Unit := fun _ => ()
    let V : ∀ _ : Fin 4, Unit → Unit := fun _ _ => ()
    let P : PMF Unit := PMF.pure ()
    (∀ A : Finset (Fin 4), 2 ≤ A.card →
      PMF.conditionalEntropy (P.map fun ω => (fun i : A => V i ω, S ω)) = 0) ∧
    (∀ A : Finset (Fin 4), A.card ≤ 2 →
      PMF.conditionalEntropy (P.map fun ω => (fun i : A => V i ω, S ω)) =
        PMF.entropy (P.map S)) ∧
    (∀ A : Finset (Fin 4), 2 ≤ A.card → A.card ≤ 2 →
      PMF.conditionalEntropy (P.map fun ω => (fun i : A => V i ω, S ω)) =
        ((2 - A.card : ℕ) : ℝ) / ((2 - 2 : ℕ) : ℝ) * PMF.entropy (P.map S)) ∧
    ¬ IsRampScheme 2 2 S V P ∧
    ¬ IsLinearRampScheme 2 2 S V P := by
  intro S V P
  have hS : PMF.entropy (P.map S) = 0 := by
    simp [P, S, PMF.pure_map, PMF.entropy_pure]
  have hcond (A : Finset (Fin 4)) :
      PMF.conditionalEntropy (P.map fun ω => (fun i : A => V i ω, S ω)) = 0 := by
    simp [P, S, V, PMF.conditionalEntropy, PMF.pure_map, PMF.entropy_pure]
  refine ⟨fun A _ => hcond A, fun A _ => by rw [hcond A, hS], fun A _ _ => by simp [hcond A, hS],
    fun h => absurd h.threshold_lt (by decide), fun h => absurd h.threshold_lt (by decide)⟩

theorem rampScheme_rejects_degenerate_thresholds :
    -- Zero-entropy constant secret: previously collapsed via `0 / 0 = 0` at `r = t` and vacuously
    -- at `r < t`.
    (¬ IsRampScheme 2 2 (fun _ : Unit => ()) (fun (_ : Fin 4) _ => ()) (PMF.pure ())) ∧
    (¬ IsLinearRampScheme 2 2 (fun _ : Unit => ()) (fun (_ : Fin 4) _ => ()) (PMF.pure ())) ∧
    (¬ IsRampScheme 3 2 (fun _ : Unit => ()) (fun (_ : Fin 4) _ => ()) (PMF.pure ())) ∧
    (¬ IsLinearRampScheme 3 2 (fun _ : Unit => ()) (fun (_ : Fin 4) _ => ()) (PMF.pure ())) ∧
    (¬ IsLinearRampScheme 0 0 (fun _ : Unit => ()) (fun (_ : Fin 4) _ => ()) (PMF.pure ())) ∧
    -- Positive-entropy secret with trivial shares and `|Party| < r = t` (vacuous reconstruction
    -- range): must still be rejected.
    (¬ IsRampScheme 3 3 (id : Bool → Bool) (fun (_ : Fin 2) _ => ())
      (PMF.uniformOfFintype Bool)) ∧
    (¬ IsLinearRampScheme 3 3 (id : Bool → Bool) (fun (_ : Fin 2) _ => ())
      (PMF.uniformOfFintype Bool)) ∧
    (¬ IsLinearRampScheme 4 3 (id : Bool → Bool) (fun (_ : Fin 2) _ => ())
      (PMF.uniformOfFintype Bool)) ∧
    -- Concrete packed Shamir scheme at degenerate thresholds `r = t = 3` and `r = 2 < t = 3`.
    (¬ IsRampScheme 3 3
      (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
      (fun i p => packShare params7 p.1 p.2 i)
      (PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7)))) ∧
    (¬ IsLinearRampScheme 3 3
      (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
      (fun i p => packShare params7 p.1 p.2 i)
      (PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7)))) ∧
    (¬ IsLinearRampScheme 3 2
      (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
      (fun i p => packShare params7 p.1 p.2 i)
      (PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7)))) :=
  ⟨fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide),
   fun h => absurd h.threshold_lt (by decide)⟩

/-! ### 4. Nested Linear-Code Wiretap II Witness over `ZMod 2`, `Fin 3` -/

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Trivial decidability of membership in `⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)`. -/
local instance instDecidablePredMemTop3 :
    DecidablePred (· ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
  fun _ => isTrue trivial

/-- The length-3 binary repetition code `C₂ = span {111} ≤ (Fin 3 → ZMod 2)`. -/
@[expose] def repCode3 : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  Submodule.span (ZMod 2) {fun _ => 1}

private theorem mem_orthogonal_repCode3_iff (y : Fin 3 → ZMod 2) :
    y ∈ Cslib.BitString.orthogonal repCode3 ↔ y 0 + y 1 + y 2 = 0 := by
  rw [Cslib.BitString.mem_orthogonal]
  constructor
  · intro hy
    have h1 := hy (fun _ => 1) (Submodule.subset_span rfl)
    simpa [dotProduct, Fin.sum_univ_three, add_assoc] using h1
  · intro hy x hx
    rw [repCode3, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, mul_one]
    linear_combination c * hy

private theorem two_le_minDist_orthogonal_repCode3 :
    (2 : ℕ∞) ≤ Cslib.Code.minDist (Cslib.BitString.orthogonal repCode3 : Set (Fin 3 → ZMod 2)) := by
  rw [Cslib.Code.le_minDist_iff_hammingNorm]
  intro y hy hne
  have hsum : y 0 + y 1 + y 2 = 0 := (mem_orthogonal_repCode3_iff y).mp hy
  have hwt : 2 ≤ hammingNorm y :=
    (show ∀ v : Fin 3 → ZMod 2, v ≠ 0 → v 0 + v 1 + v 2 = 0 → 2 ≤ hammingNorm v by decide)
      y hne hsum
  exact_mod_cast hwt

private theorem one_le_minDist_top3 :
    (1 : ℕ∞) ≤
      Cslib.Code.minDist ((⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2)) := by
  rw [Cslib.Code.le_minDist_iff_hammingNorm]
  intro y _ hne
  have hwt : 1 ≤ hammingNorm y := Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hne)
  exact_mod_cast hwt

private theorem finrank_orthogonal_repCode3 :
    Module.finrank (ZMod 2) (Cslib.BitString.orthogonal repCode3) = 2 := by
  have h1 : Module.finrank (ZMod 2) repCode3 = 1 :=
    finrank_span_singleton (show (fun _ : Fin 3 => (1 : ZMod 2)) ≠ 0 by decide)
  have h2 := Cslib.BitString.finrank_orthogonal_add_finrank repCode3
  rw [h1, Fintype.card_fin] at h2
  omega

private theorem finrank_shorten_repCode3_pair :
    Module.finrank (ZMod 2)
      (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal repCode3)
        (Function.Embedding.subtype (· ∈ ({0, 1} : Finset (Fin 3))))) = 1 := by
  let emb := Function.Embedding.subtype (· ∈ ({0, 1} : Finset (Fin 3)))
  let u : ({0, 1} : Finset (Fin 3)) → ZMod 2 := fun _ => 1
  have heq : Cslib.Code.shortenLinear (Cslib.BitString.orthogonal repCode3) emb =
      Submodule.span (ZMod 2) {u} := by
    ext z
    rw [Cslib.Code.mem_shortenLinear, mem_orthogonal_repCode3_iff, Submodule.mem_span_singleton]
    have h0 : Cslib.Code.extend emb z 0 = z ⟨0, by decide⟩ :=
      Cslib.Code.extend_emb emb z ⟨0, by decide⟩
    have h1 : Cslib.Code.extend emb z 1 = z ⟨1, by decide⟩ :=
      Cslib.Code.extend_emb emb z ⟨1, by decide⟩
    have h2 : Cslib.Code.extend emb z 2 = 0 :=
      Cslib.Code.extend_of_notMem _ _ fun j hj =>
        absurd ((show (j : Fin 3) = 2 from hj) ▸ j.property) (by decide)
    rw [h0, h1, h2, add_zero]
    constructor
    · intro hz
      refine ⟨z ⟨0, by decide⟩, funext fun ⟨i, hi⟩ => ?_⟩
      have h01 : z ⟨1, by decide⟩ = z ⟨0, by decide⟩ :=
        (show ∀ a b : ZMod 2, a + b = 0 → b = a by decide) _ _ hz
      rcases (show i = 0 ∨ i = 1 by simpa using hi) with rfl | rfl <;> simp [u, h01]
    · rintro ⟨c, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul, u, mul_one]
      exact (show ∀ x : ZMod 2, x + x = 0 by decide) c
  rw [heq]
  exact finrank_span_singleton fun h0 => by
    have := congrFun h0 ⟨0, by decide⟩
    revert this
    decide

theorem wiretap3_isRampScheme :
    IsRampScheme 1 3
      (nestedCodeSecret repCode3 (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)))
      (fun (i : Fin 3) (x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) => (x : Fin 3 → ZMod 2) i)
      (PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
  nestedCode_isRampScheme (C₂ := repCode3) (C₁ := ⊤) le_top
    one_le_minDist_top3 two_le_minDist_orthogonal_repCode3 (by decide)

theorem wiretap3_equivocation_profile :
    PMF.entropy
        ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
          (nestedCodeSecret repCode3 ⊤)) = 2 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
          fun x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) =>
            (fun i : ({0} : Finset (Fin 3)) => (x : Fin 3 → ZMod 2) i,
              nestedCodeSecret repCode3 ⊤ x)) = 2 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
          fun x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) =>
            (fun i : ({0, 1} : Finset (Fin 3)) => (x : Fin 3 → ZMod 2) i,
              nestedCodeSecret repCode3 ⊤ x)) = 1 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
          fun x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) =>
            (fun i : ({0, 1, 2} : Finset (Fin 3)) => (x : Fin 3 → ZMod 2) i,
              nestedCodeSecret repCode3 ⊤ x)) = 0 := by
  have hlog : Real.logb 2 (Fintype.card (ZMod 2)) = 1 := by
    rw [ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hS :
      PMF.entropy
          ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
            (nestedCodeSecret repCode3 ⊤)) = 2 := by
    rw [(nestedCode_wiretapII_top repCode3 ∅).1, finrank_orthogonal_repCode3, hlog]
    norm_num
  have hramp := wiretap3_isRampScheme
  refine ⟨hS, ?_, ?_, ?_⟩
  · rw [hramp.privacy {0} (by decide), hS]
  · rw [(nestedCode_wiretapII_top repCode3 {0, 1}).2.1, finrank_orthogonal_repCode3,
      finrank_shorten_repCode3_pair, hlog]
    norm_num
  · exact hramp.reconstruct {0, 1, 2} (by decide)

theorem wiretap3_not_isRampScheme_boundaries :
    ¬ IsRampScheme 2 3
        (nestedCodeSecret repCode3 (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)))
        (fun (i : Fin 3) (x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) => (x : Fin 3 → ZMod 2) i)
        (PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) ∧
    ¬ IsRampScheme 1 2
        (nestedCodeSecret repCode3 (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)))
        (fun (i : Fin 3) (x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) => (x : Fin 3 → ZMod 2) i)
        (PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
  have hS := wiretap3_equivocation_profile.1
  have hmid := wiretap3_equivocation_profile.2.2.1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := h.privacy {0, 1} (by decide)
    rw [hmid, hS] at h2
    norm_num at h2
  · have h1 := h.reconstruct {0, 1} (by decide)
    rw [hmid] at h1
    norm_num at h1

end CslibFrontierTests.Crypto.RampScheme
