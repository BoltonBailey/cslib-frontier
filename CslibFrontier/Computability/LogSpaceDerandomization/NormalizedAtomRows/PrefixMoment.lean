/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.ActualMoment
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.DyadicEnvelope

/-!
# The fourth moment of a compressed row from the errors of its prefixes

`rowFunction_fourth_moment` assumes one table that bounds the clipped mean error of every prefix.
Here it is enough to bound the norm of the error of each prefix, with a growth of `3 / 2` per unit
of slack. The table is the dyadic envelope of these errors. The constant does not depend on the
number of prefixes.

## Main results

* `rowFunction_fourth_moment_of_prefix`: the fourth moment, from the errors of the prefixes.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.NormalizedMoments

open Finset Cslib Cslib.Probability Matrix Cslib.RowCompression

open Classical in
/-- **The fourth moment of a compressed row from the errors of its prefixes.** The hypotheses on
the row function, the matrix and the denominator are those of `rowFunction_fourth_moment`. The
clipped mean errors and the noise of the prefixes are bounded in the row norm only. -/
theorem rowFunction_fourth_moment_of_prefix {e g η₀ T R₀ L ζ scale τ M : ℝ} {K : ℕ} (hK : 0 < K)
    (hs : 0 < scale) (hmargin : scale ≤ η₀) (hsmall : |ζ| ≤ scale / 2)
    (hcapscale : scale ≤ T / 10000) (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) (hηs : η ≤ scale)
    (hη1 : η ≤ 1) (hητ : η ≤ 4096 * τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ → ℝ → ℝ → ℝ}, RowFunction H e g η₀ T R₀ L →
      ∀ (P J : ℕ) [Fact P.Prime] (s t : Fin J), t ≠ s → ∀ (Ls Lt : ℕ) (D : ZMod P), D ≠ 0 →
      ∀ (sourceSuffix suffix : List (ZMod P)) (Hz : Horizon P) (k : ℕ), k ≤ Hz.maxExponent →
      Lt ≤ side P k → ∀ (G q : Matrix (ZMod P) (ZMod P) ℝ),
      (∀ x y, 0 ≤ G x y) → (∀ x, ∑ y, G x y ≤ M) →
      (∀ x y, q x y ∈ Set.Icc 0 1) → (∀ x y, G x y / rate k ≤ τ → q x y = 0) →
      ∀ (N u ε : ℝ), 0 ≤ N * u → 0 ≤ ε → ∀ m : ℕ, 0 < m →
      ∀ n : ℕ → ℕ, (∀ i < m, K ≤ n i) → (∀ i < m, 2 ^ (64 * dyadicSlack m i) ≤ n i) →
      ∀ (Δ : Environment P J → ZMod P → ℕ → ZMod P → Fin 2 → ℝ)
        (raw : Environment P J → ZMod P → ZMod P → Fin 2 → ℝ),
      (∀ ν, ∀ i < m, rowNormPow 4 N u (retainedMask s Ls D sourceSuffix)
        (retainedMask t (if ν = 0 then side P k else Lt) D suffix) (fun _ =>
          actualClippedMean s t Ls (side P k) Lt D sourceSuffix suffix k G q ζ Δ raw ν i) ≤
          (ε * (3 / 2) ^ dyadicSlack m i) ^ 4) →
      (∀ ν, ∀ i < m, rowNormPow 4 N u (retainedMask s Ls D sourceSuffix)
        (retainedMask t (if ν = 0 then side P k else Lt) D suffix)
        (actualNoiseEntry s t Ls (side P k) Lt D sourceSuffix suffix k G Δ raw ν i) ≤
          (ε * (1 / 64 : ℝ) ^ dyadicSlack m i) ^ 4) →
      (∀ i σ x y, ¬retainedMask t Lt D suffix σ y → actualPrefix Δ raw i σ x y 1 = 0) →
      rowNormPow 4 N u (retainedMask s Ls D sourceSuffix) (retainedMask t (side P k) D suffix)
        (fun σ x y => stateRootError H {z | retainedMask t (side P k) D suffix σ z} K
          (iterate {z | retainedMask t (side P k) D suffix σ z} n (fun _ => K)
            (dyadicFloor η m) (Δ σ x) ⟨0, raw σ x⟩ m)
          ⟨0, twoSignalTarget t Lt D suffix k G q ζ σ x⟩ y) ≤ C * ε ^ 4 := by
  obtain ⟨C, hC, hmom⟩ := rowFunction_fourth_moment (e := e) (g := g) (R₀ := R₀) (L := L) hK hs
    hmargin hsmall hcapscale hM hη hηs hη1 hητ
  refine ⟨C * 3 ^ 4, by positivity, ?_⟩
  intro H h P J _ s t hst Ls Lt D hD sourceSuffix suffix Hz k hk hLt G q hG hmass hq hqzero N u ε
    hNu hε m hm n hn hnscale Δ raw hμ hb hzero
  have h' := hmom h P J s t hst Ls Lt D hD sourceSuffix suffix Hz k hk hLt G q hG hmass hq hqzero
    N u (3 * ε) hNu (by positivity) m hm n hn hnscale Δ raw
    (fun ν => dyadicEnvelope m
      (actualClippedMean s t Ls (side P k) Lt D sourceSuffix suffix k G q ζ Δ raw ν))
    (fun ν => dyadicEnvelope_nonneg m _) (fun ν i hi => abs_le_dyadicEnvelope_mul hi _)
    (fun ν => rowNormPow_dyadicEnvelope_le (by decide) hNu hε (hμ ν))
    (fun ν i hi => (hb ν i hi).trans (by gcongr; linarith)) hzero
  refine h'.trans_eq ?_
  ring

end Matrix.HierarchyParams.H4RankEnvironment.NormalizedMoments
