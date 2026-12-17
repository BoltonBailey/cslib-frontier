/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.ActualMoment
public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.SlackPrefix
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.RelativeMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fourth moment of a row from a schedule of child tables

A task builds its row in slack groups. The first signal sums lines at several scales, the second one
is the scaled preparation of the same task. Every line is read at smaller budgets, as differences
that are averaged by walks. Here the error of the compressed row is bounded by the errors of the
lines at their last budgets and by the sizes of the differences. No table of raw entries is formed,
and the bound has no power of the rate of the task.

## Main definitions

* `scheduledPrefix`: the two signals of a prefix.
* `prefixIncrement`: the increments of a sequence of prefixes.

## Main results

* `rowFunction_scheduled_moment`: the fourth moment of the compressed row.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  (7.11)–(7.15) (preprint, not peer reviewed).
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.NormalizedMoments
open Matrix

open Finset Cslib Cslib.Probability Matrix Cslib.LogSpaceDerandomization Cslib.RowCompression
  Cslib.LogSpaceEstimation

variable {P J : ℕ} [Fact P.Prime]

/-- The increments of a sequence of two-signal prefixes. -/
@[expose] def prefixIncrement {Ω V : Type*} (F : ℕ → Ω → V → V → Fin 2 → ℝ) (σ : Ω) (x : V) (i : ℕ)
    (y : V) (ν : Fin 2) : ℝ :=
  F i σ x y ν - if i = 0 then 0 else F (i - 1) σ x y ν

omit [Fact P.Prime] in
/-- The sum of the increments through `i` is the prefix `i`. -/
theorem actualPrefix_prefixIncrement (F : ℕ → Environment P J → ZMod P → ZMod P → Fin 2 → ℝ)
    (i : ℕ) : actualPrefix (prefixIncrement F) (fun _ _ _ _ => 0) i = F i := by
  funext σ x y ν
  simp only [actualPrefix, uncompressedRow, zero_add]
  induction i with
  | zero => simp [prefixIncrement]
  | succ i ih => rw [sum_range_succ, ih]; simp [prefixIncrement]

open Classical in
/-- The two signals of the prefix through slack `d`: the lines `S` on the terminal mask of the rank,
and the preparation `A` scaled by `ζ` on the usage mask. -/
@[expose] noncomputable def scheduledPrefix {I E E' : Type*} [Fintype E] [Fintype E'] {s t : Fin J}
    {Ls La Lt : ℕ} {D : ZMod P} {ss st : List (ZMod P)}
    (W : ∀ x y, RotationMap (RetainedPairSlice (retainedMask s Ls D ss)
      (retainedMask t La D st) x y) E)
    (W' : ∀ x y, RotationMap (RetainedPairSlice (retainedMask s Ls D ss)
      (retainedMask t Lt D st) x y) E')
    (l M c : ℕ) (S : Finset I) (h : I → ℤ) (Z : I → ℕ → Environment P J → ZMod P → ZMod P → ℝ)
    (ζ : ℝ) (A : ℕ → Environment P J → ZMod P → ZMod P → ℝ) (d : ℕ) (σ : Environment P J)
    (x y : ZMod P) (ν : Fin 2) : ℝ :=
  if ν = 0 then slackPrefix W l M c S h Z d σ x y
  else slackPrefix W' l M c {()} (fun _ => 0) (fun _ m σ x y => ζ * A m σ x y) d σ x y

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

open Classical in
/-- **The fourth moment of a row from a schedule of child tables.** The lines have scales `h i` and
accounts `a i` with sum the entry `G / rate k`. The second signal approaches `ζ * q`, for a matrix
`q` with entries in `[0, 1]` that is zero at light entries.
The relative errors of the lines at their last budgets decrease in the scale and grow by at most
`3 / 2` per unit of slack, and so does the error of the preparation. The differences of slack `z`
grow by at most `B ^ z`, which the walks contract. Then the compressed row has error at most a
constant times `δ ^ 4`. The constant does not depend on the rate, the source or the budget. -/
theorem rowFunction_scheduled_moment {e g η₀ T R₀ L ζ scale τ Mass : ℝ} {K : ℕ} (hK : 0 < K)
    (hs : 0 < scale) (hmargin : scale ≤ η₀) (hsmall : |ζ| ≤ scale / 2)
    (hcapscale : scale ≤ T / 10000) (hMass : 0 ≤ Mass) {η : ℝ} (hη : 0 < η) (hηs : η ≤ scale)
    (hη1 : η ≤ 1) (hητ : η ≤ 4096 * τ) {c : ℕ} (hc : 0 < c) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ → ℝ → ℝ → ℝ}, RowFunction H e g η₀ T R₀ L →
      ∀ (P J : ℕ) [Fact P.Prime] (s t : Fin J), t ≠ s → ∀ (Ls Lt : ℕ) (D : ZMod P), D ≠ 0 →
      ∀ (ss st : List (ZMod P)) (Hz : Horizon P) (k : ℕ), k ≤ Hz.maxExponent → Lt ≤ side P k →
      ∀ G q : Matrix (ZMod P) (ZMod P) ℝ, (∀ x y, 0 ≤ G x y) → (∀ x, ∑ y, G x y ≤ Mass) →
      (∀ x y, q x y ∈ Set.Icc 0 1) → (∀ x y, G x y / rate k ≤ τ → q x y = 0) →
      ∀ (N u δ : ℝ), 0 ≤ N * u → 0 ≤ δ → ∀ n : ℕ, 0 < n →
      ∀ cap : ℕ → ℕ, (∀ j < n, K ≤ cap j) → (∀ j < n, 2 ^ (64 * dyadicSlack n j) ≤ cap j) →
      ∀ {E E' : Type} [Fintype E] [Nonempty E] [Fintype E'] [Nonempty E']
        (W : ∀ x y, RotationMap (RetainedPairSlice (retainedMask s Ls D ss)
          (retainedMask t (side P k) D st) x y) E)
        (W' : ∀ x y, RotationMap (RetainedPairSlice (retainedMask s Ls D ss)
          (retainedMask t Lt D st) x y) E')
        (lam B : ℝ) (l M : ℕ), 0 ≤ lam → 0 < B → lam ^ (2 * l) ≤ ((B * 256)⁻¹) ^ 4 →
      (∀ x y, (W x y).spectralExpansion ≤ lam) → (∀ x y, (W' x y).spectralExpansion ≤ lam) →
      ∀ {I : Type} (S : Finset I) (h : I → ℤ)
        (Z : I → ℕ → Environment P J → ZMod P → ZMod P → ℝ) (a : I → Matrix (ZMod P) (ZMod P) ℝ)
        (A : ℕ → Environment P J → ZMod P → ZMod P → ℝ),
      (∀ z, #{i ∈ S | h i = z} ≤ R) → (∀ z, #{i ∈ S | scaleCutoff c (h i) ≤ z} ≤ R * z) →
      (∀ i ∈ S, ∀ σ x y, Z i 0 σ x y = 0) → (∀ σ x y, A 0 σ x y = 0) →
      (∀ x y, ∑ i ∈ S, a i x y = G x y / rate k) →
      (∀ i ∈ S, ∀ j < n, rowNormPow 4 N u (retainedMask s Ls D ss) (retainedMask t (side P k) D st)
        (fun _ x y => min 1 (|rowSliceMean (retainedMask s Ls D ss) (retainedMask t (side P k) D st)
          (Z i (lastBudget M (dyadicSlack n j) c (h i))) x y - a i x y| / (1 + G x y / rate k))) ≤
        (δ * (3 / 2) ^ dyadicSlack n j * scaleMajorant (h i)) ^ 4) →
      (∀ j < n, rowNormPow 4 N u (retainedMask s Ls D ss) (retainedMask t Lt D st)
        (fun _ x y => min 1 |rowSliceMean (retainedMask s Ls D ss) (retainedMask t Lt D st)
          (fun σ x y => ζ * A (lastBudget M (dyadicSlack n j) c 0) σ x y) x y - ζ * q x y|) ≤
        (δ * (3 / 2) ^ dyadicSlack n j) ^ 4) →
      (∀ i ∈ S, ∀ m, m + 1 + scaleCutoff c (h i) ≤ M →
        rowNormPow 4 N u (retainedMask s Ls D ss) (retainedMask t (side P k) D st)
        (fun σ x y => Z i (m + 1) σ x y - Z i m σ x y) ≤ (δ * B ^ (M - (m + 1))) ^ 4) →
      (∀ m, m + 1 + scaleCutoff c 0 ≤ M →
        rowNormPow 4 N u (retainedMask s Ls D ss) (retainedMask t Lt D st)
        (fun σ x y => ζ * A (m + 1) σ x y - ζ * A m σ x y) ≤ (δ * B ^ (M - (m + 1))) ^ 4) →
      rowNormPow 4 N u (retainedMask s Ls D ss) (retainedMask t (side P k) D st)
        (fun σ x y => stateRootError H {z | retainedMask t (side P k) D st σ z} K
          (iterate {z | retainedMask t (side P k) D st σ z} cap (fun _ => K) (dyadicFloor η n)
            (prefixIncrement (fun j => scheduledPrefix W W' l M c S h Z ζ A (dyadicSlack n j)) σ x)
            ⟨0, fun _ _ => 0⟩ n)
          ⟨0, twoSignalTarget t Lt D st k G q ζ σ x⟩ y) ≤ C * δ ^ 4 := by
  obtain ⟨C, hC, hmom⟩ := rowFunction_fourth_moment_of_prefix (e := e) (g := g) (R₀ := R₀) (L := L)
    hK hs hmargin hsmall hcapscale hMass hη hηs hη1 hητ
  have hmaj : 0 ≤ ∑' z, scaleMajorant z := tsum_nonneg scaleMajorant_nonneg
  let κ : ℝ := R * (∑' z, scaleMajorant z) + 3 * R + 3
  have hκ₁ : R * (∑' z, scaleMajorant z) ≤ κ := by dsimp only [κ]; linarith [R.cast_nonneg (α := ℝ)]
  have hκ₂ : (R : ℝ) * 3 ≤ κ := by
    have : 0 ≤ R * (∑' z, scaleMajorant z) := by positivity
    dsimp only [κ]; linarith
  have hκ₃ : 3 ≤ κ := by
    have : 0 ≤ R * (∑' z, scaleMajorant z) + 3 * R := by positivity
    dsimp only [κ]; linarith
  refine ⟨C * κ ^ 4, by positivity, ?_⟩
  intro H hH P J _ s t hst Ls Lt D hD ss st Hz k hk hLt G q hG hmass hq hqzero N u δ hNu hδ n hn cap
    hcap hcapscale' E E' _ _ _ _ W W' lam B l M hlam hB hl hW hW' I S h Z a A hR hR' hZ0 hA0 ha hZ
    hA hdZ hdA
  let F (j : ℕ) := scheduledPrefix W W' l M c S h Z ζ A (dyadicSlack n j)
  have hprefix := actualPrefix_prefixIncrement F
  have hκ : 0 ≤ κ := by linarith
  have hlast (i : ℤ) (d m : ℕ) (hm : m < lastBudget M d c i) : m + 1 + scaleCutoff c i ≤ M :=
    ((le_lastBudget_iff m.succ_pos).1 hm).2
  have hden (x y : ZMod P) : 0 ≤ G x y / rate k := div_nonneg (hG x y) (rate_pos k).le
  have hA0' : ∀ i ∈ ({()} : Finset Unit), ∀ (σ : Environment P J) (x y : ZMod P),
      ζ * A 0 σ x y = 0 := fun _ _ σ x y => by rw [hA0, mul_zero]
  have hfirst (j : ℕ) (x y : ZMod P) : twoMaskMean s t Ls (side P k) Lt D ss st
      (actualPrefix (prefixIncrement F) (fun _ _ _ _ => 0) j) x y 0 =
      ∑ i ∈ S, rowSliceMean (retainedMask s Ls D ss) (retainedMask t (side P k) D st)
        (Z i (lastBudget M (dyadicSlack n j) c (h i))) x y := by
    rw [hprefix]
    exact rowSliceMean_slackPrefix W l M c S h Z (dyadicSlack n j) hZ0 x y
  have hsecond (j : ℕ) (x y : ZMod P) : twoMaskMean s t Ls (side P k) Lt D ss st
      (actualPrefix (prefixIncrement F) (fun _ _ _ _ => 0) j) x y 1 =
      rowSliceMean (retainedMask s Ls D ss) (retainedMask t Lt D st)
        (fun σ x y => ζ * A (lastBudget M (dyadicSlack n j) c 0) σ x y) x y := by
    rw [hprefix]
    exact (rowSliceMean_slackPrefix W' l M c {()} (fun _ => 0)
      (fun _ m σ x y => ζ * A m σ x y) (dyadicSlack n j) hA0' x y).trans (sum_singleton _ _)
  have hout := hmom hH P J s t hst Ls Lt D hD ss st Hz k hk hLt G q hG hmass hq hqzero N u (κ * δ)
    hNu (by positivity) n hn cap hcap hcapscale' (prefixIncrement F) (fun _ _ _ _ => 0)
    (fun ν j hj => by
      rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl
      · have hsum := rowNormPow_relative_sum_le (by decide : 4 ≠ 0) hNu S h hR hden
          (fun i => rowSliceMean (retainedMask s Ls D ss) (retainedMask t (side P k) D st)
            (Z i (lastBudget M (dyadicSlack n j) c (h i)))) a
          (δ := δ * (3 / 2) ^ dyadicSlack n j) (by positivity) fun i hi => hZ i hi j hj
        refine (le_of_eq ?_).trans (hsum.trans (pow_le_pow_left₀ (by positivity) ?_ 4))
        · congr 1
          funext _ x y
          simp only [actualClippedMean, Fin.isValue, ↓reduceIte]
          rw [hfirst, ha]
        calc _ = R * (∑' z, scaleMajorant z) * (δ * (3 / 2) ^ dyadicSlack n j) := by ring
          _ ≤ κ * (δ * (3 / 2) ^ dyadicSlack n j) := by gcongr
          _ = _ := by ring
      · refine (le_of_eq ?_).trans ((hA j hj).trans (pow_le_pow_left₀ (by positivity) ?_ 4))
        · congr 1
          funext _ x y
          simp only [actualClippedMean, Fin.isValue, one_ne_zero, ↓reduceIte]
          rw [hsecond]
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (by linarith))
    (fun ν j hj => by
      rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl
      · have hn₁ := rowNormPow_slackPrefix_sub_mean_le W l M c S h Z (dyadicSlack n j) hNu hW hlam
          hB hl hδ hR' fun i hi m hm => hdZ i hi m (hlast _ _ m hm)
        refine (rowNormPow_le_mul (c := 1) hNu fun σ x y _ _ => ?_).trans
          ((one_mul _).trans_le (hn₁.trans (pow_le_pow_left₀ (by positivity) ?_ 4)))
        · have hd₁ : 1 ≤ 1 + G x y / rate k := by linarith [hden x y]
          simp only [actualNoiseEntry, hprefix, Fin.isValue, ↓reduceIte, one_mul]
          rw [abs_div, abs_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + G x y / rate k)]
          exact pow_le_pow_left₀ (by positivity) (div_le_self (abs_nonneg _) hd₁) 4
        · calc _ = R * 3 * (δ * (1 / 64) ^ dyadicSlack n j) := by ring
            _ ≤ κ * (δ * (1 / 64) ^ dyadicSlack n j) := by gcongr
            _ = _ := by ring
      · have hn₂ := rowNormPow_slackPrefix_sub_mean_le W' l M c {()} (fun _ => 0)
          (fun _ m σ x y => ζ * A m σ x y) (dyadicSlack n j) (R := 1) hNu hW' hlam hB hl hδ
          (fun z => by
            rcases z with _ | z
            · simp [scaleCutoff, hc.ne']
            · exact (card_filter_le _ _).trans (by simp))
          fun _ _ m hm => hdA m (hlast _ _ m hm)
        refine (rowNormPow_le_mul (c := 1) hNu fun σ x y _ _ => ?_).trans
          ((one_mul _).trans_le (hn₂.trans (pow_le_pow_left₀ (by positivity) ?_ 4)))
        · simp only [actualNoiseEntry, hprefix, Fin.isValue, one_ne_zero, ↓reduceIte, one_mul,
            div_one, abs_abs]
          exact le_rfl
        · calc _ = 3 * (δ * (1 / 64) ^ dyadicSlack n j) := by push_cast; ring
            _ ≤ κ * (δ * (1 / 64) ^ dyadicSlack n j) := by gcongr
            _ = _ := by ring)
    (fun j σ x y hy => by
      rw [hprefix]
      exact slackPrefix_zero_off W' l M c {()} (fun _ => 0) (fun _ m σ x y => ζ * A m σ x y)
        (dyadicSlack n j) σ x y (Or.inr hy))
  refine hout.trans_eq ?_
  ring

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.NormalizedMoments
