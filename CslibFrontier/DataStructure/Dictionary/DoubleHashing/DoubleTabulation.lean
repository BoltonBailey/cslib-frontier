/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.DoubleHashing.Basic
public import CslibFrontier.Probability.KWiseIndependent.DoubleTabulation
import CslibFrontier.DataStructure.Dictionary.DoubleHashing.KWiseBound
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Probability.KWiseIndependent.DoubleTabulation.Parameters
import CslibFrontier.Probability.PMF.UniformBound

/-!
# High-Probability Conditioning Bridge and Double Tabulation Instantiation

Bridges `sum_probeCount_oddStride_le_of_kWiseIndependent` to two-stage hash families that are
`(2 * L + 1)`-wise independent with high probability (`≤ 3` expected probes) and instantiates it
with Thorup's Double Tabulation ([Thorup2013], Theorem 1(a) and Lemma 2; [SchmidtSiegel1990],
Theorem 1).

## Main definitions

* `Cslib.DataStructure.Dictionary.DoubleHashing.twoStageOddStridePerm`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.DoubleTabOddStrideSeed`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.doubleTabOddStridePerm`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.DoubleHashSeed`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.doubleHashOddStridePerm`: two-stage and Double
  Tabulation odd-stride seed types and permutation families.

## Main results

* `expect_probeCount_oddStride_of_whp_kWiseIndependent`,
  `expect_probeCount_oddStride_doubleTab_of_codeBound_le`,
  `expect_probeCount_oddStride_doubleTab_le`,
  `expect_probeCount_oddStride_unconditional_le`:
  high-probability and Double Tabulation expected probe-count bounds.
-/

public section

namespace Cslib.DataStructure.Dictionary.DoubleHashing

open Cslib.DataStructure.Dictionary.UniformProbing
open Cslib.Probability
open scoped BigOperators ENNReal

/-- Odd-stride double-hashing permutation family on a two-stage seed pair
`((top₁, bottom₁), (top₂, bottom₂)) : (Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂)`. -/
noncomputable def twoStageOddStridePerm {Θ_top₁ Θ_bot₁ Θ_top₂ Θ_bot₂ : Type*} {U M : ℕ}
    (H₁ : Θ_top₁ → Θ_bot₁ → Fin U → Fin (2 ^ M))
    (H₂ : Θ_top₂ → Θ_bot₂ → Fin U → Fin (2 ^ (M - 1))) :
    (Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂) → Fin U → Equiv.Perm (Fin (2 ^ M))
  | ((top₁, bottom₁), (top₂, bottom₂)) => oddStridePerm (H₁ top₁ bottom₁) (H₂ top₂ bottom₂)

/-- Evaluating `twoStageOddStridePerm` on an explicit pair of two-stage seeds recovers
`oddStridePerm`. -/
theorem twoStageOddStridePerm_apply {Θ_top₁ Θ_bot₁ Θ_top₂ Θ_bot₂ : Type*} {U M : ℕ}
    (H₁ : Θ_top₁ → Θ_bot₁ → Fin U → Fin (2 ^ M))
    (H₂ : Θ_top₂ → Θ_bot₂ → Fin U → Fin (2 ^ (M - 1))) (top₁ : Θ_top₁) (bottom₁ : Θ_bot₁)
    (top₂ : Θ_top₂) (bottom₂ : Θ_bot₂) :
    twoStageOddStridePerm H₁ H₂ ((top₁, bottom₁), (top₂, bottom₂)) =
      oddStridePerm (H₁ top₁ bottom₁) (H₂ top₂ bottom₂) := by
  rfl

/-- **High-Probability Conditioning Bridge for Odd-Stride Double Hashing**:
if `H₁ top₁` and `H₂ top₂` are `(2 * maxProbeCutoff n_max + 1)`-wise independent whenever
`Good₁ top₁` and `Good₂ top₂` hold, and the bad top-seed sets `Finset.univ.filter (¬ Goodᵢ ·)`
each have density at most `1 / (2 * (n_max + 1))`, then the sum of `probeCount` over all seeds
`θ : (Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂)` is at most `3` times the total number of seeds. -/
theorem sum_probeCount_oddStride_of_whp_kWiseIndependent
    {Θ_top₁ Θ_bot₁ Θ_top₂ Θ_bot₂ : Type*}
    [Fintype Θ_top₁] [Fintype Θ_bot₁] [Fintype Θ_top₂] [Fintype Θ_bot₂] {U M n_max : ℕ}
    {H₁ : Θ_top₁ → Θ_bot₁ → Fin U → Fin (2 ^ M)}
    {H₂ : Θ_top₂ → Θ_bot₂ → Fin U → Fin (2 ^ (M - 1))}
    (Good₁ : Θ_top₁ → Prop) (Good₂ : Θ_top₂ → Prop) [DecidablePred Good₁] [DecidablePred Good₂]
    (hk₁ : ∀ top₁, Good₁ top₁ →
      Cslib.Probability.IsKWiseIndependentHash (2 * maxProbeCutoff n_max + 1) (H₁ top₁))
    (hk₂ : ∀ top₂, Good₂ top₂ →
      Cslib.Probability.IsKWiseIndependentHash (2 * maxProbeCutoff n_max + 1) (H₂ top₂))
    (hbad₁ : 2 * (Finset.univ.filter (fun top₁ : Θ_top₁ => ¬ Good₁ top₁)).card * (n_max + 1) ≤
      Fintype.card Θ_top₁)
    (hbad₂ : 2 * (Finset.univ.filter (fun top₂ : Θ_top₂ => ¬ Good₂ top₂)).card * (n_max + 1) ≤
      Fintype.card Θ_top₂)
    (hM : 1 ≤ M) (hload : 32 * max n_max 4 ≤ 2 ^ M)
    (hw4 : 2 * (2 * maxProbeCutoff n_max) ^ 4 ≤ 2 ^ M)
    {s : Dictionary.State U} {T : (Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂) → Table U (2 ^ M)}
    (hrep : ∀ θ, OrderedTableRep (twoStageOddStridePerm H₁ H₂ θ) s (T θ))
    (hdom : (Dictionary.dom s).card ≤ n_max) (u : Fin U) :
    (∑ θ : (Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂),
      probeCount (T θ) u (twoStageOddStridePerm H₁ H₂ θ u)) ≤
      3 * Fintype.card ((Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂)) := by
  let B := Fintype.card (Θ_bot₁ × Θ_bot₂)
  let b₁ (t : Θ_top₁) : ℕ := (n_max + 1) * if ¬ Good₁ t then 1 else 0
  let b₂ (t : Θ_top₂) : ℕ := (n_max + 1) * if ¬ Good₂ t then 1 else 0
  have hinner (t₁ : Θ_top₁) (t₂ : Θ_top₂) :
      (∑ bot : Θ_bot₁ × Θ_bot₂,
        probeCount (T ((t₁, bot.1), (t₂, bot.2))) u
          (oddStridePerm (H₁ t₁ bot.1) (H₂ t₂ bot.2) u)) ≤ (2 + b₁ t₁ + b₂ t₂) * B := by
    by_cases h : Good₁ t₁ ∧ Good₂ t₂
    · simpa [b₁, b₂, h.1, h.2, B] using sum_probeCount_oddStride_le_of_kWiseIndependent
        (hk₁ t₁ h.1) (hk₂ t₂ h.2) hM hload hw4
        (fun bot => hrep ((t₁, bot.1), (t₂, bot.2))) hdom u
    · refine ((Finset.sum_le_sum fun bot _ =>
          probeCount_le_add_one (hrep ((t₁, bot.1), (t₂, bot.2))).toTableRep hdom u).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm])).trans
        (Nat.mul_le_mul_right B ?_)
      simp only [b₁, b₂]
      split_ifs <;> first | omega | tauto
  calc (∑ θ : (Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂),
        probeCount (T θ) u (twoStageOddStridePerm H₁ H₂ θ u))
      = ∑ t₁ : Θ_top₁, ∑ t₂ : Θ_top₂, ∑ bot : Θ_bot₁ × Θ_bot₂,
          probeCount (T ((t₁, bot.1), (t₂, bot.2))) u
            (oddStridePerm (H₁ t₁ bot.1) (H₂ t₂ bot.2) u) := by
        simp only [Fintype.sum_prod_type, twoStageOddStridePerm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ t₁ : Θ_top₁, ∑ t₂ : Θ_top₂, (2 + b₁ t₁ + b₂ t₂) * B :=
        Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => hinner t₁ t₂
    _ ≤ (3 * (Fintype.card Θ_top₁ * Fintype.card Θ_top₂)) * B := by
        simp only [b₁, b₂, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
        exact Nat.mul_le_mul_right _ (by nlinarith)
    _ = 3 * Fintype.card ((Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂)) := by
        simp only [B, Fintype.card_prod]
        ring

/-- **Expected Probe-Count Bound under High-Probability `(2 * L + 1)`-Wise Independence**:
under the hypotheses of `sum_probeCount_oddStride_of_whp_kWiseIndependent`, the expected probe count
of `u` under `PMF.uniformOfFintype ((Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂))` is at most `3`. -/
theorem expect_probeCount_oddStride_of_whp_kWiseIndependent
    {Θ_top₁ Θ_bot₁ Θ_top₂ Θ_bot₂ : Type*}
    [Fintype Θ_top₁] [Fintype Θ_bot₁] [Fintype Θ_top₂] [Fintype Θ_bot₂]
    [Nonempty Θ_top₁] [Nonempty Θ_bot₁] [Nonempty Θ_top₂] [Nonempty Θ_bot₂] {U M n_max : ℕ}
    {H₁ : Θ_top₁ → Θ_bot₁ → Fin U → Fin (2 ^ M)}
    {H₂ : Θ_top₂ → Θ_bot₂ → Fin U → Fin (2 ^ (M - 1))}
    (Good₁ : Θ_top₁ → Prop) (Good₂ : Θ_top₂ → Prop) [DecidablePred Good₁] [DecidablePred Good₂]
    (hk₁ : ∀ top₁, Good₁ top₁ →
      Cslib.Probability.IsKWiseIndependentHash (2 * maxProbeCutoff n_max + 1) (H₁ top₁))
    (hk₂ : ∀ top₂, Good₂ top₂ →
      Cslib.Probability.IsKWiseIndependentHash (2 * maxProbeCutoff n_max + 1) (H₂ top₂))
    (hbad₁ : 2 * (Finset.univ.filter (fun top₁ : Θ_top₁ => ¬ Good₁ top₁)).card * (n_max + 1) ≤
      Fintype.card Θ_top₁)
    (hbad₂ : 2 * (Finset.univ.filter (fun top₂ : Θ_top₂ => ¬ Good₂ top₂)).card * (n_max + 1) ≤
      Fintype.card Θ_top₂)
    (hM : 1 ≤ M) (hload : 32 * max n_max 4 ≤ 2 ^ M)
    (hw4 : 2 * (2 * maxProbeCutoff n_max) ^ 4 ≤ 2 ^ M)
    {s : Dictionary.State U} {T : (Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂) → Table U (2 ^ M)}
    (hrep : ∀ θ, OrderedTableRep (twoStageOddStridePerm H₁ H₂ θ) s (T θ))
    (hdom : (Dictionary.dom s).card ≤ n_max) (u : Fin U) :
    (∑' θ : (Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂),
      PMF.uniformOfFintype ((Θ_top₁ × Θ_bot₁) × (Θ_top₂ × Θ_bot₂)) θ *
        (probeCount (T θ) u (twoStageOddStridePerm H₁ H₂ θ u) : ℝ≥0∞)) ≤ 3 :=
  PMF.tsum_uniformOfFintype_le_of_sum_le
    (sum_probeCount_oddStride_of_whp_kWiseIndependent
      Good₁ Good₂ hk₁ hk₂ hbad₁ hbad₂ hM hload hw4 hrep hdom u)

/-- Seed space for odd-stride double hashing instantiated with two independent copies of Mikkel
Thorup's Double Tabulation (`[Thorup2013]`, Theorem 1(a)), into `Fin (2 ^ M)` and
`Fin (2 ^ (M - 1))`. -/
abbrev DoubleTabOddStrideSeed (c b M : ℕ) : Type :=
  (DoubleTabTopSeed c (8 * c) b × DoubleTabBotSeed (8 * c) b M) ×
    (DoubleTabTopSeed c (8 * c) b × DoubleTabBotSeed (8 * c) b (M - 1))

/-- Odd-stride double-hashing permutation family driven by two independent `doubleTabHash`
instances (`[Thorup2013]`, Theorem 1(a)). -/
@[expose] noncomputable def doubleTabOddStridePerm (c b U M : ℕ) :
    DoubleTabOddStrideSeed c b M → Fin U → Equiv.Perm (Fin (2 ^ M)) :=
  twoStageOddStridePerm (doubleTabHash c (8 * c) b U M) (doubleTabHash c (8 * c) b U (M - 1))

/-- **Double Tabulation Summed Probe-Count Bound under Explicit Code Bound (`[Thorup2013]`,
Theorem 1(a) & `[SchmidtSiegel1990]`, Theorem 1)**:
when `1 ≤ c`, `U ≤ 2 ^ (c * b)`, `1 ≤ M`, `32 * max n_max 4 ≤ 2 ^ M`,
`2 * (2 * maxProbeCutoff n_max) ^ 4 ≤ 2 ^ M`, and
`2 * (n_max + 1) * doubleTabCodeBound c (8 * c) 4 (2 * maxProbeCutoff n_max + 1) ≤ 2 ^ (3 * b)`,
the sum of `probeCount` over all seeds in `DoubleTabOddStrideSeed c b M` is at most `3` times the
total number of seeds. -/
theorem sum_probeCount_oddStride_doubleTab_of_codeBound_le
    {c b U M n_max : ℕ} (hc : 1 ≤ c) (hU : U ≤ 2 ^ (c * b))
    (hM : 1 ≤ M) (hload : 32 * max n_max 4 ≤ 2 ^ M)
    (hw4 : 2 * (2 * maxProbeCutoff n_max) ^ 4 ≤ 2 ^ M)
    (hbound : 2 * (n_max + 1) *
      doubleTabCodeBound c (8 * c) 4 (2 * maxProbeCutoff n_max + 1) ≤ 2 ^ (3 * b))
    {s : Dictionary.State U} {T : DoubleTabOddStrideSeed c b M → Table U (2 ^ M)}
    (hrep : ∀ θ, OrderedTableRep (doubleTabOddStridePerm c b U M θ) s (T θ))
    (hdom : (Dictionary.dom s).card ≤ n_max) (u : Fin U) :
    (∑ θ : DoubleTabOddStrideSeed c b M,
      probeCount (T θ) u (doubleTabOddStridePerm c b U M θ u)) ≤
      3 * Fintype.card (DoubleTabOddStrideSeed c b M) :=
  let Good (T₁ : DoubleTabTopSeed c (8 * c) b) : Prop :=
    IsKUnique (2 * maxProbeCutoff n_max + 1) (simpleTabTuple T₁)
  have hwhp := two_mul_card_not_isKUnique_mul_le hc (by omega : 1 ≤ n_max + 1) hbound
  sum_probeCount_oddStride_of_whp_kWiseIndependent Good Good
    (fun _ hT₁ => isKWiseIndependentHash_doubleTabHash_of_isKUnique hU hT₁)
    (fun _ hT₂ => isKWiseIndependentHash_doubleTabHash_of_isKUnique hU hT₂)
    hwhp hwhp hM hload hw4 hrep hdom u

/-- **Expected Probe-Count Bound for Double Tabulation Odd-Stride Double Hashing under Explicit Code
Bound**: under the hypotheses of `sum_probeCount_oddStride_doubleTab_of_codeBound_le`, the expected
probe count of `u` under `PMF.uniformOfFintype (DoubleTabOddStrideSeed c b M)` is at most `3`. -/
theorem expect_probeCount_oddStride_doubleTab_of_codeBound_le
    {c b U M n_max : ℕ} (hc : 1 ≤ c) (hU : U ≤ 2 ^ (c * b))
    (hM : 1 ≤ M) (hload : 32 * max n_max 4 ≤ 2 ^ M)
    (hw4 : 2 * (2 * maxProbeCutoff n_max) ^ 4 ≤ 2 ^ M)
    (hbound : 2 * (n_max + 1) *
      doubleTabCodeBound c (8 * c) 4 (2 * maxProbeCutoff n_max + 1) ≤ 2 ^ (3 * b))
    {s : Dictionary.State U} {T : DoubleTabOddStrideSeed c b M → Table U (2 ^ M)}
    (hrep : ∀ θ, OrderedTableRep (doubleTabOddStridePerm c b U M θ) s (T θ))
    (hdom : (Dictionary.dom s).card ≤ n_max) (u : Fin U) :
    (∑' θ : DoubleTabOddStrideSeed c b M,
      PMF.uniformOfFintype (DoubleTabOddStrideSeed c b M) θ *
        (probeCount (T θ) u (doubleTabOddStridePerm c b U M θ u) : ℝ≥0∞)) ≤ 3 :=
  PMF.tsum_uniformOfFintype_le_of_sum_le
    (sum_probeCount_oddStride_doubleTab_of_codeBound_le hc hU hM hload hw4 hbound hrep hdom u)

/-- Canonical Double Tabulation seed space for odd-stride double hashing at polynomial universe
exponent `c_exp`, capacity `n_max`, and table bit-width `M`. -/
abbrev DoubleHashSeed (c_exp n_max M : ℕ) : Type :=
  DoubleTabOddStrideSeed (2 * max c_exp 1) ((1 + Nat.clog 2 (max n_max 4)) / 2) M

/-- Canonical Double Tabulation odd-stride permutation family at polynomial universe exponent
`c_exp`, capacity `n_max`, universe size `U`, and table bit-width `M`. -/
@[expose] noncomputable def doubleHashOddStridePerm (c_exp n_max U M : ℕ) :
    DoubleHashSeed c_exp n_max M → Fin U → Equiv.Perm (Fin (2 ^ M)) :=
  doubleTabOddStridePerm (2 * max c_exp 1) ((1 + Nat.clog 2 (max n_max 4)) / 2) U M

/-- **Summed Probe-Count Bound for Double Tabulation Odd-Stride Double Hashing above
`doubleTabThreshold c_exp` (`[Thorup2013]`, Theorem 1(a) & `[SchmidtSiegel1990]`, Theorem 1)**:
whenever `doubleTabThreshold c_exp ≤ n_max`, `U ≤ max n_max 4 ^ c_exp`, and
`32 * max n_max 4 ≤ 2 ^ M`, the sum of `probeCount` over all seeds in
`DoubleHashSeed c_exp n_max M` is at most `3` times the total number of seeds. -/
theorem sum_probeCount_oddStride_doubleTab_le
    {c_exp n_max U M : ℕ} (hge : doubleTabThreshold c_exp ≤ n_max)
    (hU : U ≤ max n_max 4 ^ c_exp) (hm : 32 * max n_max 4 ≤ 2 ^ M)
    {s : Dictionary.State U} {T : DoubleHashSeed c_exp n_max M → Table U (2 ^ M)}
    (hrep : ∀ θ, OrderedTableRep (doubleHashOddStridePerm c_exp n_max U M θ) s (T θ))
    (hdom : (Dictionary.dom s).card ≤ n_max) (u : Fin U) :
    (∑ θ : DoubleHashSeed c_exp n_max M,
      probeCount (T θ) u (doubleHashOddStridePerm c_exp n_max U M θ u)) ≤
      3 * Fintype.card (DoubleHashSeed c_exp n_max M) := by
  let c := 2 * max c_exp 1
  let b := (1 + Nat.clog 2 (max n_max 4)) / 2
  have hM : 1 ≤ M := by grind
  obtain ⟨hU_cb, hb_ge, hmax_le_2b⟩ := doubleTab_canonical_params hge hU
  have hb_min : 4 * (24 * c + 8) ^ 2 ≤ b := doubleTabMinB_eq c_exp ▸ hb_ge
  have hb16 : 16 ≤ b := (by decide : 16 ≤ 4 * 8 ^ 2).trans
    ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_add_left 8 _) 2)).trans hb_min)
  have hcut_le : maxProbeCutoff n_max ≤ 2 * b + 4 := by grind [maxProbeCutoff]
  have h2cut_sq : 2 * maxProbeCutoff n_max + 1 ≤ b ^ 2 := by nlinarith
  have h2n_le : 2 * (n_max + 1) ≤ 2 ^ (2 * b) * b ^ 2 :=
    (by omega : 2 * (n_max + 1) ≤ max n_max 4 * 4).trans
      (Nat.mul_le_mul hmax_le_2b (by nlinarith))
  have hclog_le_M : Nat.clog 2 (max n_max 4) ≤ M :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  have hw4 : 2 * (2 * maxProbeCutoff n_max) ^ 4 ≤ 2 ^ M :=
    calc 2 * (2 * maxProbeCutoff n_max) ^ 4
        ≤ b * (b ^ 2) ^ 4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
      _ = b ^ 9 := by ring
      _ ≤ b ^ (24 * c + 8) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2 ^ b := Nat.pow_le_two_pow (by omega) hb_min
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
  exact sum_probeCount_oddStride_doubleTab_of_codeBound_le (by omega) hU_cb hM hm hw4
    (mul_doubleTabCodeBound_le hb_ge h2cut_sq h2n_le) hrep hdom u

/-- **`O(1)` Expected Probes (`≤ 3`) for Double Tabulation Odd-Stride Double Hashing above
`doubleTabThreshold c_exp` (`[Thorup2013]`, Theorem 1(a) & `[SchmidtSiegel1990]`, Theorem 1)**:
whenever `doubleTabThreshold c_exp ≤ n_max`, `U ≤ max n_max 4 ^ c_exp`, and
`32 * max n_max 4 ≤ 2 ^ M`, the expected probe count of `u` under
`PMF.uniformOfFintype (DoubleHashSeed c_exp n_max M)` is at most `3`. -/
theorem expect_probeCount_oddStride_doubleTab_le
    {c_exp n_max U M : ℕ} (hge : doubleTabThreshold c_exp ≤ n_max)
    (hU : U ≤ max n_max 4 ^ c_exp) (hm : 32 * max n_max 4 ≤ 2 ^ M)
    {s : Dictionary.State U} {T : DoubleHashSeed c_exp n_max M → Table U (2 ^ M)}
    (hrep : ∀ θ, OrderedTableRep (doubleHashOddStridePerm c_exp n_max U M θ) s (T θ))
    (hdom : (Dictionary.dom s).card ≤ n_max) (u : Fin U) :
    (∑' θ : DoubleHashSeed c_exp n_max M,
      PMF.uniformOfFintype (DoubleHashSeed c_exp n_max M) θ *
        (probeCount (T θ) u (doubleHashOddStridePerm c_exp n_max U M θ u) : ℝ≥0∞)) ≤ 3 :=
  PMF.tsum_uniformOfFintype_le_of_sum_le
    (sum_probeCount_oddStride_doubleTab_le hge hU hm hrep hdom u)

/-- **`O_{c_exp}(1)` Expected Probe-Count Bound without a Threshold on `n_max : ℕ`**:
whenever `U ≤ max n_max 4 ^ c_exp` and `32 * max n_max 4 ≤ 2 ^ M`, combining the deterministic
full-cycle pigeonhole bound `probeCount ≤ n_max + 1 ≤ doubleTabThreshold c_exp` for
`n_max < doubleTabThreshold c_exp` with the Double Tabulation bound `≤ 3` for
`doubleTabThreshold c_exp ≤ n_max` yields expected probe count at most
`max (doubleTabThreshold c_exp : ℝ≥0∞) 3 = doubleTabThreshold c_exp` for every `n_max : ℕ`. Below
the threshold the bound uses no independence property of Double Tabulation. -/
theorem expect_probeCount_oddStride_unconditional_le
    {c_exp n_max U M : ℕ} (hU : U ≤ max n_max 4 ^ c_exp) (hm : 32 * max n_max 4 ≤ 2 ^ M)
    {s : Dictionary.State U} {T : DoubleHashSeed c_exp n_max M → Table U (2 ^ M)}
    (hrep : ∀ θ, OrderedTableRep (doubleHashOddStridePerm c_exp n_max U M θ) s (T θ))
    (hdom : (Dictionary.dom s).card ≤ n_max) (u : Fin U) :
    (∑' θ : DoubleHashSeed c_exp n_max M,
      PMF.uniformOfFintype (DoubleHashSeed c_exp n_max M) θ *
        (probeCount (T θ) u (doubleHashOddStridePerm c_exp n_max U M θ u) : ℝ≥0∞)) ≤
      max (doubleTabThreshold c_exp : ℝ≥0∞) 3 := by
  by_cases hge : doubleTabThreshold c_exp ≤ n_max
  · exact (expect_probeCount_oddStride_doubleTab_le hge hU hm hrep hdom u).trans (le_max_right _ 3)
  · exact ((expect_probeCount_le_add_one (fun θ => (hrep θ).toTableRep) hdom u).trans
      (mod_cast (by omega : n_max + 1 ≤ doubleTabThreshold c_exp))).trans (le_max_left _ 3)

end Cslib.DataStructure.Dictionary.DoubleHashing
