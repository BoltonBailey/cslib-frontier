/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.ProductBounds
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Batch A and Batch B oracle-event bounds for soundness

Provides the Batch A (`aBar`, `batchABarAvg`, `dens_filter_badA_sound_le`) and Batch B `U_b`
(`uB`, `batchUBAvg`, `zB_toNat_le_uB_add_wHeavy`, `dens_filter_badUB_sound_le`) prover-independent
bounds used by `Soundness`.

All definitions and theorems in this module are original formalizations.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Batch A and Batch B prover-independent observables -/

/-- Prover-independent Batch-A coordinate upper bound `ā_{a,i}`. -/
@[expose] def aBarCoord (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool)
    (i : Fin spec.q) (r : BitString spec.m)
    (H : BitString (paramWH spec.q spec.m)) (u : BitString (paramWu spec.q spec.m)) : Bool :=
  let ys := spec.Q i r
  if _ha : isActive spec piCoins j ys = true then
    if Ostar ys = true then true
    else
      let H' := takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) H
      let u' := takeBits (ellNat_le_Wu spec piCoins j (spec.tagOf ys)) u
      decide (∃ p ∈ spool spec ys, toeplitzMul H' (embedIdx spec.q spec.m p.1 p.2) = u')
  else spec.smallAns ys

/-- Prover-independent Batch-A trial vector `ā_a`. -/
@[expose] def aBar (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool)
    (ac : ATrialCoins spec.q spec.m) (i : Fin spec.q) : Bool :=
  aBarCoord spec piCoins j Ostar i ac.rand (ac.hashSeeds i) (ac.hashTargets i)

/-- Empirical Batch-A average of `M(x, r^(a), ā_a)`. -/
@[expose] noncomputable def batchABarAvg (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool)
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) : ℝ :=
  (∑ a : Fin (paramNA spec.q),
    (monotoneLinear spec.q (spec.F (aTrials a).rand)
      (aBar spec piCoins j Ostar (aTrials a)) : ℝ)) / (paramNA spec.q : ℝ)

/-- Prover-independent Batch-B error indicator `U_b` at `(i_b, r_b)`. -/
@[expose] def uBCoord (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool)
    (i : Fin spec.q) (r : BitString spec.m) : Bool :=
  decide (Ostar (spec.Q i r) = false ∨
    inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
    isBadLight spec (piHatNum spec piCoins) j Ostar (spec.Q i r) = true)

/-- Prover-independent Batch-B indicator `U_b` on `BTrialCoins`. -/
@[expose] def uB (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool)
    (bc : BTrialCoins spec.q spec.m spec.P) : Bool :=
  uBCoord spec piCoins j Ostar (modIdx spec.hq bc.idx) bc.rand

/-- Scaled empirical Batch-B average `q · (1/N_B) ∑ U_b`. -/
@[expose] noncomputable def batchUBAvg (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool)
    (bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ :=
  (spec.q : ℝ) * ((∑ b : Fin (paramNB spec.q),
    ((uB spec piCoins j Ostar (bTrials b)).toNat : ℝ)) / (paramNB spec.q : ℝ))

/-- Active heavy query predicate `|S_pool(ys)| ≥ 2^(ℓ_j + B)`. -/
@[expose] def isActiveHeavy (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (ys : List Bool × ℕ) : Bool :=
  isActive spec piCoins j ys &&
    decide (2 ^ (ellNat spec piCoins j (spec.tagOf ys) + paramB spec.q) ≤ #(spool spec ys))

/-- Batch-B prover-hit indicator on active heavy queries `W_b^heavy`. -/
@[expose] def wHeavy (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m) (b : Fin (paramNB spec.q)) : Bool :=
  let j := modIdx (paramR_pos spec.hq) c.jCoin
  let i_b := modIdx spec.hq (c.bTrials b).idx
  let r_b := (c.bTrials b).rand
  isActiveHeavy spec c.piTrials j (spec.Q i_b r_b) && decide (m2.bGuess b = (i_b, r_b))

/-- Scaled empirical Batch-B heavy-hit average `q · (1/N_B) ∑ W_b^heavy`. -/
@[expose] noncomputable def batchWHAvg (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m) : ℝ :=
  let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bTrials⟩
  (spec.q : ℝ) * ((∑ b : Fin (paramNB spec.q),
    ((wHeavy spec c (Pstar (msg1OfCoins spec c)) b).toNat : ℝ)) / (paramNB spec.q : ℝ))

/-! ### Batch A soundness bounds -/

lemma tildeA_le_aBar (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m) (Ostar : List Bool × ℕ → Bool)
    (a : Fin (paramNA spec.q)) (i : Fin spec.q) :
    tildeA spec c m2 a i = true →
      aBar spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin) Ostar (c.aTrials a) i = true := by
  classical
  dsimp only [tildeA, aBar, aBarCoord]
  split_ifs with ha hO
  · exact fun _ => rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨_, hQ⟩, hH⟩
    exact ⟨m2.aWit a i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩, hH⟩
  · exact fun h => h

private lemma oracle_le_aBar (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) (ac : ATrialCoins spec.q spec.m) (i : Fin spec.q) :
    O.oracle (spec.Q i ac.rand) = true → aBar spec piCoins j O.oracle ac i = true := by
  classical
  dsimp only [aBar, aBarCoord]
  by_cases ha : isActive spec piCoins j (spec.Q i ac.rand) = true
  · simp only [ha, ↓reduceDIte]
    intro hO; simp only [hO, ↓reduceIte]
  · simp only [ha, Bool.false_eq_true, ↓reduceDIte]
    exact fun hO => (O.nonActive_eq _ (mem_queryRange_Q spec i ac.rand)
      (Bool.eq_false_iff.mpr ha)).symm.trans hO

private lemma toeplitz_hit_light_le {L M B : ℕ} (S : Finset (BitString M)) (hne : S.Nonempty)
    (hlight : #S < 2 ^ (L - B)) :
    (∑ q : BitString (L + M - 1) × BitString L,
        if ∃ w ∈ S, toeplitzMul q.1 w = q.2 then (1 : ℝ) else 0) /
        ((2 : ℝ) ^ (L + M - 1) * (2 : ℝ) ^ L) <
      (2 : ℝ)⁻¹ ^ B := by
  classical
  have hB : B ≤ L := by
    by_contra hltB
    have hsub0 : L - B = 0 := by omega
    rw [hsub0, pow_zero] at hlight
    have hcard := hne.card_pos
    omega
  let g : BitString (L + M - 1) × BitString L → ℝ := fun p =>
    if ∃ w ∈ S, toeplitzMul p.1 w = p.2 then 1 else 0
  have hsup := toeplitzMul_preimage_support_le (L := L) (M := M) S g
    (fun _ => by dsimp only [g]; split_ifs <;> norm_num)
    (fun a u hu => by
      dsimp only [g]
      have hnex : ¬ ∃ w ∈ S, toeplitzMul a w = u := fun ⟨w, hw, heq⟩ =>
        hu (Finset.mem_image.mpr ⟨w, hw, heq⟩)
      simp only [hnex, ↓reduceIte])
  have hlt_pow : (#S : ℝ) / (2 : ℝ) ^ L < (2 : ℝ)⁻¹ ^ B := by
    have hlt' : (#S : ℝ) < (2 : ℝ) ^ (L - B) := by exact_mod_cast hlight
    have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    calc (#S : ℝ) / (2 : ℝ) ^ L
        < (2 : ℝ) ^ (L - B) / (2 : ℝ) ^ L := div_lt_div_of_pos_right hlt' h2L
      _ = (2 : ℝ)⁻¹ ^ B := by
          rw [inv_pow, show L = (L - B) + B from (Nat.sub_add_cancel hB).symm,
            pow_add, Nat.sub_add_cancel hB]
          have : (2 : ℝ) ^ (L - B) ≠ 0 := by positivity
          field_simp
  exact lt_of_le_of_lt hsup hlt_pow

private lemma aBar_hit_light_le_aux (spec : InstanceSpec) (L : ℕ)
    (hL₁ : L + paramMtot spec.q spec.m - 1 ≤ paramWH spec.q spec.m)
    (hL₂ : L ≤ paramWu spec.q spec.m) (i : Fin spec.q) (r : BitString spec.m)
    (hlight : #(spool spec (spec.Q i r)) < 2 ^ (L - paramB spec.q)) :
    (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        if ∃ q ∈ spool spec (spec.Q i r),
            toeplitzMul (takeBits hL₁ p.1) (embedIdx spec.q spec.m q.1 q.2) =
            takeBits hL₂ p.2 then (1 : ℝ) else 0) /
        ((2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m) <
      (2 : ℝ)⁻¹ ^ (paramB spec.q) := by
  have hprob := takeBits_toeplitz_spool_prob spec L hL₁ hL₂ (spec.Q i r) (fun b => b = true)
  simp only [decide_eq_true_eq] at hprob
  have hne : (zSpool spec (spec.Q i r)).Nonempty := by
    rw [← Finset.card_pos, card_zSpool]
    exact Finset.card_pos.mpr ⟨(i, r), query_mem_spool spec i r⟩
  rw [hprob]
  exact toeplitz_hit_light_le (zSpool spec (spec.Q i r)) hne
    (by simpa [card_zSpool] using hlight)

private lemma expect_aBar_hit_row (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) (i : Fin spec.q) (r : BitString spec.m) :
    (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        if O.oracle (spec.Q i r) = false ∧ aBarCoord spec piCoins j O.oracle i r p.1 p.2 = true
          then (1 : ℝ) else 0) /
        ((2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m) ≤
      (2 : ℝ)⁻¹ ^ paramB spec.q := by
  classical
  by_cases ha : isActive spec piCoins j (spec.Q i r) = true
  · by_cases hO : O.oracle (spec.Q i r) = false
    · have hlight := card_spool_lt_of_oracle_false O ha hO
      have hpt : (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
          if O.oracle (spec.Q i r) = false ∧ aBarCoord spec piCoins j O.oracle i r p.1 p.2 = true
            then (1 : ℝ) else 0) =
          ∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
            if ∃ q ∈ spool spec (spec.Q i r),
                toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j
                  (spec.tagOf (spec.Q i r))) p.1) (embedIdx spec.q spec.m q.1 q.2) =
                takeBits (ellNat_le_Wu spec piCoins j (spec.tagOf (spec.Q i r))) p.2 then
              (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [aBarCoord]
        simp only [ha, ↓reduceDIte, hO, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, true_and]
      rw [hpt]
      exact (aBar_hit_light_le_aux spec (ellNat spec piCoins j (spec.tagOf (spec.Q i r)))
        (ellNat_seed_le_WH _ _ _ _) (ellNat_le_Wu _ _ _ _) i r hlight).le
    · have h0 : ∀ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
          ¬ (O.oracle (spec.Q i r) = false ∧
            aBarCoord spec piCoins j O.oracle i r p.1 p.2 = true) := fun _ h => hO h.1
      simp only [h0, ↓reduceIte, Finset.sum_const_zero, zero_div]; positivity
  · have hnon := O.nonActive_eq (spec.Q i r) (mem_queryRange_Q spec i r) (Bool.eq_false_iff.mpr ha)
    have h0 : ∀ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        ¬ (O.oracle (spec.Q i r) = false ∧
          aBarCoord spec piCoins j O.oracle i r p.1 p.2 = true) := fun _ h => by
      have hc := h.2
      dsimp only [aBarCoord] at hc
      simp only [ha, Bool.false_eq_true, ↓reduceDIte] at hc
      exact absurd (hnon.trans hc) (by simp [h.1])
    simp only [h0, ↓reduceIte, Finset.sum_const_zero, zero_div]; positivity

private lemma expect_aBar_hit_coord (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) (i : Fin spec.q) :
    (∑ ac : ATrialCoins spec.q spec.m,
        if O.oracle (spec.Q i ac.rand) = false ∧ aBar spec piCoins j O.oracle ac i = true then
          (1 : ℝ) else 0) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ paramB spec.q := by
  have hbound := expect_aTrial_single_coord_le spec i
    (fun r H u =>
      if O.oracle (spec.Q i r) = false ∧ aBarCoord spec piCoins j O.oracle i r H u = true then
        1 else 0)
    (fun _ => (2 : ℝ)⁻¹ ^ paramB spec.q) (expect_aBar_hit_row spec piCoins j O i)
  have h2m : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2m.ne'] at hbound
  exact hbound

private lemma monotoneLinear_aBar_diff_le (spec : InstanceSpec) (piCoins)
    (j : Fin (paramR spec.q)) (O : GoodOracleAt spec piCoins j)
    (ac : ATrialCoins spec.q spec.m) :
    (monotoneLinear spec.q (spec.F ac.rand) (aBar spec piCoins j O.oracle ac) : ℝ) -
      (monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) : ℝ) ≤
    2 * ∑ i : Fin spec.q,
      if O.oracle (spec.Q i ac.rand) = false ∧ aBar spec piCoins j O.oracle ac i = true then
        (1 : ℝ) else 0 := by
  have hle := oracle_le_aBar spec piCoins j O ac
  have hsub := monotoneLinear_sub_le_of_le (spec.F ac.rand) hle
  have hdist : hammingDist (fun i => O.oracle (spec.Q i ac.rand))
        (aBar spec piCoins j O.oracle ac) ≤
      #{i : Fin spec.q | O.oracle (spec.Q i ac.rand) = false ∧
        aBar spec piCoins j O.oracle ac i = true} := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    cases hO : O.oracle (spec.Q i ac.rand)
    · exact ⟨rfl, Bool.eq_true_of_not_eq_false (fun hf => by simp [hO, hf] at hi)⟩
    · exact absurd (hle i hO) (by simpa [hO] using hi)
  have hmono := monotoneLinear_mono (spec.F ac.rand) hle
  have hnat : monotoneLinear spec.q (spec.F ac.rand) (aBar spec piCoins j O.oracle ac) ≤
      monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) +
      2 * #{i : Fin spec.q | O.oracle (spec.Q i ac.rand) = false ∧
        aBar spec piCoins j O.oracle ac i = true} := by omega
  have hreal : ((monotoneLinear spec.q (spec.F ac.rand)
      (aBar spec piCoins j O.oracle ac) : ℕ) : ℝ) ≤
      ((monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) : ℕ) : ℝ) +
      2 * (#{i : Fin spec.q | O.oracle (spec.Q i ac.rand) = false ∧
        aBar spec piCoins j O.oracle ac i = true} : ℕ) := by exact_mod_cast hnat
  simp only [Finset.card_filter, Nat.cast_sum] at hreal
  have hite : (∑ i : Fin spec.q, ((if O.oracle (spec.Q i ac.rand) = false ∧
      aBar spec piCoins j O.oracle ac i = true then 1 else 0 : ℕ) : ℝ)) =
      ∑ i : Fin spec.q, if O.oracle (spec.Q i ac.rand) = false ∧
        aBar spec piCoins j O.oracle ac i = true then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  linarith

private lemma expect_aBar_lt {spec : InstanceSpec} (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) :
    (∑ ac : ATrialCoins spec.q spec.m,
        (monotoneLinear spec.q (spec.F ac.rand) (aBar spec piCoins j O.oracle ac) : ℝ)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) <
      muACond spec O.oracle + 1 / 1000 := by
  have hmu_eq : muACond spec O.oracle = (∑ ac : ATrialCoins spec.q spec.m,
      (monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) : ℝ)) /
      (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) := by
    rw [sum_aTrial_rand_div spec (fun r =>
      (monotoneLinear spec.q (spec.F r) (fun i => O.oracle (spec.Q i r)) : ℝ)), muACond]
  have hs := aTrial_avg_monotoneLinear_diff_le spec (aBar spec piCoins j O.oracle)
    (fun ac i => O.oracle (spec.Q i ac.rand)) (fun ac i =>
      if O.oracle (spec.Q i ac.rand) = false ∧ aBar spec piCoins j O.oracle ac i = true then
        1 else 0) (monotoneLinear_aBar_diff_le spec piCoins j O)
  have hcoord : ∑ i : Fin spec.q, (∑ ac : ATrialCoins spec.q spec.m,
      if O.oracle (spec.Q i ac.rand) = false ∧ aBar spec piCoins j O.oracle ac i = true then
        (1 : ℝ) else 0) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) ≤
      (spec.q : ℝ) * (2 : ℝ)⁻¹ ^ paramB spec.q := by
    calc ∑ i : Fin spec.q, _ ≤ ∑ _i : Fin spec.q, ((2 : ℝ)⁻¹ ^ paramB spec.q) :=
          Finset.sum_le_sum fun i _ => expect_aBar_hit_coord spec piCoins j O i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hqB := q_mul_two_pow_inv_paramB_le spec.q
  have h24 : 2 * ((2 : ℝ)⁻¹ ^ 24) < 1 / 1000 := by norm_num
  linarith

lemma dens_filter_badA_sound_le {spec : InstanceSpec} (piCoins)
    (j : Fin (paramR spec.q)) (O : GoodOracleAt spec piCoins j)
    [DecidablePred fun aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m =>
      muACond spec O.oracle + 50 / 1000 ≤ batchABarAvg spec piCoins j O.oracle aTrials] :
    (Finset.dens {aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m |
      muACond spec O.oracle + 50 / 1000 ≤ batchABarAvg spec piCoins j O.oracle aTrials} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ 24 := by
  let g : ATrialCoins spec.q spec.m → ℝ := fun ac =>
    (monotoneLinear spec.q (spec.F ac.rand) (aBar spec piCoins j O.oracle ac) : ℝ)
  exact dens_paramNA_avg_ge_two_pow_inv spec g (fun _ => Nat.cast_nonneg _)
    (fun ac => by
      dsimp only [g]
      exact_mod_cast monotoneLinear_le_add_one spec.q (spec.F ac.rand)
        (aBar spec piCoins j O.oracle ac))
    (by norm_num : (0 : ℝ) ≤ 49 / 1000) (fun _ h => h)
    (by have := expect_aBar_lt piCoins j O; dsimp only [g]; linarith)
    (by norm_num : ((24 : ℕ) : ℝ) ≤ 2 * 5000 * (49 / 1000 : ℝ) ^ 2)

/-! ### Batch B deterministic split and `U_b` concentration -/

lemma zB_toNat_le_uB_add_wHeavy (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m)
    (O : GoodOracleAt spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin))
    (b : Fin (paramNB spec.q)) :
    (zB spec c m2 b).toNat ≤
      (uB spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin) O.oracle (c.bTrials b)).toNat +
        (wHeavy spec c m2 b).toNat := by
  classical
  dsimp only [zB, uB, uBCoord, wHeavy, isActiveHeavy]
  by_cases ha : isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
      (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand) = true
  · by_cases hbad : O.oracle (spec.Q (modIdx spec.hq (c.bTrials b).idx)
          (c.bTrials b).rand) = false ∨
        inMidBand spec (piHatNum spec c.piTrials) (modIdx (paramR_pos spec.hq) c.jCoin)
          (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand) = true ∨
        isBadLight spec (piHatNum spec c.piTrials) (modIdx (paramR_pos spec.hq) c.jCoin)
          O.oracle (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand) = true
    · rw [decide_eq_true hbad, Bool.toNat_true]
      have h1 : ∀ x : Bool, x.toNat ≤ 1 := fun x => by cases x <;> decide
      exact (h1 _).trans (Nat.le_add_right 1 _)
    · push Not at hbad
      have hO' : O.oracle (spec.Q (modIdx spec.hq (c.bTrials b).idx)
          (c.bTrials b).rand) = true := Bool.eq_true_of_not_eq_false hbad.1
      have hheavy : 2 ^ (ellNat spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
            (spec.tagOf (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand)) +
            paramB spec.q) ≤
          #(spool spec (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand)) := by
        by_contra hlt; rw [not_le] at hlt
        by_cases hlow : 2 ^ (ellNat spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
              (spec.tagOf (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand)) -
              paramB spec.q) ≤
            #(spool spec (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand))
        · apply hbad.2.1; simp only [inMidBand, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨ha, hlow⟩, hlt⟩
        · rw [not_le] at hlow; apply hbad.2.2
          simp only [isBadLight, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨ha, hlow⟩, hO'⟩
      have hhe : (isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
            (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand) &&
          decide (2 ^ (ellNat spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
              (spec.tagOf (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand)) +
              paramB spec.q) ≤
            #(spool spec (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand)))) =
          true := Bool.and_eq_true _ _ |>.mpr ⟨ha, decide_eq_true hheavy⟩
      have hif : (if isActive spec c.piTrials (modIdx (paramR_pos spec.hq) c.jCoin)
            (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand) = true then
            decide (m2.bGuess b = (modIdx spec.hq (c.bTrials b).idx, (c.bTrials b).rand))
          else !(spec.smallAns (spec.Q (modIdx spec.hq (c.bTrials b).idx)
            (c.bTrials b).rand))) =
          decide (m2.bGuess b = (modIdx spec.hq (c.bTrials b).idx, (c.bTrials b).rand)) := by
        simp only [ha, ↓reduceIte]
      rw [hif, hhe, Bool.true_and]
      exact Nat.le_add_left _ _
  · have hnon := O.nonActive_eq (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand)
      (mem_queryRange_Q spec _ _) (Bool.eq_false_iff.mpr ha)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.toNat_false, add_zero]
    cases hsm : spec.smallAns (spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand)
    · have hOf : O.oracle (spec.Q (modIdx spec.hq (c.bTrials b).idx)
          (c.bTrials b).rand) = false := hnon.trans hsm
      simp [hOf]
    · simp

private lemma sum_uBCoord_div_le (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) :
    (∑ p : Fin spec.q × BitString spec.m,
        ((uBCoord spec piCoins j O.oracle p.1 p.2).toNat : ℝ)) /
        ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) ≤
      muBCond spec O.oracle + pMid spec (piHatNum spec piCoins) j +
        pBL spec (piHatNum spec piCoins) j O.oracle := by
  classical
  have hpt (p : Fin spec.q × BitString spec.m) :
      ((uBCoord spec piCoins j O.oracle p.1 p.2).toNat : ℝ) ≤
        (if O.oracle (spec.Q p.1 p.2) = false then (1 : ℝ) else 0) +
          (if inMidBand spec (piHatNum spec piCoins) j (spec.Q p.1 p.2) = true then
            (1 : ℝ) else 0) +
          (if isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q p.1 p.2) = true then
            (1 : ℝ) else 0) := by
    dsimp only [uBCoord]
    cases O.oracle (spec.Q p.1 p.2) <;>
      cases inMidBand spec (piHatNum spec piCoins) j (spec.Q p.1 p.2) <;>
      cases isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q p.1 p.2) <;> norm_num
  have hden : 0 ≤ (spec.q : ℝ) * (2 : ℝ) ^ spec.m := by have := spec.hq; positivity
  have hs1 := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin spec.q × BitString spec.m))) fun p _ =>
      hpt p)
    hden
  simp only [Finset.sum_add_distrib, add_div] at hs1
  simpa only [muBCond, pMid, pBL, Finset.sum_boole] using hs1

private lemma expect_uB_lt {spec : InstanceSpec} (piCoins)
    {j : Fin (paramR spec.q)} (hmid : GoodMid spec (piHatNum spec piCoins) j)
    (O : GoodOracleAt spec piCoins j) :
    (spec.q : ℝ) * ((∑ bc : BTrialCoins spec.q spec.m spec.P,
        ((uB spec piCoins j O.oracle bc).toNat : ℝ)) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ)) <
      (spec.q : ℝ) * muBCond spec O.oracle + 6 / 1000 := by
  have hcomb := avg_bTrial_coord_le spec
    (fun i r => ((uBCoord spec piCoins j O.oracle i r).toNat : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (sum_uBCoord_div_le spec piCoins j O)
  change (∑ bc : BTrialCoins spec.q spec.m spec.P,
      ((uB spec piCoins j O.oracle bc).toNat : ℝ)) /
      (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) ≤ _ at hcomb
  have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have hmul_q := mul_le_mul_of_nonneg_left hcomb hq0.le
  have hq2Ki := q_sq_div_two_pow_Ki_le spec.q spec.P
  have hMid : (spec.q : ℝ) * pMid spec (piHatNum spec piCoins) j ≤ 1 / 200 := hmid
  have hBL := q_mul_pBL_lt piCoins j O.oracle O.counting_lt
  have hmu1 := muBCond_le_one spec O.oracle
  have hmu0 := muBCond_nonneg spec O.oracle
  have hpMid0 : 0 ≤ pMid spec (piHatNum spec piCoins) j := by dsimp only [pMid]; positivity
  have hpBL0 : 0 ≤ pBL spec (piHatNum spec piCoins) j O.oracle := by dsimp only [pBL]; positivity
  have hq1 : (1 : ℝ) ≤ spec.q := by exact_mod_cast spec.hq
  have hpMid1 : pMid spec (piHatNum spec piCoins) j ≤ 1 := by nlinarith
  have hpBL1 : pBL spec (piHatNum spec piCoins) j O.oracle ≤ 1 := by nlinarith
  have hprod_le : ((spec.q : ℝ) * ((spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P)) *
      (muBCond spec O.oracle + pMid spec (piHatNum spec piCoins) j +
        pBL spec (piHatNum spec piCoins) j O.oracle) ≤ 3 * (2 : ℝ)⁻¹ ^ 40 := by nlinarith
  have heps : 1 / 200 + 1 / 10 ^ 14 + 3 * (2 : ℝ)⁻¹ ^ 40 < (6 / 1000 : ℝ) := by norm_num
  have hrew : (spec.q : ℝ) * ((1 + (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) *
      (muBCond spec O.oracle + pMid spec (piHatNum spec piCoins) j +
        pBL spec (piHatNum spec piCoins) j O.oracle)) =
      (spec.q : ℝ) * muBCond spec O.oracle + (spec.q : ℝ) * pMid spec (piHatNum spec piCoins) j +
        (spec.q : ℝ) * pBL spec (piHatNum spec piCoins) j O.oracle +
        ((spec.q : ℝ) * ((spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P)) *
          (muBCond spec O.oracle + pMid spec (piHatNum spec piCoins) j +
            pBL spec (piHatNum spec piCoins) j O.oracle) := by ring
  linarith

lemma dens_filter_badUB_sound_le {spec : InstanceSpec} (piCoins)
    {j : Fin (paramR spec.q)} (hmid : GoodMid spec (piHatNum spec piCoins) j)
    (O : GoodOracleAt spec piCoins j)
    [DecidablePred fun bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P =>
      (spec.q : ℝ) * muBCond spec O.oracle + 50 / 1000 ≤
        batchUBAvg spec piCoins j O.oracle bTrials] :
    (Finset.dens {bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P |
      (spec.q : ℝ) * muBCond spec O.oracle + 50 / 1000 ≤
        batchUBAvg spec piCoins j O.oracle bTrials} : ℝ) ≤ (2 : ℝ)⁻¹ ^ 19 :=
  dens_paramNB_q_avg_ge_two_pow_inv spec (fun bc => ((uB spec piCoins j O.oracle bc).toNat : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun bc => by cases uB spec piCoins j O.oracle bc <;> norm_num)
    (by norm_num : (0 : ℝ) ≤ 44 / 1000) (by norm_num)
    (fun _ h => h) (expect_uB_lt piCoins hmid O).le
    (by norm_num : ((19 : ℕ) : ℝ) ≤ 2 * 5000 * (44 / 1000 : ℝ) ^ 2)

end Cslib.Complexity.PrivateCoinCollapse
