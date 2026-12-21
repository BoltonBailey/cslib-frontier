/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.ProductBounds

/-!
# Batch A and Batch B oracle-event bounds for soundness

Provides the Batch A (`aBar`, `batchABarAvg`, `dens_filter_badA_sound_le`) and Batch B `U_b`
(`uB`, `batchUBAvg`, `zB_toNat_le_uB_add_wHeavy`, `dens_filter_badUB_sound_le`) prover-independent
bounds used by `Soundness`.

All definitions and theorems in this module are original formalizations.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString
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
  · exact id

private lemma oracle_le_aBar (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) (ac : ATrialCoins spec.q spec.m) (i : Fin spec.q) :
    O.oracle (spec.Q i ac.rand) = true → aBar spec piCoins j O.oracle ac i = true := by
  classical
  dsimp only [aBar, aBarCoord]
  split_ifs with ha hO
  · exact fun _ => rfl
  · exact fun h => absurd h hO
  · exact fun h => (O.nonActive_eq _ (mem_queryRange_Q spec i ac.rand)
      (Bool.eq_false_iff.mpr ha)).symm.trans h

private lemma expect_aBar_hit_row (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) (i : Fin spec.q) (r : BitString spec.m) :
    (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        if O.oracle (spec.Q i r) = false ∧ aBarCoord spec piCoins j O.oracle i r p.1 p.2 = true
          then (1 : ℝ) else 0) /
        ((2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m) ≤
      (2 : ℝ)⁻¹ ^ paramB spec.q := by
  classical
  by_cases h : isActive spec piCoins j (spec.Q i r) = true ∧ O.oracle (spec.Q i r) = false
  · rcases h with ⟨ha, hO⟩
    set L := ellNat spec piCoins j (spec.tagOf (spec.Q i r))
    have hlight : #(zSpool spec (spec.Q i r)) < 2 ^ (L - paramB spec.q) := by
      simpa [card_zSpool] using card_spool_lt_of_oracle_false O ha hO
    have hB : paramB spec.q ≤ L := by
      by_contra hlt
      have := Finset.card_pos.mpr ⟨(i, r), query_mem_spool spec i r⟩
      rw [card_zSpool, Nat.sub_eq_zero_of_le (by omega), pow_zero] at hlight
      omega
    rw [Finset.sum_congr rfl (g := fun p : BitString (paramWH spec.q spec.m) ×
          BitString (paramWu spec.q spec.m) =>
        if decide (∃ q ∈ spool spec (spec.Q i r),
            toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf (spec.Q i r))) p.1)
              (embedIdx spec.q spec.m q.1 q.2) =
            takeBits (ellNat_le_Wu spec piCoins j (spec.tagOf (spec.Q i r))) p.2) = true
          then (1 : ℝ) else 0) fun _ _ => by
        simp only [aBarCoord, ha, hO, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, true_and],
      takeBits_toeplitz_spool_prob spec L (ellNat_seed_le_WH _ _ _ _)
        (ellNat_le_Wu _ _ _ _) (spec.Q i r) (· = true)]
    refine (toeplitzMul_preimage_support_le (L := L) (M := paramMtot spec.q spec.m)
      (zSpool spec (spec.Q i r)) _ (fun _ => by split_ifs <;> norm_num)
      (fun a u hu => ite_eq_right fun h' =>
        absurd (by simpa [Finset.mem_image] using decide_eq_true_eq.mp h') hu)).trans ?_
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right _ hlight.le).trans_eq
      (by rw [← pow_add, Nat.sub_add_cancel hB])
  · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right fun ⟨hO, haBar⟩ => by
      by_cases ha : isActive spec piCoins j (spec.Q i r) = true
      · exact h ⟨ha, hO⟩
      · have hnon := O.nonActive_eq _ (mem_queryRange_Q spec i r) (Bool.eq_false_iff.mpr ha)
        simp only [aBarCoord, ha, Bool.false_eq_true, ↓reduceDIte] at haBar
        exact absurd (hnon.trans haBar) (by simp [hO]),
      zero_div]
    positivity

private lemma monotoneLinear_aBar_diff_le (spec : InstanceSpec) (piCoins)
    (j : Fin (paramR spec.q)) (O : GoodOracleAt spec piCoins j)
    (ac : ATrialCoins spec.q spec.m) :
    (monotoneLinear spec.q (spec.F ac.rand) (aBar spec piCoins j O.oracle ac) : ℝ) -
      (monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) : ℝ) ≤
    2 * ∑ i : Fin spec.q,
      if O.oracle (spec.Q i ac.rand) = false ∧ aBar spec piCoins j O.oracle ac i = true then
        (1 : ℝ) else 0 := by
  have hle := oracle_le_aBar spec piCoins j O ac
  have hreal := (Nat.cast_le (α := ℝ)).mpr (show monotoneLinear spec.q (spec.F ac.rand)
      (aBar spec piCoins j O.oracle ac) ≤
      monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) +
      2 * #{i : Fin spec.q | O.oracle (spec.Q i ac.rand) = false ∧
        aBar spec piCoins j O.oracle ac i = true} by
    have := monotoneLinear_sub_le_of_le (spec.F ac.rand) hle
    have := monotoneLinear_mono (spec.F ac.rand) hle
    have : hammingDist (fun i => O.oracle (spec.Q i ac.rand)) (aBar spec piCoins j O.oracle ac) ≤
        #{i : Fin spec.q | O.oracle (spec.Q i ac.rand) = false ∧
          aBar spec piCoins j O.oracle ac i = true} :=
      Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        cases hO : O.oracle (spec.Q i ac.rand) <;> cases hA : aBar spec piCoins j O.oracle ac i <;>
          simp_all [hle i]
    omega)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hreal
  linarith

private lemma expect_aBar_lt {spec : InstanceSpec} (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) :
    (∑ ac : ATrialCoins spec.q spec.m,
        (monotoneLinear spec.q (spec.F ac.rand) (aBar spec piCoins j O.oracle ac) : ℝ)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) <
      muACond spec O.oracle + 1 / 1000 := by
  have hs := aTrial_avg_monotoneLinear_diff_le spec (aBar spec piCoins j O.oracle)
    (fun ac i => O.oracle (spec.Q i ac.rand)) (fun ac i =>
      if O.oracle (spec.Q i ac.rand) = false ∧ aBar spec piCoins j O.oracle ac i = true then
        1 else 0) (monotoneLinear_aBar_diff_le spec piCoins j O)
  rw [sum_aTrial_rand_div spec (fun r =>
    (monotoneLinear spec.q (spec.F r) (fun i => O.oracle (spec.Q i r)) : ℝ)), ← muACond] at hs
  have hcoord : ∑ i : Fin spec.q, (∑ ac : ATrialCoins spec.q spec.m,
      if O.oracle (spec.Q i ac.rand) = false ∧ aBar spec piCoins j O.oracle ac i = true then
        (1 : ℝ) else 0) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) ≤
      (spec.q : ℝ) * (2 : ℝ)⁻¹ ^ paramB spec.q :=
    (Finset.sum_le_sum (g := fun _ => (2 : ℝ)⁻¹ ^ paramB spec.q) fun i _ =>
      (expect_aTrial_single_coord_le spec i (fun r H u =>
        if O.oracle (spec.Q i r) = false ∧ aBarCoord spec piCoins j O.oracle i r H u = true then
          1 else 0) (fun _ => (2 : ℝ)⁻¹ ^ paramB spec.q)
        (expect_aBar_hit_row spec piCoins j O i)).trans_eq (by
          simp [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ spec.m ≠ 0)])).trans_eq (by simp)
  linarith [q_mul_two_pow_inv_paramB_le spec.q, (by norm_num : 2 * ((2 : ℝ)⁻¹ ^ 24) < 1 / 1000)]

lemma dens_filter_badA_sound_le {spec : InstanceSpec} (piCoins)
    (j : Fin (paramR spec.q)) (O : GoodOracleAt spec piCoins j)
    [DecidablePred fun aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m =>
      muACond spec O.oracle + 50 / 1000 ≤ batchABarAvg spec piCoins j O.oracle aTrials] :
    (Finset.dens {aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m |
      muACond spec O.oracle + 50 / 1000 ≤ batchABarAvg spec piCoins j O.oracle aTrials} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ 24 :=
  dens_paramNA_avg_ge_two_pow_inv spec
    (fun ac => (monotoneLinear spec.q (spec.F ac.rand) (aBar spec piCoins j O.oracle ac) : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun ac => by exact_mod_cast monotoneLinear_le_add_one spec.q (spec.F ac.rand) _)
    (by norm_num : (0 : ℝ) ≤ 49 / 1000) (fun _ h => h)
    (by linarith [expect_aBar_lt piCoins j O])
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
  let j := modIdx (paramR_pos spec.hq) c.jCoin
  let ys := spec.Q (modIdx spec.hq (c.bTrials b).idx) (c.bTrials b).rand
  by_cases ha : isActive spec c.piTrials j ys = true
  · by_cases hbad : O.oracle ys = false ∨ inMidBand spec (piHatNum spec c.piTrials) j ys = true ∨
        isBadLight spec (piHatNum spec c.piTrials) j O.oracle ys = true
    · rw [decide_eq_true hbad, Bool.toNat_true]
      exact Nat.le_add_right_of_le (Bool.toNat_le _)
    · simp only [not_or, inMidBand, isBadLight, isActive, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_false] at ha hbad
      rcases hbad with ⟨hO, hmid, hbl⟩
      have hheavy : 2 ^ (ellNat spec c.piTrials j (spec.tagOf ys) + paramB spec.q) ≤
          #(spool spec ys) := not_lt.mp fun hlt =>
        hmid ⟨⟨ha, not_lt.mp fun h => hbl ⟨⟨ha, h⟩, hO⟩⟩, hlt⟩
      simp [isActive, ha, hheavy, j, ys]
  · have hnon := O.nonActive_eq ys (mem_queryRange_Q spec _ _) (Bool.eq_false_iff.mpr ha)
    cases hsm : spec.smallAns ys <;> simp [ha, hnon.trans hsm, j, ys]

private lemma expect_uB_lt {spec : InstanceSpec} (piCoins)
    {j : Fin (paramR spec.q)} (hmid : GoodMid spec (piHatNum spec piCoins) j)
    (O : GoodOracleAt spec piCoins j) :
    (spec.q : ℝ) * ((∑ bc : BTrialCoins spec.q spec.m spec.P,
        ((uB spec piCoins j O.oracle bc).toNat : ℝ)) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ)) <
      (spec.q : ℝ) * muBCond spec O.oracle + 6 / 1000 := by
  classical
  have hcoord : (∑ p : Fin spec.q × BitString spec.m,
      ((uBCoord spec piCoins j O.oracle p.1 p.2).toNat : ℝ)) /
      ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) ≤
      muBCond spec O.oracle + pMid spec (piHatNum spec piCoins) j +
        pBL spec (piHatNum spec piCoins) j O.oracle := by
    simp only [muBCond, pMid, pBL, ← add_div, ← Finset.sum_boole, ← Finset.sum_add_distrib]
    gcongr with p
    dsimp only [uBCoord]
    cases O.oracle (spec.Q p.1 p.2) <;>
      cases inMidBand spec (piHatNum spec piCoins) j (spec.Q p.1 p.2) <;>
      cases isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q p.1 p.2) <;> norm_num
  have hmul_q := mul_le_mul_of_nonneg_left
    (avg_bTrial_coord_le spec (fun i r => ((uBCoord spec piCoins j O.oracle i r).toNat : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hcoord)
    (Nat.cast_nonneg spec.q)
  have hq1 : (1 : ℝ) ≤ spec.q := by exact_mod_cast spec.hq
  have hpMid0 : 0 ≤ pMid spec (piHatNum spec piCoins) j :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hpBL0 : 0 ≤ pBL spec (piHatNum spec piCoins) j O.oracle :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hMid : (spec.q : ℝ) * pMid spec (piHatNum spec piCoins) j ≤ 1 / 200 := hmid
  have hprod : ((spec.q : ℝ) * ((spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P)) *
      (muBCond spec O.oracle + pMid spec (piHatNum spec piCoins) j +
        pBL spec (piHatNum spec piCoins) j O.oracle) ≤ 3 * (2 : ℝ)⁻¹ ^ 40 := by
    nlinarith [q_sq_div_two_pow_Ki_le spec.q spec.P,
      q_mul_pBL_lt piCoins j O.oracle O.counting_lt, muBCond_le_one spec O.oracle,
      muBCond_nonneg spec O.oracle]
  dsimp only [uB]
  nlinarith [q_mul_pBL_lt piCoins j O.oracle O.counting_lt,
    (by norm_num : 1 / 200 + 1 / 10 ^ 14 + 3 * (2 : ℝ)⁻¹ ^ 40 < (6 / 1000 : ℝ))]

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
