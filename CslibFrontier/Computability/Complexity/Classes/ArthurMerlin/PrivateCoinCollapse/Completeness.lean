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
import CslibFrontier.Tactic.LinarithCast

/-!
# Completeness of the 2-message private-coin decoupled interactive protocol

Proves uniform completeness `completeness_acceptCount_ge` for
`Cslib.Complexity.PrivateCoinCollapse.InstanceSpec`: whenever every good `(piCoins, jCoin)` admits
a `GoodOracleAt` witness whose `BPP_∥` acceptance probability is at least `2 / 3`, the honest
prover convinces the verifier on at least `2 / 3` of all coins.

All definitions and theorems in this module are original formalizations.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Batch-A and Batch-B honest-prover expectations -/

private noncomputable def batchAAvg (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) : ℝ :=
  (∑ a : Fin (paramNA spec.q),
    (monotoneLinear spec.q (spec.F (aTrials a).rand) (aHonest spec piCoins j (aTrials a)) : ℝ)) /
    (paramNA spec.q : ℝ)

private noncomputable def batchBAvg (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q))
    (bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ :=
  (spec.q : ℝ) * ((∑ b : Fin (paramNB spec.q),
    ((zHonest spec piCoins j (bTrials b)).toNat : ℝ)) / (paramNB spec.q : ℝ))

/-! ### Batch A completeness bounds -/

private lemma aHonest_imp_oracle (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) (ac : ATrialCoins spec.q spec.m) (i : Fin spec.q) :
    aHonest spec piCoins j ac i = true → O.oracle (spec.Q i ac.rand) = true := by
  classical
  dsimp only [aHonest, aHonestCoord]
  split_ifs with ha
  · intro h
    exact O.heavy_eq_true _ (mem_queryRange_Q spec i ac.rand) ha
      ((Nat.pow_le_pow_right Nat.two_pos (by omega)).trans (decide_eq_true_eq.mp h).1)
  · exact fun hsm => (O.nonActive_eq _ (mem_queryRange_Q spec i ac.rand)
      (Bool.eq_false_iff.mpr ha)).trans hsm

private lemma aHonest_miss_heavy_le_aux (spec : InstanceSpec) (L : ℕ)
    (hL₁ : L + paramMtot spec.q spec.m - 1 ≤ paramWH spec.q spec.m)
    (hL₂ : L ≤ paramWu spec.q spec.m) (ys : List Bool × ℕ)
    (hheavy : 2 ^ (L + paramB spec.q) ≤ #(spool spec ys)) :
    (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        if ¬ ∃ q ∈ spool spec ys,
            toeplitzMul (takeBits hL₁ p.1) (embedIdx spec.q spec.m q.1 q.2) =
            takeBits hL₂ p.2 then (1 : ℝ) else 0) /
        ((2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m) <
      (2 : ℝ)⁻¹ ^ (paramB spec.q) := by
  classical
  have hprob := takeBits_toeplitz_spool_prob spec L hL₁ hL₂ ys (fun b => b = false)
  simp only [decide_eq_false_iff_not] at hprob
  rw [hprob]
  have hS : 2 ^ (L + paramB spec.q) ≤ #(zSpool spec ys) := by simpa [card_zSpool] using hheavy
  have hcov := toeplitzMul_coverage_gt (L := L) (M := paramMtot spec.q spec.m)
    (Finset.card_pos.mp (Nat.one_le_two_pow.trans hS))
  have hcompl := dens_compl_eq_one_sub
    (fun q : BitString (L + paramMtot spec.q spec.m - 1) × BitString L =>
      ∃ w ∈ zSpool spec ys, toeplitzMul q.1 w = q.2)
  conv_rhs at hcompl =>
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
  simp only [Finset.card_filter, Fintype.card_prod, BitString.card, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcompl
  have hle_B : (2 : ℝ) ^ L / (#(zSpool spec ys) : ℝ) ≤ (2 : ℝ)⁻¹ ^ paramB spec.q := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.one_le_two_pow.trans hS)), inv_pow, mul_comm,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
    exact_mod_cast hS
  linarith

private lemma expect_aHonest_miss_row (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) (i : Fin spec.q) (r : BitString spec.m) :
    (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        if aHonestCoord spec piCoins j i r p.1 p.2 = false ∧ O.oracle (spec.Q i r) = true then
          (1 : ℝ) else 0) /
        ((2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m) ≤
      (2 : ℝ)⁻¹ ^ paramB spec.q +
        if inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
            isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true then
          (1 : ℝ) else 0 := by
  classical
  let ys := spec.Q i r
  let L := ellNat spec piCoins j (spec.tagOf ys)
  by_cases hmid : inMidBand spec (piHatNum spec piCoins) j ys = true ∨
      isBadLight spec (piHatNum spec piCoins) j O.oracle ys = true
  · simp only [ys, hmid, ↓reduceIte]
    have hdiv1 : (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        if aHonestCoord spec piCoins j i r p.1 p.2 = false ∧ O.oracle ys = true then
          (1 : ℝ) else 0) /
        ((2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m) ≤ 1 :=
      (div_le_one (by positivity)).mpr
        ((Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun _ _ => by split_ifs <;> norm_num).trans_eq
          (by simp))
    linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ paramB spec.q by positivity]
  · simp only [ys, hmid, ↓reduceIte, add_zero]
    by_cases hact : isActive spec piCoins j ys = true ∧ O.oracle ys = true
    · obtain ⟨ha, hO⟩ := hact
      have hheavy : 2 ^ (L + paramB spec.q) ≤ #(spool spec ys) := by
        by_contra hlt
        rw [not_le] at hlt
        apply hmid
        by_cases hlow : 2 ^ (L - paramB spec.q) ≤ #(spool spec ys)
        · refine Or.inl ?_
          simp only [inMidBand, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨ha, hlow⟩, hlt⟩
        · refine Or.inr ?_
          simp only [isBadLight, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨ha, not_le.mp hlow⟩, hO⟩
      have hpt : (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
          if aHonestCoord spec piCoins j i r p.1 p.2 = false ∧ O.oracle ys = true then
            (1 : ℝ) else 0) =
          ∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
            if ¬ ∃ q ∈ spool spec ys,
                toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) p.1)
                  (embedIdx spec.q spec.m q.1 q.2) =
                takeBits (ellNat_le_Wu spec piCoins j (spec.tagOf ys)) p.2 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun p _ => by
          dsimp only [L, ys] at hheavy
          simp only [aHonestCoord, ys, ha, ↓reduceDIte, decide_eq_false_iff_not, hO, and_true,
            hheavy, true_and]
      rw [hpt]
      exact (aHonest_miss_heavy_le_aux spec L (ellNat_seed_le_WH _ _ _ _) (ellNat_le_Wu _ _ _ _)
        ys hheavy).le
    · have hzero : ∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
          (if aHonestCoord spec piCoins j i r p.1 p.2 = false ∧ O.oracle ys = true then
            (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => ite_eq_right_iff.mpr fun ⟨hf, hO⟩ => by
          have ha : isActive spec piCoins j ys = false :=
            Bool.eq_false_iff.mpr fun h => hact ⟨h, hO⟩
          have hsm := (O.nonActive_eq _ (mem_queryRange_Q spec i r) ha).symm.trans hO
          simp [aHonestCoord, ys, ha, hsm] at hf
      rw [hzero, zero_div]
      positivity

private lemma expect_aHonest_miss_coord (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) (i : Fin spec.q) :
    (∑ ac : ATrialCoins spec.q spec.m,
        if aHonest spec piCoins j ac i = false ∧ O.oracle (spec.Q i ac.rand) = true then
          (1 : ℝ) else 0) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ paramB spec.q +
        (#{r : BitString spec.m | inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true} : ℝ) /
          (2 : ℝ) ^ spec.m := by
  classical
  refine (expect_aTrial_single_coord_le spec i
    (fun r H u =>
      if aHonestCoord spec piCoins j i r H u = false ∧ O.oracle (spec.Q i r) = true then 1 else 0)
    (fun r => (2 : ℝ)⁻¹ ^ paramB spec.q +
      if inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true then 1 else 0)
    (expect_aHonest_miss_row spec piCoins j O i)).trans_eq ?_
  have h2m : (2 : ℝ) ^ spec.m ≠ 0 := by positivity
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, BitString.card,
    nsmul_eq_mul, add_div, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2m,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma sum_mid_or_badLight_le (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) :
    ∑ i : Fin spec.q, (#{r : BitString spec.m |
        inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true} : ℝ) /
        (2 : ℝ) ^ spec.m ≤
      (spec.q : ℝ) * pMid spec (piHatNum spec piCoins) j +
        (spec.q : ℝ) * pBL spec (piHatNum spec piCoins) j O.oracle := by
  classical
  have hdiv := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun r _ => (by
        by_cases h1 : inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true <;>
          by_cases h2 : isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true <;>
          simp [h1, h2] :
        (if inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
            isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true then
          (1 : ℝ) else 0) ≤
        (if inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true then 1 else 0) +
        (if isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true then 1 else 0)))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ spec.m)
  have hq0 : (spec.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spec.hq.ne'
  simp only [pMid, pBL, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Fintype.sum_prod_type, ← Finset.sum_div, Finset.sum_add_distrib, add_div] at hdiv ⊢
  refine hdiv.trans_eq ?_
  field_simp

private lemma monotoneLinear_miss_diff_le (spec : InstanceSpec) (piCoins)
    (j : Fin (paramR spec.q)) (O : GoodOracleAt spec piCoins j)
    (ac : ATrialCoins spec.q spec.m) :
    (monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) : ℝ) -
      (monotoneLinear spec.q (spec.F ac.rand) (aHonest spec piCoins j ac) : ℝ) ≤
    2 * ∑ i : Fin spec.q,
      if aHonest spec piCoins j ac i = false ∧ O.oracle (spec.Q i ac.rand) = true then
        (1 : ℝ) else 0 := by
  have hle := aHonest_imp_oracle spec piCoins j O ac
  have hsub := monotoneLinear_sub_le_of_le (spec.F ac.rand) hle
  have hmono := monotoneLinear_mono (spec.F ac.rand) hle
  have hdist : hammingDist (aHonest spec piCoins j ac) (fun i => O.oracle (spec.Q i ac.rand)) ≤
      #{i : Fin spec.q | aHonest spec piCoins j ac i = false ∧
        O.oracle (spec.Q i ac.rand) = true} :=
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      cases ha : aHonest spec piCoins j ac i
      · exact ⟨rfl, Bool.eq_true_of_not_eq_false fun hf => by simp [ha, hf] at hi⟩
      · exact absurd (hle i ha) (by simpa [ha] using hi)
  have hnat : monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) ≤
      monotoneLinear spec.q (spec.F ac.rand) (aHonest spec piCoins j ac) +
      2 * #{i : Fin spec.q | aHonest spec piCoins j ac i = false ∧
        O.oracle (spec.Q i ac.rand) = true} := by omega
  simp only [Finset.sum_boole]
  cast_linarith [hnat]

theorem expect_aHonest_gt {spec : InstanceSpec} {piCoins}
    {j : Fin (paramR spec.q)} (hmid : GoodMid spec (piHatNum spec piCoins) j)
    (O : GoodOracleAt spec piCoins j) :
    muACond spec O.oracle - 11 / 1000 <
      (∑ ac : ATrialCoins spec.q spec.m,
        (monotoneLinear spec.q (spec.F ac.rand) (aHonest spec piCoins j ac) : ℝ)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) := by
  rw [muACond, ← sum_aTrial_rand_div spec]
  have hs := aTrial_avg_monotoneLinear_diff_le spec (fun ac i => O.oracle (spec.Q i ac.rand))
    (aHonest spec piCoins j) (fun ac i =>
      if aHonest spec piCoins j ac i = false ∧ O.oracle (spec.Q i ac.rand) = true then 1 else 0)
    (monotoneLinear_miss_diff_le spec piCoins j O)
  have hcoord := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    expect_aHonest_miss_coord spec piCoins j O i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcoord
  have hMid : (spec.q : ℝ) * pMid spec (piHatNum spec piCoins) j ≤ 1 / 200 := hmid
  have h24 : ((2 : ℝ)⁻¹ ^ 24) < 1 / 10 ^ 6 := by norm_num
  linarith [sum_mid_or_badLight_le spec piCoins j O, q_mul_two_pow_inv_paramB_le spec.q,
    q_mul_pBL_lt piCoins j O.oracle O.counting_lt]

private lemma dens_filter_badA_le {spec : InstanceSpec} {piCoins}
    {j : Fin (paramR spec.q)} (hmid : GoodMid spec (piHatNum spec piCoins) j)
    (O : GoodOracleAt spec piCoins j)
    [DecidablePred fun aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m =>
      batchAAvg spec piCoins j aTrials ≤ muACond spec O.oracle - 50 / 1000] :
    (Finset.dens {aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m |
      batchAAvg spec piCoins j aTrials ≤ muACond spec O.oracle - 50 / 1000} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ 15 :=
  dens_paramNA_avg_le_two_pow_inv spec
    (fun ac => (monotoneLinear spec.q (spec.F ac.rand) (aHonest spec piCoins j ac) : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun ac => by
      exact_mod_cast monotoneLinear_le_add_one spec.q (spec.F ac.rand) (aHonest spec piCoins j ac))
    (by norm_num : (0 : ℝ) ≤ 39 / 1000) (fun _ h => h)
    (by linarith [expect_aHonest_gt hmid O])
    (by norm_num : ((15 : ℕ) : ℝ) ≤ 2 * 5000 * (39 / 1000 : ℝ) ^ 2)

/-! ### Batch B completeness bounds -/

private lemma zHonest_collision_prob_lt_aux (spec : InstanceSpec) (L : ℕ)
    (hL : L + paramMtot spec.q spec.m - 1 ≤ paramWH spec.q spec.m)
    (i : Fin spec.q) (r : BitString spec.m)
    (hlt : #(spool spec (spec.Q i r)) < 2 ^ (L - paramB spec.q)) :
    (∑ s : BitString (paramWH spec.q spec.m),
      if ∃ p ∈ (spool spec (spec.Q i r)).erase (i, r),
          toeplitzMul (takeBits hL s) (embedIdx spec.q spec.m p.1 p.2) =
          toeplitzMul (takeBits hL s) (embedIdx spec.q spec.m i r) then (1 : ℝ) else 0) /
        (2 : ℝ) ^ paramWH spec.q spec.m <
      (2 : ℝ)⁻¹ ^ paramB spec.q := by
  classical
  let E := (spool spec (spec.Q i r)).erase (i, r)
  let eqP (H : BitString (L + paramMtot spec.q spec.m - 1)) (p : Fin spec.q × BitString spec.m) :
      Prop :=
    toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) =
      toeplitzMul H (embedIdx spec.q spec.m i r)
  rw [sum_takeBits_div_two_pow hL (fun H => if ∃ p ∈ E, eqP H p then (1 : ℝ) else 0)]
  have hpair (p : Fin spec.q × BitString spec.m) (hp : p ∈ E) :
      (∑ H : BitString (L + paramMtot spec.q spec.m - 1), if eqP H p then (1 : ℝ) else 0) /
          (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1) = (2 : ℝ)⁻¹ ^ L := by
    have hdens := congrArg (NNRat.cast (K := ℝ)) (dens_filter_toeplitzMul_eq (L := L)
      fun h => (Finset.mem_erase.mp hp).1 (embedIdx_injective spec.q spec.m h))
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_ofNat, ← inv_pow, Finset.card_filter] at hdens
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, BitString.card,
      Nat.cast_pow, Nat.cast_ofNat] using hdens
  have hunion : (∑ H : BitString (L + paramMtot spec.q spec.m - 1),
      if ∃ p ∈ E, eqP H p then (1 : ℝ) else 0) ≤
      ∑ p ∈ E, ∑ H : BitString (L + paramMtot spec.q spec.m - 1),
        if eqP H p then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun H _ => ?_
    split_ifs with hex
    · obtain ⟨p, hp, hpeq⟩ := hex
      exact le_trans (le_of_eq (ite_eq_left hpeq).symm)
        (Finset.single_le_sum (f := fun q => if eqP H q then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hp)
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hB : paramB spec.q ≤ L := by
    by_contra hltB
    have := Finset.card_pos.mpr ⟨(i, r), query_mem_spool spec i r⟩
    rw [Nat.sub_eq_zero_of_le (by omega), pow_zero] at hlt
    omega
  calc (∑ H, _) / (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1)
      ≤ ∑ p ∈ E, (∑ H, _) / (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right hunion (by positivity)
    _ = (E.card : ℝ) * (2 : ℝ)⁻¹ ^ L := by
        rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
    _ < (2 : ℝ) ^ (L - paramB spec.q) * (2 : ℝ)⁻¹ ^ L := by
        gcongr
        exact_mod_cast lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _)) hlt
    _ = (2 : ℝ)⁻¹ ^ paramB spec.q := by
        rw [inv_pow, inv_pow, show L = (L - paramB spec.q) + paramB spec.q from
          (Nat.sub_add_cancel hB).symm, pow_add, Nat.sub_add_cancel hB]
        field_simp

private lemma expect_zHonest_row (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) (i : Fin spec.q) (r : BitString spec.m) :
    (if O.oracle (spec.Q i r) = false then (1 : ℝ) else 0) - (2 : ℝ)⁻¹ ^ paramB spec.q ≤
      (∑ s : BitString (paramWH spec.q spec.m),
        if zHonestCoord spec piCoins j i r s = true then (1 : ℝ) else 0) /
        (2 : ℝ) ^ paramWH spec.q spec.m := by
  classical
  by_cases hO : O.oracle (spec.Q i r) = false
  · simp only [hO, ↓reduceIte]
    by_cases ha : isActive spec piCoins j (spec.Q i r) = true
    · have hlight := card_spool_lt_of_oracle_false O ha hO
      let H := fun s => takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf (spec.Q i r))) s
      let col (s : BitString (paramWH spec.q spec.m)) : Prop :=
        ∃ p ∈ (spool spec (spec.Q i r)).erase (i, r),
          toeplitzMul (H s) (embedIdx spec.q spec.m p.1 p.2) =
          toeplitzMul (H s) (embedIdx spec.q spec.m i r)
      have hcol : (∑ s : BitString (paramWH spec.q spec.m), if col s then (1 : ℝ) else 0) /
          (2 : ℝ) ^ paramWH spec.q spec.m < (2 : ℝ)⁻¹ ^ paramB spec.q :=
        zHonest_collision_prob_lt_aux spec _ (ellNat_seed_le_WH _ _ _ _) i r hlight
      have hWH : (0 : ℝ) < (2 : ℝ) ^ paramWH spec.q spec.m := by positivity
      have hsum_add : (2 : ℝ) ^ paramWH spec.q spec.m ≤
          (∑ s : BitString (paramWH spec.q spec.m),
            if zHonestCoord spec piCoins j i r s = true then (1 : ℝ) else 0) +
          ∑ s : BitString (paramWH spec.q spec.m), if col s then (1 : ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine (le_of_eq (by simp : (2 : ℝ) ^ paramWH spec.q spec.m =
          ∑ _s : BitString (paramWH spec.q spec.m), (1 : ℝ))).trans
            (Finset.sum_le_sum fun s _ => ?_)
        by_cases hex : col s
        · simp only [hex, ↓reduceIte]
          split_ifs <;> norm_num
        · have hz1 : zHonestCoord spec piCoins j i r s = true := by
            dsimp only [zHonestCoord]
            simp only [ha, ↓reduceDIte]
            split_ifs with h'
            · have hc := Classical.choose_spec h'.2
              exact decide_eq_true (by_contra fun hne =>
                hex ⟨Classical.choose h'.2, Finset.mem_erase.mpr ⟨hne, hc.1⟩, hc.2⟩)
            · exact absurd ⟨hlight, (i, r), query_mem_spool spec i r, rfl⟩ h'
          simp only [hz1, ↓reduceIte, hex, add_zero, le_refl]
      rw [le_div_iff₀ hWH]
      linarith [(div_lt_iff₀ hWH).1 hcol]
    · have hsm : spec.smallAns (spec.Q i r) = false :=
        (O.nonActive_eq (spec.Q i r) (mem_queryRange_Q spec i r)
          (Bool.eq_false_iff.mpr ha)).symm.trans hO
      simp only [zHonestCoord, ha, Bool.false_eq_true, ↓reduceDIte, hsm, Bool.not_false, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, mul_one, Nat.cast_pow,
        Nat.cast_ofNat, div_self (by positivity : (2 : ℝ) ^ paramWH spec.q spec.m ≠ 0)]
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ paramB spec.q by positivity]
  · split_ifs
    have h1 : (0 : ℝ) ≤ (∑ s : BitString (paramWH spec.q spec.m),
        if zHonestCoord spec piCoins j i r s = true then (1 : ℝ) else 0) /
        (2 : ℝ) ^ paramWH spec.q spec.m :=
      div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ paramB spec.q by positivity]

theorem expect_zHonest_gt {spec : InstanceSpec} (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) :
    (spec.q : ℝ) * muBCond spec O.oracle - 1 / 1000 <
      (spec.q : ℝ) * ((∑ bc : BTrialCoins spec.q spec.m spec.P,
        ((zHonest spec piCoins j bc).toNat : ℝ)) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ)) := by
  classical
  have havg := avg_bTrial_coord_ge_sub spec
    (fun i r s => if zHonestCoord spec piCoins j i r s = true then (1 : ℝ) else 0)
    (fun i r => if O.oracle (spec.Q i r) = false then (1 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) ((2 : ℝ)⁻¹ ^ paramB spec.q)
    (fun i r => expect_zHonest_row spec piCoins j O i r)
  simp_rw [show ∀ bc, (if zHonestCoord spec piCoins j (modIdx spec.hq bc.idx) bc.rand bc.hashSeed =
      true then (1 : ℝ) else 0) = ((zHonest spec piCoins j bc).toNat : ℝ) from fun bc => by
        dsimp only [zHonest]
        cases zHonestCoord spec piCoins j (modIdx spec.hq bc.idx) bc.rand bc.hashSeed <;> simp]
    at havg
  change (1 - (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * muBCond spec O.oracle -
      (2 : ℝ)⁻¹ ^ paramB spec.q ≤ _ at havg
  have : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have : (2 : ℝ)⁻¹ ^ 40 + (2 : ℝ)⁻¹ ^ 24 < 1 / 1000 := by norm_num
  nlinarith [q_sq_div_two_pow_Ki_le spec.q spec.P, q_mul_two_pow_inv_paramB_le spec.q,
    muBCond_nonneg spec O.oracle, muBCond_le_one spec O.oracle]

private lemma dens_filter_badB_le {spec : InstanceSpec} (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j)
    [DecidablePred fun bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P =>
      batchBAvg spec piCoins j bTrials ≤ (spec.q : ℝ) * muBCond spec O.oracle - 50 / 1000] :
    (Finset.dens {bTrials : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P |
      batchBAvg spec piCoins j bTrials ≤ (spec.q : ℝ) * muBCond spec O.oracle - 50 / 1000} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ 24 :=
  dens_paramNB_q_avg_le_two_pow_inv spec (fun bc => ((zHonest spec piCoins j bc).toNat : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun bc => by cases zHonest spec piCoins j bc <;> norm_num)
    (by norm_num : (0 : ℝ) ≤ 49 / 1000) (by norm_num)
    (fun _ h => h) (expect_zHonest_gt piCoins j O).le
    (by norm_num : ((24 : ℕ) : ℝ) ≤ 2 * 5000 * (49 / 1000 : ℝ) ^ 2)

/-! ### Main completeness theorem -/

private noncomputable def honestAccepts (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P) :
    Bool :=
  verifierAccepts spec c (honestProver spec (msg1OfCoins spec c))

private lemma completeness_good_fiber_ge (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (hmid : GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) jCoin))
    (O : GoodOracleAt spec piCoins (modIdx (paramR_pos spec.hq) jCoin))
    (hgap_raw : (2 / 3 : ℝ) ≤ ((∑ r : BitString spec.m,
      (spec.F r (fun i => O.oracle (spec.Q i r))).toNat : ℕ) : ℝ) / (2 : ℝ) ^ spec.m)
    [DecidablePred fun p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) =>
      honestAccepts spec ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true] :
    (999 / 1000 : ℝ) ≤ (Finset.dens {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
      honestAccepts spec ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true} : ℝ) := by
  classical
  let j := modIdx (paramR_pos spec.hq) jCoin
  let ΩA := Fin (paramNA spec.q) → ATrialCoins spec.q spec.m
  let ΩB := Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P
  have hgap : (2 / 3 : ℝ) ≤ muACond spec O.oracle +
      (spec.q : ℝ) * muBCond spec O.oracle - (spec.q : ℝ) :=
    (muACond_add_q_mul_muBCond_eq spec O.oracle).symm ▸ hgap_raw
  have hind := dens_prod_ge_of_indep
    (P₁ := fun aT : ΩA => ¬ (batchAAvg spec piCoins j aT ≤ muACond spec O.oracle - 50 / 1000))
    (P₂ := fun bT : ΩB => ¬ (batchBAvg spec piCoins j bT ≤
      (spec.q : ℝ) * muBCond spec O.oracle - 50 / 1000))
    (by simpa [not_not] using dens_filter_badA_le hmid O)
    (by simpa [not_not] using dens_filter_badB_le piCoins j O)
  refine (by norm_num : (999 / 1000 : ℝ) ≤ 1 - (((2 : ℝ) ^ 15)⁻¹ + ((2 : ℝ) ^ 24)⁻¹)).trans
    (hind.trans ?_)
  convert ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((PMF.uniformOfFintype (ΩA × ΩB)).toOuterMeasure.mono
        (s₁ := {p₂ : ΩA × ΩB |
          ¬ (batchAAvg spec piCoins j p₂.1 ≤ muACond spec O.oracle - 50 / 1000) ∧
          ¬ (batchBAvg spec piCoins j p₂.2 ≤ (spec.q : ℝ) * muBCond spec O.oracle - 50 / 1000)})
        (s₂ := {p₂ : ΩA × ΩB | honestAccepts spec ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true})
        fun ⟨aT, bT⟩ ⟨ha, hb⟩ => by
          let c' : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aT, bT⟩
          have hA_eq : (muANum spec c' (honestProver spec (msg1OfCoins spec c')) : ℝ) /
              (paramNA spec.q : ℝ) = batchAAvg spec piCoins j aT := by
            dsimp only [muANum, batchAAvg]
            simp_rw [show ∀ a, tildeA spec c' (honestProver spec (msg1OfCoins spec c')) a =
              aHonest spec piCoins j (aT a) from fun a => funext (tildeA_honestProver_eq spec c' a)]
            push_cast
            rfl
          have hB_eq : (spec.q : ℝ) *
              ((muBNum spec c' (honestProver spec (msg1OfCoins spec c')) : ℝ) /
              (paramNB spec.q : ℝ)) = batchBAvg spec piCoins j bT := by
            dsimp only [muBNum, batchBAvg]
            simp_rw [zB_honestProver_eq spec c']
            push_cast
            rfl
          refine verifierAccepts_of_real_bounds spec c' (honestProver spec (msg1OfCoins spec c'))
            ?_ ?_ hgap
          · rw [hA_eq]
            exact lt_of_not_ge ha
          · rw [hB_eq]
            exact lt_of_not_ge hb)
      using 1 <;>
    exact dens_eq_toOuterMeasure_uniformOfFintype _

/-- **Uniform completeness**: if every good `(piCoins, j)` admits a valid oracle witness with
`BPP_∥` acceptance probability `≥ 2 / 3`, then the honest prover convinces the verifier on at
least `2 / 3` of all coins. -/
theorem completeness_acceptCount_ge (spec : InstanceSpec)
    (hwit : ∀ piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P,
      ∀ jCoin : BitString (paramKj spec.q),
        let j := modIdx (paramR_pos spec.hq) jCoin
        GoodPi spec piCoins → GoodMid spec (piHatNum spec piCoins) j →
          ∃ O : GoodOracleAt spec piCoins j,
            (2 / 3 : ℝ) ≤ ((∑ r : BitString spec.m,
              (spec.F r (fun i => O.oracle (spec.Q i r))).toNat : ℕ) : ℝ) /
              (2 : ℝ) ^ spec.m) :
    2 * Fintype.card (Coins spec.q spec.m spec.P) ≤
      3 * #{c : Coins spec.q spec.m spec.P |
        verifierAccepts spec c (honestProver spec (msg1OfCoins spec c)) = true} := by
  refine coins_two_thirds_of_good_fiber spec
    (fun p₁ p₂ => honestAccepts spec ⟨p₁.1, p₁.2, p₂.1, p₂.2⟩ = true)
    (fun c => verifierAccepts spec c (honestProver spec (msg1OfCoins spec c)))
    (fun _ _ h => h) fun piCoins jCoin hpi hmid => ?_
  obtain ⟨O, hgap_raw⟩ := hwit piCoins jCoin hpi hmid
  convert completeness_good_fiber_ge spec piCoins jCoin hmid O hgap_raw

end Cslib.Complexity.PrivateCoinCollapse
