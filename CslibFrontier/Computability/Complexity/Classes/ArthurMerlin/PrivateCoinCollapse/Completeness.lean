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
  by_cases ha : isActive spec piCoins j (spec.Q i ac.rand) = true
  · simp only [ha, ↓reduceDIte, decide_eq_true_eq]
    intro ⟨hle, _⟩
    have hsub : ellNat spec piCoins j (spec.tagOf (spec.Q i ac.rand)) - paramB spec.q ≤
        ellNat spec piCoins j (spec.tagOf (spec.Q i ac.rand)) + paramB spec.q := by omega
    exact O.heavy_eq_true _ (mem_queryRange_Q spec i ac.rand) ha
      ((Nat.pow_le_pow_right Nat.two_pos hsub).trans hle)
  · simp only [ha, Bool.false_eq_true, ↓reduceDIte]
    intro hsm
    exact (O.nonActive_eq _ (mem_queryRange_Q spec i ac.rand)
      (Bool.eq_false_iff.mpr ha)).trans hsm

private lemma toeplitz_miss_density_le {L M B : ℕ} (S : Finset (BitString M))
    (hheavy : 2 ^ (L + B) ≤ #S) :
    (∑ q : BitString (L + M - 1) × BitString L,
        if ¬ ∃ w ∈ S, toeplitzMul q.1 w = q.2 then (1 : ℝ) else 0) /
        ((2 : ℝ) ^ (L + M - 1) * (2 : ℝ) ^ L) <
      (2 : ℝ)⁻¹ ^ B := by
  classical
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]
    exact lt_of_lt_of_le Nat.one_pos (Nat.one_le_two_pow.trans hheavy)
  have hcov := toeplitzMul_coverage_gt (L := L) (M := M) hne
  have hcompl : (∑ q : BitString (L + M - 1) × BitString L,
      if ¬ ∃ w ∈ S, toeplitzMul q.1 w = q.2 then (1 : ℝ) else 0) /
      ((2 : ℝ) ^ (L + M - 1) * (2 : ℝ) ^ L) =
      1 - (Finset.dens {q : BitString (L + M - 1) × BitString L |
        ∃ w ∈ S, toeplitzMul q.1 w = q.2} : ℝ) := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (L + M - 1) × BitString L)))
      (p := fun q => ∃ w ∈ S, toeplitzMul q.1 w = q.2)
    have hcard : Fintype.card (BitString (L + M - 1) × BitString L) =
        2 ^ (L + M - 1) * 2 ^ L := by simp [Fintype.card_prod]
    have hcast : (#{q : BitString (L + M - 1) × BitString L |
        ∃ w ∈ S, toeplitzMul q.1 w = q.2} : ℝ) +
        (#{q : BitString (L + M - 1) × BitString L |
          ¬ ∃ w ∈ S, toeplitzMul q.1 w = q.2} : ℝ) =
        (2 : ℝ) ^ (L + M - 1) * (2 : ℝ) ^ L := by
      simpa [hcard] using congrArg (Nat.cast (R := ℝ)) hsum
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hcard]
    simp only [Finset.sum_boole, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hden : (2 : ℝ) ^ (L + M - 1) * (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp; linarith
  have hle_B : (2 : ℝ) ^ L / (#S : ℝ) ≤ (2 : ℝ)⁻¹ ^ B := by
    have hpow : (2 : ℝ) ^ (L + B) ≤ (#S : ℝ) := by exact_mod_cast hheavy
    have hpos : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) hpow
    calc (2 : ℝ) ^ L / (#S : ℝ)
        ≤ (2 : ℝ) ^ L / (2 : ℝ) ^ (L + B) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = (2 : ℝ)⁻¹ ^ B := by rw [inv_pow, pow_add]; field_simp
  linarith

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
  have hprob := takeBits_toeplitz_spool_prob spec L hL₁ hL₂ ys (fun b => b = false)
  simp only [decide_eq_false_iff_not] at hprob
  rw [hprob]
  exact toeplitz_miss_density_le (zSpool spec ys) (by simpa [card_zSpool] using hheavy)

private lemma heavy_of_not_mid_not_badLight {spec : InstanceSpec} {piCoins}
    {j : Fin (paramR spec.q)} {O : GoodOracleAt spec piCoins j} {ys : List Bool × ℕ}
    (ha : isActive spec piCoins j ys = true) (hO : O.oracle ys = true)
    (hnm : inMidBand spec (piHatNum spec piCoins) j ys ≠ true)
    (hnb : isBadLight spec (piHatNum spec piCoins) j O.oracle ys ≠ true) :
    2 ^ (ellNat spec piCoins j (spec.tagOf ys) + paramB spec.q) ≤ #(spool spec ys) := by
  by_contra hlt; rw [not_le] at hlt
  by_cases hlow : 2 ^ (ellNat spec piCoins j (spec.tagOf ys) - paramB spec.q) ≤ #(spool spec ys)
  · apply hnm
    simp only [inMidBand, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨ha, hlow⟩, hlt⟩
  · apply hnb
    rw [not_le] at hlow
    simp only [isBadLight, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨ha, hlow⟩, hO⟩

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
  by_cases ha : isActive spec piCoins j (spec.Q i r) = true
  · by_cases hmid : inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
        isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true
    · have hle1 : (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
          if aHonestCoord spec piCoins j i r p.1 p.2 = false ∧ O.oracle (spec.Q i r) = true then
            (1 : ℝ) else 0) ≤
          (2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m := by
        calc ∑ _p, _ ≤ ∑ _p : BitString (paramWH spec.q spec.m) ×
              BitString (paramWu spec.q spec.m), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = _ := by simp
      have hdiv1 := (div_le_one (by positivity : (0 : ℝ) <
          (2 : ℝ) ^ paramWH spec.q spec.m * (2 : ℝ) ^ paramWu spec.q spec.m)).mpr hle1
      have hposB : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ paramB spec.q := by positivity
      simp only [hmid, ↓reduceIte]; linarith
    · have hnot := not_or.mp hmid
      by_cases hO : O.oracle (spec.Q i r) = true
      · have hheavy := heavy_of_not_mid_not_badLight ha hO hnot.1 hnot.2
        have hpt : (∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
            if aHonestCoord spec piCoins j i r p.1 p.2 = false ∧ O.oracle (spec.Q i r) = true then
              (1 : ℝ) else 0) =
            ∑ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
              if ¬ ∃ q ∈ spool spec (spec.Q i r),
                  toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j
                    (spec.tagOf (spec.Q i r))) p.1) (embedIdx spec.q spec.m q.1 q.2) =
                  takeBits (ellNat_le_Wu spec piCoins j (spec.tagOf (spec.Q i r))) p.2 then
                (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hex : ∃ q ∈ spool spec (spec.Q i r),
              toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j
                (spec.tagOf (spec.Q i r))) p.1) (embedIdx spec.q spec.m q.1 q.2) =
              takeBits (ellNat_le_Wu spec piCoins j (spec.tagOf (spec.Q i r))) p.2
          · have htrue : aHonestCoord spec piCoins j i r p.1 p.2 = true := by
              dsimp only [aHonestCoord]
              simp only [ha, ↓reduceDIte, decide_eq_true_eq]
              exact ⟨hheavy, hex⟩
            simp only [htrue, Bool.true_eq_false, false_and, ↓reduceIte, hex, not_true_eq_false]
          · have hfalse : aHonestCoord spec piCoins j i r p.1 p.2 = false := by
              dsimp only [aHonestCoord]
              simp only [ha, ↓reduceDIte, decide_eq_false_iff_not]
              exact fun h => hex h.2
            simp only [hfalse, hO, and_self, ↓reduceIte, hex, not_false_eq_true]
        simp only [hpt, hmid, ↓reduceIte, add_zero]
        exact (aHonest_miss_heavy_le_aux spec (ellNat spec piCoins j (spec.tagOf (spec.Q i r)))
          (ellNat_seed_le_WH _ _ _ _) (ellNat_le_Wu _ _ _ _) (spec.Q i r) hheavy).le
      · have h0 : ∀ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
            ¬ (aHonestCoord spec piCoins j i r p.1 p.2 = false ∧
              O.oracle (spec.Q i r) = true) := fun _ h => hO h.2
        simp only [h0, ↓reduceIte, Finset.sum_const_zero, zero_div]; split_ifs; positivity
  · have hnon := O.nonActive_eq (spec.Q i r) (mem_queryRange_Q spec i r) (Bool.eq_false_iff.mpr ha)
    have h0 : ∀ p : BitString (paramWH spec.q spec.m) × BitString (paramWu spec.q spec.m),
        ¬ (aHonestCoord spec piCoins j i r p.1 p.2 = false ∧
          O.oracle (spec.Q i r) = true) := fun _ h => by
      have hc := h.1
      dsimp only [aHonestCoord] at hc
      simp only [ha, Bool.false_eq_true, ↓reduceDIte] at hc
      rw [hnon.symm.trans h.2] at hc; cases hc
    simp only [h0, ↓reduceIte, Finset.sum_const_zero, zero_div]
    split_ifs <;> positivity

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
  have hbound := expect_aTrial_single_coord_le spec i
    (fun r H u =>
      if aHonestCoord spec piCoins j i r H u = false ∧ O.oracle (spec.Q i r) = true then 1 else 0)
    (fun r => (2 : ℝ)⁻¹ ^ paramB spec.q +
      if inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true then 1 else 0)
    (expect_aHonest_miss_row spec piCoins j O i)
  have h2m : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, add_div, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ h2m.ne'] at hbound
  refine hbound.trans_eq ?_
  congr 2; simp [Finset.sum_boole]

private lemma sum_mid_or_badLight_le (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (O : GoodOracleAt spec piCoins j) :
    ∑ i : Fin spec.q, (#{r : BitString spec.m |
        inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true} : ℝ) /
        (2 : ℝ) ^ spec.m ≤
      (spec.q : ℝ) * pMid spec (piHatNum spec piCoins) j +
        (spec.q : ℝ) * pBL spec (piHatNum spec piCoins) j O.oracle := by
  classical
  have h2m : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  have hcard_le : ∑ i : Fin spec.q, #{r : BitString spec.m |
        inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true} ≤
      #{p : Fin spec.q × BitString spec.m |
        inMidBand spec (piHatNum spec piCoins) j (spec.Q p.1 p.2) = true} +
      #{p : Fin spec.q × BitString spec.m |
        isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q p.1 p.2) = true} := by
    have h1 : ∑ i : Fin spec.q, #{r : BitString spec.m |
        inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true} =
        #{p : Fin spec.q × BitString spec.m |
          inMidBand spec (piHatNum spec piCoins) j (spec.Q p.1 p.2) = true ∨
            isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q p.1 p.2) = true} := by
      rw [← Finset.card_sigma]
      refine Finset.card_equiv
        { toFun := fun i : (a : Fin spec.q) × BitString spec.m => (i.1, i.2)
          invFun := fun p : Fin spec.q × BitString spec.m => ⟨p.1, p.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl } fun i => by simp
    rw [h1]
    have hun : Finset.univ.filter (fun p : Fin spec.q × BitString spec.m =>
        inMidBand spec (piHatNum spec piCoins) j (spec.Q p.1 p.2) = true ∨
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q p.1 p.2) = true) =
        Finset.univ.filter (fun p : Fin spec.q × BitString spec.m =>
          inMidBand spec (piHatNum spec piCoins) j (spec.Q p.1 p.2) = true) ∪
        Finset.univ.filter (fun p : Fin spec.q × BitString spec.m =>
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q p.1 p.2) = true) := by
      ext p; simp [Finset.mem_union]
    rw [hun]; exact Finset.card_union_le _ _
  have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have hc : ((∑ i : Fin spec.q, #{r : BitString spec.m |
      inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
        isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true} : ℕ) : ℝ) ≤
      (#{p : Fin spec.q × BitString spec.m |
        inMidBand spec (piHatNum spec piCoins) j (spec.Q p.1 p.2) = true} : ℝ) +
      (#{p : Fin spec.q × BitString spec.m |
        isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q p.1 p.2) = true} : ℝ) := by
    exact_mod_cast hcard_le
  rw [← Finset.sum_div, div_le_iff₀ h2m]
  calc _ ≤ _ := by simpa only [Nat.cast_sum] using hc
    _ = ((spec.q : ℝ) * pMid spec (piHatNum spec piCoins) j +
          (spec.q : ℝ) * pBL spec (piHatNum spec piCoins) j O.oracle) * (2 : ℝ) ^ spec.m := by
        simp only [pMid, pBL]; field_simp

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
  have hdist : hammingDist (aHonest spec piCoins j ac) (fun i => O.oracle (spec.Q i ac.rand)) ≤
      #{i : Fin spec.q | aHonest spec piCoins j ac i = false ∧
        O.oracle (spec.Q i ac.rand) = true} := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    cases ha : aHonest spec piCoins j ac i
    · exact ⟨rfl, Bool.eq_true_of_not_eq_false (fun hf => by simp [ha, hf] at hi)⟩
    · exact absurd (hle i ha) (by simpa [ha] using hi)
  have hmono := monotoneLinear_mono (spec.F ac.rand) hle
  have hnat : monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) ≤
      monotoneLinear spec.q (spec.F ac.rand) (aHonest spec piCoins j ac) +
      2 * #{i : Fin spec.q | aHonest spec piCoins j ac i = false ∧
        O.oracle (spec.Q i ac.rand) = true} := by omega
  have hreal : ((monotoneLinear spec.q (spec.F ac.rand)
      (fun i => O.oracle (spec.Q i ac.rand)) : ℕ) : ℝ) ≤
      ((monotoneLinear spec.q (spec.F ac.rand) (aHonest spec piCoins j ac) : ℕ) : ℝ) +
      2 * (#{i : Fin spec.q | aHonest spec piCoins j ac i = false ∧
        O.oracle (spec.Q i ac.rand) = true} : ℕ) := by exact_mod_cast hnat
  simp only [Finset.card_filter, Nat.cast_sum] at hreal
  have hite : (∑ i : Fin spec.q, ((if aHonest spec piCoins j ac i = false ∧
      O.oracle (spec.Q i ac.rand) = true then 1 else 0 : ℕ) : ℝ)) =
      ∑ i : Fin spec.q, if aHonest spec piCoins j ac i = false ∧
        O.oracle (spec.Q i ac.rand) = true then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  linarith

theorem expect_aHonest_gt {spec : InstanceSpec} {piCoins}
    {j : Fin (paramR spec.q)} (hmid : GoodMid spec (piHatNum spec piCoins) j)
    (O : GoodOracleAt spec piCoins j) :
    muACond spec O.oracle - 11 / 1000 <
      (∑ ac : ATrialCoins spec.q spec.m,
        (monotoneLinear spec.q (spec.F ac.rand) (aHonest spec piCoins j ac) : ℝ)) /
        (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) := by
  have hmu_eq : muACond spec O.oracle = (∑ ac : ATrialCoins spec.q spec.m,
      (monotoneLinear spec.q (spec.F ac.rand) (fun i => O.oracle (spec.Q i ac.rand)) : ℝ)) /
      (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) := by
    rw [sum_aTrial_rand_div spec (fun r =>
      (monotoneLinear spec.q (spec.F r) (fun i => O.oracle (spec.Q i r)) : ℝ)), muACond]
  have hs := aTrial_avg_monotoneLinear_diff_le spec (fun ac i => O.oracle (spec.Q i ac.rand))
    (aHonest spec piCoins j) (fun ac i =>
      if aHonest spec piCoins j ac i = false ∧ O.oracle (spec.Q i ac.rand) = true then 1 else 0)
    (monotoneLinear_miss_diff_le spec piCoins j O)
  have hcoord : ∑ i : Fin spec.q, (∑ ac : ATrialCoins spec.q spec.m,
      if aHonest spec piCoins j ac i = false ∧ O.oracle (spec.Q i ac.rand) = true then
        (1 : ℝ) else 0) / (Fintype.card (ATrialCoins spec.q spec.m) : ℝ) ≤
      (spec.q : ℝ) * (2 : ℝ)⁻¹ ^ paramB spec.q + ∑ i : Fin spec.q,
        (#{r : BitString spec.m | inMidBand spec (piHatNum spec piCoins) j (spec.Q i r) = true ∨
          isBadLight spec (piHatNum spec piCoins) j O.oracle (spec.Q i r) = true} : ℝ) /
          (2 : ℝ) ^ spec.m := by
    calc ∑ i : Fin spec.q, _ ≤ ∑ _i : Fin spec.q, ((2 : ℝ)⁻¹ ^ paramB spec.q) + _ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => expect_aHonest_miss_coord spec piCoins j O i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmid_bl := sum_mid_or_badLight_le spec piCoins j O
  have hqB := q_mul_two_pow_inv_paramB_le spec.q
  have hBL := q_mul_pBL_lt piCoins j O.oracle O.counting_lt
  have hMid : (spec.q : ℝ) * pMid spec (piHatNum spec piCoins) j ≤ 1 / 200 := hmid
  have h24 : ((2 : ℝ)⁻¹ ^ 24) < 1 / 10 ^ 6 := by norm_num
  linarith

private lemma dens_filter_badA_le {spec : InstanceSpec} {piCoins}
    {j : Fin (paramR spec.q)} (hmid : GoodMid spec (piHatNum spec piCoins) j)
    (O : GoodOracleAt spec piCoins j)
    [DecidablePred fun aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m =>
      batchAAvg spec piCoins j aTrials ≤ muACond spec O.oracle - 50 / 1000] :
    (Finset.dens {aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m |
      batchAAvg spec piCoins j aTrials ≤ muACond spec O.oracle - 50 / 1000} : ℝ) ≤
      (2 : ℝ)⁻¹ ^ 15 := by
  let g : ATrialCoins spec.q spec.m → ℝ := fun ac =>
    (monotoneLinear spec.q (spec.F ac.rand) (aHonest spec piCoins j ac) : ℝ)
  exact dens_paramNA_avg_le_two_pow_inv spec g (fun _ => Nat.cast_nonneg _)
    (fun ac => by
      dsimp only [g]
      exact_mod_cast monotoneLinear_le_add_one spec.q (spec.F ac.rand) (aHonest spec piCoins j ac))
    (by norm_num : (0 : ℝ) ≤ 39 / 1000) (fun _ h => h)
    (by have := expect_aHonest_gt hmid O; dsimp only [g]; linarith)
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
  rw [sum_takeBits_div_two_pow hL
    (fun H : BitString (L + paramMtot spec.q spec.m - 1) =>
      if ∃ p ∈ (spool spec (spec.Q i r)).erase (i, r),
          toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) =
          toeplitzMul H (embedIdx spec.q spec.m i r) then (1 : ℝ) else 0)]
  have hpair (p : Fin spec.q × BitString spec.m) (hp : p ∈ (spool spec (spec.Q i r)).erase (i, r)) :
      (∑ H : BitString (L + paramMtot spec.q spec.m - 1),
        if toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) =
            toeplitzMul H (embedIdx spec.q spec.m i r) then (1 : ℝ) else 0) /
          (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1) = (2 : ℝ)⁻¹ ^ L := by
    have hdens := dens_filter_toeplitzMul_eq (L := L)
      (fun h => (Finset.mem_erase.mp hp).1 (embedIdx_injective spec.q spec.m h))
    have hdensR : (Finset.dens {H : BitString (L + paramMtot spec.q spec.m - 1) |
        toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) =
        toeplitzMul H (embedIdx spec.q spec.m i r)} : ℝ) = (2 : ℝ)⁻¹ ^ L := by
      rw [hdens, NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_ofNat, inv_pow]
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
      at hdensR
    simpa only [Finset.card_filter, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_pow, Nat.cast_ofNat]
      using hdensR
  have hunion : (∑ H : BitString (L + paramMtot spec.q spec.m - 1),
      if ∃ p ∈ (spool spec (spec.Q i r)).erase (i, r),
          toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) =
          toeplitzMul H (embedIdx spec.q spec.m i r) then (1 : ℝ) else 0) ≤
      ∑ p ∈ (spool spec (spec.Q i r)).erase (i, r),
        ∑ H : BitString (L + paramMtot spec.q spec.m - 1),
          if toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) =
              toeplitzMul H (embedIdx spec.q spec.m i r) then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun H _ => ?_
    split_ifs with hex
    · obtain ⟨p, hp, hpeq⟩ := hex
      refine (show (1 : ℝ) = if toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) =
            toeplitzMul H (embedIdx spec.q spec.m i r) then 1 else 0 from
          (ite_eq_left hpeq).symm).trans_le
        (Finset.single_le_sum (f := fun q : Fin spec.q × BitString spec.m =>
          if toeplitzMul H (embedIdx spec.q spec.m q.1 q.2) =
              toeplitzMul H (embedIdx spec.q spec.m i r) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hp)
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1) := by positivity
  have hcard_er : ((spool spec (spec.Q i r)).erase (i, r)).card < 2 ^ (L - paramB spec.q) :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _)) hlt
  have hB : paramB spec.q ≤ L := by
    by_contra hltB
    have hsp1 : 1 ≤ #(spool spec (spec.Q i r)) :=
      Finset.card_pos.mpr ⟨(i, r), query_mem_spool spec i r⟩
    rw [show L - paramB spec.q = 0 by omega, pow_zero] at hlt
    omega
  calc (∑ H, _) / (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1)
      ≤ (∑ p ∈ (spool spec (spec.Q i r)).erase (i, r), ∑ H, _) /
          (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1) := div_le_div_of_nonneg_right hunion h2pos.le
    _ = ∑ p ∈ (spool spec (spec.Q i r)).erase (i, r), (∑ H, _) /
          (2 : ℝ) ^ (L + paramMtot spec.q spec.m - 1) := Finset.sum_div _ _ _
    _ = (((spool spec (spec.Q i r)).erase (i, r)).card : ℝ) * (2 : ℝ)⁻¹ ^ L := by
        simp_rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
    _ < (2 : ℝ) ^ (L - paramB spec.q) * (2 : ℝ)⁻¹ ^ L := by gcongr; exact_mod_cast hcard_er
    _ = (2 : ℝ)⁻¹ ^ paramB spec.q := by
        rw [inv_pow, inv_pow, ← div_eq_mul_inv,
          show L = (L - paramB spec.q) + paramB spec.q from (Nat.sub_add_cancel hB).symm,
          pow_add, Nat.sub_add_cancel hB]
        have : (2 : ℝ) ^ (L - paramB spec.q) ≠ 0 := by positivity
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
      have hcol := zHonest_collision_prob_lt_aux spec _ (ellNat_seed_le_WH _ _ _ _) i r hlight
      have hsum_add : (∑ s : BitString (paramWH spec.q spec.m),
          if zHonestCoord spec piCoins j i r s = true then (1 : ℝ) else 0) +
          (∑ s : BitString (paramWH spec.q spec.m),
            if ∃ p ∈ (spool spec (spec.Q i r)).erase (i, r),
                toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j
                  (spec.tagOf (spec.Q i r))) s) (embedIdx spec.q spec.m p.1 p.2) =
                toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j
                  (spec.tagOf (spec.Q i r))) s) (embedIdx spec.q spec.m i r) then
              (1 : ℝ) else 0) ≥ (2 : ℝ) ^ paramWH spec.q spec.m := by
        rw [← Finset.sum_add_distrib]
        calc (2 : ℝ) ^ paramWH spec.q spec.m =
              ∑ _s : BitString (paramWH spec.q spec.m), (1 : ℝ) := by simp
          _ ≤ ∑ s, _ := Finset.sum_le_sum fun s _ => ?_
        by_cases hex : ∃ p ∈ (spool spec (spec.Q i r)).erase (i, r),
            toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j
              (spec.tagOf (spec.Q i r))) s) (embedIdx spec.q spec.m p.1 p.2) =
            toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j
              (spec.tagOf (spec.Q i r))) s) (embedIdx spec.q spec.m i r)
        · simp only [hex, ↓reduceIte]; split_ifs <;> norm_num
        · have hp_ex : ∃ p ∈ spool spec (spec.Q i r),
              toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j
                (spec.tagOf (spec.Q i r))) s) (embedIdx spec.q spec.m p.1 p.2) =
              toeplitzMul (takeBits (ellNat_seed_le_WH spec piCoins j
                (spec.tagOf (spec.Q i r))) s) (embedIdx spec.q spec.m i r) :=
            ⟨(i, r), query_mem_spool spec i r, rfl⟩
          have hz1 : zHonestCoord spec piCoins j i r s = true := by
            dsimp only [zHonestCoord]
            simp only [ha, ↓reduceDIte]
            split_ifs with h'
            · have hc := Classical.choose_spec h'.2
              have huniq : Classical.choose h'.2 = (i, r) := by
                by_contra hne
                exact hex ⟨Classical.choose h'.2, Finset.mem_erase.mpr ⟨hne, hc.1⟩, hc.2⟩
              exact decide_eq_true huniq
            · exact absurd ⟨hlight, hp_ex⟩ h'
          simp only [hz1, ↓reduceIte, hex, add_zero]
          norm_num
      have hWH : (0 : ℝ) < (2 : ℝ) ^ paramWH spec.q spec.m := by positivity
      rw [le_div_iff₀ hWH]
      have hcol' := (div_lt_iff₀ hWH).1 hcol
      linarith
    · have hsm := O.nonActive_eq (spec.Q i r) (mem_queryRange_Q spec i r)
        (Bool.eq_false_iff.mpr ha)
      have hsm' : spec.smallAns (spec.Q i r) = false := hsm.symm.trans hO
      have h1 : (∑ s : BitString (paramWH spec.q spec.m),
          if zHonestCoord spec piCoins j i r s = true then (1 : ℝ) else 0) =
          (2 : ℝ) ^ paramWH spec.q spec.m := by
        simp [zHonestCoord, ha, hsm']
      have hWH : (0 : ℝ) < (2 : ℝ) ^ paramWH spec.q spec.m := by positivity
      rw [h1, div_self hWH.ne']
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ paramB spec.q := by positivity
      linarith
  · split_ifs
    rw [zero_sub]
    have h1 : (0 : ℝ) ≤ (∑ s : BitString (paramWH spec.q spec.m),
        if zHonestCoord spec piCoins j i r s = true then (1 : ℝ) else 0) /
        (2 : ℝ) ^ paramWH spec.q spec.m :=
      div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    have h2 : -(2 : ℝ)⁻¹ ^ paramB spec.q ≤ 0 := by
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ paramB spec.q := by positivity
      linarith
    exact h2.trans h1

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
  have hpt (bc : BTrialCoins spec.q spec.m spec.P) :
      ((zHonest spec piCoins j bc).toNat : ℝ) =
        if zHonestCoord spec piCoins j (modIdx spec.hq bc.idx) bc.rand bc.hashSeed = true then
          (1 : ℝ) else 0 := by
    dsimp only [zHonest]
    cases zHonestCoord spec piCoins j (modIdx spec.hq bc.idx) bc.rand bc.hashSeed <;> simp
  simp_rw [← hpt] at havg
  change (1 - (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * muBCond spec O.oracle -
      (2 : ℝ)⁻¹ ^ paramB spec.q ≤ _ at havg
  have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have hmul_q := mul_le_mul_of_nonneg_left havg hq0.le
  have hq2Ki := q_sq_div_two_pow_Ki_le spec.q spec.P
  have hqB := q_mul_two_pow_inv_paramB_le spec.q
  have hmul_mu : ((spec.q : ℝ) * ((spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P)) *
      muBCond spec O.oracle ≤ (2 : ℝ)⁻¹ ^ 40 :=
    (mul_le_mul hq2Ki (muBCond_le_one spec O.oracle) (muBCond_nonneg spec O.oracle)
      (by positivity)).trans_eq (mul_one _)
  have hnum : (2 : ℝ)⁻¹ ^ 40 + (2 : ℝ)⁻¹ ^ 24 < 1 / 1000 := by norm_num
  linarith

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
  have hgap : (2 / 3 : ℝ) ≤ muACond spec O.oracle +
      (spec.q : ℝ) * muBCond spec O.oracle - (spec.q : ℝ) :=
    (muACond_add_q_mul_muBCond_eq spec O.oracle).symm ▸ hgap_raw
  have hA_bad := dens_filter_badA_le hmid O
  have hB_bad := dens_filter_badB_le piCoins j O
  have hind := dens_prod_ge_of_indep
    (P₁ := fun aT => ¬ (batchAAvg spec piCoins j aT ≤ muACond spec O.oracle - 50 / 1000))
    (P₂ := fun bT => ¬ (batchBAvg spec piCoins j bT ≤
      (spec.q : ℝ) * muBCond spec O.oracle - 50 / 1000))
    (by simpa [not_not] using hA_bad) (by simpa [not_not] using hB_bad)
  have hsub : {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
      (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
      ¬ (batchAAvg spec piCoins j p₂.1 ≤ muACond spec O.oracle - 50 / 1000) ∧
      ¬ (batchBAvg spec piCoins j p₂.2 ≤ (spec.q : ℝ) * muBCond spec O.oracle - 50 / 1000)} ⊆
      {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
        honestAccepts spec ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true} := by
    intro ⟨aT, bT⟩ ⟨ha, hb⟩
    dsimp only at ha hb ⊢
    rw [Set.mem_ofPred_eq]
    let c' : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aT, bT⟩
    have hA_eq : (muANum spec c' (honestProver spec (msg1OfCoins spec c')) : ℝ) /
        (paramNA spec.q : ℝ) = batchAAvg spec piCoins j aT := by
      have hrow (a : Fin (paramNA spec.q)) :
          tildeA spec c' (honestProver spec (msg1OfCoins spec c')) a =
            aHonest spec piCoins j (aT a) :=
        funext fun i => tildeA_honestProver_eq spec c' a i
      dsimp only [muANum, batchAAvg]
      simp_rw [hrow]
      push_cast; rfl
    have hB_eq : (spec.q : ℝ) * ((muBNum spec c' (honestProver spec (msg1OfCoins spec c')) : ℝ) /
        (paramNB spec.q : ℝ)) = batchBAvg spec piCoins j bT := by
      have hrow (b : Fin (paramNB spec.q)) :
          zB spec c' (honestProver spec (msg1OfCoins spec c')) b = zHonest spec piCoins j (bT b) :=
        zB_honestProver_eq spec c' b
      dsimp only [muBNum, batchBAvg]
      simp_rw [hrow]
      push_cast; rfl
    have hA' : muACond spec O.oracle - 50 / 1000 <
        (muANum spec c' (honestProver spec (msg1OfCoins spec c')) : ℝ) / (paramNA spec.q : ℝ) := by
      rw [hA_eq]; exact lt_of_not_ge ha
    have hB' : (spec.q : ℝ) * muBCond spec O.oracle - 50 / 1000 <
        (spec.q : ℝ) * ((muBNum spec c' (honestProver spec (msg1OfCoins spec c')) : ℝ) /
          (paramNB spec.q : ℝ)) := by
      rw [hB_eq]; exact lt_of_not_ge hb
    dsimp only [honestAccepts]
    exact verifierAccepts_of_real_bounds spec c' (honestProver spec (msg1OfCoins spec c'))
      hA' hB' hgap
  have hmono : (Finset.dens {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
      (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
      ¬ (batchAAvg spec piCoins j p₂.1 ≤ muACond spec O.oracle - 50 / 1000) ∧
      ¬ (batchBAvg spec piCoins j p₂.2 ≤ (spec.q : ℝ) * muBCond spec O.oracle - 50 / 1000)} : ℝ) ≤
      (Finset.dens {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
        honestAccepts spec ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true} : ℝ) := by
    convert ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub) using 1 <;>
      exact dens_eq_toOuterMeasure_uniformOfFintype _
  have hnum : (999 / 1000 : ℝ) ≤ 1 - (((2 : ℝ) ^ 15)⁻¹ + ((2 : ℝ) ^ 24)⁻¹) := by norm_num
  exact hnum.trans (hind.trans hmono)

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
    (fun _ _ h => h) (fun piCoins jCoin hpi hmid => ?_)
  obtain ⟨O, hgap_raw⟩ := hwit piCoins jCoin hpi hmid
  convert completeness_good_fiber_ge spec piCoins jCoin hmid O hgap_raw

end Cslib.Complexity.PrivateCoinCollapse
