/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
public import CslibFrontier.Crypto.Computational.UndeniableSig
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep

/-!
# Concrete security and lower-bound witnesses for word-level undeniable signatures

Lifts the word-level Chaum–van Antwerpen undeniable signature security theorems from
`CslibFrontier/Crypto/Computational/UndeniableSig.lean` into the concrete `Game.SuccWithin` and
`Game.IndistinguishableWithin` framework over `DecodablePrimeOrderGroupFamily` and
`Probability.ControlTime.ControlProfile`, together with explicit lower-bound and boundary
witnesses (original concrete formalization building on `UndeniableSig.lean` and the
[BonehShoup2023] Section 10.5 `CDH`/`DDH` background):

* **Interactive confirmation and disavowal soundness (`Game.SuccWithin`, unconditional):**
  - `succWithin_undeniableConfirmSoundGame` (`(q - 1)⁻¹ + 2 / 2 ^ n`) and
    `succWithin_undeniableConfirmMultiRun` (`((q - 1)⁻¹ + 2 / 2 ^ n) ^ k`).
  - `succWithin_undeniableDisavowSoundGame` (`(q - 1)⁻¹ + 4 / 2 ^ n`) and
    `succWithin_undeniableDisavowMultiRun` (`((q - 1)⁻¹ + 4 / 2 ^ n) ^ k`).
  - Explicit cheating signers (`undeniableConfirmZeroForgerSigner`,
    `undeniableConfirmMultiZeroForgerSigner`, `undeniableDisavowCheatSigner`,
    `undeniableDisavowMultiCheatSigner`, each uniform strict PPT for fixed `x : ℕ`) achieving
    `(q - 1)⁻¹` and `((q - 1)⁻¹) ^ k` success lower bounds and refuting every strictly tighter
    `Game.SuccWithin` bound, plus the exact `{0, 1}` honest disavowal failure characterization
    (`failProbability_undeniableDisavowHonestGame`) and non-canonical failure `1`.
* **No-oracle, random-message unforgeability (`WithinWordCDHControl`):**
  - `succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin` (`εCDH n B + 2 / 2 ^ n`),
    asymptotic recovery, and `(2 * q - 1) / q ^ 2` lower bound and refutation for
    `wordZeroCDHSolver`.
  - `WithinWordConfirmNoOracleForgerControl`, `ControlTime.wrapControlProfile` reduction lift
    `exists_withinWordCDHControl_toWordCDH` on stage-1 profile `B.1`, concrete bound
    `succWithin_undeniableConfirmForgeNoOracleGame_of_cdhControlWithin` (with glue constants
    hoisted before `setup` and `εCDH`), asymptotic recovery, and zero-signature forger
    `undeniableZeroConfirmForger` achieving `(2 * q - 1) / q ^ 2` success probability.
* **No-oracle, single-key, random-message batch invisibility (`WithinDDHControl`):**
  - `WithinBatchInvisNoOracleControl`, two-stage `samplePrepareControlProfile` lift
    `exists_withinControlProfile_batchInvisToDDH`, concrete bound
    `indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle_of_ddhControlWithin` (with glue
    constants hoisted before `setup` and `εDDH`), and asymptotic recovery.
* **Sharp `count n = 0` vs `1 ≤ count n` boundary** via `undeniableBatchZeroPairDistinguisher`
  (`(q - 1) / q ^ 2 ≤ advantage`), refuting tighter concrete bounds and constant-group batch
  invisibility (`∃ᶠ n in Filter.atTop, 1 ≤ count n`).

## Main definitions

All declarations below live in `Cslib.Crypto.DecodablePrimeOrderGroupFamily`.

* `WithinWordConfirmNoOracleForgerControl`: finite-control admissibility for two-stage
  `WordConfirmNoOracleForger`s.
* `WithinBatchInvisNoOracleControl`: finite-control admissibility for
  `WordBatchInvisNoOracleDistinguisher`s.
* `undeniableConfirmZeroForgerSigner`, `undeniableConfirmMultiZeroForgerSigner`,
  `undeniableDisavowCheatSigner`, `undeniableDisavowMultiCheatSigner`,
  `undeniableZeroConfirmForger`, `undeniableBatchZeroPairDistinguisher`:
  explicit cheating, zero-forgery, and zero-pair witnesses (the four cheating signers are uniform
  strict PPT for each fixed `x : ℕ`).

## Main results

* `succWithin_undeniableConfirmSoundGame`, `succWithin_undeniableConfirmMultiRun`,
  `succWithin_undeniableDisavowSoundGame`, `succWithin_undeniableDisavowMultiRun`:
  unconditional interactive confirmation and false-disavowal soundness bounds.
* `isPPTOn_undeniableConfirmZeroForgerSigner`, `isPPTOn_undeniableConfirmMultiZeroForgerSigner`,
  `isPPTOn_undeniableDisavowCheatSigner`, `isPPTOn_undeniableDisavowMultiCheatSigner`,
  `le_succProbability_undeniableConfirmSoundGame_zeroForger`,
  `le_succProbability_undeniableConfirmMultiRun_zeroForger`,
  `le_succProbability_undeniableDisavowSoundGame_cheat`,
  `le_succProbability_undeniableDisavowMultiRun_cheat`,
  `not_succWithin_undeniableConfirmSound_lt`, `not_succWithin_undeniableConfirmMultiRun_lt`,
  `not_succWithin_undeniableDisavowSound_lt`, `not_succWithin_undeniableDisavowMultiRun_lt`,
  `failProbability_undeniableDisavowHonestGame`,
  `failProbability_undeniableDisavowHonestGame_non_isElem`:
  fixed-key PPT witnesses, `1 / (q - 1)` and `(1 / (q - 1)) ^ k` cheating-signer lower bounds and
  refutations, and exact honest-disavowal failure characterization.
* `succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin`,
  `wordCDH_undeniableUUFNoOracle_of_controlWithin`,
  `le_succProbability_undeniableUUFNoOracle_wordZeroCDHSolver`,
  `not_succWithin_undeniableUUFNoOracle_lt`,
  `exists_withinWordConfirmNoOracleForgerControl_of_isPPT`,
  `exists_withinWordCDHControl_toWordCDH`,
  `succWithin_undeniableConfirmForgeNoOracleGame_of_cdhControlWithin`,
  `cdh_undeniableConfirmForge_randMsg_noOracle_of_controlWithin`,
  `isPPT_undeniableZeroConfirmForger`,
  `exists_withinWordConfirmNoOracleForgerControl_undeniableZeroConfirmForger`,
  `le_succProbability_undeniableConfirmForgeNoOracle_zero`,
  `not_succWithin_undeniableConfirmForgeNoOracle_lt`:
  concrete `WithinWordCDHControl` no-oracle unforgeability bounds, asymptotic recovery, and
  `(2 * q - 1) / q ^ 2` zero-forgery refutations.
* `exists_withinControlProfile_batchInvisToDDH`,
  `indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle_of_ddhControlWithin`,
  `ddh_undeniableBatchInvis_singleKey_randMsg_noOracle_of_controlWithin`,
  `isPPT_undeniableBatchZeroPairDistinguisher`,
  `exists_withinBatchInvisNoOracleControl_zeroPair`,
  `advantage_undeniableBatchInvisSingleKeyNoOracle_zeroPair_ge`,
  `not_indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle_lt`,
  `not_undeniableBatchInvis_const`: concrete `WithinDDHControl` batch invisibility, asymptotic
  recovery, and `(q - 1) / q ^ 2` zero-pair boundary refutations.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (`CDH`/`DDH`).
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UndeniableSig
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Shared sampling and collision helpers -/

private theorem inv_le_sampleModNat_zero_toReal (w r : ℕ) [NeZero r] :
    (r : ℝ)⁻¹ ≤ (((ProbComp.eval (ProbComp.sampleModNat w r)).map
      (Nat.cast : ℕ → ZMod r)) 0).toReal := by
  let M := 2 ^ w
  have : NeZero M := ⟨pow_ne_zero w two_ne_zero⟩
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hMR : (0 : ℝ) < M := by exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2) (n := w)
  have htoReal : (((ProbComp.eval (ProbComp.sampleModNat w r)).map
      (Nat.cast : ℕ → ZMod r)) 0).toReal =
      ((M / r + if (0 : ℕ) < M % r then 1 else 0 : ℕ) : ℝ) / M := by
    have heq : (ProbComp.eval (ProbComp.sampleModNat w r)).map (Nat.cast : ℕ → ZMod r) =
        (PMF.uniformOfFintype (Fin M)).map fun x => (x.val : ZMod r) := by
      simp only [ProbComp.eval_sampleModNat, PMF.map_comp, Function.comp_def, ZMod.natCast_mod, M]
    simpa [heq] using Cslib.Probability.PMF.toReal_map_natCast_apply M r 0
  have hdiv : M = r * (M / r) + M % r := (Nat.div_add_mod M r).symm
  rw [htoReal, le_div_iff₀ hMR, inv_mul_eq_div, div_le_iff₀ hrR]
  split_ifs with hrem
  · exact (by cast_nlinarith [hdiv, Nat.mod_lt M hr0] :
      (M : ℝ) ≤ ((M / r + 1 : ℕ) : ℝ) * r)
  · rw [Nat.eq_zero_of_not_pos hrem, add_zero] at hdiv
    simp only [add_zero]
    cast_nlinarith [hdiv]

private theorem sampleExp_zero_bounds (n : ℕ) (d : F.Desc) :
    let μ : PMF (ZMod (F.order d)) := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
    let p : ℝ≥0 := (μ 0).toNNReal
    (F.order d : ℝ≥0)⁻¹ ≤ p ∧ p ≤ 1 - (F.order d : ℝ≥0)⁻¹ := by
  intro μ p
  let q := F.order d
  let w := n + (encNat q).length
  let M := 2 ^ w
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  have : NeZero M := ⟨pow_ne_zero w two_ne_zero⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast (F.prime_order d).pos
  have hMR : (0 : ℝ) < M := by exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2) (n := w)
  have hμtoReal : (μ 0).toReal =
      ((M / q + if (0 : ℕ) < M % q then 1 else 0 : ℕ) : ℝ) / M := by
    have hμeq : μ = (PMF.uniformOfFintype (Fin M)).map fun x => (x.val : ZMod q) := by
      simp only [μ, PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.map_comp,
        Function.comp_def, ZMod.natCast_mod, w, M, q]
    simpa [hμeq] using Cslib.Probability.PMF.toReal_map_natCast_apply M q 0
  have hp_eq : (p : ℝ) = (μ 0).toReal :=
    (ENNReal.coe_toReal (r := p)).symm.trans
      (congrArg ENNReal.toReal (ENNReal.coe_toNNReal (PMF.apply_ne_top μ 0)))
  have hloR : (q : ℝ)⁻¹ ≤ (p : ℝ) := by
    rw [hp_eq]
    exact inv_le_sampleModNat_zero_toReal w q
  have hhiR : (p : ℝ) ≤ 1 - (q : ℝ)⁻¹ := by
    rw [hp_eq, hμtoReal]
    have hlen : (encNat q).length = q.size := by
      rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
    have hq2 : 2 ≤ q := (F.prime_order d).two_le
    rcases eq_or_lt_of_le hq2 with hqeq2 | hq3
    · have hw0 : w ≠ 0 :=
        (Nat.add_pos_right n (hlen.symm ▸ Nat.size_pos.mpr (F.prime_order d).pos)).ne'
      have hdvd2 : 2 ∣ M := dvd_pow_self 2 hw0
      have hmod0 : M % q = 0 := hqeq2 ▸ Nat.mod_eq_zero_of_dvd hdvd2
      have hM2 : (M : ℝ) = 2 * (M / 2 : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd2).symm
      rw [hmod0, ← hqeq2]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.cast_ofNat]
      exact (div_le_iff₀ hMR).mpr (by linarith)
    · have hq_lt_M : q < M := (hlen ▸ Nat.lt_size_self q).trans_le
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
      have hk1 : 1 ≤ M / q := Nat.div_pos hq_lt_M.le (F.prime_order d).pos
      have hk_mul : (q : ℝ) * (M / q : ℕ) ≤ M := by exact_mod_cast Nat.mul_div_le M q
      have hnum : ((M / q + if (0 : ℕ) < M % q then 1 else 0 : ℕ) : ℝ) ≤ 2 * (M / q : ℕ) := by
        split_ifs <;> cast_linarith [hk1]
      have h2q : (2 : ℝ) * (M / q : ℕ) / M ≤ 2 / q := (div_le_div_iff₀ hMR hqR).mpr (by nlinarith)
      have h3q : (2 : ℝ) / q ≤ 1 - (q : ℝ)⁻¹ := by
        rw [le_sub_iff_add_le, div_eq_mul_inv,
          show 2 * (q : ℝ)⁻¹ + (q : ℝ)⁻¹ = (2 + 1) * (q : ℝ)⁻¹ by ring]
        calc ((2 : ℝ) + 1) * (q : ℝ)⁻¹ ≤ q * (q : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hq3) (by positivity)
          _ = 1 := mul_inv_cancel₀ hqR.ne'
      exact ((div_le_div_of_nonneg_right hnum hMR.le).trans h2q).trans h3q
  exact ⟨NNReal.coe_le_coe.mp (by simpa [NNReal.coe_inv] using hloR), NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by exact_mod_cast (F.prime_order d).one_le)),
      NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast]
    exact hhiR)⟩

private theorem inv_order_pred_le_sampleNonzeroExp_one_nnreal (n : ℕ) (d : F.Desc) :
    ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (((ProbComp.eval (F.sampleNonzeroExp n d)).map
          (Nat.cast : ℕ → ZMod (F.order d))).map fun a : ZMod (F.order d) => decide (a = 1)) := by
  let q := F.order d
  let r := q - 1
  have hq2 : 2 ≤ q := (F.prime_order d).two_le
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  have : NeZero r := ⟨by omega⟩
  have hmap :
      (((ProbComp.eval (F.sampleNonzeroExp n d)).map
        (Nat.cast : ℕ → ZMod q)).map fun a : ZMod q => decide (a = 1)) =
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat q).length) r)).map
        (Nat.cast : ℕ → ZMod r)).map fun a : ZMod r => decide (a = 0) := by
    simp only [PrimeOrderGroupFamily.sampleNonzeroExp, ProbComp.eval_map, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, r, q]
    refine PMF.bind_congr_on_support _ _ _ fun t ht => ?_
    simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
    rcases ht with ⟨raw, _, rfl⟩
    have hlt : raw % r < r := Nat.mod_lt raw (by omega)
    have heq : (((raw % r + 1 : ℕ) : ZMod q) = 1) ↔ ((raw % r : ZMod r) = 0) := by
      rw [← (ZMod.val_injective q).eq_iff, ← (ZMod.val_injective r).eq_iff,
        ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : raw % r + 1 < q), Nat.mod_eq_of_lt hlt,
        ZMod.val_one'' (by omega : q ≠ 1), ZMod.val_zero]
      omega
    rw [decide_eq_decide.mpr heq]
  rw [hmap, ← NNReal.coe_le_coe, Game.coe_succProbability, PMF.map_decide_eq_apply_true,
    NNReal.coe_inv, NNReal.coe_natCast]
  exact inv_le_sampleModNat_zero_toReal (n + (encNat q).length) r

private theorem le_succProbability_pair_zero_or_zero (n : ℕ) (d : F.Desc) :
    ((2 * F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
      Game.succProbability
        ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            PMF.pure (decide ((a : ZMod (F.order d)) = 0 ∨ (b : ZMod (F.order d)) = 0))) := by
  let q := F.order d
  let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
  let p : ℝ≥0 := (μ 0).toNNReal
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hq1 : 1 ≤ q := (F.prime_order d).one_le
  have hμp : μ 0 = (p : ℝ≥0∞) := (ENNReal.coe_toNNReal (PMF.apply_ne_top μ 0)).symm
  have hp_ge : (q : ℝ≥0)⁻¹ ≤ p := (F.sampleExp_zero_bounds n d).1
  have hp_le : p ≤ 1 := ENNReal.coe_le_coe.mp (hμp ▸ PMF.coe_le_one μ 0)
  have hnot : (μ.bind fun a : ZMod q => PMF.pure (decide (a ≠ 0))) true = 1 - μ 0 := by
    have hcomp : (μ.bind fun a : ZMod q => PMF.pure (decide (a ≠ 0))) =
        μ.map (fun a : ZMod q => !(decide (a = 0))) := by
      simp only [PMF.map, Function.comp_def, decide_not]
    rw [hcomp, PMF.map_not_true, PMF.map_decide_eq_apply_true]
  have hprod :
      (μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = 0 ∨ b = 0))) false =
        (μ.bind fun a : ZMod q => PMF.pure (decide (a ≠ 0))) true *
          (μ.bind fun b : ZMod q => PMF.pure (decide (b ≠ 0))) true := by
    simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => tsum_congr fun b => ?_
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, mul_comm]
  have hsum :
      Game.succProbability
          (μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = 0 ∨ b = 0))) =
        1 - (1 - p) ^ 2 := by
    refine eq_tsub_of_add_eq ?_
    have hfail :
        Game.failProbability
            (μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = 0 ∨ b = 0))) =
          (1 - p) ^ 2 := by
      rw [Game.failProbability, hprod, hnot, hμp, ← sq, ← ENNReal.coe_one, ← ENNReal.coe_sub,
        ← ENNReal.coe_pow, ENNReal.toNNReal_coe]
    rw [← hfail]
    exact Game.succProbability_add_failProbability _
  rw [show ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        PMF.pure (decide ((a : ZMod q) = 0 ∨ (b : ZMod q) = 0))) =
      μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = 0 ∨ b = 0)) by
    simp only [μ, PMF.bind_map, Function.comp_def], hsum, ← NNReal.coe_le_coe]
  have hp_geR : (q : ℝ)⁻¹ ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hp_leR : (p : ℝ) ≤ 1 := by exact_mod_cast hp_le
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  rw [NNReal.coe_sub (pow_le_one₀ zero_le tsub_le_self), NNReal.coe_one, NNReal.coe_pow,
    NNReal.coe_sub hp_le, NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_natCast, Nat.cast_sub (by omega : 1 ≤ 2 * q)]
  push_cast
  rw [show (2 * (q : ℝ) - 1) / (q : ℝ) ^ 2 = 1 - (1 - (q : ℝ)⁻¹) ^ 2 by field_simp; ring]
  have hsq : (1 - (p : ℝ)) ^ 2 ≤ (1 - (q : ℝ)⁻¹) ^ 2 := by nlinarith
  linarith

private theorem le_succProbability_pair_eq_nonzero (n : ℕ) (d : F.Desc) :
    ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ ≤
      Game.succProbability
        ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
            PMF.pure (decide ((a : ZMod (F.order d)) = (b : ZMod (F.order d))))) := by
  let q := F.order d
  have : Fact q.Prime := ⟨F.prime_order d⟩
  have hq2 : 2 ≤ q := (F.prime_order d).two_le
  let μ : PMF (ZMod q)ˣ := ProbComp.eval (F.sampleNonzeroExpUnit n d)
  have hcs := μ.dist_uniform_sq_le
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d),
    μ.collisionProbability_eq_probability] at hcs
  have hpos : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hcol : ((q - 1 : ℕ) : ℝ)⁻¹ ≤
      ((μ.bind fun a : (ZMod q)ˣ => μ.map fun b => decide (a = b)) true).toReal := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [sq_nonneg (dist μ (PMF.uniformOfFintype (ZMod q)ˣ))]
  have heq :
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          PMF.pure (decide ((a : ZMod q) = (b : ZMod q)))) =
      μ.bind fun a : (ZMod q)ˣ => μ.map fun b => decide (a = b) := by
    simp only [μ, PrimeOrderGroupFamily.sampleNonzeroExpUnit, ProbComp.eval_map, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun a ha =>
      PMF.bind_congr_on_support _ _ _ fun b hb => ?_
    have ha0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha
    have hb0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hb
    simp only [ha0, hb0, ↓reduceDIte, Units.ext_iff, Units.val_mk0]
  rw [heq, ← NNReal.coe_le_coe, Game.coe_succProbability, NNReal.coe_inv, NNReal.coe_natCast]
  exact hcol

/-! ### Concrete confirmation & disavowal soundness (`Game.SuccWithin`, unconditional) -/

section ConcreteSoundness

/-- Concrete `Game.SuccWithin` bound for one-round confirmation against any (even computationally
unbounded) cheating signer `D` on a forged signature word `zW n ≠ encode (d n) (sign (x n) (m n))`,
under arbitrary `{Resource, Within}`. -/
theorem succWithin_undeniableConfirmSoundGame {Resource : Type*}
    (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (zW : ℕ → List Bool) (hz : ∀ n, zW n ≠ F.encode (d n) (sign (x n) (m n)))
    (Within : ℕ → Resource → (F.Desc × List Bool → ProbComp (List Bool)) → Prop) :
    Game.SuccWithin
      (fun D n => F.undeniableConfirmSoundGame n (d n) (m n) (x n) (zW n) D)
      Within (fun n _ => ((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 2 / 2 ^ n) :=
  fun n _ D _ => F.succProbability_undeniableConfirmSound_le n (d n) (m n) (x n) (hz n) D

/-- Concrete `Game.SuccWithin` bound for `k n`-round sequential adaptive confirmation against any
cheating signer `D` on forged signature words `zW n`, under arbitrary `{Resource, Within}`. -/
theorem succWithin_undeniableConfirmMultiRun {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n))
    (x : ∀ n, ZMod (F.order (d n))) (zW : ℕ → List Bool)
    (hz : ∀ n, zW n ≠ F.encode (d n) (sign (x n) (m n)))
    (st : ℕ → List Bool)
    (Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) → Prop) :
    Game.SuccWithin
      (fun D n => ProbComp.eval
        (F.undeniableConfirmMultiRun n (d n)
          (F.encode (d n) (x n • F.generator (d n))) (F.encode (d n) (m n))
          (zW n) D (k n) (st n)))
      Within (fun n _ => (((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 2 / 2 ^ n) ^ (k n)) :=
  fun n _ D _ =>
    F.succProbability_undeniableConfirmMultiSound_le n (d n) (m n) (x n) (hz n) D (k n) (st n)

/-- Concrete `Game.SuccWithin` bound for two-challenge false disavowal against any cheating signer
`D` on valid signatures `sign (x n) (m n)`, under arbitrary `{Resource, Within}`. -/
theorem succWithin_undeniableDisavowSoundGame {Resource : Type*}
    (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) → Prop) :
    Game.SuccWithin
      (fun D n => F.undeniableDisavowSoundGame n (d n) (m n) (x n) D)
      Within (fun n _ => ((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 4 / 2 ^ n) :=
  fun n _ D _ => F.succProbability_undeniableDisavowSound_le n (d n) (m n) (x n) D

/-- Concrete `Game.SuccWithin` bound for `k n`-round sequential adaptive false disavowal against any
cheating signer `D` on valid signatures `sign (x n) (m n)`, under arbitrary `{Resource, Within}`. -/
theorem succWithin_undeniableDisavowMultiRun {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n))
    (x : ∀ n, ZMod (F.order (d n))) (st : ℕ → List Bool)
    (Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool × List Bool →
        ProbComp ((List Bool × List Bool) × List Bool)) → Prop) :
    Game.SuccWithin
      (fun D n => ProbComp.eval
        (F.undeniableDisavowMultiRun n (d n)
          (F.encode (d n) (x n • F.generator (d n))) (F.encode (d n) (m n))
          (F.encode (d n) (sign (x n) (m n))) D (k n) (st n)))
      Within (fun n _ => (((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + 4 / 2 ^ n) ^ (k n)) :=
  fun n _ D _ =>
    F.succProbability_undeniableDisavowMultiSound_le n (d n) (m n) (x n) D (k n) (st n)

end ConcreteSoundness

/-! ### Soundness & disavowal lower-bound witnesses and boundary refutations -/

section SoundnessRefutations

/-- Deterministic cheating signer for confirmation soundness: shifts `chW` by `-g = (q - 1) • g`
and responds `x • (chW - g)`, matching the verifier check for candidate `zW = encode d 0` on
message `m = g` whenever `a ≡ 1 [MOD q]` (and everywhere when `x ≡ 0 [MOD q]`). -/
@[expose] noncomputable def undeniableConfirmZeroForgerSigner (x : ℕ) :
    F.Desc × List Bool → ProbComp (List Bool) :=
  fun (d, chW) =>
    let negGW := F.smul (d, F.order d - 1, F.encode d (F.generator d))
    pure (F.smul (d, x, F.add (d, chW, negGW)))

/-- For each fixed `x : ℕ`, `F.undeniableConfirmZeroForgerSigner x` is uniform strict PPT. -/
theorem isPPTOn_undeniableConfirmZeroForgerSigner (x : ℕ) :
    IsPPTOn (encProd F.encDesc encBits) encBits (F.undeniableConfirmZeroForgerSigner x) := by
  unfold undeniableConfirmZeroForgerSigner
  have hcomp : ComputableInPolyTime
      (fun p : F.Desc × List Bool =>
        let negGW := F.smul (p.1, F.order p.1 - 1, F.encode p.1 (F.generator p.1))
        F.smul (p.1, x, F.add (p.1, p.2, negGW)))
      (encProd F.encDesc encBits) encBits := by
    have _ : ComputableInPolyTime (fun _ : F.Desc × List Bool => x)
        (encProd F.encDesc encBits) encNat := ComputableInPolyTime.const x
    have _ : ComputableInPolyTime (fun p : F.Desc × List Bool => F.order p.1 - 1)
        (encProd F.encDesc encBits) encNat :=
      ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order_comp (by fun_prop))
        (ComputableInPolyTime.const 1)
    fun_prop
  exact hcomp.isPPTOn

private theorem eval_confirmSound_zeroForger (n : ℕ) (d : F.Desc) {x : ZMod (F.order d)}
    (hx : x ≠ 0) :
    F.undeniableConfirmSoundGame n d (F.generator d) x (F.encode d 0)
        (F.undeniableConfirmZeroForgerSigner x.val) =
      (((ProbComp.eval (F.sampleNonzeroExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))).map fun a : ZMod (F.order d) => decide (a = 1)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hneg1 : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    rw [Nat.cast_sub (F.prime_order d).one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  have heval (a b : ZMod (F.order d)) (ha : a ≠ 0) :
      F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), F.encode d 0,
          F.encScalar d a, F.encScalar d b,
          F.smul (d, x.val, F.add (d,
            F.encode d (Protocols.UndeniableSig.challenge (F.generator d) (F.generator d) a b),
            F.smul (d, F.order d - 1, F.encode d (F.generator d))))⟩ =
        decide (a = 1) := by
    rw [F.smul_encode, hneg1, F.add_encode, F.smul_encode, ZMod.natCast_zmod_val,
      undeniableConfirmCheck_encode, decide_eq_decide, and_iff_right ha]
    have hsub :
        x • (Protocols.UndeniableSig.challenge (F.generator d) (F.generator d) a b +
            (-1 : ZMod (F.order d)) • F.generator d) -
          Protocols.UndeniableSig.challenge (x • F.generator d) (0 : F.Carrier d) a b =
        ((a - 1) * x) • F.generator d := by
      simp only [Protocols.UndeniableSig.challenge]
      module
    rw [← sub_eq_zero, hsub, smul_eq_zero, or_iff_left (F.generator_ne_zero d),
      mul_eq_zero, or_iff_left hx, sub_eq_zero]
  simp only [undeniableConfirmSoundGame, undeniableConfirmZeroForgerSigner,
    F.eval_undeniableConfirmChallenge, pmf_norm, ← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
  simp only [heval _ _ (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha), PMF.bind_const]

/-- For every prime-order group `d` and secret key `x`, `undeniableConfirmZeroForgerSigner`
wins one round of `undeniableConfirmSoundGame` on candidate `encode d 0` with probability at least
`((F.order d - 1 : ℕ) : ℝ≥0)⁻¹`. -/
theorem le_succProbability_undeniableConfirmSoundGame_zeroForger (n : ℕ) (d : F.Desc)
    (x : ZMod (F.order d)) :
    ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.undeniableConfirmSoundGame n d (F.generator d) x (F.encode d 0)
        (F.undeniableConfirmZeroForgerSigner x.val)) := by
  by_cases hx : x = 0
  · subst hx
    have heq :
        F.undeniableConfirmSoundGame n d (F.generator d) 0 (F.encode d 0)
            (F.undeniableConfirmZeroForgerSigner (0 : ZMod (F.order d)).val) = PMF.pure true := by
      have h0 : ((0 : ZMod (F.order d)).val : ZMod (F.order d)) = 0 := ZMod.natCast_zmod_val 0
      simp only [undeniableConfirmSoundGame, undeniableConfirmZeroForgerSigner,
        F.eval_undeniableConfirmChallenge, pmf_norm, F.smul_encode, F.add_encode, h0, zero_smul,
        undeniableConfirmCheck_encode, Protocols.UndeniableSig.challenge, smul_zero, add_zero,
        and_true]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a ha => ?_).trans
        (PMF.bind_const _ _)
      simp only [F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha, ne_eq, not_false_eq_true,
        decide_true, PMF.bind_const]
    have h1 : Game.succProbability (PMF.pure true) = 1 := by
      rw [Game.succProbability, PMF.pure_apply]
      simp only [↓reduceIte, ENNReal.toNNReal_one]
    have hq2 := (F.prime_order d).two_le
    rw [heq, h1]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ F.order d - 1))
  · rw [F.eval_confirmSound_zeroForger n d hx]
    exact F.inv_order_pred_le_sampleNonzeroExp_one_nnreal n d

/-- Lower-bound refutation for `succWithin_undeniableConfirmSoundGame`: any bound strictly below
`((F.order (d n₀) - 1 : ℕ) : ℝ≥0)⁻¹` fails whenever `undeniableConfirmZeroForgerSigner` is
admissible at `(n₀, r₀)`. -/
theorem not_succWithin_undeniableConfirmSound_lt {Resource : Type*}
    (d : ℕ → F.Desc) (x : ∀ n, ZMod (F.order (d n)))
    {Within : ℕ → Resource → (F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (F.undeniableConfirmZeroForgerSigner (x n₀).val))
    (hlt : ε n₀ r₀ < ((F.order (d n₀) - 1 : ℕ) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun D n => F.undeniableConfirmSoundGame n (d n) (F.generator (d n)) (x n)
          (F.encode (d n) 0) D)
        Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (F.undeniableConfirmZeroForgerSigner (x n₀).val) hw
    (hlt.trans_le (F.le_succProbability_undeniableConfirmSoundGame_zeroForger n₀ (d n₀) (x n₀)))

/-- Stateless `k`-round confirmation cheating signer wrapping
`undeniableConfirmZeroForgerSigner`. -/
@[expose] noncomputable def undeniableConfirmMultiZeroForgerSigner (x : ℕ) :
    F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun (d, _, chW) =>
    let negGW := F.smul (d, F.order d - 1, F.encode d (F.generator d))
    pure (F.smul (d, x, F.add (d, chW, negGW)), [])

/-- For each fixed `x : ℕ`, `F.undeniableConfirmMultiZeroForgerSigner x` is uniform strict PPT. -/
theorem isPPTOn_undeniableConfirmMultiZeroForgerSigner (x : ℕ) :
    IsPPTOn (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits)
      (F.undeniableConfirmMultiZeroForgerSigner x) := by
  unfold undeniableConfirmMultiZeroForgerSigner
  have hcomp : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool =>
        let negGW := F.smul (p.1, F.order p.1 - 1, F.encode p.1 (F.generator p.1))
        (F.smul (p.1, x, F.add (p.1, p.2.2, negGW)), ([] : List Bool)))
      (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits) := by
    have _ : ComputableInPolyTime (fun _ : F.Desc × List Bool × List Bool => x)
        (encProd F.encDesc (encProd encBits encBits)) encNat := ComputableInPolyTime.const x
    have _ : ComputableInPolyTime
        (fun p : F.Desc × List Bool × List Bool => F.order p.1 - 1)
        (encProd F.encDesc (encProd encBits encBits)) encNat :=
      ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order_comp (by fun_prop))
        (ComputableInPolyTime.const 1)
    fun_prop
  exact hcomp.isPPTOn

/-- Over `k` sequential confirmation rounds on candidate `encode d 0`,
`undeniableConfirmMultiZeroForgerSigner` succeeds with prob. at least
`(((F.order d - 1 : ℕ) : ℝ≥0)⁻¹) ^ k`. -/
theorem le_succProbability_undeniableConfirmMultiRun_zeroForger (n : ℕ) (d : F.Desc)
    (x : ZMod (F.order d)) (k : ℕ) (st : List Bool) :
    (((F.order d - 1 : ℕ) : ℝ≥0)⁻¹) ^ k ≤
      Game.succProbability (ProbComp.eval
        (F.undeniableConfirmMultiRun n d (F.encode d (x • F.generator d))
          (F.encode d (F.generator d)) (F.encode d 0)
          (F.undeniableConfirmMultiZeroForgerSigner x.val) k st)) := by
  simp only [undeniableConfirmMultiRun, F.isElem_encode, ↓reduceIte]
  exact Game.succProbability_seqMultiRun_ge _ (fun st' => by
    simpa only [undeniableConfirmMultiZeroForgerSigner, undeniableConfirmZeroForgerSigner,
      undeniableConfirmSoundGame, F.eval_undeniableConfirmChallenge, pmf_norm] using
      F.le_succProbability_undeniableConfirmSoundGame_zeroForger n d x) k st

/-- Lower-bound refutation for `succWithin_undeniableConfirmMultiRun`: any bound strictly below
`(((F.order (d n₀) - 1 : ℕ) : ℝ≥0)⁻¹) ^ (k n₀)` fails when `undeniableConfirmMultiZeroForgerSigner`
is admissible. -/
theorem not_succWithin_undeniableConfirmMultiRun_lt {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc) (x : ∀ n, ZMod (F.order (d n))) (st : ℕ → List Bool)
    {Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (F.undeniableConfirmMultiZeroForgerSigner (x n₀).val))
    (hlt : ε n₀ r₀ < (((F.order (d n₀) - 1 : ℕ) : ℝ≥0)⁻¹) ^ (k n₀)) :
    ¬ Game.SuccWithin
        (fun D n => ProbComp.eval
          (F.undeniableConfirmMultiRun n (d n)
            (F.encode (d n) (x n • F.generator (d n))) (F.encode (d n) (F.generator (d n)))
            (F.encode (d n) 0) D (k n) (st n)))
        Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (F.undeniableConfirmMultiZeroForgerSigner (x n₀).val) hw
    (hlt.trans_le
      (F.le_succProbability_undeniableConfirmMultiRun_zeroForger n₀ (d n₀) (x n₀) (k n₀) (st n₀)))

/-- Deterministic cheating signer for false disavowal soundness: responds
`(x • c₁ + g, x • c₂ + g)`, which differs from the valid confirmation response for `z = sign x m`
on every challenge and passes consistency iff the two challenge masks satisfy `a₁ = a₂`. -/
@[expose] noncomputable def undeniableDisavowCheatSigner (x : ℕ) :
    F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun (d, c₁W, c₂W) =>
    let gW := F.encode d (F.generator d)
    pure (F.add (d, F.smul (d, x, c₁W), gW), F.add (d, F.smul (d, x, c₂W), gW))

/-- For each fixed `x : ℕ`, `F.undeniableDisavowCheatSigner x` is uniform strict PPT. -/
theorem isPPTOn_undeniableDisavowCheatSigner (x : ℕ) :
    IsPPTOn (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits)
      (F.undeniableDisavowCheatSigner x) := by
  unfold undeniableDisavowCheatSigner
  have hcomp : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool =>
        let gW := F.encode p.1 (F.generator p.1)
        (F.add (p.1, F.smul (p.1, x, p.2.1), gW), F.add (p.1, F.smul (p.1, x, p.2.2), gW)))
      (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits) := by
    have _ : ComputableInPolyTime (fun _ : F.Desc × List Bool × List Bool => x)
        (encProd F.encDesc (encProd encBits encBits)) encNat := ComputableInPolyTime.const x
    fun_prop
  exact hcomp.isPPTOn

private theorem disavows_cheat_iff (d : F.Desc) (m : F.Carrier d)
    (x a₁ b₁ a₂ b₂ : ZMod (F.order d)) :
    Disavows (x • F.generator d) (sign x m) a₁ b₁ a₂ b₂
        (x • Protocols.UndeniableSig.challenge (F.generator d) m a₁ b₁ + F.generator d)
        (x • Protocols.UndeniableSig.challenge (F.generator d) m a₂ b₂ + F.generator d) ↔
      a₁ = a₂ := by
  rw [Protocols.UndeniableSig.disavows_iff_of_valid]
  have hneq (a b : ZMod (F.order d)) :
      x • Protocols.UndeniableSig.challenge (F.generator d) m a b + F.generator d -
          sign x (Protocols.UndeniableSig.challenge (F.generator d) m a b) = F.generator d := by
    change x • Protocols.UndeniableSig.challenge (F.generator d) m a b + F.generator d -
        x • Protocols.UndeniableSig.challenge (F.generator d) m a b = F.generator d
    module
  have hne (a b : ZMod (F.order d)) :
      x • Protocols.UndeniableSig.challenge (F.generator d) m a b + F.generator d ≠
        sign x (Protocols.UndeniableSig.challenge (F.generator d) m a b) := by
    intro heq
    exact F.generator_ne_zero d (((sub_eq_zero.mpr heq).symm.trans (hneq a b)).symm)
  rw [hneq, hneq, eq_comm (a := a₂ • F.generator d), (F.smul_generator_injective d).eq_iff]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hne a₁ b₁, hne a₂ b₂, h⟩⟩

/-- For every prime-order group `d`, message `m`, and secret key `x`, `undeniableDisavowCheatSigner`
falsely disavows the valid signature `sign x m` with probability at least
`((F.order d - 1 : ℕ) : ℝ≥0)⁻¹`. -/
theorem le_succProbability_undeniableDisavowSoundGame_cheat (n : ℕ) (d : F.Desc)
    (m : F.Carrier d) (x : ZMod (F.order d)) :
    ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.undeniableDisavowSoundGame n d m x
        (F.undeniableDisavowCheatSigner x.val)) := by
  have heq :
      F.undeniableDisavowSoundGame n d m x (F.undeniableDisavowCheatSigner x.val) =
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a₁ =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a₂ =>
            PMF.pure (decide ((a₁ : ZMod (F.order d)) = (a₂ : ZMod (F.order d)))) := by
    simp only [undeniableDisavowSoundGame, undeniableDisavowCheatSigner,
      F.eval_undeniableConfirmChallenge, pmf_norm, F.smul_encode, F.add_encode,
      ZMod.natCast_zmod_val, undeniableDisavowCheck_encode, disavows_cheat_iff, PMF.bind_const]
    refine PMF.bind_congr_on_support _ _ _ fun a₁ ha₁ =>
      PMF.bind_congr_on_support _ _ _ fun a₂ ha₂ => ?_
    simp only [F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha₁,
      F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha₂, ne_eq, not_false_eq_true, true_and]
  rw [heq]
  exact F.le_succProbability_pair_eq_nonzero n d

/-- Lower-bound refutation for `succWithin_undeniableDisavowSoundGame`: any bound strictly below
`((F.order (d n₀) - 1 : ℕ) : ℝ≥0)⁻¹` fails whenever `undeniableDisavowCheatSigner` is
admissible. -/
theorem not_succWithin_undeniableDisavowSound_lt {Resource : Type*}
    (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    {Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (F.undeniableDisavowCheatSigner (x n₀).val))
    (hlt : ε n₀ r₀ < ((F.order (d n₀) - 1 : ℕ) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun D n => F.undeniableDisavowSoundGame n (d n) (m n) (x n) D) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (F.undeniableDisavowCheatSigner (x n₀).val) hw
    (hlt.trans_le (F.le_succProbability_undeniableDisavowSoundGame_cheat n₀ (d n₀) (m n₀) (x n₀)))

/-- Stateless `k`-round cheating signer for false disavowal wrapping
`undeniableDisavowCheatSigner`. -/
@[expose] noncomputable def undeniableDisavowMultiCheatSigner (x : ℕ) :
    F.Desc × List Bool × List Bool × List Bool →
      ProbComp ((List Bool × List Bool) × List Bool) :=
  fun (d, _, c₁W, c₂W) =>
    let gW := F.encode d (F.generator d)
    pure ((F.add (d, F.smul (d, x, c₁W), gW), F.add (d, F.smul (d, x, c₂W), gW)), [])

/-- For each fixed `x : ℕ`, `F.undeniableDisavowMultiCheatSigner x` is uniform strict PPT. -/
theorem isPPTOn_undeniableDisavowMultiCheatSigner (x : ℕ) :
    IsPPTOn (encProd F.encDesc (encProd encBits (encProd encBits encBits)))
      (encProd (encProd encBits encBits) encBits)
      (F.undeniableDisavowMultiCheatSigner x) := by
  unfold undeniableDisavowMultiCheatSigner
  have hcomp : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × List Bool =>
        let gW := F.encode p.1 (F.generator p.1)
        ((F.add (p.1, F.smul (p.1, x, p.2.2.1), gW),
          F.add (p.1, F.smul (p.1, x, p.2.2.2), gW)), ([] : List Bool)))
      (encProd F.encDesc (encProd encBits (encProd encBits encBits)))
      (encProd (encProd encBits encBits) encBits) := by
    have _ : ComputableInPolyTime (fun _ : F.Desc × List Bool × List Bool × List Bool => x)
        (encProd F.encDesc (encProd encBits (encProd encBits encBits))) encNat :=
      ComputableInPolyTime.const x
    fun_prop
  exact hcomp.isPPTOn

/-- Over `k` sequential rounds on a valid signature `sign x m`, `undeniableDisavowMultiCheatSigner`
falsely disavows with probability at least `(((F.order d - 1 : ℕ) : ℝ≥0)⁻¹) ^ k`. -/
theorem le_succProbability_undeniableDisavowMultiRun_cheat (n : ℕ) (d : F.Desc)
    (m : F.Carrier d) (x : ZMod (F.order d)) (k : ℕ) (st : List Bool) :
    (((F.order d - 1 : ℕ) : ℝ≥0)⁻¹) ^ k ≤
      Game.succProbability (ProbComp.eval
        (F.undeniableDisavowMultiRun n d (F.encode d (x • F.generator d))
          (F.encode d m) (F.encode d (sign x m))
          (F.undeniableDisavowMultiCheatSigner x.val) k st)) := by
  simp only [undeniableDisavowMultiRun, F.isElem_encode, ↓reduceIte]
  exact Game.succProbability_seqMultiRun_ge _ (fun st' => by
    simpa only [undeniableDisavowMultiCheatSigner, undeniableDisavowCheatSigner,
      undeniableDisavowSoundGame, F.eval_undeniableConfirmChallenge, pmf_norm] using
      F.le_succProbability_undeniableDisavowSoundGame_cheat n d m x) k st

/-- Lower-bound refutation for `succWithin_undeniableDisavowMultiRun`: any bound strictly below
`(((F.order (d n₀) - 1 : ℕ) : ℝ≥0)⁻¹) ^ (k n₀)` fails whenever `undeniableDisavowMultiCheatSigner`
is admissible. -/
theorem not_succWithin_undeniableDisavowMultiRun_lt {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (st : ℕ → List Bool)
    {Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool × List Bool →
        ProbComp ((List Bool × List Bool) × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (F.undeniableDisavowMultiCheatSigner (x n₀).val))
    (hlt : ε n₀ r₀ < (((F.order (d n₀) - 1 : ℕ) : ℝ≥0)⁻¹) ^ (k n₀)) :
    ¬ Game.SuccWithin
        (fun D n => ProbComp.eval
          (F.undeniableDisavowMultiRun n (d n)
            (F.encode (d n) (x n • F.generator (d n))) (F.encode (d n) (m n))
            (F.encode (d n) (sign (x n) (m n))) D (k n) (st n)))
        Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (F.undeniableDisavowMultiCheatSigner (x n₀).val) hw
    (hlt.trans_le
      (F.le_succProbability_undeniableDisavowMultiRun_cheat n₀ (d n₀) (m n₀) (x n₀) (k n₀) (st n₀)))

/-- Non-canonical signature words are never accepted by `undeniableDisavowHonestGame`, so honest
disavowal fails with exact probability `1`. -/
theorem failProbability_undeniableDisavowHonestGame_non_isElem (n : ℕ) (d : F.Desc)
    (m : F.Carrier d) (x : ZMod (F.order d)) {zW : List Bool}
    (hnon : F.isElem (d, zW) = false) :
    Game.failProbability (F.undeniableDisavowHonestGame n d m x zW) = 1 := by
  have heq : F.undeniableDisavowHonestGame n d m x zW = PMF.pure false := by
    simp [undeniableDisavowHonestGame, F.eval_undeniableConfirmChallenge, pmf_norm,
      undeniableSignWord_encode, undeniableDisavowCheck, hnon, PMF.bind_const]
  simp [heq, Game.failProbability]

/-- Exact failure probability of `undeniableDisavowHonestGame`: under nonzero challenge sampling
(`sampleNonzeroExp`), honest two-challenge disavowal fails with probability `0` on canonical
forgeries (`F.isElem (d, zW) = true` and `zW ≠ encode d (sign x m)`) and with probability `1` on
valid signatures or non-canonical words. -/
theorem failProbability_undeniableDisavowHonestGame (n : ℕ) (d : F.Desc)
    (m : F.Carrier d) (x : ZMod (F.order d)) (zW : List Bool) :
    Game.failProbability (F.undeniableDisavowHonestGame n d m x zW) =
      if F.isElem (d, zW) && (zW != F.encode d (sign x m)) then 0 else 1 := by
  by_cases helem : F.isElem (d, zW) = true
  · by_cases hz : zW = F.encode d (sign x m)
    · subst hz
      simp only [helem, bne_self_eq_false, Bool.and_false]
      have hsucc := F.undeniableDisavowHonest_valid_eq_zero n d m x
      have hsum := Game.succProbability_add_failProbability
        (F.undeniableDisavowHonestGame n d m x (F.encode d (sign x m)))
      rwa [hsucc, zero_add] at hsum
    · simp only [helem, bne_iff_ne.mpr hz, Bool.and_true, ↓reduceIte]
      exact F.undeniableDisavowHonest_forgery_fail_eq_zero n d m x helem hz
  · have hnon : F.isElem (d, zW) = false := Bool.eq_false_iff.mpr helem
    simp only [hnon, Bool.false_and]
    exact F.failProbability_undeniableDisavowHonestGame_non_isElem n d m x hnon

end SoundnessRefutations

/-! ### Concrete no-oracle unforgeability under `WithinWordCDHControl` -/

section ConcreteUnforgeability

/-- Concrete `WithinWordCDHControl` unforgeability bound for `undeniableUUFNoOracleGame`: loses no
control budget on `A` and adds `2 / 2 ^ n` fair-coin sampling error. -/
theorem succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin
    {setup : ℕ → PMF F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH) :
    Game.SuccWithin (fun A n => F.undeniableUUFNoOracleGame setup A n)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily)
      (fun n B => εCDH n B + 2 / 2 ^ n) :=
  fun n B A hA =>
    (F.succProbability_undeniableUUFNoOracleGame_le setup A n).trans
      (add_le_add (hCDH n B A hA) le_rfl)

/-- Recover asymptotic no-oracle, random-message `UUF-NMA` unforgeability from finite-control
concrete `WithinWordCDHControl` bounds negligible along every polynomially bounded profile. -/
theorem wordCDH_undeniableUUFNoOracle_of_controlWithin {setup : ℕ → PMF F.Desc}
    {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCDH n B)
    (A : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool))
    (hA : IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits fun x => A x.1 x.2) :
    Negligible fun n => Game.succProbability (F.undeniableUUFNoOracleGame setup A n) := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  have hε := hneg B hB
  negligible using fun n =>
    F.succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin hCDH n B A (hw n)

/-- Zero-signature lower bound for `undeniableUUFNoOracleGame` using `wordZeroCDHSolver` on a
prime-order group `d`: succeeds with prob. at least `(2 * F.order d - 1) / (F.order d) ^ 2`. -/
theorem le_succProbability_undeniableUUFNoOracle_wordZeroCDHSolver (n : ℕ) (d : F.Desc) :
    ((2 * F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
      Game.succProbability
        (F.undeniableUUFNoOracleGame (fun _ => PMF.pure d)
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n) := by
  have heq :
      F.undeniableUUFNoOracleGame (fun _ => PMF.pure d)
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n =
        (ProbComp.eval (F.sampleExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            PMF.pure (decide ((a : ZMod (F.order d)) = 0 ∨ (b : ZMod (F.order d)) = 0)) := by
    have hzero (a b : ZMod (F.order d)) :
        (F.isElem (d, F.encode d 0) &&
            (some (F.encode d 0) == F.undeniableSignWord d (F.encScalar d a)
              (F.encode d (b • F.generator d)))) =
          decide (a = 0 ∨ b = 0) := by
      have h0 : (0 : F.Carrier d) = (0 : ZMod (F.order d)) • F.generator d := (zero_smul _ _).symm
      rw [F.isElem_encode, undeniableSignWord_encode, Bool.true_and, sign, smul_smul,
        Bool.eq_iff_iff, beq_iff_eq, Option.some.injEq, decide_eq_true_eq,
        (F.encode_injective d).eq_iff, h0, (F.smul_generator_injective d).eq_iff,
        eq_comm (a := (0 : ZMod (F.order d))), mul_eq_zero]
    simp only [undeniableUUFNoOracleGame, Game.withSetup,
      PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem,
      PrimeOrderGroupFamily.wordZeroCDHSolver, pmf_norm, hzero]
  rw [heq]
  exact F.le_succProbability_pair_zero_or_zero n d

/-- Lower-bound refutation for `succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin`: any
`WithinWordCDHControl` bound strictly below `(2 * F.order (d n₀) - 1) / (F.order (d n₀)) ^ 2`
fails against `wordZeroCDHSolver`. -/
theorem not_succWithin_undeniableUUFNoOracle_lt (d : ℕ → F.Desc) {n₀ : ℕ}
    {B₀ : ControlProfile} {ε : ℕ → ControlProfile → ℝ≥0}
    (hw : F.toPrimeOrderGroupFamily.WithinWordCDHControl n₀ B₀
      F.toPrimeOrderGroupFamily.wordZeroCDHSolver)
    (hlt : ε n₀ B₀ < ((2 * F.order (d n₀) - 1 : ℕ) : ℝ≥0) / (F.order (d n₀) : ℝ≥0) ^ 2) :
    ¬ Game.SuccWithin
        (fun A n => F.undeniableUUFNoOracleGame (fun m => PMF.pure (d m)) A n)
        (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) ε :=
  Game.SuccWithin.not_of_lt n₀ B₀ F.toPrimeOrderGroupFamily.wordZeroCDHSolver hw
    (hlt.trans_le (F.le_succProbability_undeniableUUFNoOracle_wordZeroCDHSolver n₀ (d n₀)))

/-- Finite-control admissibility for two-stage `WordConfirmNoOracleForger`: `A.forge` runs within
profile `B.1` on `encProd encUnary F.encWordCDHInstance` and `A.respond` runs within profile `B.2`
on `encProd encUnary encWordConfirmRespondInput`. -/
@[expose] def WithinWordConfirmNoOracleForgerControl (n : ℕ)
    (B : ControlProfile × ControlProfile) (A : WordConfirmNoOracleForger F) : Prop :=
  WithinControlProfile (encProd encUnary F.encWordCDHInstance) encWordForgeOutput n B.1
      (fun x => A.forge x.1 x.2) ∧
    WithinControlProfile (encProd encUnary encWordConfirmRespondInput) encBits n B.2
      (fun x => A.respond x.1 x.2)

/-- Every uniform strict PPT `WordConfirmNoOracleForger` admits fixed polynomially bounded
finite-control profiles `(B₁, B₂)` across all security parameters `n`. -/
theorem exists_withinWordConfirmNoOracleForgerControl_of_isPPT
    {A : WordConfirmNoOracleForger F} (hA : A.IsPPT) :
    ∃ B : ControlProfile × ControlProfile,
      PolynomiallyBounded B.1.profile ∧ PolynomiallyBounded B.2.profile ∧
        ∀ n, F.WithinWordConfirmNoOracleForgerControl n B A := by
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact ⟨(B₁, B₂), hB₁, hB₂, fun n => ⟨hw₁ n, hw₂ n⟩⟩

/-- **Genuine finite-control lift for `WordConfirmNoOracleForger.toWordCDH`**: fixed reduction
overheads `(kGlue, sGlue, c, d)` independent of `A`, `B`, and `n` lift any stage-1
`WithinWordConfirmNoOracleForgerControl` bound `B.1` to `WithinWordCDHControl` at
`ControlTime.wrapControlProfile kGlue sGlue c d B.1`. -/
theorem exists_withinWordCDHControl_toWordCDH :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile × ControlProfile) (A : WordConfirmNoOracleForger F),
        F.WithinWordConfirmNoOracleForgerControl n B A →
        F.toPrimeOrderGroupFamily.WithinWordCDHControl n
          (wrapControlProfile kGlue sGlue c d B.1) A.toWordCDH := by
  let prep : ℕ × F.Desc × List Bool × List Bool → ℕ × WordCDHInstance F :=
    fun (n, d, pkW, mW) => (n, ⟨d, pkW, mW⟩)
  have hprep : ComputableInPolyTime prep F.toPrimeOrderGroupFamily.encWordCDHInput
      (encProd encUnary F.encWordCDHInstance) :=
    ComputableInPolyTime.of_eq fun (_, _, _, _) => by
      simp [prep, PrimeOrderGroupFamily.encWordCDHInput, encWordCDHInstance_apply]
  let post : (ℕ × WordCDHInstance F) × WordForgeOutput → List Bool := fun (_, out) => out.sigWord
  have hpost : ComputableInPolyTime post
      (encProd (encProd encUnary F.encWordCDHInstance) encWordForgeOutput) encBits := by
    fun_prop
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_wrap hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  exact (hwrap n B.1 (fun x => A.forge x.1 x.2) hA.1).congr fun x => rfl

/-- **Concrete finite-control no-oracle confirmation unforgeability bound under
`WithinWordCDHControl`**: conditional two-stage reduction lifting `WithinWordCDHControl` bounds
`εCDH` via `ControlTime.wrapControlProfile`, with glue constants hoisted before `setup` and
`εCDH`. -/
theorem succWithin_undeniableConfirmForgeNoOracleGame_of_cdhControlWithin :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {setup : ℕ → PMF F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
          (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH →
        Game.SuccWithin (fun A n => F.undeniableConfirmForgeNoOracleGame setup A n)
          F.WithinWordConfirmNoOracleForgerControl
          (fun n B =>
            εCDH n (wrapControlProfile kGlue sGlue c d B.1) +
              (∑' d', setup n d' * ((F.order d' - 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal + 4 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := F.exists_withinWordCDHControl_toWordCDH
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {_setup _εCDH} hCDH n B A hA => ?_⟩
  exact (F.succProbability_undeniableConfirmForgeNoOracleGame_le _ A n).trans
    (add_le_add (add_le_add (hCDH n _ A.toWordCDH (hmap n B A hA)) le_rfl) le_rfl)

/-- Recover asymptotic no-oracle, random-message confirmation unforgeability from finite-control
`WithinWordCDHControl` bounds negligible along every polynomially bounded step profile. -/
theorem cdh_undeniableConfirmForge_randMsg_noOracle_of_controlWithin
    {setup : ℕ → PMF F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCDH n B)
    (A : WordConfirmNoOracleForger F) (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.undeniableConfirmForgeNoOracleGame setup A n) :=
  F.toPrimeOrderGroupFamily.cdh_of_wordControlWithin hCDH hneg
    |> fun h => CDH.undeniableConfirmForge_randMsg_noOracle F h A hA

/-- Two-stage zero-signature confirmation forger: stage 1 outputs `sigWord = encode d 0` and
saves it in `stateWord`, and stage 2 replays `stateWord` as its confirmation response. -/
noncomputable def undeniableZeroConfirmForger : WordConfirmNoOracleForger F where
  forge _ inst :=
    let zeroWord := F.encode inst.groupParameters 0
    pure ⟨zeroWord, zeroWord⟩
  respond _ inp := pure inp.stateWord

/-- `F.undeniableZeroConfirmForger` is uniform strict PPT (hence realizes
`WithinWordConfirmNoOracleForgerControl` for a fixed polynomially bounded profile pair). -/
theorem isPPT_undeniableZeroConfirmForger : F.undeniableZeroConfirmForger.IsPPT := by
  refine ⟨?_, ?_⟩
  · have hd : ComputableInPolyTime (fun x : ℕ × WordCDHInstance F => x.2.groupParameters)
        (encProd encUnary F.encWordCDHInstance) F.encDesc := by fun_prop
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
    have hcomp : ComputableInPolyTime
        (fun x : ℕ × WordCDHInstance F =>
          let zeroWord := F.encode x.2.groupParameters 0
          (⟨zeroWord, zeroWord⟩ : WordForgeOutput))
        (encProd encUnary F.encWordCDHInstance) encWordForgeOutput := by fun_prop
    exact hcomp.isPPTOn
  · have hcomp : ComputableInPolyTime (fun x : ℕ × WordConfirmRespondInput => x.2.stateWord)
        (encProd encUnary encWordConfirmRespondInput) encBits := by fun_prop
    exact hcomp.isPPTOn

/-- Existential finite-control admissibility witness for `F.undeniableZeroConfirmForger`. -/
theorem exists_withinWordConfirmNoOracleForgerControl_undeniableZeroConfirmForger :
    ∃ B : ControlProfile × ControlProfile,
      PolynomiallyBounded B.1.profile ∧ PolynomiallyBounded B.2.profile ∧
        ∀ n, F.WithinWordConfirmNoOracleForgerControl n B F.undeniableZeroConfirmForger :=
  F.exists_withinWordConfirmNoOracleForgerControl_of_isPPT F.isPPT_undeniableZeroConfirmForger

/-- Zero-forgery confirmation lower bound on `d`: `undeniableZeroConfirmForger`
wins `undeniableConfirmForgeNoOracleGame` with probability at least `(2 * q - 1) / q ^ 2`. -/
theorem le_succProbability_undeniableConfirmForgeNoOracle_zero (n : ℕ) (d : F.Desc) :
    ((2 * F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
      Game.succProbability
        (F.undeniableConfirmForgeNoOracleGame (fun _ => PMF.pure d)
          F.undeniableZeroConfirmForger n) := by
  have heq :
      F.undeniableConfirmForgeNoOracleGame (fun _ => PMF.pure d)
          F.undeniableZeroConfirmForger n =
        (ProbComp.eval (F.sampleExp n d)).bind fun α =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            PMF.pure (decide ((α : ZMod (F.order d)) = 0 ∨ (b : ZMod (F.order d)) = 0)) := by
    have hcheck (α a b : ZMod (F.order d)) (ha : a ≠ 0) :
        F.undeniableConfirmCheck ⟨d, F.encode d (α • F.generator d), F.encode d 0,
            F.encScalar d a, F.encScalar d b, F.encode d 0⟩ =
          decide (α = 0 ∨ b = 0) := by
      have h0 : (0 : F.Carrier d) = (0 : ZMod (F.order d)) • F.generator d := (zero_smul _ _).symm
      rw [undeniableConfirmCheck_encode, Protocols.UndeniableSig.challenge, smul_zero, zero_add,
        smul_smul, decide_eq_decide, and_iff_right ha, h0, (F.smul_generator_injective d).eq_iff,
        eq_comm, mul_eq_zero, or_comm]
    simp only [undeniableConfirmForgeNoOracleGame, Game.withSetup, undeniableZeroConfirmForger,
      PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem,
      F.eval_undeniableConfirmChallenge, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval (F.sampleExp n d)) _)
    refine PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval (F.sampleNonzeroExp n d)) _)
    refine PMF.bind_congr_on_support _ _ _ fun a ha =>
      PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    rw [hcheck _ _ _ (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha)]
  rw [heq]
  exact F.le_succProbability_pair_zero_or_zero n d

/-- Lower-bound refutation for no-oracle confirmation unforgeability:
any bound strictly below `(2 * F.order (d n₀) - 1) / (F.order (d n₀)) ^ 2` fails against
`undeniableZeroConfirmForger`. -/
theorem not_succWithin_undeniableConfirmForgeNoOracle_lt (d : ℕ → F.Desc) {n₀ : ℕ}
    {B₀ : ControlProfile × ControlProfile}
    {ε : ℕ → ControlProfile × ControlProfile → ℝ≥0}
    (hw : F.WithinWordConfirmNoOracleForgerControl n₀ B₀ F.undeniableZeroConfirmForger)
    (hlt : ε n₀ B₀ < ((2 * F.order (d n₀) - 1 : ℕ) : ℝ≥0) / (F.order (d n₀) : ℝ≥0) ^ 2) :
    ¬ Game.SuccWithin
        (fun A n => F.undeniableConfirmForgeNoOracleGame (fun m => PMF.pure (d m)) A n)
        F.WithinWordConfirmNoOracleForgerControl ε :=
  Game.SuccWithin.not_of_lt n₀ B₀ F.undeniableZeroConfirmForger hw
    (hlt.trans_le (F.le_succProbability_undeniableConfirmForgeNoOracle_zero n₀ (d n₀)))

end ConcreteUnforgeability

/-! ### Concrete no-oracle, single-key batch invisibility under `WithinDDHControl` -/

section ConcreteBatchInvisibility

/-- Finite-control admissibility predicate for `WordBatchInvisNoOracleDistinguisher` on
`F.encWordBatchInvisNoOracleInput`. -/
abbrev WithinBatchInvisNoOracleControl (n : ℕ) (B : ControlProfile)
    (D : WordBatchInvisNoOracleDistinguisher F) : Prop :=
  WithinControlProfile F.encWordBatchInvisNoOracleInput encBool n B D

/-- **Genuine finite-control two-stage reduction lift for single-key batch invisibility**:
when `count` is computable in polynomial time (in unary), fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `D`, `B`, and `n` lift any
`WithinBatchInvisNoOracleControl` distinguisher `D` to
`WithinDDHControl F.toPrimeOrderGroupFamily` on
`singleSecretMultiDDHToDDHDistinguisher count D.toSingleSecretMultiDDH` via
`samplePrepareControlProfile`. -/
theorem exists_withinControlProfile_batchInvisToDDH {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : WordBatchInvisNoOracleDistinguisher F),
        F.WithinBatchInvisNoOracleControl n B D →
        F.toPrimeOrderGroupFamily.WithinDDHControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (F.toPrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher count
            D.toSingleSecretMultiDDH) := by
  let G := F.toPrimeOrderGroupFamily
  have hpair_ppt : IsPPTOn G.encDDHInput (encProd encBits encBits) fun x =>
      (fun p => (G.encode x.groupParameters p.1, G.encode x.groupParameters p.2)) <$>
        G.ddhFixedURerandomizeComp x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared :=
    G.isPPTOn_encode_ddhFixedURerandomizeComp
      (G.encDDHInput_secParam_polyTime .id') (G.encDDHInput_groupParameters_polyTime .id')
      (G.encDDHInput_leftPublic_polyTime .id') (G.encDDHInput_rightPublic_polyTime .id')
      (G.encDDHInput_candidateShared_polyTime .id')
  let samp : G.DDHInput → ProbComp (List (List Bool × List Bool)) := fun x =>
    OracleComp.replicate (count x.secParam)
      ((fun p => (G.encode x.groupParameters p.1, G.encode x.groupParameters p.2)) <$>
        G.ddhFixedURerandomizeComp x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared)
  have hsamp : IsPPTOn G.encDDHInput (encList (encProd encBits encBits)) samp :=
    hpair_ppt.replicate (hcount.comp (G.encDDHInput_secParam_polyTime .id'))
  let prep : G.DDHInput × List (List Bool × List Bool) → WordBatchInvisNoOracleInput F :=
    fun z => ⟨z.1.secParam, z.1.groupParameters, G.encode z.1.groupParameters z.1.leftPublic, z.2⟩
  have hprep : ComputableInPolyTime prep
      (encProd G.encDDHInput (encList (encProd encBits encBits)))
      F.encWordBatchInvisNoOracleInput := by
    have _ := G.encDDHInput_secParam_polyTime (by fun_prop :
      ComputableInPolyTime Prod.fst (encProd G.encDDHInput (encList (encProd encBits encBits)))
        G.encDDHInput)
    have _ := G.encDDHInput_groupParameters_polyTime (by fun_prop :
      ComputableInPolyTime Prod.fst (encProd G.encDDHInput (encList (encProd encBits encBits)))
        G.encDDHInput)
    have _ := G.encDDHInput_leftPublic_polyTime (by fun_prop :
      ComputableInPolyTime Prod.fst (encProd G.encDDHInput (encList (encProd encBits encBits)))
        G.encDDHInput)
    exact F.encWordBatchInvisNoOracleInput_mk_polyTime
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD => ?_⟩
  refine (hwrap n B D hD).congr fun x => ?_
  simp only [samp, prep, PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher,
    WordBatchInvisNoOracleDistinguisher.toSingleSecretMultiDDH, OracleComp.replicate_map,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  rfl

/-- **Concrete finite-control single-key, no-oracle, random-message batch invisibility under
`WithinDDHControl`**: whenever `count` is polynomial time in unary, fixed reduction overheads
`(kGlue, sGlue, c, dGlue)` independent of `setup`, `εDDH`, `D`, and `n` lift `εDDH` via
`samplePrepareControlProfile`, with explicit inverse-order and `(2 + 7 * count n) / 2 ^ n`
error. -/
theorem indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle_of_ddhControlWithin
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.toPrimeOrderGroupFamily.ddhRealGame setup)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
          (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH →
        Game.IndistinguishableWithin
          (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count)
          (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count)
          F.WithinBatchInvisNoOracleControl
          fun n B =>
            εDDH n (samplePrepareControlProfile kGlue sGlue c dGlue B) +
              (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
              (2 + 7 * count n : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    F.exists_withinControlProfile_batchInvisToDDH hcount
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun {_setup _εDDH} hDDH n B D hD => ?_⟩
  exact (F.advantage_undeniableBatchInvisSingleKeyNoOracle_le_ddh _ count D n).trans
    (add_le_add (add_le_add (hDDH n _ _ (hmap n B D hD)) le_rfl) le_rfl)

/-- Recover asymptotic single-key, no-oracle, random-message batch invisibility from finite-control
`WithinDDHControl` bounds negligible along every polynomially bounded `ControlProfile`. -/
theorem ddh_undeniableBatchInvis_singleKey_randMsg_noOracle_of_controlWithin
    {setup : ℕ → PMF F.Desc} {count : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDDH n B)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (D : WordBatchInvisNoOracleDistinguisher F) (hD : D.IsPPT) :
    Negligible fun n =>
      Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) := by
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, hind⟩ :=
    F.indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle_of_ddhControlWithin hcount
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  have hε :=
    hneg (samplePrepareControlProfile kGlue sGlue c dGlue B)
      (polynomiallyBounded_samplePrepareSteps hB)
  have hord := (PrimeOrderGroupFamily.ddh_of_controlWithin
    (F := F.toPrimeOrderGroupFamily) hDDH hneg).negligible_expected_inv_order
  have hpb : Turing.MultiTapeTM.PolyBounded (fun a => a) (fun a => count a) := by
    simpa only [encUnary_apply, List.length_replicate] using hcount.polyBounded_length
  have hcountPB : PolynomiallyBounded count := hpb.polynomiallyBounded
  have hcnt : Negligible fun n => (2 + 7 * count n : ℝ≥0) / 2 ^ n :=
    Negligible.polynomiallyBoundedNNReal_div
      ((PolynomiallyBoundedNNReal.const 2).add
        ((PolynomiallyBoundedNNReal.const 7).mul (PolynomiallyBoundedNNReal.natCast hcountPB)))
      negligible_inv_two_pow
  negligible using fun n => hind hDDH n B D (hw n)

end ConcreteBatchInvisibility

/-! ### Sharp `0` vs `1` batch-count boundary and zero-pair order barrier -/

section BatchInvisRefutations

/-- Sharp `count n = 0` boundary: when no `(m, z)` pairs are sampled, real and random batch
invisibility games coincide and every (even unbounded) distinguisher has advantage `0`. -/
theorem advantage_undeniableBatchInvisSingleKeyNoOracle_count_zero (setup : ℕ → PMF F.Desc)
    {count : ℕ → ℕ} {n : ℕ} (hc : count n = 0)
    (D : WordBatchInvisNoOracleDistinguisher F) :
    Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
      (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) = 0 := by
  have heq :
      F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n =
        F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n := by
    simp [undeniableBatchInvisSingleKeyNoOracleRealGame,
      undeniableBatchInvisSingleKeyNoOracleRandGame, hc]
  simp [heq]

/-- Input-reading uniform strict-PPT batch distinguisher that inspects the first pair `(mW, zW)`
(if present) and tests `mW = encode d 0 ∧ zW = encode d 0`: occurs with probability `≈ q⁻¹` in
the real game (since `x • 0 = 0`) and `≈ q⁻²` in the random game. -/
noncomputable def undeniableBatchZeroPairDistinguisher :
    WordBatchInvisNoOracleDistinguisher F := fun input =>
  let zW0 := F.encode input.groupParameters 0
  pure (decide (input.pairs.head? = some (zW0, zW0)))

/-- `F.undeniableBatchZeroPairDistinguisher` is uniform strict PPT. -/
theorem isPPT_undeniableBatchZeroPairDistinguisher :
    F.undeniableBatchZeroPairDistinguisher.IsPPT := by
  unfold undeniableBatchZeroPairDistinguisher
  have hlhs : ComputableInPolyTime
      (fun x : WordBatchInvisNoOracleInput F => x.pairs.head?)
      F.encWordBatchInvisNoOracleInput (encSilentOption (encProd encBits encBits)) :=
    (ComputableInPolyTime.head? (encProd encBits encBits)).comp (by realize_ppt)
  have hrhs : ComputableInPolyTime
      (fun x : WordBatchInvisNoOracleInput F =>
        some (F.encode x.groupParameters 0, F.encode x.groupParameters 0))
      F.encWordBatchInvisNoOracleInput (encSilentOption (encProd encBits encBits)) := by
    have hd : ComputableInPolyTime (fun x : WordBatchInvisNoOracleInput F => x.groupParameters)
        F.encWordBatchInvisNoOracleInput F.encDesc := by realize_ppt
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
    realize_ppt
  exact (hlhs.decide_eq' hrhs).isPPTOn

/-- Existential finite-control admissibility witness for
`F.undeniableBatchZeroPairDistinguisher`. -/
theorem exists_withinBatchInvisNoOracleControl_zeroPair :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, F.WithinBatchInvisNoOracleControl n B F.undeniableBatchZeroPairDistinguisher :=
  exists_withinControlProfile_of_isPPTOn F.isPPT_undeniableBatchZeroPairDistinguisher

private theorem eval_batchZeroPair_real (n : ℕ) (d : F.Desc) {count : ℕ → ℕ} (hc : 1 ≤ count n) :
    F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun _ => PMF.pure d) count
        F.undeniableBatchZeroPairDistinguisher n =
      ((ProbComp.eval (F.sampleExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))).map fun y : ZMod (F.order d) => decide (y = 0) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : count n ≠ 0)
  have htest (α y : ZMod (F.order d)) :
      decide (((F.encode d (y • F.generator d), (F.undeniableSignWord d (F.encScalar d α)
          (F.encode d (y • F.generator d))).getD []) = (F.encode d 0, F.encode d 0))) =
        decide (y = 0) := by
    rw [undeniableSignWord_encode, Option.getD_some, sign, smul_smul, decide_eq_decide,
      Prod.mk.injEq, ← zero_smul (ZMod (F.order d)) (F.generator d)]
    simp only [(F.encode_injective d).eq_iff, (F.smul_generator_injective d).eq_iff, mul_eq_zero]
    exact ⟨And.left, fun hy => ⟨hy, Or.inr hy⟩⟩
  simp only [undeniableBatchInvisSingleKeyNoOracleRealGame, Game.withSetup,
    PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem,
    undeniableBatchZeroPairDistinguisher, hm, OracleComp.replicate_succ, List.map_cons,
    List.head?_cons, Option.some.injEq, pmf_norm, htest, PMF.bind_const, PMF.map_comp]
  rfl

private theorem eval_batchZeroPair_rand (n : ℕ) (d : F.Desc) {count : ℕ → ℕ} (hc : 1 ≤ count n) :
    F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun _ => PMF.pure d) count
        F.undeniableBatchZeroPairDistinguisher n =
      (ProbComp.eval (F.sampleExp n d)).bind fun y =>
        (ProbComp.eval (F.sampleExp n d)).bind fun w =>
          PMF.pure (decide ((y : ZMod (F.order d)) = 0 ∧ (w : ZMod (F.order d)) = 0)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : count n ≠ 0)
  have htest (y w : ZMod (F.order d)) :
      decide (((F.encode d (y • F.generator d), F.encode d (w • F.generator d)) =
          (F.encode d 0, F.encode d 0))) =
        decide (y = 0 ∧ w = 0) := by
    have h0 : (0 : F.Carrier d) = (0 : ZMod (F.order d)) • F.generator d := (zero_smul _ _).symm
    rw [decide_eq_decide, Prod.mk.injEq, h0, (F.encode_injective d).eq_iff,
      (F.encode_injective d).eq_iff, (F.smul_generator_injective d).eq_iff,
      (F.smul_generator_injective d).eq_iff]
  simp only [undeniableBatchInvisSingleKeyNoOracleRandGame, Game.withSetup,
    PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem,
    undeniableBatchZeroPairDistinguisher, hm, OracleComp.replicate_succ,
    List.head?_cons, Option.some.injEq, pmf_norm, htest, PMF.bind_const]

/-- Lower bound on any prime-order group `d` for `undeniableBatchZeroPairDistinguisher` when
`1 ≤ count n`: advantage is at least `(F.order d - 1) / (F.order d) ^ 2` (`1 / 4` for
`order = 2`, witnessing the `1 / q` order barrier without bias slack). -/
theorem advantage_undeniableBatchInvisSingleKeyNoOracle_zeroPair_ge (n : ℕ) (d : F.Desc)
    {count : ℕ → ℕ} (hc : 1 ≤ count n) :
    ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
      Game.advantage
        (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun _ => PMF.pure d) count
          F.undeniableBatchZeroPairDistinguisher n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun _ => PMF.pure d) count
          F.undeniableBatchZeroPairDistinguisher n) := by
  let q := F.order d
  let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
  let p : ℝ≥0 := (μ 0).toNNReal
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hq1 : 1 ≤ q := (F.prime_order d).one_le
  have hμp : μ 0 = (p : ℝ≥0∞) := (ENNReal.coe_toNNReal (PMF.apply_ne_top μ 0)).symm
  obtain ⟨hp_lo, hp_hi⟩ := F.sampleExp_zero_bounds n d
  have hreal_succ : Game.succProbability (F.undeniableBatchInvisSingleKeyNoOracleRealGame
      (fun _ => PMF.pure d) count F.undeniableBatchZeroPairDistinguisher n) = p := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, F.eval_batchZeroPair_real n d hc,
      PMF.map_decide_eq_apply_true]
    exact hμp
  have hrand_succ : Game.succProbability (F.undeniableBatchInvisSingleKeyNoOracleRandGame
      (fun _ => PMF.pure d) count F.undeniableBatchZeroPairDistinguisher n) = p * p := by
    have hrand_eq :
        F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun _ => PMF.pure d) count
            F.undeniableBatchZeroPairDistinguisher n =
          μ.bind fun y : ZMod q => μ.bind fun w : ZMod q =>
            PMF.pure (decide (y = 0) && decide (w = 0)) := by
      rw [F.eval_batchZeroPair_rand n d hc]
      simp only [μ, PMF.bind_map, Function.comp_def, Bool.decide_and]
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, hrand_eq,
      PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true, hμp, ENNReal.coe_mul]
  rw [← NNReal.coe_le_coe, Game.coe_advantage, hreal_succ, hrand_succ, NNReal.coe_mul,
    NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub hq1]
  push_cast
  have hp_loR : (q : ℝ)⁻¹ ≤ (p : ℝ) := by exact_mod_cast hp_lo
  have hp_hiR : (p : ℝ) ≤ 1 - (q : ℝ)⁻¹ := by
    have h1 : (p : ℝ) ≤ ((1 - (q : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by exact_mod_cast hp_hi
    rwa [NNReal.coe_sub (inv_le_one_of_one_le₀ (by exact_mod_cast hq1)),
      NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast] at h1
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hid : ((q : ℝ) - 1) / (q : ℝ) ^ 2 = (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) := by field_simp
  rw [hid]
  exact (le_abs_self _).trans' (by nlinarith)

/-- Refutes any concrete batch-invisibility `WithinBatchInvisNoOracleControl` bound strictly below
`(q - 1) / q ^ 2` on a deterministic group `d n₀` whenever `1 ≤ count n₀`. -/
theorem not_indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle_lt
    (d : ℕ → F.Desc) (count : ℕ → ℕ) {n₀ : ℕ} {B₀ : ControlProfile}
    {ε : ℕ → ControlProfile → ℝ≥0} (hc : 1 ≤ count n₀)
    (hw : F.WithinBatchInvisNoOracleControl n₀ B₀ F.undeniableBatchZeroPairDistinguisher)
    (hlt : ε n₀ B₀ < ((F.order (d n₀) - 1 : ℕ) : ℝ≥0) / (F.order (d n₀) : ℝ≥0) ^ 2) :
    ¬ Game.IndistinguishableWithin
        (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun m => PMF.pure (d m)) count)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun m => PMF.pure (d m)) count)
        F.WithinBatchInvisNoOracleControl ε :=
  Game.IndistinguishableWithin.not_of_lt n₀ B₀ F.undeniableBatchZeroPairDistinguisher hw
    (hlt.trans_le (F.advantage_undeniableBatchInvisSingleKeyNoOracle_zeroPair_ge n₀ (d n₀) hc))

/-- Constant-group non-invisibility refutation: on any fixed group `d₀` with `1 ≤ count n`
infinitely often, `undeniableBatchZeroPairDistinguisher` prevents negligible batch invisibility. -/
theorem not_undeniableBatchInvis_const (d₀ : F.Desc) {count : ℕ → ℕ}
    (hc : ∃ᶠ n in Filter.atTop, 1 ≤ count n) :
    ¬ (∀ D : WordBatchInvisNoOracleDistinguisher F, D.IsPPT →
        Negligible fun n =>
          Game.advantage
            (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun _ => PMF.pure d₀) count D n)
            (F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun _ => PMF.pure d₀)
              count D n)) := by
  intro hall
  have hpos : (((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2) ≠ 0 := by
    have hqsub : 0 < F.order d₀ - 1 := Nat.sub_pos_of_lt (F.prime_order d₀).one_lt
    have hq2 := (F.prime_order d₀).two_le
    positivity
  exact not_negligible_of_frequently_ge hpos
    (hc.mono fun n hn =>
      F.advantage_undeniableBatchInvisSingleKeyNoOracle_zeroPair_ge n d₀ hn)
    (hall F.undeniableBatchZeroPairDistinguisher F.isPPT_undeniableBatchZeroPairDistinguisher)

end BatchInvisRefutations

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
