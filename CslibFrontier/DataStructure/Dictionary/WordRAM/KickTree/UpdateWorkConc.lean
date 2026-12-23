/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Bucket-Rebuild Work for Salted `k`-Kick Trees

Final pure probability layer of the STOC 2022 `k`-kick tree concentration stack tracked in #5186
(no `Memory.Prog` compilation, no `n_max ≤ U` universe assumption). Building atop
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc`, this module establishes
`O(1)` expected bucket-rebuild work bounds under single-seed resampling:

1. **Subset-supremum work primitive**: `bktSubWork` and `le_bktSubWork`.
2. **Single-bucket expected salt trials**: `expect_minValidSalt_succ_le` (`≤ 3`).
3. **Zone-1 & Zone-2 expected rebuild work**: `expect_sPrefUpdateWork_z2Cap_le` (`≤ 13500`),
   `expect_sPrefUpdateWork_le` (`≤ 13500`), and `expect_z2UpdateWork_le` (`≤ 160`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Subset-supremum work primitive & single-bucket expected trials -/

/-- Worst-case `(#B') ^ 3 * (kickMinValidSalt B' + 1)` across all multi-item subsets `B' ⊆ B`
(`2 ≤ #B'`). -/
@[expose] noncomputable def bktSubWork (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) : ℕ :=
  (B.powerset.filter fun B' => 2 ≤ #B').sup fun B' =>
    (#B') ^ 3 * (kickMinValidSalt c U n_max j θ B' + 1)

/-- Any multi-item subset `B' ⊆ B` (`2 ≤ #B'`) has `(#B') ^ 3 * (kickMinValidSalt B' + 1)` bounded
by `bktSubWork B`. -/
theorem le_bktSubWork {c U n_max : ℕ} (j : Fin 32) (θ : KickSeedPrefix c U n_max 32)
    {B' B : Finset (Fin U)} (hsub : B' ⊆ B) (h2 : 2 ≤ #B') :
    (#B') ^ 3 * (kickMinValidSalt c U n_max j θ B' + 1) ≤ bktSubWork c U n_max j θ B := by
  unfold bktSubWork
  exact Finset.le_sup
    (f := fun B' => (#B') ^ 3 * (kickMinValidSalt c U n_max j θ B' + 1))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, h2⟩)

private theorem goodTop_fail_meas_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    (PMF.uniformOfFintype (Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
        DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))).toOuterMeasure
      {p | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W p.1 p.2} ≤
      1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  let e := BitPackedDoubleTabulation.Seed.equivTopBot
    (w₀ := SuccinctWhp.w0Whp U) (c_tab := cTabKick c) (d := dTabKick c)
    (b_char := SuccinctWhp.bCharWhp n_max) (M_out := SuccinctWhp.bCharWhp n_max)
  have hmap : (PMF.uniformOfFintype (SingleKickSeed c U n_max)).map (Prod.fst ∘ e) =
      PMF.uniformOfFintype _ := by
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]
    exact Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  exact (toOuterMeasure_not_goodTop_single_le hth W hW).trans_eq (by
    push_cast
    rfl)

open Classical in
private theorem goodTop_fail_expect_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    𝔼 p : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
        DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max),
      (if ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W p.1 p.2 then (1 : ℝ) else 0) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  set Bad : Set (Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
      DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)) :=
    {p | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) W p.1 p.2}
  rw [Fintype.expect_boole, Finset.dens_eq_card_div_card]
  push_cast
  have htoReal : ((Finset.univ.filter (· ∈ Bad)).card : ℝ) / Fintype.card _ =
      ((PMF.uniformOfFintype _).toOuterMeasure Bad).toReal :=
    (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal Bad).symm
  change ((Finset.univ.filter (· ∈ Bad)).card : ℝ) / Fintype.card _ ≤ _
  rw [htoReal]
  exact (ENNReal.toReal_mono (by simp [hn_pos.ne']) (goodTop_fail_meas_le hth W hW)).trans_eq
    (by simp)

private theorem expect_seed_bad_top_fib {P B : Type*} [Fintype B] [Nonempty B] (g : P × B → ℝ)
    (Good : P → Prop) [DecidablePred Good] {G_max B_good : ℝ}
    (hB_nn : 0 ≤ B_good) (hg_le : ∀ s, g s ≤ G_max)
    (hgood : ∀ p, Good p → 𝔼 t2 : B, g (p, t2) ≤ B_good) (p : P) :
    (𝔼 t2 : B, g (p, t2)) ≤ B_good + (if ¬ Good p then G_max else 0) := by
  by_cases hp : Good p
  · simp only [hp, not_true_eq_false, ↓reduceIte, add_zero]
    exact hgood p hp
  · simp only [hp, not_false_eq_true, ↓reduceIte]
    exact ((Finset.expect_le_expect fun t2 _ => hg_le (p, t2)).trans_eq
      (Fintype.expect_const G_max)).trans (le_add_of_nonneg_left hB_nn)

private theorem expect_seed_bad_top_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max)
    (g : SingleKickSeed c U n_max → ℝ) {G_max B_good : ℝ}
    (hB_nn : 0 ≤ B_good) (hG_nn : 0 ≤ G_max) (hg_le : ∀ s, g s ≤ G_max)
    (hG_bound : G_max ≤ 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))
    (hgood : ∀ (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
      (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)),
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) W α t1 →
      𝔼 t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max), g ⟨α, t1, t2⟩ ≤ B_good) :
    𝔼 s : SingleKickSeed c U n_max, g s ≤ B_good + 1 := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let e := BitPackedDoubleTabulation.Seed.equivTopBot
    (w₀ := SuccinctWhp.w0Whp U) (c_tab := cTabKick c) (d := dTabKick c)
    (b_char := SuccinctWhp.bCharWhp n_max) (M_out := SuccinctWhp.bCharWhp n_max)
  let Good (p : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
      DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)) : Prop :=
    BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) W p.1 p.2
  have hbad_r := goodTop_fail_expect_le hth W hW
  have hden_pos : (0 : ℝ) < 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4) := by positivity
  calc 𝔼 s : SingleKickSeed c U n_max, g s
      = 𝔼 p, 𝔼 t2, g (e.symm (p, t2)) := by
        rw [Fintype.expect_equiv e _ (fun q => g (e.symm q))
          (fun s => by simp only [Equiv.symm_apply_apply]), Fintype.expect_prod_type]
    _ ≤ 𝔼 p, (B_good + (if ¬ Good p then G_max else 0)) :=
        Finset.expect_le_expect fun p _ => expect_seed_bad_top_fib (fun q => g (e.symm q)) Good
          hB_nn (fun q => hg_le _) (fun q hq => hgood q.1 q.2 hq) p
    _ = B_good + G_max * 𝔼 p, (if ¬ Good p then (1 : ℝ) else 0) := by
        rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.mul_expect]
        congr 1
        refine Finset.expect_congr rfl fun p _ => ?_
        split_ifs <;> simp
    _ ≤ B_good + G_max * (1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by gcongr
    _ ≤ B_good + 1 := by
        gcongr
        rwa [mul_one_div, div_le_one hden_pos]

private theorem sMaxKick_succ_le_bound {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    ((sMaxKick c n_max + 1 : ℕ) : ℝ) ≤ 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4) := by
  have hsmax : sMaxKick c n_max ≤ (slabScale n_max) ^ 12 :=
    (Nat.mul_le_mul (cEff_add_le_slabScale hth) (SuccinctWhp.log_le_scaleWhp n_max)).trans
      ((sq _).symm.trans_le (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)))
  have hL12 := slabScale_pow12_le_nMax hth
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hpow_n : n_max ≤ n_max ^ (SuccinctWhp.cEff c + 4) := Nat.le_self_pow (by omega) n_max
  exact_mod_cast (by omega : sMaxKick c n_max + 1 ≤ 256 * n_max ^ (SuccinctWhp.cEff c + 4))

private theorem salt_goodTop_kWise_on {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (B : Finset (Fin U)) (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) (B.image toW0) α t1) :
    IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (p : Fin (sMaxKick c n_max) × B) =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) ⟨α, t1, t2⟩
          (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩, toW0 p.2.val)) := by
  have hsalted := evalSalted_goodTop_kWise hth (two_mul_sMaxKick_le_kIndepKick hth) _ hp
  let emb : Fin (sMaxKick c n_max) × B ↪
      Fin (2 ^ SuccinctWhp.bCharWhp n_max) × (B.image toW0) :=
    ⟨fun p => (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩,
        ⟨toW0 p.2.val, Finset.mem_image_of_mem _ p.2.property⟩),
      fun _ _ h => Prod.ext (Fin.ext (congrArg (fun q => q.1.val) h))
        (Subtype.ext (Fin.ext (congrArg (fun q => q.2.val.val) h)))⟩
  exact hsalted.comp (e := emb) emb.injective

private theorem image_toW_card_le_eight_nMax {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (B : Finset (Fin U)) (hB_cap : #B ≤ z2CapKick c n_max) :
    #(B.image (toW0 (U := U))) ≤ 8 * n_max := by
  have hz := z2CapKick_le_slabScale_sq hth
  have hl12 := slabScale_pow12_le_nMax hth
  have hl2 : (slabScale n_max) ^ 2 ≤ (slabScale n_max) ^ 12 :=
    Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
  exact Finset.card_image_le.trans (by omega)

private theorem kickFullSaltHash_update_evalSalted {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (sd : SingleKickSeed c U n_max)
    (s : Fin (sMaxKick c n_max)) (u : Fin U) :
    BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) sd
        (⟨s.val, s.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩, toW0 u) =
      kickFullSaltHash c U n_max j (Function.update θ₀ j sd) (s.val, u) := by
  apply Fin.ext
  simp only [kickFullSaltHash]
  rw [evalSingleSeed_eq_evalSalted j (Function.update θ₀ j sd)
      (s.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)) (w := u.val) (toW0 u).isLt,
    Function.update_self, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Fin.isLt _)]
  rfl

private theorem sup_salt_kWise_on {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) (B.image toW0) α t1) :
    IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (p : Fin (sMaxKick c n_max) × B) =>
        kickFullSaltHash c U n_max j (Function.update θ₀ j ⟨α, t1, t2⟩) (p.1.val, p.2.val)) := by
  convert salt_goodTop_kWise_on hth B α t1 hp using 1
  ext t2 ⟨s, u⟩
  exact congrArg Fin.val (kickFullSaltHash_update_evalSalted hth j θ₀ ⟨α, t1, t2⟩ s u.val).symm

/-- **Expected single-bucket salted search trials (`≤ 3`)**: holding all seeds other than `j`
fixed at `θ₀`, for any bucket `B` (`#B ≤ z2CapKick c n_max`), the expected trial count
`kickMinValidSalt ... B + 1` over `Seed j` is at most `3`. -/
theorem expect_minValidSalt_succ_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) :
    𝔼 sd : SingleKickSeed c U n_max,
      ((kickMinValidSalt c U n_max j (Function.update θ₀ j sd) B + 1 : ℕ) : ℝ) ≤ 3 := by
  classical
  refine (expect_seed_bad_top_le hth (B.image toW0) (image_toW_card_le_eight_nMax hth B hB_cap)
    (fun sd => ((kickMinValidSalt c U n_max j (Function.update θ₀ j sd) B + 1 : ℕ) : ℝ))
    (B_good := 2) (G_max := ((sMaxKick c n_max + 1 : ℕ) : ℝ))
    (by norm_num) (by positivity)
    (fun sd => by exact_mod_cast Nat.add_le_add_right (minValidSalt_le _ B (sMaxKick c n_max)) 1)
    (sMaxKick_succ_le_bound hth) fun α t1 hp => ?_).trans_eq (by norm_num)
  let H (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (p : ℕ × B) : Fin (2 ^ bktTableExp (#B)) :=
    maskSaltHash (bktTableExp (#B))
      (kickFullSaltHash c U n_max j (Function.update θ₀ j ⟨α, t1, t2⟩)) (p.1, p.2.val)
  have hh_H : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t2 (p : Fin (sMaxKick c n_max) × B) => H t2 (p.1.val, p.2)) :=
    (sup_salt_kWise_on hth j θ₀ B α t1 hp).maskLowBits (bktTableExp_cap_cond hth hB_cap).1
  let B' : Finset B := Finset.univ
  have havg := avg_minValidSalt_succ_le_two hh_H B'
    (by
      rw [Fintype.card_fin]
      simpa only [B', Finset.card_univ, Fintype.card_coe] using
        (bktTableExp_cap_cond hth hB_cap).2)
    (by
      rw [Fintype.card_fin]
      exact Nat.two_pow_pos _)
  rw [← Fintype.expect_eq_sum_div_card] at havg
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans havg
  dsimp only [kickMinValidSalt]
  rw [minValidSalt_eq_of_scf_iff (h₂ := H t2) (B₂ := B') fun s _ =>
    ⟨fun hcf u _ v _ huv => hcf u.val u.property v.val v.property (fun h => huv (Subtype.ext h)),
     fun hcf u hu v hv huv => hcf ⟨u, hu⟩ (Finset.mem_univ _) ⟨v, hv⟩ (Finset.mem_univ _)
       (fun h => huv (congrArg Subtype.val h))⟩]

private theorem supMinValidSalt_eq_restrict {c U n_max : ℕ} (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) :
    supMinValidSalt c U n_max j θ B =
      supMinValidSaltMasked bktTableExp (fun p : ℕ × B =>
        kickFullSaltHash c U n_max j θ (p.1, p.2.val)) (Finset.univ : Finset B)
        (sMaxKick c n_max) :=
  (supMinValidSaltMasked_eq_of_bij bktTableExp _ _ Finset.univ B (sMaxKick c n_max)
    Subtype.val (fun u _ => u.property) Subtype.val_injective
    (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ _ _ => rfl)).symm

private theorem expect_sup_minValidSalt_succ_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) :
    𝔼 sd : SingleKickSeed c U n_max,
      ((supMinValidSalt c U n_max j (Function.update θ₀ j sd) B + 1 : ℕ) : ℝ) ≤ (#B : ℝ) + 3 := by
  classical
  have hW_card := image_toW_card_le_eight_nMax hth B hB_cap
  refine (expect_seed_bad_top_le hth (B.image toW0) hW_card
    (fun sd => ((supMinValidSalt c U n_max j (Function.update θ₀ j sd) B + 1 : ℕ) : ℝ))
    (B_good := (#B : ℝ) + 2) (G_max := ((sMaxKick c n_max + 1 : ℕ) : ℝ))
    (by positivity) (by positivity)
    (fun sd => by
      exact_mod_cast Nat.add_le_add_right
        (supMinValidSaltMasked_le bktTableExp _ B (sMaxKick c n_max)) 1)
    (sMaxKick_succ_le_bound hth) fun α t1 hp => ?_).trans_eq (by ring)
  let H (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (p : ℕ × B) : Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
    kickFullSaltHash c U n_max j (Function.update θ₀ j ⟨α, t1, t2⟩) (p.1, p.2.val)
  have hh_H : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t2 (p : Fin (sMaxKick c n_max) × B) => H t2 (p.1.val, p.2)) :=
    sup_salt_kWise_on hth j θ₀ B α t1 hp
  let B' : Finset B := Finset.univ
  have havg := avg_sup_minValidSalt_succ_le_add_two hh_H B' fun m _ hmB => by
    rw [show #B' = #B by simp [B']] at hmB
    exact bktTableExp_cap_cond hth (hmB.trans hB_cap)
  rw [← Fintype.expect_eq_sum_div_card, show #B' = #B by simp [B']] at havg
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans havg
  rw [supMinValidSalt_eq_restrict j (Function.update θ₀ j ⟨α, t1, t2⟩) B]

private theorem expect_split_seedAt_le_expect {c U n_max : ℕ} (j : Fin 32)
    (f g : KickSeedPrefix c U n_max 32 → ℝ)
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      𝔼 sd : SingleKickSeed c U n_max, f (Function.update θ₀ j sd) ≤
        𝔼 sd : SingleKickSeed c U n_max, g (Function.update θ₀ j sd)) :
    𝔼 θ : KickSeedPrefix c U n_max 32, f θ ≤ 𝔼 θ : KickSeedPrefix c U n_max 32, g θ := by
  classical
  let e := (Equiv.piSplitAt j (fun _ : Fin 32 => SingleKickSeed c U n_max)).trans
    (Equiv.prodComm _ _)
  let s₀ : SingleKickSeed c U n_max := Classical.arbitrary _
  rw [Fintype.expect_equiv e _ (fun q => f (e.symm q))
      (fun θ => by simp only [Equiv.symm_apply_apply]),
    Fintype.expect_equiv e _ (fun q => g (e.symm q))
      (fun θ => by simp only [Equiv.symm_apply_apply]),
    Fintype.expect_prod_type, Fintype.expect_prod_type]
  refine Finset.expect_le_expect fun rest _ => ?_
  have hupd (s : SingleKickSeed c U n_max) :
      e.symm (rest, s) = Function.update (e.symm (rest, s₀)) j s := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [e]
    · simp [e, hi]
  rw [Finset.expect_congr rfl fun s _ => congrArg f (hupd s),
    Finset.expect_congr rfl fun s _ => congrArg g (hupd s)]
  exact hfib (e.symm (rest, s₀))

private theorem expect_split_seedAt {c U n_max : ℕ} (j : Fin 32)
    (f : KickSeedPrefix c U n_max 32 → ℝ) {B : ℝ}
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      𝔼 s : SingleKickSeed c U n_max, f (Function.update θ₀ j s) ≤ B) :
    𝔼 θ : KickSeedPrefix c U n_max 32, f θ ≤ B :=
  (expect_split_seedAt_le_expect j f (fun _ => B) fun θ₀ =>
    (hfib θ₀).trans_eq (Fintype.expect_const B).symm).trans_eq (Fintype.expect_const B)

private theorem expect_salt_factor_out {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (BOf : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (Cond : KickSeedPrefix c U n_max 32 → Prop) [DecidablePred Cond]
    (hB_inv : ∀ θ sd, BOf (Function.update θ j sd) = BOf θ)
    (hC_inv : ∀ θ sd, Cond (Function.update θ j sd) ↔ Cond θ)
    (hB_bounds : ∀ θ, Cond θ → 2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      if Cond θ then (bktSubWork c U n_max j θ (BOf θ) : ℝ) else 0) ≤
      𝔼 θ : KickSeedPrefix c U n_max 32,
        if Cond θ then 3 * (#(BOf θ) : ℝ) ^ 4 else 0 := by
  refine expect_split_seedAt_le_expect j _ _ fun θ₀ => ?_
  by_cases hC : Cond θ₀
  · have hC' : ∀ sd, Cond (Function.update θ₀ j sd) := fun sd => (hC_inv θ₀ sd).mpr hC
    obtain ⟨hB2, hB_cap⟩ := hB_bounds θ₀ hC
    simp only [hB_inv θ₀, hC' _, ↓reduceIte]
    rw [Fintype.expect_const]
    have hpt (sd : SingleKickSeed c U n_max) :
        (bktSubWork c U n_max j (Function.update θ₀ j sd) (BOf θ₀) : ℝ) ≤
          (#(BOf θ₀) : ℝ) ^ 3 *
            ((supMinValidSalt c U n_max j (Function.update θ₀ j sd) (BOf θ₀) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Finset.sup_le fun B' hB' => Nat.mul_le_mul
        (Nat.pow_le_pow_left (Finset.card_le_card (Finset.mem_powerset.mp
          (Finset.mem_filter.mp hB').1)) 3)
        (Nat.add_le_add_right (Finset.le_sup (f := fun Q' =>
          minValidSalt (maskSaltHash (bktTableExp (#Q')) _) Q' (sMaxKick c n_max)) hB') 1)
    calc _ ≤ (#(BOf θ₀) : ℝ) ^ 3 *
            𝔼 sd, ((supMinValidSalt c U n_max j (Function.update θ₀ j sd)
              (BOf θ₀) + 1 : ℕ) : ℝ) :=
          (Finset.expect_le_expect fun sd _ => hpt sd).trans_eq (Finset.mul_expect _ _ _).symm
      _ ≤ (#(BOf θ₀) : ℝ) ^ 3 * ((#(BOf θ₀) : ℝ) + 3) := by
          gcongr
          exact expect_sup_minValidSalt_succ_le hth j θ₀ (BOf θ₀) hB_cap
      _ ≤ 3 * (#(BOf θ₀) : ℝ) ^ 4 := by
          cast_nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) #(BOf θ₀)) 3]
  · have hC' : ∀ sd, ¬ Cond (Function.update θ₀ j sd) := fun sd h => hC ((hC_inv θ₀ sd).mp h)
    exact le_of_eq (Finset.expect_congr rfl fun sd _ => by simp [hC' sd])

/-! ## Section 2: Fourth-moment bucket bound & Zone-1 expected rebuild work -/

private theorem z2CapKick_pow_four_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    3 * (z2CapKick c n_max : ℝ) ^ 4 ≤ 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4) := by
  have hz := z2CapKick_le_slabScale_sq hth
  have h12 := slabScale_pow12_le_nMax hth
  have h2 : 2 ≤ slabScale n_max := (cEff_add_le_slabScale hth).trans' (by omega)
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hpow_n : n_max ≤ n_max ^ (SuccinctWhp.cEff c + 4) := Nat.le_self_pow (by omega) n_max
  have h4 : (z2CapKick c n_max) ^ 4 ≤ (slabScale n_max) ^ 12 := by nat_log
  exact_mod_cast (by omega : 3 * (z2CapKick c n_max) ^ 4 ≤ 256 * n_max ^ (SuccinctWhp.cEff c + 4))

private theorem sPref_good_hmean {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U)
    (hcub_le : #{u ∈ S | facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x} ≤ 6 * cubbySize n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (x₀ : W₂) (Z_diff : Finset (Fin U))
    (hZ_sub : Z_diff ⊆ S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)
    (emb : Z_diff → {z : W₂ // z ≠ x₀})
    (hemb : ∀ u : Z_diff, (emb u).val.val = ⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey s0 s1 u.val⟩)
    (y₀ : Fin (cubbySize n_max)) :
    ∑ z ∈ Z_diff.attach.image emb, (𝔼 y : Fin (cubbySize n_max),
      if (∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
        (uSlotOf n_max u ^^^ y.val) = (uSlotOf n_max x ^^^ y₀.val)) then (1 : ℝ) else 0) ≤ 6 := by
  classical
  let K := cubbySize n_max
  have hinj_pre := (inPre01Seed_disj_and_inj hth hkey s0 s1).2
  let uSlot : Z_diff → ℕ := fun u => uSlotOf n_max u.val
  have hinj_u : ∀ u₁ ∈ Z_diff.attach, ∀ u₂ ∈ Z_diff.attach,
      emb u₁ = emb u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂ := fun u₁ _ u₂ _ hp hs =>
    Subtype.ext (hinj_pre u₁.val u₂.val
      ((hemb u₁).symm.trans ((congrArg (fun z => z.val.val) hp).trans (hemb u₂))) hs)
  let s_tgt : Fin K := ⟨uSlotOf n_max x ^^^ y₀.val,
    Nat.xor_lt_two_pow (uSlotOf_lt n_max x) y₀.isLt⟩
  have hP_eq : ∀ z, ∀ y : Fin K,
      ((∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
          (uSlotOf n_max u ^^^ y.val) = (uSlotOf n_max x ^^^ y₀.val)) ↔
        hashHitIndicator uSlot Z_diff.attach emb s_tgt z y) := fun z y => by
    dsimp only [hashHitIndicator, s_tgt, uSlot]
    refine ⟨fun ⟨u, hu, hz, hxor⟩ => ⟨⟨u, hu⟩, Finset.mem_attach _ _,
        Subtype.ext (Subtype.ext (Fin.ext ((congrArg Fin.val (hemb ⟨u, hu⟩)).trans hz))), hxor⟩,
      fun ⟨u, _, hz, hxor⟩ => ⟨u.val, u.property, (congrArg Fin.val (hemb u)).symm.trans
        (congrArg (fun z => z.val.val.val) hz), hxor⟩⟩
  rw [Finset.sum_congr rfl fun z _ =>
    Finset.expect_congr rfl fun y _ => if_congr (hP_eq z y) rfl rfl]
  have hsum := sum_expect_hashHitIndicator_eq (kExp := cubbyExp n_max) uSlot
    (fun u => uSlotOf_lt n_max u.val) Z_diff.attach emb hinj_u s_tgt
  rw [Finset.card_attach] at hsum
  refine hsum.le.trans <| (div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))).mpr ?_
  exact_mod_cast (Finset.card_le_card hZ_sub).trans hcub_le

private theorem mem_W2_of_insert {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U) (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hinPre_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x),
      (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    {u : Fin U} (hu : u ∈ insert x (S.filter fun u =>
      facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)) :
    (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂ := by
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact hx₀
  · exact hinPre_mem u hu'

private theorem sPref_diff_ne_pre {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (h : W₂ → Fin (cubbySize n_max))
    (x u : Fin U) (hne : u ≠ x)
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hu₀ : (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hxor : (uSlotOf n_max u ^^^ (h ⟨_, hu₀⟩).val) = (uSlotOf n_max x ^^^ (h ⟨_, hx₀⟩).val)) :
    inPre01Seed hs5 s0 s1 u ≠ inPre01Seed hs5 s0 s1 x := by
  intro heq
  have heq_w : (⟨⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩, hu₀⟩ : W₂) =
      ⟨⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩ :=
    Subtype.ext (Fin.ext heq)
  rw [heq_w] at hxor
  exact hne ((inPre01Seed_disj_and_inj hth hkey s0 s1).2 u x (Fin.ext heq) (by
    simpa only [uSlotOf, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using
      congrArg (· ^^^ (h ⟨_, hx₀⟩).val) hxor))

private theorem sPref_diff_sub_image {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U) (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hinPre_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x),
      (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (Z_diff : Finset (Fin U))
    (hZ_eq : Z_diff = (S.erase x |>.filter fun u =>
      facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x ∧
        inPre01Seed hs5 s0 s1 u ≠ inPre01Seed hs5 s0 s1 x))
    (emb : Z_diff → {z : W₂ // z ≠ ⟨⟨inPre01Seed hs5 s0 s1 x,
      inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩})
    (hemb : ∀ u : Z_diff, (emb u).val.val = ⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey s0 s1 u.val⟩)
    (h : W₂ → Fin (cubbySize n_max)) :
    (((insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)).attach.filter fun u =>
      (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
        inPre01Seed_lt hth hkey s0 s1 u.val⟩,
        mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
      (uSlotOf n_max x ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 x,
        inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩).val)).image Subtype.val).erase x ⊆
      (Z_diff.attach.filter fun u =>
        (uSlotOf n_max u.val ^^^ (h (emb u).val).val) =
        (uSlotOf n_max x ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 x,
          inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩).val)).image Subtype.val := by
  classical
  intro u hu
  obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
  obtain ⟨⟨u', hu'⟩, hflt, rfl⟩ := Finset.mem_image.mp huB
  obtain ⟨_, hxor⟩ := Finset.mem_filter.mp hflt
  have huS : u' ∈ S ∧ facOfSeed0 hs5 s0 u' = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u' = cLoc01Seed hs5 s0 s1 x := by
    have hm := (Finset.mem_insert.mp hu').resolve_left hne
    exact ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hne_pre := sPref_diff_ne_pre hth hkey hs5 s0 s1 W₂ h x u' hne hx₀
    (mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem hu') hxor
  have huZ : u' ∈ Z_diff := by
    rw [hZ_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, huS.1⟩, huS.2.1, huS.2.2, hne_pre⟩
  refine Finset.mem_image.mpr ⟨⟨u', huZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
  have hemb_w : (⟨⟨inPre01Seed hs5 s0 s1 u', inPre01Seed_lt hth hkey s0 s1 u'⟩,
      mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem hu'⟩ : W₂) =
      (emb ⟨u', huZ⟩).val := Subtype.ext (hemb ⟨u', huZ⟩).symm
  rw [← hemb_w]
  exact hxor

private theorem sPref_diff_attach_card_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (x₀ : W₂) (Z_diff : Finset (Fin U))
    (emb : Z_diff → {z : W₂ // z ≠ x₀})
    (hemb : ∀ u : Z_diff, (emb u).val.val = ⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey s0 s1 u.val⟩)
    (h : W₂ → Fin (cubbySize n_max)) (x : Fin U) :
    (Z_diff.attach.filter fun u => (uSlotOf n_max u.val ^^^ (h (emb u).val).val) =
      (uSlotOf n_max x ^^^ (h x₀).val)).card ≤
      #{z ∈ Z_diff.attach.image emb | ∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
        (uSlotOf n_max u ^^^ (h z.val).val) = (uSlotOf n_max x ^^^ (h x₀).val)} := by
  have hinj_pre := (inPre01Seed_disj_and_inj hth hkey s0 s1).2
  refine Finset.card_le_card_of_injOn (fun u => emb u) (fun u hu => ?_) ?_
  · obtain ⟨_, hxor⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
      u.val, u.property, (congrArg Fin.val (hemb u)).symm, hxor⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨_, hx1⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, hx2⟩ := Finset.mem_filter.mp hu₂
    have huSlot : uSlotOf n_max u₁.val = uSlotOf n_max u₂.val := by
      have hH : h (emb u₁).val = h (emb u₂).val := congrArg (fun z => h z.val) heq
      have hx12 : uSlotOf n_max u₁.val ^^^ (h (emb u₁).val).val =
          uSlotOf n_max u₂.val ^^^ (h (emb u₁).val).val := by
        rw [hx1, ← hx2, hH]
      have hc := congrArg (· ^^^ (h (emb u₁).val).val) hx12
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hc
    exact Subtype.ext (hinj_pre u₁.val u₂.val
      ((hemb u₁).symm.trans ((congrArg (fun z => z.val.val) heq).trans (hemb u₂))) huSlot)

private theorem sPref_good_card_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U) (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hinPre_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x),
      (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (Z_diff : Finset (Fin U))
    (hZ_eq : Z_diff = (S.erase x |>.filter fun u =>
      facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x ∧
        inPre01Seed hs5 s0 s1 u ≠ inPre01Seed hs5 s0 s1 x))
    (emb : Z_diff → {z : W₂ // z ≠ ⟨⟨inPre01Seed hs5 s0 s1 x,
      inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩})
    (hemb : ∀ u : Z_diff, (emb u).val.val = ⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey s0 s1 u.val⟩)
    (h : W₂ → Fin (cubbySize n_max)) :
    #{u ∈ (insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)).attach |
      (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
        inPre01Seed_lt hth hkey s0 s1 u.val⟩,
        mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
      (uSlotOf n_max x ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 x,
        inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩).val)} ≤
      1 + #{z ∈ Z_diff.attach.image emb |
        ∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
          (uSlotOf n_max u ^^^ (h z.val).val) =
          (uSlotOf n_max x ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 x,
            inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩).val)} := by
  classical
  let Zfc := insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
    cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)
  let x₀ : W₂ := ⟨⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩
  let B' : Finset (Fin U) := (Zfc.attach.filter fun u =>
    (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey s0 s1 u.val⟩,
      mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
    (uSlotOf n_max x ^^^ (h x₀).val)).image Subtype.val
  have her : #B' ≤ 1 + #(B'.erase x) := by
    have := Finset.card_sub_one_le_card_erase (s := B') (a := x)
    omega
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  exact her.trans (Nat.add_le_add_left ((Finset.card_le_card (sPref_diff_sub_image hth hkey hs5 s0
    s1 S x W₂ hx₀ hinPre_mem Z_diff hZ_eq emb hemb h)).trans (Finset.card_image_le.trans
      (sPref_diff_attach_card_le hth hkey hs5 s0 s1 W₂ x₀ Z_diff emb hemb h x))) 1)

private theorem five_le_kIndepKick (n_max : ℕ) : 4 + 1 ≤ kIndepKick n_max :=
  (by decide : 4 + 1 ≤ 2 ^ 28).trans (Nat.pow_le_pow_left (two_le_slabScale n_max) 28)

private theorem sPref_good_cond_expect_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U)
    (hcub_le : #{u ∈ S | facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x} ≤ 6 * cubbySize n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hinPre_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x),
      (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (kIndepKick n_max) H) :
    𝔼 t2 : Bot₂, (((#{u ∈ (insert x (S.filter fun u =>
        facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)).attach |
      (uSlotOf n_max u.val ^^^ (H t2 ⟨⟨inPre01Seed hs5 s0 s1 u.val,
        inPre01Seed_lt hth hkey s0 s1 u.val⟩,
        mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
      (uSlotOf n_max x ^^^ (H t2 ⟨⟨inPre01Seed hs5 s0 s1 x,
        inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩).val)} : ℕ) : ℝ) ^ 4) ≤ 4447 := by
  classical
  let K := cubbySize n_max
  let x₀ : W₂ := ⟨⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey s0 s1 x⟩, hx₀⟩
  let Z_diff := S.erase x |>.filter fun u =>
    facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x ∧
      inPre01Seed hs5 s0 s1 u ≠ inPre01Seed hs5 s0 s1 x
  let emb : Z_diff → {z : W₂ // z ≠ x₀} := fun u =>
    ⟨⟨⟨inPre01Seed hs5 s0 s1 u.val, inPre01Seed_lt hth hkey s0 s1 u.val⟩,
      hinPre_mem u.val (Finset.mem_filter.mpr
        ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp u.property).1).2,
          (Finset.mem_filter.mp u.property).2.1, (Finset.mem_filter.mp u.property).2.2.1⟩)⟩,
      fun h => (Finset.mem_filter.mp u.property).2.2.2 (congrArg (fun z => z.val.val) h)⟩
  let P (y₀ : Fin K) (z : {z : W₂ // z ≠ x₀}) (y : Fin K) : Prop :=
    ∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
      (uSlotOf n_max u ^^^ y.val) = (uSlotOf n_max x ^^^ y₀.val)
  have hmean := fun y₀ => sPref_good_hmean hth hkey hs5 s0 s1 S x hcub_le W₂ x₀ Z_diff
    (fun u hu => by
      obtain ⟨he, hf, hc, _⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp he).2, hf, hc⟩)
    emb (fun _ => rfl) y₀
  have hfib := expect_bucket_fourth_pow_fib_le (hh_ind.mono (five_le_kIndepKick n_max)) le_rfl x₀
    (Z_diff.attach.image emb) P hmean
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans (hfib.trans_eq (by norm_num))
  have hle := sPref_good_card_le hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem
    Z_diff rfl emb (fun _ => rfl) (H t2)
  gcongr

private theorem sPref_same_bucket_iff {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (θ : KickSeedPrefix c U n_max 32)
    (u x : Fin U)
    (hf : facOfSeed0 hs5 (θ 0) u = facOfSeed0 hs5 (θ 0) x)
    (hc : cLoc01Seed hs5 (θ 0) (θ 1) u = cLoc01Seed hs5 (θ 0) (θ 1) x) :
    ((encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref) ↔
      (uSlotOf n_max u ^^^ (maskSaltedSeed2 (θ 2)
        ⟨inPre01Seed hs5 (θ 0) (θ 1) u, inPre01Seed_lt hth hkey (θ 0) (θ 1) u⟩).val) =
      (uSlotOf n_max x ^^^ (maskSaltedSeed2 (θ 2)
        ⟨inPre01Seed hs5 (θ 0) (θ 1) x, inPre01Seed_lt hth hkey (θ 0) (θ 1) x⟩).val) := by
  rw [encodeKey_sPref_eq_prePerm hth θ u, encodeKey_sPref_eq_prePerm hth θ x, hf, hc]
  have hmask (v : Fin U) :
      ((((v.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
        evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) v) (cubbyExp n_max)) %
          cubbySize n_max =
      (uSlotOf n_max v ^^^ (maskSaltedSeed2 (θ 2)
        ⟨inPre01Seed hs5 (θ 0) (θ 1) v, inPre01Seed_lt hth hkey (θ 0) (θ 1) v⟩).val) := by
    have hlt : uSlotOf n_max v ^^^ (maskSaltedSeed2 (θ 2)
        ⟨inPre01Seed hs5 (θ 0) (θ 1) v,
          inPre01Seed_lt hth hkey (θ 0) (θ 1) v⟩).val < cubbySize n_max :=
      Nat.xor_lt_two_pow (uSlotOf_lt n_max v) (Fin.isLt _)
    have hev : evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) v) (cubbyExp n_max) =
        (maskSaltedSeed2 (θ 2) ⟨inPre01Seed hs5 (θ 0) (θ 1) v,
          inPre01Seed_lt hth hkey (θ 0) (θ 1) v⟩).val := by
      rw [evalSingleSeed_eq_evalSalted 2 θ (Nat.two_pow_pos _)
        (inPre01Seed_lt hth hkey (θ 0) (θ 1) v)]
      rfl
    change (uSlotOf n_max v ^^^ evalSingleSeed c U n_max 2 θ 0
        (inPre01Seed hs5 (θ 0) (θ 1) v) (cubbyExp n_max)) % cubbySize n_max = _
    rw [hev, Nat.mod_eq_of_lt hlt]
  rw [← Fin.ext_iff, (intraNREquiv c U n_max θ (facOfSeed0 hs5 (θ 0) x |||
    (cLoc01Seed hs5 (θ 0) (θ 1) x <<< SuccinctWhp.bWhp n_max))).apply_eq_iff_eq, Fin.ext_iff]
  dsimp only
  rw [hmask u, hmask x]

private theorem sPref_card_le_of_seed2_mem {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U)
    (θ₀ : KickSeedPrefix c U n_max 32) (s2 : SingleKickSeed c U n_max) :
    let θ := Function.update θ₀ 2 s2
    let Zfc := insert (xOf (θ₀ 0) (θ₀ 1)) ((SOf (θ₀ 0) (θ₀ 1)).filter fun u =>
      facOfSeed0 hs5 (θ₀ 0) u = facOfSeed0 hs5 (θ₀ 0) (xOf (θ₀ 0) (θ₀ 1)) ∧
      cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) u = cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) (xOf (θ₀ 0) (θ₀ 1)))
    ∀ v ∈ {u ∈ insert (xOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1)) |
      (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
      (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal ∧
      (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).sPref},
      v ∈ Zfc := by
  intro θ Zfc v hv
  have hθ0 : θ 0 = θ₀ 0 := by update_simp [θ]
  have hθ1 : θ 1 = θ₀ 1 := by update_simp [θ]
  obtain ⟨hv_ins, hf, hc, _⟩ := Finset.mem_filter.mp hv
  rw [hθ0, hθ1] at hv_ins
  rcases Finset.mem_insert.mp hv_ins with hvx | hvS
  · exact hvx ▸ Finset.mem_insert_self _ _
  · simp only [encodeKey_fac_eq_facOfSeed0 hs5, encodeKey_cLocal_eq_cLoc01Seed hth,
      hθ0, hθ1] at hf hc
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvS, hf, hc⟩)

private theorem sPref_card_le_of_seed2 {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)) :
    let s0 := θ₀ 0
    let s1 := θ₀ 1
    let S := SOf s0 s1
    let x := xOf s0 s1
    let Zfc := insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)
    let θ := Function.update θ₀ 2 ⟨α, t1, t2⟩
    #{u ∈ insert (xOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1)) |
        (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
        (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal ∧
        (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).sPref} ≤
      #{u ∈ Zfc.attach | (uSlotOf n_max u.val ^^^ (maskSaltedSeed2 ⟨α, t1, t2⟩
        ⟨inPre01Seed hs5 s0 s1 u.val, inPre01Seed_lt hth hkey s0 s1 u.val⟩).val) =
        (uSlotOf n_max x ^^^ (maskSaltedSeed2 ⟨α, t1, t2⟩
          ⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey s0 s1 x⟩).val)} := by
  classical
  intro s0 s1 S x Zfc θ
  have hθ0 : θ 0 = s0 := by update_simp [θ, s0]
  have hθ1 : θ 1 = s1 := by update_simp [θ, s1]
  have hθ2 : θ 2 = ⟨α, t1, t2⟩ := by update_simp [θ]
  have hmem_fn := sPref_card_le_of_seed2_mem hth hs5 SOf xOf θ₀ ⟨α, t1, t2⟩
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun u => ⟨u.val, hmem_fn u.val u.property⟩) (fun u _ => ?_)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun q => q.val) h))
  obtain ⟨_, hf, hc, hsp⟩ := Finset.mem_filter.mp u.property
  have hx01 : xOf (θ 0) (θ 1) = x := by simp only [x, hθ0, hθ1]
  have hf' : facOfSeed0 hs5 (θ 0) u.val = facOfSeed0 hs5 (θ 0) x :=
    (encodeKey_fac_eq_facOfSeed0 hs5 θ u.val).symm.trans
      (hf.trans (hx01 ▸ encodeKey_fac_eq_facOfSeed0 hs5 θ x))
  have hc' : cLoc01Seed hs5 (θ 0) (θ 1) u.val = cLoc01Seed hs5 (θ 0) (θ 1) x :=
    (encodeKey_cLocal_eq_cLoc01Seed hth θ u.val).symm.trans
      (hc.trans (hx01 ▸ encodeKey_cLocal_eq_cLoc01Seed hth θ x))
  have hxor := (sPref_same_bucket_iff hth hkey hs5 θ u.val x hf' hc').mp (hx01 ▸ hsp)
  have hpre (v : Fin U) : (⟨inPre01Seed hs5 (θ 0) (θ 1) v,
      inPre01Seed_lt hth hkey (θ 0) (θ 1) v⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) =
      ⟨inPre01Seed hs5 s0 s1 v, inPre01Seed_lt hth hkey s0 s1 v⟩ :=
    Fin.ext (congr_arg₂ (fun a b => inPre01Seed hs5 a b v) hθ0 hθ1)
  refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
  rwa [hpre u.val, hpre x, hθ2] at hxor

private theorem sPref_W2_card_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (x : Fin U) (F_set : Finset (Fin U)) (hF : #F_set ≤ 6 * cubbySize n_max)
    (toW₂ : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U)) :
    #((insert x F_set).image toW₂) ≤ 8 * n_max := by
  have hl12 := slabScale_pow12_le_nMax hth
  have hl6 := cubbySize_eq_slabScale_pow n_max
  have hl6_12 : (slabScale n_max) ^ 6 ≤ (slabScale n_max) ^ 12 :=
    Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
  have hn1 : 1 ≤ n_max := (Nat.two_pow_pos _).trans_le hth
  exact Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (by omega))

private theorem expect_ite_mul_pow4_le {Bot : Type*} [Fintype Bot]
    {P : Bot → Prop} [DecidablePred P] {f g : Bot → ℕ} {B : ℝ}
    (hg : (𝔼 t : Bot, (g t : ℝ) ^ 4) ≤ B) (hf : ∀ t, P t → f t ≤ g t) :
    (𝔼 t : Bot, if P t then 3 * (f t : ℝ) ^ 4 else 0) ≤ 3 * B := by
  have hexp3 := mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 3)
  rw [Finset.mul_expect] at hexp3
  refine (Finset.expect_le_expect fun t _ => ?_).trans hexp3
  split_ifs with hP
  · gcongr
    exact hf t hP
  · positivity

private theorem expect_ite_eq_zero_of_false {α : Type*} [Fintype α] [Nonempty α]
    {P : α → Prop} [DecidablePred P] (f : α → ℝ) (hf : ∀ x, ¬ P x) :
    (𝔼 x : α, if P x then f x else 0) = 0 :=
  (Finset.expect_congr rfl fun x _ => ite_eq_right_iff.mpr fun h => absurd h (hf x)).trans
    (Fintype.expect_const _)

private theorem sPref_bot_kWise_mask {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hsix_le_b : cubbyExp n_max ≤ SuccinctWhp.bCharWhp n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) W₂ α t1) :
    IsKWiseIndependentHash (kIndepKick n_max)
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (z : W₂) => maskSaltedSeed2 ⟨α, t1, t2⟩ z.val) :=
  ((evalSalted_goodTop_kWise hth le_rfl W₂ hp).comp (e := fun z : W₂ =>
    (⟨0, Nat.two_pow_pos _⟩, z)) (fun _ _ h => (Prod.mk.inj h).2)).maskLowBits hsix_le_b

private theorem sPref_fiber_seed2_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (hcub : #{u ∈ SOf (θ₀ 0) (θ₀ 1) |
        facOfSeed0 hs5 (θ₀ 0) u = facOfSeed0 hs5 (θ₀ 0) (xOf (θ₀ 0) (θ₀ 1)) ∧
        cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) u = cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) (xOf (θ₀ 0) (θ₀ 1))} ≤
      6 * cubbySize n_max) :
    (𝔼 s2 : SingleKickSeed c U n_max,
      (let θ := Function.update θ₀ 2 s2
       let S := SOf (θ 0) (θ 1)
       let x := xOf (θ 0) (θ 1)
       let B := {u ∈ insert x S |
          (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
          (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
          (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
       if #{u ∈ S | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
            (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal} ≤
            6 * cubbySize n_max ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         3 * (#B : ℝ) ^ 4 else 0)) ≤ 13500 := by
  classical
  have h640 := bCharWhp_ge_mul_ell hth
  have hsix_le_b : cubbyExp n_max ≤ SuccinctWhp.bCharWhp n_max := by
    unfold cubbyExp
    omega
  let s0 := θ₀ 0
  let s1 := θ₀ 1
  let S := SOf s0 s1
  let x := xOf s0 s1
  let toW₂ (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩
  let Zfc := insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
    cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)
  let W₂ := Zfc.image toW₂
  have hW₂ : #W₂ ≤ 8 * n_max := sPref_W2_card_le hth x _ hcub toW₂
  refine (expect_seed_bad_top_le hth W₂ hW₂ _ (B_good := 13341)
    (G_max := 3 * (z2CapKick c n_max : ℝ) ^ 4) (by norm_num) (by positivity)
    (fun s2 => by
      dsimp only
      split_ifs with hC
      · gcongr
        exact hC.2.2
      · positivity)
    (z2CapKick_pow_four_le hth) fun α t1 hp => ?_).trans (by norm_num)
  have hh_H := sPref_bot_kWise_mask hth hsix_le_b W₂ α t1 hp
  have hx₀ : toW₂ x ∈ W₂ := Finset.mem_image_of_mem _ (Finset.mem_insert_self x _)
  have hin_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x), toW₂ u ∈ W₂ := fun u hu =>
    Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hu)
  have hexp := sPref_good_cond_expect_le hth hkey hs5 s0 s1 S x hcub W₂ hx₀ hin_mem _ hh_H
  exact (expect_ite_mul_pow4_le hexp fun t2 _ =>
    sPref_card_le_of_seed2 hth hkey hs5 SOf xOf θ₀ α t1 t2).trans (by norm_num)

private theorem sPref_smallU_card_le_three {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hlt : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U)) (x : Fin U) :
    #{u ∈ insert x S |
      (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
      (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
      (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref} ≤ 3 := by
  let B := {u ∈ insert x S |
    (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
    (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
    (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
  let f : Fin (SuccinctWhp.numBucketsWhp n_max) :=
    ⟨(encodeKey c U n_max θ x).fac, (valid_encodeKey hth θ x).1⟩
  let cl : Fin (cubbiesPerFac n_max) :=
    ⟨(encodeKey c U n_max θ x).cLocal, (valid_encodeKey hth θ x).2.1⟩
  let r : Fin (cubbySize n_max) :=
    ⟨(encodeKey c U n_max θ x).sPref, (valid_encodeKey hth θ x).2.2.2.1⟩
  have h2 := sPrefLoad_le_two_of_lt_keyBits hth hlt θ S f cl r
  unfold sPrefLoad at h2
  have hsub : B.erase x ⊆ sPrefBucket c U n_max θ S f cl r := fun u hu => by
    obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
    obtain ⟨hu_ins, h⟩ := Finset.mem_filter.mp huB
    exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hu_ins).resolve_left hne, h⟩
  have hc2 : #(B.erase x) ≤ 2 := (Finset.card_le_card hsub).trans h2
  have := Finset.card_sub_one_le_card_erase (s := B) (a := x)
  change #B ≤ 3
  omega

private theorem sPrefUpdateWork_inv {c U n_max : ℕ}
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U) :
    let BOf (θ : KickSeedPrefix c U n_max 32) : Finset (Fin U) :=
      {u ∈ insert (xOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1)) |
        (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
        (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal ∧
        (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).sPref}
    let Cond (θ : KickSeedPrefix c U n_max 32) : Prop :=
      #{u ∈ SOf (θ 0) (θ 1) |
          (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
          (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal} ≤
        6 * cubbySize n_max ∧ 2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max
    (∀ θ sd, BOf (Function.update θ 25 sd) = BOf θ) ∧
      (∀ θ sd, Cond (Function.update θ 25 sd) ↔ Cond θ) := by
  intro BOf Cond
  have hB : ∀ θ sd, BOf (Function.update θ 25 sd) = BOf θ := fun θ sd => by
    ext u
    update_simp [BOf]
    simp only [Finset.mem_filter, Finset.mem_insert,
      encodeKey_update_eq (j := 25) (by decide) θ sd]
  refine ⟨hB, fun θ sd => ?_⟩
  update_simp [Cond]
  simp only [encodeKey_update_eq (j := 25) (by decide) θ sd]

/-- **Expected Zone-1 bucket-rebuild subset work (`z2CapKick` capacity, all `U`)**: for the
indicator-truncated (gated) work that equals `bktSubWork 25 B` when
`cubbyLoad ≤ 6 * cubbySize n_max`, `2 ≤ #B`, and `#B ≤ z2CapKick c n_max` and `0` otherwise, the
unnormalized expectation `𝔼[bktSubWork 25 B · 𝟙_{Cond}]` is at most `13500` (without dividing by
`ℙ[Cond]` or requiring `0 < ℙ[Cond]`). -/
theorem expect_sPrefUpdateWork_z2Cap_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      (let S := SOf (θ 0) (θ 1)
       let x := xOf (θ 0) (θ 1)
       let B := {u ∈ insert x S |
          (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
          (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
          (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
       if #{u ∈ S | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
            (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal} ≤
            6 * cubbySize n_max ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         (bktSubWork c U n_max 25 θ B : ℝ) else 0)) ≤ 13500 := by
  classical
  have hs5 := bkt_hs5 hth
  let BOf (θ : KickSeedPrefix c U n_max 32) : Finset (Fin U) :=
    {u ∈ insert (xOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1)) |
      (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
      (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal ∧
      (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).sPref}
  let Cond (θ : KickSeedPrefix c U n_max 32) : Prop :=
    #{u ∈ SOf (θ 0) (θ 1) |
        (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
        (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal} ≤
      6 * cubbySize n_max ∧ 2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max
  obtain ⟨hB_inv, hC_inv⟩ := sPrefUpdateWork_inv (c := c) (n_max := n_max) SOf xOf
  refine (expect_salt_factor_out hth 25 BOf Cond hB_inv hC_inv fun θ h => h.2).trans ?_
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · refine expect_split_seedAt 2 _ fun θ₀ => ?_
    by_cases hcub : #{u ∈ SOf (θ₀ 0) (θ₀ 1) |
        facOfSeed0 hs5 (θ₀ 0) u = facOfSeed0 hs5 (θ₀ 0) (xOf (θ₀ 0) (θ₀ 1)) ∧
        cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) u = cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) (xOf (θ₀ 0) (θ₀ 1))} ≤
        6 * cubbySize n_max
    · exact sPref_fiber_seed2_le hth hkey hs5 SOf xOf θ₀ hcub
    · have hnf : ∀ s2 : SingleKickSeed c U n_max, ¬ Cond (Function.update θ₀ 2 s2) := by
        intro s2 ⟨hc_le, _⟩
        apply hcub
        refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans hc_le
        update_simp
        rw [encodeKey_fac_eq_facOfSeed0 hs5, encodeKey_fac_eq_facOfSeed0 hs5,
          encodeKey_cLocal_eq_cLoc01Seed hth, encodeKey_cLocal_eq_cLoc01Seed hth]
        rfl
      exact (expect_ite_eq_zero_of_false _ hnf).le.trans (by norm_num)
  · refine (Finset.expect_le_expect fun θ _ => ?_).trans_eq (Fintype.expect_const _)
    split_ifs with hC
    · have hr3 : (#(BOf θ) : ℝ) ≤ 3 := by
        exact_mod_cast sPref_smallU_card_le_three hth (not_le.mp hkey) θ (SOf (θ 0) (θ 1))
          (xOf (θ 0) (θ 1))
      calc 3 * (#(BOf θ) : ℝ) ^ 4 ≤ 3 * (3 : ℝ) ^ 4 := by gcongr
        _ ≤ 13500 := by norm_num
    · norm_num

/-- **Expected Zone-1 bucket-rebuild subset work (`bktCapKick` capacity, all `U`)**: for the
indicator-truncated (gated) work that equals `bktSubWork 25 B` when
`cubbyLoad ≤ 6 * cubbySize n_max`, `2 ≤ #B`, and `#B ≤ bktCapKick n_max` and `0` otherwise, the
unnormalized expectation `𝔼[bktSubWork 25 B · 𝟙_{Cond}]` is at most `13500` (without dividing by
`ℙ[Cond]` or requiring `0 < ℙ[Cond]`). -/
theorem expect_sPrefUpdateWork_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      (let S := SOf (θ 0) (θ 1)
       let x := xOf (θ 0) (θ 1)
       let B := {u ∈ insert x S |
          (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
          (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
          (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
       if #{u ∈ S | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
            (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal} ≤
            6 * cubbySize n_max ∧ 2 ≤ #B ∧ #B ≤ bktCapKick n_max then
         (bktSubWork c U n_max 25 θ B : ℝ) else 0)) ≤ 13500 := by
  refine (Finset.expect_le_expect fun θ _ => ?_).trans
    (expect_sPrefUpdateWork_z2Cap_le hth SOf xOf)
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    exact h2 ⟨h1.1, h1.2.1, h1.2.2.trans (bktCapKick_le_z2CapKick hth)⟩
  · positivity
  · exact le_rfl

/-! ## Section 3: Zone-2 expected bucket-rebuild work (`O(1)` updates) -/

private theorem z2_diff_sub_image {U n_max : ℕ} (Z₂ : Finset (Fin U)) (x : Fin U)
    (facFn : Fin U → ℕ) (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (htoW : ∀ u ∈ insert x Z₂, toW0 u ∈ W₂₄)
    (Z_fac : Finset (Fin U)) (hZ_fac : Z_fac = (Z₂.erase x |>.filter fun u => facFn u = facFn x))
    (emb : Z_fac → {z : W₂₄ // z ≠ ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩})
    (hemb : ∀ u : Z_fac, (emb u).val.val.val = u.val.val)
    (h : W₂₄ → Fin (2 ^ z2SubBits n_max)) :
    (((insert x Z₂).attach.filter fun u => facFn u.val = facFn x ∧
      (h ⟨toW0 u.val, htoW u.val u.property⟩).val =
      (h ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩).val).image Subtype.val).erase x ⊆
      (Z_fac.attach.filter fun u => h (emb u).val =
        h ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩).image Subtype.val := by
  intro u hu
  obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
  obtain ⟨⟨u', hu'⟩, hflt, rfl⟩ := Finset.mem_image.mp huB
  obtain ⟨_, hf, heq⟩ := Finset.mem_filter.mp hflt
  have huZ : u' ∈ Z_fac := by
    rw [hZ_fac]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_insert.mp hu').resolve_left hne⟩, hf⟩
  refine Finset.mem_image.mpr ⟨⟨u', huZ⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
  have hemb_w : (emb ⟨u', huZ⟩).val = ⟨toW0 u', htoW u' hu'⟩ :=
    Subtype.ext (Fin.ext (hemb ⟨u', huZ⟩))
  rw [hemb_w]
  exact Fin.ext heq

private theorem z2_good_card_le {U n_max : ℕ} (Z₂ : Finset (Fin U)) (x : Fin U) (facFn : Fin U → ℕ)
    (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (htoW : ∀ u ∈ insert x Z₂, toW0 u ∈ W₂₄)
    (Z_fac : Finset (Fin U)) (hZ_fac : Z_fac = (Z₂.erase x |>.filter fun u => facFn u = facFn x))
    (emb : Z_fac → {z : W₂₄ // z ≠ ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩})
    (hemb : ∀ u : Z_fac, (emb u).val.val.val = u.val.val)
    (h : W₂₄ → Fin (2 ^ z2SubBits n_max)) :
    #{u ∈ (insert x Z₂).attach | facFn u.val = facFn x ∧
      (h ⟨toW0 u.val, htoW u.val u.property⟩).val =
      (h ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩).val} ≤
      1 + #{z ∈ Z_fac.attach.image emb |
        h z.val = h ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩} := by
  classical
  let x₀ : W₂₄ := ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩
  let B' := (insert x Z₂).attach.filter fun u => facFn u.val = facFn x ∧
    (h ⟨toW0 u.val, htoW u.val u.property⟩).val = (h x₀).val
  let B_u := B'.image Subtype.val
  have hB_u : #B_u = #B' := Finset.card_image_of_injective _ Subtype.val_injective
  have hsub := z2_diff_sub_image Z₂ x facFn W₂₄ htoW Z_fac hZ_fac emb hemb h
  have hmap : (Z_fac.attach.filter fun u => h (emb u).val = h x₀).card ≤
      #{z ∈ Z_fac.attach.image emb | h z.val = h x₀} :=
    Finset.card_le_card_of_injOn (fun u => emb u)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
        (Finset.mem_filter.mp hu).2⟩)
      (fun u₁ _ u₂ _ heq => Subtype.ext (Fin.ext
        ((hemb u₁).symm.trans ((congrArg (fun z => z.val.val.val) heq).trans (hemb u₂)))))
  have her : #B_u ≤ 1 + #(B_u.erase x) := by
    have := Finset.card_sub_one_le_card_erase (s := B_u) (a := x)
    omega
  rw [← hB_u]
  exact her.trans (Nat.add_le_add_left ((Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans hmap)) 1)

private theorem z2_good_hmean {U n_max : ℕ} (Z₂ : Finset (Fin U)) (x : Fin U) (facFn : Fin U → ℕ)
    (hfac_le : #{u ∈ Z₂ | facFn u = facFn x} ≤ 4 * (slabScale n_max) ^ 10)
    (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (x₀ : W₂₄)
    (R : Finset {z : W₂₄ // z ≠ x₀})
    (hR_sub : #R ≤ #{u ∈ Z₂ | facFn u = facFn x}) (y₀ : Fin (2 ^ z2SubBits n_max)) :
    ∑ _z ∈ R, (𝔼 y : Fin (2 ^ z2SubBits n_max), if y = y₀ then (1 : ℝ) else 0) ≤ 1 := by
  classical
  have hSB_eq : 2 ^ z2SubBits n_max = 4 * (slabScale n_max) ^ 10 := by
    unfold z2SubBits slabScale
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10]
    ring
  have hR_le : #R ≤ 2 ^ z2SubBits n_max := (hR_sub.trans hfac_le).trans_eq hSB_eq.symm
  simp only [Finset.expect_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast,
    mul_one, ← div_eq_mul_inv]
  rw [div_le_one (by positivity)]
  exact_mod_cast hR_le

private theorem z2_good_cond_expect_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {U n_max : ℕ}
    (Z₂ : Finset (Fin U)) (x : Fin U) (facFn : Fin U → ℕ)
    (hfac_le : #{u ∈ Z₂ | facFn u = facFn x} ≤ 4 * (slabScale n_max) ^ 10)
    (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (htoW : ∀ u ∈ insert x Z₂, toW0 u ∈ W₂₄)
    (H : Bot₂₄ → W₂₄ → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (kIndepKick n_max) H) :
    𝔼 t2 : Bot₂₄, (((#{u ∈ (insert x Z₂).attach | facFn u.val = facFn x ∧
      (H t2 ⟨toW0 u.val, htoW u.val u.property⟩).val =
      (H t2 ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩).val} : ℕ) : ℝ) ^ 4) ≤ 52 := by
  classical
  let SB := 2 ^ z2SubBits n_max
  let x₀ : W₂₄ := ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩
  let Z_fac := Z₂.erase x |>.filter fun u => facFn u = facFn x
  let emb : Z_fac → {z : W₂₄ // z ≠ x₀} := fun u =>
    ⟨⟨toW0 u.val, htoW u.val (Finset.mem_insert_of_mem
        (Finset.mem_erase.mp (Finset.mem_filter.mp u.property).1).2)⟩,
      fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp u.property).1).1
        (Fin.ext (congrArg (fun z => z.val.val) h))⟩
  let R : Finset {z : W₂₄ // z ≠ x₀} := Z_fac.attach.image emb
  have hR_sub : #R ≤ #{u ∈ Z₂ | facFn u = facFn x} :=
    Finset.card_image_le.trans ((Finset.card_attach (s := Z_fac)).le.trans
      (Finset.card_le_card fun u hu => by
        obtain ⟨he, hf⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp he).2, hf⟩))
  have hfib := expect_bucket_fourth_pow_fib_le (hh_ind.mono (five_le_kIndepKick n_max)) le_rfl x₀ R
    (fun (y₀ : Fin SB) (_ : {z : W₂₄ // z ≠ x₀}) (y : Fin SB) => y = y₀)
    (fun y₀ => z2_good_hmean Z₂ x facFn hfac_le W₂₄ x₀ R hR_sub y₀)
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans (hfib.trans_eq (by norm_num))
  have hle := z2_good_card_le Z₂ x facFn W₂₄ htoW Z_fac rfl emb (fun _ => rfl) (H t2)
  gcongr

private theorem z2BucketOf_eq_imp_fac_and_sub {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (u x : Fin U)
    (hb : z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ x) :
    (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
      (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) =
      (z2HashOf c U n_max θ x &&& (2 ^ z2SubBits n_max - 1)) := by
  have hpack_lt (v : Fin U) :
      (encodeKey c U n_max θ v).fac |||
        ((z2HashOf c U n_max θ v &&& (2 ^ z2SubBits n_max - 1)) <<< SuccinctWhp.bWhp n_max) <
        numZ2Buckets n_max := by
    have hf : (encodeKey c U n_max θ v).fac < 2 ^ SuccinctWhp.bWhp n_max :=
      (valid_encodeKey hth θ v).1
    have hsb := Nat.and_two_pow_sub_one_lt (z2HashOf c U n_max θ v) (z2SubBits n_max)
    rw [Nat.or_shiftLeft_eq_add_mul hf, numZ2Buckets, ← facBits_add_z2SubBits_eq hth, Nat.pow_add]
    nlinarith
  exact or_shift_inj (valid_encodeKey hth θ u).1 (valid_encodeKey hth θ x).1 (by
    simpa only [z2BucketOf, Fin.ext_iff, Nat.mod_eq_of_lt (hpack_lt u),
      Nat.mod_eq_of_lt (hpack_lt x)] using hb)

private theorem z2_evalSalted_mask_eq {c U n_max : ℕ}
    (hs3 : 3 < 2 ^ SuccinctWhp.bCharWhp n_max)
    (hsub_le_b : z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max))
    (v : Fin U) :
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) ⟨α, t1, t2⟩
      (⟨3, hs3⟩, toW0 v)).val &&& (2 ^ z2SubBits n_max - 1) =
      z2HashOf c U n_max (Function.update θ₀ 24 ⟨α, t1, t2⟩) v &&& (2 ^ z2SubBits n_max - 1) := by
  dsimp only [z2HashOf, evalSingleSeed]
  rw [Function.update_self,
    (Fin.ext (Nat.mod_eq_of_lt hs3) : (⟨3 % 2 ^ SuccinctWhp.bCharWhp n_max,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin _) = ⟨3, hs3⟩),
    (Fin.ext (Nat.mod_eq_of_lt (toW0 v).isLt) :
      (⟨v.val % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin _) =
        toW0 v)]
  simp_rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hsub_le_b)]

private theorem z2_card_le_of_seed24 {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs3 : 3 < 2 ^ SuccinctWhp.bCharWhp n_max)
    (hsub_le_b : z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2_24 : ∀ θ sd, Z2Of (Function.update θ 24 sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (Function.update θ 24 sd) = xOf θ)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) :
    let θ := Function.update θ₀ 24 ⟨α, t1, t2⟩
    let x := xOf θ₀
    let Z_fac := (Z2Of θ₀).filter fun u =>
      (encodeKey c U n_max θ₀ u).fac = (encodeKey c U n_max θ₀ x).fac
    #{u ∈ insert (xOf θ) (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ (xOf θ)} ≤
      #{u ∈ (insert x Z_fac).attach | (encodeKey c U n_max θ₀ u.val).fac =
          (encodeKey c U n_max θ₀ x).fac ∧
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) ⟨α, t1, t2⟩
          (⟨3, hs3⟩, toW0 u.val)).val &&& (2 ^ z2SubBits n_max - 1)) =
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) ⟨α, t1, t2⟩
          (⟨3, hs3⟩, toW0 x)).val &&& (2 ^ z2SubBits n_max - 1))} := by
  classical
  intro θ x Z_fac
  have hmem_fn : ∀ v ∈ {u ∈ insert (xOf θ) (Z2Of θ) |
      z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ (xOf θ)}, v ∈ insert x Z_fac := by
    intro v hv
    obtain ⟨hv_ins, hb⟩ := Finset.mem_filter.mp hv
    dsimp only [θ, x] at hv_ins hb
    rw [hZ2_24 θ₀ _, hx_24 θ₀ _] at hv_ins
    rw [hx_24 θ₀ _] at hb
    refine (Finset.mem_insert.mp hv_ins).elim
      (fun h => h ▸ Finset.mem_insert_self _ _) fun hvZ => ?_
    have hf := (z2BucketOf_eq_imp_fac_and_sub hth _ v x hb).1
    rw [encodeKey_update_eq (j := 24) (by decide) θ₀ _ v,
      encodeKey_update_eq (j := 24) (by decide) θ₀ _ x] at hf
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvZ, hf⟩)
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn
    (fun u => (⟨u.val, hmem_fn u.val u.property⟩ : ↥(insert x Z_fac)))
    (fun u _ => by
      have hu_mem := Finset.mem_filter.mp u.property
      have hb : z2BucketOf c U n_max θ u.val = z2BucketOf c U n_max θ x :=
        hu_mem.2.trans (congrArg (z2BucketOf c U n_max θ) (hx_24 θ₀ _))
      obtain ⟨hf, hsub⟩ := z2BucketOf_eq_imp_fac_and_sub hth θ u.val x hb
      dsimp only [θ] at hf
      rw [encodeKey_update_eq (j := 24) (by decide) θ₀ _ u.val,
        encodeKey_update_eq (j := 24) (by decide) θ₀ _ x] at hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf, ?_⟩
      rw [z2_evalSalted_mask_eq hs3 hsub_le_b θ₀ α t1 t2 u.val,
        z2_evalSalted_mask_eq hs3 hsub_le_b θ₀ α t1 t2 x]
      exact hsub)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun q => q.val) h))

private theorem z2_fiber_seed24_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2_24 : ∀ θ sd, Z2Of (Function.update θ 24 sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (Function.update θ 24 sd) = xOf θ)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (hfac : #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac =
      (encodeKey c U n_max θ₀ (xOf θ₀)).fac} ≤ 4 * (slabScale n_max) ^ 10) :
    (𝔼 s24 : SingleKickSeed c U n_max,
      (let θ := Function.update θ₀ 24 s24
       let x := xOf θ
       let B := {u ∈ insert x (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ x}
       if #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac} ≤
            4 * (slabScale n_max) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         3 * (#B : ℝ) ^ 4 else 0)) ≤ 160 := by
  classical
  obtain ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  let Z₂ := Z2Of θ₀
  let x := xOf θ₀
  let Z_fac := Z₂.filter fun u => (encodeKey c U n_max θ₀ u).fac = (encodeKey c U n_max θ₀ x).fac
  let W₂₄ := (insert x Z_fac).image (toW0 (U := U))
  have hW₂₄ : #W₂₄ ≤ 8 * n_max := by
    have h12 := slabScale_pow12_le_nMax hth
    have h10_12 : (slabScale n_max) ^ 10 ≤ (slabScale n_max) ^ 12 :=
      Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
    have hz_fac : #Z_fac ≤ 4 * n_max := hfac.trans (Nat.mul_le_mul_left 4 (h10_12.trans h12))
    have hn1 : 1 ≤ n_max := (Nat.two_pow_pos _).trans_le hth
    exact Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (by omega))
  refine (expect_seed_bad_top_le hth W₂₄ hW₂₄ _ (B_good := 156)
    (G_max := 3 * (z2CapKick c n_max : ℝ) ^ 4) (by norm_num) (by positivity)
    (fun s24 => by
      dsimp only
      split_ifs with hC
      · gcongr
        exact hC.2.2
      · positivity)
    (z2CapKick_pow_four_le hth) fun α t1 hp => ?_).trans (by norm_num)
  have hsalted := evalSalted_goodTop_kWise hth le_rfl W₂₄ hp
  have hh_raw := hsalted.comp (e := fun z : W₂₄ => (⟨3, hs3⟩, z))
    (fun _ _ h => (Prod.mk.inj h).2)
  have hh_sub := hh_raw.maskLowBits hsub_le_b
  have hfac' : #{u ∈ Z_fac | (encodeKey c U n_max θ₀ u).fac = (encodeKey c U n_max θ₀ x).fac} ≤
      4 * (slabScale n_max) ^ 10 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hfac
  have htoW : ∀ u ∈ insert x Z_fac, toW0 u ∈ W₂₄ := fun u hu => Finset.mem_image_of_mem _ hu
  have hexp := z2_good_cond_expect_le Z_fac x (fun u => (encodeKey c U n_max θ₀ u).fac)
    hfac' W₂₄ htoW _ hh_sub
  exact (expect_ite_mul_pow4_le hexp fun t2 _ =>
    z2_card_le_of_seed24 hth hs3 hsub_le_b Z2Of hZ2_24 xOf hx_24 θ₀ α t1 t2).trans (by norm_num)

/-- **Expected Zone-2 bucket-rebuild subset work (`≤ 160`, all `U`)**: for any `(24, 26)`-invariant
Zone-2 candidate set `Z2Of θ` and target key `xOf θ`, for the indicator-truncated (gated) work that
equals `bktSubWork 26 B` when facility load `≤ 4 * (slabScale n_max) ^ 10` and
`2 ≤ #B ≤ z2CapKick c n_max` and `0` otherwise, the unnormalized expectation
`𝔼[bktSubWork 26 B · 𝟙_{Cond}]` is at most `160` (without dividing by `ℙ[Cond]` or requiring
`0 < ℙ[Cond]`). -/
theorem expect_z2UpdateWork_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2_24 : ∀ θ sd, Z2Of (Function.update θ 24 sd) = Z2Of θ)
    (hZ2_26 : ∀ θ sd, Z2Of (Function.update θ 26 sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (Function.update θ 24 sd) = xOf θ)
    (hx_26 : ∀ θ sd, xOf (Function.update θ 26 sd) = xOf θ) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      (let x := xOf θ
       let B := {u ∈ insert x (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ x}
       if #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac} ≤
            4 * (slabScale n_max) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         (bktSubWork c U n_max 26 θ B : ℝ) else 0)) ≤ 160 := by
  classical
  let BOf (θ : KickSeedPrefix c U n_max 32) : Finset (Fin U) :=
    {u ∈ insert (xOf θ) (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ (xOf θ)}
  let Cond (θ : KickSeedPrefix c U n_max 32) : Prop :=
    #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf θ)).fac} ≤
        4 * (slabScale n_max) ^ 10 ∧
      2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max
  have hB_inv : ∀ θ sd, BOf (Function.update θ 26 sd) = BOf θ := fun θ sd => by
    ext u
    simp only [BOf, Finset.mem_filter, Finset.mem_insert, hZ2_26 θ sd, hx_26 θ sd,
      z2BucketOf_update_eq (by decide : (26 : Fin 32) ≠ 0) (by decide : (26 : Fin 32) ≠ 24)
        θ sd]
  have hC_inv : ∀ θ sd, Cond (Function.update θ 26 sd) ↔ Cond θ := fun θ sd => by
    simp only [Cond, hB_inv θ sd, hZ2_26 θ sd, hx_26 θ sd,
      encodeKey_update_eq (j := 26) (by decide) θ sd]
  refine (expect_salt_factor_out hth 26 BOf Cond hB_inv hC_inv fun θ h => h.2).trans ?_
  refine expect_split_seedAt 24 _ fun θ₀ => ?_
  by_cases hfac : #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac =
      (encodeKey c U n_max θ₀ (xOf θ₀)).fac} ≤ 4 * (slabScale n_max) ^ 10
  · exact z2_fiber_seed24_le hth Z2Of hZ2_24 xOf hx_24 θ₀ hfac
  · have hnf : ∀ s24 : SingleKickSeed c U n_max, ¬ Cond (Function.update θ₀ 24 s24) := by
      intro s24 ⟨hc_le, _⟩
      apply hfac
      rw [hZ2_24 θ₀ s24, hx_24 θ₀ s24] at hc_le
      refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans hc_le
      simp only [encodeKey_update_eq (j := 24) (by decide) θ₀ s24]
    exact (expect_ite_eq_zero_of_false _ hnf).le.trans (by norm_num)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
