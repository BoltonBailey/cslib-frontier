/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.SoundnessBatch

/-!
# Soundness of the 2-message private-coin decoupled interactive protocol

Completes uniform soundness `soundness_acceptCount_le` for
`Cslib.Complexity.PrivateCoinCollapse.InstanceSpec`: conditions on `Msg_{-b}` (hiding `i_b`, `r_b`,
and `u_b^rev`) to bound the Batch-B heavy-query guessing rate `𝔼[W_b^heavy] ≤ 2 · 2^(-24)`, applies
Markov's inequality and the Batch-A/`U_b` concentration bounds from `SoundnessBatch`, and concludes
that every deterministic prover is accepted on at most `1 / 3` of all coins.

All definitions and theorems in this module are original formalizations.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString
open scoped BigOperators

/-! ### Batch B `wHeavy` conditioning and expectation bound -/

private def msg1ReplaceB {q m P : ℕ} (msg : Msg1 q m P) (b : Fin (paramNB q))
    (val : Option ((List Bool × ℕ) × List Bool × List Bool)) : Msg1 q m P :=
  { piHatNums := msg.piHatNums
    j := msg.j
    aActive := msg.aActive
    bActive := fun b' => if b' = b then val else msg.bActive b' }

private def bWithCoord {q m P : ℕ} (b : Fin (paramNB q))
    (bc : BTrialCoins q m P)
    (bOther : ∀ _k : {x : Fin (paramNB q) // x ≠ b}, BTrialCoins q m P) :
    Fin (paramNB q) → BTrialCoins q m P :=
  (piSplitCoord (α := fun _ : Fin (paramNB q) => BTrialCoins q m P) b).symm (bc, bOther)

private lemma bWithCoord_eq {q m P : ℕ} (b : Fin (paramNB q)) (bc : BTrialCoins q m P)
    (bOther : ∀ _k : {x : Fin (paramNB q) // x ≠ b}, BTrialCoins q m P) :
    bWithCoord b bc bOther b = bc := by
  simp [bWithCoord, piSplitCoord]

private lemma bWithCoord_ne {q m P : ℕ} {b b' : Fin (paramNB q)} (hb' : b' ≠ b)
    (bc : BTrialCoins q m P)
    (bOther : ∀ _k : {x : Fin (paramNB q) // x ≠ b}, BTrialCoins q m P) :
    bWithCoord b bc bOther b' = bOther ⟨b', hb'⟩ := by
  simp [bWithCoord, piSplitCoord, hb']

private lemma wHeavy_bWithCoord (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q)) (bc : BTrialCoins spec.q spec.m spec.P)
    (bOther : ∀ _k : {x : Fin (paramNB spec.q) // x ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m) :
    wHeavy spec ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩ m2 b =
      (isActiveHeavy spec piCoins (modIdx (paramR_pos spec.hq) jCoin)
        (spec.Q (modIdx spec.hq bc.idx) bc.rand) &&
      decide (m2.bGuess b = (modIdx spec.hq bc.idx, bc.rand))) := by
  simp [wHeavy, bWithCoord_eq]

private lemma msg1_eq_replaceB (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q))
    (bOther : ∀ _b' : {b' : Fin (paramNB spec.q) // b' ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (ys : List Bool × ℕ)
    (ha : isActive spec piCoins (modIdx (paramR_pos spec.hq) jCoin) ys = true)
    (s : BitString (paramWH spec.q spec.m))
    (v : BitString (paramKi spec.q spec.P)) (r : BitString spec.m)
    (hys : spec.Q (modIdx spec.hq v) r = ys) :
    let j := modIdx (paramR_pos spec.hq) jCoin
    let defBC : BTrialCoins spec.q spec.m spec.P := Classical.arbitrary _
    let baseMsg := msg1OfCoins spec ⟨piCoins, jCoin, aTrials, bWithCoord b defBC bOther⟩
    let bc : BTrialCoins spec.q spec.m spec.P := ⟨v, r, s⟩
    let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
    let H := takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) s
    let u := toeplitzMul H (embedIdx spec.q spec.m (modIdx spec.hq v) r)
    msg1OfCoins spec c = msg1ReplaceB baseMsg b (some (ys, List.ofFn H, List.ofFn u)) := by
  subst hys
  intro j defBC baseMsg bc c H u
  let entry (bc' : BTrialCoins spec.q spec.m spec.P) :=
    let ys' := spec.Q (modIdx spec.hq bc'.idx) bc'.rand
    if isActive spec piCoins j ys' then
      let H' := takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys')) bc'.hashSeed
      some (ys', List.ofFn H', List.ofFn (toeplitzMul H'
        (embedIdx spec.q spec.m (modIdx spec.hq bc'.idx) bc'.rand)))
    else none
  refine congrArg (Msg1.mk baseMsg.piHatNums baseMsg.j baseMsg.aActive) (funext fun b' => ?_)
  by_cases hb' : b' = b
  · subst hb'
    simpa only [c, entry, bc, j, ha, ↓reduceIte, H, u] using
      congrArg entry (bWithCoord_eq b' bc bOther)
  · simp only [c, hb', ↓reduceIte]
    exact congrArg entry ((bWithCoord_ne hb' bc bOther).trans (bWithCoord_ne hb' defBC bOther).symm)

private lemma card_wHeavy_fiber_ys_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q))
    (bOther : ∀ _b' : {b' : Fin (paramNB spec.q) // b' ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m)
    (s : BitString (paramWH spec.q spec.m)) (ys : List Bool × ℕ)
    (hact : isActiveHeavy spec piCoins (modIdx (paramR_pos spec.hq) jCoin) ys = true) :
    #{bc : BTrialCoins spec.q spec.m spec.P |
        bc.hashSeed = s ∧ spec.Q (modIdx spec.hq bc.idx) bc.rand = ys ∧
        (let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
         wHeavy spec c (Pstar (msg1OfCoins spec c)) b = true)} ≤
      2 ^ ellNat spec piCoins (modIdx (paramR_pos spec.hq) jCoin) (spec.tagOf ys) *
        (2 ^ paramKi spec.q spec.P / spec.q + 1) := by
  classical
  let j := modIdx (paramR_pos spec.hq) jCoin
  let L := ellNat spec piCoins j (spec.tagOf ys)
  let baseMsg :=
    msg1OfCoins spec ⟨piCoins, jCoin, aTrials, bWithCoord b (Classical.arbitrary _) bOther⟩
  let H := takeBits (ellNat_seed_le_WH spec piCoins j (spec.tagOf ys)) s
  let G := Finset.univ.image fun u : BitString L =>
    (Pstar (msg1ReplaceB baseMsg b (some (ys, List.ofFn H, List.ofFn u)))).bGuess b
  calc #{bc : BTrialCoins spec.q spec.m spec.P | _}
      ≤ #(G.biUnion fun ir => (Finset.univ.filter fun v => modIdx spec.hq v = ir.1).image
            fun v => (⟨v, ir.2, s⟩ : BTrialCoins spec.q spec.m spec.P)) :=
        Finset.card_le_card fun ⟨v, r, s'⟩ hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, wHeavy_bWithCoord,
            Bool.and_eq_true, decide_eq_true_eq] at hp
          rcases hp with ⟨rfl, hys, _, hguess⟩
          have hmsg := msg1_eq_replaceB spec piCoins jCoin aTrials b bOther ys
            (Bool.and_eq_true _ _ |>.mp hact).1 s' v r hys
          exact Finset.mem_biUnion.mpr ⟨(modIdx spec.hq v, r),
            Finset.mem_image.mpr ⟨toeplitzMul H (embedIdx spec.q spec.m (modIdx spec.hq v) r),
              Finset.mem_univ _, hmsg ▸ hguess⟩,
            Finset.mem_image.mpr ⟨v, by simp, rfl⟩⟩
    _ ≤ ∑ ir ∈ G, #((Finset.univ.filter fun v => modIdx spec.hq v = ir.1).image
          fun v => (⟨v, ir.2, s⟩ : BTrialCoins spec.q spec.m spec.P)) := Finset.card_biUnion_le
    _ ≤ #G * (2 ^ paramKi spec.q spec.P / spec.q + 1) :=
        (Finset.sum_le_sum fun ir _ => Finset.card_image_le.trans
          (card_filter_binaryValue_mod_eq_le spec.hq ir.1)).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul])
    _ ≤ 2 ^ L * (2 ^ paramKi spec.q spec.P / spec.q + 1) :=
        Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp))

private lemma sum_activeHeavy_two_pow_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) :
    (∑ ys ∈ (queryRange spec).filter (fun ys => isActiveHeavy spec piCoins j ys = true),
        2 ^ ellNat spec piCoins j (spec.tagOf ys)) * 2 ^ paramB spec.q ≤
      spec.q * 2 ^ spec.m := calc
  _ = ∑ ys ∈ (queryRange spec).filter (fun ys => isActiveHeavy spec piCoins j ys = true),
        2 ^ (ellNat spec piCoins j (spec.tagOf ys) + paramB spec.q) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (pow_add ..).symm
  _ ≤ ∑ ys ∈ (queryRange spec).filter (fun ys => isActiveHeavy spec piCoins j ys = true),
        #(spool spec ys) := Finset.sum_le_sum fun ys hys =>
      decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hys).2).2
  _ ≤ ∑ ys ∈ queryRange spec, #(spool spec ys) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  _ = spec.q * 2 ^ spec.m := by
      simpa [Fintype.card_prod, spool] using (Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin spec.q × BitString spec.m))) (t := queryRange spec)
        (f := fun p : Fin spec.q × BitString spec.m => spec.Q p.1 p.2)
        (fun _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))).symm

private lemma card_wHeavy_slice_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (aTrials : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (b : Fin (paramNB spec.q))
    (bOther : ∀ _b' : {b' : Fin (paramNB spec.q) // b' ≠ b}, BTrialCoins spec.q spec.m spec.P)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m) :
    (spec.q : ℝ) * (∑ bc : BTrialCoins spec.q spec.m spec.P,
        (let c : Coins spec.q spec.m spec.P :=
          ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
         ((wHeavy spec c (Pstar (msg1OfCoins spec c)) b).toNat : ℝ))) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ) ≤
      2 * (2 : ℝ)⁻¹ ^ 24 := by
  classical
  let j := modIdx (paramR_pos spec.hq) jCoin
  let Hset := (queryRange spec).filter fun ys => isActiveHeavy spec piCoins j ys = true
  let hit (bc : BTrialCoins spec.q spec.m spec.P) : Bool :=
    let c : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aTrials, bWithCoord b bc bOther⟩
    wHeavy spec c (Pstar (msg1OfCoins spec c)) b
  let S := ∑ ys ∈ Hset, 2 ^ ellNat spec piCoins j (spec.tagOf ys)
  have hsum_nat : (∑ bc, (hit bc).toNat) ≤
      2 ^ paramWH spec.q spec.m * (S * (2 ^ paramKi spec.q spec.P / spec.q + 1)) := by
    rw [show (∑ bc, (hit bc).toNat) = #{bc | hit bc = true} from by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun bc _ => by cases hit bc <;> rfl]
    refine (Finset.card_le_card (t := (Finset.univ ×ˢ Hset).biUnion fun p =>
        Finset.univ.filter fun bc : BTrialCoins spec.q spec.m spec.P =>
          bc.hashSeed = p.1 ∧ spec.Q (modIdx spec.hq bc.idx) bc.rand = p.2 ∧ hit bc = true)
      fun bc hbc => ?_).trans (Finset.card_biUnion_le.trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbc
      have hact := ((Bool.and_eq_true _ _).mp ((wHeavy_bWithCoord ..).symm.trans hbc)).1
      exact Finset.mem_biUnion.mpr ⟨(bc.hashSeed, spec.Q (modIdx spec.hq bc.idx) bc.rand),
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨mem_queryRange_Q spec _ _, hact⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, hbc⟩⟩
    · rw [Finset.sum_product]
      refine (Finset.sum_le_sum (g := fun _ => S * (2 ^ paramKi spec.q spec.P / spec.q + 1))
        fun s _ => (Finset.sum_le_sum fun ys hys =>
          card_wHeavy_fiber_ys_le spec piCoins jCoin aTrials b bOther Pstar s ys
            (Finset.mem_filter.mp hys).2).trans_eq (Finset.sum_mul ..).symm).trans_eq (by simp)
  have hsum_L : S * 2 ^ paramB spec.q ≤ spec.q * 2 ^ spec.m :=
    sum_activeHeavy_two_pow_le spec piCoins j
  have hqKi :
      spec.q * (2 ^ paramKi spec.q spec.P / spec.q + 1) ≤ 2 * 2 ^ paramKi spec.q spec.P := by
    have : spec.q ≤ 2 ^ paramKi spec.q spec.P := (Nat.le_pow_clog Nat.one_lt_two spec.q).trans
      (Nat.pow_le_pow_right Nat.two_pos (by
        dsimp only [paramKi]
        omega))
    have := Nat.mul_div_le (2 ^ paramKi spec.q spec.P) spec.q
    rw [mul_add, mul_one]
    omega
  have hnat : spec.q * (∑ bc, (hit bc).toNat) * 2 ^ paramB spec.q ≤
      2 * spec.q * Fintype.card (BTrialCoins spec.q spec.m spec.P) := calc
    _ ≤ spec.q * (2 ^ paramWH spec.q spec.m *
          (S * (2 ^ paramKi spec.q spec.P / spec.q + 1))) * 2 ^ paramB spec.q := by gcongr
    _ = 2 ^ paramWH spec.q spec.m * (S * 2 ^ paramB spec.q) *
          (spec.q * (2 ^ paramKi spec.q spec.P / spec.q + 1)) := by ring
    _ ≤ 2 ^ paramWH spec.q spec.m * (spec.q * 2 ^ spec.m) *
          (2 * 2 ^ paramKi spec.q spec.P) := by gcongr
    _ = 2 * spec.q * Fintype.card (BTrialCoins spec.q spec.m spec.P) := by
        rw [card_bTrialCoins, pow_add, pow_add]
        ring
  have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hreal
  rw [← Nat.cast_sum]
  calc (spec.q : ℝ) * ((∑ bc, (hit bc).toNat : ℕ) : ℝ) /
        (Fintype.card (BTrialCoins spec.q spec.m spec.P) : ℝ)
      ≤ 2 * ((spec.q : ℝ) * (2 : ℝ)⁻¹ ^ paramB spec.q) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), inv_pow, ← one_div, mul_one_div,
          ← mul_div_assoc, ← mul_div_right_comm, le_div_iff₀ (by positivity)]
        exact hreal
    _ ≤ 2 * (2 : ℝ)⁻¹ ^ 24 :=
        mul_le_mul_of_nonneg_left (q_mul_two_pow_inv_paramB_le spec.q) (by norm_num)

private lemma expect_wHeavy_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m) :
    (∑ p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P),
      batchWHAvg spec piCoins jCoin p₂.1 p₂.2 Pstar) /
      (Fintype.card ((Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P)) : ℝ) ≤
      2 * (2 : ℝ)⁻¹ ^ 24 := by
  have hB0 : (0 : ℝ) < Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_le_iff₀ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hB0)]
  dsimp only
  refine (Finset.sum_le_sum (g := fun _ =>
      (2 * (2 : ℝ)⁻¹ ^ 24) *
        (Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ))
      fun aTrials _ => ?_).trans_eq
    (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring)
  simp only [batchWHAvg, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm, div_le_iff₀ (Nat.cast_pos.mpr (paramNB_pos spec.hq))]
  refine (Finset.sum_le_sum (g := fun _ =>
      (2 * (2 : ℝ)⁻¹ ^ 24) *
        (Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ)) fun b _ =>
    (div_le_iff₀ hB0).1 (avg_piSplitCoord_le _ _ b fun bOther => by
      rw [← Finset.mul_sum]
      exact card_wHeavy_slice_le spec piCoins jCoin aTrials b bOther Pstar)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Main soundness theorem -/

private noncomputable def proverRejects (spec : InstanceSpec)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m)
    (c : Coins spec.q spec.m spec.P) : Bool :=
  !(verifierAccepts spec c (Pstar (msg1OfCoins spec c)))

private lemma soundness_bad_of_accept (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (O : GoodOracleAt spec piCoins (modIdx (paramR_pos spec.hq) jCoin))
    (hgap : muACond spec O.oracle + (spec.q : ℝ) * muBCond spec O.oracle - (spec.q : ℝ) ≤ 1 / 3)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m)
    (aT : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m)
    (bT : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P)
    (hnot : ¬ (proverRejects spec Pstar ⟨piCoins, jCoin, aT, bT⟩ = true)) :
    let j := modIdx (paramR_pos spec.hq) jCoin
    muACond spec O.oracle + 50 / 1000 ≤ batchABarAvg spec piCoins j O.oracle aT ∨
    (spec.q : ℝ) * muBCond spec O.oracle + 50 / 1000 ≤ batchUBAvg spec piCoins j O.oracle bT ∨
    50 / 1000 ≤ batchWHAvg spec piCoins jCoin aT bT Pstar := by
  intro j
  by_contra hnone
  simp only [not_or, not_le] at hnone
  rcases hnone with ⟨hA_lt, hB_lt, hW_lt⟩
  let c' : Coins spec.q spec.m spec.P := ⟨piCoins, jCoin, aT, bT⟩
  have hA_le : (muANum spec c' (Pstar (msg1OfCoins spec c')) : ℝ) / (paramNA spec.q : ℝ) ≤
      batchABarAvg spec piCoins j O.oracle aT := by
    rw [muANum, batchABarAvg, Nat.cast_sum]
    gcongr with a
    exact Nat.cast_le.mpr (monotoneLinear_mono _ fun i => tildeA_le_aBar spec c' _ O.oracle a i)
  have hB_le : (spec.q : ℝ) * ((muBNum spec c' (Pstar (msg1OfCoins spec c')) : ℝ) /
      (paramNB spec.q : ℝ)) ≤
      batchUBAvg spec piCoins j O.oracle bT + batchWHAvg spec piCoins jCoin aT bT Pstar := by
    rw [muBNum, batchUBAvg, batchWHAvg, ← mul_add, ← add_div, Nat.cast_sum,
      ← Finset.sum_add_distrib]
    gcongr with b
    exact_mod_cast zB_toNat_le_uB_add_wHeavy spec c' _ O b
  exact hnot ((Bool.not_eq_true' _).mpr (verifierAccepts_eq_false_of_real_bounds spec c' _
    (hA_le.trans_lt hA_lt) (by linarith [hB_le, hB_lt, hW_lt]) hgap))

private lemma soundness_good_fiber_ge (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (jCoin : BitString (paramKj spec.q))
    (hmid : GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) jCoin))
    (O : GoodOracleAt spec piCoins (modIdx (paramR_pos spec.hq) jCoin))
    (hgap_raw : ((∑ r : BitString spec.m,
      (spec.F r (fun i => O.oracle (spec.Q i r))).toNat : ℕ) : ℝ) / (2 : ℝ) ^ spec.m ≤ 1 / 3)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m)
    [DecidablePred fun p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) =>
      proverRejects spec Pstar ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true] :
    (999 / 1000 : ℝ) ≤ (Finset.dens {p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
        (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
      proverRejects spec Pstar ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true} : ℝ) := by
  classical
  let j := modIdx (paramR_pos spec.hq) jCoin
  set cA : ℝ := (Fintype.card (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) : ℝ)
  set cB : ℝ := (Fintype.card (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : ℝ)
  have hA0 : 0 < cA := Nat.cast_pos.mpr Fintype.card_pos
  have hB0 : 0 < cB := Nat.cast_pos.mpr Fintype.card_pos
  let pA (aT : Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) : Prop :=
    muACond spec O.oracle + 50 / 1000 ≤ batchABarAvg spec piCoins j O.oracle aT
  let pB (bT : Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) : Prop :=
    (spec.q : ℝ) * muBCond spec O.oracle + 50 / 1000 ≤ batchUBAvg spec piCoins j O.oracle bT
  have hgap := (muACond_add_q_mul_muBCond_eq spec O.oracle).symm ▸ hgap_raw
  have hsum : ∑ aT, ∑ bT, (1 - (if pA aT then (1 : ℝ) else 0) - (if pB bT then 1 else 0) -
        20 * batchWHAvg spec piCoins jCoin aT bT Pstar) ≤
      (#{p₂ : (Fin (paramNA spec.q) → ATrialCoins spec.q spec.m) ×
          (Fin (paramNB spec.q) → BTrialCoins spec.q spec.m spec.P) |
        proverRejects spec Pstar ⟨piCoins, jCoin, p₂.1, p₂.2⟩ = true} : ℝ) := by
    rw [← Finset.sum_boole, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun aT _ => Finset.sum_le_sum fun bT _ => ?_
    have hwh0 : 0 ≤ batchWHAvg spec piCoins jCoin aT bT Pstar := by
      dsimp only [batchWHAvg]
      positivity
    by_cases hrej : proverRejects spec Pstar ⟨piCoins, jCoin, aT, bT⟩ = true
    · rw [ite_eq_left hrej]
      split_ifs <;> linarith
    · rw [ite_eq_right hrej]
      rcases soundness_bad_of_accept spec piCoins jCoin O hgap Pstar aT bT hrej with h | h | h <;>
        split_ifs <;> linarith
  have hSA : (∑ aT, if pA aT then (1 : ℝ) else 0) ≤ (2 : ℝ)⁻¹ ^ 24 * cA := by
    have h := dens_filter_badA_sound_le piCoins j O
    rwa [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      div_le_iff₀ hA0, ← Finset.sum_boole] at h
  have hSB : (∑ bT, if pB bT then (1 : ℝ) else 0) ≤ (2 : ℝ)⁻¹ ^ 19 * cB := by
    have h := dens_filter_badUB_sound_le piCoins hmid O
    rwa [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      div_le_iff₀ hB0, ← Finset.sum_boole] at h
  have hSWH := expect_wHeavy_le spec piCoins jCoin Pstar
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos hA0 hB0)] at hSWH
  dsimp only at hSWH
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (mul_pos hA0 hB0)]
  calc (999 / 1000 : ℝ) * (cA * cB)
      ≤ (1 - (2 : ℝ)⁻¹ ^ 24 - (2 : ℝ)⁻¹ ^ 19 - 40 * (2 : ℝ)⁻¹ ^ 24) * (cA * cB) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_pos hA0 hB0).le
    _ = cA * cB - cB * ((2 : ℝ)⁻¹ ^ 24 * cA) - cA * ((2 : ℝ)⁻¹ ^ 19 * cB) -
          20 * (2 * (2 : ℝ)⁻¹ ^ 24 * (cA * cB)) := by ring
    _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left hSA hB0.le, mul_le_mul_of_nonneg_left hSB hA0.le]

/-- **Uniform soundness**: if every good `(piCoins, j)` admits a valid oracle witness whose
`BPP_∥` acceptance probability is at most `1 / 3`, then every deterministic prover convinces the
verifier on at most `1 / 3` of all coins. -/
theorem soundness_acceptCount_le (spec : InstanceSpec)
    (hwit : ∀ piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P,
      ∀ jCoin : BitString (paramKj spec.q),
        let j := modIdx (paramR_pos spec.hq) jCoin
        GoodPi spec piCoins → GoodMid spec (piHatNum spec piCoins) j →
          ∃ O : GoodOracleAt spec piCoins j,
            ((∑ r : BitString spec.m,
              (spec.F r (fun i => O.oracle (spec.Q i r))).toNat : ℕ) : ℝ) /
              (2 : ℝ) ^ spec.m ≤ 1 / 3)
    (Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m) :
    3 * #{c : Coins spec.q spec.m spec.P |
        verifierAccepts spec c (Pstar (msg1OfCoins spec c)) = true} ≤
      Fintype.card (Coins spec.q spec.m spec.P) := by
  classical
  have hrej : 2 * Fintype.card (Coins spec.q spec.m spec.P) ≤
      3 * #{c : Coins spec.q spec.m spec.P | proverRejects spec Pstar c = true} :=
    coins_two_thirds_of_good_fiber spec
      (fun p₁ p₂ => proverRejects spec Pstar ⟨p₁.1, p₁.2, p₂.1, p₂.2⟩ = true)
      (proverRejects spec Pstar) (fun _ _ h => h) fun piCoins jCoin hpi hmid => by
        obtain ⟨O, hgap_raw⟩ := hwit piCoins jCoin hpi hmid
        convert soundness_good_fiber_ge spec piCoins jCoin hmid O hgap_raw Pstar
  have hpart : #{c : Coins spec.q spec.m spec.P |
        verifierAccepts spec c (Pstar (msg1OfCoins spec c)) = true} +
      #{c : Coins spec.q spec.m spec.P | proverRejects spec Pstar c = true} =
      Fintype.card (Coins spec.q spec.m spec.P) := by
    simpa only [proverRejects, Bool.not_eq_true', Bool.not_eq_true, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Coins _ _ _)))
        (p := fun c => verifierAccepts spec c (Pstar (msg1OfCoins spec c)) = true)
  omega

end Cslib.Complexity.PrivateCoinCollapse
