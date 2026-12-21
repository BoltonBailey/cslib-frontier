/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BoxCore
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BoxStage23
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brute-force fallback certificate and Williams regime complexity reduction

Proves the native `MultiTapeTM` `ComputableInOWithOutput` certificate for `bruteEval` and
establishes that
the combined regime-test plus fast/brute-force runtime collapses to `O(symAndThrEvalTime c)` via
`rectMatMulTime_le_of_regime` inside Williams's rectangular matrix-multiplication regime.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.computableInO_bruteEval`: unconditional brute-force
  `MultiTapeTM` certificate for `bruteEval`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.symAndThr_combined_bound`: unified upper bound reducing
  both branches of the algorithm to `O(symAndThrEvalTime c)`.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! #### 4.7 Brute-force fallback, regime simplification, and headline theorem -/

private theorem bruteEval_cost_le (dm ds : ℕ) (x : SymAndThrInstance) :
    let D := max (max dm ds) 2
    ((encSymAndThrInstance x).length +
      ((encSymAndThrInstance x).length + 2 ^ x.n * (x.n + 1) ^ dm)) +
    ((encProd (encList (encList encIntLTFCode)) (encList encBits)
        (x.gates, allMasks x.n)).length +
      ((allMasks x.n).length + 1) *
        ((encList (encList encIntLTFCode) x.gates).length +
          listMax (fun bs => (encBits bs).length) (allMasks x.n) + 1) ^ ds) ≤
    16 * ((2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ D + 1) := by
  intro D
  set E := (encSymAndThrInstance x).length
  set W := E + x.n + 1
  have hW_def : W = E + x.n + 1 := rfl
  have hW1 : 1 ≤ W := by omega
  have h2n : 1 ≤ 2 ^ x.n := Nat.one_le_two_pow
  have hWD : W ≤ W ^ D := Nat.le_self_pow (by omega) W
  have hbs : ∀ bs ∈ allMasks x.n, (encBits bs).length ≤ x.n := by
    simp [allMasks_eq, encBits_apply, length_lowBits]
  have hmax_m : listMax (fun bs => (encBits bs).length) (allMasks x.n) ≤ x.n := listMax_le hbs
  have hg_le := encSymAndThrInstance_gates_length_le x
  have hWDm : (x.n + 1) ^ dm ≤ W ^ D :=
    (Nat.pow_le_pow_left (by omega) dm).trans (Nat.pow_le_pow_right hW1 (by omega))
  have hWds : ((encList (encList encIntLTFCode) x.gates).length +
      listMax (fun bs => (encBits bs).length) (allMasks x.n) + 1) ^ ds ≤ W ^ D :=
    (Nat.pow_le_pow_left (by omega) ds).trans (Nat.pow_le_pow_right hW1 (by omega))
  have ham_enc : (encList encBits (allMasks x.n)).length ≤ 2 ^ x.n * (2 * x.n + 1) :=
    length_allMasks x.n ▸ length_encList_le encBits (allMasks x.n) hbs
  have hpair : (encProd (encList (encList encIntLTFCode)) (encList encBits)
      (x.gates, allMasks x.n)).length ≤ 2 * E + 2 ^ x.n * (2 * x.n + 1) + 1 := by enc_len
  rw [length_allMasks]
  nlinarith

theorem computableInO_bruteEval :
    ∃ d, ComputableInOWithOutput bruteEval encSymAndThrInstance (encList encNat)
      (fun x => (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ d)
      (fun x => (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ d) := by
  obtain ⟨dm, hm⟩ := computableInO_allMasks
  have hcnt_poly : ComputableInPolyTime
      (fun q : List (List IntLTFCode) × List Bool =>
        q.1.countP fun g => g.all (evalIntLTFCodeBits q.2))
      (encProd (encList (encList encIntLTFCode)) encBits) encNat :=
    unary_to_binary.comp (countPWithInput (fst _ _) (allWithInput (snd _ _)
      (polyTime_evalIntLTFCodeBits.comp (by polytime : ComputableInPolyTime
        (fun p : ((List (List IntLTFCode) × List Bool) × List IntLTFCode) × IntLTFCode =>
          (p.1.1.2, p.2)) _ _))))
  obtain ⟨ds, hs⟩ := computableInO_streamMapWith _ hcnt_poly
  have hcomp := hs.comp (encSymAndThrInstance_gates_inO.prod (hm.comp encSymAndThrInstance_n_inO))
  exact ⟨max (max dm ds) 2, (hcomp.of_enc_eq fun _ => rfl).weaken
    ⟨16, bruteEval_cost_le dm ds⟩ ⟨16, bruteEval_cost_le dm ds⟩⟩

private theorem regime_param_bounds {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2)) :
    let p := evalParamsOf x
    (4 * p.dIn) ^ 9 ≤ p.N₁ ∧ p.M ≤ p.N₂ ∧ p.dIn ≤ p.N₂ ∧ p.B ≤ p.N₂ ∧
    p.lTot ≤ p.N₂ ∧ p.lTot * p.bucketSz ≤ 2 * p.N₁ ∧ p.N₁ * p.N₁ ≤ 2 * 2 ^ x.n := by
  intro p
  have hM : p.M = x.gates.length := evalParams_M x
  have hK : p.K = x.maxFanIn := evalParams_K x
  have hB_pos : 0 < p.B := evalParams_B_pos x
  have h2n : p.N₁ * p.N₂ = 2 ^ x.n := evalParams_N1_mul_N2 x
  have hN1_le_2N2 : p.N₁ ≤ 2 * p.N₂ :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : (x.n + 1) / 2 ≤ x.n / 2 + 1)).trans_eq
      (pow_succ' 2 _)
  have hreg' : (4 * p.M * p.B ^ p.K) ^ 9 ≤ p.N₁ := by
    change (4 * p.M * (max 1 (p.M * p.K)) ^ p.K) ^ 9 ≤ 2 ^ ((x.n + 1) / 2)
    simpa only [hM, hK] using hreg
  have hMBK_le : 2 * (p.M * p.B ^ p.K) ≤ p.N₂ := by
    have := (Nat.le_self_pow (by decide : 9 ≠ 0) (4 * p.M * p.B ^ p.K)).trans hreg'
    linarith
  have hD_le_MBK : p.dIn ≤ p.M * p.B ^ p.K := by
    change innerDim p.B x.gates ≤ p.M * p.B ^ p.K
    rw [innerDim, hM, hK]
    simpa only [smul_eq_mul, List.length_map] using List.sum_le_length_nsmul
      (x.gates.map fun g => p.B ^ g.length) (p.B ^ x.maxFanIn) fun v hv => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
        exact Nat.pow_le_pow_right hB_pos (le_listMax (f := List.length) hg)
  have hB_le : p.B ≤ p.N₂ := by
    rcases Nat.eq_zero_or_pos (p.M * p.K) with h0 | hpos
    · rw [show p.B = max 1 (p.M * p.K) from rfl, h0, max_eq_left (Nat.zero_le 1)]
      exact evalParams_N2_pos x
    · have hBp := Nat.le_self_pow (Nat.pos_of_mul_pos_left hpos).ne' p.B
      have := Nat.pos_of_mul_pos_right hpos
      nlinarith
  have hL_le_B : p.lTot ≤ p.B := le_trans (by
    rw [evalParams_lTot x, hM, hK]
    simpa only [smul_eq_mul, List.length_map] using List.sum_le_length_nsmul
      (x.gates.map List.length) x.maxFanIn fun l hl => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
        exact le_listMax (f := List.length) hg) (le_max_right 1 (p.M * p.K))
  have hLb_le : p.lTot * p.bucketSz ≤ 2 * p.N₁ := by
    have : p.B * p.bucketSz ≤ p.N₁ + p.B :=
      (Nat.mul_div_le (p.N₁ + p.B - 1) p.B).trans (Nat.sub_le _ _)
    have := evalParams_N2_le_N1 x
    nlinarith
  exact ⟨(Nat.pow_le_pow_left (by linarith : 4 * p.dIn ≤ 4 * p.M * p.B ^ p.K) 9).trans hreg',
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := p.K) hB_pos)).trans (by omega),
    by omega, hB_le, hL_le_B.trans hB_le, hLb_le, by nlinarith⟩

private theorem matPOf_entry_zero_or_one {x : SymAndThrInstance}
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    ∀ z ∈ matPOf x, z = 0 ∨ z = 1 := by
  have ⟨hPlen, hPget⟩ := buildP_spec x hvalid
  intro z hz
  obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem hz
  have hidx : idx < (evalParamsOf x).N₁ * (evalParamsOf x).dIn := hPlen ▸ hi
  have hDpos : 0 < (evalParamsOf x).dIn := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
  obtain ⟨j, hj, hσm⟩ := List.mem_flatMap.mp
    (range_innerDim_eq_flatMap (evalParamsOf x).B x.gates ▸
      List.mem_range.mpr (Nat.mod_lt idx hDpos))
  obtain ⟨σ, hσ, hdeq⟩ := List.mem_map.mp hσm
  have hj' := List.mem_range.mp hj
  have hget := hPget (idx / _) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) j hj' σ
    (by simpa only [List.getD_eq_getElem _ _ hj'] using List.mem_range.mp hσ)
  dsimp only at hget
  rw [hdeq, Nat.div_add_mod', List.getD_eq_getElem _ _ hi] at hget
  rw [hget]
  split_ifs <;> simp

private theorem regime_fastLen_le {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2))
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    fastLen x ≤ 12 * (2 ^ x.n + 1) := by
  let p := evalParamsOf x
  obtain ⟨_, hM_le, hD_le, _, hL_le_N2, hLb_le, hN1_sq⟩ := regime_param_bounds hreg
  have h2n := evalParams_N1_mul_N2 x
  have hN21 := evalParams_N2_le_N1 x
  have hbt_len : (betaTableOf x).length = p.lTot * p.N₂ := by
    rw [buildBetaTable_spec x hvalid, List.length_map, List.length_range]
  have hP_len : (matPOf x).length = p.N₁ * p.dIn := (buildP_spec x hvalid).1
  dsimp only [fastLen, p] at *
  rw [hbt_len, hP_len]
  nlinarith

private theorem regime_fastWidth_le {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2))
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let E := (encSymAndThrInstance x).length
    let P := x.n + x.maxFanIn + x.maxWeightBits + E.size + 1
    fastWidth x ≤ 60 * P ^ 3 := by
  intro E P
  obtain ⟨_, _, _, hB_le, _, _, _⟩ := regime_param_bounds hreg
  have hP_def : P = x.n + x.maxFanIn + x.maxWeightBits + E.size + 1 := rfl
  have hP1 : 1 ≤ P := by omega
  have hP_sq : P ^ 2 = P * P := sq P
  have hP_cu : P ^ 3 = P * P ^ 2 := pow_succ' P 2
  have hP_le_sq : P ≤ P ^ 2 := Nat.le_self_pow (by decide) P
  have hP2_le_cu : P ^ 2 ≤ P ^ 3 := (Nat.le_mul_of_pos_left (P ^ 2) hP1).trans_eq hP_cu.symm
  have hmg : maxGateEnc x ≤ 25 * P ^ 3 := listMax_le fun g hg => by
    have hL_enc L (hL : L ∈ g) : (encIntLTFCode L).length ≤ 10 * P ^ 2 := by
      have hWL : ltfBits L ≤ x.maxWeightBits :=
        (le_listMax (f := ltfBits) hL).trans (le_listMax (f := fun g => listMax ltfBits g) hg)
      have hws := length_encList_le_mul encIntBin (hvalid g hg L hL) fun w hw =>
        (length_encIntBin _).le.trans
          (((le_listMax (f := fun w : ℤ => w.natAbs.size + 1) hw).trans
            (le_max_right _ _)).trans hWL)
      have ht := (length_encIntBin L.threshold).le.trans ((le_max_left _ _).trans hWL)
      have h1 : (encIntLTFCode L).length ≤
          2 * (encList encIntBin L.weights).length + (encIntBin L.threshold).length + 4 := by
        enc_len [encIntLTFCode_apply, encIntLTFCodeFields]
      have := Nat.mul_le_mul (by omega : x.n ≤ P) (by omega : 2 * x.maxWeightBits + 1 ≤ 3 * P)
      linarith
    have h1 : (encList encIntLTFCode g).length ≤ x.maxFanIn * (2 * (10 * P ^ 2) + 1) :=
      length_encList_le_mul encIntLTFCode (le_listMax (f := List.length) hg) hL_enc
    have := Nat.mul_le_mul (by omega : x.maxFanIn ≤ P)
      (by linarith : 2 * (10 * P ^ 2) + 1 ≤ 21 * P ^ 2)
    linarith
  have hfl_sz : (fastLen x).size ≤ x.n + 5 := Nat.size_le.mpr <|
    (regime_fastLen_le hreg hvalid).trans_lt <| by
      have := Nat.one_le_two_pow (n := x.n)
      rw [pow_add, show (2 : ℕ) ^ 5 = 32 by decide]
      omega
  have hbt_max : listMax (fun β => (encNat β).length) (betaTableOf x) ≤ x.n + 2 :=
    listMax_le fun β hβ => by
      obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp (buildBetaTable_spec x hvalid ▸ hβ)
      have hle := (betaSpec_props x hvalid
        (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ List.mem_range.mp hi))
        (a := 0) (evalParams_N1_pos x) (b := idx % (evalParamsOf x).N₂)).1
      exact (length_encNat_eq_size _).le.trans <| Nat.size_le.mpr <|
        (hle.trans (hB_le.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (by omega : x.n / 2 ≤ x.n)))).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hP_max : listMax (fun z => (encIntBin z).length) (matPOf x) ≤ 2 := listMax_le fun z hz => by
    rcases matPOf_entry_zero_or_one hvalid z hz with rfl | rfl <;> (rw [length_encIntBin]; decide)
  have hKfl := Nat.mul_le_mul (by omega : x.maxFanIn ≤ P) (by omega : (fastLen x).size ≤ 6 * P)
  dsimp only [fastWidth]
  rw [evalParams_K x, evalParams_W x]
  linarith

private theorem symAndThr_combined_bound_fast {dr df c_rm db c : ℕ}
    (hc : max (max (3 * dr + 1) (max (3 * df + 1) c_rm)) (max (db + 1) (dr + 2)) ≤ c)
    (x : SymAndThrInstance) (hreg : inFastRegime x = true) :
    ((encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ dr) +
      (fastBox df x + rectMatMulTime c_rm (matMulInputOf x)) ≤
      65 ^ c * 1000 * (symAndThrEvalTime c x + 1) := by
  let E := (encSymAndThrInstance x).length
  obtain ⟨hreg_ineq, hvalid⟩ := (inFastRegime_eq_true_iff x).mp hreg
  rw [symAndThrEvalTime, ite_eq_left ⟨hreg_ineq, hvalid⟩]
  have hpb := regime_param_bounds hreg_ineq
  have hfl := regime_fastLen_le hreg_ineq hvalid
  have hfw := regime_fastWidth_le hreg_ineq hvalid
  let P := x.n + x.maxFanIn + x.maxWeightBits + E.size + 1
  have hP1 : 1 ≤ P := Nat.succ_pos _
  have hP3 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P hP1
  have h65_pos : 1 ≤ 65 ^ c := Nat.one_le_pow _ _ (by decide)
  have h65 (a k : ℕ) (ha : a ≤ 65) (hk : k ≤ c) : a ^ k ≤ 65 ^ c :=
    (Nat.pow_le_pow_left ha k).trans (Nat.pow_le_pow_right (by decide) hk)
  have hmeta_M : x.gates.length ≤ 2 ^ x.n :=
    evalParams_M x ▸ hpb.2.1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hmw_fw : metaW x + 1 ≤ 61 * P ^ 3 ∧ fastWidth x + 1 ≤ 61 * P ^ 3 := by
    have := Nat.size_le_self x.n
    have := Nat.size_le_size (evalParams_M x ▸ (fastLen_dom x).M_le)
    dsimp only [metaW, fastWidth, P, E] at hfw hP3 ⊢
    omega
  have hpow_le (k : ℕ) (hk : 3 * k ≤ c) : (61 * P ^ 3) ^ k ≤ 65 ^ c * P ^ c :=
    (Nat.mul_pow 61 (P ^ 3) k).trans_le <|
      Nat.mul_le_mul (h65 61 k (by decide) (by omega))
        ((pow_mul P 3 k).symm.trans_le (Nat.pow_le_pow_right hP1 hk))
  set M := (2 ^ x.n + E + 1) * P ^ c
  have hM_ge : 2 ^ x.n + E + 1 ≤ M := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hP1)
  have ht_reg : (x.gates.length + 1) * (metaW x + 1) ^ dr ≤ 65 ^ c * M :=
    (Nat.mul_le_mul (by omega : x.gates.length + 1 ≤ 2 ^ x.n + E + 1)
      ((Nat.pow_le_pow_left hmw_fw.1 dr).trans (hpow_le dr (by omega)))).trans_eq (by ring)
  have ht_fb : (fastLen x + 1) * (fastWidth x + 1) ^ df ≤ 13 * (65 ^ c * M) :=
    (Nat.mul_le_mul (by omega : fastLen x + 1 ≤ 13 * (2 ^ x.n + E + 1))
      ((Nat.pow_le_pow_left hmw_fw.2 df).trans (hpow_le df (by omega)))).trans_eq (by ring)
  have hMEB : maxEntryBits (matMulInputOf x) ≤ 1 := max_le
    (listMax_le fun z hz => by
      rcases matPOf_entry_zero_or_one hvalid z hz with rfl | rfl <;> decide)
    (listMax_le fun z hz => by rcases (matQOf_bounds x).2 z hz with rfl | rfl <;> decide)
  have hN1_sz : (matMulInputOf x).N.size ≤ x.n + 1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have hpw : ((matMulInputOf x).N.size + maxEntryBits (matMulInputOf x) + 1) ^ c_rm ≤
      3 ^ c_rm * P ^ c := ((Nat.pow_le_pow_left (by omega) c_rm).trans_eq (Nat.mul_pow _ _ _)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by omega)))
  have hN1_sq : (matMulInputOf x).N ^ 2 ≤ 2 * 2 ^ x.n := (sq _).trans_le hpb.2.2.2.2.2.2
  have ht_rm : rectMatMulTime c_rm (matMulInputOf x) ≤ 9 * (65 ^ c * M) :=
    ((rectMatMulTime_le_of_regime (inp := matMulInputOf x) c_rm hpb.1
      (buildP_spec x hvalid).1.le (buildQ_spec x hvalid).1.le).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : _ ≤ 3 * (2 ^ x.n + E + 1)) hpw))).trans <|
      (by ring : _ = 9 * (6 ^ c_rm * 3 ^ c_rm) * M).le.trans <|
        (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 9
          ((Nat.mul_pow 6 3 c_rm).symm.trans_le (h65 18 c_rm (by decide) (by omega))))).trans_eq
          (by ring)
  have hE_le : E ≤ 65 ^ c * M := (by omega : E ≤ M).trans (Nat.le_mul_of_pos_left _ h65_pos)
  change E + _ + (E + (fastLen x + 1) * (fastWidth x + 1) ^ df + _) ≤ 65 ^ c * 1000 * (M + 1)
  nlinarith

private theorem symAndThr_combined_bound_brute {dr df c_rm db c : ℕ}
    (hc : max (max (3 * dr + 1) (max (3 * df + 1) c_rm)) (max (db + 1) (dr + 2)) ≤ c)
    (x : SymAndThrInstance) (hreg : ¬ inFastRegime x = true) :
    ((encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ dr) +
      (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ db ≤
      65 ^ c * 1000 * (symAndThrEvalTime c x + 1) := by
  let E := (encSymAndThrInstance x).length
  let Q := E + x.n + 1
  have hQ1 : 1 ≤ Q := Nat.succ_pos _
  have h65_pos : 1 ≤ 65 ^ c := Nat.one_le_pow _ _ (by decide)
  have hM_le := length_gates_le_enc x
  have hmw_le : metaW x + 1 ≤ 5 * Q := by
    have := maxGateEnc_le_enc x
    have := Nat.size_le_self x.n
    have := (Nat.size_le_self x.gates.length).trans hM_le
    have := Nat.size_le_self (encSymAndThrInstance x).length
    dsimp only [metaW, Q, E]
    omega
  have h5 : 5 ^ dr ≤ 65 ^ c :=
    (Nat.pow_le_pow_left (by decide) dr).trans (Nat.pow_le_pow_right (by decide) (by omega))
  set M := (2 ^ x.n + 1) * Q ^ c
  have ht_reg : (x.gates.length + 1) * (metaW x + 1) ^ dr ≤ 65 ^ c * M :=
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hmw_le dr).trans_eq (Nat.mul_pow _ _ _))).trans <|
      (by ring : _ = 5 ^ dr * ((x.gates.length + 1) * Q ^ dr)).le.trans <|
        (Nat.mul_le_mul h5 ((Nat.mul_le_mul_right _ (by omega : x.gates.length + 1 ≤ Q)).trans
          (pow_succ' Q dr ▸ Nat.pow_le_pow_right hQ1 (by omega)))).trans
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have ht_br : (2 ^ x.n + 1) * Q ^ db ≤ 65 ^ c * M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ1 (by omega))).trans
      (Nat.le_mul_of_pos_left _ h65_pos)
  have hE_le : E ≤ 65 ^ c * M := ((by omega : E ≤ Q).trans (Nat.le_self_pow (by omega) Q)).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ h65_pos))
  rw [symAndThrEvalTime, ite_eq_right fun h => hreg ((inFastRegime_eq_true_iff x).mpr h)]
  change E + _ + (2 ^ x.n + 1) * Q ^ db ≤ 65 ^ c * 1000 * (M + 1)
  nlinarith

theorem symAndThr_combined_bound {dr df c_rm db c : ℕ}
    (hc : max (max (3 * dr + 1) (max (3 * df + 1) c_rm)) (max (db + 1) (dr + 2)) ≤ c)
    (x : SymAndThrInstance) :
    ((encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ dr) +
      (if inFastRegime x then fastBox df x + rectMatMulTime c_rm (matMulInputOf x)
       else (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ db) ≤
      65 ^ c * 1000 * (symAndThrEvalTime c x + 1) := by
  by_cases hreg : inFastRegime x = true
  · rw [ite_eq_left hreg]
    exact symAndThr_combined_bound_fast hc x hreg
  · rw [ite_eq_right hreg]
    exact symAndThr_combined_bound_brute hc x hreg

end Cslib.Circuits.Boolean.SymAnd.ThrEval
