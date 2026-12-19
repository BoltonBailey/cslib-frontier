/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Params
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Internal
import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Trajectory
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Encoding-length and branch-complexity domination bounds for Tal `#FormulaSAT`

Defines `talSrCost` and proves the arithmetic domination bounds (`talSharpSAT_branch_bounds`)
across every branch of `talSharpSAT q C_nat N₀`.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function BatchEval.Internal
open scoped BigOperators BatchEval.Internal

/-- One-round step cost expression for `shrinkRound q C_nat` at exponent `dSR`. -/
@[expose]
def talSrCost (q C_nat dSR : ℕ) (st : RoundState) : ℕ :=
  (encRoundState st).length + (roundWork q C_nat st + 1) *
    ((encRoundHdr (roundHdr st)).length +
      listMax (fun r => (encFormulaNode r).length) st.good +
      st.good.length.size + (encNat st.bad).length + 1) ^ dSR

private theorem mul_listMax_le {α : Type} (c : ℕ) (f : α → ℕ) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, c * f a ≤ B) : c * listMax f l ≤ B := by
  induction l with
  | nil => simp [listMax]
  | cons a xs ih =>
    simpa only [listMax, List.map_cons, List.foldr_cons, Nat.mul_max_mul_left] using
      max_le (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem leafCountToks_init_le_length_encDeMorganFormula (x : Σ n, Formula signature n) :
    leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ≤
      (encDeMorganFormula x).length := by
  rw [formulaTokensToNnf_eq, simplifyNnfToks_eq, leafCountToks_nnfToTokens]
  have := (le_length_encDeMorganFormula x).2
  exact ((leafSize_nnfSimplify_le _).trans (leafSize_nnfOfDeMorgan x.2).le).trans (by omega)

private theorem validNnfTok_of_mem_nnfToTokens {n : ℕ} (H : DMFormula n) {t : NnfTok}
    (ht : t ∈ nnfToTokens H) : ValidNnfTok n t := by
  rcases mem_nnfToTokens_valid H ht with ⟨i, _, h0 | h1, hvi⟩ | h
  · exact Or.inl ⟨h0, hvi ▸ i.isLt⟩
  · exact Or.inr (Or.inl ⟨h1, hvi ▸ i.isLt⟩)
  · exact Or.inr (Or.inr h)

private theorem length_encNnfToks_of_dmFormula_le {n lCur : ℕ} {H : DMFormula n}
    (hcf : H.IsConstOrNoConst) (hHL : H.leafSize ≤ lCur) :
    (encNnfToks (nnfToTokens H)).length ≤ (2 * lCur + 1) * (2 * (n.size + 11) + 1) :=
  (length_encList_le encNnfTok (nnfToTokens H) (b := n.size + 11) fun _ ht =>
    length_encNnfTok_le_of_valid (validNnfTok_of_mem_nnfToTokens H ht)).trans
      (Nat.mul_le_mul_right _ ((length_nnfToTokens_le_two_mul_add_one hcf).trans (by omega)))

private theorem length_encFormulaNode_le {n lCur : ℕ} {vars : List ℕ} {H : DMFormula n}
    (hcf : H.IsConstOrNoConst) (hHL : H.leafSize ≤ lCur)
    (hnd : vars.Nodup) (hlt : ∀ u ∈ vars, u < n) :
    (encFormulaNode ⟨vars, nnfToTokens H⟩).length ≤ 64 * (n + lCur + 2) ^ 2 := by
  have hv_enc : (encList encNat vars).length ≤ vars.length * (2 * n.size + 1) :=
    length_encList_le encNat vars (b := n.size) fun u hu => by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (hlt u hu).le
  rw [encFormulaNode_apply, encFormulaNodeFields, length_encProd]
  nlinarith only [hv_enc, length_encNnfToks_of_dmFormula_le hcf hHL,
    List.length_le_of_nodup_lt hnd hlt, Nat.size_le_self n]

private theorem length_encList_buildMinNnfTable_le (x : Σ n, Formula signature n) :
    (encList encMinNnfEntry (buildMinNnfTable (2 * talK x.1) (x.1 + 64))).length ≤
      300000 * ((encDeMorganFormula x).length + 1) ^ 3 := by
  set L := (encDeMorganFormula x).length
  set v := 2 * talK x.1
  have hn_le_L := (le_length_encDeMorganFormula x).1
  have h2v : 2 ^ v ≤ x.1 + 4 := two_pow_two_mul_talK_le x.1
  have hv_le : v ≤ x.1 + 4 := (Nat.lt_two_pow_self (n := v)).le.trans h2v
  obtain ⟨htab_len, htab_mem⟩ := buildMinNnfTable_spec v (x.1 + 64)
  have hentry : ∀ e ∈ buildMinNnfTable v (x.1 + 64),
      (encMinNnfEntry e).length ≤ 310 * (L + 1) ^ 2 := fun e he => by
    obtain ⟨G, htok, htt, hlsz, hGv, hcf⟩ := htab_mem e he
    have htt_len : e.tt.length ≤ L + 4 := by
      rw [htt, length_nnfTruthTable]
      omega
    have htok_enc : (encNnfToks e.toks).length ≤ 279 * (L + 1) ^ 2 :=
      (htok ▸ length_encNnfToks_of_dmFormula_le hcf hGv).trans <|
        (Nat.mul_le_mul (show 2 * v + 1 ≤ 9 * (L + 1) by omega)
          (show 2 * (v.size + 11) + 1 ≤ 31 * (L + 1) by
            have := Nat.size_le_self v
            omega)).trans_eq (by ring)
    have hraw : (encMinNnfEntry e).length ≤
        4 * e.tt.length + 2 * e.leafSz + (encNnfToks e.toks).length + 4 := by
      enc_len [encMinNnfEntry_apply, encMinNnfEntryFields]
    nlinarith only [hraw, htt_len, hlsz, hGv, hv_le, hn_le_L, htok_enc,
      Nat.le_self_pow (by decide : 2 ≠ 0) (L + 1)]
  have hlist := (length_encList_le encMinNnfEntry _ (b := 310 * (L + 1) ^ 2) hentry).trans
    (Nat.mul_le_mul_right _ htab_len)
  have hmul := Nat.mul_le_mul (show x.1 + 64 ≤ 64 * (L + 1) by omega)
    (show 2 * (310 * (L + 1) ^ 2) + 1 ≤ 621 * (L + 1) ^ 2 by
      have := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
      omega)
  nlinarith only [hlist, hmul,
    show (64 * (L + 1)) * (621 * (L + 1) ^ 2) = 39744 * (L + 1) ^ 3 by ring]

private theorem bKey_le (x : Σ n, Formula signature n) :
    (2 * (leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64) + 1) *
      (2 * (x.1.size + 11) + 1) + 2 ≤ 4000 * ((encDeMorganFormula x).length + 1) ^ 2 := by
  have hn_le_L := (le_length_encDeMorganFormula x).1
  have hl0_le_L := leafCountToks_init_le_length_encDeMorganFormula x
  have hns := Nat.size_le_self x.1
  have h1 := Nat.mul_le_mul
    (show 2 * (leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64) + 1 ≤
      130 * ((encDeMorganFormula x).length + 1) by omega)
    (show 2 * (x.1.size + 11) + 1 ≤ 24 * ((encDeMorganFormula x).length + 1) by omega)
  nlinarith only [h1, Nat.one_le_pow 2 ((encDeMorganFormula x).length + 1) (Nat.succ_pos _)]

private theorem talPoly_mul_pow_le {L E e X d : ℕ} (he : 3 * E + 1 ≤ e) (hd : d ≤ E)
    (hX : X ≤ 30000000 * (L + 1) ^ 3) :
    (L + 1) * X ^ d ≤ 30000000 ^ E * (L + 1) ^ e := by
  have h1 : X ^ d ≤ 30000000 ^ E * (L + 1) ^ (3 * E) :=
    ((Nat.pow_le_pow_left hX d).trans_eq (by rw [Nat.mul_pow, ← pow_mul])).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left 3 hd)))
  exact (Nat.mul_le_mul_left _ h1).trans <|
    (show (L + 1) * (30000000 ^ E * (L + 1) ^ (3 * E)) = 30000000 ^ E * (L + 1) ^ (3 * E + 1) by
      rw [pow_succ]
      ring).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) he))

private theorem talPoly_mul_pow_le_P {q n L E e K X d : ℕ} (he : 3 * E + 1 ≤ e)
    (hd : d ≤ E) (hK : 30000000 ^ E ≤ K) (hX : X ≤ 30000000 * (L + 1) ^ 3) :
    (L + 1) * X ^ d ≤ K * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ e) :=
  (talPoly_mul_pow_le he hd hX).trans <|
    (Nat.mul_le_mul_right _ hK).trans
      (Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))

private theorem talExpPoly_mul_pow_le {q C_nat n L E e K A d : ℕ}
    (hp : TalParamsOK q C_nat n) (hd : d ≤ E) (he : 3 * E + 1 ≤ e)
    (hK : 30000000 ^ E ≤ K) (hA : A ≤ 30000000 * (L + 1) ^ 3) :
    (L + 1) * ((2 ^ (n - talM q n) + 1) * A ^ d) ≤
      2 * (K * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ e)) := by
  have hroot : Nat.nthRoot q n ≤ talM q n :=
    (Nat.mul_one _).symm.trans_le ((Nat.mul_le_mul_left _ hp.hm1).trans_eq (sq _).symm)
  have h2m : 2 ^ (n - talM q n) ≤ 2 ^ (n - Nat.nthRoot q n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2pos : 1 ≤ 2 ^ (n - Nat.nthRoot q n) := Nat.one_le_two_pow
  calc (L + 1) * ((2 ^ (n - talM q n) + 1) * A ^ d)
      = (2 ^ (n - talM q n) + 1) * ((L + 1) * A ^ d) := by ring
    _ ≤ (2 * 2 ^ (n - Nat.nthRoot q n)) * (30000000 ^ E * (L + 1) ^ e) :=
        Nat.mul_le_mul (by omega) (talPoly_mul_pow_le he hd hA)
    _ = 2 * (30000000 ^ E * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ e)) := by ring
    _ ≤ 2 * (K * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ e)) := by gcongr

private theorem talIter_node_bounds {q C_nat : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n) (hC : HastadBound q C_nat x.1)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1) (k : ℕ) :
    let L := (encDeMorganFormula x).length
    let stk := (shrinkRound q C_nat)^[k] (talInitState x)
    (encRoundHdr (roundHdr stk)).length ≤ 5 * (300000 * (L + 1) ^ 3) ∧
    listMax (fun r => (encFormulaNode r).length) stk.good ≤ 300000 * (L + 1) ^ 3 ∧
    stk.good.length ≤ 2 ^ (x.1 - talM q x.1) ∧
    stk.good.length.size ≤ L + 1 ∧
    (encNat stk.bad).length ≤ L + 1 := by
  intro L stk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := (shrinkRound_trajectory hq x hC hguard hp).1 k
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have hl0_le_L : leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ≤ L :=
    leafCountToks_init_le_length_encDeMorganFormula x
  have htab : (encList encMinNnfEntry (buildMinNnfTable (2 * talK x.1) (x.1 + 64))).length ≤
      300000 * (L + 1) ^ 3 := length_encList_buildMinNnfTable_le x
  have hL1_3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hstk_len2m : stk.good.length ≤ 2 ^ (x.1 - talM q x.1) :=
    h7.trans (Nat.pow_le_pow_right (by decide) (by grind))
  refine ⟨?_, listMax_le fun nd hnd => ?_, hstk_len2m,
    Nat.size_le.2 (hstk_len2m.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))), ?_⟩
  · have hbase : 6 * x.1 +
        2 * (leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64) + 10 ≤
        300000 * (L + 1) ^ 3 := by omega
    dsimp only [L, stk] at *
    enc_len [encRoundHdr_apply, encRoundHdrFields, encRoundEnv_apply, encRoundEnvFields,
      roundHdr, h1]
  · obtain ⟨H, htok, hcf, hHL, _, hnd_v, hlt, _⟩ := h6 nd hnd
    have hfn : (encFormulaNode nd).length ≤ 64 * (x.1 + stk.lCur + 2) ^ 2 := by
      simpa [htok] using length_encFormulaNode_le hcf hHL hnd_v hlt
    exact hfn.trans <|
      (Nat.mul_le_mul_left 64
        (Nat.pow_le_pow_left (show x.1 + stk.lCur + 2 ≤ 66 * (L + 1) by grind) 2)).trans <|
        (show 64 * (66 * (L + 1)) ^ 2 = 278784 * (L + 1) ^ 2 by ring).trans_le <|
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  · rw [encNat_apply, Nat.size_eq_bits_len]
    have hsat_le : satCountOnVars (List.range x.1)
        (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ≤ 2 ^ x.1 :=
      (satCountOnVars_init_eq x).trans_le ((Finset.card_le_univ _).trans_eq (by simp [BitString]))
    exact (Nat.size_le.2 (((by grind : stk.bad ≤ _).trans hsat_le).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))).trans (by omega)

private theorem talSrCost_iterate_bounds {q C_nat : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n) (hC : HastadBound q C_nat x.1)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1)
    {E e K dSR : ℕ} (hE : 1 ≤ E) (hdSR : dSR ≤ E)
    (he : 3 * E + 1 ≤ e) (hK : 30000000 ^ E ≤ K) (k : ℕ) :
    let L := (encDeMorganFormula x).length
    let P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
    let stk := (shrinkRound q C_nat)^[k] (talInitState x)
    (L + 1) * (encRoundState stk).length ≤ 16 * P ∧
    (L + 1) * talSrCost q C_nat dSR stk ≤ 24 * P := by
  intro L P stk
  obtain ⟨hstk_hdr, hstk_max, hstk_len2m, hstk_sz, hstk_bad⟩ :=
    talIter_node_bounds hq x hC hguard hp k
  have h8 : roundWork q C_nat stk ≤ 2 * 2 ^ (x.1 - talM q x.1) :=
    ((shrinkRound_trajectory hq x hC hguard hp).1 k).2.2.2.2.2.2.2
  have hL1_3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hpowP_L : ∀ {X : ℕ}, X ≤ 30000000 * (L + 1) ^ 3 → (L + 1) * X ≤ P := fun hX => by
    simpa only [pow_one] using talPoly_mul_pow_le_P he hE hK hX
  have hbig_arg : (encRoundHdr (roundHdr stk)).length +
      listMax (fun r => (encFormulaNode r).length) stk.good +
      stk.good.length.size + (encNat stk.bad).length + 1 ≤ 30000000 * (L + 1) ^ 3 := by grind
  have hstk_enc_L : (L + 1) * (encRoundState stk).length ≤ 16 * P := by
    have hgood_enc : (L + 1) * (encList encFormulaNode stk.good).length ≤ 2 * P :=
      (Nat.mul_le_mul_left (L + 1) <|
        ((length_encList_le encFormulaNode stk.good (b := 300000 * (L + 1) ^ 3) fun nd hnd =>
          (le_listMax (f := fun r => (encFormulaNode r).length) hnd).trans hstk_max).trans
          (Nat.mul_le_mul_right _ hstk_len2m)).trans
          (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans <| by
        simpa only [pow_one] using talExpPoly_mul_pow_le hp hE he hK
          (show 2 * (300000 * (L + 1) ^ 3) + 1 ≤ 30000000 * (L + 1) ^ 3 by omega)
    have hst_le : (encRoundState stk).length ≤
        4 * (encRoundHdr (roundHdr stk)).length + 2 * (encList encFormulaNode stk.good).length +
          ((encNat stk.bad).length + 4) := by
      enc_len [encRoundState_apply, encRoundStateFields, encRoundHdr_apply, encRoundHdrFields,
        roundHdr, -encUnary_apply]
    nlinarith [hpowP_L (X := (encRoundHdr (roundHdr stk)).length) (by grind),
      hpowP_L (X := (encNat stk.bad).length + 4) (by grind)]
  refine ⟨hstk_enc_L, ?_⟩
  dsimp only [talSrCost]
  set B := ((encRoundHdr (roundHdr stk)).length +
    listMax (fun r => (encFormulaNode r).length) stk.good +
    stk.good.length.size + (encNat stk.bad).length + 1) ^ dSR
  have hpart : (L + 1) * ((2 ^ (x.1 - talM q x.1) + 1) * B) ≤ 2 * P :=
    talExpPoly_mul_pow_le hp hdSR he hK hbig_arg
  have hmul : (L + 1) * ((roundWork q C_nat stk + 1) * B) ≤ 6 * P :=
    (Nat.mul_le_mul_left (L + 1) (Nat.mul_le_mul_right B (by omega :
      roundWork q C_nat stk + 1 ≤ 3 * (2 ^ (x.1 - talM q x.1) + 1)))).trans <|
      (show (L + 1) * (3 * (2 ^ (x.1 - talM q x.1) + 1) * B) =
          3 * ((L + 1) * ((2 ^ (x.1 - talM q x.1) + 1) * B)) by ring).trans_le (by linarith)
  rw [Nat.mul_add]
  omega

private theorem talFinalStage_work_bound {q C_nat : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n) (hC : HastadBound q C_nat x.1)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1)
    {E e K dFin : ℕ} (hdFin : dFin ≤ E)
    (he : 3 * E + 1 ≤ e) (hK : 30000000 ^ E ≤ K) :
    let L := (encDeMorganFormula x).length
    let P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
    let stT := (shrinkRound q C_nat)^[Nat.log 2 (x.1 + 4)] (talInitState x)
    let m := talM q x.1
    let l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
    let bKey := (2 * (l0 + 64) + 1) * (2 * (x.1.size + 11) + 1) + 2
    (stT.good.length * 2 ^ (stT.nCur - m) + (talFinalUniq m bKey stT).length * 2 ^ m + 1) *
      (m + bKey + stT.nCur + stT.good.length.size +
        listMax (fun r => (encFormulaNode r).length) stT.good +
        (encNat stT.bad).length + 1) ^ dFin ≤ 10 * P := by
  intro L P stT m l0 bKey
  obtain ⟨hA_raw, _, hU_le⟩ := shrinkRound_trajectory hq x hC hguard hp
  obtain ⟨_, hstopT, hnT_le, _, _, _, hlenT, _⟩ := hA_raw (Nat.log 2 (x.1 + 4))
  obtain ⟨_, hmaxT, _, hszT, hbadT⟩ := talIter_node_bounds hq x hC hguard hp (Nat.log 2 (x.1 + 4))
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have hL1_3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hbKey_le : bKey ≤ 4000 * (L + 1) ^ 3 :=
    (bKey_le x).trans (Nat.mul_le_mul_left 4000 (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
  have hL_2m : stT.good.length * 2 ^ (stT.nCur - m) ≤ 2 ^ (x.1 - m) :=
    (Nat.mul_le_mul_right _ hlenT).trans_eq <| (pow_add ..).symm.trans (congrArg (2 ^ ·) (by grind))
  exact (Nat.mul_le_mul_right _ (by grind : _ ≤ 2 * (2 ^ (x.1 - m) + 1))).trans <|
    (Nat.mul_assoc ..).trans_le <|
      (Nat.mul_le_mul_left 2 ((Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans
        (talExpPoly_mul_pow_le hp hdFin he hK (by grind)))).trans (by omega)

private theorem length_encSmallInput_le (x : Σ n, Formula signature n) :
    (encProd encNat (encList encWeightedNode)
      (x.1, [⟨List.range x.1, simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩])).length ≤
      300000 * ((encDeMorganFormula x).length + 1) ^ 3 := by
  set L := (encDeMorganFormula x).length
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have hL1_2 : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hL2_3 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hfn : (encFormulaNode ⟨List.range x.1,
      simplifyNnfToks (formulaTokensToNnf x.2.tokens)⟩).length ≤ 256 * (L + 1) ^ 2 := by
    have hl0 := leafCountToks_init_le_length_encDeMorganFormula x
    rw [formulaTokensToNnf_eq, simplifyNnfToks_eq, leafCountToks_nnfToTokens] at hl0
    have h1 := length_encFormulaNode_le (nnfSimplify_isConstOrNoConst _) hl0 List.nodup_range
      fun u hu => List.mem_range.1 hu
    rw [← simplifyNnfToks_eq, ← formulaTokensToNnf_eq] at h1
    exact h1.trans <| (Nat.mul_le_mul_left 64
      (Nat.pow_le_pow_left (show x.1 + L + 2 ≤ 2 * (L + 1) by omega) 2)).trans_eq (by ring)
  have := Nat.size_le_self x.1
  enc_len [encWeightedNode_apply, encWeightedNodeFields, encFormulaNode_apply,
    encFormulaNodeFields, encNat_apply, Nat.size_eq_bits_len, Nat.size_one] at hfn ⊢

private theorem talSmallBranch_work_le {q N₀ E e dBF : ℕ} (x : Σ n, Formula signature n)
    (hlt : x.1 < N₀) (hdBF : dBF ≤ E) (he : 3 * E + 1 ≤ e) :
    let L := (encDeMorganFormula x).length
    let P := (30000000 ^ E * 2 ^ N₀ + 100) * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
    let smNode : WeightedNode :=
      ⟨List.range x.1, simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩
    (x.1 + 1) * (1 * 2 ^ x.1 + 1) *
      (x.1 + (1 : ℕ).size + listMax (fun q => (encWeightedNode q).length) [smNode] + 1) ^ dBF ≤
      P := by
  intro L P smNode
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have hL1_3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hsm : listMax (fun q => (encWeightedNode q).length) [smNode] ≤ 300000 * (L + 1) ^ 3 :=
    (listMax_le fun q hq => by
      rw [List.mem_singleton.1 hq]
      enc_len [smNode]).trans (length_encSmallInput_le x)
  have h2x : 1 * 2 ^ x.1 + 1 ≤ 2 ^ N₀ :=
    ((Nat.add_le_add_left Nat.one_le_two_pow _).trans_eq (by
      rw [Nat.one_mul, ← Nat.mul_two, ← pow_succ])).trans (Nat.pow_le_pow_right (by decide) hlt)
  rw [Nat.mul_comm (x.1 + 1), Nat.mul_assoc, Nat.size_one]
  exact (Nat.mul_le_mul h2x ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hn_le_L 1)).trans
    (talPoly_mul_pow_le he hdBF (by omega)))).trans <| by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ N₀)]
      exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)

/-- Arithmetic domination bounds for every branch of `talSharpSAT q C_nat N₀`. -/
theorem talSharpSAT_branch_bounds {q C_nat N₀ : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : N₀ ≤ x.1 → TalParamsOK q C_nat x.1)
    {dG dSm dSmIn dBF dTmax dSt0 dSR dFP dFin : ℕ} :
    let E := dG + dSm + dSmIn + dBF + dTmax + dSt0 + dSR + dFP + dFin + 4
    let e := 3 * E + 3
    let K := 30000000 ^ E * 2 ^ N₀ + 100
    let L := (encDeMorganFormula x).length
    let P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
    let Riter := listMax
      (fun k => talSrCost q C_nat dSR ((shrinkRound q C_nat)^[k] (talInitState x)))
      (List.range (Nat.log 2 (x.1 + 4) + 1))
    let Biter := listMax
      (fun k => (encRoundState ((shrinkRound q C_nat)^[k] (talInitState x))).length)
      (List.range (Nat.log 2 (x.1 + 4) + 1))
    (L + 1) ^ dG ≤ P ∧
    L ≤ P ∧
    (L + 1) ^ dSm ≤ P ∧
    (x.1 < N₀ →
      (L + 1) ^ dSmIn ≤ P ∧
      (encProd encNat (encList encWeightedNode)
        (x.1, [⟨List.range x.1,
          simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩])).length ≤ P ∧
      (x.1 + 1) * (1 * 2 ^ x.1 + 1) *
        (x.1 + (1 : ℕ).size + listMax (fun q => (encWeightedNode q).length)
          [⟨List.range x.1,
            simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩] + 1) ^ dBF ≤ P) ∧
    (x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16) → N₀ ≤ x.1 →
      let stT := (shrinkRound q C_nat)^[Nat.log 2 (x.1 + 4)] (talInitState x)
      let m := talM q x.1
      let l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
      let bKey := (2 * (l0 + 64) + 1) * (2 * (x.1.size + 11) + 1) + 2
      (L + 1) ^ dFP ≤ P ∧
      (L + 1) ^ dTmax ≤ P ∧
      (L + 1) ^ dSt0 ≤ P ∧
      (Nat.log 2 (x.1 + 4) + 1) * (Riter + Biter +
        ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2) ≤ 60 * P ∧
      (encFinalIn ⟨m, bKey, stT⟩).length ≤ 30 * P ∧
      (stT.good.length * 2 ^ (stT.nCur - m) +
        (talFinalUniq m bKey stT).length * 2 ^ m + 1) *
        (m + bKey + stT.nCur + stT.good.length.size +
          listMax (fun r => (encFormulaNode r).length) stT.good +
          (encNat stT.bad).length + 1) ^ dFin ≤ 10 * P) := by
  intro E e K L P Riter Biter
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have hK_ge : 30000000 ^ E ≤ K :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos N₀)).trans (Nat.le_add_right _ _)
  have hL1_3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hpowP_L : ∀ {X d : ℕ}, d ≤ E → X ≤ 30000000 * (L + 1) ^ 3 → (L + 1) * X ^ d ≤ P :=
    fun hd hX => talPoly_mul_pow_le_P (by omega) hd hK_ge hX
  have hpowP0 : ∀ {X d : ℕ}, d ≤ E → X ≤ 30000000 * (L + 1) ^ 3 → X ^ d ≤ P :=
    fun hd hX => (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (hpowP_L hd hX)
  have hL_pow : ∀ d ≤ E, (L + 1) ^ d ≤ P := fun d hd => hpowP0 hd (by omega)
  refine ⟨hL_pow dG (by omega),
    (Nat.le_succ L).trans (by simpa only [pow_one] using hL_pow 1 (by omega)),
    hL_pow dSm (by omega), fun hlt => ?_, fun hguard hn_ge => ?_⟩
  · exact ⟨hL_pow dSmIn (by omega),
      (by
        simpa only [pow_one] using hpowP0 (d := 1) (by omega)
          ((length_encSmallInput_le x).trans (Nat.mul_le_mul_right _ (by decide)))),
      talSmallBranch_work_le x hlt (by omega) (by omega)⟩
  · intro stT m l0 bKey
    have hp := hN₀ hn_ge
    have hstep_k := fun k => talSrCost_iterate_bounds (E := E) (e := e) (K := K) (dSR := dSR)
      hq x hC hguard hp (by omega) (by omega) (by omega) hK_ge k
    have hlog_le_L : Nat.log 2 (x.1 + 4) + 1 ≤ L + 1 :=
      Nat.add_le_add_right (Nat.le_of_lt_succ ((Nat.log_lt_of_lt_pow (by omega)
        (show x.1 + 4 < 2 ^ (x.1 + 1) by
          have := Nat.pow_le_pow_right (by decide : 0 < 2)
            ((Nat.mul_le_mul_left 2 (Nat.one_le_pow 2 _ hp.hm1)).trans (talParams_hm_le_half hp))
          have := Nat.lt_two_pow_self (n := x.1)
          rw [pow_succ]
          omega)).trans_le (by omega))) 1
    have hiter_T : (Nat.log 2 (x.1 + 4) + 1) * (Riter + Biter +
        ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2) ≤ 60 * P := by
      have hR : (L + 1) * Riter ≤ 24 * P :=
        mul_listMax_le (L + 1) _ _ (24 * P) fun k _ => (hstep_k k).2
      have hB : (L + 1) * Biter ≤ 16 * P :=
        mul_listMax_le (L + 1) _ _ (16 * P) fun k _ => (hstep_k k).1
      have hlog2_L := hpowP_L (X := (encNat (Nat.log 2 (x.1 + 4))).length + 1) (d := 2) (by omega)
        (by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact (Nat.add_le_add_right (Nat.size_le_self _) 1).trans (by omega))
      exact (Nat.mul_le_mul_right _ hlog_le_L).trans <| by
        rw [Nat.mul_add, Nat.mul_add]
        omega
    have hfin_in : (encFinalIn ⟨m, bKey, stT⟩).length ≤ 30 * P := by
      have hstT_enc : (encRoundState stT).length ≤ 16 * P :=
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (hstep_k (Nat.log 2 (x.1 + 4))).1
      have hfp_P : (encProd encUnary encUnary (m, bKey)).length ≤ P := by
        have : 2 * m ≤ x.1 := talParams_hm_le_half hp
        have hL2_3 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
        have hbKey : bKey ≤ 4000 * (L + 1) ^ 2 := bKey_le x
        simpa only [pow_one] using hpowP0 (d := 1) (by omega) (by enc_len)
      enc_len [encFinalIn_apply, encFinalInFields, -encUnary_apply] at hfp_P ⊢
    exact ⟨hL_pow dFP (by omega), hL_pow dTmax (by omega), hL_pow dSt0 (by omega), hiter_T, hfin_in,
      talFinalStage_work_bound (E := E) (e := e) (K := K) (dFin := dFin) hq x hC hguard hp
        (by omega) (by omega) hK_ge⟩

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
