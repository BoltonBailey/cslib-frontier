/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs

import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Internal
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Active node invariant and final radix-sort deduplication stage for Tal `#FormulaSAT`

Defines `GoodNodeInv` and proves exact `#SAT` preservation (`talFinalStage_eq`) and the
distinct-formula cardinality bound (`talFinalUniq_length_le`) for the final stage.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function BatchEval.Internal
open scoped BigOperators

/-- Semantic invariant for a surviving good node on `n` total variables with `nCur` active
variables and leaf size `≤ lCur`. -/
@[expose]
def GoodNodeInv (n nCur lCur : ℕ) (node : FormulaNode) : Prop :=
  ∃ H : DMFormula n,
    node.toks = nnfToTokens H ∧ H.IsConstOrNoConst ∧
    H.leafSize ≤ lCur ∧ node.vars.length = nCur ∧ node.vars.Nodup ∧
    (∀ u ∈ node.vars, u < n) ∧ (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ node.vars)

private theorem satCountOnVars_rename {n : ℕ} {vars : List ℕ} (H : DMFormula n)
    (hvars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars) :
    satCountOnVars (List.range vars.length) (renameNnfToks vars (nnfToTokens H)) =
      satCountOnVars vars (nnfToTokens H) := by
  classical
  cases hve : vars with
  | nil =>
    rw [List.length_nil, List.range_zero, satCountOnVars, satCountOnVars, renameNnfToks,
      show renameTok [] =
        (fun t => if t.tag = 0 || t.tag = 1 then ⟨t.tag, [].idxOf t.varIdx⟩ else t) from rfl,
      nnfToTokens_rename_eq id H [].idxOf fun i hi => absurd (hve ▸ hvars i hi) List.not_mem_nil,
      evalNnfToks_eq (nnfRename id H) (fun _ => false) [] (fun _ => rfl),
      evalNnfToks_eq H (fun _ => false) [] (fun _ => rfl), eval_nnfRename]
    rfl
  | cons v0 vs0 =>
    rw [← hve]
    let σ : Fin n → Fin vars.length := fun i =>
      if h : i.val ∈ vars then ⟨vars.idxOf i.val, List.idxOf_lt_length_of_mem h⟩
      else ⟨0, by simp [hve]⟩
    have h1 := two_pow_mul_satCountOnVars (List.range vars.length) (nnfRename σ H)
      List.nodup_range (fun _ => List.mem_range.1) (fun i _ => List.mem_range.2 i.isLt)
    simp only [List.length_range, Nat.sub_self, pow_zero, one_mul, Finset.card_filter] at h1
    rw [renameNnfToks,
      show renameTok vars =
        (fun t => if t.tag = 0 || t.tag = 1 then ⟨t.tag, vars.idxOf t.varIdx⟩ else t) from rfl,
      nnfToTokens_rename_eq σ H vars.idxOf (fun i hi => by simp [σ, hvars i hi]), h1,
      satCountOnVars_eq_sum_bitString vars H]
    refine Finset.sum_congr rfl fun z _ => congrArg (fun b => if b = true then 1 else 0) <|
      (eval_nnfRename σ H z).trans <| dependsOn_nnf_of_occ_zero
        (S := Finset.univ.filter fun i : Fin n => i.val ∈ vars)
        (fun i hi => by_contra fun h0 => hi (by simp [hvars i h0]))
        fun i hi => by
          have him : i.val ∈ vars := by simpa using hi
          simp [σ, him, PartialAssignment.fill, partialOfFixList]

private theorem branchWeightedPass_good_inv {n nT lT : ℕ} :
    ∀ k, k ≤ nT → ∀ L : List WeightedNode,
      (∀ q ∈ L, q.weight = 1 ∧ GoodNodeInv n nT lT ⟨q.vars, q.toks⟩) →
      (branchWeightedPass^[k] L).length = L.length * 2 ^ k ∧
      (∀ q ∈ branchWeightedPass^[k] L, q.weight = 1 ∧ GoodNodeInv n (nT - k) lT ⟨q.vars, q.toks⟩) ∧
      ((branchWeightedPass^[k] L).map fun q => satCountOnVars q.vars q.toks).sum =
        (L.map fun q => satCountOnVars q.vars q.toks).sum := by
  intro k
  induction k with
  | zero => exact fun _ L hL => ⟨by simp, by simpa using hL, by simp⟩
  | succ k ih =>
    intro hk L hL
    rw [Function.iterate_succ_apply']
    obtain ⟨hl, hall, hsum⟩ := ih (by omega) L hL
    have hstep1 (q : WeightedNode) (hq : q ∈ branchWeightedPass^[k] L) :
        (branchWeightedStep q).length = 2 ∧
        (∀ r ∈ branchWeightedStep q, r.weight = 1 ∧
          GoodNodeInv n (nT - (k + 1)) lT ⟨r.vars, r.toks⟩) ∧
        ((branchWeightedStep q).map fun r => satCountOnVars r.vars r.toks).sum =
          satCountOnVars q.vars q.toks := by
      obtain ⟨hq2, H, htok, _, hHL, hlen, hnd, hlt, hvars⟩ := hall q hq
      cases hvs : q.vars with
      | nil => simp only [hvs, List.length_nil] at hlen; omega
      | cons v vs =>
        simp only [hvs, List.length_cons, List.nodup_cons] at hlen hnd
        refine ⟨by simp [branchWeightedStep, hvs], fun r hr => ?_,
          by simp [branchWeightedStep, hvs, satCountOnVars]⟩
        have hbr (b : Bool) : q.weight = 1 ∧
            GoodNodeInv n (nT - (k + 1)) lT ⟨vs, restrictNnfToks [(v, b)] q.toks⟩ :=
          let ⟨htok', hcf', hsz', _, hv', _⟩ := restrictNnfToks_single_cons_spec
            (hlt v (hvs ▸ List.mem_cons_self ..)) b H (hvs ▸ hvars)
          ⟨hq2, _, (congrArg _ htok).trans htok', hcf', hsz'.trans hHL,
            show vs.length = nT - (k + 1) by omega, hnd.2,
            fun u hu => hlt u (hvs ▸ List.mem_cons_of_mem _ hu), hv'⟩
        rcases (by simpa [branchWeightedStep, hvs] using hr) with rfl | rfl
        · exact hbr false
        · exact hbr true
    exact ⟨by rw [branchWeightedPass, List.length_flatMap_of_forall_length_eq fun q hq =>
        (hstep1 q hq).1, hl, pow_succ, Nat.mul_assoc],
      fun q hq => let ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq; (hstep1 r hr).2.1 q hqr,
      by rw [branchWeightedPass, List.sum_map_flatMap,
        List.map_congr_left (g := fun q : WeightedNode => satCountOnVars q.vars q.toks)
          fun q hq => (hstep1 q hq).2.2, hsum]⟩

private theorem finalLeaves_inv {n lT m : ℕ} {stT : RoundState}
    (hm : m ≤ stT.nCur) (hgood : ∀ nd ∈ stT.good, GoodNodeInv n stT.nCur lT nd) :
    let leaves := branchWeightedPass^[stT.nCur - m] (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩)
    (∀ q ∈ leaves, q.weight = 1 ∧ GoodNodeInv n m lT ⟨q.vars, q.toks⟩) ∧
    (leaves.map fun q => satCountOnVars q.vars q.toks).sum =
      (stT.good.map fun p => satCountOnVars p.vars p.toks).sum :=
  let ⟨_, hinv, hsum⟩ := branchWeightedPass_good_inv (n := n) (nT := stT.nCur) (lT := lT)
    (stT.nCur - m) (Nat.sub_le _ _) (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩) fun q hq =>
      let ⟨p, hp, hqp⟩ := List.mem_map.1 hq; hqp ▸ ⟨rfl, hgood p hp⟩
  ⟨fun q hq => by simpa only [Nat.sub_sub_self hm] using hinv q hq,
    by simpa only [List.map_map, Function.comp_def] using hsum⟩

/-- Exact `#SAT` preservation of `talFinalStage`. -/
theorem talFinalStage_eq {n lT m bKey : ℕ} {stT : RoundState}
    (hm : m ≤ stT.nCur)
    (hgood : ∀ nd ∈ stT.good, GoodNodeInv n stT.nCur lT nd) :
    talFinalStage m bKey stT =
      stT.bad + (stT.good.map fun p => satCountOnVars p.vars p.toks).sum := by
  unfold talFinalStage talFinalUniq
  dsimp only
  set leaves := branchWeightedPass^[stT.nCur - m] (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩)
  set keyed := leaves.map fun q =>
    (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)
  obtain ⟨hlv_inv, hlv_sum⟩ := finalLeaves_inv hm hgood
  have hkey_inj : ∀ a ∈ radixSortLSB bKey keyed, ∀ b ∈ radixSortLSB bKey keyed,
      a.1 = b.1 → a.2 = b.2 := fun a ha b hb heq => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey keyed).mem_iff.1 ha)
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey keyed).mem_iff.1 hb)
    exact encNnfToks.injective (List.append_cancel_right heq)
  rw [bruteForceWeighted_eq m _ (fun q hq => let ⟨_, _, hp⟩ := List.mem_map.1 hq; hp ▸ by simp),
    List.map_map]
  change stT.bad + ((dedupSorted (radixSortLSB bKey keyed)).map
    fun p => p.2 * satCountOnVars (List.range m) p.1).sum = _
  rw [dedupSorted_weighted_sum (satCountOnVars (List.range m)) _ hkey_inj,
    ((perm_radixSortLSB bKey keyed).map (fun p : KeyTok =>
      satCountOnVars (List.range m) p.2)).sum_eq, List.map_map, ← hlv_sum]
  exact congrArg (stT.bad + ·) <| congrArg List.sum <| List.map_congr_left fun q hq => by
    obtain ⟨_, H, htok, _, _, hlen, _, _, hvars⟩ := hlv_inv q hq
    dsimp only [Function.comp_apply] at htok hlen hvars ⊢
    rw [htok, ← hlen]
    exact satCountOnVars_rename H hvars

/-- Cardinality bound on the deduplicated unique formula list `talFinalUniq`: at most
`(2 * m + 5) ^ (2 * lT + 1)` distinct formulas of leaf size `≤ lT` on `Fin m`. -/
theorem talFinalUniq_length_le {n lT m bKey : ℕ} {stT : RoundState}
    (hm : m ≤ stT.nCur)
    (hgood : ∀ nd ∈ stT.good, GoodNodeInv n stT.nCur lT nd)
    (hbKey : (2 * lT + 1) * (2 * (m.size + 11) + 1) < bKey) :
    (talFinalUniq m bKey stT).length ≤ (2 * m + 5) ^ (2 * lT + 1) := by
  classical
  unfold talFinalUniq
  dsimp only
  set leaves := branchWeightedPass^[stT.nCur - m] (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩)
  set ts := leaves.map fun q => renameNnfToks q.vars q.toks
  rw [show (leaves.map fun q => (toksKey (renameNnfToks q.vars q.toks),
      renameNnfToks q.vars q.toks)) = ts.map fun t => (toksKey t, t) by
    simp only [ts, List.map_map, Function.comp_def]]
  obtain ⟨hlv_inv, _⟩ := finalLeaves_inv hm hgood
  have hts_valid (rt : List NnfTok) (hrt : rt ∈ ts) : rt.length ≤ 2 * lT + 1 ∧
      (∀ t ∈ rt, ValidNnfTok m t) ∧ (encNnfToks rt).length < bKey := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hrt
    obtain ⟨_, H, htok, hcf, hHL, hlen, _, _, hvars⟩ := hlv_inv q hq
    dsimp only at htok hlen hvars
    have hrt_len : (renameNnfToks q.vars q.toks).length ≤ 2 * lT + 1 :=
      ((List.length_map ..).trans (congrArg List.length htok)).trans_le
        ((length_nnfToTokens_le_two_mul_add_one hcf).trans (by omega))
    have htok_val : ∀ t ∈ renameNnfToks q.vars q.toks, ValidNnfTok m t := fun t ht => by
      rw [htok] at ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      rcases mem_nnfToTokens_valid H hu with ⟨i, hi, h0 | h1, hvi⟩ | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨by simp [renameTok, h0], by
          simpa [renameTok, h0, hvi] using hlen ▸ List.idxOf_lt_length_of_mem (hvars i hi)⟩
      · exact Or.inr (Or.inl ⟨by simp [renameTok, h1], by
          simpa [renameTok, h1, hvi] using hlen ▸ List.idxOf_lt_length_of_mem (hvars i hi)⟩)
      all_goals simp [ValidNnfTok, renameTok]
    exact ⟨hrt_len, htok_val, ((length_encList_le encNnfTok _ (b := m.size + 11) fun _ ht =>
      length_encNnfTok_le_of_valid (htok_val _ ht)).trans
      (Nat.mul_le_mul_right _ hrt_len)).trans_lt hbKey⟩
  set U := (dedupSorted (radixSortLSB bKey (ts.map fun t => (toksKey t, t)))).map Prod.fst
  have hnd : U.Nodup := by
    let B : ℕ → List KeyTok := fun k =>
      (ts.map fun t => (toksKey t, t)).filter fun p => evalBits bKey p.1 == k
    refine (show U = (dedupSorted ((List.range (2 ^ bKey)).flatMap B)).map Prod.fst by
      simp only [U, B, radixSortLSB_eq]) ▸
      dedupSorted_map_fst_nodup_of_flatMap _ B List.nodup_range (fun _ _ x hx y hy => by
        obtain ⟨⟨t₁, ht₁, rfl⟩, he1⟩ := by simpa [B] using hx
        obtain ⟨⟨t₂, ht₂, rfl⟩, he2⟩ := by simpa [B] using hy
        exact congrArg toksKey <| evalBits_toksKey_inj (hts_valid t₁ ht₁).2.2
          (hts_valid t₂ ht₂).2.2 (he1.trans he2.symm)) fun _ _ _ _ hne x hx y hy h => by
        obtain ⟨⟨t₁, _, rfl⟩, he1⟩ := by simpa [B] using hx
        obtain ⟨⟨t₂, _, rfl⟩, he2⟩ := by simpa [B] using hy
        subst h
        exact hne (he1.symm.trans he2)
  have hsub (rt : List NnfTok) (hrt : rt ∈ U) : rt ∈ ts := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hrt
    obtain ⟨kt, hkt, hkt_eq⟩ := List.mem_map.1 (dedupSorted_mem_and_cnt _ p hp).1
    obtain ⟨_, ht', rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey _).mem_iff.1 hkt)
    exact hkt_eq ▸ ht'
  simpa [U] using length_le_pow_of_valid_nnfToks_inj U (fun i => U[i.val])
    (fun i => (hts_valid _ (hsub _ (List.getElem_mem i.isLt))).1)
    (fun i => (hts_valid _ (hsub _ (List.getElem_mem i.isLt))).2.1)
    (List.nodup_iff_injective_getElem.1 hnd)

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
