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
import CslibFrontier.Foundations.Data.Finset.DecodeFinEquiv
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Tactic.Ring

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
    (hnd : vars.Nodup) (hlt : ∀ u ∈ vars, u < n)
    (hvars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars) :
    satCountOnVars (List.range vars.length) (renameNnfToks vars (nnfToTokens H)) =
      satCountOnVars vars (nnfToTokens H) := by
  classical
  cases hve : vars with
  | nil =>
    have hren : renameNnfToks [] (nnfToTokens H) = nnfToTokens (nnfRename id H) :=
      nnfToTokens_rename_eq id H [].idxOf fun i hi => absurd (hve ▸ hvars i hi) List.not_mem_nil
    simp only [List.length_nil, List.range_zero, satCountOnVars, hren]
    rw [evalNnfToks_eq (nnfRename id H) (fun _ => false) [] (fun _ => by simp),
      evalNnfToks_eq H (fun _ => false) [] (fun _ => by simp), eval_nnfRename]
    rfl
  | cons v0 vs0 =>
    rw [← hve]
    let m := vars.length
    let σ : Fin n → Fin m := fun i =>
      if h : i.val ∈ vars then ⟨vars.idxOf i.val, List.idxOf_lt_length_of_mem h⟩
      else ⟨0, by simp [m, hve]⟩
    let Hloc : DMFormula m := nnfRename σ H
    have hren : renameNnfToks vars (nnfToTokens H) = nnfToTokens Hloc :=
      nnfToTokens_rename_eq σ H vars.idxOf fun i hi => by simp [σ, hvars i hi]
    have h1 := two_pow_mul_satCountOnVars (List.range m) Hloc List.nodup_range
      (fun u hu => List.mem_range.1 hu) (fun i _ => List.mem_range.2 i.isLt)
    simp only [List.length_range, Nat.sub_self, pow_zero, one_mul] at h1
    let proj : BitString n → BitString m := fun x j =>
      x ⟨vars[j.val], hlt _ (List.getElem_mem j.isLt)⟩
    let varSet := decodeFinEquiv (Equiv.refl (Fin n)) vars
    have heval : ∀ x : BitString n, Hloc.eval (proj x) = H.eval x := fun x => by
      rw [eval_nnfRename]
      refine dependsOn_nnf_of_occ_zero (S := varSet)
        (fun i hi => by_contra fun h0 => hi (mem_decodeFinEquiv.2 (hvars i h0))) fun i hi => ?_
      have him : i.val ∈ vars := mem_decodeFinEquiv.1 hi
      simp only [Function.comp_apply, proj, σ, him, ↓reduceDIte]
      exact congrArg x (Fin.ext (List.getElem_idxOf _))
    have hfib := card_filter_eq_two_pow_mul_of_fiber (fun x : BitString n => H.eval x = true)
      (Finset.univ.filter fun y : BitString m => Hloc.eval y = true) proj varSetᶜ
      (fun y i => y (σ i)) (fun x hx => by simpa [heval] using hx) fun y hy x => by
        simp only [Finset.mem_compl, not_not, varSet, mem_decodeFinEquiv, Equiv.refl_apply]
        refine ⟨fun ⟨_, hxy⟩ i him => ?_, fun hx => ?_⟩
        · rw [← hxy]
          simp only [proj, σ, him, ↓reduceDIte]
          exact congrArg x (Fin.ext (List.getElem_idxOf _).symm)
        · have hp : proj x = y := funext fun j => by
            have hmem := List.getElem_mem j.isLt
            simpa only [proj, σ, hmem, ↓reduceDIte, hnd.idxOf_getElem j.val j.isLt] using
              hx ⟨vars[j.val], hlt _ hmem⟩ hmem
          exact ⟨(heval x).symm ▸ hp ▸ (Finset.mem_filter.1 hy).2, hp⟩
    rw [Finset.card_compl, Fintype.card_fin, card_decodeFinEquiv hnd hlt] at hfib
    rw [hren, h1]
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (n - m))
      ((two_pow_mul_satCountOnVars vars H hnd hlt hvars).trans hfib).symm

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
    have hstep1 : ∀ q ∈ branchWeightedPass^[k] L,
        (branchWeightedStep q).length = 2 ∧
        (∀ r ∈ branchWeightedStep q, r.weight = 1 ∧
          GoodNodeInv n (nT - (k + 1)) lT ⟨r.vars, r.toks⟩) ∧
        ((branchWeightedStep q).map fun r => satCountOnVars r.vars r.toks).sum =
          satCountOnVars q.vars q.toks := fun q hq => by
      obtain ⟨hq2, H, htok, _, hHL, hlen, hnd, hlt, hvars⟩ := hall q hq
      dsimp only at htok hlen hnd hlt hvars
      cases hvs : q.vars with
      | nil =>
        rw [hvs, List.length_nil] at hlen
        omega
      | cons v vs =>
        rw [hvs, List.length_cons] at hlen
        rw [hvs, List.nodup_cons] at hnd
        have hbr : ∀ b : Bool, GoodNodeInv n (nT - (k + 1)) lT
            ⟨vs, restrictNnfToks [(v, b)] (nnfToTokens H)⟩ := fun b => by
          obtain ⟨htok', hcf', hsz', _, hv', _⟩ :=
            restrictNnfToks_single_cons_spec (hlt v (hvs ▸ List.mem_cons_self ..)) b H (hvs ▸ hvars)
          exact ⟨_, htok', hcf', hsz'.trans hHL, show vs.length = nT - (k + 1) by omega, hnd.2,
            fun u hu => hlt u (hvs ▸ List.mem_cons_of_mem _ hu), hv'⟩
        refine ⟨by simp [branchWeightedStep, hvs], fun r hr => ?_, by
          simp only [branchWeightedStep, hvs, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero, satCountOnVars]⟩
        simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact ⟨hq2, by simpa only [htok] using hbr _⟩
    refine ⟨?_, fun q hq => ?_, ?_⟩
    · rw [branchWeightedPass, List.length_flatMap_of_forall_length_eq fun q hq => (hstep1 q hq).1,
        hl, pow_succ]
      ring
    · obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
      exact (hstep1 r hr).2.1 q hqr
    · rw [branchWeightedPass, List.sum_map_flatMap,
        List.map_congr_left (g := fun q : WeightedNode => satCountOnVars q.vars q.toks)
          fun q hq => (hstep1 q hq).2.2, hsum]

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
  set sorted := radixSortLSB bKey keyed
  obtain ⟨_, hlv_inv, hlv_sum⟩ := branchWeightedPass_good_inv (n := n) (nT := stT.nCur) (lT := lT)
    (stT.nCur - m) (Nat.sub_le _ _) (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨rfl, hgood p hp⟩
  have hkey_inj : ∀ a ∈ sorted, ∀ b ∈ sorted, a.1 = b.1 → a.2 = b.2 := fun a ha b hb heq => by
    obtain ⟨qa, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey keyed).mem_iff.1 ha)
    obtain ⟨qb, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey keyed).mem_iff.1 hb)
    exact encNnfToks.injective (List.append_cancel_right heq)
  have hren : (keyed.map fun p => satCountOnVars (List.range m) p.2).sum =
      (leaves.map fun q => satCountOnVars q.vars q.toks).sum := by
    rw [show keyed.map _ = _ from List.map_map]
    refine congrArg List.sum <| List.map_congr_left fun q hq => ?_
    obtain ⟨_, H, htok, _, _, hlen, hnd, hlt, hvars⟩ := hlv_inv q hq
    dsimp only at htok hlen hnd hlt hvars
    have hm_eq : q.vars.length = m := by omega
    simp only [Function.comp_apply, htok, ← hm_eq]
    exact satCountOnVars_rename H hnd hlt hvars
  rw [bruteForceWeighted_eq m _ (fun q hq => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
      simp), List.map_map]
  change stT.bad +
    ((dedupSorted sorted).map fun p => p.2 * satCountOnVars (List.range m) p.1).sum = _
  rw [dedupSorted_weighted_sum (satCountOnVars (List.range m)) sorted hkey_inj,
    ((perm_radixSortLSB bKey keyed).map
      (fun p : KeyTok => satCountOnVars (List.range m) p.2)).sum_eq,
    hren, hlv_sum, List.map_map]
  rfl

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
  obtain ⟨_, hlv_inv, _⟩ := branchWeightedPass_good_inv (n := n) (nT := stT.nCur) (lT := lT)
    (stT.nCur - m) (Nat.sub_le _ _) (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨rfl, hgood p hp⟩
  have hts_valid : ∀ rt ∈ ts, rt.length ≤ 2 * lT + 1 ∧
      (∀ t ∈ rt, ValidNnfTok m t) ∧ (encNnfToks rt).length < bKey := fun rt hrt => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hrt
    obtain ⟨_, H, htok, hcf, hHL, hlen, _, _, hvars⟩ := hlv_inv q hq
    dsimp only at htok hlen hvars
    have hm_eq : q.vars.length = m := by omega
    have hrt_len : (renameNnfToks q.vars q.toks).length ≤ 2 * lT + 1 := by
      rw [renameNnfToks, List.length_map, htok]
      exact (length_nnfToTokens_le_two_mul_add_one hcf).trans (by omega)
    have htok_val : ∀ t ∈ renameNnfToks q.vars q.toks, ValidNnfTok m t := fun t ht => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (htok ▸ ht)
      rcases mem_nnfToTokens_valid H hu with ⟨i, hi, h0 | h1, hvi⟩ | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨by simp [renameTok, h0], by
          simpa [renameTok, h0, hvi] using hm_eq ▸ List.idxOf_lt_length_of_mem (hvars i hi)⟩
      · exact Or.inr (Or.inl ⟨by simp [renameTok, h1], by
          simpa [renameTok, h1, hvi] using hm_eq ▸ List.idxOf_lt_length_of_mem (hvars i hi)⟩)
      all_goals simp [ValidNnfTok, renameTok]
    exact ⟨hrt_len, htok_val,
      ((length_encList_le encNnfTok _ (b := m.size + 11) fun _ ht =>
        length_encNnfTok_le_of_valid (htok_val _ ht)).trans
        (Nat.mul_le_mul_right _ hrt_len)).trans_lt hbKey⟩
  set U := (dedupSorted (radixSortLSB bKey (ts.map fun t => (toksKey t, t)))).map Prod.fst
  have hnd : U.Nodup := by
    let B : ℕ → List KeyTok := fun k =>
      (ts.map fun t => (toksKey t, t)).filter fun p => evalBits bKey p.1 == k
    refine (show U = (dedupSorted ((List.range (2 ^ bKey)).flatMap B)).map Prod.fst by
      simp only [U, B, radixSortLSB_eq]) ▸
      dedupSorted_map_fst_nodup_of_flatMap _ B List.nodup_range (fun k _ x hx y hy => ?_)
        (fun k₁ _ k₂ _ hne x hx y hy h => ?_)
    · simp only [B, List.mem_filter, List.mem_map, beq_iff_eq] at hx hy
      obtain ⟨⟨t₁, ht₁, rfl⟩, he1⟩ := hx
      obtain ⟨⟨t₂, ht₂, rfl⟩, he2⟩ := hy
      exact congrArg toksKey <| evalBits_toksKey_inj (hts_valid t₁ ht₁).2.2
        (hts_valid t₂ ht₂).2.2 (he1.trans he2.symm)
    · simp only [B, List.mem_filter, List.mem_map, beq_iff_eq] at hx hy
      obtain ⟨⟨t₁, _, rfl⟩, he1⟩ := hx
      obtain ⟨⟨t₂, _, rfl⟩, he2⟩ := hy
      exact hne (by rw [← he1, ← he2, show t₁ = t₂ from h])
  have hsub : ∀ rt ∈ U, rt ∈ ts := fun rt hrt => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hrt
    obtain ⟨kt, hkt, hkt_eq⟩ := List.mem_map.1 (dedupSorted_mem_and_cnt _ p hp).1
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey _).mem_iff.1 hkt)
    exact hkt_eq ▸ ht'
  simpa [U] using length_le_pow_of_valid_nnfToks_inj U (fun i => U[i.val])
    (fun i => (hts_valid _ (hsub _ (List.getElem_mem i.isLt))).1)
    (fun i => (hts_valid _ (hsub _ (List.getElem_mem i.isLt))).2.1)
    (List.nodup_iff_injective_getElem.1 hnd)

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
