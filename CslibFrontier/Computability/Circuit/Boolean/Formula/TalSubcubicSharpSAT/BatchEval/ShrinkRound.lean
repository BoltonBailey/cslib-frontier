/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.FinalStage
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Internal
import CslibFrontier.Foundations.Data.Finset.DecodeFinEquiv
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-round `#SAT` preservation and McDiarmid bad-node bound for `shrinkRound`

Proves exact `#SAT` preservation, `GoodNodeInv` preservation, and the McDiarmid bad-node tail bound
for one active step of `shrinkRound` (`shrinkRound_spec`).
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function BatchEval.Internal
open scoped BigOperators

private theorem iterate_flatMap_eq {α : Type} (pass : List α → List α) (step : α → List α)
    (hpass : ∀ l, pass l = l.flatMap step) (k : ℕ) (L : List α) :
    pass^[k] L = L.flatMap fun p => pass^[k] [p] := by
  induction k generalizing L with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, hpass, ih, List.flatMap_assoc]
    refine List.flatMap_congr fun p _ => ?_
    rw [Function.iterate_succ_apply, hpass, List.flatMap_singleton, ih]

private theorem iterate_flatMap_pair {α : Type} (pass : List α → List α) (step : α → List α)
    (hpass : ∀ l, pass l = l.flatMap step) {a a₀ a₁ : α} (hstep : step a = [a₀, a₁]) (k : ℕ) :
    pass^[k + 1] [a] = pass^[k] [a₀] ++ pass^[k] [a₁] := by
  rw [Function.iterate_succ_apply, hpass, List.flatMap_singleton, hstep,
    iterate_flatMap_eq pass step hpass]
  simp

private theorem length_add_of_partition {α : Type*} {A B C : List α}
    (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup)
    (hdisj : ∀ u, u ∈ A → u ∉ B) (hor : ∀ u, u ∈ A ∨ u ∈ B ↔ u ∈ C) :
    A.length + B.length = C.length := by
  have hnd : (A ++ B).Nodup :=
    List.nodup_append.2 ⟨hA, hB, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  simpa [List.length_append] using
    ((List.perm_ext_iff_of_nodup hnd hC).2 fun u => by simp only [List.mem_append, hor]).length_eq

private theorem varDegToks_nnfToTokens {n : ℕ} (i : Fin n) (H : DMFormula n) :
    varDegToks i.val (nnfToTokens H) = H.occ i := by
  induction H with
  | const c => cases c <;> simp [varDegToks, nnfToTokens, DMFormula.occ]
  | lit j p =>
    by_cases hji : j = i
    · subst hji
      cases p <;> simp [varDegToks, nnfToTokens, DMFormula.occ]
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      cases p <;> simp [varDegToks, nnfToTokens, DMFormula.occ, hji, hne]
  | and A B ihA ihB | or A B ihA ihB =>
    simp [varDegToks, nnfToTokens, DMFormula.occ] at ihA ihB ⊢
    omega

private theorem eraseDupsBy_append_take {l₁ l₂ : List ℕ} (hnd : l₁.Nodup) :
    ((l₁ ++ l₂).eraseDupsBy fun a b => decide (a = b)).take l₁.length = l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.cons_append, List.eraseDupsBy_cons, List.length_cons, List.take_succ_cons]
    congr 1
    rw [List.filter_append, List.filter_eq_self.2 fun y hy => by
      simp [show y ≠ x from fun h => hnd.1 (h ▸ hy)]]
    exact ih hnd.2

private theorem splitHeavyNode_spec {n nCur lCur : ℕ}
    {node : FormulaNode} (hinv : GoodNodeInv n nCur lCur node) :
    let hCnt := nCur / 10
    let dMax := 10 * lCur / nCur
    let res := splitHeavyNode hCnt dMax node
    res.heavyVars.length = hCnt ∧ res.lightVars.length = nCur - hCnt ∧
    res.heavyVars.Nodup ∧ res.lightVars.Nodup ∧
    (∀ u, u ∈ res.heavyVars → u ∉ res.lightVars) ∧
    (∀ u, u ∈ res.heavyVars ∨ u ∈ res.lightVars ↔ u ∈ node.vars) ∧
    (∀ u ∈ res.lightVars, varDegToks u node.toks ≤ dMax) := by
  classical
  obtain ⟨H, htok, _, hHL, hlen, hnd, hlt, _⟩ := hinv
  intro hCnt dMax
  dsimp only [splitHeavyNode]
  set heavyCand := node.vars.filter fun v => decide (dMax < varDegToks v node.toks)
  set ded := (heavyCand ++ node.vars).eraseDupsBy fun a b => decide (a = b)
  set hv := ded.take hCnt
  set vL := node.vars.filter fun v => !(hv.contains v)
  have hcand_nd : heavyCand.Nodup := hnd.filter _
  have hcand_sub : ∀ u ∈ heavyCand, u ∈ node.vars := fun u hu => (List.mem_filter.1 hu).1
  have hcand_le : heavyCand.length ≤ hCnt := by
    rcases Nat.eq_zero_or_pos nCur with rfl | hnCur_pos
    · simp [heavyCand, List.eq_nil_of_length_eq_zero hlen]
    have hsum_cand : heavyCand.length * (dMax + 1) ≤ lCur :=
      calc heavyCand.length * (dMax + 1)
          = ∑ _i ∈ decodeFinEquiv (Equiv.refl (Fin n)) heavyCand, (dMax + 1) := by
              rw [Finset.sum_const, smul_eq_mul,
                card_decodeFinEquiv hcand_nd fun u hu => hlt u (hcand_sub u hu)]
        _ ≤ ∑ i ∈ decodeFinEquiv (Equiv.refl (Fin n)) heavyCand, varDegToks i.val node.toks :=
              Finset.sum_le_sum fun i hi =>
                of_decide_eq_true (List.mem_filter.1 (mem_decodeFinEquiv.1 hi)).2
        _ ≤ ∑ i : Fin n, varDegToks i.val node.toks :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ ≤ lCur := by
              rw [htok]
              simp_rw [varDegToks_nnfToTokens]
              rwa [DMFormula.sum_occ_eq_leafSize]
    have h1 : 10 * lCur < nCur * (dMax + 1) := Nat.lt_mul_div_succ (10 * lCur) hnCur_pos
    by_contra hgt
    have := Nat.mul_le_mul_right (dMax + 1) (show hCnt + 1 ≤ heavyCand.length by omega)
    have : nCur < 10 * (hCnt + 1) := by
      dsimp only [hCnt]
      omega
    nlinarith
  have hded_nd : ded.Nodup := List.nodup_eraseDupsBy_eq _
  have hded_mem : ∀ u, u ∈ ded ↔ u ∈ node.vars := fun u => by
    simp only [ded, List.mem_eraseDupsBy_eq, List.mem_append]
    exact ⟨fun h => h.elim (hcand_sub u) id, Or.inr⟩
  have hded_len : ded.length = nCur :=
    ((List.perm_ext_iff_of_nodup hded_nd hnd).2 hded_mem).length_eq.trans hlen
  have hh_len : hv.length = hCnt := by
    simp only [hv, List.length_take, hded_len, hCnt]
    omega
  have hh_nd : hv.Nodup := (List.take_sublist _ _).nodup hded_nd
  have hdisj : ∀ u, u ∈ hv → u ∉ vL := fun u hu hvL =>
    (show u ∉ hv by simpa [vL] using (List.mem_filter.1 hvL).2) hu
  have hor : ∀ u, u ∈ hv ∨ u ∈ vL ↔ u ∈ node.vars := fun u =>
    ⟨fun h => h.elim (fun hu => (hded_mem u).1 (List.mem_of_mem_take hu))
      fun h2 => (List.mem_filter.1 h2).1, fun hu =>
        if h1 : u ∈ hv then Or.inl h1 else Or.inr (List.mem_filter.2 ⟨hu, by simp [h1]⟩)⟩
  have hvL_len : vL.length = nCur - hCnt := by
    have hpart : hv.length + vL.length = nCur :=
      (length_add_of_partition hh_nd (hnd.filter _) hnd hdisj hor).trans hlen
    dsimp only [hCnt] at hh_len ⊢
    omega
  refine ⟨hh_len, hvL_len, hh_nd, hnd.filter _, hdisj, hor, fun u hu => by_contra fun hgt => ?_⟩
  have hcm : u ∈ heavyCand :=
    List.mem_filter.2 ⟨(List.mem_filter.1 hu).1, decide_eq_true (by omega)⟩
  rw [← eraseDupsBy_append_take (l₂ := node.vars) hcand_nd] at hcm
  exact hdisj u ((List.take_prefix_take_left hcand_le).subset hcm) hu

private theorem satCountOnVars_congr_set {n : ℕ} {vars₁ vars₂ : List ℕ} (H : DMFormula n)
    (hnd₁ : vars₁.Nodup) (hnd₂ : vars₂.Nodup)
    (hlt₁ : ∀ u ∈ vars₁, u < n) (hlt₂ : ∀ u ∈ vars₂, u < n)
    (hlen : vars₁.length = vars₂.length)
    (hv₁ : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars₁)
    (hv₂ : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars₂) :
    satCountOnVars vars₁ (nnfToTokens H) = satCountOnVars vars₂ (nnfToTokens H) := by
  have h1 := two_pow_mul_satCountOnVars vars₁ H hnd₁ hlt₁ hv₁
  rw [hlen] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)
    (h1.trans (two_pow_mul_satCountOnVars vars₂ H hnd₂ hlt₂ hv₂).symm)

private theorem heavyBranchPass_spec {n : ℕ} :
    ∀ (hv vL : List ℕ) (H : DMFormula n),
      H.IsConstOrNoConst →
      (hv ++ vL).Nodup → (∀ u ∈ hv ++ vL, u < n) →
      (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ hv ++ vL) →
      let out := heavyBranchPass^[hv.length] [⟨hv, vL, nnfToTokens H⟩]
      out.length = 2 ^ hv.length ∧
      (∀ q ∈ out, q.heavyVars = [] ∧ q.lightVars = vL ∧
        ∃ H' : DMFormula n, q.toks = nnfToTokens H' ∧
          H'.IsConstOrNoConst ∧
          H'.leafSize ≤ H.leafSize ∧
          (∀ i : Fin n, H'.occ i ≤ H.occ i) ∧
          (∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ vL)) ∧
      (out.map fun q => satCountOnVars q.lightVars q.toks).sum =
        satCountOnVars (hv ++ vL) (nnfToTokens H) := by
  intro hv
  induction hv with
  | nil =>
    intro vL H hcf _ _ hvars
    refine ⟨rfl, fun q hq => ?_, rfl⟩
    simp only [List.length_nil, Function.iterate_zero, id_eq, List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, rfl, H, rfl, hcf, le_rfl, fun _ => le_rfl, fun i hi => by simpa using hvars i hi⟩
  | cons v vs ih =>
    intro vL H _ hnd hlt hvars
    simp only [List.cons_append, List.nodup_cons] at hnd
    have hvlt : v < n := hlt v (List.mem_cons_self ..)
    have hstep := iterate_flatMap_pair heavyBranchPass heavyBranchStep (fun _ => rfl)
      (a := ⟨v :: vs, vL, nnfToTokens H⟩) rfl vs.length
    obtain ⟨ht0, hcf0, hsz0, hd0, hv0, _⟩ := restrictNnfToks_single_cons_spec hvlt false H hvars
    obtain ⟨ht1, hcf1, hsz1, hd1, hv1, _⟩ := restrictNnfToks_single_cons_spec hvlt true H hvars
    obtain ⟨hl0, hm0, hs0⟩ := ih vL _ hcf0 hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hv0
    obtain ⟨hl1, hm1, hs1⟩ := ih vL _ hcf1 hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hv1
    simp only [List.length_cons, hstep, ht0, ht1]
    refine ⟨?_, fun q hq => ?_, ?_⟩
    · rw [List.length_append, hl0, hl1, pow_succ]
      omega
    · rcases List.mem_append.1 hq with hq0 | hq1
      · obtain ⟨a, b, H', h1, h2, h3, h4, h5⟩ := hm0 q hq0
        exact ⟨a, b, H', h1, h2, h3.trans hsz0, fun i => (h4 i).trans (hd0 i), h5⟩
      · obtain ⟨a, b, H', h1, h2, h3, h4, h5⟩ := hm1 q hq1
        exact ⟨a, b, H', h1, h2, h3.trans hsz1, fun i => (h4 i).trans (hd1 i), h5⟩
    · rw [List.map_append, List.sum_append, hs0, hs1]
      simp only [List.cons_append, satCountOnVars, ht0, ht1]

private theorem find?_reverse_of_nodup_fst {l : List (ℕ × Bool)} (hnd : (l.map Prod.fst).Nodup)
    (u : ℕ) :
    l.reverse.find? (fun p => decide (p.1 = u)) = l.find? (fun p => decide (p.1 = u)) := by
  by_cases hu : ∃ p ∈ l, p.1 = u
  · obtain ⟨p, hp, rfl⟩ := hu
    have hnd_rev : (l.reverse.map Prod.fst).Nodup := List.map_reverse ▸ List.nodup_reverse.2 hnd
    rw [List.find?_eq_some_of_nodup_map hnd_rev (List.mem_reverse.2 hp),
      List.find?_eq_some_of_nodup_map hnd hp]
  · rw [List.find?_eq_none.2 fun p hp => mt of_decide_eq_true fun h =>
          hu ⟨p, List.mem_reverse.1 hp, h⟩,
      List.find?_eq_none.2 fun p hp => mt of_decide_eq_true fun h => hu ⟨p, hp, h⟩]

private theorem fixBranchPass_spec (mt : List MacroTok) (J : List ℕ) :
    ∀ (fv : List ℕ) (acc : List (ℕ × Bool)),
      let out := fixBranchPass^[fv.length] [⟨mt, J, fv, acc⟩]
      out.length = 2 ^ fv.length ∧
      (∀ q ∈ out, ∃ z : BitString fv.length,
        q = ⟨mt, J, [], (assocOfFixList fv (List.ofFn z)).reverse ++ acc⟩) ∧
      ∀ F : List (ℕ × Bool) → ℕ,
        (out.map fun q => F q.rho).sum =
          ∑ z : BitString fv.length, F ((assocOfFixList fv (List.ofFn z)).reverse ++ acc) := by
  intro fv
  induction fv with
  | nil =>
    intro acc
    refine ⟨rfl, fun q hq => ?_, fun F => by simp [assocOfFixList]⟩
    simp only [List.length_nil, Function.iterate_zero, id_eq, List.mem_singleton] at hq
    subst hq
    exact ⟨Fin.elim0, by simp [assocOfFixList]⟩
  | cons v vs ih =>
    intro acc
    have hstep_iter := iterate_flatMap_pair fixBranchPass fixBranchStep (fun _ => rfl)
      (a := ⟨mt, J, v :: vs, acc⟩) rfl vs.length
    have hcons_eq : ∀ (b : Bool) (w : BitString vs.length),
        (assocOfFixList (v :: vs) (List.ofFn (Fin.cons b w))).reverse ++ acc =
          (assocOfFixList vs (List.ofFn w)).reverse ++ (v, b) :: acc := fun b w => by
      simp only [assocOfFixList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.zip_cons_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append]
    obtain ⟨hl0, hm0, hs0⟩ := ih ((v, false) :: acc)
    obtain ⟨hl1, hm1, hs1⟩ := ih ((v, true) :: acc)
    simp only [List.length_cons, hstep_iter]
    refine ⟨?_, fun q hq => ?_, fun F => ?_⟩
    · rw [List.length_append, hl0, hl1, pow_succ]
      omega
    · rcases List.mem_append.1 hq with hq0 | hq1
      · obtain ⟨w, rfl⟩ := hm0 q hq0
        exact ⟨Fin.cons false w, by rw [hcons_eq]⟩
      · obtain ⟨w, rfl⟩ := hm1 q hq1
        exact ⟨Fin.cons true w, by rw [hcons_eq]⟩
    · rw [List.map_append, List.sum_append, hs0 F, hs1 F,
        ← (Fin.consEquiv fun _ : Fin (vs.length + 1) => Bool).sum_comp,
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      simp_rw [Fin.consEquiv_apply, hcons_eq]

private theorem reassembleMacroTree_reverse_assoc {v : ℕ} (table : List MinNnfEntry)
    {fv : List ℕ} (hnd : fv.Nodup) (z : BitString fv.length) (mt : List MacroTok) :
    reassembleMacroTree v table (assocOfFixList fv (List.ofFn z)).reverse mt =
      reassembleMacroTree v table (assocOfFixList fv (List.ofFn z)) mt := by
  have hfind := find?_reverse_of_nodup_fst (l := assocOfFixList fv (List.ofFn z))
    (by rwa [assocOfFixList, List.map_fst_zip (by simp)])
  have hrest : ∀ toks, restrictNnfToks (assocOfFixList fv (List.ofFn z)).reverse toks =
      restrictNnfToks (assocOfFixList fv (List.ofFn z)) toks := fun toks =>
    congrArg simplifyNnfToks <| List.map_congr_left fun t _ => by simp only [substTok, hfind]
  refine congrArg simplifyNnfToks <| List.flatMap_congr fun tok _ => ?_
  unfold reassembleMacroTok
  split_ifs <;> simp [hrest]

private theorem reassembleMacroTree_vars_in_J {n k : ℕ} (hk : 1 ≤ k)
    (H Hz : DMFormula n) (vL J fv : List ℕ)
    (hH_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vL)
    (hor : ∀ u, u ∈ J ∨ u ∈ fv ↔ u ∈ vL) (z : BitString fv.length)
    (hHz_vars : ∀ i : Fin n, Hz.occ i ≠ 0 →
      partialOfFixList n fv z i = none ∧ ∃ G ∈ (nnfDecomp k H).leaves, G.occ i ≠ 0) :
    ∀ i : Fin n, Hz.occ i ≠ 0 → i.val ∈ J := by
  intro i hi
  obtain ⟨hnone, G, hG, hGi⟩ := hHz_vars i hi
  have hnot_fv : i.val ∉ fv := fun hmem => by simp [partialOfFixList, hmem] at hnone
  have hsum_pos : 0 < ((nnfDecomp k H).leaves.map (DMFormula.occ i)).sum :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hGi) (List.le_sum_of_mem (List.mem_map.2 ⟨G, hG, rfl⟩))
  have hMvar := (nnfDecomp_spec hk H).2.2.2 i
  exact ((hor i.val).2 (hH_vars i (by omega))).resolve_right hnot_fv

private theorem sum_satCountOnVars_reassemble {n k cap : ℕ} (hk : 1 ≤ k)
    (hcap : (2 * (2 * k) + 5) ^ (2 * (2 * k) + 1) ≤ cap)
    (H : DMFormula n) (vL J fv : List ℕ)
    (hvL_nd : vL.Nodup) (hvL_lt : ∀ u ∈ vL, u < n)
    (hH_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vL)
    (hJ_nd : J.Nodup) (hfv_nd : fv.Nodup) (hdisj : ∀ u, u ∈ J → u ∉ fv)
    (hor : ∀ u, u ∈ J ∨ u ∈ fv ↔ u ∈ vL) :
    ∑ z : BitString fv.length,
        satCountOnVars J
          (reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
            (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H))) =
      satCountOnVars vL (nnfToTokens H) := by
  classical
  obtain ⟨hMsz, hMev, _, _⟩ := nnfDecomp_spec hk H
  have hJ_lt : ∀ u ∈ J, u < n := fun u hu => hvL_lt u ((hor u).1 (Or.inl hu))
  have hfv_lt : ∀ u ∈ fv, u < n := fun u hu => hvL_lt u ((hor u).1 (Or.inr hu))
  have hlen_sum := length_add_of_partition hJ_nd hfv_nd hvL_nd hdisj hor
  have hvL_le_n := List.length_le_of_nodup_lt hvL_nd hvL_lt
  let proj : BitString n → BitString fv.length := fun x j =>
    x ⟨fv[j.val], hfv_lt _ (List.getElem_mem j.isLt)⟩
  let fvSet := decodeFinEquiv (Equiv.refl (Fin n)) fv
  have hterm : ∀ z : BitString fv.length,
      2 ^ (n - J.length) *
        satCountOnVars J
          (reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
            (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H))) =
        2 ^ fv.length * #{x : BitString n | H.eval x = true ∧ proj x = z} := fun z => by
    obtain ⟨Hz, hHz_tok, hHz_ev, _, _, hHz_vars⟩ := reassembleMacroTree_spec hcap
      (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z)) (find?_assocOfFixList z)
      (nnfDecomp k H) hMsz
    rw [hHz_tok, two_pow_mul_satCountOnVars J Hz hJ_nd hJ_lt
      (reassembleMacroTree_vars_in_J hk H Hz vL J fv hH_vars hor z hHz_vars)]
    have hHz_eq : ∀ x : BitString n, Hz.eval x = H.eval ((partialOfFixList n fv z).fill x) :=
      fun x => (hHz_ev x).trans (hMev _)
    have hfib := card_filter_eq_two_pow_mul_of_fiber (fun x : BitString n => Hz.eval x = true)
      (Finset.univ.filter fun y : BitString n => H.eval y = true ∧ proj y = z)
      (partialOfFixList n fv z).fill fvSet id
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hHz_eq] at hx ⊢
        refine ⟨hx, funext fun j => ?_⟩
        simp only [proj, PartialAssignment.fill, partialOfFixList, List.getElem_mem j.isLt,
          ↓reduceDIte, Option.getD_some, hfv_nd.idxOf_getElem j.val j.isLt])
      fun y hy x => by
        have hy' := (Finset.mem_filter.1 hy).2
        simp only [hHz_eq, fvSet, mem_decodeFinEquiv, Equiv.refl_apply, id_eq]
        refine ⟨fun ⟨_, hxy⟩ i him => hxy ▸ by simp [partialOfFixList, him], fun hx => ?_⟩
        have hfeq : (partialOfFixList n fv z).fill x = y := funext fun i => by
          by_cases him : i.val ∈ fv
          · have hidx := List.idxOf_lt_length_of_mem him
            simpa only [PartialAssignment.fill, partialOfFixList, him, ↓reduceDIte,
              Option.getD_some, proj,
              show (⟨fv[fv.idxOf i.val]'hidx, hfv_lt _ (List.getElem_mem hidx)⟩ : Fin n) = i
                from Fin.ext (List.getElem_idxOf hidx)] using (congrFun hy'.2 ⟨_, hidx⟩).symm
          · simp [partialOfFixList, him, hx i him]
        exact ⟨hfeq.symm ▸ hy'.1, hfeq⟩
    rwa [card_decodeFinEquiv hfv_nd hfv_lt] at hfib
  have hsum_eq :
      2 ^ (n - J.length) * ∑ z : BitString fv.length,
          satCountOnVars J
            (reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
              (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H))) =
        2 ^ fv.length * #{x : BitString n | H.eval x = true} := by
    rw [Finset.mul_sum]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [Finset.filter_filter]
  rw [show 2 ^ (n - J.length) = 2 ^ fv.length * 2 ^ (n - vL.length) by
      rw [← pow_add, show fv.length + (n - vL.length) = n - J.length by omega],
    Nat.mul_assoc, ← two_pow_mul_satCountOnVars vL H hvL_nd hvL_lt hH_vars] at hsum_eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hsum_eq)

private theorem nnfDecomp_leaves_sum_leafSize_le {n k : ℕ} (hk : 1 ≤ k) (H : DMFormula n) :
    ((nnfDecomp k H).leaves.map DMFormula.leafSize).sum ≤ 2 * H.leafSize := by
  calc ((nnfDecomp k H).leaves.map DMFormula.leafSize).sum
      = ((nnfDecomp k H).leaves.map fun G => ∑ i : Fin n, G.occ i).sum := by
          simp only [DMFormula.sum_occ_eq_leafSize]
    _ = ∑ i : Fin n, ((nnfDecomp k H).leaves.map (DMFormula.occ i)).sum :=
          (Finset.sum_list_sum_comm Finset.univ (nnfDecomp k H).leaves DMFormula.occ).symm
    _ ≤ ∑ i : Fin n, 2 * H.occ i := Finset.sum_le_sum fun i _ => (nnfDecomp_spec hk H).2.2.2 i
    _ = 2 * H.leafSize := by rw [← Finset.mul_sum, DMFormula.sum_occ_eq_leafSize]

private theorem nnfDecomp_expect_formulaSize_lt {q C_nat n lCur : ℕ} (hq : 1 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : HastadBound q C_nat n)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    {H' : DMFormula n} (hH'L : H'.leafSize ≤ lCur) :
    let a := talA n
    let eShrink := 2 * a - (a / (2 * q) + 1)
    let bX := (3 * C_nat * lCur) / 2 ^ eShrink + 16
    2 * ((nnfDecomp (talK n) H').leaves.map fun G =>
          ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum <
      (bX : ℝ) := by
  classical
  intro a eShrink bX
  have hk1 : 1 ≤ talK n := one_le_talK n
  set M := nnfDecomp (talK n) H'
  set p_pow : ℝ := (1 / (2 ^ a : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
  have hsum_leaf : (M.leaves.map DMFormula.leafSize).sum ≤ 2 * lCur :=
    (nnfDecomp_leaves_sum_leafSize_le hk1 H').trans (Nat.mul_le_mul_left 2 hH'L)
  have hsum_le : (M.leaves.map fun G => ∑ ρ : PartialAssignment (Fin n),
        rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum ≤
      ((C_nat : ℝ) / 2 - 1 / 2) * p_pow * (2 * (lCur : ℝ)) + 3 * (M.leaves.length : ℝ) :=
    calc (M.leaves.map fun G => ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum
        ≤ (M.leaves.map fun G => ((C_nat : ℝ) / 2 - 1 / 2) * p_pow * (G.leafSize : ℝ) + 3).sum :=
            List.Forall₂.sum_le_sum <| List.forall₂_map_left_iff.2 <|
              List.forall₂_map_right_iff.2 <| List.forall₂_same.2 fun G _ => hC G
      _ = ((C_nat : ℝ) / 2 - 1 / 2) * p_pow * ((M.leaves.map DMFormula.leafSize).sum : ℝ) +
            3 * (M.leaves.length : ℝ) := by
            rw [List.sum_map_add, Nat.cast_list_sum, List.map_map, List.sum_map_mul_left,
              List.map_const', List.sum_replicate, nsmul_eq_mul]
            simp only [Function.comp_def]
            ring
      _ ≤ _ := by
            gcongr
            · exact mul_nonneg (by cast_linarith) (Real.rpow_nonneg (by positivity) _)
            · exact_mod_cast hsum_leaf
  have hK_r : 3 * (M.leaves.length : ℝ) ≤ p_pow * (lCur : ℝ) + 3 := by
    have hKr : (talK n : ℝ) * (M.leaves.length : ℝ) ≤ 3 * (lCur : ℝ) + (talK n : ℝ) := by
      exact_mod_cast (nnfDecomp_spec hk1 H').2.2.1.trans (by omega)
    have h9 : 3 * (M.leaves.length : ℝ) ≤ 9 / (talK n : ℝ) * (lCur : ℝ) + 3 := by
      rw [show 9 / (talK n : ℝ) * (lCur : ℝ) + 3 =
        (9 * (lCur : ℝ) + 3 * (talK n : ℝ)) / (talK n : ℝ) by field_simp]
      exact (le_div_iff₀ (by positivity)).2 (by linarith)
    exact h9.trans (by gcongr)
  have hdiv_lt : (3 * C_nat * lCur : ℝ) / (2 ^ eShrink : ℝ) <
      ((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) + 1 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      div_lt_cast_natDiv_succ (a := 3 * C_nat * lCur) (Nat.two_pow_pos eShrink)
  have hp_inv : p_pow ≤ 1 / (2 ^ eShrink : ℝ) := by
    dsimp only [p_pow]
    rw [one_div (2 ^ a : ℝ), Real.inv_rpow (by positivity), one_div (2 ^ eShrink : ℝ)]
    exact inv_anti₀ (by positivity) (two_pow_eShrink_bounds hq (one_le_talA n)).2
  have hp_mul : 2 * ((C_nat : ℝ) * p_pow * (lCur : ℝ)) ≤
      (3 * C_nat * lCur : ℝ) / (2 ^ eShrink : ℝ) :=
    (show 2 * ((C_nat : ℝ) * p_pow * (lCur : ℝ)) ≤ 3 * (C_nat : ℝ) * p_pow * (lCur : ℝ) by
      linarith [show 0 ≤ (C_nat : ℝ) * p_pow * (lCur : ℝ) by positivity]).trans <|
      (by gcongr : _ ≤ 3 * (C_nat : ℝ) * (1 / (2 ^ eShrink : ℝ)) * (lCur : ℝ)).trans_eq (by ring)
  cast_linarith [show (bX : ℝ) = ((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) + 16 by
    dsimp only [bX]
    push_cast
    rfl]

private theorem card_bad_zero_of_deg_mul_leaf_zero {n k dMax lCur : ℕ} (hk : 1 ≤ k)
    {H' : DMFormula n} {vL fv : List ℕ}
    (hvL_lt : ∀ u ∈ vL, u < n) (hH'L : H'.leafSize ≤ lCur)
    (hH'vars : ∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ vL)
    (hH'deg : ∀ j : Fin vL.length, H'.occ ⟨vL[j.val], hvL_lt _ (List.getElem_mem j.isLt)⟩ ≤ dMax)
    (hzero : dMax * lCur = 0) (lNext : ℕ) :
    #{z : BitString fv.length |
      lNext < ((nnfDecomp k H').leaves.map fun G =>
        Boolean.formulaSize (G.eval ∘ (partialOfFixList n fv z).fill)).sum} = 0 := by
  have hH'0 : H'.leafSize = 0 := by
    rcases Nat.mul_eq_zero.1 hzero with hd0 | hl0
    · rw [← DMFormula.sum_occ_eq_leafSize]
      refine Finset.sum_eq_zero fun i _ => by_contra fun hne => ?_
      have hidx := List.idxOf_lt_length_of_mem (hH'vars i hne)
      have hj := hH'deg ⟨vL.idxOf i.val, hidx⟩
      rw [show (⟨vL[vL.idxOf i.val]'hidx, hvL_lt _ (List.getElem_mem hidx)⟩ : Fin n) = i from
        Fin.ext (List.getElem_idxOf hidx), hd0] at hj
      omega
    · omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _
  have hsum0 : ((nnfDecomp k H').leaves.map fun G =>
      Boolean.formulaSize (G.eval ∘ (partialOfFixList n fv z).fill)).sum = 0 :=
    List.sum_eq_zero_iff.2 fun x hx => by
      obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hx
      have hG0 : G.leafSize = 0 := Nat.le_zero.1 <|
        (List.le_sum_of_mem (List.mem_map.2 ⟨G, hG, rfl⟩)).trans
          ((nnfDecomp_leaves_sum_leafSize_le hk H').trans (by omega))
      exact Nat.le_zero.1 <|
        (formulaSize_comp_fill_le G.eval _).trans ((formulaSize_eval_le_dm G).trans hG0.le)
  omega

private theorem decompAndChoose_fixBranch_reassemble_spec {q C_nat n n' lCur dMax : ℕ}
    (hq : 1 ≤ q) (hC1 : 1 ≤ C_nat)
    (hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64)
    (hC : HastadBound q C_nat n)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    (hbinom : Real.exp (-((n' : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤ 1 / 4)
    {vL : List ℕ} (hvL_len : vL.length = n') (hvL_nd : vL.Nodup) (hvL_lt : ∀ u ∈ vL, u < n)
    {ln : FormulaNode} {H' : DMFormula n}
    (hln1 : ln.vars = vL) (hH'tok : ln.toks = nnfToTokens H') (hH'L : H'.leafSize ≤ lCur)
    (hH'vars : ∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ vL)
    (hH'deg : ∀ j : Fin vL.length, H'.occ ⟨vL[j.val], hvL_lt _ (List.getElem_mem j.isLt)⟩ ≤ dMax) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let a := talA n
    let mLo := n' / (2 * 2 ^ a)
    let fCnt := n' - mLo
    let bX := roundBX q C_nat ⟨⟨n, table⟩, n', lCur⟩
    let lNext := 2 * bX
    let out := (fixBranchPass^[fCnt] [decompAndChoose n table bX mLo ln]).map fun p =>
      (⟨p.freeVars, reassembleMacroTree (2 * talK n) table p.rho p.macroToks⟩ : FormulaNode)
    out.length = 2 ^ fCnt ∧
    (∀ q ∈ out, q.vars.length = mLo ∧
      (leafCountToks q.toks ≤ lNext → GoodNodeInv n mLo lNext q)) ∧
    (out.map fun p => satCountOnVars p.vars p.toks).sum = satCountOnVars ln.vars ln.toks ∧
    ((out.filter fun p => decide (lNext < leafCountToks p.toks)).length : ℝ) ≤
      (2 ^ fCnt : ℝ) *
        (if dMax * lCur = 0 then 0
         else Real.exp (-(2 * (bX : ℝ) ^ 2 /
           ((2 * (talK n : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) := by
  classical
  intro table a mLo fCnt bX lNext out
  have hk1 : 1 ≤ talK n := one_le_talK n
  set M := nnfDecomp (talK n) H'
  obtain ⟨hJ_len, hfv_len, hJ_nd, hfv_nd, hJ_disj, hJ_or, hmc⟩ :=
    chooseFreeSet_spec (n := n) (k := talK n) (cap := n + 64) (a := a)
      (dMax := dMax) (L_cur := lCur) (B_X := bX) (mLo := mLo) hk1 hcap
      vL hvL_nd hvL_lt (by rw [hvL_len]) H' hH'L hH'vars hH'deg
      (nnfDecomp_expect_formulaSize_lt hq hC1 hC h9k hH'L) (hvL_len ▸ hbinom)
  let res := chooseFreeSet (2 * talK n) table a bX mLo vL (macroLeafComps (macroTreeToTokens M))
  set J := res.1
  set fv := res.2
  let r := fun ρ => reassembleMacroTree (2 * talK n) table ρ (macroTreeToTokens M)
  have hfv_fCnt : fv.length = fCnt := hfv_len.trans (hvL_len ▸ rfl)
  have hdec_eq : decompAndChoose n table bX mLo ln = ⟨macroTreeToTokens M, J, fv, []⟩ := by
    simp only [decompAndChoose, hln1, hH'tok, macroTreeDecompToks_eq hk1 H', res, J, fv, M, a]
  obtain ⟨hfb_len, hfb_mem, hfb_sum⟩ := fixBranchPass_spec (macroTreeToTokens M) J fv []
  have hrev_z := fun z : BitString fv.length =>
    show r ((assocOfFixList fv (List.ofFn z)).reverse ++ []) = r (assocOfFixList fv (List.ofFn z))
      from List.append_nil _ ▸ reassembleMacroTree_reverse_assoc table hfv_nd z _
  have hout_sum : ∀ F : List ℕ → List NnfTok → ℕ, (out.map fun p => F p.vars p.toks).sum =
      ∑ z : BitString fv.length, F J (r (assocOfFixList fv (List.ofFn z))) := fun F => by
    dsimp only [out]
    rw [hdec_eq, List.map_map, ← hfv_fCnt,
      List.map_congr_left (g := fun p : FixNode => F J (r p.rho))
        fun p hp => (hfb_mem p hp).elim fun _ hz => hz ▸ rfl,
      hfb_sum fun acc => F J (r acc), Finset.sum_congr rfl fun z _ => congrArg (F J) (hrev_z z)]
  have hspec_z := fun z : BitString fv.length => reassembleMacroTree_spec hcap
    (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z)) (find?_assocOfFixList z) M
    (nnfDecomp_spec hk1 H').1
  refine ⟨by simpa only [out, hdec_eq, List.length_map, ← hfv_fCnt] using hfb_len,
    fun q hq => ?_, (hout_sum satCountOnVars).trans (hln1 ▸ hH'tok ▸
      sum_satCountOnVars_reassemble hk1 hcap H' vL J fv hvL_nd hvL_lt hH'vars hJ_nd
        hfv_nd hJ_disj hJ_or), ?_⟩
  · obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hq
    obtain ⟨z, rfl⟩ := hfb_mem fn (hdec_eq ▸ hfv_fCnt.symm ▸ hfn)
    obtain ⟨Hz, hHz_tok, _, _, hHz_cf, hHz_vars⟩ := hspec_z z
    refine ⟨hJ_len, fun hlc => ⟨Hz, (hrev_z z).trans hHz_tok, hHz_cf,
      by rwa [show reassembleMacroTree (2 * talK n) table _ _ = _ from (hrev_z z).trans hHz_tok,
        leafCountToks_nnfToTokens] at hlc, hJ_len, hJ_nd,
      fun u hu => hvL_lt u ((hJ_or u).1 (Or.inl hu)),
      reassembleMacroTree_vars_in_J hk1 H' Hz vL J fv hH'vars hJ_or z hHz_vars⟩⟩
  · rw [List.length_filter_eq_sum]
    have hsum_bad :
        (out.map fun p => if decide (lNext < leafCountToks p.toks) = true then 1 else 0).sum ≤
        #{z : BitString fv.length | lNext < (M.leaves.map fun G =>
            Boolean.formulaSize (G.eval ∘ (partialOfFixList n fv z).fill)).sum} := by
      rw [hout_sum fun _ toks => if decide (lNext < leafCountToks toks) = true then 1 else 0,
        Finset.card_filter]
      refine Finset.sum_le_sum fun z _ => ?_
      obtain ⟨_, hHz_tok, _, hHz_le, _, _⟩ := hspec_z z
      rw [show r (assocOfFixList fv (List.ofFn z)) = _ from hHz_tok, leafCountToks_nnfToTokens]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    refine (Nat.cast_le.2 hsum_bad).trans ?_
    split_ifs with hzero
    · simp [M, card_bad_zero_of_deg_mul_leaf_zero hk1 hvL_lt hH'L hH'vars hH'deg hzero lNext]
    · exact ((show (lNext : ℝ) - (bX : ℝ) = (bX : ℝ) by
          cast_linarith [show lNext = 2 * bX from rfl]) ▸
        hmc lNext (by omega)).trans_eq (by rw [hfv_fCnt])

private theorem heavyStage_spec {n nCur lCur : ℕ} {goodNodes : List FormulaNode}
    (hgood : ∀ nd ∈ goodNodes, GoodNodeInv n nCur lCur nd) :
    let hCnt := nCur / 10
    let n' := nCur - hCnt
    let dMax := 10 * lCur / nCur
    let lightNodes := heavyStage ⟨hCnt, dMax, goodNodes⟩
    lightNodes.length = goodNodes.length * 2 ^ hCnt ∧
    (∀ ln ∈ lightNodes, ∃ (H' : DMFormula n) (hlt' : ∀ u ∈ ln.vars, u < n),
      ln.vars.length = n' ∧ ln.vars.Nodup ∧ ln.toks = nnfToTokens H' ∧
      H'.leafSize ≤ lCur ∧ (∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ ln.vars) ∧
      ∀ j : Fin ln.vars.length,
        H'.occ ⟨ln.vars[j.val], hlt' _ (List.getElem_mem j.isLt)⟩ ≤ dMax) ∧
    (lightNodes.map fun p => satCountOnVars p.vars p.toks).sum =
      (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum := by
  intro hCnt n' dMax lightNodes
  have hlight_eq : lightNodes = goodNodes.flatMap fun nd =>
      (heavyBranchPass^[hCnt] [splitHeavyNode hCnt dMax nd]).map fun p =>
        ⟨p.lightVars, p.toks⟩ := by
    dsimp only [lightNodes, heavyStage]
    rw [iterate_flatMap_eq heavyBranchPass heavyBranchStep (fun _ => rfl), List.flatMap_map,
      List.map_flatMap]
  have hnode : ∀ nd ∈ goodNodes,
      let lns := (heavyBranchPass^[hCnt] [splitHeavyNode hCnt dMax nd]).map fun p =>
        (⟨p.lightVars, p.toks⟩ : FormulaNode)
      lns.length = 2 ^ hCnt ∧
      (∀ ln ∈ lns, ∃ (H' : DMFormula n) (hlt' : ∀ u ∈ ln.vars, u < n), ln.vars.length = n' ∧
        ln.vars.Nodup ∧ ln.toks = nnfToTokens H' ∧ H'.leafSize ≤ lCur ∧
        (∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ ln.vars) ∧
        ∀ j : Fin ln.vars.length,
          H'.occ ⟨ln.vars[j.val], hlt' _ (List.getElem_mem j.isLt)⟩ ≤ dMax) ∧
      (lns.map fun p => satCountOnVars p.vars p.toks).sum = satCountOnVars nd.vars nd.toks := by
    intro nd hnd
    obtain ⟨hh_len, hvL_len, hh_nd, hvL_nd, hdisj, hor, hdeg_vL⟩ :=
      splitHeavyNode_spec (hgood nd hnd)
    obtain ⟨H, htok, hcf, hHL, hlen, hnd_v, hlt, hvars⟩ := hgood nd hnd
    set sp := splitHeavyNode hCnt dMax nd
    have hhv_nd := List.nodup_append.2 ⟨hh_nd, hvL_nd, fun u hu w hw h => hdisj u hu (h ▸ hw)⟩
    have hhv_lt : ∀ u ∈ sp.heavyVars ++ sp.lightVars, u < n :=
      fun u hu => hlt u ((hor u).1 (List.mem_append.1 hu))
    have hhv_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ sp.heavyVars ++ sp.lightVars :=
      fun i hi => List.mem_append.2 ((hor i.val).2 (hvars i hi))
    obtain ⟨hhb_len, hhb_mem, hhb_sum⟩ :=
      heavyBranchPass_spec sp.heavyVars sp.lightVars H hcf hhv_nd hhv_lt hhv_vars
    rw [show sp = ⟨sp.heavyVars, sp.lightVars, nnfToTokens H⟩ from htok ▸ rfl,
      show hCnt = sp.heavyVars.length from hh_len.symm]
    refine ⟨by rw [List.length_map, hhb_len], fun ln hln => ?_, ?_⟩
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hln
      obtain ⟨_, hq2, H', h1, _, h3, h4, h5⟩ := hhb_mem q hq'
      refine ⟨H', fun u hu => hlt u ((hor u).1 (Or.inr (hq2 ▸ hu))), hq2 ▸ hvL_len, hq2 ▸ hvL_nd,
        h1, h3.trans hHL, fun i hi => hq2 ▸ h5 i hi, fun j => ?_⟩
      have hjv : q.lightVars[j.val] ∈ sp.lightVars := hq2 ▸ List.getElem_mem j.isLt
      exact (h4 ⟨q.lightVars[j.val], hlt _ ((hor _).1 (Or.inr hjv))⟩).trans
        (varDegToks_nnfToTokens ⟨q.lightVars[j.val], _⟩ H ▸ htok ▸ hdeg_vL _ hjv)
    · rw [List.map_map]
      exact hhb_sum.trans (htok ▸ satCountOnVars_congr_set H hhv_nd hnd_v hhv_lt hlt
        ((List.length_append ..).trans (by omega)) hhv_vars hvars)
  refine ⟨hlight_eq ▸ List.length_flatMap_of_forall_length_eq fun nd hnd => (hnode nd hnd).1,
    fun ln hln => (List.mem_flatMap.1 (hlight_eq ▸ hln)).elim fun nd ⟨hnd, h⟩ =>
      (hnode nd hnd).2.1 ln h,
    by rw [hlight_eq, List.sum_map_flatMap, List.map_congr_left fun nd hnd => (hnode nd hnd).2.2]⟩

private theorem sum_map_filter_add_compl {α : Type*} (l : List α) (p q : α → Bool) (f : α → ℕ)
    (h : ∀ x ∈ l, p x = true ↔ q x = false) :
    ((l.filter p).map f).sum + ((l.filter q).map f).sum = (l.map f).sum := by
  rw [List.sum_map_filter, List.sum_map_filter, ← List.sum_map_add]
  exact congrArg List.sum <| List.map_congr_left fun x hx => by
    have := h x hx
    cases hp : p x <;> cases hq : q x <;> simp_all

private theorem roundReassembled_nil_good (q C_nat : ℕ) (env : RoundEnv)
    (nCur lCur badCount : ℕ) :
    roundReassembled q C_nat ⟨env, nCur, lCur, [], badCount⟩ = [] := by
  simp [roundReassembled, fixStage, heavyStage,
    iterate_flatMap_eq heavyBranchPass heavyBranchStep (fun _ => rfl) _ [],
    iterate_flatMap_eq fixBranchPass fixBranchStep (fun _ => rfl) _ []]

/-- Full single-round correctness, `GoodNodeInv` preservation, and bad-node tail bound for
`shrinkRound`. -/
theorem shrinkRound_spec {q C_nat n nCur lCur : ℕ} (hq : 1 ≤ q)
    (hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64)
    (hC : ∀ G : DMFormula n,
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    (hactive : ¬(nCur < 8 * 2 ^ talA n * talStop q n ∨ nCur < 20))
    (hbinom : Real.exp (-(((nCur - nCur / 10 : ℕ) : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤
      1 / 4)
    (goodNodes : List FormulaNode) (badCount : ℕ)
    (hgood : ∀ node ∈ goodNodes, GoodNodeInv n nCur lCur node) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let st : RoundState := ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩
    let mLo := (nCur - nCur / 10) / (2 * 2 ^ talA n)
    let dMax := 10 * lCur / nCur
    let bX := roundBX q C_nat (roundHdr st)
    let lNext := 2 * bX
    let badNext := roundBadNext q C_nat st
    let st' := shrinkRound q C_nat st
    st'.env = ⟨n, table⟩ ∧ st'.nCur = mLo ∧ st'.lCur = lNext ∧
    st'.bad + (st'.good.map fun p => satCountOnVars p.vars p.toks).sum =
      badCount + (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum ∧
    (∀ node ∈ st'.good, GoodNodeInv n mLo lNext node) ∧
    st'.good.length ≤ goodNodes.length * 2 ^ (nCur - mLo) ∧
    (badNext.length : ℝ) ≤ (goodNodes.length : ℝ) * (2 ^ (nCur - mLo) : ℝ) *
      (if dMax * lCur = 0 then 0
       else Real.exp (-(2 * (bX : ℝ) ^ 2 /
         ((2 * (talK n : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) := by
  intro table st mLo dMax bX lNext badNext st'
  set hCnt := nCur / 10
  set fCnt := nCur - hCnt - mLo
  have hfl : roundStopFlag q (roundHdr st) = false :=
    roundStopFlag_eq_false_iff.2 (show 8 * 2 ^ talA n * talStop q n ≤ nCur ∧ 20 ≤ nCur by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : goodNodes = [] := List.eq_nil_iff_forall_not_mem.2 fun nd hnd =>
      let ⟨_, _, _, _, hlen, _, hlt, _⟩ := hgood nd hnd
      Nat.not_lt_zero _ (hlt _ (List.getElem_mem (l := nd.vars) (n := 0) (by omega)))
    simp [st', shrinkRound, shrinkRoundElse, badNext, roundBadNext, hfl,
      roundReassembled_nil_good, bruteForceWeighted_eq mLo [], mLo, lNext, bX, st, table]
  set lightNodes := heavyStage ⟨hCnt, dMax, goodNodes⟩
  set reassembled := roundReassembled q C_nat st
  obtain ⟨hlight_len, hlight_mem, hlight_sum⟩ := heavyStage_spec hgood
  have hreass_eq : reassembled = lightNodes.flatMap fun ln =>
      (fixBranchPass^[fCnt] [decompAndChoose n table bX mLo ln]).map fun p =>
        ⟨p.freeVars, reassembleMacroTree (2 * talK n) table p.rho p.macroToks⟩ := by
    dsimp only [reassembled, roundReassembled, fixStage, lightNodes, hCnt, dMax, bX, mLo, fCnt,
      st, table]
    rw [iterate_flatMap_eq fixBranchPass fixBranchStep (fun _ => rfl), List.flatMap_map,
      List.map_flatMap]
  have hln_spec := fun ln (hln : ln ∈ lightNodes) =>
    let ⟨H', hlt', hlen', hnd', htok', hL', hvars', hdeg'⟩ := hlight_mem ln hln
    decompAndChoose_fixBranch_reassemble_spec hq (one_le_of_hastad_bound hn hC) hcap hC h9k hbinom
      hlen' hnd' hlt' rfl htok' hL' hvars' hdeg'
  have hcnt_add : hCnt + fCnt = nCur - mLo := by
    have : mLo ≤ nCur - hCnt := Nat.div_le_self (nCur - nCur / 10) (2 * 2 ^ talA n)
    omega
  have hbad_eq : badNext = reassembled.filter fun p => decide (lNext < leafCountToks p.toks) := by
    simp only [badNext, roundBadNext, hfl, Bool.false_eq_true, ↓reduceIte, lNext, bX, reassembled]
  rw [show st' = ⟨⟨n, table⟩, mLo, lNext,
      reassembled.filter fun p => decide (leafCountToks p.toks ≤ lNext),
      badCount + bruteForceWeighted mLo (badNext.map fun p => ⟨p.vars, p.toks, 1⟩)⟩ by
    simp only [st', shrinkRound, shrinkRoundElse, hfl, Bool.false_eq_true, ↓reduceIte,
      hbad_eq, mLo, lNext, bX, reassembled, st, table]]
  refine ⟨rfl, rfl, rfl, ?_, fun q hq' =>
      let ⟨ln, hln, hqln⟩ := List.mem_flatMap.1 (hreass_eq ▸ (List.mem_filter.1 hq').1)
      ((hln_spec ln hln).2.1 q hqln).2 (of_decide_eq_true (List.mem_filter.1 hq').2),
    (List.length_filter_le _ _).trans_eq <|
      (hreass_eq ▸ List.length_flatMap_of_forall_length_eq fun ln hln => (hln_spec ln hln).1).trans
        (by rw [hlight_len, Nat.mul_assoc, ← pow_add, hcnt_add]), ?_⟩
  · rw [bruteForceWeighted_eq mLo _ fun q hq' =>
        let ⟨p, hp, hpq⟩ := List.mem_map.1 hq'
        let ⟨ln, hln, hpln⟩ := List.mem_flatMap.1 (hreass_eq ▸ (List.mem_filter.1 (hbad_eq ▸ hp)).1)
        hpq ▸ ((hln_spec ln hln).2.1 p hpln).1]
    simp only [List.map_map, Function.comp_def, Nat.one_mul, hbad_eq]
    have := (sum_map_filter_add_compl reassembled (fun p => decide (leafCountToks p.toks ≤ lNext))
      (fun p => decide (lNext < leafCountToks p.toks)) (fun p => satCountOnVars p.vars p.toks)
      fun p _ => by simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]).trans <|
      (hreass_eq ▸ List.sum_map_flatMap ..).trans <|
        (congrArg List.sum (List.map_congr_left fun ln hln => (hln_spec ln hln).2.2.1)).trans
          hlight_sum
    omega
  · rw [hbad_eq, hreass_eq, List.filter_flatMap, List.length_flatMap, Nat.cast_list_sum,
      List.map_map]
    refine (List.sum_le_length_nsmul _ _ fun y hy => (List.mem_map.1 hy).elim fun ln ⟨hln, hly⟩ =>
      hly.symm.le.trans (hln_spec ln hln).2.2.2).trans_eq <| by
      rw [List.length_map, hlight_len, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc,
        mul_assoc (goodNodes.length : ℝ), Nat.cast_pow, Nat.cast_ofNat, ← pow_add, hcnt_add]
      rfl

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
