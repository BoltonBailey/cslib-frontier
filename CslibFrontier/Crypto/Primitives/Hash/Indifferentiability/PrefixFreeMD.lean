/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDBasic
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Probability.PMF.WeightedCoupling
import CslibFrontier.Tactic.SuppCases

/-!
# Prefix-Free Merkle–Damgård Indifferentiability

This module proves the unregistered query-bounded indifferentiability step
`indiffAdvantage_prefixFreeMD_le` (`Q² / |H|` for compression-call budget `Q` over any decodable
prefix-free encoding `Cslib.Crypto.PRF.IsPrefixFreeEncoding`, after [CoronDodisMalinaudPuniya2005]),
and instantiates it concretely with `Cslib.Crypto.PRF.stopBitEncode` /
`Cslib.Crypto.PRF.stopBitDecode` (`indiffAdvantage_prefixFreeMD_stopBitEncode_le`).

The construction (`prefixFreeMDConstruction`), tree-tracking simulator (`simPrefixFreeMD`), and
per-call query bound (`simPrefixFreeMD_queryBounded`) are defined and re-exported from
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDBasic`, while internal
coupling invariants from `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDSim`
are imported privately so they are not re-exported.

## Scope

* **Information-theoretic / query-bounded model:** `indiffAdvantage_prefixFreeMD_le` and
  `indiffAdvantage_prefixFreeMD_stopBitEncode_le` are unregistered query-bounded steps (not the full
  cited endpoint theorems); they hold against arbitrary probabilistic distinguishers of
  compression-call cost at most `Q` (`IndiffDistinguisher.CostBounded`), with no computational
  runtime bound on `D` or `pfInv`.
* **Simulator query bound (no runtime bound):** `simPrefixFreeMD` is `noncomputable` and carries
  **no computational runtime bound** (`t_S`); `simPrefixFreeMD_queryBounded` certifies only
  `(simPrefixFreeMD iv pfInv).QueryBounded 1` (at most `1` ideal-functionality `F`-query **per
  `P`-call**, ignoring private uniform draws).
* **Citation status (unregistered step):** `[CoronDodisMalinaudPuniya2005]` is cited as background
  from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not inspected locally, so
  internal theorem, section, and page locators or `CslibFrontierResults/` entries are omitted
  (tracking issue `#5293`).

## Main results

* `Cslib.Crypto.indiffAdvantage_prefixFreeMD_le`: prefix-free Merkle–Damgård query-bounded
  indifferentiability upper bound `Q² / |H|`.
* `Cslib.Crypto.indiffAdvantage_prefixFreeMD_stopBitEncode_le`: instantiation for `stopBitEncode`
  with `Q = qH * L + qF`.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.PRF
open scoped ENNReal

/-! ### Unified weighted consistency tower and indifferentiability bound -/

private theorem mdStepNonLeaf_weight_eq {M H B : Type} [DecidableEq M]
    [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {p : H × B} {y : H} {st : MDIndiffCoupledState M H B}
    (hinv : MDIndiffGoodInv iv pf st) (hs : st.bad = false) (hlu : st.table.lookup p = none)
    (hnonleaf : ∀ pref, st.tree p.1 = some pref → pfInv (pref ++ [p.2]) = none)
    (hb : (mdIndiffStepNonLeaf iv st p y).bad = false) :
    (mdIndiffStepNonLeaf iv st p y).table.length +
        mdIndiffPending iv pf (mdIndiffStepNonLeaf iv st p y) =
      st.table.length + mdIndiffPending iv pf st + 1 := by
  have hfr : ¬mdIndiffTouched iv st.table y := by
    rw [← mdIndiffTouchedBool_eq_true_iff]
    simp only [mdIndiffStepNonLeaf, hs, Bool.false_or] at hb
    simp [hb]
  have hwalk := mdIndiffWalk_cons_nonleaf_eq hpf hpfInv hinv hlu hnonleaf hfr
  have hp : mdIndiffPending iv pf (mdIndiffStepNonLeaf iv st p y) = mdIndiffPending iv pf st := by
    unfold mdIndiffPending mdIndiffStepNonLeaf
    exact congrArg List.length (List.filter_congr fun q _ => by rw [hwalk q.1])
  rw [hp]
  simp only [mdIndiffStepNonLeaf, List.length_cons]
  omega

private theorem mdStepLeafMiss_weight_eq {M H B : Type} [DecidableEq M]
    [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {p : H × B} {y : H} {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {pref : List B} {m : M} (hlu : st.table.lookup p = none) (htr : st.tree p.1 = some pref)
    (hpfm : pf m = pref ++ [p.2]) (hcm : st.cacheF.lookup m = none) :
    (mdIndiffStepLeafMiss st p m y).table.length +
        mdIndiffPending iv pf (mdIndiffStepLeafMiss st p m y) =
      st.table.length + mdIndiffPending iv pf st + 1 := by
  have hleaf := mdIndiffGoodInv_cons_leaf hpf hinv hlu htr hpfm
    (y := y) (cf' := (m, y) :: st.cacheF)
    (List.pairwise_cons.mpr ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq),
      hinv.cacheF_nodup⟩)
    (by simp) (fun _ hne => List.lookup_cons_of_ne hne)
  have hp : mdIndiffPending iv pf (mdIndiffStepLeafMiss st p m y) = mdIndiffPending iv pf st := by
    unfold mdIndiffPending mdIndiffStepLeafMiss
    simp only [List.filter_cons, hleaf.2.1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    exact congrArg List.length (List.filter_congr fun q hq => by
      rw [hleaf.2.2.2 q.1 (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq)))])
  rw [hp]
  simp only [mdIndiffStepLeafMiss, List.length_cons]
  omega

private theorem mdWeighted_P_step {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState M H B)
    (hc : mdIndiffConsistent iv pf f st) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st).support,
      mdIndiffConsistent iv pf f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2)) :
    weightedSupportSum (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st)
        (fun y => mdIndiffConsistent iv pf f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  have hstep_map {F : H → MDIndiffCoupledState M H B}
      (heq : mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st =
        (PMF.uniformOfFintype H).map fun v => (v, F v))
      (hcons_eq : mdIndiffConsistent iv pf f (F (f p)) →
        (F (f p)).table.length + mdIndiffPending iv pf (F (f p)) =
          st.table.length + mdIndiffPending iv pf st + 1) :
      weightedSupportSum (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st)
          (fun y => mdIndiffConsistent iv pf f y.2 ∧ y.1 = f p) g ≤
        R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
    rw [heq]
    refine weightedSupportSum_uniformOfFintype_map_le _ _ g (f p) _
      (fun v hv hq => hv hq.2) fun hq => ?_
    have hs1 := hg (f p, F (f p)) (heq ▸ by simp) hq.1 hq.2
    rwa [hcons_eq hq.1, pow_succ, ← mul_assoc] at hs1
  cases hlu : st.table.lookup p with
  | some y =>
    have heq : mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st = PMF.pure (y, st) := by
      simp [mdIndiffPhase1Handler, hlu]
    rw [heq, weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    cases htr : st.tree p.1 with
    | none =>
      refine hstep_map (by simp [mdIndiffPhase1Handler, hlu, htr]) fun hc' =>
        mdStepNonLeaf_weight_eq hpf hpfInv hc.2.1 hc.1 hlu (fun _ h => by simp [htr] at h) hc'.1
    | some pref =>
      cases hi : pfInv (pref ++ [p.2]) with
      | none =>
        refine hstep_map (by simp [mdIndiffPhase1Handler, hlu, htr, hi]) fun hc' =>
          mdStepNonLeaf_weight_eq hpf hpfInv hc.2.1 hc.1 hlu
            (fun _ h => by rw [htr] at h; cases h; exact hi) hc'.1
      | some m =>
        have hpfm : pf m = pref ++ [p.2] := (hpfInv _ _).mp hi
        cases hcm : st.cacheF.lookup m with
        | some y =>
          have heq : mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st =
              PMF.pure (y, { st with table := (p, y) :: st.table }) := by
            simp [mdIndiffPhase1Handler, hlu, htr, hi, hcm]
          rw [heq, weightedSupportSum_pure]
          split_ifs with h
          · have hleaf := mdIndiffGoodInv_cons_leaf hpf hc.2.1 hlu htr hpfm hc.2.1.cacheF_nodup
              hcm (fun _ _ => rfl)
            have hpend := mdIndiffPending_leaf_hit (st := st)
              (st' := { st with table := (p, y) :: st.table })
              rfl hc.2.1.cacheF_nodup (by simp [hcm]) hleaf.2.1 hleaf.2.2.1 hleaf.2.2.2
            have hlen : ({ st with table := (p, y) :: st.table }).table.length +
                mdIndiffPending iv pf { st with table := (p, y) :: st.table } =
                st.table.length + mdIndiffPending iv pf st := by simp; omega
            rw [← hlen]
            exact hg _ (heq ▸ by simp) h.1 h.2
          · exact zero_le
        | none =>
          refine hstep_map (by simp [mdIndiffPhase1Handler, hlu, htr, hi, hcm]) fun _ =>
            mdStepLeafMiss_weight_eq hpf hc.2.1 hlu htr hpfm hcm

private theorem mdWeighted_H_step {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {pfInv : List B → Option M}
    (f : H × B → H) (m : M) (st : MDIndiffCoupledState M H B)
    (hc : mdIndiffConsistent iv pf f st) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st).support,
      mdIndiffConsistent iv pf f y.2 → y.1 = mdEval f iv (pf m) →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2)) :
    weightedSupportSum (mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st)
        (fun y => mdIndiffConsistent iv pf f y.2 ∧ y.1 = mdEval f iv (pf m)) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  cases hcm : st.cacheF.lookup m with
  | some z =>
    have heq : mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st =
        PMF.pure (z, { st with hQueries := m :: st.hQueries }) := by
      simp [mdIndiffPhase1Handler, hcm]
    rw [heq, weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    have heq : mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st =
        (PMF.uniformOfFintype H).map fun z => (z, mdIndiffStepHMiss st m z) := by
      simp [mdIndiffPhase1Handler, hcm]
    rw [heq]
    refine weightedSupportSum_uniformOfFintype_map_le _ _ g (mdEval f iv (pf m)) _
      (fun v hv hq => hv hq.2) fun hq => ?_
    have hnone_m : mdIndiffWalk st.table iv (pf m) = none := by
      cases hw : mdIndiffWalk st.table iv (pf m) with
      | none => rfl
      | some v => have := hc.2.1.completed_eq_cache m v hw; simp [hcm] at this
    have hs1 := hg _ (heq ▸ by simp) hq.1 hq.2
    have hp : mdIndiffPending iv pf (mdIndiffStepHMiss st m (mdEval f iv (pf m))) =
        mdIndiffPending iv pf st + 1 := by
      simp [mdIndiffStepHMiss, mdIndiffPending, hnone_m]
    rwa [hp, ← add_assoc, pow_succ, ← mul_assoc] at hs1

open scoped Classical in
private theorem mdPhase2Blocks_weighted {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) {m : M} {pref suf : List B} (hcat : pf m = pref ++ suf)
    (h : H) (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st)
    (hmc : (st.cacheF.lookup m).isSome) (hpref : mdIndiffWalk st.table iv pref = some h)
    (g : MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ x ∈ ((mdIndiffPhase2Blocks iv pfInv h suf).run st).support,
      mdIndiffConsistent iv pf f x.2 →
      g x.2 ≤ (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + mdIndiffPending iv pf x.2)) :
    weightedSupportSum ((mdIndiffPhase2Blocks iv pfInv h suf).run st)
        (fun x => mdIndiffConsistent iv pf f x.2) (fun x => g x.2) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  induction suf generalizing pref h st with
  | nil =>
    simp only [mdIndiffPhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
      weightedSupportSum_pure, ite_eq_left_iff.mpr fun h' => absurd hc h']
    exact hg (h, st) (by simp [mdIndiffPhase2Blocks, StateT.run_pure]) hc
  | cons b bs ih =>
    simp only [mdIndiffPhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (weightedSupportSum_bind_le _ _
      (fun y : H × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f y.2 ∧ y.1 = f (h, b))
      (fun x : H × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f x.2)
      (fun x => g x.2)
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2))
      (fun y hy1 x hx2 hxcons => by
        have hgrow2 := mdIndiffPhase2Blocks_grow iv pfInv y.1 bs y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hgrow2.2.1 hb).symm.trans hxcons.1)
        exact ⟨⟨hybad,
            (mdIndiffPhase2Step_preserves_goodInv hpf hpfInv hcat hc.2.1 hmc hpref hy1 hybad).1,
            fun e he => hxcons.2.2.1 e (hgrow2.2.2.1 e he),
            fun e he => hxcons.2.2.2 e (hgrow2.2.2.2.1 e he)⟩,
          (hxcons.2.2.1 _ (hgrow2.2.2.1 _
            (mdIndiffPhase1_P_mem_table iv pfInv (h, b) st hy1))).symm⟩)
      (fun y hy1 ⟨hycons, _⟩ => by
        obtain ⟨_, hywalk, hycf⟩ := mdIndiffPhase2Step_preserves_goodInv hpf hpfInv hcat hc.2.1
          hmc hpref hy1 hycons.1
        exact ih (by simpa [List.append_assoc] using hcat) y.1 y.2 hycons (hycf ▸ hmc) hywalk
          fun x hx2 hxcons =>
            hg x ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy1, hx2⟩) hxcons)).trans ?_
    simpa only [StateT.run, one_mul] using mdWeighted_P_step hpf hpfInv f (h, b) st hc 1
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2))
      (fun _ _ _ _ => by rw [one_mul])

private theorem mdPhase2All_weighted {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (ms : List M) (st : MDIndiffCoupledState M H B)
    (hc : mdIndiffConsistent iv pf f st) (hmc : ∀ m ∈ ms, (st.cacheF.lookup m).isSome)
    (hpend : ∀ m, (st.cacheF.lookup m).isSome →
      (mdIndiffWalk st.table iv (pf m)).isNone → m ∈ ms) :
    weightedSupportSum ((mdIndiffPhase2All iv pf pfInv ms).run st)
        (fun x => mdIndiffConsistent iv pf f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  induction ms generalizing st with
  | nil =>
    have hp0 : mdIndiffPending iv pf st = 0 := by
      unfold mdIndiffPending
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp hnone
      have hlu := (List.lookup_eq_some_iff_mem
        (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hc.2.1.cacheF_nodup))).mpr hp
      exact List.not_mem_nil (hpend p.1 (by simp [hlu]) hnone)
    simp [mdIndiffPhase2All, StateT.run_pure, hc, hp0]
  | cons m ms ih =>
    simp only [mdIndiffPhase2All, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (weightedSupportSum_bind_le _ _
      (fun y : H × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f y.2)
      (fun x : Unit × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f x.2)
      (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length)
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2))
      (fun y hy1 x hx2 hxcons => by
        have hmon2 := mdIndiffPhase2All_mono iv pf pfInv ms y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hmon2.1 hb).symm.trans hxcons.1)
        exact ⟨hybad, (mdIndiffPhase2Blocks_preserves_goodInv hpf hpfInv (pref := [])
            (suf := pf m) rfl hc.2.1 (hmc m List.mem_cons_self) rfl hy1 hybad).1,
          fun e he => hxcons.2.2.1 e (hmon2.2.1 e he),
          fun e he => hxcons.2.2.2 e (hmon2.2.2.1 e he)⟩)
      (fun y hy1 hycons => by
        have hgrow := mdIndiffPhase2Blocks_grow iv pfInv iv (pf m) st y hy1
        obtain ⟨_, hym, hycf⟩ := mdIndiffPhase2Blocks_preserves_goodInv hpf hpfInv (pref := [])
          (suf := pf m) rfl hc.2.1 (hmc m List.mem_cons_self) rfl hy1 hycons.1
        refine ih y.2 hycons (fun m' hm' => hycf ▸ hmc m' (List.mem_cons_of_mem _ hm'))
          fun m' hm' hnone => ?_
        have hne : m' ≠ m := fun heq => by
          subst heq
          cases hw : mdIndiffWalk y.2.table iv (pf m') <;> simp [hw] at hym hnone
        have hold : (mdIndiffWalk st.table iv (pf m')).isNone := by
          cases hw : mdIndiffWalk st.table iv (pf m') with
          | none => rfl
          | some v => simp [mdIndiffWalk_mono_of_sub hgrow.2.2.1 hycons.2.1.table_nodup hw] at hnone
        exact (List.mem_cons.mp (hpend m' (hycf ▸ hm') hold)).resolve_left hne)).trans ?_
    exact mdPhase2Blocks_weighted hpf hpfInv f (pref := []) (suf := pf m) rfl iv st hc
      (hmc m List.mem_cons_self) rfl
      (fun s => (Fintype.card H : ℝ≥0∞) ^ (s.table.length + mdIndiffPending iv pf s))
      fun _ _ _ => le_rfl

open scoped Classical in
/-- **Unregistered query-bounded step** (not the full cited endpoint theorem; after
[CoronDodisMalinaudPuniya2005], tracking issue `#5293`): iterating any decodable prefix-free
encoding `pf` gives advantage at most `Q² / |H|` against `simPrefixFreeMD iv pfInv` for any
distinguisher `D` of compression-call cost at most `Q`. Here `simPrefixFreeMD` is `noncomputable`
and carries **no computational runtime bound** (`t_S`), only the per-`P`-call `F`-query bound
`QueryBounded 1` (`simPrefixFreeMD_queryBounded`), and there is no runtime restriction on `D` or
`pfInv`. -/
theorem indiffAdvantage_prefixFreeMD_le {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B] (iv : H)
    (pf : M → List B) (hpf : IsPrefixFreeEncoding pf)
    (pfInv : List B → Option M) (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (D : IndiffDistinguisher M H (H × B) H) (Q : ℕ)
    (hQ : D.CostBounded (mdIndiffCost pf) Q) :
    indiffAdvantage (prefixFreeMDConstruction iv pf) (indiffEagerUniformFunc (H × B) H)
      (indiffLazyUniformRO M H) (simPrefixFreeMD iv pfInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card H := by
  refine indiffAdvantage_le_of_coupled (prefixFreeMDConstruction iv pf)
    (PMF.uniformOfFintype (H × B → H)) (fun f p => f p) (indiffLazyUniformRO M H)
    (simPrefixFreeMD iv pfInv) D (mdIndiffCoupledRun iv pf pfInv D) (fun s => s.bad = true)
    (fun f s => ∀ p ∈ s.table, f p.1 = p.2) (fun f s => mdIndiffConsistent iv pf f s)
    (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length) Fintype.card_pos
    (mdIndiffCoupledRun_map_fst iv pf pfInv D)
    (fun _ s hsupp hgood => by
      have hinv := (mdIndiffCoupledRun_good_inv_and_done hpf hpfInv D hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      rw [toOuterMeasure_uniformOfFintype_forall_mem s.table hinv.table_nodup,
        ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))])
    (fun _ s f hsupp hgood =>
      (mdIndiffCoupledRun_good_inv_and_done hpf hpfInv D hsupp (Bool.eq_false_iff.mpr hgood)).2 f)
    (fun f b => by
      have hc0 : mdIndiffConsistent iv pf f (mdIndiffCoupledInit iv) :=
        ⟨rfl, mdIndiffGoodInv_init iv pf hpf, fun _ h => by simp [mdIndiffCoupledInit] at h,
          fun _ h => by simp [mdIndiffCoupledInit] at h⟩
      have hw := indiffCoupled_weighted (prefixFreeMDConstruction iv pf) f
        (fun m => mdEval f iv (pf m)) (fun m => interpret_mdIter_pure f iv (pf m))
        (mdIndiffPhase1Handler iv pfInv)
        (fun st => (mdIndiffPhase2All iv pf pfInv st.hQueries).run st)
        (mdIndiffConsistent iv pf f) (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length)
        (fun s => (Fintype.card H : ℝ≥0∞) ^ (s.table.length + mdIndiffPending iv pf s))
        (fun _ => True) (fun _ => rfl)
        (fun st hc => mdPhase2All_weighted hpf hpfInv f st.hQueries st hc
          hc.2.1.hQueries_in_cache hc.2.1.pending_in_hQueries)
        (fun q' st hc _ y1 y2 hy cont b' x2 hx hxcons => by
          have hmon := mdIndiffCoupled_run_mono iv pf pfInv (cont y1) y2 x2 b' hx
          have hybad : y2.bad = false := Bool.eq_false_iff.mpr fun hb =>
            Bool.noConfusion ((hmon.1 hb).symm.trans hxcons.1)
          refine ⟨⟨hybad, mdIndiffPhase1_preserves_goodInv hpf hpfInv (.inr q') st hc.2.1 y1 y2 hy
              hybad, fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
            fun e he => hxcons.2.2.2 e (hmon.2.2 e he)⟩, ?_⟩
          rcases q' with m | p
          · unfold mdIndiffPhase1Handler at hy
            cases hcm : st.cacheF.lookup m <;> simp only [hcm] at hy
            · supp_cases hy
              exact (hxcons.2.2.2 _ (hmon.2.2 _ List.mem_cons_self)).symm
            · supp_cases hy
              exact (hc.2.2.2 _ (List.mem_of_lookup_eq_some hcm)).symm
          · exact (hxcons.2.2.1 _ (hmon.2.1 _ (mdIndiffPhase1_P_mem_table iv pfInv p st hy))).symm)
        (fun q' st hc _ c g hg => by
          rcases q' with m | p
          · exact mdWeighted_H_step f m st hc c g hg
          · exact mdWeighted_P_step hpf hpfInv f p st hc c g hg)
        D (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) D)
        b (mdIndiffCoupledInit iv) hc0
      simpa only [mdIndiffCoupledRun, mdIndiffCoupledFrom, mdIndiffCoupledInit, mdIndiffPending,
        List.length_nil, List.filter_nil, add_zero, pow_zero, mul_one] using hw)
    (mdIndiffCoupledRun_bad_le iv pf pfInv hQ)

/-! ### Instantiation with `Cslib.Crypto.PRF.stopBitEncode` -/

/-- **Unregistered query-bounded step** (instantiation of `indiffAdvantage_prefixFreeMD_le` with
`stopBitEncode`; after [CoronDodisMalinaudPuniya2005], tracking issue `#5293`): for any
distinguisher `D` making at most `qH` hash queries of at most `L` payload blocks each and at most
`qF` compression queries (`Q = qH * L + qF`), the distinguishing advantage against the
`noncomputable` simulator `simPrefixFreeMD iv stopBitDecode` (which carries **no computational
runtime bound**, only `QueryBounded 1` by `simPrefixFreeMD_queryBounded`) is at most
`(qH * L + qF)² / |H|`, with no runtime restriction on `D`. -/
theorem indiffAdvantage_prefixFreeMD_stopBitEncode_le {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (iv : H)
    (D : IndiffDistinguisher {m : List (BitString n) // m ≠ []} H
      (H × BitString (n + 1)) H)
    (qH L qF : ℕ)
    (hH : D.CostBounded mdIndiffCountH qH)
    (hLen : ProbOracleComp.QueriesSatisfy (mdIndiffPayloadLenLe L) D)
    (hF : D.CostBounded mdIndiffCountP qF) :
    indiffAdvantage
      (prefixFreeMDConstruction iv
        (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
      (indiffEagerUniformFunc (H × BitString (n + 1)) H)
      (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H)
      (simPrefixFreeMD iv stopBitDecode) D ≤
      ((qH * L + qF : ℕ) : ℝ) ^ 2 / Fintype.card H := by
  have hcostH : D.CostBounded
      (fun | .inl (m : {m : List (BitString n) // m ≠ []}) => (stopBitEncode m.val).length
           | .inr _ => 0) (qH * L) :=
    hH.mul_of_le_of_queriesSatisfy hLen fun
      | .inl _, _ | .inr (.inr _), _ => Nat.zero_le _
      | .inr (.inl m), hlen => by simpa [mdIndiffPayloadLenLe, mdIndiffCountH] using hlen
  have hQ : D.CostBounded
      (mdIndiffCost (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
      (qH * L + qF) :=
    (hcostH.add hF).of_le fun q => by
      rcases q with _ | (_ | _) <;> simp [mdIndiffCost, mdIndiffCountP]
  exact indiffAdvantage_prefixFreeMD_le iv _ (isPrefixFreeEncoding_stopBitEncode n)
    stopBitDecode stopBitDecode_eq_some_iff D (qH * L + qF) hQ

end Cslib.Crypto
