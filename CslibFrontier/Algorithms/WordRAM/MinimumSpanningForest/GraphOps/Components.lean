/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Compaction
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.CSR
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Word-RAM Connected Components

Implements linear-time Word-RAM BFS connected components (`connectedComponentsProg`) over stride-4
`IndexedEdge` layouts and undirected CSR graphs, re-exporting edge contraction and vertex
compaction from `GraphOps.Compaction`.

## Main definitions

* `ComponentsResult`: Word-RAM I/O structure with encoding.
* `connectedComponentsProg`: `O(m + n)` BFS connected components returning `ComponentsResult`.

## Main results

* `realizes_connectedComponentsProg`, `connectedComponentsProg_spec`: correctness and linear cost.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.Kruskal
open Cslib.Query.MinimumSpanningForest

/-! ## Public Result and Argument Structures -/

/-- Output handles produced by `connectedComponentsProg`. -/
structure ComponentsResult where
  /-- Base address of the `n`-word component label array `comp : Fin n → Fin numComps`. -/
  compBase : ℕ
  /-- Number of connected components in the input graph. -/
  numComps : ℕ

/-- Faithful two-word encoding of `ComponentsResult` as `[compBase, numComps]`. -/
word_enc_structure encComponentsResult : ComponentsResult where
  compBase : wordWords,
  numComps : wordWords

instance : WordEncoding ComponentsResult := ⟨2, encComponentsResult⟩

/-! ## Partition Connectivity Helpers -/

private theorem closed_of_edgePartition_rel {n : ℕ} (es : List (IndexedEdge n))
    (P : Fin n → Prop) (hclosed : ∀ e ∈ es, P e.u ↔ P e.v)
    {x y : Fin n} (hrel : (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true) :
    P x ↔ P y := by
  rw [rel_edgePartition_iff_eqvGen] at hrel
  refine (congrArg (Quot.lift P fun _ _ hab => propext ?_) (Quot.eqvGen_sound hrel)).to_iff
  rcases hab with ⟨_, he, rfl, rfl⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact hclosed e' he'

private theorem rel_of_indexedEdge {n : ℕ} {es : List (IndexedEdge n)}
    (e : IndexedEdge n) (he : e ∈ es) :
    (edgePartition (es.map IndexedEdge.toWeighted)).rel e.u e.v = true :=
  (rel_edgePartition_iff_eqvGen (es.map IndexedEdge.toWeighted) e.u e.v).mpr
    (.rel _ _ ⟨e.toWeighted, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, rfl⟩)

/-! ## Internal Potential and BFS Steps -/

private noncomputable def ccPot {n : ℕ} (offBase compBase queueBase cid head : ℕ)
    (mem : ℕ → ℕ) : ℕ := ∑ u : Fin n,
    if mem (compBase + u.val) < cid ∨ ∃ i < head, mem (queueBase + i) = u.val then 0
    else 4 + 4 * (mem (offBase + u.val + 1) - mem (offBase + u.val))

private theorem ccPot_zero {n offBase adjBase compBase queueBase : ℕ}
    {es : List (IndexedEdge n)} {mem : ℕ → ℕ}
    (hcsr : HoldsUndirCSR offBase adjBase es mem)
    (hinit : ∀ u : Fin n, mem (compBase + u.val) = n) :
    ccPot (n := n) offBase compBase queueBase 0 0 mem = 4 * n + 8 * es.length := by
  have hcongr : ccPot (n := n) offBase compBase queueBase 0 0 mem =
      ∑ u : Fin n, (4 + 4 * (mem (offBase + u.val + 1) - mem (offBase + u.val))) :=
    Finset.sum_congr rfl fun u _ => by simp [hinit u]
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    ← Finset.mul_sum, hcsr.sum_deg]; omega

private theorem ccPot_step_pop {n offBase compBase queueBase cid head : ℕ}
    {m₁ m₂ : ℕ → ℕ} (u : Fin n) (hoff : ∀ j ≤ n, m₂ (offBase + j) = m₁ (offBase + j))
    (hpop_old : ¬(m₁ (compBase + u.val) < cid ∨ ∃ i < head, m₁ (queueBase + i) = u.val))
    (hpop_new : m₂ (compBase + u.val) < cid ∨ ∃ i < head + 1, m₂ (queueBase + i) = u.val)
    (hother : ∀ x : Fin n, x ≠ u →
      ((m₂ (compBase + x.val) < cid ∨ ∃ i < head + 1, m₂ (queueBase + i) = x.val) ↔
       (m₁ (compBase + x.val) < cid ∨ ∃ i < head, m₁ (queueBase + i) = x.val))) :
    ccPot (n := n) offBase compBase queueBase cid (head + 1) m₂ +
      (4 + 4 * (m₁ (offBase + u.val + 1) - m₁ (offBase + u.val))) =
      ccPot (n := n) offBase compBase queueBase cid head m₁ := by
  dsimp only [ccPot]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  simp only [hpop_old, ↓reduceIte, hpop_new, zero_add]
  rw [Nat.add_comm (∑ x ∈ Finset.univ.erase u, _)]
  congr 1; refine Finset.sum_congr rfl fun x hx => ?_
  have hne : x ≠ u := (Finset.mem_erase.mp hx).1
  rw [Nat.add_assoc, hoff (x.val + 1) x.isLt, ← Nat.add_assoc, hoff x.val (le_of_lt x.isLt)]
  simp only [hother x hne]

private structure RelaxCfg where
  adjBase : ℕ
  compBase : ℕ
  queueBase : ℕ
  numVertices : ℕ
  cid : ℕ

private word_enc_structure encRelaxCfg : RelaxCfg where
  adjBase : wordWords,
  compBase : wordWords,
  queueBase : wordWords,
  numVertices : wordWords,
  cid : wordWords

private instance : WordEncoding RelaxCfg := ⟨5, encRelaxCfg⟩

private structure BfsPos where
  edgePos : ℕ
  tail : ℕ

private word_enc_structure encBfsPos : BfsPos where
  edgePos : wordWords,
  tail : wordWords

private instance : WordEncoding BfsPos := ⟨2, encBfsPos⟩

private def ccRelaxStep (x : RelaxCfg × BfsPos) : Memory.Prog BfsPos := do
  let cfg := Prod.fst x
  let st := Prod.snd x
  let nb ← Memory.read (cfg.adjBase + 2 * st.edgePos)
  let c ← Memory.read (cfg.compBase + nb)
  if c = cfg.numVertices then
    Memory.write (cfg.compBase + nb) cfg.cid
    Memory.write (cfg.queueBase + st.tail) nb
    pure ⟨st.edgePos + 1, st.tail + 1⟩
  else
    pure ⟨st.edgePos + 1, st.tail⟩

private def ccRelaxStepSafe (w : ℕ) (x : RelaxCfg × BfsPos) (s : Memory.State) : Prop :=
  let cfg := Prod.fst x
  let st := Prod.snd x
  Fits w 16 ∧ Fits w (st.edgePos + 1) ∧ Fits w cfg.cid ∧ Fits w cfg.numVertices ∧
    cfg.adjBase + 2 * st.edgePos < s.frontier ∧
    cfg.compBase + s.mem (cfg.adjBase + 2 * st.edgePos) < s.frontier ∧
    (s.mem (cfg.compBase + s.mem (cfg.adjBase + 2 * st.edgePos)) = cfg.numVertices →
      Fits w (st.tail + 1) ∧ cfg.queueBase + st.tail < s.frontier)

private theorem realizes_ccRelaxStep : Realizes .exact
    ccRelaxStep (appendWords encRelaxCfg encBfsPos) encBfsPos ccRelaxStepSafe (fun _ _ => 0) := by
  unfold ccRelaxStep
  realize
  all_goals
    obtain ⟨h16, hj, hcid, hn, hadj, hcomp, hbr⟩ := h
    have hfront := hmem.frontier_fits
    have hnb := hmem.mem_fits (d.1.adjBase + 2 * d.2.edgePos)
    fits

private def CompStable (compBase cid : ℕ) {n : ℕ} (s t : Memory.State) : Prop :=
  ∀ x : Fin n, (t.mem (compBase + x.val) < cid ↔ s.mem (compBase + x.val) < cid) ∧
    (s.mem (compBase + x.val) < cid → t.mem (compBase + x.val) = s.mem (compBase + x.val))

private theorem CompStable.refl (compBase cid n : ℕ) (s : Memory.State) :
    CompStable compBase cid (n := n) s s := fun _ => ⟨Iff.rfl, fun _ => rfl⟩

private theorem CompStable.trans {compBase cid n : ℕ} {s₁ s₂ s₃ : Memory.State}
    (h₁ : CompStable compBase cid (n := n) s₁ s₂)
    (h₂ : CompStable compBase cid (n := n) s₂ s₃) :
    CompStable compBase cid (n := n) s₁ s₃ := fun x =>
  ⟨(h₂ x).1.trans (h₁ x).1, fun h => ((h₂ x).2 ((h₁ x).1.mpr h)).trans ((h₁ x).2 h)⟩

private structure BfsInv {n : ℕ} (compBase queueBase cid : ℕ)
    (es : List (IndexedEdge n)) (r : Fin n) (q : List (Fin n)) (t : Memory.State) : Prop where
  nd : q.Nodup
  q_mem : ∀ i (hi : i < q.length), t.mem (queueBase + i) = (q[i]'hi).val
  comp_range : ∀ x : Fin n, t.mem (compBase + x.val) = n ∨ t.mem (compBase + x.val) ≤ cid
  comp_cid : ∀ x : Fin n, t.mem (compBase + x.val) = cid ↔ x ∈ q
  q_rel : ∀ x ∈ q, (edgePartition (es.map IndexedEdge.toWeighted)).rel r x = true

private theorem BfsInv.length_le {n compBase queueBase cid : ℕ} {es : List (IndexedEdge n)}
    {r : Fin n} {q : List (Fin n)} {t : Memory.State}
    (hb : BfsInv compBase queueBase cid es r q t) : q.length ≤ n := by
  simpa only [Fintype.card_fin] using hb.nd.length_le_card

private theorem BfsInv.push {n compBase queueBase cid : ℕ} {es : List (IndexedEdge n)}
    {r v : Fin n} {q : List (Fin n)} {t : Memory.State}
    (hb : BfsInv compBase queueBase cid es r q t)
    (hcomp_lt : compBase + n ≤ queueBase) (hcid_lt : cid < n)
    (hv_unvis : t.mem (compBase + v.val) = n)
    (hrel_rv : (edgePartition (es.map IndexedEdge.toWeighted)).rel r v = true) :
    let t' : Memory.State :=
      ⟨Function.update (Function.update t.mem (compBase + v.val) cid) (queueBase + q.length) v.val,
        t.frontier⟩
    v ∉ q ∧ q.length < n ∧ CompStable compBase cid (n := n) t t' ∧
    BfsInv compBase queueBase cid es r (q ++ [v]) t' := by
  have hv_not_q : v ∉ q := fun hvq => by have := (hb.comp_cid v).mpr hvq; omega
  have hq_len : q.length < n := Nat.lt_of_succ_le (by
    simpa only [List.length_cons, Fintype.card_fin] using
      (List.nodup_cons.mpr ⟨hv_not_q, hb.nd⟩).length_le_card)
  let t' : Memory.State :=
    ⟨Function.update (Function.update t.mem (compBase + v.val) cid) (queueBase + q.length) v.val,
      t.frontier⟩
  have ht_c : ∀ x : Fin n,
      t'.mem (compBase + x.val) = if x = v then cid else t.mem (compBase + x.val) := fun x => by
    dsimp only [t']; rw [Function.update_of_ne (by omega), Function.update_apply]
    simp only [Nat.add_left_cancel_iff, Fin.val_inj]
  refine ⟨hv_not_q, hq_len, fun x => by
      rw [ht_c x]; split_ifs with hxv
      · subst hxv; exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨Iff.rfl, fun _ => rfl⟩,
    ⟨List.nodup_append.mpr ⟨hb.nd, List.nodup_singleton v, fun a ha _ hb' h =>
      hv_not_q (List.mem_singleton.mp hb' ▸ h ▸ ha)⟩,
    fun i hi => ?_,
    fun x => by rw [ht_c x]; split_ifs <;> [exact .inr le_rfl; exact hb.comp_range x],
    fun x => by rw [ht_c x]; split_ifs with hxv <;> simp [hxv, hb.comp_cid x],
    fun x hx => (List.mem_append.mp hx).elim (hb.q_rel x) fun h =>
      List.mem_singleton.mp h ▸ hrel_rv⟩⟩
  dsimp only [t']; simp only [List.length_append, List.length_singleton] at hi
  by_cases hi_old : i < q.length
  · rw [List.getElem_append_left hi_old]; update_simp; exact hb.q_mem i hi_old
  · obtain rfl : i = q.length := by omega
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_singleton, Function.update_self]

private theorem ccRelax_spec {w n offBase adjBase compBase queueBase cid startJ endJ : ℕ}
    {es : List (IndexedEdge n)} {r u : Fin n} {q₀ : List (Fin n)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hfit_j : Fits w endJ) (hfit_n1 : Fits w (n + 1))
    (hcsr : HoldsUndirCSR offBase adjBase es s.mem)
    (hoff_lt : offBase + n + 1 ≤ adjBase) (hadj_lt : adjBase + 4 * es.length ≤ compBase)
    (hcomp_lt : compBase + n ≤ queueBase) (hq_lt : queueBase + n ≤ s.frontier) (hcid_lt : cid < n)
    (hslice_start : s.mem (offBase + u.val) = startJ)
    (hslice_end : s.mem (offBase + u.val + 1) = endJ)
    (hb₀ : BfsInv compBase queueBase cid es r q₀ s)
    (hcomp_old : ∀ x : Fin n, s.mem (compBase + x.val) < cid →
      ∀ y : Fin n, (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true →
        s.mem (compBase + y.val) = s.mem (compBase + x.val))
    (hu_cid : s.mem (compBase + u.val) = cid)
    (hr_rel : (edgePartition (es.map IndexedEdge.toWeighted)).rel r u = true) :
    let cfg : RelaxCfg := ⟨adjBase, compBase, queueBase, n, cid⟩
    let prog := iterate ccRelaxStep cfg (endJ - startJ) ⟨startJ, q₀.length⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    iterationSafe ccRelaxStep ccRelaxStepSafe w cfg (endJ - startJ) ⟨startJ, q₀.length⟩ s ∧
    Memory.FramedTriple w s prog (4 * (endJ - startJ)) (Set.Ico compBase s.frontier)
      (fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed w t) ∧
    res.edgePos = endJ ∧ CompStable compBase cid (n := n) s s' ∧
    (∀ i, i < q₀.length → s'.mem (queueBase + i) = s.mem (queueBase + i)) ∧
    ∃ q₁ : List (Fin n), q₀.Sublist q₁ ∧ res.tail = q₁.length ∧
      BfsInv compBase queueBase cid es r q₁ s' ∧
      (∀ e ∈ es, (e.u = u → e.v ∈ q₁) ∧ (e.v = u → e.u ∈ q₁)) := by
  have hle_slice : startJ ≤ endJ := by rw [← hslice_start, ← hslice_end]; exact hcsr.off_mono u
  have hend_2m : endJ ≤ 2 * es.length := by rw [← hslice_end]; exact hcsr.offset_le_end _ u.isLt
  let cfg : RelaxCfg := ⟨adjBase, compBase, queueBase, n, cid⟩
  let S : Set ℕ := Set.Ico compBase s.frontier
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (s := s) (body := ccRelaxStep)
    (safe := ccRelaxStepSafe) (d := ⟨adjBase, compBase, queueBase, n, cid⟩) (c := 4) (S := S)
    (n := endJ - startJ)
    (a₀ := ⟨startJ, q₀.length⟩)
    (fun k st t => t.frontier = s.frontier ∧ CompStable compBase cid (n := n) s t ∧
      (∀ i, i < q₀.length → t.mem (queueBase + i) = s.mem (queueBase + i)) ∧
      ∃ q : List (Fin n), st = ⟨startJ + k, q.length⟩ ∧ q₀.Sublist q ∧
        BfsInv compBase queueBase cid es r q t ∧
        (∀ p' < k, ∃ v' : Fin n, t.mem (adjBase + 2 * (startJ + p')) = v'.val ∧ v' ∈ q))
    ⟨rfl, CompStable.refl _ _ _ _, fun _ _ => rfl, q₀, by simp, List.Sublist.refl q₀, hb₀,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk st t ⟨htfr, hold_comp, hold_q, q, hst_eq, hsub, hb, hvis_prev⟩ ⟨_, hmod⟩ => by
        subst st
        have hframe : ∀ a < compBase, t.mem a = s.mem a := fun a ha =>
          hmod a (by omega) (by region_omega)
        have hcsr_t := hcsr.of_eq_below hframe (by omega) (by omega)
        have hs1 : t.mem (offBase + u.val) = startJ := by rw [hframe _ (by omega), hslice_start]
        have hs2 : t.mem (offBase + u.val + 1) = endJ := by rw [hframe _ (by omega), hslice_end]
        obtain ⟨eIdx, x, hx, -, h_uv⟩ := hcsr_t.slot u (p := startJ + k) (by rw [hs1]; omega)
          (by rw [hs2]; omega)
        let v : Fin n := ⟨t.mem (adjBase + 2 * (startJ + k)), hx ▸ x.isLt⟩
        have hrel_uv : (edgePartition (es.map IndexedEdge.toWeighted)).rel u v = true := by
          rw [show v = x from Fin.ext hx]
          rcases h_uv with ⟨hu', hx'⟩ | ⟨hu', hx'⟩ <;> rw [← hu', ← hx']
          · exact rel_of_indexedEdge _ (List.getElem_mem eIdx.isLt)
          · exact (edgePartition _).symm (rel_of_indexedEdge _ (List.getElem_mem eIdx.isLt))
        have hrel_rv := (edgePartition _).trans hr_rel hrel_uv
        have hq_len_le : q.length ≤ n := hb.length_le
        have hq_lt : t.mem (compBase + t.mem (adjBase + 2 * (startJ + k))) = n → q.length < n :=
          fun hcv => (hb.push hcomp_lt hcid_lt hcv hrel_rv).2.1
        refine ⟨by dsimp only [ccRelaxStepSafe]
                   exact ⟨h16, by fits, by fits, by fits, by omega, by omega,
                     fun hcv => ⟨by fits, by omega⟩⟩, ?_⟩
        unfold ccRelaxStep
        framed_walk
        · rename_i hcv; dsimp only
          obtain ⟨_, _, hcs_step, hb'⟩ := hb.push hcomp_lt hcid_lt hcv hrel_rv
          have hq₀_le := hsub.length_le
          refine ⟨htfr, hold_comp.trans hcs_step, fun i hi => by update_simp; exact hold_q i hi,
            q ++ [v], by simp only [List.length_append, List.length_singleton, Nat.add_assoc],
            hsub.trans (List.sublist_append_left q [v]), hb', fun p' hp' => ?_⟩
          by_cases hp : p' = k
          · subst hp; exact ⟨v, by update_simp, List.mem_append_right _ (List.mem_singleton_self _)⟩
          · obtain ⟨v', hv', hv'_q⟩ := hvis_prev p' (by omega)
            exact ⟨v', by update_simp; exact hv', List.mem_append_left _ hv'_q⟩
        · rename_i hcv
          refine ⟨htfr, hold_comp, hold_q, q, by simp only [Nat.add_assoc], hsub, hb,
            fun p' hp' => ?_⟩
          by_cases hp : p' = k
          · subst hp; refine ⟨v, rfl, ?_⟩
            rcases hb.comp_range v with h_n | h_le
            · exact absurd h_n hcv
            · rcases Nat.lt_or_eq_of_le h_le with hlt_cid | h_eq_cid
              · exfalso; have hs_v := (hold_comp v).1.mp hlt_cid
                have := hcomp_old v hs_v u
                  ((edgePartition _).trans ((edgePartition _).symm hrel_rv) hr_rel)
                omega
              · exact (hb.comp_cid v).mp h_eq_cid
          · exact hvis_prev p' (by omega))
    fun _ _ h _ => h
  obtain ⟨hv, hm, hmod, ⟨hfr, hold_comp, hold_q, q₁, hst_end, hsub₁, hb₁, hvis₁⟩, hwf'⟩ :=
    framedTriple_iff_realization.mp (hft.wellFormed hwf)
  have hcsr' := hcsr.of_modifies_Ico hmod (by omega) (by omega) (by omega) (by omega)
  have hs_end : ((Memory.spec 0).clientState s
      (iterate ccRelaxStep cfg (endJ - startJ) ⟨startJ, q₀.length⟩)).mem (offBase + u.val) =
      startJ := (hmod.mem_eq_of_not_mem (by omega) (by region_omega)).trans hslice_start
  have he_end : ((Memory.spec 0).clientState s
      (iterate ccRelaxStep cfg (endJ - startJ) ⟨startJ, q₀.length⟩)).mem (offBase + u.val + 1) =
      endJ := (hmod.mem_eq_of_not_mem (by omega) (by region_omega)).trans hslice_end
  refine ⟨hsafe, framedTriple_iff_realization.mpr ⟨hv, hm, hmod, hfr, hwf'⟩,
    by rw [hst_end]; dsimp only; omega, hold_comp, hold_q, q₁, hsub₁, by rw [hst_end], hb₁,
    fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hmem_v : ∀ (w' : Fin n) (k : ℕ), k < endJ - startJ →
      ((Memory.spec 0).clientState s (iterate ccRelaxStep cfg (endJ - startJ)
        ⟨startJ, q₀.length⟩)).mem (adjBase + 2 * (startJ + k)) = w'.val → w' ∈ q₁ :=
    fun w' k hk h =>
      let ⟨v', hv', hv'_q⟩ := hvis₁ k hk; (Fin.ext (hv'.symm.trans h) : v' = w') ▸ hv'_q
  have hslot : ∀ x : Fin n, ((es[i]'hi).u = u ∧ (es[i]'hi).v = x) ∨
      ((es[i]'hi).v = u ∧ (es[i]'hi).u = x) → x ∈ q₁ := fun x hx => by
    obtain ⟨p, hp₁, hp₂, hp, -⟩ := hcsr'.exists_slot u x ⟨i, hi⟩ hx
    rw [hs_end] at hp₁; rw [he_end] at hp₂
    exact hmem_v x (p - startJ) (by omega) (by rwa [Nat.add_sub_cancel' hp₁])
  exact ⟨fun heu => hslot _ (.inl ⟨heu, rfl⟩), fun hev => hslot _ (.inr ⟨hev, rfl⟩)⟩

private structure BfsCfg where
  offBase : ℕ
  adjBase : ℕ
  compBase : ℕ
  queueBase : ℕ
  numVertices : ℕ
  cid : ℕ

private word_enc_structure encBfsCfg : BfsCfg where
  offBase : wordWords,
  adjBase : wordWords,
  compBase : wordWords,
  queueBase : wordWords,
  numVertices : wordWords,
  cid : wordWords

private instance : WordEncoding BfsCfg := ⟨6, encBfsCfg⟩

private def ccBfsStep (x : BfsCfg × BfsPos) : Memory.Prog BfsPos := do
  let cfg := Prod.fst x
  let st := Prod.snd x
  let u ← Memory.read (cfg.queueBase + st.edgePos)
  let sJ ← Memory.read (cfg.offBase + u)
  let eJ ← Memory.read (cfg.offBase + u + 1)
  let res ← iterate ccRelaxStep
    ⟨cfg.adjBase, cfg.compBase, cfg.queueBase, cfg.numVertices, cfg.cid⟩ (eJ - sJ) ⟨sJ, st.tail⟩
  pure ⟨st.edgePos + 1, res.tail⟩

private def ccBfsStepSafe (w : ℕ) (x : BfsCfg × BfsPos) (s : Memory.State) : Prop :=
  let cfg := Prod.fst x
  let st := Prod.snd x
  let u := s.mem (cfg.queueBase + st.edgePos)
  let sJ := s.mem (cfg.offBase + u)
  let eJ := s.mem (cfg.offBase + u + 1)
  Fits w 16 ∧ Fits w (st.edgePos + 1) ∧
    cfg.queueBase + st.edgePos < s.frontier ∧
    cfg.offBase + u + 1 < s.frontier ∧
    sJ ≤ eJ ∧
    iterationSafe ccRelaxStep ccRelaxStepSafe w
      ⟨cfg.adjBase, cfg.compBase, cfg.queueBase, cfg.numVertices, cfg.cid⟩
      (eJ - sJ) ⟨sJ, st.tail⟩ s

private theorem realizes_ccBfsStep : Realizes .exact
    ccBfsStep (appendWords encBfsCfg encBfsPos) encBfsPos ccBfsStepSafe (fun _ _ => 0) := by
  unfold ccBfsStep
  realize [realizes_ccRelaxStep]
  all_goals
    obtain ⟨h16, hh, hq, ho, hle, hsafe⟩ := h
    have hfront := hmem.frontier_fits
    first | fits | exact hle | exact iterationSafe_imp hsafe (fun _ => rfl) (fun _ _ hs => hs)

private theorem ccBfsStep_spec {w n offBase adjBase compBase queueBase cid head : ℕ}
    {es : List (IndexedEdge n)} {r : Fin n} {q₀ : List (Fin n)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hfit_n1 : Fits w (n + 1)) (hfit_2m1 : Fits w (2 * es.length + 1))
    (hcsr : HoldsUndirCSR offBase adjBase es s.mem) (hoff_lt : offBase + n + 1 ≤ adjBase)
    (hadj_lt : adjBase + 4 * es.length ≤ compBase) (hcomp_lt : compBase + n ≤ queueBase)
    (hq_lt : queueBase + n ≤ s.frontier) (hcid_lt : cid < n)
    (hb₀ : BfsInv compBase queueBase cid es r q₀ s) (hhead_lt : head < q₀.length)
    (hcomp_old : ∀ x : Fin n, s.mem (compBase + x.val) < cid →
      ∀ y : Fin n, (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true →
        s.mem (compBase + y.val) = s.mem (compBase + x.val)) :
    let cfg : BfsCfg := ⟨offBase, adjBase, compBase, queueBase, n, cid⟩
    let prog := ccBfsStep (cfg, ⟨head, q₀.length⟩)
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    ccBfsStepSafe w (cfg, ⟨head, q₀.length⟩) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s + ccPot (n := n) offBase compBase queueBase cid (head + 1) s'.mem ≤
      ccPot (n := n) offBase compBase queueBase cid head s.mem ∧
    res.edgePos = head + 1 ∧ Memory.Modifies (Set.Ico compBase s.frontier) s s' ∧
    s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ CompStable compBase cid (n := n) s s' ∧
    (∀ i, i < q₀.length → s'.mem (queueBase + i) = s.mem (queueBase + i)) ∧
    ∃ q₁ : List (Fin n), q₀.Sublist q₁ ∧ res.tail = q₁.length ∧
      BfsInv compBase queueBase cid es r q₁ s' ∧
      (∀ e ∈ es, (e.u = q₀[head]'hhead_lt → e.v ∈ q₁) ∧
        (e.v = q₀[head]'hhead_lt → e.u ∈ q₁)) := by
  let u := q₀[head]'hhead_lt
  let startJ := s.mem (offBase + u.val); let endJ := s.mem (offBase + u.val + 1)
  have hu_mem : s.mem (queueBase + head) = u.val := hb₀.q_mem head hhead_lt
  have hq_len_le : q₀.length ≤ n := hb₀.length_le
  have hle_slice : startJ ≤ endJ := hcsr.off_mono u
  have hend_le : endJ ≤ 2 * es.length := hcsr.offset_le_end (u.val + 1) u.isLt
  have hu_cid : s.mem (compBase + u.val) = cid := (hb₀.comp_cid u).mpr (List.getElem_mem hhead_lt)
  obtain ⟨hsafe_it, hft_it, _, hold_comp, hold_q, q₁, hsub₁, hlen₁, hb₁, hneigh₁⟩ :=
    @ccRelax_spec w n offBase adjBase compBase queueBase cid startJ endJ es r u q₀ s h16 hwf
      (by fits) hfit_n1 hcsr hoff_lt hadj_lt hcomp_lt hq_lt hcid_lt rfl rfl hb₀
      hcomp_old hu_cid (hb₀.q_rel u (List.getElem_mem hhead_lt))
  obtain ⟨-, -, hmod_it, hfr_it, hwf'⟩ := framedTriple_iff_realization.mp hft_it
  set itProg := iterate ccRelaxStep ⟨adjBase, compBase, queueBase, n, cid⟩ (endJ - startJ)
    ⟨startJ, q₀.length⟩
  set s' := (Memory.spec 0).clientState s itProg
  let cfg : BfsCfg := ⟨offBase, adjBase, compBase, queueBase, n, cid⟩
  have hu_lt := u.isLt
  have hsafe : ccBfsStepSafe w (cfg, ⟨head, q₀.length⟩) s := by
    dsimp only [ccBfsStepSafe, cfg]
    refine ⟨h16, by fits, by omega, by rw [hu_mem]; omega,
      by rw [hu_mem]; exact hle_slice, by simpa only [hu_mem] using hsafe_it⟩
  obtain ⟨hvh, hcost, -, hres, hst⟩ := (framedTriple_iff_realization (w := w) (s := s)
    (p := ccBfsStep (cfg, ⟨head, q₀.length⟩)) (c := 2 + 4 * (endJ - startJ) + 1)
    (S := Set.Ico compBase s.frontier) (Q := fun r t => r = ⟨head + 1, q₁.length⟩ ∧ t = s')).mp
    (by
      unfold ccBfsStep; dsimp only [cfg]
      framed_triple [hu_mem]
      exact ⟨congrArg _ hlen₁, rfl⟩)
  have hpop_old : ¬(s.mem (compBase + u.val) < cid ∨
      ∃ i < head, s.mem (queueBase + i) = u.val) := by
    rintro (hlt | ⟨i, hi_lt, hi_eq⟩)
    · omega
    · have := hb₀.nd.getElem_inj_iff.mp (Fin.ext ((hb₀.q_mem i (by omega)).symm.trans hi_eq))
      omega
  have hother : ∀ x : Fin n, x ≠ u →
      ((s'.mem (compBase + x.val) < cid ∨ ∃ i < head + 1, s'.mem (queueBase + i) = x.val) ↔
       (s.mem (compBase + x.val) < cid ∨ ∃ i < head, s.mem (queueBase + i) = x.val)) := by
    intro x hne; rw [(hold_comp x).1]; refine ⟨?_, ?_⟩
    · rintro (h | ⟨i, hi, heq⟩)
      · exact .inl h
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
        · exact .inr ⟨i, hilt, (hold_q i (by omega)).symm.trans heq⟩
        · exact absurd (Fin.ext (heq.symm.trans ((hold_q i (by omega)).trans hu_mem))) hne
    · exact fun h => h.elim .inl fun ⟨i, hi, heq⟩ =>
        .inr ⟨i, by omega, (hold_q i (by omega)).trans heq⟩
  have hpot := ccPot_step_pop (offBase := offBase) u
    (fun j hj => hmod_it.mem_eq_of_not_mem (by omega) (by region_omega))
    hpop_old (.inr ⟨head, Nat.lt_succ_self head, (hold_q head hhead_lt).trans hu_mem⟩) hother
  refine ⟨hsafe, hvh, ?_, by rw [hres], by rw [hst]; exact hmod_it, by rw [hst]; exact hfr_it,
    by rw [hst]; exact hwf', fun x => by rw [hst]; exact hold_comp x,
    fun i hi => by rw [hst]; exact hold_q i hi, q₁, hsub₁, by rw [hres], by rw [hst]; exact hb₁,
    hneigh₁⟩
  rw [hst]; dsimp only [startJ, endJ, itProg, cfg] at hcost hpot ⊢; omega

private theorem ccBfs_spec {w n offBase adjBase compBase queueBase cid : ℕ}
    {es : List (IndexedEdge n)} {r : Fin n} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hfit_n1 : Fits w (n + 1)) (hfit_2m1 : Fits w (2 * es.length + 1))
    (hcsr : HoldsUndirCSR offBase adjBase es s.mem) (hoff_lt : offBase + n + 1 ≤ adjBase)
    (hadj_lt : adjBase + 4 * es.length ≤ compBase) (hcomp_lt : compBase + n ≤ queueBase)
    (hq_lt : queueBase + n ≤ s.frontier) (hcid_lt : cid < n)
    (hcomp_range : ∀ x : Fin n, s.mem (compBase + x.val) = n ∨ s.mem (compBase + x.val) < cid)
    (hcomp_old : ∀ x : Fin n, s.mem (compBase + x.val) < cid →
      ∀ y : Fin n, (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true →
        s.mem (compBase + y.val) = s.mem (compBase + x.val))
    (hr_unvis : s.mem (compBase + r.val) = n) :
    let mem₁ := Function.update s.mem (compBase + r.val) cid
    let s₀ : Memory.State := ⟨Function.update mem₁ queueBase r.val, s.frontier⟩
    let cfg : BfsCfg := ⟨offBase, adjBase, compBase, queueBase, n, cid⟩
    let prog := boundedWhile (fun (_ : BfsCfg) (st : BfsPos) => st.edgePos < st.tail)
      ccBfsStep cfg n ⟨0, 1⟩
    let s' := (Memory.spec 0).clientState s₀ prog
    whileSafe (fun (_ : BfsCfg) (st : BfsPos) => st.edgePos < st.tail)
      ccBfsStep ccBfsStepSafe w cfg n ⟨0, 1⟩ s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    Memory.Modifies (Set.Ico compBase s.frontier) s₀ s' ∧
    s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    memoryCost prog s₀ + ccPot (n := n) offBase compBase queueBase (cid + 1) 0 s'.mem ≤
      ccPot (n := n) offBase compBase queueBase cid 0 s.mem ∧
    CompStable compBase cid (n := n) s s' ∧
    (∀ x : Fin n, s'.mem (compBase + x.val) = n ∨ s'.mem (compBase + x.val) < cid + 1) ∧
    (∀ y : Fin n, s'.mem (compBase + y.val) = cid ↔
      (edgePartition (es.map IndexedEdge.toWeighted)).rel r y = true) := by
  intro mem₁ s₀ cfg prog s'
  let S : Set ℕ := Set.Ico compBase s.frontier
  have hbf_s : BfsInv compBase queueBase cid es r [] s :=
    ⟨List.nodup_nil, fun _ h => absurd h (Nat.not_lt_zero _),
      fun x => (hcomp_range x).elim .inl (fun h => .inr h.le),
      fun x => ⟨fun _ => by rcases hcomp_range x with h | h <;> omega, by simp⟩, by simp⟩
  obtain ⟨_, _, hs₀_hold, hbf₀⟩ := hbf_s.push hcomp_lt hcid_lt hr_unvis ((edgePartition _).refl r)
  have hwf₀ : Memory.WellFormed w s₀ :=
    (hwf.step (o := .write (compBase + r.val) cid) ⟨by omega, by fits⟩).step
      (o := .write queueBase r.val) ⟨by dsimp only [Memory.step]; omega, by fits⟩
  have hs₀_frame : ∀ a < compBase, s₀.mem a = s.mem a := fun a ha => by
    update_simp [s₀, mem₁, r.isLt]
  let inv (st : BfsPos) (t : Memory.State) : Prop :=
    t.frontier = s.frontier ∧ Memory.WellFormed w t ∧ (∀ a < compBase, t.mem a = s.mem a) ∧
    CompStable compBase cid (n := n) s t ∧
    ∃ q : List (Fin n), st.tail = q.length ∧ st.edgePos ≤ q.length ∧ 0 < q.length ∧
      BfsInv compBase queueBase cid es r q t ∧ r ∈ q ∧
      ∀ i (_ : i < st.edgePos) (hiq : i < q.length), ∀ e ∈ es,
        (e.u = q[i]'hiq → e.v ∈ q) ∧ (e.v = q[i]'hiq → e.u ∈ q)
  let rank (st : BfsPos) (_ : Memory.State) : ℕ := n - st.edgePos
  let pot (st : BfsPos) (t : Memory.State) : ℕ :=
    ccPot (n := n) offBase compBase queueBase cid st.edgePos t.mem
  have hzero : ∀ st t, inv st t → rank st t = 0 → ¬(st.edgePos < st.tail) :=
    fun st t ⟨_, _, _, _, q, hlen, _, _, hb, _⟩ hr0 =>
      Nat.not_lt.mpr (hlen ▸ hb.length_le.trans (Nat.sub_eq_zero_iff_le.mp hr0))
  have hinv0 : inv ⟨0, 1⟩ s₀ := ⟨rfl, hwf₀, hs₀_frame, hs₀_hold, [r], rfl, Nat.zero_le 1,
    Nat.one_pos, hbf₀, List.mem_singleton.mpr rfl, fun _ h _ => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨hsafe, hv, hstop, inv_end, hmod, hcost_pot⟩ :=
    boundedWhile_potential_spec (fun (_ : BfsCfg) (st : BfsPos) => st.edgePos < st.tail)
      ccBfsStep ccBfsStepSafe w cfg 0 inv rank pot S hzero
      (fun ⟨head, tail⟩ t ⟨htfr, hwt, hframe, hold, q, hlen, hle, hpos, hb, hr_q, hneigh⟩ hg => by
        obtain rfl : tail = q.length := hlen
        dsimp only at hg hneigh
        have hcsr_t := hcsr.of_eq_below hframe (by omega) (by omega)
        have hcomp_old_t : ∀ x : Fin n, t.mem (compBase + x.val) < cid →
            ∀ y : Fin n, (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true →
              t.mem (compBase + y.val) = t.mem (compBase + x.val) := fun x hx y hxy => by
          have hxs := (hold x).1.mp hx
          rw [(hold x).2 hxs, (hold y).2 (hcomp_old x hxs y hxy ▸ hxs), hcomp_old x hxs y hxy]
        obtain ⟨hsafe, hvh, hcost_pot, hres1, hmod', hfr', hwt', hold', hold_q',
            q', hsub', hres2, hb', hneigh_u⟩ :=
          @ccBfsStep_spec w n offBase adjBase compBase queueBase cid head es r q t
            h16 hwt hfit_n1 hfit_2m1 hcsr_t hoff_lt hadj_lt hcomp_lt (htfr ▸ hq_lt)
            hcid_lt hb hg hcomp_old_t
        have hmod_S : Memory.Modifies S t ((Memory.spec 0).clientState t
            (ccBfsStep (cfg, ⟨head, q.length⟩))) := by rwa [htfr] at hmod'
        have hq_le : q.length ≤ n := hb.length_le
        exact ⟨hsafe, hvh, by dsimp only [pot]; rw [hres1]; exact hcost_pot, hmod_S,
          ⟨hfr'.trans htfr, hwt', fun a ha => (hmod_S.mem_eq_of_not_mem (by rw [htfr]; omega)
              (by region_omega)).trans (hframe a ha),
            hold.trans hold', q', hres2, by rw [hres1]; have := hsub'.length_le; omega,
            lt_of_lt_of_le hpos hsub'.length_le, hb', hsub'.subset hr_q, fun i hi hiq' e he => by
              have hi_le : i ≤ head := Nat.lt_succ_iff.mp (by rwa [hres1] at hi)
              have hiq : i < q.length := Nat.lt_of_le_of_lt hi_le hg
              have hqi : q'[i]'hiq' = q[i]'hiq :=
                Fin.ext ((hb'.q_mem i hiq').symm.trans ((hold_q' i hiq).trans (hb.q_mem i hiq)))
              rcases Nat.lt_or_eq_of_le hi_le with hilt | rfl
              · exact ⟨fun hu => hsub'.subset ((hneigh i hilt hiq e he).1 (hqi ▸ hu)),
                  fun hv => hsub'.subset ((hneigh i hilt hiq e he).2 (hqi ▸ hv))⟩
              · exact hqi ▸ hneigh_u e he⟩,
          by dsimp only [rank]; rw [hres1]; omega⟩)
      n ⟨0, 1⟩ s₀ hinv0 (by dsimp only [rank]; omega)
  rcases inv_end with ⟨hfr, hwf', _, hold', q₁, hlen', hle', _, hb₁, hr_q₁, hneigh'⟩
  let res := (Memory.spec 0).clientResult s₀ prog
  have hhead_eq : res.edgePos = q₁.length := le_antisymm hle' (Nat.not_lt.mp (hlen' ▸ hstop))
  have hclosed : ∀ e ∈ es, e.u ∈ q₁ ↔ e.v ∈ q₁ := fun e he =>
    ⟨fun heu => let ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp heu
      (hneigh' i (hhead_eq ▸ hi) hi e he).1 hqi.symm,
     fun hev => let ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hev
      (hneigh' i (hhead_eq ▸ hi) hi e he).2 hqi.symm⟩
  have hpot_init : pot ⟨0, 1⟩ s₀ = ccPot (n := n) offBase compBase queueBase cid 0 s.mem :=
    Finset.sum_congr rfl fun x _ => by
      have hlt : s₀.mem (compBase + x.val) < cid ↔ s.mem (compBase + x.val) < cid := (hs₀_hold x).1
      simp only [Nat.not_lt_zero, false_and, exists_false, or_false, hlt,
        hs₀_frame (offBase + x.val) (by omega), hs₀_frame (offBase + x.val + 1) (by omega)]
  have hpot_end : ccPot (n := n) offBase compBase queueBase (cid + 1) 0 s'.mem = pot res s' :=
    Finset.sum_congr rfl fun x _ => by
      have hiff : s'.mem (compBase + x.val) < cid + 1 ↔
          s'.mem (compBase + x.val) < cid ∨ ∃ i < res.edgePos, s'.mem (queueBase + i) = x.val :=
        ⟨fun hlt => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt)).elim .inl fun heq =>
            let ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp ((hb₁.comp_cid x).mp heq)
            .inr ⟨i, hhead_eq ▸ hi, (hb₁.q_mem i hi).trans (congrArg Fin.val hqi)⟩,
         fun h => h.elim Nat.lt_succ_of_lt fun ⟨i, hi, heq⟩ => Nat.lt_succ_of_le <| le_of_eq <|
           (hb₁.comp_cid x).mpr ((Fin.ext (heq.symm.trans (hb₁.q_mem i (hhead_eq ▸ hi))) :
             x = q₁[i]'(hhead_eq ▸ hi)) ▸ List.getElem_mem (hhead_eq ▸ hi))⟩
      simp only [Nat.not_lt_zero, false_and, exists_false, or_false, hiff]
  refine ⟨hsafe, hv, hmod, hfr, hwf', ?_, hold',
    fun x => (hb₁.comp_range x).elim .inl (fun h => .inr (Nat.lt_succ_of_le h)),
    fun y => ⟨fun hy => hb₁.q_rel y ((hb₁.comp_cid y).mp hy),
      fun hrel => (hb₁.comp_cid y).mpr
        ((closed_of_edgePartition_rel es (· ∈ q₁) hclosed hrel).mp hr_q₁)⟩⟩
  dsimp only [prog, s', res, pot] at hcost_pot hpot_init hpot_end ⊢
  rw [hpot_end, ← hpot_init]
  simpa only [zero_mul, add_zero] using hcost_pot

private structure OuterCfg where
  offBase : ℕ
  adjBase : ℕ
  compBase : ℕ
  queueBase : ℕ
  numVertices : ℕ

private word_enc_structure encOuterCfg : OuterCfg where
  offBase : wordWords,
  adjBase : wordWords,
  compBase : wordWords,
  queueBase : wordWords,
  numVertices : wordWords

private instance : WordEncoding OuterCfg := ⟨5, encOuterCfg⟩

private structure OuterPos where
  v : ℕ
  cid : ℕ

private word_enc_structure encOuterPos : OuterPos where
  v : wordWords,
  cid : wordWords

private instance : WordEncoding OuterPos := ⟨2, encOuterPos⟩

private def ccOuterStep (x : OuterCfg × OuterPos) : Memory.Prog OuterPos := do
  let cfg := Prod.fst x
  let st := Prod.snd x
  let c ← Memory.read (cfg.compBase + st.v)
  if c = cfg.numVertices then
    Memory.write (cfg.compBase + st.v) st.cid
    Memory.write cfg.queueBase st.v
    let _ ← boundedWhile (fun (_ : BfsCfg) (b : BfsPos) => b.edgePos < b.tail)
      ccBfsStep ⟨cfg.offBase, cfg.adjBase, cfg.compBase, cfg.queueBase, cfg.numVertices, st.cid⟩
      cfg.numVertices ⟨0, 1⟩
    pure ⟨st.v + 1, st.cid + 1⟩
  else
    pure ⟨st.v + 1, st.cid⟩

private def ccOuterStepSafe (w : ℕ) (x : OuterCfg × OuterPos) (s : Memory.State) : Prop :=
  let cfg := Prod.fst x
  let st := Prod.snd x
  Fits w 16 ∧ Fits w (st.v + 1) ∧ Fits w (st.cid + 1) ∧
    cfg.compBase + st.v < s.frontier ∧
    (s.mem (cfg.compBase + st.v) = cfg.numVertices →
      cfg.queueBase < s.frontier ∧
      whileSafe (fun (_ : BfsCfg) (b : BfsPos) => b.edgePos < b.tail)
        ccBfsStep ccBfsStepSafe w
        ⟨cfg.offBase, cfg.adjBase, cfg.compBase, cfg.queueBase, cfg.numVertices, st.cid⟩
        cfg.numVertices ⟨0, 1⟩
        ⟨Function.update (Function.update s.mem (cfg.compBase + st.v) st.cid)
          cfg.queueBase st.v, s.frontier⟩)

private theorem realizes_ccOuterStep : Realizes .exact
    ccOuterStep (appendWords encOuterCfg encOuterPos) encOuterPos ccOuterStepSafe
    (fun _ _ => 0) := by
  unfold ccOuterStep
  realize [realizes_ccBfsStep]
  all_goals
    obtain ⟨h16, hv, hcid, hlt, hbr⟩ := h
    have hfront := hmem.frontier_fits
    first
    | fits
    | exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl)
        (fun _ _ _ hs => hs) (hbr hc).2

private theorem ccOuter_spec {w n offBase adjBase compBase queueBase : ℕ}
    {es : List (IndexedEdge n)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hfit_n1 : Fits w (n + 1)) (hfit_2m1 : Fits w (2 * es.length + 1))
    (hcsr : HoldsUndirCSR offBase adjBase es s.mem) (hoff_lt : offBase + n + 1 ≤ adjBase)
    (hadj_lt : adjBase + 4 * es.length ≤ compBase) (hcomp_lt : compBase + n ≤ queueBase)
    (hq_lt : queueBase + n ≤ s.frontier) (hinit : ∀ x : Fin n, s.mem (compBase + x.val) = n) :
    let cfg : OuterCfg := ⟨offBase, adjBase, compBase, queueBase, n⟩
    let prog := iterate ccOuterStep cfg n ⟨0, 0⟩
    iterationSafe ccOuterStep ccOuterStepSafe w cfg n ⟨0, 0⟩ s ∧
    Memory.FramedTriple w s prog (7 * n + 8 * es.length) (Set.Ico compBase s.frontier)
      (fun res s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        res.v = n ∧ res.cid ≤ n ∧
        (∀ x : Fin n, s'.mem (compBase + x.val) < res.cid) ∧
        (∀ c < res.cid, ∃ x : Fin n, s'.mem (compBase + x.val) = c) ∧
        ∀ x y : Fin n, s'.mem (compBase + x.val) = s'.mem (compBase + y.val) ↔
          (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true) := by
  let cfg : OuterCfg := ⟨offBase, adjBase, compBase, queueBase, n⟩
  let S : Set ℕ := Set.Ico compBase s.frontier
  let pot (_ : ℕ) (st : OuterPos) (t : Memory.State) : ℕ :=
    ccPot (n := n) offBase compBase queueBase st.cid 0 t.mem
  let inv (k : ℕ) (st : OuterPos) (t : Memory.State) : Prop :=
    t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    ∃ cid : ℕ, st = ⟨k, cid⟩ ∧ cid ≤ k ∧
      (∀ x : Fin n, t.mem (compBase + x.val) = n ∨ t.mem (compBase + x.val) < cid) ∧
      (∀ x : Fin n, x.val < k → t.mem (compBase + x.val) < cid) ∧
      (∀ c < cid, ∃ x : Fin n, t.mem (compBase + x.val) = c) ∧
      ∀ x : Fin n, t.mem (compBase + x.val) < cid →
        ∀ y : Fin n, (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true ↔
          t.mem (compBase + y.val) = t.mem (compBase + x.val)
  have hpot0 : pot 0 ⟨0, 0⟩ s = 4 * n + 8 * es.length := ccPot_zero hcsr hinit
  refine And.imp_right (fun h => h.mono (by omega) fun _ _ => id)
    (Memory.FramedTriple.iterate_state_potential (B := 3) (S := S) pot inv
      ⟨rfl, hwf, 0, rfl, le_rfl, fun x => .inl (hinit x), fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_)
  · rintro k hk _ t ⟨htfr, hwt, cid, rfl, hcid_le, hcr, hvis, hsurj, hconn⟩ hm
    have hcsr_t := hcsr.of_modifies_Ico hm (by omega) (by omega) (by omega) (by omega)
    have hconn' : ∀ x : Fin n, t.mem (compBase + x.val) < cid →
        ∀ y : Fin n, (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true →
          t.mem (compBase + y.val) = t.mem (compBase + x.val) := fun x hx y hxy =>
      (hconn x hx y).mp hxy
    by_cases hcv : t.mem (compBase + k) = n
    · let r : Fin n := ⟨k, hk⟩
      obtain ⟨hsafe_bw, hv_bw, hmod_bw, hfr_bw, hwf', hm_pot, hold_bw, hcr', hrel'⟩ :=
        @ccBfs_spec w n offBase adjBase compBase queueBase cid es r t h16 hwt hfit_n1 hfit_2m1
          hcsr_t hoff_lt hadj_lt hcomp_lt (by rw [htfr]; exact hq_lt) (by omega) hcr hconn' hcv
      let mem₁ := Function.update t.mem (compBase + k) cid
      let s₀ : Memory.State := ⟨Function.update mem₁ queueBase k, t.frontier⟩
      let bwProg := boundedWhile (fun (_ : BfsCfg) (b : BfsPos) => b.edgePos < b.tail)
        ccBfsStep ⟨offBase, adjBase, compBase, queueBase, n, cid⟩ n ⟨0, 1⟩
      have hft_bw : Memory.FramedTriple w s₀ bwProg (memoryCost bwProg s₀)
          (Set.Ico compBase t.frontier) fun r' t' =>
            r' = (Memory.spec 0).clientResult s₀ bwProg ∧
              t' = (Memory.spec 0).clientState s₀ bwProg :=
        framedTriple_iff_realization.mpr ⟨hv_bw, le_rfl, hmod_bw, rfl, rfl⟩
      refine ⟨by dsimp only [ccOuterStepSafe, cfg]
                 exact ⟨h16, by fits, by fits, by rw [htfr]; omega,
                   fun _ => ⟨by rw [htfr]; omega, hsafe_bw⟩⟩, 3 + memoryCost bwProg s₀, ?_⟩
      unfold ccOuterStep; dsimp only [cfg]
      framed_walk [hcv]
      refine ⟨⟨hfr_bw.trans htfr, hwf', cid + 1, rfl, by omega, hcr', fun x hx => ?_,
        fun c hc => ?_, fun x hx y => ?_⟩, by
          dsimp only [s₀, mem₁, bwProg, pot, r] at hm_pot ⊢; omega⟩
      · by_cases hxk : x.val < k
        · have hx_old := hvis x hxk; have hhold := (hold_bw x).2 hx_old
          dsimp only [s₀, mem₁, bwProg, r] at hhold ⊢; omega
        · have hxr : x = r := Fin.ext (by dsimp only [r]; omega)
          subst hxr; have hr_cid := (hrel' r).mpr ((edgePartition _).refl r)
          dsimp only [s₀, mem₁, bwProg, r] at hr_cid ⊢; omega
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hc_lt | rfl
        · obtain ⟨x, hx⟩ := hsurj c hc_lt
          exact ⟨x, by rw [(hold_bw x).2 (by omega), hx]⟩
        · exact ⟨r, (hrel' r).mpr ((edgePartition _).refl r)⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with hx_lt | hx_eq
        · have hx_old := (hold_bw x).1.mp hx_lt; have hconn_xy := hconn x hx_old y
          refine ⟨fun hxy => ?_, fun heq => ?_⟩
          · have hy_old := hconn_xy.mp hxy
            rw [(hold_bw y).2 (by omega), (hold_bw x).2 hx_old, hy_old]
          · have hy_old := (hold_bw y).1.mp (heq ▸ hx_lt)
            rw [(hold_bw y).2 hy_old, (hold_bw x).2 hx_old] at heq; exact hconn_xy.mpr heq
        · rw [hx_eq]; have hrx := (hrel' x).mp hx_eq
          exact ⟨fun hxy => (hrel' y).mpr ((edgePartition _).trans hrx hxy),
            fun hy => (edgePartition _).trans ((edgePartition _).symm hrx) ((hrel' y).mp hy)⟩
    · have hc_lt : t.mem (compBase + k) < cid := (hcr ⟨k, hk⟩).elim (fun h => absurd h hcv) id
      refine ⟨by dsimp only [ccOuterStepSafe, cfg]
                 exact ⟨h16, by fits, by fits, by rw [htfr]; omega, fun h => absurd h hcv⟩, 1, ?_⟩
      unfold ccOuterStep; dsimp only [cfg]
      framed_walk [hcv]
      refine ⟨⟨htfr, hwt, cid, rfl, by omega, hcr, fun x hx => ?_, hsurj, hconn⟩,
        by dsimp only [pot]; omega⟩
      by_cases hxk : x.val < k
      · exact hvis x hxk
      · exact (Fin.ext (by dsimp only; omega) : x = ⟨k, hk⟩) ▸ hc_lt
  · rintro _ t ⟨hfr, hwf', cid, rfl, hcid_le, -, hvis_all, hsurj_all, hconn_all⟩ -
    exact ⟨hfr, hwf', rfl, hcid_le, fun x => hvis_all x x.isLt, hsurj_all,
      fun x y => by rw [eq_comm]; exact (hconn_all x (hvis_all x x.isLt) y).symm⟩

/-! ## `connectedComponentsProg`: Program, Realization, and Framed Specification -/

/-- Compute connected components of `g : GraphSlice` in `O(m + n)` memory operations,
returning `⟨compBase, numComps⟩`. -/
def connectedComponentsProg (g : GraphSlice) : Memory.Prog ComponentsResult := do
  let csr ← buildUndirCSR g
  let compB ← Memory.allocBlockDirty g.numVertices
  let _ ← fillConstProg compB.base g.numVertices g.numVertices
  let queueB ← Memory.allocBlockDirty g.numVertices
  let res ← iterate ccOuterStep
    ⟨csr.offBase, csr.adjBase, compB.base, queueB.base, g.numVertices⟩ g.numVertices ⟨0, 0⟩
  pure ⟨compB.base, res.cid⟩

private theorem connectedComponentsProg_word_spec {w n edgeBase : ℕ}
    {es : List (IndexedEdge n)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (4 * n + 4 * es.length + 1))) :
    let m := es.length; let csrOff := s.frontier; let csrAdj := csrOff + (n + 1)
    let compBase := csrOff + (2 * n + 4 * m + 1); let queueBase := compBase + n
    let csrRes := (Memory.spec 0).clientResult s (buildUndirCSR ⟨n, m, edgeBase⟩)
    let s_csr := (Memory.spec 0).clientState s (buildUndirCSR ⟨n, m, edgeBase⟩)
    let s₁ : Memory.State := ⟨s_csr.mem, compBase + n⟩
    let s₂ := (Memory.spec 0).clientState s₁ (fillConstProg compBase n n)
    let s₃ : Memory.State := ⟨s₂.mem, queueBase + n⟩
    (csrRes = ⟨csrOff, csrAdj⟩ ∧ s_csr.frontier = compBase ∧ s₂.frontier = compBase + n ∧
      iterationSafe ccOuterStep ccOuterStepSafe w
        ⟨csrOff, csrAdj, compBase, queueBase, n⟩ n ⟨0, 0⟩ s₃) ∧
    Memory.FramedTriple w s (connectedComponentsProg ⟨n, m, edgeBase⟩) (24 * m + 13 * n + 8) ∅
      fun res s' =>
        res.compBase = compBase ∧
        res.numComps ≤ n ∧
        s'.frontier = s.frontier + (4 * n + 4 * m + 1) ∧
        Memory.WellFormed w s' ∧
        (∀ u : Fin n, s'.mem (res.compBase + u.val) < res.numComps) ∧
        (∀ c : Fin res.numComps, ∃ u : Fin n, s'.mem (res.compBase + u.val) = c.val) ∧
        (∀ x y : Fin n, s'.mem (res.compBase + x.val) = s'.mem (res.compBase + y.val) ↔
          (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true) ∧
        res.numComps = (edgePartition (es.map IndexedEdge.toWeighted)).numComponents := by
  let m := es.length
  let csrOff := s.frontier
  let csrAdj := csrOff + (n + 1)
  let compBase := csrOff + (2 * n + 4 * m + 1)
  let queueBase := compBase + n
  let fEnd := queueBase + n
  let S_all : Set ℕ := Set.Ico s.frontier fEnd
  obtain ⟨csr, s_csr, hcsr_def, hscsr_def, hft_csr, -, hcsr_off, hcsr_adj, hcfr, hwf_csr,
      hcsr_holds⟩ :=
    (buildUndirCSR_spec h16 hwf hin hin_lt (by fits)).exists_eq
  let s₁ : Memory.State := ⟨s_csr.mem, compBase + n⟩
  obtain ⟨_, s₂, -, hs2_def, hft_fill, hmod_fill, hfr_fill, hwf₂, hvals_fill⟩ :=
    (fillConstProg_spec (base := compBase) (val := n) (count := n) (s := s₁)
      ⟨by
        dsimp only [s₁, compBase, csrOff]
        fits, hwf_csr.mem_fits⟩ (by fits) (by fits) (le_refl _)).exists_eq
  let s₃ : Memory.State := ⟨s₂.mem, queueBase + n⟩
  rw [hcsr_off, hcsr_adj] at hcsr_holds
  have hcsr_3 := hcsr_holds.of_modifies_Ico (s := s₁) hmod_fill
    (by omega) (by omega) (by wram_omega) (by wram_omega)
  obtain ⟨hsafe_out, hft_out_raw⟩ := ccOuter_spec (s := s₃) h16
    ⟨by
      dsimp only [s₃, queueBase, compBase, csrOff]
      fits, hwf₂.mem_fits⟩ (by fits) (by fits) hcsr_3 (by omega)
    (by omega) le_rfl le_rfl (fun u => hvals_fill u.val u.isLt)
  obtain ⟨res_o, s', -, -, hft_out, -, hfr_o, hwf_o, _, hcid_o, hvis_o, hsurj_o, hconn_o⟩ :=
    hft_out_raw.exists_eq
  refine ⟨⟨by
      rw [hcsr_def]
      cases csr
      exact congrArg₂ UndirCSR.mk hcsr_off hcsr_adj,
    hscsr_def.symm ▸ hcfr,
    hscsr_def.symm ▸ (congrArg Memory.State.frontier hs2_def).trans hfr_fill,
    by rw [hscsr_def]
       change iterationSafe ccOuterStep ccOuterStepSafe w _ _ _
         ⟨((Memory.spec 0).clientState s₁ _).mem, queueBase + n⟩
       rwa [hs2_def]⟩, ?_⟩
  have hnum_comps : res_o.cid = (edgePartition (es.map IndexedEdge.toWeighted)).numComponents := by
    let p := edgePartition (es.map IndexedEdge.toWeighted)
    let f : Fin res_o.cid → Finset (Fin n) :=
      fun c => p.classOf (Classical.choose (hsurj_o c.val c.isLt))
    change res_o.cid = p.components.card
    rw [← Fintype.card_fin res_o.cid]
    refine Finset.card_bij (fun c _ => f c) (fun c _ => p.classOf_mem_components _)
      (fun c₁ _ c₂ _ hfeq => ?_) (fun K hK => ?_)
    · have hmem : Classical.choose (hsurj_o c₁.val c₁.isLt) ∈ f c₂ := hfeq ▸ p.self_mem_classOf _
      have heq := (hconn_o _ _).mpr (DisjointSet.Partition.mem_classOf.mp hmem)
      rw [Classical.choose_spec (hsurj_o c₁.val c₁.isLt),
        Classical.choose_spec (hsurj_o c₂.val c₂.isLt)] at heq
      exact Fin.ext heq.symm
    · obtain ⟨r, _, rfl⟩ := DisjointSet.Partition.mem_components.mp hK
      exact ⟨⟨s'.mem (compBase + r.val), hvis_o r⟩, Finset.mem_univ _,
        DisjointSet.Partition.classOf_eq_iff.mpr ((hconn_o _ r).mp
          (Classical.choose_spec (hsurj_o _ (hvis_o r))))⟩
  dsimp only [s₁, s₃, compBase, queueBase, csrOff] at hft_fill hft_out hfr_fill
  have hfit_c1 : Fits w (s_csr.frontier + n) := hcfr.symm ▸ (by fits)
  have hfit_c2 : Fits w (s₂.frontier + n) := hfr_fill.symm ▸ (by fits)
  rw [← hfr_fill] at hft_out
  rw [← hcfr] at hft_fill hft_out
  clear hft_out_raw
  apply Memory.FramedTriple.drop_fresh
  unfold connectedComponentsProg
  framed_walk [hcsr_off, hcsr_adj, hfit_c1, hfit_c2]
  exact ⟨hcfr, hcid_o, by wram_omega [hfr_o], hwf_o,
    hcfr.symm ▸ hvis_o, fun c => hcfr.symm ▸ hsurj_o c.val c.isLt,
    fun x y => hcfr.symm ▸ hconn_o x y, hnum_comps⟩

/-- Uniform `Realizes .exact` certificate for `connectedComponentsProg` with `work = 0`. -/
theorem realizes_connectedComponentsProg :
    Realizes .exact connectedComponentsProg WordEncoding.encode WordEncoding.encode
      (fun w g s => Fits w 16 ∧ g.edgeBase + 4 * g.numEdges ≤ s.frontier ∧
        Fits w (s.frontier + (4 * g.numVertices + 4 * g.numEdges + 1)) ∧
        ∀ j < g.numEdges,
          s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
          s.mem (g.edgeBase + 4 * j + 1) < g.numVertices)
      (fun _ _ => 0) := by
  have hraw : Realizes .exact connectedComponentsProg WordEncoding.encode WordEncoding.encode
      (fun w g s =>
        let csrOff := s.frontier; let csrAdj := csrOff + (g.numVertices + 1)
        let compBase := csrOff + (2 * g.numVertices + 4 * g.numEdges + 1)
        let queueBase := compBase + g.numVertices
        let csrRes := (Memory.spec 0).clientResult s (buildUndirCSR g)
        let s_csr := (Memory.spec 0).clientState s (buildUndirCSR g)
        let s₁ : Memory.State := ⟨s_csr.mem, compBase + g.numVertices⟩
        let s₂ :=
          (Memory.spec 0).clientState s₁ (fillConstProg compBase g.numVertices g.numVertices)
        let s₃ : Memory.State := ⟨s₂.mem, queueBase + g.numVertices⟩
        Fits w 16 ∧ g.edgeBase + 4 * g.numEdges ≤ s.frontier ∧
        Fits w (s.frontier + (4 * g.numVertices + 4 * g.numEdges + 1)) ∧
        (∀ j < g.numEdges, s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
          s.mem (g.edgeBase + 4 * j + 1) < g.numVertices) ∧
        csrRes = ⟨csrOff, csrAdj⟩ ∧ s_csr.frontier = compBase ∧
        s₂.frontier = compBase + g.numVertices ∧
        iterationSafe ccOuterStep ccOuterStepSafe w
          ⟨csrOff, csrAdj, compBase, queueBase, g.numVertices⟩ g.numVertices ⟨0, 0⟩ s₃)
      (fun _ _ => 0) := by
    unfold connectedComponentsProg
    realize [realizes_buildUndirCSR, realizes_allocBlockDirty, realizes_fillConstProg,
      realizes_ccOuterStep]
    all_goals
      rcases h with ⟨h16, hlt, hfit, hedges, hcsr_r, hcsr_f, hfc_f, hsafe⟩
      first
      | fits | exact hlt | exact hedges
      | (rw [Memory.clientResult_allocBlockDirty, Memory.clientState_allocBlockDirty]; done)
      | (rw [hcsr_r, Memory.clientResult_allocBlockDirty, Memory.clientState_allocBlockDirty,
          hcsr_f, Memory.clientResult_allocBlockDirty, Memory.clientState_allocBlockDirty, hfc_f]
         exact iterationSafe_imp hsafe (fun _ => rfl) (fun _ _ hs => hs))
  refine hraw.consequence (fun w g s _ hmem ⟨h16, hin_lt, hfit, hedges⟩ => ?_) (fun _ _ => le_rfl)
  obtain ⟨es, hlen, hin⟩ := exists_indexedEdges_of_mem_lt hedges
  have hw := (connectedComponentsProg_word_spec h16 hmem hin (hlen ▸ hin_lt) (hlen ▸ hfit)).1
  exact ⟨h16, hin_lt, hfit, hedges, by simpa [hlen] using hw⟩

/-- Framed specification for `connectedComponentsProg`: labels every vertex `u : Fin n` with its
component ID in `[0, res.numComps)` matching `(edgePartition (es.map IndexedEdge.toWeighted))`,
with `res.numComps = (edgePartition (es.map IndexedEdge.toWeighted)).numComponents`, leaving all
cells below `s.frontier` untouched, in at most `24 * es.length + 13 * n + 8` memory ops. -/
theorem connectedComponentsProg_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (4 * n + 4 * es.length + 1))) :
    Memory.FramedTriple w s (connectedComponentsProg ⟨n, es.length, edgeBase⟩)
      (24 * es.length + 13 * n + 8) ∅ fun res s' =>
        res.compBase = s.frontier + (2 * n + 4 * es.length + 1) ∧
        res.numComps ≤ n ∧
        s'.frontier = s.frontier + (4 * n + 4 * es.length + 1) ∧
        Memory.WellFormed w s' ∧
        (∀ u : Fin n, s'.mem (res.compBase + u.val) < res.numComps) ∧
        (∀ c : Fin res.numComps, ∃ u : Fin n, s'.mem (res.compBase + u.val) = c.val) ∧
        (∀ x y : Fin n, s'.mem (res.compBase + x.val) = s'.mem (res.compBase + y.val) ↔
          (edgePartition (es.map IndexedEdge.toWeighted)).rel x y = true) ∧
        res.numComps = (edgePartition (es.map IndexedEdge.toWeighted)).numComponents :=
  (connectedComponentsProg_word_spec h16 hwf hin hin_lt hfit).2

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
