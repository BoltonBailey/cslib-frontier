/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.DjpWitness
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.DjpDispatch
import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.ExtractMin
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.LinarithCast

/-!
# Dynamic Soft-Heap DJP Round Initialization, Step, and Loop Specifications

Verifies round initialization (`partRoundInit_spec`), single dynamic-DJP extraction/dispatch step
(`partDjpStep_spec`), and the bounded while-loop specification (`partDjpLoop_spec`) for the
`ε = 1 / 16` (`partRankThreshold = 8`) partition subroutine of [PettieRamachandran2002],
Section 3.2.

All loop inductions reuse `LoopFrame.boundedWhile_rat_witness_spec`, Soft-Heap extraction reuses
`SoftHeap.{shExtractMin_spec, SHInv}`, and popped-edge dispatch reuses `Partition.DjpDispatch`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partDjpStep_spec`: single-step preservation,
  `djpRank` decrease, and amortized potential inequality.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partRoundInit_spec`: round initialization and
  root expansion specification with amortized cost bound `+15`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partDjpLoop_spec`: full while-loop specification
  producing a terminal `DjpWitness` within initial `djpPot W₀`.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

/-! ## Public Step, Round-Initialization, and DJP-Loop Specifications -/

/-- Specification of `partDjpStep`: executes one dynamic Soft-Heap DJP step, decreasing `djpRank`
and satisfying `(memoryCost prog s : ℚ) + djpPot W' ≤ djpPot W`. -/
theorem partDjpStep_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (cid ic0 nc0 tLen0 : ℕ) (u : Fin n)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hdead₀ : ∀ x < n, s₀.mem (L.bufBase + x) = dead0 x)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hincur₀_ne : ∀ x < n, inCur0 x ≠ cid) (hcid_fit : Fits w cid)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (a : PartDjpState) (s : Memory.State)
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hcont : a.cont ≠ 0) :
    let env := L.toEnv; let prog := partDjpStep (⟨env, cid⟩, a)
    let a' := (Memory.spec 0).clientResult s prog; let s' := (Memory.spec 0).clientState s prog
    partDjpStepSafe w (⟨env, cid⟩, a) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier ∧ (∀ x, ¬(InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length)
      ⟨L.itemBase, L.nodeBase, 0, ic0, nc0, partRankThreshold⟩ x ∨
      (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n) ∨
      (L.bufBase + 10 * n ≤ x ∧ x < L.bufBase + 14 * n)) → s'.mem x = s.mem x) ∧
    ∃ W' : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a' s',
      (memoryCost prog s : ℚ) + djpPot W' ≤ djpPot W ∧ djpRank W' < djpRank W := by
  let m := L.es.length
  have hfuel_fit : Fits w (500 * (2 * m + 1)) := L.hfit_fuel
  have hbuf_lt : L.bufBase < s.frontier :=
    W.hfr.symm ▸ Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.mul_pos (by decide) L.hn_pos) _)
  rcases shExtractMin_spec W.hsh (W.hrt.symm ▸ le_rfl) hfuel_fit with
    ⟨hv_ext, hsafe_ext, h_ib, h_nb, h_ic, _, h_rt, hs1_fr, hs1_mod, hempty, hnonempty⟩
  set ext := (Memory.spec 0).clientResult s (shExtractMin (a.sh, 500 * (2 * m + 1)))
  set s₁ := (Memory.spec 0).clientState s (shExtractMin (a.sh, 500 * (2 * m + 1)))
  have hext_ft := FramedTriple.univ_of_realization hv_ext le_rfl (rfl : _ = ext) (rfl : _ = s₁)
  by_cases hf0 : ext.found = 0
  · have hroots_nil : W.roots = [] :=
      by_contra fun hne => Nat.one_ne_zero ((hnonempty hne).1.symm.trans hf0)
    rcases hempty hroots_nil with ⟨_, _, _, hext_h, hs1_eq, hcost_ext⟩
    have hhit0 : a.hitPrev = 0 := by_contra fun hne => hcont (W.hhit_prev hne).2.1
    have hft : FramedTriple w s (partDjpStep (⟨L.toEnv, cid⟩, a))
        (memoryCost (shExtractMin (a.sh, 500 * (2 * m + 1))) s + 1) Set.univ
        fun r t => r = ⟨0, 0, a.size, a.tLen, a.sh⟩ ∧ t = s := by
      rw [partDjpStep_def]
      dsimp only [PartLayout.toEnv]
      framed_triple [ite_eq_left hf0, hext_h, hs1_eq]
    obtain ⟨hvh, hcost, -, hres, hst⟩ := framedTriple_iff_realization.mp hft
    let W' : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
        ⟨0, 0, a.size, a.tLen, a.sh⟩ s :=
      { W with
        hstop_dead := fun x hx hdx => absurd (W.hno_hit hhit0 x hx) hdx,
        hhit_prev := fun hne => absurd rfl hne, hno_hit := fun _ => W.hno_hit hhit0,
        hcont_cov := fun h0 => absurd rfl h0,
        hempty_stop := fun _ _ _ eIdx he_st hcross => (by
          rcases W.hcont_cov hcont eIdx he_st hcross with ⟨p, hp, _⟩
          rw [hroots_nil] at hp
          cases hp),
        hcont_size := fun h0 => absurd rfl h0 }
    refine ⟨(partDjpStepSafe_def w _ s).mpr ⟨L.h16, hfuel_fit, hbuf_lt, hsafe_ext, absurd hf0⟩,
      hvh, hst.symm ▸ rfl, fun _ _ => hst.symm ▸ rfl, ?_⟩
    rw [hres, hst]
    refine ⟨W', ?_, by simp [djpRank, hcont]⟩
    rw [hcost_ext] at hcost
    simp only [djpPot, hcont, ↓reduceIte]
    cast_linarith
  · have hroots_ne : W.roots ≠ [] := fun hnil => hf0 (hempty hnil).1
    rcases hnonempty hroots_ne with ⟨_, it₀, roots₁, hit0_mem, hit0_val, _, hit0_min, hsh1,
      hperm1, hent1, hphi_ext⟩
    rcases partDjpPopped_spec W hcsr₀ hin₀ hdead₀ hedge₀ hincur₀_ne hcid_fit hsimp hcont ext.handle
        it₀ ext.key roots₁ s₁ ⟨h_ib, h_nb, h_rt.trans W.hrt, h_ic⟩ hs1_fr hs1_mod hit0_mem
        hit0_min hsh1 hperm1 hent1 with
      ⟨hdisp_safe, hdisp_vh, hdisp_fr, hdisp_mod, W', hpot', hrank'⟩
    let progDisp := partDjpDispatch ⟨L.toEnv, cid, ext.handle, it₀.val, a.hitPrev, a.size, a.tLen⟩
    have hdisp_ft := FramedTriple.univ_of_realization hdisp_vh le_rfl rfl rfl
    have hft : FramedTriple w s (partDjpStep (⟨L.toEnv, cid⟩, a))
        (memoryCost (shExtractMin (a.sh, 500 * (2 * m + 1))) s + memoryCost progDisp s₁ + 1)
        Set.univ fun r t => r = (Memory.spec 0).clientResult s₁ progDisp ∧
          t = (Memory.spec 0).clientState s₁ progDisp := by
      rw [partDjpStep_def]
      dsimp only [progDisp, PartLayout.toEnv] at hdisp_ft ⊢
      framed_triple [ite_eq_right hf0, ← hit0_val]
    obtain ⟨hvh, hcost, -, hres, hst⟩ := framedTriple_iff_realization.mp hft
    refine ⟨(partDjpStepSafe_def w _ s).mpr ⟨L.h16, hfuel_fit, hbuf_lt, hsafe_ext,
        fun _ => hit0_val ▸ hdisp_safe⟩, hvh, hst.symm ▸ hdisp_fr,
      fun x hx => hst.symm ▸ (hdisp_mod x hx).trans
        (by_contra fun hne => hx (.inl ((L.inSHPool_emptySH W.hib W.hnb).mp (hs1_mod x hne)))), ?_⟩
    rw [hres, hst]
    rw [W.hrt] at hphi_ext
    exact ⟨W', by cast_linarith, hrank'⟩

/-- Specification of `partRoundInit`: initializes `D₀ = {u}`, expands `u` when `1 < maxsize`,
and builds the initial `DjpWitness` within amortized cost `+15` over `2450 * remDeg`. -/
theorem partRoundInit_spec {w n : ℕ} (L : PartLayout w n)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (cid ic0 nc0 tLen0 : ℕ) (u : Fin n)
    (h₀ : SHHandle) (s₀ : Memory.State)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hib₀ : h₀.itemBase = L.itemBase) (hnb₀ : h₀.nodeBase = L.nodeBase)
    (hrt₀ : h₀.rankThreshold = partRankThreshold) (hic₀_eq : h₀.itemCount = ic0)
    (hsh₀ : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h₀ [] (fun _ => 0) s₀)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hincur₀ : ∀ x < n, s₀.mem (L.bufBase + n + x) = inCur0 x)
    (hincur₀_ne : ∀ x < n, inCur0 x ≠ cid) (hcid_fit : Fits w cid) (hu_alive : dead0 u.val = 0)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (htLen_dead : tLen0 ≤ (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card)
    (hcap_rem₀ : ic0 + remDeg n L.offBase s₀.mem
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)) ≤ 2 * L.es.length) :
    let d : PartExpandVertexArgs := ⟨L.toEnv, cid, u.val, h₀⟩
    let prog := partRoundInit d; let h' := (Memory.spec 0).clientResult s₀ prog
    let s' := (Memory.spec 0).clientState s₀ prog; let cont0 := if L.maxsize ≤ 1 then 0 else 1
    partRoundInitSafe w d s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    s'.frontier = s₀.frontier ∧ (∀ x, ¬(InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length)
      ⟨L.itemBase, L.nodeBase, 0, ic0, nc0, partRankThreshold⟩ x ∨
      (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n)) → s'.mem x = s₀.mem x) ∧
    ∃ W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
        ⟨cont0, 0, 1, tLen0, h'⟩ s',
      (memoryCost prog s₀ : ℚ) + djpPot W ≤
        2450 * (remDeg n L.offBase s₀.mem
          (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)) : ℚ) +
        275 * (2 * L.es.length - ic0 : ℕ) + 15 := by
  let d : PartExpandVertexArgs := ⟨L.toEnv, cid, u.val, h₀⟩
  let s₁ : Memory.State := ⟨write3Mem L.bufBase n 0 cid u.val s₀.mem, s₀.frontier⟩
  have hn_pos := L.hn_pos
  obtain ⟨hs1_sh, hin₁, hcsr₁, hs1_hedge, hs1_mod, hrem_ins, -, hs1_in, hs1_out, hs1_def⟩ :=
    write3Mem_init_singleton L dead0 inCur0 edgeState0 cid ic0 nc0 u h₀ s₀ hib₀ hnb₀ hsh₀ hcsr₀
      hin₀ hincur₀ hcid_fit hu_alive hedge₀
  change remDeg n L.offBase s₁.mem (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ {u}) +
    (s₁.mem (L.offBase + u.val + 1) - s₁.mem (L.offBase + u.val)) = _ at hrem_ins
  have hfit_e := L.hfit_end
  have hsafe : (¬L.maxsize ≤ 1 → partExpandVertexSafe w d s₁) → partRoundInitSafe w d s₀ :=
    fun h => by
      rw [partRoundInitSafe_def]
      dsimp only [d, PartLayout.toEnv]
      exact ⟨L.h16, by omega, by omega, by omega, h⟩
  by_cases hmax1 : L.maxsize ≤ 1
  · have hft : FramedTriple w s₀ (partRoundInit d) 3 Set.univ fun r t => r = h₀ ∧ t = s₁ := by
      rw [partRoundInit_def]
      dsimp only [d, PartLayout.toEnv]
      framed_walk [hmax1]
      exact ⟨rfl, hs1_def⟩
    obtain ⟨hvh, hcost, -, hres, hst⟩ := framedTriple_iff_realization.mp hft
    obtain ⟨W, hW_r, hW_tv⟩ := DjpWitness.of_singleton L s₀ dead0 inCur0 edgeState0 cid ic0 nc0
      tLen0 u hu_alive htLen_dead 0 h₀ [] (fun _ => 0) s₁ hfr₀
      (fun _ hx => .inr (hs1_mod _ hx)) ⟨hib₀, hnb₀, hrt₀, hic₀_eq ▸ le_rfl⟩ hs1_sh
      hs1_in hs1_out (by omega) (by simp [forestItems, forestEntries])
      (fun _ hp => by simp [forestEntries] at hp)
      (fun h => absurd rfl h) (fun _ hlt => absurd hlt (not_lt_of_ge hmax1))
      (fun h => absurd rfl h)
    refine ⟨hsafe (absurd hmax1), hvh, hst.symm ▸ rfl,
      fun x hx => hst.symm ▸ by_contra fun hne => hx (.inr (hs1_mod x hne)), ?_⟩
    rw [ite_eq_left hmax1, hres, hst]
    refine ⟨W, ?_⟩
    simp only [djpPot, hW_tv, hW_r, hic₀_eq, totalPhi_nil, forestItems, forestEntries,
      List.flatMap_nil, List.map_nil, List.length_nil, ↓reduceIte]
    cast_linarith [Nat.le.intro hrem_ins]
  · set h' := (Memory.spec 0).clientResult s₁ (partExpandVertex ⟨L.toEnv, cid, u.val, h₀⟩)
    set s' := (Memory.spec 0).clientState s₁ (partExpandVertex ⟨L.toEnv, cid, u.val, h₀⟩)
    obtain ⟨hexp_safe, hexp_vh, hexp_fr, _, hexp_mod, hexp_ib, hexp_nb, hexp_rt, hexp_ic1,
      hexp_ic2, roots', created', hexp_sh, hexp_cost, hexp_len, hexp_nd, _, hexp_ent, hexp_cov⟩ :=
      partExpandVertex_spec L cid ic0 nc0 u h₀ [] (fun _ => 0) s₁ edgeState0 hfr₀ hib₀ hnb₀ hrt₀
        hs1_sh hcsr₁ hin₁ hs1_hedge hsimp (by simp [forestItems, forestEntries])
        (fun _ h => by simp [forestEntries] at h) (by omega)
    rw [hic₀_eq] at hexp_ic1 hexp_ic2 hexp_len
    have hagree_exp := L.agree_outside_inSHPool hib₀ hnb₀ hexp_mod
    have hmod_all : ∀ x, s'.mem x ≠ s₀.mem x →
        InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length) (L.emptySH ic0 nc0) x ∨
        (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n) := fun x hx =>
      if h : s'.mem x = s₁.mem x then .inr (hs1_mod x (h ▸ hx))
      else .inl ((L.inSHPool_emptySH hib₀ hnb₀).mp (hexp_mod x h))
    have hrem_exp := remDeg_eq_of_agree_below L hagree_exp.1
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ {u})
    have ⟨hin_in', hin_out'⟩ := djp_inCur_transport hn_pos
      (fun x hx _ => hagree_exp.2 x hx) hs1_in hs1_out
    obtain ⟨W, hW_r, hW_tv⟩ := DjpWitness.of_singleton L s₀ dead0 inCur0 edgeState0 cid ic0 nc0
      tLen0 u hu_alive htLen_dead 1 h' roots' created' s' (hexp_fr.trans hfr₀)
      hmod_all ⟨hexp_ib.trans hib₀, hexp_nb.trans hnb₀, hexp_rt, hexp_ic1⟩ hexp_sh
      hin_in' hin_out'
      (by
        rw [hrem_exp]
        dsimp only [h']
        omega)
      hexp_nd
      (fun p hp => (hexp_ent p hp).elim (fun ⟨_, hc₀, _⟩ => by simp [forestEntries] at hc₀)
        fun ⟨e', h1, h2, h3, h4, h5⟩ => ⟨e', h1, h2, h3, h4, h5.imp
          (fun ⟨hu, _⟩ => hu ▸ Finset.mem_singleton_self _)
          (fun ⟨hv, _⟩ => hv ▸ Finset.mem_singleton_self _)⟩)
      (fun _ e' he' hcross =>
        have ⟨p, hp, hp1, _⟩ := hexp_cov e' he' (edge_cross_insert_imp
          (inCur := fun x => s₁.mem (L.bufBase + n + x)) (fun x hx => hs1_out x hx) hincur₀_ne
          (Finset.notMem_empty _) (Finset.notMem_empty _) (by simpa using hcross))
        ⟨p, hp, hp1⟩)
      (fun h0 => absurd h0 Nat.one_ne_zero) (fun _ => by omega)
    have hexp_ft : FramedTriple w
        ⟨Function.update (Function.update (Function.update s₀.mem (L.bufBase + 3 * n) u.val)
          (L.bufBase + n + u.val) cid) (L.bufBase + 2 * n + u.val) 0, s₀.frontier⟩
        (partExpandVertex d) (memoryCost (partExpandVertex d) s₁) Set.univ
        fun r' t' => r' = h' ∧ t' = s' :=
      hs1_def.symm ▸ FramedTriple.univ_of_realization (w := w) hexp_vh le_rfl rfl rfl
    have hft : FramedTriple w s₀ (partRoundInit d) (memoryCost (partExpandVertex d) s₁ + 3)
        Set.univ fun r t => r = h' ∧ t = s' := by
      rw [partRoundInit_def]
      dsimp only [d, PartLayout.toEnv] at hexp_ft ⊢
      framed_triple [hmax1]
    obtain ⟨hvh, hcost, -, hres, hst⟩ := framedTriple_iff_realization.mp hft
    refine ⟨hsafe fun _ => hexp_safe, hvh, hst.symm ▸ hexp_fr,
      fun x hx => hst.symm ▸ by_contra fun hne => hx (hmod_all x hne), ?_⟩
    rw [ite_eq_right hmax1, hres, hst]
    refine ⟨W, ?_⟩
    have hhead : 2 * L.es.length - h'.itemCount + (forestItems roots').length =
        2 * L.es.length - ic0 := by
      have := hexp_sh.ic_max
      dsimp only [h'] at *
      rw [show (forestItems []).length = 0 from rfl, Nat.zero_add] at hexp_len
      omega
    rw [← hrem_exp] at hrem_ins
    simp only [djpPot, hW_r, hW_tv, totalPhi_nil, Nat.one_ne_zero, ↓reduceIte] at hexp_cost ⊢
    cast_linarith

/-- Full specification of `partDjpLoop`: terminates with `cont = 0`, produces a final
`DjpWitness`, frames `[inCur, compVerts)` / Soft-Heap slice / round DJP tree slice, and obeys
`(memoryCost prog s₁ : ℚ) + djpPot W' ≤ djpPot W₀`. -/
theorem partDjpLoop_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (cid ic0 nc0 tLen0 : ℕ) (u : Fin n)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hdead₀ : ∀ x < n, s₀.mem (L.bufBase + x) = dead0 x)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hincur₀_ne : ∀ x < n, inCur0 x ≠ cid) (hcid_fit : Fits w cid)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (h₀ : SHHandle) (s₁ : Memory.State)
    (W₀ : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ⟨if L.maxsize ≤ 1 then 0 else 1, 0, 1, tLen0, h₀⟩ s₁) :
    let d : PartDjpLoopArgs := ⟨L.toEnv, cid, tLen0, h₀⟩; let prog := partDjpLoop d
    let a' := (Memory.spec 0).clientResult s₁ prog; let s' := (Memory.spec 0).clientState s₁ prog
    partDjpLoopSafe w d s₁ ∧
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
    a'.cont = 0 ∧ s'.frontier = s₁.frontier ∧ (∀ x, ¬(InSHPool ic0 nc0 (2 * L.es.length)
      (4 * L.es.length) ⟨L.itemBase, L.nodeBase, 0, ic0, nc0, partRankThreshold⟩ x ∨
      (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n) ∨
      (L.bufBase + 10 * n ≤ x ∧ x < L.bufBase + 14 * n)) → s'.mem x = s₁.mem x) ∧
    ∃ W' : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a' s',
      (memoryCost prog s₁ : ℚ) + djpPot W' ≤ djpPot W₀ := by
  let m := L.es.length
  let d : PartDjpLoopArgs := ⟨L.toEnv, cid, tLen0, h₀⟩
  generalize hc0 : (if L.maxsize ≤ 1 then 0 else 1) = c0 at W₀
  by_cases hmax1 : L.maxsize ≤ 1
  · obtain rfl : c0 = 0 := hc0.symm.trans (ite_eq_left hmax1)
    have hprog : partDjpLoop d = pure ⟨0, 0, 1, tLen0, h₀⟩ := by
      simp [d, partDjpLoop_def, PartLayout.toEnv, hmax1]
    dsimp only
    rw [show partDjpLoop ⟨L.toEnv, cid, tLen0, h₀⟩ = pure ⟨0, 0, 1, tLen0, h₀⟩ from hprog]
    refine ⟨(partDjpLoopSafe_def w d s₁).mpr ⟨L.h16, fun hneg => absurd hmax1 hneg⟩,
      validHistory_pure w _ _, rfl, rfl, fun _ _ => rfl, W₀, ?_⟩
    rw [memoryCost_pure, Nat.cast_zero, zero_add]
    exact le_rfl
  · obtain rfl : c0 = 1 := hc0.symm.trans (ite_eq_right hmax1)
    let S : Set ℕ := {x |
      InSHPool ic0 nc0 (2 * m) (4 * m) (L.emptySH ic0 nc0) x ∨
      (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n) ∨
      (L.bufBase + 10 * n ≤ x ∧ x < L.bufBase + 14 * n)}
    let WType := Σ p : PartDjpState × Memory.State,
      DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u p.1 p.2
    let I (wt : WType) (a : PartDjpState) (s : Memory.State) : Prop := wt.1.1 = a ∧ wt.1.2 = s
    have hrank0 : djpRank (⟨⟨⟨1, 0, 1, tLen0, h₀⟩, s₁⟩, W₀⟩ : WType).2 ≤ 2 * m + 1 := by
      have hlen := shInv_forestItems_length_le W₀.hsh
      have hle := W₀.hic_le
      simp only [djpRank, Nat.one_ne_zero, ↓reduceIte] at hlen hle ⊢
      omega
    have hbw := boundedWhile_rat_witness_spec (fun _ (s : PartDjpState) => s.cont ≠ 0)
      partDjpStep partDjpStepSafe w ⟨L.toEnv, cid⟩ (0 : ℚ) (le_refl 0)
      I (fun wt => djpRank wt.2) (fun wt => djpPot wt.2) S
      (fun ⟨⟨_, _⟩, _⟩ _ _ ⟨rfl, rfl⟩ hr hne => by simp [djpRank, hne] at hr)
      (fun ⟨⟨a', s'⟩, W⟩ _ _ ⟨rfl, rfl⟩ hne => by
        obtain ⟨hsafe_s, hv_s, hfr_s, hmod_s, W', hpot_s, hrank_s⟩ :=
          partDjpStep_spec L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
            hcsr₀ hin₀ hdead₀ hedge₀ hincur₀_ne hcid_fit hsimp a' s' W hne
        exact ⟨hsafe_s, hv_s, ⟨⟨_, _⟩, W'⟩, ⟨rfl, rfl⟩,
          le_trans hpot_s (le_of_eq (add_zero _).symm),
          ⟨le_of_eq hfr_s.symm, fun x _ hx => hmod_s x hx⟩, hrank_s⟩)
      (2 * m + 1) ⟨⟨⟨1, 0, 1, tLen0, h₀⟩, s₁⟩, W₀⟩ ⟨1, 0, 1, tLen0, h₀⟩ s₁ ⟨rfl, rfl⟩ hrank0
    have hprog : partDjpLoop d =
        boundedWhile (fun _ (s : PartDjpState) => s.cont ≠ 0)
          partDjpStep ⟨L.toEnv, cid⟩ (2 * m + 1) ⟨1, 0, 1, tLen0, h₀⟩ := by
      simp [d, m, partDjpLoop_def, PartLayout.toEnv, hmax1]
    rw [← hprog] at hbw
    rcases hbw with ⟨hsafe_bw, hv_bw, hstop_bw, hmod_bw, ⟨⟨a', s'⟩, W'⟩, ⟨rfl, rfl⟩, hpot_bw⟩
    have hfr_eq : ((Memory.spec 0).clientState s₁ (partDjpLoop d)).frontier = s₁.frontier :=
      W'.hfr.trans W₀.hfr.symm
    exact ⟨(partDjpLoopSafe_def w d s₁).mpr ⟨L.h16, fun _ => hsafe_bw⟩, hv_bw,
      not_not.mp hstop_bw, hfr_eq, fun x hxS => mem_eq_of_modifies_frontier hv_bw hmod_bw hfr_eq
        x hxS, W', by simpa only [zero_mul, add_zero] using hpot_bw⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
