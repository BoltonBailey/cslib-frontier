/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.SlotOps.Internal
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Internal Neighbor-Link Helpers for `compGmPopSlabGenProg`

Internal subroutines, cost bounds, `CompGmFrame` effects, `RealizesBounded .exact`, and
`ValidProg w 0` certificates for neighbor-link updates (`compGmLinkMovedNeighborsGenProg`) during
slab-pool compaction, used privately by `Dispatch.SlotOps.GmPopSlab`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite

private def compGmReadMovedMetaProg :
    (CompParams × ℕ) × ℕ → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((cp, metaBase), p_last) => do
    let pl2 := p_last + p_last
    let ownB_last := cpGmSlabMetaBase cp + (pl2 + pl2)
    let b_last ← readCompGMGenProg ((cp, metaBase), ownB_last)
    let s_last ← readCompGMGenProg ((cp, metaBase), ownB_last + 1)
    let bel_last ← readCompGMGenProg ((cp, metaBase), ownB_last + 2)
    let abv_last ← readCompGMGenProg ((cp, metaBase), ownB_last + 3)
    pure ((b_last, s_last), (bel_last, abv_last))

/-- The four metadata words of full slab `p` lie in `globalMetaLen N`, and the first one is at
`gmSlabMetaBase N + 4 * p`. -/
private theorem gmSlabIdx_facts {N p : ℕ} (hb_pos : 0 < bucketBits N) (hp : p < maxFullSlabs N) :
    gmSlabOwnerBIdx N p < globalMetaLen N ∧ gmSlabOwnerBIdx N p + 1 < globalMetaLen N ∧
      gmSlabOwnerBIdx N p + 2 < globalMetaLen N ∧ gmSlabOwnerBIdx N p + 3 < globalMetaLen N ∧
      gmSlabMetaBase N + (p + p + (p + p)) = gmSlabOwnerBIdx N p :=
  ⟨gmSlabOwnerBIdx_lt hb_pos hp, gmSlabOwnerSIdx_lt hb_pos hp, gmSlabBelowIdx_lt hb_pos hp,
    gmSlabAboveIdx_lt hb_pos hp, by wram_omega⟩

private theorem clientState_compGmReadMovedMetaProg (d : (CompParams × ℕ) × ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (compGmReadMovedMetaProg d) = s := by
  simp [compGmReadMovedMetaProg, client_simps]

private theorem clientResult_compGmReadMovedMetaProg {U V w N metaBase p_last : ℕ}
    (hb_pos : 0 < bucketBits N) (hp_last_cap : p_last < maxFullSlabs N) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (compGmReadMovedMetaProg ((mkCompParams U V w N, metaBase), p_last)) =
      ((compGmAt metaBase U w N s.mem (gmSlabOwnerBIdx N p_last),
        compGmAt metaBase U w N s.mem (gmSlabOwnerSIdx N p_last)),
       (compGmAt metaBase U w N s.mem (gmSlabBelowIdx N p_last),
        compGmAt metaBase U w N s.mem (gmSlabAboveIdx N p_last))) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := gmSlabIdx_facts hb_pos hp_last_cap
  simp only [compGmReadMovedMetaProg, cpGmSlabMetaBase_mk, h4, client_simps,
    clientState_readCompGMGenProg, clientResult_readCompGMGenProg h0,
    clientResult_readCompGMGenProg h1, clientResult_readCompGMGenProg h2,
    clientResult_readCompGMGenProg h3]
  rfl

private def compGmUpdateNeighborLinksProg :
    ((CompParams × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog Unit
  | (((cp, metaBase), p_del), ((b_last, s_last), (bel_last, abv_last))) => do
    let q_idx := 4 + (b_last + b_last + b_last)
    let q_last ← readCompGMGenProg ((cp, metaBase), q_idx)
    (if 0 < s_last then
      let bl2 := bel_last + bel_last
      let bel_abv_idx := cpGmSlabMetaBase cp + (bl2 + bl2) + 3
      writeCompGMGenProg (((cp, metaBase), bel_abv_idx), p_del)
    else
      pure ()) >>= fun _ =>
      if s_last + 1 < q_last then
        let al2 := abv_last + abv_last
        let abv_bel_idx := cpGmSlabMetaBase cp + (al2 + al2) + 2
        writeCompGMGenProg (((cp, metaBase), abv_bel_idx), p_del)
      else
        pure ()

private def compGmCopyMovedMetaProg :
    ((CompParams × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog Unit
  | (((cp, metaBase), p_del), ((b_last, s_last), (bel_last, abv_last))) => do
    let pd2 := p_del + p_del
    let ownB_del := cpGmSlabMetaBase cp + (pd2 + pd2)
    writeCompGMGenProg (((cp, metaBase), ownB_del), b_last)
    writeCompGMGenProg (((cp, metaBase), ownB_del + 1), s_last)
    writeCompGMGenProg (((cp, metaBase), ownB_del + 2), bel_last)
    writeCompGMGenProg (((cp, metaBase), ownB_del + 3), abv_last)

private theorem frontier_compGmUpdateNeighborLinks (U V w N metaBase p_del : ℕ)
    (info : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s
      (compGmUpdateNeighborLinksProg (((mkCompParams U V w N, metaBase), p_del), info))).frontier =
      s.frontier := by
  simp [compGmUpdateNeighborLinksProg, client_simps, clientState_readCompGMGenProg,
    clientState_writeCompGMGenProg]

/-- Update neighbor links and metadata when relocating slab `p_last` into `p_del`. -/
def compGmLinkMovedNeighborsGenProg : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), p_del), p_last) => do
    let info ← compGmReadMovedMetaProg ((cp, metaBase), p_last)
    compGmUpdateNeighborLinksProg ((((cp, metaBase), p_del), info))
    compGmCopyMovedMetaProg ((((cp, metaBase), p_del), info))

theorem memoryCost_compGmLinkMovedNeighborsGenProg_le
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (compGmLinkMovedNeighborsGenProg d) s ≤ 34 := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, p_del⟩, p_last⟩
  prog_cost [compGmLinkMovedNeighborsGenProg, compGmReadMovedMetaProg,
    compGmUpdateNeighborLinksProg, compGmCopyMovedMetaProg,
    memoryCost_readCompGMGenProg, memoryCost_writeCompGMGenProg]

theorem compGmLinkMovedNeighborsGenProg_effect
    {metaBase itemBase U V w N m_items p_del p_last : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase) (s : Memory.State)
    (hpre : PureMovedSlabInv N (compGmAt metaBase U w N s.mem) p_del p_last) :
    let gm := compGmAt metaBase U w N s.mem
    let s' := (Memory.spec 0).clientState s
      (compGmLinkMovedNeighborsGenProg (((mkCompParams U V w N, metaBase), p_del), p_last))
    CompGmFrame metaBase itemBase U V w N m_items s s' ∧
    compGmAt metaBase U w N s'.mem = gmLinkMovedNeighbors N gm p_del p_last := by
  rcases hpre with ⟨hp_del_cap, hp_last_cap, hb_last, _, hbel_cap, habv_cap, hb_pos⟩
  obtain ⟨hdel0, hdel1, hdel2, hdel3, _⟩ := gmSlabIdx_facts hb_pos hp_del_cap
  have h4 (p : ℕ) : gmSlabMetaBase N + (p + p + (p + p)) = gmSlabOwnerBIdx N p := by wram_omega
  have hq_eq (b : ℕ) : 4 + (b + b + b) = gmQIdx b := by wram_omega
  have hq_lt := gmQIdx_lt hb_pos hb_last
  have hp_del_val := lt_two_pow_globalPtrBits_of_le_n_max (hp_del_cap.le.trans (maxFullSlabs_le N))
  simp only [compGmLinkMovedNeighborsGenProg, StateTransitionSpec.clientState_bind,
    clientState_compGmReadMovedMetaProg, clientResult_compGmReadMovedMetaProg hb_pos hp_last_cap,
    compGmUpdateNeighborLinksProg, compGmCopyMovedMetaProg, cpGmSlabMetaBase_mk, h4, hq_eq,
    clientState_readCompGMGenProg, clientResult_readCompGMGenProg hq_lt]
  let gm := compGmAt metaBase U w N s.mem
  let g := compGmAt_lt metaBase U w N s.mem
  let wr {i v} (hi : i < globalMetaLen N) (hv : v < 2 ^ globalPtrBits N) (st : Memory.State) :=
    compGmFrame_writeCompGMGenProg (V := V) (m_items := m_items) hw hitem hi hv st
  obtain ⟨hf1, hg1⟩ := compGmFrame_writeCompGM_ite (m_items := m_items)
    (idx := gmSlabOwnerBIdx N (gm (gmSlabBelowIdx N p_last)) + 3)
    (0 < gm (gmSlabOwnerSIdx N p_last)) hw hitem
    (fun hs => gmSlabAboveIdx_lt hb_pos (hbel_cap hs)) (fun _ => hp_del_val) s
  obtain ⟨hf2, hg2⟩ := compGmFrame_writeCompGM_ite (m_items := m_items)
    (idx := gmSlabOwnerBIdx N (gm (gmSlabAboveIdx N p_last)) + 2)
    (gm (gmSlabOwnerSIdx N p_last) + 1 < gm (gmQIdx (gm (gmSlabOwnerBIdx N p_last)))) hw hitem
    (fun hs => gmSlabBelowIdx_lt hb_pos (habv_cap hs)) (fun _ => hp_del_val) _
  obtain ⟨hf3, hg3⟩ := wr hdel0 (g (gmSlabOwnerBIdx N p_last)) _
  obtain ⟨hf4, hg4⟩ := wr hdel1 (g (gmSlabOwnerSIdx N p_last)) _
  obtain ⟨hf5, hg5⟩ := wr hdel2 (g (gmSlabBelowIdx N p_last)) _
  obtain ⟨hf6, hg6⟩ := wr hdel3 (g (gmSlabAboveIdx N p_last)) _
  refine ⟨hf1.trans (hf2.trans (hf3.trans (hf4.trans (hf5.trans hf6)))), ?_⟩
  rw [hg6, hg5, hg4, hg3, hg2, hg1]
  rfl

private def CompGmSlabPre (w : ℕ) (cp : CompParams) (metaBase p : ℕ) (s : Memory.State) : Prop :=
  ∃ U V N,
    0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
    cp = mkCompParams U V w N ∧ metaBase + offCompItems U w N ≤ s.frontier ∧
    0 < bucketBits N ∧ p < maxFullSlabs N

private theorem realizesBounded_compGmReadMovedMeta :
    RealizesBounded .exact compGmReadMovedMetaProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w ((cp, metaBase), p_last) s => CompGmSlabPre w cp metaBase p_last s)
      (fun _ _ => 0) := by
  realize [realizesBounded_readCompGMGen] cases ⟨⟨cp, metaBase⟩, p_last⟩
  all_goals
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hp_cap⟩ := h
    obtain ⟨h0, h1, h2, h3, h4⟩ := gmSlabIdx_facts hb_pos hp_cap
    simp only [cpGmSlabMetaBase_mk, h4, clientState_readCompGMGenProg] at *
  all_goals try exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by simp only [cpN_mk]; omega⟩
  all_goals exact fits_of_le_globalMetaLen_comp hb_pos hw hnU hU (by wram_omega)

private def CompGmUpdateNeighborLinksPre (w : ℕ) :
    ((CompParams × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.State → Prop
  | (((cp, metaBase), _p_del), ((b_last, s_last), (bel_last, abv_last))), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧ metaBase + offCompItems U w N ≤ s.frontier ∧
      0 < bucketBits N ∧ b_last < numBuckets N ∧ s_last + 1 ≤ N ∧
      (0 < s_last → bel_last < maxFullSlabs N) ∧
      (s_last + 1 < compGmAt metaBase U w N s.mem (gmQIdx b_last) → abv_last < maxFullSlabs N)

private theorem realizesBounded_compGmUpdateNeighborLinks :
    RealizesBounded .exact compGmUpdateNeighborLinksProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      CompGmUpdateNeighborLinksPre (fun _ _ => 0) := by
  realize [realizesBounded_readCompGMGen, realizesBounded_writeCompGMGen]
  all_goals
    rcases d with ⟨⟨⟨cp, metaBase⟩, p_del⟩, ⟨⟨b_last, s_last⟩, ⟨bel_last, abv_last⟩⟩⟩
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hb_last, hs_le,
      hbel_cap, habv_cap⟩ := h
    have hq_lt := gmQIdx_lt hb_pos hb_last
    have hq_eq : 4 + (b_last + b_last + b_last) = gmQIdx b_last := by wram_omega
    simp only [cpGmSlabMetaBase_mk, hq_eq, clientState_readCompGMGenProg] at *
    try rw [clientResult_readCompGMGenProg hq_lt] at *
    try have := gmSlabAboveIdx_lt hb_pos (hbel_cap (by with_reducible assumption))
    try have := gmSlabBelowIdx_lt hb_pos (habv_cap (by with_reducible assumption))
  all_goals try exact lt_of_le_of_lt (by omega) hU
  all_goals try (
    refine ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, ?_⟩, by simp only [cpN_mk]; wram_omega⟩
    first
    | exact hfr
    | simp only [prog_clientState_ite, state_frontier_ite, clientState_writeCompGMGenProg,
        StateTransitionSpec.clientState_pure, ite_self, hfr])
  all_goals exact fits_of_le_globalMetaLen_comp hb_pos hw hnU hU (by wram_omega)

private theorem realizesBounded_compGmCopyMovedMeta :
    RealizesBounded .exact compGmCopyMovedMetaProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (((cp, metaBase), p_del), _) s => CompGmSlabPre w cp metaBase p_del s)
      (fun _ _ => 0) := by
  realize [realizesBounded_writeCompGMGen]
    cases ⟨⟨⟨cp, metaBase⟩, p_del⟩, ⟨⟨b_last, s_last⟩, ⟨bel_last, abv_last⟩⟩⟩
  all_goals
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hp_cap⟩ := h
    obtain ⟨h0, h1, h2, h3, h4⟩ := gmSlabIdx_facts hb_pos hp_cap
    simp only [cpGmSlabMetaBase_mk, h4, clientState_writeCompGMGenProg] at *
  all_goals try exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by simp only [cpN_mk]; omega⟩
  all_goals exact fits_of_le_globalMetaLen_comp hb_pos hw hnU hU (by wram_omega)

theorem realizesBounded_compGmLinkMovedNeighbors :
    RealizesBounded .exact compGmLinkMovedNeighborsGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      CompGmMovedSlabPre (fun _ _ => 0) := by
  realize [realizesBounded_compGmReadMovedMeta, realizesBounded_compGmUpdateNeighborLinks,
    realizesBounded_compGmCopyMovedMeta] cases ⟨⟨⟨cp, metaBase⟩, p_del⟩, p_last⟩
  all_goals
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr,
      hp_del_cap, hp_last_cap, hb_last, hs_le, hbel_cap, habv_cap, hb_pos⟩ := h
  · exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hp_last_cap⟩
  · rw [clientState_compGmReadMovedMetaProg,
      clientResult_compGmReadMovedMetaProg hb_pos hp_last_cap]
    exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hb_last, hs_le, hbel_cap, habv_cap⟩
  · exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl,
      by rwa [frontier_compGmUpdateNeighborLinks, clientState_compGmReadMovedMetaProg],
      hb_pos, hp_del_cap⟩

theorem validProg_compGmLinkMovedNeighbors {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ}
    {s : Memory.State} (h : CompGmMovedSlabPre w d s) :
    ValidProg w 0 s (compGmLinkMovedNeighborsGenProg d) := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, p_del⟩, p_last⟩
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hp_del_cap, hp_last_cap, hb_last, _,
    hbel_cap, habv_cap, hb_pos⟩ := h
  obtain ⟨hlast0, hlast1, hlast2, hlast3, hpl4⟩ := gmSlabIdx_facts hb_pos hp_last_cap
  obtain ⟨hdel0, hdel1, hdel2, hdel3, hpd4⟩ := gmSlabIdx_facts hb_pos hp_del_cap
  have h4 (p : ℕ) : gmSlabMetaBase N + (p + p + (p + p)) = gmSlabOwnerBIdx N p := by wram_omega
  have hq_eq (b : ℕ) : 4 + (b + b + b) = gmQIdx b := by wram_omega
  have hq_lt := gmQIdx_lt hb_pos hb_last
  have mkEnv {s' : Memory.State} (hs' : s'.frontier = s.frontier) :
      CompMetaEnv w (mkCompParams U V w N) metaBase s' :=
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hs' ▸ hfr⟩
  have rd {i : ℕ} (hi : i < globalMetaLen N) :=
    validProg_readCompGMGen (d := ((mkCompParams U V w N, metaBase), i)) ⟨mkEnv rfl, hi⟩
  dsimp only [compGmLinkMovedNeighborsGenProg]
  refine validProg_bind (by
    simp only [compGmReadMovedMetaProg, cpGmSlabMetaBase_mk, hpl4]
    valid_prog [rd hlast0, rd hlast1, rd hlast2, rd hlast3] with [clientState_readCompGMGenProg]) ?_
  rw [clientState_compGmReadMovedMetaProg, clientResult_compGmReadMovedMetaProg hb_pos hp_last_cap]
  refine validProg_bind_unit ?_ fun s1 hs1 => ?_
  · simp only [compGmUpdateNeighborLinksProg, cpGmSlabMetaBase_mk, hq_eq, h4]
    valid_prog [rd hq_lt] with [clientState_readCompGMGenProg, clientResult_readCompGMGenProg hq_lt]
    · exact validProg_writeCompGMGen ⟨mkEnv rfl, gmSlabAboveIdx_lt hb_pos (hbel_cap ‹_›)⟩
    · refine validProg_writeCompGMGen ⟨mkEnv ?_, gmSlabBelowIdx_lt hb_pos (habv_cap ‹_›)⟩
      simp [client_simps, clientState_writeCompGMGenProg]
  · have hs1_fr : s1.frontier = s.frontier :=
      hs1 ▸ frontier_compGmUpdateNeighborLinks U V w N metaBase p_del _ s
    simp only [compGmCopyMovedMetaProg, cpGmSlabMetaBase_mk, hpd4]
    exact validProg_writeCompGM_bind ⟨mkEnv hs1_fr, hdel0⟩ fun _ hs2 =>
      validProg_writeCompGM_bind ⟨mkEnv (hs2.trans hs1_fr), hdel1⟩ fun _ hs3 =>
        validProg_writeCompGM_bind ⟨mkEnv (hs3.trans (hs2.trans hs1_fr)), hdel2⟩ fun _ hs4 =>
          validProg_writeCompGMGen ⟨mkEnv (hs4.trans (hs3.trans (hs2.trans hs1_fr))), hdel3⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
