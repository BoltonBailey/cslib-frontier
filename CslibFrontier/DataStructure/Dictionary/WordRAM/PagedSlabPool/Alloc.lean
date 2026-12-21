/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.Basic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.View
import CslibFrontier.Tactic.StrideOmega

/-!
# Paged Slab Pool: Slab Allocation Operation

This module defines `allocSlabProg`, its framed correctness-and-cost specification
(`framedTriple_allocSlabProg`, cost at most `19`), and its uniform parameter-free `Realizes .exact`
certificate (`realizes_allocSlabProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.allocSlabProg`: allocates a new slab in
  size class `a.cl` with owner `a.owner`, popping a fresh page from the page pool when
  `cnt % a.spp = 0`, and returns its new slab index.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_allocSlabProg`: framed
  correctness-and-cost specification preserving `SlabPoolRep`, `frontier`, and `WellFormed w` in
  cost at most `19`.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_allocSlabProg`: uniform
  parameter-free `Realizes .exact` certificate with zero local work.

## Implementation notes

The proof factors the page-acquisition phase (`slab_alloc_getPage_fresh` vs.
`slab_alloc_getPage_reuse`) behind a single intermediate postcondition structure `AllocPagePost`,
and then completes the owner and class-count writes uniformly in `framedTriple_allocSlabProg_tail`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-! ## `allocSlabProg` Definition -/

/-- Allocate a new slab in class `a.cl` with owner `a.owner`, allocating a page if needed, and
return its new slab index. -/
def allocSlabProg (a : SlabAllocArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage then do
    let cnt ← readPackedGenProg (((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl)
    if cnt < c.maxPages * c.maxSlabsPerPage then do
      let p := cnt / a.spp
      let s := cnt % a.spp
      if p < c.maxPages then do
        let pg ←
          if s = 0 then do
            let pgNew ← poolPopProg
              ⟨c.base, c.freeHeadOff, c.bumpOff, c.freeNextOff, c.ptrBits, c.w, c.maxPages⟩
            if pgNew < c.maxPages then do
              writePackedGenProg
                ((((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p), pgNew)
              pure pgNew
            else pure 0
          else
            readPackedGenProg
              (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p)
        if pg < c.maxPages then do
          writePackedGenProg
            ((((c.base, c.ownerOff), (c.ownerBits, c.w)), pg * c.maxSlabsPerPage + s), a.owner)
          writePackedGenProg
            ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl), cnt + 1)
          pure cnt
        else pure 0
      else pure 0
    else pure 0
  else pure 0

/-! ## Page-Acquisition and Representation Update Helpers -/

section AllocHelpers

variable {w : ℕ} {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry}

/-- Per-class page counts after appending one slab to class `cl`. -/
private abbrev allocPageCount (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry) (cl cl' : ℕ) : ℕ :=
  if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
  else classPages (sl cl').length (g cl').1

/-- Intermediate state established after acquiring (or reusing) the target page `pg` for a new
slab in class `cl`, before writing the slab owner and incremented class count. -/
private structure AllocPagePost (w : ℕ) (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ)
    (sl : ℕ → List SlabEntry) (s : Memory.State) (cl pg : ℕ) (s' : Memory.State) : Prop where
  pg_lt : pg < c.maxPages
  frontier_eq : s'.frontier = s.frontier
  wf : Memory.WellFormed w s'
  poolInv : PoolInv c.maxPages
    (activePagesView c (allocPageCount g sl cl) (SlabView.ofMem c s'.mem).cp)
    (SlabView.ofMem c s'.mem).fh (SlabView.ofMem c s'.mem).bp (SlabView.ofMem c s'.mem).fn
  cc_eq : ∀ cl' < c.numClasses, (SlabView.ofMem c s'.mem).cc cl' = (sl cl').length
  cp_inj : ClsPageInj c (allocPageCount g sl cl) (SlabView.ofMem c s'.mem).cp
  cp_new : (SlabView.ofMem c s'.mem).cp (cl * c.maxPages + (sl cl).length / (g cl).1) = pg
  cp_old : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
    (SlabView.ofMem c s'.mem).cp (cl' * c.maxPages + k' / (g cl').1) =
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem (cl' * c.maxPages + k' / (g cl').1)
  ar_old : ∀ i < c.maxPages * c.pageCells,
    (SlabView.ofMem c s'.mem).ar i = readPacked (c.base + c.arenaOff) c.cellBits c.w s.mem i
  ow_old : ∀ i < c.maxPages * c.maxSlabsPerPage,
    (SlabView.ofMem c s'.mem).ow i = readPacked (c.base + c.ownerOff) c.ownerBits c.w s.mem i

private theorem slab_alloc_cp_val_old {m : ℕ → ℕ} {v₁ v₂ : SlabView} {cl pg cl' q : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hmod : (sl cl).length % (g cl).1 = 0) (hp_lt : (sl cl).length / (g cl).1 < c.maxPages)
    (hcp₁ : ∀ i < c.numClasses * c.maxPages,
      v₁.cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i)
    (hcp₂ : ∀ i < c.numClasses * c.maxPages,
      v₂.cp i = Function.update v₁.cp (cl * c.maxPages + (sl cl).length / (g cl).1) pg i)
    (hcl' : cl' < c.numClasses) :
    (q < allocPageCount g sl cl cl' ↔
      q < classPages (sl cl').length (g cl').1 ∨ (cl' = cl ∧ q = (sl cl).length / (g cl).1)) ∧
    (q < classPages (sl cl').length (g cl').1 →
      v₂.cp (cl' * c.maxPages + q) =
        readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + q)) := by
  have hp_eq := div_eq_classPages_of_mod_eq_zero (hgeom.spp_pos cl hcl) hmod
  have hsucc := classPages_succ (cnt := (sl cl).length) (hgeom.spp_pos cl hcl)
  refine ⟨by grind, fun hq => ?_⟩
  have hql := lt_of_lt_of_le hq (hrep.classPages_le_maxPages hcl')
  have hidx : cl' * c.maxPages + q < c.numClasses * c.maxPages := by stride_omega
  have hne : cl' * c.maxPages + q ≠ cl * c.maxPages + (sl cl).length / (g cl).1 := by
    rcases lt_trichotomy cl' cl with h | rfl | h <;> stride_omega
  rw [hcp₂ _ hidx, Function.update_of_ne hne, hcp₁ _ hidx]

private theorem slab_alloc_activePages_eq {m : ℕ → ℕ} {v₁ v₂ : SlabView} {cl pg : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hmod : (sl cl).length % (g cl).1 = 0) (hp_lt : (sl cl).length / (g cl).1 < c.maxPages)
    (hcp₁ : ∀ i < c.numClasses * c.maxPages,
      v₁.cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i)
    (hcp₂ : ∀ i < c.numClasses * c.maxPages,
      v₂.cp i = Function.update v₁.cp (cl * c.maxPages + (sl cl).length / (g cl).1) pg i) :
    activePagesView c (allocPageCount g sl cl) v₂.cp = insert pg (activePages c g sl m) := by
  have hnew : v₂.cp (cl * c.maxPages + (sl cl).length / (g cl).1) = pg :=
    (hcp₂ _ (by stride_omega)).trans (Function.update_self _ _ _)
  ext x
  simp only [activePages, activePagesView, Finset.mem_insert, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨cl', hcl', q, hq, rfl⟩
    obtain ⟨hiff, hval⟩ := slab_alloc_cp_val_old hrep hgeom hcl hmod hp_lt hcp₁ hcp₂ hcl'
    rcases hiff.mp hq with hq' | ⟨rfl, rfl⟩
    · exact Or.inr ⟨cl', hcl', q, hq', (hval hq').symm⟩
    · exact Or.inl hnew
  · rintro (rfl | ⟨cl', hcl', q, hq, rfl⟩)
    · exact ⟨cl, hcl, _,
        (slab_alloc_cp_val_old hrep hgeom hcl hmod hp_lt hcp₁ hcp₂ hcl).1.mpr (Or.inr ⟨rfl, rfl⟩),
        hnew⟩
    · obtain ⟨hiff, hval⟩ := slab_alloc_cp_val_old hrep hgeom hcl hmod hp_lt hcp₁ hcp₂ hcl'
      exact ⟨cl', hcl', q, hiff.mpr (Or.inl hq), hval hq⟩

private theorem slab_alloc_cp_inj {m : ℕ → ℕ} {v₁ v₂ : SlabView} {cl pg : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hmod : (sl cl).length % (g cl).1 = 0) (hp_lt : (sl cl).length / (g cl).1 < c.maxPages)
    (hpg_act : pg ∉ activePages c g sl m)
    (hcp₁ : ∀ i < c.numClasses * c.maxPages,
      v₁.cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i)
    (hcp₂ : ∀ i < c.numClasses * c.maxPages,
      v₂.cp i = Function.update v₁.cp (cl * c.maxPages + (sl cl).length / (g cl).1) pg i) :
    ClsPageInj c (allocPageCount g sl cl) v₂.cp := by
  intro c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq
  have hnew : v₂.cp (cl * c.maxPages + (sl cl).length / (g cl).1) = pg :=
    (hcp₂ _ (by stride_omega)).trans (Function.update_self _ _ _)
  obtain ⟨hiff1, hval1⟩ := slab_alloc_cp_val_old hrep hgeom hcl hmod hp_lt hcp₁ hcp₂ hc1
  obtain ⟨hiff2, hval2⟩ := slab_alloc_cp_val_old hrep hgeom hcl hmod hp_lt hcp₁ hcp₂ hc2
  have hmem {c' p'} (hc' : c' < c.numClasses) (hp' : p' < classPages (sl c').length (g c').1)
      (hpg : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (c' * c.maxPages + p') = pg) :
      False :=
    hpg_act <| Finset.mem_biUnion.mpr ⟨c', Finset.mem_range.mpr hc',
      Finset.mem_image.mpr ⟨p', Finset.mem_range.mpr hp', hpg⟩⟩
  rcases hiff1.mp hp1 with h1 | ⟨rfl, rfl⟩ <;> rcases hiff2.mp hp2 with h2 | ⟨rfl, rfl⟩
  · exact hrep.clsPage_inj c1 hc1 c2 hc2 p1 h1 p2 h2 ((hval1 h1).symm.trans (heq.trans (hval2 h2)))
  · exact absurd ((hval1 h1).symm.trans (heq.trans hnew)) (hmem hc1 h1)
  · exact absurd ((hval2 h2).symm.trans (heq.symm.trans hnew)) (hmem hc2 h2)
  · exact ⟨rfl, rfl⟩

private theorem div_lt_maxPages_of_total {cl : ℕ} (hcl : cl < c.numClasses)
    (hspp_pos : 0 < (g cl).1) (hmod : (sl cl).length % (g cl).1 = 0)
    (htp : totalPages c.numClasses g sl < c.maxPages) : (sl cl).length / (g cl).1 < c.maxPages := by
  have hle : classPages (sl cl).length (g cl).1 ≤ totalPages c.numClasses g sl :=
    Finset.single_le_sum (f := fun x => classPages (sl x).length (g x).1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcl)
  have := div_eq_classPages_of_mod_eq_zero hspp_pos hmod
  omega

private theorem slab_alloc_getPage_fresh {s : Memory.State} {cl : ℕ}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hmod : (sl cl).length % (g cl).1 = 0)
    (htp : totalPages c.numClasses g sl < c.maxPages) :
    Memory.FramedTriple w s (do
      let pgNew ← poolPopProg
        ⟨c.base, c.freeHeadOff, c.bumpOff, c.freeNextOff, c.ptrBits, c.w, c.maxPages⟩
      if pgNew < c.maxPages then do
        writePackedGenProg
          ((((c.base, c.clsPageOff), (c.ptrBits, c.w)),
            cl * c.maxPages + (sl cl).length / (g cl).1), pgNew)
        pure pgNew
      else pure 0) 9 c.footprint fun pg s' => AllocPagePost w c g sl s cl pg s' := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  obtain ⟨pg, s₁, -, -, hpop, -, hpg_lt, hpg_act, hfr₁, hwf₁, hpool₁, hmem₁⟩ :=
    (framedTriple_poolPopProg (R := c.region) 0 1 2 (by decide) (by decide) (by decide)
      henv.w_eq henv.w_pos henv.ptrBits_le henv.maxPages_lt hwf hall henv.disjoint
      rfl rfl rfl hrep.poolInv (hrep.card_activePages_eq_totalPages.symm ▸ htp)).exists_eq
  have hcongr (s0 : SlabSlot) (h0 : s0.reg ≠ 0) (h1 : s0.reg ≠ 1) {x} (hx : x < s0.len c) :=
    region_readPacked_of_mem_eq hw_c (hmem₁ s0.reg h0 h1) (s0.reg_eq c) hx
  have hcp₁ : ∀ i < c.numClasses * c.maxPages,
      (SlabView.ofMem c s₁.mem).cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem i :=
    fun _ hi => hcongr .clsPage (by decide) (by decide) hi
  have hp_lt := div_lt_maxPages_of_total hcl (hgeom.spp_pos cl hcl) hmod htp
  have hcp_idx : cl * c.maxPages + (sl cl).length / (g cl).1 < c.numClasses * c.maxPages := by
    stride_omega
  obtain ⟨_, s₂, -, -, hwcp, -, hfr₂, hwf₂, hv₂⟩ := (framedTriple_slabWrite .clsPage henv hwf₁
    (hall.mono (by rw [hfr₁])) (SlabView.ofMem_matches c s₁.mem)
    hcp_idx (hpg_lt.trans henv.maxPages_lt)).exists_eq
  framed_triple [hpg_lt]
  refine ⟨hpg_lt, hfr₂.trans hfr₁, hwf₂, ?_,
    fun cl' hcl' => (hv₂.cc_eq cl' hcl').trans
      ((hcongr .clsCount (by decide) (by decide) hcl').trans (hrep.clsCount_eq cl' hcl')),
    slab_alloc_cp_inj hrep hgeom hcl hmod hp_lt hpg_act hcp₁ hv₂.cp_eq,
    (hv₂.cp_eq _ hcp_idx).trans (Function.update_self _ _ _),
    fun _ hcl' _ hk' =>
      (slab_alloc_cp_val_old hrep hgeom hcl hmod hp_lt hcp₁ hv₂.cp_eq hcl').2
        (div_lt_classPages hk'),
    fun i hi => (hv₂.ar_eq i hi).trans (hcongr .arena (by decide) (by decide) hi),
    fun i hi => (hv₂.ow_eq i hi).trans (hcongr .owner (by decide) (by decide) hi)⟩
  rw [slab_alloc_activePages_eq hrep hgeom hcl hmod hp_lt hcp₁ hv₂.cp_eq,
    ← (SlabView.ofMem_matches c s₂.mem).fh_eq, ← (SlabView.ofMem_matches c s₂.mem).bp_eq,
    hv₂.fh_eq, hv₂.bp_eq]
  exact hpool₁.congr_next (fun x hx _ => (hv₂.fn_eq x (lt_of_lt_of_le hx hpool₁.bp_le)).symm)

private theorem slab_alloc_getPage_reuse {s : Memory.State} {cl : ℕ}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hmod : (sl cl).length % (g cl).1 ≠ 0) :
    Memory.FramedTriple w s (readPackedGenProg
      (((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + (sl cl).length / (g cl).1))
      9 c.footprint fun pg s' => AllocPagePost w c g sl s cl pg s' := by
  have hp_lt_cp := div_lt_classPages_of_mod_ne_zero (hgeom.spp_pos cl hcl) hmod
  have hp_lt := lt_of_lt_of_le hp_lt_cp (hrep.classPages_le_maxPages hcl)
  have hpg_lt : readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem
      (cl * c.maxPages + (sl cl).length / (g cl).1) < c.maxPages :=
    hrep.poolInv.mem_lt <| Finset.mem_biUnion.mpr ⟨cl, Finset.mem_range.mpr hcl,
      Finset.mem_image.mpr ⟨(sl cl).length / (g cl).1, Finset.mem_range.mpr hp_lt_cp, rfl⟩⟩
  have hcp_eq : allocPageCount g sl cl = fun cl' => classPages (sl cl').length (g cl').1 := by
    funext cl'
    have := classPages_succ (cnt := (sl cl).length) (hgeom.spp_pos cl hcl)
    grind
  refine ((framedTriple_slabRead .clsPage henv hall
      (by dsimp only [SlabSlot.len]; stride_omega)).mono (by omega)
    fun r s' ⟨hr_eq, hs'⟩ => ?_).frame_mono (Set.empty_subset _)
  rw [hs', hr_eq]
  exact ⟨hpg_lt, rfl, hwf, hcp_eq.symm ▸ hrep.poolInv, hrep.clsCount_eq,
    hcp_eq.symm ▸ hrep.clsPage_inj, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem slabPoolRep_alloc_view {s s₂ : Memory.State} {m' : ℕ → ℕ} {cl pg own : ℕ}
    {cs : List ℕ} (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hown_lt : own < 2 ^ c.ownerBits)
    (hcs_len : cs.length = (g cl).2) (hcs_lt : ∀ x ∈ cs, x < 2 ^ c.cellBits)
    (hcs_mem : ∀ (j : ℕ) (hj : j < cs.length),
      (SlabView.ofMem c s₂.mem).ar
        (pg * c.pageCells + (sl cl).length % (g cl).1 * (g cl).2 + j) = cs[j])
    (hpost : AllocPagePost w c g sl s cl pg s₂)
    (hm' : SlabView.Matches c
      { SlabView.ofMem c s₂.mem with
        cc := Function.update (SlabView.ofMem c s₂.mem).cc cl ((sl cl).length + 1),
        ow := Function.update (SlabView.ofMem c s₂.mem).ow
          (pg * c.maxSlabsPerPage + (sl cl).length % (g cl).1) own } m') :
    SlabPoolRep c g (Function.update sl cl (sl cl ++ [⟨own, cs⟩])) m' := by
  let sl' := Function.update sl cl (sl cl ++ [⟨own, cs⟩])
  have hcp_len : (fun cl' => classPages (sl' cl').length (g cl').1) = allocPageCount g sl cl := by
    funext cl'
    grind [Function.update_apply]
  refine SlabPoolRep.congr_view hgeom hm' (hcp_len.symm ▸ hpost.poolInv)
    (fun cl' hcl' => by grind [Function.update_apply, hpost.cc_eq cl' hcl'])
    (hcp_len.symm ▸ hpost.cp_inj) fun cl' hcl' k' hk' => ?_
  by_cases hnew : cl' = cl ∧ k' = (sl cl).length
  · rcases hnew with ⟨rfl, rfl⟩
    rw [show (sl' cl')[(sl cl').length] = ⟨own, cs⟩ by simp [sl'], hpost.cp_new]
    exact ⟨hown_lt, hcs_len, Function.update_self _ _ _,
      fun j hj => hcs_lt _ (List.getElem_mem hj), hcs_mem⟩
  · have hk_old : k' < (sl cl').length := by grind [Function.update_apply]
    have hel : (sl' cl')[k'] = (sl cl')[k'] := by grind [Function.update_apply]
    have hpg_lt := hpost.cp_old cl' hcl' k' hk_old ▸ hrep.physPage_lt hcl' hk_old
    have hne_ow := hpost.cp_new ▸ slab_owner_slot_ne hgeom (hcp_len.symm ▸ hpost.cp_inj)
      hcl' hcl hk' (by simp [sl']) (not_and_or.mp hnew)
    have hslot := hrep.slot_rep cl' hcl' k' hk_old
    rw [hel]
    exact ⟨hslot.owner_lt, hslot.cells_length, by
        dsimp only
        rw [Function.update_of_ne hne_ow, hpost.ow_old _ (slab_owner_idx_lt hgeom hcl' hpg_lt),
          hpost.cp_old cl' hcl' k' hk_old]
        exact hslot.owner_eq,
      hslot.cell_lt, fun j hj => by
        dsimp only
        rw [hpost.ar_old _ (slab_arena_idx_lt hgeom hcl' hpg_lt (hslot.cells_length ▸ hj)),
          hpost.cp_old cl' hcl' k' hk_old]
        exact hslot.cell_eq j hj⟩

private theorem framedTriple_allocSlabProg_tail {s₀ s₂ : Memory.State} {cl owner pg : ℕ}
    (henv : SlabPoolEnv w c) (hall₂ : c.Allocated s₂)
    (hrep : SlabPoolRep c g sl s₀.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hown : owner < 2 ^ c.ownerBits)
    (hcnt_lt : (sl cl).length < c.maxPages * c.maxSlabsPerPage)
    (hpost : AllocPagePost w c g sl s₀ cl pg s₂) :
    Memory.FramedTriple w s₂ (if pg < c.maxPages then do
        writePackedGenProg
          ((((c.base, c.ownerOff), (c.ownerBits, c.w)),
            pg * c.maxSlabsPerPage + (sl cl).length % (g cl).1), owner)
        writePackedGenProg
          ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), cl), (sl cl).length + 1)
        pure (sl cl).length
      else pure 0) (4 + (4 + 0)) c.footprint fun kNew s' =>
        kNew = (sl cl).length ∧ ∃ cs : List ℕ, cs.length = (g cl).2 ∧
        (∀ v ∈ cs, v < 2 ^ c.cellBits) ∧
        SlabPoolRep c g (Function.update sl cl (sl cl ++ [⟨owner, cs⟩])) s'.mem ∧
        s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' := by
  obtain ⟨_, s₃, -, -, hw1, -, hfr₃, hwf₃, hv₃⟩ := (framedTriple_slabWrite .owner henv hpost.wf
    hall₂ (SlabView.ofMem_matches c s₂.mem) (slab_owner_idx_lt hgeom hcl hpost.pg_lt)
    hown).exists_eq
  obtain ⟨_, s₄, -, -, hw2, -, hfr₄, hwf₄, hv₄⟩ := (framedTriple_slabWrite .clsCount henv hwf₃
    (hall₂.mono (by rw [hfr₃])) hv₃ hcl (lt_of_le_of_lt hcnt_lt henv.maxSlabs_lt)).exists_eq
  let cs : List ℕ := List.ofFn fun (j : Fin (g cl).2) =>
    (SlabView.ofMem c s₂.mem).ar
      (pg * c.pageCells + (sl cl).length % (g cl).1 * (g cl).2 + j.val)
  have hcs_lt : ∀ v ∈ cs, v < 2 ^ c.cellBits := fun v hv => by
    rcases List.mem_ofFn.mp hv with ⟨_, rfl⟩
    exact readPacked_lt _ _ _ _ _
  framed_triple [hpost.pg_lt]
  exact ⟨rfl, cs, List.length_ofFn, hcs_lt,
    slabPoolRep_alloc_view hrep hgeom hcl hown List.length_ofFn hcs_lt
      (fun j hj => by simp [cs, List.getElem_ofFn]) hpost (by simpa [SlabSlot.upd] using hv₄),
    hfr₄.trans (hfr₃.trans hpost.frontier_eq), hwf₄⟩

end AllocHelpers

/-! ## `FramedTriple` Specification and `Realizes .exact` Certificate -/

/-- Framed specification for `allocSlabProg`: allocates a slab in class `a.cl` with owner
`a.owner` (allocating a page iff `(sl a.cl).length % a.spp = 0`), preserves the frontier and
`WellFormed w`, and runs in cost at most `19`. -/
theorem framedTriple_allocSlabProg {w : ℕ} {a : SlabAllocArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem)
    (hgeom : GeomValid a.cfg g) (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hown : a.owner < 2 ^ a.cfg.ownerBits)
    (hquota : (sl a.cl).length % a.spp = 0 → totalPages a.cfg.numClasses g sl < a.cfg.maxPages) :
    Memory.FramedTriple w s (allocSlabProg a) 19 a.cfg.footprint fun kNew s' =>
      kNew = (sl a.cl).length ∧ ∃ cs : List ℕ, cs.length = (g a.cl).2 ∧
      (∀ v ∈ cs, v < 2 ^ a.cfg.cellBits) ∧
      SlabPoolRep a.cfg g (Function.update sl a.cl (sl a.cl ++ [⟨a.owner, cs⟩])) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  rcases a with ⟨c, cl, spp, owner⟩
  dsimp only at *
  subst hspp
  have hspp_pos := hgeom.spp_pos cl hcl
  have hspp_le := hgeom.spp_le cl hcl
  have hp_lt : (sl cl).length / (g cl).1 < c.maxPages := by
    by_cases hm : (sl cl).length % (g cl).1 = 0
    · exact div_lt_maxPages_of_total hcl hspp_pos hm (hquota hm)
    · exact lt_of_lt_of_le (div_lt_classPages_of_mod_ne_zero hspp_pos hm)
        (hrep.classPages_le_maxPages hcl)
  have hcnt_lt : (sl cl).length < c.maxPages * c.maxSlabsPerPage :=
    ((Nat.div_lt_iff_lt_mul hspp_pos).mp hp_lt).trans_le (Nat.mul_le_mul_left _ hspp_le)
  dsimp only [allocSlabProg]
  rw [ite_eq_left ⟨hcl, hspp_pos, hspp_le⟩]
  change Memory.FramedTriple w s _ (2 + (9 + (4 + (4 + 0)))) _ _
  refine FramedTriple.call_eq (framedTriple_slabRead .clsCount henv hall hcl)
    (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [hrep.clsCount_eq cl hcl, ite_eq_left hcnt_lt, ite_eq_left hp_lt]
  have hget : Memory.FramedTriple w s (if (sl cl).length % (g cl).1 = 0 then do
        let pgNew ← poolPopProg
          ⟨c.base, c.freeHeadOff, c.bumpOff, c.freeNextOff, c.ptrBits, c.w, c.maxPages⟩
        if pgNew < c.maxPages then do
          writePackedGenProg
            ((((c.base, c.clsPageOff), (c.ptrBits, c.w)),
              cl * c.maxPages + (sl cl).length / (g cl).1), pgNew)
          pure pgNew
        else pure 0
      else readPackedGenProg
        (((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + (sl cl).length / (g cl).1))
      9 c.footprint fun pg s' => AllocPagePost w c g sl s cl pg s' := by
    split_ifs with hm
    · exact slab_alloc_getPage_fresh henv hwf hall hrep hgeom hcl hm (hquota hm)
    · exact slab_alloc_getPage_reuse henv hwf hall hrep hgeom hcl hm
  simpa only [ite_bind, bind_assoc, pure_bind] using
    FramedTriple.call hget Set.Subset.rfl fun _ _ hpost _ =>
      framedTriple_allocSlabProg_tail henv (hall.mono (by rw [hpost.frontier_eq])) hrep hgeom
        hcl hown hcnt_lt hpost

/-- Uniform parameter-free `Realizes .exact` certificate for `allocSlabProg`. -/
theorem realizes_allocSlabProg :
    Realizes .exact allocSlabProg slabAllocArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_poolPopProg, realizes_readPackedGen, realizes_writePackedGen]
  all_goals first
    | exact h.w_eq | exact h.w_pos | exact h.ptrBits_le | exact h.maxPages_lt
    | exact h.fits.wordFits 0 rfl | exact h.fits.wordFits 1 rfl | exact h.freeNextEnd_fits
    | exact h.slotSafe .clsCount (by assumption)
    | exact h.slotSafe .clsPage (by dsimp only [SlabSlot.len]; stride_omega)
    | exact h.slotSafe .owner (by dsimp only [SlabSlot.len]; stride_omega)
    | stride_omega [h.maxPages_fits, h.maxSlabs_fits, h.clsPageCap_fits]

end Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

end
