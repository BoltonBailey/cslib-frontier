/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.DemoteStepEffect
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.DemoteStepRealize
import CslibFrontier.DataStructure.StateTransition.ClientMap

/-!
# Compacted `K`-Step Slab Demotion (`compDemoteSlabGenProg`)

Assembles the `K`-iteration loop (`RealizesBounded.iterate₀`) and `compGmPopSlabGenProg` into
`compDemoteSlabGenProg` coupled to `demoteSlabProg`.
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

attribute [local simp] Realization.memoryCost_bind'
attribute [local simp] prog_clientResult_bind StateTransitionSpec.clientState_bind
  prog_clientResult_pure
attribute [local simp] StateTransitionSpec.clientState_pure StateTransitionSpec.clientResult_map
  StateTransitionSpec.clientState_map
attribute [local simp] Realization.memoryCost_map prog_clientResult_read prog_clientState_read
attribute [local simp] prog_memoryCost_read prog_clientResult_write prog_clientState_write
attribute [local simp] prog_memoryCost_write

/-- Demote the top full slab of bucket `b` into `K = slabSize N` tail items. -/
def compDemoteSlabGenProg : (CompParams × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((cp, (metaBase, itemBase)), b) => do
    let _ ← iterate compDemoteStepGenProg ((cp, (metaBase, itemBase)), b) (cpSlabSize cp) 0
    compGmPopSlabGenProg ((cp, metaBase), b)

/-- Precondition for `compDemoteSlabGenProg`. -/
@[expose] def CompDemoteSlabPre (w : ℕ) : (CompParams × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((cp, (metaBase, itemBase)), b), s =>
    ∃ U V N m_cap s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      DemoteSlabInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b s_fix ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap

private theorem compDemoteSlab_loop_step {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hpre : DemoteSlabInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b s_fix)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap) :
    let d_env := ((mkCompParams U V w N, (metaBase, itemBase)), b)
    let s₁ := (Memory.spec 0).clientState s (iterate compDemoteStepGenProg d_env (slabSize N) 0)
    let s_fix₁ := (Memory.spec 0).clientState s_fix
      (iterate (demoteStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N))
        (0, b) (slabSize N) 0)
    CompOpFrame metaBase itemBase U V w N m_cap s s₁ ∧
    WindowCoupled metaBase itemBase U V w N
      ((compGmAt metaBase U w N s₁.mem 0 - 1) * slabSize N)
      (compGmAt metaBase U w N s₁.mem 1)
      ((compGmAt metaBase U w N s₁.mem 0 - 1) * slabSize N + compGmAt metaBase U w N s₁.mem 1)
      s_fix₁ s₁ ∧
    DemoteLoopInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b s_fix (slabSize N) s_fix₁ ∧
    memoryCost (iterate compDemoteStepGenProg d_env (slabSize N) 0) s = 58 * slabSize N ∧
    iterationSafe compDemoteStepGenProg CompDemoteStepPre w d_env (slabSize N) 0 s := by
  have hb0 : bucketBits N ≠ 0 := hb_pos.ne'
  have hwg : 0 < ghostW w := by dsimp only [ghostW]; omega
  have hloop0 := demoteLoopInv_zero hpre
  have hgm0_pos : 0 < compGmAt metaBase U w N s.mem 0 :=
    (Nat.zero_lt_of_lt (hpre.2.2.1.top_lt hpre.1 hpre.2.2.2.2.1)).trans_eq
      (congrFun hcpl.gm_eq.symm 0)
  have hgm0_mul : (compGmAt metaBase U w N s.mem 0 - 1) * slabSize N + (slabSize N - 0) =
      compGmAt metaBase U w N s.mem 0 * slabSize N := by
    rw [Nat.sub_zero, ← Nat.add_one_mul, Nat.sub_add_cancel hgm0_pos]
  have hcpl0 : WindowCoupled metaBase itemBase U V w N
      ((compGmAt metaBase U w N s.mem 0 - 1) * slabSize N + (slabSize N - 0))
      (compGmAt metaBase U w N s.mem 1)
      (((compGmAt metaBase U w N s.mem 0 - 1) * slabSize N + (slabSize N - 0)) +
        compGmAt metaBase U w N s.mem 1)
      s_fix s := by
    simpa only [FixedCoupled, epochTotalSlots, hb0, ↓reduceIte, hgm0_mul] using hcpl
  have hm_cap0 : ((compGmAt metaBase U w N s.mem 0 - 1) * slabSize N + (slabSize N - 0)) +
      compGmAt metaBase U w N s.mem 1 ≤ m_cap := by
    simpa only [totalSlots, hb0, ↓reduceIte, ← hgm0_mul] using hm_cap
  obtain ⟨hfr_loop, hcpl_loop, hloopK, hcost_loop, hsafe_loop⟩ :=
    iterate_compSlabStep_spec CompDemoteStepPre
      (fun g0 k => (g0 - 1) * slabSize N + (slabSize N - k))
      (fun _ _ h hk => demoteLoopInv_to_stepInv h hk)
      (fun _ _ h hk => demoteLoopInv_step hwg hb_pos h hk)
      (fun _ _ _ henv' hst hcpl' hcap => compDemoteStep_effect henv' hb_pos hst hcpl' hcap)
      (fun _ _ _ => memoryCost_compDemoteStepGenProg _ _)
      (fun _ s_fix' _ henv' hst hcpl' hcap =>
        ⟨U, V, N, m_cap, s_fix', rfl, henv', hb_pos, hst, hcpl', hcap⟩)
      (slabSize N) 0 s_fix s (Nat.zero_add _).le henv hloop0 hcpl0 hm_cap0
  rw [Nat.zero_add] at hcpl_loop hloopK
  rw [Nat.sub_self, Nat.add_zero] at hcpl_loop
  exact ⟨hfr_loop, hcpl_loop, hloopK, hcost_loop, hsafe_loop⟩

theorem compDemoteSlab_effect {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hpre : DemoteSlabInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b s_fix)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap) :
    let d := ((mkCompParams U V w N, (metaBase, itemBase)), b)
    let s' := (Memory.spec 0).clientState s (compDemoteSlabGenProg d)
    let s_fix' := (Memory.spec 0).clientState s_fix
      (demoteSlabProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' ∧
    memoryCost (compDemoteSlabGenProg d) s ≤ 58 * slabSize N + 68 := by
  intro d s' s_fix'
  have hwg : 0 < ghostW w := by dsimp only [ghostW]; omega
  obtain ⟨hfr_loop, hcpl_loop, hloopK, hcost_loop, _⟩ :=
    compDemoteSlab_loop_step henv hb_pos hpre hcpl hm_cap
  set s₁ := (Memory.spec 0).clientState s (iterate compDemoteStepGenProg d (slabSize N) 0)
  set s_fix₁ := (Memory.spec 0).clientState s_fix
    (iterate (demoteStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N))
      (0, b) (slabSize N) 0)
  have hslab1 : SlabBijection N (compGmAt metaBase U w N s₁.mem)
      (fun b' => compGmAt metaBase U w N s₁.mem (gmQIdx b'))
      (compGmAt metaBase U w N s₁.mem 0) :=
    slabBijection_of_gm_eq hcpl_loop.gm_eq hloopK.slab_bij
  have hqb1 : 1 ≤ compGmAt metaBase U w N s₁.mem (gmQIdx b) := hcpl_loop.gm_eq ▸ hloopK.qb_pos
  obtain ⟨hfr_pop, hgm_pop⟩ := compGmPopSlabGenProg_effect (metaBase := metaBase)
    (itemBase := itemBase) (U := U) (V := V) (w := w) (N := N)
    (m_items := (compGmAt metaBase U w N s₁.mem 0 - 1) * slabSize N +
      compGmAt metaBase U w N s₁.mem 1) (b := b)
    henv.pos_w henv.meta_le_item hb_pos hloopK.b_lt s₁ hslab1 hqb1
  obtain ⟨_, _, hq_fpop, hv_fpop, hl_fpop, hgm_fpop⟩ :=
    gmPopSlabProg_effect (base := 0) (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) hwg hb_pos hloopK.b_lt s_fix₁
      hloopK.slab_bij hloopK.qb_pos
  have hs'_eq : s' = (Memory.spec 0).clientState s₁
      (compGmPopSlabGenProg ((mkCompParams U V w N, metaBase), b)) := by
    simp only [s', d, compDemoteSlabGenProg, cpSlabSize_mk]
    rw [StateTransitionSpec.clientState_bind]
  have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState s_fix₁
      (gmPopSlabProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b)) := by
    simp only [s_fix', demoteSlabProg, demoteSlabGenProg, demoteLoopGenProg_mk, p_slabSize_mk,
      gmPopSlabGenProg_mk, demoteLoopProg]
    rw [StateTransitionSpec.clientState_bind]
  have hf_fields := gmPopSlab_preserves_tail hloopK.b_lt hslab1
  refine ⟨hs'_eq ▸ hfr_loop.trans (CompOpFrame.of_gmFrame hfr_pop), ?_, ?_⟩
  · rw [hs'_eq, hs_fix'_eq]
    exact fixedCoupled_of_gm_update hb_pos hcpl_loop hfr_pop
      (by rw [hgm_pop, hgm_fpop, hcpl_loop.gm_eq])
      (by rw [hgm_pop, hf_fields.1])
      (by rw [hgm_pop, hf_fields.2.1])
      hl_fpop hq_fpop hv_fpop
  · simp only [d, compDemoteSlabGenProg, cpSlabSize_mk, Realization.memoryCost_bind', hcost_loop]
    exact Nat.add_le_add_left (memoryCost_compGmPopSlabGenProg_le _ _) _

private theorem compDemoteSlab_subgoals {w : ℕ} {d : (CompParams × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompDemoteSlabPre w d s) :
    iterationSafe compDemoteStepGenProg CompDemoteStepPre w d (cpSlabSize d.1.1) 0 s ∧
    CompGmPopSlabPre w ((d.1.1, d.1.2.1), d.2)
      ((Memory.spec 0).clientState s (iterate compDemoteStepGenProg d (cpSlabSize d.1.1) 0)) := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
  obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hpre, hcpl, hm_cap⟩ := h
  obtain ⟨hfr_loop, hcpl_loop, hloopK, _, hsafe_loop⟩ :=
    compDemoteSlab_loop_step henv hb_pos hpre hcpl hm_cap
  simp only [cpSlabSize_mk]
  exact ⟨hsafe_loop, U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
    henv.meta_le_frontier.trans_eq hfr_loop.frontier_eq.symm, hb_pos, hloopK.b_lt,
    slabBijection_of_gm_eq hcpl_loop.gm_eq hloopK.slab_bij,
    hloopK.qb_pos.trans_eq (congrFun hcpl_loop.gm_eq.symm _)⟩

theorem realizesBounded_compDemoteSlabGen :
    RealizesBounded .exact compDemoteSlabGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompDemoteSlabPre (fun _ _ => 0) := by
  have hstep := realizesBounded_compDemoteStep
  have hcost := one_le_memoryCost_compDemoteStepGenProg
  have hpop := realizesBounded_compGmPopSlabGen
  realize
  · exact (compDemoteSlab_subgoals h).1
  · exact (compDemoteSlab_subgoals h).2

theorem validProg_compDemoteSlabGen {w : ℕ} {d : (CompParams × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompDemoteSlabPre w d s) :
    ValidProg w 0 s (compDemoteSlabGenProg d) := by
  obtain ⟨hsafe, hpop⟩ := compDemoteSlab_subgoals h
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
  exact validProg_bind
    (validProg_iterate (cpSlabSize cp) 0 s (fun _ _ hs => validProg_compDemoteStep hs) hsafe)
    (validProg_compGmPopSlabGen hpop)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
