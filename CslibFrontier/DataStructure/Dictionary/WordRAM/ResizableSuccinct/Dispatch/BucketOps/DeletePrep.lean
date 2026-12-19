/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.BucketOps.CoordsDelta
import CslibFrontier.Tactic.ValidProg

/-!
# Compacted Deletion Phase 1: Bucket Search and Last-Quotient Read (`Memory.Prog`)

Implements `compDeletePrepWithHashGenProg` along with its `RealizesBounded .exact` and
`ValidProg` certificates, and internal helpers used by the dictionary-level deletion proof.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compDeletePrepWithHashGenProg`:
  Feistel-dispatched Phase 1 of compacted deletion.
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
attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite

/-! ## Section 4: Compacted Two-Phase Deletion (`compDeletePrepWithHashGenProg`,
`compDeleteFinishWithHashGenProg`) -/

private def compDeletePrepFoundProg :
    ((CompParams × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ)
  | (((cp, (metaBase, itemBase)), b), res) => do
    let phys_last ← gmLastSlotOfProg ((cpToGmParams cp, metaBase), b)
    let q_last ← compReadPhysQuotGenProg ((cp, (metaBase, itemBase)), phys_last)
    pure (res, q_last)

private def CompDeletePrepFoundPre (w : ℕ) :
    ((CompParams × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | (((cp, (metaBase, itemBase)), b), _res), s =>
    ∃ U V N m_items s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_items s ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items ∧
      b < numBuckets N ∧
      1 ≤ bCount N (compGmAt metaBase U w N s.mem) b

private theorem realizesBounded_compDeletePrepFound :
    RealizesBounded .exact compDeletePrepFoundProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      CompDeletePrepFoundPre (fun _ _ => 0) := by
  have hls := realizesBounded_gmLastSlotOf
  have hrq := realizesBounded_compReadPhysQuotGen
  realize
  all_goals (
    rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, res⟩
    obtain ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items, hb, hbc⟩ := h)
  · exact henv.toGmEnv hmem
  · exact hslot
  · exact hb
  · exact hbc
  · simp only [cpToGmParams_mk]
    rw [clientState_gmLastSlotOfProg, clientResult_gmLastSlotOfProg s hslot hb hbc,
      gmSliceAt_comp_eq]
    exact ⟨U, V, N, m_items, s_fix, b, bCount N (compGmAt metaBase U w N s.mem) b - 1,
      rfl, henv, hcpl, hslot, hm_items, hb, Nat.sub_lt hbc Nat.one_pos, rfl⟩

/-- Compacted Phase 1 of `delete` at bucket level (`¬ReadsWidth`):
searches bucket `(b, m)` for `q_target`, and if `found = 1`, reads `q_last` of the last slot in
bucket `b`; otherwise returns `(((0, 0), 0), 0)`. -/
private def compDeletePrepBodyGenProg :
    ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ)
  | (((cp, (metaBase, itemBase)), (b, q_target)), m) => do
    let res ← compSearchBucketGenProg ((((cp, (metaBase, itemBase)), (b, q_target)), m))
    let z1 ← pure 1
    if sbFound res = z1 then
      compDeletePrepFoundProg (((cp, (metaBase, itemBase)), b), res)
    else do
      let z0 ← pure 0
      pure (((z0, z0), z0), z0)

private theorem compDeletePrepBodyGenProg_spec
    {metaBase itemBase U V w N m_items b q_target m : ℕ} {L : List ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hchain : IsDLChain N (lmHead N (compLmAt metaBase U w N s.mem) b m)
      (lmPrev N (compLmAt metaBase U w N s.mem) b)
      (lmNext N (compLmAt metaBase U w N s.mem) b) L)
    (hc_lt : ∀ j ∈ L, j < bCount N (compGmAt metaBase U w N s.mem) b) :
    let gm := compGmAt metaBase U w N s.mem
    let prog := compDeletePrepBodyGenProg
      ((((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), m))
    let prog_fix := deletePrepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      (((0, b), q_target), m)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s_fix prog_fix ∧
    memoryCost prog s ≤ 20 + 12 * L.length + 10 * (bCount N gm b - effBucketCap N) := by
  intro gm prog prog_fix
  obtain ⟨hst_sb, hres_sb, hcost_sb⟩ := compSearchBucketGenProg_spec
    (q_target := q_target) henv hcpl hslot hm_items hb hm hchain hc_lt
  have hfnd := searchBucket_found_slotOf (q_target := q_target)
    henv hcpl hslot hm_items hb hm hchain hc_lt
  have hslot_fix : SlotStoreInv N
      (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) := by
    rw [← hcpl.gm_eq]; exact hslot
  have hchain_fix : IsDLChain N
      (lmHead N (lmAt 0 U V (ghostW w) N (hashSpace U (ghostW w) N) s_fix.mem) b m)
      (lmPrev N (lmAt 0 U V (ghostW w) N (hashSpace U (ghostW w) N) s_fix.mem) b)
      (lmNext N (lmAt 0 U V (ghostW w) N (hashSpace U (ghostW w) N) s_fix.mem) b) L := by
    change IsDLChain N
      (lmHead N (lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b m)
      (lmPrev N (lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b)
      (lmNext N (lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b) L
    rw [← hcpl.lm_eq]; exact hchain
  have hc_lt_fix : ∀ j ∈ L,
      j < bCount N (gmAt 0 U V (ghostW w) N (hashSpace U (ghostW w) N) s_fix.mem) b := by
    change ∀ j ∈ L,
      j < bCount N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b
    rw [← hcpl.gm_eq]; exact hc_lt
  have hst_sb_fix :
      (Memory.spec 0).clientState s_fix
        (searchBucketProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
          (((0, b), q_target), m)) = s_fix :=
    (searchBucketProg_spec
      (d := (((0, b), q_target), m))
      (ghostDictEnvGen henv.pos_w henv.le_U henv.lt_pow_U henv.le_pow_V)
      hb hm hslot_fix hchain_fix hc_lt_fix).1
  rcases hres_eq : (Memory.spec 0).clientResult s
      (compSearchBucketGenProg
        ((((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), m))) with
    ⟨⟨found, j_found⟩, phys_found⟩
  rw [hres_eq] at hres_sb hfnd
  have hfix_eq : (Memory.spec 0).clientResult s_fix prog_fix =
      (Memory.spec 0).clientResult s_fix
        (if found = 1 then do
          let phys_last ← gmLastSlotOfProg
            ((mkGmParams (ghostW w) N (offGM U V (ghostW w) N (epochHashSpace U (ghostW w) N)), 0),
              b)
          let q_last ← readQuotProg U (ghostW w) N (epochHashSpace U (ghostW w) N) (0, phys_last)
          pure (((found, j_found), phys_found), q_last)
        else pure (((0, 0), 0), 0)) := by
    simp only [prog_fix, deletePrepProg, deletePrepGenProg, searchBucketGenProg_mk,
      succinct_param_simps, bucketCallBase, bucketCallBucket, readQuotGenProg_mk, pure_bind]
    rw [StateTransitionSpec.clientResult_bind, hst_sb_fix, ← hres_sb]
  rw [hfix_eq]
  simp only [prog, compDeletePrepBodyGenProg, gm, pure_bind]
  rw [StateTransitionSpec.clientState_bind, hst_sb, hres_eq,
    StateTransitionSpec.clientResult_bind, hst_sb, hres_eq,
    memoryCost_bind_of_clientState_eq hst_sb _, hres_eq]
  dsimp only [sbFound]
  split_ifs with hf1
  · obtain ⟨hj_bc, _⟩ := hfnd hf1
    have hbc : 1 ≤ bCount N (compGmAt metaBase U w N s.mem) b := by omega
    have hj_last : bCount N (compGmAt metaBase U w N s.mem) b - 1 <
        bCount N (compGmAt metaBase U w N s.mem) b := by omega
    have hbc_fix : 1 ≤ bCount N
        (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b := hcpl.gm_eq ▸ hbc
    have hphys_last_lt : slotOf N (compGmAt metaBase U w N s.mem) b
        (bCount N (compGmAt metaBase U w N s.mem) b - 1) < N :=
      (slotOf_lt_and_injective hslot).1 b hb _ hj_last
    simp only [compDeletePrepFoundProg, cpToGmParams_mk]
    rw [StateTransitionSpec.clientState_bind, clientState_gmLastSlotOfProg,
      clientResult_gmLastSlotOfProg s hslot hb hbc, gmSliceAt_comp_eq,
      StateTransitionSpec.clientState_bind, clientState_compReadPhysQuotGenProg,
      StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_bind, clientState_gmLastSlotOfProg,
      clientResult_gmLastSlotOfProg s hslot hb hbc, gmSliceAt_comp_eq,
      StateTransitionSpec.clientResult_bind, clientState_compReadPhysQuotGenProg,
      clientResult_compReadPhysQuot_slotOf hcpl henv hslot hm_items hb hj_last,
      StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientResult_bind, clientState_gmLastSlotOfProg,
      clientResult_gmLastSlotOfProg s_fix hslot_fix hb hbc_fix, gmSliceAt_dict_eq]
    simp only [← hcpl.gm_eq]
    rw [StateTransitionSpec.clientResult_bind, clientState_readQuotProg,
      clientResult_readQuotProg s_fix hphys_last_lt,
      StateTransitionSpec.clientResult_pure,
      memoryCost_bind_of_clientState_eq (clientState_gmLastSlotOfProg _ s) _,
      clientResult_gmLastSlotOfProg s hslot hb hbc, gmSliceAt_comp_eq,
      memoryCost_bind_of_clientState_eq (clientState_compReadPhysQuotGenProg _ s) _,
      memoryCost_pure]
    have hc1 := memoryCost_gmLastSlotOfProg_le
      ((mkGmParams w N (offCompGM U w N), metaBase), b) s
    have hc2 := memoryCost_compReadPhysQuotGenProg_le
      ((mkCompParams U V w N, (metaBase, itemBase)),
        slotOf N (compGmAt metaBase U w N s.mem) b
          (bCount N (compGmAt metaBase U w N s.mem) b - 1)) s
    exact ⟨trivial, rfl, by omega⟩
  · rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientResult_pure, memoryCost_pure]
    exact ⟨rfl, rfl, by omega⟩

private theorem realizesBounded_compDeletePrepBodyGen :
    RealizesBounded .exact compDeletePrepBodyGenProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      CompSearchBucketPre (fun _ _ => 0) := by
  have hsb := realizesBounded_compSearchBucketGen
  have hfd := realizesBounded_compDeletePrepFound
  realize
  · exact h
  · exact h.fits_one
  · obtain ⟨hst_b, hfnd⟩ := h.found_slotOf
    change CompDeletePrepFoundPre w _ ((Memory.spec 0).clientState s (compSearchBucketGenProg d))
    rw [hst_b]
    obtain ⟨U, V, N, m_items, s_fix, hcp, henv, hcpl, hslot, hm_items, hb, hj_bc, _⟩ := hfnd rfl hc
    exact ⟨U, V, N, m_items, s_fix, hcp, henv, hcpl, hslot, hm_items, hb, Nat.one_le_of_lt hj_bc⟩

private theorem validProg_compDeletePrepBodyGen {w : ℕ}
    {d : ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ} {s : Memory.State}
    (h : CompSearchBucketPre w d s) : ValidProg w 0 s (compDeletePrepBodyGenProg d) := by
  obtain ⟨hst_sb, hfnd⟩ := h.found_slotOf
  dsimp only [compDeletePrepBodyGenProg, compDeletePrepFoundProg]
  valid_prog [validProg_compSearchBucketGen h] with [hst_sb]
  · obtain ⟨U, V, N, _, _, hcp, henv, _, hslot, _, hb, _, _⟩ := hfnd rfl ‹_›
    rw [hcp, cpToGmParams_mk]
    exact (validProg_gmLastSlotOf henv.pos_w hslot hb).of_frontier_le
      ((gmFrontier_comp_le U w N d.1.1.2.1).trans henv.meta_le_frontier)
  · obtain ⟨U, V, N, m_items, s_fix, hcp, henv, hcpl, hslot, hm_items, hb, hj_bc, _⟩ :=
      hfnd rfl ‹_›
    have hbc : 1 ≤ bCount N (compGmAt d.1.1.2.1 U w N s.mem) d.1.2.1 := Nat.one_le_of_lt hj_bc
    rw [hcp, cpToGmParams_mk, clientState_gmLastSlotOfProg,
      clientResult_gmLastSlotOfProg s hslot hb hbc, gmSliceAt_comp_eq]
    exact validProg_compReadPhysQuotGen ⟨U, V, N, m_items, s_fix, d.1.2.1,
      bCount N (compGmAt d.1.1.2.1 U w N s.mem) d.1.2.1 - 1, rfl, henv, hcpl, hslot, hm_items,
      hb, Nat.sub_lt hbc Nat.one_pos, rfl⟩

/-- Feistel-dispatched Phase 1 of compacted `delete` (`¬ReadsWidth`):
`d = ((cp, (metaBase, itemBase)), (u, h_q))`, returning `(((found, j_del), phys_del), q_last)`. -/
def compDeletePrepWithHashGenProg :
    (CompParams × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ)
  | ((cp, (metaBase, itemBase)), (u, h_q)) => do
    let c ← compFeistelCoordsProg (cp, (u, h_q))
    compDeletePrepBodyGenProg (((cp, (metaBase, itemBase)), c.1), c.2)

theorem realizesBounded_compDeletePrepWithHashGen :
    RealizesBounded .exact compDeletePrepWithHashGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      CompQueryWithHashPre (fun _ _ => 0) := by
  have hfc := realizesBounded_compFeistelCoords
  have hdp := realizesBounded_compDeletePrepBodyGen
  realize
  all_goals (
    rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨u, h_q⟩⟩
    obtain ⟨hfc_pre, hsb_pre⟩ := h)
  · exact hfc_pre
  · rw [clientState_compFeistelCoordsProg]
    exact hsb_pre

theorem validProg_compDeletePrepWithHashGen {w : ℕ}
    {d : (CompParams × (ℕ × ℕ)) × (ℕ × ℕ)} {s : Memory.State}
    (h : CompQueryWithHashPre w d s) :
    ValidProg w 0 s (compDeletePrepWithHashGenProg d) := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨u, h_q⟩⟩
  dsimp only [compDeletePrepWithHashGenProg]
  valid_prog [validProg_compFeistelCoords _ s, validProg_compDeletePrepBodyGen h.2]
    with [clientState_compFeistelCoordsProg]

/-- Execution specification of `compDeletePrepWithHashGenProg` coupled to `deletePrepProg` at the
extracted Feistel coordinates `(b, q, m)`. -/
theorem compDeletePrepWithHashGenProg_spec
    {metaBase itemBase U V w N m_items u h_q : ℕ} {L : List ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : feistelBucket (bucketBits N) (fun _ => h_q) u < numBuckets N)
    (hm : h_q >>> bucketBits N < numMicroPerBucket N)
    (hchain : IsDLChain N
      (lmHead N (compLmAt metaBase U w N s.mem)
        (feistelBucket (bucketBits N) (fun _ => h_q) u) (h_q >>> bucketBits N))
      (lmPrev N (compLmAt metaBase U w N s.mem) (feistelBucket (bucketBits N) (fun _ => h_q) u))
      (lmNext N (compLmAt metaBase U w N s.mem) (feistelBucket (bucketBits N) (fun _ => h_q) u)) L)
    (hc_lt : ∀ j ∈ L,
      j < bCount N (compGmAt metaBase U w N s.mem)
        (feistelBucket (bucketBits N) (fun _ => h_q) u)) :
    let b := feistelBucket (bucketBits N) (fun _ => h_q) u
    let q := keyQuotient (bucketBits N) u
    let m := h_q >>> bucketBits N
    let gm := compGmAt metaBase U w N s.mem
    let prog := compDeletePrepWithHashGenProg
      ((mkCompParams U V w N, (metaBase, itemBase)), (u, h_q))
    let prog_fix := deletePrepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      (((0, b), q), m)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s_fix prog_fix ∧
    memoryCost prog s ≤ 20 + 12 * L.length + 10 * (bCount N gm b - effBucketCap N) := by
  intro b q m gm prog prog_fix
  obtain ⟨hst_dp, hres_dp, hcost_dp⟩ := compDeletePrepBodyGenProg_spec (q_target := q)
    henv hcpl hslot hm_items hb hm hchain hc_lt
  have hc_res := clientResult_compFeistelCoordsProg U V w N u h_q s
  dsimp only [prog, compDeletePrepWithHashGenProg]
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, clientState_compFeistelCoordsProg, hc_res]
    exact hst_dp
  · rw [StateTransitionSpec.clientResult_bind, clientState_compFeistelCoordsProg, hc_res]
    exact hres_dp
  · prog_cost [clientState_compFeistelCoordsProg, memoryCost_compFeistelCoordsProg, hc_res]
    simpa only [zero_add] using hcost_dp

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
