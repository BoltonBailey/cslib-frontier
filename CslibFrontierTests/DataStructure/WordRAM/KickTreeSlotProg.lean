/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.BucketRouterProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildBaseProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SlotDecodeProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Closed Non-Vacuity Tests for `KickTree` Slot, Level-Table, and Zone-2 Pool Subroutines

Exercises the five `WordRAM.KickTree` modules `LevelTabsProg`, `Z2PoolProg`, `BucketRouterProg`,
`SlotPayloadProg`, and `SlotDecodeProg` ([BenderFarachColtonKuszmaulKuszmaulLiu2022],
`arXiv:2111.00602v2`, Sections 3.1, 4.1–4.3, and 5.1–5.3) on the shared canonical large-regime
arena from `SaltBuildEnv.exists_init_witness` (`c = 1`, `U = V = n_max = kickThreshold 1`,
`w = 2 * bMinKick 1 + 100`, `base = 0`):

* `test_levelTabs_k2`: re-runs `framedTriple_initLevelTabsGen` at `k = 2` on the initialized
  Four-Russians arena (reusing `frp_allRegion_bounds_mkSlotPayloadCtx` and `ltp_packedWords_le`
  for `AuxRegion 1` disjointness) and instantiates `framedTriple_readCubbyDepthGen`,
  `framedTriple_readCubbyOptBinSizeGen`, and `framedTriple_cubbyDepthCapGen`.
* `test_z2Pool_quota_and_push`: instantiates `z2HasSlotQuotaGenProg_framedTriple` (returning `1`)
  and `allocPushZ2SlotGenProg_framedTriple` (pushing `sPref = 5` into cubby `0`) on a zeroed
  `mkSlotRouterCtx` arena with `0 < z2Cap`.
* `test_bucketRouter_pop_and_unlink`: chains `allocPushZ2SlotGenProg_framedTriple` into
  `popZ2HeadGenProg_framedTriple` (both the non-empty `some (z₀, 5)` and empty `none` branches)
  and `unlinkFreeZ2SlotGenProg_framedTriple`.
* `test_slotPayload_empty`: inhabits `SlotPayloadPre`, `Memory.WellFormed`, `FRTablesRep`,
  `LevelTabsRep` (`k = 1`), and empty `coVBA`/`offVBA` `VarBitArrayRep` on `mkSlotPayloadCtx`, and
  instantiates `readSlotEKGenProg_framedTriple` and `checkSlotMatchGenProg_framedTriple` at
  unoccupied slot `0`.
* `test_slotDecode_empty`: inhabits `SlotDecodeWitness` and `Memory.WellFormed` and instantiates
  `decodeOccupiedSlotGenProg_framedTriple` at unoccupied slot `0` (returning `none`).

These are source-level `Memory.FramedTriple` checks. They do not invoke native compiled execution,
and the `SlotPayloadProg` and `SlotDecodeProg` checks exercise only the unoccupied `occ = 0` slot
(`initFRTablesGenProg` is invoked inside `SaltBuildEnv.exists_init_witness`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeSlotProg

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Finset

private theorem arena_n_lt {n w : ℕ} (hn_eq : kickThreshold 1 = n)
    (hw_eq : 2 * bMinKick 1 + 100 = w) : n < 2 ^ w := by
  rw [← hn_eq, ← hw_eq]
  exact Nat.pow_lt_pow_right Nat.one_lt_two (show bMinKick 1 < 2 * bMinKick 1 + 100 by omega)

private theorem arena_cubbies_pos {n : ℕ} (hth : kickThreshold 1 ≤ n) : 0 < totalCubbies n :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))

/-- Shared initialized canonical large-regime arena from `SaltBuildEnv.exists_init_witness` on
all-zero initial memory, with `SlotPayloadPre` and unoccupied slot `0`. -/
private theorem exists_init_slot_arena {n w : ℕ} (hn_eq : kickThreshold 1 = n)
    (hw_eq : 2 * bMinKick 1 + 100 = w) :
    let p := largeParams 1 n n w 1 n
    let pcx := mkSlotPayloadCtx 1 n n w 1 n 0
    let co0 : ℕ → MiniArray ℕ pcx.dims.coDepthG := fun _ => MiniArray.init 0
    let off0 : ℕ → MiniArray ℕ pcx.dims.baseG := fun _ => MiniArray.init 0
    ∃ s : Memory.State,
      Memory.WellFormed w s ∧
      0 + totalSpace p ≤ s.frontier ∧
      Fits w (0 + totalSpace p) ∧
      SlotPayloadPre w pcx s ∧
      FRTablesRep pcx.frp s.mem ∧
      LevelTabsRep pcx.ltp 1 s.mem ∧
      VarBitArrayRep pcx.coVBA co0 s.mem ∧
      VarBitArrayRep pcx.offVBA off0 s.mem ∧
      SeedPrefixRep 0 1 n w n 32 (extractSeedPrefix 0 1 n w n 32 (fun _ => 0)) s.mem ∧
      slotRecordAt pcx 1 s.mem co0 off0 0 = none := by
  intro p pcx co0 off0
  have hn := arena_n_lt hn_eq hw_eq
  have hwit := SaltBuildEnv.exists_init_witness (fun _ => 0)
    (fun _ => Nat.two_pow_pos _) (fun _ _ => rfl)
  rw [hw_eq, hn_eq] at hwit
  obtain ⟨s, hwf, hfr, hfr_r, hlvl, hco, hoff, _, hseeds, hclr⟩ := hwit
  have hfr0 : 0 + totalSpace (largeParams 1 n n w 1 n) ≤ s.frontier := by
    rw [Nat.zero_add, hfr]
  have hfit : Fits w (0 + totalSpace (largeParams 1 n n w 1 n)) :=
    lt_of_le_of_lt hfr0 hwf.frontier_fits
  have hpay : SlotPayloadPre w (mkSlotPayloadCtx 1 n n w 1 n 0) s :=
    slotPayloadPre_mkSlotPayloadCtx (c := 1) (U := n) (V := n) (k := 1) (n_max := n)
      hn_eq.le hn hn.le hn.le hfit hfr0
  have hocc0 : readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w s.mem 0 = 0 := by
    dsimp only [pcx, mkSlotPayloadCtx, mkSlotRouterCtx]
    have hwo : wordOffset 1 w 0 = 0 := by
      rw [wordOffset, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_div]
    have h4_occ : offAuxRegion 1 w n 4 ≤ offOcc (largeParams 1 n n w 1 n) :=
      (offAuxRegion_mono (by decide : 4 ≤ 32)).trans
        (show offAuxRegion 1 w n 32 ≤ offOcc (largeParams 1 n n w 1 n) from
          (Nat.le_add_right (largeParams 1 n n w 1 n).hSpace
            (quotWords (largeParams 1 n n w 1 n))).trans
            (Nat.le_add_right (offVal (largeParams 1 n n w 1 n))
              (valWords (largeParams 1 n n w 1 n))))
    have hocc_hi : offOcc (largeParams 1 n n w 1 n) + 2 ≤ totalSpace (largeParams 1 n n w 1 n) :=
      (Nat.add_le_add_left (show 2 ≤ occWords (largeParams 1 n n w 1 n) from
        Nat.le_add_left 2 _) _).trans (occ_end_le_totalSpace (largeParams 1 n n w 1 n))
    have hz {x : ℕ} (hlo : offOcc (largeParams 1 n n w 1 n) ≤ x)
        (hhi : x < offOcc (largeParams 1 n n w 1 n) + 2) : s.mem x = 0 :=
      hclr x (hhi.trans_le hocc_hi) (Or.inr (h4_occ.trans hlo))
    exact readPacked_zero (hz (by omega) (by omega)) (hz (by omega) (by omega))
  have hrec0 : slotRecordAt pcx 1 s.mem co0 off0 0 = none := by
    simp only [slotRecordAt, hocc0, ↓reduceIte, dite_eq_ite, ite_self]
  dsimp only [pcx] at hrec0
  dsimp only [p, pcx]
  exact ⟨s, hwf, hfr0, hfit, hpay, hfr_r, hlvl, hco, hoff, hseeds, hrec0⟩

/-- Shared zeroed canonical `mkSlotRouterCtx` arena with an empty `DListPoolRep`, positive cubby
count, `5 < 2 ^ (6 * rc.ell)`, and strictly positive Zone-2 capacity. -/
private theorem exists_empty_z2_arena {n w : ℕ} (hn_eq : kickThreshold 1 = n)
    (hw_eq : 2 * bMinKick 1 + 100 = w) :
    let rc := mkSlotRouterCtx 1 w n 0
    ∃ s : Memory.State,
      SlotRouterPre w rc s ∧ Memory.WellFormed w s ∧
      DListPoolRep rc.z2PoolCfg (fun _ => []) s.mem ∧
      0 < rc.numCubbies ∧ 5 < 2 ^ (6 * rc.ell) ∧
      #(activeNodes rc.numCubbies (fun _ => [])) < rc.z2Cap := by
  intro rc
  obtain ⟨s, hwf, _, _, hpay, _⟩ := exists_init_slot_arena hn_eq hw_eq
  have hrc := hpay.env.rcEnv
  have haAux := hpay.haAux
  dsimp only [mkSlotPayloadCtx] at hrc haAux
  let s₀ : Memory.State := ⟨fun _ => 0, s.frontier⟩
  set F := SuccinctWhp.numBucketsWhp n
  set L := FeistelQuotient.slabScale n
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hL_ge : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hn_eq.le
  have hL_pos : 0 < L := by omega
  have hFL12 : F * L ^ 12 ≤ n := numFac_mul_scale_pow12_le hn_eq.le
  have h8L2 : 8 * L ^ 2 ≤ L ^ 12 :=
    ((Nat.mul_le_mul_right (L ^ 2) (by omega : 8 ≤ L)).trans_eq
      ((Nat.mul_comm L (L ^ 2)).trans (Nat.pow_succ L 2).symm)).trans
      (Nat.pow_le_pow_right hL_pos (by decide : 3 ≤ 12))
  have hδ_pos : 0 < n / (F * (8 * L ^ 2)) :=
    Nat.div_pos ((Nat.mul_le_mul_left F h8L2).trans hFL12)
      (Nat.mul_pos hF_pos (Nat.mul_pos (by decide) (Nat.pow_pos hL_pos)))
  have hq_pos : 0 < n / F :=
    Nat.div_pos ((Nat.le_mul_of_pos_right F (Nat.pow_pos hL_pos)).trans hFL12) hF_pos
  have hcf_le : cubbiesPerFac n * cubbySize n ≤ n / F - 4 * (n / (F * (8 * L ^ 2))) :=
    Nat.div_mul_le_self (n / F - 4 * (n / (F * (8 * L ^ 2)))) (cubbySize n)
  have hcf_lt : cubbiesPerFac n * cubbySize n < n / F :=
    hcf_le.trans_lt (Nat.sub_lt hq_pos (Nat.mul_pos (by decide) hδ_pos))
  have hz1_lt : totalCubbies n * cubbySize n < n :=
    (Nat.mul_assoc F (cubbiesPerFac n) (cubbySize n)).trans_lt
      ((Nat.mul_lt_mul_of_pos_left hcf_lt hF_pos).trans_le (Nat.mul_div_le n F))
  have hact0 : activeNodes rc.numCubbies (fun _ => []) = ∅ := by
    ext x
    simp only [activeNodes, Finset.mem_biUnion, Finset.mem_range, List.toFinset_nil,
      Finset.notMem_empty, and_false, exists_false]
  have hell : 65 ≤ rc.ell := hrc.ell_ge
  dsimp only [rc] at hact0 hell ⊢
  refine ⟨s₀, ⟨hrc, haAux⟩, ⟨hwf.frontier_fits, fun _ => Nat.two_pow_pos _⟩,
    DListPoolRep.of_zero hrc.w_pos (fun _ _ => rfl), arena_cubbies_pos hn_eq.le,
    (by decide : 5 < 2 ^ 3).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)), ?_⟩
  rw [hact0, Finset.card_empty]
  exact Nat.sub_pos_of_lt hz1_lt

/-- Closed source-level non-vacuity check re-running `framedTriple_initLevelTabsGen` at `k = 2` on
the canonical `SaltBuildEnv.exists_init_witness` arena and exercising `readCubbyDepthGenProg`,
`readCubbyOptBinSizeGenProg`, and `cubbyDepthCapGenProg`. -/
theorem test_levelTabs_k2 :
    let n := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let ltp := (mkSlotPayloadCtx 1 n n w 1 n 0).ltp
    let P := BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth 2)
    ∃ t : Memory.State,
      LevelTabsPre w ltp t ∧ FRTablesRep ltp.frp t.mem ∧ LevelTabsRep ltp 2 t.mem ∧
      Memory.FramedTriple w t (readCubbyDepthGenProg ltp) 2 ∅
        (fun res s' => s' = t ∧ res = P.depth) ∧
      (∀ d : Fin (P.depth + 1),
        Memory.FramedTriple w t (readCubbyOptBinSizeGenProg (ltp, d.val)) 2 ∅
          (fun res s' => s' = t ∧ res = if d.val = 0 then 0 else P.binSize d)) ∧
      (∀ hx : Fin (2 ^ P.hashBits),
        Memory.FramedTriple w t (cubbyDepthCapGenProg ⟨ltp, (P.capHash hx).val⟩)
          (3 * P.depth + 2) ∅ (fun res s' => s' = t ∧ res = (P.depthCap hx).val)) := by
  generalize hn_eq : kickThreshold 1 = n
  generalize hw_eq : 2 * bMinKick 1 + 100 = w
  dsimp only
  obtain ⟨s, hwf, _, _, hpay, hfr_r, _⟩ := exists_init_slot_arena hn_eq hw_eq
  have hcub : 0 < (mkSlotPayloadCtx 1 n n w 1 n 0).rc.numCubbies := arena_cubbies_pos hn_eq.le
  obtain ⟨_, _, hltp_pre⟩ := vbaPre_of_pre hpay hcub
  have hdisj : Disjoint (mkSlotPayloadCtx 1 n n w 1 n 0).ltp.region
      (mkSlotPayloadCtx 1 n n w 1 n 0).ltp.frp.allRegion :=
    Set.disjoint_left.mpr fun a ha hfrp => by
      have hpw := ltp_packedWords_le hpay.env.rcEnv hcub
      dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx] at hpw
      dsimp only [mkSlotPayloadCtx, SlotPayloadCtx.ltp] at hfrp
      simp only [mkSlotPayloadCtx, SlotPayloadCtx.ltp, mkFRTablesParams,
        mkSlotRouterCtx, SlotRouterCtx.offReg, LevelTabsParams.region, Set.mem_Ico,
        offAuxRegion_add, Nat.zero_add] at ha
      have h12 := offAuxRegion_succ_le (c := 1) (w := w) (n_max := n) (by decide : 1 + 1 ≤ 2)
      rcases frp_allRegion_bounds_mkSlotPayloadCtx (c := 1) (w := w) (n_max := n)
        (base := 0) hn_eq.le (arena_n_lt hn_eq hw_eq) hfrp with hlo | hhi <;> omega
  obtain ⟨_, t, _, _, _, _, hlvl, hfr, _, hfr_r'⟩ :=
    (framedTriple_initLevelTabsGen (k := 2) hltp_pre hfr_r hwf hdisj).exists_eq
  obtain ⟨henv, hv, haL⟩ := hltp_pre
  have haL' := haL.trans_eq hfr.symm
  exact ⟨t, ⟨henv, hfr.symm ▸ hv, haL'⟩, hfr_r', hlvl,
    framedTriple_readCubbyDepthGen henv hlvl haL',
    fun d => framedTriple_readCubbyOptBinSizeGen henv hlvl haL' d,
    fun hx => framedTriple_cubbyDepthCapGen henv hlvl haL' hx⟩

/-- Closed source-level non-vacuity check exercising `z2HasSlotQuotaGenProg_framedTriple` and
`allocPushZ2SlotGenProg_framedTriple` on a zeroed canonical `mkSlotRouterCtx` arena. -/
theorem test_z2Pool_quota_and_push :
    let n := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let rc := mkSlotRouterCtx 1 w n 0
    ∃ s : Memory.State,
      SlotRouterPre w rc s ∧
      DListPoolRep rc.z2PoolCfg (fun _ => []) s.mem ∧
      Memory.FramedTriple w s (z2HasSlotQuotaGenProg rc) 2 ∅
        (fun r s' => r = 1 ∧ s' = s) ∧
      Memory.FramedTriple w s (allocPushZ2SlotGenProg ⟨rc, 0, 5⟩) 31
        (rc.z2PoolCfg.footprint ∪ rc.sPrefRegion)
        (fun z s' => z < rc.z2Cap ∧ z2SlotSPrefAt rc s'.mem z = 5) := by
  generalize hn_eq : kickThreshold 1 = n
  generalize hw_eq : 2 * bMinKick 1 + 100 = w
  dsimp only
  obtain ⟨s, hpre, hwf, hrep, hfc, hsPref_lt, hcap⟩ := exists_empty_z2_arena hn_eq hw_eq
  have hq := z2HasSlotQuotaGenProg_framedTriple hpre hrep
  have hp := allocPushZ2SlotGenProg_framedTriple hpre hwf hrep hfc hsPref_lt hcap
  exact ⟨s, hpre, hrep,
    hq.mono le_rfl fun _ _ ⟨hr, hs⟩ => ⟨hr.trans (ite_eq_left hcap), hs⟩,
    hp.mono le_rfl fun _ _ ⟨hz, _, hsp, _⟩ => ⟨hz, hsp⟩⟩

/-- Closed source-level non-vacuity check chaining `allocPushZ2SlotGenProg_framedTriple` into both
branches of `popZ2HeadGenProg_framedTriple` and `unlinkFreeZ2SlotGenProg_framedTriple` on a
zeroed canonical `mkSlotRouterCtx` arena. -/
theorem test_bucketRouter_pop_and_unlink :
    let n := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let rc := mkSlotRouterCtx 1 w n 0
    ∃ (s s₁ s₂ s₃ : Memory.State) (z₀ : ℕ),
      SlotRouterPre w rc s ∧ z₀ < rc.z2Cap ∧
      Memory.FramedTriple w s (allocPushZ2SlotGenProg ⟨rc, 0, 5⟩) 31
        (rc.z2PoolCfg.footprint ∪ rc.sPrefRegion)
        (fun z t => z = z₀ ∧ t = s₁) ∧
      Memory.FramedTriple w s₁ (popZ2HeadGenProg ⟨rc, 0⟩) 22 rc.z2PoolCfg.footprint
        (fun res t => res = some (z₀, 5) ∧ t = s₂) ∧
      Memory.FramedTriple w s₂ (popZ2HeadGenProg ⟨rc, 0⟩) 22 rc.z2PoolCfg.footprint
        (fun res t => res = none ∧ t = s₂) ∧
      Memory.FramedTriple w s₁ (unlinkFreeZ2SlotGenProg ⟨rc, z₀⟩) 20 rc.z2PoolCfg.footprint
        (fun _ t => t = s₃) := by
  generalize hn_eq : kickThreshold 1 = n
  generalize hw_eq : 2 * bMinKick 1 + 100 = w
  dsimp only
  obtain ⟨s, hpre, hwf, hrep, hfc, hsPref_lt, hcap⟩ := exists_empty_z2_arena hn_eq hw_eq
  obtain ⟨z₀, s₁, -, -, hpush, -, hz₀_cap, _, hz₀_sp, _, hrep₁, hfr₁, hwf₁⟩ :=
    (allocPushZ2SlotGenProg_framedTriple hpre hwf hrep hfc hsPref_lt hcap).exists_eq
  have hpre₁ : SlotRouterPre w (mkSlotRouterCtx 1 w n 0) s₁ :=
    ⟨hpre.1, hpre.2.trans_eq hfr₁.symm⟩
  have hpop_cons := popZ2HeadGenProg_framedTriple hpre₁ hwf₁ hrep₁ hfc
  rw [Function.update_self] at hpop_cons
  obtain ⟨r₂, s₂, -, -, hpop₁, -, hr₂, _, hrep₂, hfr₂, hwf₂⟩ := hpop_cons.exists_eq
  have hpop_nil := popZ2HeadGenProg_framedTriple ⟨hpre.1, hpre₁.2.trans_eq hfr₂.symm⟩
    hwf₂ hrep₂ hfc
  rw [Function.update_self] at hpop_nil
  obtain ⟨_, s₃, -, -, hunlink, -, _⟩ := (unlinkFreeZ2SlotGenProg_framedTriple hpre₁ hwf₁ hrep₁
    hfc (by
      rw [Function.update_self]
      exact List.mem_cons_self)).exists_eq
  exact ⟨s, s₁, s₂, s₃, z₀, hpre, hz₀_cap, hpush,
    hpop₁.mono le_rfl fun _ _ ⟨h1, h2⟩ => ⟨h1.trans (hz₀_sp ▸ hr₂), h2⟩,
    hpop_nil, hunlink.mono le_rfl fun _ _ ⟨_, ht⟩ => ht⟩

/-- Closed source-level non-vacuity check inhabiting `SlotPayloadPre` and `Memory.WellFormed` on
the canonical `SaltBuildEnv.exists_init_witness` arena (`k = 1`) and exercising
`readSlotEKGenProg_framedTriple` and `checkSlotMatchGenProg_framedTriple` at unoccupied slot
`0`. -/
theorem test_slotPayload_empty :
    let n := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let pcx := mkSlotPayloadCtx 1 n n w 1 n 0
    ∃ t : Memory.State,
      SlotPayloadPre w pcx t ∧ Memory.WellFormed w t ∧ FRTablesRep pcx.frp t.mem ∧
      LevelTabsRep pcx.ltp 1 t.mem ∧
      VarBitArrayRep pcx.coVBA (fun _ => MiniArray.init 0) t.mem ∧
      VarBitArrayRep pcx.offVBA (fun _ => MiniArray.init 0) t.mem ∧
      Memory.FramedTriple w t (readSlotEKGenProg (pcx, 0)) 32 ∅ (fun res s' =>
        s' = t ∧ res = SlotReadOut.ofRecord none ∧ res.val < 2 ^ pcx.arrs.valBits) ∧
      Memory.FramedTriple w t (checkSlotMatchGenProg ⟨pcx, 0, ⟨0, 0, 0, 0, 0⟩⟩) 32 ∅
        (fun res s' => s' = t ∧ res = none) := by
  generalize hn_eq : kickThreshold 1 = n
  generalize hw_eq : 2 * bMinKick 1 + 100 = w
  dsimp only
  obtain ⟨t, hwf, _, _, hpay, hfr_r, hlvl, hco, hoff, _, hrec0⟩ :=
    exists_init_slot_arena hn_eq hw_eq
  have hft1 := readSlotEKGenProg_framedTriple hpay hfr_r hlvl hco hoff (slot := 0)
  have hft2 := checkSlotMatchGenProg_framedTriple
    (d := ⟨mkSlotPayloadCtx 1 n n w 1 n 0, 0, ⟨0, 0, 0, 0, 0⟩⟩) hpay hfr_r hlvl hco hoff
  dsimp only at hft2
  rw [hrec0] at hft1 hft2
  exact ⟨t, hpay, hwf, hfr_r, hlvl, hco, hoff, hft1, hft2⟩

/-- Closed source-level non-vacuity check inhabiting `SlotDecodeWitness` and `Memory.WellFormed`
on the canonical `SaltBuildEnv.exists_init_witness` arena (`k = 1`) and exercising
`decodeOccupiedSlotGenProg_framedTriple` at unoccupied slot `0` (yielding `none`). -/
theorem test_slotDecode_empty :
    let n := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let pcx := mkSlotPayloadCtx 1 n n w 1 n 0
    ∃ s : Memory.State,
      SlotDecodeWitness w 1 n 1 n 0 ⟨pcx, mkQEnv 1 n w 1 n 0, 0⟩ s ∧
      Memory.WellFormed w s ∧
      Memory.FramedTriple w s
        (decodeOccupiedSlotGenProg ⟨pcx, mkQEnv 1 n w 1 n 0, 0⟩)
        (28 * singleEvalCost 1 + 64) ∅ (fun res t => res = none ∧ t = s) := by
  generalize hn_eq : kickThreshold 1 = n
  generalize hw_eq : 2 * bMinKick 1 + 100 = w
  dsimp only
  have hn := arena_n_lt hn_eq hw_eq
  obtain ⟨s, hwf, hfr0, hfit, hpay, hfr_r, hlvl, hco, hoff, hseeds, hrec0⟩ :=
    exists_init_slot_arena hn_eq hw_eq
  have hseeds_le := first32Seeds_le_totalSpace 1 n n w 1 n 0
  have hw : SlotDecodeWitness w 1 n 1 n 0
      ⟨mkSlotPayloadCtx 1 n n w 1 n 0, mkQEnv 1 n w 1 n 0, 0⟩ s :=
    ⟨hpay, hn_eq.le, hn, le_rfl, hn.le, lt_of_le_of_lt hseeds_le hfit, rfl, rfl, rfl, rfl, rfl⟩
  have hft := decodeOccupiedSlotGenProg_framedTriple hw (hseeds_le.trans hfr0) hseeds
    hfr_r hlvl hco hoff
  rw [hrec0] at hft
  exact ⟨s, hw, hwf, hft.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSlotProg

end
