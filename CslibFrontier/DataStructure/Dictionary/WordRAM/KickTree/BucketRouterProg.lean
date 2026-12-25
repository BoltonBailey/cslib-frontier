/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2PoolProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Zone-2 Spillover Unlinking and LIFO Head Pop Subroutines

This module implements `O(1)` deterministic Zone-2 slot unlinking (`unlinkFreeZ2SlotGenProg`) and
LIFO head-popping (`popZ2HeadGenProg`, used when refilling a deleted Zone-1 slot from a cubby's
Zone-2 spillover list) for the large-capacity quotiented `k`-kick tree by lifting
`IntrusiveDListPool.isEmptyProg`, `IntrusiveDListPool.popFrontProg`, and
`IntrusiveDListPool.removeProg` onto `SlotRouterCtx`
([BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Sections 4.3 and 5.2).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.Z2NodeInput`: 9-word `(rc, z)` input record
  and `WordEncoding` instance for `unlinkFreeZ2SlotGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.Z2CubbyInput`: 9-word `(rc, fc)` input record
  and `WordEncoding` instance for `popZ2HeadGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.unlinkFreeZ2SlotGenProg`: width-free `O(1)`
  Zone-2 slot unlinking and freelist return subroutine.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.popZ2HeadGenProg`: width-free `O(1)` LIFO
  head-popping subroutine returning `Option (ℕ × ℕ)` (`some (z, sPref)` or `none`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_unlinkFreeZ2SlotGen`,
  `realizes_popZ2HeadGen`: uniform parameter-free `Realizes .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.unlinkFreeZ2SlotGenProg_framedTriple`,
  `popZ2HeadGenProg_framedTriple`: `O(1)` `Memory.FramedTriple` cost-bound and
  `DListPoolRep`-preservation specifications over `rc.z2PoolCfg.footprint`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool

/-- Input record `(rc, z)` for `unlinkFreeZ2SlotGenProg`. -/
structure Z2NodeInput where
  /-- Slot-router runtime context. -/
  rc : SlotRouterCtx
  /-- Zone-2 spillover slot index `z < rc.z2Cap`. -/
  z : ℕ
deriving Repr, DecidableEq

/-- Explicit 9-word encoding of `Z2NodeInput`. -/
word_enc_structure z2NodeInputWords : Z2NodeInput where
  rc : slotRouterCtxWords,
  z : wordWords

instance : WordEncoding Z2NodeInput := ⟨9, z2NodeInputWords⟩

/-- Input record `(rc, fc)` for `popZ2HeadGenProg`. -/
structure Z2CubbyInput where
  /-- Slot-router runtime context. -/
  rc : SlotRouterCtx
  /-- Owning cubby index `fc < rc.numCubbies`. -/
  fc : ℕ
deriving Repr, DecidableEq

/-- Explicit 9-word encoding of `Z2CubbyInput`. -/
word_enc_structure z2CubbyInputWords : Z2CubbyInput where
  rc : slotRouterCtxWords,
  fc : wordWords

instance : WordEncoding Z2CubbyInput := ⟨9, z2CubbyInputWords⟩

/-- `O(1)` Word-RAM subroutine unlinking an active Zone-2 slot `d.z < d.rc.z2Cap` from its
cubby's doubly-linked list and returning `d.z` to the `PoolInv` freelist. -/
def unlinkFreeZ2SlotGenProg (d : Z2NodeInput) : Memory.Prog Unit := do
  let cfg ← z2PoolCfgProg d.rc
  let _ ← removeProg ⟨cfg, d.z⟩
  pure ()

/-- Uniform parameter-free `Realizes .exact` certificate for `unlinkFreeZ2SlotGenProg`. -/
theorem realizes_unlinkFreeZ2SlotGen :
    Realizes .exact unlinkFreeZ2SlotGenProg z2NodeInputWords WordEncoding.encode
      (fun w d _ => SlotRouterEnv w d.rc) (fun _ _ => 0) := by
  unfold unlinkFreeZ2SlotGenProg
  realize [realizes_z2PoolCfg, realizes_removeProg]
  all_goals first
    | exact h
    | (rw [clientResult_z2PoolCfg]
       exact h.dListPoolEnv)

/-- Framed specification of `unlinkFreeZ2SlotGenProg`: unlinks active slot `z ∈ z2Lists fc`
(`fc < rc.numCubbies`), returns `z` to the freelist, preserves `s.frontier` and
`Memory.WellFormed w`, and updates `DListPoolRep rc.z2PoolCfg` in cost at most `20` within
`rc.z2PoolCfg.footprint`. -/
theorem unlinkFreeZ2SlotGenProg_framedTriple {w : ℕ} {rc : SlotRouterCtx}
    {z2Lists : ℕ → List ℕ} {s : Memory.State} (hpre : SlotRouterPre w rc s)
    (hwf : Memory.WellFormed w s) (hrep : DListPoolRep rc.z2PoolCfg z2Lists s.mem)
    {fc z : ℕ} (hfc : fc < rc.numCubbies) (hz : z ∈ z2Lists fc) :
    Memory.FramedTriple w s (unlinkFreeZ2SlotGenProg ⟨rc, z⟩) 20 rc.z2PoolCfg.footprint
      fun _ s' =>
        DListPoolRep rc.z2PoolCfg (Function.update z2Lists fc ((z2Lists fc).erase z)) s'.mem ∧
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  have hcfg : Memory.FramedTriple w s (z2PoolCfgProg rc) 0 ∅ fun res s' =>
      res = rc.z2PoolCfg ∧ s' = s := framedTriple_z2PoolCfg
  obtain ⟨_, s₁, -, -, hrem, -, -, hrep₁, hfr₁, hwf₁⟩ :=
    (framedTriple_removeProg (a := ⟨rc.z2PoolCfg, z⟩) hpre.1.dListPoolEnv hwf
      hpre.allocated hrep hfc hz).exists_eq
  unfold unlinkFreeZ2SlotGenProg
  dsimp only
  rw [← Set.empty_union rc.z2PoolCfg.footprint, show (20 : ℕ) = 0 + (20 + 0) by rfl]
  refine Memory.FramedTriple.bind (hcfg.mono le_rfl fun _ _ ⟨hcfg_eq, ht₁⟩ => ?_)
  rw [hcfg_eq, ht₁]
  exact Memory.FramedTriple.bind_same (hrem.mono le_rfl fun _ _ ⟨_, ht₂⟩ => by
    rw [ht₂]
    exact Memory.FramedTriple.pure ⟨hrep₁, hfr₁, hwf₁⟩)

/-- `O(1)` Word-RAM subroutine popping the head `(z, sPref)` of cubby `d.fc`'s Zone-2 spillover
list (`none` if empty) for LIFO Zone-1 deletion refill. -/
def popZ2HeadGenProg (d : Z2CubbyInput) : Memory.Prog (Option (ℕ × ℕ)) := do
  let rc := d.rc
  let cfg ← z2PoolCfgProg rc
  let empty ← isEmptyProg ⟨cfg, d.fc⟩
  if empty = 1 then pure none
  else
    let z ← popFrontProg ⟨cfg, d.fc⟩
    if z < cfg.cap then do
      let off23 ← pure (rc.offAux0 + 23 * rc.regWords)
      let sPref ← readPackedGenProg (((rc.base, off23), (6 * rc.ell, rc.w)), z)
      pure (some (z, sPref))
    else pure none

/-- Uniform parameter-free `Realizes .exact` certificate for `popZ2HeadGenProg`. -/
theorem realizes_popZ2HeadGen :
    Realizes .exact popZ2HeadGenProg z2CubbyInputWords WordEncoding.encode
      (fun w d _ => SlotRouterEnv w d.rc) (fun _ _ => 0) := by
  unfold popZ2HeadGenProg
  realize [realizes_z2PoolCfg, realizes_isEmptyProg, realizes_popFrontProg, realizes_readPackedGen]
  all_goals (
    have henv := h
    have hw := h.w_pos
    have hEq := h.w_eq
    have h16e := h.ell16_lt
    have h64 := h.offAux0_ge
    have hfitA := h.auxEnd_fits
    have hr23 := h.reg_z2Cap_6e
    have hz2_lt : d.rc.z2Cap < 2 ^ d.rc.w :=
      ((Nat.sub_le _ _).trans_lt h.nMax_lt).trans_le
        (Nat.pow_le_pow_right two_pos (h.w_eq ▸ h.ptrB_le))
    simp only [clientResult_z2PoolCfg, SlotRouterCtx.z2PoolCfg, Fits] at *
    subst hEq
    have hw_lt : d.rc.w < 2 ^ d.rc.w := Nat.lt_two_pow_self)
  all_goals first
    | exact henv
    | exact henv.dListPoolEnv
    | (refine ⟨d.rc.z2Cap, rfl, hw, by omega, by assumption, ?_⟩
       omega)
    | omega

private theorem popZ2HeadGenProg_cons_ft {w : ℕ} {rc : SlotRouterCtx}
    {z2Lists : ℕ → List ℕ} {s sₑ : Memory.State} {fc z rₑ : ℕ} {zs : List ℕ}
    (hpre : SlotRouterPre w rc s) (hwf : Memory.WellFormed w s)
    (hrep : DListPoolRep rc.z2PoolCfg z2Lists s.mem)
    (he : Memory.FramedTriple w s (isEmptyProg ⟨rc.z2PoolCfg, fc⟩) 2 ∅
      fun r t => r = rₑ ∧ t = sₑ) (hrₑ_ne : rₑ ≠ 1) (hsₑ : sₑ = s)
    (hfc : fc < rc.numCubbies) (hL : z2Lists fc = z :: zs) :
    Memory.FramedTriple w s (popZ2HeadGenProg ⟨rc, fc⟩) 22 rc.z2PoolCfg.footprint
      fun res s' =>
        res = some (z, z2SlotSPrefAt rc s.mem z) ∧ z < rc.z2Cap ∧
        DListPoolRep rc.z2PoolCfg (Function.update z2Lists fc zs) s'.mem ∧
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  have henv := hpre.1
  have hEq := henv.w_eq
  subst hEq
  have hw := henv.w_pos
  have hz_cap : z < rc.z2Cap := ((hrep.2.1 fc hfc).2.2 z (hL ▸ List.mem_cons_self)).1
  have hcfg : Memory.FramedTriple rc.w s (z2PoolCfgProg rc) 0 ∅ fun res s' =>
      res = rc.z2PoolCfg ∧ s' = s := framedTriple_z2PoolCfg
  obtain ⟨z', s₁, -, -, hpop, hmod₁, hz_eq, hrep₁, hfr₁, hwf₁⟩ :=
    (framedTriple_popFrontProg (a := ⟨rc.z2PoolCfg, fc⟩) henv.dListPoolEnv hwf
      hpre.allocated hrep hfc hL).exists_eq
  have ha23 : rc.base + rc.offReg 23 + packedWords rc.z2Cap (6 * rc.ell) rc.w ≤ s₁.frontier := by
    have hfa := hpre.2
    have hr23 := henv.reg_z2Cap_6e
    unfold SlotRouterCtx.offReg
    omega
  have hr_sp := framedTriple_readPackedGen (N := rc.z2Cap) (idx := z) (s := s₁) hw hz_cap ha23
  have hsPref_eq : z2SlotSPrefAt rc s₁.mem z = z2SlotSPrefAt rc s.mem z :=
    readPacked_congr hw (fun a ha =>
      hmod₁.mem_eq_of_not_mem (by
          have ha_lt := ha.2
          have := hpre.2
          unfold SlotRouterCtx.offReg at ha_lt
          omega)
        fun hfp => sPrefRegion_disjoint_z2PoolCfg henv ha hfp) hz_cap
  unfold popZ2HeadGenProg
  dsimp only
  simp only [pure_bind]
  rw [← Set.union_empty rc.z2PoolCfg.footprint,
    ← Set.empty_union (rc.z2PoolCfg.footprint ∪ ∅),
    ← Set.empty_union (∅ ∪ (rc.z2PoolCfg.footprint ∪ ∅)),
    show (22 : ℕ) = 0 + (2 + (18 + (2 + 0))) by rfl]
  refine Memory.FramedTriple.bind (hcfg.mono le_rfl fun _ _ ⟨hcfg_eq, ht₁⟩ => ?_)
  rw [hcfg_eq, ht₁]
  refine Memory.FramedTriple.bind (he.mono le_rfl fun _ _ ⟨hr_eq, ht₂⟩ => ?_)
  rw [hr_eq, ht₂, hsₑ, ite_eq_right hrₑ_ne]
  refine Memory.FramedTriple.bind (hpop.mono le_rfl fun _ _ ⟨hz', ht₃⟩ => ?_)
  rw [hz', ht₃, hz_eq, ite_eq_left (show z < rc.z2PoolCfg.cap from hz_cap)]
  exact Memory.FramedTriple.bind_same (hr_sp.mono le_rfl fun _ _ ⟨hsp_eq, ht₄⟩ => by
    rw [hsp_eq, ht₄]
    exact Memory.FramedTriple.pure ⟨hsPref_eq ▸ rfl, hz_cap, hrep₁, hfr₁, hwf₁⟩)

/-- Framed specification of `popZ2HeadGenProg`: when `z2Lists fc = []`, returns `none` and leaves
`s` unchanged; when `z2Lists fc = z :: zs`, pops `z` back to the freelist, returns
`some (z, z2SlotSPrefAt rc s.mem z)`, preserves `s.frontier` and `Memory.WellFormed w`, and updates
`DListPoolRep rc.z2PoolCfg` in cost at most `22` within `rc.z2PoolCfg.footprint`. -/
theorem popZ2HeadGenProg_framedTriple {w : ℕ} {rc : SlotRouterCtx}
    {z2Lists : ℕ → List ℕ} {s : Memory.State} (hpre : SlotRouterPre w rc s)
    (hwf : Memory.WellFormed w s) (hrep : DListPoolRep rc.z2PoolCfg z2Lists s.mem)
    {fc : ℕ} (hfc : fc < rc.numCubbies) :
    Memory.FramedTriple w s (popZ2HeadGenProg ⟨rc, fc⟩) 22 rc.z2PoolCfg.footprint
      fun res s' =>
        match z2Lists fc with
        | [] => res = none ∧ s' = s
        | z :: zs =>
          res = some (z, z2SlotSPrefAt rc s.mem z) ∧ z < rc.z2Cap ∧
          DListPoolRep rc.z2PoolCfg (Function.update z2Lists fc zs) s'.mem ∧
          s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  obtain ⟨rₑ, sₑ, -, -, he, -, hrₑ, hsₑ⟩ :=
    (framedTriple_isEmptyProg (a := ⟨rc.z2PoolCfg, fc⟩) hpre.1.dListPoolEnv hpre.allocated
      hrep hfc).exists_eq
  cases hL : z2Lists fc with
  | nil =>
    have hcfg : Memory.FramedTriple w s (z2PoolCfgProg rc) 0 ∅ fun res s' =>
        res = rc.z2PoolCfg ∧ s' = s := framedTriple_z2PoolCfg
    have hrₑ_eq : rₑ = 1 := by
      rw [hrₑ, hL]
      rfl
    suffices hmain : Memory.FramedTriple w s (popZ2HeadGenProg ⟨rc, fc⟩) 2 ∅
        fun res s' => res = none ∧ s' = s from
      (hmain.mono (by omega) fun _ _ h => h).frame_mono (Set.empty_subset _)
    unfold popZ2HeadGenProg
    dsimp only
    rw [← Set.empty_union (∅ : Set ℕ), show (2 : ℕ) = 0 + (2 + 0) by rfl]
    refine Memory.FramedTriple.bind (hcfg.mono le_rfl fun _ _ ⟨hcfg_eq, ht₁⟩ => ?_)
    rw [hcfg_eq, ht₁]
    exact Memory.FramedTriple.bind_same (he.mono le_rfl fun _ _ ⟨hr_eq, ht₂⟩ => by
      rw [hr_eq, ht₂, hsₑ, ite_eq_left hrₑ_eq]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩)
  | cons z zs =>
    have hrₑ_ne : rₑ ≠ 1 := by
      rw [hL] at hrₑ
      simp only [List.cons_ne_nil, ↓reduceIte] at hrₑ
      omega
    exact popZ2HeadGenProg_cons_ft hpre hwf hrep he hrₑ_ne hsₑ hfc hL

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
