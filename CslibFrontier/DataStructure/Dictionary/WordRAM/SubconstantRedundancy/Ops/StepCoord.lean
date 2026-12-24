/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.RouteZero
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Global Inverse `1 → 0` and Bidirectional Edge `m ↔ m + 1` Coordinate Programs

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.1 and Section 5.6). Extends `Ops.RouteZeroProg` and `Ops.RouteZero` with the inverse
level `1 → 0` router, runtime `LevelDesc`-driven edge parameter builder, and global bidirectional
edge `m ↔ m + 1` coordinate steps over `LevelCoordWord`, `DescLookupEnv`, and `TreeMemRep`:

1. **Canonical scratch-only postcondition (`CanonicalCoordPost`)**: named `Prop` postcondition
   bundling exact coordinate agreement, frontier preservation, `Memory.WellFormed`, `TreeMemRep`,
   and `rootForestPot` preservation.
2. **Inverse level `1 → 0` routing (`routeOneZeroInvGenProg`)**: composes `buildPrimZeroOneGenProg`
   with `coordOneToPrimZeroGenProg`, certified with `RouteOneZeroInvPre`,
   `realizes_routeOneZeroInvGen` (`Realizes .exact`), and canonical `routeOneZeroInv_spec` under
   `U ≤ 2 ^ w` (without requiring `V ≤ 2 ^ w`).
3. **Runtime edge parameter builder (`buildEdgeStepCoordGenProg`)**: reads `LevelDesc` rows `m`
   and `m + 1` via `readLevelDescGenProg` and assembles `StepCoordParams` via
   `buildStepCoordGenProg` (`cost ≤ 96`, frame `∅`), certified with `BuildEdgeStepCoordPre`,
   `buildEdgeStepCoord_framedTriple`, `realizes_buildEdgeStepCoordGen`, and
   `buildEdgeStepCoord_canonical_spec`.
4. **Global bidirectional edge steps (`EdgeStepArg`, `stepGlobalCoordFwdGenProg`,
   `stepGlobalCoordInvGenProg`)**: composes `buildEdgeStepCoordGenProg` with `stepCoordFwdGenProg`
   and `stepCoordInvGenProg` over the `13`-word `EdgeStepArg` record, with `Realizes .exact`
   certificates and canonical `Memory.FramedTriple` specs (`stepGlobalCoordFwd_spec`,
   `stepGlobalCoordInv_spec`) under `U ≤ 2 ^ w`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.CanonicalCoordPost`: named
  postcondition structure preserved by canonical scratch-only coordinate-routing programs.
* `routeOneZeroInvGenProg`, `RouteOneZeroInvPre`: inverse level `1 → 0` coordinate router and
  safety precondition.
* `buildEdgeStepCoordGenProg`, `BuildEdgeStepCoordPre`: `LevelDesc`-driven `StepCoordParams`
  builder for edge `m ↔ m + 1` and its safety precondition.
* `EdgeStepArg`, `encEdgeStepArg`, `stepGlobalCoordFwdGenProg`, `StepGlobalCoordFwdPre`,
  `stepGlobalCoordInvGenProg`, `StepGlobalCoordInvPre`: `13`-word edge-step argument record and
  global forward/inverse edge coordinate programs and safety domains.

## Main results

* `seedBound_le_forestBitOff`: every canonical per-node primary seed slice ends at or before
  `forestBitOffOf P`.
* `realizes_routeOneZeroInvGen`, `routeOneZeroInv_spec`: parameter-free `Realizes .exact`
  certificate and canonical framed refinement for `routeOneZeroInvGenProg`.
* `buildEdgeStepCoord_framedTriple`, `realizes_buildEdgeStepCoordGen`,
  `buildEdgeStepCoord_raw_spec`, `buildEdgeStepCoord_canonical_spec`: framed specification,
  `Realizes .exact` certificate, and canonical `mkStepCoordParams` recovery (from
  `LevelDescTableRep` and from `TreeMemRep`) for `buildEdgeStepCoordGenProg`.
* `memoryCost_stepGlobalCoordFwd_pos`, `realizes_stepGlobalCoordFwdGen`,
  `stepGlobalCoordFwd_raw_spec`, `stepGlobalCoordFwd_spec`, `memoryCost_stepGlobalCoordInv_pos`,
  `realizes_stepGlobalCoordInvGen`, `stepGlobalCoordInv_raw_spec`, `stepGlobalCoordInv_spec`:
  positive memory-cost bounds, parameter-free `Realizes .exact` certificates, and canonical framed
  refinements (raw seed-only and `TreeMemRep`) for `stepGlobalCoordFwdGenProg` and
  `stepGlobalCoordInvGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg

/-! ## Section 1: Shared Canonical Postcondition and Scratch Framing Helpers -/

/-- Postcondition preserved by canonical scratch-only coordinate-routing steps on `TreeMemRep`:
exact output `expected`, frontier preservation, `Memory.WellFormed`, `TreeMemRep`, and
`rootForestPot` preservation. -/
structure CanonicalCoordPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (s : Memory.State) {α : Type}
    (expected : α) (res : α) (s' : Memory.State) : Prop where
  /-- Returned coordinate matches the pure specification. -/
  result_eq : res = expected
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Canonical tree memory representation is preserved. -/
  rep : TreeMemRep h w base scheme st padCard s'.mem
  /-- Root-forest potential is preserved. -/
  pot_eq : rootForestPot (canonicalTreeLayout h w base).fe s'.mem =
    rootForestPot (canonicalTreeLayout h w base).fe s.mem

/-- Every canonical primary-bank node hash-seed slice fits inside `forestBitOffOf P`. -/
theorem seedBound_le_forestBitOff {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    seedBaseOffOf (canonicalSchedule h) ℓ +
      u.val * (canonicalSchedule h).nodeHashSeedBits ℓ +
      (canonicalSchedule h).nodeHashSeedBits ℓ ≤
      forestBitOffOf (canonicalSchedule h) :=
  (canonical_seedBound h hℓ u).1.trans
    ((Nat.le_add_right _ _).trans
      (workTmpHdrOffOf_add_leafHdrBits_lt_forestBitOffOf (canonicalSchedule h)).le)

private theorem routerScratch_sub_Ico {U V n R p_min q_min p_max q_max w base ℓ off : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hrdy : SeedEvalReady (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.sc.clmulBase base (canonicalSchedule h).cap s)
    (hℓ : ℓ < (canonicalSchedule h).depth) :
    RouterEvalProg.routerScratchSet w (mkRouterEvalParams (canonicalSchedule h) ℓ w
      (canonicalTreeLayout h w base).mm.streamBase off
      (canonicalTreeLayout h w base).dfs.sc.clmulBase base (canonicalSchedule h).cap) ⊆
    Set.Ico base (base + scratchWords (canonicalSchedule h) w) := by
  dsimp only [RouterEvalProg.routerScratchSet, mkRouterEvalParams]
  by_cases hdt : (canonicalSchedule h).usesDoubleTabRouter ℓ
  · simp only [hdt, ↓reduceIte, Set.empty_subset]
  · simp only [hdt, ↓reduceIte, zero_ne_one]
    exact canonical_scratchSafe_sub rfl (hrdy.hrouter_tri_ready ℓ hℓ hdt)

private theorem lift_canonical_coord_step
    {U V n R p_min q_min p_max q_max w base padCard c : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    {β : Type} {prog : Memory.Prog β} {expected : β}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hft : Memory.FramedTriple w s prog c
      (Set.Ico base (base + scratchWords (canonicalSchedule h) w))
      (SeedEvalPost (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
        (canonicalTreeLayout h w base).mm.streamBase
        (canonicalTreeLayout h w base).dfs.sc.clmulBase base (canonicalSchedule h).cap s
        expected)) :
    Memory.FramedTriple w s prog c
      (Set.Ico base (base + scratchWords (canonicalSchedule h) w))
      (CanonicalCoordPost h w base padCard scheme st s expected) := by
  refine hft.weaken subset_rfl fun _ _ ⟨hres, hfr', hwf', hrdy', _, _⟩ hmod => ?_
  have hsb : (canonicalTreeLayout h w base).mm.streamBase =
      base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w := rfl
  have hst_fr := (canonical_streamBase_add_eq (w := w) (base := base) h).le.trans hfr
  obtain ⟨hrep', hpot'⟩ := congrTreeMemRep_stream
    (Nat.zero_lt_of_lt hrdy'.h2bTri_lt) hU hrep hrdy'.htab fun a ha hhi =>
      hmod.2 a (hhi.trans_le hst_fr) fun haS => by
        have hlt := (Set.mem_Ico.mp haS).2
        omega
  exact ⟨hres, hfr', hwf', hrep', hpot'⟩

/-! ## Section 2: Inverse Level `1 → 0` Routing (`routeOneZeroInvGenProg`) -/

/-- Route a level-`1` coordinate `c₁ : LevelCoordWord` back to its top-level pair `(xL, xR)`
(`≤ 96` descriptor reads plus one level-`1` ID inversion and one level-`0` router round). -/
def routeOneZeroInvGenProg : DescLookupEnv × LevelCoordWord → Memory.Prog (ℕ × ℕ)
  | (de, c₁) => do
    let p0 ← buildPrimZeroOneGenProg de
    coordOneToPrimZeroGenProg (p0, c₁)

/-- Safety domain for `routeOneZeroInvGenProg`. -/
@[expose] def RouteOneZeroInvPre (w : ℕ) : DescLookupEnv × LevelCoordWord → Memory.State → Prop
  | (de, c₁), s =>
    BuildZeroOneStepPre w de s ∧
    CoordOneToPrimZeroPre w ((Memory.spec 0).clientResult s (buildPrimZeroOneGenProg de), c₁) s

/-- Uniform parameter-free `Realizes .exact` certificate for `routeOneZeroInvGenProg`. -/
theorem realizes_routeOneZeroInvGen :
    Realizes .exact routeOneZeroInvGenProg
      (WordEncoding.encode (α := DescLookupEnv × LevelCoordWord))
      (WordEncoding.encode (α := ℕ × ℕ))
      RouteOneZeroInvPre (fun _ _ => 0) := by
  realize [realizes_buildPrimZeroOneGen, realizes_coordOneToPrimZeroGen] cases ⟨de, c₁⟩
  rw [(clientState_width w (buildPrimZeroOneGenProg de) s).symm.trans
    (buildPrimZeroOne_framedTriple h.1).post.2]
  exact h.2

/-- Canonical `Memory.FramedTriple` specification for `routeOneZeroInvGenProg`: inverts a
level-`1` coordinate `c₁` back to `(xL₀.val, xR₀.val)` matching
`(st.seeds.primZeroToOneEquiv.trans st.seeds.primOneToCoordOneEquiv).symm c₁` in
`cost ≤ 96 + (idCompressorCostBound P 1 P.cap + routerRoundCostBound P 0 P.cap)` under
`U ≤ 2 ^ w` (without requiring `V ≤ 2 ^ w`), modifying only the scratch buffer
`Set.Ico base (base + scratchWords P w)` and preserving `TreeMemRep` and `rootForestPot`. -/
theorem routeOneZeroInv_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (c₁ : (canonicalSchedule h).LevelCoord 1) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c₁w : LevelCoordWord := ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩
    let (_, xL₀, xR₀) :=
      (st.seeds.primZeroToOneEquiv.trans st.seeds.primOneToCoordOneEquiv).symm c₁
    RouteOneZeroInvPre w (descEnvOf tl, c₁w) s ∧
    Memory.FramedTriple w s (routeOneZeroInvGenProg (descEnvOf tl, c₁w))
      (96 + (idCompressorCostBound P 1 P.cap + routerRoundCostBound P 0 P.cap))
      (Set.Ico base (base + scratchWords P w))
      (CanonicalCoordPost h w base padCard scheme st s (xL₀.val, xR₀.val)) := by
  intro P tl c₁w
  have hrdy := canonical_seedEvalReady_forest h hU hfr hrep.clmulRep
  obtain ⟨hbp_pre, hbp_ft⟩ := buildPrimZeroOne_canonical_spec hU hfr hrep
  have hs0_bd : seedBaseOffOf P 0 + P.nodeHashSeedBits 0 ≤ forestBitOffOf P := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      seedBound_le_forestBitOff h (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
  rcases hp0 : (st.seeds.primZeroToOneEquiv.trans st.seeds.primOneToCoordOneEquiv).symm c₁
    with ⟨u₀, xL₀, xR₀⟩
  have hp0_inv :
      st.seeds.primZeroToOneEquiv.invFun (st.seeds.primOneToCoordOneEquiv.invFun c₁) =
        (u₀, xL₀, xR₀) := hp0
  have hxR_fit : Fits w xR₀.val :=
    (xR₀.isLt.trans (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
      (two_mul_routerRightUniv_zero_lt_univ h))).trans_le hU
  obtain ⟨hcz_pre, hcz_ft⟩ := coordOneToPrimZeroProg_spec hrdy hwf hs0_bd
    (fun u => seedBound_le_forestBitOff h (Nat.one_le_of_lt P.two_le_depth) u)
    hrep.topSeedRep (fun u => hrep.nodeSeedsRep 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) u)
    c₁ (by simpa only [hp0_inv] using hxR_fit)
  simp only [hp0_inv] at hcz_ft
  refine ⟨⟨hbp_pre, ?_⟩, ?_⟩
  · rw [(clientResult_width w (buildPrimZeroOneGenProg (descEnvOf tl)) s).symm.trans hbp_ft.post.1]
    exact hcz_pre
  · dsimp only [routeOneZeroInvGenProg]
    exact lift_canonical_coord_step hU hfr hrep
      (FramedTriple.call_eq (k := fun p0 => coordOneToPrimZeroGenProg (p0, c₁w))
        hbp_ft (Set.empty_subset _) (hcz_ft.frame_mono (Set.union_subset
          (canonical_scratchSafe_sub rfl
            (hrdy.hid_tri_ready 1 le_rfl (Nat.one_le_of_lt P.two_le_depth)))
          (routerScratch_sub_Ico (off := seedBaseOffOf P 0) hrdy
            (Nat.zero_lt_two.trans_le P.two_le_depth)))))

/-! ## Section 3: Runtime Edge Parameter Builder (`buildEdgeStepCoordGenProg`) -/

/-- Build `StepCoordParams` in registers from `LevelDesc` rows `m` and `m + 1` (`1 ≤ m < depth`,
`96` memory calls, frame `∅`). -/
def buildEdgeStepCoordGenProg : DescLookupEnv × ℕ → Memory.Prog StepCoordParams
  | (de, m) => do
    let locM : LevelDescLoc := ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m⟩
    let locS : LevelDescLoc :=
      ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m + 1⟩
    let dm ← readLevelDescGenProg locM
    let dsucc ← readLevelDescGenProg locS
    buildStepCoordGenProg
      ⟨de.sc, dm.toStepParent, dsucc.toStepChild,
        dm.seedBaseOff, dm.nodeHashSeedBits, dsucc.seedBaseOff, dsucc.nodeHashSeedBits⟩

/-- Safety precondition for `buildEdgeStepCoordGenProg`. -/
@[expose] def BuildEdgeStepCoordPre (w : ℕ) : DescLookupEnv × ℕ → Memory.State → Prop
  | (de, m), s =>
    let locM : LevelDescLoc := ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m⟩
    let locS : LevelDescLoc :=
      ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m + 1⟩
    let dm := readLevelDescPure locM s.mem
    let dsucc := readLevelDescPure locS s.mem
    LevelDescAccessPre w locM s ∧
    LevelDescAccessPre w locS s ∧
    BuildStepCoordPre w
      ⟨de.sc, dm.toStepParent, dsucc.toStepChild,
        dm.seedBaseOff, dm.nodeHashSeedBits, dsucc.seedBaseOff, dsucc.nodeHashSeedBits⟩ s

/-- `Memory.FramedTriple` specification for `buildEdgeStepCoordGenProg` (`cost ≤ 96`, read-only
`∅`). -/
theorem buildEdgeStepCoord_framedTriple {w m : ℕ} {de : DescLookupEnv} {s : Memory.State}
    (hpre : BuildEdgeStepCoordPre w (de, m) s) :
    let locM : LevelDescLoc := ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m⟩
    let locS : LevelDescLoc :=
      ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m + 1⟩
    let dm := readLevelDescPure locM s.mem
    let dsucc := readLevelDescPure locS s.mem
    Memory.FramedTriple w s (buildEdgeStepCoordGenProg (de, m)) 96 ∅ fun sp t =>
      sp = (Memory.spec 0).clientResult s (buildStepCoordGenProg
        ⟨de.sc, dm.toStepParent, dsucc.toStepChild,
          dm.seedBaseOff, dm.nodeHashSeedBits, dsucc.seedBaseOff, dsucc.nodeHashSeedBits⟩) ∧
      t = s := by
  obtain ⟨⟨_, hwm, hfbm, _, hbdm, _, hfrm⟩, ⟨_, hws, hfbs, _, hbds, _, hfrs⟩, hw1, _⟩ := hpre
  have hw_pos : 0 < w := Nat.zero_lt_of_lt hw1
  unfold buildEdgeStepCoordGenProg
  exact FramedTriple.call_eq (c₂ := 48)
    (readLevelDesc_framedTriple hwm hfbm hbdm hw_pos hfrm) subset_rfl
    (FramedTriple.call_eq (c₂ := 0)
      (readLevelDesc_framedTriple hws hfbs hbds hw_pos hfrs) subset_rfl
      (buildStepCoord_framedTriple w _ s))

/-- Uniform parameter-free `Realizes .exact` certificate for `buildEdgeStepCoordGenProg`. -/
theorem realizes_buildEdgeStepCoordGen :
    Realizes .exact buildEdgeStepCoordGenProg
      (WordEncoding.encode (α := DescLookupEnv × ℕ))
      (WordEncoding.encode (α := StepCoordParams))
      BuildEdgeStepCoordPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen, realizes_buildStepCoordGen] cases ⟨de, m⟩
  all_goals
    obtain ⟨hrm, hrs, hbs_p⟩ := h
    obtain ⟨_, _, hfb_pos, _, _, hfit_m, _⟩ := hrm
    have hldm := readLevelDesc_state_and_cost
      ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m⟩ s
    have hlds := readLevelDesc_state_and_cost
      ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m + 1⟩ s
    rw [hldm.1] at *
    rw [hlds.1] at *
    first
    | exact hrs
    | exact hfit_m.of_le ((Nat.le_mul_of_pos_right (m + 1)
        (Nat.mul_pos (by decide : 0 < 24) hfb_pos)).trans (Nat.le_add_left _ _))
    | · rw [hldm.2.2, hlds.2.2]
        exact hbs_p

/-- `TreeMemRep`-free canonical `buildEdgeStepCoordGenProg` specification over
`canonicalTreeLayout h w base`: proves `BuildEdgeStepCoordPre` and `Memory.FramedTriple`
(`cost ≤ 96`, frame `∅`) producing `mkStepCoordParams` for edge `m ↔ m + 1` (`1 ≤ m < depth`),
under `U ≤ 2 ^ w`, frontier fit, and `LevelDescTableRep`. -/
theorem buildEdgeStepCoord_raw_spec
    {U V n R p_min q_min p_max q_max w base m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    BuildEdgeStepCoordPre w (descEnvOf tl, m) s ∧
    Memory.FramedTriple w s (buildEdgeStepCoordGenProg (descEnvOf tl, m)) 96 ∅ fun sp t =>
      sp = mkStepCoordParams P m w tl.mm.streamBase
        (seedBaseOffOf P m) (P.nodeHashSeedBits m)
        (seedBaseOffOf P (m + 1)) (P.nodeHashSeedBits (m + 1))
        tl.dfs.sc.clmulBase base P.cap ∧
      t = s := by
  intro P tl
  obtain ⟨_, _, hfbo_lt⟩ := forestBitOff_slack_and_lt h
  have hfr_fbo : tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w ≤ s.frontier :=
    ((Nat.add_le_add_left (packedWords_mono (forestBitOff_lt_layoutTotalBits h).le le_rfl)
      _).trans_eq (canonical_streamBase_add_eq (w := w) (base := base) h)).trans hfr
  have hfb_w : descFieldBits P ≤ w := by
    dsimp only [descFieldBits, P]
    exact (canonicalSchedule_univ h).symm ▸ Nat.clog_le_of_le_pow hU
  have hrd_pre (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) : LevelDescAccessPre w
      ⟨(descEnvOf tl).sc.streamBase, (descEnvOf tl).descBaseOff,
        (descEnvOf tl).descFieldBits, (descEnvOf tl).sc.w, ℓ⟩ s := by
    have hbd := (Nat.add_le_add_left (Nat.mul_le_mul_right (24 * descFieldBits P)
      (Nat.add_le_add_right hℓ 1)) (descBaseOffOf P)).trans (canonical_descBase_le h)
    exact ⟨_, rfl, hdesc.fieldBits_pos, hfb_w, hbd, hbd.trans_lt (hfbo_lt.trans_le hU), hfr_fbo⟩
  have hdt_fit (hdt : P.usesDoubleTabRouter m) :
      Fits w (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
        FeistelPerm.childRouterChars P.epsInv) := by
    obtain ⟨hc1, _, hcb_le, _⟩ := DfsCoordSpec.routerSeedBits_dt_bounds P hdt
    have hnh := (canonical_seedBound h hm.le ⟨0, P.numNodes_pos m⟩).2.2
    have hrt_le : P.routerSeedBits m ≤ P.nodeHashSeedBits m := by
      dsimp only [TreeSchedule.nodeHashSeedBits]
      rw [ite_eq_right (by omega : m ≠ 0), ite_eq_left hm]
      exact Nat.le_add_right _ _
    exact ((((((Nat.le_mul_of_pos_left _ hc1).trans (Nat.le_mul_of_pos_right _
      (Nat.two_pow_pos _))).trans hcb_le).trans hrt_le).trans (Nat.le_add_left _ _)).trans_lt
      hnh).trans_le hU
  have hw1 : 1 < w := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((show 2 ^ 1 < 2 * n from Nat.mul_lt_mul_of_pos_left h.two_le_n Nat.two_pos).trans_le
      (h.two_mul_n_le_univ.trans hU))
  obtain ⟨hbs_pre, hbs_res⟩ := buildStepCoord_canonical_eq P (canonicalLayoutOffsets P)
    (streamBase := tl.mm.streamBase) (clmulBase := tl.dfs.sc.clmulBase) (scratchBase := base)
    (n_clmul := P.cap) (pBase := seedBaseOffOf P m) (pStride := P.nodeHashSeedBits m)
    (cBase := seedBaseOffOf P (m + 1)) (cStride := P.nodeHashSeedBits (m + 1)) (s := s)
    hw1 h1 hm hdt_fit
  let de := descEnvOf tl
  have hdm : readLevelDescPure ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m⟩
      s.mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap m := hdesc m hm.le
  have hds : readLevelDescPure ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, m + 1⟩
      s.mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap (m + 1) := hdesc (m + 1) hm
  have hpre : BuildEdgeStepCoordPre w (de, m) s :=
    ⟨hrd_pre m hm.le, hrd_pre (m + 1) hm, by
      rw [hdm, hds]
      exact hbs_pre⟩
  refine ⟨hpre, (buildEdgeStepCoord_framedTriple hpre).mono le_rfl fun sp t ⟨hsp, ht⟩ =>
    ⟨?_, ht⟩⟩
  rw [hsp, hdm, hds]
  exact hbs_res

/-- Canonical `buildEdgeStepCoordGenProg` specification over `canonicalTreeLayout h w base`:
proves `BuildEdgeStepCoordPre` and `Memory.FramedTriple` (`cost ≤ 96`, frame `∅`) producing
`mkStepCoordParams` for edge `m ↔ m + 1` (`1 ≤ m < depth`), under `U ≤ 2 ^ w`, frontier fit,
and `TreeMemRep`. -/
theorem buildEdgeStepCoord_canonical_spec
    {U V n R p_min q_min p_max q_max w base padCard m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    BuildEdgeStepCoordPre w (descEnvOf tl, m) s ∧
    Memory.FramedTriple w s (buildEdgeStepCoordGenProg (descEnvOf tl, m)) 96 ∅ fun sp t =>
      sp = mkStepCoordParams P m w tl.mm.streamBase
        (seedBaseOffOf P m) (P.nodeHashSeedBits m)
        (seedBaseOffOf P (m + 1)) (P.nodeHashSeedBits (m + 1))
        tl.dfs.sc.clmulBase base P.cap ∧
      t = s :=
  buildEdgeStepCoord_raw_spec hU hfr hrep.descRep h1 hm

/-! ## Section 4: Global Bidirectional Edge Steps (`EdgeStepArg`, Forward and Inverse) -/

/-- `13`-word runtime argument bundle `(de, level, coord)` for global edge-step coordinate
programs (`stepGlobalCoordFwdGenProg` and `stepGlobalCoordInvGenProg`). -/
structure EdgeStepArg where
  /-- Descriptor-table lookup environment (`9` words). -/
  de : DescLookupEnv
  /-- Parent level `m` of the edge `m ↔ m + 1` (`1 ≤ m < depth`). -/
  level : ℕ
  /-- Input level coordinate (`LevelCoordWord`, `3` words). -/
  coord : LevelCoordWord
  deriving DecidableEq

/-- Faithful `13`-word register encoding of `EdgeStepArg`. -/
word_enc_structure encEdgeStepArg : EdgeStepArg where
  de : encDescLookupEnv,
  level : wordWords,
  coord : encLevelCoordWord

instance : WordEncoding EdgeStepArg := ⟨13, encEdgeStepArg⟩

/-- Global forward coordinate step `⟨de, m, c_m⟩ ↦ c_{m+1}` for `1 ≤ m < depth` (`≤ 96`
descriptor reads plus one edge-`m` router round and one level-`(m + 1)` ID compression). -/
def stepGlobalCoordFwdGenProg (a : EdgeStepArg) : Memory.Prog LevelCoordWord := do
  let sp ← buildEdgeStepCoordGenProg (a.de, a.level)
  stepCoordFwdGenProg (sp, a.coord)

/-- Safety domain for `stepGlobalCoordFwdGenProg`. -/
@[expose] def StepGlobalCoordFwdPre (w : ℕ) (a : EdgeStepArg) (s : Memory.State) : Prop :=
  BuildEdgeStepCoordPre w (a.de, a.level) s ∧
  StepCoordFwdPre w
    ((Memory.spec 0).clientResult s (buildEdgeStepCoordGenProg (a.de, a.level)), a.coord) s

/-- Uniform parameter-free `Realizes .exact` certificate for `stepGlobalCoordFwdGenProg`. -/
theorem realizes_stepGlobalCoordFwdGen :
    Realizes .exact stepGlobalCoordFwdGenProg
      (WordEncoding.encode (α := EdgeStepArg))
      (WordEncoding.encode (α := LevelCoordWord))
      StepGlobalCoordFwdPre (fun _ _ => 0) := by
  realize [realizes_buildEdgeStepCoordGen, realizes_stepCoordFwdGen]
  · exact h.1
  · rw [(clientState_width w (buildEdgeStepCoordGenProg (d.de, d.level)) s).symm.trans
      (buildEdgeStepCoord_framedTriple h.1).post.2]
    exact h.2

/-- Every execution of `stepGlobalCoordFwdGenProg` performs at least one memory operation. -/
theorem memoryCost_stepGlobalCoordFwd_pos (a : EdgeStepArg) (s : Memory.State) :
    1 ≤ memoryCost (stepGlobalCoordFwdGenProg a) s := by
  have ⟨_, hmc, _⟩ := readLevelDesc_state_and_cost
    ⟨a.de.sc.streamBase, a.de.descBaseOff, a.de.descFieldBits, a.de.sc.w, a.level⟩ s
  dsimp only [stepGlobalCoordFwdGenProg, buildEdgeStepCoordGenProg]
  prog_cost [hmc]

/-- Raw seed-only canonical `Memory.FramedTriple` specification for `stepGlobalCoordFwdGenProg`:
advances `cm : P.LevelCoord m` (`1 ≤ m < depth`) to `seeds.stepCoordEquiv h1 hm cm` using only
`ClmulTabRep`, `LevelDescTableRep`, and primary-bank node seeds at levels `m` and `m + 1`, under
`U ≤ 2 ^ w` (without requiring `V ≤ 2 ^ w` or `TreeMemRep`), modifying only
`Set.Ico base (base + scratchWords P w)`. -/
theorem stepGlobalCoordFwd_raw_spec
    {U V n R p_min q_min p_max q_max w base m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth)
    (hseed_m : ∀ u : Fin ((canonicalSchedule h).numNodes m),
      seeds.seed m hm.le u = extractNodeSeed (canonicalSchedule h) m
        (canonicalTreeLayout h w base).mm.streamBase
        (seedBaseOffOf (canonicalSchedule h) m + u.val * (canonicalSchedule h).nodeHashSeedBits m)
        (canonicalSchedule h).cap w s.mem)
    (hseed_s : ∀ u' : Fin ((canonicalSchedule h).numNodes (m + 1)),
      seeds.seed (m + 1) hm u' = extractNodeSeed (canonicalSchedule h) (m + 1)
        (canonicalTreeLayout h w base).mm.streamBase
        (seedBaseOffOf (canonicalSchedule h) (m + 1) +
          u'.val * (canonicalSchedule h).nodeHashSeedBits (m + 1))
        (canonicalSchedule h).cap w s.mem)
    (cm : (canonicalSchedule h).LevelCoord m) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : EdgeStepArg := ⟨descEnvOf tl, m, ⟨cm.node.val, cm.id.val, cm.quot.val⟩⟩
    let c_next := seeds.stepCoordEquiv h1 hm cm
    StepGlobalCoordFwdPre w arg s ∧
    Memory.FramedTriple w s (stepGlobalCoordFwdGenProg arg)
      (96 + (routerRoundCostBound P m P.cap + idCompressorCostBound P (m + 1) P.cap))
      (Set.Ico base (base + scratchWords P w))
      (SeedEvalPost P w (forestBitOffOf P) tl.mm.streamBase tl.dfs.sc.clmulBase base P.cap s
        ⟨c_next.node.val, c_next.id.val, c_next.quot.val⟩) := by
  intro P tl arg c_next
  have hrdy := canonical_seedEvalReady_forest h hU hfr hclmul
  obtain ⟨hbe_pre, hbe_ft⟩ := buildEdgeStepCoord_raw_spec hU hfr hdesc h1 hm
  have hq_fit : Fits w ((cm.quot.val <<< P.remBits m) +
      (cm.id.val >>> P.branchBits m >>> P.idBits (m + 1))) := by
    have hrem_lt : cm.id.val >>> P.branchBits m >>> P.idBits (m + 1) < 2 ^ P.remBits m := by
      simpa only [TreeSchedule.idCompRightUniv, ite_eq_right (by omega : ¬m + 1 ≤ 1),
        Nat.add_sub_cancel] using stepCoord_primR_lt h1 hm cm.id
    have hqu_lt : (cm.quot.val <<< P.remBits m) +
        (cm.id.val >>> P.branchBits m >>> P.idBits (m + 1)) < P.quotUniv (m + 1) := by
      rw [P.quotUniv_succ_of_pos h1, Nat.shiftLeft_eq]
      exact (Nat.add_lt_add_left hrem_lt _).trans_le
        ((Nat.add_one_mul _ _).symm ▸ Nat.mul_le_mul_right _ cm.quot.isLt)
    exact (hqu_lt.trans (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
      (two_mul_quotUniv_lt_univ h (by omega : 1 ≤ m + 1) hm))).trans_le hU
  obtain ⟨hsf_pre, hsf_ft⟩ := stepCoordFwdGlobal_spec hrdy hwf h1 hm
    (fun u => seedBound_le_forestBitOff h hm.le u)
    (fun u' => seedBound_le_forestBitOff h hm u') hseed_m hseed_s cm hq_fit
  refine ⟨⟨hbe_pre, ?_⟩, ?_⟩
  · dsimp only [arg]
    rw [(clientResult_width w (buildEdgeStepCoordGenProg (descEnvOf tl, m)) s).symm.trans
      hbe_ft.post.1]
    exact hsf_pre
  · dsimp only [stepGlobalCoordFwdGenProg, arg]
    exact FramedTriple.call_eq
      (k := fun sp => stepCoordFwdGenProg (sp, ⟨cm.node.val, cm.id.val, cm.quot.val⟩))
      hbe_ft (Set.empty_subset _) (hsf_ft.frame_mono (Set.union_subset
        (routerScratch_sub_Ico hrdy hm)
        (canonical_scratchSafe_sub rfl (hrdy.hid_tri_ready (m + 1) (Nat.succ_pos m) hm))))

/-- Canonical `Memory.FramedTriple` specification for `stepGlobalCoordFwdGenProg`: advances
`cm : P.LevelCoord m` (`1 ≤ m < depth`) to `st.seeds.stepCoordEquiv h1 hm cm` in
`cost ≤ 96 + (routerRoundCostBound P m P.cap + idCompressorCostBound P (m + 1) P.cap)` under
`U ≤ 2 ^ w` (without requiring `V ≤ 2 ^ w`), modifying only the scratch buffer
`Set.Ico base (base + scratchWords P w)` and preserving `TreeMemRep` and `rootForestPot`. -/
theorem stepGlobalCoordFwd_spec
    {U V n R p_min q_min p_max q_max w base padCard m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth)
    (cm : (canonicalSchedule h).LevelCoord m) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : EdgeStepArg := ⟨descEnvOf tl, m, ⟨cm.node.val, cm.id.val, cm.quot.val⟩⟩
    let c_next := st.seeds.stepCoordEquiv h1 hm cm
    StepGlobalCoordFwdPre w arg s ∧
    Memory.FramedTriple w s (stepGlobalCoordFwdGenProg arg)
      (96 + (routerRoundCostBound P m P.cap + idCompressorCostBound P (m + 1) P.cap))
      (Set.Ico base (base + scratchWords P w))
      (CanonicalCoordPost h w base padCard scheme st s
        ⟨c_next.node.val, c_next.id.val, c_next.quot.val⟩) := by
  obtain ⟨hpre, hft⟩ := stepGlobalCoordFwd_raw_spec hU hfr hwf hrep.clmulRep hrep.descRep h1 hm
    (fun u => hrep.nodeSeedsRep m h1 hm.le u)
    (fun u' => hrep.nodeSeedsRep (m + 1) (Nat.succ_pos m) hm u') cm
  exact ⟨hpre, lift_canonical_coord_step hU hfr hrep hft⟩

/-- Global inverse coordinate step `⟨de, m, c_{m+1}⟩ ↦ c_m` for `1 ≤ m < depth` (`≤ 96`
descriptor reads plus one level-`(m + 1)` ID inversion and one edge-`m` router round). -/
def stepGlobalCoordInvGenProg (a : EdgeStepArg) : Memory.Prog LevelCoordWord := do
  let sp ← buildEdgeStepCoordGenProg (a.de, a.level)
  stepCoordInvGenProg (sp, a.coord)

/-- Safety domain for `stepGlobalCoordInvGenProg`. -/
@[expose] def StepGlobalCoordInvPre (w : ℕ) (a : EdgeStepArg) (s : Memory.State) : Prop :=
  BuildEdgeStepCoordPre w (a.de, a.level) s ∧
  StepCoordInvPre w
    ((Memory.spec 0).clientResult s (buildEdgeStepCoordGenProg (a.de, a.level)), a.coord) s

/-- Uniform parameter-free `Realizes .exact` certificate for `stepGlobalCoordInvGenProg`. -/
theorem realizes_stepGlobalCoordInvGen :
    Realizes .exact stepGlobalCoordInvGenProg
      (WordEncoding.encode (α := EdgeStepArg))
      (WordEncoding.encode (α := LevelCoordWord))
      StepGlobalCoordInvPre (fun _ _ => 0) := by
  realize [realizes_buildEdgeStepCoordGen, realizes_stepCoordInvGen]
  · exact h.1
  · rw [(clientState_width w (buildEdgeStepCoordGenProg (d.de, d.level)) s).symm.trans
      (buildEdgeStepCoord_framedTriple h.1).post.2]
    exact h.2

/-- Every execution of `stepGlobalCoordInvGenProg` performs at least one memory operation. -/
theorem memoryCost_stepGlobalCoordInv_pos (a : EdgeStepArg) (s : Memory.State) :
    1 ≤ memoryCost (stepGlobalCoordInvGenProg a) s := by
  have ⟨_, hmc, _⟩ := readLevelDesc_state_and_cost
    ⟨a.de.sc.streamBase, a.de.descBaseOff, a.de.descFieldBits, a.de.sc.w, a.level⟩ s
  dsimp only [stepGlobalCoordInvGenProg, buildEdgeStepCoordGenProg]
  prog_cost [hmc]

/-- Raw seed-only canonical `Memory.FramedTriple` specification for `stepGlobalCoordInvGenProg`:
inverts `cnext : P.LevelCoord (m + 1)` (`1 ≤ m < depth`) back to
`(seeds.stepCoordEquiv h1 hm).symm cnext` using only `ClmulTabRep`, `LevelDescTableRep`, and
primary-bank node seeds at levels `m` and `m + 1`, under `U ≤ 2 ^ w` (without requiring
`V ≤ 2 ^ w` or `TreeMemRep`), modifying only `Set.Ico base (base + scratchWords P w)`. -/
theorem stepGlobalCoordInv_raw_spec
    {U V n R p_min q_min p_max q_max w base m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth)
    (hseed_m : ∀ u : Fin ((canonicalSchedule h).numNodes m),
      seeds.seed m hm.le u = extractNodeSeed (canonicalSchedule h) m
        (canonicalTreeLayout h w base).mm.streamBase
        (seedBaseOffOf (canonicalSchedule h) m + u.val * (canonicalSchedule h).nodeHashSeedBits m)
        (canonicalSchedule h).cap w s.mem)
    (hseed_s : ∀ u' : Fin ((canonicalSchedule h).numNodes (m + 1)),
      seeds.seed (m + 1) hm u' = extractNodeSeed (canonicalSchedule h) (m + 1)
        (canonicalTreeLayout h w base).mm.streamBase
        (seedBaseOffOf (canonicalSchedule h) (m + 1) +
          u'.val * (canonicalSchedule h).nodeHashSeedBits (m + 1))
        (canonicalSchedule h).cap w s.mem)
    (cnext : (canonicalSchedule h).LevelCoord (m + 1)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : EdgeStepArg := ⟨descEnvOf tl, m, ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩⟩
    let cm := (seeds.stepCoordEquiv h1 hm).symm cnext
    StepGlobalCoordInvPre w arg s ∧
    Memory.FramedTriple w s (stepGlobalCoordInvGenProg arg)
      (96 + (idCompressorCostBound P (m + 1) P.cap + routerRoundCostBound P m P.cap))
      (Set.Ico base (base + scratchWords P w))
      (SeedEvalPost P w (forestBitOffOf P) tl.mm.streamBase tl.dfs.sc.clmulBase base P.cap s
        ⟨cm.node.val, cm.id.val, cm.quot.val⟩) := by
  intro P tl arg cm
  have hrdy := canonical_seedEvalReady_forest h hU hfr hclmul
  obtain ⟨hbe_pre, hbe_ft⟩ := buildEdgeStepCoord_raw_spec hU hfr hdesc h1 hm
  obtain ⟨hsi_pre, hsi_ft⟩ := stepCoordInvProg_spec hrdy hwf h1 hm
    (fun u => seedBound_le_forestBitOff h hm.le u)
    (fun u' => seedBound_le_forestBitOff h hm u') hseed_m hseed_s cnext
  refine ⟨⟨hbe_pre, ?_⟩, ?_⟩
  · dsimp only [arg]
    rw [(clientResult_width w (buildEdgeStepCoordGenProg (descEnvOf tl, m)) s).symm.trans
      hbe_ft.post.1]
    exact hsi_pre
  · dsimp only [stepGlobalCoordInvGenProg, arg]
    exact FramedTriple.call_eq
      (k := fun sp => stepCoordInvGenProg (sp, ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩))
      hbe_ft (Set.empty_subset _) (hsi_ft.frame_mono (Set.union_subset
        (canonical_scratchSafe_sub rfl (hrdy.hid_tri_ready (m + 1) (Nat.succ_pos m) hm))
        (routerScratch_sub_Ico hrdy hm)))

/-- Canonical `Memory.FramedTriple` specification for `stepGlobalCoordInvGenProg`: inverts
`cnext : P.LevelCoord (m + 1)` (`1 ≤ m < depth`) back to
`(st.seeds.stepCoordEquiv h1 hm).symm cnext` in
`cost ≤ 96 + (idCompressorCostBound P (m + 1) P.cap + routerRoundCostBound P m P.cap)` under
`U ≤ 2 ^ w` (without requiring `V ≤ 2 ^ w`), modifying only the scratch buffer
`Set.Ico base (base + scratchWords P w)` and preserving `TreeMemRep` and `rootForestPot`. -/
theorem stepGlobalCoordInv_spec
    {U V n R p_min q_min p_max q_max w base padCard m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth)
    (cnext : (canonicalSchedule h).LevelCoord (m + 1)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : EdgeStepArg := ⟨descEnvOf tl, m, ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩⟩
    let cm := (st.seeds.stepCoordEquiv h1 hm).symm cnext
    StepGlobalCoordInvPre w arg s ∧
    Memory.FramedTriple w s (stepGlobalCoordInvGenProg arg)
      (96 + (idCompressorCostBound P (m + 1) P.cap + routerRoundCostBound P m P.cap))
      (Set.Ico base (base + scratchWords P w))
      (CanonicalCoordPost h w base padCard scheme st s
        ⟨cm.node.val, cm.id.val, cm.quot.val⟩) := by
  obtain ⟨hpre, hft⟩ := stepGlobalCoordInv_raw_spec hU hfr hwf hrep.clmulRep hrep.descRep h1 hm
    (fun u => hrep.nodeSeedsRep m h1 hm.le u)
    (fun u' => hrep.nodeSeedsRep (m + 1) (Nat.succ_pos m) hm u') cnext
  exact ⟨hpre, lift_canonical_coord_step hU hfr hrep hft⟩

/-! ## Section 5: Unconditional Non-Vacuity Witness -/

/-- Closed non-vacuity witness exercising concrete `buildEdgeStepCoordGenProg` at non-zero edge
`m = 1` (`BuildEdgeStepCoordPre`, `buildEdgeStepCoord_framedTriple`) and instantiating all four
canonical specs (`routeOneZeroInv_spec`, `buildEdgeStepCoord_canonical_spec`,
`stepGlobalCoordFwd_spec`, `stepGlobalCoordInv_spec`) over a concrete `ValidRegime` with `U ≤ 2 ^ w`
and `1 < depth` (`TreeMemRep` initialization remains deferred under `#5349`). -/
private example :
    let s₀ : Memory.State := ⟨fun _ => 0, 100⟩
    let de : DescLookupEnv := ⟨⟨16, 0, 0, 50, 2, 0, 0⟩, 0, 4⟩
    BuildEdgeStepCoordPre 16 (de, 1) s₀ ∧
    Memory.FramedTriple 16 s₀ (buildEdgeStepCoordGenProg (de, 1)) 96 ∅ (fun _ t => t = s₀) ∧
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧ 1 < (canonicalSchedule h).depth ∧
      ∀ scheme st padCard s,
        base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w base scheme st padCard s.mem →
        let P := canonicalSchedule h
        let tl := canonicalTreeLayout h w base
        ∀ (c₁ : P.LevelCoord 1) (c₂ : P.LevelCoord 2),
          RouteOneZeroInvPre w (descEnvOf tl, ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩) s ∧
          BuildEdgeStepCoordPre w (descEnvOf tl, 1) s ∧
          StepGlobalCoordFwdPre w ⟨descEnvOf tl, 1, ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩⟩ s ∧
          StepGlobalCoordInvPre w ⟨descEnvOf tl, 1, ⟨c₂.node.val, c₂.id.val, c₂.quot.val⟩⟩ s := by
  intro s₀ de
  have hloc : ∀ ℓ ≤ 2, LevelDescAccessPre 16 ⟨0, 0, 4, 16, ℓ⟩ s₀ := by
    intro ℓ hℓ
    dsimp only [LevelDescAccessPre, s₀]
    exact ⟨300, rfl, by decide, by decide, by omega,
      (by omega : 0 + (ℓ + 1) * (24 * 4) ≤ 300).trans_lt (by decide : 300 < 2 ^ 16), by decide⟩
  have hpre : BuildEdgeStepCoordPre 16 (de, 1) s₀ := by
    refine ⟨hloc 1 (by decide), hloc 2 le_rfl, ⟨by decide, fun h1 => ?_⟩⟩
    have h0 : readBitsAt 0 (0 + 1 * (24 * 4) + 10 * 4) 4 16 (fun _ => 0) = 0 :=
      readBitSlice_zero rfl rfl
    change readBitsAt 0 (0 + 1 * (24 * 4) + 10 * 4) 4 16 (fun _ => 0) = 1 at h1
    omega
  let L := thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm L, pow_one]
  have hreg : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
      le_rfl, by
        have := ValidRegime.four_le_thresholdLogN 1 1
        rw [Nat.log_pow Nat.one_lt_two L]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  have hU_le : 2 ^ (2 * L) ≤ 2 ^ (2 * L + 1) := Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _)
  have h1d : 1 < (canonicalSchedule hreg).depth := (canonicalSchedule hreg).two_le_depth
  refine ⟨hpre, (buildEdgeStepCoord_framedTriple hpre).mono le_rfl fun _ _ ht => ht.2,
    2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L + 1, 0, hreg, hU_le, h1d,
    fun scheme st padCard s hfr hwf hrep c₁ c₂ =>
      ⟨(routeOneZeroInv_spec hU_le hfr hwf hrep c₁).1,
        (buildEdgeStepCoord_canonical_spec hU_le hfr hrep le_rfl h1d).1,
        (stepGlobalCoordFwd_spec hU_le hfr hwf hrep le_rfl h1d c₁).1,
        (stepGlobalCoordInv_spec hU_le hfr hwf hrep le_rfl h1d c₂).1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
