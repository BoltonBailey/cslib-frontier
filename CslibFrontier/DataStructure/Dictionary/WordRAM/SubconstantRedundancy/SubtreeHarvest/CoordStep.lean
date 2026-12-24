/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.StepCoord
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecSteps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeEnv
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Seed-Only Coordinate Stepping and Primitive Uncompression (`SubtreeHarvest.CoordStep`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides `TreeMemRep`-free, primary-bank (`useAlt = 0`) coordinate
stepping and primitive-identifier uncompression over the canonical layout during subtree rehashing
and rebuilding, under weak `U ≤ 2 ^ w` with no bound on `V`, modifying only the trinomial scratch
buffer `Set.Ico base (base + scratchWords P w)`:

1. **Seed-and-descriptor invariant (`SeedsAndDescReady`, `SeedsCoordPost`)**: bundles the three
   memory invariants needed to evaluate primary-bank routers and ID compressors mid-rehash
   (`ClmulTabRep`, `LevelDescTableRep`, and `extractAllSeeds` at `useAlt = 0`), with extraction
   from `TreeMemRep` (`SeedsAndDescReady.of_treeMemRep`), bitstream-prefix congruence
   (`SeedsAndDescReady.congr`), and `Memory.Modifies` preservation
   (`SeedsAndDescReady.of_modifies`).
2. **Single-edge seed-only specs (`stepGlobalCoordFwd_seeds_spec`,
   `stepGlobalCoordInv_seeds_spec`)**: lifts `Ops.stepGlobalCoordFwd_raw_spec` and
   `Ops.stepGlobalCoordInv_raw_spec` to `SeedsAndDescReady` and `SeedsCoordPost` with exact
   per-level `routerRoundCostBound` and `idCompressorCostBound` costs.
3. **Multi-level coordinate loops (`stepCoordUpLoopGenProg`, `stepCoordDownLoopGenProg`)**:
   iterates `stepGlobalCoordInvGenProg` and `stepGlobalCoordFwdGenProg` over `EdgeStepArg × ℕ`
   returning `LevelCoordWord`, with opaque safety predicates, `Realizes .exact` (`work = 0`)
   certificates, and `Memory.FramedTriple` specs proved via `FramedTriple.iterate_sum`.
4. **Primitive uncompression (`PrimCoordWord`, `coordToPrimAtGenProg`)**: inverts the level-`ℓ₀`
   ID compressor (`1 ≤ ℓ₀ ≤ depth`) to recover `(primXL, primXR)` of `primCoordAt ℓ₀` together with
   `quotAt (ℓ₀ - 1)` (`0` when `ℓ₀ = 1`) in `96 + idCompressorCostBound P ℓ₀ P.cap` memory calls.

## Main definitions

* `SubtreeHarvest.SeedsAndDescReady`, `SubtreeHarvest.SeedsCoordPost`: primary-bank seed,
  descriptor, and `clmul`-table memory invariant, and the shared postcondition preserved by
  scratch-only coordinate steps.
* `SubtreeHarvest.stepCoordUpLoopGenProg`, `SubtreeHarvest.StepCoordUpLoopPre`: multi-level upward
  coordinate stepper (`j ↦ j - fuel`) and its opaque safety precondition.
* `SubtreeHarvest.stepCoordDownLoopGenProg`, `SubtreeHarvest.StepCoordDownLoopPre`: multi-level
  downward coordinate stepper (`j ↦ j + fuel`) and its opaque safety precondition.
* `SubtreeHarvest.PrimCoordWord`, `SubtreeHarvest.encPrimCoordWord`: `3`-word uncompressed
  primitive-coordinate output record and its faithful register encoding.
* `SubtreeHarvest.coordToPrimAtGenProg`, `SubtreeHarvest.CoordToPrimAtPre`: level-`ℓ₀`
  coordinate-to-primitive uncompression program and its opaque safety precondition.

## Main results

* `SeedsAndDescReady.of_treeMemRep`, `SeedsAndDescReady.congr`, `SeedsAndDescReady.of_modifies`:
  extraction from `TreeMemRep` and preservation across `clmul`-preserving writes that leave
  bitstream slices below `altSeedRegionOffOf P` unchanged.
* `stepGlobalCoordFwd_seeds_spec`, `stepGlobalCoordInv_seeds_spec`: seed-only framed
  specifications for `stepGlobalCoordFwdGenProg` and `stepGlobalCoordInvGenProg`.
* `realizes_stepCoordUpLoopGen`, `stepCoordUpLoop_seeds_spec`: `Realizes .exact` (`work = 0`)
  certificate and seed-only framed specification for `stepCoordUpLoopGenProg`.
* `realizes_stepCoordDownLoopGen`, `stepCoordDownLoop_seeds_spec`: `Realizes .exact` (`work = 0`)
  certificate and seed-only framed specification for `stepCoordDownLoopGenProg`.
* `realizes_coordToPrimAtGen`, `coordToPrimAt_seeds_spec`: `Realizes .exact` (`work = 0`)
  certificate and seed-only framed specification for `coordToPrimAtGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg

/-! ## Section 1: Seed-and-Descriptor Invariant and Postcondition -/

/-- Memory-only bundle of the Four-Russians `clmul` table, canonical `LevelDesc` table, and
primary-bank (`useAlt = 0`) node hash seeds, sufficient to evaluate forward/inverse coordinate
steps and `idCompressorGenProg` without requiring full `TreeMemRep`. -/
structure SeedsAndDescReady {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (mem : ℕ → ℕ) : Prop where
  /-- Four-Russians carryless-multiplication table at `clmulBase` is intact. -/
  clmulRep : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) w mem
  /-- Level-descriptor table at `descBaseOff` matches `canonicalSchedule h`. -/
  descRep : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
    (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap mem
  /-- Primary-bank (`useAlt = 0`) node seeds in memory match `seeds`. -/
  seeds_eq : extractAllSeeds (canonicalSchedule h) 0
    (canonicalTreeLayout h w base).mm.streamBase (canonicalSchedule h).cap w mem = seeds

/-- Extract `SeedsAndDescReady` from any full `TreeMemRep`. -/
theorem SeedsAndDescReady.of_treeMemRep {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem : ℕ → ℕ}
    (hrep : TreeMemRep h w base scheme st padCard mem) :
    SeedsAndDescReady h w base st.seeds mem :=
  ⟨hrep.clmulRep, hrep.descRep, extractAllSeeds_eq_of_treeMemRep hrep⟩

/-- `SeedsAndDescReady` is preserved whenever `ClmulTabRep` holds in `mem'` and every bitstream
slice ending at or before `altSeedRegionOffOf P` agrees between `mem'` and `mem`. -/
theorem SeedsAndDescReady.congr {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {mem mem' : ℕ → ℕ}
    (hsd : SeedsAndDescReady h w base seeds mem) (hU : U ≤ 2 ^ w)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (hframe : ∀ off width, off + width ≤ altSeedRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    SeedsAndDescReady h w base seeds mem' := by
  obtain ⟨hds, hsa, _, _⟩ := seedRegion_le_waitRegion (canonicalSchedule h)
  refine ⟨hcl, hsd.descRep.congr fun off _ hhi => hframe off _ (hhi.trans (hds.trans hsa)), ?_⟩
  exact (extractAllSeeds_congr_nonseed (useAlt := 0) h hU fun pos _ hhi =>
    hframe pos 1 (show pos < altSeedRegionOffOf (canonicalSchedule h) from hhi)).trans hsd.seeds_eq

/-- `SeedsAndDescReady` is preserved across any `Memory.Modifies S s s'` transition whose footprint
`S` is disjoint from the `clmul` table `[clmulBase, clmulBase + clmulWords P w)` and that leaves
every bitstream slice ending at or before `altSeedRegionOffOf P` unchanged. -/
theorem SeedsAndDescReady.of_modifies {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {S : Set ℕ} {s s' : Memory.State}
    (hsd : SeedsAndDescReady h w base seeds s.mem) (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hmod : Memory.Modifies S s s')
    (hdisj : Disjoint S (Set.Ico (canonicalTreeLayout h w base).dfs.sc.clmulBase
      ((canonicalTreeLayout h w base).dfs.sc.clmulBase + clmulWords (canonicalSchedule h) w)))
    (hframe : ∀ off width, off + width ≤ altSeedRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s'.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem) :
    SeedsAndDescReady h w base seeds s'.mem := by
  obtain ⟨hfb1, hfb_w⟩ := canonical_descFieldBits_bounds h hU
  have hcl_eq : (canonicalTreeLayout h w base).dfs.sc.clmulBase =
      base + scratchWords (canonicalSchedule h) w := rfl
  have htot : totalSpaceWords h w = scratchWords (canonicalSchedule h) w +
      clmulWords (canonicalSchedule h) w + packedWords (layoutTotalBits h) 1 w := rfl
  have hw_pos : 0 < w := hfb1.trans hfb_w
  refine hsd.congr hU (hsd.clmulRep.congr hw_pos fun a ha1 ha2 =>
    hmod.2 a ?_ fun haS => Set.disjoint_left.mp hdisj haS ⟨ha1, ha2⟩) hframe
  change a < (canonicalTreeLayout h w base).dfs.sc.clmulBase +
    clmulWords (canonicalSchedule h) w at ha2
  omega

private theorem seed_eq_of_ready {U V n R p_min q_min p_max q_max w base ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {mem : ℕ → ℕ}
    (hsd : SeedsAndDescReady h w base seeds mem)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    seeds.seed ℓ hℓ u = extractNodeSeed (canonicalSchedule h) ℓ
      (canonicalTreeLayout h w base).mm.streamBase
      (seedBaseOffOf (canonicalSchedule h) ℓ + u.val * (canonicalSchedule h).nodeHashSeedBits ℓ)
      (canonicalSchedule h).cap w mem := by
  rw [← hsd.seeds_eq]
  rfl

/-- Postcondition preserved by scratch-only seed-based coordinate steps: exact output `expected`,
frontier preservation, `Memory.WellFormed`, and `SeedsAndDescReady` preservation. -/
structure SeedsCoordPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (s : Memory.State) {α : Type}
    (expected : α) (res : α) (s' : Memory.State) : Prop where
  /-- Returned value matches the pure specification. -/
  result_eq : res = expected
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Seed, descriptor, and `clmul`-table invariants are preserved. -/
  ready : SeedsAndDescReady h w base seeds s'.mem

private theorem lift_seeds_post {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s t : Memory.State}
    {α : Type} {expected r : α}
    (hU : U ≤ 2 ^ w) (hsd : SeedsAndDescReady h w base seeds s.mem)
    (hp : SeedEvalPost (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.sc.clmulBase base (canonicalSchedule h).cap s
      expected r t) :
    SeedsCoordPost h w base seeds s expected r t := by
  obtain ⟨hres, hfr', hwf', hrdy', hst, _⟩ := hp
  have ro := canonical_region_order h
  have halt_fbo : altSeedRegionOffOf (canonicalSchedule h) ≤
      forestBitOffOf (canonicalSchedule h) :=
    ro.alt_w.trans (ro.w_m.trans (ro.m_s3.trans (ro.s3_l2.trans (ro.l2_lsh.trans
      (ro.lsh_lt_wth.le.trans ((Nat.le_add_right _ _).trans ro.wth_fbo.le))))))
  exact ⟨hres, hfr', hwf', hsd.congr hU hrdy'.htab fun _ _ hle =>
    readBitsAt_congr_of_add_le (Nat.zero_lt_of_lt hrdy'.h2bTri_lt) (hle.trans halt_fbo) hst⟩

/-! ## Section 2: Single-Edge Seed-Only Coordinate Steps -/

/-- Seed-only `Memory.FramedTriple` specification for `stepGlobalCoordFwdGenProg`: advances
`cm : P.LevelCoord m` (`1 ≤ m < depth`) to `seeds.stepCoordEquiv h1 hm cm` under `U ≤ 2 ^ w` and
`SeedsAndDescReady` (no `V` bound or `TreeMemRep`), modifying only
`Set.Ico base (base + scratchWords P w)`. -/
theorem stepGlobalCoordFwd_seeds_spec
    {U V n R p_min q_min p_max q_max w base m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hsd : SeedsAndDescReady h w base seeds s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth)
    (cm : (canonicalSchedule h).LevelCoord m) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : EdgeStepArg := ⟨descEnvOf tl, m, ⟨cm.node.val, cm.id.val, cm.quot.val⟩⟩
    let c_next := seeds.stepCoordEquiv h1 hm cm
    StepGlobalCoordFwdPre w arg s ∧
    Memory.FramedTriple w s (stepGlobalCoordFwdGenProg arg)
      (96 + (routerRoundCostBound P m P.cap + idCompressorCostBound P (m + 1) P.cap))
      (Set.Ico base (base + scratchWords P w))
      (SeedsCoordPost h w base seeds s ⟨c_next.node.val, c_next.id.val, c_next.quot.val⟩) := by
  obtain ⟨hpre, hft⟩ := stepGlobalCoordFwd_raw_spec hU hfr hwf hsd.clmulRep hsd.descRep h1 hm
    (seed_eq_of_ready hsd hm.le) (seed_eq_of_ready hsd hm) cm
  exact ⟨hpre, hft.mono le_rfl fun _ _ => lift_seeds_post hU hsd⟩

/-- Seed-only `Memory.FramedTriple` specification for `stepGlobalCoordInvGenProg`: inverts
`cnext : P.LevelCoord (m + 1)` (`1 ≤ m < depth`) back to `(seeds.stepCoordEquiv h1 hm).symm cnext`
under `U ≤ 2 ^ w` and `SeedsAndDescReady` (no `V` bound or `TreeMemRep`), modifying only
`Set.Ico base (base + scratchWords P w)`. -/
theorem stepGlobalCoordInv_seeds_spec
    {U V n R p_min q_min p_max q_max w base m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hsd : SeedsAndDescReady h w base seeds s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth)
    (cnext : (canonicalSchedule h).LevelCoord (m + 1)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : EdgeStepArg := ⟨descEnvOf tl, m, ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩⟩
    let cm := (seeds.stepCoordEquiv h1 hm).symm cnext
    StepGlobalCoordInvPre w arg s ∧
    Memory.FramedTriple w s (stepGlobalCoordInvGenProg arg)
      (96 + (idCompressorCostBound P (m + 1) P.cap + routerRoundCostBound P m P.cap))
      (Set.Ico base (base + scratchWords P w))
      (SeedsCoordPost h w base seeds s ⟨cm.node.val, cm.id.val, cm.quot.val⟩) := by
  obtain ⟨hpre, hft⟩ := stepGlobalCoordInv_raw_spec hU hfr hwf hsd.clmulRep hsd.descRep h1 hm
    (seed_eq_of_ready hsd hm.le) (seed_eq_of_ready hsd hm) cnext
  exact ⟨hpre, hft.mono le_rfl fun _ _ => lift_seeds_post hU hsd⟩

/-! ## Section 3: Multi-Level Upward and Downward Coordinate Loops -/

private theorem levelCoordWord_congr {P : TreeSchedule} (seeds : P.SeedAssignment)
    (x : Fin P.paddedUniv) {k₁ k₂ : ℕ} (he : k₁ = k₂)
    (h1a : 1 ≤ k₁) (ha : k₁ ≤ P.depth) (h1b : 1 ≤ k₂) (hb : k₂ ≤ P.depth) :
    let c₁ := seeds.levelCoordEquiv k₁ h1a ha x
    let c₂ := seeds.levelCoordEquiv k₂ h1b hb x
    (⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩ : LevelCoordWord) =
      ⟨c₂.node.val, c₂.id.val, c₂.quot.val⟩ := by
  subst he
  rfl

private def coordStepInv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (x : Fin (canonicalSchedule h).paddedUniv)
    (s₀ : Memory.State) (m : ℕ) (st : ℕ × LevelCoordWord) (t : Memory.State) : Prop :=
  ∃ (h1 : 1 ≤ m) (hd : m ≤ (canonicalSchedule h).depth),
    let c := seeds.levelCoordEquiv m h1 hd x
    SeedsCoordPost h w base seeds s₀ (m, ⟨c.node.val, c.id.val, c.quot.val⟩) st t

private theorem coordStepLoop_spec {U V n R p_min q_min p_max q_max w base jStart jEnd fuel : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s₀ : Memory.State}
    {body : DescLookupEnv × (ℕ × LevelCoordWord) → Memory.Prog (ℕ × LevelCoordWord)}
    {safe : ℕ → DescLookupEnv × (ℕ × LevelCoordWord) → Memory.State → Prop}
    (lvl cost : ℕ → ℕ) (hwf₀ : Memory.WellFormed w s₀)
    (hsd₀ : SeedsAndDescReady h w base seeds s₀.mem)
    (h1s : 1 ≤ jStart) (hds : jStart ≤ (canonicalSchedule h).depth)
    (h1e : 1 ≤ jEnd) (hde : jEnd ≤ (canonicalSchedule h).depth)
    (hlvl0 : lvl 0 = jStart) (hlvlEnd : lvl fuel = jEnd)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hstep : ∀ k < fuel, ∀ st t, coordStepInv h w base seeds x s₀ (lvl k) st t →
      safe w (descEnvOf (canonicalTreeLayout h w base), st) t ∧
      Memory.FramedTriple w t (body (descEnvOf (canonicalTreeLayout h w base), st)) (cost k)
        (Set.Ico base (base + scratchWords (canonicalSchedule h) w))
        (coordStepInv h w base seeds x s₀ (lvl (k + 1)))) :
    let de := descEnvOf (canonicalTreeLayout h w base)
    let cs := seeds.levelCoordEquiv jStart h1s hds x
    let ce := seeds.levelCoordEquiv jEnd h1e hde x
    let st₀ : ℕ × LevelCoordWord := (jStart, ⟨cs.node.val, cs.id.val, cs.quot.val⟩)
    iterationSafe body safe w de fuel st₀ s₀ ∧
    Memory.FramedTriple w s₀ (iterate body de fuel st₀ >>= fun (_, c) => pure c)
      (∑ k ∈ Finset.range fuel, cost k)
      (Set.Ico base (base + scratchWords (canonicalSchedule h) w))
      (SeedsCoordPost h w base seeds s₀ ⟨ce.node.val, ce.id.val, ce.quot.val⟩) := by
  intro de cs ce st₀
  obtain ⟨hsafe, hlft⟩ := FramedTriple.iterate_sum (body := body) (safe := safe) (d := de)
    (n := fuel) (a₀ := st₀) (s := s₀)
    (S := Set.Ico base (base + scratchWords (canonicalSchedule h) w))
    (Q := fun st t => SeedsCoordPost h w base seeds s₀ ⟨ce.node.val, ce.id.val, ce.quot.val⟩ st.2 t)
    cost (fun k => coordStepInv h w base seeds x s₀ (lvl k))
    ⟨hlvl0.symm ▸ h1s, hlvl0.symm ▸ hds,
      Prod.ext hlvl0.symm (levelCoordWord_congr seeds x hlvl0.symm h1s hds _ _), rfl, hwf₀, hsd₀⟩
    (fun k hk st t hi _ => hstep k hk st t hi)
    (fun _ _ ⟨h1f, hdf, hst_f, hfr_f, hwf_f, hsd_f⟩ _ =>
      ⟨(congrArg Prod.snd hst_f).trans
          (levelCoordWord_congr seeds x hlvlEnd h1f hdf h1e hde),
        hfr_f, hwf_f, hsd_f⟩)
  refine ⟨hsafe, ?_⟩
  refine hlft.call (c₂ := 0) subset_rfl fun ⟨_, _⟩ _ hp _ => ?_
  exact Memory.FramedTriple.pure hp

private def stepCoordUpStepProg :
    DescLookupEnv × (ℕ × LevelCoordWord) → Memory.Prog (ℕ × LevelCoordWord)
  | (de, (m, c)) => do
    let mPrev := m - 1
    let cPrev ← stepGlobalCoordInvGenProg ⟨de, mPrev, c⟩
    pure (mPrev, cPrev)

private def StepCoordUpStepPre (w : ℕ) :
    DescLookupEnv × (ℕ × LevelCoordWord) → Memory.State → Prop
  | (de, (m, c)), s => 1 ≤ m ∧ StepGlobalCoordInvPre w ⟨de, m - 1, c⟩ s

private theorem realizes_stepCoordUpStep :
    Realizes .exact stepCoordUpStepProg
      (WordEncoding.encode (α := DescLookupEnv × (ℕ × LevelCoordWord)))
      (WordEncoding.encode (α := ℕ × LevelCoordWord))
      StepCoordUpStepPre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordInvGen]
  all_goals
    rcases d with ⟨de, m, c⟩
    obtain ⟨hm1, hsi⟩ := h
    have ⟨⟨_, _, hw1, _⟩, _⟩ := hsi
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt hw1))
    first
    | exact hsi
    | wram_omega [hm1, h1w]

private def stepCoordUpIterProg :
    (DescLookupEnv × (ℕ × LevelCoordWord)) × ℕ → Memory.Prog (ℕ × LevelCoordWord) :=
  fun ((de, st₀), fuel) => iterate stepCoordUpStepProg de fuel st₀

private theorem realizes_stepCoordUpIter :
    Realizes .exact stepCoordUpIterProg
      (WordEncoding.encode (α := (DescLookupEnv × (ℕ × LevelCoordWord)) × ℕ))
      (WordEncoding.encode (α := ℕ × LevelCoordWord))
      (fun w ((de, st₀), fuel) s =>
        iterationSafe stepCoordUpStepProg StepCoordUpStepPre w de fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := DescLookupEnv))
    (WordEncoding.encode (α := ℕ × LevelCoordWord)) realizes_stepCoordUpStep
    fun ⟨de, m, c⟩ s => by
      have := memoryCost_stepGlobalCoordInv_pos ⟨de, m - 1, c⟩ s
      dsimp only [stepCoordUpStepProg]
      prog_cost

/-- Multi-level upward coordinate stepper: starting from `a = ⟨de, j, c_j⟩`, applies `fuel`
inverse edge steps via `stepGlobalCoordInvGenProg` and returns the resulting `LevelCoordWord` at
level `j - fuel`. -/
def stepCoordUpLoopGenProg : EdgeStepArg × ℕ → Memory.Prog LevelCoordWord
  | (a, fuel) => do
    let (_, c) ← stepCoordUpIterProg ((a.de, (a.level, a.coord)), fuel)
    pure c

/-- Safety precondition for `stepCoordUpLoopGenProg` (opaque; discharged canonically by
`stepCoordUpLoop_seeds_spec`). -/
def StepCoordUpLoopPre (w : ℕ) : EdgeStepArg × ℕ → Memory.State → Prop
  | (a, fuel), s =>
    iterationSafe stepCoordUpStepProg StepCoordUpStepPre w a.de fuel (a.level, a.coord) s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`stepCoordUpLoopGenProg`. -/
theorem realizes_stepCoordUpLoopGen :
    Realizes .exact stepCoordUpLoopGenProg
      (WordEncoding.encode (α := EdgeStepArg × ℕ))
      (WordEncoding.encode (α := LevelCoordWord))
      StepCoordUpLoopPre (fun _ _ => 0) := by
  realize [realizes_stepCoordUpIter]
  rcases d with ⟨a, fuel⟩
  exact h

/-- Seed-only `Memory.FramedTriple` specification for `stepCoordUpLoopGenProg`: steps
`seeds.levelCoordEquiv j _ _ x` up `j - ℓ₀` levels (`1 ≤ ℓ₀ ≤ j ≤ P.depth`) to
`seeds.levelCoordEquiv ℓ₀ _ _ x` under `U ≤ 2 ^ w` and `SeedsAndDescReady`, modifying only
`Set.Ico base (base + scratchWords P w)`. -/
theorem stepCoordUpLoop_seeds_spec
    {U V n R p_min q_min p_max q_max w base ℓ₀ j : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀)
    (hsd₀ : SeedsAndDescReady h w base seeds s₀.mem)
    (h1₀ : 1 ≤ ℓ₀) (h0j : ℓ₀ ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (x : Fin (canonicalSchedule h).paddedUniv) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cj := seeds.levelCoordEquiv j (h1₀.trans h0j) hjd x
    let c0 := seeds.levelCoordEquiv ℓ₀ h1₀ (h0j.trans hjd) x
    let arg : EdgeStepArg := ⟨descEnvOf tl, j, ⟨cj.node.val, cj.id.val, cj.quot.val⟩⟩
    StepCoordUpLoopPre w (arg, j - ℓ₀) s₀ ∧
    Memory.FramedTriple w s₀ (stepCoordUpLoopGenProg (arg, j - ℓ₀))
      (∑ k ∈ Finset.range (j - ℓ₀),
        (96 + (idCompressorCostBound P (j - k) P.cap +
          routerRoundCostBound P (j - k - 1) P.cap)))
      (Set.Ico base (base + scratchWords P w))
      (SeedsCoordPost h w base seeds s₀ ⟨c0.node.val, c0.id.val, c0.quot.val⟩) := by
  intro P tl cj c0 arg
  let cost (k : ℕ) :=
    96 + (idCompressorCostBound P (j - k) P.cap + routerRoundCostBound P (j - k - 1) P.cap)
  refine coordStepLoop_spec (body := stepCoordUpStepProg) (safe := StepCoordUpStepPre)
    (fun k => j - k) cost hwf₀ hsd₀ (h1₀.trans h0j) hjd h1₀ (h0j.trans hjd)
    (Nat.sub_zero j) (show j - (j - ℓ₀) = ℓ₀ by omega) x
    fun k hk st t ⟨h1m, hmd, hst_eq, hfr_t, hwf_t, hsd_t⟩ => ?_
  have h1p : 1 ≤ j - k - 1 := by omega
  have hplt : j - k - 1 < (canonicalSchedule h).depth := by omega
  have hadd : j - k - 1 + 1 = j - k := by omega
  have hsub : j - k - 1 = j - (k + 1) := by omega
  let cm1 := seeds.levelCoordEquiv (j - k - 1 + 1) (Nat.succ_pos _) hplt x
  let cp := seeds.levelCoordEquiv (j - k - 1) h1p hplt.le x
  have hsymm : (seeds.stepCoordEquiv h1p hplt).symm cm1 = cp := by
    dsimp only [cm1, cp]
    rw [DFunLike.congr_fun (seeds.levelCoordEquiv_succ h1p hplt) x, Equiv.trans_apply,
      Equiv.symm_apply_apply]
  have hcw := levelCoordWord_congr seeds x hadd.symm h1m hmd (Nat.succ_pos _) hplt
  dsimp only at hcw
  obtain ⟨hpre, hft⟩ := stepGlobalCoordInv_seeds_spec hU (hfr.trans_eq hfr_t.symm) hwf_t hsd_t
    h1p hplt cm1
  have hcost : 96 + (idCompressorCostBound P (j - k - 1 + 1) P.cap +
      routerRoundCostBound P (j - k - 1) P.cap) = cost k := by
    dsimp only [cost]
    rw [hadd]
  rw [hst_eq, hcw]
  refine ⟨⟨h1m, hpre⟩, ?_⟩
  dsimp only [stepCoordUpStepProg]
  rw [bind_pure_comp]
  refine FramedTriple.map (fun cP => (j - k - 1, cP)) (hft.mono hcost.le fun cP _ hp => ?_)
  have hres : cP = ⟨cp.node.val, cp.id.val, cp.quot.val⟩ := by
    simpa only [hsymm] using hp.result_eq
  exact ⟨hsub ▸ h1p, hsub ▸ hplt.le,
    Prod.ext hsub (hres.trans (levelCoordWord_congr seeds x hsub h1p hplt.le _ _)),
    hp.frontier_eq.trans hfr_t, hp.wf, hp.ready⟩

private def stepCoordDownStepProg :
    DescLookupEnv × (ℕ × LevelCoordWord) → Memory.Prog (ℕ × LevelCoordWord)
  | (de, (m, c)) => do
    let cNext ← stepGlobalCoordFwdGenProg ⟨de, m, c⟩
    pure (m + 1, cNext)

private def StepCoordDownStepPre (w : ℕ) :
    DescLookupEnv × (ℕ × LevelCoordWord) → Memory.State → Prop
  | (de, (m, c)), s => StepGlobalCoordFwdPre w ⟨de, m, c⟩ s

private theorem realizes_stepCoordDownStep :
    Realizes .exact stepCoordDownStepProg
      (WordEncoding.encode (α := DescLookupEnv × (ℕ × LevelCoordWord)))
      (WordEncoding.encode (α := ℕ × LevelCoordWord))
      StepCoordDownStepPre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordFwdGen]
  all_goals
    rcases d with ⟨de, m, c⟩
    have ⟨⟨⟨_, _, hfb_pos, _, _, hfit_off, _⟩, _, _⟩, _⟩ := h
    have hfit_m1 : Fits w (m + 1) :=
      ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0 < 24) hfb_pos)).trans
        (Nat.le_add_left _ _)).trans_lt hfit_off
    first
    | exact h
    | wram_omega [hfit_m1]

private def stepCoordDownIterProg :
    (DescLookupEnv × (ℕ × LevelCoordWord)) × ℕ → Memory.Prog (ℕ × LevelCoordWord) :=
  fun ((de, st₀), fuel) => iterate stepCoordDownStepProg de fuel st₀

private theorem realizes_stepCoordDownIter :
    Realizes .exact stepCoordDownIterProg
      (WordEncoding.encode (α := (DescLookupEnv × (ℕ × LevelCoordWord)) × ℕ))
      (WordEncoding.encode (α := ℕ × LevelCoordWord))
      (fun w ((de, st₀), fuel) s =>
        iterationSafe stepCoordDownStepProg StepCoordDownStepPre w de fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := DescLookupEnv))
    (WordEncoding.encode (α := ℕ × LevelCoordWord)) realizes_stepCoordDownStep
    fun ⟨de, m, c⟩ s => by
      have := memoryCost_stepGlobalCoordFwd_pos ⟨de, m, c⟩ s
      dsimp only [stepCoordDownStepProg]
      prog_cost

/-- Multi-level downward coordinate stepper: starting from `a = ⟨de, j, c_j⟩`, applies `fuel`
forward edge steps via `stepGlobalCoordFwdGenProg` and returns the resulting `LevelCoordWord` at
level `j + fuel`. -/
def stepCoordDownLoopGenProg : EdgeStepArg × ℕ → Memory.Prog LevelCoordWord
  | (a, fuel) => do
    let (_, c) ← stepCoordDownIterProg ((a.de, (a.level, a.coord)), fuel)
    pure c

/-- Safety precondition for `stepCoordDownLoopGenProg` (opaque; discharged canonically by
`stepCoordDownLoop_seeds_spec`). -/
def StepCoordDownLoopPre (w : ℕ) : EdgeStepArg × ℕ → Memory.State → Prop
  | (a, fuel), s =>
    iterationSafe stepCoordDownStepProg StepCoordDownStepPre w a.de fuel (a.level, a.coord) s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`stepCoordDownLoopGenProg`. -/
theorem realizes_stepCoordDownLoopGen :
    Realizes .exact stepCoordDownLoopGenProg
      (WordEncoding.encode (α := EdgeStepArg × ℕ))
      (WordEncoding.encode (α := LevelCoordWord))
      StepCoordDownLoopPre (fun _ _ => 0) := by
  realize [realizes_stepCoordDownIter]
  rcases d with ⟨a, fuel⟩
  exact h

/-- Seed-only `Memory.FramedTriple` specification for `stepCoordDownLoopGenProg`: steps
`seeds.levelCoordEquiv j _ _ x` down `ℓ₀ - j` levels (`1 ≤ j ≤ ℓ₀ ≤ P.depth`) to
`seeds.levelCoordEquiv ℓ₀ _ _ x` under `U ≤ 2 ^ w` and `SeedsAndDescReady`, modifying only
`Set.Ico base (base + scratchWords P w)`. -/
theorem stepCoordDownLoop_seeds_spec
    {U V n R p_min q_min p_max q_max w base j ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀)
    (hsd₀ : SeedsAndDescReady h w base seeds s₀.mem)
    (h1j : 1 ≤ j) (hj0 : j ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (x : Fin (canonicalSchedule h).paddedUniv) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cj := seeds.levelCoordEquiv j h1j (hj0.trans hℓ₀) x
    let c0 := seeds.levelCoordEquiv ℓ₀ (h1j.trans hj0) hℓ₀ x
    let arg : EdgeStepArg := ⟨descEnvOf tl, j, ⟨cj.node.val, cj.id.val, cj.quot.val⟩⟩
    StepCoordDownLoopPre w (arg, ℓ₀ - j) s₀ ∧
    Memory.FramedTriple w s₀ (stepCoordDownLoopGenProg (arg, ℓ₀ - j))
      (∑ k ∈ Finset.range (ℓ₀ - j),
        (96 + (routerRoundCostBound P (j + k) P.cap +
          idCompressorCostBound P (j + k + 1) P.cap)))
      (Set.Ico base (base + scratchWords P w))
      (SeedsCoordPost h w base seeds s₀ ⟨c0.node.val, c0.id.val, c0.quot.val⟩) := by
  intro P tl cj c0 arg
  let cost (k : ℕ) :=
    96 + (routerRoundCostBound P (j + k) P.cap + idCompressorCostBound P (j + k + 1) P.cap)
  refine coordStepLoop_spec (body := stepCoordDownStepProg) (safe := StepCoordDownStepPre)
    (fun k => j + k) cost hwf₀ hsd₀ h1j (hj0.trans hℓ₀) (h1j.trans hj0) hℓ₀
    (Nat.add_zero j) (Nat.add_sub_cancel' hj0) x
    fun k hk st t ⟨h1m, _, hst_eq, hfr_t, hwf_t, hsd_t⟩ => ?_
  have hmlt : j + k < (canonicalSchedule h).depth := by omega
  let cm := seeds.levelCoordEquiv (j + k) h1m hmlt.le x
  let cn := seeds.levelCoordEquiv (j + k + 1) (Nat.succ_pos _) hmlt x
  have hstep : seeds.stepCoordEquiv h1m hmlt cm = cn := by
    dsimp only [cm, cn]
    rw [DFunLike.congr_fun (seeds.levelCoordEquiv_succ h1m hmlt) x, Equiv.trans_apply]
  obtain ⟨hpre, hft⟩ := stepGlobalCoordFwd_seeds_spec hU (hfr.trans_eq hfr_t.symm) hwf_t hsd_t
    h1m hmlt cm
  rw [hst_eq]
  refine ⟨hpre, ?_⟩
  dsimp only [stepCoordDownStepProg]
  rw [bind_pure_comp]
  refine FramedTriple.map (fun cN => (j + k + 1, cN)) (hft.mono le_rfl fun cN _ hp => ?_)
  have hres : cN = ⟨cn.node.val, cn.id.val, cn.quot.val⟩ := by
    simpa only [hstep] using hp.result_eq
  exact ⟨Nat.succ_pos _, hmlt, Prod.ext rfl hres, hp.frontier_eq.trans hfr_t, hp.wf, hp.ready⟩

/-! ## Section 4: Coordinate-to-Primitive Uncompression (`coordToPrimAtGenProg`) -/

/-- `3`-word uncompressed primitive coordinate returned by `coordToPrimAtGenProg`: the left and
right halves of `(seeds.primCoordAt ℓ₀ hℓ₀ x).2` together with the parent-level quotient
`quotAt (ℓ₀ - 1)` (`0` when `ℓ₀ = 1`). -/
structure PrimCoordWord where
  /-- Left half `primXL` of the level-`ℓ₀` primitive identifier. -/
  primL : ℕ
  /-- Right half `primXR` of the level-`ℓ₀` primitive identifier. -/
  primR : ℕ
  /-- Parent-level quotient `quotAt (ℓ₀ - 1)` when `1 < ℓ₀`, or `0` when `ℓ₀ = 1`. -/
  quotPrev : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `PrimCoordWord`. -/
word_enc_structure encPrimCoordWord : PrimCoordWord where
  primL : wordWords, primR : wordWords, quotPrev : wordWords

instance : WordEncoding PrimCoordWord := ⟨3, encPrimCoordWord⟩

/-- Uncompress a level-`ℓ₀` coordinate `a = ⟨de, ℓ₀, ⟨u₀, id₀, q₀⟩⟩` (`1 ≤ ℓ₀ ≤ depth`) into
`⟨primL, primR, quotPrev⟩` by loading the level-`ℓ₀` ID-compressor template (via
`buildPrimZeroOneGenProg` when `ℓ₀ ≤ 1` and `buildEdgeStepCoordGenProg` otherwise), splitting off
the `remBits (ℓ₀ - 1)`-bit remainder when `1 < ℓ₀`, and applying the involutive
`idCompressorGenProg` (`≤ 96 + idCompressorCostBound P ℓ₀ P.cap` memory calls). -/
def coordToPrimAtGenProg (a : EdgeStepArg) : Memory.Prog PrimCoordWord :=
  if a.level ≤ 1 then do
    let p0 ← buildPrimZeroOneGenProg a.de
    let childOff := p0.lvl1BaseBitOff + a.coord.node * p0.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p0.idTriTemplate with seedBitOff := childOff }
    let (primL, _) ← idCompressorGenProg (tp1, (a.coord.id, a.coord.quot))
    pure ⟨primL, a.coord.quot, 0⟩
  else do
    let sp ← buildEdgeStepCoordGenProg (a.de, a.level - 1)
    let maskRM := (1 <<< sp.remBitsM) - 1
    let remM := a.coord.quot &&& maskRM
    let quotPrev := a.coord.quot >>> sp.remBitsM
    let cOff := sp.childBaseBitOff + a.coord.node * sp.childNodeSeedBits
    let tpId : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    let (primL, _) ← idCompressorGenProg (tpId, (a.coord.id, remM))
    pure ⟨primL, remM, quotPrev⟩

private structure CoordToPrimAtPreBody (w : ℕ) (a : EdgeStepArg) (s : Memory.State) : Prop where
  le_one : a.level ≤ 1 →
    let p0 := (Memory.spec 0).clientResult s (buildPrimZeroOneGenProg a.de)
    BuildZeroOneStepPre w a.de s ∧
    IdCompressorPre w
      ({ p0.idTriTemplate with
          seedBitOff := p0.lvl1BaseBitOff + a.coord.node * p0.lvl1NodeSeedBits },
        (a.coord.id, a.coord.quot)) s
  gt_one : ¬ a.level ≤ 1 →
    let sp := (Memory.spec 0).clientResult s (buildEdgeStepCoordGenProg (a.de, a.level - 1))
    BuildEdgeStepCoordPre w (a.de, a.level - 1) s ∧
    sp.remBitsM < w ∧
    IdCompressorPre w
      ({ sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + a.coord.node * sp.childNodeSeedBits },
        (a.coord.id, a.coord.quot &&& (2 ^ sp.remBitsM - 1))) s

/-- Safety precondition for `coordToPrimAtGenProg` (opaque; discharged canonically by
`coordToPrimAt_seeds_spec`). -/
def CoordToPrimAtPre (w : ℕ) (a : EdgeStepArg) (s : Memory.State) : Prop :=
  CoordToPrimAtPreBody w a s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`coordToPrimAtGenProg`. -/
theorem realizes_coordToPrimAtGen :
    Realizes .exact coordToPrimAtGenProg
      (WordEncoding.encode (α := EdgeStepArg))
      (WordEncoding.encode (α := PrimCoordWord))
      CoordToPrimAtPre (fun _ _ => 0) := by
  realize [realizes_buildPrimZeroOneGen, realizes_buildEdgeStepCoordGen, realizes_idCompressorGen]
  all_goals
    obtain ⟨h1_ok, h2_ok⟩ := h
    by_cases hle1 : d.level ≤ 1
    · obtain ⟨hbp, hid⟩ := h1_ok hle1
      have ⟨_, _, hvp, _⟩ := hid
      have hseed := hvp.seed_end_le
      have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt hvp.w_pos)
      have hst := (clientState_width w (buildPrimZeroOneGenProg d.de) s).symm.trans
        (buildPrimZeroOne_framedTriple hbp).post.2
      try rw [hst]
      dsimp only at hseed ⊢
      first
      | exact hbp
      | exact hid
      | wram_omega [h1w, hvp.fits_totalBits, hseed]
    · obtain ⟨hbe, hrm_lt, hid⟩ := h2_ok hle1
      have ⟨_, _, hvp, _⟩ := hid
      have hseed := hvp.seed_end_le
      have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt hvp.w_pos)
      have hrm_pow := Nat.pow_lt_pow_right Nat.one_lt_two hrm_lt
      have hrm_pos : 1 ≤ 2 ^ ((Memory.spec 0).clientResult s
          (buildEdgeStepCoordGenProg (d.de, d.level - 1))).remBitsM := Nat.one_le_two_pow
      have hst := (clientState_width w
        (buildEdgeStepCoordGenProg (d.de, d.level - 1)) s).symm.trans
        (buildEdgeStepCoord_framedTriple hbe).post.2
      try rw [hst]
      dsimp only at hseed ⊢
      simp only [Nat.one_shiftLeft] at *
      first
      | exact hbe
      | exact hid
      | wram_omega [h1w, hrm_lt, hrm_pow, hrm_pos, hvp.fits_totalBits, hseed]

private theorem uncompress_id_at_node
    {U V n R p_min q_min p_max q_max w base k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hwf₀ : Memory.WellFormed w s₀)
    (hsd₀ : SeedsAndDescReady h w base seeds s₀.mem)
    (hrdy : SeedEvalReady (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.sc.clmulBase base (canonicalSchedule h).cap s₀)
    (hk : k + 1 ≤ (canonicalSchedule h).depth)
    (x : Fin (canonicalSchedule h).paddedUniv) (qPrev : ℕ)
    {pL : Fin (2 ^ (canonicalSchedule h).idBits (k + 1))}
    {pR : Fin ((canonicalSchedule h).idCompRightUniv (k + 1))}
    (hp : (seeds.primCoordAt (k + 1) hk x).2 = (pL, pR))
    (hr_fit : Fits w pR.val) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c0 := seeds.levelCoordEquiv (k + 1) (Nat.succ_pos k) hk x
    let cOff := seedBaseOffOf P (k + 1) + c0.node.val * P.nodeHashSeedBits (k + 1)
    let tp := mkIdTriParams P (k + 1) w tl.mm.streamBase cOff tl.dfs.sc.clmulBase base P.cap
    IdCompressorPre w (tp, (c0.id.val, pR.val)) s₀ ∧
    Memory.FramedTriple w s₀
      (idCompressorGenProg (tp, (c0.id.val, pR.val)) >>=
        fun (primL, _) => pure (⟨primL, pR.val, qPrev⟩ : PrimCoordWord))
      (idCompressorCostBound P (k + 1) P.cap)
      (Set.Ico base (base + scratchWords P w))
      (SeedsCoordPost h w base seeds s₀ ⟨pL.val, pR.val, qPrev⟩) := by
  intro P tl c0 cOff tp
  have hbd : cOff + FeistelPerm.idCompressorSeedBits (P.idBits (k + 1))
      (P.idCompRightUniv (k + 1)) ≤ forestBitOffOf P := by
    have hsb : cOff + P.nodeHashSeedBits (k + 1) ≤ forestBitOffOf P :=
      seedBound_le_forestBitOff h hk c0.node
    have hid_le : FeistelPerm.idCompressorSeedBits (P.idBits (k + 1))
        (P.idCompRightUniv (k + 1)) ≤ P.nodeHashSeedBits (k + 1) := by
      dsimp only [TreeSchedule.nodeHashSeedBits]
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      exact Nat.le_add_left _ _
    exact (Nat.add_le_add_left hid_le cOff).trans hsb
  obtain ⟨hid_pre, hid_ft⟩ :=
    idCompressorProg_spec hrdy hwf₀ (Nat.succ_pos k) hk hbd c0.id pR hr_fit
  have hseed : extractIdSeed P (k + 1) tl.mm.streamBase cOff P.cap w s₀.mem =
      P.idSeedOfNodeSeed (seeds.seed (k + 1) hk (seeds.nodeAt (k + 1) hk x)) := by
    rw [← seeds.levelCoordEquiv_node (Nat.succ_pos k) hk x]
    change _ = P.idSeedOfNodeSeed (seeds.seed (k + 1) hk c0.node)
    rw [seed_eq_of_ready hsd₀ hk c0.node, idSeedOfNodeSeed_extractNodeSeed]
  have hinv : FeistelPerm.idCompressorPerm (P.idBits (k + 1)) (P.idCompRightUniv (k + 1))
      (extractIdSeed P (k + 1) tl.mm.streamBase cOff P.cap w s₀.mem) (c0.id, pR) = (pL, pR) := by
    have hid_eq : c0.id = FeistelPerm.feistelHead
        (FeistelPerm.idCompressorRound (P.idBits (k + 1)) (P.idCompRightUniv (k + 1))
          (P.idSeedOfNodeSeed (seeds.seed (k + 1) hk (seeds.nodeAt (k + 1) hk x)))) (pL, pR) := by
      have hh := seeds.idAt_succ_eq_idCompressorHead hk x
      rw [FeistelPerm.idCompressorHead_apply, hp] at hh
      exact hh
    rw [hseed, hid_eq, FeistelPerm.idCompressorPerm_apply]
    exact FeistelPerm.feistelPair_feistelPair _ (pL, pR)
  refine ⟨hid_pre, ?_⟩
  refine hid_ft.call (c₂ := 0)
    (canonical_scratchSafe_sub rfl (hrdy.hid_tri_ready (k + 1) (Nat.succ_pos k) hk))
    fun ⟨primL, _⟩ _ hpost _ => ?_
  have hsp := lift_seeds_post hU hsd₀ hpost
  have hpl : primL = pL.val := by
    have h1 := congrArg Prod.fst hsp.result_eq
    dsimp only at h1
    rw [hinv] at h1
    exact h1
  exact Memory.FramedTriple.pure ⟨by rw [hpl], hsp.frontier_eq, hsp.wf, hsp.ready⟩

/-- Seed-only `Memory.FramedTriple` specification for `coordToPrimAtGenProg`: recovers
`⟨primXL p, primXR p, qPrev⟩` from `seeds.levelCoordEquiv ℓ₀ h1₀ hℓ₀ x` (`1 ≤ ℓ₀ ≤ P.depth`), where
`p = (seeds.primCoordAt ℓ₀ hℓ₀ x).2` and `qPrev` is `(seeds.quotAt (ℓ₀ - 1) _ _ x).val` for
`1 < ℓ₀` and `0` for `ℓ₀ = 1`, under `U ≤ 2 ^ w` and `SeedsAndDescReady`, modifying only
`Set.Ico base (base + scratchWords P w)`. At `ℓ₀ = 1`, because `levelCoordEquiv 1` is a bijection
and `FeistelPerm.idCompressorPerm` is an involution, instantiating at
`(seeds.levelCoordEquiv 1 _ _).symm ⟨u₁, pL, pR⟩` also covers forward level-`1` compression. -/
theorem coordToPrimAt_seeds_spec
    {U V n R p_min q_min p_max q_max w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀)
    (hsd₀ : SeedsAndDescReady h w base seeds s₀.mem)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (x : Fin (canonicalSchedule h).paddedUniv) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c0 := seeds.levelCoordEquiv ℓ₀ h1₀ hℓ₀ x
    let arg : EdgeStepArg := ⟨descEnvOf tl, ℓ₀, ⟨c0.node.val, c0.id.val, c0.quot.val⟩⟩
    let p := (seeds.primCoordAt ℓ₀ hℓ₀ x).2
    let qPrev := if h1lt : 1 < ℓ₀ then
      (seeds.quotAt (ℓ₀ - 1) (by omega) (by omega) x).val else 0
    CoordToPrimAtPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (coordToPrimAtGenProg arg)
      (96 + idCompressorCostBound P ℓ₀ P.cap)
      (Set.Ico base (base + scratchWords P w))
      (SeedsCoordPost h w base seeds s₀ ⟨primXL p, primXR p, qPrev⟩) := by
  have hrdy := canonical_seedEvalReady_forest h hU hfr hsd₀.clmulRep
  have hq_fit : Fits w (seeds.levelCoordEquiv ℓ₀ h1₀ hℓ₀ x).quot.val :=
    ((seeds.levelCoordEquiv ℓ₀ h1₀ hℓ₀ x).quot.isLt.trans (Nat.lt_of_le_of_lt
      (Nat.le_mul_of_pos_left _ (by decide)) (two_mul_quotUniv_lt_univ h h1₀ hℓ₀))).trans_le hU
  rcases ℓ₀ with _ | _ | m₀
  · exact (Nat.not_succ_le_zero 0 h1₀).elim
  · intro P tl c0 arg p qPrev
    rcases hp : (seeds.primCoordAt 1 hℓ₀ x).2 with ⟨pL, pR⟩
    have hq_eq : c0.quot.val = pR.val := by
      dsimp only [c0]
      rw [seeds.levelCoordEquiv_one, seeds.levelOneCoordEquiv_apply,
        ← seeds.primCoordAt_one hℓ₀ x, seeds.primOneToCoordOneEquiv_apply, hp,
        FeistelPerm.feistelPair]
    obtain ⟨hbp_pre, hbp_ft⟩ := buildPrimZeroOne_raw_spec hU hfr hsd₀.descRep
    obtain ⟨hid_pre, hid_ft⟩ := uncompress_id_at_node hU hwf₀ hsd₀ hrdy hℓ₀ x 0 hp (hq_eq ▸ hq_fit)
    have hbp_res := (clientResult_width w _ s₀).symm.trans hbp_ft.post.1
    refine ⟨⟨fun _ => ⟨hbp_pre, ?_⟩, fun hn => (hn le_rfl).elim⟩, ?_⟩
    · dsimp only [arg]
      rw [hbp_res, hq_eq]
      exact hid_pre
    · dsimp only [coordToPrimAtGenProg, arg, p, qPrev]
      rw [ite_eq_left le_rfl, dite_eq_right (Nat.lt_irrefl 1), hp]
      refine FramedTriple.call_eq hbp_ft (Set.empty_subset _) ?_
      dsimp only [mkPrimZeroOneParams, primXL, primXR]
      rw [update_seedBitOff_mkIdTriParams, hq_eq]
      exact hid_ft
  · intro P tl c0 arg p qPrev
    have h1m : 1 ≤ m₀ + 1 := Nat.succ_pos m₀
    let cm := seeds.levelCoordEquiv (m₀ + 1) h1m (Nat.le_of_succ_le hℓ₀) x
    rcases hpc : seeds.primCoordAt (m₀ + 2) hℓ₀ x with ⟨pu, pL, pR⟩
    have hp : (seeds.primCoordAt (m₀ + 2) hℓ₀ x).2 = (pL, pR) := congrArg Prod.snd hpc
    rcases hps : seeds.primSuccToIdRemEquiv h1m hℓ₀ (pu, pL, pR) with ⟨u', id', rem⟩
    have ⟨_, _, hrem_val⟩ := hps ▸ seeds.primSuccToIdRemEquiv_apply h1m hℓ₀ (pu, pL, pR)
    have hq_val : c0.quot.val = (cm.quot.val <<< P.remBits (m₀ + 1)) + rem.val := by
      have hrt := (seeds.primCoordAt_succ_succ hℓ₀ x).symm.trans hpc
      dsimp only [c0] at hrt ⊢
      rw [DFunLike.congr_fun (seeds.levelCoordEquiv_succ h1m hℓ₀) x, Equiv.trans_apply,
        seeds.stepCoordEquiv_apply, hrt]
      simpa only [hps] using TreeSchedule.SeedAssignment.val_quotMergeEquiv h1m cm.quot rem
    obtain ⟨hand, hshr⟩ := pack_unpack_roundtrip (q := cm.quot.val) rem.isLt
    have hrem_eq := (congrArg (· &&& (2 ^ P.remBits (m₀ + 1) - 1)) hq_val).trans
      (hand.trans hrem_val)
    have hqp_eq : c0.quot.val >>> P.remBits (m₀ + 1) = cm.quot.val := by rw [hq_val, hshr]
    obtain ⟨hbe_pre, hbe_ft⟩ := buildEdgeStepCoord_raw_spec hU hfr hsd₀.descRep h1m hℓ₀
    obtain ⟨hid_pre, hid_ft⟩ := uncompress_id_at_node hU hwf₀ hsd₀ hrdy hℓ₀ x cm.quot.val hp
      (Nat.lt_of_le_of_lt (hrem_eq.symm.le.trans Nat.and_le_left) hq_fit)
    have hbe_res := (clientResult_width w _ s₀).symm.trans hbe_ft.post.1
    refine ⟨⟨fun hle => absurd hle (show ¬ m₀ + 1 + 1 ≤ 1 by omega), fun _ => ⟨hbe_pre, ?_⟩⟩, ?_⟩
    · dsimp only [arg]
      rw [show m₀ + 2 - 1 = m₀ + 1 from rfl, hbe_res]
      dsimp only [mkStepCoordParams]
      rw [update_seedBitOff_mkIdTriParams, hrem_eq]
      exact ⟨hrdy.remBits_lt h1m hℓ₀, hid_pre⟩
    · dsimp only [coordToPrimAtGenProg, arg, p, qPrev]
      rw [ite_eq_right (by omega), dite_eq_left (show 1 < m₀ + 2 by omega), hp]
      refine FramedTriple.call_eq hbe_ft (Set.empty_subset _) ?_
      dsimp only [mkStepCoordParams, primXL, primXR]
      rw [Nat.one_shiftLeft, update_seedBitOff_mkIdTriParams, hrem_eq, hqp_eq]
      exact hid_ft

/-! ## Section 5: Non-Vacuity Witnesses -/

private def sampleCoordDesc : LevelDesc :=
  { cumBranchBits := 0, branchBits := 1, nLow := 0, nHigh := 0, idBits := 1, remBits := 1,
    cumRemFrom3 := 0, quotBits := 0, nodeHashSeedBits := 0, idSeedBits := 0, usesDoubleTab := 0,
    dtCharBits := 0, triRouterCeff := 1, triRouterHalfLimbs := 1, triRouterKdeg := 2,
    triIdCeff := 1, triIdHalfLimbs := 1, seedBaseOff := 0, waitBaseOff := 0, tableCap := 0,
    metaBaseOff := 0, cumPayloadQuotBits := 0, cumPayloadSlots := 0, sub3RelOff := 0 }

private abbrev sampleCoordEnv : DescLookupEnv := ⟨⟨16, 0, 100, 150, 1, 0, 0⟩, 0, 16⟩

private abbrev sampleCoordTp : TrinomialEvalParams := ⟨16, 0, 0, 100, 1, 150, 1, 1, 2, 1⟩

private theorem sample_tp_valid {t : Memory.State} (hfr : t.frontier = 200) :
    TrinomialParamsValid 16 1152 0 sampleCoordTp t :=
  { w_eq := rfl, w_pos := by decide, cEff_pos := by decide, cEff_le_bTri := le_rfl,
    two_bTri_lt_w := by decide, halfLimbs_pos := by decide, halfLimbs_mul_cEff := by decide,
    fits_six_halfLimbs := by decide, fits_kDeg := by decide, sOut_lt_w := by decide,
    seed_end_le := by decide, fits_totalBits := by decide,
    stream_le_frontier := hfr.symm ▸ (by decide : 0 + packedWords 1152 1 16 ≤ 200),
    fits_stream_end := by decide,
    clmul_le_frontier :=
      hfr.symm ▸ (by decide : 100 + packedWords (2 ^ (2 * 1)) (2 * 1) 16 ≤ 200),
    fits_clmul_end := by decide,
    scratch_le_frontier := hfr.symm ▸ (by decide : 150 + packedWords (6 * 1) 1 16 ≤ 200),
    fits_scratch_end := by decide,
    stream_disjoint_scratch := Or.inl (by decide),
    clmul_disjoint_scratch := Or.inl (by decide) }

private theorem exists_sample_coord_state :
    ∃ s : Memory.State,
      s.frontier = 200 ∧ Memory.WellFormed 16 s ∧ ClmulTabRep 100 1 16 s.mem ∧
      (∀ ℓ ≤ 2, LevelDescAccessPre 16 ⟨0, 0, 16, 16, ℓ⟩ s) ∧
      (∀ ℓ ≤ 2, readLevelDescPure ⟨0, 0, 16, 16, ℓ⟩ s.mem = sampleCoordDesc) := by
  let s₀ : Memory.State := ⟨fun _ => 0, 200⟩
  have hwf₀ : Memory.WellFormed 16 s₀ := ⟨by decide, fun _ => Nat.two_pow_pos 16⟩
  have hflt : sampleCoordDesc.FieldsLt 16 := by
    dsimp only [LevelDesc.FieldsLt, sampleCoordDesc]
    decide
  obtain ⟨_, _, hrd0, _⟩ := (writeLevelDesc_framedTriple (w := 16) (totalBits := 384)
    (loc := ⟨0, 0, 16, 16, 0⟩) (desc := sampleCoordDesc) (s₀ := s₀) rfl (by decide) le_rfl hflt
    (by decide) hwf₀ (by decide)).post
  have henc_lt : ∀ k : Fin 24, encLevelDesc sampleCoordDesc k < 2 ^ 16 := fun k => by
    rw [← hrd0, encLevelDesc_readLevelDescPure]
    exact readBitsAt_lt _ _ 16 _ _
  obtain ⟨_, hwf_cl, hcl⟩ := (initClmulTabGenProg_framedTriple (w := 16) (clmulBase := 100)
    (b_tri := 1) (s₀ := s₀) hwf₀ (by decide)).post
  let s_cl := (Memory.spec 16).clientState s₀ (initClmulTabGenProg (1, clmulLayout 100 1 16))
  let s : Memory.State :=
    ⟨fun a => if a < 72 then encLevelDesc sampleCoordDesc ⟨a % 24, Nat.mod_lt _ (by decide)⟩
      else s_cl.mem a, 200⟩
  have hwf : Memory.WellFormed 16 s := ⟨by decide, fun a => by
    change (if a < 72 then _ else _) < 2 ^ 16
    by_cases ha : a < 72
    · exact lt_of_eq_of_lt (ite_eq_left ha) (henc_lt _)
    · exact lt_of_eq_of_lt (ite_eq_right ha) (hwf_cl.mem_fits a)⟩
  refine ⟨s, rfl, hwf, hcl.congr (by decide) fun a ha _ => ite_eq_right (by omega),
    fun ℓ hℓ => (levelDesc_access_of_le (depth := 2) (totalBits := 1152) rfl (by decide) le_rfl
      (by decide) (by decide) (by decide) hℓ).2,
    fun ℓ hℓ => readLevelDescPure_eq_of_enc fun k => ?_⟩
  have hk := k.isLt
  dsimp only [readBitsAt, readBitSlice]
  rw [show (0 + ℓ * (24 * 16) + k.val * 16) / 16 = 24 * ℓ + k.val by omega,
    show (0 + ℓ * (24 * 16) + k.val * 16) % 16 = 0 by omega, Nat.zero_add]
  change (s.mem (24 * ℓ + k.val) >>> 0 &&& (2 ^ 16 - 1)) ^^^
    ((s.mem (24 * ℓ + k.val + 1) >>> 0 &&& 0) <<< 16) = _
  rw [Nat.shiftRight_zero, Nat.shiftRight_zero, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hwf.mem_fits _)]
  change (if 24 * ℓ + k.val < 72 then _ else _) = _
  rw [ite_eq_left (by omega)]
  refine congrArg (encLevelDesc sampleCoordDesc) (Fin.ext ?_)
  dsimp only
  omega

/-- Closed, unconditional `w = 16` witness exercising both branches of `CoordToPrimAtPre`
(`ℓ₀ = 1` and `ℓ₀ = 2`) and the `0`-step boundary of `StepCoordUpLoopPre` and
`StepCoordDownLoopPre` (with concrete `0`-cost `Memory.FramedTriple` returns). Does not instantiate
a canonical `ValidRegime` layout (covered by the third witness below). -/
private example :
    ∃ s : Memory.State,
      CoordToPrimAtPre 16 ⟨sampleCoordEnv, 1, ⟨0, 0, 0⟩⟩ s ∧
      CoordToPrimAtPre 16 ⟨sampleCoordEnv, 2, ⟨0, 0, 0⟩⟩ s ∧
      StepCoordUpLoopPre 16 (⟨sampleCoordEnv, 1, ⟨0, 0, 0⟩⟩, 0) s ∧
      StepCoordDownLoopPre 16 (⟨sampleCoordEnv, 1, ⟨0, 0, 0⟩⟩, 0) s ∧
      Memory.FramedTriple 16 s (stepCoordUpLoopGenProg (⟨sampleCoordEnv, 1, ⟨0, 0, 0⟩⟩, 0)) 0 ∅
        (fun r t => r = ⟨0, 0, 0⟩ ∧ t = s) := by
  obtain ⟨s, hfr, _, htab, hacc, hread⟩ := exists_sample_coord_state
  have h0 : Fits 16 0 := Nat.two_pow_pos 16
  have hbp : BuildZeroOneStepPre 16 sampleCoordEnv s :=
    ⟨hacc 0 (by decide), hacc 1 (by decide), by decide, fun _ => ⟨h0, h0⟩⟩
  have hbe : BuildEdgeStepCoordPre 16 (sampleCoordEnv, 1) s :=
    ⟨hacc 1 (by decide), hacc 2 le_rfl, by decide, fun _ => ⟨h0, h0⟩⟩
  have hid : IdCompressorPre 16 (sampleCoordTp, (0, 0)) s :=
    ⟨1152, 0, sample_tp_valid hfr, htab, by decide, by decide, by decide⟩
  have hbp_res := (clientResult_width 16 (buildPrimZeroOneGenProg sampleCoordEnv) s).symm.trans
    (buildPrimZeroOne_framedTriple hbp).post.1
  have hbe_res := (clientResult_width 16 (buildEdgeStepCoordGenProg (sampleCoordEnv, 1))
    s).symm.trans (buildEdgeStepCoord_framedTriple hbe).post.1
  refine ⟨s, ⟨fun _ => ⟨hbp, ?_⟩, fun hn => (hn le_rfl).elim⟩,
    ⟨fun hle => absurd hle (by decide), fun _ => ⟨hbe, ?_⟩⟩, trivial, trivial, ?_⟩
  · dsimp only
    rw [hbp_res, clientResult_buildStepCoordGenProg, hread 1 (by decide)]
    exact hid
  · dsimp only
    rw [show 2 - 1 = 1 from rfl, hbe_res, clientResult_buildStepCoordGenProg,
      hread 1 (by decide), hread 2 le_rfl]
    exact ⟨by decide, hid⟩
  · dsimp only [stepCoordUpLoopGenProg, stepCoordUpIterProg, iterate]
    rw [pure_bind]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private abbrev sampleCoordRp : RouterEvalParams := ⟨0, ⟨16, 0, 0, 0, 0, 0, 1⟩, sampleCoordTp⟩

private theorem sample_router_step {t : Memory.State} (hfr : t.frontier = 200)
    (hwf : Memory.WellFormed 16 t) (htab : ClmulTabRep 100 1 16 t.mem) (z : Fin 2) :
    let p := routerRoundGenProg (sampleCoordRp, z.val)
    (Memory.spec 0).clientResult t p < 2 ∧
    ((Memory.spec 0).clientState t p).frontier = 200 ∧
    Memory.Modifies (triScratchSet 16 sampleCoordTp) t ((Memory.spec 0).clientState t p) := by
  have hrv : RouterRoundValid 16 1152 0 sampleCoordRp t :=
    { dt_w_eq := fun h => absurd h zero_ne_one, dt_seed_end_le := fun h => absurd h zero_ne_one,
      dt_stream_le_frontier := fun h => absurd h zero_ne_one,
      tri_vp := fun _ => sample_tp_valid hfr, tri_tab := fun _ => htab,
      tri_fit_deg := fun _ => by decide }
  obtain ⟨_, _, hmod, hres, hfr', _⟩ := framedTriple_iff_realization.mp
    (routerRoundGenProg_framedTriple (z := z) hrv
      (fun _ => z.isLt.trans (by decide)) (fun _ => z.isLt.trans (by decide)) hwf)
  refine ⟨?_, hfr'.trans hfr, hmod⟩
  rw [hres]
  dsimp only [routerRoundEval, sampleCoordRp]
  rw [dite_eq_right zero_ne_one]
  exact Fin.isLt _

/-- Closed, unconditional `w = 16` witness exercising non-zero (`fuel = 1`) `StepCoordUpLoopPre`
and `StepCoordDownLoopPre` in the trinomial-router regime (`usesDoubleTab = 0`, `t_step = 0`).
Does not exercise the double-tabulation router regime or a canonical `ValidRegime` layout. -/
private example :
    ∃ s : Memory.State,
      StepCoordUpLoopPre 16 (⟨sampleCoordEnv, 2, ⟨0, 0, 0⟩⟩, 1) s ∧
      StepCoordDownLoopPre 16 (⟨sampleCoordEnv, 1, ⟨0, 0, 0⟩⟩, 1) s := by
  obtain ⟨s, hfr, hwf, htab, hacc, hread⟩ := exists_sample_coord_state
  have hpw : packedWords (2 ^ (2 * 1)) (2 * 1) 16 = 3 := by decide
  have hkeep : ∀ {t : Memory.State}, Memory.Modifies (triScratchSet 16 sampleCoordTp) s t →
      ClmulTabRep 100 1 16 t.mem := fun hmod =>
    htab.congr (by decide) fun a _ ha2 => hmod.2 a (by omega) fun haS => by
      have hlo : 150 ≤ a := (Set.mem_Ico.mp haS).1
      omega
  have hbe : BuildEdgeStepCoordPre 16 (sampleCoordEnv, 1) s :=
    ⟨hacc 1 (by decide), hacc 2 le_rfl, by decide,
      fun _ => ⟨Nat.two_pow_pos 16, Nat.two_pow_pos 16⟩⟩
  have hbe_res : (Memory.spec 0).clientResult s (buildEdgeStepCoordGenProg (sampleCoordEnv, 1)) =
      ⟨1, 1, 0, 0, 0, 0, 0, sampleCoordRp, sampleCoordTp⟩ := by
    rw [(clientResult_width 16 _ s).symm.trans (buildEdgeStepCoord_framedTriple hbe).post.1,
      clientResult_buildStepCoordGenProg, hread 1 (by decide), hread 2 le_rfl]
    rfl
  have hid0 : EvalTrinomialPre 16 (sampleCoordTp, 0) s :=
    ⟨1152, 0, sample_tp_valid hfr, htab, by decide, by decide, by decide⟩
  obtain ⟨_, _, hmod_i, hres_i, hfr_i, hwf_i⟩ := framedTriple_iff_realization.mp
    (idCompressorGenProg_framedTriple (xL := 0) (z := (0 : Fin 1)) (sample_tp_valid hfr) hwf htab
      (by decide) (by decide) (by decide))
  let s₁ := (Memory.spec 0).clientState s (idCompressorGenProg (sampleCoordTp, (0, 0)))
  let pL := ((Memory.spec 0).clientResult s (idCompressorGenProg (sampleCoordTp, (0, 0)))).1
  have hfr_i' : s₁.frontier = 200 := hfr_i.trans hfr
  have htab_i : ClmulTabRep 100 1 16 s₁.mem := hkeep hmod_i
  have hpL_lt : pL < 2 := by
    rw [Fin.val_zero] at hres_i
    dsimp only [pL]
    rw [hres_i, Nat.zero_xor]
    dsimp only
    exact Fin.isLt _
  obtain ⟨hr2_lt, _, _⟩ := sample_router_step hfr_i' hwf_i htab_i ⟨pL, hpL_lt⟩
  dsimp only at hr2_lt
  obtain ⟨hr_lt, hfr_r, hmod_r⟩ := sample_router_step hfr hwf htab (0 : Fin 2)
  refine ⟨s, ⟨⟨by decide, hbe, ?_⟩, trivial⟩, ⟨⟨hbe, ?_⟩, trivial⟩⟩
  · dsimp only
    rw [show 2 - 1 = 1 from rfl, hbe_res]
    refine ⟨by decide, by decide, hid0, fun primL hprimL => ?_⟩
    subst hprimL
    refine ⟨⟨1152, 0, sample_tp_valid hfr_i', htab_i, hpL_lt.trans (by decide),
      hpL_lt.trans (by decide), by decide⟩, ?_⟩
    change (0 ^^^ (Memory.spec 0).clientResult s₁ (routerRoundGenProg (sampleCoordRp, pL))) +
      (pL <<< 1) < 2 ^ 16
    rw [Nat.zero_xor, Nat.shiftLeft_eq, pow_one]
    omega
  · dsimp only
    rw [hbe_res]
    refine ⟨by decide, by decide, hid0, fun u_next hu => ?_⟩
    refine ⟨?_, 1152, 0, sample_tp_valid hfr_r, hkeep hmod_r,
      by decide, by decide, by decide⟩
    rw [hu]
    change 0 + (0 ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (sampleCoordRp, 0))) <
      2 ^ 16
    rw [Nat.zero_add, Nat.zero_xor]
    exact hr_lt.trans (by decide)

/-- Canonical `ValidRegime` witness at the weak boundary `U = 2 ^ (2 * L)` with `4 ≤ depth`: given
a well-formed memory state `s₀` holding `LevelDescTableRep`, constructs `ClmulTabRep` inline via
`initClmulTabGenProg_framedTriple` (preserving `LevelDescTableRep`), forms `SeedsAndDescReady` with
`seeds` extracted from memory, and instantiates all five canonical `*_seeds_spec` theorems
(including `2`-step loops `1 → 3` and `3 → 1`, and `coordToPrimAt_seeds_spec` at `ℓ₀ = 1` and
`ℓ₀ = 2`) plus `SeedsAndDescReady.of_modifies`. Conditional only on `s₀` satisfying
`LevelDescTableRep` (no `TreeMemRep` or `V ≤ 2 ^ w` assumption). -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      4 ≤ P.depth ∧
      ∀ s₀ : Memory.State,
        0 + totalSpaceWords h w ≤ s₀.frontier → Memory.WellFormed w s₀ →
        LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
          tl.dfs.descFieldBits w P.cap s₀.mem →
        ∃ (s : Memory.State) (seeds : P.SeedAssignment) (x : Fin P.paddedUniv),
          SeedsAndDescReady h w 0 seeds s.mem ∧
          (∀ (h1 : 1 ≤ P.depth) (h2 : 2 ≤ P.depth) (h3 : 3 ≤ P.depth),
            let c1 := seeds.levelCoordEquiv 1 le_rfl h1 x
            let c2 := seeds.levelCoordEquiv 2 (by decide) h2 x
            let c3 := seeds.levelCoordEquiv 3 (by decide) h3 x
            let a1 : EdgeStepArg := ⟨descEnvOf tl, 1, ⟨c1.node.val, c1.id.val, c1.quot.val⟩⟩
            let a2 : EdgeStepArg := ⟨descEnvOf tl, 2, ⟨c2.node.val, c2.id.val, c2.quot.val⟩⟩
            let a3 : EdgeStepArg := ⟨descEnvOf tl, 3, ⟨c3.node.val, c3.id.val, c3.quot.val⟩⟩
            StepGlobalCoordFwdPre w a1 s ∧ StepGlobalCoordInvPre w ⟨descEnvOf tl, 1, a2.coord⟩ s ∧
            StepCoordDownLoopPre w (a1, 2) s ∧ StepCoordUpLoopPre w (a3, 2) s ∧
            CoordToPrimAtPre w a1 s ∧ CoordToPrimAtPre w a2 s ∧
            SeedsAndDescReady h w 0 seeds
              ((Memory.spec w).clientState s (stepGlobalCoordFwdGenProg a1)).mem) := by
  obtain ⟨L, h, hL1, hd4⟩ := exists_validRegime_four_le_depth
  refine ⟨L, h, hd4, fun s₀ hfr₀ hwf₀ hdesc₀ => ?_⟩
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  change 0 + totalSpaceWords h w ≤ s₀.frontier at hfr₀
  have hcl_eq : tl.dfs.sc.clmulBase = 0 + scratchWords P w := rfl
  have hsb_eq : tl.mm.streamBase = tl.dfs.sc.clmulBase + clmulWords P w := rfl
  have htot : totalSpaceWords h w = scratchWords P w + clmulWords P w +
      packedWords (layoutTotalBits h) 1 w := rfl
  have hcl_fr : tl.dfs.sc.clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits P.cap)) (2 * clmulChunkBits P.cap) w ≤ s₀.frontier := by
    change tl.dfs.sc.clmulBase + clmulWords P w ≤ s₀.frontier
    omega
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) (s₀ := s₀) hwf₀ hcl_fr
  obtain ⟨hfr₁, hwf₁, hcl₁⟩ := hinit.post
  have hw_pos : 0 < w := Nat.mul_pos Nat.two_pos hL1
  let s := (Memory.spec w).clientState s₀ (initClmulTabGenProg (clmulChunkBits P.cap,
    clmulLayout tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w))
  have hdesc₁ : LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
      tl.dfs.descFieldBits w P.cap s.mem :=
    hdesc₀.congr fun _ _ hhi => readBitsAt_congr_of_add_le hw_pos
      (hhi.trans (canonical_descBase_le h)) fun a ha1 _ =>
        hinit.mem_eq_of_frontier_eq hfr₁ a fun haS => by
          have ha1' : tl.mm.streamBase ≤ a := ha1
          have hlt : a < tl.dfs.sc.clmulBase + clmulWords P w := (Set.mem_Ico.mp haS).2
          omega
  let seeds := extractAllSeeds P 0 tl.mm.streamBase P.cap w s.mem
  have hsd : SeedsAndDescReady h w 0 seeds s.mem := ⟨hcl₁, hdesc₁, rfl⟩
  have hfr : 0 + totalSpaceWords h w ≤ s.frontier := hfr₀.trans_eq hfr₁.symm
  let x : Fin P.paddedUniv :=
    ⟨0, Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) P.quotOne_pos⟩
  refine ⟨s, seeds, x, hsd, fun h1 h2 h3 => ?_⟩
  intro c1 c2 _ a1 _ _
  obtain ⟨hf_pre, hf_ft⟩ := stepGlobalCoordFwd_seeds_spec le_rfl hfr hwf₁ hsd le_rfl h2 c1
  have hmem : ∀ a, tl.mm.streamBase ≤ a →
      ((Memory.spec w).clientState s (stepGlobalCoordFwdGenProg a1)).mem a = s.mem a :=
    fun a ha => hf_ft.mem_eq_of_frontier_eq hf_ft.post.frontier_eq a fun haS => by
      have h1' : a < 0 + scratchWords P w := (Set.mem_Ico.mp haS).2
      omega
  have hsd' : SeedsAndDescReady h w 0 seeds
      ((Memory.spec w).clientState s (stepGlobalCoordFwdGenProg a1)).mem :=
    hsd.of_modifies le_rfl hfr hf_ft.modifies
      (Set.disjoint_left.mpr fun a ha1 ha2 => by
        have h1' : a < 0 + scratchWords P w := (Set.mem_Ico.mp ha1).2
        have h2' : tl.dfs.sc.clmulBase ≤ a := (Set.mem_Ico.mp ha2).1
        omega)
      (fun _ _ _ => readBitSlice_congr (hmem _ (Nat.le_add_right _ _))
        (hmem _ ((Nat.le_add_right _ _).trans (Nat.le_succ _))))
  exact ⟨hf_pre,
    (stepGlobalCoordInv_seeds_spec le_rfl hfr hwf₁ hsd le_rfl h2 c2).1,
    (stepCoordDownLoop_seeds_spec le_rfl hfr hwf₁ hsd le_rfl (by decide : 1 ≤ 3) h3 x).1,
    (stepCoordUpLoop_seeds_spec le_rfl hfr hwf₁ hsd le_rfl (by decide : 1 ≤ 3) h3 x).1,
    (coordToPrimAt_seeds_spec le_rfl hfr hwf₁ hsd le_rfl h1 x).1,
    (coordToPrimAt_seeds_spec le_rfl hfr hwf₁ hsd (by decide) h2 x).1, hsd'⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest

end
