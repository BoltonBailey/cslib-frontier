/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Query
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Insert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps.Frame
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Normal-Path Fresh Insertion Program (`UpdateOps.Insert`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.3). Composes `Ops.RouteZero`, `RootStorage.Insert`, `Ops.StepCoord`,
`Ops.NodeEnv`, `InnerStorageWait`, and `UpdateOps.Frame` into the deterministic Word-RAM program
`insertNormalGenProg` refining `TreeSchedule.TreeState.normalInsertFresh`:

1. **Arguments, cost bound, and program (`InsertNormalArgs`, `insertNormalCost`,
   `insertNormalGenProg`, `InsertNormalPre`)**: routes a fresh internal key `(tag, idx)` (real key
   `idx < U` for `tag = 0`, or sentinel key `U + idx` with `idx < n` for `tag = 1`) to its level-1
   coordinate, inserts `(id_1, quot_1, val)` into the level-1 root storage forest, and runs a
   bounded `depth - 1` loop pushing `(id_ℓ, id_{ℓ - 1})` onto the waiting list of each visited node
   across levels `2` through `depth` (`0` `rand` calls).
2. **Realizability and canonical specification (`realizes_insertNormalGen`, `InsertNormalPost`,
   `insertNormal_spec`)**: certifies uniform parameter-free `Realizes .exact` (`work = 0`) and a
   `Memory.FramedTriple` under strict `Fits w U` (required by top-level routing) and weak
   `V ≤ 2 ^ w`, confining writes to the trinomial scratch buffer and the canonical bitstream
   (leaving the `clmul` lookup table outside the frame), with worst-case cost
   `insertNormalCost P (2362 * P.tableCap 1 + 46 * P.rootSlabSize + 2440)` and amortized cost
   `insertNormalCost P 5100` against `rootForestPot`.

## Main definitions

* `UpdateOps.InsertNormalArgs`, `UpdateOps.encInsertNormalArgs`: `63`-word argument record
  `(env, tag, idx, val)` and its faithful register encoding.
* `UpdateOps.insertNormalCost`: memory-cost bound for `insertNormalGenProg`, parameterized by the
  level-1 root-insertion cost (`5100` amortized or
  `2362 * P.tableCap 1 + 46 * P.rootSlabSize + 2440` worst-case).
* `UpdateOps.insertNormalGenProg`, `UpdateOps.InsertNormalPre`, `UpdateOps.InsertNormalPost`:
  normal-path fresh insertion program, its safety domain, and its canonical postcondition bundling
  frontier equality, word well-formedness, `TreeMemRep`, and the amortized cost bound.

## Main results

* `UpdateOps.realizes_insertNormalGen`: uniform parameter-free `Realizes .exact` (`work = 0`)
  certificate for `insertNormalGenProg`.
* `UpdateOps.insertNormal_spec`: canonical `InsertNormalPre` and `Memory.FramedTriple`
  specification refining `TreeSchedule.TreeState.normalInsertFresh`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

/-! ## Section 1: Arguments, Cost Bound, Program, and Realizability -/

/-- `63`-word argument bundle `(env, tag, idx, val)` for `insertNormalGenProg`. -/
structure InsertNormalArgs where
  /-- External dictionary environment (`60` words). -/
  env : QueryEnv
  /-- Key-kind tag (`0` for a real key `idx < U`, `1` for a sentinel key `U + idx`). -/
  tag : ℕ
  /-- Key index within the real universe (`< U`) or sentinel range (`< n`). -/
  idx : ℕ
  /-- Value to associate with the inserted key (`< V`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `63`-word register encoding of `InsertNormalArgs`. -/
word_enc_structure encInsertNormalArgs : InsertNormalArgs where
  env : encQueryEnv, tag : wordWords, idx : wordWords, val : wordWords

instance : WordEncoding InsertNormalArgs := ⟨63, encInsertNormalArgs⟩

/-- Memory-cost bound for `insertNormalGenProg` parameterized by the level-1 root-insertion cost
`rootCost` (`5100` for the amortized bound, or `2362 * P.tableCap 1 + 46 * P.rootSlabSize + 2440`
for the worst-case bound). -/
@[expose] def insertNormalCost (P : TreeSchedule) (rootCost : ℕ) : ℕ :=
  96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap) +
    (rootCost + ∑ k ∈ Finset.range (P.depth - 1),
      (96 + (routerRoundCostBound P (k + 1) P.cap +
        idCompressorCostBound P (k + 2) P.cap) + 162))

private abbrev waitParamsOfSub (ns : NodeSubEnv) : WaitEnvParams :=
  ⟨ns.ls.mm.streamBase, ns.ls.mm.w, ns.ip.descBaseOff, ns.ip.descFieldBits, ns.ls.depth⟩

private structure InsertWaitState where
  level : ℕ
  coord : LevelCoordWord
  deriving DecidableEq

private word_enc_structure encInsertWaitState : InsertWaitState where
  level : wordWords, coord : encLevelCoordWord

private instance : WordEncoding InsertWaitState := ⟨4, encInsertWaitState⟩

private def insertWaitStepGenProg :
    SubQueryEnv × InsertWaitState → Memory.Prog InsertWaitState
  | (env, st) => do
    let cNext ← stepGlobalCoordFwdGenProg ⟨env.descEnv, st.level, st.coord⟩
    let we ← buildNodeWaitEnvGenProg ((waitParamsOfSub env.ns, st.level + 1), cNext.node)
    waitPushGenProg (we, (cNext.id, st.coord.id))
    pure ⟨st.level + 1, cNext⟩

private structure InsertWaitStepPre (w : ℕ) (p : SubQueryEnv × InsertWaitState)
    (s : Memory.State) : Prop where
  step_pre : StepGlobalCoordFwdPre w ⟨p.1.descEnv, p.2.level, p.2.coord⟩ s
  wait_env_pre :
    let ps := stepGlobalCoordFwdGenProg ⟨p.1.descEnv, p.2.level, p.2.coord⟩
    let cNext := (Memory.spec 0).clientResult s ps
    let s₁ := (Memory.spec 0).clientState s ps
    BuildNodeWaitEnvPre w ((waitParamsOfSub p.1.ns, p.2.level + 1), cNext.node) s₁
  wait_push_pre :
    let ps := stepGlobalCoordFwdGenProg ⟨p.1.descEnv, p.2.level, p.2.coord⟩
    let cNext := (Memory.spec 0).clientResult s ps
    let s₁ := (Memory.spec 0).clientState s ps
    let we := (Memory.spec 0).clientResult s₁
      (buildNodeWaitEnvGenProg ((waitParamsOfSub p.1.ns, p.2.level + 1), cNext.node))
    WaitPushPre w (we, (cNext.id, p.2.coord.id)) s₁

private theorem realizes_insertWaitStepGen :
    Realizes .exact insertWaitStepGenProg
      (WordEncoding.encode (α := SubQueryEnv × InsertWaitState))
      (WordEncoding.encode (α := InsertWaitState))
      InsertWaitStepPre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordFwdGen, realizes_buildNodeWaitEnvGen, realizes_waitPushGen]
  all_goals
    rcases d with ⟨env, st⟩
    have ⟨⟨⟨_, _, hfb_pos, _, _, hfit_off, _⟩, _, _⟩, _⟩ := h.step_pre
    have hfit_m1 : Fits w (st.level + 1) :=
      ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0 < 24) hfb_pos)).trans
        (Nat.le_add_left _ _)).trans_lt hfit_off
    try rw [(buildNodeWaitEnv_state_and_cost _ _ _ _).1]
    first
    | exact h.step_pre
    | exact h.wait_env_pre
    | exact h.wait_push_pre
    | exact hfit_m1

private def insertWaitLoopGenProg :
    (SubQueryEnv × InsertWaitState) × ℕ → Memory.Prog InsertWaitState :=
  fun ((env, st₀), fuel) => iterate insertWaitStepGenProg env fuel st₀

private theorem realizes_insertWaitLoopGen :
    Realizes .exact insertWaitLoopGenProg
      (WordEncoding.encode (α := (SubQueryEnv × InsertWaitState) × ℕ))
      (WordEncoding.encode (α := InsertWaitState))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe insertWaitStepGenProg InsertWaitStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := SubQueryEnv))
    (WordEncoding.encode (α := InsertWaitState)) realizes_insertWaitStepGen
    fun ⟨env, st⟩ s => by
      let ps := stepGlobalCoordFwdGenProg ⟨env.descEnv, st.level, st.coord⟩
      have ⟨_, hmc, _⟩ := buildNodeWaitEnv_state_and_cost (waitParamsOfSub env.ns)
        (st.level + 1) ((Memory.spec 0).clientResult s ps).node
        ((Memory.spec 0).clientState s ps)
      dsimp only [insertWaitStepGenProg, ps] at hmc ⊢
      prog_cost [hmc]

/-- Normal-path fresh insertion ([LiLiangYuZhou2024, Section 5.3]): routes
`(a.tag, a.idx)` to its level-1 coordinate, inserts `(id_1, quot_1, a.val)` into the level-1 root
storage forest, and pushes `(id_ℓ, id_{ℓ - 1})` onto the waiting list of every visited node across
levels `2` through `depth` (`0` `rand` calls). -/
def insertNormalGenProg (a : InsertNormalArgs) : Memory.Prog Unit := do
  let c1 ← routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (a.tag, a.idx))
  rootInsertGenProg (a.env.coordOne.fe, ⟨c1.node, c1.id, c1.quot, a.val⟩)
  let _ ← insertWaitLoopGenProg
    ((a.env.coordOne.sub, ⟨1, c1⟩), a.env.coordOne.sub.ns.ls.depth - 1)
  pure ()

private structure InsertNormalPreBody (w : ℕ) (a : InsertNormalArgs)
    (s : Memory.State) : Prop where
  depth_pos : 1 ≤ a.env.coordOne.sub.ns.ls.depth
  route_pre : RouteKeyToCoordOnePre w (a.env.routeZeroEnv, (a.tag, a.idx)) s
  root_pre :
    let pr := routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (a.tag, a.idx))
    let c1 := (Memory.spec 0).clientResult s pr
    let s₁ := (Memory.spec 0).clientState s pr
    RootInsertPre w (a.env.coordOne.fe, ⟨c1.node, c1.id, c1.quot, a.val⟩) s₁
  loop_safe :
    let pr := routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (a.tag, a.idx))
    let c1 := (Memory.spec 0).clientResult s pr
    let s₁ := (Memory.spec 0).clientState s pr
    let s₂ := (Memory.spec 0).clientState s₁
      (rootInsertGenProg (a.env.coordOne.fe, ⟨c1.node, c1.id, c1.quot, a.val⟩))
    iterationSafe insertWaitStepGenProg InsertWaitStepPre w a.env.coordOne.sub
      (a.env.coordOne.sub.ns.ls.depth - 1) ⟨1, c1⟩ s₂

/-- Safety domain for `insertNormalGenProg`: positive depth, top-level `0 → 1` routing,
post-routing level-1 root insertion, and iteration safety for the `depth - 1` waiting-list push
steps. -/
def InsertNormalPre (w : ℕ) (a : InsertNormalArgs) (s : Memory.State) : Prop :=
  InsertNormalPreBody w a s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`insertNormalGenProg`. -/
theorem realizes_insertNormalGen :
    Realizes .exact insertNormalGenProg WordEncoding.encode WordEncoding.encode
      InsertNormalPre (fun _ _ => 0) := by
  realize [realizes_routeKeyToCoordOneGen, realizes_rootInsertGen, realizes_insertWaitLoopGen]
  all_goals
    obtain ⟨hd1, hr, hri, hl⟩ := h
    have ⟨_, ⟨_, _, hw1, _⟩, _⟩ := hr
    first
    | exact hr
    | exact hri
    | exact hl
    | exact hd1
    | exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw1)

/-! ## Section 2: Partial-Insertion State and Canonical Specification -/

private def partialInsertState {P : TreeSchedule} (st st' : P.TreeState)
    (k : ℕ) : P.TreeState :=
  if k ≤ 1 then { st with roots := st'.roots }
  else if P.depth ≤ k then st'
  else
    { st with
      roots := st'.roots
      inner := fun ℓ h2 hlt u => if ℓ ≤ k then st'.inner ℓ h2 hlt u else st.inner ℓ h2 hlt u }

private theorem partialInsertState_nodeWait {P : TreeSchedule} (st st' : P.TreeState)
    (k : ℕ) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    (partialInsertState st st' k).nodeWait ℓ h2 hℓ u =
      if ℓ ≤ k then st'.nodeWait ℓ h2 hℓ u else st.nodeWait ℓ h2 hℓ u := by
  rcases Nat.lt_or_eq_of_le hℓ with hlt | rfl
  · simp only [nodeWait_inner _ h2 hlt, partialInsertState]
    by_cases hk1 : k ≤ 1
    · rw [ite_eq_left hk1, ite_eq_right (by omega)]
    · by_cases hdk : P.depth ≤ k
      · rw [ite_eq_right hk1, ite_eq_left hdk, ite_eq_left (by omega)]
      · rw [ite_eq_right hk1, ite_eq_right hdk]
        dsimp only
        split_ifs <;> rfl
  · simp only [nodeWait_depth, partialInsertState]
    split_ifs <;> first | rfl | omega

private structure PartialInsertProps {P : TreeSchedule} (st st' : P.TreeState)
    (x : Fin P.paddedUniv) (k : ℕ) : Prop where
  seeds : (partialInsertState st st' k).seeds = st.seeds
  sent : (partialInsertState st st' k).sentCount = st.sentCount
  roots : (partialInsertState st st' k).roots = st'.roots
  tbl : ∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) u,
    ((partialInsertState st st' k).inner j h2 hlt u).table = (st.inner j h2 hlt u).table
  leaf : ∀ u,
    ((partialInsertState st st' k).leaves u).toFixedEncoded = (st.leaves u).toFixedEncoded
  wait_ne : ∀ j (h2 : 2 ≤ j) (hj : j ≤ P.depth) u, u ≠ st.seeds.nodeAt j hj x →
    (partialInsertState st st' k).nodeWait j h2 hj u = st.nodeWait j h2 hj u

private theorem partialInsertState_props {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d))) (k : ℕ) :
    PartialInsertProps st (st.normalInsertFresh hwf x v hx_fresh hgood') x k := by
  let st' := st.normalInsertFresh hwf x v hx_fresh hgood'
  let pk := partialInsertState st st' k
  have hsd : st'.seeds = st.seeds := st.seeds_normalInsertFresh hwf x v hx_fresh hgood'
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hrs (u : Fin (P.numNodes 1)) : (st'.roots u).seed = (st.roots u).seed := by
    rw [← st'.seeds_one h1d u, ← st.seeds_one h1d u, hsd]
  obtain ⟨hs, hsc, hr, ht, hl⟩ :
      pk.seeds = st.seeds ∧ pk.sentCount = st.sentCount ∧ pk.roots = st'.roots ∧
        (∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) u,
          (pk.inner j h2 hlt u).table = (st.inner j h2 hlt u).table) ∧
        (∀ u, (pk.leaves u).toFixedEncoded = (st.leaves u).toFixedEncoded) := by
    dsimp only [pk, partialInsertState]
    split_ifs
    · exact ⟨seeds_congr rfl hrs (fun _ _ _ _ => rfl) (fun _ => rfl), rfl, rfl,
        fun _ _ _ _ => rfl, fun _ => rfl⟩
    · exact ⟨hsd, st.sentCount_normalInsertFresh hwf x v hx_fresh hgood', rfl,
        fun _ h2 hlt u => st.inner_table_normalInsertFresh hwf x v hx_fresh hgood' h2 hlt u,
        st.leaves_toFixedEncoded_normalInsertFresh hwf x v hx_fresh hgood'⟩
    · refine ⟨seeds_congr rfl hrs (fun ℓ h2 hlt u => ?_) (fun _ => rfl), rfl, rfl,
        fun j h2 hlt u => ?_, fun _ => rfl⟩
      · change (if ℓ ≤ k then st'.inner ℓ h2 hlt u else st.inner ℓ h2 hlt u).seed = _
        split_ifs
        · rw [← st'.seeds_inner h2 hlt hlt.le u, ← st.seeds_inner h2 hlt hlt.le u, hsd]
        · rfl
      · change (if j ≤ k then st'.inner j h2 hlt u else st.inner j h2 hlt u).table = _
        split_ifs
        · exact st.inner_table_normalInsertFresh hwf x v hx_fresh hgood' h2 hlt u
        · rfl
  refine ⟨hs, hsc, hr, ht, hl, fun j h2 hj u hu => ?_⟩
  rw [partialInsertState_nodeWait]
  split_ifs
  · exact st.nodeWait_normalInsertFresh_of_ne hwf x v hx_fresh hgood' h2 hj hu
  · rfl

private theorem clmul_of_stream_modifies {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s t : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (hmod : Memory.Modifies
      (Set.Ico (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      s t) :
    ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w t.mem :=
  let hrdy := canonical_seedEvalReady_forest h hU hfr hcl
  hcl.congr (Nat.zero_lt_of_lt hrdy.h2bTri_lt) fun a _ ha2 =>
    hmod.2 a (ha2.trans_le hrdy.hfr_cl) fun hs => Nat.not_le.mpr ha2 hs.1

private def waitStepCost (P : TreeSchedule) (k : ℕ) : ℕ :=
  96 + (routerRoundCostBound P (k + 1) P.cap + idCompressorCostBound P (k + 2) P.cap) + 162

private noncomputable def waitStateAt {P : TreeSchedule} (st : P.TreeState)
    (x : Fin P.paddedUniv) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) : InsertWaitState :=
  let c := st.seeds.levelCoordEquiv ℓ h1 hℓ x
  ⟨ℓ, ⟨c.node.val, c.id.val, c.quot.val⟩⟩

private theorem waitStateAt_eq_nodeAt {P : TreeSchedule} {st : P.TreeState}
    {x : Fin P.paddedUniv} {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    (⟨ℓ, ⟨(st.seeds.nodeAt ℓ hℓ x).val, (st.seeds.idAt ℓ h1 hℓ x).val,
      (st.seeds.quotAt ℓ h1 hℓ x).val⟩⟩ : InsertWaitState) = waitStateAt st x ℓ h1 hℓ :=
  congrArg (fun u : Fin (P.numNodes ℓ) =>
      (⟨ℓ, ⟨u.val, (st.seeds.idAt ℓ h1 hℓ x).val,
        (st.seeds.quotAt ℓ h1 hℓ x).val⟩⟩ : InsertWaitState))
    (st.seeds.levelCoordEquiv_node h1 hℓ x).symm

private structure InsertWaitInv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st st' : (canonicalSchedule h).TreeState)
    (x : Fin (canonicalSchedule h).paddedUniv) (s₂ : Memory.State)
    (k : ℕ) (a : InsertWaitState) (t : Memory.State) : Prop where
  le_depth : k + 1 ≤ (canonicalSchedule h).depth
  post :
    CanonicalCoordPost h w base padCard scheme (partialInsertState st st' (k + 1)) s₂
      (waitStateAt st x (k + 1) (Nat.succ_pos k) le_depth) a t

private theorem insertWaitStep_spec
    {U V n R p_min q_min p_max q_max w base padCard k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s₂ sm : Memory.State}
    {a : InsertWaitState}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr2 : base + totalSpaceWords h w ≤ s₂.frontier)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (x : Fin (canonicalSchedule h).paddedUniv) (v : Fin (canonicalSchedule h).valBound)
    (hx_fresh : x ∉ (canonicalSchedule h).paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x ((canonicalSchedule h).paddedDom d)))
    (hk_lt : k + 1 < (canonicalSchedule h).depth)
    (hinv : InsertWaitInv h w base padCard scheme st
      (st.normalInsertFresh hwfp x v hx_fresh hgood') x s₂ k a sm) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let st' := st.normalInsertFresh hwfp x v hx_fresh hgood'
    InsertWaitStepPre w (subQueryEnvOf tl, a) sm ∧
    Memory.FramedTriple w sm (insertWaitStepGenProg (subQueryEnvOf tl, a))
      (waitStepCost P k)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      (InsertWaitInv h w base padCard scheme st st' x s₂ (k + 1)) := by
  intro P tl st'
  obtain ⟨_, ⟨rfl, hft, hwf, hrep, hpt⟩⟩ := hinv
  have h2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
  let cm := st.seeds.levelCoordEquiv (k + 1) (Nat.succ_pos k) hk_lt.le x
  let cn := st.seeds.levelCoordEquiv (k + 2) (Nat.succ_pos _) hk_lt x
  let un := st.seeds.nodeAt (k + 2) hk_lt x
  have pm := partialInsertState_props hwfp x v hx_fresh hgood' (k + 1)
  have pn := partialInsertState_props hwfp x v hx_fresh hgood' (k + 2)
  have hcn := (congrArg (fun g : P.SeedAssignment => g.stepCoordEquiv (Nat.succ_pos k) hk_lt cm)
    pm.seeds).trans ((DFunLike.congr_fun
      (st.seeds.levelCoordEquiv_succ (Nat.succ_pos k) hk_lt) x).trans (Equiv.trans_apply ..)).symm
  obtain ⟨hsp, hsft⟩ := stepGlobalCoordFwd_spec hU (hft ▸ hfr2) hwf hrep (Nat.succ_pos k) hk_lt cm
  obtain ⟨_, _, _, hsr, hfr1, hw1, hr1, hp1⟩ := framedTriple_iff_realization.mp hsft
  rw [hcn, st.seeds.levelCoordEquiv_node (Nat.succ_pos (k + 1)) hk_lt x] at hsr
  have hfra := hfr2.trans_eq (hfr1.trans hft).symm
  have hrdy := canonical_seedEvalReady h hU hV hfra hr1.clmulRep
  obtain ⟨hbp, hbs, hbv, hbm, hbr, hbb⟩ := buildNodeWaitEnv_canonical_spec hU hfra hr1 h2 hk_lt un
  have hbd := (hbb.trans_le (Nat.le_add_right _ _)).trans
    ((canonical_workTmpHdr_bounds h).1.trans (canonical_workTmpHdr_bounds h).2)
  have hwr := hr1.waitRep (k + 2) h2 hk_lt un
  rw [partialInsertState_nodeWait, ite_eq_right (Nat.not_succ_le_self (k + 1))] at hwr
  have hwc := st.normalInsertFresh_wait_cap hwfp x hx_fresh hgood' (k + 2) h2 hk_lt
  have hwn := st.normalInsertFresh_wait_notMem hwfp x hx_fresh hgood' (k + 2) h2 hk_lt
  have hwt := (waitPush_framedTriple rfl hw1 hwr hbd hrdy.hfr_st cn.id cm.id hwc hwn).wellFormed hw1
  obtain ⟨_, _, hmod, ⟨hfw, hwr', hfrm⟩, hw2⟩ := framedTriple_iff_realization.mp hwt
  obtain ⟨hr2, hp2⟩ := treeMemRep_of_wait_write hU hr1
    (clmul_of_stream_modifies hU hfra hr1.clmulRep hmod) h2 hk_lt un
    (pn.seeds.trans pm.seeds.symm) (pn.sent.trans pm.sent.symm) (pn.roots.trans pm.roots.symm)
    (fun j a b u => (pn.tbl j a b u).trans (pm.tbl j a b u).symm)
    (fun u => (pn.leaf u).trans (pm.leaf u).symm)
    (by rwa [partialInsertState_nodeWait, ite_eq_left le_rfl,
      st.nodeWait_normalInsertFresh_self_push hwfp x v hx_fresh hgood' h2 hk_lt])
    (fun j a b u hne => by
      rcases eq_or_ne j (k + 2) with rfl | _
      · exact (pn.wait_ne _ a b u (hne rfl)).trans (pm.wait_ne _ a b u (hne rfl)).symm
      · simp only [partialInsertState_nodeWait, show j ≤ k + 2 ↔ j ≤ k + 1 by omega]) hfrm
  refine ⟨?_, hsft.seq Set.subset_union_left ?_⟩
  · refine ⟨hsp, ?_, ?_⟩ <;> dsimp only [waitStateAt] <;>
      rw [show (subQueryEnvOf tl).descEnv = descEnvOf (canonicalTreeLayout h w base) from rfl, hsr]
    · exact hbp
    · rw [show waitParamsOfSub (subQueryEnvOf tl).ns = waitParamsOf tl from rfl, hbr]
      exact ⟨_, _, rfl, cn.id.isLt, cm.id.isLt, hwc, hwr, hbd, hrdy.hfit_tb, hrdy.hfr_st⟩
  · rw [hsr]
    refine (FramedTriple.of_readOnly hbv hbs hbr hbm.le).call_eq (c₂ := 18) (Set.empty_subset _) ?_
    refine hwt.seq (c₂ := 0) Set.subset_union_right ?_
    exact FramedTriple.pure ⟨hk_lt, ⟨waitStateAt_eq_nodeAt (Nat.succ_pos (k + 1)) hk_lt,
      (hfw.trans hfr1).trans hft, hw2, hr2, (hp2.trans hp1).trans hpt⟩⟩

/-- Postcondition of `insertNormal_spec`: frontier equality, word well-formedness, canonical
`TreeMemRep` for the post-insertion state `st'`, and the amortized memory-cost bound against
`rootForestPot`. -/
structure InsertNormalPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st' : (canonicalSchedule h).TreeState) (arg : InsertNormalArgs)
    (s t : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Canonical tree memory representation holds for the post-insertion state `st'`. -/
  rep : TreeMemRep h w base scheme st' padCard t.mem
  /-- Amortized memory cost against the level-1 root-forest potential `rootForestPot`. -/
  amort_cost :
    memoryCost (insertNormalGenProg arg) s +
        rootForestPot (canonicalTreeLayout h w base).fe t.mem ≤
      rootForestPot (canonicalTreeLayout h w base).fe s.mem +
        insertNormalCost (canonicalSchedule h) 5100

/-- Canonical `InsertNormalPre` and `Memory.FramedTriple` specification for `insertNormalGenProg`
([LiLiangYuZhou2024, Section 5.3]): inserts a fresh internal key `x` (`tag = 0` for
real key `idx < U`, or `tag = 1` for sentinel key `U + idx` with `idx < n`) with value `v`,
refining `st.normalInsertFresh hwfp x v hfresh hgood'` under strict `Fits w U` and weak
`V ≤ 2 ^ w`, modifying only the trinomial scratch buffer and the canonical bitstream (excluding the
`clmul` lookup table), with worst-case cost
`insertNormalCost P (2362 * P.tableCap 1 + 46 * P.rootSlabSize + 2440)` and amortized cost
`insertNormalCost P 5100` against `rootForestPot`. -/
theorem insertNormal_spec
    {U V n R p_min q_min p_max q_max w base padCard tag idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hfitU : Fits w U) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hx_key : (tag = 0 ∧ idx < U ∧ x.val = idx) ∨ (tag = 1 ∧ idx < n ∧ x.val = U + idx))
    (v : Fin (canonicalSchedule h).valBound)
    (hfresh : x ∉ (canonicalSchedule h).paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x ((canonicalSchedule h).paddedDom d))) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let st' := st.normalInsertFresh hwfp x v hfresh hgood'
    let arg : InsertNormalArgs := ⟨queryEnvOf tl, tag, idx, v.val⟩
    InsertNormalPre w arg s ∧
    Memory.FramedTriple w s (insertNormalGenProg arg)
      (insertNormalCost P (2362 * P.tableCap 1 + 46 * P.rootSlabSize + 2440))
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t => InsertNormalPost h w base padCard scheme st' arg s t := by
  intro P tl st' arg
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let u₁ := st.seeds.nodeAt 1 h1d x
  let id₁ := st.seeds.idAt 1 le_rfl h1d x
  let q₁ := st.seeds.quotAt 1 le_rfl h1d x
  let pr := routeKeyToCoordOneGenProg (routeZeroEnvOf tl, (tag, idx))
  let pi := rootInsertGenProg (tl.fe, ⟨u₁.val, id₁.val, q₁.val, v.val⟩)
  let s₁ := (Memory.spec 0).clientState s pr
  let s₂ := (Memory.spec 0).clientState s₁ pi
  obtain ⟨hrp, hrft⟩ := routeKeyToCoordOne_spec hfitU hfr hwf hrep x hx_key
  obtain ⟨_, hrmc, _, hrr, hrfr, hrwf, hr1, hrpot⟩ := framedTriple_iff_realization.mp hrft
  rw [st.seeds.levelCoordEquiv_node le_rfl h1d x] at hrr
  have hfr1 := hfr.trans_eq hrfr.symm
  have hrc := st.normalInsertFresh_root_cap hwfp x hfresh hgood'
  have hrn := st.normalInsertFresh_root_notMem hwfp x hfresh hgood'
  have hpool := le_of_eq_of_le (st.rootKeyCount_normalInsertFresh hwfp x v hfresh hgood').symm
    (rootKeyCount_le_rootValPoolCap (st.wellFormedPadded_normalInsertFresh hwfp x v hfresh hgood'))
  have hv := canonical_rootForestEnvValid h hfitU.le hV hfr1
  have hift := rootInsertGenProg_framedTriple hv hrwf hr1.rootRep u₁ id₁ (q₁, v) hrc hrn hpool
  obtain ⟨_, _, himod, hiwf, hifr, hiam, hirep, hifrm⟩ := framedTriple_iff_realization.mp hift
  let rn₁ : P.RootNode := ⟨(st.roots u₁).seed, (st.roots u₁).table.insert id₁ (q₁, v) hrc hrn⟩
  have hp1 : partialInsertState st st' 1 = st.updateRoot u₁ rn₁ :=
    congrArg (fun r => { st with roots := r }) (st.roots_normalInsertFresh hwfp x v hfresh hgood')
  have hr2 := treeMemRep_of_root_write hfitU.le hr1
    (clmul_of_stream_modifies hfitU.le hfr1 hr1.clmulRep himod) u₁ rn₁ rfl hirep hifrm
  let a₀ : InsertWaitState := ⟨1, ⟨u₁.val, id₁.val, q₁.val⟩⟩
  let lp := iterate insertWaitStepGenProg (subQueryEnvOf tl) (P.depth - 1) a₀
  obtain ⟨hls, hlft⟩ := FramedTriple.iterate_sum (body := insertWaitStepGenProg)
    (safe := InsertWaitStepPre) (d := subQueryEnvOf tl) (n := P.depth - 1) (a₀ := a₀) (s := s₂)
    (waitStepCost P) (InsertWaitInv h w base padCard scheme st st' x s₂)
    ⟨h1d, ⟨waitStateAt_eq_nodeAt le_rfl h1d, rfl, hiwf, hp1.symm ▸ hr2, rfl⟩⟩
    (fun k hk _ _ hi _ => insertWaitStep_spec hfitU.le hV (hfr1.trans_eq hifr.symm) hwfp x v
      hfresh hgood' (show k + 1 < P.depth by omega) hi) (fun _ _ hi _ => hi)
  obtain ⟨_, hlmc, _, _, ⟨_, hlfr, hlwf, hlrep, hlpot⟩⟩ := framedTriple_iff_realization.mp hlft
  rw [Nat.sub_add_cancel h1d, partialInsertState,
    ite_eq_right (Nat.not_le.mpr P.two_le_depth), ite_eq_left le_rfl] at hlrep
  have hrz : (queryEnvOf tl).routeZeroEnv = routeZeroEnvOf (canonicalTreeLayout h w base) := rfl
  have hmc : memoryCost (insertNormalGenProg arg) s =
      memoryCost pr s + (memoryCost pi s₁ + memoryCost lp s₂) := by
    dsimp only [insertNormalGenProg, insertWaitLoopGenProg, arg]
    rw [memoryCost_bind', hrz, hrr, memoryCost_bind', memoryCost_bind', memoryCost_pure]
    rfl
  refine ⟨?_, hrft.seq Set.subset_union_left ?_⟩
  · refine ⟨h1d, hrp, ?_, ?_⟩ <;> dsimp only [arg] <;> rw [hrz, hrr]
    · exact rootInsertPre_of_rep hv hr1.rootRep u₁ id₁ (q₁, v) hrc hpool
    · exact hls
  · rw [hrr]
    refine hift.seq Set.subset_union_right ?_
    refine hlft.seq (c₂ := 0) (k := fun _ => pure ()) Set.Subset.rfl ?_
    refine FramedTriple.pure ⟨(hlfr.trans hifr).trans hrfr, hlwf, hlrep, ?_⟩
    rw [hmc, hlpot, ← hrpot]
    dsimp only [insertNormalCost, waitStepCost, P, tl, pr, pi, lp, a₀, s₁, s₂] at hrmc hiam hlmc ⊢
    omega

/-! ## Section 3: Non-Vacuity Witness -/

/-- Canonical `ValidRegime` instantiation witness (reusing `Ops.exists_validRegime_three_le_depth`)
certifying unconditionally that `Fits w U`, `V ≤ 2 ^ w`, `3 ≤ (canonicalSchedule h).depth`, and
`realizes_insertNormalGen` hold with concrete real and sentinel keys, and instantiating
`insertNormal_spec` on both `tag = 0` (`embedReal 0`) and `tag = 1` (`sentinelKey 0`) with value
`0`. The `insertNormal_spec` conclusions are conditional on a pre-state satisfying the frontier
bound, `Memory.WellFormed`, `TreeMemRep`, `WellFormedPadded`, key freshness, and post-insertion
`AllGoodSeeds`, since full `TreeMemRep` initialization is not constructed in this module. -/
private example :
    Realizes .exact insertNormalGenProg WordEncoding.encode WordEncoding.encode
      InsertNormalPre (fun _ _ => 0) ∧
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      3 ≤ P.depth ∧ Fits w U ∧ V ≤ 2 ^ w ∧
      ∃ (xr xs : Fin P.paddedUniv) (v : Fin P.valBound),
        xr.val = 0 ∧ xs.val = U ∧
        ∀ scheme st d storeLvl padCard s,
          base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
          TreeMemRep h w base scheme st padCard s.mem →
          ∀ (hwfp : st.WellFormedPadded scheme d storeLvl),
          (∀ (hfr_r : xr ∉ P.paddedDom d)
            (hg_r : st.seeds.AllGoodSeeds (Insert.insert xr (P.paddedDom d))),
            let arg : InsertNormalArgs := ⟨queryEnvOf tl, 0, 0, v.val⟩
            InsertNormalPre w arg s ∧
            Memory.FramedTriple w s (insertNormalGenProg arg)
              (insertNormalCost P (2362 * P.tableCap 1 + 46 * P.rootSlabSize + 2440))
              (Set.Ico base (base + scratchWords P w) ∪
                Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
              fun _ t => InsertNormalPost h w base padCard scheme
                (st.normalInsertFresh hwfp xr v hfr_r hg_r) arg s t) ∧
          (∀ (hfr_s : xs ∉ P.paddedDom d)
            (hg_s : st.seeds.AllGoodSeeds (Insert.insert xs (P.paddedDom d))),
            let arg : InsertNormalArgs := ⟨queryEnvOf tl, 1, 0, v.val⟩
            InsertNormalPre w arg s ∧
            Memory.FramedTriple w s (insertNormalGenProg arg)
              (insertNormalCost P (2362 * P.tableCap 1 + 46 * P.rootSlabSize + 2440))
              (Set.Ico base (base + scratchWords P w) ∪
                Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
              fun _ t => InsertNormalPost h w base padCard scheme
                (st.normalInsertFresh hwfp xs v hfr_s hg_s) arg s t) := by
  obtain ⟨L, h, h3⟩ := exists_validRegime_three_le_depth
  have hfitU : Fits (2 * L + 1) (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hV : 2 ≤ 2 ^ (2 * L + 1) :=
    le_of_eq_of_le (pow_one 2).symm (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_left 1 _))
  let P := canonicalSchedule h
  let xr : Fin P.paddedUniv :=
    P.embedReal ⟨0, (Nat.two_pow_pos (2 * L)).trans_eq (canonicalSchedule_univ h).symm⟩
  let xs : Fin P.paddedUniv :=
    P.sentinelKey ⟨0, (Nat.two_pow_pos L).trans_eq (canonicalSchedule_cap h).symm⟩
  let v : Fin P.valBound := ⟨0, Nat.two_pos.trans_eq (canonicalSchedule_valBound h).symm⟩
  exact ⟨realizes_insertNormalGen, 2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L + 1, 0, h, h3, hfitU, hV,
    xr, xs, v, rfl, canonicalSchedule_univ h,
    fun _ _ _ _ _ _ hfr hwf hrep hwfp =>
      ⟨insertNormal_spec hfitU hV hfr hwf hrep hwfp xr
          (Or.inl ⟨rfl, Nat.two_pow_pos _, rfl⟩) v,
        insertNormal_spec hfitU hV hfr hwf hrep hwfp xs
          (Or.inr ⟨rfl, Nat.two_pow_pos _, canonicalSchedule_univ h⟩) v⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

end
