/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeModel
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Query
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreePathCheck
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Exact Deletion Path-Goodness Check (`PathCheck.Delete`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3 and 5.5). Composes `Ops.RouteZero`, `Ops.StepCoord`, `Ops.NodeEnv`, `Bitstream`, and
the pure deletion equivalences in `TreePathCheck` into the deterministic Word-RAM checker
`checkDeletePathGoodGenProg` dispatching between normal deletion (Section 5.3, Algorithm 3) and
rehashing (Section 5.5, Algorithm 4):

1. **Environment, arguments, cost bound, and program (`DelCheckEnv`, `DelCheckArgs`,
   `checkDeletePathGoodCost`, `checkDeletePathGoodGenProg`, `CheckDeletePathGoodPre`)**: routes an
   active internal key `(tag, idx)` (real key `idx < U` for `tag = 0`, or sentinel key `U + idx`
   with `idx < n` for `tag = 1`) to its level-1 coordinate, reads the level-1 root active count
   (`2` memory calls) to test `count + branchFactor 1 * nLow 2 = nLow 1`, and runs a bounded
   `depth - 1` loop stepping across levels `2` through `depth` and reading each visited node's
   waiting-list count (`146 = 144 + 2` memory calls for the waiting-list environment build and count
   read, so `242 = 96 + 144 + 2` fixed calls per level plus forward routing; `0` `rand` calls).
   Because deleting a single
   key cannot create an ID collision or bucket overflow, the checker returns `depth + 1` when every
   level stays good, or the exact minimum failing level `ℓ₀ < depth`.
2. **Realizability and canonical specification (`realizes_checkDeletePathGoodGen`,
   `CheckDeletePathGoodPost`, `checkDeletePathGood_spec`)**: certifies uniform parameter-free
   `Realizes .exact` (`work = 0`) and a `Memory.FramedTriple` under strict `Fits w U` (required by
   top-level routing) and the post-deletion lower root bound `nLow 0 ≤ #((paddedDom d).erase z)`,
   with no upper bound on `V` (only root-count and waiting-list-count headers are read, never value
   payloads; the upper root bound follows from `WellFormedPadded`). Writes are confined to the
   trinomial scratch buffer `Set.Ico base (base + scratchWords P w)`, leaving the `clmul` lookup
   table and the canonical bitstream outside the frame and preserving `TreeMemRep` and
   `rootForestPot` via `CanonicalCoordPost`.

## Main definitions

* `PathCheck.DelCheckEnv`, `PathCheck.encDelCheckEnv`, `PathCheck.delCheckEnvOf`: `62`-word
  environment bundling `QueryEnv`, `branchFactor 1 * nLow 2`, and `nLow 1`, its faithful register
  encoding, and its canonical projection.
* `PathCheck.DelCheckArgs`, `PathCheck.encDelCheckArgs`: `64`-word argument record
  `(env, tag, idx)` and its faithful register encoding.
* `PathCheck.checkDeletePathGoodCost`: worst-case memory-cost bound for
  `checkDeletePathGoodGenProg`.
* `PathCheck.PathScanState`, `PathCheck.encPathScanState`, `PathCheck.coordWordAt`: shared
  `5`-word downward scan loop state `(level, coord, best)` with its faithful encoding, and
  `LevelCoordWord` projection along `levelCoordEquiv`.
* `PathCheck.checkDeletePathGoodGenProg`, `PathCheck.CheckDeletePathGoodPre`,
  `PathCheck.PathCheckPost`, `PathCheck.CheckDeletePathGoodPost`: deletion path-goodness checker,
  its safety domain, the shared path-check postcondition wrapping `CanonicalCoordPost` with the
  exact sentinel or minimum failing-level specification, and its deletion specialization adding
  `res < depth` on failure.

## Main results

* `PathCheck.realizes_checkDeletePathGoodGen`: uniform parameter-free `Realizes .exact`
  (`work = 0`) certificate for `checkDeletePathGoodGenProg`.
* `PathCheck.rootCount_route_arith`, `PathCheck.canonical_bit_read`,
  `PathCheck.canonical_rootCount_bounds`, `PathCheck.PathCheckPost.of_min_bad`: shared level-1
  root-count offset arithmetic, canonical bitstream-read bundle, root-count header and
  `Fits w (depth + 1)` bounds, and `PathCheckPost` constructor from a minimum failing level.
* `PathCheck.checkDeletePathGood_spec`: canonical `CheckDeletePathGoodPre` and
  `Memory.FramedTriple` specification for `checkDeletePathGoodGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.PathCheck
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

/-! ## Section 1: Environment, Arguments, Cost Bound, Program, and Realizability -/

/-- `62`-word environment bundling `QueryEnv`, `branchFactor 1 * nLow 2`, and `nLow 1` for
checking the minimum level-1 root-table load `count + branchNLow2 = nLow1`. -/
structure DelCheckEnv where
  /-- External dictionary query and routing environment (`60` words). -/
  qe : QueryEnv
  /-- Constant child-subtree load `branchFactor 1 * nLow 2`. -/
  branchNLow2 : ℕ
  /-- Minimum valid level-1 active load `nLow 1`. -/
  nLow1 : ℕ
  deriving DecidableEq

/-- Faithful `62`-word register encoding of `DelCheckEnv`. -/
word_enc_structure encDelCheckEnv : DelCheckEnv where
  qe : encQueryEnv, branchNLow2 : wordWords, nLow1 : wordWords

instance : WordEncoding DelCheckEnv := ⟨62, encDelCheckEnv⟩

/-- Canonical `DelCheckEnv` derived from `(h, w, base)`. -/
@[expose] def delCheckEnvOf {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : DelCheckEnv :=
  let P := canonicalSchedule h
  ⟨queryEnvOf (canonicalTreeLayout h w base), P.branchFactor 1 * P.nLow 2, P.nLow 1⟩

/-- `64`-word argument bundle `(env, tag, idx)` for `checkDeletePathGoodGenProg`. -/
structure DelCheckArgs where
  /-- Deletion path-check environment (`62` words). -/
  env : DelCheckEnv
  /-- Key-kind tag (`0` for a real key `idx < U`, `1` for a sentinel key `U + idx`). -/
  tag : ℕ
  /-- Key index within the real universe (`< U`) or sentinel range (`< n`). -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful `64`-word register encoding of `DelCheckArgs`. -/
word_enc_structure encDelCheckArgs : DelCheckArgs where
  env : encDelCheckEnv, tag : wordWords, idx : wordWords

instance : WordEncoding DelCheckArgs := ⟨64, encDelCheckArgs⟩

/-- Worst-case memory-cost bound for `checkDeletePathGoodGenProg`: top-level `0 → 1` routing plus
the level-1 root-count read (`98 = 96 + 2` fixed calls), and `depth - 1` downward steps each
combining forward coordinate routing, a waiting-list environment build, and a count read
(`242 = 96 + 144 + 2` fixed calls). -/
@[expose] def checkDeletePathGoodCost (P : TreeSchedule) : ℕ :=
  98 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap) +
    ∑ k ∈ Finset.range (P.depth - 1),
      (242 + (routerRoundCostBound P (k + 1) P.cap + idCompressorCostBound P (k + 2) P.cap))

/-- `5`-word downward path-check loop state carrying the current level, routed coordinate, and
smallest failing level recorded so far. -/
structure PathScanState where
  /-- Current tree level `ℓ` (`1 ≤ ℓ ≤ depth`). -/
  level : ℕ
  /-- Routed `LevelCoordWord` at `level`. -/
  coord : LevelCoordWord
  /-- Running minimum failing level (or `depth + 1` if none recorded yet). -/
  best : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `PathScanState`. -/
word_enc_structure encPathScanState : PathScanState where
  level : wordWords, coord : encLevelCoordWord, best : wordWords

instance : WordEncoding PathScanState := ⟨5, encPathScanState⟩

private def delCheckStepGenProg :
    SubQueryEnv × PathScanState → Memory.Prog PathScanState
  | (env, st) => do
    let cNext ← stepGlobalCoordFwdGenProg ⟨env.descEnv, st.level, st.coord⟩
    let we ← buildNodeWaitEnvGenProg ((waitParamsOfSub env.ns, st.level + 1), cNext.node)
    let wlen ← readBitsAtGenProg ⟨we.streamBase, we.waitBitOff, we.cntBits, we.w⟩
    pure ⟨st.level + 1, cNext,
      if wlen = 0 then (if st.level < st.best then st.level else st.best) else st.best⟩

private structure DelCheckStepPre (w : ℕ) (p : SubQueryEnv × PathScanState)
    (s : Memory.State) : Prop where
  step_pre : StepGlobalCoordFwdPre w ⟨p.1.descEnv, p.2.level, p.2.coord⟩ s
  wait_env_pre :
    let ps := stepGlobalCoordFwdGenProg ⟨p.1.descEnv, p.2.level, p.2.coord⟩
    let cNext := (Memory.spec 0).clientResult s ps
    let s₁ := (Memory.spec 0).clientState s ps
    BuildNodeWaitEnvPre w ((waitParamsOfSub p.1.ns, p.2.level + 1), cNext.node) s₁
  wait_read_pre :
    let ps := stepGlobalCoordFwdGenProg ⟨p.1.descEnv, p.2.level, p.2.coord⟩
    let cNext := (Memory.spec 0).clientResult s ps
    let s₁ := (Memory.spec 0).clientState s ps
    let we := (Memory.spec 0).clientResult s₁
      (buildNodeWaitEnvGenProg ((waitParamsOfSub p.1.ns, p.2.level + 1), cNext.node))
    BitAccessPre w ⟨we.streamBase, we.waitBitOff, we.cntBits, we.w⟩ s₁

private theorem realizes_delCheckStepGen :
    Realizes .exact delCheckStepGenProg
      (WordEncoding.encode (α := SubQueryEnv × PathScanState))
      (WordEncoding.encode (α := PathScanState))
      DelCheckStepPre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordFwdGen, realizes_buildNodeWaitEnvGen, realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨env, st⟩
    have ⟨⟨⟨_, _, hfb_pos, _, _, hfit_off, _⟩, _, _⟩, _⟩ := h.step_pre
    have hfit_m1 : Fits w (st.level + 1) :=
      ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0 < 24) hfb_pos)).trans
        (Nat.le_add_left _ _)).trans_lt hfit_off
    dsimp only [Fits] at *
    try rw [(buildNodeWaitEnv_state_and_cost _ _ _ _).1]
    first
    | exact h.step_pre
    | exact h.wait_env_pre
    | exact h.wait_read_pre
    | omega

private def delCheckLoopGenProg :
    (SubQueryEnv × PathScanState) × ℕ → Memory.Prog PathScanState :=
  fun ((env, st₀), fuel) => iterate delCheckStepGenProg env fuel st₀

private theorem realizes_delCheckLoopGen :
    Realizes .exact delCheckLoopGenProg
      (WordEncoding.encode (α := (SubQueryEnv × PathScanState) × ℕ))
      (WordEncoding.encode (α := PathScanState))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe delCheckStepGenProg DelCheckStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := SubQueryEnv))
    (WordEncoding.encode (α := PathScanState)) realizes_delCheckStepGen
    fun ⟨env, st⟩ s => by
      dsimp only [delCheckStepGenProg]
      prog_cost [memoryCost_readBitsAtGenProg]

/-- Exact deletion path-goodness checker ([LiLiangYuZhou2024, Sections 5.3 and 5.5]): routes
`(a.tag, a.idx)` to its level-1 coordinate, checks whether the level-1 root active count satisfies
`count + a.env.branchNLow2 = a.env.nLow1`, and scans the waiting-list counts of the visited nodes
across levels `2` through `depth`, returning `depth + 1` if all levels remain good or the minimum
failing level strictly below `depth` (`0` `rand` calls). -/
def checkDeletePathGoodGenProg (a : DelCheckArgs) : Memory.Prog ℕ := do
  let fe := a.env.qe.coordOne.fe
  let sub := a.env.qe.coordOne.sub
  let depth := sub.ns.ls.depth
  let c1 ← routeKeyToCoordOneGenProg (a.env.qe.routeZeroEnv, (a.tag, a.idx))
  let rc ← readBitsAtGenProg
    ⟨fe.streamBase, fe.forestBitOff + 2 * c1.node * fe.ptrBits, fe.ptrBits, fe.w⟩
  let best0 := if rc + a.env.branchNLow2 = a.env.nLow1 then 0 else depth + 1
  let res ← delCheckLoopGenProg ((sub, ⟨1, c1, best0⟩), depth - 1)
  pure res.best

private structure CheckDeletePathGoodPreBody (w : ℕ) (a : DelCheckArgs)
    (s : Memory.State) : Prop where
  depth_pos : 1 ≤ a.env.qe.coordOne.sub.ns.ls.depth
  ptr_pos : 1 ≤ a.env.qe.coordOne.fe.ptrBits
  fit_depth_succ : Fits w (a.env.qe.coordOne.sub.ns.ls.depth + 1)
  route_pre : RouteKeyToCoordOnePre w (a.env.qe.routeZeroEnv, (a.tag, a.idx)) s
  fit_count_off :
    let fe := a.env.qe.coordOne.fe
    let c1 := (Memory.spec 0).clientResult s
      (routeKeyToCoordOneGenProg (a.env.qe.routeZeroEnv, (a.tag, a.idx)))
    Fits w (fe.forestBitOff + 2 * c1.node * fe.ptrBits)
  count_read_pre :
    let fe := a.env.qe.coordOne.fe
    let pr := routeKeyToCoordOneGenProg (a.env.qe.routeZeroEnv, (a.tag, a.idx))
    let c1 := (Memory.spec 0).clientResult s pr
    let s₁ := (Memory.spec 0).clientState s pr
    BitAccessPre w ⟨fe.streamBase, fe.forestBitOff + 2 * c1.node * fe.ptrBits, fe.ptrBits, fe.w⟩ s₁
  fit_load_sum :
    let fe := a.env.qe.coordOne.fe
    let pr := routeKeyToCoordOneGenProg (a.env.qe.routeZeroEnv, (a.tag, a.idx))
    let c1 := (Memory.spec 0).clientResult s pr
    let s₁ := (Memory.spec 0).clientState s pr
    let rc := readBitsAt fe.streamBase (fe.forestBitOff + 2 * c1.node * fe.ptrBits)
      fe.ptrBits fe.w s₁.mem
    Fits w (rc + a.env.branchNLow2)
  loop_safe :
    let fe := a.env.qe.coordOne.fe
    let sub := a.env.qe.coordOne.sub
    let depth := sub.ns.ls.depth
    let pr := routeKeyToCoordOneGenProg (a.env.qe.routeZeroEnv, (a.tag, a.idx))
    let c1 := (Memory.spec 0).clientResult s pr
    let s₁ := (Memory.spec 0).clientState s pr
    let rc := readBitsAt fe.streamBase (fe.forestBitOff + 2 * c1.node * fe.ptrBits)
      fe.ptrBits fe.w s₁.mem
    let best0 := if rc + a.env.branchNLow2 = a.env.nLow1 then 0 else depth + 1
    iterationSafe delCheckStepGenProg DelCheckStepPre w sub (depth - 1) ⟨1, c1, best0⟩ s₁

/-- Safety domain for `checkDeletePathGoodGenProg`: positive depth and root pointer width,
`Fits w (depth + 1)`, top-level `0 → 1` routing, overflow-free level-1 root-count read and load
sum, and iteration safety for the `depth - 1` waiting-list count checks. -/
def CheckDeletePathGoodPre (w : ℕ) (a : DelCheckArgs) (s : Memory.State) : Prop :=
  CheckDeletePathGoodPreBody w a s

/-- Extract `2 < 2 ^ w` and the level-1 root-count offset bounds from `RouteKeyToCoordOnePre`,
positive pointer width, and `Fits w (off + 2 * u * ptrBits)`. -/
theorem rootCount_route_arith {w tag idx off u ptrBits : ℕ} {rz : RouteZeroEnv}
    {s : Memory.State} (hr : RouteKeyToCoordOnePre w (rz, (tag, idx)) s)
    (hptr1 : 1 ≤ ptrBits) (hfit : Fits w (off + 2 * u * ptrBits)) :
    2 < 2 ^ w ∧ 2 * u < 2 ^ w ∧ off + 2 * u * ptrBits < 2 ^ w :=
  let ⟨_, ⟨_, _, hw1, _⟩, _⟩ := hr
  ⟨Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw1),
    ((Nat.le_mul_of_pos_right (2 * u) hptr1).trans (Nat.le_add_left _ off)).trans_lt hfit, hfit⟩

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`checkDeletePathGoodGenProg`. -/
theorem realizes_checkDeletePathGoodGen :
    Realizes .exact checkDeletePathGoodGenProg WordEncoding.encode WordEncoding.encode
      CheckDeletePathGoodPre (fun _ _ => 0) := by
  realize [realizes_routeKeyToCoordOneGen, realizes_readBitsAtGen, realizes_delCheckLoopGen]
  all_goals
    obtain ⟨hd1, hptr1, hfit_d1, hr, hfit_off, hrb, hfit_sum, hl⟩ := h
    obtain ⟨h2w, h2u, hoff⟩ := rootCount_route_arith hr hptr1 hfit_off
    dsimp only [Fits] at *
    try rw [clientState_readBitsAtGenProg]
    try rw [clientResult_readBitsAtGenProg]
    first
    | exact hr
    | exact hrb
    | exact hl
    | omega

/-! ## Section 2: Scan Invariant, Header Bounds, and Canonical Specification -/

private structure BestBadBelow (bad : ℕ → Prop) (sentinel m best : ℕ) : Prop where
  le_sentinel : best ≤ sentinel
  lt_spec : best < sentinel → best < m ∧ bad best ∧ ∀ j < best, ¬ bad j
  eq_spec : best = sentinel → ∀ j < m, ¬ bad j

private theorem bestBadBelow_step {bad : ℕ → Prop} {sentinel m best x y : ℕ}
    {pred : ℕ → Prop} [Decidable (pred x)]
    (hm : m < sentinel) (hinv : BestBadBelow bad sentinel m best)
    (hxy : x = y) (hiff : bad m ↔ pred y) :
    BestBadBelow bad sentinel (m + 1)
      (if pred x then (if m < best then m else best) else best) := by
  have hpx : pred x ↔ bad m := (iff_of_eq (congrArg pred hxy)).trans hiff.symm
  obtain ⟨hle, hlt, heq⟩ := hinv
  by_cases hc : pred x
  · rw [ite_eq_left hc]
    by_cases hmb : m < best
    · rw [ite_eq_left hmb]
      have hbs : best = sentinel := by
        by_contra hne
        exact absurd (hlt (Nat.lt_of_le_of_ne hle hne)).1 (Nat.not_lt.mpr hmb.le)
      exact ⟨hm.le, fun _ => ⟨Nat.lt_succ_self m, hpx.mp hc, heq hbs⟩, fun h => absurd h hm.ne⟩
    · rw [ite_eq_right hmb]
      have hbl : best < sentinel := lt_of_le_of_lt (Nat.le_of_not_lt hmb) hm
      obtain ⟨hbm, hbad, hmin⟩ := hlt hbl
      exact ⟨hle, fun _ => ⟨Nat.lt_succ_of_lt hbm, hbad, hmin⟩, fun h => absurd h hbl.ne⟩
  · rw [ite_eq_right hc]
    refine ⟨hle, fun hb => ?_, fun hb j hj => ?_⟩
    · obtain ⟨hbm, hbad, hmin⟩ := hlt hb
      exact ⟨Nat.lt_succ_of_lt hbm, hbad, hmin⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjm | rfl
      · exact heq hb j hjm
      · exact fun hbad => hc (hpx.mpr hbad)

private theorem seq_add_cost {w a b c d : ℕ} {α β : Type} {s : Memory.State} {S : Set ℕ}
    {p : Memory.Prog β} {k : β → Memory.Prog α} {r : β} {Q₁ : β → Memory.State → Prop}
    {Q : α → Memory.State → Prop}
    (hp : Memory.FramedTriple w s p (a + b) S Q₁)
    (hr : (Memory.spec 0).clientResult s p = r)
    (hk : Memory.FramedTriple w ((Memory.spec 0).clientState s p) (k r) (c + d) S Q) :
    Memory.FramedTriple w s (p >>= k) (a + c + b + d) S Q := by
  subst hr
  exact (hp.seq Set.Subset.rfl hk).mono (by omega) fun _ _ hq => hq

private theorem canonical_cap_log_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    Nat.log 2 n < w ∧ (canonicalSchedule h).cap + 2 ≤ 2 ^ w := by
  have ⟨hn2, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  have hcap := canonicalSchedule_cap h
  exact ⟨(Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr (by omega), by omega⟩

/-- Canonical `BitAccessPre` and cost-`2` `readBitsAtGenProg` bind rule for any `wd ≤ w` slice
starting at `off < layoutTotalBits h` under `U ≤ 2 ^ w` (no upper bound on `V`). -/
theorem canonical_bit_read {U V n R p_min q_min p_max q_max w base off wd : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwd : wd ≤ w) (hoff : off < layoutTotalBits h) :
    BitAccessPre w ⟨(canonicalTreeLayout h w base).mm.streamBase, off, wd, w⟩ s ∧
    ∀ {α : Type} {c₂ : ℕ} {S : Set ℕ} {k : ℕ → Memory.Prog α} {Q : α → Memory.State → Prop},
      Memory.FramedTriple w s
        (k (readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s.mem)) c₂ S Q →
      Memory.FramedTriple w s
        (readBitsAtGenProg ⟨(canonicalTreeLayout h w base).mm.streamBase, off, wd, w⟩ >>= k)
        (2 + c₂) S Q :=
  let hw := Nat.zero_lt_of_lt (canonical_cap_log_bounds h hU).1
  let hst := (canonical_streamBase_add_eq h).trans_le hfr
  ⟨⟨layoutTotalBits h, rfl, hw, hwd, hoff, hst⟩,
    fun hk => readBitsAtGenProg_framedTriple_bind hw _ _ _ hoff hst hk⟩

/-- Canonical root-pointer width, `Fits w (depth + 1)`, and level-1 root-count header offset bounds
for `u₁ : Fin (P.numNodes 1)` under `U ≤ 2 ^ w` (no upper bound on `V`). -/
theorem canonical_rootCount_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    1 ≤ fe.ptrBits ∧ fe.ptrBits ≤ w ∧ Fits w (P.depth + 1) ∧
    fe.forestBitOff + 2 * u₁.val * fe.ptrBits < layoutTotalBits h ∧
    Fits w (fe.forestBitOff + 2 * u₁.val * fe.ptrBits) := by
  intro P fe
  obtain ⟨hL_lt, hcap2⟩ := canonical_cap_log_bounds h hU
  have hcap := canonicalSchedule_cap h
  have hptr_w : fe.ptrBits ≤ w := Nat.clog_le_of_le_pow hcap2
  obtain ⟨_, _, hr10⟩ := h.redundancyRatio_bounds
  have hdep := (canonicalSchedule_depth h).trans_le
    (h.treeDepth_le_redundancyRatio.trans ((Nat.le_self_pow (by decide) _).trans hr10))
  have hhdr := Nat.mul_le_mul_right fe.ptrBits (Nat.mul_le_mul_left 2 u₁.isLt.le)
  have hlt_tb : fe.forestBitOff + 2 * u₁.val * fe.ptrBits < layoutTotalBits h := by
    dsimp only [fe, canonicalTreeLayout, canonicalRootForestEnv, layoutTotalBits, rootHdrBits,
      leafSlotsBaseOffOf, payloadBaseOffOf, rootForestBits, rootForestMetaBits] at hhdr ⊢
    omega
  obtain ⟨hleaf_le, hslack_R, _⟩ := forestBitOff_slack_and_lt h
  have hsb : leafSubBitsOf P ≤ w := (canonicalMinimapReplaceLayout_valid h hU 0).subBits_le_w
  have hsp := (canonical_leaf_stage_bounds (base := 0) h hU ⟨fun _ => 0, 0⟩ ⟨0, P.numNodes_pos _⟩).1
  have hlh := (Nat.mul_le_mul ((P.numNodes_le_cap le_rfl).trans_eq hcap)
    (Nat.add_le_add hsb hsp)).trans_eq (Nat.mul_add n w w)
  have h15 := ((Nat.le_mul_of_pos_right 1500000 (Nat.succ_pos (q_min + p_max + 3))).trans
    (h.mul_param_le_log (by decide))).trans hL_lt.le
  have hsl := hslack_R.trans ((Nat.mul_le_mul h15 h.redundancy_le).trans_eq (Nat.mul_comm w n))
  have hu := u₁.isLt.le.trans ((P.numNodes_le_cap (Nat.one_le_of_lt P.two_le_depth)).trans_eq hcap)
  have h2uw := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu) hptr_w).trans_eq (Nat.mul_assoc 2 n w)
  have h8 := (Nat.mul_assoc 8 n w).symm.trans_lt (validRegime_eight_mul_n_mul_w_lt_two_pow h hU)
  dsimp only [P, canonicalTreeLayout] at hlh
  exact ⟨Nat.clog_pos Nat.one_lt_two (Nat.succ_lt_succ (Nat.succ_pos P.cap)), hptr_w,
    (Nat.succ_le_of_lt (hdep.trans_lt hL_lt)).trans_lt Nat.lt_two_pow_self, hlt_tb,
    show forestBitOffOf (canonicalSchedule h) + 2 * u₁.val * fe.ptrBits < 2 ^ w by omega⟩

private def delStepCost (P : TreeSchedule) (k : ℕ) : ℕ :=
  242 + (routerRoundCostBound P (k + 1) P.cap + idCompressorCostBound P (k + 2) P.cap)

/-- Encode `z`'s level-`ℓ` `levelCoordEquiv` coordinate under `st.seeds` as a `LevelCoordWord`. -/
@[expose] noncomputable def coordWordAt {P : TreeSchedule} (st : P.TreeState)
    (z : Fin P.paddedUniv) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) : LevelCoordWord :=
  let c := st.seeds.levelCoordEquiv ℓ h1 hℓ z
  ⟨c.node.val, c.id.val, c.quot.val⟩

private structure DelCheckInv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState)
    (S' : Finset (Fin (canonicalSchedule h).paddedUniv))
    (z : Fin (canonicalSchedule h).paddedUniv) (s₀ : Memory.State)
    (k : ℕ) (a : PathScanState) (t : Memory.State) : Prop where
  le_depth : k + 1 ≤ (canonicalSchedule h).depth
  level_eq : a.level = k + 1
  post :
    CanonicalCoordPost h w base padCard scheme st s₀
      (coordWordAt st z (k + 1) (Nat.succ_pos k) le_depth) a.coord t
  best_ok :
    BestBadBelow (hasBadSeedOn st.seeds S') ((canonicalSchedule h).depth + 1) (k + 1) a.best

private theorem delCheckStep_spec
    {U V n R p_min q_min p_max q_max w base padCard k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s₀ sm : Memory.State}
    {lvl best : ℕ} {coord : LevelCoordWord}
    (hU : U ≤ 2 ^ w) (hfr0 : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    {z : Fin (canonicalSchedule h).paddedUniv} (hz_mem : z ∈ (canonicalSchedule h).paddedDom d)
    (hk_lt : k + 1 < (canonicalSchedule h).depth)
    (hinv : DelCheckInv h w base padCard scheme st
      (((canonicalSchedule h).paddedDom d).erase z) z s₀ k ⟨lvl, coord, best⟩ sm) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    DelCheckStepPre w (subQueryEnvOf tl, ⟨lvl, coord, best⟩) sm ∧
    Memory.FramedTriple w sm (delCheckStepGenProg (subQueryEnvOf tl, ⟨lvl, coord, best⟩))
      (delStepCost P k)
      (Set.Ico base (base + scratchWords P w))
      (DelCheckInv h w base padCard scheme st ((P.paddedDom d).erase z) z s₀ (k + 1)) := by
  intro P tl
  obtain ⟨_, rfl, ⟨rfl, hft, hwf, hrep, hpt⟩, hbest⟩ := hinv
  have h2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
  let cm := st.seeds.levelCoordEquiv (k + 1) (Nat.succ_pos k) hk_lt.le z
  let cn := st.seeds.levelCoordEquiv (k + 2) (Nat.succ_pos (k + 1)) hk_lt z
  obtain ⟨hsp, hsft⟩ := stepGlobalCoordFwd_spec hU (hft ▸ hfr0) hwf hrep (Nat.succ_pos k) hk_lt cm
  obtain ⟨_, _, _, hsr, hfr1, hw1, hr1, hp1⟩ := framedTriple_iff_realization.mp hsft
  rw [show st.seeds.stepCoordEquiv (Nat.succ_pos k) hk_lt cm = cn from
    (DFunLike.congr_fun (st.seeds.levelCoordEquiv_succ (Nat.succ_pos k) hk_lt) z).symm] at hsr
  have hfra := hfr0.trans_eq (hfr1.trans hft).symm
  obtain ⟨bp, bs, bv, bm, br, bb⟩ := buildNodeWaitEnv_canonical_spec hU hfra hr1 h2 hk_lt cn.node
  have hbd := ((Nat.le_add_right _ _).trans_lt bb).trans ((Nat.le_add_right _ _).trans_lt
    ((canonical_workTmpHdr_bounds h).1.trans (canonical_workTmpHdr_bounds h).2))
  have hwr := hr1.waitRep (k + 2) h2 hk_lt cn.node
  obtain ⟨hrbp, hrbb⟩ := canonical_bit_read h hU hfra hwr.cntBits_le_w hbd
  have hcnt := hwr.cnt_eq.trans ((WaitingList.card_dom _).symm.trans (congrArg (fun u =>
    (st.nodeWait (k + 2) h2 hk_lt u).dom.card) (st.seeds.levelCoordEquiv_node (by omega) hk_lt z)))
  refine ⟨?_, seq_add_cost (a := 96) (c := 146) (d := 0) hsft hsr ?_⟩
  · refine ⟨hsp, ?_, ?_⟩ <;> dsimp only [coordWordAt] <;>
      rw [show (subQueryEnvOf tl).descEnv = descEnvOf (canonicalTreeLayout h w base) from rfl, hsr]
    · exact bp
    · rw [show waitParamsOfSub (subQueryEnvOf tl).ns = waitParamsOf tl from rfl, br]
      exact hrbp
  · refine (FramedTriple.of_readOnly bv bs br bm.le).call_eq (c₂ := 2) (Set.empty_subset _) ?_
    refine hrbb (c₂ := 0) ?_
    exact FramedTriple.pure ⟨hk_lt, rfl, ⟨rfl, hfr1.trans hft, hw1, hr1, hp1.trans hpt⟩,
      bestBadBelow_step (pred := (· = 0)) (Nat.lt_succ_of_lt hk_lt) hbest hcnt
        (hasBadSeedOn_delete_mid_iff hwfp hz_mem (Nat.succ_pos k) hk_lt)⟩

/-- Shared postcondition for exact path-goodness checkers: preserves the canonical state invariant
via `CanonicalCoordPost` (frontier, word well-formedness, `TreeMemRep`, and `rootForestPot`), and
returns `depth + 1` iff `st.seeds.AllGoodSeeds S'`, or else the exact minimum failing level
`res ≤ depth`. -/
structure PathCheckPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState)
    (S' : Finset (Fin (canonicalSchedule h).paddedUniv))
    (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop where
  /-- Frontier, word well-formedness, `TreeMemRep`, and `rootForestPot` are preserved. -/
  state_post : CanonicalCoordPost h w base padCard scheme st s () () s'
  /-- Returned level is at most the all-good sentinel `depth + 1`. -/
  le_sentinel : res ≤ (canonicalSchedule h).depth + 1
  /-- Returns `depth + 1` iff all node seeds remain good on `S'`. -/
  eq_sentinel_iff : res = (canonicalSchedule h).depth + 1 ↔ st.seeds.AllGoodSeeds S'
  /-- Any return value below `depth + 1` is the exact minimum failing level on `S'`. -/
  lt_sentinel_spec : res < (canonicalSchedule h).depth + 1 →
    hasBadSeedOn st.seeds S' res ∧
    ∀ j < res, ¬ hasBadSeedOn st.seeds S' j

/-- Build `PathCheckPost` from a preserved `CanonicalCoordPost`, root-cardinality bounds on `S'`,
and a certified minimum failing level `res ≤ depth + 1` (with `depth + 1` when no level fails). -/
theorem PathCheckPost.of_min_bad {U V n R p_min q_min p_max q_max w base padCard res : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState}
    {S' : Finset (Fin (canonicalSchedule h).paddedUniv)} {s s' : Memory.State}
    (hpost : CanonicalCoordPost h w base padCard scheme st s () () s')
    (hvb : (canonicalSchedule h).nLow 0 ≤ S'.card ∧ S'.card ≤ (canonicalSchedule h).nHigh 0)
    (hle : res ≤ (canonicalSchedule h).depth + 1)
    (hbad : res < (canonicalSchedule h).depth + 1 → hasBadSeedOn st.seeds S' res)
    (hmin : ∀ j < res, ¬ hasBadSeedOn st.seeds S' j) :
    PathCheckPost h w base padCard scheme st S' s res s' :=
  ⟨hpost, hle, ⟨fun hr => ⟨hvb, fun ℓ hℓ u => Classical.byContradiction fun hb =>
      hmin ℓ ((Nat.lt_succ_of_le hℓ).trans_eq hr.symm) ⟨hℓ, u, hb⟩⟩,
    fun hall => Classical.byContradiction fun hne =>
      match hbad (Nat.lt_of_le_of_ne hle hne) with
      | ⟨hℓ, u, hb⟩ => hb (hall.2 res hℓ u)⟩,
    fun hlt => ⟨hbad hlt, hmin⟩⟩

/-- Postcondition of `checkDeletePathGood_spec`: extends `PathCheckPost` with the deletion-specific
fact that any failing level lies strictly below `depth`. -/
structure CheckDeletePathGoodPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState)
    (S' : Finset (Fin (canonicalSchedule h).paddedUniv))
    (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop
    extends PathCheckPost h w base padCard scheme st S' s res s' where
  /-- Any failing level under deletion lies strictly below the leaf level `depth`. -/
  lt_depth : res < (canonicalSchedule h).depth + 1 → res < (canonicalSchedule h).depth

/-- Canonical `CheckDeletePathGoodPre` and `Memory.FramedTriple` specification for
`checkDeletePathGoodGenProg` ([LiLiangYuZhou2024, Sections 5.3 and 5.5]): for an active internal key
`z` (`tag = 0` for real key `idx < U`, or `tag = 1` for sentinel key `U + idx` with `idx < n`)
satisfying `P.nLow 0 ≤ ((P.paddedDom d).erase z).card`, returns `P.depth + 1` iff
`st.seeds.AllGoodSeeds ((P.paddedDom d).erase z)` and otherwise the exact minimum failing level
strictly below `P.depth`, under strict `Fits w U` (with no upper bound on `V`), modifying only the
trinomial scratch buffer `Set.Ico base (base + scratchWords P w)` and preserving `TreeMemRep` and
`rootForestPot` in worst-case cost `checkDeletePathGoodCost P`. -/
theorem checkDeletePathGood_spec
    {U V n R p_min q_min p_max q_max w base padCard tag idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hfitU : Fits w U)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (z : Fin (canonicalSchedule h).paddedUniv)
    (hz_key : (tag = 0 ∧ idx < U ∧ z.val = idx) ∨ (tag = 1 ∧ idx < n ∧ z.val = U + idx))
    (hz_mem : z ∈ (canonicalSchedule h).paddedDom d)
    (hlo0 : (canonicalSchedule h).nLow 0 ≤ (((canonicalSchedule h).paddedDom d).erase z).card) :
    let P := canonicalSchedule h
    let arg : DelCheckArgs := ⟨delCheckEnvOf h w base, tag, idx⟩
    CheckDeletePathGoodPre w arg s ∧
    Memory.FramedTriple w s (checkDeletePathGoodGenProg arg)
      (checkDeletePathGoodCost P)
      (Set.Ico base (base + scratchWords P w))
      (CheckDeletePathGoodPost h w base padCard scheme st ((P.paddedDom d).erase z) s) := by
  intro P arg
  let tl := canonicalTreeLayout h w base
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let c1 := st.seeds.levelCoordEquiv 1 le_rfl h1d z
  obtain ⟨hrp, hrft⟩ := routeKeyToCoordOne_spec hfitU hfr hwf hrep z hz_key
  obtain ⟨_, _, _, hrr, hrfr, hrwf, hr1, hrpot⟩ := framedTriple_iff_realization.mp hrft
  let s₁ := (Memory.spec 0).clientState s (routeKeyToCoordOneGenProg (routeZeroEnvOf tl, tag, idx))
  obtain ⟨hp1, hpw, hfd, hlt, hfit⟩ := canonical_rootCount_bounds (base := base) h hfitU.le c1.node
  obtain ⟨hrbp, hrbb⟩ := canonical_bit_read h hfitU.le (hfr.trans_eq hrfr.symm) hpw hlt
  have hrc := (hr1.rootRep.count_eq_card_dom c1.node).trans (congrArg
    (fun u => (st.roots u).table.tableMeta.dom.card) (st.seeds.levelCoordEquiv_node le_rfl h1d z))
  have ⟨_, hS_hi⟩ := hwfp.goodSeeds.1
  have hsum := ((((congrArg (· + _) hrc).trans (card_root_dom_add_eq hwfp _)).trans_le
    (Finset.card_filter_le _ _)).trans (hS_hi.trans_eq P.nHigh_zero_eq)).trans_lt
    ((Nat.lt_add_of_pos_right Nat.two_pos).trans_le (canonical_cap_log_bounds h hfitU.le).2)
  let b0 := if readRootCount tl.fe s₁.mem c1.node.val + P.branchFactor 1 * P.nLow 2 = P.nLow 1
    then 0 else P.depth + 1
  have hb0 := bestBadBelow_step (pred := (· + P.branchFactor 1 * P.nLow 2 = P.nLow 1))
    (Nat.succ_pos P.depth) ⟨le_rfl, fun h' => (Nat.lt_irrefl _ h').elim, fun _ _ h' => nomatch h'⟩
    hrc (hasBadSeedOn_delete_zero_iff hwfp hz_mem)
  rw [ite_eq_left (Nat.succ_pos P.depth)] at hb0
  obtain ⟨hls, hlft⟩ := FramedTriple.iterate_sum (body := delCheckStepGenProg)
    (safe := DelCheckStepPre) (d := subQueryEnvOf tl) (n := P.depth - 1) (s := s₁)
    (a₀ := ⟨1, ⟨c1.node.val, c1.id.val, c1.quot.val⟩, b0⟩) (delStepCost P)
    (DelCheckInv h w base padCard scheme st ((P.paddedDom d).erase z) z s)
    ⟨h1d, rfl, ⟨rfl, hrfr, hrwf, hr1, hrpot⟩, hb0⟩ (fun _ hk ⟨_, _, _⟩ _ hi _ =>
      delCheckStep_spec hfitU.le hfr hwfp hz_mem (Nat.add_lt_of_lt_sub hk) hi) fun _ _ hi _ => hi
  refine ⟨?_, seq_add_cost (a := 96) (c := 2) hrft hrr ?_⟩
  · refine ⟨h1d, hp1, hfd, hrp, ?_, ?_, ?_, ?_⟩ <;> dsimp only [arg, delCheckEnvOf] <;>
      rw [show (queryEnvOf (canonicalTreeLayout h w base)).routeZeroEnv =
        routeZeroEnvOf (canonicalTreeLayout h w base) from rfl, hrr]
    exacts [hfit, hrbp, hsum, hls]
  · refine hrbb ?_
    refine hlft.call (c₂ := 0) (k := fun r => pure r.best) Set.Subset.rfl fun res _ hi _ => ?_
    obtain ⟨_, _, ⟨_, hfr', hwf', hrep', hpot'⟩, hle, hlt', heq⟩ := hi
    rw [Nat.sub_add_cancel h1d] at hlt' heq
    exact FramedTriple.pure ⟨PathCheckPost.of_min_bad ⟨rfl, hfr', hwf', hrep', hpot'⟩
      ⟨hlo0, Finset.card_erase_le.trans hS_hi⟩ hle
      (fun hb => match hlt' hb with | ⟨_, hbad, _⟩ => hbad)
      (fun j hj => (Nat.lt_or_eq_of_le hle).elim
        (fun hb => match hlt' hb with | ⟨_, _, hmin⟩ => hmin j hj)
        (fun hr => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hj.trans_eq hr))).elim (heq hr j)
          (fun hjd => hjd ▸ not_hasBadSeedOn_delete_depth hwfp.goodSeeds z))),
      fun hb => (hlt' hb).1⟩

/-! ## Section 3: Non-Vacuity Witness -/

/-- Canonical `ValidRegime` instantiation witness (reusing `Ops.exists_validRegime_three_le_depth`)
certifying unconditionally that `realizes_checkDeletePathGoodGen`, the `DelCheckEnv` (`62`) and
`DelCheckArgs` (`64`) encoding widths, `3 ≤ (canonicalSchedule h).depth`, and `Fits w U` hold with
concrete real and sentinel keys, and instantiating `checkDeletePathGood_spec` on both `tag = 0`
(`embedReal 0`) and `tag = 1` (`sentinelKey 0`). The `checkDeletePathGood_spec` conclusions are
conditional on a pre-state satisfying the frontier bound, `Memory.WellFormed`, `TreeMemRep`,
`WellFormedPadded`, key membership in `P.paddedDom d`, and the post-deletion lower root cardinality
bound `P.nLow 0 ≤ ((P.paddedDom d).erase z).card`, since full `TreeMemRep` initialization is not
constructed in this module. -/
private example :
    Realizes .exact checkDeletePathGoodGenProg WordEncoding.encode WordEncoding.encode
      CheckDeletePathGoodPre (fun _ _ => 0) ∧
    WordEncoding.width DelCheckEnv = 62 ∧ WordEncoding.width DelCheckArgs = 64 ∧
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let env := delCheckEnvOf h w base
      3 ≤ P.depth ∧ Fits w U ∧
      ∃ (zr zs : Fin P.paddedUniv),
        zr.val = 0 ∧ zs.val = U ∧
        ∀ scheme st d storeLvl padCard s,
          base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
          TreeMemRep h w base scheme st padCard s.mem →
          st.WellFormedPadded scheme d storeLvl →
          (zr ∈ P.paddedDom d → P.nLow 0 ≤ ((P.paddedDom d).erase zr).card →
            let arg : DelCheckArgs := ⟨env, 0, 0⟩
            CheckDeletePathGoodPre w arg s ∧
            Memory.FramedTriple w s (checkDeletePathGoodGenProg arg)
              (checkDeletePathGoodCost P) (Set.Ico base (base + scratchWords P w))
              (CheckDeletePathGoodPost h w base padCard scheme st ((P.paddedDom d).erase zr) s)) ∧
          (zs ∈ P.paddedDom d → P.nLow 0 ≤ ((P.paddedDom d).erase zs).card →
            let arg : DelCheckArgs := ⟨env, 1, 0⟩
            CheckDeletePathGoodPre w arg s ∧
            Memory.FramedTriple w s (checkDeletePathGoodGenProg arg)
              (checkDeletePathGoodCost P) (Set.Ico base (base + scratchWords P w))
              (CheckDeletePathGoodPost h w base padCard scheme st
                ((P.paddedDom d).erase zs) s)) := by
  obtain ⟨L, h, h3⟩ := exists_validRegime_three_le_depth
  have hfitU : Fits (2 * L + 1) (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  let P := canonicalSchedule h
  let zr : Fin P.paddedUniv :=
    P.embedReal ⟨0, (Nat.two_pow_pos (2 * L)).trans_eq (canonicalSchedule_univ h).symm⟩
  let zs : Fin P.paddedUniv :=
    P.sentinelKey ⟨0, (Nat.two_pow_pos L).trans_eq (canonicalSchedule_cap h).symm⟩
  exact ⟨realizes_checkDeletePathGoodGen, rfl, rfl,
    2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L + 1, 0, h, h3, hfitU, zr, zs, rfl,
    canonicalSchedule_univ h, fun _ _ _ _ _ _ hfr hwf hrep hwfp =>
      ⟨checkDeletePathGood_spec hfitU hfr hwf hrep hwfp zr (Or.inl ⟨rfl, Nat.two_pow_pos _, rfl⟩),
        checkDeletePathGood_spec hfitU hfr hwf hrep hwfp zs
          (Or.inr ⟨rfl, Nat.two_pow_pos _, canonicalSchedule_univ h⟩)⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck

end
