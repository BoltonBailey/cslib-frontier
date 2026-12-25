/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps.NodeOps
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck.Delete
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Insertion-Path Scratch Staging and Backward Collision Walk (`PathCheck.InsertWalk`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3 and 5.5). Provides the staged-path scratch writer, pure collision-propagation and
rehash-budget lemmas, and early-exit backward collision walk consumed by `PathCheck.Insert` when
dispatching between normal insertion (Section 5.3) and rehashing (Section 5.5, Algorithm 4):

1. **Edge-cost peak, budget, and collision propagation (`maxEdgeCost`, `edgeCost_le_maxEdgeCost`,
   `sq_diff_le_nFloor`, `SameNodeId`, `SameNodeId.mono_up`)**: defines the peak single-edge routing
   and ID-compression cost across `0 ≤ j < depth`, proves `(depth - ℓ₀ + 1) ^ 2 ≤ nFloor ℓ₀` so
   quadratic backward walks are absorbed into a level-`ℓ₀` subtree rehash, and proves that
   `(nodeAt, idAt)` agreement propagates downward independently of quotients.
2. **Path-pair scratch staging (`InsPathOk`, `insWritePathPairGenProg`, `InsWritePathPairPre`,
   `insWritePathPair_spec`)**: because `idBits ℓ ≤ descFieldBits P` for every `1 ≤ ℓ ≤ depth`
   (`canonical_idBits_le_descFieldBits`), stages both `nodeAt m x` and `idAt m x` in fields `0` and
   `1` of level `m` inside `workPathOffOf P` via `DeleteOps.writeWorkPathFieldGenProg` (reusing
   `Ops.NodeKeySubArgs`, `WorkPathFieldPre`, `workPathBitOff_bounds`, `workPathBitOff_disjoint`,
   and `treeMemRep_of_workPath_write`; `cost ≤ 8`, no extra `workRadixArrOff` register or `V`
   bound).
3. **Early-exit backward collision walk (`CollWalkArgs`, `collWalkGenProg`, `CollWalkPre`,
   `realizes_collWalkGen`, `collWalk_spec`)**: given a colliding active key `y` at level `m ≥ 1`
   and staged `(nodeAt j x, idAt j x)` for `1 ≤ j ≤ m - 1`, steps backward with
   `stepGlobalCoordInvGenProg` and `DeleteOps.readWorkPathFieldGenProg` via `boundedWhile`,
   stopping immediately on the first mismatch or at level `1` (`0` iterations when `m = 1`),
   returning the exact minimum colliding level `r ∈ [lim, m]` in at most
   `(m - lim + 1) * (maxEdgeCost P + 100)` memory calls (`0` `rand` calls, modifying only the
   trinomial scratch buffer, under `U ≤ 2 ^ w` with no upper bound on `V`).

## Main definitions

* `PathCheck.maxEdgeCost`: peak single-edge `routerRoundCostBound + idCompressorCostBound` across
  `0 ≤ j < P.depth`.
* `PathCheck.SameNodeId`: agreement of `x` and `y` on `(nodeAt j, idAt j)` at a valid level
  `1 ≤ j ≤ P.depth`.
* `PathCheck.InsPathOk`: invariant asserting that `(nodeAt j x, idAt j x)` is staged in
  `workPathOffOf P` at `workPathBitOff` fields `0` and `1` for all `1 ≤ j ≤ m`.
* `PathCheck.insWritePathPairGenProg`, `PathCheck.InsWritePathPairPre`: `cost ≤ 8` path-pair writer
  (taking `NodeKeySubArgs`) and its safety domain.
* `PathCheck.CollWalkArgs`, `PathCheck.encCollWalkArgs`: `48`-word argument record
  `(env, level, coord)` and its faithful register encoding.
* `PathCheck.collWalkGenProg`, `PathCheck.CollWalkPre`: early-exit backward collision walk and its
  safety domain.

## Main results

* `PathCheck.edgeCost_le_maxEdgeCost`, `PathCheck.sq_diff_le_nFloor`,
  `PathCheck.SameNodeId.mono_up`: per-edge bound against `maxEdgeCost`, quadratic walk budget
  `(depth - ℓ₀ + 1) ^ 2 ≤ nFloor ℓ₀`, and downward propagation of `SameNodeId`.
* `PathCheck.readBitsAt_of_scratch_modifies`: preservation of `readBitsAt` on any pre-forest
  bitstream slice (`off + width ≤ forestBitOffOf P`) across scratch-only modifications.
* `PathCheck.InsPathOk.zero`, `PathCheck.InsPathOk.of_read_ge_workPath`,
  `PathCheck.InsPathOk.of_scratch_modifies`: base case and frame-preservation rules for
  `InsPathOk`.
* `PathCheck.canonical_pathField_write`: canonical single-field `writeWorkPathFieldGenProg`
  specification (`cost ≤ 4`) with `CanonicalCoordPost`, read-back, and disjoint-slot preservation.
* `PathCheck.realizes_insWritePathPairGen`, `PathCheck.insWritePathPair_spec`: `Realizes .exact`
  (`work = 0`) certificate and canonical `Memory.FramedTriple` (`cost ≤ 8`) specification for
  `insWritePathPairGenProg`.
* `PathCheck.realizes_collWalkGen`, `PathCheck.collWalk_spec`: `Realizes .exact` (`work = 0`)
  certificate and canonical `Memory.FramedTriple` specification for `collWalkGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

/-! ## Section 1: Edge-Cost Peak, Walk Budget, and Collision Propagation -/

/-- Peak single-edge routing plus ID-compression memory-cost bound across `0 ≤ j < P.depth`. -/
@[expose] def maxEdgeCost (P : TreeSchedule) : ℕ :=
  (Finset.range P.depth).sup fun j =>
    routerRoundCostBound P j P.cap + idCompressorCostBound P (j + 1) P.cap

/-- Every edge `j < P.depth` has routing plus ID-compression cost at most `maxEdgeCost P`. -/
theorem edgeCost_le_maxEdgeCost (P : TreeSchedule) {j : ℕ} (hj : j < P.depth) :
    routerRoundCostBound P j P.cap + idCompressorCostBound P (j + 1) P.cap ≤ maxEdgeCost P :=
  Finset.le_sup (f := fun j =>
    routerRoundCostBound P j P.cap + idCompressorCostBound P (j + 1) P.cap)
    (Finset.mem_range.mpr hj)

/-- Across `canonicalSchedule h`, `(depth - ℓ₀ + 1) ^ 2 ≤ nFloor ℓ₀` for every `ℓ₀ ≤ depth`,
absorbing the quadratic backward collision-walk count into the level-`ℓ₀` subtree rehash budget. -/
theorem sq_diff_le_nFloor {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    ((canonicalSchedule h).depth - ℓ₀ + 1) ^ 2 ≤ (canonicalSchedule h).nFloor ℓ₀ := by
  let P := canonicalSchedule h
  have hpow : ∀ t ℓ, ℓ + t = P.depth → 2 ^ t * P.nFloor P.depth ≤ P.nFloor ℓ := by
    intro t
    induction t with
    | zero =>
      intro ℓ hsum
      rw [Nat.add_zero] at hsum
      subst hsum
      rw [pow_zero, one_mul]
    | succ t ih =>
      intro ℓ hsum
      have hlt : ℓ < P.depth := hsum ▸ Nat.add_le_add_left (Nat.succ_pos t) ℓ
      have h2 : 2 ≤ 2 ^ P.branchBits ℓ :=
        (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (P.branchBits_pos ℓ hlt))
      rw [pow_succ', Nat.mul_assoc]
      exact (Nat.mul_le_mul h2 (ih (ℓ + 1) ((Nat.add_right_comm ℓ 1 t).trans hsum))).trans
        (P.nFloor_step_le ℓ hlt)
  have h16 : 2 ^ 4 ≤ P.nFloor P.depth :=
    (by decide : 2 ^ 4 ≤ 256 ^ 9).trans (nFloor_ge_pow_256 h le_rfl)
  have hsq : (P.depth - ℓ₀ + 1) ^ 2 ≤ 2 ^ (P.depth - ℓ₀) * 2 ^ 4 :=
    ((Nat.pow_le_pow_left (Nat.add_le_add_left (by decide : 1 ≤ 4) _) 2).trans
      (Nat.sq_le_two_pow (Nat.le_add_left 4 _))).trans_eq (Nat.pow_add 2 _ 4)
  exact hsq.trans ((Nat.mul_le_mul_left _ h16).trans
    (hpow (P.depth - ℓ₀) ℓ₀ (Nat.add_sub_of_le hℓ₀)))

/-- Keys `x` and `y` share both `nodeAt j` and `idAt j` at a valid level `1 ≤ j ≤ P.depth`. -/
@[expose] def SameNodeId {P : TreeSchedule} (seeds : P.SeedAssignment)
    (x y : Fin P.paddedUniv) (j : ℕ) : Prop :=
  ∃ (h1 : 1 ≤ j) (hj : j ≤ P.depth),
    seeds.nodeAt j hj y = seeds.nodeAt j hj x ∧
    seeds.idAt j h1 hj y = seeds.idAt j h1 hj x

/-- Because `stepCoordEquiv` routes and compresses `(node, id)` independently of `quot`,
`SameNodeId` propagates downward from `j` to every `k` with `j ≤ k ≤ P.depth`. -/
theorem SameNodeId.mono_up {P : TreeSchedule} {seeds : P.SeedAssignment}
    {x y : Fin P.paddedUniv} {j k : ℕ} (h : SameNodeId seeds x y j)
    (hjk : j ≤ k) (hk : k ≤ P.depth) : SameNodeId seeds x y k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction t with
  | zero => exact h
  | succ t ih =>
    have hlt : j + t < P.depth := hk
    obtain ⟨h1, _, hn, hi⟩ := ih (Nat.le_add_right j t) hlt.le
    have h1' : 1 ≤ j + t + 1 := Nat.le_succ_of_le h1
    have hpair : ((seeds.levelCoordEquiv (j + t) h1 hlt.le y).node,
          (seeds.levelCoordEquiv (j + t) h1 hlt.le y).id) =
        ((seeds.levelCoordEquiv (j + t) h1 hlt.le x).node,
          (seeds.levelCoordEquiv (j + t) h1 hlt.le x).id) :=
      Prod.ext ((seeds.levelCoordEquiv_node h1 hlt.le y).trans
        (hn.trans (seeds.levelCoordEquiv_node h1 hlt.le x).symm)) hi
    rcases hpr : seeds.primSuccToIdRemEquiv h1 hlt (seeds.routeIdToPrimEquiv h1 hlt
        ((seeds.levelCoordEquiv (j + t) h1 hlt.le x).node,
          (seeds.levelCoordEquiv (j + t) h1 hlt.le x).id)) with ⟨_, _, _⟩
    change SameNodeId seeds x y (j + t + 1)
    refine ⟨h1', hk, ?_, ?_⟩
    · rw [← seeds.levelCoordEquiv_node h1' hk y, ← seeds.levelCoordEquiv_node h1' hk x]
      simp only [seeds.levelCoordEquiv_succ h1 hlt, Equiv.trans_apply,
        seeds.stepCoordEquiv_apply, hpair, hpr]
    · dsimp only [TreeSchedule.SeedAssignment.idAt]
      simp only [seeds.levelCoordEquiv_succ h1 hlt, Equiv.trans_apply,
        seeds.stepCoordEquiv_apply, hpair, hpr]

/-! ## Section 2: Path-Pair Scratch Writer and Backward-Walk Programs -/

/-- Stage `(a.node, a.key)` into fields `0` and `1` of level `a.level` inside `workPathOffOf P`
via `DeleteOps.writeWorkPathFieldGenProg` (`cost ≤ 8`). -/
def insWritePathPairGenProg (a : NodeKeySubArgs) : Memory.Prog Unit := do
  writeWorkPathFieldGenProg (⟨a.env, a.level, 0⟩, a.node)
  writeWorkPathFieldGenProg (⟨a.env, a.level, 1⟩, a.key)

/-- Safety domain for `insWritePathPairGenProg`: `DeleteOps.WorkPathFieldPre` on fields `0` and `1`
of level `a.level`. -/
def InsWritePathPairPre (w : ℕ) (a : NodeKeySubArgs) (s : Memory.State) : Prop :=
  WorkPathFieldPre w ⟨a.env, a.level, 0⟩ s ∧ WorkPathFieldPre w ⟨a.env, a.level, 1⟩ s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`insWritePathPairGenProg`. -/
theorem realizes_insWritePathPairGen :
    Realizes .exact insWritePathPairGenProg WordEncoding.encode WordEncoding.encode
      InsWritePathPairPre (fun _ _ => 0) := by
  realize [realizes_writeWorkPathFieldGen]
  all_goals
    obtain ⟨h0, h1⟩ := h
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt h0.three_le_w))
    dsimp only [Fits] at *
    try rw [clientState_writeWorkPathFieldGenProg]
    first
    | exact h0
    | exact ⟨h1.three_le_w, h1.fieldBits_pos, h1.level_le_depth, h1.field_lt_four, h1.fit_off,
        h1.access⟩
    | omega

/-- `48`-word argument record `(env, level, coord)` for `collWalkGenProg`. -/
structure CollWalkArgs where
  /-- Sub-root query and routing environment (`44` words). -/
  env : SubQueryEnv
  /-- Starting collision level `m` (`1 ≤ m ≤ depth`). -/
  level : ℕ
  /-- Colliding key's routed `LevelCoordWord` at `level`. -/
  coord : LevelCoordWord
  deriving DecidableEq

/-- Faithful `48`-word register encoding of `CollWalkArgs`. -/
word_enc_structure encCollWalkArgs : CollWalkArgs where
  env : encSubQueryEnv, level : wordWords, coord : encLevelCoordWord

instance : WordEncoding CollWalkArgs := ⟨48, encCollWalkArgs⟩

private structure CollWalkState where
  active : ℕ
  one : ℕ
  lvl : ℕ
  coord : LevelCoordWord
  deriving DecidableEq

private word_enc_structure encCollWalkState : CollWalkState where
  active : wordWords, one : wordWords, lvl : wordWords, coord : encLevelCoordWord

private instance : WordEncoding CollWalkState := ⟨6, encCollWalkState⟩

private def collWalkGuard (_ : SubQueryEnv) (st : CollWalkState) : Prop :=
  st.active = st.one

private instance (env : SubQueryEnv) (st : CollWalkState) : Decidable (collWalkGuard env st) :=
  inferInstanceAs (Decidable (st.active = st.one))

private def collWalkStepGenProg : SubQueryEnv × CollWalkState → Memory.Prog CollWalkState
  | (env, st) => do
    let prev := st.lvl - 1
    let cP ← stepGlobalCoordInvGenProg ⟨env.descEnv, prev, st.coord⟩
    let uX ← readWorkPathFieldGenProg ⟨env.ns, prev, 0⟩
    let idX ← readWorkPathFieldGenProg ⟨env.ns, prev, 1⟩
    if cP.node = uX then
      if cP.id = idX then
        pure ⟨if prev = 1 then 0 else 1, st.one, prev, cP⟩
      else
        pure ⟨0, st.one, st.lvl, st.coord⟩
    else
      pure ⟨0, st.one, st.lvl, st.coord⟩

private structure CollWalkStepPre (w : ℕ) (p : SubQueryEnv × CollWalkState)
    (s : Memory.State) : Prop where
  two_le_lvl : 2 ≤ p.2.lvl
  step_pre : StepGlobalCoordInvPre w ⟨p.1.descEnv, p.2.lvl - 1, p.2.coord⟩ s
  read_node :
    let s₁ := (Memory.spec 0).clientState s
      (stepGlobalCoordInvGenProg ⟨p.1.descEnv, p.2.lvl - 1, p.2.coord⟩)
    WorkPathFieldPre w ⟨p.1.ns, p.2.lvl - 1, 0⟩ s₁
  read_id :
    let s₁ := (Memory.spec 0).clientState s
      (stepGlobalCoordInvGenProg ⟨p.1.descEnv, p.2.lvl - 1, p.2.coord⟩)
    WorkPathFieldPre w ⟨p.1.ns, p.2.lvl - 1, 1⟩ s₁

private theorem realizes_collWalkStepGen :
    Realizes .exact collWalkStepGenProg
      (WordEncoding.encode (α := SubQueryEnv × CollWalkState))
      (WordEncoding.encode (α := CollWalkState))
      CollWalkStepPre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordInvGen, realizes_readWorkPathFieldGen]
  all_goals
    rcases d with ⟨env, st⟩
    obtain ⟨h2l, hsp, hrn, hri⟩ := h
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt hrn.three_le_w))
    dsimp only [Fits] at *
    try rw [clientState_readWorkPathFieldGenProg]
    first
    | exact hsp
    | exact hrn
    | exact hri
    | omega

private def collWalkLoopGenProg : SubQueryEnv × CollWalkState → Memory.Prog CollWalkState :=
  fun (env, st) => boundedWhile collWalkGuard collWalkStepGenProg env st.lvl st

private theorem realizes_collWalkLoopGen :
    Realizes .exact collWalkLoopGenProg
      (WordEncoding.encode (α := SubQueryEnv × CollWalkState))
      (WordEncoding.encode (α := CollWalkState))
      (fun w (env, st) s =>
        whileSafe collWalkGuard collWalkStepGenProg CollWalkStepPre w env st.lvl st s)
      (fun _ _ => 0) := by
  let c : Cond (WordEncoding.width SubQueryEnv + WordEncoding.width CollWalkState) :=
    Cond.eq (Fin.natAdd (WordEncoding.width SubQueryEnv) 0)
      (Fin.natAdd (WordEncoding.width SubQueryEnv) 1)
  have hcond (env : SubQueryEnv) (st : CollWalkState) :
      Realization.test c (appendWords (WordEncoding.encode (α := SubQueryEnv))
        (WordEncoding.encode (α := CollWalkState)) (env, st)) ↔ collWalkGuard env st := by
    simp only [c, Realization.test, Cond.holds_eq, appendWords, Function.Embedding.trans_apply,
      Function.Embedding.coe_prodMap, Prod.map_apply, Equiv.coe_toEmbedding, Fin.appendEquiv,
      Equiv.coe_fn_mk, Fin.append_right]
    exact iff_of_eq (congrArg₂ Eq (encCollWalkState_coord_0 st) (encCollWalkState_coord_1 st))
  refine ((Realizes.while₀ (WordEncoding.encode (α := SubQueryEnv))
    (WordEncoding.encode (α := CollWalkState)) c (fun (_, st) => st.lvl)
    realizes_collWalkStepGen fun ⟨env, st⟩ s => ?_).congr
    fun ⟨env, st⟩ => boundedWhile_congr _ _ (hcond env) (fun _ => rfl) st.lvl st).consequence
    (fun _ ⟨env, st⟩ _ _ _ hs => whileSafe_imp _ _ (fun a => (hcond env a).symm)
      (fun _ => rfl) (fun _ _ _ hp => hp) hs) (fun _ _ => le_rfl)
  dsimp only [collWalkStepGenProg]
  prog_cost [memoryCost_readWorkPathFieldGenProg]

/-- Early-exit backward collision walk ([LiLiangYuZhou2024, Sections 5.3 and 5.5]): starting from a
colliding key's coordinate `a.coord` at level `a.level ≥ 1`, returns `1` immediately when
`a.level = 1` and otherwise repeatedly inverts one edge and compares `(node, id)` against the
staged `workPathOffOf P` fields `0` and `1`, stopping on the first mismatch or at level `1` to
return the minimum colliding level (`0` `rand` calls). -/
def collWalkGenProg (a : CollWalkArgs) : Memory.Prog ℕ := do
  let res ← collWalkLoopGenProg (a.env, ⟨if a.level = 1 then 0 else 1, 1, a.level, a.coord⟩)
  pure res.lvl

/-- Safety domain for `collWalkGenProg`: `1 ≤ w` and `whileSafe` for the backward walk with cutoff
`a.level` (starting inactive at `a.level = 1`, active otherwise). -/
def CollWalkPre (w : ℕ) (a : CollWalkArgs) (s : Memory.State) : Prop :=
  1 ≤ w ∧ whileSafe collWalkGuard collWalkStepGenProg CollWalkStepPre w a.env a.level
    ⟨if a.level = 1 then 0 else 1, 1, a.level, a.coord⟩ s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `collWalkGenProg`. -/
theorem realizes_collWalkGen :
    Realizes .exact collWalkGenProg WordEncoding.encode WordEncoding.encode
      CollWalkPre (fun _ _ => 0) := by
  realize [realizes_collWalkLoopGen]
  all_goals
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.mp h.1)
    dsimp only [Fits] at *
    first
    | exact h.2
    | omega

/-! ## Section 3: Staged-Path Invariant and `insWritePathPair_spec` -/

/-- Staged `(nodeAt j x, idAt j x)` invariant in `workPathOffOf P` across levels `1 ≤ j ≤ m`:
each level `j` stores `nodeAt j x` in `workPathBitOff` field `0` and `idAt j x` in field `1`. -/
@[expose] def InsPathOk {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (x : Fin (canonicalSchedule h).paddedUniv)
    (m : ℕ) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  let ns := nodeSubEnvOf tl
  ∀ (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ P.depth), j ≤ m →
    readBitsAt tl.mm.streamBase (workPathBitOff ns j 0) (descFieldBits P) w mem =
      (seeds.nodeAt j hj x).val ∧
    readBitsAt tl.mm.streamBase (workPathBitOff ns j 1) (descFieldBits P) w mem =
      (seeds.idAt j h1 hj x).val

/-- `InsPathOk` holds vacuously for `m = 0` in every memory. -/
theorem InsPathOk.zero {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (seeds : (canonicalSchedule h).SeedAssignment) (x : Fin (canonicalSchedule h).paddedUniv)
    (mem : ℕ → ℕ) : InsPathOk h w base seeds x 0 mem :=
  fun _ h1 _ h0 => absurd (h1.trans h0) (Nat.not_succ_le_zero 0)

/-- Any memory update preserving bitstream reads at or above `workPathOffOf P` preserves
`InsPathOk`. -/
theorem InsPathOk.of_read_ge_workPath {U V n R p_min q_min p_max q_max w base m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {x : Fin (canonicalSchedule h).paddedUniv}
    {mem mem' : ℕ → ℕ} (hpath : InsPathOk h w base seeds x m mem)
    (hread : ∀ off width, workPathOffOf (canonicalSchedule h) ≤ off →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    InsPathOk h w base seeds x m mem' :=
  fun j h1 hj hjm =>
    let ⟨hu, hi⟩ := hpath j h1 hj hjm
    ⟨(hread _ _ (workPathBitOff_bounds h w base hj (fld := 0) (by decide)).1).trans hu,
      (hread _ _ (workPathBitOff_bounds h w base hj (fld := 1) (by decide)).1).trans hi⟩

/-- Any transition modifying only the trinomial scratch buffer
`Set.Ico base (base + scratchWords P w)` preserves `readBitsAt` on every pre-forest bitstream slice
with `off + width ≤ forestBitOffOf P` (in particular every slice inside
`[workPathOffOf P, forestBitOffOf P)`). -/
theorem readBitsAt_of_scratch_modifies {U V n R p_min q_min p_max q_max w base off width : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s t : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hmod : Memory.Modifies (Set.Ico base (base + scratchWords (canonicalSchedule h) w)) s t)
    (hhi : off + width ≤ forestBitOffOf (canonicalSchedule h)) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem :=
  let ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  readBitsAt_congr_of_add_le (hfb1.trans hfbw) hhi fun a ha1 ha2 =>
    hmod.2 a (ha2.trans_le (canonical_forest_frontier hfr))
      fun hc => Nat.not_lt.mpr ((Nat.le_add_right _ _).trans ha1) (Set.mem_Ico.mp hc).2

/-- Any transition modifying only the trinomial scratch buffer
`Set.Ico base (base + scratchWords P w)` preserves `InsPathOk`. -/
theorem InsPathOk.of_scratch_modifies {U V n R p_min q_min p_max q_max w base m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {x : Fin (canonicalSchedule h).paddedUniv}
    {s t : Memory.State} (hpath : InsPathOk h w base seeds x m s.mem)
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hmod : Memory.Modifies (Set.Ico base (base + scratchWords (canonicalSchedule h) w)) s t) :
    InsPathOk h w base seeds x m t.mem := fun j h1 hj hjm =>
  let ⟨hu, hi⟩ := hpath j h1 hj hjm
  let ⟨_, hhi0, hrf0⟩ := workPathBitOff_bounds h w base hj (fld := 0) (by decide)
  let ⟨_, hhi1, hrf1⟩ := workPathBitOff_bounds h w base hj (fld := 1) (by decide)
  ⟨(readBitsAt_of_scratch_modifies hU hfr hmod (hhi0.trans hrf0)).trans hu,
    (readBitsAt_of_scratch_modifies hU hfr hmod (hhi1.trans hrf1)).trans hi⟩

/-- Canonical single-field write specification for `DeleteOps.writeWorkPathFieldGenProg`: writing
`val < 2 ^ descFieldBits P` to field `fld < 4` at level `m ≤ P.depth` satisfies
`WorkPathFieldPre`, runs in at most `4` memory calls inside the pre-forest bitstream slice with
exact post-state `s'`, preserves `CanonicalCoordPost`, reads back `val` at `(m, fld)`, and
preserves every other slot `(j, f)` with `f < 4` under `U ≤ 2 ^ w` (no upper bound on `V`). -/
theorem canonical_pathField_write
    {U V n R p_min q_min p_max q_max w base padCard m fld val : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hm : m ≤ (canonicalSchedule h).depth) (hfld : fld < 4)
    (hval : val < 2 ^ descFieldBits (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let ns := nodeSubEnvOf tl
    let s' : Memory.State :=
      { mem := writeBitsAt tl.mm.streamBase (workPathBitOff ns m fld) (descFieldBits P) w s.mem val
        frontier := s.frontier }
    WorkPathFieldPre w ⟨ns, m, fld⟩ s ∧
    Memory.FramedTriple w s (writeWorkPathFieldGenProg (⟨ns, m, fld⟩, val)) 4
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun r t => r = () ∧ t = s') ∧
    CanonicalCoordPost h w base padCard scheme st s () () s' ∧
    readBitsAt tl.mm.streamBase (workPathBitOff ns m fld) (descFieldBits P) w s'.mem = val ∧
    ∀ j f, f < 4 → (m ≠ j ∨ fld ≠ f) →
      readBitsAt tl.mm.streamBase (workPathBitOff ns j f) (descFieldBits P) w s'.mem =
        readBitsAt tl.mm.streamBase (workPathBitOff ns j f) (descFieldBits P) w s.mem := by
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨hlo, hhi, hrf⟩ := workPathBitOff_bounds h w base hm hfld
  obtain ⟨hpre, hft⟩ := writeWorkPathField_spec hU hfr hwf hm hfld val
  obtain ⟨hrep', hpot'⟩ := treeMemRep_of_workPath_write (val := val) hU hrep
    ((Nat.le_add_right _ _).trans hlo) (hhi.trans hrf)
  exact ⟨hpre, hft.mono le_rfl fun _ _ ht => ⟨rfl, ht⟩,
    ⟨rfl, rfl, hwf.writeBitsAt hfbw val, hrep', hpot'⟩,
    readBitsAt_writeBitsAt_self _ _ _ _ _ hval,
    fun _ _ hf hne => readBitsAt_writeBitsAt_of_disjoint (hfb1.trans hfbw)
      (workPathBitOff_disjoint (nodeSubEnvOf (canonicalTreeLayout h w base)) hfld hf hne) _ _⟩

/-- Canonical specification for `insWritePathPairGenProg`: stages `x`'s level-`m` `(node, id)` pair
into `workPathOffOf P` fields `0` and `1`, extending `InsPathOk` from `m - 1` to `m` in at most `8`
memory calls inside the pre-forest bitstream slice while preserving `TreeMemRep` and `rootForestPot`
under `U ≤ 2 ^ w` (no upper bound on `V`). -/
theorem insWritePathPair_spec
    {U V n R p_min q_min p_max q_max w base padCard m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (h1 : 1 ≤ m) (hm : m ≤ (canonicalSchedule h).depth)
    (hpath : InsPathOk h w base st.seeds x (m - 1) s.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cm := st.seeds.levelCoordEquiv m h1 hm x
    let arg : NodeKeySubArgs := ⟨nodeSubEnvOf tl, m, cm.node.val, cm.id.val⟩
    InsWritePathPairPre w arg s ∧
    Memory.FramedTriple w s (insWritePathPairGenProg arg) 8
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun _ t =>
        CanonicalCoordPost h w base padCard scheme st s () () t ∧
        InsPathOk h w base st.seeds x m t.mem) := by
  intro P tl cm arg
  have hfr_st := canonical_forest_frontier hfr
  have hu_lt : cm.node.val < 2 ^ descFieldBits P :=
    (cm.node.isLt.trans_le ((P.numNodes_le_cap hm).trans_eq (canonicalSchedule_cap h))).trans_le
      (((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ).trans
        ((canonicalSchedule_univ h).symm.le.trans (Nat.le_pow_clog Nat.one_lt_two P.univ)))
  have hid_lt : cm.id.val < 2 ^ descFieldBits P :=
    cm.id.isLt.trans_le
      (Nat.pow_le_pow_right Nat.two_pos (canonical_idBits_le_descFieldBits h h1 hm).2)
  obtain ⟨hwp0, hw0, hp0, hs0, hd0⟩ :=
    canonical_pathField_write hU hfr_st hwf hrep hm (fld := 0) (by decide) hu_lt
  obtain ⟨hwp1, hw1, hp1, hs1, hd1⟩ :=
    canonical_pathField_write hU (hfr_st.trans_eq hp0.frontier_eq.symm) hp0.wf hp0.rep hm
      (fld := 1) (by decide) hid_lt
  refine ⟨⟨hwp0, ⟨hwp1.three_le_w, hwp1.fieldBits_pos, hwp1.level_le_depth, hwp1.field_lt_four,
      hwp1.fit_off, hwp1.access⟩⟩,
    hw0.call_eq (c₂ := 4) subset_rfl (hw1.call_eq_tail subset_rfl
      ⟨hp0.trans hp1, fun j h1j hj hjm => ?_⟩)⟩
  rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
  · obtain ⟨hu, hi⟩ := hpath j h1j hj (by omega)
    exact ⟨(hd1 j 0 (by decide) (Or.inl hlt.ne')).trans
        ((hd0 j 0 (by decide) (Or.inl hlt.ne')).trans hu),
      (hd1 j 1 (by decide) (Or.inl hlt.ne')).trans
        ((hd0 j 1 (by decide) (Or.inl hlt.ne')).trans hi)⟩
  · exact ⟨(hd1 j 0 (by decide) (Or.inr Nat.one_ne_zero)).trans
        (hs0.trans (congrArg Fin.val (st.seeds.levelCoordEquiv_node h1 hm x))), hs1⟩

/-! ## Section 4: Backward Collision-Walk Specification (`collWalk_spec`) -/

private def collWalkRank (lim : ℕ) (a : CollWalkState) : ℕ :=
  if a.active = 1 then a.lvl - lim + 1 else 0

private theorem collWalk_active_bounds {m : ℕ} (h1 : 1 ≤ m) :
    ((if m = 1 then (0 : ℕ) else 1) = 1 → 2 ≤ m) ∧
    ((if m = 1 then (0 : ℕ) else 1) ≠ 1 → ∀ j < m, ¬ 1 ≤ j) := by
  by_cases hm : m = 1
  · rw [ite_eq_left hm]
    exact ⟨fun h0 => absurd h0 Nat.zero_ne_one,
      fun _ _ hj h1j => Nat.not_lt.mpr (hm.le.trans h1j) hj⟩
  · rw [ite_eq_right hm]
    exact ⟨fun _ => Nat.lt_of_le_of_ne h1 (Ne.symm hm), fun hne => absurd rfl hne⟩

private structure CollWalkInv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState)
    (x y : Fin (canonicalSchedule h).paddedUniv) (lim m : ℕ) (s₀ : Memory.State)
    (a : CollWalkState) (t : Memory.State) : Prop where
  one_eq : a.one = 1
  lim_le : lim ≤ a.lvl
  le_m : a.lvl ≤ m
  post : CanonicalCoordPost h w base padCard scheme st s₀ () () t
  path_ok : InsPathOk h w base st.seeds x (m - 1) t.mem
  match_lvl : SameNodeId st.seeds x y a.lvl
  coord_eq : ∀ (h1 : 1 ≤ a.lvl) (hd : a.lvl ≤ (canonicalSchedule h).depth),
    a.coord = coordWordAt st y a.lvl h1 hd
  active_two : a.active = 1 → 2 ≤ a.lvl
  stopped_min : a.active ≠ 1 → ∀ j < a.lvl, ¬ SameNodeId st.seeds x y j

private theorem collWalkStep_spec
    {U V n R p_min q_min p_max q_max w base padCard lim m act one lvl : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState}
    {x y : Fin (canonicalSchedule h).paddedUniv} {s₀ t : Memory.State}
    {coord : LevelCoordWord}
    (hU : U ≤ 2 ^ w) (hfr0 : base + totalSpaceWords h w ≤ s₀.frontier)
    (hm : m ≤ (canonicalSchedule h).depth)
    (hno_below : ∀ j < lim, ¬ SameNodeId st.seeds x y j)
    (hinv : CollWalkInv h w base padCard scheme st x y lim m s₀ ⟨act, one, lvl, coord⟩ t)
    (hg : collWalkGuard (subQueryEnvOf (canonicalTreeLayout h w base)) ⟨act, one, lvl, coord⟩) :
    let P := canonicalSchedule h
    let env := subQueryEnvOf (canonicalTreeLayout h w base)
    let a : CollWalkState := ⟨act, one, lvl, coord⟩
    CollWalkStepPre w (env, a) t ∧
    Memory.FramedTriple w t (collWalkStepGenProg (env, a))
      (maxEdgeCost P + 100) (Set.Ico base (base + scratchWords P w))
      (fun a' t' =>
        CollWalkInv h w base padCard scheme st x y lim m s₀ a' t' ∧
        collWalkRank lim a' < collWalkRank lim a) := by
  dsimp only
  obtain ⟨rfl, hlim_le, hle_m, hpost, hpath, hmatch, hceq, hact2, _⟩ := hinv
  obtain rfl : act = 1 := hg
  have h2 : 2 ≤ lvl := hact2 rfl
  obtain ⟨p, rfl⟩ : ∃ p, lvl = p + 1 := ⟨lvl - 1, (Nat.sub_add_cancel (Nat.one_le_of_lt h2)).symm⟩
  have h1p : 1 ≤ p := Nat.le_of_succ_le_succ h2
  have hplt : p < (canonicalSchedule h).depth := hle_m.trans hm
  dsimp only at hlim_le hle_m hmatch hceq
  obtain rfl := hceq (Nat.succ_pos p) hplt
  let cp := st.seeds.levelCoordEquiv p h1p hplt.le y
  let cn := st.seeds.levelCoordEquiv (p + 1) (Nat.succ_pos p) hplt y
  have hfr_t := hfr0.trans_eq hpost.frontier_eq.symm
  obtain ⟨hsip, hsift⟩ := stepGlobalCoordInv_spec hU hfr_t hpost.wf hpost.rep h1p hplt cn
  rw [show (st.seeds.stepCoordEquiv h1p hplt).symm cn = cp by
    dsimp only [cn, cp]
    rw [st.seeds.levelCoordEquiv_succ h1p hplt, Equiv.trans_apply, Equiv.symm_apply_apply]] at hsift
  obtain ⟨_, s₁, _, hs1, hsi_eq, hmod, ⟨rfl, hfr1, hw1, hr1, hp1⟩⟩ := hsift.exists_eq
  have hpost' := hpost.trans (e₂ := ()) (r₂ := ()) ⟨rfl, hfr1, hw1, hr1, hp1⟩
  have hfr1_st := canonical_forest_frontier (hfr_t.trans_eq hfr1.symm)
  have hpath1 := hpath.of_scratch_modifies hU hfr_t hmod
  obtain ⟨hu_eq, hid_eq⟩ := hpath1 p h1p hplt.le (Nat.le_sub_of_add_le hle_m)
  obtain ⟨hrp0, hrf0⟩ := readWorkPathField_spec hU hfr1_st hplt.le (fld := 0) (by decide)
  obtain ⟨hrp1, hrf1⟩ := readWorkPathField_spec hU hfr1_st hplt.le (fld := 1) (by decide)
  have hedge := edgeCost_le_maxEdgeCost (canonicalSchedule h) hplt
  refine ⟨⟨h2, hsip, hs1.symm.subst (motive := WorkPathFieldPre w _) hrp0,
      hs1.symm.subst (motive := WorkPathFieldPre w _) hrp1⟩,
    FramedTriple.mono (hQ := fun _ _ => id) (hsi_eq.call_eq (c₂ := 4) subset_rfl ?_) (by omega)⟩
  refine hrf0.call_eq (c₂ := 2) (Set.empty_subset _)
    (hrf1.call_eq (c₂ := 0) (Set.empty_subset _) ?_)
  have hstop (hnm : ¬ SameNodeId st.seeds x y p) :
      CollWalkInv h w base padCard scheme st x y lim m s₀
        ⟨0, 1, p + 1, coordWordAt st y (p + 1) (Nat.succ_pos p) hplt⟩ s₁ ∧
      collWalkRank lim ⟨0, 1, p + 1, coordWordAt st y (p + 1) (Nat.succ_pos p) hplt⟩ <
        collWalkRank lim ⟨1, 1, p + 1, coordWordAt st y (p + 1) (Nat.succ_pos p) hplt⟩ :=
    ⟨⟨rfl, hlim_le, hle_m, hpost', hpath1, hmatch, fun _ _ => rfl,
        fun h0 => absurd h0 Nat.zero_ne_one,
        fun _ _ hj hs => hnm (hs.mono_up (Nat.le_of_lt_succ hj) hplt.le)⟩, by
      simp only [collWalkRank, Nat.zero_ne_one, ↓reduceIte]
      exact Nat.succ_pos _⟩
  dsimp only
  rw [hu_eq, hid_eq]
  by_cases hnu : cp.node.val = (st.seeds.nodeAt p hplt.le x).val
  · rw [ite_eq_left hnu]
    by_cases hiu : cp.id.val = (st.seeds.idAt p h1p hplt.le x).val
    · rw [ite_eq_left hiu]
      have hmp : SameNodeId st.seeds x y p := ⟨h1p, hplt.le,
        (st.seeds.levelCoordEquiv_node h1p hplt.le y).symm.trans (Fin.ext hnu), Fin.ext hiu⟩
      have hlimp : lim ≤ p := Nat.le_of_not_lt fun hlt => hno_below p hlt hmp
      framed_triple_step
      refine ⟨⟨rfl, hlimp, Nat.le_of_succ_le hle_m, hpost', hpath1, hmp,
        fun _ _ => rfl, (collWalk_active_bounds h1p).1,
        fun ha j hj ⟨h1j, _⟩ => (collWalk_active_bounds h1p).2 ha j hj h1j⟩, ?_⟩
      simp only [collWalkRank, ↓reduceIte]
      split_ifs <;> omega
    · rw [ite_eq_right hiu]
      exact FramedTriple.pure (hstop fun ⟨_, _, _, hi⟩ => hiu (congrArg Fin.val hi))
  · rw [ite_eq_right hnu]
    exact FramedTriple.pure (hstop fun ⟨_, _, hn, _⟩ =>
      hnu (congrArg Fin.val ((st.seeds.levelCoordEquiv_node h1p hplt.le y).trans hn)))

/-- Canonical specification for `collWalkGenProg` ([LiLiangYuZhou2024, Sections 5.3 and 5.5]):
starting at level `m` (`1 ≤ lim ≤ m ≤ depth`) where `x` and `y` satisfy `SameNodeId` and no level
below `lim` does, returns the exact minimum colliding level `r ∈ [lim, m]` in at most
`(m - lim + 1) * (maxEdgeCost P + 100)` memory calls, modifying only the trinomial scratch buffer
and preserving `TreeMemRep` and `rootForestPot` under `U ≤ 2 ^ w` (no upper bound on `V`). -/
theorem collWalk_spec
    {U V n R p_min q_min p_max q_max w base padCard lim m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    {x y : Fin (canonicalSchedule h).paddedUniv} {coord : LevelCoordWord}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hm : m ≤ (canonicalSchedule h).depth)
    (hlim1 : 1 ≤ lim) (hlimm : lim ≤ m)
    (hpath : InsPathOk h w base st.seeds x (m - 1) s.mem)
    (hmatch : SameNodeId st.seeds x y m)
    (hno_below : ∀ j < lim, ¬ SameNodeId st.seeds x y j)
    (hcoord : coord = coordWordAt st y m (hlim1.trans hlimm) hm) :
    let P := canonicalSchedule h
    let arg : CollWalkArgs := ⟨subQueryEnvOf (canonicalTreeLayout h w base), m, coord⟩
    CollWalkPre w arg s ∧
    Memory.FramedTriple w s (collWalkGenProg arg)
      ((m - lim + 1) * (maxEdgeCost P + 100))
      (Set.Ico base (base + scratchWords P w))
      (fun r t =>
        CanonicalCoordPost h w base padCard scheme st s () () t ∧
        lim ≤ r ∧ r ≤ m ∧
        SameNodeId st.seeds x y r ∧
        ∀ j < r, ¬ SameNodeId st.seeds x y j) := by
  subst hcoord
  intro P arg
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  let env := subQueryEnvOf (canonicalTreeLayout h w base)
  let init : CollWalkState :=
    ⟨if m = 1 then 0 else 1, 1, m, coordWordAt st y m (hlim1.trans hlimm) hm⟩
  obtain ⟨hsafe, hv, hstop, hinv, hmod, hmc⟩ := boundedWhile_spec collWalkGuard collWalkStepGenProg
    CollWalkStepPre w env (maxEdgeCost P + 100)
    (CollWalkInv h w base padCard scheme st x y lim m s) (fun a _ => collWalkRank lim a)
    (Set.Ico base (base + scratchWords P w))
    (fun a _ hi hr hg => by
      dsimp only [collWalkRank, collWalkGuard] at hr hg
      rw [ite_eq_left (hg.trans hi.one_eq)] at hr
      exact Nat.succ_ne_zero _ hr)
    (fun ⟨_, _, _, _⟩ _ hi hg => by
      obtain ⟨hsp, hft⟩ := collWalkStep_spec hU hfr hm hno_below hi hg
      obtain ⟨hv', hc', hm', hi', hr'⟩ := framedTriple_iff_realization.mp hft
      exact ⟨hsp, hv', hc', hm', hi', hr'⟩)
    m init s
    ⟨rfl, hlimm, le_rfl, ⟨rfl, rfl, hwf, hrep, rfl⟩, hpath, hmatch, fun _ _ => rfl,
      (collWalk_active_bounds (hlim1.trans hlimm)).1,
      fun ha j hj ⟨h1j, _⟩ => (collWalk_active_bounds (hlim1.trans hlimm)).2 ha j hj h1j⟩
    (by
      dsimp only [collWalkRank, init]
      split_ifs <;> omega)
  dsimp only [collWalkRank, init] at hmc
  rw [Nat.mul_comm] at hmc
  have hlp : Memory.FramedTriple w s (collWalkLoopGenProg (env, init))
      ((m - lim + 1) * (maxEdgeCost P + 100)) (Set.Ico base (base + scratchWords P w))
      (fun r t => CanonicalCoordPost h w base padCard scheme st s () () t ∧
        lim ≤ r.lvl ∧ r.lvl ≤ m ∧ SameNodeId st.seeds x y r.lvl ∧
        ∀ j < r.lvl, ¬ SameNodeId st.seeds x y j) :=
    framedTriple_iff_realization.mpr ⟨hv, hmc.trans (Nat.mul_le_mul_right _ (by
        split_ifs <;> (first | exact le_rfl | exact Nat.zero_le _))),
      hmod, hinv.post, hinv.lim_le, hinv.le_m,
      hinv.match_lvl, hinv.stopped_min fun ha => hstop (ha.trans hinv.one_eq.symm)⟩
  exact ⟨⟨hfb1.trans hfbw, hsafe⟩,
    hlp.call (c₂ := 0) subset_rfl fun _ _ hq _ => FramedTriple.pure hq⟩

/-! ## Section 5: Non-Vacuity Witness -/

/-- Canonical `ValidRegime` `Memory.Prog`-level witness (not a compiled native Word-RAM run, reusing
`Ops.exists_validRegime_three_le_depth`). Unconditionally certifies
`realizes_insWritePathPairGen`, `realizes_collWalkGen`, `WordEncoding.width CollWalkArgs = 48`,
`3 ≤ P.depth`, `U ≤ 2 ^ w`, `sq_diff_le_nFloor` at level `1`, and — on zero memory `s₀` without
`TreeMemRep` — `Memory.WellFormed`, `InsWritePathPairPre` plus an `8`-call `insWritePathPairGenProg`
run staging `(0, 1)` into level-`1` fields `0` and `1` with exact readback, and `CollWalkPre` plus
a `0`-call `collWalkGenProg` run returning `1` on the `0`-iteration `level = 1` boundary. The
canonical `insWritePathPair_spec` (at level `1`) and the active stepping branch of `collWalk_spec`
(at level `2`, `lim = 1`, `y = x`, where `CollWalkPre` requires `StepGlobalCoordInvPre` and hence
`EvalTrinomialPre` with `ClmulTabRep`, `TrinomialParamsValid`, and encoded `LevelDesc` rows) are
instantiated conditionally on `TreeMemRep` (and `InsPathOk` at level `1` for `collWalk_spec`),
since full `TreeMemRep` initialization is not constructed in this module. -/
private example :
    Realizes .exact insWritePathPairGenProg WordEncoding.encode WordEncoding.encode
      InsWritePathPairPre (fun _ _ => 0) ∧
    Realizes .exact collWalkGenProg WordEncoding.encode WordEncoding.encode
      CollWalkPre (fun _ _ => 0) ∧
    WordEncoding.width CollWalkArgs = 48 ∧
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let ns := nodeSubEnvOf tl
      let s₀ : Memory.State := ⟨fun _ => 0, totalSpaceWords h w⟩
      3 ≤ P.depth ∧ U ≤ 2 ^ w ∧ (P.depth - 1 + 1) ^ 2 ≤ P.nFloor 1 ∧
      Memory.WellFormed w s₀ ∧
      InsWritePathPairPre w ⟨ns, 1, 0, 1⟩ s₀ ∧
      Memory.FramedTriple w s₀ (insWritePathPairGenProg ⟨ns, 1, 0, 1⟩) 8
        (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
        (fun _ t =>
          readBitsAt tl.mm.streamBase (workPathBitOff ns 1 0) (descFieldBits P) w t.mem = 0 ∧
          readBitsAt tl.mm.streamBase (workPathBitOff ns 1 1) (descFieldBits P) w t.mem = 1) ∧
      CollWalkPre w ⟨subQueryEnvOf tl, 1, ⟨0, 0, 0⟩⟩ s₀ ∧
      Memory.FramedTriple w s₀ (collWalkGenProg ⟨subQueryEnvOf tl, 1, ⟨0, 0, 0⟩⟩) 0 ∅
        (fun r t => r = 1 ∧ t = s₀) ∧
      ∃ x : Fin P.paddedUniv,
        ∀ scheme st padCard s,
          0 + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
          TreeMemRep h w 0 scheme st padCard s.mem →
          (let c1 := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
           InsWritePathPairPre w ⟨ns, 1, c1.node.val, c1.id.val⟩ s) ∧
          (InsPathOk h w 0 st.seeds x 1 s.mem →
            CollWalkPre w ⟨subQueryEnvOf tl, 2,
              coordWordAt st x 2 (by decide) P.two_le_depth⟩ s) := by
  obtain ⟨L, h, h3⟩ := exists_validRegime_three_le_depth
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h (2 * L) 0
  let ns := nodeSubEnvOf tl
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hV : 2 ≤ 2 ^ (2 * L) :=
    h.two_le_n.trans ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans h.two_mul_n_le_univ)
  obtain ⟨_, _, hsp⟩ := fits_layoutTotalBits_and_space h le_rfl hV
  let s₀ : Memory.State := ⟨fun _ => 0, totalSpaceWords h (2 * L)⟩
  have hwf₀ : Memory.WellFormed (2 * L) s₀ :=
    ⟨hsp.trans (validRegime_eight_mul_n_mul_w_lt_two_pow h le_rfl), fun _ => Nat.two_pow_pos _⟩
  have hfr₀ := canonical_forest_frontier (h := h) (w := 2 * L) (base := 0) (s := s₀)
    (Nat.zero_add _).le
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h (w := 2 * L) le_rfl
  obtain ⟨hwp0, hwt0⟩ := writeWorkPathField_spec le_rfl hfr₀ hwf₀ h1d (fld := 0) (by decide) 0
  obtain ⟨hwp1, _⟩ := writeWorkPathField_spec le_rfl hfr₀ hwf₀ h1d (fld := 1) (by decide) 1
  let s₁ : Memory.State :=
    { mem := writeBitsAt tl.mm.streamBase (workPathBitOff ns 1 0) (descFieldBits P) (2 * L)
        s₀.mem 0
      frontier := s₀.frontier }
  obtain ⟨_, hwt1⟩ := writeWorkPathField_spec (s := s₁) le_rfl hfr₀ (hwf₀.writeBitsAt hfbw 0)
    h1d (fld := 1) (by decide) 1
  have hdisj := workPathBitOff_disjoint ns (ℓ := 1) (fld := 1) (ℓ' := 1) (fld' := 0)
    (by decide) (by decide) (Or.inr Nat.one_ne_zero)
  have hng : ¬ collWalkGuard (subQueryEnvOf tl)
      ⟨if (1 : ℕ) = 1 then 0 else 1, 1, 1, ⟨0, 0, 0⟩⟩ := by
    dsimp only [collWalkGuard]
    decide
  have hcw_pre : CollWalkPre (2 * L) ⟨subQueryEnvOf tl, 1, ⟨0, 0, 0⟩⟩ s₀ := by
    dsimp only [CollWalkPre]
    refine ⟨hfb1.trans hfbw, ?_⟩
    dsimp only [whileSafe]
    rw [ite_eq_right hng]
    trivial
  have hcw_ft : Memory.FramedTriple (2 * L) s₀
      (collWalkGenProg ⟨subQueryEnvOf tl, 1, ⟨0, 0, 0⟩⟩) 0 ∅ (fun r t => r = 1 ∧ t = s₀) := by
    dsimp only [collWalkGenProg, collWalkLoopGenProg, boundedWhile]
    rw [ite_eq_right hng, pure_bind]
    exact FramedTriple.pure ⟨rfl, rfl⟩
  let x : Fin P.paddedUniv :=
    P.embedReal ⟨0, (Nat.two_pow_pos (2 * L)).trans_eq (canonicalSchedule_univ h).symm⟩
  refine ⟨realizes_insWritePathPairGen, realizes_collWalkGen, rfl,
    2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L, h, h3, le_rfl, sq_diff_le_nFloor h h1d,
    hwf₀, ⟨hwp0, hwp1⟩, ?_, hcw_pre, hcw_ft, x,
    fun _ st _ s hfr hwf hrep =>
      ⟨(insWritePathPair_spec le_rfl hfr hwf hrep x le_rfl h1d
          (InsPathOk.zero h st.seeds x s.mem)).1,
        fun hpath => (collWalk_spec le_rfl hfr hwf hrep P.two_le_depth le_rfl (by decide)
          hpath ⟨by decide, P.two_le_depth, rfl, rfl⟩
          (fun _ hj ⟨h1, _⟩ => absurd (h1.trans_lt hj) (Nat.lt_irrefl 1)) rfl).1⟩⟩
  refine hwt0.call (c₂ := 4) subset_rfl fun _ _ ht _ => ?_
  subst ht
  refine hwt1.mono le_rfl fun _ _ ht' => ?_
  subst ht'
  exact ⟨(readBitsAt_writeBitsAt_of_disjoint (hfb1.trans hfbw) hdisj s₁.mem 1).trans
      (readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)),
    readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.mp hfb1))⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck

end
