/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix.GraphSemantics
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Single-round double-counting callbacks: edge choice, membership tally, and round dispatch

This module proves first-halting uniqueness, reply correctness, halting clocks, and linear
encoded-state bounds for the three inner double-counting callback layers of a single radix round:

1. **Edge callback with rejecting choice**
   (`(modeWeightedSubdivisionCallback ntm mode).withRejectingChoice`):
   halts within 3 steps with unique successful choice trace `[false, false, false]`.
2. **Retained membership tally** (`modeMembershipTally` / `modeSourceMembershipMachine`):
   unique first-halting trace under `Passes` uniqueness, correct reachability membership replies,
   and `radixTallyClock` / `cTally` clock and space bounds.
3. **Dispatched round callback** (`modeRoundCallback`): combines edge queries and membership
   queries with `radixRoundCbClock` / `cRoundCb` bounds.

## Main results

* `Cslib.Complexity.UnambiguousRadix.modeSourceMembershipMachine_withInit`: re-entering the
  membership machine recovers `modeMembershipTally`.
* `Cslib.Complexity.UnambiguousRadix.modeMembershipTally_existsUnique_firstHalting`,
  `Cslib.Complexity.UnambiguousRadix.modeMembershipTally_readReply_correct`, and
  `Cslib.Complexity.UnambiguousRadix.modeMembershipTally_bounds`: uniqueness, correctness, and
  resource bounds for retained membership tallies.
* `Cslib.Complexity.UnambiguousRadix.modeRoundCallback_existsUnique_firstHalting`,
  `Cslib.Complexity.UnambiguousRadix.modeRoundCallback_readReply_correct`, and
  `Cslib.Complexity.UnambiguousRadix.modeRoundCallback_bounds`: uniqueness, correctness, and
  resource bounds for the dispatched round callback.

## Implementation notes

The low-level edge-callback lemmas (`modeSubdivisionEdge_choice_*`,
`modeSubdivisionEdge_readReply_iff`) and `modeMembershipTally_firstHalting_iff` stay `private` to
this module; `SingleRound.lean` imports only the membership-tally and round-callback contracts.
-/

public section

namespace Cslib.Complexity.UnambiguousRadix

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapeNTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open _root_.Turing.DoubleCounting _root_.Turing.QueryMachine.Subdivision
open Cslib.Code.JustesenFamily Cslib.DoubleCounting Cslib.LayeredDigraph.Subdivision
open Cslib.Reachability.Hoza

section DoubleCounting

variable {k : ℕ} {State : Type} [Fintype State]

/-! ### Edge callback with rejecting choice -/

private theorem modeSubdivisionEdge_choice_firstHalting_iff
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (u v : Fin (radixVertexCount ntm w.length B)) (bits : List Bool) :
    (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.FirstHalting w bits
        (some (STCON.justesenSubdivisionEdgeStart
          (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val))) ∧
      ((modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.replay w bits
        (some (STCON.justesenSubdivisionEdgeStart
          (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val)))).isSome ↔
      bits = [false, false, false] := by
  obtain ⟨hbefore, _, _, hhalt, _⟩ :=
    modeWeightedSubdivisionCallback_agrees ntm B w mode hB seed u v
  exact (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice_firstHalting_iff
    w _ 3 hbefore hhalt bits

private theorem modeSubdivisionEdge_readReply_iff
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (u v : Fin (radixVertexCount ntm w.length B)) (bits rest : List Bool) (hit : Bool) :
    (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.readReply
        (Option.map callbackVerdict) w
        (some (STCON.justesenSubdivisionEdgeStart
          (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val))) bits =
        some (hit, rest) ↔
      bits = [false, false, false, false] ++ rest ∧
        hit = modeSubdivisionAdjacent ntm B w mode hB seed u v := by
  let D := modeWeightedSubdivisionCallback ntm mode
  have hcall := (modeSubdivisionEdge_halts_and_agrees ntm B w mode hB seed u v).2
  have hcanonical : D.withRejectingChoice.replay w [false, false, false]
      (some (STCON.justesenSubdivisionEdgeStart
        (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val))) =
      some (D.runFrom w (STCON.justesenSubdivisionEdgeStart
        (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val)) 3) :=
    D.withRejectingChoice_replay_false w _ 3
  rw [D.withRejectingChoice.readReply_iff]
  constructor
  · rintro ⟨callBits, hbits, hfirst, hret⟩
    obtain rfl := (modeSubdivisionEdge_choice_firstHalting_iff ntm B w mode hB seed u v
      callBits).mp ⟨hfirst, by simpa using congrArg Option.isSome hret⟩
    rw [hcanonical] at hret
    exact ⟨hbits, (Option.some.inj hret).symm.trans hcall⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨[false, false, false], rfl,
      ((modeSubdivisionEdge_choice_firstHalting_iff ntm B w mode hB seed u v _).mpr rfl).1, ?_⟩
    rw [hcanonical]
    exact congrArg some hcall

private theorem modeSubdivisionEdge_choice_bounds
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (seed : Fin (roundSeedCount k State w j))
    (u v : Fin (roundVertexCount ntm w j)) :
    (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.HaltsFrom w
        (some (STCON.justesenSubdivisionEdgeStart
          (roundSubdivisionContext ntm w j seed.val, u.val, v.val))) 3 ∧
    ∀ bits,
      (encOption STCON.encJustesenSubdivisionState
        ((modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.replay w bits
          (some (STCON.justesenSubdivisionEdgeStart
            (roundSubdivisionContext ntm w j seed.val, u.val, v.val))))).length ≤
        cEdge k State * (j + Nat.log2 w.length + 1) := by
  let D := modeWeightedSubdivisionCallback ntm mode
  let s0 := STCON.justesenSubdivisionEdgeStart
    (roundSubdivisionContext ntm w j seed.val, u.val, v.val)
  have hhalt := (modeSubdivisionEdge_halts_and_agrees ntm (roundRadix State w.length j) w mode
    (card_lt_roundRadix w.length j) seed u v).1
  have hclock : D.withRejectingChoice.HaltsFrom w (some s0) 3 := fun bits hlen => by
    rcases D.withRejectingChoice_replay_eq_none_or_runFrom w s0 bits with hr | hr
    · rw [hr]
      rfl
    · rw [hr, hlen]
      exact hhalt
  refine ⟨hclock, fun bits => ?_⟩
  have htake : D.withRejectingChoice.replay w bits (some s0) =
      D.withRejectingChoice.replay w (bits.take 3) (some s0) :=
    ((D.withRejectingChoice.withInit (some s0)).run_take_of_haltsWithin w hclock bits).symm
  rw [htake]
  rcases D.withRejectingChoice_replay_eq_none_or_runFrom w s0 (bits.take 3) with hr | hr
  · simp [hr]
  · rw [hr, encOption_some, List.length_cons]
    have hbound := modeSubdivisionEdge_states_le ntm w j mode seed u v
      (List.length_take .. ▸ Nat.min_le_left 3 bits.length)
    dsimp only [cEdge]
    nlinarith only [hbound]

/-! ### Retained membership-tally layer -/

/-- Re-entering `modeSourceMembershipMachine` at `(ctx, params)` yields `modeMembershipTally`. -/
theorem modeSourceMembershipMachine_withInit
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (ctx : STCON.JustesenSubdivisionContext) (params : MembershipTally.Context) :
    (modeSourceMembershipMachine ntm mode).withInit (MembershipTally.retainedInitial ctx params) =
      modeMembershipTally ntm mode ctx params :=
  MembershipTally.retainedMachine_withInit (modeWeightedSubdivisionCallback ntm mode)
    (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
    dummyWalkInitial dummySubdivisionContext ⟨0, 0, 0, 0, ⟨0, 0⟩⟩ params ctx

private theorem modeMembershipTally_firstHalting_iff
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (source target : Fin (radixVertexCount ntm w.length B))
    (radius : ℕ) (tally : Tally) (bits : List Bool) (hit : Bool) :
    (modeMembershipTally ntm mode (radixSubdivisionContext ntm w.length B seed.val)
        ⟨radixVertexCount ntm w.length B, source.val, target.val, radius, tally⟩).FirstHalting w
        bits
        (modeMembershipTally ntm mode (radixSubdivisionContext ntm w.length B seed.val)
          ⟨radixVertexCount ntm w.length B, source.val, target.val, radius, tally⟩).init ∧
      MembershipTally.retainedReply
        ((modeMembershipTally ntm mode (radixSubdivisionContext ntm w.length B seed.val)
          ⟨radixVertexCount ntm w.length B, source.val, target.val, radius, tally⟩).run w bits) =
        some hit ↔
      ∃! branch, bits = MembershipTally.selectors (BoundedWalk.selectors 3) branch ∧
        Scan.run (modeSubdivisionAdjacent ntm B w mode hB seed)
          source target radius tally branch = some hit := by
  have hcall := modeSubdivisionEdge_halts_and_agrees ntm B w mode hB seed
  exact (MembershipTally.retainedMachine_firstHalting_reply_iff
      (modeWeightedSubdivisionCallback ntm mode)
      (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
      dummyWalkInitial (radixSubdivisionContext ntm w.length B seed.val)
      ⟨radixVertexCount ntm w.length B, source.val, target.val, radius, tally⟩
      w bits hit).trans
    (MembershipTally.withRuntimeWalk_firstHalting_iff
      (modeWeightedSubdivisionCallback ntm mode)
      (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
      dummyWalkInitial (radixSubdivisionContext ntm w.length B seed.val) w
      (modeSubdivisionAdjacent ntm B w mode hB seed)
      source target radius tally (fun u v => (hcall u v).1) (fun u v => (hcall u v).2) bits hit)

/-- When `Passes` has a unique transcript at `(source, radius)`, `modeMembershipTally` has a unique
first-halting selector trace returning a reply. -/
theorem modeMembershipTally_existsUnique_firstHalting
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (source target : Fin (radixVertexCount ntm w.length B)) (radius : ℕ)
    (hpass : ∃! transcript,
      Passes (modeSubdivisionEdge ntm B w mode hB seed) source radius transcript) :
    ∃! bits,
      (modeMembershipTally ntm mode (radixSubdivisionContext ntm w.length B seed.val)
          ⟨radixVertexCount ntm w.length B, source.val, target.val, radius,
            expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩).FirstHalting w bits
          (modeMembershipTally ntm mode (radixSubdivisionContext ntm w.length B seed.val)
            ⟨radixVertexCount ntm w.length B, source.val, target.val, radius,
              expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩).init ∧
        (MembershipTally.retainedReply
          ((modeMembershipTally ntm mode (radixSubdivisionContext ntm w.length B seed.val)
            ⟨radixVertexCount ntm w.length B, source.val, target.val, radius,
              expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩).run
            w bits)).isSome := by
  have hcall := modeSubdivisionEdge_halts_and_agrees ntm B w mode hB seed
  exact MembershipTally.retainedMachine_existsUnique_firstHalting
    (modeWeightedSubdivisionCallback ntm mode)
    (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
    dummyWalkInitial (radixSubdivisionContext ntm w.length B seed.val) w
    (modeSubdivisionAdjacent ntm B w mode hB seed) source target radius
    (fun u v => (hcall u v).1) (fun u v => (hcall u v).2) hpass

/-- Every parsed reply from `modeSourceMembershipMachine` decides reachability within `radius`. -/
theorem modeMembershipTally_readReply_correct
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (source target : Fin (radixVertexCount ntm w.length B))
    (radius : ℕ) (bits : List Bool) (hit : Bool) (suffix : List Bool)
    (hr : (modeSourceMembershipMachine ntm mode).readReply MembershipTally.retainedReply w
      (STCON.justesenRoundMembershipStart
        (radixSubdivisionContext ntm w.length B seed.val)
        ⟨radixVertexCount ntm w.length B, source.val, radius,
          expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩
        target.val) bits = some (hit, suffix)) :
    hit ↔ target ∈ Relation.reachableWithin (modeSubdivisionEdge ntm B w mode hB seed)
      source radius := by
  rw [NondeterministicQueryMachine.readReply_iff] at hr
  obtain ⟨callBits, _, hfirst, hret⟩ := hr
  let entry := STCON.justesenRoundMembershipStart
    (radixSubdivisionContext ntm w.length B seed.val)
    ⟨radixVertexCount ntm w.length B, source.val, radius,
      expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩ target.val
  have hmt : ((modeSourceMembershipMachine ntm mode).withInit entry).FirstHalting w callBits
        ((modeSourceMembershipMachine ntm mode).withInit entry).init ∧
      MembershipTally.retainedReply
        (((modeSourceMembershipMachine ntm mode).withInit entry).run w callBits) = some hit :=
    ⟨hfirst, hret⟩
  dsimp only [entry, STCON.justesenRoundMembershipStart] at hmt
  rw [modeSourceMembershipMachine_withInit] at hmt
  obtain ⟨branch, ⟨_, hscan⟩, _⟩ :=
    (modeMembershipTally_firstHalting_iff ntm B w mode hB seed source target radius _ callBits
      hit).mp hmt
  exact Scan.hit_iff_reachable _ source target radius branch hit (Scan.runM_replay .. ▸ hscan)

/-- Halting clock and encoded-state length bounds for `modeMembershipTally` at round `j`. -/
theorem modeMembershipTally_bounds
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (seed : Fin (roundSeedCount k State w j))
    (source target : Fin (roundVertexCount ntm w j))
    (radius : ℕ) (tally : Tally)
    (hr : radius ≤ roundVertexCount ntm w j)
    (hc : tally.count ≤ 1 + roundVertexCount ntm w j * roundVertexCount ntm w j)
    (hs : tally.lengthSum ≤
      roundVertexCount ntm w j * roundVertexCount ntm w j * roundVertexCount ntm w j) :
    (modeMembershipTally ntm mode (roundSubdivisionContext ntm w j seed.val)
        ⟨roundVertexCount ntm w j, source.val, target.val, radius, tally⟩).HaltsWithin w
      (radixTallyClock (roundVertexCount ntm w j)) ∧
    ∀ bits,
      (MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
        STCON.encJustesenSubdivisionState
        ((modeMembershipTally ntm mode (roundSubdivisionContext ntm w j seed.val)
          ⟨roundVertexCount ntm w j, source.val, target.val, radius, tally⟩).run w bits)).length ≤
        cTally k State * (j + Nat.log2 w.length + 1) := by
  let subN := roundVertexCount ntm w j
  let ctx := roundSubdivisionContext ntm w j seed.val
  let params : MembershipTally.Context := ⟨subN, source.val, target.val, radius, tally⟩
  let b := j + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hctx : (STCON.encJustesenSubdivisionContext ctx).length ≤ cCtx k State * b :=
    length_radixSubdivisionContext ntm w j seed.val seed.isLt
  have hn : (encNat subN).length ≤ cSetup k State * b :=
    length_radixSubdivision_vertexCount_le ntm w j
  refine ⟨?_, fun bits => ?_⟩
  · refine NondeterministicQueryMachine.HaltsWithin.mono _ _
      (MembershipTally.retainedMachine_haltsWithin (modeWeightedSubdivisionCallback ntm mode)
        (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
        dummyWalkInitial ctx params source.isLt w) ?_
    simp only [MembershipTally.runtimeWalkClock, params, radixTallyClock, radixWalkClock,
      Nat.add_assoc, Nat.reduceAdd]
    gcongr
  · refine (MembershipTally.retainedMachine_length_run_le
      (modeWeightedSubdivisionCallback ntm mode)
      (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
      dummyWalkInitial ctx STCON.encJustesenSubdivisionContext STCON.encJustesenSubdivisionState
      params source.isLt w (cEdgeRaw k State * b)
      (fun u v _ ht => modeSubdivisionEdge_states_le ntm w j mode seed u v ht) bits).trans ?_
    have hwidth : Nat.log2 subN.size ≤ (encNat subN).length :=
      length_encNat_eq_size _ ▸ Nat.log2_le_self _
    have hradLen : (encNat radius).length ≤ (encNat subN).length := length_encNat_mono hr
    have hparams : (MembershipTally.encContext params).length ≤ 15 * (encNat subN).length + 9 := by
      have ⟨hcount, hsum⟩ := length_encTally_fields_le_of_caps le_rfl hc hs
      simp only [params, MembershipTally.encContext_apply, MembershipTally.encContextFields,
        encTally_apply, encTallyFields, length_encProd]
      linarith only [length_encNat_mono source.isLt.le, length_encNat_mono target.isLt.le,
        hradLen, hcount, hsum]
    have hlogN : Nat.log2 subN ≤ (encNat subN).length :=
      (Nat.log2_le_size _).trans_eq (length_encNat_eq_size _).symm
    have hlogSum : Nat.log2 (subN * radius) ≤ 2 * (encNat subN).length := by
      have := length_encNat_mul_le subN radius
      have := (Nat.log2_le_size (subN * radius)).trans_eq (length_encNat_eq_size _).symm
      omega
    simp only [MembershipTally.retainedStateBound, MembershipTally.runtimeWalkStateBound,
      MembershipTally.stateBound, BoundedWalk.Runtime.stateBound,
      show (encNat 3).length = 2 from rfl, params, cTally, cWalk]
    change _ ≤ _ * b
    nlinarith

/-! ### Dispatched round-callback layer -/

private theorem modeRoundCallback_readReply
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (adjacency : STCON.JustesenSubdivisionContext)
    (ctx : SourceRound.Context) (request : SourceRound.Request) (input bits : List Bool) :
    (modeRoundCallback ntm mode).readReply STCON.justesenRoundCallbackReply input
      (STCON.justesenRoundCallbackStart adjacency ctx request) bits =
      match request with
      | .edge u v => (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.readReply
          (Option.map callbackVerdict) input
          (some (STCON.justesenSubdivisionEdgeStart (adjacency, u, v))) bits
      | .member v => (modeSourceMembershipMachine ntm mode).readReply
          MembershipTally.retainedReply input
          (STCON.justesenRoundMembershipStart adjacency ctx v) bits := by
  cases request <;> apply Option.ext <;> rintro ⟨hit, suffix⟩ <;>
    simp only [STCON.justesenRoundCallbackStart, modeRoundCallback,
      NondeterministicQueryMachine.readReply_iff,
      NondeterministicQueryMachine.firstHalting_dispatch_inl,
      NondeterministicQueryMachine.firstHalting_dispatch_inr,
      NondeterministicQueryMachine.replay_dispatch, Sum.map_inl, Sum.map_inr,
      STCON.justesenRoundCallbackReply, Sum.elim_inl, Sum.elim_inr]

/-- Every in-range round-callback request has a unique successful first-halting choice trace when
`Passes` has a unique transcript at `(source, radius)`. -/
theorem modeRoundCallback_existsUnique_firstHalting
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (source : Fin (radixVertexCount ntm w.length B)) (radius : ℕ)
    (hpass : ∃! transcript,
      Passes (modeSubdivisionEdge ntm B w mode hB seed) source radius transcript)
    (req : SourceRound.Request) (hr : req.InRange (radixVertexCount ntm w.length B)) :
    ∃! bits,
      (modeRoundCallback ntm mode).FirstHalting w bits
        (STCON.justesenRoundCallbackStart
          (radixSubdivisionContext ntm w.length B seed.val)
          ⟨radixVertexCount ntm w.length B, source.val, radius,
            expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩ req) ∧
      (STCON.justesenRoundCallbackReply
        ((modeRoundCallback ntm mode).replay w bits
          (STCON.justesenRoundCallbackStart
            (radixSubdivisionContext ntm w.length B seed.val)
            ⟨radixVertexCount ntm w.length B, source.val, radius,
              expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩ req))).isSome := by
  cases req with
  | edge u v =>
    obtain ⟨hu, hv⟩ := hr
    simp only [modeRoundCallback, STCON.justesenRoundCallbackStart,
      NondeterministicQueryMachine.firstHalting_dispatch_inl,
      NondeterministicQueryMachine.replay_dispatch, Sum.map_inl,
      STCON.justesenRoundCallbackReply, Sum.elim_inl, Option.isSome_map]
    have hspec := modeSubdivisionEdge_choice_firstHalting_iff ntm B w mode hB seed ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨[false, false, false], (hspec _).mpr rfl, fun bits h => (hspec bits).mp h⟩
  | member v =>
    simp only [modeRoundCallback, STCON.justesenRoundCallbackStart,
      NondeterministicQueryMachine.firstHalting_dispatch_inr,
      NondeterministicQueryMachine.replay_dispatch, Sum.map_inr,
      STCON.justesenRoundCallbackReply, Sum.elim_inr]
    let entered := (modeSourceMembershipMachine ntm mode).withInit
      (STCON.justesenRoundMembershipStart (radixSubdivisionContext ntm w.length B seed.val)
        ⟨radixVertexCount ntm w.length B, source.val, radius,
          expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩ v)
    change ∃! bits, entered.FirstHalting w bits entered.init ∧
      (MembershipTally.retainedReply (entered.run w bits)).isSome
    dsimp only [entered, STCON.justesenRoundMembershipStart]
    rw [modeSourceMembershipMachine_withInit]
    exact modeMembershipTally_existsUnique_firstHalting ntm B w mode hB seed source ⟨v, hr⟩
      radius hpass

/-- Every parsed reply from `modeRoundCallback` agrees with `modeSubdivisionAdjacent` (for edge
requests) or `Relation.reachableWithin` (for membership requests). -/
theorem modeRoundCallback_readReply_correct
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (source : Fin (radixVertexCount ntm w.length B)) (radius : ℕ)
    (req : SourceRound.Request) (hr : req.InRange (radixVertexCount ntm w.length B))
    (bits : List Bool) (hit : Bool) (suffix : List Bool)
    (hreply : (modeRoundCallback ntm mode).readReply STCON.justesenRoundCallbackReply w
      (STCON.justesenRoundCallbackStart
        (radixSubdivisionContext ntm w.length B seed.val)
        ⟨radixVertexCount ntm w.length B, source.val, radius,
          expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩ req) bits =
      some (hit, suffix)) :
    match req, hr with
    | .edge u v, ⟨hu, hv⟩ => hit = modeSubdivisionAdjacent ntm B w mode hB seed ⟨u, hu⟩ ⟨v, hv⟩
    | .member v, hv =>
      hit ↔ (⟨v, hv⟩ : Fin (radixVertexCount ntm w.length B)) ∈
        Relation.reachableWithin (modeSubdivisionEdge ntm B w mode hB seed) source radius := by
  rw [modeRoundCallback_readReply] at hreply
  cases req with
  | edge u v =>
    rcases hr with ⟨hu, hv⟩
    exact ((modeSubdivisionEdge_readReply_iff ntm B w mode hB seed ⟨u, hu⟩ ⟨v, hv⟩
      bits suffix hit).mp hreply).2
  | member v =>
    exact modeMembershipTally_readReply_correct ntm B w mode hB seed source ⟨v, hr⟩
      radius bits hit suffix hreply

/-- Halting clock and encoded-state length bounds for `modeRoundCallback` at round `j`. -/
theorem modeRoundCallback_bounds
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (seed : Fin (roundSeedCount k State w j))
    (source : Fin (roundVertexCount ntm w j))
    (radius : ℕ) (tally : Tally)
    (hrad : radius ≤ roundVertexCount ntm w j)
    (hcount : tally.count ≤ 1 + roundVertexCount ntm w j * roundVertexCount ntm w j)
    (hsum : tally.lengthSum ≤
      roundVertexCount ntm w j * roundVertexCount ntm w j * roundVertexCount ntm w j)
    (request : SourceRound.Request)
    (hr : request.InRange (roundVertexCount ntm w j)) :
    (modeRoundCallback ntm mode).HaltsFrom w
        (STCON.justesenRoundCallbackStart (roundSubdivisionContext ntm w j seed.val)
          ⟨roundVertexCount ntm w j, source.val, radius, tally⟩ request)
        (radixRoundCbClock (roundVertexCount ntm w j)) ∧
    ∀ bits,
      (STCON.encJustesenRoundCallbackState
        ((modeRoundCallback ntm mode).replay w bits
          (STCON.justesenRoundCallbackStart (roundSubdivisionContext ntm w j seed.val)
            ⟨roundVertexCount ntm w j, source.val, radius, tally⟩ request))).length ≤
        cRoundCb k State * (j + Nat.log2 w.length + 1) := by
  have htag {D length : ℕ} (hD : D ≤ max (cEdge k State) (cTally k State))
      (hlength : length ≤ D * (j + Nat.log2 w.length + 1)) :
      length + 1 ≤ cRoundCb k State * (j + Nat.log2 w.length + 1) := by
    dsimp only [cRoundCb]
    nlinarith
  cases request with
  | edge u v =>
    obtain ⟨hu, hv⟩ := hr
    obtain ⟨hclock, hlength⟩ := modeSubdivisionEdge_choice_bounds ntm w j mode seed ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨fun bits hlen => ?_, fun bits => ?_⟩
    · simp only [modeRoundCallback, STCON.justesenRoundCallbackStart,
        NondeterministicQueryMachine.replay_dispatch, Sum.map_inl]
      exact NondeterministicQueryMachine.HaltsWithin.mono
        ((modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.withInit
          (some (STCON.justesenSubdivisionEdgeStart
            (roundSubdivisionContext ntm w j seed.val, u, v))))
        w hclock (Nat.le_max_left _ _) bits hlen
    · simp only [modeRoundCallback, STCON.justesenRoundCallbackStart,
        NondeterministicQueryMachine.replay_dispatch, Sum.map_inl,
        STCON.encJustesenRoundCallbackState, encSum_inl, List.length_cons]
      exact htag (Nat.le_max_left _ _) (hlength bits)
  | member v =>
    obtain ⟨hclock, hlength⟩ := modeMembershipTally_bounds ntm w j mode seed source ⟨v, hr⟩
      radius tally hrad hcount hsum
    refine ⟨fun bits hlen => ?_, fun bits => ?_⟩
    · simp only [modeRoundCallback, STCON.justesenRoundCallbackStart,
        NondeterministicQueryMachine.replay_dispatch, Sum.map_inr]
      have hhh : ((modeSourceMembershipMachine ntm mode).withInit
          (STCON.justesenRoundMembershipStart (roundSubdivisionContext ntm w j seed.val)
            ⟨roundVertexCount ntm w j, source.val, radius, tally⟩ v)).HaltsWithin w
          (radixTallyClock (roundVertexCount ntm w j)) := by
        rw [STCON.justesenRoundMembershipStart, modeSourceMembershipMachine_withInit]
        exact hclock
      exact NondeterministicQueryMachine.HaltsWithin.mono _ w hhh (Nat.le_max_right _ _) bits hlen
    · simp only [modeRoundCallback, STCON.justesenRoundCallbackStart,
        NondeterministicQueryMachine.replay_dispatch, Sum.map_inr,
        STCON.encJustesenRoundCallbackState, encSum_inr, List.length_cons]
      rw [← NondeterministicQueryMachine.run_withInit, STCON.justesenRoundMembershipStart,
        modeSourceMembershipMachine_withInit]
      exact htag (Nat.le_max_right _ _) (hlength bits)

end DoubleCounting

end Cslib.Complexity.UnambiguousRadix
