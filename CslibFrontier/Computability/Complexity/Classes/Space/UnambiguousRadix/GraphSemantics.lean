/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InductiveCounting.Graph
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Tactic.EncLen

/-!
# Mode-parameterized configuration-graph STCON instances and bit-length bounds

This module connects the mode-parameterized query callbacks defined in
`CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix.Machine` to concrete
directed reachability (`STCON`) instances on the bounded configuration graph at radix `B`:

* in `.overflow` mode, sink reachability holds iff the configuration graph at radix `B` fails to be
  closed (`¬ Turing.InductiveCounting.Closed ntm B w`);
* in `.accept` mode on a closed radix `B`, sink reachability holds iff `ntm.Accepts w`.

It then verifies the subdivision indexing, endpoint alignment, weighted edge-callback agreement,
and round-`j` bit-length bounds used by the single-round seed-scheduler analysis.

## Main definitions

* `Cslib.Complexity.UnambiguousRadix.modeConfigurationInstance` and
  `Cslib.Complexity.UnambiguousRadix.modeRoundInstance`: the `STCONInstance` for a radix `B`
  (or round `j`) and sink selector `mode`.
* `Cslib.Complexity.UnambiguousRadix.modeSubdivisionIndex` and
  `Cslib.Complexity.UnambiguousRadix.modeSubdivisionAdjacent`: indexing and Boolean adjacency of
  the Justesen-weighted subdivided layered graph.
* `Cslib.Complexity.UnambiguousRadix.RadixComponentLengths`: named bit-length bounds for all
  round-`j` configuration-graph, setup, and field-context components.

## Main results

* `Cslib.Complexity.UnambiguousRadix.modeConfigurationInstance_mem_overflow_iff` and
  `Cslib.Complexity.UnambiguousRadix.modeConfigurationInstance_mem_accept_iff`: graph semantics of
  the two sink modes.
* `Cslib.Complexity.UnambiguousRadix.modeWeightedSubdivisionCallback_agrees` and
  `Cslib.Complexity.UnambiguousRadix.modeSubdivisionEdge_halts_and_agrees`: 3-step halting and
  semantic agreement of the weighted subdivision edge callback.
* `Cslib.Complexity.UnambiguousRadix.length_radix_components` and
  `Cslib.Complexity.UnambiguousRadix.modeSubdivisionEdge_states_le`: round-`j` bit-length bounds
  for all parameters and subdivision-callback states.

## Implementation notes

`RadixComponentLengths` packages the six round-`j` component length bounds as named fields so
downstream callers write `.setup_le` or `.inputLength_le` instead of positional tuple projections.
The abbreviations `modeSeedCount`, `modeRoundInstance`, and `modeSubdivisionEdge` keep theorem
statements free of local `let` bindings.
-/

public section

namespace Cslib.Complexity.UnambiguousRadix

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapeNTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open _root_.Turing.DoubleCounting _root_.Turing.QueryMachine.Subdivision
open Cslib.Code.JustesenFamily Cslib.DoubleCounting Cslib.LayeredDigraph.Subdivision
open Cslib.Reachability.Hoza
open Cslib.ForMathlib.Relation (LayeredVertex)

section GraphSemantics

variable {k : ℕ} {State : Type} [Fintype State]

/-! ### Mode-parameterized STCON instance and sink semantics -/

/-- Sink predicate selected by `mode` on vertex `u` of the radix-`B` configuration graph. -/
@[expose] noncomputable def modeSinkTest
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (u : ℕ) : Bool :=
  match mode with
  | .overflow => Turing.InductiveCounting.graphOverflow ntm B w u
  | .accept => Turing.InductiveCounting.graphAccepting k State B w u

/-- Adjacency predicate of the radix-`B` configuration graph augmented with a mode-selected sink
at vertex `vertexBound B`. -/
@[expose] noncomputable def modeSinkAdj
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (u v : ℕ) : Bool :=
  if v < vertexBound (k := k) B then
    Turing.InductiveCounting.graphEdge ntm B w u v
  else modeSinkTest ntm B w mode u

/-- Directed `s`-`t` reachability instance for `ntm` at radix `B` and sink selector `mode`. -/
@[expose] noncomputable def modeConfigurationInstance
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) : STCONInstance where
  n := vertexBound (k := k) B + 1
  adj u v := modeSinkAdj ntm B w mode u.val v.val
  s := ⟨startID ntm B, (startID_lt hB).trans (Nat.lt_succ_self _)⟩
  t := ⟨vertexBound (k := k) B, Nat.lt_succ_self _⟩

/-- `modeConfigurationInstance` specialized to radix round `j` on input `w`. -/
noncomputable abbrev modeRoundInstance
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    STCONInstance :=
  modeConfigurationInstance ntm (roundRadix State w.length j) w mode
    (card_lt_roundRadix w.length j)

/-- Number of Justesen seed candidates for the layered graph at work-tape count `k` and radix
`B`. -/
abbrev modeSeedCount (k B : ℕ) : ℕ :=
  2 ^ codeLength (vertexBound (k := k) B + 1) (vertexBound (k := k) B)

/-- Number of Justesen seed candidates at round `j` on input `w`. -/
noncomputable abbrev roundSeedCount (k : ℕ) (State : Type) [Fintype State]
    (w : List Bool) (j : ℕ) : ℕ :=
  modeSeedCount k (roundRadix State w.length j)

private theorem modeConfigurationInstance_mem_iff
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    modeConfigurationInstance ntm B w mode hB ∈ STCON ↔
      ∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧
        modeSinkTest ntm B w mode u = true := by
  let I := modeConfigurationInstance ntm B w mode hB
  have hstart : startID ntm B < vertexBound (k := k) B := startID_lt hB
  constructor
  · -- Forward direction: trace any path in `I` until the first step entering the sink vertex.
    intro hmem
    have key : ∀ x : Fin I.n, Relation.ReflTransGen I.Adj I.s x →
        (x.val < vertexBound (k := k) B →
          Relation.ReflTransGen (Edge ntm B w) (startID ntm B) x.val) ∧
        (x.val = vertexBound (k := k) B →
          ∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧
            modeSinkTest ntm B w mode u = true) := by
      intro x hx
      induction hx with
      | refl => exact ⟨fun _ => .refl, fun h => absurd h (Nat.ne_of_lt hstart)⟩
      | @tail y z _ hyz ih =>
        dsimp only [STCONInstance.Adj, I, modeConfigurationInstance, modeSinkAdj] at hyz
        split_ifs at hyz with hz
        · have hy := (lt_vertexBound_of_edgeWithSymbol (ntm := ntm) hyz).1
          exact ⟨fun _ => (ih.1 hy).tail hyz, fun h => absurd h (Nat.ne_of_lt hz)⟩
        · have hy : y.val < vertexBound (k := k) B := by
            cases mode with
            | overflow =>
              simp only [modeSinkTest, Turing.InductiveCounting.graphOverflow, overflow,
                Bool.and_eq_true] at hyz
              exact lt_vertexBound_of_valid (k := k) (State := State) hyz.1
            | accept =>
              simp only [modeSinkTest, Turing.InductiveCounting.graphAccepting, bad,
                Bool.and_eq_true] at hyz
              obtain ⟨⟨hvalid, _⟩, _⟩ := hyz
              exact lt_vertexBound_of_valid (k := k) (State := State) hvalid
          exact ⟨fun h => absurd h hz, fun _ => ⟨y.val, ih.1 hy, hyz⟩⟩
    exact (key I.t hmem).2 rfl
  · -- Reverse direction: lift an `Edge` path to `I.Adj` and append the final sink transition.
    rintro ⟨u, hu, hsink⟩
    rw [mem_STCON]
    suffices h : ∃ hx : u < I.n, Relation.ReflTransGen I.Adj I.s ⟨u, hx⟩ by
      obtain ⟨_, hpath⟩ := h
      exact hpath.tail (by
        simp only [STCONInstance.Adj, I, modeConfigurationInstance, modeSinkAdj, lt_irrefl,
          ↓reduceIte]
        exact hsink)
    clear hsink
    induction hu with
    | refl => exact ⟨I.s.isLt, .refl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨_, hpath⟩ := ih
      have hz := (lt_vertexBound_of_edgeWithSymbol (ntm := ntm) hyz).2
      exact ⟨hz.trans (Nat.lt_succ_self _), hpath.tail (by
        simp only [STCONInstance.Adj, I, modeConfigurationInstance, modeSinkAdj, hz, ↓reduceIte]
        exact hyz)⟩

/-- In `.overflow` mode, the configuration `STCON` instance is reachable iff radix `B` is not
closed on input `w`. -/
theorem modeConfigurationInstance_mem_overflow_iff
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool)
    (hB : Fintype.card (Option State) + 1 < B) :
    modeConfigurationInstance ntm B w .overflow hB ∈ STCON ↔
      ¬ Turing.InductiveCounting.Closed ntm B w := by
  rw [modeConfigurationInstance_mem_iff, Turing.InductiveCounting.Closed,
    Cslib.InductiveCounting.Safe, Turing.InductiveCounting.boundedGraph_eq]
  simp only [modeSinkTest, Turing.InductiveCounting.graphOverflow, not_forall, Bool.not_eq_false,
    exists_prop]

/-- In `.accept` mode on a closed radix `B`, the configuration `STCON` instance is reachable iff
`ntm` accepts `w`. -/
theorem modeConfigurationInstance_mem_accept_iff
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool)
    (hB : Fintype.card (Option State) + 1 < B)
    (hclosed : Turing.InductiveCounting.Closed ntm B w) :
    modeConfigurationInstance ntm B w .accept hB ∈ STCON ↔ ntm.Accepts w := by
  rw [modeConfigurationInstance_mem_iff,
    accepts_iff_reachable_bad ((Turing.InductiveCounting.closed_iff_fits hB).mp hclosed)]
  rfl

/-! ### Layered callback and subdivision agreement -/

private def modeLayeredQueryRequest
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (a b : STCON.LayeredGraphVertex (modeConfigurationInstance ntm B w mode hB)) :
    STCON.LayeredQuery :=
  ⟨B, w.length, a.val.layer, a.val.vertex.val, b.val.layer, b.val.vertex.val, none⟩

private theorem modeLayeredCallback_runFrom
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) (w : List Bool)
    (q : STCON.LayeredQuery) (t : ℕ) :
    (modeLayeredCallback ntm mode).runFrom w (.inl q) (t + 1) =
      .inr (modeLayeredEdgeQuery ntm ⟨q.radix, q.inputLength, mode, q.fromLayer, q.fromLabel,
        q.toLayer, q.toLabel, w[STCON.layeredQueryIndex (k := k) q]?⟩) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih]
    rfl

private theorem modeLayeredCallback_first_halt
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) (w : List Bool)
    (q : STCON.LayeredQuery) :
    (∀ t < 1, (modeLayeredCallback ntm mode).halted
      ((modeLayeredCallback ntm mode).runFrom w (.inl q) t) = false) ∧
    (modeLayeredCallback ntm mode).halted
      ((modeLayeredCallback ntm mode).runFrom w (.inl q) 1) = true := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [Nat.lt_one_iff.mp ht]
    rfl
  · change (modeLayeredCallback ntm mode).halted
      ((modeLayeredCallback ntm mode).runFrom w (.inl q) (0 + 1)) = true
    rw [modeLayeredCallback_runFrom]
    rfl

private theorem modeLayeredCallback_agrees
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (a b : STCON.LayeredGraphVertex (modeConfigurationInstance ntm B w mode hB)) :
    ∃ answer, (modeLayeredCallback ntm mode).runFrom w
        (.inl (modeLayeredQueryRequest ntm B w mode hB a b)) 1 = .inr answer ∧
      (answer = true ↔ STCON.layeredRelation (modeConfigurationInstance ntm B w mode hB) a b) := by
  refine ⟨_, modeLayeredCallback_runFrom ntm mode w _ 0, ?_⟩
  let N := vertexBound (k := k) B
  have hu : a.val.vertex.val ≤ N := Nat.le_of_lt_succ a.val.vertex.isLt
  have hv : b.val.vertex.val ≤ N := Nat.le_of_lt_succ b.val.vertex.isLt
  have hvalid : valid (k := k) (State := State) B w.length N = false := by simp [valid, N]
  have he (v : ℕ) (sym : Option Bool) : edgeWithSymbol ntm B w.length N v sym = false := by
    simp [edgeWithSymbol, hvalid]
  have huLt : a.val.vertex.val < N ↔ a.val.vertex.val ≠ N := by omega
  have hvLt : b.val.vertex.val < N ↔ b.val.vertex.val ≠ N := by omega
  have hswap (u v : ℕ) : u = v ↔ v = u := eq_comm
  dsimp only [modeLayeredEdgeQuery, modeLayeredQueryRequest, STCON.layeredQueryIndex,
    STCON.layeredRelation, LayeredVertex.Step, STCONInstance.Adj,
    modeConfigurationInstance, modeSinkAdj, modeSinkTest,
    Turing.InductiveCounting.graphEdge, Turing.InductiveCounting.graphOverflow,
    Turing.InductiveCounting.graphAccepting]
  simp only [Relation.reflGen_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Nat.add_sub_cancel, Fin.ext_iff, and_assoc]
  by_cases hu' : a.val.vertex.val = N <;> by_cases hv' : b.val.vertex.val = N
  · simp [hu', hv', N]
  · cases mode <;> simp [STCONInstance.Adj, hv, hu', hv', hvLt, he, N, hswap]
  · cases mode <;> simp [STCONInstance.Adj, hu, hu', hv', huLt, N, hswap]
  · simp [STCONInstance.Adj, hu, hv, hu', hv', huLt, hvLt, N, hswap]

private theorem modeLayeredCallback_states_le
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) (w : List Bool)
    (q : STCON.LayeredQuery) (t : ℕ) :
    (STCON.encLayeredCallback ((modeLayeredCallback ntm mode).runFrom w (.inl q) t)).length ≤
      (STCON.encLayeredQuery q).length + 2 := by
  cases t with
  | zero =>
    change (STCON.encLayeredQuery q).length + 1 ≤ _
    omega
  | succ t =>
    rw [modeLayeredCallback_runFrom]
    change 2 ≤ _
    omega

/-- Vertex-count identity matching `radixVertexCount` to the subdivided layered graph size. -/
theorem radixSetup_vertexCount
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    radixVertexCount ntm w.length B =
      ((((modeConfigurationInstance ntm B w mode hB).n - 1) + 1) *
        (modeConfigurationInstance ntm B w mode hB).n) *
        ((radixSubdivisionSize ntm w.length B).chainBound + 1) := by
  have h := subdivisionSize_vertexCount (modeConfigurationInstance ntm B w mode hB).n
    ((modeConfigurationInstance ntm B w mode hB).n - 1)
  rw [card_vertex, Nat.card_prod, Nat.card_fin, Nat.card_fin] at h
  exact h

/-- Indexing equivalence between subdivided layered-graph vertices and
`Fin (radixVertexCount ...)`. -/
@[expose] noncomputable def modeSubdivisionIndex
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    Vertex
        (Fin (((modeConfigurationInstance ntm B w mode hB).n - 1) + 1) ×
          Fin (modeConfigurationInstance ntm B w mode hB).n)
        (radixSubdivisionSize ntm w.length B).chainBound ≃
      Fin (radixVertexCount ntm w.length B) :=
  (STCON.subdivisionIndex _ _).trans (finCongr (radixSetup_vertexCount ntm B w mode hB).symm)

/-- `modeSubdivisionIndex` preserves underlying numeric vertex IDs. -/
theorem modeSubdivisionIndex_val
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (a : Vertex
      (Fin (((modeConfigurationInstance ntm B w mode hB).n - 1) + 1) ×
        Fin (modeConfigurationInstance ntm B w mode hB).n)
      (radixSubdivisionSize ntm w.length B).chainBound) :
    (modeSubdivisionIndex ntm B w mode hB a).val =
      (STCON.subdivisionIndex (modeConfigurationInstance ntm B w mode hB)
        (radixSubdivisionSize ntm w.length B).chainBound a).val :=
  rfl

/-- `radixSeedSearchSetup`'s source and target IDs coincide with the subdivided start and sink root
indices. -/
theorem radixSetup_endpoints
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    ((radixSeedSearchSetup ntm w.length B).sourceID,
      (radixSeedSearchSetup ntm w.length B).targetID) =
      ((STCON.subdivisionIndex (modeConfigurationInstance ntm B w mode hB)
          (radixSubdivisionSize ntm w.length B).chainBound
          (root (radixSubdivisionSize ntm w.length B).chainBound
            (STCON.layeredCoordinates (modeConfigurationInstance ntm B w mode hB)
              (STCON.layeredStart (modeConfigurationInstance ntm B w mode hB))))).val,
        (STCON.subdivisionIndex (modeConfigurationInstance ntm B w mode hB)
          (radixSubdivisionSize ntm w.length B).chainBound
          (root (radixSubdivisionSize ntm w.length B).chainBound
            (STCON.layeredCoordinates (modeConfigurationInstance ntm B w mode hB)
              (STCON.layeredTarget (modeConfigurationInstance ntm B w mode hB))))).val) := by
  let I := modeConfigurationInstance ntm B w mode hB
  let bound := (radixSubdivisionSize ntm w.length B).chainBound
  change radixEndpointIDs (radixLayeredParameters ntm w.length B, bound) = _
  rw [STCON.subdivisionIndex_root_val, STCON.subdivisionIndex_root_val]
  change (rootID _ _, rootID _ _) = (rootID (I.s.val + I.n * 0) _,
    rootID (I.t.val + I.n * (I.n - 1)) _)
  simp only [radixLayeredParameters, I, modeConfigurationInstance, Nat.mul_zero, Nat.add_zero,
    Nat.add_sub_cancel]
  rfl

/-- Both endpoint IDs of `radixSeedSearchSetup` are strictly less than `radixVertexCount`. -/
theorem radixSetup_endpoints_lt
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ)
    (hB : Fintype.card (Option State) + 1 < B) :
    (radixSeedSearchSetup ntm n B).sourceID < radixVertexCount ntm n B ∧
    (radixSeedSearchSetup ntm n B).targetID < radixVertexCount ntm n B := by
  have hids := radixSetup_endpoints ntm B (List.replicate n false) .overflow hB
  have hv := radixSetup_vertexCount ntm B (List.replicate n false) .overflow hB
  rw [List.length_replicate] at hids hv
  rw [hv, (Prod.mk.inj hids).1, (Prod.mk.inj hids).2]
  exact ⟨(STCON.subdivisionIndex _ _ _).isLt, (STCON.subdivisionIndex _ _ _).isLt⟩

/-- Original-vertex count of the subdivision setup matches the layered graph's vertex count. -/
theorem radixSetup_originalCount
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    (radixSubdivisionSize ntm w.length B).originalCount =
      (((modeConfigurationInstance ntm B w mode hB).n - 1) + 1) *
        (modeConfigurationInstance ntm B w mode hB).n :=
  Nat.mul_comm _ _

/-- `originalSourceID` agrees with `originalRootID` under `STCON.subdivisionIndex`. -/
theorem radixSetup_originalSourceID_eq
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (position : Fin ((((modeConfigurationInstance ntm B w mode hB).n - 1) + 1) *
      (modeConfigurationInstance ntm B w mode hB).n)) :
    (radixSeedSearchSetup ntm w.length B).originalSourceID position.val =
      (originalRootID (STCON.subdivisionIndex (modeConfigurationInstance ntm B w mode hB)
        (radixSubdivisionSize ntm w.length B).chainBound) position).val := by
  rw [STCON.SeedSearchSetup.originalSourceID, originalRootID, STCON.subdivisionIndex_root_val,
    Equiv.apply_symm_apply]

/-- Every original-source root ID lies below `radixVertexCount`. -/
theorem radixSetup_originalSourceID_lt
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) {position : ℕ}
    (hpos : position < (radixSubdivisionSize ntm n B).originalCount) :
    (radixSeedSearchSetup ntm n B).originalSourceID position < radixVertexCount ntm n B := by
  rw [STCON.SeedSearchSetup.originalSourceID, rootID]
  exact (Nat.mul_lt_mul_of_pos_left hpos (Nat.succ_pos _)).trans_eq (Nat.mul_comm _ _)

/-- The seed limit of `radixSeedSearchSetup` equals `2 ^ seedWidth`. -/
theorem radixSetup_seedLimit (ntm : MultiTapeNTM k Bool State) (n B : ℕ) :
    (radixSeedSearchSetup ntm n B).parameters.search.seedLimit =
      2 ^ (radixSeedSearchSetup ntm n B).parameters.search.seedWidth :=
  rfl

private theorem modeSubdivisionLayeredCall_eq
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (a b : STCON.LayeredGraphVertex (modeConfigurationInstance ntm B w mode hB))
    (fromOffset toOffset : ℕ) (ctx : STCON.JustesenSubdivisionContext)
    (hgraph : ctx.parameters.graph = radixLayeredParameters ntm w.length B) :
    STCON.subdivisionLayeredCall (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph)
      ⟨ctx,
        (finProdFinEquiv (STCON.layeredCoordinates _ a)).val,
        (finProdFinEquiv (STCON.layeredCoordinates _ b)).val, fromOffset, toOffset⟩ =
      .inl (modeLayeredQueryRequest ntm B w mode hB a b) := by
  simp only [STCON.subdivisionLayeredCall, modeLayeredQueryRequest, hgraph]
  congr 2
  · exact finProdFinEquiv_val_div _
  · exact finProdFinEquiv_val_mod _
  · exact finProdFinEquiv_val_div _
  · exact finProdFinEquiv_val_mod _

private theorem modeSubdivisionLayeredCall_vertex_eq
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (u v : Fin (radixVertexCount ntm w.length B)) :
    decodeFlatQuery
        ⟨radixSubdivisionContext ntm w.length B seed.val,
          (radixSubdivisionSize ntm w.length B).chainBound, u.val, v.val⟩ =
      ⟨radixSubdivisionContext ntm w.length B seed.val,
        (finProdFinEquiv ((modeSubdivisionIndex ntm B w mode hB).symm u).vertex).val,
        (finProdFinEquiv ((modeSubdivisionIndex ntm B w mode hB).symm v).vertex).val,
        ((modeSubdivisionIndex ntm B w mode hB).symm u).offset.val,
        ((modeSubdivisionIndex ntm B w mode hB).symm v).offset.val⟩ ∧
    STCON.subdivisionLayeredCall
        (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph)
        ⟨radixSubdivisionContext ntm w.length B seed.val,
          (finProdFinEquiv ((modeSubdivisionIndex ntm B w mode hB).symm u).vertex).val,
          (finProdFinEquiv ((modeSubdivisionIndex ntm B w mode hB).symm v).vertex).val,
          ((modeSubdivisionIndex ntm B w mode hB).symm u).offset.val,
          ((modeSubdivisionIndex ntm B w mode hB).symm v).offset.val⟩ =
      .inl (modeLayeredQueryRequest ntm B w mode hB
        ((STCON.layeredCoordinates (modeConfigurationInstance ntm B w mode hB)).symm
          ((modeSubdivisionIndex ntm B w mode hB).symm u).vertex)
        ((STCON.layeredCoordinates (modeConfigurationInstance ntm B w mode hB)).symm
          ((modeSubdivisionIndex ntm B w mode hB).symm v).vertex)) := by
  let I := modeConfigurationInstance ntm B w mode hB
  let size := radixSubdivisionSize ntm w.length B
  let index := modeSubdivisionIndex ntm B w mode hB
  let a := index.symm u
  let b := index.symm v
  let au := (STCON.layeredCoordinates I).symm a.vertex
  let bv := (STCON.layeredCoordinates I).symm b.vertex
  let ctx := radixSubdivisionContext ntm w.length B seed.val
  have huval : (STCON.subdivisionIndex I size.chainBound a).val = u.val := by
    rw [← modeSubdivisionIndex_val ntm B w mode hB, Equiv.apply_symm_apply]
  have hvval : (STCON.subdivisionIndex I size.chainBound b).val = v.val := by
    rw [← modeSubdivisionIndex_val ntm B w mode hB, Equiv.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · rw [← huval, ← hvval, STCON.subdivisionIndex_apply, STCON.subdivisionIndex_apply,
      decodeFlatQuery_flatIndex]
  · have h := modeSubdivisionLayeredCall_eq ntm B w mode hB au bv a.offset.val b.offset.val ctx rfl
    rwa [(STCON.layeredCoordinates I).apply_symm_apply a.vertex,
      (STCON.layeredCoordinates I).apply_symm_apply b.vertex] at h

/-- The weighted subdivision callback halts at step 3 (and not before) with the adjacency bit of
the Justesen-weighted subdivided layered graph. -/
theorem modeWeightedSubdivisionCallback_agrees
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (u v : Fin (radixVertexCount ntm w.length B)) :
    (∀ t < 3, (modeWeightedSubdivisionCallback ntm mode).halted
      ((modeWeightedSubdivisionCallback ntm mode).runFrom w
        (STCON.justesenSubdivisionEdgeStart
          (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val)) t) = false) ∧
    ∃ answer,
      (modeWeightedSubdivisionCallback ntm mode).runFrom w
        (STCON.justesenSubdivisionEdgeStart
          (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val)) 3 =
        .inl (.inr answer) ∧
      (modeWeightedSubdivisionCallback ntm mode).halted
        ((modeWeightedSubdivisionCallback ntm mode).runFrom w
          (STCON.justesenSubdivisionEdgeStart
            (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val)) 3) = true ∧
      (answer = true ↔
        (graph (STCON.layeredDigraph (modeConfigurationInstance ntm B w mode hB))
          (generatedWeight ((BitString.equivFin _).symm seed))
          (radixSubdivisionSize ntm w.length B).chainBound).Adj
            ((modeSubdivisionIndex ntm B w mode hB).symm u)
            ((modeSubdivisionIndex ntm B w mode hB).symm v)) := by
  let I := modeConfigurationInstance ntm B w mode hB
  let size := radixSubdivisionSize ntm w.length B
  let index := modeSubdivisionIndex ntm B w mode hB
  let ctx := radixSubdivisionContext ntm w.length B seed.val
  let M := modeWeightedSubdivisionCallback ntm mode
  let start := STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val)
  let a := index.symm u
  let b := index.symm v
  let au := (STCON.layeredCoordinates I).symm a.vertex
  let bv := (STCON.layeredCoordinates I).symm b.vertex
  let q : Query STCON.JustesenSubdivisionContext :=
    ⟨ctx, (finProdFinEquiv a.vertex).val, (finProdFinEquiv b.vertex).val,
      a.offset.val, b.offset.val⟩
  let weight := sourceWeight (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph.width)
    STCON.JustesenSubdivisionContext.rank
    modeSubdivisionSeedWidth modeSubdivisionCodeBit
  -- Decode the flat edge query and match both the inner layered callback and the Justesen weight.
  obtain ⟨hdec, hreq⟩ := modeSubdivisionLayeredCall_vertex_eq ntm B w mode hB seed u v
  obtain ⟨edge, hrun, hedge⟩ := modeLayeredCallback_agrees ntm B w mode hB au bv
  have hwidth : modeSubdivisionSeedWidth ctx = codeLength I.n (I.n - 1) := by
    change (2 ^ codeLength I.n (I.n - 1) : ℕ).size - 1 = _
    rw [Nat.size_pow, Nat.add_sub_cancel]
  have hw : weight q = generatedWeight ((BitString.equivFin _).symm seed) a.vertex :=
    sourceWeight_eq_generatedWeight _ _ _ _ ctx seed a.vertex _ _ _ rfl rfl hwidth
      (fieldContext_indexedBit_eq a.vertex.2)
  -- Run the outer subdivision callback for 3 steps and apply `edgeQuery_agrees`.
  have htime := modeLayeredCallback_first_halt ntm mode w
    (modeLayeredQueryRequest ntm B w mode hB au bv)
  rw [← hreq] at htime
  let start := STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val)
  have hstartEq :
      STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val) = .inl (.inl q) := by
    change flatCallbackStart ⟨ctx, size.chainBound, u.val, v.val⟩ = .inl (.inl q)
    rw [flatCallbackStart, hdec]
  have hfinal : M.runFrom w (.inl (.inl q)) 3 = .inl (.inr (edgeQuery q (weight q) edge)) := by
    dsimp only [M, modeWeightedSubdivisionCallback]
    rw [callback_runFrom _ _ _ _ _ _ 1 htime.1 htime.2, hreq, hrun]
    rfl
  obtain ⟨hbefore, hafter⟩ := callback_first_halt _ _ weight (Sum.elim (fun _ => false) id)
    w q 1 htime.1 htime.2
  refine ⟨fun t ht => hstartEq ▸ hbefore t ht, _, hstartEq ▸ hfinal, hstartEq ▸ hafter, ?_⟩
  rw [hw]
  exact edgeQuery_agrees (STCON.layeredDigraph I)
    (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding) _ size.chainBound ctx a b edge hedge

/-- Boolean adjacency predicate of the Justesen-weighted subdivided layered graph at radix `B`. -/
@[expose] noncomputable def modeSubdivisionAdjacent
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (u v : Fin (radixVertexCount ntm w.length B)) : Bool :=
  let I := modeConfigurationInstance ntm B w mode hB
  let size := radixSubdivisionSize ntm w.length B
  let index := modeSubdivisionIndex ntm B w mode hB
  let G := graph (STCON.layeredDigraph I) (generatedWeight ((BitString.equivFin _).symm seed))
    size.chainBound
  @decide (G.Adj (index.symm u) (index.symm v)) (Classical.propDecidable _)

/-- Propositional adjacency relation corresponding to `modeSubdivisionAdjacent`. -/
noncomputable abbrev modeSubdivisionEdge
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (u v : Fin (radixVertexCount ntm w.length B)) : Prop :=
  modeSubdivisionAdjacent ntm B w mode hB seed u v = true

/-- At step 3, `modeWeightedSubdivisionCallback` is halted and its `callbackVerdict` equals
`modeSubdivisionAdjacent`. -/
theorem modeSubdivisionEdge_halts_and_agrees
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (u v : Fin (radixVertexCount ntm w.length B)) :
    (modeWeightedSubdivisionCallback ntm mode).halted
      ((modeWeightedSubdivisionCallback ntm mode).runFrom w
        (STCON.justesenSubdivisionEdgeStart
          (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val)) 3) = true ∧
    callbackVerdict
      ((modeWeightedSubdivisionCallback ntm mode).runFrom w
        (STCON.justesenSubdivisionEdgeStart
          (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val)) 3) =
      modeSubdivisionAdjacent ntm B w mode hB seed u v := by
  obtain ⟨_, answer, hrun, hhalt, hadj⟩ :=
    modeWeightedSubdivisionCallback_agrees ntm B w mode hB seed u v
  refine ⟨hhalt, Bool.eq_iff_iff.mpr ?_⟩
  have hv :
      callbackVerdict ((modeWeightedSubdivisionCallback ntm mode).runFrom w
        (STCON.justesenSubdivisionEdgeStart
          (radixSubdivisionContext ntm w.length B seed.val, u.val, v.val)) 3) = answer := by
    rw [hrun]
    rfl
  simpa only [hv, modeSubdivisionAdjacent, decide_eq_true_eq] using hadj

/-! ### Bit-length bounds for round `j` -/

/-- Named bit-length bounds for all configuration-graph, setup, and field-context components at
radix round `j` on input `w`. -/
structure RadixComponentLengths
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) : Prop where
  /-- Encoded `vertexBound` of `roundRadix State w.length j`. -/
  vertexBound_le :
    (encNat (vertexBound (k := k) (roundRadix State w.length j))).length ≤
      cN k State * (j + Nat.log2 w.length + 1)
  /-- Encoded radix `roundRadix State w.length j`. -/
  radix_le :
    (encNat (roundRadix State w.length j)).length ≤
      cN k State * (j + Nat.log2 w.length + 1)
  /-- Encoded input length `w.length`. -/
  inputLength_le :
    (encNat w.length).length ≤
      cN k State * (j + Nat.log2 w.length + 1)
  /-- Encoded `radixLayeredParameters` at round `j`. -/
  layeredParameters_le :
    (STCON.encLayeredParameters
      (radixLayeredParameters ntm w.length (roundRadix State w.length j))).length ≤
      cLP k State * (j + Nat.log2 w.length + 1)
  /-- Encoded `radixSeedSearchSetup` at round `j`. -/
  setup_le :
    (STCON.encSeedSearchSetup
      (radixSeedSearchSetup ntm w.length (roundRadix State w.length j))).length ≤
      cSetup k State * (j + Nat.log2 w.length + 1)
  /-- Encoded `radixFieldContext` at round `j`. -/
  field_le :
    (encFieldContext (radixFieldContext k (roundRadix State w.length j))).length ≤
      cField k State * (j + Nat.log2 w.length + 1)

private theorem length_encNat_vertexBound_roundRadix (n j : ℕ) :
    (encNat (vertexBound (k := k) (roundRadix State n j))).length ≤
      cN k State * (j + Nat.log2 n + 1) := by
  rw [length_encNat_eq_size]
  have h := vertexWidth_roundRadix_le k State n j
  rw [vertexWidth] at h
  have hb : 1 ≤ j + Nat.log2 n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  dsimp only [cN]
  have h1 : 2 * j + Nat.log2 n + Fintype.card (Option State) + 4 ≤
      (Fintype.card (Option State) + 6) * (j + Nat.log2 n + 1) := by
    nlinarith
  have h2 := Nat.mul_le_mul_left (Fintype.card (Register k)) h1
  nlinarith

private theorem length_radix_setup_of_lp
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ)
    (hLP : (STCON.encLayeredParameters
      (radixLayeredParameters ntm w.length (roundRadix State w.length j))).length ≤
        cLP k State * (j + Nat.log2 w.length + 1)) :
    (STCON.encSeedSearchSetup
      (radixSeedSearchSetup ntm w.length (roundRadix State w.length j))).length ≤
      cSetup k State * (j + Nat.log2 w.length + 1) := by
  let B := roundRadix State w.length j
  let b := j + Nat.log2 w.length + 1
  let lp := radixLayeredParameters ntm w.length B
  let sp := STCON.seedSearchParameters lp
  change (STCON.encLayeredParameters lp).length ≤ cLP k State * b at hLP
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  -- Bound the seed-search parameters via the linear output-length witness.
  have hSP : (STCON.encSeedSearchParameters sp).length ≤ cSP k State * b := by
    have h1 := Classical.choose_spec STCON.seedSearchParameters_inSpace.length_le lp
    have h2 : (STCON.encLayeredParameters lp).length + 1 ≤ (cLP k State + 1) * b := by
      linarith only [hLP, hb]
    simpa only [cSP, Nat.mul_assoc] using h1.trans (Nat.mul_le_mul_left coeffSeedSearchParams h2)
  have hchain : (encNat sp.search.subdivision.chainBound).length ≤
      (STCON.encSeedSearchParameters sp).length :=
    (encSubdivisionSize_chainBound_length_le _).trans
      ((encSeedSearchSize_subdivision_length_le _).trans
        (STCON.encSeedSearchParameters_search_length_le _))
  -- Bound the endpoint-ID pair and assemble the framed `SeedSearchSetup` length.
  have hEP : (encProd encNat encNat (radixEndpointIDs
      (lp, sp.search.subdivision.chainBound))).length ≤ cEP k State * b := by
    have h1 := Classical.choose_spec radixEndpointIDs_inSpace.length_le
      (lp, sp.search.subdivision.chainBound)
    have h2 : (encProd STCON.encLayeredParameters encNat
        (lp, sp.search.subdivision.chainBound)).length + 1 ≤
        (2 * cLP k State + cSP k State + 4) * b := by
      simp only [length_encProd]
      linarith only [hLP, hchain, hSP, hb]
    simpa only [cEP, Nat.mul_assoc] using h1.trans (Nat.mul_le_mul_left coeffEndpointIDs h2)
  have hfst : (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).fst).length ≤
      cEP k State * b := by enc_len at hEP
  have hsnd : (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).snd).length ≤
      cEP k State * b := by enc_len at hEP
  have h1 : (STCON.encSeedSearchSetup (radixSeedSearchSetup ntm w.length B)).length ≤
      2 * (STCON.encSeedSearchParameters sp).length +
        2 * (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).fst).length +
        (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).snd).length + 4 := by
    enc_len [STCON.encSeedSearchSetup_apply, STCON.encSeedSearchSetupFields,
      radixSeedSearchSetup, radixSetupOfParameters, sp, lp, STCON.seedSearchParameters]
  change (STCON.encSeedSearchSetup (radixSeedSearchSetup ntm w.length B)).length ≤
    cSetup k State * b
  dsimp only [cSetup]
  linarith only [h1, hSP, hfst, hsnd, hb]

/-- Linear bit-length bounds in `j + Nat.log2 w.length + 1` for all round-`j` components. -/
theorem length_radix_components
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) :
    RadixComponentLengths ntm w j := by
  let B := roundRadix State w.length j
  let b := j + Nat.log2 w.length + 1
  let N := vertexBound (k := k) B
  let lp := radixLayeredParameters ntm w.length B
  let field := radixFieldContext k B
  have hcard : 0 < Fintype.card (Register k) := Fintype.card_pos_iff.mpr ⟨.inputPos⟩
  have hN : (encNat N).length ≤ cN k State * b := length_encNat_vertexBound_roundRadix w.length j
  have hBlen : (encNat B).length ≤ cN k State * b :=
    (length_encNat_mono (Nat.le_self_pow (Nat.ne_of_gt hcard) _)).trans hN
  have hwlen : (encNat w.length).length ≤ cN k State * b :=
    (length_encNat_mono ((Nat.le_add_right w.length 2).trans
      ((le_startRadix w.length).trans (startRadix_le_roundRadix _ _)))).trans hBlen
  have hsLen : (encNat (startID ntm B)).length ≤ cN k State * b :=
    (length_encNat_mono (startID_lt (card_lt_roundRadix w.length j)).le).trans hN
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hWlen : (encNat (N + 1)).length ≤ cN k State * b + 2 := by
    have hadd := length_encNat_add_le_add N 1
    have h1 : (encNat 1).length = 1 := rfl
    omega
  have hLP : (STCON.encLayeredParameters lp).length ≤ cLP k State * b := by
    have h1 : (STCON.encLayeredParameters lp).length ≤
        2 * (encNat w.length).length + 2 * (encNat B).length + 2 * (encNat (N + 1)).length +
          (encNat (startID ntm B)).length + 6 := by
      enc_len [STCON.encLayeredParameters_apply, STCON.encLayeredParametersFields, lp,
        radixLayeredParameters, N]
    dsimp only [cLP]
    linarith only [h1, hwlen, hBlen, hWlen, hsLen, hb]
  have hField : (encFieldContext field).length ≤ cField k State * b := by
    have h1 := Classical.choose_spec Cslib.Code.JustesenFamily.fieldContext_inSpace.length_le
      (N + 1, N)
    have h2 : (encProd encNat encNat (N + 1, N)).length + 1 ≤ (4 * cN k State + 8) * b := by
      simp only [length_encProd]
      linarith only [hWlen, hN, hb]
    dsimp only [field, radixFieldContext]
    simpa only [cField, Nat.mul_assoc] using h1.trans (Nat.mul_le_mul_left coeffFieldContext h2)
  exact ⟨hN, hBlen, hwlen, hLP, length_radix_setup_of_lp ntm w j hLP, hField⟩

/-- Encoded length of the subdivided vertex count at round `j`. -/
theorem length_radixSubdivision_vertexCount_le
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) :
    (encNat (radixVertexCount ntm w.length (roundRadix State w.length j))).length ≤
      cSetup k State * (j + Nat.log2 w.length + 1) :=
  ((encSubdivisionSize_vertexCount_length_le _).trans
    (STCON.encSeedSearchSetup_subdivision_length_le _)).trans
    (length_radix_components ntm w j).setup_le

/-- Encoded length of the Justesen subdivision context at round `j` and seed `rank`. -/
theorem length_radixSubdivisionContext
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j rank : ℕ)
    (hrank : rank < (radixSeedSearchSetup ntm w.length
      (roundRadix State w.length j)).parameters.search.seedLimit) :
    (STCON.encJustesenSubdivisionContext
      (radixSubdivisionContext ntm w.length (roundRadix State w.length j) rank)).length ≤
      cCtx k State * (j + Nat.log2 w.length + 1) := by
  let B := roundRadix State w.length j
  let setup := radixSeedSearchSetup ntm w.length B
  have hcomp := length_radix_components ntm w j
  have hSetup := hcomp.setup_le
  have hField := hcomp.field_le
  have hp : (STCON.encSeedSearchParameters setup.parameters).length ≤
      (STCON.encSeedSearchSetup setup).length :=
    STCON.encSeedSearchSetup_parameters_length_le setup
  have hr : (encNat rank).length ≤ (STCON.encSeedSearchSetup setup).length :=
    (length_encNat_mono hrank.le).trans
      ((encSeedSearchSize_seedLimit_length_le _).trans
        ((STCON.encSeedSearchParameters_search_length_le _).trans hp))
  have hb : 1 ≤ j + Nat.log2 w.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  simp only [radixSubdivisionContext, STCON.encJustesenSubdivisionContext_apply,
    STCON.encJustesenSubdivisionContextFields, length_encProd]
  dsimp only [cCtx]
  nlinarith

private theorem length_decodeFlatQuery_radix_le
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ)
    (seed : Fin (modeSeedCount k (roundRadix State w.length j)))
    (u v : Fin (radixVertexCount ntm w.length (roundRadix State w.length j))) :
    (encQuery STCON.encJustesenSubdivisionContext
      (decodeFlatQuery ⟨radixSubdivisionContext ntm w.length (roundRadix State w.length j) seed.val,
        (radixSubdivisionSize ntm w.length (roundRadix State w.length j)).chainBound,
        u.val, v.val⟩)).length ≤
      (coeffDecodeFlatQuery + 1) * (5 * cSetup k State + 2 * cCtx k State + 12) *
        (j + Nat.log2 w.length + 1) := by
  let B := roundRadix State w.length j
  let setup := radixSeedSearchSetup ntm w.length B
  let size := radixSubdivisionSize ntm w.length B
  let ctx := radixSubdivisionContext ntm w.length B seed.val
  let flat : FlatQuery STCON.JustesenSubdivisionContext := ⟨ctx, size.chainBound, u.val, v.val⟩
  let b := j + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hSetup := (length_radix_components ntm w j).setup_le
  have hctx : (STCON.encJustesenSubdivisionContext ctx).length ≤ cCtx k State * b :=
    length_radixSubdivisionContext ntm w j seed.val seed.isLt
  have hn := length_radixSubdivision_vertexCount_le ntm w j
  have hcbLen : (encNat size.chainBound).length ≤ cSetup k State * b :=
    ((encSubdivisionSize_chainBound_length_le size).trans
      (STCON.encSeedSearchSetup_subdivision_length_le setup)).trans hSetup
  have huLen : (encNat u.val).length ≤ cSetup k State * b := (length_encNat_mono u.isLt.le).trans hn
  have hvLen : (encNat v.val).length ≤ cSetup k State * b := (length_encNat_mono v.isLt.le).trans hn
  have hflatLen : (encFlatQuery STCON.encJustesenSubdivisionContext flat).length + 1 ≤
      (5 * cSetup k State + 2 * cCtx k State + 12) * b := by
    have h1 : (encFlatQuery STCON.encJustesenSubdivisionContext flat).length ≤
        2 * (STCON.encJustesenSubdivisionContext ctx).length +
        2 * (encNat size.chainBound).length + 2 * (encNat u.val).length +
        (encNat v.val).length + 6 := by
      enc_len [encFlatQuery_apply, encFlatQueryFields, flat]
    linarith only [h1, hctx, hcbLen, huLen, hvLen, hb]
  have hdecSpec := Classical.choose_spec
    (QueryMachine.Subdivision.decodeFlatQuery_inSpace
      STCON.encJustesenSubdivisionContext).length_le flat
  rw [Nat.mul_assoc]
  exact (hdecSpec.trans (Nat.mul_le_mul_left coeffDecodeFlatQuery hflatLen)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ coeffDecodeFlatQuery))

/-- Encoded-state length bound for every step `t ≤ 3` of `modeWeightedSubdivisionCallback` at
round `j`. -/
theorem modeSubdivisionEdge_states_le
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (seed : Fin (modeSeedCount k (roundRadix State w.length j)))
    (u v : Fin (radixVertexCount ntm w.length (roundRadix State w.length j)))
    {t : ℕ} (ht : t ≤ 3) :
    (STCON.encJustesenSubdivisionState
      ((modeWeightedSubdivisionCallback ntm mode).runFrom w
        (STCON.justesenSubdivisionEdgeStart
          (radixSubdivisionContext ntm w.length (roundRadix State w.length j) seed.val,
            u.val, v.val)) t)).length ≤
      cEdgeRaw k State * (j + Nat.log2 w.length + 1) := by
  let B := roundRadix State w.length j
  let hB := card_lt_roundRadix (State := State) w.length j
  let I := modeConfigurationInstance ntm B w mode hB
  let size := radixSubdivisionSize ntm w.length B
  let ctx := radixSubdivisionContext ntm w.length B seed.val
  let M := modeWeightedSubdivisionCallback ntm mode
  let start := STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val)
  let b := j + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hcomp := length_radix_components ntm w j
  have hN : (encNat (vertexBound (k := k) B)).length ≤ cN k State * b := hcomp.vertexBound_le
  have hBlen : (encNat B).length ≤ cN k State * b := hcomp.radix_le
  have hwlen : (encNat w.length).length ≤ cN k State * b := hcomp.inputLength_le
  let index := modeSubdivisionIndex ntm B w mode hB
  let au := (STCON.layeredCoordinates I).symm (index.symm u).vertex
  let bu := (STCON.layeredCoordinates I).symm (index.symm v).vertex
  let req := modeLayeredQueryRequest ntm B w mode hB au bu
  let flat : FlatQuery STCON.JustesenSubdivisionContext := ⟨ctx, size.chainBound, u.val, v.val⟩
  -- Relate the flat subdivision call to the inner layered query request and bound its state length.
  obtain ⟨hdec, hreqBase⟩ := modeSubdivisionLayeredCall_vertex_eq ntm B w mode hB seed u v
  have hreqEq : STCON.subdivisionLayeredCall
      (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph)
      (decodeFlatQuery flat) = .inl req := by rwa [hdec]
  have htime := modeLayeredCallback_first_halt ntm mode w req
  have hcb (i : ℕ) : (STCON.encLayeredCallback
      ((modeLayeredCallback ntm mode).runFrom w (.inl req) i)).length ≤
      12 * (cN k State * b) + 16 := by
    refine (modeLayeredCallback_states_le ntm mode w req i).trans ?_
    have hL (m : ℕ) (hm : m ≤ vertexBound (k := k) B) :
        (encNat m).length ≤ cN k State * b := (length_encNat_mono hm).trans hN
    have hqlen : (STCON.encLayeredQuery req).length ≤ 12 * (cN k State * b) + 14 := by
      have h1 : (STCON.encLayeredQuery req).length ≤
          2 * (encNat B).length + 2 * (encNat w.length).length +
          2 * (encNat au.val.layer).length + 2 * (encNat au.val.vertex.val).length +
          2 * (encNat bu.val.layer).length + 2 * (encNat bu.val.vertex.val).length + 14 := by
        enc_len [STCON.encLayeredQuery_apply, STCON.encLayeredQueryFields, req,
          modeLayeredQueryRequest, encOption_none]
      have := hL _ au.property
      have := hL _ (Nat.le_of_lt_succ au.val.vertex.isLt)
      have := hL _ bu.property
      have := hL _ (Nat.le_of_lt_succ bu.val.vertex.isLt)
      omega
    omega
  -- Combine the outer `callback_states_le` bound with the decoded flat-query length.
  rw [← hreqEq] at htime hcb
  have hst := QueryMachine.Subdivision.callback_states_le STCON.encJustesenSubdivisionContext
    STCON.encLayeredCallback (modeLayeredCallback ntm mode)
    (STCON.subdivisionLayeredCall (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph))
    (sourceWeight (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph.width)
      STCON.JustesenSubdivisionContext.rank
      modeSubdivisionSeedWidth modeSubdivisionCodeBit)
    (Sum.elim (fun _ => false) id) w (decodeFlatQuery flat) 1 _ _
    htime.1 htime.2 le_rfl (fun i _ => hcb i) t ht
  have hdecLen := length_decodeFlatQuery_radix_le ntm w j seed u v
  change (encQuery STCON.encJustesenSubdivisionContext (decodeFlatQuery flat)).length ≤
    (coeffDecodeFlatQuery + 1) * (5 * cSetup k State + 2 * cCtx k State + 12) * b at hdecLen
  have h24 : 22 ≤ 24 * b := by omega
  calc
    (STCON.encJustesenSubdivisionState (M.runFrom w start t)).length
      ≤ 2 * (encQuery STCON.encJustesenSubdivisionContext (decodeFlatQuery flat)).length +
          (12 * (cN k State * b) + 16) + 6 := hst
    _ ≤ 2 * ((coeffDecodeFlatQuery + 1) * (5 * cSetup k State + 2 * cCtx k State + 12) * b) +
          12 * (cN k State * b) + 24 * b := by linarith only [hdecLen, h24]
    _ = cEdgeRaw k State * b := by
      dsimp only [cEdgeRaw]
      ring

end GraphSemantics

end Cslib.Complexity.UnambiguousRadix
