/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSortLeaves
public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedGraph
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagConsumerOrder

/-!
# Advice-slice ranges of the augmented circuit DAG

`augmentedDagSlice` builds the circuit DAG of the augmented public circuit from a slice
`(base, addrs, vals)` of the advice of the public clock's memory check. The slice enters only
through the substitution node at `augmentedDagAdviceSubIdx t p`, which lays out the
`2 ^ d` records sorted by the advice checker, `d = Nat.clog 2 (adviceLen + t)`: blank padding
records first, then the `adviceLen` advice rows, then the `t` live rows of the clock
(`DagWires.adviceSubstSliceExpr`). The traced sorter of the advice checker splits into
`2 ^ (d - 1)` comparator leaves, and leaf `q` reads records `2 * q` and `2 * q + 1`.

This file computes from the DAG alone the advice rows of the comparator leaves that a window of
the root's gates or argument slots meets: `adviceGateSliceRange` and `adviceLinkSliceRange` locate
the sorter through the nodes after the substitution (`sortTraceOfAtc`), count the comparator
leaves that start before the ends of the window (`Dag.findLeafForGate`, `Dag.findLeafForArg`) and
return the advice rows of those leaves. It shows that each range has at most twice as many rows as
the window has positions, plus a constant, and that every slice gives the same root, the same
cache and the same ranges, since slices differ only in the substitution node. So the ranges can be
computed on any slice, for instance on the empty one.

## Main definitions

* `sortTraceOfAtc`: the sorter of the memory checker below an advice check node.
* `adviceSliceRange`: the advice rows of the comparator leaves that a window meets.
* `adviceGateSliceRange`, `adviceLinkSliceRange`: these rows for a window of gates and for a
  window of argument slots of the root of `augmentedDagSlice`.

## Main results

* `augmentedDagSlice_traceCheck`: the advice check node of `augmentedDagSlice` sits at
  `augmentedDagAdviceSubIdx t p + 12 + 39 * d` and composes the memory checker
  `DagState.buildTraceCheck` with the substitution node.
* `augmentedDagSlice_realizes_clock`: node `augmentedDagAdviceSubIdx t p - 3` realizes the event
  circuitry of the public clock.
* `augmentedDagSlice_sortLeafSpec`: from depth one on, the sorter of the advice checker satisfies
  `Dag.SortLeafSpec`.
* `augmentedDagSlice_sameExcept`: two slices give the same nodes except for the substitution.
* `augmentedDagSlice_cache_eq`: all slices give the same root and cache.
* `augmentedDagSlice_cache_root`: at the root of every slice, the cache counts the gates of
  `augmentedGraphCircuit`, and its argument slots and outputs are the consumers of that circuit.
* `augmentedDagSlice_adviceSliceRange_eq`: all slices give the same gate and link ranges.
* `adviceGateSliceRange_len_le`, `adviceLinkSliceRange_len_le`: the range of a window of `cnt`
  gates has at most `2 * cnt + 2` rows, and the range of a window of `cnt` argument slots at most
  `2 * cnt + 4`.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Circuits.Boolean.Dag Circuits.Boolean.DagState
open BitonicSort (arity)
open Jobs PublicCount RowAdjacency
open scoped DagState

/-! ### Advice-slice ranges -/

section Ranges

variable {W S F : Type*}

/-- The sorter below the advice check node `atc`: the node reached from the later part of the
composition `atc`, the memory checker, by following the earlier parts of three compositions, or
`none` if one of these nodes is not a composition. On `augmentedDagSlice` the advice check node is
`augmentedDagAdviceSubIdx t p + 12 + 39 * d`, and this is the root of the traced sorter of its
memory checker. -/
@[expose] def sortTraceOfAtc (D : Dag W S F) (atc : ℕ) : Option ℕ := do
  let tc ← compChild? D Prod.fst atc
  let mid ← compChild? D Prod.snd tc
  let srt ← compChild? D Prod.snd mid
  compChild? D Prod.snd srt

/-- The advice rows `(base, len)` of the comparator leaves that a window `[lo, lo + cnt)` of
positions meets, where the sorter `sortTraceOfAtc D (subIdx + 12 + 39 * d)` of depth
`d = Nat.clog 2 (adviceLen + t)` starts at position `off` and `leaves d st cut` counts its leaves
that start before position `cut` of it. The leaves of the window run from
`leaves d st (lo - off + 1) - back`, which looks back `back - 1` more leaves, up to
`leaves d st (lo + cnt - off)`. Leaf `q` reads records `2 * q` and `2 * q + 1`, and the first
`2 ^ d - (adviceLen + t)` records are padding, so the rows are clipped to `[0, adviceLen)`. -/
@[expose] def adviceSliceRange (D : Dag WireExpr SubstExpr AugFamily) (leaves : ℕ → ℕ → ℕ → ℕ)
    (off back subIdx adviceLen t lo cnt : ℕ) : ℕ × ℕ :=
  let d := Nat.clog 2 (adviceLen + t)
  let Z := 2 ^ d - (adviceLen + t)
  let st := (sortTraceOfAtc D (subIdx + 12 + 39 * d)).getD 0
  let qLo := leaves d st (lo - off + 1) - back
  let qHi := leaves d st (lo + cnt - off)
  let base := min adviceLen (2 * qLo - Z)
  let hiRow := min adviceLen (2 * qHi - Z)
  (base, hiRow - base)

/-- The advice rows of the comparator leaves of the sorter that the gates `[gLo, gLo + cnt)` of the
root of `augmentedDagSlice` meet, with the advice substitution at node `subIdx`. The gates of the
sorter follow the gates of the public clock's event circuitry, node `subIdx - 3`, and the two
constant gates of the substitution. -/
@[expose] def adviceGateSliceRange (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    (subIdx adviceLen t gLo cnt : ℕ) : ℕ × ℕ :=
  adviceSliceRange D (findLeafForGate D K) (K.size (subIdx - 3) + 2) 1 subIdx adviceLen t gLo cnt

/-- The advice rows of the comparator leaves of the sorter that the argument slots
`[kLo, kLo + cnt)` of the root of `augmentedDagSlice` meet, and of one more leaf before them, with
the advice substitution at node `subIdx`. The argument slots of the sorter follow those of the
public clock's event circuitry, node `subIdx - 3`. -/
@[expose] def adviceLinkSliceRange (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    (subIdx adviceLen t kLo cnt : ℕ) : ℕ × ℕ :=
  adviceSliceRange D (findLeafForArg D K) (K.arity (subIdx - 3)) 2 subIdx adviceLen t kLo cnt

end Ranges

/-! ### Slices of the augmented DAG -/

section AugmentedDag

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)

/-- `augmentedDagSlice` is a list of nodes that does not depend on the slice, with the advice
substitution of the slice at `augmentedDagAdviceSubIdx t p`, followed by the `11 + 39 * d` nodes
of the memory checker and the advice check node. The nodes before the substitution hold the
public clock's event circuitry at node `augmentedDagAdviceSubIdx t p - 3`, and with the
substitution they form a valid state. -/
private theorem augmentedDagSlice_eq_append (adviceLen : ℕ) :
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    let inp := t * (((W + 1) + W) + 1)
    let mid := arity d * (((W + 1) + d) + (((W + 1) + (W + W)) + 1))
    ∃ (pre trace rest : List (DagNode WireExpr SubstExpr AugFamily)) (tc root : ℕ),
      pre.length = augmentedDagAdviceSubIdx t p ∧ trace.length = 11 + 39 * d ∧
      (⟨pre⟩ : DagState WireExpr SubstExpr AugFamily).Has (augmentedDagAdviceSubIdx t p - 3)
        (EventOutput.circuitry emit addr sel cmp family alu W (busWidth r W pc t) t
          (PublicBuses.word_le_busWidth r W pc t) p) ∧
      ∀ base addrs vals,
        let x : DagNode WireExpr SubstExpr AugFamily :=
          .subst inp mid (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base addrs vals)
        (⟨pre ++ [x]⟩ : DagState WireExpr SubstExpr AugFamily).Valid ∧
          (⟨pre ++ [x]⟩ : DagState WireExpr SubstExpr AugFamily).buildTraceCheck d (W + 1) W =
            (⟨pre ++ [x] ++ trace⟩, tc) ∧
          augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals =
            ⟨pre ++ x :: (trace ++ .comp inp tc pre.length :: rest), root⟩ := by
  intro W d inp mid
  choose tTrace rTrace hTrace using @PureBuilder.buildTraceCheck SubstExpr
  choose tEvent rEvent hEvent using PureBuilder.buildEventCircuitryRaw
  choose tAttach rAttach hAttach using @PureBuilder.buildAttachWriterInput SubstExpr AugFamily
  choose tWriter rWriter hWriter using @PureBuilder.buildAugmentedWriterCheck
  simp only at hTrace hEvent hAttach hWriter
  obtain ⟨-, v1, hclk, hlen1⟩ := buildEventCircuitryRaw_spec empty_valid emit addr sel cmp family
    alu W (busWidth r W pc t) t (PublicBuses.word_le_busWidth r W pc t) p
  set s1 := (empty : DagState WireExpr SubstExpr AugFamily).buildEventCircuitryRaw r W
    (busWidth r W pc t) t (ClockLeaves.ofFamilies emit addr sel cmp family alu W
      (busWidth r W pc t) p)
  let outW0 := t * ((r + 2) * 1) + t * EventOutput.outputWidth W
  let pre := s1.1.nodes ++ [.wire outW0 outW0 WireExpr.idE,
    .wire outW0 (t * EventOutput.probeWidth W) (DagWires.probePinsExpr (t * ((r + 2) * 1)) W)]
  obtain ⟨v2, -⟩ := push_id v1 outW0
  obtain ⟨v3, -⟩ := push_wire_of_realizes v2 (DagWires.probePinsExpr (t * ((r + 2) * 1)) W) _
    (Dag.realizes_probePins (t := t) (push_getElem?_self _ _))
  have hV (base : ℕ) (addrs vals : List ℕ) : (⟨pre ++ [.subst inp mid
      (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base addrs vals)]⟩ :
        DagState WireExpr SubstExpr AugFamily).Valid := by
    obtain ⟨v4, -⟩ := push_subst v3 _ _
      (DagWires.eval_adviceSubstSliceExpr (W + 1) W adviceLen t base addrs vals)
    simpa only [push, pre, List.append_assoc, List.cons_append, List.nil_append] using v4
  have hpre : pre.length = augmentedDagAdviceSubIdx t p := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil, hlen1, empty,
      augmentedDagAdviceSubIdx]
    omega
  refine ⟨pre, tTrace d (W + 1) W (pre.length + 1), ?rest, rTrace d (W + 1) W (pre.length + 1),
    ?root, hpre, ?trace, ?clk, fun base addrs vals => ⟨hV base addrs vals, ?tc, ?raw⟩⟩
  case clk =>
    have hcl : s1.2 + 1 = s1.1.nodes.length := by
      dsimp only [s1, buildEventCircuitryRaw]
      simp only [push_index, push_length]
    have hidx : augmentedDagAdviceSubIdx t p - 3 = s1.2 := by
      simp only [pre, List.length_append, List.length_cons, List.length_nil] at hpre
      omega
    rw [hidx]
    exact (show s1.1.Extends ⟨pre⟩ from List.prefix_append _ _).has hclk
  case trace =>
    have h5 := (buildTraceCheck_spec (hV 0 [] []) d (W + 1) W).2.2.2
    rw [hTrace] at h5
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h5
    omega
  case tc =>
    rw [hTrace]
    simp
  case raw =>
    simp only [augmentedDagSlice, buildAugmentedGraphRaw, buildCheckMemorySlice,
      buildAdviceTraceCheckSlice, hTrace, hEvent, hAttach, hWriter, push, toDag, pre, s1, outW0,
      List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons,
      List.length_nil]
    rfl

/-- Two slices give the same root, and the same nodes except for the advice substitution at
`augmentedDagAdviceSubIdx t p`, which substitutes by `DagWires.adviceSubstSliceExpr` of the
slice. -/
theorem augmentedDagSlice_sameExcept
    (adviceLen base₁ base₂ : ℕ) (addrs₁ vals₁ addrs₂ vals₂ : List ℕ) :
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂
    let subIdx := augmentedDagAdviceSubIdx t p
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    let inp := t * (((W + 1) + W) + 1)
    let mid := arity d * (((W + 1) + d) + (((W + 1) + (W + W)) + 1))
    D₁.root = D₂.root ∧ (∀ i, i ≠ subIdx → D₁.nodes[i]? = D₂.nodes[i]?) ∧
      D₁.nodes[subIdx]? = some (.subst inp mid
        (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁)) ∧
      D₂.nodes[subIdx]? = some (.subst inp mid
        (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₂ addrs₂ vals₂)) := by
  obtain ⟨pre, trace, rest, tc, root, hpre, -, -, h⟩ :=
    augmentedDagSlice_eq_append emit addr sel cmp family alu w n t p pc dst adviceLen
  dsimp only at h ⊢
  rw [(h base₁ addrs₁ vals₁).2.2, (h base₂ addrs₂ vals₂).2.2, ← hpre]
  refine ⟨rfl, fun i hi => ?_, by simp, by simp⟩
  simp only [List.getElem?_append, List.getElem?_cons]
  split_ifs <;> first | rfl | omega

/-- All slices give `augmentedDagSlice` the same root and the same cache. -/
theorem augmentedDagSlice_cache_eq
    (adviceLen base₁ base₂ : ℕ) (addrs₁ vals₁ addrs₂ vals₂ : List ℕ) :
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂
    D₁.root = D₂.root ∧ D₁.cache = D₂.cache := by
  obtain ⟨hroot, hne, h₁, h₂⟩ := augmentedDagSlice_sameExcept emit addr sel cmp family alu
    w n t p pc dst adviceLen base₁ base₂ addrs₁ vals₁ addrs₂ vals₂
  exact ⟨hroot, (cache_allGates_eq_of_subst_diff hne h₁ h₂).1⟩

/-- **The root of every slice.** At the root of `augmentedDagSlice` on any slice of
`advice.length` rows, the cache counts the gates of `augmentedGraphCircuit`, and its argument
slots and outputs together are as many as the consumers of that circuit. -/
theorem augmentedDagSlice_cache_root (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (h : WriterFits r (w + 1) n t)
    (base : ℕ) (addrs vals : List ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length base
      addrs vals
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    D.cache.size D.root = C.size ∧
      D.cache.arity D.root + D.cache.outputCount D.root =
        (PairSweep.orderedConsumers C).length := by
  obtain ⟨hroot, hcache⟩ := augmentedDagSlice_cache_eq emit addr sel cmp family alu w n t p s.pc
    dst advice.length base 0 addrs vals (advice.map (·.1.val)) (advice.map (·.2.val))
  have hcode := (augmentedDag_realizes emit addr sel cmp family alu w n t p s advice dst h).code
  dsimp only [augmentedDag] at hcode ⊢
  rw [hroot, hcache, (Dag.cache_valid _ _).1, (Dag.cache_valid _ _).2.1,
    (Dag.cache_valid _ _).2.2, hcode, Circuit.length_code_fst,
    ← List.length_map (f := PairSweep.rawConsumer _),
    PairSweep.map_rawConsumer_orderedConsumers]
  simp [Circuit.code]

/-- All slices give `augmentedDagSlice` the same gate and link ranges, for every `subIdx`. -/
theorem augmentedDagSlice_adviceSliceRange_eq
    (adviceLen base₁ base₂ : ℕ) (addrs₁ vals₁ addrs₂ vals₂ : List ℕ) (subIdx lo cnt : ℕ) :
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂
    adviceGateSliceRange D₁ D₁.cache subIdx adviceLen t lo cnt =
        adviceGateSliceRange D₂ D₂.cache subIdx adviceLen t lo cnt ∧
      adviceLinkSliceRange D₁ D₁.cache subIdx adviceLen t lo cnt =
        adviceLinkSliceRange D₂ D₂.cache subIdx adviceLen t lo cnt := by
  obtain ⟨-, hne, h₁, h₂⟩ := augmentedDagSlice_sameExcept emit addr sel cmp family alu
    w n t p pc dst adviceLen base₁ base₂ addrs₁ vals₁ addrs₂ vals₂
  dsimp only at hne h₁ h₂ ⊢
  generalize augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ addrs₁ vals₁ = D₁ at hne h₁ h₂ ⊢
  generalize augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base₂ addrs₂ vals₂ = D₂ at hne h₁ h₂ ⊢
  have hcomp : compChild? D₁ = compChild? D₂ := by
    funext pick i
    by_cases hi : i = augmentedDagAdviceSubIdx t p
    · simp [compChild?, hi, h₁, h₂]
    · simp [compChild?, hne i hi]
  have hpar : parallelChildren? D₁ = parallelChildren? D₂ := by
    funext i
    by_cases hi : i = augmentedDagAdviceSubIdx t p
    · simp [parallelChildren?, hi, h₁, h₂]
    · simp [parallelChildren?, hne i hi]
  have hch : sortTraceChildren D₁ = sortTraceChildren D₂ := by
    funext i
    simp only [sortTraceChildren, hcomp, hpar]
  have hst : sortTraceOfAtc D₁ = sortTraceOfAtc D₂ := by
    funext i
    simp only [sortTraceOfAtc, hcomp]
  simp only [adviceGateSliceRange, adviceLinkSliceRange, adviceSliceRange, findLeafForGate,
    findLeafForArg, hch, hst, (cache_allGates_eq_of_subst_diff hne h₁ h₂).1, and_self]

/-- The advice check node of `augmentedDagSlice`, at `augmentedDagAdviceSubIdx t p + 12 + 39 * d`,
composes the memory checker `DagState.buildTraceCheck` of depth `d` after the advice substitution.
The state that the memory checker starts from is valid, and the state after it sits in the DAG. -/
theorem augmentedDagSlice_traceCheck (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    let sub := augmentedDagAdviceSubIdx t p
    ∃ (s₄ s₅ : DagState WireExpr SubstExpr AugFamily) (tc : ℕ), s₄.Valid ∧
      s₄.buildTraceCheck d (W + 1) W = (s₅, tc) ∧
      D.nodes[sub + 12 + 39 * d]? = some (.comp (t * (W + 1 + W + 1)) tc sub) ∧ s₅.InDag D := by
  obtain ⟨pre, trace, rest, tc, root, hpre, htrace, -, h⟩ :=
    augmentedDagSlice_eq_append emit addr sel cmp family alu w n t p pc dst adviceLen
  dsimp only at h ⊢
  obtain ⟨hV, htc, hD⟩ := h base addrs vals
  refine ⟨_, _, tc, hV, htc, ?_, ?_⟩
  · have hidx : augmentedDagAdviceSubIdx t p + 12 + 39 * Nat.clog 2 (adviceLen + t) =
        pre.length + (trace.length + 1) := by omega
    rw [hidx, hD]
    dsimp only
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, hpre]
  · rw [hD]
    simp [DagState.InDag]

/-- Node `augmentedDagAdviceSubIdx t p - 3` of `augmentedDagSlice` realizes the event circuitry of
the public clock. -/
theorem augmentedDagSlice_realizes_clock (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
    let W := w + 1
    D.Realizes (augmentedDagAdviceSubIdx t p - 3) (EventOutput.circuitry emit addr sel cmp family
      alu W (busWidth r W pc t) t (PublicBuses.word_le_busWidth r W pc t) p) := by
  obtain ⟨pre, trace, rest, tc, root, -, -, hclk, h⟩ :=
    augmentedDagSlice_eq_append emit addr sel cmp family alu w n t p pc dst adviceLen
  dsimp only at h ⊢
  rw [(h base addrs vals).2.2]
  exact toDag_realizes ((show (⟨pre⟩ : DagState WireExpr SubstExpr AugFamily).Extends ⟨_⟩ from
    List.prefix_append _ _).has hclk) root

/-- When `1 ≤ Nat.clog 2 (adviceLen + t)`, the sorter of the advice checker of `augmentedDagSlice`
satisfies `Dag.SortLeafSpec`. It does in the state after the memory checker, which is valid, so it
does in the whole DAG. -/
theorem augmentedDagSlice_sortLeafSpec {adviceLen base : ℕ} {addrs vals : List ℕ}
    (hd : 1 ≤ Nat.clog 2 (adviceLen + t)) {D : Dag WireExpr SubstExpr AugFamily}
    (hDeq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals = D) :
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    ∃ st, sortTraceOfAtc D (augmentedDagAdviceSubIdx t p + 12 + 39 * d) = some st ∧
      SortLeafSpec D D.cache (((W + 1) + d) + (((W + 1) + (W + W)) + 1)) d st := by
  obtain ⟨s₄, s₅, tc, hV, htc, hatc, hIn⟩ :=
    augmentedDagSlice_traceCheck emit addr sel cmp family alu w n t p pc dst adviceLen base
      addrs vals
  dsimp only at hatc hIn ⊢
  rw [hDeq] at hatc hIn
  have hV₅ := (buildTraceCheck_spec hV (Nat.clog 2 (adviceLen + t)) (w + 1 + 1) (w + 1)).2.1
  rw [htc] at hV₅
  have hIn₅ : (s₄.buildTraceCheck (Nat.clog 2 (adviceLen + t)) (w + 1 + 1) (w + 1)).1.InDag
      (s₅.toDag 0) := by
    rw [htc]
    exact List.prefix_refl _
  obtain ⟨_, _, st, h₁, h₂, h₃, hLeaf⟩ := buildTraceCheck_sortLeafSpec hV₅.1
    (Dag.WiresBounded.toGateOutputArities hV₅.2) (s₅.toDag 0).cache_valid hd hIn₅
  rw [htc] at h₁
  have h₀ : compChild? D Prod.fst (augmentedDagAdviceSubIdx t p + 12 + 39 * Nat.clog 2
      (adviceLen + t)) = some tc := by rw [compChild?, hatc]
  refine ⟨st, ?_, hLeaf.of_isPrefix hV₅.1 hIn (s₅.toDag 0).cache_valid D.cache_valid⟩
  simp only [sortTraceOfAtc, h₀, compChild?_of_isPrefix (D₀ := s₅.toDag 0) hIn h₁,
    compChild?_of_isPrefix (D₀ := s₅.toDag 0) hIn h₂,
    compChild?_of_isPrefix (D₀ := s₅.toDag 0) hIn h₃, Option.bind_eq_bind, Option.bind_some]

/-- The range `adviceSliceRange` of a window of `cnt` positions has at most `2 * cnt + 2 * back`
rows, given `1 ≤ back` and, when the depth `d` is positive, that the leaf count of the sorter is a
`Dag.LeafCountSpec`. -/
private theorem adviceSliceRange_len_le {D : Dag WireExpr SubstExpr AugFamily}
    {leaves : ℕ → ℕ → ℕ → ℕ} {off back subIdx adviceLen t : ℕ} (hback : 1 ≤ back)
    (h : 1 ≤ Nat.clog 2 (adviceLen + t) → ∃ width, LeafCountSpec (Nat.clog 2 (adviceLen + t)) width
      (leaves (Nat.clog 2 (adviceLen + t))
        ((sortTraceOfAtc D (subIdx + 12 + 39 * Nat.clog 2 (adviceLen + t))).getD 0)))
    (lo cnt : ℕ) :
    (adviceSliceRange D leaves off back subIdx adviceLen t lo cnt).2 ≤ 2 * cnt + 2 * back := by
  simp only [adviceSliceRange]
  by_cases hd : 1 ≤ Nat.clog 2 (adviceLen + t)
  · obtain ⟨_, hL⟩ := h hd
    by_cases hle : lo + cnt - off ≤ lo - off + 1
    · have := (hL.lip _ _ hle).2
      omega
    · have := (hL.lip (lo - off + 1) (lo + cnt - off) (by omega)).1
      omega
  · have : adviceLen ≤ 1 := by
      by_contra h
      exact hd (Nat.clog_pos (by decide) (by omega))
    omega

/-- The range `adviceGateSliceRange` of a window of `cnt` gates of the root of `augmentedDagSlice`
has at most `2 * cnt + 2` rows. -/
theorem adviceGateSliceRange_len_le (adviceLen base : ℕ) (addrs vals : List ℕ) (gLo cnt : ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals
    (adviceGateSliceRange D D.cache (augmentedDagAdviceSubIdx t p) adviceLen t gLo cnt).2 ≤
      2 * cnt + 2 := by
  dsimp only
  generalize hDeq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base addrs vals = D
  refine adviceSliceRange_len_le le_rfl (fun hd => ?_) gLo cnt
  obtain ⟨st, hST, hLeaf⟩ := augmentedDagSlice_sortLeafSpec emit addr sel cmp family alu
    w n t p pc dst hd hDeq
  rw [hST]
  exact ⟨_, hLeaf.gates⟩

/-- The range `adviceLinkSliceRange` of a window of `cnt` argument slots of the root of
`augmentedDagSlice` has at most `2 * cnt + 4` rows. -/
theorem adviceLinkSliceRange_len_le (adviceLen base : ℕ) (addrs vals : List ℕ) (kLo cnt : ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals
    (adviceLinkSliceRange D D.cache (augmentedDagAdviceSubIdx t p) adviceLen t kLo cnt).2 ≤
      2 * cnt + 4 := by
  dsimp only
  generalize hDeq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base addrs vals = D
  refine adviceSliceRange_len_le (by decide) (fun hd => ?_) kLo cnt
  obtain ⟨st, hST, hLeaf⟩ := augmentedDagSlice_sortLeafSpec emit addr sel cmp family alu
    w n t p pc dst hd hDeq
  rw [hST]
  exact ⟨_, hLeaf.args⟩

end AugmentedDag

end Cslib.WordRAM.RegisterTrace.Compiler
