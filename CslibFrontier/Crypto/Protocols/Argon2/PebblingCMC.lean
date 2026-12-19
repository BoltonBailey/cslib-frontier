/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.MemoryHard.CMC
public import CslibFrontier.Crypto.Protocols.Argon2.Spec
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# RFC 9106 Argon2 Memory-Dependency DAG and Parallel Pebbling CMC Bounds

This module instantiates the exact multi-lane, multi-pass memory-dependency DAG of RFC 9106 Argon2
(`argon2MemoryDAG` and `argon2iMemoryDAG`) as a `Digraph (Fin (argon2DAGSize params))` directly from
`CslibFrontier.Crypto.Protocols.Argon2.Spec`, reusing the parallel black pebbling, depth-robustness,
and cumulative memory complexity (`CMC`) library in
`CslibFrontier.Crypto.Primitives.MemoryHard.{Pebbling,CMC}` ([AlwenSerbinenko2015];
[AlwenBlocki2016]).

## Main definitions

* `Cslib.Crypto.Protocols.Argon2.ValidRefSchedule`: causal reference-block schedule matching
  RFC 9106 Section 3.4.2 bounds and slicewise topological causality.
* `Cslib.Crypto.Protocols.Argon2.argon2DAGSize`, `argon2VertexVal`, `argon2BlockVertex`,
  `argon2FinalSink`, `argon2PrevVertex`, `argon2RefVertex`: vertex indexing and predecessor
  coordinates for the Argon2 dependency graph.
* `Cslib.Crypto.Protocols.Argon2.argon2MemoryDAG`, `argon2iMemoryDAG`: the multi-lane, multi-pass
  memory-dependency digraphs of RFC 9106 Argon2 and `Argon2i` (with `argon2iMemoryDAG` forcing
  `variant := .argon2i`, tag `y = 1`).

## Main results

* `Cslib.Crypto.Protocols.Argon2.argon2MemoryDAG_adj_block_iff`,
  `argon2MemoryDAG_adj_finalSink_iff`: exact public characterizations of incoming edges for block
  vertices and `argon2FinalSink`.
* `Cslib.Crypto.Protocols.Argon2.argon2MemoryDAG_adj_lt`, `wellFounded_argon2MemoryDAG`: strict
  topological ordering and acyclicity (`WellFounded`) of `argon2MemoryDAG`.
* `Cslib.Crypto.Protocols.Argon2.argon2_reachesTarget_finalSink`: whenever `2 ≤ params.passes`,
  every vertex of `argon2MemoryDAG` reaches `argon2FinalSink`.
* `Cslib.Crypto.Protocols.Argon2.argon2_steps_lower_bound`: unconditional parallel-depth lower
  bound `t * q ≤ P.length` for every valid RFC 9106 parameter set.
* `Cslib.Crypto.Protocols.Argon2.argon2_cmc_ge_total_blocks`: whenever `2 ≤ params.passes`, every
  parallel pebbling visiting `argon2FinalSink` satisfies `t * m' + 1 ≤ pebblingCMC P`.
* `Cslib.Crypto.Protocols.Argon2.argon2_cmc_ge_of_depthRobust`,
  `argon2i_cmc_ge_of_depthRobust`: whenever `2 ≤ params.passes` and `argon2MemoryDAG` (or
  `argon2iMemoryDAG`) is `(e, d)`-depth-robust, every parallel pebbling visiting `argon2FinalSink`
  satisfies `(e + 1) * d ≤ pebblingCMC P`.
* `Cslib.Crypto.Protocols.Argon2.argon2MemoryDAG_isDepthRobust_one`: every valid RFC 9106 Argon2
  dependency DAG is `(1, t * q / 2)`-depth-robust.

## References

* [J. Alwen and V. Serbinenko, *High Parallel Complexity Graphs and Memory-Hard Functions*,
  STOC 2015][AlwenSerbinenko2015].
* [J. Alwen and J. Blocki, *Efficiently Computing Data-Independent Memory-Hard Functions*,
  CRYPTO 2016][AlwenBlocki2016].
* [A. Biryukov, D. Dinu, D. Khovratovich, and S. Josefsson, *Argon2 Memory-Hard Function for
  Password Hashing and Proof-of-Work Applications*, RFC 9106, September 2021]
  [BiryukovDinuKhovratovich2021], Sections 3.2 and 3.4.
-/

public section

namespace Cslib.Crypto.Protocols.Argon2

open Finset Cslib.Crypto.MemoryHard

/-! ### Exact Memory-Dependency Digraph of RFC 9106 Argon2 -/

/-- A causal reference-block schedule `refFn pass slice lane idx` satisfying RFC 9106 Section 3.4.2
bounds and slicewise topological causality. -/
@[expose] def ValidRefSchedule (params : Argon2Params) (refFn : ℕ → ℕ → ℕ → ℕ → RefTarget) : Prop :=
  ∀ pass slice lane idx,
    pass < params.passes → slice < 4 → lane < params.lanes →
    idx < params.segmentLength → segmentStartIdx pass slice ≤ idx →
    let tgt := refFn pass slice lane idx
    tgt.lane < params.lanes ∧
    tgt.col < params.laneLength ∧
    (pass = 0 →
      tgt.col / params.segmentLength < slice ∨
        (tgt.col / params.segmentLength = slice ∧ tgt.lane = lane ∧
          tgt.col % params.segmentLength < idx)) ∧
    (0 < pass →
      tgt.col / params.segmentLength = slice →
        tgt.lane = lane ∧ tgt.col % params.segmentLength < idx)

/-- The RFC 9106 `Argon2i` data-independent schedule `dataIndependentRefTarget` satisfies
`ValidRefSchedule` for every valid parameter set. -/
theorem validRefSchedule_dataIndependent {params : Argon2Params} (hval : params.Valid) :
    ValidRefSchedule params (dataIndependentRefTarget params) := by
  intro pass slice lane idx _ hs hl hidx hstart
  unfold dataIndependentRefTarget
  have hb := mapIndices_bounds hval (pass := pass) (slice := slice) (idx := idx)
    (j1 := dataIndependentWord params pass slice lane idx % 0x100000000)
    (j2 := dataIndependentWord params pass slice lane idx / 0x100000000) hl
  have hc := mapIndices_causal hval (lane := lane)
    (j1 := dataIndependentWord params pass slice lane idx % 0x100000000)
    (j2 := dataIndependentWord params pass slice lane idx / 0x100000000) hs hidx hstart
  exact ⟨hb.1, hb.2, hc.1, hc.2⟩

/-- Total number of vertices in `argon2MemoryDAG`: `t * m'` block evaluations plus 1 finalization
sink `C`. -/
@[expose] def argon2DAGSize (params : Argon2Params) : ℕ :=
  params.passes * params.memoryBlocks + 1

/-- Slicewise topological index `((pass * 4 + slice) * p + lane) * seg + idx` of block
`(pass, slice, lane, idx)`. -/
@[expose] def argon2VertexVal (params : Argon2Params) (pass slice lane idx : ℕ) : ℕ :=
  ((pass * 4 + slice) * params.lanes + lane) * params.segmentLength + idx

/-- Product identity `params.passes * params.memoryBlocks = ((t * 4) * p) * seg`. -/
private theorem passes_mul_memoryBlocks_eq {params : Argon2Params} (hval : params.Valid) :
    params.passes * params.memoryBlocks =
      ((params.passes * 4) * params.lanes) * params.segmentLength := by
  have hlp := hval.lanes_pos
  rw [params.memoryBlocks_eq_lanes_mul_laneLength hlp,
    params.laneLength_eq_four_mul_segmentLength hlp]
  rw [Nat.mul_left_comm params.lanes 4 params.segmentLength]
  simp [Nat.mul_assoc]

/-- Bound: `argon2VertexVal` stays strictly below `t * m'`. -/
theorem argon2VertexVal_lt {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength) :
    argon2VertexVal params pass slice lane idx < params.passes * params.memoryBlocks := by
  rw [passes_mul_memoryBlocks_eq hval]
  unfold argon2VertexVal
  have h1 : pass * 4 + slice < params.passes * 4 := by omega
  have h2 : (pass * 4 + slice) * params.lanes + lane < (params.passes * 4) * params.lanes := by
    have : (pass * 4 + slice + 1) * params.lanes ≤ (params.passes * 4) * params.lanes :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have : ((pass * 4 + slice) * params.lanes + lane + 1) * params.segmentLength ≤
      ((params.passes * 4) * params.lanes) * params.segmentLength :=
    Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- Strict lexicographic monotonicity of `argon2VertexVal`. -/
private theorem argon2VertexVal_lt_of_lex {params : Argon2Params}
    {p1 s1 l1 i1 p2 s2 l2 i2 : ℕ}
    (hs1 : s1 < 4) (hl1 : l1 < params.lanes) (hi1 : i1 < params.segmentLength)
    (hlex : p1 < p2 ∨ (p1 = p2 ∧ (s1 < s2 ∨ (s1 = s2 ∧ (l1 < l2 ∨ (l1 = l2 ∧ i1 < i2)))))) :
    argon2VertexVal params p1 s1 l1 i1 < argon2VertexVal params p2 s2 l2 i2 := by
  unfold argon2VertexVal
  have hstep : ∀ {a b : ℕ} {k x y : ℕ}, a < b → x < k → a * k + x < b * k + y := by
    intro a b k x y hab hxk
    have : (a + 1) * k ≤ b * k := Nat.mul_le_mul_right k hab
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rcases hlex with hp | ⟨rfl, hs | ⟨rfl, hl | ⟨rfl, hi⟩⟩⟩
  · exact hstep (hstep (by omega) hl1) hi1
  · exact hstep (hstep (by omega) hl1) hi1
  · exact hstep (by omega) hi1
  · omega

/-- Construct a `Fin (argon2DAGSize params)` vertex for block `(pass, slice, lane, idx)`. -/
@[expose] def argon2BlockVertex {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength) :
    Fin (argon2DAGSize params) :=
  ⟨argon2VertexVal params pass slice lane idx,
    Nat.lt_succ_of_lt (argon2VertexVal_lt hval hp hs hl hidx)⟩

/-- The finalization sink vertex `C = B[0][q-1] ⊕ … ⊕ B[p-1][q-1]` of `argon2MemoryDAG`. -/
@[expose] def argon2FinalSink (params : Argon2Params) : Fin (argon2DAGSize params) :=
  ⟨params.passes * params.memoryBlocks, Nat.lt_succ_self _⟩

/-- Lane-predecessor vertex `B[lane][prev]` of a non-source block `(pass, slice, lane, idx)`. -/
@[expose] def argon2PrevVertex {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength)
    (hstart : segmentStartIdx pass slice ≤ idx) : Fin (argon2DAGSize params) :=
  if hi : 0 < idx then
    argon2BlockVertex hval (pass := pass) (slice := slice) (lane := lane) (idx := idx - 1)
      hp hs hl (by omega)
  else if hs0 : 0 < slice then
    argon2BlockVertex hval (pass := pass) (slice := slice - 1) (lane := lane)
      (idx := params.segmentLength - 1) hp (by omega) hl
      (by have := hval.two_le_segmentLength; omega)
  else
    have hppos : 0 < pass := by
      unfold segmentStartIdx at hstart
      by_contra hp0
      have hpz : pass = 0 := by omega
      have hsz : slice = 0 := by omega
      simp [hpz, hsz] at hstart
      omega
    argon2BlockVertex hval (pass := pass - 1) (slice := 3) (lane := lane)
      (idx := params.segmentLength - 1) (by omega) (by decide) hl
      (by have := hval.two_le_segmentLength; omega)

/-- Reference-block predecessor vertex `B[l][z]` of `(pass, slice, lane, idx)` under causal
schedule `refFn`. -/
@[expose] def argon2RefVertex {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength)
    (hstart : segmentStartIdx pass slice ≤ idx) : Fin (argon2DAGSize params) :=
  let seg := params.segmentLength
  let tgt := refFn pass slice lane idx
  have htgt := href pass slice lane idx hp hs hl hidx hstart
  let refSlice := tgt.col / seg
  let refIdx := tgt.col % seg
  have hseg : 0 < seg := by have := hval.two_le_segmentLength; omega
  have hq : params.laneLength = 4 * seg :=
    params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hrefSlice : refSlice < 4 :=
    (Nat.div_lt_iff_lt_mul hseg).2 (lt_of_lt_of_eq htgt.2.1 hq)
  have hrefIdx : refIdx < seg := Nat.mod_lt _ hseg
  let refPass := if pass = 0 then 0 else if refSlice ≤ slice then pass else pass - 1
  have hrefPass : refPass < params.passes := by
    have := hval.passes_pos
    dsimp only [refPass]
    split_ifs <;> omega
  argon2BlockVertex hval (pass := refPass) (slice := refSlice) (lane := tgt.lane)
    (idx := refIdx) hrefPass hrefSlice htgt.1 hrefIdx

/-- Decode a block vertex index `v < t * m'` back into `(pass, slice, lane, idx)` and verify
exact reconstruction. -/
private theorem decode_argon2Vertex {params : Argon2Params} (hval : params.Valid)
    {v : ℕ} (hv : v < params.passes * params.memoryBlocks) :
    let seg := params.segmentLength
    let p := params.lanes
    let idx := v % seg
    let q1 := v / seg
    let lane := q1 % p
    let q2 := q1 / p
    let slice := q2 % 4
    let pass := q2 / 4
    pass < params.passes ∧ slice < 4 ∧ lane < p ∧ idx < seg ∧
    argon2VertexVal params pass slice lane idx = v := by
  have hlp := hval.lanes_pos
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  dsimp only
  have hidx : v % params.segmentLength < params.segmentLength := Nat.mod_lt _ hseg
  have hlane : (v / params.segmentLength) % params.lanes < params.lanes := Nat.mod_lt _ hlp
  have hslice : (v / params.segmentLength / params.lanes) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hrec : argon2VertexVal params (v / params.segmentLength / params.lanes / 4)
      ((v / params.segmentLength / params.lanes) % 4)
      ((v / params.segmentLength) % params.lanes)
      (v % params.segmentLength) = v := by
    unfold argon2VertexVal
    have h1 := Nat.div_add_mod (v / params.segmentLength / params.lanes) 4
    have h2 := Nat.div_add_mod (v / params.segmentLength) params.lanes
    have h3 := Nat.div_add_mod v params.segmentLength
    rw [Nat.mul_comm] at h1 h2 h3
    rw [h1, h2, h3]
  have hv1 : v < ((params.passes * 4) * params.lanes) * params.segmentLength := by
    rwa [passes_mul_memoryBlocks_eq hval] at hv
  have hq1 : v / params.segmentLength < (params.passes * 4) * params.lanes :=
    (Nat.div_lt_iff_lt_mul hseg).2 hv1
  have hq2 : v / params.segmentLength / params.lanes < params.passes * 4 :=
    (Nat.div_lt_iff_lt_mul hlp).2 hq1
  have hpass : v / params.segmentLength / params.lanes / 4 < params.passes :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 hq2
  exact ⟨hpass, hslice, hlane, hidx, hrec⟩

/-- Helper: decode-encode round-trip on `argon2VertexVal`. -/
private theorem decode_argon2VertexVal {params : Argon2Params}
    (pass : ℕ) {slice lane idx : ℕ} (hs : slice < 4) (hl : lane < params.lanes)
    (hidx : idx < params.segmentLength) :
    let v := argon2VertexVal params pass slice lane idx
    v % params.segmentLength = idx ∧
    (v / params.segmentLength) % params.lanes = lane ∧
    (v / params.segmentLength / params.lanes) % 4 = slice ∧
    v / params.segmentLength / params.lanes / 4 = pass := by
  dsimp only [argon2VertexVal]
  have h1 : (((pass * 4 + slice) * params.lanes + lane) * params.segmentLength + idx) %
      params.segmentLength = idx := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidx]
  have hq1 := Nat.mul_add_div_of_lt ((pass * 4 + slice) * params.lanes + lane) hidx
  have h2 : ((pass * 4 + slice) * params.lanes + lane) % params.lanes = lane := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
  have hq2 := Nat.mul_add_div_of_lt (pass * 4 + slice) hl
  have h3 : (pass * 4 + slice) % 4 = slice := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
  have hq3 := Nat.mul_add_div_of_lt pass hs
  exact ⟨h1, by rw [hq1, h2], by rw [hq1, hq2, h3], by rw [hq1, hq2, hq3]⟩

/-- Predecessor finset of vertex `v` in `argon2MemoryDAG`. -/
def argon2Parents (params : Argon2Params) (hval : params.Valid)
    (refFn : ℕ → ℕ → ℕ → ℕ → RefTarget) (href : ValidRefSchedule params refFn)
    (v : Fin (argon2DAGSize params)) : Finset (Fin (argon2DAGSize params)) :=
  if hv : v.val < params.passes * params.memoryBlocks then
    let seg := params.segmentLength
    let p := params.lanes
    let idx := v.val % seg
    let q1 := v.val / seg
    let lane := q1 % p
    let q2 := q1 / p
    let slice := q2 % 4
    let pass := q2 / 4
    have hdec := decode_argon2Vertex hval hv
    have hp_lt : pass < params.passes := hdec.1
    if hstart : segmentStartIdx pass slice ≤ idx then
      let prevV := argon2PrevVertex hval hp_lt hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hstart
      let refV := argon2RefVertex hval href hp_lt hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hstart
      if hpp : 0 < pass then
        let oldV := argon2BlockVertex hval (pass := pass - 1) (slice := slice) (lane := lane)
          (idx := idx) (by omega) hdec.2.1 hdec.2.2.1 hdec.2.2.2.1
        {prevV, refV, oldV}
      else
        {prevV, refV}
    else
      ∅
  else
    Finset.univ.image fun l : Fin params.lanes =>
      argon2BlockVertex hval (pass := params.passes - 1) (slice := 3) (lane := l.val)
        (idx := params.segmentLength - 1)
        (by have := hval.passes_pos; omega) (by decide) l.isLt
        (by have := hval.two_le_segmentLength; omega)

/-- The exact multi-lane, multi-pass memory-dependency digraph of RFC 9106 Argon2 for any causal
reference schedule `refFn`. -/
def argon2MemoryDAG (params : Argon2Params) (hval : params.Valid)
    (refFn : ℕ → ℕ → ℕ → ℕ → RefTarget) (href : ValidRefSchedule params refFn) :
    Digraph (Fin (argon2DAGSize params)) where
  Adj u v := u ∈ argon2Parents params hval refFn href v

instance (params : Argon2Params) (hval : params.Valid)
    (refFn : ℕ → ℕ → ℕ → ℕ → RefTarget) (href : ValidRefSchedule params refFn) :
    DecidableRel (argon2MemoryDAG params hval refFn href).Adj :=
  fun u v => inferInstanceAs (Decidable (u ∈ argon2Parents params hval refFn href v))

/-- The exact data-independent memory-dependency digraph of RFC 9106 `Argon2i`, constructed directly
from `dataIndependentRefTarget { params with variant := .argon2i }` (forcing the `Argon2i`
variant tag `y = 1` in `addressInputBlock`). -/
@[expose] def argon2iMemoryDAG (params : Argon2Params) (hval : params.Valid) :
    Digraph (Fin (argon2DAGSize params)) :=
  let paramsI : Argon2Params := { params with variant := .argon2i }
  argon2MemoryDAG paramsI hval (dataIndependentRefTarget paramsI)
    (validRefSchedule_dataIndependent (params := paramsI) hval)

/-- Exact characterization of incoming edges to a block vertex `(pass, slice, lane, idx)` in
`argon2MemoryDAG`: initial blocks (`idx < segmentStartIdx pass slice`) are sources, and every
non-source block has incoming edges precisely from `argon2PrevVertex`, `argon2RefVertex`, and
(when `0 < pass`) the overwritten block from `pass - 1`. -/
theorem argon2MemoryDAG_adj_block_iff {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength)
    (u : Fin (argon2DAGSize params)) :
    (argon2MemoryDAG params hval refFn href).Adj u (argon2BlockVertex hval hp hs hl hidx) ↔
      ∃ hstart : segmentStartIdx pass slice ≤ idx,
        u = argon2PrevVertex hval hp hs hl hidx hstart ∨
        u = argon2RefVertex hval href hp hs hl hidx hstart ∨
        ∃ hpp : 0 < pass,
          u = argon2BlockVertex hval (pass := pass - 1) (slice := slice) (lane := lane)
            (idx := idx) (by omega) hs hl hidx := by
  have hlt := argon2VertexVal_lt hval hp hs hl hidx
  have hdec := decode_argon2VertexVal pass hs hl hidx
  change u ∈ argon2Parents params hval refFn href (argon2BlockVertex hval hp hs hl hidx) ↔ _
  dsimp only [argon2Parents, argon2BlockVertex]
  simp only [hlt, ↓reduceDIte, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2]
  by_cases hstart : segmentStartIdx pass slice ≤ idx
  · simp only [hstart, ↓reduceDIte, exists_true_left]
    by_cases hpp : 0 < pass
    · simp only [hpp, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, exists_true_left]
    · simp only [hpp, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, IsEmpty.exists_iff,
        or_false]
  · simp [hstart]

/-- Exact characterization of incoming edges to `argon2FinalSink`: they are precisely the final
column blocks `(t - 1, 3, l, seg - 1)` across all lanes `l < params.lanes`. -/
theorem argon2MemoryDAG_adj_finalSink_iff {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (u : Fin (argon2DAGSize params)) :
    (argon2MemoryDAG params hval refFn href).Adj u (argon2FinalSink params) ↔
      ∃ l : Fin params.lanes,
        u = argon2BlockVertex hval (pass := params.passes - 1) (slice := 3) (lane := l.val)
          (idx := params.segmentLength - 1)
          (by have := hval.passes_pos; omega) (by decide) l.isLt
          (by have := hval.two_le_segmentLength; omega) := by
  change u ∈ argon2Parents params hval refFn href (argon2FinalSink params) ↔ _
  dsimp only [argon2Parents, argon2FinalSink]
  rw [dite_eq_right (fun h => absurd h (lt_irrefl _))]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Helper: `argon2RefVertex` strictly precedes `(pass, slice, lane, idx)`. -/
private theorem argon2Ref_lt {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength)
    (hstart : segmentStartIdx pass slice ≤ idx) :
    (argon2RefVertex hval href hp hs hl hidx hstart).val <
      argon2VertexVal params pass slice lane idx := by
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have htgt := href pass slice lane idx hp hs hl hidx hstart
  have hrefSlice : (refFn pass slice lane idx).col / params.segmentLength < 4 :=
    (Nat.div_lt_iff_lt_mul hseg).2 (lt_of_lt_of_eq htgt.2.1 hq)
  have hrefIdx : (refFn pass slice lane idx).col % params.segmentLength < params.segmentLength :=
    Nat.mod_lt _ hseg
  dsimp only [argon2RefVertex, argon2BlockVertex]
  by_cases hp0 : pass = 0
  · subst hp0
    simp only [↓reduceIte]
    rcases htgt.2.2.1 rfl with hslt | ⟨hseq, hleq, hilt⟩
    · exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx (Or.inr ⟨rfl, Or.inl hslt⟩)
    · exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx
        (Or.inr ⟨rfl, Or.inr ⟨hseq, Or.inr ⟨hleq, hilt⟩⟩⟩)
  · simp only [hp0, ↓reduceIte]
    split_ifs with hle
    · rcases lt_or_eq_of_le hle with hslt | hseq
      · exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx (Or.inr ⟨rfl, Or.inl hslt⟩)
      · exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx
          (Or.inr ⟨rfl, Or.inr ⟨hseq, Or.inr (htgt.2.2.2 (by omega) hseq)⟩⟩)
    · exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx (Or.inl (by omega))

/-- Helper: `argon2PrevVertex` strictly precedes `(pass, slice, lane, idx)`. -/
private theorem argon2Prev_lt {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength)
    (hstart : segmentStartIdx pass slice ≤ idx) :
    (argon2PrevVertex hval hp hs hl hidx hstart).val <
      argon2VertexVal params pass slice lane idx := by
  have hseg := hval.two_le_segmentLength
  dsimp only [argon2PrevVertex]
  split_ifs with hi hs0
  · exact argon2VertexVal_lt_of_lex hs hl (by omega)
      (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩⟩)
  · exact argon2VertexVal_lt_of_lex (by omega) hl (by omega) (Or.inr ⟨rfl, Or.inl (by omega)⟩)
  · have hppos : 0 < pass := by
      unfold segmentStartIdx at hstart
      by_contra hp0
      have hpz : pass = 0 := by omega
      have hsz : slice = 0 := by omega
      simp [hpz, hsz] at hstart
      omega
    exact argon2VertexVal_lt_of_lex (by decide) hl (by omega) (Or.inl (by omega))

/-- Strict topological ordering of `argon2MemoryDAG`: every directed edge `u → v` satisfies
`u < v`. -/
theorem argon2MemoryDAG_adj_lt {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {u v : Fin (argon2DAGSize params)}
    (hu : (argon2MemoryDAG params hval refFn href).Adj u v) : u < v := by
  by_cases hv : v.val < params.passes * params.memoryBlocks
  · have hdec := decode_argon2Vertex hval hv
    have hveq : v = argon2BlockVertex hval hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 :=
      Fin.ext hdec.2.2.2.2.symm
    rw [hveq] at hu ⊢
    obtain ⟨hstart, rfl | rfl | ⟨hpp, rfl⟩⟩ :=
      (argon2MemoryDAG_adj_block_iff hval href hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 u).mp hu
    · exact Fin.lt_def.2 (argon2Prev_lt hval hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hstart)
    · exact Fin.lt_def.2 (argon2Ref_lt hval href hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hstart)
    · exact Fin.lt_def.2 (argon2VertexVal_lt_of_lex hdec.2.1 hdec.2.2.1 hdec.2.2.2.1
        (Or.inl (by omega)))
  · have hveq : v = argon2FinalSink params := by
      have hvl : v.val < params.passes * params.memoryBlocks + 1 := v.isLt
      exact Fin.ext (by dsimp only [argon2FinalSink]; omega)
    rw [hveq] at hu ⊢
    obtain ⟨l, rfl⟩ := (argon2MemoryDAG_adj_finalSink_iff hval href u).mp hu
    exact Fin.lt_def.2 (argon2VertexVal_lt hval (pass := params.passes - 1) (slice := 3)
      (lane := l.val) (idx := params.segmentLength - 1)
      (by have := hval.passes_pos; omega) (by decide) l.isLt
      (by have := hval.two_le_segmentLength; omega))

/-- `argon2MemoryDAG` is acyclic (`WellFounded`). -/
theorem wellFounded_argon2MemoryDAG {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn) :
    WellFounded (argon2MemoryDAG params hval refFn href).Adj :=
  Subrelation.wf (r := InvImage (· < ·) Fin.val)
    (fun hu => argon2MemoryDAG_adj_lt hval href hu)
    (InvImage.wf _ wellFounded_lt)

/-! ### Sequential-Chain Reachability and Depth-Robustness / CMC Bounds on Argon2 -/

/-- Map a linear lane-step position `pos ∈ [0, t * q)` in lane `lane` to its block vertex. -/
private def laneStepVertex {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) (pos : ℕ)
    (hpos : pos < params.passes * params.laneLength) : Fin (argon2DAGSize params) :=
  let seg := params.segmentLength
  let q := params.laneLength
  have hq : q = 4 * seg := params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hseg : 0 < seg := by have := hval.two_le_segmentLength; omega
  have hqpos : 0 < q := by omega
  let pass := pos / q
  let col := pos % q
  let slice := col / seg
  let idx := col % seg
  argon2BlockVertex hval (pass := pass) (slice := slice) (lane := lane) (idx := idx)
    ((Nat.div_lt_iff_lt_mul hqpos).2 hpos)
    ((Nat.div_lt_iff_lt_mul hseg).2 (lt_of_lt_of_eq (Nat.mod_lt pos hqpos) hq))
    hl
    (Nat.mod_lt _ hseg)

/-- Helper: `laneStepVertex` at `pos = pass * q + (slice * seg + idx)` equals `argon2BlockVertex`
at `(pass, slice, lane, idx)`. -/
private theorem laneStepVertex_eq_argon2BlockVertex {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx pos : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength)
    (hpos : pos < params.passes * params.laneLength)
    (hpos_eq : pos = pass * params.laneLength + (slice * params.segmentLength + idx)) :
    laneStepVertex hval hl pos hpos = argon2BlockVertex hval hp hs hl hidx := by
  subst hpos_eq
  have hq := params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hcol_lt : slice * params.segmentLength + idx < params.laneLength := by
    have := Nat.mul_le_mul_right params.segmentLength hs
    rw [Nat.succ_mul] at this
    omega
  apply Fin.ext
  dsimp only [laneStepVertex, argon2BlockVertex]
  rw [Nat.mul_add_div_of_lt pass hcol_lt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcol_lt,
    Nat.mul_add_div_of_lt slice hidx, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidx]

/-- Helper: `laneStepVertex` at `pos` equals `argon2PrevVertex` of `pos + 1`. -/
private theorem laneStepVertex_pred_eq {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) {pos : ℕ}
    (hpos : pos + 1 < params.passes * params.laneLength)
    (hstart : segmentStartIdx ((pos + 1) / params.laneLength)
      ((pos + 1) % params.laneLength / params.segmentLength) ≤
      (pos + 1) % params.laneLength % params.segmentLength) :
    have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
    have hq : params.laneLength = 4 * params.segmentLength :=
      params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
    have hqpos : 0 < params.laneLength := by omega
    laneStepVertex hval hl pos (by omega) =
      argon2PrevVertex hval
        ((Nat.div_lt_iff_lt_mul hqpos).2 hpos)
        ((Nat.div_lt_iff_lt_mul hseg).2 (lt_of_lt_of_eq (Nat.mod_lt (pos + 1) hqpos) hq))
        hl (Nat.mod_lt _ hseg) hstart := by
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hdm_p : (pos + 1) / params.laneLength * params.laneLength +
      (pos + 1) % params.laneLength = pos + 1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (pos + 1) _
  have hdm_c : (pos + 1) % params.laneLength / params.segmentLength * params.segmentLength +
      (pos + 1) % params.laneLength % params.segmentLength = (pos + 1) % params.laneLength := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod ((pos + 1) % params.laneLength) _
  have hsub : ∀ {a k : ℕ}, 1 ≤ a → (a - 1) * k + k = a * k := fun h => by
    rw [← Nat.succ_mul]; congr 1; omega
  dsimp only [argon2PrevVertex]
  split_ifs with hi hs0
  · exact laneStepVertex_eq_argon2BlockVertex hval _ _ hl _ _ (by omega)
  · have := hsub (k := params.segmentLength) hs0
    exact laneStepVertex_eq_argon2BlockVertex hval _ _ hl _ _ (by omega)
  · have hcol0 : (pos + 1) % params.laneLength = 0 := by
      rw [Nat.eq_zero_of_not_pos hs0, Nat.eq_zero_of_not_pos hi, Nat.zero_mul,
        Nat.zero_add] at hdm_c
      exact hdm_c.symm
    have hpass_pos : 1 ≤ (pos + 1) / params.laneLength := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, Nat.zero_mul, hcol0] at hdm_p
      omega
    have := hsub (k := params.laneLength) hpass_pos
    exact laneStepVertex_eq_argon2BlockVertex hval _ _ hl _ _ (by omega)

/-- Consecutive blocks along any lane (`pos ≥ 1`) are connected by a direct edge in
`argon2MemoryDAG`. -/
private theorem laneStepVertex_edge {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {lane : ℕ} (hl : lane < params.lanes) {pos : ℕ}
    (hpos1 : 1 ≤ pos) (hpos : pos + 1 < params.passes * params.laneLength) :
    (argon2MemoryDAG params hval refFn href).Adj
      (laneStepVertex hval hl pos (by omega))
      (laneStepVertex hval hl (pos + 1) hpos) := by
  have hdm_p1 := Nat.div_add_mod (pos + 1) params.laneLength
  have hdm_c1 := Nat.div_add_mod ((pos + 1) % params.laneLength) params.segmentLength
  have hstart : segmentStartIdx ((pos + 1) / params.laneLength)
      ((pos + 1) % params.laneLength / params.segmentLength) ≤
      (pos + 1) % params.laneLength % params.segmentLength := by
    unfold segmentStartIdx
    split_ifs with h0
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rw [h0.1, Nat.mul_zero, Nat.zero_add] at hdm_p1
      rw [h0.2, Nat.mul_zero, Nat.zero_add] at hdm_c1
      omega
    · omega
  rw [laneStepVertex_pred_eq hval hl hpos hstart]
  exact (argon2MemoryDAG_adj_block_iff hval href _ _ hl _ _).mpr ⟨hstart, Or.inl rfl⟩

/-- Sequential chain along lane `lane` from step `1` (`(0, lane, 1)`) through `(t-1, lane, q-1)`
and ending at `argon2FinalSink`, indexed by `Fin (t * q)`. -/
private def argon2LaneChain {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) :
    Fin (params.passes * params.laneLength) → Fin (argon2DAGSize params) :=
  fun i =>
    if hi : i.val + 1 < params.passes * params.laneLength then
      laneStepVertex hval hl (i.val + 1) hi
    else
      argon2FinalSink params

/-- The final block along lane `lane` equals `(t - 1, 3, lane, seg - 1)`. -/
private theorem laneStepVertex_last {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) (hlt : params.passes * params.laneLength - 1 <
      params.passes * params.laneLength) :
    laneStepVertex hval hl (params.passes * params.laneLength - 1) hlt =
      argon2BlockVertex hval (pass := params.passes - 1) (slice := 3) (lane := lane)
        (idx := params.segmentLength - 1)
        (by have := hval.passes_pos; omega) (by decide) hl
        (by have := hval.two_le_segmentLength; omega) := by
  have hseg := hval.two_le_segmentLength
  have hq := params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hpmul : (params.passes - 1) * params.laneLength + params.laneLength =
      params.passes * params.laneLength := by
    rw [← Nat.succ_mul]; congr 1; have := hval.passes_pos; omega
  exact laneStepVertex_eq_argon2BlockVertex hval _ _ hl _ hlt (by omega)

/-- `argon2LaneChain` is a directed path of length `t * q` in `argon2MemoryDAG` ending at
`argon2FinalSink`. -/
private theorem argon2LaneChain_isDirectedPath {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {lane : ℕ} (hl : lane < params.lanes) :
    IsDirectedPath (argon2MemoryDAG params hval refFn href) (argon2LaneChain hval hl) := by
  intro i hi
  dsimp only [argon2LaneChain]
  rw [dite_eq_left hi]
  by_cases hnext : i + 1 + 1 < params.passes * params.laneLength
  · rw [dite_eq_left hnext]
    exact laneStepVertex_edge hval href hl (by omega) hnext
  · rw [dite_eq_right hnext]
    have hpos_eq : i + 1 = params.passes * params.laneLength - 1 := by omega
    have hlast_v : laneStepVertex hval hl (i + 1) hi =
        argon2BlockVertex hval (pass := params.passes - 1) (slice := 3) (lane := lane)
          (idx := params.segmentLength - 1)
          (by have := hval.passes_pos; omega) (by decide) hl
          (by have := hval.two_le_segmentLength; omega) := by
      simpa [hpos_eq] using laneStepVertex_last hval hl (by omega)
    rw [hlast_v]
    exact (argon2MemoryDAG_adj_finalSink_iff hval href _).mpr ⟨⟨lane, hl⟩, rfl⟩

/-- Every lane-step vertex with `1 ≤ pos` reaches `argon2FinalSink`. -/
private theorem laneStepVertex_reaches_finalSink {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {lane : ℕ} (hl : lane < params.lanes) {pos : ℕ}
    (h1 : 1 ≤ pos) (hlt : pos < params.passes * params.laneLength) :
    Relation.ReflTransGen (argon2MemoryDAG params hval refFn href).Adj
      (laneStepVertex hval hl pos hlt) (argon2FinalSink params) := by
  have hchain := argon2LaneChain_isDirectedPath hval href hl
  have hr := hchain.reflTransGen_of_le
    (i := ⟨pos - 1, by omega⟩) (j := ⟨params.passes * params.laneLength - 1, by omega⟩)
    (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
  have hsrc : argon2LaneChain hval hl ⟨pos - 1, by omega⟩ = laneStepVertex hval hl pos hlt := by
    dsimp only [argon2LaneChain]
    rw [dite_eq_left (by omega)]
    congr 1; omega
  have hdst : argon2LaneChain hval hl ⟨params.passes * params.laneLength - 1, by omega⟩ =
      argon2FinalSink params := by
    dsimp only [argon2LaneChain]
    rw [dite_eq_right (by omega)]
  rwa [hsrc, hdst] at hr

/-- Helper: the initial lane block `(pass = 0, col = 0)` reaches `argon2FinalSink` via pass 1's
overwrite edge whenever `2 ≤ params.passes`. -/
private theorem laneStepVertex_zero_reaches_finalSink {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (hp2 : 2 ≤ params.passes) {lane : ℕ} (hl : lane < params.lanes)
    (h0 : 0 < params.passes * params.laneLength) :
    Relation.ReflTransGen (argon2MemoryDAG params hval refFn href).Adj
      (laneStepVertex hval hl 0 h0) (argon2FinalSink params) := by
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  have hqpos : 0 < params.laneLength := by have := hval.eight_le_laneLength; omega
  have hv0 := laneStepVertex_eq_argon2BlockVertex hval (pass := 0) (slice := 0) (idx := 0)
    (by omega) (by decide) hl hseg h0 (by simp)
  have hedge : (argon2MemoryDAG params hval refFn href).Adj
      (argon2BlockVertex hval (pass := 0) (slice := 0) (lane := lane) (idx := 0)
        (by omega) (by decide) hl hseg)
      (argon2BlockVertex hval (pass := 1) (slice := 0) (lane := lane) (idx := 0)
        (by omega) (by decide) hl hseg) :=
    (argon2MemoryDAG_adj_block_iff hval href (pass := 1) (slice := 0) (lane := lane) (idx := 0)
      (by omega) (by decide) hl hseg _).mpr
      ⟨by simp [segmentStartIdx], Or.inr (Or.inr ⟨by decide, rfl⟩)⟩
  have hlt_q : params.laneLength < params.passes * params.laneLength := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < params.passes by omega) hqpos
  have hv1 := laneStepVertex_eq_argon2BlockVertex hval (pass := 1) (slice := 0) (idx := 0)
    (by omega) (by decide) hl hseg hlt_q (by simp)
  rw [hv0]
  exact Relation.ReflTransGen.head hedge
    (hv1.symm ▸ laneStepVertex_reaches_finalSink hval href hl (by omega) hlt_q)

/-- Every vertex in `argon2MemoryDAG` reaches `argon2FinalSink` whenever `2 ≤ params.passes`
(since pass 1 overwrites every pass-0 block, including `B[i][0]`). -/
theorem argon2_reachesTarget_finalSink {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (hp2 : 2 ≤ params.passes) :
    ReachesTarget (argon2MemoryDAG params hval refFn href) {argon2FinalSink params} := by
  intro v
  refine ⟨argon2FinalSink params, Finset.mem_singleton_self _, ?_⟩
  by_cases hv : v.val < params.passes * params.memoryBlocks
  · have hdec := decode_argon2Vertex hval hv
    set seg := params.segmentLength
    set p := params.lanes
    set idx := v.val % seg
    set lane := (v.val / seg) % p
    set slice := (v.val / seg / p) % 4
    set pass := v.val / seg / p / 4
    have hq : params.laneLength = 4 * seg :=
      params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
    have hmul_add_lt : ∀ {a b c d : ℕ}, a < b → c < d → a * d + c < b * d := by
      intro a b c d hab hcd
      have := Nat.mul_le_mul_right d hab
      rw [Nat.succ_mul] at this
      omega
    let pos := pass * params.laneLength + (slice * seg + idx)
    have hcol_lt : slice * seg + idx < params.laneLength :=
      hq ▸ hmul_add_lt hdec.2.1 hdec.2.2.2.1
    have hpos_lt : pos < params.passes * params.laneLength :=
      hmul_add_lt hdec.1 hcol_lt
    have hv_eq : v = laneStepVertex hval hdec.2.2.1 pos hpos_lt := by
      rw [laneStepVertex_eq_argon2BlockVertex hval hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1
        hpos_lt rfl]
      exact Fin.ext hdec.2.2.2.2.symm
    rw [hv_eq]
    by_cases hpos1 : 1 ≤ pos
    · exact laneStepVertex_reaches_finalSink hval href hdec.2.2.1 hpos1 hpos_lt
    · convert laneStepVertex_zero_reaches_finalSink hval href hp2 hdec.2.2.1 (by omega)
      omega
  · have hveq : v = argon2FinalSink params := by
      have hvl : v.val < params.passes * params.memoryBlocks + 1 := v.isLt
      exact Fin.ext (by dsimp only [argon2FinalSink]; omega)
    exact hveq ▸ .refl

/-- **Unconditional Argon2 Sequential-Depth Lower Bound:**
For every valid RFC 9106 parameter set and any causal reference schedule, every valid parallel
black pebbling `P` visiting `argon2FinalSink` requires at least `params.passes * params.laneLength`
parallel rounds. -/
theorem argon2_steps_lower_bound {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {P : ParallelPebbleSeq (Fin (argon2DAGSize params))}
    (hP : VisitsTargets (argon2MemoryDAG params hval refFn href) {argon2FinalSink params} P) :
    params.passes * params.laneLength ≤ P.length := by
  have hd : 1 ≤ params.passes * params.laneLength := by
    calc 1 ≤ 1 * 8 := by decide
      _ ≤ params.passes * params.laneLength :=
        Nat.mul_le_mul hval.passes_pos hval.eight_le_laneLength
  obtain ⟨b, -, hbP, hmem⟩ := hP.2 (argon2FinalSink params) (Finset.mem_singleton_self _)
  have hlast : argon2LaneChain hval hval.lanes_pos
      ⟨params.passes * params.laneLength - 1, by omega⟩ = argon2FinalSink params := by
    dsimp only [argon2LaneChain]
    rw [dite_eq_right (by omega)]
  obtain ⟨hdelay, -⟩ := path_delay_le hP.1 hd (argon2LaneChain hval hval.lanes_pos)
    (argon2LaneChain_isDirectedPath hval href hval.lanes_pos) (Nat.zero_le b) hbP
    (fun _ => Finset.notMem_empty _) (hlast.symm ▸ hmem)
  omega

/-- **Unconditional Multi-Pass Argon2 Linear CMC Lower Bound:**
Whenever `2 ≤ params.passes`, every vertex in `argon2MemoryDAG` reaches `argon2FinalSink`, so
every parallel pebbling `P` visiting `argon2FinalSink` has `pebblingCMC P ≥ t * m' + 1`. -/
theorem argon2_cmc_ge_total_blocks {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (hp2 : 2 ≤ params.passes)
    {P : ParallelPebbleSeq (Fin (argon2DAGSize params))}
    (hP : VisitsTargets (argon2MemoryDAG params hval refFn href) {argon2FinalSink params} P) :
    params.passes * params.memoryBlocks + 1 ≤ pebblingCMC P := by
  have h := card_le_pebblingCMC_of_reaches (argon2_reachesTarget_finalSink hval href hp2) hP
  rw [Fintype.card_fin] at h
  exact h

/-- **Argon2 Depth-Robustness CMC Lower Bound:**
Whenever `argon2MemoryDAG` is `(e, d)`-depth-robust (with `2 ≤ params.passes`), every parallel
black pebbling `P` visiting `argon2FinalSink` satisfies `(e + 1) * d ≤ pebblingCMC P`. -/
theorem argon2_cmc_ge_of_depthRobust {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (hp2 : 2 ≤ params.passes) {e d : ℕ}
    (hdr : IsDepthRobust (argon2MemoryDAG params hval refFn href) e d)
    {P : ParallelPebbleSeq (Fin (argon2DAGSize params))}
    (hP : VisitsTargets (argon2MemoryDAG params hval refFn href) {argon2FinalSink params} P) :
    (e + 1) * d ≤ pebblingCMC P :=
  pebblingCMC_ge_of_depthRobust hdr (argon2_reachesTarget_finalSink hval href hp2) hP

/-- **Argon2i Depth-Robustness CMC Lower Bound Corollary:**
Instantiation of `argon2_cmc_ge_of_depthRobust` directly on RFC 9106's data-independent
`argon2iMemoryDAG`. -/
theorem argon2i_cmc_ge_of_depthRobust {params : Argon2Params} (hval : params.Valid)
    (hp2 : 2 ≤ params.passes) {e d : ℕ}
    (hdr : IsDepthRobust (argon2iMemoryDAG params hval) e d)
    {P : ParallelPebbleSeq (Fin (argon2DAGSize params))}
    (hP : VisitsTargets (argon2iMemoryDAG params hval) {argon2FinalSink params} P) :
    (e + 1) * d ≤ pebblingCMC P :=
  argon2_cmc_ge_of_depthRobust (params := { params with variant := .argon2i }) hval
    (validRefSchedule_dataIndependent (params := { params with variant := .argon2i }) hval)
    hp2 hdr hP

/-- Every valid RFC 9106 Argon2 dependency DAG is `(1, t * q / 2)`-depth-robust (via any lane's
sequential chain of length `t * q` ending at `argon2FinalSink`). -/
theorem argon2MemoryDAG_isDepthRobust_one {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn) :
    IsDepthRobust (argon2MemoryDAG params hval refFn href) 1
      (params.passes * params.laneLength / 2) :=
  isDepthRobust_one_of_directedPath (wellFounded_argon2MemoryDAG hval href)
    (argon2LaneChain_isDirectedPath hval href hval.lanes_pos)

/-- Concrete non-vacuity check on a 2-pass `Argon2i` parameter set (`p = 1, m = 8, t = 2`):
`argon2iMemoryDAG` is `(1, 8)`-depth-robust and therefore satisfies `graphCMC ≥ 16`. -/
private example :
    let params : Argon2Params :=
      { lanes := 1, tagLen := 32, memKiB := 8, passes := 2, variant := .argon2i }
    have hval : params.Valid := by decide
    IsDepthRobust (argon2iMemoryDAG params hval) 1 8 ∧
    ((16 : ℕ) : ℕ∞) ≤ graphCMC (argon2iMemoryDAG params hval) {argon2FinalSink params} := by
  intro params hval
  have hq : params.passes * params.laneLength / 2 = 8 := by decide
  have hdr : IsDepthRobust (argon2iMemoryDAG params hval) 1 8 := by
    simpa [argon2iMemoryDAG, hq] using
      argon2MemoryDAG_isDepthRobust_one hval (validRefSchedule_dataIndependent hval)
  refine ⟨hdr, ?_⟩
  exact graphCMC_ge_of_depthRobust hdr
    (argon2_reachesTarget_finalSink hval (validRefSchedule_dataIndependent hval) (by decide))

end Cslib.Crypto.Protocols.Argon2
