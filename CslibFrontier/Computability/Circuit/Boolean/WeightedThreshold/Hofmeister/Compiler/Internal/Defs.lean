/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.SinglePrime
public import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.List.FoldMax
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Internal definitions and shared helpers for the Hofmeister compiler

Cross-submodule executable definitions (`compileIntThrCode`, `compileIntThrOutput`,
`hofEmitLayers`, `hofEmitLayer`, `hofCollapseBlocks`, `hofBundleBlocks`, `hofEmitGateBundle`,
`hofEmitDualGate`, `hofEmitSignedGate`, `HofLayerState`), lane/sum/table-contract abstractions
(`hofPosLane`, `hofNegLane`, `hofWireSum`, `hofBundleOff`, `HofExactEval`, `HofBundleEval`,
`HofTableWf`, `HofTableEval`, `HofMarginOk`), and shared monotonicity and prefix-sum lemmas
imported privately by `Internal.Bundle`, `Internal.Layer`, `Internal.PolyTime`, and `Threshold`.
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal

open Finset

/-! ### 1. Executable DAG-shared layer compiler definitions -/

/-- Maximum bit-width across a raw `IntThreshold` gate list. -/
@[expose] def hofRawMaxBitWidth (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc (intThresholdBitWidth g.fst)) 0

/-- Maximum arity across a raw `IntThreshold` gate list. -/
@[expose] def hofRawMaxFanIn (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc g.fst.arity) 0

/-- Maximum collision bound `hofCollisionBound g.arity B` across a raw gate list. -/
@[expose] def hofRawMaxCollision (B : ℕ) (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc (hofCollisionBound g.fst.arity B)) 0

/-- Prefix sums starting at `start` of a list of block lengths. -/
@[expose] def hofPrefixSums (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | sz :: rest => start :: hofPrefixSums (start + sz) rest

/-- Positive dual-pair lane wire indices `[base, base + 2, …, base + 2 * (2 * off - 1)]`. -/
@[expose] def hofPosLane (base off : ℕ) : List ℕ :=
  (List.range (2 * off)).map fun idx => base + 2 * idx

/-- Negative dual-pair lane wire indices `[base + 1, base + 3, …, base + 2 * (2 * off - 1) + 1]`. -/
@[expose] def hofNegLane (base off : ℕ) : List ℕ :=
  (List.range (2 * off)).map fun idx => base + 2 * idx + 1

/-- Bundle half-size `t * hofShiftCount k B * (k + 1) ^ 2`. -/
@[expose] def hofBundleOff (t k B : ℕ) : ℕ :=
  t * hofShiftCount k B * (k + 1) ^ 2

/-- Wire-list chunk emitted by `hofEmitSignedGate` for a single `(wire, weight)` pair. -/
@[expose] def hofSignedWireChunk (ℓ tPrev : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (p : ℕ × ℤ) : List ℕ :=
  let u := p.fst
  let α := p.snd
  if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
    let b := bundleTab.getD u (0, 0)
    let lane := if 0 ≤ α then hofPosLane b.fst b.snd else hofNegLane b.fst b.snd
    (List.replicate α.natAbs lane).flatten
  else
    let ex := exactTab.getD u (0, 0)
    let w : ℤ := (tPrev : ℤ) * α
    if 0 ≤ w then List.replicate w.natAbs ex.fst else List.replicate w.natAbs ex.snd

/-- Threshold adjustment term contributed by a single `(wire, weight)` pair in
`hofEmitSignedGate`. -/
@[expose] def hofSignedAdj (ℓ tPrev : ℕ) (depthTab : List ℕ) (bundleTab : List (ℕ × ℕ))
    (p : ℕ × ℤ) : ℤ :=
  let u := p.fst
  let α := p.snd
  if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
    ((α.natAbs * (bundleTab.getD u (0, 0)).snd : ℕ) : ℤ)
  else
    let w : ℤ := (tPrev : ℤ) * α
    if 0 ≤ w then 0 else (w.natAbs : ℤ)

/-- Emit a single unweighted `.threshold` gate implementing `∑ i, α_i * y_{ws[i]} ≥ θ` at layer
`ℓ ≥ 1`. -/
@[expose] def hofEmitSignedGate (ℓ tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (ws : List ℕ) (weights : List ℤ) (θ : ℤ) :
    Threshold.Op × List ℕ :=
  let pairs := ws.zip weights
  let allWires := pairs.flatMap (hofSignedWireChunk ℓ tPrev depthTab exactTab bundleTab)
  let adj := (pairs.map (hofSignedAdj ℓ tPrev depthTab bundleTab)).sum
  let M := allWires.length
  let rhs : ℤ := (tPrev : ℤ) * θ - (errMargin : ℤ) + adj
  let cutoff : ℕ := if rhs ≤ 0 then 0 else if (M : ℤ) < rhs then M + 1 else rhs.toNat
  (.threshold M cutoff, allWires)

/-- Emit a dual pair of unweighted `.threshold` gates realizing an atomic signed-weight gate and
its exact Boolean negation. -/
@[expose] def hofEmitDualGate (ℓ tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) {k : ℕ} (ws : List ℕ) (a : HofAtomicGate k) :
    List (Threshold.Op × List ℕ) :=
  let wL := List.ofFn a.weight
  [hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws wL a.threshold,
   hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws
     (wL.map (-·)) (1 - a.threshold)]

/-- Emit the `4 * hofBundleOff t op.arity B` dual-pair unweighted `.threshold` gates for a single
`IntThreshold` gate at layer `ℓ`. -/
@[expose] def hofEmitGateBundle (ℓ B t tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (op : IntThreshold.Op) (ws : List ℕ) :
    List (Threshold.Op × List ℕ) :=
  (hofAtomicBundle op B t).gates.flatMap
    (hofEmitDualGate ℓ tPrev errMargin depthTab exactTab bundleTab ws)

/-- Mutable layer-by-layer compilation state across layers `0, 1, …, d`. -/
structure HofLayerState where
  /-- Accumulated unweighted `Threshold` gates emitted so far. -/
  accGates : List (Threshold.Op × List ℕ)
  /-- Exact `(posWire, negWire)` literal pair for each original wire `u < n + s`. -/
  exactTab : List (ℕ × ℕ)
  /-- Layer-`ℓ` bundle descriptor `(baseWire, offset)` for each original wire `u < n + s`. -/
  bundleTab : List (ℕ × ℕ)

/-- Collapse-pair gate blocks emitted at layer `ℓ` for depth-`(ℓ - 1)` gates (when `2 ≤ ℓ`). -/
@[expose] def hofCollapseBlocks (n E ℓ s : ℕ) (depthTab : List ℕ) (bundleTab : List (ℕ × ℕ)) :
    List (List (Threshold.Op × List ℕ)) :=
  (List.range s).map fun g =>
    let u := n + g
    if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
      let b := bundleTab.getD u (0, 0)
      [(.threshold (2 * b.snd) (b.snd + E + 1), hofPosLane b.fst b.snd),
       (.threshold (2 * b.snd) (b.snd - E), hofNegLane b.fst b.snd)]
    else []

/-- Bundle gate blocks emitted at layer `ℓ` for depth-`ℓ` gates. -/
@[expose] def hofBundleBlocks (n B ℓ tCur tPrev errMargin : ℕ)
    (gates : List (IntThreshold.Op × List ℕ)) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) : List (List (Threshold.Op × List ℕ)) :=
  gates.zipIdx.map fun ((op, ws), g) =>
    if depthTab.getD (n + g) 0 = ℓ then
      hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws
    else []

/-- Emit one parallel threshold layer `ℓ` (`1 ≤ ℓ ≤ d`). -/
@[expose] def hofEmitLayer (n B E ℓ tCur tPrev errMargin : ℕ)
    (gates : List (IntThreshold.Op × List ℕ)) (depthTab : List ℕ)
    (st : HofLayerState) : HofLayerState :=
  let startCollapse := n + st.accGates.length
  let collapseBlocks := hofCollapseBlocks n E ℓ gates.length depthTab st.bundleTab
  let collapseBases := hofPrefixSums startCollapse (collapseBlocks.map List.length)
  let collapseFlat := collapseBlocks.flatten
  let exactTab' := st.exactTab.take n ++ (List.range gates.length).map fun g =>
    let u := n + g
    if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
      let b := collapseBases.getD g 0
      (b, b + 1)
    else st.exactTab.getD u (0, 0)
  let startBundle := startCollapse + collapseFlat.length
  let bundleBlocks := hofBundleBlocks n B ℓ tCur tPrev errMargin gates depthTab
    st.exactTab st.bundleTab
  let bundleBases := hofPrefixSums startBundle (bundleBlocks.map List.length)
  let bundleFlat := bundleBlocks.flatten
  let bundleTab' := List.replicate n (0, 0) ++ gates.zipIdx.map fun ((op, _), g) =>
    if depthTab.getD (n + g) 0 = ℓ then
      (bundleBases.getD g 0, hofBundleOff tCur op.arity B)
    else (0, 0)
  ⟨st.accGates ++ collapseFlat ++ bundleFlat, exactTab', bundleTab'⟩

/-- Emit layers `1, 2, …, m` of a depth-`d` compilation (`m ≤ d`). -/
@[expose] def hofEmitLayers (d n K B E : ℕ) (gates : List (IntThreshold.Op × List ℕ))
    (depthTab : List ℕ) : ℕ → HofLayerState
  | 0 =>
    ⟨(List.range n).map fun i => (.not, [i]),
     (List.range n).map (fun i => (i, n + i)) ++ List.replicate gates.length (0, 0),
     List.replicate (n + gates.length) (0, 0)⟩
  | m + 1 =>
    let prev := hofEmitLayers d n K B E gates depthTab m
    let ℓ := m + 1
    let tCur := hofLayerPrecision K E (d - ℓ)
    let tPrev := if ℓ = 1 then 1 else hofLayerPrecision K E (d - m)
    let errMargin := if ℓ = 1 then 0 else hofLayerWeightCap K E (d - ℓ) * E
    hofEmitLayer n B E ℓ tCur tPrev errMargin gates depthTab prev

/-- Assemble the final `(gates, outs)` circuit code from the depth-`d` layer state `st`. -/
@[expose] def compileIntThrOutput (d n E : ℕ) (depthTab : List ℕ) (st : HofLayerState)
    (outs : List ℕ) : List (Threshold.Op × List ℕ) × List ℕ :=
  let outWire := outs.getD 0 0
  let outDepth := depthTab.getD outWire 0
  if d < outDepth then
    ([(.threshold 0 1, [])], [n])
  else if outDepth = 0 then
    if outWire < n then ([], [outWire]) else ([(.threshold 0 1, [])], [n])
  else if outDepth = d then
    let b := st.bundleTab.getD outWire (0, 0)
    (st.accGates ++ [(.threshold (2 * b.snd) (b.snd + E + 1), hofPosLane b.fst b.snd)],
      [n + st.accGates.length])
  else
    (st.accGates, [(st.exactTab.getD outWire (0, 0)).fst])

/-- Raw circuit code emitted by the DAG-shared depth-`d` Hofmeister compiler. -/
@[expose] def compileIntThrCode (d n : ℕ) (gates : List (IntThreshold.Op × List ℕ))
    (outs : List ℕ) : List (Threshold.Op × List ℕ) × List ℕ :=
  let depthTab := Circuit.rawDepthTable (σ := IntThreshold.signature) n gates
  let B := hofRawMaxBitWidth gates
  let K := hofRawMaxFanIn gates
  let E := hofRawMaxCollision B gates
  compileIntThrOutput d n E depthTab (hofEmitLayers d n K B E gates depthTab d) outs

/-! ### 2. Shared wire-sum, lane, table-contract, prefix-sum, and monotonicity helpers -/

/-- Sum of `Bool.toNat` values of wire list `ws` under Boolean trace `ev`. -/
@[expose] def hofWireSum (ev : List Bool) (ws : List ℕ) : ℕ :=
  (ws.map fun w => (ev.getD w false).toNat).sum

/-- Exact literal pair specification: `(pos, neg)` in `ev` evaluates to `(v, !v)`. -/
@[expose] def HofExactEval (ev : List Bool) (pair : ℕ × ℕ) (v : Bool) : Prop :=
  ev.getD pair.fst false = v ∧ ev.getD pair.snd false = !v

/-- Dual-pair bundle specification: `(base, off)` in `ev` has negated odd lanes and its positive
lane sum lies in `[off + t * v.toNat, off + t * v.toNat + E]`. -/
@[expose] def HofBundleEval (ev : List Bool) (base off t E : ℕ) (v : Bool) : Prop :=
  (∀ idx < 2 * off, ev.getD (base + 2 * idx + 1) false = !ev.getD (base + 2 * idx) false) ∧
  off + t * v.toNat ≤ hofWireSum ev (hofPosLane base off) ∧
  hofWireSum ev (hofPosLane base off) ≤ off + t * v.toNat + E

/-- Wire-index well-formedness contract for `(depthTab, exactTab, bundleTab)` at layer `ℓ`. -/
structure HofTableWf (n s K B ℓ tPrev accLen : ℕ)
    (depthTab : List ℕ) (exactTab bundleTab : List (ℕ × ℕ)) : Prop where
  /-- Exact literal wire indices for depth `0` and depths `≤ ℓ - 2` lie below `n + accLen`. -/
  exact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
      (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
    (exactTab.getD u (0, 0)).fst < n + accLen ∧ (exactTab.getD u (0, 0)).snd < n + accLen
  /-- Bundle wire slices for depth `ℓ - 1` lie below `n + accLen` with bounded half-size. -/
  bundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
    (bundleTab.getD u (0, 0)).fst + 4 * (bundleTab.getD u (0, 0)).snd ≤ n + accLen ∧
    (bundleTab.getD u (0, 0)).snd ≤ hofBundleOff tPrev K B

/-- Semantic evaluation contract for `(depthTab, exactTab, bundleTab)` at layer `ℓ`. -/
structure HofTableEval (n s E ℓ tPrev : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (ev orig : List Bool) : Prop where
  /-- Exact literal pairs faithfully evaluate depth `0` and depths `≤ ℓ - 2`. -/
  exact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
      (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
    HofExactEval ev (exactTab.getD u (0, 0)) (orig.getD u false)
  /-- Bundles at depth `ℓ - 1` satisfy `HofBundleEval` at precision `tPrev`. -/
  bundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
    let b := bundleTab.getD u (0, 0)
    HofBundleEval ev b.fst b.snd tPrev E (orig.getD u false)

/-- Layer-`ℓ` signed-perturbation margin contract for total `ℓ₁`-weight cap `W`. -/
abbrev HofMarginOk (E ℓ tPrev errMargin W : ℕ) : Prop :=
  (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0) ∨
    (2 ≤ ℓ ∧ errMargin = W * E ∧ 2 * W * E + 1 ≤ tPrev)

/-- Every element's image under `f` is bounded by folding `max` over the list from `0`. -/
theorem le_foldl_max_zero {α : Type*} {l : List α} {f : α → ℕ} {a : α} (ha : a ∈ l) :
    f a ≤ l.foldl (fun acc x => max acc (f x)) 0 := by
  rw [← List.foldl_map]
  exact List.mem_le_foldl_max (List.mem_map_of_mem ha)

/-- `hofBundleOff` is monotone in precision `t` and fan-in `k`. -/
theorem hofBundleOff_mono {t₁ t₂ k₁ k₂ B : ℕ} (ht : t₁ ≤ t₂) (hk : k₁ ≤ k₂) :
    hofBundleOff t₁ k₁ B ≤ hofBundleOff t₂ k₂ B := by
  unfold hofBundleOff
  have hsh : hofShiftCount k₁ B ≤ hofShiftCount k₂ B := by
    unfold hofShiftCount
    have := Nat.log_mono_right (b := 2) (show 3 * k₁ + 6 ≤ 3 * k₂ + 6 by omega)
    omega
  gcongr

private theorem hofLayerPrecision_mono_step (K E r : ℕ) :
    hofLayerPrecision K E r ≤ hofLayerPrecision K E (r + 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · induction r <;> simp [hofLayerPrecision]
  · rcases Nat.eq_zero_or_pos E with rfl | hE
    · induction r <;> simp [hofLayerPrecision]
    · set t := hofLayerPrecision K E r
      have hch : t ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + t) := by
        unfold Nat.chebyshevPrimeBound
        have := Nat.le_mul_of_pos_right (hofPrimeFloor K + t + 1)
          (by omega : 1 ≤ 2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4)
        omega
      have htE : t ≤ K * Nat.chebyshevPrimeBound (hofPrimeFloor K + t) * E :=
        (hch.trans (Nat.le_mul_of_pos_left _ hK)).trans (Nat.le_mul_of_pos_right _ hE)
      exact (by linarith :
        t ≤ 2 * (K * Nat.chebyshevPrimeBound (hofPrimeFloor K + t)) * E + 1).trans
        (le_max_right _ _)

/-- `hofLayerPrecision K E` is monotone in the layer distance `r`. -/
theorem hofLayerPrecision_mono {K E r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hofLayerPrecision K E r₁ ≤ hofLayerPrecision K E r₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => simp
  | succ m ih => exact (ih (Nat.le_add_right r₁ m)).trans (hofLayerPrecision_mono_step K E (r₁ + m))

/-- Closed-form prefix-sum characterization of `hofPrefixSums`. -/
theorem hofPrefixSums_eq_map_range (start : ℕ) (ls : List ℕ) :
    hofPrefixSums start ls = (List.range ls.length).map fun i => start + (ls.take i).sum := by
  induction ls generalizing start with
  | nil => rfl
  | cons sz rest ih =>
    rw [hofPrefixSums, ih (start + sz), List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.take_zero, List.sum_nil, add_zero, Function.comp_def, List.take_succ_cons,
      List.sum_cons, Nat.add_assoc]

/-- Positive lane length equals `2 * off`. -/
theorem length_hofPosLane (base off : ℕ) : (hofPosLane base off).length = 2 * off := by
  simp [hofPosLane]

/-- Negative lane length equals `2 * off`. -/
theorem length_hofNegLane (base off : ℕ) : (hofNegLane base off).length = 2 * off := by
  simp [hofNegLane]

/-- Every wire index in `hofPosLane base off` is strictly below `bound` when
`base + 4 * off ≤ bound`. -/
theorem mem_hofPosLane_lt {base off bound w : ℕ}
    (hbound : base + 4 * off ≤ bound) (hw : w ∈ hofPosLane base off) :
    w < bound := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hw
  have := List.mem_range.mp hidx
  omega

/-- Every wire index in `hofNegLane base off` is strictly below `bound` when
`base + 4 * off ≤ bound`. -/
theorem mem_hofNegLane_lt {base off bound w : ℕ}
    (hbound : base + 4 * off ≤ bound) (hw : w ∈ hofNegLane base off) :
    w < bound := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hw
  have := List.mem_range.mp hidx
  omega

/-- Exact evaluation of a raw `.threshold ws.length cutoff` gate in terms of `hofWireSum`. -/
theorem eval_threshold_rawGate (ev : List Bool) (ws : List ℕ) (cutoff : ℕ) :
    Threshold.interpretation (.threshold ws.length cutoff)
      (fun a => ws[a.val]?.elim false (ev.getD · false)) =
      decide (cutoff ≤ hofWireSum ev ws) := by
  simp only [Threshold.interpretation_threshold, threshold_apply, BitString.weight_eq_sum_toNat,
    hofWireSum]
  congr 2
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i _ h₂ => by
    have hi : i < ws.length := by simpa using h₂
    simp

/-- Evaluating a `.threshold (2 * off) cutoff` gate over `hofPosLane base off`. -/
theorem eval_threshold_hofPosLane (ev : List Bool) (base off cutoff : ℕ) :
    Threshold.interpretation (.threshold (2 * off) cutoff)
      (fun a => (hofPosLane base off)[a.val]?.elim false (ev.getD · false)) =
      decide (cutoff ≤ hofWireSum ev (hofPosLane base off)) := by
  have h := eval_threshold_rawGate ev (hofPosLane base off) cutoff
  rw [length_hofPosLane] at h
  exact h

/-- Sum of negated and positive lane counts for a valid dual-pair bundle equals `2 * off`. -/
theorem hofWireSum_neg_add_pos (ev : List Bool) (base off : ℕ)
    (hneg : ∀ idx < 2 * off, ev.getD (base + 2 * idx + 1) false = !ev.getD (base + 2 * idx) false) :
    hofWireSum ev (hofNegLane base off) + hofWireSum ev (hofPosLane base off) = 2 * off := by
  simp only [hofWireSum, hofNegLane, hofPosLane, List.map_map, Function.comp_def]
  change (∑ idx ∈ Finset.range (2 * off), (ev.getD (base + 2 * idx + 1) false).toNat) +
    (∑ idx ∈ Finset.range (2 * off), (ev.getD (base + 2 * idx) false).toNat) = 2 * off
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (g := fun _ => 1) fun idx hidx => ?_).trans (by simp)
  rw [hneg idx (Finset.mem_range.mp hidx)]
  cases ev.getD (base + 2 * idx) false <;> rfl

/-- Positive collapse threshold gate recovers `v` from a precision-`t` bundle (`E + 1 ≤ t`). -/
theorem hof_eval_collapsed_pos {bSnd E t raw : ℕ} {v : Bool}
    (h1 : bSnd + t * v.toNat ≤ raw) (h2 : raw ≤ bSnd + t * v.toNat + E) (ht : E + 1 ≤ t) :
    decide (bSnd + E + 1 ≤ raw) = v := by
  cases v <;> simp at h1 h2 ⊢ <;> omega

end Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal
