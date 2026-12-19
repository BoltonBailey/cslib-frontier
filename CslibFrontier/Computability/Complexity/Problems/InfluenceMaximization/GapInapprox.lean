/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.InfluenceMaximization.SharpThreshold
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Problems.InfluenceMaximization.Internal.BipartiteGadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# `n ^ (1 - ε)` Inapproximability of Sharp-Threshold Influence Maximization (Exercise 24.3(b))

This module formalizes the three-layer amplifier reduction from `VertexCover` to
`GapSharpThresholdInfluence ε` ([Kleinberg2007], Section 24.4, p. 623, and Exercise 24.3(b),
p. 632; [KempeKleinbergTardos2003]), establishing:

* `Cslib.Complexity.GapSharpThresholdInfluence`, `Cslib.Complexity.vertexCoverToSharpThreshold`:
  the `n ^ (1 - ε)` gap promise problem and polynomial-time three-layer amplifier reduction.
* `Cslib.Complexity.polyTimeReducible_VertexCover_GapSharpThresholdInfluence`,
  `Cslib.Complexity.GapSharpThresholdInfluence_npHard`,
  `Cslib.Complexity.SharpThresholdInfluence_npHard`,
  `Cslib.Complexity.SharpThresholdInfluence_npComplete`: `NP`-hardness of the `n ^ (1 - ε)` gap
  problem and `NP`-completeness of `SharpThresholdInfluence`.
* `Cslib.Complexity.P_eq_NP_of_sharpThreshold_valueApprox`,
  `Cslib.Complexity.P_eq_NP_of_sharpThreshold_approx`: any polynomial-time
  `n ^ (1 - ε)`-approximation algorithm (returning a rational estimate or feasible seed list)
  implies `P = NP`.

## References

* [KempeKleinbergTardos2003]
* [Kleinberg2007]
* [Karp1972]
-/

public section

namespace Cslib.Complexity

open Cslib.GameTheory.Network Cslib.Complexity.InfluenceMaximization.Internal
open Turing.MultiTapeTM ComputableInPolyTime

/-- **`n ^ (1 - ε)` Gap Problem for Sharp-Threshold Influence Maximization** ([Kleinberg2007],
Section 24.4, p. 623, and Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]):
among valid instances with `1 < numVertices`, yes-instances achieve optimal expected influence at
least `target`, while no-instances have optimal expected influence at most
`target / numVertices ^ (1 - ε)`. -/
@[expose] noncomputable def GapSharpThresholdInfluence (ε : ℝ) :
    PromiseProblem SharpThresholdInstance :=
  (PromiseProblem.gapMax
    (fun x => x.network.optInfluence x.budget)
    (fun x => (x.target : ℝ))
    (fun x => (x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε))).restrict
    {x | x.network.IsValid ∧ 1 < x.network.numVertices}

theorem mem_yes_GapSharpThresholdInfluence {ε : ℝ} {x : SharpThresholdInstance} :
    x ∈ (GapSharpThresholdInfluence ε).yes ↔
      x.network.IsValid ∧ 1 < x.network.numVertices ∧
        (x.target : ℝ) ≤ x.network.optInfluence x.budget := by
  simp [GapSharpThresholdInfluence, and_comm, and_left_comm, and_assoc]

theorem mem_no_GapSharpThresholdInfluence {ε : ℝ} {x : SharpThresholdInstance} :
    x ∈ (GapSharpThresholdInfluence ε).no ↔
      x.network.IsValid ∧ 1 < x.network.numVertices ∧
        x.network.optInfluence x.budget ≤ (x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε) ∧
        (x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε) < (x.target : ℝ) := by
  simp [GapSharpThresholdInfluence, and_comm, and_left_comm, and_assoc]

/-! ### Amplifier gadget reduction from `VertexCover` -/

/-- Fixed YES gap instance with amplification exponent `d`: vertex `0` activates all `4 ^ d`
leaves with threshold `1`, giving optimal `1`-seed influence `1 + 4 ^ d ≥ 4 ^ d`. -/
private def yesGapInstance (d : ℕ) : SharpThresholdInstance :=
  let M := 4 ^ d
  ⟨⟨4 + M, (List.range M).map fun j => (0, 4 + j), List.replicate (4 + M) 1⟩, 1, M⟩

/-- Fixed NO gap instance with amplification exponent `d`: `4 + 4 ^ d` isolated vertices with
threshold `1`, giving optimal `1`-seed influence `1`. -/
private def noGapInstance (d : ℕ) : SharpThresholdInstance :=
  let M := 4 ^ d
  ⟨⟨4 + M, [], List.replicate (4 + M) 1⟩, 1, M⟩

/-- Non-trivial branch of `vertexCoverToSharpThreshold`: three-layer amplifier network for
`x.k ≤ mV`, `0 < mE`, and `0 < x.k`. -/
private def sharpThresholdMain (d : ℕ) (x : VertexCoverInstance) : SharpThresholdInstance :=
  let mV := x.graph.distinctVertices.length
  let mE := (VertexCover.properEdges x.graph).length
  let M := (mV + mE + 4) ^ d
  ⟨⟨mV + mE + M,
    bipartiteEdgesUW x.graph ++
      ((List.range M).flatMap fun r => (List.range mE).map fun j => (mV + j, mV + mE + r)),
    List.replicate (mV + mE) 1 ++ List.replicate M mE⟩, x.k, M⟩

/-- **Three-layer amplifier reduction** from `VertexCover` to `GapSharpThresholdInfluence`:
given exponent `d ≥ 2` and `(G, k)`, trivial cases map to `yesGapInstance d` / `noGapInstance d`;
otherwise, with `mV = |distinctVertices|`, `mE = |properEdges|`, `L = mV + mE + 4`, and
`M = L ^ d`, the network has:
* Layer 1 (`0 .. mV - 1`): vertex nodes (no incoming edges, threshold `1`);
* Layer 2 (`mV .. mV + mE - 1`): edge nodes (incoming edges from both endpoints, threshold `1`);
* Layer 3 (`mV + mE .. mV + mE + M - 1`): `M` amplifier nodes (incoming edges from all `mE` edge
  nodes, threshold `mE`). -/
def vertexCoverToSharpThreshold (d : ℕ) (x : VertexCoverInstance) : SharpThresholdInstance :=
  let mV := x.graph.distinctVertices.length
  let mE := (VertexCover.properEdges x.graph).length
  if mV < x.k then noGapInstance d
  else if mE = 0 then yesGapInstance d
  else if x.k = 0 then noGapInstance d
  else sharpThresholdMain d x

/-- Core gap algebra: when `4 ≤ L`, `2 ≤ d`, `0 < ε < 1`, `2 ≤ (d + 1) * ε`, and
`n ≤ L + L ^ d`, we have `L ≤ L ^ d / n ^ (1 - ε)` and `L ^ d / n ^ (1 - ε) < L ^ d`. -/
private theorem gap_ineq_of_pow {L d n : ℕ} {ε : ℝ}
    (hL : 4 ≤ L) (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hde : 2 ≤ ((d + 1 : ℕ) : ℝ) * ε) (hn_pos : 1 < n) (hn_lt : n ≤ L + L ^ d) :
    (L : ℝ) ≤ ((L ^ d : ℕ) : ℝ) / (n : ℝ) ^ (1 - ε) ∧
      ((L ^ d : ℕ) : ℝ) / (n : ℝ) ^ (1 - ε) < ((L ^ d : ℕ) : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_gt1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos (by linarith) _
  have hpow_gt1 : (1 : ℝ) < (n : ℝ) ^ (1 - ε) := Real.one_lt_rpow hn_gt1 (by linarith)
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by positivity
  have hbound_nat : n < L ^ (d + 1) := by
    have hL_le : L ≤ L ^ d := Nat.le_self_pow (by omega) L
    have hLd : 0 < L ^ d := by positivity
    have h4 : 4 * L ^ d ≤ L * L ^ d := Nat.mul_le_mul_right _ hL
    rw [pow_succ']
    omega
  have hrpow_lt : (n : ℝ) ^ (1 - ε) < (L : ℝ) ^ (d - 1) := by
    calc (n : ℝ) ^ (1 - ε)
        < ((L : ℝ) ^ (d + 1)) ^ (1 - ε) :=
          Real.rpow_lt_rpow (Nat.cast_nonneg n) (by exact_mod_cast hbound_nat) (by linarith)
      _ = ((L : ℝ) ^ ((d + 1 : ℕ) : ℝ)) ^ (1 - ε) := by rw [Real.rpow_natCast]
      _ = (L : ℝ) ^ (((d + 1 : ℕ) : ℝ) * (1 - ε)) := (Real.rpow_mul hL_pos.le _ _).symm
      _ ≤ (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hL_gt1.le ?_
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          cast_linarith
      _ = (L : ℝ) ^ (d - 1) := Real.rpow_natCast (L : ℝ) (d - 1)
  have hmul : (L : ℝ) * (n : ℝ) ^ (1 - ε) ≤ ((L ^ d : ℕ) : ℝ) :=
    calc (L : ℝ) * (n : ℝ) ^ (1 - ε)
        ≤ (L : ℝ) * (L : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_left hrpow_lt.le hL_pos.le
      _ = ((L ^ d : ℕ) : ℝ) := by rw [Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact ⟨(le_div_iff₀ hpow_pos).2 hmul, (div_lt_iff₀ hpow_pos).2 (by nlinarith)⟩

private theorem sixteen_le_pow {L d : ℕ} (hL : 4 ≤ L) (hd : 2 ≤ d) : 16 ≤ L ^ d :=
  calc 16 = 4 ^ 2 := by norm_num
    _ ≤ L ^ 2 := Nat.pow_le_pow_left hL 2
    _ ≤ L ^ d := Nat.pow_le_pow_right (by omega) hd

private theorem yesGapInstance_mem_yes {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) :
    yesGapInstance d ∈ (GapSharpThresholdInfluence ε).yes := by
  have hM : 16 ≤ 4 ^ d := sixteen_le_pow le_rfl hd
  rw [mem_yes_GapSharpThresholdInfluence]
  refine ⟨⟨by simp [yesGapInstance], fun _ hτ => (List.mem_replicate.1 hτ).2 ▸ le_rfl,
    fun e he => by
      obtain ⟨j, hj, rfl⟩ := by simpa only [yesGapInstance, List.mem_map, List.mem_range] using he
      dsimp [yesGapInstance]
      omega⟩, by dsimp [yesGapInstance]; omega, ?_⟩
  rw [SharpThresholdNetwork.le_optInfluence_iff]
  set N := (yesGapInstance d).network
  let v0 : Fin N.numVertices := ⟨0, by dsimp [N, yesGapInstance]; omega⟩
  refine ⟨{v0}, by simp [yesGapInstance], ?_⟩
  rw [N.influence_eq_card_detFinal]
  have hsub : (Finset.univ.filter fun v : Fin N.numVertices => 4 ≤ v.val) ⊆ N.detFinal {v0} := by
    intro v hv
    have hv4 : 4 ≤ v.val := (Finset.mem_filter.1 hv).2
    have hstep1 : v ∈ N.detStep {v0} := by
      rw [N.mem_detStep]
      right
      rw [show N.thresholdAt v = 1 by simp [SharpThresholdNetwork.thresholdAt, N, yesGapInstance]]
      refine Finset.one_le_card.2 ⟨v0, Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, ?_⟩⟩
      rw [Digraph.mem_inNeighbors, N.toDigraph_adj_iff]
      refine ⟨(0, v.val), ?_, rfl, rfl⟩
      simp only [N, yesGapInstance, List.mem_map, List.mem_range]
      exact ⟨v.val - 4, by have := v.isLt; dsimp [N, yesGapInstance] at this; omega,
        Prod.ext rfl (by omega)⟩
    exact N.detStep_iterate_mono {v0}
      (show 1 ≤ N.numVertices by dsimp [N, yesGapInstance]; omega) (by simpa using hstep1)
  have hcard := card_filter_ge_fin N.numVertices 4 (4 ^ d) rfl
  exact_mod_cast (hcard ▸ Finset.card_le_card hsub : 4 ^ d ≤ (N.detFinal {v0}).card)

private theorem noGapInstance_mem_no {d : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) (hde : 2 ≤ ((d + 1 : ℕ) : ℝ) * ε) :
    noGapInstance d ∈ (GapSharpThresholdInfluence ε).no := by
  have hM : 16 ≤ 4 ^ d := sixteen_le_pow le_rfl hd
  have hgap := gap_ineq_of_pow (L := 4) (d := d) (n := 4 + 4 ^ d) (ε := ε)
    le_rfl hd hε0 hε1 hde (by omega) le_rfl
  rw [mem_no_GapSharpThresholdInfluence]
  refine ⟨⟨by simp [noGapInstance], fun _ hτ => (List.mem_replicate.1 hτ).2 ▸ le_rfl,
    fun _ h => by simp [noGapInstance] at h⟩, by dsimp [noGapInstance]; omega, ?_, hgap.2⟩
  rw [SharpThresholdNetwork.optInfluence_le_iff]
  intro S hScard
  rw [(noGapInstance d).network.influence_eq_card_detFinal]
  have hsub : (noGapInstance d).network.detFinal S ⊆ S :=
    (noGapInstance d).network.detFinal_subset_of_closed Finset.Subset.rfl fun v _ => by
      have hempty : (noGapInstance d).network.toDigraph.inNeighbors v = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun u hu => by
          rw [Digraph.mem_inNeighbors, SharpThresholdNetwork.toDigraph_adj_iff] at hu
          simp [noGapInstance] at hu
      rw [hempty, Finset.inter_empty, Finset.card_empty]
      exact (noGapInstance d).network.one_le_thresholdAt v
  have hle : ((noGapInstance d).network.detFinal S).card ≤ 4 :=
    ((Finset.card_le_card hsub).trans hScard).trans (by dsimp [noGapInstance]; omega)
  exact (Nat.cast_le.2 hle).trans hgap.1

private theorem sharpThresholdMain_isValid {d : ℕ} {x : VertexCoverInstance}
    (hmE : 0 < (VertexCover.properEdges x.graph).length) :
    (sharpThresholdMain d x).network.IsValid := by
  refine ⟨by simp [sharpThresholdMain], fun τ hτ => ?_, fun e he => ?_⟩
  · simp only [sharpThresholdMain, List.mem_append, List.mem_replicate] at hτ
    rcases hτ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [sharpThresholdMain, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at he
    rcases he with heUW | ⟨r, hr, j, hj, rfl⟩
    · have hb := bipartiteEdgesUW_bounds heUW
      exact ⟨by dsimp [sharpThresholdMain]; omega, by dsimp [sharpThresholdMain]; omega⟩
    · exact ⟨by dsimp [sharpThresholdMain]; omega, by dsimp [sharpThresholdMain]; omega⟩

private theorem sharpThresholdMain_thresholdAt_UW {d : ℕ} {x : VertexCoverInstance}
    (hmE : 0 < (VertexCover.properEdges x.graph).length)
    (v : Fin (sharpThresholdMain d x).network.numVertices)
    (hv : v.val < x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length) :
    (sharpThresholdMain d x).network.thresholdAt v = 1 := by
  rw [(sharpThresholdMain d x).network.thresholdAt_eq_of_isValid (sharpThresholdMain_isValid hmE) v]
  simp [sharpThresholdMain, List.getElem_append_left, hv]

private theorem sharpThresholdMain_thresholdAt_Z {d : ℕ} {x : VertexCoverInstance}
    (hmE : 0 < (VertexCover.properEdges x.graph).length)
    (v : Fin (sharpThresholdMain d x).network.numVertices)
    (hv : x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length ≤ v.val) :
    (sharpThresholdMain d x).network.thresholdAt v = (VertexCover.properEdges x.graph).length := by
  rw [(sharpThresholdMain d x).network.thresholdAt_eq_of_isValid (sharpThresholdMain_isValid hmE) v]
  simp [sharpThresholdMain, List.getElem_append_right, hv]

private theorem sharpThresholdMain_adj_iff {d : ℕ} {x : VertexCoverInstance}
    (u v : Fin (sharpThresholdMain d x).network.numVertices) :
    (sharpThresholdMain d x).network.toDigraph.Adj u v ↔
      (∃ j : Fin (VertexCover.properEdges x.graph).length,
        v.val = x.graph.distinctVertices.length + j.val ∧
        (u.val = x.graph.distinctVertices.idxOf (VertexCover.properEdges x.graph)[j].1 ∨
          u.val = x.graph.distinctVertices.idxOf (VertexCover.properEdges x.graph)[j].2)) ∨
      (x.graph.distinctVertices.length ≤ u.val ∧
        u.val < x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length ∧
        x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length ≤ v.val) := by
  set mV := x.graph.distinctVertices.length
  set mE := (VertexCover.properEdges x.graph).length
  rw [SharpThresholdNetwork.toDigraph_adj_iff, ← mem_bipartiteEdgesUW_iff]
  constructor
  · rintro ⟨e, he, hu, hv⟩
    simp only [sharpThresholdMain, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at he
    rcases he with heUW | ⟨r, hr, j, hj, rfl⟩
    · exact Or.inl (by simpa [← hu, ← hv] using heUW)
    · exact Or.inr ⟨by dsimp at hu; omega, by dsimp at hu; omega, by dsimp at hv; omega⟩
  · rintro (hUW | ⟨hu1, hu2, hv1⟩)
    · exact ⟨(u.val, v.val), List.mem_append_left _ hUW, rfl, rfl⟩
    · refine ⟨(u.val, v.val), List.mem_append_right _ ?_, rfl, rfl⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨v.val - (mV + mE), by have := v.isLt; dsimp [sharpThresholdMain] at this; omega,
        u.val - mV, by omega, Prod.ext (by omega) (by omega)⟩

private theorem sharpThresholdMain_W_card (d : ℕ) (x : VertexCoverInstance) :
    (Finset.univ.filter fun w : Fin (sharpThresholdMain d x).network.numVertices =>
      x.graph.distinctVertices.length ≤ w.val ∧
        w.val < x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length).card =
      (VertexCover.properEdges x.graph).length := by
  rw [Fin.card_filter_val_Ico (by dsimp [sharpThresholdMain]; omega), Nat.add_sub_cancel_left]

/-- Every amplifier node `z` (`mV + mE ≤ z.val`) has incoming neighborhood equal to the edge layer
`W = {u | mV ≤ u.val < mV + mE}`. -/
private theorem sharpThresholdMain_inNeighbors_Z {d : ℕ} {x : VertexCoverInstance}
    {z : Fin (sharpThresholdMain d x).network.numVertices}
    (hz : x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length ≤ z.val) :
    (sharpThresholdMain d x).network.toDigraph.inNeighbors z =
      Finset.univ.filter fun u : Fin (sharpThresholdMain d x).network.numVertices =>
        x.graph.distinctVertices.length ≤ u.val ∧
          u.val < x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length := by
  ext u
  simp only [Digraph.mem_inNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    sharpThresholdMain_adj_iff]
  exact ⟨fun h => h.elim (fun ⟨j, hvj, _⟩ => by have := j.isLt; omega) fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2, hz⟩⟩

private theorem sharpThresholdMain_mem_yes {d : ℕ} {ε : ℝ} {x : VertexCoverInstance}
    (hd : 2 ≤ d) (hmE_pos : 0 < (VertexCover.properEdges x.graph).length)
    (hx : x ∈ VertexCover) :
    sharpThresholdMain d x ∈ (GapSharpThresholdInfluence ε).yes := by
  set mV := x.graph.distinctVertices.length
  set mE := (VertexCover.properEdges x.graph).length
  set M := (mV + mE + 4) ^ d
  set N := (sharpThresholdMain d x).network
  have hM16 : 16 ≤ M := sixteen_le_pow (by omega) hd
  have hnum : N.numVertices = mV + mE + M := rfl
  have hgt1 : 1 < N.numVertices := by omega
  rw [mem_yes_GapSharpThresholdInfluence]
  refine ⟨sharpThresholdMain_isValid hmE_pos, hgt1, ?_⟩
  rw [SharpThresholdNetwork.le_optInfluence_iff]
  obtain ⟨C, hCV, hcov, hcard⟩ := mem_VertexCover_iff.1 hx
  let S : Finset (Fin N.numVertices) := coverSeedFinset x.graph C N.numVertices
  refine ⟨S, ((card_coverSeedFinset (by omega) hCV).trans hcard).le, ?_⟩
  rw [N.influence_eq_card_detFinal]
  have hW_step1 : (Finset.univ.filter fun w : Fin N.numVertices =>
      mV ≤ w.val ∧ w.val < mV + mE) ⊆ N.detStep S := fun w hw => by
    rcases (Finset.mem_filter.1 hw).2 with ⟨hw1, hw2⟩
    rw [N.mem_detStep]
    right
    rw [sharpThresholdMain_thresholdAt_UW hmE_pos w hw2]
    let j : Fin mE := ⟨w.val - mV, by omega⟩
    obtain ⟨u, huS, hu_eq⟩ := exists_mem_coverSeedFinset_of_covers (n := N.numVertices)
      (by omega) (VertexCover.covers_properEdges_iff.2 hcov) j
    exact Finset.one_le_card.2 ⟨u, Finset.mem_inter.2 ⟨huS, Digraph.mem_inNeighbors.2
      ((sharpThresholdMain_adj_iff u w).2 (Or.inl ⟨j, (Nat.add_sub_cancel' hw1).symm, hu_eq⟩))⟩⟩
  have hZ_sub : (Finset.univ.filter fun z : Fin N.numVertices => mV + mE ≤ z.val) ⊆
      N.detFinal S := fun z hz => by
    have hz_ge : mV + mE ≤ z.val := (Finset.mem_filter.1 hz).2
    have hz_step2 : z ∈ N.detStep^[2] S := by
      rw [Function.iterate_succ_apply', Function.iterate_one, N.mem_detStep]
      right
      rw [sharpThresholdMain_thresholdAt_Z hmE_pos z hz_ge, sharpThresholdMain_inNeighbors_Z hz_ge,
        Finset.inter_eq_right.2 hW_step1, sharpThresholdMain_W_card]
    exact N.detStep_iterate_mono S (by omega : 2 ≤ N.numVertices) hz_step2
  have hZ_card := card_filter_ge_fin N.numVertices (mV + mE) M hnum
  exact_mod_cast (hZ_card ▸ Finset.card_le_card hZ_sub : M ≤ (N.detFinal S).card)

private theorem exists_uncovered_edge_of_not_mem_VertexCover {d : ℕ} {x : VertexCoverInstance}
    (hk_le : x.k ≤ x.graph.distinctVertices.length) (hnot : x ∉ VertexCover)
    {S : Finset (Fin (sharpThresholdMain d x).network.numVertices)} (hScard : S.card ≤ x.k) :
    ∃ j₀ : Fin (VertexCover.properEdges x.graph).length,
      ∀ u ∈ S, u.val ≠ x.graph.distinctVertices.length + j₀.val ∧
        u.val ≠ x.graph.distinctVertices.idxOf (VertexCover.properEdges x.graph)[j₀].1 ∧
        u.val ≠ x.graph.distinctVertices.idxOf (VertexCover.properEdges x.graph)[j₀].2 := by
  set vs := x.graph.distinctVertices
  set es := VertexCover.properEdges x.graph
  set mV := vs.length
  set mE := es.length
  by_contra hall
  push Not at hall
  let S_UW := S.filter fun i : Fin (sharpThresholdMain d x).network.numVertices => i.val < mV + mE
  let mapNode : Fin (sharpThresholdMain d x).network.numVertices → ℕ := fun i =>
    if i.val < mV then vs.getD i.val 0 else (es.getD (i.val - mV) (0, 0)).1
  apply hnot
  rw [mem_VertexCover_iff_exists_card_le]
  refine ⟨(Graph.length_distinctVertices x.graph).symm ▸ hk_le, S_UW.image mapNode, ?_,
    VertexCover.covers_properEdges_iff.1 ?_,
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hScard)⟩
  · intro v hvC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hvC
    have hilt : i.val < mV + mE := (Finset.mem_filter.1 hi).2
    dsimp only [mapNode]
    split_ifs with h1
    · rw [List.getD_eq_getElem _ _ h1]
      exact Graph.mem_distinctVertices.1 (List.getElem_mem h1)
    · have hj : i.val - mV < mE := by omega
      rw [List.getD_eq_getElem _ _ hj]
      exact (VertexCover.mem_properEdges.1 (List.getElem_mem hj)).2.1
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨u, huS, hu⟩ := hall ⟨j, hj⟩
    have hmem_UW (hlt : u.val < mV + mE) : mapNode u ∈ S_UW.image mapNode :=
      Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨huS, hlt⟩, rfl⟩
    have hmem_idx {v : ℕ} (hv : v ∈ vs) (huv : u.val = vs.idxOf v) : v ∈ S_UW.image mapNode := by
      have hi : vs.idxOf v < mV := List.idxOf_lt_length_of_mem hv
      have hmap : mapNode u = v := by
        simpa only [mapNode, huv, hi, ↓reduceIte] using List.getD_idxOf hv 0
      exact hmap ▸ hmem_UW (by omega)
    by_cases hW : u.val = mV + j
    · left
      have hmap : mapNode u = es[j].1 := by
        have hge : ¬ mV + j < mV := by omega
        simp only [mapNode, hW, hge, ↓reduceIte, Nat.add_sub_cancel_left]
        exact congrArg Prod.fst (List.getD_eq_getElem es (0, 0) hj)
      exact hmap ▸ hmem_UW (by dsimp only [mV, mE, vs, es] at *; omega)
    · by_cases hA : u.val = vs.idxOf es[j].1
      · exact Or.inl (hmem_idx (properEdge_fst_mem hj) hA)
      · exact Or.inr (hmem_idx (properEdge_snd_mem hj) (hu hW hA))

private theorem sharpThresholdMain_mem_no {d : ℕ} {ε : ℝ} {x : VertexCoverInstance}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) (hde : 2 ≤ ((d + 1 : ℕ) : ℝ) * ε)
    (hk_le : x.k ≤ x.graph.distinctVertices.length)
    (hmE_pos : 0 < (VertexCover.properEdges x.graph).length) (hnot : x ∉ VertexCover) :
    sharpThresholdMain d x ∈ (GapSharpThresholdInfluence ε).no := by
  set mV := x.graph.distinctVertices.length
  set mE := (VertexCover.properEdges x.graph).length
  set L := mV + mE + 4
  set N := (sharpThresholdMain d x).network
  have hgt1 : 1 < N.numVertices :=
    lt_of_lt_of_le (by decide) ((sixteen_le_pow (L := L) (by omega) hd).trans (Nat.le_add_left _ _))
  have hgap := gap_ineq_of_pow (L := L) (d := d) (n := N.numVertices) (ε := ε)
    (by omega) hd hε0 hε1 hde hgt1 (by change mV + mE + L ^ d ≤ L + L ^ d; omega)
  rw [mem_no_GapSharpThresholdInfluence]
  refine ⟨sharpThresholdMain_isValid hmE_pos, hgt1, ?_, hgap.2⟩
  rw [SharpThresholdNetwork.optInfluence_le_iff]
  intro S hScard
  rw [N.influence_eq_card_detFinal]
  obtain ⟨j₀, hj₀⟩ := exists_uncovered_edge_of_not_mem_VertexCover hk_le hnot hScard
  let W : Finset (Fin N.numVertices) := Finset.univ.filter fun i => mV ≤ i.val ∧ i.val < mV + mE
  let w₀ : Fin N.numVertices := ⟨mV + j₀.val, Nat.lt_add_right _ (Nat.add_lt_add_left j₀.isLt mV)⟩
  let B : Finset (Fin N.numVertices) := W.erase w₀ ∪ S
  have hW_card : W.card = mE := sharpThresholdMain_W_card d x
  have hfinal_sub : N.detFinal S ⊆ B :=
    N.detFinal_subset_of_closed Finset.subset_union_right fun v hvB => by
      by_cases hvU : v.val < mV
      · have hempty : B ∩ N.toDigraph.inNeighbors v = ∅ :=
          Finset.eq_empty_iff_forall_notMem.2 fun u hu => by
            rcases (sharpThresholdMain_adj_iff u v).1
              (Digraph.mem_inNeighbors.1 (Finset.mem_inter.1 hu).2) with
              ⟨_, hvj, _⟩ | ⟨_, _, hvz⟩ <;> omega
        exact hempty.symm ▸ N.one_le_thresholdAt v
      · by_cases hvW : v.val < mV + mE
        · have hv_eq : v = w₀ := by_contra fun hne => hvB <| Finset.mem_union_left _
            (Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, hvW⟩⟩)
          have hempty : B ∩ N.toDigraph.inNeighbors v = ∅ :=
            Finset.eq_empty_iff_forall_notMem.2 fun u hu => by
              rcases Finset.mem_inter.1 hu with ⟨huB, huin⟩
              rcases (sharpThresholdMain_adj_iff u v).1 (Digraph.mem_inNeighbors.1 huin) with
                ⟨j, hvj, hu_eq⟩ | ⟨_, _, hvz⟩
              · obtain rfl : j = j₀ :=
                  Fin.ext (by have : v.val = mV + j₀.val := congrArg Fin.val hv_eq; omega)
                have hu_lt : u.val < mV := hu_eq.elim (· ▸ idxOf_properEdge_fst_lt j.isLt)
                  (· ▸ idxOf_properEdge_snd_lt j.isLt)
                have huS : u ∈ S := (Finset.mem_union.1 huB).elim (fun hF =>
                  absurd (Finset.mem_filter.1 (Finset.mem_of_mem_erase hF)).2.1 (by omega)) id
                exact hu_eq.elim (hj₀ u huS).2.1 (hj₀ u huS).2.2
              · omega
          exact hempty.symm ▸ N.one_le_thresholdAt v
        · have hvZ : mV + mE ≤ v.val := by omega
          rw [sharpThresholdMain_thresholdAt_Z hmE_pos v hvZ, sharpThresholdMain_inNeighbors_Z hvZ]
          refine (Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right,
            fun heq => ?_⟩).trans_eq hW_card
          have hw0_W : w₀ ∈ W := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [w₀]; omega,
            by have := j₀.isLt; dsimp [w₀]; omega⟩
          change B ∩ W = W at heq
          exact (Finset.mem_union.1 (Finset.mem_inter.1 (heq.symm ▸ hw0_W)).1).elim
            (fun h => (Finset.mem_erase.1 h).1 rfl) fun hS => (hj₀ w₀ hS).1 rfl
  have hB_card : B.card ≤ L := by
    have hScard' : S.card ≤ x.k := hScard
    have hEr : (W.erase w₀).card ≤ W.card := Finset.card_erase_le
    finset_card
  exact (Nat.cast_le.2 ((Finset.card_le_card hfinal_sub).trans hB_card)).trans hgap.1

/-- **Gap-preserving correctness of `vertexCoverToSharpThreshold`** ([Kleinberg2007],
Exercise 24.3(b), p. 632): for `0 < ε < 1` and `2 ≤ d` with `2 ≤ (d + 1) * ε`,
`vertexCoverToSharpThreshold d` maps `VertexCover` into `(GapSharpThresholdInfluence ε).yes` and
`VertexCoverᶜ` into `(GapSharpThresholdInfluence ε).no`. -/
theorem vertexCoverToSharpThreshold_maps {d : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) (hde : 2 ≤ ((d + 1 : ℕ) : ℝ) * ε) :
    Set.MapsTo (vertexCoverToSharpThreshold d) VertexCover (GapSharpThresholdInfluence ε).yes ∧
      Set.MapsTo (vertexCoverToSharpThreshold d) VertexCoverᶜ
        (GapSharpThresholdInfluence ε).no := by
  have hmain : ∀ x : VertexCoverInstance,
      (x ∈ VertexCover → vertexCoverToSharpThreshold d x ∈ (GapSharpThresholdInfluence ε).yes) ∧
      (x ∉ VertexCover → vertexCoverToSharpThreshold d x ∈ (GapSharpThresholdInfluence ε).no) := by
    intro x
    set mV := x.graph.distinctVertices.length
    set mE := (VertexCover.properEdges x.graph).length
    by_cases hlt : mV < x.k
    · have hnot : x ∉ VertexCover := fun hx => by
        have hle := (mem_VertexCover_iff_exists_card_le.1 hx).1
        rw [← Graph.length_distinctVertices x.graph] at hle
        omega
      exact ⟨fun hx => absurd hx hnot, fun _ => by
        simpa [vertexCoverToSharpThreshold, mV, mE, hlt] using noGapInstance_mem_no hd hε0 hε1 hde⟩
    · by_cases hmE0 : mE = 0
      · have hmem : x ∈ VertexCover := by
          rw [mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices x.graph]
          refine ⟨Nat.le_of_not_lt hlt, ∅, fun _ h => absurd h (Finset.notMem_empty _),
            VertexCover.covers_properEdges_iff.1 fun e he => ?_, Nat.zero_le _⟩
          simp [List.eq_nil_of_length_eq_zero hmE0] at he
        exact ⟨fun _ => by
            simpa [vertexCoverToSharpThreshold, mV, mE, hlt, hmE0] using
              yesGapInstance_mem_yes hd ε,
          fun hnot => absurd hmem hnot⟩
      · by_cases hk0 : x.k = 0
        · have hnot : x ∉ VertexCover := fun hx => by
            obtain ⟨S, _, hcov, hcard⟩ := mem_VertexCover_iff.1 hx
            obtain ⟨e, he⟩ :=
              List.exists_mem_of_ne_nil (VertexCover.properEdges x.graph) fun h =>
                hmE0 (by simp [mE, h])
            have hSempty : S = ∅ := Finset.card_eq_zero.1 (hcard.trans hk0)
            rcases (VertexCover.covers_properEdges_iff.2 hcov) e he with h1 | h2
            · exact absurd (hSempty ▸ h1) (Finset.notMem_empty _)
            · exact absurd (hSempty ▸ h2) (Finset.notMem_empty _)
          exact ⟨fun hx => absurd hx hnot, fun _ => by
            simpa [vertexCoverToSharpThreshold, mV, mE, hlt, hmE0, hk0] using
              noGapInstance_mem_no hd hε0 hε1 hde⟩
        · rw [show vertexCoverToSharpThreshold d x = sharpThresholdMain d x by
            simp [vertexCoverToSharpThreshold, mV, mE, hlt, hmE0, hk0]]
          exact ⟨sharpThresholdMain_mem_yes hd (Nat.pos_of_ne_zero hmE0),
            sharpThresholdMain_mem_no hd hε0 hε1 hde (Nat.le_of_not_lt hlt)
              (Nat.pos_of_ne_zero hmE0)⟩
  exact ⟨fun x hx => (hmain x).1 hx, fun x hx => (hmain x).2 hx⟩

@[local fun_prop]
private theorem computableInPolyTime_sharpThresholdMain (d : ℕ) :
    ComputableInPolyTime (sharpThresholdMain d)
      encVertexCoverInstance encSharpThresholdInstance := by
  have hM : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length + 4) ^ d)
      encVertexCoverInstance encUnary :=
    (unary_pow d).comp (by polytime)
  polytime [sharpThresholdMain]

/-- For every fixed exponent `d`, `vertexCoverToSharpThreshold d` is computable in polynomial
time. -/
theorem computableInPolyTime_vertexCoverToSharpThreshold (d : ℕ) :
    ComputableInPolyTime (vertexCoverToSharpThreshold d)
      encVertexCoverInstance encSharpThresholdInstance := by
  polytime [vertexCoverToSharpThreshold]

/-- Polynomial-time gap reduction from `VertexCover` to `GapSharpThresholdInfluence ε` for every
`0 < ε < 1` ([Kleinberg2007], Exercise 24.3(b), p. 632). -/
theorem polyTimeReducible_VertexCover_GapSharpThresholdInfluence {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    PromiseProblem.PolyTimeReducible encVertexCoverInstance encSharpThresholdInstance
      (PromiseProblem.ofSet VertexCover) (GapSharpThresholdInfluence ε) := by
  let d : ℕ := max 2 (Nat.ceil (2 / ε))
  have hde : 2 ≤ ((d + 1 : ℕ) : ℝ) * ε := by
    have hmul : 2 ≤ (d : ℝ) * ε :=
      (div_le_iff₀ hε0).1 ((Nat.le_ceil (2 / ε)).trans (Nat.cast_le.2 (le_max_right 2 _)))
    cast_nlinarith
  obtain ⟨hyes, hno⟩ := vertexCoverToSharpThreshold_maps (le_max_left 2 _) hε0 hε1 hde
  exact ⟨vertexCoverToSharpThreshold d, computableInPolyTime_vertexCoverToSharpThreshold d,
    hyes, hno⟩

/-- **`GapSharpThresholdInfluence ε` is `NP`-hard** for every `0 < ε < 1` ([Kleinberg2007],
Section 24.4, p. 623, and Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]). -/
theorem GapSharpThresholdInfluence_npHard {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    PromiseProblem.NPHard encSharpThresholdInstance (GapSharpThresholdInfluence ε) :=
  (PromiseProblem.npHard_ofSet_iff.2 VertexCover_npHard).trans
    (polyTimeReducible_VertexCover_GapSharpThresholdInfluence hε0 hε1)

/-- **`SharpThresholdInfluence` is `NP`-hard** (via the `ε = 1 / 2` gap reduction). -/
theorem SharpThresholdInfluence_npHard :
    NPHard encSharpThresholdInstance SharpThresholdInfluence := by
  refine (GapSharpThresholdInfluence_npHard (ε := 1 / 2) (by norm_num)
      (by norm_num)).npHard_of_subset
    (fun x hx => ?_) (Set.disjoint_left.2 fun x hx hno => ?_)
  · rcases mem_yes_GapSharpThresholdInfluence.1 hx with ⟨hval, _, hle⟩
    exact ⟨hval, hle⟩
  · rcases mem_no_GapSharpThresholdInfluence.1 hno with ⟨_, _, hopt, hlt⟩
    exact (hopt.trans_lt hlt).not_ge hx.2

/-- **`SharpThresholdInfluence` is `NP`-complete** ([Kleinberg2007], Exercise 24.3(a), p. 632). -/
theorem SharpThresholdInfluence_npComplete :
    NPComplete encSharpThresholdInstance SharpThresholdInfluence :=
  ⟨SharpThresholdInfluence_mem_NP, SharpThresholdInfluence_npHard⟩

/-! ### Algorithmic `n ^ (1 - ε)`-inapproximability corollaries (`P = NP`) -/

/-- For a nonnegative rational `r` and `0 < q`, comparing `(t : ℝ)` against
`(r : ℝ) * n ^ (p / q)` is equivalent to the exact natural inequality
`(t * r.den) ^ q ≤ r.num.natAbs ^ q * n ^ p`. -/
private theorem nat_pow_le_iff_le_rat_mul_rpow {r : ℚ} {t n p q : ℕ}
    (hr : 0 ≤ r.num) (hq : 0 < q) :
    (t * r.den) ^ q ≤ r.num.natAbs ^ q * n ^ p ↔
      (t : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have habs_eq : ((r.num.natAbs : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hr]
  have hrpow_q : (((n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q) = (n : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ _ hq_real.ne',
      Real.rpow_natCast]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← hrpow_q, ← mul_pow, pow_le_pow_iff_left₀ (by positivity) (by positivity) hq.ne',
    Rat.cast_def, ← habs_eq, div_mul_eq_mul_div, le_div_iff₀ hden_pos]

/-- **Inapproximability within `n ^ (1 - ε)` for value-approximating algorithms**
([Kleinberg2007], Section 24.4, p. 623, and Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]):
for every `ε > 0`, if a polynomial-time algorithm computes a rational estimate `V x` satisfying
`optInfluence / numVertices ^ (1 - ε) ≤ V x ≤ optInfluence` on every valid sharp-threshold
instance with `1 < numVertices`, then `P = NP`. -/
theorem P_eq_NP_of_sharpThreshold_valueApprox {ε : ℝ} (hε : 0 < ε)
    {V : SharpThresholdInstance → ℚ}
    (hV : ComputableInPolyTime V encSharpThresholdInstance encRat)
    (happrox : ∀ x : SharpThresholdInstance, x.network.IsValid → 1 < x.network.numVertices →
      x.network.optInfluence x.budget / (x.network.numVertices : ℝ) ^ (1 - ε) ≤ (V x : ℝ) ∧
        (V x : ℝ) ≤ x.network.optInfluence x.budget)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  set ε₁ : ℝ := min ε (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  set ε₂ : ℝ := ε₁ / 2 with hε₂_def
  obtain ⟨p, q, hq, hp_low, hp_high⟩ := exists_nat_div_nat_btwn (a := 1 - ε₁) (b := 1 - ε₂)
    (by rw [hε₂_def]; linarith) (by rw [hε₂_def]; linarith)
  let dec : SharpThresholdInstance → Bool := fun x =>
    decide (0 ≤ (V x).num) &&
      decide ((x.target * (V x).den) ^ q ≤ (V x).num.natAbs ^ q * x.network.numVertices ^ p)
  have hdec : ComputableInPolyTime dec encSharpThresholdInstance encBool :=
    bool_and' (by polytime) (binary_le' (binary_pow' (by polytime) (const q))
      (binary_mul' (binary_pow' (by polytime) (const q))
        (binary_pow' (unary_to_binary.comp (by polytime)) (const p))))
  have hmemP : GapSharpThresholdInfluence ε₂ ∈ PromiseP encSharpThresholdInstance := by
    refine mem_PromiseP_iff.2 ⟨dec, hdec, fun x hx => ?_, fun x hx => ?_⟩
    · rcases mem_yes_GapSharpThresholdInfluence.1 hx with ⟨hval, hn1, hopt⟩
      obtain ⟨hlb, _⟩ := happrox x hval hn1
      have hn_gt1 : (1 : ℝ) < (x.network.numVertices : ℝ) := by exact_mod_cast hn1
      have hpow_pos : (0 : ℝ) < (x.network.numVertices : ℝ) ^ (1 - ε) :=
        Real.rpow_pos_of_pos (by linarith) _
      have hV_nn : (0 : ℝ) ≤ (V x : ℝ) :=
        (div_nonneg ((Nat.cast_nonneg x.target).trans hopt) hpow_pos.le).trans hlb
      have hnum_nn : 0 ≤ (V x).num := Rat.num_nonneg.2 (Rat.cast_nonneg.1 hV_nn)
      have hbase : (x.target : ℝ) ≤
          (V x : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
        calc (x.target : ℝ) ≤ x.network.optInfluence x.budget := hopt
          _ = (x.network.optInfluence x.budget / (x.network.numVertices : ℝ) ^ (1 - ε)) *
                (x.network.numVertices : ℝ) ^ (1 - ε) := (div_mul_cancel₀ _ hpow_pos.ne').symm
          _ ≤ (V x : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
              mul_le_mul hlb (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith))
                hpow_pos.le hV_nn
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true hnum_nn,
        decide_eq_true ((nat_pow_le_iff_le_rat_mul_rpow hnum_nn hq).2 hbase)⟩
    · rcases mem_no_GapSharpThresholdInfluence.1 hx with ⟨hval, hn1, hopt, hlt_tgt⟩
      obtain ⟨_, hub⟩ := happrox x hval hn1
      have hn_gt1 : (1 : ℝ) < (x.network.numVertices : ℝ) := by exact_mod_cast hn1
      simp only [dec, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
      by_cases hnum_nn : 0 ≤ (V x).num
      · right
        have htgt_pos : (0 : ℝ) < (x.target : ℝ) :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt_tgt)
        have hpow2_pos : (0 : ℝ) < (x.network.numVertices : ℝ) ^ (1 - ε₂) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hstrict : (V x : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) <
            (x.target : ℝ) :=
          calc (V x : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ))
              ≤ ((x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε₂)) *
                  (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
                mul_le_mul_of_nonneg_right (hub.trans hopt) (Real.rpow_nonneg (by linarith) _)
            _ < ((x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε₂)) *
                  (x.network.numVertices : ℝ) ^ (1 - ε₂) :=
                mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hn_gt1 hp_high)
                  (div_pos htgt_pos hpow2_pos)
            _ = (x.target : ℝ) := div_mul_cancel₀ _ hpow2_pos.ne'
        exact not_le.1 (mt (nat_pow_le_iff_le_rat_mul_rpow hnum_nn hq).1 (not_le.2 hstrict))
      · exact Or.inl (lt_of_not_ge hnum_nn)
  exact (GapSharpThresholdInfluence_npHard (by rw [hε₂_def]; linarith)
    (by rw [hε₂_def]; linarith)).P_eq_NP_of_mem_PromiseP hmemP enc

/-- **Inapproximability within `n ^ (1 - ε)` for seed-selecting algorithms** ([Kleinberg2007],
Section 24.4, p. 623, and Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]):
for every `ε > 0`, if a polynomial-time algorithm `A` outputs a seed list whose in-bounds vertex
set `S = seedFinset numVertices (A x)` satisfies `S.card ≤ budget` and
`optInfluence / numVertices ^ (1 - ε) ≤ influence S` (under `GeneralThresholdModel.influence`,
equivalently `CascadeModel.influence`) on every valid sharp-threshold instance with
`1 < numVertices`, then `P = NP`. -/
theorem P_eq_NP_of_sharpThreshold_approx {ε : ℝ} (hε : 0 < ε)
    {A : SharpThresholdInstance → List ℕ}
    (hA : ComputableInPolyTime A encSharpThresholdInstance (encList encNat))
    (happrox : ∀ x : SharpThresholdInstance, x.network.IsValid → 1 < x.network.numVertices →
      (SharpThresholdNetwork.seedFinset x.network.numVertices (A x)).card ≤ x.budget ∧
        x.network.optInfluence x.budget / (x.network.numVertices : ℝ) ^ (1 - ε) ≤
          x.network.toGeneralThresholdModel.influence
            (SharpThresholdNetwork.seedFinset x.network.numVertices (A x)))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let f : SharpThresholdInstance → ℕ := fun x =>
    (x.network.detFinalBits (SharpThresholdNetwork.seedMask x.network.numVertices (A x))).countP id
  have hf : ComputableInPolyTime f encSharpThresholdInstance encNat :=
    unary_to_binary.comp (SharpThresholdNetwork.computableInPolyTime_detFinalCount.comp
      ((encSharpThresholdInstance_network_polyTime .id').prod hA))
  let V : SharpThresholdInstance → ℚ := fun x => (f x : ℚ)
  have hV : ComputableInPolyTime V encSharpThresholdInstance encRat := by polytime [V]
  refine P_eq_NP_of_sharpThreshold_valueApprox hε hV (fun x hval hn1 => ?_) enc
  obtain ⟨hcard, hlb⟩ := happrox x hval hn1
  have hval_eq : (V x : ℝ) =
      x.network.toGeneralThresholdModel.influence
        (SharpThresholdNetwork.seedFinset x.network.numVertices (A x)) := by
    simp only [V, f, Rat.cast_natCast, SharpThresholdNetwork.countP_detFinalBits_seedMask,
      SharpThresholdNetwork.influence_eq_card_detFinal]
  rw [hval_eq]
  exact ⟨hlb, x.network.influence_le_optInfluence hcard⟩

end Cslib.Complexity
