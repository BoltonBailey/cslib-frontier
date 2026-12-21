/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.Scheme
public import CslibFrontier.Foundations.Data.Nat.IterLog
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Divisibility-Free Meta-Operation Tree, LCA Probe Attribution, and Mixed-State Replay

This module formalizes the hierarchical meta-operation tree, lowest-common-ancestor (LCA) probe
accounting, bad-cell intersection inequality, and mixed-memory interval replay used in the dynamic
succinct dictionary cell-probe lower bounds of Li, Liang, Yu, and Zhou ([LiLiangYuZhou2023];
locators below follow `arXiv:2306.02253v3`, where printed page `p` is PDF page `p + 1`).

1. **Divisibility-free bottom-up `MetaTree` and forest-top height adaptation:**
   In [LiLiangYuZhou2023], Section 3 (p. 11 / PDF p. 12), the authors assume `m_{ℓ-1} ∣ m_ℓ` for
   simplicity and terminate at a single root with `m_h = n` covering all `n` meta-operations (and in
   Section 6, p. 25 / PDF p. 26, Footnote 6, assume all parameters are integers for simplicity). Our
   local formalization adaptation `MetaTree` specifies positive even integer fanouts `fanout ℓ`
   (`λ_ℓ`) from the leaves up, setting `blockSize 0 = 1` and
   `blockSize (ℓ + 1) = blockSize ℓ * fanout (ℓ + 1)` (`m_ℓ`), so `blockSize ℓ ∣ blockSize (ℓ + 1)`
   holds definitionally and `2 ∣ blockSize ℓ` holds for every `ℓ ≥ 1`. Because exact bottom-up
   products need not equal `horizon`, `MetaTree.ofFanout` chooses `height` as the largest level with
   `blockSize height ≤ horizon / 2` (so there is no single root covering all `horizon`
   meta-operations as in `m_h = n`, and each `blockSize ℓ` for `ℓ ≤ height` also fits Lemma 5.1's
   `m < n / 2` regime up to equality). At each level `ℓ`, `nodeCount ℓ := horizon / blockSize ℓ`
   disjoint full intervals `[b * blockSize ℓ, (b + 1) * blockSize ℓ)` are packed into
   `[0, horizon)`, retaining at least half of `[0, horizon)` (`horizon ≤ 2 * (nodeCount ℓ *
   blockSize ℓ)`) whenever `blockSize ℓ ≤ horizon` (any `< blockSize ℓ` trailing meta-operations
   are simply omitted from that level's full-block sum).
2. **Iterated-log and geometric schedules (`iterLogMetaTree` and `geomMetaTree`):**
   * `iterLogMetaTree n k c` ([LiLiangYuZhou2023], Section 3, p. 11 / PDF p. 12, for Theorems 1.1
     and 1.3(1)): uses `Nat.iterLog` with even `m_1` and
     `λ_ℓ = 2 * max (2 ^ 63) (Nat.iterLog (ℓ - 1) n / (2 * Nat.iterLog ℓ n))` for `ℓ ≥ 2`,
     preserving `blockSize ℓ * Nat.iterLog ℓ n = Θ(c * n * Nat.iterLog k n)` across levels with
     `71 ≤ Nat.iterLog ℓ n` without exponential rounding loss and achieving `height ≥ k - O_c(1)`.
   * `geomMetaTree n m₁_half` ([LiLiangYuZhou2023], Section 6, pp. 25–26 / PDF pp. 26–27, for
     Theorems 1.2 and 1.3(2)): uses constant even fanout `λ = 2 ^ 64` above
     `m_1 = 2 * max 1 m₁_half` with `n < 4 * max 1 m₁_half * (2 ^ 64) ^ height`.
3. **LCA probe accounting, Eq. (5) bad-cell bound, and memory qualification:**
   Over any step-indexed `D_det : IndexedScheme Op Result cells w` where meta-operation `t` runs
   `stride` elementary steps starting at `initLen + stride * t`:
   * `nodeCost` (`cost_u`, [LiLiangYuZhou2023], Section 3, p. 11 / PDF p. 12) assigns `s - 1`
     units to internal node `(ℓ + 1, b)` for each cell probed in `s` distinct child segments,
     telescoping across all levels to `≤ D_det.seqProbes ops` (`sum_nodeCost_le_seqProbes`).
   * `badCells` (`S_bad`, [LiLiangYuZhou2023], Section 4.2, p. 14 / PDF p. 15) collects cells
     probed in at least two distinct child segments, satisfying Eq. (5)
     ([LiLiangYuZhou2023], Section 4.3, Claim 4.1, p. 17 / PDF p. 18:
     `∑ i, (segProbedCells ... i ∩ badCells ...).card ≤ 2 * nodeCost ...`), post-memory
     qualification soundness (`mem_badCells_of_seg_postMem_ne_node_postMem`, Section 4.2, pp. 14–15
     / PDF pp. 15–16 and Section 4.3, Claim 4.2, p. 17 / PDF p. 18), and its local symmetric
     pre-memory counterpart (`mem_badCells_of_seg_preMem_ne_node_preMem`).
   * `mixMem` wraps `IndexedScheme.runInterval_eq_of_eq_on_probedCellsInterval` for mixed-state
     segment replay `C_mix` ([LiLiangYuZhou2023], Section 5.1, p. 22 / PDF p. 23 and Section 8,
     p. 29 / PDF p. 30).

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.MetaTree`,
  `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.blockSize`,
  `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.nodeCount`,
  `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.ofFanout`: divisibility-free meta-operation
  tree.
* `Cslib.DataStructure.Dictionary.CellProbe.iterLogMetaTree`,
  `Cslib.DataStructure.Dictionary.CellProbe.geomMetaTree`: iterated-logarithm and geometric tree
  schedules.
* `Cslib.DataStructure.Dictionary.CellProbe.memAt`,
  `Cslib.DataStructure.Dictionary.CellProbe.metaProbedCells`,
  `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.nodeProbes`,
  `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.segProbedCells`,
  `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.badCells`,
  `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.nodeCost`: step-indexed execution snapshots,
  probed-cell sets, bad cells, and LCA probe cost.
* `Cslib.DataStructure.Dictionary.CellProbe.mixMem`: mixed memory `C_mix` for segment replay.

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.blockSize_dvd_of_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.even_blockSize`,
  `Cslib.DataStructure.Dictionary.CellProbe.MetaTree.horizon_le_two_mul_nodeCount_mul_blockSize`:
  divisibility, evenness, and packing bounds.
* `Cslib.DataStructure.Dictionary.CellProbe.blockSize_mul_iterLog_le_iterLogMetaTree`,
  `Cslib.DataStructure.Dictionary.CellProbe.blockSize_one_mul_iterLog_le_two_mul_iterLogMetaTree`,
  `Cslib.DataStructure.Dictionary.CellProbe.le_height_iterLogMetaTree_add`,
  `Cslib.DataStructure.Dictionary.CellProbe.lt_mul_pow_height_geomMetaTree`: ratio and height
  bounds for `iterLogMetaTree` and `geomMetaTree`.
* `MetaTree.sum_nodeCost_le_seqProbes`, `MetaTree.sum_nodeProbes_le_seqProbes`,
  `MetaTree.sum_card_segProbedCells_inter_badCells_le_two_mul_nodeCost`,
  `MetaTree.mem_badCells_of_seg_preMem_ne_node_preMem`, and
  `MetaTree.mem_badCells_of_seg_postMem_ne_node_postMem`:
  global probe conservation, Eq. (5) bad-cell intersection bound, and pre- and post-memory
  qualification.
* `Cslib.DataStructure.Dictionary.CellProbe.runInterval_mixMem_eq_of_probedCellsInterval_subset`,
  `Cslib.DataStructure.Dictionary.CellProbe.mixMem_eq_postMem_of_notMem_inter`:
  mixed-memory replay equivalence and non-intersection cell recovery.

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 3, 4.2, 4.3, 5.1, 6, and 8 (`arXiv:2306.02253v3`).
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe

/-! ### Divisibility-free bottom-up meta-operation tree -/

/-- Divisibility-free bottom-up meta-operation tree over `horizon` meta-operations
([LiLiangYuZhou2023], Section 3, p. 11 / PDF p. 12 and Section 6, p. 25 / PDF p. 26). -/
structure MetaTree where
  /-- Total number of meta-operations `[0, horizon)`. -/
  horizon : ℕ
  /-- Active internal tree height (levels `1, …, height`). -/
  height : ℕ
  /-- Child fanout `λ_ℓ` at level `ℓ` (`ℓ ≥ 1`; `fanout 0` is unused). -/
  fanout : ℕ → ℕ
  /-- Every internal level `ℓ ≥ 1` has positive fanout. -/
  fanout_pos : ∀ ℓ, 1 ≤ ℓ → 0 < fanout ℓ
  /-- Every internal level `ℓ ≥ 1` has even fanout (`2 ∣ fanout ℓ`). -/
  even_fanout : ∀ ℓ, 1 ≤ ℓ → 2 ∣ fanout ℓ

/-- Bottom-up block size `m_ℓ` from `fanout`: `m_0 = 1` and `m_{ℓ+1} = m_ℓ * fanout (ℓ+1)`. -/
private def rawBlockSize (fanout : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | ℓ + 1 => rawBlockSize fanout ℓ * fanout (ℓ + 1)

namespace MetaTree

/-- Number of consecutive meta-operations `m_ℓ` represented by each level-`ℓ` node. -/
def blockSize (T : MetaTree) (ℓ : ℕ) : ℕ :=
  rawBlockSize T.fanout ℓ

/-- Number of disjoint full level-`ℓ` nodes `q_ℓ = horizon / blockSize ℓ` packed into
`[0, horizon)`. -/
@[expose] def nodeCount (T : MetaTree) (ℓ : ℕ) : ℕ :=
  T.horizon / T.blockSize ℓ

/-- Starting meta-operation index `b * blockSize ℓ` of node `(ℓ, b)`. -/
@[expose] def nodeStart (T : MetaTree) (ℓ b : ℕ) : ℕ :=
  b * T.blockSize ℓ

/-- Exclusive ending meta-operation index `(b + 1) * blockSize ℓ` of node `(ℓ, b)`. -/
@[expose] def nodeStop (T : MetaTree) (ℓ b : ℕ) : ℕ :=
  (b + 1) * T.blockSize ℓ

@[simp]
theorem blockSize_zero (T : MetaTree) : T.blockSize 0 = 1 := by rfl

@[simp]
theorem blockSize_succ (T : MetaTree) (ℓ : ℕ) :
    T.blockSize (ℓ + 1) = T.blockSize ℓ * T.fanout (ℓ + 1) := by rfl

theorem two_le_fanout (T : MetaTree) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 2 ≤ T.fanout ℓ := by
  have := T.fanout_pos ℓ hℓ
  obtain ⟨k, hk⟩ := T.even_fanout ℓ hℓ
  omega

theorem blockSize_pos (T : MetaTree) (ℓ : ℕ) : 0 < T.blockSize ℓ := by
  induction ℓ with
  | zero => exact Nat.zero_lt_one
  | succ ℓ ih => exact Nat.mul_pos ih (T.fanout_pos (ℓ + 1) (Nat.le_add_left 1 ℓ))

theorem blockSize_dvd_succ (T : MetaTree) (ℓ : ℕ) : T.blockSize ℓ ∣ T.blockSize (ℓ + 1) :=
  ⟨T.fanout (ℓ + 1), by rfl⟩

theorem blockSize_dvd_of_le (T : MetaTree) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    T.blockSize ℓ₁ ∣ T.blockSize ℓ₂ :=
  Nat.le_induction dvd_rfl (fun _ _ ih => ih.trans (T.blockSize_dvd_succ _)) ℓ₂ h

theorem even_blockSize (T : MetaTree) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 2 ∣ T.blockSize ℓ := by
  cases ℓ with
  | zero => omega
  | succ k => exact dvd_mul_of_dvd_right (T.even_fanout (k + 1) (Nat.le_add_left 1 k)) _

theorem two_pow_le_blockSize (T : MetaTree) (ℓ : ℕ) : 2 ^ ℓ ≤ T.blockSize ℓ := by
  induction ℓ with
  | zero => exact Nat.le_refl 1
  | succ ℓ ih =>
    rw [Nat.pow_succ, blockSize_succ]
    exact Nat.mul_le_mul ih (T.two_le_fanout (Nat.le_add_left 1 ℓ))

theorem blockSize_strictMono (T : MetaTree) : StrictMono T.blockSize :=
  strictMono_nat_of_lt_succ fun ℓ =>
    Nat.mul_one (T.blockSize ℓ) ▸
      Nat.mul_lt_mul_of_pos_left (T.two_le_fanout (Nat.le_add_left 1 ℓ)) (T.blockSize_pos ℓ)

@[simp]
theorem nodeCount_zero (T : MetaTree) : T.nodeCount 0 = T.horizon :=
  Nat.div_one T.horizon

theorem nodeCount_mul_fanout_le (T : MetaTree) (ℓ : ℕ) :
    T.nodeCount (ℓ + 1) * T.fanout (ℓ + 1) ≤ T.nodeCount ℓ := by
  simp only [nodeCount, blockSize_succ]
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.div_mul_le_self (T.horizon / T.blockSize ℓ) (T.fanout (ℓ + 1))

theorem child_lt_nodeCount (T : MetaTree) {ℓ b : ℕ} (hb : b < T.nodeCount (ℓ + 1))
    (i : Fin (T.fanout (ℓ + 1))) :
    b * T.fanout (ℓ + 1) + i.val < T.nodeCount ℓ :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) <|
    (Nat.succ_mul b _ ▸ Nat.mul_le_mul_right _ hb).trans (T.nodeCount_mul_fanout_le ℓ)

theorem nodeStop_le_horizon (T : MetaTree) {ℓ b : ℕ} (hb : b < T.nodeCount ℓ) :
    T.nodeStop ℓ b ≤ T.horizon :=
  (Nat.mul_le_mul_right (T.blockSize ℓ) hb).trans (Nat.div_mul_le_self _ _)

theorem nodeStart_child (T : MetaTree) (ℓ b i : ℕ) :
    T.nodeStart ℓ (b * T.fanout (ℓ + 1) + i) = T.nodeStart (ℓ + 1) b + i * T.blockSize ℓ := by
  rw [nodeStart, nodeStart, blockSize_succ, Nat.add_mul, Nat.mul_comm (T.blockSize ℓ),
    Nat.mul_assoc]

theorem nodeStop_child (T : MetaTree) (ℓ b i : ℕ) :
    T.nodeStop ℓ (b * T.fanout (ℓ + 1) + i) = T.nodeStart (ℓ + 1) b + (i + 1) * T.blockSize ℓ := by
  rw [nodeStop, nodeStart, blockSize_succ, Nat.add_assoc, Nat.add_mul,
    Nat.mul_comm (T.blockSize ℓ), Nat.mul_assoc]

theorem nodeStop_succ (T : MetaTree) (ℓ b : ℕ) :
    T.nodeStop (ℓ + 1) b = T.nodeStart (ℓ + 1) b + T.fanout (ℓ + 1) * T.blockSize ℓ := by
  rw [nodeStop, nodeStart, blockSize_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm (T.blockSize ℓ)]

/-- Divisibility-free packing lower bound: whenever `blockSize ℓ ≤ horizon`, full level-`ℓ` nodes
cover at least half of `[0, horizon)` (`horizon ≤ 2 * (nodeCount ℓ * blockSize ℓ)`). -/
theorem horizon_le_two_mul_nodeCount_mul_blockSize (T : MetaTree) {ℓ : ℕ}
    (h : T.blockSize ℓ ≤ T.horizon) :
    T.horizon ≤ 2 * (T.nodeCount ℓ * T.blockSize ℓ) := by
  have hpos := T.blockSize_pos ℓ
  have hmul_ge : T.blockSize ℓ ≤ T.nodeCount ℓ * T.blockSize ℓ :=
    Nat.le_mul_of_pos_left _ ((Nat.le_div_iff_mul_le hpos).mpr (Nat.one_mul _ ▸ h))
  have hrem := Nat.mod_lt T.horizon hpos
  have hmod :=
    Nat.mul_comm (T.blockSize ℓ) (T.nodeCount ℓ) ▸ Nat.div_add_mod T.horizon (T.blockSize ℓ)
  omega

theorem horizon_div_two_mul_blockSize_le_nodeCount (T : MetaTree) {ℓ : ℕ}
    (h : T.blockSize ℓ ≤ T.horizon) :
    T.horizon / (2 * T.blockSize ℓ) ≤ T.nodeCount ℓ :=
  Nat.div_le_of_le_mul (by
    rw [Nat.mul_assoc, Nat.mul_comm (T.blockSize ℓ)]
    exact T.horizon_le_two_mul_nodeCount_mul_blockSize h)

end MetaTree

/-! ### Canonical `ofFanout` constructor, `geomMetaTree`, and `iterLogMetaTree` -/

/-- Recursive step counter finding the largest offset `d ≤ fuel` above `ℓ` with
`rawBlockSize fanout (ℓ + d) ≤ bound`. -/
private def countLevels (bound : ℕ) (fanout : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, ℓ =>
      if rawBlockSize fanout (ℓ + 1) ≤ bound then
        1 + countLevels bound fanout fuel (ℓ + 1)
      else
        0

private theorem rawBlockSize_countLevels_le {bound : ℕ} {fanout : ℕ → ℕ} :
    ∀ (fuel ℓ : ℕ), rawBlockSize fanout ℓ ≤ bound →
      rawBlockSize fanout (ℓ + countLevels bound fanout fuel ℓ) ≤ bound
  | 0, _, hle => by simpa [countLevels] using hle
  | fuel + 1, ℓ, hle => by
    simp only [countLevels]
    split_ifs with hnext
    · simpa only [← Nat.add_assoc] using rawBlockSize_countLevels_le fuel (ℓ + 1) hnext
    · simpa using hle

private theorem lt_rawBlockSize_countLevels_succ {bound : ℕ} {fanout : ℕ → ℕ} :
    ∀ (fuel ℓ : ℕ), bound < rawBlockSize fanout (ℓ + fuel + 1) →
      bound < rawBlockSize fanout (ℓ + countLevels bound fanout fuel ℓ + 1)
  | 0, ℓ, hgt => by simpa [countLevels] using hgt
  | fuel + 1, ℓ, hgt => by
    simp only [countLevels]
    split_ifs with hnext
    · simpa only [Nat.add_assoc, Nat.add_left_comm] using
        lt_rawBlockSize_countLevels_succ fuel (ℓ + 1) (by rwa [Nat.add_right_comm ℓ 1 fuel])
    · simpa using Nat.lt_of_not_ge hnext

namespace MetaTree

/-- Build a `MetaTree` over `horizon` meta-operations from any positive even `fanout`, choosing
`height` as the largest level `h` with `blockSize h ≤ horizon / 2` (or `0` when `horizon < 2`).
Unlike the paper's single-root convention `m_h = n`, stopping at `horizon / 2` avoids assuming that
bottom-up integer products divide `horizon` while ensuring at least two full blocks at level
`height` when `2 ≤ horizon`. -/
def ofFanout (horizon : ℕ) (fanout : ℕ → ℕ)
    (hpos : ∀ ℓ, 1 ≤ ℓ → 0 < fanout ℓ)
    (heven : ∀ ℓ, 1 ≤ ℓ → 2 ∣ fanout ℓ) : MetaTree where
  horizon := horizon
  height := countLevels (horizon / 2) fanout horizon 0
  fanout := fanout
  fanout_pos := hpos
  even_fanout := heven

@[simp]
theorem ofFanout_horizon (horizon : ℕ) (fanout : ℕ → ℕ) (hpos) (heven) :
    (ofFanout horizon fanout hpos heven).horizon = horizon := by rfl

@[simp]
theorem ofFanout_fanout (horizon : ℕ) (fanout : ℕ → ℕ) (hpos) (heven) :
    (ofFanout horizon fanout hpos heven).fanout = fanout := by rfl

theorem lt_blockSize_height_ofFanout_succ (horizon : ℕ) (fanout : ℕ → ℕ) (hpos) (heven) :
    let T := ofFanout horizon fanout hpos heven
    horizon / 2 < T.blockSize (T.height + 1) := by
  have hlt := (Nat.lt_two_pow_self (n := horizon)).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self horizon))
  have h2pow : horizon / 2 <
      rawBlockSize fanout (0 + horizon + 1) := by
    have hpow := (ofFanout horizon fanout hpos heven).two_pow_le_blockSize (horizon + 1)
    rw [Nat.zero_add]
    exact (Nat.div_le_self horizon 2).trans_lt (hlt.trans_le hpow)
  simpa only [ofFanout, blockSize, Nat.zero_add] using
    lt_rawBlockSize_countLevels_succ horizon 0 h2pow

theorem le_height_ofFanout_iff {horizon : ℕ} (hn : 2 ≤ horizon) (fanout : ℕ → ℕ)
    (hpos) (heven) (ℓ : ℕ) :
    let T := ofFanout horizon fanout hpos heven
    ℓ ≤ T.height ↔ T.blockSize ℓ ≤ horizon / 2 := by
  set T := ofFanout horizon fanout hpos heven
  have hle_height : T.blockSize T.height ≤ horizon / 2 := by
    simpa only [T, ofFanout, blockSize, Nat.zero_add] using
      rawBlockSize_countLevels_le horizon 0 (Nat.le_div_iff_mul_le Nat.two_pos |>.mpr hn)
  exact ⟨fun hℓ => (T.blockSize_strictMono.monotone hℓ).trans hle_height, fun hle =>
    Nat.le_of_not_lt fun hlt => Nat.not_lt.mpr hle <|
      (lt_blockSize_height_ofFanout_succ horizon fanout hpos heven).trans_le
        (T.blockSize_strictMono.monotone hlt)⟩

end MetaTree

/-- Fanout schedule for `geomMetaTree`: `fanout 1 = 2 * max 1 m₁_half` and `fanout ℓ = 2 ^ 64` for
`ℓ ≥ 2`. -/
@[expose] def geomFanout (m₁_half : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => 2 * max 1 m₁_half
  | _ + 2 => 2 ^ 64

/-- Geometric meta-operation tree ([LiLiangYuZhou2023], Section 6, pp. 25–26 / PDF pp. 26–27, for
Theorems 1.2 and 1.3(2)): `blockSize 1 = 2 * max 1 m₁_half` (even) and constant even fanout
`2 ^ 64` at all levels `ℓ ≥ 2`. -/
def geomMetaTree (n m₁_half : ℕ) : MetaTree :=
  MetaTree.ofFanout n (geomFanout m₁_half)
    (fun ℓ hℓ => match ℓ with
      | 0 => absurd hℓ (Nat.not_succ_le_zero 0)
      | 1 => Nat.mul_pos Nat.two_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m₁_half))
      | _ + 2 => Nat.pow_pos Nat.two_pos)
    (fun ℓ hℓ => match ℓ with
      | 0 => absurd hℓ (Nat.not_succ_le_zero 0)
      | 1 => ⟨max 1 m₁_half, rfl⟩
      | _ + 2 => ⟨2 ^ 63, Nat.pow_succ' (m := 2) (n := 63)⟩)

@[simp]
theorem geomMetaTree_horizon (n m₁_half : ℕ) :
    (geomMetaTree n m₁_half).horizon = n := by
  rfl

@[simp]
theorem geomMetaTree_fanout (n m₁_half : ℕ) :
    (geomMetaTree n m₁_half).fanout = geomFanout m₁_half := by
  rfl

theorem le_height_geomMetaTree_iff {n : ℕ} (hn : 2 ≤ n) (m₁_half ℓ : ℕ) :
    ℓ ≤ (geomMetaTree n m₁_half).height ↔
      (geomMetaTree n m₁_half).blockSize ℓ ≤ n / 2 :=
  MetaTree.le_height_ofFanout_iff hn (geomFanout m₁_half)
    (geomMetaTree n m₁_half).fanout_pos (geomMetaTree n m₁_half).even_fanout ℓ

theorem blockSize_le_horizon_of_le_height_geomMetaTree {n m₁_half ℓ : ℕ} (hn : 2 ≤ n)
    (hℓ : ℓ ≤ (geomMetaTree n m₁_half).height) :
    (geomMetaTree n m₁_half).blockSize ℓ ≤ n :=
  ((le_height_geomMetaTree_iff hn m₁_half ℓ).mp hℓ).trans (Nat.div_le_self n 2)

theorem blockSize_geomMetaTree (n m₁_half : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (geomMetaTree n m₁_half).blockSize ℓ = (2 * max 1 m₁_half) * (2 ^ 64) ^ (ℓ - 1) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact (Nat.one_mul _).trans (Nat.mul_one _).symm
  | succ k hk ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [(geomMetaTree n m₁_half).blockSize_succ (d + 1), ih, Nat.add_sub_cancel, Nat.pow_succ,
      Nat.mul_assoc]
    rfl

/-- Multiplicative height lower bound for `geomMetaTree`:
`n < 4 * max 1 m₁_half * (2 ^ 64) ^ (geomMetaTree n m₁_half).height`. -/
theorem lt_mul_pow_height_geomMetaTree (n m₁_half : ℕ) :
    n < 4 * max 1 m₁_half * (2 ^ 64) ^ (geomMetaTree n m₁_half).height := by
  have hgt : n / 2 < (geomMetaTree n m₁_half).blockSize ((geomMetaTree n m₁_half).height + 1) :=
    MetaTree.lt_blockSize_height_ofFanout_succ n (geomFanout m₁_half)
      (geomMetaTree n m₁_half).fanout_pos (geomMetaTree n m₁_half).even_fanout
  rw [blockSize_geomMetaTree n m₁_half (Nat.le_add_left 1 _), Nat.add_sub_cancel] at hgt
  rw [show 4 = 2 * 2 from rfl, Nat.mul_assoc 2, Nat.mul_assoc 2]
  omega

/-- Logarithmic level-count lower bound for `geomMetaTree`. -/
theorem log_div_le_mul_height_geomMetaTree (n m₁_half : ℕ) :
    Nat.log 2 (n / (4 * max 1 m₁_half)) ≤ 64 * (geomMetaTree n m₁_half).height := by
  rcases Nat.eq_zero_or_pos (n / (4 * max 1 m₁_half)) with h0 | hpos
  · exact h0 ▸ Nat.zero_le _
  · have hM_pos : 0 < 4 * max 1 m₁_half :=
      Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m₁_half))
    have hdiv_lt : n / (4 * max 1 m₁_half) < 2 ^ (64 * (geomMetaTree n m₁_half).height) := by
      rw [Nat.div_lt_iff_lt_mul hM_pos, Nat.mul_comm _ (4 * max 1 m₁_half), Nat.pow_mul]
      exact lt_mul_pow_height_geomMetaTree n m₁_half
    exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow Nat.one_lt_two hpos.ne').mpr
      (hdiv_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _))))

/-- Fanout schedule for `iterLogMetaTree`:
`fanout 1 = 2 * max 1 ((c * n * iterLog k n) / (2 * iterLog 1 n))` and
`fanout ℓ = 2 * max (2 ^ 63) (iterLog (ℓ - 1) n / (2 * iterLog ℓ n))` for `ℓ ≥ 2`. -/
@[expose] def iterLogFanout (n k c : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => 2 * max 1 ((c * n * Nat.iterLog k n) / (2 * Nat.iterLog 1 n))
  | d + 2 => 2 * max (2 ^ 63) (Nat.iterLog (d + 1) n / (2 * Nat.iterLog (d + 2) n))

/-- Iterated-logarithm meta-operation tree ([LiLiangYuZhou2023], Section 3, p. 11 / PDF p. 12, for
Theorems 1.1 and 1.3(1)). -/
def iterLogMetaTree (n k c : ℕ) : MetaTree :=
  MetaTree.ofFanout n (iterLogFanout n k c)
    (fun ℓ hℓ => match ℓ with
      | 0 => absurd hℓ (Nat.not_succ_le_zero 0)
      | 1 => Nat.mul_pos Nat.two_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      | _ + 2 => Nat.mul_pos Nat.two_pos
          (Nat.lt_of_lt_of_le (Nat.pow_pos Nat.two_pos) (_root_.le_max_left _ _)))
    (fun ℓ hℓ => match ℓ with
      | 0 => absurd hℓ (Nat.not_succ_le_zero 0)
      | 1 => ⟨_, rfl⟩
      | _ + 2 => ⟨_, rfl⟩)

@[simp]
theorem iterLogMetaTree_horizon (n k c : ℕ) :
    (iterLogMetaTree n k c).horizon = n := by
  rfl

@[simp]
theorem iterLogMetaTree_fanout (n k c : ℕ) :
    (iterLogMetaTree n k c).fanout = iterLogFanout n k c := by
  rfl

theorem le_height_iterLogMetaTree_iff {n : ℕ} (hn : 2 ≤ n) (k c ℓ : ℕ) :
    ℓ ≤ (iterLogMetaTree n k c).height ↔
      (iterLogMetaTree n k c).blockSize ℓ ≤ n / 2 :=
  MetaTree.le_height_ofFanout_iff hn (iterLogFanout n k c)
    (iterLogMetaTree n k c).fanout_pos (iterLogMetaTree n k c).even_fanout ℓ

theorem blockSize_le_horizon_of_le_height_iterLogMetaTree {n k c ℓ : ℕ} (hn : 2 ≤ n)
    (hℓ : ℓ ≤ (iterLogMetaTree n k c).height) :
    (iterLogMetaTree n k c).blockSize ℓ ≤ n :=
  ((le_height_iterLogMetaTree_iff hn k c ℓ).mp hℓ).trans (Nat.div_le_self n 2)

theorem two_pow_le_fanout_iterLogMetaTree (n k c : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 ^ 64 ≤ (iterLogMetaTree n k c).fanout ℓ :=
  match ℓ, hℓ with
  | _ + 2, _ => Nat.pow_succ' (m := 2) (n := 63) ▸ Nat.mul_le_mul_left 2 (_root_.le_max_left _ _)

private theorem two_pow_sixty_four_mul_le_two_pow {x : ℕ} (hx : 71 ≤ x) :
    2 ^ 64 * x ≤ 2 ^ x :=
  Nat.le_induction
    (Nat.pow_add 2 64 7 ▸ Nat.mul_le_mul_left (2 ^ 64) (by decide : 71 ≤ 2 ^ 7))
    (fun _ _ ih => by rw [Nat.pow_succ]; omega) x hx

private theorem eight_mul_add_four_le_two_pow {y : ℕ} (hy : 35 ≤ y) :
    8 * y + 4 ≤ 2 ^ y :=
  Nat.le_induction
    ((by decide : 8 * 35 + 4 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right Nat.two_pos (by decide : 9 ≤ 35)))
    (fun _ _ ih => by rw [Nat.pow_succ]; omega) y hy

private theorem four_mul_mul_two_pow_div_two_le_two_pow {x : ℕ} (hx : 71 ≤ x) :
    4 * x * 2 ^ (x / 2) ≤ 2 ^ x := by
  have h8 := eight_mul_add_four_le_two_pow (y := x / 2) (by omega)
  have hpow := Nat.pow_le_pow_right Nat.two_pos (show x / 2 ≤ x - x / 2 by omega)
  simpa only [← Nat.pow_add, show x - x / 2 + x / 2 = x by omega] using
    Nat.mul_le_mul_right (2 ^ (x / 2)) ((show 4 * x ≤ 2 ^ (x / 2) by omega).trans hpow)

private theorem two_pow_le_prev_iterLog {n j : ℕ} (hx : 1 ≤ Nat.iterLog (j + 1) n) :
    2 ^ Nat.iterLog (j + 1) n ≤ Nat.iterLog j n :=
  Nat.pow_log_le_self 2 fun h0 => by simp [Nat.iterLog_succ, h0] at hx

/-- At any level `ℓ ≥ 2` with `71 ≤ Nat.iterLog ℓ n`, the level-`ℓ` fanout of `iterLogMetaTree`
satisfies `fanout ℓ * iterLog ℓ n ≤ iterLog (ℓ - 1) n`. -/
theorem fanout_mul_iterLog_le_iterLogMetaTree (n k c : ℕ) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hx : 71 ≤ Nat.iterLog ℓ n) :
    (iterLogMetaTree n k c).fanout ℓ * Nat.iterLog ℓ n ≤ Nat.iterLog (ℓ - 1) n := by
  match ℓ, hℓ with
  | d + 2, _ =>
    have hpow : 2 ^ 64 * Nat.iterLog (d + 2) n ≤ Nat.iterLog (d + 1) n :=
      (two_pow_sixty_four_mul_le_two_pow hx).trans
        (two_pow_le_prev_iterLog (j := d + 1) (Nat.le_trans (by decide) hx))
    have hdiv : 2 ^ 63 ≤ Nat.iterLog (d + 1) n / (2 * Nat.iterLog (d + 2) n) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos Nat.two_pos (Nat.lt_of_lt_of_le (by decide) hx))).mpr
        (by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 63) 2, ← Nat.pow_succ']; exact hpow)
    change 2 * max (2 ^ 63) (Nat.iterLog (d + 1) n / (2 * Nat.iterLog (d + 2) n)) *
        Nat.iterLog (d + 2) n ≤ Nat.iterLog (d + 1) n
    rw [max_eq_right hdiv, Nat.mul_assoc, Nat.mul_left_comm 2]
    exact Nat.div_mul_le_self _ _

/-- Upper bound on `blockSize ℓ * iterLog ℓ n` for `iterLogMetaTree`: for all `1 ≤ ℓ` with
`71 ≤ iterLog ℓ n`, `blockSize ℓ * iterLog ℓ n ≤ max (2 * iterLog 1 n) (c * n * iterLog k n)`. -/
theorem blockSize_mul_iterLog_le_iterLogMetaTree (n k c : ℕ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hx : 71 ≤ Nat.iterLog ℓ n) :
    (iterLogMetaTree n k c).blockSize ℓ * Nat.iterLog ℓ n ≤
      max (2 * Nat.iterLog 1 n) (c * n * Nat.iterLog k n) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    change 1 * iterLogFanout n k c 1 * Nat.iterLog 1 n ≤ _
    rw [Nat.one_mul, iterLogFanout]
    rcases le_total 1 ((c * n * Nat.iterLog k n) / (2 * Nat.iterLog 1 n)) with hmax | hmax
    · rw [max_eq_right hmax, Nat.mul_assoc, Nat.mul_left_comm 2]
      exact (Nat.div_mul_le_self _ _).trans (_root_.le_max_right _ _)
    · rw [max_eq_left hmax, Nat.mul_one]
      exact _root_.le_max_left _ _
  | succ m hm ih =>
    have hfan := Nat.add_sub_cancel m 1 ▸
      fanout_mul_iterLog_le_iterLogMetaTree n k c (Nat.succ_le_succ hm) hx
    rw [(iterLogMetaTree n k c).blockSize_succ m, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hfan).trans
      (ih (hx.trans (Nat.iterLog_anti_left n (Nat.le_succ m))))

/-- Lower bound on `blockSize 1 * iterLog 1 n` for `iterLogMetaTree` when `2 ≤ n`:
`c * n * iterLog k n ≤ blockSize 1 * iterLog 1 n + 2 * iterLog 1 n`. -/
theorem mul_iterLog_le_blockSize_one_add_iterLogMetaTree {n : ℕ} (hn : 2 ≤ n) (k c : ℕ) :
    c * n * Nat.iterLog k n ≤
      (iterLogMetaTree n k c).blockSize 1 * Nat.iterLog 1 n + 2 * Nat.iterLog 1 n := by
  have hpos : 0 < 2 * Nat.iterLog 1 n := Nat.mul_pos Nat.two_pos (Nat.log_pos Nat.one_lt_two hn)
  change c * n * Nat.iterLog k n ≤
      1 * iterLogFanout n k c 1 * Nat.iterLog 1 n + 2 * Nat.iterLog 1 n
  rw [Nat.one_mul, iterLogFanout]
  let q := (c * n * Nat.iterLog k n) / (2 * Nat.iterLog 1 n)
  have hrem : c * n * Nat.iterLog k n ≤ 2 * q * Nat.iterLog 1 n + 2 * Nat.iterLog 1 n := by
    have hmod := Nat.div_add_mod (c * n * Nat.iterLog k n) (2 * Nat.iterLog 1 n)
    have hlt := Nat.mod_lt (c * n * Nat.iterLog k n) hpos
    rw [Nat.mul_right_comm 2 q]
    exact hmod ▸ Nat.add_le_add_left hlt.le _
  exact hrem.trans <| Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (_root_.le_max_right 1 q))) _

private theorem pow_pred_mul_blockSize_one_le (n k c : ℕ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hx : 71 ≤ Nat.iterLog ℓ n) :
    let T := iterLogMetaTree n k c
    (2 ^ (Nat.iterLog ℓ n / 2) - 1) * (T.blockSize 1 * Nat.iterLog 1 n) ≤
      2 ^ (Nat.iterLog ℓ n / 2) * (T.blockSize ℓ * Nat.iterLog ℓ n) := by
  set T := iterLogMetaTree n k c
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
  | succ m hm ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    set x := Nat.iterLog (d + 2) n
    set y := Nat.iterLog (d + 1) n
    set P := 2 ^ (x / 2)
    set Q := 2 ^ (y / 2)
    set F := T.fanout (d + 2)
    have hpow_xy : 4 * x * P ≤ y := (four_mul_mul_two_pow_div_two_le_two_pow hx).trans
      (two_pow_le_prev_iterLog (j := d + 1) (Nat.le_trans (by decide) hx))
    have hP_ge : 2 ≤ P := Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ x / 2)
    have h8x : 8 * x ≤ y := ((Nat.mul_le_mul_left (4 * x) hP_ge).trans_eq' (by omega)).trans hpow_xy
    have h2P_le_Q : 2 * P ≤ Q :=
      Nat.pow_succ' (m := 2) (n := x / 2) ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
    have hy_le_Fx : y ≤ F * x + 2 * x := by
      have hmul : 2 * (y / (2 * x)) * x ≤ F * x :=
        Nat.mul_le_mul_right x (Nat.mul_le_mul_left 2 (_root_.le_max_right (2 ^ 63) (y / (2 * x))))
      have hmod := Nat.div_add_mod y (2 * x)
      have hlt := Nat.mod_lt y (by omega : 0 < 2 * x)
      rw [Nat.mul_right_comm 2 _ x] at hmul
      omega
    have hQP : (Q - 1) * P * (2 * x) ≤ (Q - P) * y :=
      ((Nat.mul_comm (2 * x) P ▸ Nat.mul_assoc Q P (2 * x) ▸
          Nat.mul_le_mul_right (2 * x) (Nat.mul_le_mul_right P (Nat.sub_le Q 1))).trans
        (by
          rw [show 4 * x = 2 * (2 * x) from Nat.mul_assoc 2 2 x, Nat.mul_assoc 2 (2 * x) P,
            ← Nat.mul_assoc (Q - P) 2, Nat.mul_comm (Q - P) 2]
          exact Nat.mul_le_mul_right _ (by omega))).trans (Nat.mul_le_mul_left _ hpow_xy)
    have hstep_xy : Q * (P - 1) * y ≤ (Q - 1) * P * (F * x) :=
      Nat.le_of_add_le_add_right (b := (Q - 1) * P * (2 * x)) <|
        (Nat.add_le_add_left hQP _).trans <| by
          have hQP_le : Q ≤ Q * P := Nat.le_mul_of_pos_right Q (by omega)
          have hident : Q * (P - 1) + (Q - P) = (Q - 1) * P := by
            rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_one, Nat.one_mul]
            omega
          rw [← Nat.add_mul, hident, ← Nat.mul_add]
          exact Nat.mul_le_mul_left _ hy_le_Fx
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < Q - 1)
    calc (Q - 1) * ((P - 1) * (T.blockSize 1 * Nat.iterLog 1 n))
        = (P - 1) * ((Q - 1) * (T.blockSize 1 * Nat.iterLog 1 n)) := Nat.mul_left_comm ..
      _ ≤ (P - 1) * (Q * (T.blockSize (d + 1) * y)) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = Q * (P - 1) * y * T.blockSize (d + 1) := by
          rw [Nat.mul_left_comm (P - 1) Q, Nat.mul_comm (T.blockSize (d + 1)) y, ← Nat.mul_assoc,
            ← Nat.mul_assoc]
      _ ≤ (Q - 1) * P * (F * x) * T.blockSize (d + 1) := Nat.mul_le_mul_right _ hstep_xy
      _ = (Q - 1) * (P * (T.blockSize (d + 2) * x)) := by
          rw [T.blockSize_succ (d + 1), Nat.mul_assoc (Q - 1), Nat.mul_assoc (Q - 1),
            Nat.mul_assoc P, Nat.mul_comm (F * x), ← Nat.mul_assoc (T.blockSize (d + 1))]

/-- Telescoping ratio preservation for `iterLogMetaTree`: at every level `1 ≤ ℓ` with
`71 ≤ iterLog ℓ n`, floor truncation across intermediate fanouts loses in total at most a factor
of `2` (`blockSize 1 * iterLog 1 n ≤ 2 * (blockSize ℓ * iterLog ℓ n)`). -/
theorem blockSize_one_mul_iterLog_le_two_mul_iterLogMetaTree (n k c : ℕ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hx : 71 ≤ Nat.iterLog ℓ n) :
    (iterLogMetaTree n k c).blockSize 1 * Nat.iterLog 1 n ≤
      2 * ((iterLogMetaTree n k c).blockSize ℓ * Nat.iterLog ℓ n) := by
  set T := iterLogMetaTree n k c
  set P := 2 ^ (Nat.iterLog ℓ n / 2)
  have hP_ge : 2 ≤ P := Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ Nat.iterLog ℓ n / 2)
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < P)
  calc P * (T.blockSize 1 * Nat.iterLog 1 n)
      ≤ 2 * (P - 1) * (T.blockSize 1 * Nat.iterLog 1 n) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((P - 1) * (T.blockSize 1 * Nat.iterLog 1 n)) := Nat.mul_assoc ..
    _ ≤ 2 * (P * (T.blockSize ℓ * Nat.iterLog ℓ n)) :=
        Nat.mul_le_mul_left 2 (pow_pred_mul_blockSize_one_le n k c hℓ hx)
    _ = P * (2 * (T.blockSize ℓ * Nat.iterLog ℓ n)) := Nat.mul_left_comm ..

/-- Height lower bound for `iterLogMetaTree`: whenever `2 ≤ n`, `1 ≤ iterLog k n`, and
`2 * iterLog 1 n ≤ c * n * iterLog k n`, the tree height is within an `O(log* c)` additive
constant of `k`. -/
theorem le_height_iterLogMetaTree_add {n k c : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ Nat.iterLog k n)
    (hc : 2 * Nat.iterLog 1 n ≤ c * n * Nat.iterLog k n) :
    k ≤ (iterLogMetaTree n k c).height +
      (Nat.logStar (max 71 (4 * c * (4 * c + 71))) + 2) := by
  set M := max 71 (4 * c * (4 * c + 71))
  set s := Nat.logStar M
  by_cases hsmall : k < s + 2
  · omega
  · set ℓ := k - (s + 1)
    have hM_le_tower : M ≤ Nat.twoTower (s + 1) :=
      (Nat.logStar_le_iff.mp le_rfl).trans (Nat.twoTower_lt_twoTower_succ s).le
    have htower_le_xℓ : Nat.twoTower (s + 1) ≤ Nat.iterLog ℓ n := by
      by_contra hlt
      have hle1 := Nat.iterLog_le_one_iff_lt_twoTower.mpr (lt_of_not_ge hlt)
      rw [show k = (s + 1) + ℓ by omega, Nat.iterLog_add, Nat.iterLog_succ] at hk
      have h0 : Nat.log 2 (Nat.iterLog s (Nat.iterLog ℓ n)) ≤ 0 :=
        Nat.log_one_right 2 ▸ Nat.log_mono_right hle1
      omega
    have hxℓ_71 : 71 ≤ Nat.iterLog ℓ n :=
      (_root_.le_max_left 71 _).trans (hM_le_tower.trans htower_le_xℓ)
    have h4c_le : 4 * c * Nat.iterLog k n ≤ Nat.iterLog ℓ n := by
      by_cases hy_big : 4 * c + 71 ≤ Nat.iterLog k n
      · have hp := two_pow_le_prev_iterLog (j := k - 1) (n := n)
          (by rwa [show k - 1 + 1 = k by omega])
        rw [show k - 1 + 1 = k by omega] at hp
        have hy_le_pow : Nat.iterLog k n ≤ 2 ^ (Nat.iterLog k n / 2) :=
          (by have := eight_mul_add_four_le_two_pow (y := Nat.iterLog k n / 2) (by omega); omega)
        calc 4 * c * Nat.iterLog k n
            ≤ Nat.iterLog k n * Nat.iterLog k n := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 4 * Nat.iterLog k n * 2 ^ (Nat.iterLog k n / 2) :=
              (Nat.mul_le_mul_left _ hy_le_pow).trans (Nat.mul_le_mul_right _ (by omega))
          _ ≤ 2 ^ Nat.iterLog k n := four_mul_mul_two_pow_div_two_le_two_pow (by omega)
          _ ≤ Nat.iterLog ℓ n := hp.trans (Nat.iterLog_anti_left n (by omega))
      · exact ((Nat.mul_le_mul_left _ (by omega : Nat.iterLog k n ≤ 4 * c + 71)).trans
          (_root_.le_max_right 71 _)).trans (hM_le_tower.trans htower_le_xℓ)
    have hB_mul : (iterLogMetaTree n k c).blockSize ℓ * Nat.iterLog ℓ n ≤
        (n / 2) * Nat.iterLog ℓ n :=
      (max_eq_right hc ▸ blockSize_mul_iterLog_le_iterLogMetaTree n k c
          (by omega : 1 ≤ ℓ) hxℓ_71).trans <|
        (by
          rw [Nat.mul_comm c n, Nat.mul_assoc n, Nat.mul_assoc 4, ← Nat.mul_assoc (n / 2) 4]
          exact Nat.mul_le_mul_right _ (by omega) :
          c * n * Nat.iterLog k n ≤ (n / 2) * (4 * c * Nat.iterLog k n)).trans
          (Nat.mul_le_mul_left _ h4c_le)
    have hℓ_le_h : ℓ ≤ (iterLogMetaTree n k c).height :=
      (le_height_iterLogMetaTree_iff hn k c ℓ).mpr
        (Nat.le_of_mul_le_mul_right hB_mul (by omega : 0 < Nat.iterLog ℓ n))
    omega

/-! ### Step-indexed meta-operation execution and LCA probe accounting -/

section Execution

variable {Op : Type*} {Result : Op → Type} {cells w : ℕ}

/-- Cell memory snapshot right after executing the first `stepIdx` elementary operations of `ops`
from `(0, D.init)`. -/
@[expose] def memAt (D : IndexedScheme Op Result cells w) (ops : List Op) (stepIdx : ℕ) :
    Mem cells w :=
  (D.runSeq (ops.take stepIdx)).2

/-- Elementary operation slice corresponding to meta-operation range `[t₁, t₂)` when `initLen`
initial operations precede the meta-operations and each meta-operation spans `stride` elementary
operations (`stride = 3` for `insertQueryDeleteDist`, `stride = 2` for `insertDeleteDist`). -/
@[expose] def elemSlice (initLen stride : ℕ) (ops : List Op) (t₁ t₂ : ℕ) : List Op :=
  (ops.drop (initLen + stride * t₁)).take (stride * (t₂ - t₁))

/-- Set of distinct cells probed during meta-operation range `[t₁, t₂)`. -/
@[expose] def rangeProbedCells (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) (t₁ t₂ : ℕ) : Finset (Fin cells) :=
  D.probedCellsInterval (initLen + stride * t₁) (memAt D ops (initLen + stride * t₁))
    (elemSlice initLen stride ops t₁ t₂)

/-- Number of cell probes executed during meta-operation range `[t₁, t₂)`. -/
@[expose] def rangeProbes (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) (t₁ t₂ : ℕ) : ℕ :=
  D.probesInterval (initLen + stride * t₁) (memAt D ops (initLen + stride * t₁))
    (elemSlice initLen stride ops t₁ t₂)

/-- Set of distinct cells probed during single meta-operation `t`. -/
@[expose] def metaProbedCells (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) (t : ℕ) : Finset (Fin cells) :=
  rangeProbedCells D initLen stride ops t (t + 1)

/-- Number of cell probes executed during single meta-operation `t`. -/
@[expose] def metaProbes (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) (t : ℕ) : ℕ :=
  rangeProbes D initLen stride ops t (t + 1)

@[simp]
theorem rangeProbes_self (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) (t : ℕ) :
    rangeProbes D initLen stride ops t t = 0 := by
  simp only [rangeProbes, elemSlice, Nat.sub_self, Nat.mul_zero, List.take_zero,
    IndexedScheme.probesInterval_nil]

@[simp]
theorem rangeProbedCells_self (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) (t : ℕ) :
    rangeProbedCells D initLen stride ops t t = ∅ := by
  simp only [rangeProbedCells, elemSlice, Nat.sub_self, Nat.mul_zero, List.take_zero,
    IndexedScheme.probedCellsInterval_nil]

theorem card_rangeProbedCells_le_rangeProbes (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (t₁ t₂ : ℕ) :
    (rangeProbedCells D initLen stride ops t₁ t₂).card ≤
      rangeProbes D initLen stride ops t₁ t₂ :=
  D.card_probedCellsInterval_le_probesInterval _ _ _

/-- Running `elemSlice initLen stride ops t₁ t₂` from `(initLen + stride * t₁, memAt ...)` reaches
exact post-memory `memAt D ops (initLen + stride * t₂)` whenever `t₁ ≤ t₂`. -/
theorem memAt_eq_runInterval_elemSlice (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    memAt D ops (initLen + stride * t₂) =
      (D.runInterval (initLen + stride * t₁) (memAt D ops (initLen + stride * t₁))
        (elemSlice initLen stride ops t₁ t₂)).2 := by
  let a := initLen + stride * t₁
  have hle : stride * t₁ ≤ stride * t₂ := Nat.mul_le_mul_left _ h
  by_cases halen : a ≤ ops.length
  · have hsplit : ops.take (initLen + stride * t₂) =
        ops.take a ++ elemSlice initLen stride ops t₁ t₂ := by
      rw [show initLen + stride * t₂ = a + stride * (t₂ - t₁) by
        rw [Nat.mul_sub_left_distrib]
        omega]
      exact List.take_add
    rw [memAt, IndexedScheme.runSeq, hsplit, D.runInterval_append, Nat.zero_add,
      List.length_take_of_le halen]
    rfl
  · have ha_le : ops.length ≤ a := Nat.le_of_not_ge halen
    rw [memAt, memAt, elemSlice, List.take_of_length_le (by omega),
      List.take_of_length_le ha_le, List.drop_of_length_le ha_le, List.take_nil,
      IndexedScheme.runInterval_nil]

private theorem elemSlice_append {initLen stride : ℕ} (ops : List Op) {t₁ t₂ t₃ : ℕ}
    (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) :
    elemSlice initLen stride ops t₁ t₃ =
      elemSlice initLen stride ops t₁ t₂ ++ elemSlice initLen stride ops t₂ t₃ := by
  have h1 := Nat.mul_le_mul_left stride h₁₂
  have hlen : stride * (t₃ - t₁) = stride * (t₂ - t₁) + stride * (t₃ - t₂) := by
    rw [show t₃ - t₁ = t₂ - t₁ + (t₃ - t₂) by omega, Nat.mul_add]
  have hbase : initLen + stride * t₁ + stride * (t₂ - t₁) = initLen + stride * t₂ := by
    rw [Nat.mul_sub_left_distrib]; omega
  simp only [elemSlice, hlen, List.take_add, List.drop_drop, hbase]

private theorem elemSlice_step_or_nil {initLen stride : ℕ} (ops : List Op) {t₁ t₂ : ℕ}
    (h₁₂ : t₁ ≤ t₂) (t₃ : ℕ) :
    initLen + stride * t₁ + (elemSlice initLen stride ops t₁ t₂).length = initLen + stride * t₂ ∨
      elemSlice initLen stride ops t₂ t₃ = [] := by
  by_cases hblen : initLen + stride * t₂ ≤ ops.length
  · left
    have := Nat.mul_le_mul_left stride h₁₂
    have : (elemSlice initLen stride ops t₁ t₂).length = stride * (t₂ - t₁) := by
      simp only [elemSlice, List.length_take, List.length_drop]
      rw [Nat.mul_sub_left_distrib]; omega
    rw [this, Nat.mul_sub_left_distrib]; omega
  · exact .inr (by simp [elemSlice, List.drop_of_length_le (Nat.le_of_not_ge hblen)])

/-- Additivity of `rangeProbes` across contiguous meta-operation intervals `[t₁, t₂)` and
`[t₂, t₃)`. -/
theorem rangeProbes_append (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) {t₁ t₂ t₃ : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) :
    rangeProbes D initLen stride ops t₁ t₃ =
      rangeProbes D initLen stride ops t₁ t₂ + rangeProbes D initLen stride ops t₂ t₃ := by
  simp only [rangeProbes]
  rw [elemSlice_append ops h₁₂ h₂₃, D.probesInterval_append,
    ← memAt_eq_runInterval_elemSlice D initLen stride ops h₁₂]
  congr 1
  rcases elemSlice_step_or_nil ops h₁₂ t₃ with hidx | hnil
  · rw [hidx]
  · simp [hnil]

/-- Union law for `rangeProbedCells` across contiguous meta-operation intervals `[t₁, t₂)` and
`[t₂, t₃)`. -/
theorem rangeProbedCells_append (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) {t₁ t₂ t₃ : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) :
    rangeProbedCells D initLen stride ops t₁ t₃ =
      rangeProbedCells D initLen stride ops t₁ t₂ ∪
        rangeProbedCells D initLen stride ops t₂ t₃ := by
  simp only [rangeProbedCells]
  rw [elemSlice_append ops h₁₂ h₂₃, D.probedCellsInterval_append,
    ← memAt_eq_runInterval_elemSlice D initLen stride ops h₁₂]
  congr 1
  rcases elemSlice_step_or_nil ops h₁₂ t₃ with hidx | hnil
  · rw [hidx]
  · simp [hnil]

theorem rangeProbes_le_seqProbes (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) (t₁ t₂ : ℕ) :
    rangeProbes D initLen stride ops t₁ t₂ ≤ D.seqProbes ops := by
  let a := initLen + stride * t₁
  by_cases halen : a ≤ ops.length
  · have hsplit : ops = ops.take a ++
        (elemSlice initLen stride ops t₁ t₂ ++ (ops.drop a).drop (stride * (t₂ - t₁))) := by
      simp only [elemSlice, a, List.take_append_drop]
    have hseq := D.probesInterval_append 0 D.init (ops.take a)
      (elemSlice initLen stride ops t₁ t₂ ++ (ops.drop a).drop (stride * (t₂ - t₁)))
    rw [← hsplit, Nat.zero_add, List.length_take_of_le halen, D.probesInterval_append] at hseq
    rw [IndexedScheme.seqProbes, hseq]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  · rw [rangeProbes, elemSlice, List.drop_of_length_le (Nat.le_of_not_ge halen), List.take_nil,
      IndexedScheme.probesInterval_nil]
    exact Nat.zero_le _

private theorem rangeProbes_add_mul (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (ops : List Op) (t₀ m q : ℕ) :
    rangeProbes D initLen stride ops t₀ (t₀ + q * m) =
      ∑ i ∈ Finset.range q, rangeProbes D initLen stride ops (t₀ + i * m) (t₀ + (i + 1) * m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [rangeProbes_append D initLen stride ops (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ q.le_succ) _), Finset.sum_range_succ, ih]

private theorem rangeProbedCells_add_mul (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (t₀ m q : ℕ) :
    rangeProbedCells D initLen stride ops t₀ (t₀ + q * m) =
      (Finset.range q).biUnion fun i =>
        rangeProbedCells D initLen stride ops (t₀ + i * m) (t₀ + (i + 1) * m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [rangeProbedCells_append D initLen stride ops (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ q.le_succ) _), Finset.range_add_one,
      Finset.biUnion_insert, ih, Finset.union_comm]

namespace MetaTree

/-- Distinct cells probed during the `b`-th level-`ℓ` node `[nodeStart ℓ b, nodeStop ℓ b)`. -/
@[expose] def nodeProbedCells (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) : Finset (Fin cells) :=
  rangeProbedCells D initLen stride ops (T.nodeStart ℓ b) (T.nodeStop ℓ b)

/-- Total cell probes incurred during the `b`-th level-`ℓ` node (`probe_u` in
[LiLiangYuZhou2023], Section 3, p. 11 / PDF p. 12). -/
@[expose] def nodeProbes (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) : ℕ :=
  rangeProbes D initLen stride ops (T.nodeStart ℓ b) (T.nodeStop ℓ b)

/-- Distinct cells probed during the `i`-th child segment of internal node `(ℓ + 1, b)`, i.e.,
level-`ℓ` node `b * T.fanout (ℓ + 1) + i.1` (`S_A^{[i]}` in [LiLiangYuZhou2023], Section 4.2,
p. 14 / PDF p. 15). -/
@[expose] def segProbedCells (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) (i : Fin (T.fanout (ℓ + 1))) :
    Finset (Fin cells) :=
  T.nodeProbedCells D initLen stride ops ℓ (b * T.fanout (ℓ + 1) + i.val)

/-- Cell probes incurred during the `i`-th child segment of internal node `(ℓ + 1, b)`. -/
@[expose] def segProbes (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) (i : Fin (T.fanout (ℓ + 1))) : ℕ :=
  T.nodeProbes D initLen stride ops ℓ (b * T.fanout (ℓ + 1) + i.val)

/-- Number of distinct child segments of internal node `(ℓ + 1, b)` in which cell `j` is probed. -/
@[expose] def segHitCount (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) (j : Fin cells) : ℕ :=
  (Finset.univ.filter fun i : Fin (T.fanout (ℓ + 1)) =>
    j ∈ T.segProbedCells D initLen stride ops ℓ b i).card

/-- Bad cells of internal node `(ℓ + 1, b)` (`S_bad` in [LiLiangYuZhou2023], Section 4.2, p. 14 /
PDF p. 15): cells probed in at least two distinct child segments of `(ℓ + 1, b)`. -/
@[expose] def badCells (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) : Finset (Fin cells) :=
  Finset.univ.filter fun j => 2 ≤ T.segHitCount D initLen stride ops ℓ b j

/-- LCA probe cost `cost_u` assigned to internal node `(ℓ + 1, b)` ([LiLiangYuZhou2023], Section 3,
p. 11 / PDF p. 12): a cell probed in `s` distinct child segments has `s - 1` consecutive
cross-segment re-visits whose LCA is `(ℓ + 1, b)`. -/
@[expose] def nodeCost (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) : ℕ :=
  ∑ j : Fin cells, (T.segHitCount D initLen stride ops ℓ b j - 1)

theorem mem_badCells_iff (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) (j : Fin cells) :
    j ∈ T.badCells D initLen stride ops ℓ b ↔
      2 ≤ T.segHitCount D initLen stride ops ℓ b j := by
  simp [badCells]

/-- A cell belongs to `badCells` if and only if it is probed in two distinct child segments of
`(ℓ + 1, b)`. -/
theorem mem_badCells_iff_exists_ne (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) (j : Fin cells) :
    j ∈ T.badCells D initLen stride ops ℓ b ↔
      ∃ i₁ i₂ : Fin (T.fanout (ℓ + 1)), i₁ ≠ i₂ ∧
        j ∈ T.segProbedCells D initLen stride ops ℓ b i₁ ∧
        j ∈ T.segProbedCells D initLen stride ops ℓ b i₂ := by
  rw [T.mem_badCells_iff, segHitCount]
  refine Finset.one_lt_card_iff.trans ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i₁, i₂, h₁, h₂, hne⟩ => ⟨i₁, i₂, hne, h₁, h₂⟩,
    fun ⟨i₁, i₂, hne, h₁, h₂⟩ => ⟨i₁, i₂, h₁, h₂, hne⟩⟩

theorem mem_badCells_of_mem_segProbedCells_ne (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op)
    (ℓ b : ℕ) {i₁ i₂ : Fin (T.fanout (ℓ + 1))} (hne : i₁ ≠ i₂) {j : Fin cells}
    (hj₁ : j ∈ T.segProbedCells D initLen stride ops ℓ b i₁)
    (hj₂ : j ∈ T.segProbedCells D initLen stride ops ℓ b i₂) :
    j ∈ T.badCells D initLen stride ops ℓ b :=
  (T.mem_badCells_iff_exists_ne D initLen stride ops ℓ b j).mpr ⟨i₁, i₂, hne, hj₁, hj₂⟩

/-- Level-wise probe bound: the sum of `nodeProbes` across all packed nodes at any single level `ℓ`
never exceeds `D.seqProbes ops`. -/
theorem sum_nodeProbes_le_seqProbes (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ : ℕ) :
    ∑ b ∈ Finset.range (T.nodeCount ℓ), T.nodeProbes D initLen stride ops ℓ b ≤
      D.seqProbes ops := by
  have heq := rangeProbes_add_mul D initLen stride ops 0 (T.blockSize ℓ) (T.nodeCount ℓ)
  simp only [Nat.zero_add] at heq
  change ∑ b ∈ Finset.range (T.nodeCount ℓ),
      rangeProbes D initLen stride ops (b * T.blockSize ℓ) ((b + 1) * T.blockSize ℓ) ≤
    D.seqProbes ops
  rw [← heq]
  exact rangeProbes_le_seqProbes D initLen stride ops 0 _

/-- Probes at internal node `(ℓ + 1, b)` decompose into the sum over its `T.fanout (ℓ + 1)` child
segments. -/
theorem nodeProbes_succ_eq_sum_segProbes (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) :
    T.nodeProbes D initLen stride ops (ℓ + 1) b =
      ∑ i : Fin (T.fanout (ℓ + 1)), T.segProbes D initLen stride ops ℓ b i := by
  simp only [nodeProbes, segProbes, nodeStart_child, nodeStop_child]
  rw [T.nodeStop_succ, rangeProbes_add_mul, ← Fin.sum_univ_eq_sum_range]

/-- Probed cells at internal node `(ℓ + 1, b)` equal the union over its `T.fanout (ℓ + 1)` child
segments. -/
theorem nodeProbedCells_succ_eq_biUnion_segProbedCells (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) :
    T.nodeProbedCells D initLen stride ops (ℓ + 1) b =
      Finset.univ.biUnion fun i : Fin (T.fanout (ℓ + 1)) =>
        T.segProbedCells D initLen stride ops ℓ b i := by
  simp only [nodeProbedCells]
  rw [T.nodeStop_succ, rangeProbedCells_add_mul]
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and, segProbedCells,
    nodeProbedCells, nodeStart_child, nodeStop_child]
  exact ⟨fun ⟨i, hi, hj⟩ => ⟨⟨i, hi⟩, hj⟩, fun ⟨i, hj⟩ => ⟨i, i.isLt, hj⟩⟩

theorem sum_card_segProbedCells_le_nodeProbes (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) :
    ∑ i : Fin (T.fanout (ℓ + 1)), (T.segProbedCells D initLen stride ops ℓ b i).card ≤
      T.nodeProbes D initLen stride ops (ℓ + 1) b := by
  rw [T.nodeProbes_succ_eq_sum_segProbes]
  exact Finset.sum_le_sum fun i _ => card_rangeProbedCells_le_rangeProbes D initLen stride ops _ _

theorem card_badCells_le_nodeCost (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) :
    (T.badCells D initLen stride ops ℓ b).card ≤
      T.nodeCost D initLen stride ops ℓ b := by
  rw [Finset.card_eq_sum_ones, nodeCost]
  refine (Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have := (T.mem_badCells_iff D initLen stride ops ℓ b j).mp hj
  omega

private theorem sum_card_segProbedCells_inter_eq_sum_segHitCount (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ)
    (S : Finset (Fin cells)) :
    ∑ i : Fin (T.fanout (ℓ + 1)),
        (T.segProbedCells D initLen stride ops ℓ b i ∩ S).card =
      ∑ j ∈ S, T.segHitCount D initLen stride ops ℓ b j := by
  simp only [segHitCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]

/-- **Bad-cell intersection bound** ([LiLiangYuZhou2023], Section 4.3, Claim 4.1, Eq. (5), p. 17 /
PDF p. 18): across all `λ_{ℓ+1}` child segments of internal node `(ℓ + 1, b)`, the sum of
`|S_A^{[i]} ∩ S_bad|` is at most `2 * nodeCost`, since every cell probed in `s ≥ 2` segments
contributes `s` to the left-hand side and `s - 1 ≥ s / 2` to `nodeCost`. -/
theorem sum_card_segProbedCells_inter_badCells_le_two_mul_nodeCost (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) :
    ∑ i : Fin (T.fanout (ℓ + 1)),
      (T.segProbedCells D initLen stride ops ℓ b i ∩
        T.badCells D initLen stride ops ℓ b).card ≤
      2 * T.nodeCost D initLen stride ops ℓ b := by
  rw [T.sum_card_segProbedCells_inter_eq_sum_segHitCount, nodeCost, Nat.two_mul,
    ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have h2 := (T.mem_badCells_iff D initLen stride ops ℓ b j).mp hj
  omega

/-- Exact per-node telescoping identity: `nodeCost` plus the number of distinct cells probed in
`(ℓ + 1, b)` equals the sum of distinct cells probed across its `T.fanout (ℓ + 1)` children. -/
theorem nodeCost_add_card_nodeProbedCells (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op) (ℓ b : ℕ) :
    T.nodeCost D initLen stride ops ℓ b +
      (T.nodeProbedCells D initLen stride ops (ℓ + 1) b).card =
      ∑ i : Fin (T.fanout (ℓ + 1)), (T.segProbedCells D initLen stride ops ℓ b i).card := by
  have hfilt : T.nodeProbedCells D initLen stride ops (ℓ + 1) b =
      Finset.univ.filter fun j => 0 < T.segHitCount D initLen stride ops ℓ b j := by
    ext j
    simp [T.nodeProbedCells_succ_eq_biUnion_segProbedCells, segHitCount, Finset.card_pos,
      Finset.filter_nonempty_iff]
  have hsum_children : ∑ i : Fin (T.fanout (ℓ + 1)),
        (T.segProbedCells D initLen stride ops ℓ b i).card =
      ∑ j : Fin cells, T.segHitCount D initLen stride ops ℓ b j := by
    simpa only [Finset.inter_univ] using
      T.sum_card_segProbedCells_inter_eq_sum_segHitCount D initLen stride ops ℓ b Finset.univ
  rw [nodeCost, hfilt, Finset.card_filter, hsum_children, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> omega

private theorem sum_nodeCost_level_add_le (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op) (ℓ : ℕ) :
    (∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)), T.nodeCost D initLen stride ops ℓ b) +
      (∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)),
        (T.nodeProbedCells D initLen stride ops (ℓ + 1) b).card) ≤
      ∑ c ∈ Finset.range (T.nodeCount ℓ),
        (T.nodeProbedCells D initLen stride ops ℓ c).card := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun b _ =>
    (T.nodeCost_add_card_nodeProbedCells D initLen stride ops ℓ b).trans
      (Fin.sum_univ_eq_sum_range (fun i =>
        (T.nodeProbedCells D initLen stride ops ℓ (b * T.fanout (ℓ + 1) + i)).card) _)]
  have hflat : ∀ m : ℕ,
      ∑ b ∈ Finset.range m, ∑ i ∈ Finset.range (T.fanout (ℓ + 1)),
        (T.nodeProbedCells D initLen stride ops ℓ (b * T.fanout (ℓ + 1) + i)).card =
      ∑ c ∈ Finset.range (m * T.fanout (ℓ + 1)),
        (T.nodeProbedCells D initLen stride ops ℓ c).card := fun m => by
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul]
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
  rw [hflat]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (T.nodeCount_mul_fanout_le ℓ))

/-- **Global LCA probe conservation** ([LiLiangYuZhou2023], Section 3, p. 11 / PDF p. 12):
summing `nodeCost` across all packed internal nodes in the first `H` internal levels never exceeds
`D.seqProbes ops` (instantiating `H = T.height` covers the entire `MetaTree`). -/
theorem sum_nodeCost_le_seqProbes_of_height (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op) (H : ℕ) :
    ∑ ℓ ∈ Finset.range H, ∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)),
      T.nodeCost D initLen stride ops ℓ b ≤ D.seqProbes ops := by
  have htel : ∀ m : ℕ,
      (∑ ℓ ∈ Finset.range m, ∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)),
        T.nodeCost D initLen stride ops ℓ b) +
      (∑ b ∈ Finset.range (T.nodeCount m),
        (T.nodeProbedCells D initLen stride ops m b).card) ≤
      ∑ c ∈ Finset.range (T.nodeCount 0),
        (T.nodeProbedCells D initLen stride ops 0 c).card := by
    intro m; induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (Nat.add_le_add_left (T.sum_nodeCost_level_add_le D initLen stride ops m) _).trans ih
  have h0 : ∑ c ∈ Finset.range (T.nodeCount 0),
      (T.nodeProbedCells D initLen stride ops 0 c).card ≤ D.seqProbes ops :=
    (Finset.sum_le_sum fun _ _ =>
      card_rangeProbedCells_le_rangeProbes D initLen stride ops _ _).trans
      (T.sum_nodeProbes_le_seqProbes D initLen stride ops 0)
  exact (Nat.le_add_right _ _).trans ((htel H).trans h0)

/-- **Global LCA probe conservation** across all active internal levels `1, …, T.height` of `T`. -/
theorem sum_nodeCost_le_seqProbes (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op) :
    ∑ ℓ ∈ Finset.range T.height, ∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)),
      T.nodeCost D initLen stride ops ℓ b ≤ D.seqProbes ops :=
  T.sum_nodeCost_le_seqProbes_of_height D initLen stride ops T.height

private theorem mem_badCells_of_seg_memAt_ne (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op)
    (ℓ b : ℕ) (i : Fin (T.fanout (ℓ + 1))) {j : Fin cells} (i₀ q : ℕ)
    (hj : j ∈ T.segProbedCells D initLen stride ops ℓ b i)
    (hne : memAt D ops (initLen + stride * (T.nodeStart (ℓ + 1) b + i₀ * T.blockSize ℓ)) j ≠
      memAt D ops
        (initLen + stride * (T.nodeStart (ℓ + 1) b + (i₀ + q) * T.blockSize ℓ)) j)
    (hrange : ∀ r < q, i₀ + r < T.fanout (ℓ + 1) ∧ i₀ + r ≠ i.val) :
    j ∈ T.badCells D initLen stride ops ℓ b := by
  let t₁ := T.nodeStart (ℓ + 1) b + i₀ * T.blockSize ℓ
  let t₂ := T.nodeStart (ℓ + 1) b + (i₀ + q) * T.blockSize ℓ
  have hadd : t₂ = t₁ + q * T.blockSize ℓ :=
    (congrArg (T.nodeStart (ℓ + 1) b + ·) (Nat.add_mul i₀ q _)).trans (Nat.add_assoc ..).symm
  have hj_range : j ∈ rangeProbedCells D initLen stride ops t₁ t₂ := by
    by_contra hnot
    have heq := D.nextMem_runInterval_eq_of_notMem_probedCellsInterval
      (initLen + stride * t₁) (memAt D ops (initLen + stride * t₁))
      (elemSlice initLen stride ops t₁ t₂) hnot
    rw [← memAt_eq_runInterval_elemSlice D initLen stride ops (hadd ▸ Nat.le_add_right t₁ _)] at heq
    exact hne heq.symm
  rw [hadd, rangeProbedCells_add_mul] at hj_range
  rcases Finset.mem_biUnion.mp hj_range with ⟨r, hr, hj_r⟩
  obtain ⟨hlt, hne_val⟩ := hrange r (Finset.mem_range.mp hr)
  let i' : Fin (T.fanout (ℓ + 1)) := ⟨i₀ + r, hlt⟩
  have hj_i' : j ∈ T.segProbedCells D initLen stride ops ℓ b i' := by
    rwa [show t₁ + r * T.blockSize ℓ = T.nodeStart ℓ (b * T.fanout (ℓ + 1) + i'.val) from
        (Nat.add_assoc ..).trans ((congrArg (T.nodeStart (ℓ + 1) b + ·) (Nat.add_mul ..).symm).trans
          (T.nodeStart_child ℓ b i'.val).symm),
      show t₁ + (r + 1) * T.blockSize ℓ = T.nodeStop ℓ (b * T.fanout (ℓ + 1) + i'.val) from
        (Nat.add_assoc ..).trans ((congrArg (T.nodeStart (ℓ + 1) b + ·)
          ((Nat.add_mul ..).symm.trans (Nat.add_assoc i₀ r 1 ▸ rfl))).trans
          (T.nodeStop_child ℓ b i'.val).symm)] at hj_r
  exact T.mem_badCells_of_mem_segProbedCells_ne D initLen stride ops ℓ b
    (fun h => hne_val (congrArg Fin.val h)) hj_i' hj

/-- **Pre-memory qualification soundness** (local symmetric counterpart to post-memory qualification
in [LiLiangYuZhou2023], Section 4.2, pp. 14–15 / PDF pp. 15–16 and Section 4.3, Claim 4.2, p. 17 /
PDF p. 18, which argues the post-memory direction): if cell `j` is probed during child segment `i`
of internal node `(ℓ + 1, b)` and segment `i`'s pre-memory disagrees with the node's start-of-block
memory at `j`, then `j` must also have been probed in an earlier child segment `i' < i`, so
`j ∈ T.badCells D initLen stride ops ℓ b`. -/
theorem mem_badCells_of_seg_preMem_ne_node_preMem (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op)
    (ℓ b : ℕ) (i : Fin (T.fanout (ℓ + 1))) {j : Fin cells}
    (hj : j ∈ T.segProbedCells D initLen stride ops ℓ b i)
    (hne : memAt D ops (initLen + stride * T.nodeStart ℓ (b * T.fanout (ℓ + 1) + i.val)) j ≠
      memAt D ops (initLen + stride * T.nodeStart (ℓ + 1) b) j) :
    j ∈ T.badCells D initLen stride ops ℓ b :=
  T.mem_badCells_of_seg_memAt_ne D initLen stride ops ℓ b i 0 i.val hj
    (by simpa [T.nodeStart_child] using hne.symm)
    fun r hr => ⟨by simpa using hr.trans i.isLt, by omega⟩

/-- Corollary of `mem_badCells_of_seg_preMem_ne_node_preMem` (local symmetric counterpart to
post-memory qualification): on child segment `i`, the number of probed cells whose pre-segment
value differs from the start-of-node memory is at most `|S_A^{[i]} ∩ S_bad|`. -/
theorem card_filter_seg_preMem_ne_node_preMem_le (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op)
    (ℓ b : ℕ) (i : Fin (T.fanout (ℓ + 1))) :
    ((T.segProbedCells D initLen stride ops ℓ b i).filter fun j =>
        memAt D ops (initLen + stride * T.nodeStart ℓ (b * T.fanout (ℓ + 1) + i.val)) j ≠
          memAt D ops (initLen + stride * T.nodeStart (ℓ + 1) b) j).card ≤
      (T.segProbedCells D initLen stride ops ℓ b i ∩
        T.badCells D initLen stride ops ℓ b).card :=
  Finset.card_le_card fun _ hj =>
    let ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hj
    Finset.mem_inter.mpr
      ⟨hj₁, T.mem_badCells_of_seg_preMem_ne_node_preMem D initLen stride ops ℓ b i hj₁ hj₂⟩

/-- **Post-memory qualification soundness** ([LiLiangYuZhou2023], Section 4.2, pp. 14–15 /
PDF pp. 15–16 and Section 4.3, Claim 4.2, p. 17 / PDF p. 18): if cell `j` is probed during child
segment `i` of internal node `(ℓ + 1, b)` and segment `i`'s post-memory disagrees with the node's
end-of-block memory at `j`, then `j` must also be probed in a later child segment `i' > i`, so
`j ∈ T.badCells D initLen stride ops ℓ b`. -/
theorem mem_badCells_of_seg_postMem_ne_node_postMem (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op)
    (ℓ b : ℕ) (i : Fin (T.fanout (ℓ + 1))) {j : Fin cells}
    (hj : j ∈ T.segProbedCells D initLen stride ops ℓ b i)
    (hne : memAt D ops (initLen + stride * T.nodeStop ℓ (b * T.fanout (ℓ + 1) + i.val)) j ≠
      memAt D ops (initLen + stride * T.nodeStop (ℓ + 1) b) j) :
    j ∈ T.badCells D initLen stride ops ℓ b := by
  refine T.mem_badCells_of_seg_memAt_ne D initLen stride ops ℓ b i (i.val + 1)
    (T.fanout (ℓ + 1) - (i.val + 1)) hj ?_ fun r hr => ⟨by omega, by omega⟩
  rw [show i.val + 1 + (T.fanout (ℓ + 1) - (i.val + 1)) = T.fanout (ℓ + 1) by
    have := i.isLt; omega]
  rwa [← T.nodeStop_child ℓ b i.val, ← T.nodeStop_succ]

/-- Corollary of `mem_badCells_of_seg_postMem_ne_node_postMem`: on child segment `i`, the number of
probed cells whose post-segment value differs from the end-of-node memory is at most
`|S_A^{[i]} ∩ S_bad|`. -/
theorem card_filter_seg_postMem_ne_node_postMem_le (T : MetaTree)
    (D : IndexedScheme Op Result cells w) (initLen stride : ℕ) (ops : List Op)
    (ℓ b : ℕ) (i : Fin (T.fanout (ℓ + 1))) :
    ((T.segProbedCells D initLen stride ops ℓ b i).filter fun j =>
        memAt D ops (initLen + stride * T.nodeStop ℓ (b * T.fanout (ℓ + 1) + i.val)) j ≠
          memAt D ops (initLen + stride * T.nodeStop (ℓ + 1) b) j).card ≤
      (T.segProbedCells D initLen stride ops ℓ b i ∩
        T.badCells D initLen stride ops ℓ b).card :=
  Finset.card_le_card fun _ hj =>
    let ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hj
    Finset.mem_inter.mpr
      ⟨hj₁, T.mem_badCells_of_seg_postMem_ne_node_postMem D initLen stride ops ℓ b i hj₁ hj₂⟩

end MetaTree

/-! ### Mixed memory `mixMem` and segment replay -/

/-- Artificial mixed memory state `C_mix` ([LiLiangYuZhou2023], Section 5.1, p. 22 / PDF p. 23 and
Section 8, p. 29 / PDF p. 30): takes pre-segment memory `m_bef` on `mask` (`S_B ⊆ mask`) and
post-segment memory `m_after` outside `mask`. -/
@[expose] def mixMem (m_bef m_after : Mem cells w) (mask : Finset (Fin cells)) : Mem cells w :=
  fun j => if j ∈ mask then m_bef j else m_after j

@[simp]
theorem mixMem_of_mem {m_bef m_after : Mem cells w} {mask : Finset (Fin cells)} {j : Fin cells}
    (hj : j ∈ mask) :
    mixMem m_bef m_after mask j = m_bef j :=
  ite_eq_left hj

@[simp]
theorem mixMem_of_notMem {m_bef m_after : Mem cells w} {mask : Finset (Fin cells)} {j : Fin cells}
    (hj : j ∉ mask) :
    mixMem m_bef m_after mask j = m_after j :=
  ite_eq_right hj

/-- **Mixed-memory interval replay:** whenever `D.probedCellsInterval t₀ m_bef ops_B ⊆ mask`,
simulating `ops_B` from `(t₀, mixMem m_bef m_after mask)` produces the exact same transcript,
probe count, probed-cell set `S_B`, and post-memory values on `S_B` as simulating `ops_B` from
`(t₀, m_bef)`. -/
theorem runInterval_mixMem_eq_of_probedCellsInterval_subset (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m_bef m_after : Mem cells w) (mask : Finset (Fin cells)) (ops_B : List Op)
    (hsub : D.probedCellsInterval t₀ m_bef ops_B ⊆ mask) :
    (D.runInterval t₀ (mixMem m_bef m_after mask) ops_B).1 =
        (D.runInterval t₀ m_bef ops_B).1 ∧
      D.probesInterval t₀ (mixMem m_bef m_after mask) ops_B =
        D.probesInterval t₀ m_bef ops_B ∧
      D.probedCellsInterval t₀ (mixMem m_bef m_after mask) ops_B =
        D.probedCellsInterval t₀ m_bef ops_B ∧
      (∀ j ∈ D.probedCellsInterval t₀ m_bef ops_B,
        (D.runInterval t₀ (mixMem m_bef m_after mask) ops_B).2 j =
          (D.runInterval t₀ m_bef ops_B).2 j) :=
  D.runInterval_eq_of_eq_on_probedCellsInterval t₀ ops_B fun _ hj => mixMem_of_mem (hsub hj)

/-- **Non-intersection cell recovery from `mixMem`** ([LiLiangYuZhou2023], Section 5.1, p. 23 /
PDF p. 24 and Section 8, p. 29 / PDF p. 30): if `m_A = (D.runInterval t₀ m_bef ops_A).2` with
probed-cell set `S_A := D.probedCellsInterval t₀ m_bef ops_A`, and `mask` avoids `S_A \ S_B`
(`mask ∩ S_A ⊆ S_B`), then `mixMem m_bef m_A mask` already equals `m_A` at every cell outside
`S_A ∩ S_B`. -/
theorem mixMem_eq_postMem_of_notMem_inter (D : IndexedScheme Op Result cells w)
    (t₀ : ℕ) (m_bef : Mem cells w) (ops_A : List Op)
    (mask S_B : Finset (Fin cells))
    (hsep : mask ∩ D.probedCellsInterval t₀ m_bef ops_A ⊆ S_B)
    {j : Fin cells}
    (hj : j ∉ D.probedCellsInterval t₀ m_bef ops_A ∩ S_B) :
    mixMem m_bef (D.runInterval t₀ m_bef ops_A).2 mask j =
      (D.runInterval t₀ m_bef ops_A).2 j := by
  by_cases hmask : j ∈ mask
  · rw [mixMem_of_mem hmask]
    have hnotA : j ∉ D.probedCellsInterval t₀ m_bef ops_A := by
      intro hjA
      exact hj (Finset.mem_inter.mpr ⟨hjA, hsep (Finset.mem_inter.mpr ⟨hmask, hjA⟩)⟩)
    exact (D.nextMem_runInterval_eq_of_notMem_probedCellsInterval t₀ m_bef ops_A hnotA).symm
  · exact mixMem_of_notMem hmask

end Execution

end Cslib.DataStructure.Dictionary.CellProbe

end
