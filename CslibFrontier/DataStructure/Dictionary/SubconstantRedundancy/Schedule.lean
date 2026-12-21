/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.FeistelPerm
public import CslibFrontier.DataStructure.Dictionary.Minimap
public import CslibFrontier.Foundations.Data.Nat.IterLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import CslibFrontier.Foundations.Data.Nat.Power
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Tactic.WramOmega

/-!
# Multi-Level Tree Parameter Schedule and Subconstant-Redundancy Bit Budget

This module formalizes the integer-exact multi-level hashing parameter schedule and pure bit-budget
conservation bound for the large-parameter-regime dynamic succinct dictionary of Tianxiao Li,
Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per
Key* ([LiLiangYuZhou2024, Section 5, Sections 5.1–5.2 and 5.4–5.6];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 25–36 / printed pp. 24–35).

## Source statements, notation mapping, and formalization adaptations

In [LiLiangYuZhou2024] (`arXiv:2310.20536v1`):
* **Regime and sentinel padding (Section 5 opening, PDF pp. 25–26 / printed pp. 24–25; Section 1,
  Theorem 1.1, PDF p. 2 / printed p. 1)**:
  For capacity `n` (`N` in the paper), polynomial universe `n ^ (1 + α_min) ≤ U ≤ n ^ (1 + α_max)`
  (encoded integer-exactly via `n ^ (q_min + p_min) ≤ U ^ q_min` and
  `U ^ q_max ≤ n ^ (q_max + p_max)`), value bound `1 ≤ V`, and redundancy
  `n / (log₂ n) ^ 0.1 ≤ R ≤ n` (`n ^ 10 ≤ R ^ 10 * Nat.log 2 n` and `R ≤ n`), the internal tree
  operates over `U_base = U + n` (adjoining `n` sentinel keys so active key count stays in
  `{n - 1, n}`) rounded up to a multiple `paddedUniv` of `B_0 * 2 ^ I_1` (Section 5.1, PDF p. 27 /
  printed p. 26).
* **Clamping `R` (`effRedundancy`, Section 5 opening, PDF p. 26 / printed p. 25, formalization
  adaptation)**:
  The paper caps `R` at `N / 2 ^ (log* N)` since update time `O(log* N + log(N / R))` already
  reaches `O(log* N)` there. Here `effRedundancy n R := min R (max 1 (n / max 256 (2 ^ logStar n)))`
  clamps `R` so `redundancyRatio n R = n / effRedundancy n R` satisfies both `256 ≤ r` and
  `2 ^ logStar n ≤ r` across **all** `R ≤ n` (including `R = n`) without inflating `thresholdN`,
  while preserving `effRedundancy n R ≤ R` and `log₂ r = O(logStar n + log(n / R))`.
* **Tree depth, branching factors, and ID-quotient schedule (Section 5 `Tree Parameters` &
  Section 5.1, PDF p. 27 / printed p. 26)**:
  - `treeDepth U r` (`k ≥ 2` in the paper) is the least `ℓ ≥ 2` with `Nat.iterLog ℓ U ≤ 4 * r`
    (adapting the paper's `iterLog k U ≤ r < iterLog (k - 1) U` by a factor of `4` so the bottom
    branching factor `B_{k - 1}` is always at least `2 ^ 17` rather than `1` when
    `iterLog (k - 1) U` lies just above `r`, while keeping `I_{k - 1} = O(r)` and leaf
    waiting-list bits `O(n / r ^ 2)`).
  - Power-of-two node counts `numNodes ℓ = 2 ^ cumBranchBits ℓ` (`B_ℓ = 2 ^ branchBits ℓ`) place
    `nFloor ℓ = n / numNodes ℓ ∈ [targetSize ℓ, 2 * targetSize ℓ)` where
    `targetSize ℓ = (Nat.iterLog ℓ U) ^ 9` (`1 ≤ ℓ < k`) and `targetSize k = r ^ 9`.
  - Window radius `delta ℓ = ⌊(nFloor ℓ) ^ (2 / 3)⌋` (`Nat.nthRoot 3 ((nFloor ℓ) ^ 2)`), thresholds
    `nLow ℓ = nFloor ℓ - delta ℓ` and `nHigh ℓ = nFloor ℓ + delta ℓ` (`n - 1` and `n` at `ℓ = 0`),
    ID bit-widths `idBits ℓ = 4 * Nat.clog 2 (2 * nFloor ℓ)`, and quotient ranges `quotUniv ℓ`
    satisfy the exact conservation identity `numNodes ℓ * 2 ^ idBits ℓ * quotUniv ℓ = paddedUniv`
    at every level `1 ≤ ℓ ≤ k` (`TreeSchedule.numNodes_mul_idUniv_mul_quotUniv`).
* **Shared root value pool capacity (Section 5.2 adaptation for arbitrary value bound `V`)**:
  Section 5.2 (PDF pp. 28–29 / printed pp. 27–28) analyzes key-only root tables where `O(Δ_1)`
  unused root slots per root cost `O((N / n_1) * Δ_1 * log U) = O(N / log ^ 2 N)` bits. For general
  values in `Fin V` (with no upper bound on `log₂ V`), storing `⌈log₂ V⌉` bits inside every unused
  root slot would waste `Θ((n / log ^ 3 n) * log₂ V)` bits. Instead, the bit-budget layout in
  `BitBudget.lean` allocates a shared root value pool of exact capacity
  `rootValPoolCap = n - numNodes 2 * nLow 2`, so total value slots across leaves, inner storage
  tables, and the shared root value pool equal `n` (`TreeSchedule.total_value_slots_eq_cap`).
  Note that `totalTreeBits` in `BitBudget.lean` computes the arithmetic bit budget of the intended
  Section 5 layout and is not tied to an operational state by an explicit bit-packing encoding
  (pure node storage and tree operations follow in Stage 2, #5349). Total bit usage in `Params.lean`
  is bounded by `infoBits U V n + O(R)` unconditionally for **all** `1 ≤ V`.

## Scope and explicit out-of-scope gaps

This module covers the integer-exact parameter schedule and value-slot conservation identities for
the Section 5 large-parameter polynomial-`U` milestone (`n / log₂ ^ 0.1 n ≤ R ≤ n`,
`n ^ (1 + α_min) ≤ U ≤ n ^ (1 + α_max)`). Bit-budget accounting (`BitBudget.lean`, `Params.lean`)
and regime-switched node seeds (`NodeSeeds.lean`, `SeedBounds.lean`) build on this module in
Stage 1; pure node storage structures, deterministic tree operations, and expected rehashing bounds
(Stages 2–3, #5349), Word-RAM `Memory.Prog` compilation, Section 4 small-parameter adapter
trees (`R < n / log₂ ^ 0.1 n`), strong history independence, dynamic resizing in `|S|`, and
super-polynomial key universes (`U > n ^ (1 + α_max)`) are out of scope here.

## Main definitions

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.infoBits`: exact information-theoretic
  benchmark `⌈log₂(C(U, n) * V ^ n)⌉`.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.effRedundancy`, `redundancyRatio`,
  `treeDepth`, `targetSize`, `cumBranchBits`, `branchBits`, `branchFactor`, `numNodes`, `nFloor`,
  `delta`, `nLow`, `nHigh`, `idBits`, `quotUnivOne`: integer-exact tree parameter schedule helpers.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule`,
  `TreeSchedule.ConcentrationReady`: reusable abstract tree parameter bundle and concentration
  hypotheses.

## Main results

* `minRedundancyRatio_le_redundancyRatio`, `two_pow_logStar_le_redundancyRatio`,
  `iterLog_treeDepth_le`, `lt_iterLog_of_lt_treeDepth`: clamped redundancy and tree-depth bounds.
* `TreeSchedule.numNodes_mul_idUniv_mul_quotUniv`: exact `paddedUniv` factorization across all tree
  levels.
* `TreeSchedule.two_pow_branchBits_mul_routerRightUniv_zero`: root router domain factorization
  `2 ^ P.branchBits 0 * P.routerRightUniv 0 = P.paddedUniv`.
* `TreeSchedule.leaf_add_inner_slots_eq`, `TreeSchedule.total_value_slots_eq_cap`: telescoping
  value-slot conservation across leaves, inner storage tables, and the shared root value pool.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. Pătrașcu, *Succincter*][Patrascu2008]
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation, and High
  Independence*][Thorup2013]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure.Dictionary
open Finset

/-! ## Section 1: Information benchmark, clamped redundancy, and integer schedule -/

/-- Exact integer ceiling `⌈log₂(C(U, n) * V ^ n)⌉` of the information-theoretic dictionary bit
lower bound (`Minimap.infoBits U n V`), avoiding per-key ceiling loss when `V` is not a power of
two. -/
abbrev infoBits (U V n : ℕ) : ℕ :=
  Minimap.infoBits U n V

/-- Minimum clamped redundancy ratio `r₀ = 256` (`2 ^ 8`), chosen so leaf target sizes `r ^ 9`
dominate `(150 * m) ^ 3` in the child-router moment concentration inequality across all `R ≤ n`. -/
@[expose]
def minRedundancyRatio : ℕ :=
  256

/-- Clamped internal redundancy `R_eff = min R (max 1 (n / max 256 (2 ^ log* n)))`, ensuring
`R_eff ≤ R` unconditionally, and `256 ≤ n / R_eff` and `2 ^ log* n ≤ n / R_eff` across all
`1 ≤ R` whenever `max 256 (2 ^ log* n) ≤ n` ([LiLiangYuZhou2024, Section 5], PDF p. 26 /
printed p. 25). -/
@[expose]
def effRedundancy (n R : ℕ) : ℕ :=
  min R (max 1 (n / max minRedundancyRatio (2 ^ Nat.logStar n)))

/-- Internal per-key inverse-redundancy scale `r = n / max (effRedundancy n R) 1`. -/
@[expose]
def redundancyRatio (n R : ℕ) : ℕ :=
  n / max (effRedundancy n R) 1

/-- Bounded fuel helper scanning levels `ℓ = cur, cur + 1, …` for the first `ℓ` with
`Nat.iterLog ℓ U ≤ 4 * r`. -/
def treeDepthAux (U r cur : ℕ) : ℕ → ℕ
  | 0 => cur
  | fuel + 1 =>
    if Nat.iterLog cur U ≤ 4 * r then cur
    else treeDepthAux U r (cur + 1) fuel

/-- Tree depth `k ≥ 2`: the least `ℓ ≥ 2` (within `Nat.floorLogStar U + 2`) such that
`Nat.iterLog ℓ U ≤ 4 * r`. -/
@[wram_arith]
def treeDepth (U r : ℕ) : ℕ :=
  treeDepthAux U r 2 (Nat.floorLogStar U)

/-- Target expected node size lower bound at level `ℓ`: `n` at `ℓ = 0`, `(Nat.iterLog ℓ U) ^ 9` at
internal levels `1 ≤ ℓ < k`, and `r ^ 9` at leaf level `ℓ ≥ k`. -/
@[expose]
def targetSize (n U r k ℓ : ℕ) : ℕ :=
  if ℓ = 0 then n
  else if ℓ < k then (Nat.iterLog ℓ U) ^ 9
  else r ^ 9

/-- Cumulative base-2 branching exponent `S_ℓ` (`numNodes ℓ = 2 ^ S_ℓ`): `0` at `ℓ = 0` and
`⌊log₂(n / targetSize n U r k ℓ)⌋` for `1 ≤ ℓ`. -/
@[expose]
def cumBranchBits (n U r k ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 0
  else Nat.log 2 (n / max (targetSize n U r k ℓ) 1)

/-- Per-level branching bit-width `s_ℓ = S_{ℓ + 1} - S_ℓ` (`B_ℓ = 2 ^ s_ℓ`). -/
@[expose]
def branchBits (n U r k ℓ : ℕ) : ℕ :=
  cumBranchBits n U r k (ℓ + 1) - cumBranchBits n U r k ℓ

/-- Power-of-two branching factor `B_ℓ = 2 ^ branchBits ℓ`. -/
@[expose]
def branchFactor (n U r k ℓ : ℕ) : ℕ :=
  2 ^ branchBits n U r k ℓ

/-- Total number of level-`ℓ` nodes `N_ℓ = 2 ^ cumBranchBits ℓ` across the forest. -/
@[expose]
def numNodes (n U r k ℓ : ℕ) : ℕ :=
  2 ^ cumBranchBits n U r k ℓ

/-- Integer floor `⌊n / N_ℓ⌋` of the expected key load per level-`ℓ` node. -/
@[expose]
def nFloor (n U r k ℓ : ℕ) : ℕ :=
  n / numNodes n U r k ℓ

/-- Allowed load-deviation radius `Δ_ℓ = ⌊(nFloor ℓ) ^ (2 / 3)⌋` at level `ℓ`. -/
@[expose]
def delta (n U r k ℓ : ℕ) : ℕ :=
  Nat.nthRoot 3 ((nFloor n U r k ℓ) ^ 2)

/-- Lower key-load threshold `n_low_ℓ`: `n - 1` at `ℓ = 0`, and `nFloor ℓ - delta ℓ` for `ℓ ≥ 1`. -/
@[expose]
def nLow (n U r k ℓ : ℕ) : ℕ :=
  if ℓ = 0 then n - 1 else nFloor n U r k ℓ - delta n U r k ℓ

/-- Upper key-load threshold `n_high_ℓ`: `n` at `ℓ = 0`, and `nFloor ℓ + delta ℓ` for `ℓ ≥ 1`. -/
@[expose]
def nHigh (n U r k ℓ : ℕ) : ℕ :=
  if ℓ = 0 then n else nFloor n U r k ℓ + delta n U r k ℓ

/-- Key-ID bit width `I_ℓ = 4 * ⌈log₂(2 * nFloor ℓ)⌉` at level `1 ≤ ℓ ≤ k` (`≥ 4 log₂ n_ℓ + 4`). -/
@[expose, wram_arith]
def idBits (n U r k ℓ : ℕ) : ℕ :=
  4 * Nat.clog 2 (2 * max (nFloor n U r k ℓ) 1)

/-- Level-1 quotient range `Q_1 = ⌈(U + n) / (B_0 * 2 ^ I_1)⌉` covering `U` real keys plus `n`
sentinel keys. -/
@[expose]
def quotUnivOne (n U r k : ℕ) : ℕ :=
  let step := branchFactor n U r k 0 * 2 ^ idBits n U r k 1
  (U + n + step - 1) / step

/-! ## Section 2: Basic properties of `effRedundancy`, `redundancyRatio`, and `treeDepth` -/

theorem effRedundancy_le (n R : ℕ) : effRedundancy n R ≤ R :=
  min_le_left _ _

theorem effRedundancy_pos {R : ℕ} (hR : 1 ≤ R) (n : ℕ) : 1 ≤ effRedundancy n R :=
  le_min hR (le_max_left 1 _)

/-- A positive `a ≤ n` below the clamp `max minRedundancyRatio (2 ^ log* n)` lower-bounds the
redundancy ratio. -/
private theorem le_redundancyRatio {n R a : ℕ} (ha : 0 < a)
    (haM : a ≤ max minRedundancyRatio (2 ^ Nat.logStar n)) (hn : a ≤ n) :
    a ≤ redundancyRatio n R := by
  rw [redundancyRatio, Nat.le_div_iff_mul_le (by omega), mul_comm, ← Nat.le_div_iff_mul_le ha]
  grind [effRedundancy, Nat.div_le_div_left (a := n) haM ha,
    (Nat.le_div_iff_mul_le ha).mpr (by omega : 1 * a ≤ n)]

theorem minRedundancyRatio_le_redundancyRatio {n R : ℕ} (hn : minRedundancyRatio ≤ n) :
    minRedundancyRatio ≤ redundancyRatio n R :=
  le_redundancyRatio (by decide) (le_max_left _ _) hn

theorem two_pow_logStar_le_redundancyRatio {n R : ℕ} (hn : 2 ^ Nat.logStar n ≤ n) :
    2 ^ Nat.logStar n ≤ redundancyRatio n R :=
  le_redundancyRatio (Nat.two_pow_pos _) (le_max_right _ _) hn

private theorem le_treeDepthAux (U r cur fuel : ℕ) : cur ≤ treeDepthAux U r cur fuel := by
  fun_induction treeDepthAux U r cur fuel <;> omega

private theorem treeDepthAux_le (U r cur fuel : ℕ) :
    treeDepthAux U r cur fuel ≤ cur + fuel := by
  fun_induction treeDepthAux U r cur fuel <;> omega

private theorem iterLog_treeDepthAux_le {U r cur fuel : ℕ}
    (hend : Nat.iterLog (cur + fuel) U ≤ max (4 * r) 1) :
    Nat.iterLog (treeDepthAux U r cur fuel) U ≤ max (4 * r) 1 := by
  fun_induction treeDepthAux U r cur fuel <;> grind

private theorem lt_iterLog_of_lt_treeDepthAux {U r cur fuel ℓ : ℕ}
    (hlo : cur ≤ ℓ) (hlt : ℓ < treeDepthAux U r cur fuel) :
    4 * r < Nat.iterLog ℓ U := by
  fun_induction treeDepthAux U r cur fuel <;> grind

theorem two_le_treeDepth (U r : ℕ) : 2 ≤ treeDepth U r :=
  le_treeDepthAux U r 2 _

theorem treeDepth_le (U r : ℕ) : treeDepth U r ≤ Nat.floorLogStar U + 2 :=
  (treeDepthAux_le U r 2 _).trans_eq (Nat.add_comm 2 _)

theorem iterLog_treeDepth_le {U r : ℕ} (hr : 1 ≤ r) :
    Nat.iterLog (treeDepth U r) U ≤ 4 * r := by
  have h := (Nat.iterLog_anti_left U (Nat.le_add_left _ 2)).trans
    (Nat.iterLog_floorLogStar_le_one U)
  exact max_eq_left (by omega : 1 ≤ 4 * r) ▸ iterLog_treeDepthAux_le (h.trans (le_max_right _ _))

theorem lt_iterLog_of_lt_treeDepth {U r ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < treeDepth U r) :
    4 * r < Nat.iterLog ℓ U :=
  lt_iterLog_of_lt_treeDepthAux h2 hlt

/-! ## Section 3: Abstract `TreeSchedule` bundle and exact level conservation laws -/

/-- Abstract structural parameter bundle for a Section 5 multi-level dictionary tree.
Both small concrete test schedules and `canonicalSchedule` (under `ValidRegime`) instantiate
`TreeSchedule`, decoupling pure node and tree operations from asymptotic threshold constants. -/
structure TreeSchedule where
  /-- External key universe size `U`. -/
  univ : ℕ
  /-- Value bound `V` (`1 ≤ V`). -/
  valBound : ℕ
  /-- Dictionary capacity `n` (`2 ≤ n`; internal tree holds `n - 1` or `n` active keys). -/
  cap : ℕ
  /-- Tree depth `k ≥ 2` (`0` = top router, `1` = roots, `2 .. k - 1` = inner, `k` = leaves). -/
  depth : ℕ
  /-- Per-level branching bit-widths `s_ℓ` (`0 ≤ ℓ < depth`, `B_ℓ = 2 ^ s_ℓ`). -/
  branchBits : ℕ → ℕ
  /-- Integer floor `nFloor ℓ` of expected load at level `0 ≤ ℓ ≤ depth` (`nFloor 0 = cap`). -/
  nFloor : ℕ → ℕ
  /-- Load-deviation radius `Δ_ℓ` (`1 ≤ ℓ ≤ depth`). -/
  delta : ℕ → ℕ
  /-- Key-ID bit-width `I_ℓ` (`1 ≤ ℓ ≤ depth`). -/
  idBits : ℕ → ℕ
  /-- Level-1 quotient universe `Q_1 ≥ 1`. -/
  quotOne : ℕ
  /-- Inverse space exponent `ε_inv` for `DoubleTabulation` child routers. -/
  epsInv : ℕ
  /-- Gap exponent `α_inv` for `DoubleTabulation` child routers. -/
  alphaInv : ℕ
  val_pos : 1 ≤ valBound
  two_le_cap : 2 ≤ cap
  two_le_depth : 2 ≤ depth
  quotOne_pos : 1 ≤ quotOne
  nFloor_zero : nFloor 0 = cap
  nFloor_pos : ∀ ℓ ≤ depth, 1 ≤ nFloor ℓ
  branchBits_pos : ∀ ℓ < depth, 1 ≤ branchBits ℓ
  delta_lt_nFloor : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ depth → delta ℓ < nFloor ℓ
  nFloor_step_le : ∀ ℓ < depth, 2 ^ branchBits ℓ * nFloor (ℓ + 1) ≤ nFloor ℓ
  inner_cap_le : ∀ ℓ, 2 ≤ ℓ → ℓ < depth →
    2 ^ branchBits ℓ * (nFloor (ℓ + 1) - delta (ℓ + 1)) ≤ nFloor ℓ - delta ℓ
  root_cap_le :
    2 ^ branchBits 1 * (nFloor 2 - delta 2) ≤ nFloor 1 + delta 1
  idBits_step_le : ∀ ℓ, 1 ≤ ℓ → ℓ < depth →
    branchBits ℓ + idBits (ℓ + 1) ≤ idBits ℓ
  nHigh_le_two_pow_idBits : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ depth →
    nFloor ℓ + delta ℓ ≤ 2 ^ idBits ℓ
  univ_le_padded :
    univ + cap ≤ 2 ^ branchBits 0 * 2 ^ idBits 1 * quotOne

namespace TreeSchedule

variable (P : TreeSchedule)

/-- Branching factor `B_ℓ = 2 ^ s_ℓ` at level `ℓ`. -/
@[expose]
def branchFactor (ℓ : ℕ) : ℕ :=
  2 ^ P.branchBits ℓ

/-- Cumulative branching bit-depth `S_ℓ = s_0 + ⋯ + s_{ℓ - 1}`. -/
@[expose]
def cumBranchBits (P : TreeSchedule) : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => cumBranchBits P ℓ + P.branchBits ℓ

/-- Monotonicity of `TreeSchedule.cumBranchBits`. -/
theorem cumBranchBits_mono {a b : ℕ} (h : a ≤ b) :
    P.cumBranchBits a ≤ P.cumBranchBits b :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _) h

/-- Total number of level-`ℓ` nodes `N_ℓ = 2 ^ S_ℓ` across the forest. -/
@[expose]
def numNodes (ℓ : ℕ) : ℕ :=
  2 ^ P.cumBranchBits ℓ

@[simp]
theorem numNodes_zero : P.numNodes 0 = 1 := rfl

theorem numNodes_succ (ℓ : ℕ) : P.numNodes (ℓ + 1) = P.numNodes ℓ * P.branchFactor ℓ :=
  Nat.pow_add 2 (cumBranchBits P ℓ) (P.branchBits ℓ)

theorem numNodes_pos (ℓ : ℕ) : 0 < P.numNodes ℓ :=
  Nat.two_pow_pos _

theorem branchFactor_pos (ℓ : ℕ) : 0 < P.branchFactor ℓ :=
  Nat.two_pow_pos _

/-- Lower load threshold `nLow ℓ` (`cap - 1` at `0`, `nFloor ℓ - delta ℓ` for `ℓ ≥ 1`). -/
@[expose, scoped grind =]
def nLow (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then P.cap - 1 else P.nFloor ℓ - P.delta ℓ

/-- Upper load threshold `nHigh ℓ` (`cap` at `0`, `nFloor ℓ + delta ℓ` for `ℓ ≥ 1`). -/
@[expose, scoped grind =]
def nHigh (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then P.cap else P.nFloor ℓ + P.delta ℓ

/-- Waiting-list capacity `2 * delta ℓ` at level `ℓ ≥ 2` (`nHigh ℓ - nLow ℓ = 2 * delta ℓ`). -/
@[expose, scoped grind =]
def waitCap (ℓ : ℕ) : ℕ :=
  2 * P.delta ℓ

theorem nLow_pos {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) : 1 ≤ P.nLow ℓ := by
  have := P.delta_lt_nFloor ℓ
  grind [P.two_le_cap]

theorem nLow_le_nHigh (ℓ : ℕ) : P.nLow ℓ ≤ P.nHigh ℓ := by
  grind

theorem nHigh_sub_nLow {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    P.nHigh ℓ - P.nLow ℓ = P.waitCap ℓ := by
  grind [P.delta_lt_nFloor ℓ h1 hℓ]

/-- Quotient remainder bit-shift `I_ℓ - s_ℓ - I_{ℓ + 1}` on edge `ℓ → ℓ + 1`. -/
@[expose, wram_arith]
def remBits (ℓ : ℕ) : ℕ :=
  P.idBits ℓ - P.branchBits ℓ - P.idBits (ℓ + 1)

/-- Quotient universe `Q_ℓ` at level `ℓ ≥ 1`. -/
@[expose]
def quotUniv (P : TreeSchedule) : ℕ → ℕ
  | 0 => P.quotOne
  | 1 => P.quotOne
  | ℓ + 2 => quotUniv P (ℓ + 1) * 2 ^ P.remBits (ℓ + 1)

/-- Padded top-level key universe `U_pad = B_0 * 2 ^ I_1 * Q_1`. -/
@[expose]
def paddedUniv : ℕ :=
  P.branchFactor 0 * 2 ^ P.idBits 1 * P.quotOne

theorem quotUniv_pos (ℓ : ℕ) : 1 ≤ P.quotUniv ℓ := by
  fun_induction quotUniv P ℓ <;>
    first | exact P.quotOne_pos | exact Nat.mul_pos ‹_› (Nat.two_pow_pos _)

theorem quotUniv_succ_of_pos {ℓ : ℕ} (h1 : 1 ≤ ℓ) :
    P.quotUniv (ℓ + 1) = P.quotUniv ℓ * 2 ^ P.remBits ℓ := by
  obtain ⟨_ | d, rfl⟩ := Nat.exists_eq_add_of_le h1 <;> rfl

/-- **Exact ID-quotient universe conservation**: `N_ℓ * 2 ^ I_ℓ * Q_ℓ = U_pad` across all
`1 ≤ ℓ ≤ depth`. -/
theorem numNodes_mul_idUniv_mul_quotUniv {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    P.numNodes ℓ * 2 ^ P.idBits ℓ * P.quotUniv ℓ = P.paddedUniv := by
  induction ℓ, h1 using Nat.le_induction with
  | base => simp [numNodes_succ, numNodes_zero, quotUniv, paddedUniv]
  | succ m hm ih =>
    rw [numNodes_succ, branchFactor, quotUniv_succ_of_pos P hm, ← ih (by omega),
      show P.idBits m = P.idBits (m + 1) + P.branchBits m + P.remBits m by
        wram_omega [P.idBits_step_le m hm (by omega)]]
    simp only [Nat.pow_add]; ring

/-- Right-coordinate universe `T_ℓ` of the level-`ℓ` Feistel child router (`2 ^ I_1 * Q_1` at
`ℓ = 0`, `2 ^ (I_ℓ - s_ℓ)` for `1 ≤ ℓ < depth`). -/
@[expose]
def routerRightUniv (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 2 ^ P.idBits 1 * P.quotOne
  else 2 ^ (P.idBits ℓ - P.branchBits ℓ)

/-- Root router domain factorization `2 ^ P.branchBits 0 * P.routerRightUniv 0 = P.paddedUniv`. -/
theorem two_pow_branchBits_mul_routerRightUniv_zero :
    2 ^ P.branchBits 0 * P.routerRightUniv 0 = P.paddedUniv :=
  (Nat.mul_assoc _ _ _).symm

/-- Right-coordinate universe `T'_ℓ` of the level-`ℓ` Feistel ID compressor (`Q_1` at `ℓ = 1`,
`2 ^ (I_{ℓ - 1} - s_{ℓ - 1} - I_ℓ) = 2 ^ remBits (ℓ - 1)` for `2 ≤ ℓ ≤ depth`). -/
@[expose]
def idCompRightUniv (ℓ : ℕ) : ℕ :=
  if ℓ ≤ 1 then P.quotOne else 2 ^ P.remBits (ℓ - 1)

/-- Node storage capacity `m_ℓ` (`nHigh 1 - B_1 * nLow 2` at `ℓ = 1`,
`nLow ℓ - B_ℓ * nLow (ℓ + 1)` for `2 ≤ ℓ < depth`, and `nLow depth` at `ℓ = depth`). -/
@[expose, scoped grind =]
def tableCap (ℓ : ℕ) : ℕ :=
  if ℓ = 1 then P.nHigh 1 - P.branchFactor 1 * P.nLow 2
  else if ℓ < P.depth then P.nLow ℓ - P.branchFactor ℓ * P.nLow (ℓ + 1)
  else P.nLow P.depth

/-- Product of node count and floor load is antitone along `i ≤ j ≤ depth`. -/
theorem numNodes_mul_nFloor_antitone {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.depth) :
    P.numNodes j * P.nFloor j ≤ P.numNodes i * P.nFloor i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [P.numNodes_succ, branchFactor, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (P.nFloor_step_le m hj)).trans (ih (by omega))

/-- Product of node count and floor load at any level `ℓ ≤ depth` is at most `cap`. -/
theorem numNodes_mul_nFloor_le_cap {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    P.numNodes ℓ * P.nFloor ℓ ≤ P.cap :=
  (P.numNodes_mul_nFloor_antitone (Nat.zero_le _) hℓ).trans_eq
    (by simp only [numNodes_zero, one_mul, nFloor_zero])

/-- Every level `ℓ ≤ depth` has `P.numNodes ℓ ≤ P.cap`. -/
theorem numNodes_le_cap {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) : P.numNodes ℓ ≤ P.cap :=
  (Nat.le_mul_of_pos_right _ (P.nFloor_pos ℓ hℓ)).trans (P.numNodes_mul_nFloor_le_cap hℓ)

/-- Capacity `cap - N_2 * nLow 2` of the shared root value pool. -/
@[expose, wram_arith]
def rootValPoolCap : ℕ :=
  P.cap - P.numNodes 2 * P.nLow 2

theorem numNodes_two_mul_nLow_two_le_cap : P.numNodes 2 * P.nLow 2 ≤ P.cap :=
  (Nat.mul_le_mul_left _ (Nat.sub_le (P.nFloor 2) (P.delta 2))).trans
    (P.numNodes_mul_nFloor_le_cap P.two_le_depth)

/-- Lower load bound for children at inner levels:
`B_ℓ * nLow (ℓ + 1) ≤ nLow ℓ` for `2 ≤ ℓ < depth`. -/
theorem branchFactor_mul_nLow_succ_le_nLow {ℓ : ℕ} (h1 : 2 ≤ ℓ) (hlt : ℓ < P.depth) :
    P.branchFactor ℓ * P.nLow (ℓ + 1) ≤ P.nLow ℓ := by
  grind [branchFactor, P.inner_cap_le ℓ h1 hlt]

/-- Inner table capacity identity:
`tableCap ℓ + B_ℓ * nLow (ℓ + 1) = nLow ℓ` for `2 ≤ ℓ < depth`. -/
theorem tableCap_add_branchFactor_mul_nLow_succ {ℓ : ℕ} (h1 : 2 ≤ ℓ) (hlt : ℓ < P.depth) :
    P.tableCap ℓ + P.branchFactor ℓ * P.nLow (ℓ + 1) = P.nLow ℓ := by
  grind [P.branchFactor_mul_nLow_succ_le_nLow h1 hlt]

scoped grind_pattern two_le_cap => self.cap
scoped grind_pattern two_le_depth => self.depth

/-- Telescoping slot identity across inner levels `2 .. depth - 1` and leaf level `depth`:
`N_depth * nLow depth + ∑_{ℓ ∈ Ico 2 depth} N_ℓ * tableCap ℓ = N_2 * nLow 2`. -/
theorem leaf_add_inner_slots_eq :
    P.numNodes P.depth * P.nLow P.depth +
      ∑ ℓ ∈ Finset.Ico 2 P.depth, P.numNodes ℓ * P.tableCap ℓ =
      P.numNodes 2 * P.nLow 2 := by
  refine @Nat.le_induction 2 (fun m _ => m ≤ P.depth → P.numNodes m * P.nLow m +
      ∑ ℓ ∈ Finset.Ico 2 m, P.numNodes ℓ * P.tableCap ℓ = P.numNodes 2 * P.nLow 2)
    (fun _ => by simp) (fun k hk ih hm => ?_) P.depth P.two_le_depth le_rfl
  rw [Finset.sum_Ico_succ_top hk, numNodes_succ, ← ih (by omega),
    ← P.tableCap_add_branchFactor_mul_nLow_succ hk hm]
  ring

/-- Total value-slot conservation across leaf minimaps, inner tables, and the shared root value
pool: `leafSlots + innerSlots + rootValPoolCap = cap` (`= n`). -/
theorem total_value_slots_eq_cap :
    P.numNodes P.depth * P.nLow P.depth +
      (∑ ℓ ∈ Finset.Ico 2 P.depth, P.numNodes ℓ * P.tableCap ℓ) +
      P.rootValPoolCap = P.cap :=
  P.leaf_add_inner_slots_eq.symm ▸ Nat.add_sub_of_le P.numNodes_two_mul_nLow_two_le_cap

/-- Probabilistic concentration readiness for `Claim 5.4` and `Lemma 5.3` across all levels of
`P`. -/
structure ConcentrationReady : Prop where
  six_le_nFloor : ∀ ℓ ≤ P.depth, 6 ≤ P.nFloor ℓ
  two_mul_delta_le_nFloor : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P.depth → 2 * P.delta ℓ ≤ P.nFloor ℓ
  gap_bound : ∀ ℓ < P.depth,
    2 ^ P.branchBits ℓ * P.routerRightUniv ℓ ≤ (P.routerRightUniv ℓ) ^ max P.alphaInv 1
  conc_bound : ∀ ℓ < P.depth,
    2 ^ P.branchBits ℓ * (150 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) ^ 3 ≤ P.nLow ℓ
  window_contained : ∀ ℓ < P.depth, ∀ m b_load : ℕ,
    P.nLow ℓ ≤ m → m ≤ P.nHigh ℓ →
    (m : ℝ) / (2 ^ P.branchBits ℓ : ℝ) -
        ((1 : ℝ) / 5) * ((m : ℝ) / (2 ^ P.branchBits ℓ : ℝ)) ^ ((2 : ℝ) / 3) ≤ (b_load : ℝ) →
    (b_load : ℝ) ≤ (m : ℝ) / (2 ^ P.branchBits ℓ : ℝ) +
        ((1 : ℝ) / 5) * ((m : ℝ) / (2 ^ P.branchBits ℓ : ℝ)) ^ ((2 : ℝ) / 3) →
    P.nLow (ℓ + 1) ≤ b_load ∧ b_load ≤ P.nHigh (ℓ + 1)
  id_collision_bound : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P.depth →
    (P.nHigh ℓ) ^ 2 * (P.nFloor ℓ) ^ 2 ≤ 4 * 2 ^ P.idBits ℓ

/-- At level `1`, the upper load threshold equals `nFloor 1 + delta 1`. -/
theorem nHigh_one : P.nHigh 1 = P.nFloor 1 + P.delta 1 :=
  ite_eq_right one_ne_zero

/-- `nFloor` is antitone along `i ≤ j ≤ depth`. -/
theorem nFloor_antitone {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.depth) :
    P.nFloor j ≤ P.nFloor i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    exact ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (P.nFloor_step_le m hj)).trans
      (ih (by omega))

/-- Upper load threshold bound `P.nHigh ℓ ≤ 2 * P.nFloor ℓ` for all `ℓ ≤ depth`. -/
theorem nHigh_le_two_mul_nFloor {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    P.nHigh ℓ ≤ 2 * P.nFloor ℓ := by
  have := P.delta_lt_nFloor ℓ
  grind [P.nFloor_zero]

end TreeSchedule

/-! ## Section 4: Quantitative bounds for the canonical integer schedule -/

/-- Level scale `s_ℓ`: `Nat.iterLog ℓ U` for `ℓ < k`, and `r` for `ℓ ≥ k`. -/
@[expose]
def levelScale (U r k ℓ : ℕ) : ℕ :=
  if ℓ < k then Nat.iterLog ℓ U else r

theorem targetSize_eq_levelScale_pow {n U r k ℓ : ℕ} (h1 : 1 ≤ ℓ) :
    targetSize n U r k ℓ = (levelScale U r k ℓ) ^ 9 := by
  grind [targetSize, levelScale]

theorem r_le_levelScale {U r ℓ : ℕ} (h1 : 1 ≤ ℓ) (hU : 4 * r ≤ Nat.log 2 U) :
    r ≤ levelScale U r (treeDepth U r) ℓ := by
  have := @lt_iterLog_of_lt_treeDepth U r ℓ
  grind [levelScale, show Nat.iterLog 1 U = Nat.log 2 U from rfl]

/-- Across all `0 ≤ ℓ < treeDepth U r`, consecutive target sizes shrink by at least `2 ^ 18`
(`= 4 ^ 9`). -/
theorem two_pow_eighteen_mul_targetSize_succ_le {n U r ℓ : ℕ}
    (hr : minRedundancyRatio ≤ r)
    (hU : 4 * r ≤ Nat.log 2 U)
    (hn : 2 ^ 18 * (Nat.log 2 U) ^ 9 ≤ n)
    (hlt : ℓ < treeDepth U r) :
    let k := treeDepth U r
    2 ^ 18 * targetSize n U r k (ℓ + 1) ≤ targetSize n U r k ℓ := by
  intro k
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · simpa only [targetSize, ↓reduceIte, Nat.zero_add, ite_eq_right one_ne_zero,
      ite_eq_left (by grind [two_le_treeDepth U r] : 1 < k),
      show Nat.iterLog 1 U = Nat.log 2 U from rfl] using hn
  · rw [targetSize_eq_levelScale_pow (by omega), targetSize_eq_levelScale_pow hpos,
      show 2 ^ 18 = 4 ^ 9 by decide, ← Nat.mul_pow]
    refine Nat.pow_le_pow_left ?_ 9
    simp only [levelScale, show ℓ < k from hlt, ↓reduceIte]
    split_ifs with hlt1
    · have hs := lt_iterLog_of_lt_treeDepth (by omega : 2 ≤ ℓ + 1) hlt1
      have h4 : 4 ≤ Nat.iterLog (ℓ + 1) U := by grind [minRedundancyRatio]
      exact (by nlinarith [Nat.sq_le_two_pow h4] :
        4 * Nat.iterLog (ℓ + 1) U ≤ 2 ^ Nat.iterLog (ℓ + 1) U).trans
        (Nat.pow_log_le_self 2 fun h0 => by simp [Nat.iterLog_succ, h0] at hs)
    · have := @lt_iterLog_of_lt_treeDepth U r ℓ
      grind [show Nat.iterLog 1 U = Nat.log 2 U from rfl]

theorem targetSize_le_of_step {n U r k : ℕ}
    (hstep : ∀ j < k, 2 ^ 18 * targetSize n U r k (j + 1) ≤ targetSize n U r k j) :
    ∀ ℓ ≤ k, targetSize n U r k ℓ ≤ n :=
  Nat.rec (fun _ => le_rfl) fun j ih h => by linarith [hstep j (by omega), ih (by omega)]

theorem targetSize_pos {n U r k ℓ : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hU : 4 * r ≤ Nat.log 2 U) (hℓ : ℓ ≤ treeDepth U r)
    (hk : k = treeDepth U r) :
    1 ≤ targetSize n U r k ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · exact hn
  · exact hk ▸ targetSize_eq_levelScale_pow hpos ▸
      Nat.one_le_pow 9 _ (hr.trans (r_le_levelScale hpos hU))

theorem numNodes_mul_targetSize_bounds {n U r k ℓ : ℕ}
    (hpos : 1 ≤ targetSize n U r k ℓ) (hle : targetSize n U r k ℓ ≤ n) :
    numNodes n U r k ℓ * targetSize n U r k ℓ ≤ n ∧
      n < 2 * numNodes n U r k ℓ * targetSize n U r k ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · simp only [numNodes, cumBranchBits, targetSize, ↓reduceIte, pow_zero, one_mul]; omega
  · simp only [numNodes, cumBranchBits, hℓ_pos.ne', ↓reduceIte, max_eq_left hpos]
    have hhi : n / targetSize n U r k ℓ < 2 * 2 ^ Nat.log 2 (n / targetSize n U r k ℓ) := by
      simpa only [mul_comm 2, ← pow_succ] using Nat.lt_pow_succ_log_self Nat.one_lt_two _
    exact ⟨(Nat.mul_le_mul_right _
        (Nat.pow_log_le_self 2 (Nat.div_pos hle hpos).ne')).trans (Nat.div_mul_le_self n _),
      by nlinarith [Nat.lt_mul_div_succ n hpos]⟩

theorem targetSize_le_nFloor_and_lt {n U r k ℓ : ℕ}
    (hpos : 1 ≤ targetSize n U r k ℓ) (hle : targetSize n U r k ℓ ≤ n) :
    targetSize n U r k ℓ ≤ nFloor n U r k ℓ ∧
      nFloor n U r k ℓ < 2 * targetSize n U r k ℓ := by
  obtain ⟨hlo, hhi⟩ := numNodes_mul_targetSize_bounds hpos hle
  have hN : 0 < numNodes n U r k ℓ := Nat.two_pow_pos _
  exact ⟨(Nat.le_div_iff_mul_le hN).mpr (by linarith),
    (Nat.div_lt_iff_lt_mul hN).mpr (by linarith)⟩

theorem cumBranchBits_add_seventeen_le {n U r k ℓ : ℕ}
    (hpos_cur : 1 ≤ targetSize n U r k ℓ)
    (hpos_next : 1 ≤ targetSize n U r k (ℓ + 1))
    (hle_cur : targetSize n U r k ℓ ≤ n)
    (hstep : 2 ^ 18 * targetSize n U r k (ℓ + 1) ≤ targetSize n U r k ℓ) :
    cumBranchBits n U r k ℓ + 17 ≤ cumBranchBits n U r k (ℓ + 1) := by
  obtain ⟨hlo, _⟩ := numNodes_mul_targetSize_bounds hpos_cur hle_cur
  obtain ⟨_, hhi⟩ := numNodes_mul_targetSize_bounds hpos_next (by omega)
  refine ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp ?_).le
  have := Nat.mul_le_mul_left (numNodes n U r k ℓ) hstep
  simp only [Nat.pow_add, numNodes] at this hlo hhi ⊢; nlinarith

theorem nFloor_succ_eq_div {n U r k ℓ : ℕ}
    (hle : cumBranchBits n U r k ℓ ≤ cumBranchBits n U r k (ℓ + 1)) :
    nFloor n U r k (ℓ + 1) = nFloor n U r k ℓ / branchFactor n U r k ℓ := by
  simp only [nFloor, numNodes, branchFactor, branchBits, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    Nat.add_sub_of_le hle]

theorem two_mul_delta_le_nFloor_of_eight_le {n U r k ℓ : ℕ}
    (h8 : 8 ≤ nFloor n U r k ℓ) :
    2 * delta n U r k ℓ ≤ nFloor n U r k ℓ := by
  have hd3 : (delta n U r k ℓ) ^ 3 ≤ (nFloor n U r k ℓ) ^ 2 := Nat.pow_nthRoot_le (.inl (by decide))
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (by nlinarith)

theorem ten_mul_delta_le_branchFactor_mul_delta_succ {n U r k ℓ : ℕ}
    (hS : cumBranchBits n U r k ℓ + 17 ≤ cumBranchBits n U r k (ℓ + 1))
    (hx8 : 8 ≤ nFloor n U r k (ℓ + 1)) :
    10 * delta n U r k ℓ ≤ branchFactor n U r k ℓ * delta n U r k (ℓ + 1) := by
  set B := branchFactor n U r k ℓ
  set x := nFloor n U r k (ℓ + 1)
  have hB : 2 ^ 17 ≤ B := Nat.pow_le_pow_right Nat.two_pos (by simp only [branchBits]; omega)
  have hy : nFloor n U r k ℓ ≤ 2 * B * x := by
    have := nFloor_succ_eq_div (n := n) (U := U) (r := r) (k := k) (ℓ := ℓ) (by omega) ▸
      Nat.lt_mul_div_succ (nFloor n U r k ℓ) (Nat.two_pow_pos (branchBits n U r k ℓ))
    dsimp only [B, x, branchFactor]; nlinarith
  have hd_pos : 1 ≤ Nat.nthRoot 3 (x ^ 2) := (Nat.le_nthRoot_iff (by decide)).mpr (by nlinarith)
  have hx2 : x ^ 2 ≤ 8 * (Nat.nthRoot 3 (x ^ 2)) ^ 3 :=
    (Nat.lt_pow_nthRoot_add_one (by decide) (x ^ 2)).le.trans
      ((Nat.pow_le_pow_left (by omega : _ ≤ 2 * Nat.nthRoot 3 (x ^ 2)) 3).trans_eq (by ring))
  refine (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp ?_
  have hd3 : (delta n U r k ℓ) ^ 3 ≤ (nFloor n U r k ℓ) ^ 2 :=
    Nat.pow_nthRoot_le (.inl (by decide))
  dsimp only [delta, x] at hd3 ⊢
  nlinarith [Nat.pow_le_pow_left hy 2, Nat.mul_le_mul_left (4000 * B ^ 2) hx2,
    Nat.mul_le_mul_right (B ^ 2 * (Nat.nthRoot 3 (x ^ 2)) ^ 3) (by omega : 32000 ≤ B)]

theorem four_mul_branchBits_add_idBits_succ_le {n U r k ℓ : ℕ}
    (hle : cumBranchBits n U r k ℓ ≤ cumBranchBits n U r k (ℓ + 1))
    (hx1 : 1 ≤ nFloor n U r k (ℓ + 1)) :
    4 * branchBits n U r k ℓ + idBits n U r k (ℓ + 1) ≤ idBits n U r k ℓ := by
  set s := branchBits n U r k ℓ
  set b := Nat.clog 2 (2 * max (nFloor n U r k ℓ) 1)
  have hle_pow : 2 ^ s * (2 * nFloor n U r k (ℓ + 1)) ≤ 2 ^ b :=
    (by linarith [nFloor_succ_eq_div hle ▸ Nat.mul_div_le (nFloor n U r k ℓ) (2 ^ s),
      le_max_left (nFloor n U r k ℓ) 1] : _ ≤ 2 * max (nFloor n U r k ℓ) 1).trans
      (Nat.le_pow_clog Nat.one_lt_two _)
  have hs_le : s ≤ b := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((Nat.le_mul_of_pos_right _ (by omega)).trans hle_pow)
  rw [← Nat.add_sub_of_le hs_le, Nat.pow_add] at hle_pow
  wram_omega [Nat.clog_le_of_le_pow
    (max_eq_left hx1 ▸ Nat.le_of_mul_le_mul_left hle_pow (Nat.two_pow_pos s))]

theorem nHigh_sq_mul_nFloor_sq_le_four_mul_two_pow_idBits {n U r k ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h8 : 8 ≤ nFloor n U r k ℓ) :
    (nHigh n U r k ℓ) ^ 2 * (nFloor n U r k ℓ) ^ 2 ≤ 4 * 2 ^ idBits n U r k ℓ := by
  have hpow : (2 * nFloor n U r k ℓ) ^ 4 ≤ 2 ^ idBits n U r k ℓ :=
    (Nat.pow_le_pow_left ((Nat.mul_le_mul_left 2 (le_max_left _ _)).trans
      (Nat.le_pow_clog Nat.one_lt_two _)) 4).trans_eq
      (by rw [idBits, Nat.mul_comm 4, Nat.pow_mul])
  have := Nat.mul_le_mul_right ((nFloor n U r k ℓ) ^ 2) (Nat.pow_le_pow_left
    (by grind [nHigh, two_mul_delta_le_nFloor_of_eight_le h8] :
      nHigh n U r k ℓ ≤ 2 * nFloor n U r k ℓ) 2)
  nlinarith

theorem numNodes_mul_delta_mul_levelScale_cubed_le {n U r k ℓ : ℕ}
    (h1 : 1 ≤ ℓ)
    (hpos : 1 ≤ targetSize n U r k ℓ)
    (hle : targetSize n U r k ℓ ≤ n) :
    numNodes n U r k ℓ * delta n U r k ℓ * (levelScale U r k ℓ) ^ 3 ≤ n := by
  refine (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp ?_
  have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_div_le n (numNodes n U r k ℓ)) 2)
    (targetSize_eq_levelScale_pow h1 ▸ (numNodes_mul_targetSize_bounds hpos hle).1)
  have h2 := Nat.mul_le_mul_right ((levelScale U r k ℓ) ^ 9) (Nat.mul_le_mul_left
    ((numNodes n U r k ℓ) ^ 3)
    (Nat.pow_nthRoot_le (n := 3) (a := (n / numNodes n U r k ℓ) ^ 2) (.inl (by decide))))
  ring_nf at h1 h2 ⊢
  exact h2.trans h1

theorem idBits_pred_le_mul_levelScale {n U r ℓ : ℕ}
    (hr : minRedundancyRatio ≤ r)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ treeDepth U r)
    (hpos_pred : 1 ≤ targetSize n U r (treeDepth U r) (ℓ - 1))
    (hle_pred : targetSize n U r (treeDepth U r) (ℓ - 1) ≤ n) :
    let k := treeDepth U r
    idBits n U r k (ℓ - 1) ≤ 148 * levelScale U r k ℓ := by
  intro k
  have hhi := (targetSize_le_nFloor_and_lt hpos_pred hle_pred).2
  rw [targetSize_eq_levelScale_pow (by omega), levelScale, ite_eq_left (by omega)] at hhi
  have hs : 256 ≤ levelScale U r k ℓ ∧
      Nat.log 2 (Nat.iterLog (ℓ - 1) U) ≤ 4 * levelScale U r k ℓ := by
    have := @lt_iterLog_of_lt_treeDepth U r ℓ h2
    have := (Nat.sub_add_cancel (by omega : 1 ≤ ℓ)) ▸ Nat.iterLog_succ (ℓ - 1) U
    grind [levelScale, minRedundancyRatio, iterLog_treeDepth_le (U := U) (le_trans (by decide) hr)]
  wram_omega [Nat.clog_le_of_le_pow (b := 2) (y := 36 * levelScale U r k ℓ + 11)
    ((by dsimp only [k]; omega : 2 * max (nFloor n U r k (ℓ - 1)) 1 ≤
        4 * (Nat.iterLog (ℓ - 1) U) ^ 9).trans
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
        ((Nat.lt_pow_succ_log_self Nat.one_lt_two _).le.trans (Nat.pow_le_pow_right Nat.two_pos
          (by omega : _ ≤ 4 * levelScale U r k ℓ + 1))) 9)).trans_eq
        (by rw [← Nat.pow_mul,
          show 36 * levelScale U r k ℓ + 11 = 2 + (4 * levelScale U r k ℓ + 1) * 9 by omega,
          Nat.pow_add])))]

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
