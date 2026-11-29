/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.DataStructure.Online.Behavioral
public import CslibFrontier.DataStructure.Paging.Basic
public import CslibFrontier.DataStructure.Paging.RandomizedLowerBound
public import Mathlib.NumberTheory.Harmonic.Defs
import CslibFrontier.Foundations.NumberTheory.Harmonic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformPowerset
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The McGeoch–Sleator Partition algorithm for randomized paging (`H_k`-competitiveness)

This file formalizes the **Partition** randomized online paging algorithm of
[McGeoch and Sleator, *A Strongly Competitive Randomized Paging Algorithm*][McGeochSleator1991]
for demand paging (`Paging.problem α k`, `0 < k`) and proves that it is `(H_k, 0)`-competitive
against an oblivious adversary over **any** page universe `α` (`[DecidableEq α]`) and from **any**
admissible initial cache `s₀` (`s₀.card ≤ k`), matching the `H_k` oblivious-adversary lower bound
of `CslibFrontier.DataStructure.Paging.RandomizedLowerBound` and strictly improving on the `2 H_k`
ratio of `CslibFrontier.DataStructure.Paging.Marking`.

## Algorithm

Controller memory (`PartMem α`) stores:

* an ordered list `levels : List (PartLevel α)` of intermediate labeled levels
  `[(S_1, k_1, M_1), ..., (S_m, k_m, M_m)]` from oldest to newest, where each level holds a
  deterministic page block `S_i`, an integer mark quota `k_i` (`1 ≤ k_i < k`), and a randomized
  `i`-marked subset `M_i ⊆ S_i ∪ M_{i-1}` of cardinality `k_i` (with `M_0 = ∅` and
  `k_i + 1 = |S_i| + k_{i-1}`, so there are exactly `k_i + 1` `i`-eligible pages and one is
  unmarked at each level); and
* the newest deterministic block `top : Finset α`, whose pages are always resident in the cache.

The observable cache is `top ∪ lastMarks levels`, which has size `|top| + k_m ≤ k` (and `= k`
whenever `levels ≠ []`). Starting from `⟨[], s₀⟩`, on request `p : α`:

* **Hit in `top` (`p ∈ top`):** zero cost; state unchanged.
* **Request in an intermediate block (`p ∈ S_j`):** `p` is removed from `S_j` and inserted into
  `top`; quotas `k_j, ..., k_m` decrease by `1`, and marks are updated upward from level `j` by
  keeping the demoted element if marked or evicting a uniformly random mark otherwise
  (`hitOrPick`), preserving `M_m` on a hit and replacing a single resident page on a miss; finally
  any prefix up to and including the last level whose quota reaches `0` is dropped.
* **Outside request (`p ∉ ⋃ S_i ∪ top`):** always a miss (`stepCost = 1`). During warmup
  (`|top| < k`, `levels = []`), `p` is inserted into `top` without eviction. When the cache is full
  (`|cache| = k`), a uniformly random cached page `e ∈ cache` is evicted, the old `top` becomes a
  new level `(top, k - 1, cache.erase e)` (dropped immediately if `k = 1`), and `top` becomes `{p}`.

Because the algorithm tosses fresh coins at unboundedly many steps, it is packaged as an
`Online.BehavioralStrategy (problem α k)` (`partitionStrategy`).

## Proof architecture

1. **Exact hierarchical mark law (`PartTracker`, `partLaw`, `partLaw_bind_partitionStep`,
   `expectedCost_partitionStrategy_eq`):**
   Conditional on `M_{i-1}`, each `M_i` is uniformly distributed over `k_i`-subsets of the
   `(k_i + 1)`-element eligible set `S_i ∪ M_{i-1}`. Applying
   `uniformOfFinset_powersetCard_hitOrErase` level-by-level proves that `partitionStep` preserves
   `partLaw`, giving a computable rational recursion `partExpectedCost` for `expectedCost`.
2. **Harmonic potential (`partExpectedCost_le_harmonic_mul_outsideCount`):**
   With `Φ = ∑_i (H_{k_i + 1} - 1)`, each outside request increases `cost + Φ` by `1 + (H_k - 1) =
   H_k` (or `1 ≤ H_k` during warmup), while each intermediate request in `S_j` faults with
   probability `1 - ∏_{i ≥ j} k_i / (k_i + 1) ≤ ∑_{i ≥ j} 1 / (k_i + 1)` and drops `Φ` by at least
   `∑_{i ≥ j} (H_{k_i + 1} - H_{k_i}) = ∑_{i ≥ j} 1 / (k_i + 1)`, yielding
   `E[PARTITION] ≤ H_k · #outside`.
3. **Offline deficit lower bound (`outsideCount_le_scheduleCost`):**
   Against any valid (not necessarily lazy) offline schedule `(problem α k).ValidSchedule s₀ reqs
   offStates`, the suffix deficit `max_{0 ≤ i ≤ m} (|C \ U_i| - k_i)` satisfies
   `isOutside + Δdeficit ≤ ΔOPT` at every step, yielding `#outside ≤ OPT` with zero additive slack.

## Main definitions

* `Cslib.DataStructure.Paging.PartLevel`, `Cslib.DataStructure.Paging.PartMem`,
  `Cslib.DataStructure.Paging.ValidPartMem`: controller memory and invariant of Partition.
* `Cslib.DataStructure.Paging.partitionStep`, `Cslib.DataStructure.Paging.partitionStrategy`: the
  McGeoch–Sleator Partition behavioural online strategy for `Paging.problem α k`.
* `Cslib.DataStructure.Paging.PartBlock`, `Cslib.DataStructure.Paging.PartTracker`,
  `Cslib.DataStructure.Paging.partLaw`, `Cslib.DataStructure.Paging.partExpectedCost`,
  `Cslib.DataStructure.Paging.outsideCount`: deterministic partition tracker, exact hierarchical
  mark distribution, rational expected-cost recursion, and outside-request count.

## Main results

* `partLaw_bind_partitionStep`, `expectedCost_partitionStrategy_eq`: exact distribution invariant
  and rational expected-cost formula.
* `partExpectedCost_le_harmonic_mul_outsideCount`: harmonic potential bound
  `E[PARTITION] ≤ H_k · #outside`.
* `outsideCount_le_scheduleCost`: offline lower bound `#outside ≤ OPT` against arbitrary valid
  offline schedules.
* `partitionStrategy_expectedCost_le`, `partitionStrategy_isCompetitive`,
  `partitionStrategy_expectedCost_toReal_le`: Partition is `(H_k, 0)`-competitive in `ℝ≥0∞` and `ℝ`.
* `partitionStrategy_tight`, `partitionStrategy_tight_on_fin`,
  `partitionStrategy_vs_markingStrategy_fin_four`: tight `H_k` randomized paging characterization
  on arbitrary universes of size `≥ k + 1` and strict `k = 2, n = 4` separation from marking.

## References

* [L. A. McGeoch and D. D. Sleator, *A Strongly Competitive Randomized Paging
  Algorithm*][McGeochSleator1991]
* [A. Fiat, R. M. Karp, M. Luby, L. A. McGeoch, D. D. Sleator, and N. E. Young, *Competitive Paging
  Algorithms*][FiatKarpLubyMcGeochSleatorYoung1991]
-/

open scoped ENNReal

public section

namespace Cslib.DataStructure.Paging

open Cslib.DataStructure.Online
open Cslib.Probability.PMF

/-! ### Controller memory, deterministic tracker, and structural helpers -/

/-- One intermediate level of the McGeoch–Sleator Partition controller memory: deterministic block
`pages` (`S_i`), mark quota `quota` (`k_i`), and randomized `i`-marked set `marks` (`M_i`). -/
structure PartLevel (α : Type) where
  /-- Deterministic pages currently assigned to this level (`S_i`). -/
  pages : Finset α
  /-- Mark quota (`k_i`) carried upward from this level. -/
  quota : ℕ
  /-- Randomized `i`-marked subset `M_i ⊆ S_i ∪ M_{i-1}` of cardinality `k_i`. -/
  marks : Finset α
  deriving DecidableEq

/-- Internal controller memory of the McGeoch–Sleator Partition algorithm: intermediate labeled
levels from oldest to newest together with the deterministic newest block `top`. -/
structure PartMem (α : Type) where
  /-- Intermediate labeled levels `(S_1, k_1, M_1), ..., (S_m, k_m, M_m)` from oldest to newest. -/
  levels : List (PartLevel α)
  /-- Newest deterministic block `S_β`, always fully resident in the cache. -/
  top : Finset α
  deriving DecidableEq

/-- One deterministic block `(S_i, k_i)` in the McGeoch–Sleator labeled partition. -/
structure PartBlock (α : Type) where
  /-- Pages currently assigned to this block (`S_i`). -/
  pages : Finset α
  /-- Mark quota (`k_i`) carried upward from this block. -/
  quota : ℕ
  deriving DecidableEq

/-- Deterministic labeled partition state corresponding to `PartMem` with marks marginalized out. -/
structure PartTracker (α : Type) where
  /-- Intermediate labeled blocks `[(S_1, k_1), ..., (S_m, k_m)]` from oldest to newest. -/
  blocks : List (PartBlock α)
  /-- Newest deterministic block `S_β`. -/
  top : Finset α
  deriving DecidableEq

/-- Initial deterministic tracker for initial cache `s₀`. -/
@[expose]
def initPartTracker {α : Type} (s₀ : Finset α) : PartTracker α :=
  ⟨[], s₀⟩

/-- Drop the prefix of `xs` up to and including the last element satisfying `q x = 0`. -/
@[expose]
def dropZeroQuota {β : Type*} (q : β → ℕ) : List β → List β
  | [] => []
  | b :: bs =>
    if bs.any (fun x => decide (q x = 0)) then
      dropZeroQuota q bs
    else if q b = 0 then
      bs
    else
      b :: bs

/-- Marks carried out of `lvs`, starting from incoming marks `prev`. -/
@[expose]
def lastMarksFrom {α : Type} (prev : Finset α) : List (PartLevel α) → Finset α
  | [] => prev
  | lv :: rest => lastMarksFrom lv.marks rest

/-- Marks carried out of `lvs` starting from `∅`. -/
@[expose]
def lastMarks {α : Type} (lvs : List (PartLevel α)) : Finset α :=
  lastMarksFrom ∅ lvs

/-- Quota carried out of `bs`, starting from incoming quota `prevQ`. -/
@[expose]
def lastQuotaFrom {α : Type} (prevQ : ℕ) : List (PartBlock α) → ℕ
  | [] => prevQ
  | b :: bs => lastQuotaFrom b.quota bs

/-- Quota carried out of `bs` starting from `0`. -/
@[expose]
def lastQuota {α : Type} (bs : List (PartBlock α)) : ℕ :=
  lastQuotaFrom 0 bs

/-- Harmonic potential of a block list: `∑_i (H_{k_i + 1} - 1)`. -/
private def blocksPotential {α : Type} : List (PartBlock α) → ℚ
  | [] => 0
  | b :: bs => (harmonic (b.quota + 1) - 1) + blocksPotential bs

/-- Harmonic potential of a Partition tracker `tr`. -/
private def partPotential {α : Type} (tr : PartTracker α) : ℚ :=
  blocksPotential tr.blocks

/-- Product of level hit probabilities `∏_i k_i / (k_i + 1)` across a suffix of blocks. -/
@[expose]
def tailHitProb {α : Type} : List (PartBlock α) → ℚ
  | [] => 1
  | b :: bs => (b.quota : ℚ) / ((b.quota : ℚ) + 1) * tailHitProb bs

private theorem blocksPotential_nonneg {α : Type} (bs : List (PartBlock α)) :
    0 ≤ blocksPotential bs := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact add_nonneg (sub_nonneg.mpr (one_le_harmonic (Nat.succ_ne_zero b.quota))) ih

/-! ### Generic `dropZeroQuota` helpers -/

private theorem forall_pos_of_any_zero_eq_false {β : Type*} {q : β → ℕ} {xs : List β}
    (h : xs.any (fun x => decide (q x = 0)) = false) :
    ∀ x ∈ xs, 0 < q x := fun x hx =>
  Nat.pos_of_ne_zero (by simpa using List.any_eq_false.mp h x hx)

private theorem dropZeroQuota_head_zero {β : Type*} {q : β → ℕ} {x : β} {xs : List β}
    (hzero : (x :: xs).any (fun y => decide (q y = 0)) = true)
    (hr : xs.any (fun y => decide (q y = 0)) = false) :
    q x = 0 := by
  simpa only [List.any_cons, hr, Bool.or_false, decide_eq_true_eq] using hzero

private theorem dropZeroQuota_eq_self {β : Type*} {q : β → ℕ} :
    ∀ {xs : List β}, (∀ x ∈ xs, 0 < q x) → dropZeroQuota q xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    have hx : q x ≠ 0 := (h x List.mem_cons_self).ne'
    have hno : xs.any (fun y => decide (q y = 0)) = false := by
      rw [List.any_eq_false]
      intro y hy
      simp [(h y (List.mem_cons_of_mem x hy)).ne']
    simp only [dropZeroQuota, hno, hx, Bool.false_eq_true, ↓reduceIte]

private theorem dropZeroQuota_cases_of_any {β : Type*} (q : β → ℕ) :
    ∀ (xs : List β), xs.any (fun x => decide (q x = 0)) = true →
      ∃ pref z suf, xs = pref ++ z :: suf ∧ q z = 0 ∧ (∀ x ∈ suf, 0 < q x) ∧
        dropZeroQuota q xs = suf
  | [], hzero => by simp at hzero
  | x :: xs, hzero => by
    simp only [dropZeroQuota]
    by_cases hr : xs.any (fun y => decide (q y = 0)) = true
    · simp only [hr, ↓reduceIte]
      obtain ⟨pref, z, suf, hxs, hz0, hpos, hdrop⟩ := dropZeroQuota_cases_of_any q xs hr
      exact ⟨x :: pref, z, suf, by simp [hxs], hz0, hpos, hdrop⟩
    · have hr' : xs.any (fun y => decide (q y = 0)) = false := Bool.eq_false_iff.mpr hr
      have hx0 : q x = 0 := dropZeroQuota_head_zero hzero hr'
      exact ⟨[], x, xs, rfl, hx0, forall_pos_of_any_zero_eq_false hr', by simp [hr', hx0]⟩

private theorem dropZeroQuota_cases {β : Type*} (q : β → ℕ) (xs : List β) :
    ((∀ x ∈ xs, 0 < q x) ∧ dropZeroQuota q xs = xs) ∨
    ∃ pref z suf, xs = pref ++ z :: suf ∧ q z = 0 ∧ (∀ x ∈ suf, 0 < q x) ∧
      dropZeroQuota q xs = suf := by
  by_cases hzero : xs.any (fun x => decide (q x = 0)) = true
  · exact Or.inr (dropZeroQuota_cases_of_any q xs hzero)
  · have hpos := forall_pos_of_any_zero_eq_false (Bool.eq_false_iff.mpr hzero)
    exact Or.inl ⟨hpos, dropZeroQuota_eq_self hpos⟩

private theorem dropZeroQuota_any_eq {β γ : Type*} {q₁ : β → ℕ} {q₂ : γ → ℕ}
    {xs : List β} {ys : List γ} (h : xs.map q₁ = ys.map q₂) :
    xs.any (fun x => decide (q₁ x = 0)) = ys.any (fun y => decide (q₂ y = 0)) := by
  have h1 : xs.any (fun x => decide (q₁ x = 0)) = (xs.map q₁).any (fun n => decide (n = 0)) := by
    simp [List.any_map, Function.comp_def]
  have h2 : ys.any (fun y => decide (q₂ y = 0)) = (ys.map q₂).any (fun n => decide (n = 0)) := by
    simp [List.any_map, Function.comp_def]
  rw [h1, h2, h]

private theorem lastQuotaFrom_append {α : Type} (q : ℕ) (bs₁ bs₂ : List (PartBlock α)) :
    lastQuotaFrom q (bs₁ ++ bs₂) = lastQuotaFrom (lastQuotaFrom q bs₁) bs₂ := by
  induction bs₁ generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih b.quota

private theorem lastMarksFrom_append {α : Type} (prev : Finset α)
    (lvs₁ lvs₂ : List (PartLevel α)) :
    lastMarksFrom prev (lvs₁ ++ lvs₂) = lastMarksFrom (lastMarksFrom prev lvs₁) lvs₂ := by
  induction lvs₁ generalizing prev with
  | nil => rfl
  | cons lv rest ih => exact ih lv.marks

private theorem lastMarks_dropZeroQuota {α : Type} (lvs : List (PartLevel α))
    (hcard : ∀ lv ∈ lvs, lv.marks.card = lv.quota) :
    lastMarks (dropZeroQuota PartLevel.quota lvs) = lastMarks lvs := by
  rcases dropZeroQuota_cases PartLevel.quota lvs with
    ⟨_, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, _, hdrop⟩
  · rw [hdrop]
  · have hzm : z.marks = ∅ := Finset.card_eq_zero.mp ((hcard z (by simp)).trans hz0)
    simp [hdrop, lastMarks, lastMarksFrom_append, lastMarksFrom, hzm]

private theorem lastQuota_dropZeroQuota {α : Type} (bs : List (PartBlock α)) :
    lastQuota (dropZeroQuota PartBlock.quota bs) = lastQuota bs := by
  rcases dropZeroQuota_cases PartBlock.quota bs with
    ⟨_, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, _, hdrop⟩
  · rw [hdrop]
  · simp [hdrop, lastQuota, lastQuotaFrom_append, lastQuotaFrom, hz0]

section Decidable

variable {α : Type} [DecidableEq α]

/-- Observable cache configuration of `PartMem`: `m.top ∪ lastMarks m.levels`. -/
@[expose]
def PartMem.cache (m : PartMem α) : Finset α :=
  m.top ∪ lastMarks m.levels

/-- Union of all deterministic page blocks stored across `lvs`. -/
private def levelsPages : List (PartLevel α) → Finset α
  | [] => ∅
  | lv :: rest => lv.pages ∪ levelsPages rest

/-- Union of all deterministic page blocks stored across `bs`. -/
@[expose]
def blocksPages : List (PartBlock α) → Finset α
  | [] => ∅
  | b :: bs => b.pages ∪ blocksPages bs

private theorem levelsPages_append (lvs₁ lvs₂ : List (PartLevel α)) :
    levelsPages (lvs₁ ++ lvs₂) = levelsPages lvs₁ ∪ levelsPages lvs₂ := by
  induction lvs₁ with
  | nil => simp [levelsPages]
  | cons lv rest ih => simp [levelsPages, ih, Finset.union_assoc]

private theorem blocksPages_append (bs₁ bs₂ : List (PartBlock α)) :
    blocksPages (bs₁ ++ bs₂) = blocksPages bs₁ ∪ blocksPages bs₂ := by
  induction bs₁ with
  | nil => simp [blocksPages]
  | cons b bs ih => simp [blocksPages, ih, Finset.union_assoc]

private theorem levelsPages_dropZeroQuota_subset (lvs : List (PartLevel α)) :
    levelsPages (dropZeroQuota PartLevel.quota lvs) ⊆ levelsPages lvs := by
  induction lvs with
  | nil => exact Finset.Subset.refl _
  | cons lv rest ih =>
    simp only [dropZeroQuota, levelsPages]
    split_ifs
    · exact ih.trans Finset.subset_union_right
    · exact Finset.subset_union_right
    · exact Finset.Subset.refl _

private theorem blocksPages_dropZeroQuota_subset (bs : List (PartBlock α)) :
    blocksPages (dropZeroQuota PartBlock.quota bs) ⊆ blocksPages bs := by
  induction bs with
  | nil => exact Finset.Subset.refl _
  | cons b bs ih =>
    simp only [dropZeroQuota, blocksPages]
    split_ifs
    · exact ih.trans Finset.subset_union_right
    · exact Finset.subset_union_right
    · exact Finset.Subset.refl _

/-- Raw level invariant (temporarily permitting `quota = 0` prior to `dropZeroQuota`). -/
private def ValidLevelsRaw (k : ℕ) : Finset α → Finset α → List (PartLevel α) → Prop
  | _, _, [] => True
  | seen, prevMarks, lv :: rest =>
    Disjoint lv.pages seen ∧
    lv.quota < k ∧
    lv.quota + 1 = lv.pages.card + prevMarks.card ∧
    lv.marks ⊆ lv.pages ∪ prevMarks ∧
    lv.marks.card = lv.quota ∧
    ValidLevelsRaw k (lv.pages ∪ seen) lv.marks rest

/-- Structural invariant on intermediate controller levels starting from `seen` and `prevMarks`. -/
private def ValidLevelsFrom (k : ℕ) : Finset α → Finset α → List (PartLevel α) → Prop
  | _, _, [] => True
  | seen, prevMarks, lv :: rest =>
    Disjoint lv.pages seen ∧
    0 < lv.quota ∧
    lv.quota < k ∧
    lv.quota + 1 = lv.pages.card + prevMarks.card ∧
    lv.marks ⊆ lv.pages ∪ prevMarks ∧
    lv.marks.card = lv.quota ∧
    ValidLevelsFrom k (lv.pages ∪ seen) lv.marks rest

/-- Representation invariant of `PartMem` for cache capacity `k`. -/
def ValidPartMem (k : ℕ) (m : PartMem α) : Prop :=
  ValidLevelsFrom k ∅ ∅ m.levels ∧
  Disjoint m.top (levelsPages m.levels) ∧
  m.top.card + (lastMarks m.levels).card ≤ k ∧
  (m.levels ≠ [] → m.top.card + (lastMarks m.levels).card = k)

/-- Raw block invariant (temporarily permitting `quota = 0` prior to `dropZeroQuota`). -/
private def ValidBlocksRaw (k : ℕ) : Finset α → ℕ → List (PartBlock α) → Prop
  | _, _, [] => True
  | seen, prevQ, b :: bs =>
    Disjoint b.pages seen ∧
    b.quota < k ∧
    b.quota + 1 = b.pages.card + prevQ ∧
    ValidBlocksRaw k (b.pages ∪ seen) b.quota bs

/-- Structural invariant on deterministic partition blocks starting from `seen` and `prevQ`. -/
private def ValidBlocksFrom (k : ℕ) : Finset α → ℕ → List (PartBlock α) → Prop
  | _, _, [] => True
  | seen, prevQ, b :: bs =>
    Disjoint b.pages seen ∧
    0 < b.quota ∧
    b.quota < k ∧
    b.quota + 1 = b.pages.card + prevQ ∧
    ValidBlocksFrom k (b.pages ∪ seen) b.quota bs

/-- Structural invariant of `PartTracker` for cache capacity `k`. -/
def ValidPartTracker (k : ℕ) (tr : PartTracker α) : Prop :=
  ValidBlocksFrom k ∅ 0 tr.blocks ∧
  Disjoint tr.top (blocksPages tr.blocks) ∧
  tr.top.card + lastQuota tr.blocks ≤ k ∧
  (tr.blocks ≠ [] → tr.top.card + lastQuota tr.blocks = k)

theorem validPartTracker_init {k : ℕ} {s₀ : Finset α} (hs₀ : ValidCache k s₀) :
    ValidPartTracker k (initPartTracker s₀) :=
  ⟨trivial, Finset.disjoint_empty_right s₀,
    by simpa [ValidCache, initPartTracker, lastQuota, lastQuotaFrom] using hs₀,
    fun h => absurd rfl h⟩

private theorem validLevelsFrom_toRaw {k : ℕ} {seen prevMarks : Finset α}
    {lvs : List (PartLevel α)} (h : ValidLevelsFrom k seen prevMarks lvs) :
    ValidLevelsRaw k seen prevMarks lvs := by
  induction lvs generalizing seen prevMarks with
  | nil => trivial
  | cons lv rest ih =>
    obtain ⟨hd, _, hlt, hq, hsub, hcard, hrest⟩ := h
    exact ⟨hd, hlt, hq, hsub, hcard, ih hrest⟩

private theorem validLevelsRaw_mono_seen {k : ℕ} {seen₁ seen₂ prevMarks : Finset α}
    {lvs : List (PartLevel α)} (hsub : seen₁ ⊆ seen₂)
    (h : ValidLevelsRaw k seen₂ prevMarks lvs) :
    ValidLevelsRaw k seen₁ prevMarks lvs := by
  induction lvs generalizing seen₁ seen₂ prevMarks with
  | nil => trivial
  | cons lv rest ih =>
    obtain ⟨hd, hlt, hq, hmsub, hcard, hrest⟩ := h
    exact ⟨hd.mono_right hsub, hlt, hq, hmsub, hcard,
      ih (Finset.union_subset_union_right hsub) hrest⟩

private theorem validLevelsRaw_toFrom {k : ℕ} {seen prevMarks : Finset α}
    {lvs : List (PartLevel α)} (h : ValidLevelsRaw k seen prevMarks lvs)
    (hpos : ∀ lv ∈ lvs, 0 < lv.quota) :
    ValidLevelsFrom k seen prevMarks lvs := by
  induction lvs generalizing seen prevMarks with
  | nil => trivial
  | cons lv rest ih =>
    obtain ⟨hd, hlt, hq, hsub, hcard, hrest⟩ := h
    exact ⟨hd, hpos lv List.mem_cons_self, hlt, hq, hsub, hcard,
      ih hrest (fun x hx => hpos x (List.mem_cons_of_mem lv hx))⟩

private theorem validLevelsRaw_marks_card {k : ℕ} {seen prevMarks : Finset α}
    {lvs : List (PartLevel α)} (h : ValidLevelsRaw k seen prevMarks lvs) :
    ∀ lv ∈ lvs, lv.marks.card = lv.quota := by
  induction lvs generalizing seen prevMarks with
  | nil => intro _ hmem; nomatch hmem
  | cons lv rest ih =>
    obtain ⟨_, _, _, _, hcard, hrest⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hcard
    · exact ih hrest x hx'

private theorem validLevelsRaw_of_append {k : ℕ} {seen prevMarks : Finset α}
    {pref suf : List (PartLevel α)} (h : ValidLevelsRaw k seen prevMarks (pref ++ suf)) :
    ∃ seen', ValidLevelsRaw k seen' (lastMarksFrom prevMarks pref) suf := by
  induction pref generalizing seen prevMarks with
  | nil => exact ⟨seen, h⟩
  | cons lv rest ih => exact ih h.2.2.2.2.2

private theorem validLevelsRaw_dropZeroQuota {k : ℕ} {lvs : List (PartLevel α)}
    (h : ValidLevelsRaw k ∅ ∅ lvs) :
    ValidLevelsFrom k ∅ ∅ (dropZeroQuota PartLevel.quota lvs) := by
  rcases dropZeroQuota_cases PartLevel.quota lvs with
    ⟨hpos, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, hpos, hdrop⟩
  · exact hdrop.symm ▸ validLevelsRaw_toFrom h hpos
  · obtain ⟨seen', hz⟩ := validLevelsRaw_of_append h
    have hzm : z.marks = ∅ := Finset.card_eq_zero.mp (hz.2.2.2.2.1.trans hz0)
    rw [hdrop]
    exact validLevelsRaw_toFrom
      (validLevelsRaw_mono_seen (Finset.empty_subset _) (hzm ▸ hz.2.2.2.2.2)) hpos

private theorem validLevelsFrom_lastMarks_subset {k : ℕ} {seen prevMarks : Finset α}
    {lvs : List (PartLevel α)} (h : ValidLevelsFrom k seen prevMarks lvs) :
    lastMarksFrom prevMarks lvs ⊆ levelsPages lvs ∪ prevMarks := by
  induction lvs generalizing seen prevMarks with
  | nil => simp [lastMarksFrom, levelsPages]
  | cons lv rest ih =>
    obtain ⟨_, _, _, _, hsub, _, hrest⟩ := h
    simp only [lastMarksFrom, levelsPages]
    exact (ih hrest).trans (by finset_card)

private theorem validLevelsFrom_disjoint_seen {k : ℕ} {seen prevMarks : Finset α}
    {lvs : List (PartLevel α)} (h : ValidLevelsFrom k seen prevMarks lvs) :
    Disjoint (levelsPages lvs) seen := by
  induction lvs generalizing seen prevMarks with
  | nil => exact Finset.disjoint_empty_left seen
  | cons lv rest ih =>
    obtain ⟨hd, _, _, _, _, _, hrest⟩ := h
    simp only [levelsPages, Finset.disjoint_union_left]
    exact ⟨hd, (ih hrest).mono_right Finset.subset_union_right⟩

private theorem validPartMem_cache_card {k : ℕ} {m : PartMem α} (hm : ValidPartMem k m) :
    m.cache.card = m.top.card + (lastMarks m.levels).card := by
  have hsub : lastMarks m.levels ⊆ levelsPages m.levels := by
    simpa [lastMarks] using validLevelsFrom_lastMarks_subset hm.1
  exact Finset.card_union_of_disjoint (hm.2.1.mono_right hsub)

private theorem validPartMem_validCache {k : ℕ} {m : PartMem α} (hm : ValidPartMem k m) :
    m.cache.card ≤ k := by
  rw [validPartMem_cache_card hm]
  exact hm.2.2.1

private theorem validBlocksFrom_toRaw {k : ℕ} {seen : Finset α} {prevQ : ℕ}
    {bs : List (PartBlock α)} (h : ValidBlocksFrom k seen prevQ bs) :
    ValidBlocksRaw k seen prevQ bs := by
  induction bs generalizing seen prevQ with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨hd, _, hlt, hq, hrest⟩ := h
    exact ⟨hd, hlt, hq, ih hrest⟩

private theorem validBlocksRaw_mono_seen {k : ℕ} {seen₁ seen₂ : Finset α} {prevQ : ℕ}
    {bs : List (PartBlock α)} (hsub : seen₁ ⊆ seen₂)
    (h : ValidBlocksRaw k seen₂ prevQ bs) :
    ValidBlocksRaw k seen₁ prevQ bs := by
  induction bs generalizing seen₁ seen₂ prevQ with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨hd, hlt, hq, hrest⟩ := h
    exact ⟨hd.mono_right hsub, hlt, hq, ih (Finset.union_subset_union_right hsub) hrest⟩

private theorem validBlocksRaw_toFrom {k : ℕ} {seen : Finset α} {prevQ : ℕ}
    {bs : List (PartBlock α)} (h : ValidBlocksRaw k seen prevQ bs)
    (hpos : ∀ b ∈ bs, 0 < b.quota) :
    ValidBlocksFrom k seen prevQ bs := by
  induction bs generalizing seen prevQ with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨hd, hlt, hq, hrest⟩ := h
    exact ⟨hd, hpos b List.mem_cons_self, hlt, hq,
      ih hrest (fun x hx => hpos x (List.mem_cons_of_mem b hx))⟩

private theorem validBlocksRaw_of_append {k : ℕ} {seen : Finset α} {prevQ : ℕ}
    {pref suf : List (PartBlock α)} (h : ValidBlocksRaw k seen prevQ (pref ++ suf)) :
    ∃ seen', ValidBlocksRaw k seen' (lastQuotaFrom prevQ pref) suf := by
  induction pref generalizing seen prevQ with
  | nil => exact ⟨seen, h⟩
  | cons b rest ih => exact ih h.2.2.2

private theorem validBlocksRaw_dropZeroQuota {k : ℕ} {bs : List (PartBlock α)}
    (h : ValidBlocksRaw k ∅ 0 bs) :
    ValidBlocksFrom k ∅ 0 (dropZeroQuota PartBlock.quota bs) := by
  rcases dropZeroQuota_cases PartBlock.quota bs with
    ⟨hpos, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, hpos, hdrop⟩
  · exact hdrop.symm ▸ validBlocksRaw_toFrom h hpos
  · obtain ⟨seen', hz⟩ := validBlocksRaw_of_append h
    rw [hdrop]
    exact validBlocksRaw_toFrom
      (validBlocksRaw_mono_seen (Finset.empty_subset _) (hz0 ▸ hz.2.2.2)) hpos

private theorem validBlocksFrom_disjoint_seen {k : ℕ} {seen : Finset α} {prevQ : ℕ}
    {bs : List (PartBlock α)} (h : ValidBlocksFrom k seen prevQ bs) :
    Disjoint (blocksPages bs) seen := by
  induction bs generalizing seen prevQ with
  | nil => exact Finset.disjoint_empty_left seen
  | cons b bs ih =>
    obtain ⟨hd, _, _, _, hrest⟩ := h
    simp only [blocksPages, Finset.disjoint_union_left]
    exact ⟨hd, (ih hrest).mono_right Finset.subset_union_right⟩

private theorem validBlocksRaw_append_singleton {k : ℕ} {seen : Finset α} {prevQ : ℕ}
    {bs : List (PartBlock α)} {bnew : PartBlock α}
    (hbs : ValidBlocksRaw k seen prevQ bs)
    (hdisj : Disjoint bnew.pages (blocksPages bs ∪ seen))
    (hlt : bnew.quota < k)
    (hq : bnew.quota + 1 = bnew.pages.card + lastQuotaFrom prevQ bs) :
    ValidBlocksRaw k seen prevQ (bs ++ [bnew]) := by
  induction bs generalizing seen prevQ with
  | nil =>
    simp only [List.nil_append, ValidBlocksRaw, blocksPages, Finset.empty_union,
      lastQuotaFrom] at hdisj hq ⊢
    exact ⟨hdisj, hlt, hq, trivial⟩
  | cons b bs ih =>
    obtain ⟨hd, hblt, hbq, hrest⟩ := hbs
    simp only [List.cons_append, ValidBlocksRaw]
    refine ⟨hd, hblt, hbq, ih hrest ?_ hq⟩
    simp only [blocksPages] at hdisj
    exact hdisj.mono_right (by finset_card)

private theorem validLevelsRaw_append_singleton {k : ℕ} {seen prevMarks : Finset α}
    {lvs : List (PartLevel α)} {lvnew : PartLevel α}
    (hlvs : ValidLevelsRaw k seen prevMarks lvs)
    (hdisj : Disjoint lvnew.pages (levelsPages lvs ∪ seen))
    (hlt : lvnew.quota < k)
    (hq : lvnew.quota + 1 = lvnew.pages.card + (lastMarksFrom prevMarks lvs).card)
    (hsub : lvnew.marks ⊆ lvnew.pages ∪ lastMarksFrom prevMarks lvs)
    (hcard : lvnew.marks.card = lvnew.quota) :
    ValidLevelsRaw k seen prevMarks (lvs ++ [lvnew]) := by
  induction lvs generalizing seen prevMarks with
  | nil =>
    simp only [List.nil_append, ValidLevelsRaw, levelsPages, Finset.empty_union,
      lastMarksFrom] at hdisj hq hsub ⊢
    exact ⟨hdisj, hlt, hq, hsub, hcard, trivial⟩
  | cons lv rest ih =>
    obtain ⟨hd, hlt', hq', hsub', hcard', hrest⟩ := hlvs
    simp only [List.cons_append, ValidLevelsRaw]
    refine ⟨hd, hlt', hq', hsub', hcard', ih hrest ?_ hq hsub⟩
    simp only [levelsPages] at hdisj
    exact hdisj.mono_right (by finset_card)

/-! ### Behavioural Partition strategy -/

/-- Return `x` if `x ∈ M`, otherwise draw a uniformly random element from `M`. -/
private noncomputable def hitOrPick (M : Finset α) (x : α) : PMF α :=
  if x ∈ M then
    PMF.pure x
  else if hM : M.Nonempty then
    uniformOfFinset M hM
  else
    PMF.pure x

/-- Propagate removal of a single mark `e` upward across a suffix of levels, returning updated
levels (prior to `dropZeroQuota`) paired with the mark removed from the top of the suffix. -/
private noncomputable def propagateLevels :
    List (PartLevel α) → α → PMF (List (PartLevel α) × α)
  | [], e => PMF.pure ([], e)
  | lv :: rest, e_in =>
    (hitOrPick lv.marks e_in).bind fun e =>
      (propagateLevels rest e).map fun res =>
        (⟨lv.pages, lv.quota - 1, lv.marks.erase e⟩ :: res.1, res.2)

/-- Promote a page `p` from its intermediate level `S_j` to `top`, returning the updated levels
(prior to `dropZeroQuota`) paired with the mark removed from the top level. -/
private noncomputable def promoteLevels :
    List (PartLevel α) → α → PMF (List (PartLevel α) × α)
  | [], p => PMF.pure ([], p)
  | lv :: rest, p =>
    if p ∈ lv.pages then
      (hitOrPick lv.marks p).bind fun e =>
        (propagateLevels rest e).map fun res =>
          (⟨lv.pages.erase p, lv.quota - 1, lv.marks.erase e⟩ :: res.1, res.2)
    else
      (promoteLevels rest p).map fun res => (lv :: res.1, res.2)

/-- One-step randomized transition of the McGeoch–Sleator Partition algorithm for capacity `k`
on request `p`. -/
noncomputable def partitionStep (k : ℕ) (m : PartMem α) (p : α) : PMF (PartMem α) :=
  if p ∈ m.top then
    PMF.pure m
  else if p ∈ levelsPages m.levels then
    (promoteLevels m.levels p).map fun res =>
      ⟨dropZeroQuota PartLevel.quota res.1, insert p m.top⟩
  else if m.cache.card < k then
    PMF.pure ⟨m.levels, insert p m.top⟩
  else if hC : m.cache.Nonempty then
    (uniformOfFinset m.cache hC).map fun e =>
      ⟨dropZeroQuota PartLevel.quota (m.levels ++ [⟨m.top, k - 1, m.cache.erase e⟩]), {p}⟩
  else
    PMF.pure ⟨[], {p}⟩

private theorem mem_support_hitOrPick {M : Finset α} {x e : α} (hM : M.Nonempty)
    (he : e ∈ (hitOrPick M x).support) :
    e ∈ M ∧ (e = x ↔ x ∈ M) := by
  unfold hitOrPick at he
  by_cases hx : x ∈ M
  · simp only [hx, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at he
    subst he
    exact ⟨hx, by simp [hx]⟩
  · simp only [hx, ↓reduceIte, dite_eq_left hM, mem_support_uniformOfFinset_iff] at he
    exact ⟨he, ⟨fun h => absurd (h ▸ he) hx, fun h => absurd h hx⟩⟩

private theorem propagateLevels_spec {k : ℕ} {seen prevMarks : Finset α}
    {lvs : List (PartLevel α)} {e_in : α}
    (hlvs : ValidLevelsFrom k seen prevMarks lvs)
    (hprev : prevMarks ⊆ seen) (he_in : e_in ∈ prevMarks)
    {res : List (PartLevel α) × α} (hres : res ∈ (propagateLevels lvs e_in).support) :
    ValidLevelsRaw k seen (prevMarks.erase e_in) res.1 ∧
      levelsPages res.1 = levelsPages lvs ∧
      res.2 ∈ lastMarksFrom prevMarks lvs ∧
      lastMarksFrom (prevMarks.erase e_in) res.1 = (lastMarksFrom prevMarks lvs).erase res.2 ∧
      (res.2 = e_in ↔ e_in ∈ lastMarksFrom prevMarks lvs) := by
  induction lvs generalizing seen prevMarks e_in res with
  | nil =>
    simp only [propagateLevels, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨trivial, rfl, by simpa [lastMarksFrom] using he_in, rfl,
      by simp [lastMarksFrom, he_in]⟩
  | cons lv rest ih =>
    obtain ⟨hd, hqpos, hqlt, hqeq, hmsub, hmcard, hrest⟩ := hlvs
    simp only [propagateLevels, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
    obtain ⟨e, he_supp, res₁, hres₁, rfl⟩ := hres
    have hMne : lv.marks.Nonempty := Finset.card_pos.mp (hmcard ▸ hqpos)
    obtain ⟨heM, he_iff⟩ := mem_support_hitOrPick hMne he_supp
    have hlv_seen : lv.marks ⊆ lv.pages ∪ seen :=
      hmsub.trans (Finset.union_subset_union_right hprev)
    obtain ⟨hraw, hpages, hout_mem, hlast, hout_iff⟩ :=
      ih hrest hlv_seen heM hres₁
    have hsub' : lv.marks.erase e ⊆ lv.pages ∪ prevMarks.erase e_in := by
      intro x hx
      obtain ⟨hne, hxM⟩ := Finset.mem_erase.mp hx
      have hx' := hmsub hxM
      rcases Finset.mem_union.mp hx' with hxp | hxprev
      · exact Finset.mem_union_left _ hxp
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun hxe => ?_, hxprev⟩)
        subst hxe
        exact hne (he_iff.mpr hxM).symm
    refine ⟨⟨hd, ?_, ?_, hsub', ?_, hraw⟩, by simp [levelsPages, hpages],
      hout_mem, hlast, ?_⟩
    · dsimp only; omega
    · dsimp only
      have hpos : 0 < prevMarks.card := Finset.card_pos.mpr ⟨e_in, he_in⟩
      rw [Finset.card_erase_of_mem he_in]
      omega
    · dsimp only; rw [Finset.card_erase_of_mem heM, hmcard]
    · by_cases hinM : e_in ∈ lv.marks
      · have heeq : e = e_in := he_iff.mpr hinM
        simpa [heeq, lastMarksFrom] using hout_iff
      · have hnot_pages : e_in ∉ levelsPages rest := fun h =>
          Finset.disjoint_left.mp (validLevelsFrom_disjoint_seen hrest) h
            (Finset.mem_union_right _ (hprev he_in))
        have hnot_last : e_in ∉ lastMarksFrom lv.marks rest := fun h => by
          rcases Finset.mem_union.mp (validLevelsFrom_lastMarks_subset hrest h) with hp | hm
          · exact hnot_pages hp
          · exact hinM hm
        have hne_out : res₁.2 ≠ e_in := fun h => hnot_last (h ▸ hout_mem)
        simp [lastMarksFrom, hnot_last, hne_out]

private theorem promoteLevels_spec {k : ℕ} {seen prevMarks : Finset α}
    {lvs : List (PartLevel α)} {p : α}
    (hlvs : ValidLevelsFrom k seen prevMarks lvs)
    (hprev : prevMarks ⊆ seen) (hp_seen : p ∉ seen) (hp_lvs : p ∈ levelsPages lvs)
    {res : List (PartLevel α) × α} (hres : res ∈ (promoteLevels lvs p).support) :
    ValidLevelsRaw k seen prevMarks res.1 ∧
      levelsPages res.1 = (levelsPages lvs).erase p ∧
      res.2 ∈ lastMarksFrom prevMarks lvs ∧
      lastMarksFrom prevMarks res.1 = (lastMarksFrom prevMarks lvs).erase res.2 ∧
      (res.2 = p ↔ p ∈ lastMarksFrom prevMarks lvs) := by
  induction lvs generalizing seen prevMarks res with
  | nil => simp [levelsPages] at hp_lvs
  | cons lv rest ih =>
    obtain ⟨hd, hqpos, hqlt, hqeq, hmsub, hmcard, hrest⟩ := hlvs
    simp only [promoteLevels] at hres
    by_cases hp_lv : p ∈ lv.pages
    · simp only [hp_lv, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
      obtain ⟨e, he_supp, res₁, hres₁, rfl⟩ := hres
      have hMne : lv.marks.Nonempty := Finset.card_pos.mp (hmcard ▸ hqpos)
      obtain ⟨heM, he_iff⟩ := mem_support_hitOrPick hMne he_supp
      have hlv_seen : lv.marks ⊆ lv.pages ∪ seen :=
        hmsub.trans (Finset.union_subset_union_right hprev)
      obtain ⟨hraw, hpages, hout_mem, hlast, hout_iff⟩ :=
        propagateLevels_spec hrest hlv_seen heM hres₁
      have hsub' : lv.marks.erase e ⊆ lv.pages.erase p ∪ prevMarks := by
        intro x hx
        obtain ⟨hne, hxM⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_union.mp (hmsub hxM) with hxp | hxprev
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun hxp' => ?_, hxp⟩)
          subst hxp'
          exact hne (he_iff.mpr hxM).symm
        · exact Finset.mem_union_right _ hxprev
      have hp_rest : p ∉ levelsPages rest := fun h =>
        Finset.disjoint_left.mp (validLevelsFrom_disjoint_seen hrest) h
          (Finset.mem_union_left _ hp_lv)
      have hpages_eq : lv.pages.erase p ∪ levelsPages res₁.1 =
          (lv.pages ∪ levelsPages rest).erase p := by
        rw [hpages, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hp_rest]
      refine ⟨⟨hd.mono_left (Finset.erase_subset p lv.pages), ?_, ?_, hsub', ?_,
        validLevelsRaw_mono_seen (Finset.union_subset_union_left (Finset.erase_subset p lv.pages))
          hraw⟩,
        hpages_eq, hout_mem, hlast, ?_⟩
      · dsimp only; omega
      · dsimp only
        have hpos : 0 < lv.pages.card := Finset.card_pos.mpr ⟨p, hp_lv⟩
        rw [Finset.card_erase_of_mem hp_lv]
        omega
      · dsimp only; rw [Finset.card_erase_of_mem heM, hmcard]
      · by_cases hpM : p ∈ lv.marks
        · have heeq : e = p := he_iff.mpr hpM
          simpa [heeq, lastMarksFrom] using hout_iff
        · have hnot_last : p ∉ lastMarksFrom lv.marks rest := fun h => by
            rcases Finset.mem_union.mp (validLevelsFrom_lastMarks_subset hrest h) with h1 | h2
            · exact hp_rest h1
            · exact hpM h2
          have hne_out : res₁.2 ≠ p := fun h => hnot_last (h ▸ hout_mem)
          simp [lastMarksFrom, hnot_last, hne_out]
    · simp only [hp_lv, ↓reduceIte, PMF.mem_support_map_iff] at hres
      obtain ⟨res₁, hres₁, rfl⟩ := hres
      have hp_rest : p ∈ levelsPages rest :=
        (Finset.mem_union.mp hp_lvs).resolve_left hp_lv
      have hp_seen' : p ∉ lv.pages ∪ seen := by simp [hp_lv, hp_seen]
      have hlv_seen : lv.marks ⊆ lv.pages ∪ seen :=
        hmsub.trans (Finset.union_subset_union_right hprev)
      obtain ⟨hraw, hpages, hout_mem, hlast, hout_iff⟩ :=
        ih hrest hlv_seen hp_seen' hp_rest hres₁
      have hpages_eq : lv.pages ∪ levelsPages res₁.1 = (lv.pages ∪ levelsPages rest).erase p := by
        rw [hpages, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hp_lv]
      exact ⟨⟨hd, hqlt, hqeq, hmsub, hmcard, hraw⟩, hpages_eq, hout_mem, hlast, hout_iff⟩

/-- Initial controller memory `⟨[], s₀⟩` satisfies `ValidPartMem k` and projects to `s₀`. -/
private theorem validPartMem_init {k : ℕ} {s₀ : Finset α} (hs₀ : ValidCache k s₀) :
    ValidPartMem k ⟨[], s₀⟩ ∧ (⟨[], s₀⟩ : PartMem α).cache = s₀ :=
  ⟨⟨trivial, Finset.disjoint_empty_right _,
    by simpa [ValidCache, lastMarks, lastMarksFrom] using hs₀,
    fun h => absurd rfl h⟩, by simp [PartMem.cache, lastMarks, lastMarksFrom]⟩

/-- Every supported outcome of `partitionStep` preserves `ValidPartMem k` and projects to a
`ValidStep` of `Paging.problem α k`. -/
private theorem validPartMem_step {k : ℕ} (hk : 0 < k) {m : PartMem α} (p : α)
    (hm : ValidPartMem k m) {m' : PartMem α} (hm' : m' ∈ (partitionStep k m p).support) :
    ValidPartMem k m' ∧ ValidStep k m.cache p m'.cache := by
  dsimp only [partitionStep] at hm'
  have hcard_cache := validPartMem_cache_card hm
  have hle_k := validPartMem_validCache hm
  have hlast_sub : lastMarks m.levels ⊆ levelsPages m.levels := by
    simpa [lastMarks] using validLevelsFrom_lastMarks_subset hm.1
  have hdisj_top_last : Disjoint m.top (lastMarks m.levels) := hm.2.1.mono_right hlast_sub
  by_cases hp_top : p ∈ m.top
  · simp only [hp_top, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hm'
    subst hm'
    exact ⟨hm, validStep_hit hle_k (Finset.mem_union_left _ hp_top)⟩
  · simp only [hp_top, ↓reduceIte] at hm'
    by_cases hp_lvs : p ∈ levelsPages m.levels
    · simp only [hp_lvs, ↓reduceIte, PMF.mem_support_map_iff] at hm'
      obtain ⟨res, hres, rfl⟩ := hm'
      obtain ⟨hraw, hpages, hout_mem, hlast, hout_iff⟩ :=
        promoteLevels_spec hm.1 (Finset.empty_subset _) (Finset.notMem_empty p) hp_lvs hres
      have hdrop_valid := validLevelsRaw_dropZeroQuota hraw
      have hdrop_last : lastMarks (dropZeroQuota PartLevel.quota res.1) =
          (lastMarks m.levels).erase res.2 := by
        rw [lastMarks_dropZeroQuota res.1 (validLevelsRaw_marks_card hraw)]
        exact hlast
      have hdisj_new : Disjoint (insert p m.top)
          (levelsPages (dropZeroQuota PartLevel.quota res.1)) := by
        refine (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase p _,
          hm.2.1.mono_right (Finset.erase_subset p _)⟩).mono_right ?_
        rw [← hpages]
        exact levelsPages_dropZeroQuota_subset res.1
      have hm_ne : m.levels ≠ [] := by
        intro hempty
        simp [hempty, levelsPages] at hp_lvs
      have hsum_k : m.top.card + (lastMarks m.levels).card = k := hm.2.2.2 hm_ne
      have hsum_new : (insert p m.top).card +
          (lastMarks (dropZeroQuota PartLevel.quota res.1)).card = k := by
        have hout_last : res.2 ∈ lastMarks m.levels := hout_mem
        rw [hdrop_last, Finset.card_insert_of_notMem hp_top, Finset.card_erase_of_mem hout_last]
        have hpos : 0 < (lastMarks m.levels).card := Finset.card_pos.mpr ⟨res.2, hout_last⟩
        omega
      refine ⟨⟨hdrop_valid, hdisj_new, hsum_new.le, fun _ => hsum_new⟩, ?_⟩
      by_cases hp_cache : p ∈ m.cache
      · have hp_last : p ∈ lastMarks m.levels :=
          (Finset.mem_union.mp hp_cache).resolve_left hp_top
        have heq_p : res.2 = p := hout_iff.mpr hp_last
        have hcache_eq : (⟨dropZeroQuota PartLevel.quota res.1, insert p m.top⟩ : PartMem α).cache
            = m.cache := by
          simp only [PartMem.cache, hdrop_last, heq_p, Finset.insert_union]
          rw [← Finset.union_comm ((lastMarks m.levels).erase p) m.top, ← Finset.insert_union,
            Finset.insert_erase hp_last, Finset.union_comm]
        rw [hcache_eq]
        exact validStep_hit hle_k hp_cache
      · have hout_not_top : res.2 ∉ m.top :=
          Finset.disjoint_right.mp hdisj_top_last hout_mem
        have hcache_eq : (⟨dropZeroQuota PartLevel.quota res.1, insert p m.top⟩ : PartMem α).cache
            = insert p (m.cache.erase res.2) := by
          simp only [PartMem.cache, hdrop_last, Finset.insert_union, Finset.erase_union_distrib,
            Finset.erase_eq_of_notMem hout_not_top]
        rw [hcache_eq]
        exact validStep_replace hle_k hp_cache (Finset.mem_union_right _ hout_mem)
    · simp only [hp_lvs, ↓reduceIte] at hm'
      have hp_cache : p ∉ m.cache := fun h => by
        rcases Finset.mem_union.mp h with ht | hl
        · exact hp_top ht
        · exact hp_lvs (hlast_sub hl)
      by_cases hlt : m.cache.card < k
      · simp only [hlt, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hm'
        subst hm'
        have hnil : m.levels = [] := by
          by_contra hne
          have := hm.2.2.2 hne
          omega
        have hcache_eq : (⟨m.levels, insert p m.top⟩ : PartMem α).cache = insert p m.cache := by
          simp [PartMem.cache, Finset.insert_union]
        refine ⟨⟨hm.1, ?_, ?_, fun h => absurd hnil h⟩, ?_⟩
        · simp [hnil, levelsPages]
        · simp only [hnil, lastMarks, lastMarksFrom, Finset.card_empty, add_zero] at hcard_cache ⊢
          rw [Finset.card_insert_of_notMem hp_top]
          omega
        · rw [hcache_eq]
          exact validStep_insert hlt hp_cache
      · have hCcard : m.cache.card = k := le_antisymm hle_k (Nat.not_lt.mp hlt)
        have hCne : m.cache.Nonempty := Finset.card_pos.mp (hCcard ▸ hk)
        simp only [hlt, ↓reduceIte, dite_eq_left hCne, PMF.mem_support_map_iff,
          mem_support_uniformOfFinset_iff] at hm'
        obtain ⟨e, he_cache, rfl⟩ := hm'
        have hraw : ValidLevelsRaw k ∅ ∅ (m.levels ++ [⟨m.top, k - 1, m.cache.erase e⟩]) := by
          refine validLevelsRaw_append_singleton (validLevelsFrom_toRaw hm.1) ?_ (by dsimp; omega)
            ?_ ?_ ?_
          · simpa only [Finset.union_empty] using hm.2.1
          · dsimp only
            change k - 1 + 1 = m.top.card + (lastMarks m.levels).card
            rw [← hcard_cache, hCcard]
            omega
          · exact Finset.erase_subset e m.cache
          · dsimp only
            rw [Finset.card_erase_of_mem he_cache, hCcard]
        have hdrop_valid := validLevelsRaw_dropZeroQuota hraw
        have hdrop_last :
            lastMarks (dropZeroQuota PartLevel.quota
              (m.levels ++ [⟨m.top, k - 1, m.cache.erase e⟩])) = m.cache.erase e := by
          rw [lastMarks_dropZeroQuota _ (validLevelsRaw_marks_card hraw)]
          simp [lastMarks, lastMarksFrom_append, lastMarksFrom]
        have hdisj_new : Disjoint ({p} : Finset α)
            (levelsPages (dropZeroQuota PartLevel.quota
              (m.levels ++ [⟨m.top, k - 1, m.cache.erase e⟩]))) := by
          refine (Finset.disjoint_singleton_left.mpr ?_).mono_right
            (levelsPages_dropZeroQuota_subset _)
          rw [levelsPages_append]
          simp [levelsPages, hp_lvs, hp_top]
        have hsum_new : ({p} : Finset α).card +
            (lastMarks (dropZeroQuota PartLevel.quota
              (m.levels ++ [⟨m.top, k - 1, m.cache.erase e⟩]))).card = k := by
          rw [hdrop_last, Finset.card_singleton, Finset.card_erase_of_mem he_cache, hCcard]
          omega
        refine ⟨⟨hdrop_valid, hdisj_new, hsum_new.le, fun _ => hsum_new⟩, ?_⟩
        have hcache_eq : (⟨dropZeroQuota PartLevel.quota
            (m.levels ++ [⟨m.top, k - 1, m.cache.erase e⟩]), {p}⟩ : PartMem α).cache =
            insert p (m.cache.erase e) := by
          rw [PartMem.cache, hdrop_last, Finset.singleton_union]
        rw [hcache_eq]
        exact validStep_replace hle_k hp_cache he_cache

/-- **The McGeoch–Sleator Partition online strategy** ([McGeochSleator1991]) for
`Paging.problem α k` (`0 < k`), packaged as a `BehavioralStrategy`. -/
noncomputable abbrev partitionStrategy (k : ℕ) (hk : 0 < k) :
    BehavioralStrategy (problem α k) where
  Mem := PartMem α
  ValidMem := ValidPartMem k
  project m := m.cache
  init s₀ := ⟨[], s₀⟩
  step m p := partitionStep k m p
  valid_init hs₀ := by exact validPartMem_init hs₀
  valid_step p hm _ hm' := by exact validPartMem_step hk p hm hm'

/-- Single-step expected cost of `partitionStrategy` depends only on whether `p` is cached. -/
theorem stepExpectedCost_partitionStrategy {k : ℕ} (hk : 0 < k) (m : PartMem α) (p : α) :
    (partitionStrategy k hk).stepExpectedCost m p = if p ∈ m.cache then 0 else 1 := by
  simp only [BehavioralStrategy.stepExpectedCost, partitionStrategy, problem, stepCost]
  split_ifs <;> simp [PMF.tsum_coe]

/-! ### Deterministic tracker transition and exact rational expected cost -/

/-- Decrement the quota of every block in a suffix by `1`. -/
@[expose]
def decQuotas : List (PartBlock α) → List (PartBlock α)
  | [] => []
  | b :: bs => ⟨b.pages, b.quota - 1⟩ :: decQuotas bs

/-- Deterministic promotion of `p` from its intermediate block `S_j`, prior to `dropZeroQuota`. -/
@[expose]
def promoteBlocks : List (PartBlock α) → α → List (PartBlock α)
  | [], _ => []
  | b :: bs, p =>
    if p ∈ b.pages then
      ⟨b.pages.erase p, b.quota - 1⟩ :: decQuotas bs
    else
      b :: promoteBlocks bs p

/-- Deterministic transition of `PartTracker` on page request `p`. -/
@[expose]
def stepPartTracker (k : ℕ) (tr : PartTracker α) (p : α) : PartTracker α :=
  if p ∈ tr.top then
    tr
  else if p ∈ blocksPages tr.blocks then
    ⟨dropZeroQuota PartBlock.quota (promoteBlocks tr.blocks p), insert p tr.top⟩
  else if tr.top.card + lastQuota tr.blocks < k then
    ⟨tr.blocks, insert p tr.top⟩
  else
    ⟨dropZeroQuota PartBlock.quota (tr.blocks ++ [⟨tr.top, k - 1⟩]), {p}⟩

/-- Run `stepPartTracker` across a request sequence. -/
@[expose]
def runPartTracker (k : ℕ) (tr : PartTracker α) : List α → PartTracker α
  | [] => tr
  | p :: rs => runPartTracker k (stepPartTracker k tr p) rs

/-- Whether request `p` lies outside every block of `tr` (including `tr.top`), i.e., invokes the
outside-page rule (or warmup insertion). -/
@[expose]
def isOutsideReq (tr : PartTracker α) (p : α) : Bool :=
  decide (p ∉ tr.top ∧ p ∉ blocksPages tr.blocks)

/-- Total number of outside requests encountered from `tr` along `reqs`. -/
@[expose]
def outsideCount (k : ℕ) : PartTracker α → List α → ℕ
  | _, [] => 0
  | tr, p :: rs => (if isOutsideReq tr p then 1 else 0) + outsideCount k (stepPartTracker k tr p) rs

/-- Rational miss probability of `p` across the block list `bs` when `p ∉ top`. -/
@[expose]
def blocksMissProb (p : α) : List (PartBlock α) → ℚ
  | [] => 1
  | b :: bs =>
    if p ∈ b.pages then
      1 - tailHitProb (b :: bs)
    else
      blocksMissProb p bs

/-- Exact rational single-step expected fault cost of Partition from tracker `tr` on request `p`. -/
@[expose]
def stepPartCost (tr : PartTracker α) (p : α) : ℚ :=
  if p ∈ tr.top then 0 else blocksMissProb p tr.blocks

/-- Exact rational expected fault cost of Partition from tracker `tr` across `reqs`. -/
@[expose]
def partExpectedCost (k : ℕ) : PartTracker α → List α → ℚ
  | _, [] => 0
  | tr, p :: rs => stepPartCost tr p + partExpectedCost k (stepPartTracker k tr p) rs

omit [DecidableEq α] in
private theorem tailHitProb_nonneg (bs : List (PartBlock α)) : 0 ≤ tailHitProb bs := by
  induction bs with
  | nil => exact zero_le_one
  | cons b bs ih =>
    simp only [tailHitProb]
    exact mul_nonneg (by positivity) ih

omit [DecidableEq α] in
private theorem tailHitProb_le_one (bs : List (PartBlock α)) : tailHitProb bs ≤ 1 := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [tailHitProb]
    have hq : (b.quota : ℚ) / ((b.quota : ℚ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc (b.quota : ℚ) / ((b.quota : ℚ) + 1) * tailHitProb bs
        ≤ 1 * 1 := mul_le_mul hq ih (tailHitProb_nonneg bs) zero_le_one
      _ = 1 := one_mul 1

private theorem blocksMissProb_nonneg (p : α) (bs : List (PartBlock α)) :
    0 ≤ blocksMissProb p bs := by
  induction bs with
  | nil => exact zero_le_one
  | cons b bs ih =>
    simp only [blocksMissProb]
    split_ifs
    · linarith [tailHitProb_le_one (b :: bs)]
    · exact ih

theorem stepPartCost_nonneg (tr : PartTracker α) (p : α) : 0 ≤ stepPartCost tr p := by
  unfold stepPartCost
  split_ifs
  · exact le_rfl
  · exact blocksMissProb_nonneg p tr.blocks

theorem partExpectedCost_nonneg (k : ℕ) (tr : PartTracker α) (reqs : List α) :
    0 ≤ partExpectedCost k tr reqs := by
  induction reqs generalizing tr with
  | nil => exact le_rfl
  | cons p rs ih => exact add_nonneg (stepPartCost_nonneg tr p) (ih (stepPartTracker k tr p))

private theorem blocksPages_decQuotas (bs : List (PartBlock α)) :
    blocksPages (decQuotas bs) = blocksPages bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [decQuotas, blocksPages, ih]

private theorem validBlocksFrom_pos {k : ℕ} {seen : Finset α} {prevQ : ℕ}
    {bs : List (PartBlock α)} (hbs : ValidBlocksFrom k seen prevQ bs) :
    ∀ b ∈ bs, 0 < b.quota := by
  induction bs generalizing seen prevQ with
  | nil => intro _ hx; nomatch hx
  | cons c cs ih =>
    obtain ⟨_, hcpos, _, _, hcrest⟩ := hbs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hcpos
    · exact ih hcrest x hx'

omit [DecidableEq α] in
private theorem lastQuotaFrom_pos {prevQ : ℕ} {bs : List (PartBlock α)}
    (hprev : 0 < prevQ) (hpos : ∀ b ∈ bs, 0 < b.quota) :
    0 < lastQuotaFrom prevQ bs := by
  induction bs generalizing prevQ with
  | nil => exact hprev
  | cons b bs ih =>
    exact ih (hpos b List.mem_cons_self) (fun x hx => hpos x (List.mem_cons_of_mem b hx))

omit [DecidableEq α] in
private theorem lastQuotaFrom_decQuotas {prevQ : ℕ} {bs : List (PartBlock α)}
    (hbs : ∀ b ∈ bs, 0 < b.quota) :
    lastQuotaFrom (prevQ - 1) (decQuotas bs) = lastQuotaFrom prevQ bs - 1 := by
  induction bs generalizing prevQ with
  | nil => rfl
  | cons b bs ih =>
    exact ih (fun x hx => hbs x (List.mem_cons_of_mem b hx))

private theorem validBlocksRaw_decQuotas {k : ℕ} {seen : Finset α} {prevQ : ℕ}
    {bs : List (PartBlock α)} (h : ValidBlocksFrom k seen prevQ bs) (hprev : 0 < prevQ) :
    ValidBlocksRaw k seen (prevQ - 1) (decQuotas bs) := by
  induction bs generalizing seen prevQ with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨hd, hqpos, hqlt, hqeq, hrest⟩ := h
    refine ⟨hd, ?_, ?_, ih hrest hqpos⟩
    · dsimp only; omega
    · dsimp only; omega

private theorem promoteBlocks_spec {k : ℕ} {seen : Finset α} {prevQ : ℕ}
    {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocksFrom k seen prevQ bs) (hp_seen : p ∉ seen) (hp_bs : p ∈ blocksPages bs) :
    ValidBlocksRaw k seen prevQ (promoteBlocks bs p) ∧
      blocksPages (promoteBlocks bs p) = (blocksPages bs).erase p ∧
      0 < lastQuotaFrom prevQ bs ∧
      lastQuotaFrom prevQ (promoteBlocks bs p) = lastQuotaFrom prevQ bs - 1 := by
  induction bs generalizing seen prevQ with
  | nil => simp [blocksPages] at hp_bs
  | cons b bs ih =>
    obtain ⟨hd, hqpos, hqlt, hqeq, hrest⟩ := hbs
    simp only [promoteBlocks]
    by_cases hp_b : p ∈ b.pages
    · simp only [hp_b, ↓reduceIte]
      have hpos_rest := validBlocksFrom_pos hrest
      have hlast_pos := lastQuotaFrom_pos hqpos hpos_rest
      have hp_rest : p ∉ blocksPages bs := fun h =>
        Finset.disjoint_left.mp (validBlocksFrom_disjoint_seen hrest) h
          (Finset.mem_union_left _ hp_b)
      refine ⟨⟨hd.mono_left (Finset.erase_subset p b.pages), ?_, ?_,
        validBlocksRaw_mono_seen (Finset.union_subset_union_left (Finset.erase_subset p b.pages))
          (validBlocksRaw_decQuotas hrest hqpos)⟩, ?_, hlast_pos, ?_⟩
      · dsimp only; omega
      · dsimp only
        have hpos : 0 < b.pages.card := Finset.card_pos.mpr ⟨p, hp_b⟩
        rw [Finset.card_erase_of_mem hp_b]
        omega
      · simp only [blocksPages, blocksPages_decQuotas, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem hp_rest]
      · exact lastQuotaFrom_decQuotas hpos_rest
    · simp only [hp_b, ↓reduceIte]
      have hp_rest : p ∈ blocksPages bs :=
        (Finset.mem_union.mp hp_bs).resolve_left hp_b
      have hp_seen' : p ∉ b.pages ∪ seen := by simp [hp_b, hp_seen]
      obtain ⟨hraw, hpages, hlast_pos, hlast_eq⟩ := ih hrest hp_seen' hp_rest
      refine ⟨⟨hd, hqlt, hqeq, hraw⟩, ?_, hlast_pos, hlast_eq⟩
      simp only [blocksPages, hpages, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hp_b]

private theorem validBlocksRaw_append_top {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (hblocks : ValidBlocksFrom k ∅ 0 tr.blocks)
    (hdisj : Disjoint tr.top (blocksPages tr.blocks))
    (hsum : tr.top.card + lastQuota tr.blocks = k) :
    ValidBlocksRaw k ∅ 0 (tr.blocks ++ [⟨tr.top, k - 1⟩]) := by
  refine validBlocksRaw_append_singleton (validBlocksFrom_toRaw hblocks) ?_ (by dsimp; omega) ?_
  · simpa only [Finset.union_empty] using hdisj
  · change (k - 1) + 1 = tr.top.card + lastQuota tr.blocks
    omega

/-- `stepPartTracker` preserves `ValidPartTracker` when `0 < k`. -/
theorem validPartTracker_step {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (p : α) :
    ValidPartTracker k (stepPartTracker k tr p) := by
  obtain ⟨hblocks, hdisj, hsum_le, hfull⟩ := htr
  unfold stepPartTracker
  by_cases hp_top : p ∈ tr.top
  · simp only [hp_top, ↓reduceIte]
    exact ⟨hblocks, hdisj, hsum_le, hfull⟩
  · simp only [hp_top, ↓reduceIte]
    by_cases hp_bs : p ∈ blocksPages tr.blocks
    · simp only [hp_bs, ↓reduceIte]
      obtain ⟨hraw, hpages, hlast_pos, hlast_eq⟩ :=
        promoteBlocks_spec hblocks (Finset.notMem_empty p) hp_bs
      have hne : tr.blocks ≠ [] := by
        intro hempty
        simp [hempty, blocksPages] at hp_bs
      have hsum_eq : tr.top.card + lastQuota tr.blocks = k := hfull hne
      have hdisj' : Disjoint (insert p tr.top)
          (blocksPages (dropZeroQuota PartBlock.quota (promoteBlocks tr.blocks p))) := by
        refine (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase p _,
          hdisj.mono_right (Finset.erase_subset p _)⟩).mono_right ?_
        rw [← hpages]
        exact blocksPages_dropZeroQuota_subset _
      have hsum' : (insert p tr.top).card +
          lastQuota (dropZeroQuota PartBlock.quota (promoteBlocks tr.blocks p)) = k := by
        rw [lastQuota_dropZeroQuota, lastQuota, hlast_eq, Finset.card_insert_of_notMem hp_top]
        have hpos : 0 < lastQuota tr.blocks := hlast_pos
        change tr.top.card + 1 + (lastQuota tr.blocks - 1) = k
        omega
      exact ⟨validBlocksRaw_dropZeroQuota hraw, hdisj', hsum'.le, fun _ => hsum'⟩
    · simp only [hp_bs, ↓reduceIte]
      by_cases hlt : tr.top.card + lastQuota tr.blocks < k
      · simp only [hlt, ↓reduceIte]
        have hnil : tr.blocks = [] := by
          by_contra hne
          have := hfull hne
          omega
        refine ⟨hblocks, ?_, ?_, fun h => absurd hnil h⟩
        · simp [hnil, blocksPages]
        · simp only [hnil, lastQuota, lastQuotaFrom, add_zero] at hlt ⊢
          rw [Finset.card_insert_of_notMem hp_top]
          omega
      · simp only [hlt, ↓reduceIte]
        have hsum_eq : tr.top.card + lastQuota tr.blocks = k :=
          le_antisymm hsum_le (Nat.not_lt.mp hlt)
        have hraw := validBlocksRaw_append_top hk hblocks hdisj hsum_eq
        have hdisj' : Disjoint ({p} : Finset α)
            (blocksPages (dropZeroQuota PartBlock.quota (tr.blocks ++ [⟨tr.top, k - 1⟩]))) := by
          refine (Finset.disjoint_singleton_left.mpr ?_).mono_right
            (blocksPages_dropZeroQuota_subset _)
          rw [blocksPages_append]
          simp [blocksPages, hp_bs, hp_top]
        have hsum' : ({p} : Finset α).card +
            lastQuota (dropZeroQuota PartBlock.quota (tr.blocks ++ [⟨tr.top, k - 1⟩])) = k := by
          rw [lastQuota_dropZeroQuota, lastQuota, lastQuotaFrom_append]
          simp only [lastQuotaFrom, Finset.card_singleton]
          omega
        exact ⟨validBlocksRaw_dropZeroQuota hraw, hdisj', hsum'.le, fun _ => hsum'⟩

/-! ### Exact hierarchical mark distribution law (`partLaw`) -/

/-- Hierarchical uniform mark distribution on a block list starting from incoming marks `prev`. -/
private noncomputable def levelsLaw : List (PartBlock α) → Finset α → PMF (List (PartLevel α))
  | [], _ => PMF.pure []
  | b :: bs, prev =>
    let elig := b.pages ∪ prev
    let drawM : PMF (Finset α) :=
      if h : (elig.powersetCard b.quota).Nonempty then
        uniformOfFinset (elig.powersetCard b.quota) h
      else
        PMF.pure ∅
    drawM.bind fun M =>
      (levelsLaw bs M).map fun rest => ⟨b.pages, b.quota, M⟩ :: rest

/-- Exact controller-memory distribution associated with deterministic tracker `tr`. -/
noncomputable def partLaw (tr : PartTracker α) : PMF (PartMem α) :=
  (levelsLaw tr.blocks ∅).map fun lvs => ⟨lvs, tr.top⟩

theorem partLaw_initPartTracker (s₀ : Finset α) :
    partLaw (initPartTracker s₀) = PMF.pure ⟨[], s₀⟩ := by
  simp [partLaw, initPartTracker, levelsLaw]

private theorem levelsLaw_support_props {k : ℕ} {seen prev : Finset α}
    {bs : List (PartBlock α)} (hbs : ValidBlocksRaw k seen prev.card bs) (hprev : prev ⊆ seen)
    {lvs : List (PartLevel α)} (hlvs : lvs ∈ (levelsLaw bs prev).support) :
    lvs.map PartLevel.quota = bs.map PartBlock.quota ∧
      levelsPages lvs = blocksPages bs ∧
      (lastMarksFrom prev lvs).card = lastQuotaFrom prev.card bs ∧
      lastMarksFrom prev lvs ⊆ blocksPages bs ∪ prev := by
  induction bs generalizing seen prev lvs with
  | nil =>
    simp only [levelsLaw, PMF.support_pure, Set.mem_singleton_iff] at hlvs
    subst hlvs
    exact ⟨rfl, rfl, rfl, by simp [lastMarksFrom, blocksPages]⟩
  | cons b bs ih =>
    obtain ⟨hd, _, hqeq, hrest⟩ := hbs
    have hdisj : Disjoint b.pages prev := hd.mono_right hprev
    have helig_card : (b.pages ∪ prev).card = b.quota + 1 := by
      rw [Finset.card_union_of_disjoint hdisj]
      omega
    have hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by omega)
    simp only [levelsLaw, dite_eq_left hne, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      mem_support_uniformOfFinset_iff] at hlvs
    obtain ⟨M, hM, rest, hrest_supp, rfl⟩ := hlvs
    obtain ⟨hMsub, hMcard⟩ := Finset.mem_powersetCard.mp hM
    have hMseen : M ⊆ b.pages ∪ seen := hMsub.trans (Finset.union_subset_union_right hprev)
    obtain ⟨hmap, hpages, hlast_card, hlast_sub⟩ := ih (hMcard.symm ▸ hrest) hMseen hrest_supp
    refine ⟨by simp [hmap], by simp [levelsPages, blocksPages, hpages], by
      simpa [lastMarksFrom, lastQuotaFrom, hMcard] using hlast_card, ?_⟩
    simp only [lastMarksFrom, blocksPages]
    exact hlast_sub.trans (by finset_card)

private theorem hitOrPick_map_erase {M : Finset α} {x : α} :
    (hitOrPick M x).map (fun e => M.erase e) =
      if x ∈ M then PMF.pure (M.erase x) else uniformErase M := by
  unfold hitOrPick uniformErase
  by_cases hx : x ∈ M
  · simp [hx]
  · by_cases hM : M.Nonempty
    · simp [hx, hM]
    · have hMe : M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM
      simp [hMe]

private theorem uniformOfFinset_bind_hitOrPick_propagate {seen prev pages' elig' : Finset α}
    {b : PartBlock α} {bs : List (PartBlock α)} {x : α}
    (hqpos : 0 < b.quota) (helig_card : (b.pages ∪ prev).card = b.quota + 1)
    (hprev : prev ⊆ seen) (hx_elig : x ∈ b.pages ∪ prev)
    (herase_elig : (b.pages ∪ prev).erase x = elig')
    (hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty)
    (hne' : (elig'.powersetCard (b.quota - 1)).Nonempty)
    (hprop : ∀ M, M ⊆ b.pages ∪ seen → M.card = b.quota → ∀ e ∈ M,
      (levelsLaw bs M).bind (fun rest => (propagateLevels rest e).map Prod.fst) =
        levelsLaw (decQuotas bs) (M.erase e)) :
    (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).bind (fun M =>
      (levelsLaw bs M).bind fun rest =>
        ((hitOrPick M x).bind fun e =>
          (propagateLevels rest e).map fun res =>
            (⟨pages', b.quota - 1, M.erase e⟩ :: res.1, res.2)).map Prod.fst) =
    (uniformOfFinset (elig'.powersetCard (b.quota - 1)) hne').bind fun M' =>
      (levelsLaw (decQuotas bs) M').map fun rest' => ⟨pages', b.quota - 1, M'⟩ :: rest' := by
  have hstep :
      (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).bind (fun M =>
        (levelsLaw bs M).bind fun rest =>
          ((hitOrPick M x).bind fun e =>
            (propagateLevels rest e).map fun res =>
              (⟨pages', b.quota - 1, M.erase e⟩ :: res.1, res.2)).map Prod.fst) =
      (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).bind (fun M =>
        (hitOrPick M x).bind fun e =>
          (levelsLaw (decQuotas bs) (M.erase e)).map fun rest' =>
            ⟨pages', b.quota - 1, M.erase e⟩ :: rest') := by
    refine bind_congr_on_support _ _ _ fun M hM => ?_
    rw [mem_support_uniformOfFinset_iff] at hM
    obtain ⟨hMsub, hMcard⟩ := Finset.mem_powersetCard.mp hM
    have hMne : M.Nonempty := Finset.card_pos.mp (hMcard ▸ hqpos)
    have hMseen : M ⊆ b.pages ∪ seen := hMsub.trans (Finset.union_subset_union_right hprev)
    have hcomm :
        ((levelsLaw bs M).bind fun rest =>
          ((hitOrPick M x).bind fun e =>
            (propagateLevels rest e).map fun res =>
              (⟨pages', b.quota - 1, M.erase e⟩ :: res.1, res.2)).map Prod.fst) =
        ((hitOrPick M x).bind fun e =>
          ((levelsLaw bs M).bind fun rest =>
            (propagateLevels rest e).map Prod.fst).map fun rest' =>
              ⟨pages', b.quota - 1, M.erase e⟩ :: rest') := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [PMF.bind_comm]
    rw [hcomm]
    refine bind_congr_on_support _ _ _ fun e he => ?_
    rw [hprop M hMseen hMcard e (mem_support_hitOrPick hMne he).1]
  rw [hstep]
  have hcollapse :
      ((uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).bind fun M =>
        (hitOrPick M x).bind fun e =>
          (levelsLaw (decQuotas bs) (M.erase e)).map fun rest' =>
            ⟨pages', b.quota - 1, M.erase e⟩ :: rest') =
      ((uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).bind fun M =>
        if x ∈ M then PMF.pure (M.erase x) else uniformErase M).bind fun M' =>
          (levelsLaw (decQuotas bs) M').map fun rest' =>
            ⟨pages', b.quota - 1, M'⟩ :: rest' := by
    rw [PMF.bind_bind]
    refine bind_congr_on_support _ _ _ fun M _ => ?_
    rw [← hitOrPick_map_erase, PMF.bind_map]
    rfl
  rw [hcollapse, uniformOfFinset_powersetCard_hitOrErase hx_elig hqpos (by omega : b.quota ≤ _)]
  congr 1
  simp only [herase_elig]

private theorem levelsLaw_bind_propagate {k : ℕ} {seen prev : Finset α}
    {bs : List (PartBlock α)} {x : α}
    (hbs : ValidBlocksFrom k seen prev.card bs) (hprev : prev ⊆ seen) (hx : x ∈ prev) :
    (levelsLaw bs prev).bind (fun lvs => (propagateLevels lvs x).map Prod.fst) =
      levelsLaw (decQuotas bs) (prev.erase x) := by
  induction bs generalizing seen prev x with
  | nil => simp [levelsLaw, decQuotas, propagateLevels]
  | cons b bs ih =>
    obtain ⟨hd, hqpos, _, hqeq, hrest⟩ := hbs
    have hdisj : Disjoint b.pages prev := hd.mono_right hprev
    have helig_card : (b.pages ∪ prev).card = b.quota + 1 := by
      rw [Finset.card_union_of_disjoint hdisj]
      omega
    have hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by omega)
    have hx_elig : x ∈ b.pages ∪ prev := Finset.mem_union_right _ hx
    have hx_not_pages : x ∉ b.pages := Finset.disjoint_right.mp hdisj hx
    have herase_elig : (b.pages ∪ prev).erase x = b.pages ∪ prev.erase x := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hx_not_pages]
    have hne' : ((b.pages ∪ prev.erase x).powersetCard (b.quota - 1)).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by
        rw [← herase_elig, Finset.card_erase_of_mem hx_elig]; omega)
    simp only [levelsLaw, decQuotas, dite_eq_left hne, dite_eq_left hne', PMF.bind_bind,
      PMF.bind_map, Function.comp_def, propagateLevels]
    exact uniformOfFinset_bind_hitOrPick_propagate hqpos helig_card hprev hx_elig herase_elig
      hne hne' fun M hMseen hMcard e heM => ih (hMcard.symm ▸ hrest) hMseen heM

private theorem levelsLaw_bind_promote {k : ℕ} {seen prev : Finset α}
    {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocksFrom k seen prev.card bs) (hprev : prev ⊆ seen)
    (hp_seen : p ∉ seen) (hp_bs : p ∈ blocksPages bs) :
    (levelsLaw bs prev).bind (fun lvs => (promoteLevels lvs p).map Prod.fst) =
      levelsLaw (promoteBlocks bs p) prev := by
  induction bs generalizing seen prev with
  | nil => simp [blocksPages] at hp_bs
  | cons b bs ih =>
    obtain ⟨hd, hqpos, _, hqeq, hrest⟩ := hbs
    have hdisj : Disjoint b.pages prev := hd.mono_right hprev
    have helig_card : (b.pages ∪ prev).card = b.quota + 1 := by
      rw [Finset.card_union_of_disjoint hdisj]
      omega
    have hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by omega)
    by_cases hp_b : p ∈ b.pages
    · have hp_elig : p ∈ b.pages ∪ prev := Finset.mem_union_left _ hp_b
      have hp_not_prev : p ∉ prev := fun h => hp_seen (hprev h)
      have herase_elig : (b.pages ∪ prev).erase p = b.pages.erase p ∪ prev := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hp_not_prev]
      have hne' : ((b.pages.erase p ∪ prev).powersetCard (b.quota - 1)).Nonempty :=
        Finset.powersetCard_nonempty.mpr (by
          rw [← herase_elig, Finset.card_erase_of_mem hp_elig]; omega)
      simp only [promoteBlocks, hp_b, ↓reduceIte, levelsLaw, dite_eq_left hne, dite_eq_left hne',
        PMF.bind_bind, PMF.bind_map, Function.comp_def, promoteLevels]
      exact uniformOfFinset_bind_hitOrPick_propagate hqpos helig_card hprev hp_elig herase_elig
        hne hne' fun M hMseen hMcard e heM =>
          levelsLaw_bind_propagate (hMcard.symm ▸ hrest) hMseen heM
    · have hp_rest : p ∈ blocksPages bs := (Finset.mem_union.mp hp_bs).resolve_left hp_b
      have hp_seen' : p ∉ b.pages ∪ seen := by simp [hp_b, hp_seen]
      simp only [promoteBlocks, hp_b, ↓reduceIte, levelsLaw, dite_eq_left hne, PMF.bind_bind,
        PMF.bind_map, Function.comp_def, promoteLevels]
      refine bind_congr_on_support _ _ _ fun M hM => ?_
      rw [mem_support_uniformOfFinset_iff] at hM
      obtain ⟨hMsub, hMcard⟩ := Finset.mem_powersetCard.mp hM
      have hMseen : M ⊆ b.pages ∪ seen := hMsub.trans (Finset.union_subset_union_right hprev)
      have hih := ih (hMcard.symm ▸ hrest) hMseen hp_seen' hp_rest
      have hmap :
          ((levelsLaw bs M).bind fun rest =>
            ((promoteLevels rest p).map fun res => (⟨b.pages, b.quota, M⟩ :: res.1, res.2)).map
              Prod.fst) =
          ((levelsLaw bs M).bind fun rest => (promoteLevels rest p).map Prod.fst).map
            fun rest' => ⟨b.pages, b.quota, M⟩ :: rest' := by
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [hmap, hih]

private theorem levelsLaw_map_dropZeroQuota_of_any {k : ℕ} {seen prev : Finset α}
    {bs : List (PartBlock α)} (hbs : ValidBlocksRaw k seen prev.card bs) (hprev : prev ⊆ seen)
    (hzero : bs.any (fun b => decide (b.quota = 0)) = true) :
    (levelsLaw bs prev).map (dropZeroQuota PartLevel.quota) =
      levelsLaw (dropZeroQuota PartBlock.quota bs) ∅ := by
  induction bs generalizing seen prev with
  | nil => simp at hzero
  | cons b bs ih =>
    obtain ⟨hd, _, hqeq, hrest⟩ := hbs
    have hdisj : Disjoint b.pages prev := hd.mono_right hprev
    have helig_card : (b.pages ∪ prev).card = b.quota + 1 := by
      rw [Finset.card_union_of_disjoint hdisj]
      omega
    have hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by omega)
    simp only [dropZeroQuota, levelsLaw, dite_eq_left hne, PMF.map_bind, PMF.map_comp]
    by_cases hr : bs.any (fun x => decide (x.quota = 0)) = true
    · simp only [hr, ↓reduceIte]
      have hconst : ∀ M ∈ (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).support,
          (levelsLaw bs M).map (dropZeroQuota PartLevel.quota ∘
            fun rest => ⟨b.pages, b.quota, M⟩ :: rest) =
          levelsLaw (dropZeroQuota PartBlock.quota bs) ∅ := by
        intro M hM
        rw [mem_support_uniformOfFinset_iff] at hM
        obtain ⟨hMsub, hMcard⟩ := Finset.mem_powersetCard.mp hM
        have hMseen : M ⊆ b.pages ∪ seen := hMsub.trans (Finset.union_subset_union_right hprev)
        have hcongr :
            (levelsLaw bs M).map (dropZeroQuota PartLevel.quota ∘
              fun rest => ⟨b.pages, b.quota, M⟩ :: rest) =
            (levelsLaw bs M).map (dropZeroQuota PartLevel.quota) := by
          rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
          refine bind_congr_on_support _ _ _ fun rest hrest_supp => ?_
          have hqmap := (levelsLaw_support_props (hMcard.symm ▸ hrest) hMseen hrest_supp).1
          have hr_lvs : rest.any (fun lv => decide (lv.quota = 0)) = true := by
            rw [dropZeroQuota_any_eq hqmap, hr]
          simp [Function.comp_apply, dropZeroQuota, hr_lvs]
        rw [hcongr]
        exact ih (hMcard.symm ▸ hrest) hMseen hr
      rw [bind_congr_on_support _ _
        (fun _ => levelsLaw (dropZeroQuota PartBlock.quota bs) ∅) hconst]
      simp [PMF.bind_const]
    · have hr' : bs.any (fun x => decide (x.quota = 0)) = false := Bool.eq_false_iff.mpr hr
      have hb0 : b.quota = 0 := dropZeroQuota_head_zero hzero hr'
      simp only [hr', Bool.false_eq_true, hb0, ↓reduceIte]
      have hpure : uniformOfFinset ((b.pages ∪ prev).powersetCard 0)
          (by simp) = PMF.pure ∅ := by
        ext M
        by_cases hM : M = ∅ <;> simp [Finset.powersetCard_zero, uniformOfFinset_apply, hM,
          PMF.pure_apply]
      rw [hpure, PMF.pure_bind, ← PMF.bind_pure_comp]
      conv_rhs => rw [← PMF.bind_pure (levelsLaw bs ∅)]
      refine bind_congr_on_support _ _ _ fun rest hrest_supp => ?_
      have hqmap := (levelsLaw_support_props (by simpa [hb0] using hrest) (Finset.empty_subset _)
        hrest_supp).1
      have hr_lvs : rest.any (fun lv => decide (lv.quota = 0)) = false := by
        rw [dropZeroQuota_any_eq hqmap, hr']
      simp [Function.comp_apply, dropZeroQuota, hr_lvs]

private theorem levelsLaw_map_dropZeroQuota {k : ℕ} {bs : List (PartBlock α)}
    (hbs : ValidBlocksRaw k ∅ 0 bs) :
    (levelsLaw bs ∅).map (dropZeroQuota PartLevel.quota) =
      levelsLaw (dropZeroQuota PartBlock.quota bs) ∅ := by
  by_cases hzero : bs.any (fun b => decide (b.quota = 0)) = true
  · exact levelsLaw_map_dropZeroQuota_of_any hbs (Finset.empty_subset _) hzero
  · have hpos := forall_pos_of_any_zero_eq_false (Bool.eq_false_iff.mpr hzero)
    rw [dropZeroQuota_eq_self hpos, ← PMF.bind_pure_comp]
    conv_rhs => rw [← PMF.bind_pure (levelsLaw bs ∅)]
    refine bind_congr_on_support _ _ _ fun lvs hlvs => ?_
    have hqmap := (levelsLaw_support_props hbs (Finset.empty_subset _) hlvs).1
    have hno : lvs.any (fun lv => decide (lv.quota = 0)) = false := by
      rw [dropZeroQuota_any_eq hqmap]
      exact Bool.eq_false_iff.mpr hzero
    simp [Function.comp_apply, dropZeroQuota_eq_self (forall_pos_of_any_zero_eq_false hno)]

private theorem levelsLaw_append_singleton (bs : List (PartBlock α)) (bnew : PartBlock α)
    (prev : Finset α) :
    levelsLaw (bs ++ [bnew]) prev =
      (levelsLaw bs prev).bind fun lvs =>
        let elig := bnew.pages ∪ lastMarksFrom prev lvs
        let drawM : PMF (Finset α) :=
          if h : (elig.powersetCard bnew.quota).Nonempty then
            uniformOfFinset (elig.powersetCard bnew.quota) h
          else
            PMF.pure ∅
        drawM.map fun M => lvs ++ [⟨bnew.pages, bnew.quota, M⟩] := by
  induction bs generalizing prev with
  | nil =>
    simp only [List.nil_append, levelsLaw, PMF.pure_bind, lastMarksFrom, PMF.pure_map]
    rfl
  | cons b bs ih =>
    simp only [List.cons_append, levelsLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      lastMarksFrom]
    refine congrArg (PMF.bind _) (funext fun M => ?_)
    rw [ih M, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun lvs => ?_)
    simp only [PMF.map_comp, Function.comp_def]
    rfl

/-- **Exact distribution invariant of McGeoch–Sleator Partition.** Stepping `partLaw tr` by
`partitionStep` on any request `p` yields `partLaw (stepPartTracker k tr p)`. -/
theorem partLaw_bind_partitionStep {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (p : α) :
    (partLaw tr).bind (fun m => partitionStep k m p) = partLaw (stepPartTracker k tr p) := by
  obtain ⟨hblocks, hdisj, hsum_le, hfull⟩ := htr
  by_cases hp_top : p ∈ tr.top
  · simp only [stepPartTracker, hp_top, ↓reduceIte, partLaw]
    rw [PMF.bind_map]
    conv_rhs => rw [← PMF.bind_pure_comp]
    refine bind_congr_on_support _ _ _ fun lvs _ => ?_
    simp [Function.comp_apply, partitionStep, hp_top]
  · by_cases hp_bs : p ∈ blocksPages tr.blocks
    · simp only [stepPartTracker, hp_top, hp_bs, ↓reduceIte, partLaw, PMF.bind_map,
        Function.comp_def]
      have h1 :
          ((levelsLaw tr.blocks ∅).bind fun lvs =>
            partitionStep k ⟨lvs, tr.top⟩ p) =
          (((levelsLaw tr.blocks ∅).bind fun lvs =>
            (promoteLevels lvs p).map Prod.fst).map (dropZeroQuota PartLevel.quota)).map
              fun lvs' => ⟨lvs', insert p tr.top⟩ := by
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine bind_congr_on_support _ _ _ fun lvs hlvs => ?_
        have hpages := (levelsLaw_support_props (validBlocksFrom_toRaw hblocks)
          (Finset.empty_subset _) hlvs).2.1
        simp only [partitionStep, hp_top, hpages, hp_bs, ↓reduceIte]
      rw [h1, levelsLaw_bind_promote hblocks (Finset.empty_subset _) (Finset.notMem_empty p) hp_bs]
      obtain ⟨hraw, _, _, _⟩ := promoteBlocks_spec hblocks (Finset.notMem_empty p) hp_bs
      rw [levelsLaw_map_dropZeroQuota hraw]
    · by_cases hlt : tr.top.card + lastQuota tr.blocks < k
      · simp only [stepPartTracker, hp_top, hp_bs, hlt, ↓reduceIte, partLaw]
        rw [PMF.bind_map]
        conv_rhs => rw [← PMF.bind_pure_comp]
        refine bind_congr_on_support _ _ _ fun lvs hlvs => ?_
        obtain ⟨_, hpages, hlast_card, hlast_sub⟩ :=
          levelsLaw_support_props (validBlocksFrom_toRaw hblocks) (Finset.empty_subset _) hlvs
        have hdisj_lvs : Disjoint tr.top (lastMarks lvs) :=
          hdisj.mono_right (by simpa [lastMarks] using hlast_sub)
        have hccard : (⟨lvs, tr.top⟩ : PartMem α).cache.card =
            tr.top.card + lastQuota tr.blocks := by
          change (tr.top ∪ lastMarks lvs).card = tr.top.card + lastQuota tr.blocks
          rw [Finset.card_union_of_disjoint hdisj_lvs, lastMarks, hlast_card, Finset.card_empty]
          rfl
        simp [Function.comp_apply, partitionStep, hp_top, hpages, hp_bs, hccard, hlt]
      · simp only [stepPartTracker, hp_top, hp_bs, hlt, ↓reduceIte, partLaw, PMF.bind_map,
          Function.comp_def]
        have hsum_eq : tr.top.card + lastQuota tr.blocks = k :=
          le_antisymm hsum_le (Nat.not_lt.mp hlt)
        have hraw := validBlocksRaw_append_top hk hblocks hdisj hsum_eq
        rw [← levelsLaw_map_dropZeroQuota hraw, levelsLaw_append_singleton, PMF.map_comp,
          PMF.map_bind]
        refine bind_congr_on_support _ _ _ fun lvs hlvs => ?_
        obtain ⟨_, hpages, hlast_card, hlast_sub⟩ :=
          levelsLaw_support_props (validBlocksFrom_toRaw hblocks) (Finset.empty_subset _) hlvs
        have hdisj_lvs : Disjoint tr.top (lastMarks lvs) :=
          hdisj.mono_right (by simpa [lastMarks] using hlast_sub)
        have hccard : (⟨lvs, tr.top⟩ : PartMem α).cache.card = k := by
          change (tr.top ∪ lastMarks lvs).card = k
          rw [Finset.card_union_of_disjoint hdisj_lvs, lastMarks, hlast_card, Finset.card_empty]
          exact hsum_eq
        have hCne : (⟨lvs, tr.top⟩ : PartMem α).cache.Nonempty :=
          Finset.card_pos.mp (hccard ▸ hk)
        have hne_pc : ((tr.top ∪ lastMarksFrom ∅ lvs).powersetCard (k - 1)).Nonempty :=
          Finset.powersetCard_nonempty.mpr (by
            change (⟨lvs, tr.top⟩ : PartMem α).cache.card ≥ k - 1; omega)
        simp only [partitionStep, hp_top, hpages, hp_bs, hccard, lt_irrefl, ↓reduceIte,
          dite_eq_left hCne, dite_eq_left hne_pc, PMF.map_comp, Function.comp_def]
        have herase := uniformOfFinset_powersetCard_sub_one hk hccard
        have hfun : (fun e : α => (⟨dropZeroQuota PartLevel.quota
            (lvs ++ [⟨tr.top, k - 1, (⟨lvs, tr.top⟩ : PartMem α).cache.erase e⟩]), {p}⟩ :
              PartMem α)) =
            (fun M : Finset α => (⟨dropZeroQuota PartLevel.quota
              (lvs ++ [⟨tr.top, k - 1, M⟩]), {p}⟩ : PartMem α)) ∘
            (fun e : α => (⟨lvs, tr.top⟩ : PartMem α).cache.erase e) := rfl
        rw [hfun, ← PMF.map_comp, herase]
        rfl

/-! ### Exact rational single-step and multi-step expected cost -/

private theorem sum_uniform_powersetCard_mem {S : Finset α} {p : α} {q : ℕ}
    (hp : p ∈ S) (hcard : S.card = q + 1) :
    (∑' M, uniformOfFinset (S.powersetCard q) (Finset.powersetCard_nonempty.mpr (by omega)) M *
        if p ∈ M then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal ((q : ℝ) / ((q : ℝ) + 1)) := by
  have hne : (S.powersetCard q).Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  have htot :
      (∑' M, uniformOfFinset (S.powersetCard q) hne M * if p ∈ M then (1 : ℝ≥0∞) else 0) +
      (∑' M, uniformOfFinset (S.powersetCard q) hne M * if p ∉ M then (1 : ℝ≥0∞) else 0) = 1 := by
    rw [← tsum_add]
    have h1 : ∀ M,
        uniformOfFinset (S.powersetCard q) hne M * (if p ∈ M then (1 : ℝ≥0∞) else 0) +
        uniformOfFinset (S.powersetCard q) hne M * (if p ∉ M then (1 : ℝ≥0∞) else 0) =
        uniformOfFinset (S.powersetCard q) hne M := fun M => by
      by_cases hpM : p ∈ M <;> simp [hpM]
    simp_rw [h1]
    exact (uniformOfFinset _ hne).tsum_coe
  have hnotmem :
      (∑' M, uniformOfFinset (S.powersetCard q) hne M * if p ∉ M then (1 : ℝ≥0∞) else 0) =
        ((q + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hind :
        (∑' M, uniformOfFinset (S.powersetCard q) hne M * if p ∉ M then (1 : ℝ≥0∞) else 0) =
          (uniformOfFinset (S.powersetCard q) hne).toOuterMeasure {M | p ∉ M} := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun M => by by_cases hpM : p ∈ M <;> simp [hpM]
    rw [hind, toOuterMeasure_uniformOfFinset_powersetCard_notMem hp (by omega), hcard]
    simp
  have hfin : ((q + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [ENNReal.inv_eq_top]
  rw [hnotmem] at htot
  rw [ENNReal.eq_sub_of_add_eq hfin htot]
  have hq1pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hsub_real : (1 : ℝ) - ((q : ℝ) + 1)⁻¹ = (q : ℝ) / ((q : ℝ) + 1) := by
    field_simp [hq1pos.ne']
    ring
  rw [← hsub_real, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos hq1pos]
  norm_cast

/-- One-level hit-probability step: given `p ∈ b.pages ∪ prev` and `p ∉ blocksPages bs`,
the probability that `p` remains in `lastMarksFrom prev lvs` across `b :: bs` is
`tailHitProb (b :: bs)`, assuming the tail hit-probability formula for `bs`. -/
private theorem toOuterMeasure_levelsLaw_mem_cons {k : ℕ} {seen prev : Finset α}
    {b : PartBlock α} {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocksFrom k seen prev.card (b :: bs)) (hprev : prev ⊆ seen)
    (hp_elig : p ∈ b.pages ∪ prev) (hp_not_bs : p ∉ blocksPages bs)
    (hrec : ∀ M : Finset α, M ⊆ b.pages ∪ seen → M.card = b.quota → p ∈ M →
      (∑' rest, levelsLaw bs M rest *
          if p ∈ lastMarksFrom M rest then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal (tailHitProb bs)) :
    (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota)
          (Finset.powersetCard_nonempty.mpr (by
            have := Finset.card_union_of_disjoint (hbs.1.mono_right hprev)
            have := hbs.2.2.2.1
            omega)) M *
        ∑' rest, levelsLaw bs M rest *
          if p ∈ lastMarksFrom M rest then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (tailHitProb (b :: bs)) := by
  obtain ⟨hd, _, _, hqeq, hrest⟩ := hbs
  have hdisj : Disjoint b.pages prev := hd.mono_right hprev
  have helig_card : (b.pages ∪ prev).card = b.quota + 1 := by
    rw [Finset.card_union_of_disjoint hdisj]
    omega
  have hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by omega)
  have hinner : ∀ M ∈ (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).support,
      (∑' rest, levelsLaw bs M rest *
          if p ∈ lastMarksFrom M rest then (1 : ℝ≥0∞) else 0) =
        if p ∈ M then ENNReal.ofReal (tailHitProb bs) else 0 := by
    intro M hM
    rw [mem_support_uniformOfFinset_iff] at hM
    obtain ⟨hMsub, hMcard⟩ := Finset.mem_powersetCard.mp hM
    have hMseen : M ⊆ b.pages ∪ seen := hMsub.trans (Finset.union_subset_union_right hprev)
    by_cases hpM : p ∈ M
    · simp only [hpM, ↓reduceIte]
      exact hrec M hMseen hMcard hpM
    · simp only [hpM, ↓reduceIte, tsum_eq_zero_iff]
      intro rest
      by_cases hrest_supp : rest ∈ (levelsLaw bs M).support
      · have hsub := (levelsLaw_support_props (validBlocksFrom_toRaw (hMcard.symm ▸ hrest))
          hMseen hrest_supp).2.2.2
        have hp_not_last : p ∉ lastMarksFrom M rest := fun h => by
          rcases Finset.mem_union.mp (hsub h) with h1 | h2
          · exact hp_not_bs h1
          · exact hpM h2
        simp [hp_not_last]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hrest_supp, zero_mul]
  have hsum_eq :
      (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
          ∑' rest, levelsLaw bs M rest *
            if p ∈ lastMarksFrom M rest then (1 : ℝ≥0∞) else 0) =
      (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
          if p ∈ M then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (tailHitProb bs) := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun M => ?_
    by_cases hM : M ∈ (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).support
    · rw [hinner M hM]
      by_cases hpM : p ∈ M <;> simp [hpM]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hM, zero_mul, zero_mul, zero_mul]
  rw [hsum_eq, sum_uniform_powersetCard_mem hp_elig helig_card,
    ← ENNReal.ofReal_mul (by positivity)]
  simp [tailHitProb]

private theorem toOuterMeasure_levelsLaw_mem_of_mem_prev {k : ℕ} {seen prev : Finset α}
    {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocksFrom k seen prev.card bs) (hprev : prev ⊆ seen) (hp : p ∈ prev) :
    (∑' lvs, levelsLaw bs prev lvs *
        if p ∈ lastMarksFrom prev lvs then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (tailHitProb bs) := by
  induction bs generalizing seen prev with
  | nil =>
    rw [levelsLaw, tsum_pure_mul]
    simp [lastMarksFrom, hp, tailHitProb]
  | cons b bs ih =>
    have hdisj : Disjoint b.pages prev := hbs.1.mono_right hprev
    have helig_card : (b.pages ∪ prev).card = b.quota + 1 := by
      rw [Finset.card_union_of_disjoint hdisj]
      have := hbs.2.2.2.1
      omega
    have hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by omega)
    simp only [levelsLaw, dite_eq_left hne, tsum_bind_mul, tsum_map_mul]
    have hclean :
        (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
            ∑' rest, levelsLaw bs M rest *
              if p ∈ lastMarksFrom prev (⟨b.pages, b.quota, M⟩ :: rest) then (1 : ℝ≥0∞) else 0) =
        (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
            ∑' rest, levelsLaw bs M rest *
              if p ∈ lastMarksFrom M rest then (1 : ℝ≥0∞) else 0) :=
      tsum_congr fun M => congrArg (HMul.hMul _) (tsum_congr fun rest => rfl)
    rw [hclean]
    have hp_not_bs : p ∉ blocksPages bs := fun h =>
      Finset.disjoint_left.mp (validBlocksFrom_disjoint_seen hbs.2.2.2.2) h
        (Finset.mem_union_right _ (hprev hp))
    exact toOuterMeasure_levelsLaw_mem_cons hbs hprev (Finset.mem_union_right _ hp) hp_not_bs
      fun M hMseen hMcard hpM => ih (hMcard.symm ▸ hbs.2.2.2.2) hMseen hpM

private theorem toOuterMeasure_levelsLaw_notMem {k : ℕ} {seen prev : Finset α}
    {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocksFrom k seen prev.card bs) (hprev : prev ⊆ seen) (hp_seen : p ∉ seen) :
    (∑' lvs, levelsLaw bs prev lvs *
        if p ∈ lastMarksFrom prev lvs then (0 : ℝ≥0∞) else 1) =
      ENNReal.ofReal (blocksMissProb p bs) := by
  induction bs generalizing seen prev with
  | nil =>
    have hp_prev : p ∉ prev := fun h => hp_seen (hprev h)
    rw [levelsLaw, tsum_pure_mul]
    simp [lastMarksFrom, hp_prev, blocksMissProb]
  | cons b bs ih =>
    have hdisj : Disjoint b.pages prev := hbs.1.mono_right hprev
    have helig_card : (b.pages ∪ prev).card = b.quota + 1 := by
      rw [Finset.card_union_of_disjoint hdisj]
      have := hbs.2.2.2.1
      omega
    have hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by omega)
    simp only [levelsLaw, dite_eq_left hne, tsum_bind_mul, tsum_map_mul, blocksMissProb]
    have hclean :
        (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
            ∑' rest, levelsLaw bs M rest *
              if p ∈ lastMarksFrom prev (⟨b.pages, b.quota, M⟩ :: rest) then (0 : ℝ≥0∞) else 1) =
        (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
            ∑' rest, levelsLaw bs M rest *
              if p ∈ lastMarksFrom M rest then (0 : ℝ≥0∞) else 1) :=
      tsum_congr fun M => congrArg (HMul.hMul _) (tsum_congr fun rest => rfl)
    rw [hclean]
    by_cases hp_b : p ∈ b.pages
    · simp only [hp_b, ↓reduceIte]
      have hp_not_bs : p ∉ blocksPages bs := fun h =>
        Finset.disjoint_left.mp (validBlocksFrom_disjoint_seen hbs.2.2.2.2) h
          (Finset.mem_union_left _ hp_b)
      have hhit_total := toOuterMeasure_levelsLaw_mem_cons hbs hprev
        (Finset.mem_union_left _ hp_b) hp_not_bs
        fun M hMseen hMcard hpM =>
          toOuterMeasure_levelsLaw_mem_of_mem_prev (hMcard.symm ▸ hbs.2.2.2.2) hMseen hpM
      have hsum_one :
          (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
              ∑' rest, levelsLaw bs M rest *
                if p ∈ lastMarksFrom M rest then (0 : ℝ≥0∞) else 1) +
          (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
              ∑' rest, levelsLaw bs M rest *
                if p ∈ lastMarksFrom M rest then (1 : ℝ≥0∞) else 0) = 1 := by
        rw [← tsum_add]
        have hstep : ∀ M,
            uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
              (∑' rest, levelsLaw bs M rest *
                if p ∈ lastMarksFrom M rest then (0 : ℝ≥0∞) else 1) +
            uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
              (∑' rest, levelsLaw bs M rest *
                if p ∈ lastMarksFrom M rest then (1 : ℝ≥0∞) else 0) =
            uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M := fun M => by
          rw [← mul_add, ← tsum_add]
          have h2 : ∀ rest,
              levelsLaw bs M rest * (if p ∈ lastMarksFrom M rest then (0 : ℝ≥0∞) else 1) +
              levelsLaw bs M rest * (if p ∈ lastMarksFrom M rest then (1 : ℝ≥0∞) else 0) =
              levelsLaw bs M rest := fun rest => by
            by_cases hp' : p ∈ lastMarksFrom M rest <;> simp [hp']
          simp_rw [h2]
          rw [(levelsLaw bs M).tsum_coe, mul_one]
        simp_rw [hstep]
        exact (uniformOfFinset _ hne).tsum_coe
      rw [hhit_total] at hsum_one
      have hres := ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum_one
      rw [hres, Rat.cast_sub, Rat.cast_one,
        ENNReal.ofReal_sub 1 (by exact_mod_cast tailHitProb_nonneg (b :: bs)), ENNReal.ofReal_one]
    · simp only [hp_b, ↓reduceIte]
      have hp_seen' : p ∉ b.pages ∪ seen := by simp [hp_b, hp_seen]
      have hinner : ∀ M ∈ (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).support,
          (∑' rest, levelsLaw bs M rest *
              if p ∈ lastMarksFrom M rest then (0 : ℝ≥0∞) else 1) =
            ENNReal.ofReal (blocksMissProb p bs) := by
        intro M hM
        rw [mem_support_uniformOfFinset_iff] at hM
        obtain ⟨hMsub, hMcard⟩ := Finset.mem_powersetCard.mp hM
        have hMseen : M ⊆ b.pages ∪ seen := hMsub.trans (Finset.union_subset_union_right hprev)
        exact ih (hMcard.symm ▸ hbs.2.2.2.2) hMseen hp_seen'
      calc (∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
              ∑' rest, levelsLaw bs M rest *
                if p ∈ lastMarksFrom M rest then (0 : ℝ≥0∞) else 1)
          = ∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
              ENNReal.ofReal (blocksMissProb p bs) := by
            refine tsum_congr fun M => ?_
            by_cases hM : M ∈ (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).support
            · rw [hinner M hM]
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hM, zero_mul, zero_mul]
        _ = ENNReal.ofReal (blocksMissProb p bs) := by
            rw [ENNReal.tsum_mul_right, (uniformOfFinset _ hne).tsum_coe, one_mul]

/-- Single-step expected fault cost of `partitionStrategy` under `partLaw tr` equals
`ENNReal.ofReal (stepPartCost tr p)`. -/
theorem stepExpectedCost_partLaw {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (p : α) :
    (∑' m, partLaw tr m * (partitionStrategy k hk).stepExpectedCost m p) =
      ENNReal.ofReal (stepPartCost tr p) := by
  rw [partLaw, tsum_map_mul]
  simp only [stepExpectedCost_partitionStrategy, PartMem.cache, stepPartCost]
  by_cases hp_top : p ∈ tr.top
  · simp [hp_top]
  · simp only [hp_top, ↓reduceIte, Finset.mem_union, false_or, lastMarks]
    exact toOuterMeasure_levelsLaw_notMem htr.1 (Finset.empty_subset _) (Finset.notMem_empty p)

/-- Expected continuation cost of `partitionStrategy` from `partLaw tr` equals
`ENNReal.ofReal (partExpectedCost k tr reqs)`. -/
theorem expectedCostDist_partLaw_eq {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (reqs : List α) :
    (partitionStrategy k hk).expectedCostDist (partLaw tr) reqs =
      ENNReal.ofReal (partExpectedCost k tr reqs) := by
  induction reqs generalizing tr with
  | nil => simp [partExpectedCost, (partitionStrategy k hk).expectedCostDist_nil]
  | cons p rs ih =>
    rw [(partitionStrategy k hk).expectedCostDist_cons, stepExpectedCost_partLaw hk htr p,
      partLaw_bind_partitionStep hk htr p, ih (validPartTracker_step hk htr p), partExpectedCost,
      Rat.cast_add, ENNReal.ofReal_add
        (by exact_mod_cast stepPartCost_nonneg tr p)
        (by exact_mod_cast partExpectedCost_nonneg k (stepPartTracker k tr p) rs)]

/-- **Exact rational expected cost of McGeoch–Sleator Partition.** From any valid initial cache
`s₀`, `(partitionStrategy k hk).expectedCost s₀ reqs` equals
`ENNReal.ofReal (partExpectedCost k (initPartTracker s₀) reqs)`. -/
theorem expectedCost_partitionStrategy_eq {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) (reqs : List α) :
    (partitionStrategy k hk).expectedCost s₀ reqs =
      ENNReal.ofReal (partExpectedCost k (initPartTracker s₀) reqs) := by
  have h := expectedCostDist_partLaw_eq hk (validPartTracker_init hs₀) reqs
  rwa [partLaw_initPartTracker, BehavioralStrategy.expectedCostDist_pure] at h

/-! ### Harmonic potential bound (`E[PARTITION] ≤ H_k · #outside`) -/

omit [DecidableEq α] in
private def tailHarmonicDrop : List (PartBlock α) → ℚ
  | [] => 0
  | b :: bs => ((b.quota : ℚ) + 1)⁻¹ + tailHarmonicDrop bs

omit [DecidableEq α] in
private theorem one_sub_tailHitProb_le (bs : List (PartBlock α)) :
    1 - tailHitProb bs ≤ tailHarmonicDrop bs := by
  induction bs with
  | nil => simp [tailHitProb, tailHarmonicDrop]
  | cons b bs ih =>
    simp only [tailHitProb, tailHarmonicDrop]
    have hqpos : (0 : ℚ) < (b.quota : ℚ) + 1 := by positivity
    have hsplit : (b.quota : ℚ) / ((b.quota : ℚ) + 1) = 1 - ((b.quota : ℚ) + 1)⁻¹ := by
      field_simp [hqpos.ne']
      ring
    have hle1 := tailHitProb_le_one bs
    have hmul : ((b.quota : ℚ) + 1)⁻¹ * tailHitProb bs ≤ ((b.quota : ℚ) + 1)⁻¹ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hqpos.le)
    rw [hsplit]
    linarith

omit [DecidableEq α] in
private theorem blocksPotential_dropZeroQuota_le (bs : List (PartBlock α)) :
    blocksPotential (dropZeroQuota PartBlock.quota bs) ≤ blocksPotential bs := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [dropZeroQuota, blocksPotential]
    have hb : 0 ≤ harmonic (b.quota + 1) - 1 :=
      sub_nonneg.mpr (one_le_harmonic (Nat.succ_ne_zero b.quota))
    split_ifs
    · linarith
    · linarith
    · exact le_rfl

omit [DecidableEq α] in
private theorem blocksPotential_append (bs₁ bs₂ : List (PartBlock α)) :
    blocksPotential (bs₁ ++ bs₂) = blocksPotential bs₁ + blocksPotential bs₂ := by
  induction bs₁ with
  | nil => simp [blocksPotential]
  | cons b bs ih => simp [blocksPotential, ih, add_assoc]

omit [DecidableEq α] in
private theorem blocksPotential_decQuotas {bs : List (PartBlock α)}
    (hpos : ∀ b ∈ bs, 0 < b.quota) :
    blocksPotential (decQuotas bs) + tailHarmonicDrop bs = blocksPotential bs := by
  induction bs with
  | nil => simp [decQuotas, blocksPotential, tailHarmonicDrop]
  | cons b bs ih =>
    have hbpos : 0 < b.quota := hpos b List.mem_cons_self
    have hsucc : b.quota - 1 + 1 = b.quota := Nat.sub_add_cancel hbpos
    have hharm : harmonic (b.quota + 1) = harmonic b.quota + ((b.quota : ℚ) + 1)⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one] using harmonic_succ b.quota
    simp only [decQuotas, blocksPotential, tailHarmonicDrop, hsucc, hharm]
    linarith [ih (fun x hx => hpos x (List.mem_cons_of_mem b hx))]

private theorem blocksMissProb_add_promote_le {k : ℕ} {seen : Finset α} {prevQ : ℕ}
    {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocksFrom k seen prevQ bs) (hp : p ∈ blocksPages bs) :
    blocksMissProb p bs + blocksPotential (promoteBlocks bs p) ≤ blocksPotential bs := by
  induction bs generalizing seen prevQ with
  | nil => simp [blocksPages] at hp
  | cons b bs ih =>
    obtain ⟨_, hqpos, _, _, hrest⟩ := hbs
    simp only [blocksMissProb, promoteBlocks]
    by_cases hp_b : p ∈ b.pages
    · simp only [hp_b, ↓reduceIte, blocksPotential]
      have hdec := blocksPotential_decQuotas (validBlocksFrom_pos hrest)
      have hdrop := one_sub_tailHitProb_le (b :: bs)
      have hsucc : b.quota - 1 + 1 = b.quota := Nat.sub_add_cancel hqpos
      have hharm : harmonic (b.quota + 1) = harmonic b.quota + ((b.quota : ℚ) + 1)⁻¹ := by
        simpa only [Nat.cast_add, Nat.cast_one] using harmonic_succ b.quota
      simp only [tailHarmonicDrop] at hdrop
      rw [hsucc, hharm]
      linarith
    · simp only [hp_b, ↓reduceIte, blocksPotential]
      have hp_rest : p ∈ blocksPages bs := (Finset.mem_union.mp hp).resolve_left hp_b
      linarith [ih hrest hp_rest]

private theorem blocksMissProb_of_notMem_blocksPages {bs : List (PartBlock α)} {p : α}
    (hp : p ∉ blocksPages bs) : blocksMissProb p bs = 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hnot : p ∉ b.pages ∧ p ∉ blocksPages bs := by simpa [blocksPages] using hp
    simp [blocksMissProb, hnot.1, ih hnot.2]

/-- Single-step harmonic potential inequality: each intermediate request in `blocks` is paid out of
`partPotential`, and each outside request increases `cost + potential` by at most `harmonic k`. -/
private theorem stepPartCost_add_potential_le {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (p : α) :
    stepPartCost tr p + partPotential (stepPartTracker k tr p) ≤
      (if isOutsideReq tr p then harmonic k else 0) + partPotential tr := by
  by_cases hp_top : p ∈ tr.top
  · simp [stepPartCost, stepPartTracker, isOutsideReq, hp_top]
  · by_cases hp_bs : p ∈ blocksPages tr.blocks
    · simp only [stepPartCost, stepPartTracker, isOutsideReq, partPotential, hp_top, hp_bs,
        not_true_eq_false, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      have hdrop := blocksPotential_dropZeroQuota_le (promoteBlocks tr.blocks p)
      have hprom := blocksMissProb_add_promote_le htr.1 hp_bs
      linarith
    · have hmiss := blocksMissProb_of_notMem_blocksPages hp_bs
      simp only [stepPartCost, stepPartTracker, isOutsideReq, partPotential, hp_top, hp_bs,
        not_false_eq_true, and_self, decide_true, ↓reduceIte, hmiss]
      by_cases hlt : tr.top.card + lastQuota tr.blocks < k
      · simp only [hlt, ↓reduceIte]
        linarith [one_le_harmonic hk.ne']
      · simp only [hlt, ↓reduceIte]
        have hdrop := blocksPotential_dropZeroQuota_le (tr.blocks ++ [⟨tr.top, k - 1⟩])
        rw [blocksPotential_append] at hdrop
        have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hk
        simp only [blocksPotential, hsucc, add_zero] at hdrop
        linarith

/-- Telescoped harmonic potential inequality over any request sequence `reqs`. -/
private theorem partExpectedCost_add_potential_le {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (reqs : List α) :
    partExpectedCost k tr reqs + partPotential (runPartTracker k tr reqs) ≤
      harmonic k * (outsideCount k tr reqs : ℚ) + partPotential tr := by
  induction reqs generalizing tr with
  | nil => simp [partExpectedCost, runPartTracker, outsideCount]
  | cons p rs ih =>
    simp only [partExpectedCost, runPartTracker, outsideCount]
    have hstep := stepPartCost_add_potential_le hk htr p
    have hih := ih (validPartTracker_step hk htr p)
    cases h : isOutsideReq tr p <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true, zero_add, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one] at hstep ⊢ <;>
      linarith

/-- **Harmonic potential bound (`E[PARTITION] ≤ H_k · #outside`).** From any admissible initial
cache `s₀`, the rational expected cost of `partitionStrategy` is at most `harmonic k` times the
number of outside requests. -/
theorem partExpectedCost_le_harmonic_mul_outsideCount {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) (reqs : List α) :
    partExpectedCost k (initPartTracker s₀) reqs ≤
      harmonic k * (outsideCount k (initPartTracker s₀) reqs : ℚ) := by
  have h := partExpectedCost_add_potential_le hk (validPartTracker_init hs₀) reqs
  have hinit : partPotential (initPartTracker s₀) = 0 := rfl
  have hnn : 0 ≤ partPotential (runPartTracker k (initPartTracker s₀) reqs) :=
    blocksPotential_nonneg _
  linarith

/-! ### Offline deficit lower bound (`#outside ≤ OPT`) -/

/-- Suffix deficit between an offline cache `C` and a block list with top block `top` and incoming
quota `prevQ`: `max_{0 ≤ i ≤ m} (|C \ U_i| - k_i)`. -/
private def blocksDeficit (top C : Finset α) : ℕ → List (PartBlock α) → ℕ
  | prevQ, [] => (C \ top).card - prevQ
  | prevQ, b :: bs =>
    max ((C \ (b.pages ∪ blocksPages bs ∪ top)).card - prevQ)
      (blocksDeficit top C b.quota bs)

private def offlineDeficit (tr : PartTracker α) (C : Finset α) : ℕ :=
  blocksDeficit tr.top C 0 tr.blocks

private theorem card_sdiff_le_of_step {k : ℕ} {C C' U : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hpU : p ∈ U) :
    (C' \ U).card ≤ (C \ U).card := by
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨hxC', hxU⟩ := Finset.mem_sdiff.mp hx
  have hxp : x ≠ p := fun h => hxU (h ▸ hpU)
  refine Finset.mem_sdiff.mpr ⟨?_, hxU⟩
  by_cases hpC : p ∈ C
  · rwa [validStep_hit_eq hstep hpC] at hxC'
  · exact (Finset.mem_insert.mp (validStep_miss_subset hstep hpC hxC')).resolve_left hxp

private theorem blocksDeficit_le_of_step_mem_top {k : ℕ} {top C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hp_top : p ∈ top) :
    ∀ (prevQ : ℕ) (bs : List (PartBlock α)),
      blocksDeficit top C' prevQ bs ≤ blocksDeficit top C prevQ bs
  | prevQ, [] => Nat.sub_le_sub_right (card_sdiff_le_of_step hstep hp_top) prevQ
  | prevQ, b :: bs => by
    simp only [blocksDeficit]
    refine max_le_max (Nat.sub_le_sub_right
      (card_sdiff_le_of_step hstep (Finset.mem_union_right _ hp_top)) prevQ)
      (blocksDeficit_le_of_step_mem_top hstep hp_top b.quota bs)

private theorem blocksDeficit_le_append (top C : Finset α) :
    ∀ (prevQ : ℕ) (pref suf : List (PartBlock α)),
      blocksDeficit top C (lastQuotaFrom prevQ pref) suf ≤ blocksDeficit top C prevQ (pref ++ suf)
  | _, [], _ => le_rfl
  | _, b :: pref, suf =>
    (blocksDeficit_le_append top C b.quota pref suf).trans (le_max_right _ _)

private theorem blocksDeficit_dropZeroQuota_le (top C : Finset α) (bs : List (PartBlock α)) :
    blocksDeficit top C 0 (dropZeroQuota PartBlock.quota bs) ≤ blocksDeficit top C 0 bs := by
  rcases dropZeroQuota_cases PartBlock.quota bs with
    ⟨_, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, _, hdrop⟩
  · rw [hdrop]
  · have hle := blocksDeficit_le_append top C 0 (pref ++ [z]) suf
    simp only [List.append_assoc, List.singleton_append, lastQuotaFrom_append,
      lastQuotaFrom, hz0] at hle
    rwa [hdrop]

private theorem card_sdiff_insert_of_mem {C U : Finset α} {p : α} (hpC : p ∈ C) (hpU : p ∉ U) :
    (C \ insert p U).card = (C \ U).card - 1 := by
  have hmem : p ∈ C \ U := Finset.mem_sdiff.mpr ⟨hpC, hpU⟩
  have heq : C \ insert p U = (C \ U).erase p := by ext x; simp; tauto
  rw [heq, Finset.card_erase_of_mem hmem]

private theorem card_sdiff_insert_le_of_step {k : ℕ} {C C' U : Finset α} {p : α}
    (hstep : ValidStep k C p C') : (C' \ insert p U).card ≤ (C \ U).card :=
  (card_sdiff_le_of_step hstep (Finset.mem_insert_self p U)).trans
    (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert p U)))

private theorem card_sdiff_singleton_sub_zero {k : ℕ} {C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') : (C' \ {p}).card - (k - 1) = 0 := by
  have h1 : (C' \ {p}).card = C'.card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hstep.2.2.1]
  have h2 := hstep.2.1
  omega

private theorem blocksDeficit_decQuotas_step {k : ℕ} {top C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hp_top : p ∉ top) :
    ∀ (prevQ : ℕ) (bs : List (PartBlock α)),
      0 < prevQ → (∀ b ∈ bs, 0 < b.quota) → p ∉ blocksPages bs →
      blocksDeficit (insert p top) C' (prevQ - 1) (decQuotas bs) ≤
        stepCost C p C' + blocksDeficit top C prevQ bs
  | prevQ, [], hprev, _, _ => by
    simp only [decQuotas, blocksDeficit]
    by_cases hpC : p ∈ C
    · rw [validStep_hit_eq hstep hpC, stepCost_of_mem hpC, Nat.zero_add,
        card_sdiff_insert_of_mem hpC hp_top]
      omega
    · rw [stepCost_of_notMem hpC]
      have hle := card_sdiff_insert_le_of_step (U := top) hstep
      omega
  | prevQ, b :: bs, hprev, hpos, hp_bs => by
    have hnot : p ∉ b.pages ∧ p ∉ blocksPages bs := by simpa [blocksPages] using hp_bs
    simp only [decQuotas, blocksDeficit, blocksPages_decQuotas]
    refine max_le ?_ ?_
    · set U := b.pages ∪ blocksPages bs ∪ top
      have hpU : p ∉ U := by simp [U, hnot.1, hnot.2, hp_top]
      have hins : b.pages ∪ blocksPages bs ∪ insert p top = insert p U := by
        ext x; simp [U]
      rw [hins]
      have hle_max : (C \ U).card - prevQ ≤
          max ((C \ U).card - prevQ) (blocksDeficit top C b.quota bs) := le_max_left _ _
      by_cases hpC : p ∈ C
      · rw [validStep_hit_eq hstep hpC, stepCost_of_mem hpC, Nat.zero_add,
          card_sdiff_insert_of_mem hpC hpU]
        omega
      · rw [stepCost_of_notMem hpC]
        have hle := card_sdiff_insert_le_of_step (U := U) hstep
        omega
    · have hih := blocksDeficit_decQuotas_step hstep hp_top b.quota bs
        (hpos b List.mem_cons_self) (fun x hx => hpos x (List.mem_cons_of_mem b hx)) hnot.2
      exact hih.trans (Nat.add_le_add_left (le_max_right _ _) _)

private theorem max_sub_le_add_max_of_step {k : ℕ} {C C' U : Finset α} {p : α}
    {prevQ d d' : ℕ} (hstep : ValidStep k C p C') (hpU : p ∈ U)
    (hd : d' ≤ stepCost C p C' + d) :
    max ((C' \ U).card - prevQ) d' ≤ stepCost C p C' + max ((C \ U).card - prevQ) d :=
  max_le
    ((Nat.sub_le_sub_right (card_sdiff_le_of_step hstep hpU) prevQ).trans
      ((le_max_left _ _).trans (Nat.le_add_left _ _)))
    (hd.trans (Nat.add_le_add_left (le_max_right _ _) _))

private theorem blocksDeficit_promote_step {k : ℕ} {top C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hp_top : p ∉ top) :
    ∀ {seen : Finset α} {prevQ : ℕ} {bs : List (PartBlock α)},
      ValidBlocksFrom k seen prevQ bs → p ∈ blocksPages bs →
      blocksDeficit (insert p top) C' prevQ (promoteBlocks bs p) ≤
        stepCost C p C' + blocksDeficit top C prevQ bs
  | _, _, [], _, hp => by simp [blocksPages] at hp
  | seen, prevQ, b :: bs, hbs, hp => by
    obtain ⟨_, hqpos, _, _, hrest⟩ := hbs
    simp only [promoteBlocks]
    by_cases hp_b : p ∈ b.pages
    · simp only [hp_b, ↓reduceIte, blocksDeficit, blocksPages_decQuotas]
      have hp_rest : p ∉ blocksPages bs := fun h =>
        Finset.disjoint_left.mp (validBlocksFrom_disjoint_seen hrest) h
          (Finset.mem_union_left _ hp_b)
      have hunion : b.pages.erase p ∪ blocksPages bs ∪ insert p top =
          b.pages ∪ blocksPages bs ∪ top := by
        ext x
        by_cases hxp : x = p <;> simp [hxp, hp_b]
      rw [hunion]
      exact max_sub_le_add_max_of_step hstep
        (Finset.mem_union_left _ (Finset.mem_union_left _ hp_b))
        (blocksDeficit_decQuotas_step hstep hp_top b.quota bs hqpos
          (validBlocksFrom_pos hrest) hp_rest)
    · simp only [hp_b, ↓reduceIte, blocksDeficit]
      have hp_rest : p ∈ blocksPages bs := (Finset.mem_union.mp hp).resolve_left hp_b
      have hpages : blocksPages (promoteBlocks bs p) = (blocksPages bs).erase p :=
        (promoteBlocks_spec hrest
          (fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hp_b h1
            · exact Finset.disjoint_left.mp (validBlocksFrom_disjoint_seen hrest) hp_rest
                (Finset.mem_union_right _ h2))
          hp_rest).2.1
      have hunion : b.pages ∪ blocksPages (promoteBlocks bs p) ∪ insert p top =
          b.pages ∪ blocksPages bs ∪ top := by
        rw [hpages]
        ext x
        by_cases hxp : x = p <;> simp [hxp, hp_rest]
      rw [hunion]
      exact max_sub_le_add_max_of_step hstep
        (Finset.mem_union_left _ (Finset.mem_union_right _ hp_rest))
        (blocksDeficit_promote_step hstep hp_top hrest hp_rest)

private theorem blocksDeficit_append_outside {k : ℕ} {top C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') (hp_top : p ∉ top) :
    ∀ (prevQ : ℕ) (bs : List (PartBlock α)),
      p ∉ blocksPages bs →
      1 + blocksDeficit {p} C' prevQ (bs ++ [⟨top, k - 1⟩]) ≤
        stepCost C p C' + max 1 (blocksDeficit top C prevQ bs)
  | prevQ, [], _ => by
    simp only [List.nil_append, blocksDeficit, blocksPages, Finset.union_empty,
      card_sdiff_singleton_sub_zero hstep, max_eq_left (Nat.zero_le _), Finset.union_singleton]
    by_cases hpC : p ∈ C
    · rw [validStep_hit_eq hstep hpC, stepCost_of_mem hpC, Nat.zero_add,
        card_sdiff_insert_of_mem hpC hp_top]
      omega
    · rw [stepCost_of_notMem hpC]
      have hle := card_sdiff_insert_le_of_step (U := top) hstep
      omega
  | prevQ, b :: bs, hp_bs => by
    have hnot : p ∉ b.pages ∧ p ∉ blocksPages bs := by simpa [blocksPages] using hp_bs
    simp only [List.cons_append, blocksDeficit, blocksPages_append, blocksPages, Finset.union_empty]
    set U := b.pages ∪ blocksPages bs ∪ top
    have hpU : p ∉ U := by simp [U, hnot.1, hnot.2, hp_top]
    have hins : b.pages ∪ (blocksPages bs ∪ top) ∪ {p} = insert p U := by
      ext x; simp [U]
    rw [hins, ← Nat.add_max_add_left]
    refine max_le ?_ ?_
    · by_cases hpC : p ∈ C
      · rw [validStep_hit_eq hstep hpC, stepCost_of_mem hpC, Nat.zero_add,
          card_sdiff_insert_of_mem hpC hpU]
        omega
      · rw [stepCost_of_notMem hpC]
        have hle := card_sdiff_insert_le_of_step (U := U) hstep
        omega
    · have hih := blocksDeficit_append_outside hstep hp_top b.quota bs hnot.2
      omega

private theorem le_offlineDeficit_of_mem_sdiff {tr : PartTracker α} {C : Finset α} {p : α}
    (hpC : p ∈ C) (hp_top : p ∉ tr.top) (hp_bs : p ∉ blocksPages tr.blocks) :
    1 ≤ offlineDeficit tr C := by
  unfold offlineDeficit
  cases h : tr.blocks with
  | nil =>
    simp only [blocksDeficit, Nat.sub_zero]
    exact Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpC, hp_top⟩⟩
  | cons b bs =>
    simp only [blocksDeficit, Nat.sub_zero]
    have hpU : p ∉ b.pages ∪ blocksPages bs ∪ tr.top := by
      simp only [h, blocksPages, Finset.mem_union, not_or] at hp_bs
      simp only [Finset.mem_union, not_or]
      exact ⟨hp_bs, hp_top⟩
    exact (Nat.succ_le_of_lt
      (Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpC, hpU⟩⟩)).trans (le_max_left _ _)

private theorem blocksDeficit_append_le_of_step {k : ℕ} {top C C' : Finset α} {p : α}
    (hstep : ValidStep k C p C') :
    ∀ (prevQ : ℕ) (bs : List (PartBlock α)),
      blocksDeficit {p} C' prevQ (bs ++ [⟨top, k - 1⟩]) ≤ blocksDeficit top C prevQ bs
  | prevQ, [] => by
    simp only [List.nil_append, blocksDeficit, blocksPages, Finset.union_empty,
      card_sdiff_singleton_sub_zero hstep, max_eq_left (Nat.zero_le _), Finset.union_singleton]
    exact Nat.sub_le_sub_right (card_sdiff_insert_le_of_step hstep) prevQ
  | prevQ, b :: bs => by
    simp only [List.cons_append, blocksDeficit, blocksPages_append, blocksPages, Finset.union_empty]
    set U := b.pages ∪ blocksPages bs ∪ top
    have hins : b.pages ∪ (blocksPages bs ∪ top) ∪ {p} = insert p U := by
      ext x; simp [U]
    rw [hins]
    exact max_le_max (Nat.sub_le_sub_right (card_sdiff_insert_le_of_step hstep) prevQ)
      (blocksDeficit_append_le_of_step hstep b.quota bs)

private theorem step_outsideCount_add_deficit_le {k : ℕ} {tr : PartTracker α}
    (htr : ValidPartTracker k tr) {C C' : Finset α} {p : α} (hstep : ValidStep k C p C') :
    (if isOutsideReq tr p then 1 else 0) + offlineDeficit (stepPartTracker k tr p) C' ≤
      stepCost C p C' + offlineDeficit tr C := by
  unfold stepPartTracker isOutsideReq
  by_cases hp_top : p ∈ tr.top
  · simp only [hp_top, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
      zero_add]
    exact (blocksDeficit_le_of_step_mem_top hstep hp_top 0 tr.blocks).trans (Nat.le_add_left _ _)
  · by_cases hp_bs : p ∈ blocksPages tr.blocks
    · simp only [hp_top, hp_bs, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, zero_add, offlineDeficit]
      exact (blocksDeficit_dropZeroQuota_le _ _ _).trans
        (blocksDeficit_promote_step hstep hp_top htr.1 hp_bs)
    · simp only [hp_top, hp_bs, not_false_eq_true, and_self, decide_true, ↓reduceIte]
      by_cases hlt : tr.top.card + lastQuota tr.blocks < k
      · simp only [hlt, ↓reduceIte]
        have hnil : tr.blocks = [] := by
          by_contra hne
          have := htr.2.2.2 hne
          omega
        simp only [offlineDeficit, hnil, blocksDeficit, Nat.sub_zero]
        by_cases hpC : p ∈ C
        · rw [validStep_hit_eq hstep hpC, stepCost_of_mem hpC, Nat.zero_add,
            card_sdiff_insert_of_mem hpC hp_top]
          have hpos : 1 ≤ (C \ tr.top).card :=
            Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpC, hp_top⟩⟩
          omega
        · rw [stepCost_of_notMem hpC]
          have hle := card_sdiff_insert_le_of_step (U := tr.top) hstep
          omega
      · simp only [hlt, ↓reduceIte]
        have hdrop := blocksDeficit_dropZeroQuota_le {p} C' (tr.blocks ++ [⟨tr.top, k - 1⟩])
        change 1 + blocksDeficit {p} C' 0
            (dropZeroQuota PartBlock.quota (tr.blocks ++ [⟨tr.top, k - 1⟩])) ≤
          stepCost C p C' + offlineDeficit tr C
        by_cases hpC : p ∈ C
        · have hstep' := blocksDeficit_append_outside hstep hp_top 0 tr.blocks hp_bs
          have h1 := le_offlineDeficit_of_mem_sdiff hpC hp_top hp_bs
          have hmax : max 1 (offlineDeficit tr C) = offlineDeficit tr C := max_eq_right h1
          rw [← offlineDeficit, hmax] at hstep'
          omega
        · rw [stepCost_of_notMem hpC]
          have hle_C' := blocksDeficit_append_le_of_step (top := tr.top) hstep 0 tr.blocks
          change blocksDeficit {p} C' 0 (tr.blocks ++ [⟨tr.top, k - 1⟩]) ≤ offlineDeficit tr C
            at hle_C'
          omega

private theorem outsideCount_add_deficit_le {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    {C : Finset α} {reqs : List α} {offStates : List (Finset α)}
    (htr : ValidPartTracker k tr)
    (hv : (problem α k).ValidSchedule C reqs offStates) :
    outsideCount k tr reqs + offlineDeficit (runPartTracker k tr reqs)
        ((problem α k).finalState C offStates) ≤
      (problem α k).scheduleCost C reqs offStates + offlineDeficit tr C := by
  induction hv using Problem.ValidSchedule.induction (P := problem α k) generalizing tr with
  | nil s =>
    simp only [outsideCount, runPartTracker, Problem.finalState, Problem.scheduleCost, zero_add,
      le_rfl]
  | cons C p rs C' ss hstep _ ih =>
    change (if isOutsideReq tr p then 1 else 0) +
        outsideCount k (stepPartTracker k tr p) rs +
        offlineDeficit (runPartTracker k (stepPartTracker k tr p) rs)
          ((problem α k).finalState C' ss) ≤
      (stepCost C p C' + (problem α k).scheduleCost C' rs ss) + offlineDeficit tr C
    have hs := step_outsideCount_add_deficit_le htr hstep
    have hih := ih (validPartTracker_step hk htr p)
    omega

/-- **Offline deficit lower bound (`#outside ≤ OPT`).** Against any valid (not necessarily lazy)
offline schedule from `s₀`, the number of outside requests encountered by `stepPartTracker` never
exceeds the offline schedule's fault cost. -/
theorem outsideCount_le_scheduleCost {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α k).ValidSchedule s₀ reqs offStates) :
    outsideCount k (initPartTracker s₀) reqs ≤ (problem α k).scheduleCost s₀ reqs offStates := by
  have h := outsideCount_add_deficit_le hk (validPartTracker_init hs₀) hv
  have hinit : offlineDeficit (initPartTracker s₀) s₀ = 0 := by
    simp [offlineDeficit, initPartTracker, blocksDeficit]
  rw [hinit, Nat.add_zero] at h
  omega

/-! ### Main `H_k`-competitiveness theorems and tightness -/

/-- Rational expected cost of `partitionStrategy` is at most `harmonic k * scheduleCost`. -/
theorem partExpectedCost_le_harmonic_mul_scheduleCost {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α k).ValidSchedule s₀ reqs offStates) :
    partExpectedCost k (initPartTracker s₀) reqs ≤
      harmonic k * ((problem α k).scheduleCost s₀ reqs offStates : ℚ) := by
  have h1 := partExpectedCost_le_harmonic_mul_outsideCount hk hs₀ reqs
  have h2 : (outsideCount k (initPartTracker s₀) reqs : ℚ) ≤
      ((problem α k).scheduleCost s₀ reqs offStates : ℚ) := by
    exact_mod_cast outsideCount_le_scheduleCost hk hs₀ hv
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (harmonic_nonneg k))

/-- **McGeoch–Sleator Partition competitiveness (`ℝ≥0∞` cost bound)** [McGeochSleator1991]: for
every admissible initial cache `s₀` (`|s₀| ≤ k`), request sequence `reqs`, and valid offline
schedule `offStates` from `s₀`, the expected cost of `partitionStrategy` is at most `H_k` times
the offline schedule's cost. -/
theorem partitionStrategy_expectedCost_le {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α k).ValidSchedule s₀ reqs offStates) :
    (partitionStrategy k hk).expectedCost s₀ reqs ≤
      ENNReal.ofReal (harmonic k) * (problem α k).scheduleCost s₀ reqs offStates := by
  rw [expectedCost_partitionStrategy_eq hk hs₀,
    ← ENNReal.ofReal_natCast ((problem α k).scheduleCost s₀ reqs offStates),
    ← ENNReal.ofReal_mul (by exact_mod_cast harmonic_nonneg k)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [Rat.cast_mul, Rat.cast_natCast] using
    (Rat.cast_le (K := ℝ)).mpr (partExpectedCost_le_harmonic_mul_scheduleCost hk hs₀ hv)

/-- **McGeoch–Sleator Partition competitiveness (`BehavioralStrategy.IsCompetitive`)**
[McGeochSleator1991]: the Partition strategy is `(H_k, 0)`-competitive for demand paging against an
oblivious adversary over any page universe `α`. -/
theorem partitionStrategy_isCompetitive {k : ℕ} (hk : 0 < k) :
    (partitionStrategy (α := α) k hk).IsCompetitive (ENNReal.ofReal (harmonic k)) 0 :=
  fun _ hs₀ _ _ hv => by simpa only [add_zero] using partitionStrategy_expectedCost_le hk hs₀ hv

/-- Real-valued expectation form of McGeoch–Sleator Partition competitiveness. -/
theorem partitionStrategy_expectedCost_toReal_le {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α k).ValidSchedule s₀ reqs offStates) :
    ((partitionStrategy k hk).expectedCost s₀ reqs).toReal ≤
      (harmonic k : ℝ) * (problem α k).scheduleCost s₀ reqs offStates := by
  rw [expectedCost_partitionStrategy_eq hk hs₀,
    ENNReal.toReal_ofReal (by exact_mod_cast partExpectedCost_nonneg k (initPartTracker s₀) reqs)]
  simpa only [Rat.cast_mul, Rat.cast_natCast] using
    (Rat.cast_le (K := ℝ)).mpr (partExpectedCost_le_harmonic_mul_scheduleCost hk hs₀ hv)

/-- **Tight `H_k` characterization of randomized oblivious paging**: over any page universe
containing a `(k + 1)`-element subset `S` (`0 < k`), `partitionStrategy` achieves `(H_k, 0)`-
competitiveness, while no behavioural randomized strategy achieves `(c, b)`-competitiveness from
`∅` for any `c < H_k` and finite `b ≠ ⊤`. -/
theorem partitionStrategy_tight {k : ℕ} (hk : 0 < k) {S : Finset α} (hS : S.card = k + 1) :
    (partitionStrategy (α := α) k hk).IsCompetitive (ENNReal.ofReal (harmonic k)) 0 ∧
      ∀ (B : BehavioralStrategy (problem α k)) {c b : ℝ≥0∞},
        c < ENNReal.ofReal (harmonic k) → b ≠ ⊤ → ¬ B.IsCompetitiveFrom ∅ c b :=
  ⟨partitionStrategy_isCompetitive hk,
    fun B {_ _} hc hb =>
      not_isCompetitiveFrom_behavioral_of_lt hk B (validCache_empty k) hS hc hb⟩

end Decidable

/-- **Tight `H_k` characterization on `Fin n` for every `0 < k < n`**: `partitionStrategy` achieves
`(H_k, 0)`-competitiveness on every finite page universe `Fin n`, matching the FKLMSY `H_k` lower
bound whenever `k < n` (in contrast to `markingStrategy`, which reaches `H_k` only for
`n ≤ k + 1`). -/
theorem partitionStrategy_tight_on_fin {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    (partitionStrategy (α := Fin n) k hk).IsCompetitive (ENNReal.ofReal (harmonic k)) 0 ∧
      ∀ (B : BehavioralStrategy (problem (Fin n) k)) {c b : ℝ≥0∞},
        c < ENNReal.ofReal (harmonic k) → b ≠ ⊤ → ¬ B.IsCompetitiveFrom ∅ c b :=
  ⟨partitionStrategy_isCompetitive hk,
    fun B {_ _} hc hb => fin_not_isCompetitiveFrom_empty_behavioral_of_lt hk hkn B hc hb⟩

/-- **Strict separation between Partition and Marking on `Fin 4` at `k = 2`**: `partitionStrategy 2`
is `(H_2, 0)`-competitive (`H_2 = 3 / 2`) on `Fin 4`, whereas `markingStrategy 2` is not
`(H_2, b)`-competitive for any finite additive constant `b ≠ ⊤`. -/
theorem partitionStrategy_vs_markingStrategy_fin_four :
    (partitionStrategy (α := Fin 4) 2 (by omega)).IsCompetitive (ENNReal.ofReal (harmonic 2)) 0 ∧
      ∀ {b : ℝ≥0∞}, b ≠ ⊤ →
        ¬ (markingStrategy (α := Fin 4) 2 (by omega)).IsCompetitive
            (ENNReal.ofReal (harmonic 2)) b :=
  ⟨partitionStrategy_isCompetitive (by omega),
    fun hb => markingStrategy_not_isCompetitive_harmonic_two_fin_four hb⟩

end Cslib.DataStructure.Paging
