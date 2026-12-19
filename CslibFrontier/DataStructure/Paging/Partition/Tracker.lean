/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Paging.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic labeled-partition tracker for McGeoch–Sleator Partition

Defines the deterministic labeled partition `PartTracker` obtained by marginalizing the randomized
marks out of the McGeoch–Sleator Partition algorithm [McGeochSleator1991]: intermediate blocks
`PartBlock`, prefix-drop `dropZeroQuota`, block projections (`lastQuotaFrom`, `lastQuota`,
`blocksPages`), unified invariant `ValidBlocks` and `ValidPartTracker`, deterministic step
(`decQuotas`, `promoteBlocks`, `stepPartTracker`, `runPartTracker`), outside-request counter
(`isOutsideReq`, `outsideCount`), and exact rational expected-cost recursion (`tailHitProb`,
`blocksMissProb`, `stepPartCost`, `partExpectedCost`).

## References

* [L. A. McGeoch and D. D. Sleator, *A Strongly Competitive Randomized Paging
  Algorithm*][McGeochSleator1991]
-/

public section

namespace Cslib.DataStructure.Paging

/-! ### Deterministic tracker types and projections -/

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

/-- Quota carried out of `bs`, starting from incoming quota `prevQ`. -/
@[expose]
def lastQuotaFrom {α : Type} (prevQ : ℕ) : List (PartBlock α) → ℕ
  | [] => prevQ
  | b :: bs => lastQuotaFrom b.quota bs

/-- Quota carried out of `bs` starting from `0`. -/
@[expose]
def lastQuota {α : Type} (bs : List (PartBlock α)) : ℕ :=
  lastQuotaFrom 0 bs

/-- Product of level hit probabilities `∏_i k_i / (k_i + 1)` across a suffix of blocks. -/
@[expose]
def tailHitProb {α : Type} : List (PartBlock α) → ℚ
  | [] => 1
  | b :: bs => (b.quota : ℚ) / ((b.quota : ℚ) + 1) * tailHitProb bs

/-! ### Generic `dropZeroQuota`, `lastQuotaFrom`, and `tailHitProb` lemmas -/

/-- Structural dichotomy for `dropZeroQuota`: either all quotas are positive and `xs` is unchanged,
or `xs = pref ++ z :: suf` at its rightmost zero-quota entry `z` and `dropZeroQuota` returns
`suf`. -/
theorem dropZeroQuota_cases {β : Type*} (q : β → ℕ) :
    ∀ xs : List β,
      ((∀ x ∈ xs, 0 < q x) ∧ dropZeroQuota q xs = xs) ∨
      ∃ pref z suf, xs = pref ++ z :: suf ∧ q z = 0 ∧ (∀ x ∈ suf, 0 < q x) ∧
        dropZeroQuota q xs = suf
  | [] => Or.inl ⟨(fun _ h => nomatch h), rfl⟩
  | x :: xs => by
    simp only [dropZeroQuota]
    by_cases hr : xs.any (fun y => decide (q y = 0)) = true
    · rcases dropZeroQuota_cases q xs with ⟨hpos, _⟩ | ⟨pref, z, suf, hxs, hz0, hpos, hdrop⟩
      · obtain ⟨y, hy, hy0⟩ := List.any_eq_true.mp hr
        exact absurd (of_decide_eq_true hy0) (hpos y hy).ne'
      · exact Or.inr ⟨x :: pref, z, suf, by simp [hxs], hz0, hpos, by simp [hr, hdrop]⟩
    · have hr' : xs.any (fun y => decide (q y = 0)) = false := Bool.eq_false_iff.mpr hr
      have hpos_xs : ∀ y ∈ xs, 0 < q y := fun y hy =>
        Nat.pos_of_ne_zero (by simpa using List.any_eq_false.mp hr' y hy)
      by_cases hx0 : q x = 0
      · exact Or.inr ⟨[], x, xs, rfl, hx0, hpos_xs, by simp [hr', hx0]⟩
      · refine Or.inl ⟨fun y hy => ?_, by simp [hr', hx0]⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.pos_of_ne_zero hx0
        · exact hpos_xs y hy'

/-- `dropZeroQuota` leaves lists with all positive quotas unchanged. -/
theorem dropZeroQuota_eq_self {β : Type*} {q : β → ℕ} {xs : List β}
    (h : ∀ x ∈ xs, 0 < q x) : dropZeroQuota q xs = xs := by
  rcases dropZeroQuota_cases q xs with ⟨_, hdrop⟩ | ⟨_, z, _, rfl, hz0, _, _⟩
  · exact hdrop
  · exact absurd hz0 (h z (by simp)).ne'

/-- `lastQuotaFrom` composes across list append. -/
@[simp]
theorem lastQuotaFrom_append {α : Type} (q : ℕ) (bs₁ bs₂ : List (PartBlock α)) :
    lastQuotaFrom q (bs₁ ++ bs₂) = lastQuotaFrom (lastQuotaFrom q bs₁) bs₂ := by
  induction bs₁ generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih b.quota

private theorem lastQuota_dropZeroQuota {α : Type} (bs : List (PartBlock α)) :
    lastQuota (dropZeroQuota PartBlock.quota bs) = lastQuota bs := by
  rcases dropZeroQuota_cases PartBlock.quota bs with
    ⟨_, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, _, hdrop⟩
  · rw [hdrop]
  · simp [hdrop, lastQuota, lastQuotaFrom, hz0]

/-- `tailHitProb` is always nonnegative. -/
theorem tailHitProb_nonneg {α : Type} (bs : List (PartBlock α)) : 0 ≤ tailHitProb bs := by
  induction bs with
  | nil => exact zero_le_one
  | cons b bs ih => exact mul_nonneg (by positivity) ih

/-- `tailHitProb` is at most `1`. -/
theorem tailHitProb_le_one {α : Type} (bs : List (PartBlock α)) : tailHitProb bs ≤ 1 := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    have hq : (b.quota : ℚ) / ((b.quota : ℚ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    simpa [tailHitProb] using mul_le_mul hq ih (tailHitProb_nonneg bs) zero_le_one

section Decidable

variable {α : Type} [DecidableEq α]

/-- Union of all deterministic page blocks stored across `bs`. -/
@[expose]
def blocksPages : List (PartBlock α) → Finset α
  | [] => ∅
  | b :: bs => b.pages ∪ blocksPages bs

/-- `blocksPages` distributes over list append. -/
@[simp]
theorem blocksPages_append (bs₁ bs₂ : List (PartBlock α)) :
    blocksPages (bs₁ ++ bs₂) = blocksPages bs₁ ∪ blocksPages bs₂ := by
  induction bs₁ with
  | nil => simp [blocksPages]
  | cons b bs ih => simp [blocksPages, ih, Finset.union_assoc]

/-- Structural invariant on a deterministic block list starting from incoming quota `prevQ` and
enforcing `minQ ≤ b.quota < k` for every block (`minQ = 0` before `dropZeroQuota`, `minQ = 1`
after). Each block's pages are disjoint from subsequent blocks, and `k_i + 1 = |S_i| + k_{i-1}`. -/
@[expose]
def ValidBlocks (k minQ : ℕ) : ℕ → List (PartBlock α) → Prop
  | _, [] => True
  | prevQ, b :: bs =>
    Disjoint b.pages (blocksPages bs) ∧
    minQ ≤ b.quota ∧
    b.quota < k ∧
    b.quota + 1 = b.pages.card + prevQ ∧
    ValidBlocks k minQ b.quota bs

/-- Structural invariant of `PartTracker` for cache capacity `k`. -/
@[expose]
def ValidPartTracker (k : ℕ) (tr : PartTracker α) : Prop :=
  ValidBlocks k 1 0 tr.blocks ∧
  Disjoint tr.top (blocksPages tr.blocks) ∧
  tr.top.card + lastQuota tr.blocks ≤ k ∧
  (tr.blocks ≠ [] → tr.top.card + lastQuota tr.blocks = k)

/-- Initial tracker `initPartTracker s₀` satisfies `ValidPartTracker k` for any valid cache `s₀`. -/
theorem validPartTracker_init {k : ℕ} {s₀ : Finset α} (hs₀ : ValidCache k s₀) :
    ValidPartTracker k (initPartTracker s₀) :=
  ⟨trivial, Finset.disjoint_empty_right s₀,
    by simpa [ValidCache, initPartTracker, lastQuota, lastQuotaFrom] using hs₀,
    fun h => absurd rfl h⟩

private theorem ValidBlocks.of_forall {k m₁ m₂ prevQ : ℕ} {bs : List (PartBlock α)}
    (h : ValidBlocks k m₁ prevQ bs) (hm : ∀ b ∈ bs, m₂ ≤ b.quota) :
    ValidBlocks k m₂ prevQ bs := by
  induction bs generalizing prevQ with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨hd, _, hlt, hq, hrest⟩ := h
    exact ⟨hd, hm b List.mem_cons_self, hlt, hq,
      ih hrest fun x hx => hm x (List.mem_cons_of_mem b hx)⟩

/-- Every block in `ValidBlocks k minQ prevQ bs` satisfies `minQ ≤ b.quota`. -/
theorem ValidBlocks.forall_quota_ge {k minQ prevQ : ℕ} {bs : List (PartBlock α)}
    (h : ValidBlocks k minQ prevQ bs) : ∀ b ∈ bs, minQ ≤ b.quota := by
  induction bs generalizing prevQ with
  | nil => exact fun _ hx => nomatch hx
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.2.1
    · exact ih h.2.2.2.2 x hx'

/-- Any suffix of a `ValidBlocks` list inherits `ValidBlocks` from the prefix's outgoing quota. -/
theorem ValidBlocks.of_append {k minQ prevQ : ℕ} {pref suf : List (PartBlock α)}
    (h : ValidBlocks k minQ prevQ (pref ++ suf)) :
    ValidBlocks k minQ (lastQuotaFrom prevQ pref) suf := by
  induction pref generalizing prevQ with
  | nil => exact h
  | cons b pref ih => exact ih h.2.2.2.2

private theorem validBlocks_dropZeroQuota {k : ℕ} {bs : List (PartBlock α)}
    (h : ValidBlocks k 0 0 bs) :
    ValidBlocks k 1 0 (dropZeroQuota PartBlock.quota bs) ∧
      blocksPages (dropZeroQuota PartBlock.quota bs) ⊆ blocksPages bs := by
  rcases dropZeroQuota_cases PartBlock.quota bs with
    ⟨hpos, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, hpos, hdrop⟩
  · exact ⟨hdrop.symm ▸ h.of_forall hpos, hdrop.symm ▸ Finset.Subset.refl _⟩
  · rw [hdrop]
    refine ⟨(hz0 ▸ h.of_append.2.2.2.2).of_forall hpos, ?_⟩
    simp only [blocksPages_append, blocksPages]
    exact Finset.subset_union_right.trans Finset.subset_union_right

private theorem validBlocks_append_singleton {k prevQ : ℕ} {bs : List (PartBlock α)}
    {bnew : PartBlock α} (hbs : ValidBlocks k 0 prevQ bs)
    (hdisj : Disjoint bnew.pages (blocksPages bs)) (hlt : bnew.quota < k)
    (hq : bnew.quota + 1 = bnew.pages.card + lastQuotaFrom prevQ bs) :
    ValidBlocks k 0 prevQ (bs ++ [bnew]) := by
  induction bs generalizing prevQ with
  | nil => exact ⟨Finset.disjoint_empty_right _, Nat.zero_le _, hlt, hq, trivial⟩
  | cons b bs ih =>
    obtain ⟨hd, _, hblt, hbq, hrest⟩ := hbs
    simp only [blocksPages, Finset.disjoint_union_right] at hdisj
    simp only [List.cons_append, ValidBlocks, blocksPages_append, blocksPages, Finset.union_empty,
      Finset.disjoint_union_right]
    exact ⟨⟨hd, hdisj.1.symm⟩, Nat.zero_le _, hblt, hbq, ih hrest hdisj.2 hq⟩

/-- Appending the full top block `⟨tr.top, k - 1⟩` to a full tracker yields a raw valid block
list. -/
theorem validBlocks_append_top {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (hsum : tr.top.card + lastQuota tr.blocks = k) :
    ValidBlocks k 0 0 (tr.blocks ++ [⟨tr.top, k - 1⟩]) :=
  validBlocks_append_singleton (bnew := ⟨tr.top, k - 1⟩) (htr.1.of_forall fun _ _ => Nat.zero_le _)
    htr.2.1 (Nat.sub_lt hk Nat.one_pos) (by
      change k - 1 + 1 = tr.top.card + lastQuota tr.blocks
      omega)

/-! ### Deterministic tracker transitions and rational expected cost -/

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

private theorem blocksMissProb_nonneg (p : α) (bs : List (PartBlock α)) :
    0 ≤ blocksMissProb p bs := by
  induction bs with
  | nil => exact zero_le_one
  | cons b bs ih =>
    simp only [blocksMissProb]
    split_ifs
    · linarith [tailHitProb_le_one (b :: bs)]
    · exact ih

/-- Single-step expected fault cost `stepPartCost` is nonnegative. -/
theorem stepPartCost_nonneg (tr : PartTracker α) (p : α) : 0 ≤ stepPartCost tr p := by
  unfold stepPartCost
  split_ifs
  · exact le_rfl
  · exact blocksMissProb_nonneg p tr.blocks

/-- Cumulative rational expected fault cost `partExpectedCost` is nonnegative. -/
theorem partExpectedCost_nonneg (k : ℕ) (tr : PartTracker α) (reqs : List α) :
    0 ≤ partExpectedCost k tr reqs := by
  induction reqs generalizing tr with
  | nil => exact le_rfl
  | cons p rs ih => exact add_nonneg (stepPartCost_nonneg tr p) (ih (stepPartTracker k tr p))

/-- `decQuotas` leaves `blocksPages` unchanged. -/
@[simp]
theorem blocksPages_decQuotas (bs : List (PartBlock α)) :
    blocksPages (decQuotas bs) = blocksPages bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [decQuotas, blocksPages, ih]

private theorem validBlocks_decQuotas {k prevQ : ℕ} {bs : List (PartBlock α)}
    (h : ValidBlocks k 1 prevQ bs) (hprev : 0 < prevQ) :
    ValidBlocks k 0 (prevQ - 1) (decQuotas bs) ∧
      0 < lastQuotaFrom prevQ bs ∧
      lastQuotaFrom (prevQ - 1) (decQuotas bs) = lastQuotaFrom prevQ bs - 1 := by
  induction bs generalizing prevQ with
  | nil => exact ⟨trivial, hprev, rfl⟩
  | cons b bs ih =>
    obtain ⟨hd, hqpos, hqlt, hqeq, hrest⟩ := h
    obtain ⟨hraw, hpos, hlast⟩ := ih hrest hqpos
    refine ⟨⟨by simpa using hd, Nat.zero_le _,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hqlt, ?_, hraw⟩, hpos, hlast⟩
    dsimp only
    omega

/-- Promoting `p ∈ blocksPages bs` from a valid block list yields a raw valid block list with `p`
removed from `blocksPages` and the outgoing quota decremented by `1`. -/
theorem promoteBlocks_spec {k prevQ : ℕ} {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocks k 1 prevQ bs) (hp : p ∈ blocksPages bs) :
    ValidBlocks k 0 prevQ (promoteBlocks bs p) ∧
      blocksPages (promoteBlocks bs p) = (blocksPages bs).erase p ∧
      0 < lastQuotaFrom prevQ bs ∧
      lastQuotaFrom prevQ (promoteBlocks bs p) = lastQuotaFrom prevQ bs - 1 := by
  induction bs generalizing prevQ with
  | nil => simp [blocksPages] at hp
  | cons b bs ih =>
    obtain ⟨hd, hqpos, hqlt, hqeq, hrest⟩ := hbs
    simp only [promoteBlocks]
    by_cases hp_b : p ∈ b.pages
    · simp only [hp_b, ↓reduceIte]
      obtain ⟨hraw, hlast_pos, hlast_eq⟩ := validBlocks_decQuotas hrest hqpos
      have hcard_pos : 0 < b.pages.card := Finset.card_pos.mpr ⟨p, hp_b⟩
      refine ⟨⟨by simpa using hd.mono_left (Finset.erase_subset p b.pages),
        Nat.zero_le _, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hqlt, ?_, hraw⟩, ?_, hlast_pos, hlast_eq⟩
      · dsimp only
        rw [Finset.card_erase_of_mem hp_b]
        omega
      · simp only [blocksPages, blocksPages_decQuotas, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hd hp_b)]
    · simp only [hp_b, ↓reduceIte]
      have hp_rest : p ∈ blocksPages bs := (Finset.mem_union.mp hp).resolve_left hp_b
      obtain ⟨hraw, hpages, hlast_pos, hlast_eq⟩ := ih hrest hp_rest
      refine ⟨⟨by simpa [hpages] using hd.mono_right (Finset.erase_subset p _),
        Nat.zero_le _, hqlt, hqeq, hraw⟩, ?_, hlast_pos, hlast_eq⟩
      simp only [blocksPages, hpages, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hp_b]

private theorem validPartTracker_of_dropZeroQuota {k : ℕ} {rawBs : List (PartBlock α)}
    {top' : Finset α} (hraw : ValidBlocks k 0 0 rawBs) (hdisj : Disjoint top' (blocksPages rawBs))
    (hsum : top'.card + lastQuota rawBs = k) :
    ValidPartTracker k ⟨dropZeroQuota PartBlock.quota rawBs, top'⟩ := by
  obtain ⟨hval, hsub⟩ := validBlocks_dropZeroQuota hraw
  have hsum' : top'.card + lastQuota (dropZeroQuota PartBlock.quota rawBs) = k := by
    rwa [lastQuota_dropZeroQuota]
  exact ⟨hval, hdisj.mono_right hsub, hsum'.le, fun _ => hsum'⟩

/-- `stepPartTracker` preserves `ValidPartTracker` when `0 < k`. -/
theorem validPartTracker_step {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (p : α) :
    ValidPartTracker k (stepPartTracker k tr p) := by
  have ⟨hblocks, hdisj, hsum_le, hfull⟩ := htr
  by_cases hp_top : p ∈ tr.top
  · simpa [stepPartTracker, hp_top] using htr
  · by_cases hp_bs : p ∈ blocksPages tr.blocks
    · simp only [stepPartTracker, hp_top, hp_bs, ↓reduceIte]
      obtain ⟨hraw, hpages, hlast_pos, hlast_eq⟩ := promoteBlocks_spec hblocks hp_bs
      have hsum_eq : tr.top.card + lastQuota tr.blocks = k :=
        hfull fun h => by simp [h, blocksPages] at hp_bs
      refine validPartTracker_of_dropZeroQuota hraw ?_ ?_
      · rw [hpages]
        exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase p _,
          hdisj.mono_right (Finset.erase_subset p _)⟩
      · rw [lastQuota, hlast_eq, Finset.card_insert_of_notMem hp_top]
        change tr.top.card + 1 + (lastQuota tr.blocks - 1) = k
        have : 0 < lastQuota tr.blocks := hlast_pos
        omega
    · by_cases hlt : tr.top.card + lastQuota tr.blocks < k
      · simp only [stepPartTracker, hp_top, hp_bs, hlt, ↓reduceIte]
        have hnil : tr.blocks = [] := by_contra fun hne => absurd (hfull hne) (by omega)
        refine ⟨hblocks, by simp [hnil, blocksPages], ?_, fun h => absurd hnil h⟩
        simp only [hnil, lastQuota, lastQuotaFrom, add_zero] at hlt ⊢
        rw [Finset.card_insert_of_notMem hp_top]
        omega
      · simp only [stepPartTracker, hp_top, hp_bs, hlt, ↓reduceIte]
        have hsum_eq : tr.top.card + lastQuota tr.blocks = k :=
          le_antisymm hsum_le (Nat.not_lt.mp hlt)
        refine validPartTracker_of_dropZeroQuota (validBlocks_append_top hk htr hsum_eq)
          (Finset.disjoint_singleton_left.mpr (by simp [blocksPages, hp_bs, hp_top])) ?_
        simp only [lastQuota, lastQuotaFrom_append, lastQuotaFrom, Finset.card_singleton]
        omega

end Decidable

end Cslib.DataStructure.Paging
