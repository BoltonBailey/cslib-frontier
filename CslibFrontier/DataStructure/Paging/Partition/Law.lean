/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.DataStructure.Online.Behavioral
public import CslibFrontier.DataStructure.Paging.Partition.Tracker
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPowerset
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition behavioural strategy and exact hierarchical mark law

Defines the controller memory (`PartLevel`, `PartMem`, `lastMarksFrom`, `lastMarks`,
`PartMem.cache`, `ValidPartMem`), packages the McGeoch–Sleator Partition algorithm
[McGeochSleator1991] as `partitionStrategy` (`partitionStep`, `stepExpectedCost_partitionStrategy`),
and proves the exact hierarchical uniform mark law (`partLaw`, `partLaw_initPartTracker`,
`partLaw_bind_partitionStep`) and rational expected-cost identity (`stepExpectedCost_partLaw`,
`expectedCostDist_partLaw_eq`, `expectedCost_partitionStrategy_eq`).

## References

* [L. A. McGeoch and D. D. Sleator, *A Strongly Competitive Randomized Paging
  Algorithm*][McGeochSleator1991]
-/

open scoped ENNReal

public section

namespace Cslib.DataStructure.Paging

open Cslib.DataStructure.Online
open Cslib.Probability.PMF

/-! ### Controller memory, mark invariant, and behavioural Partition strategy -/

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

/-- Marks carried out of `lvs`, starting from incoming marks `prev`. -/
@[expose]
def lastMarksFrom {α : Type} (prev : Finset α) : List (PartLevel α) → Finset α
  | [] => prev
  | lv :: rest => lastMarksFrom lv.marks rest

/-- Marks carried out of `lvs` starting from `∅`. -/
@[expose]
def lastMarks {α : Type} (lvs : List (PartLevel α)) : Finset α :=
  lastMarksFrom ∅ lvs

private def PartLevel.toBlock {α : Type} (lv : PartLevel α) : PartBlock α :=
  ⟨lv.pages, lv.quota⟩

private def PartMem.toTracker {α : Type} (m : PartMem α) : PartTracker α :=
  ⟨m.levels.map PartLevel.toBlock, m.top⟩

@[local simp]
private theorem lastMarksFrom_append {α : Type} (prev : Finset α)
    (lvs₁ lvs₂ : List (PartLevel α)) :
    lastMarksFrom prev (lvs₁ ++ lvs₂) = lastMarksFrom (lastMarksFrom prev lvs₁) lvs₂ := by
  induction lvs₁ generalizing prev with
  | nil => rfl
  | cons lv rest ih => exact ih lv.marks

private theorem map_toBlock_dropZeroQuota {α : Type} :
    ∀ lvs : List (PartLevel α),
      (dropZeroQuota PartLevel.quota lvs).map PartLevel.toBlock =
        dropZeroQuota PartBlock.quota (lvs.map PartLevel.toBlock)
  | [] => rfl
  | lv :: rest => by
    have hany : (rest.map PartLevel.toBlock).any (fun y => decide (y.quota = 0)) =
        rest.any (fun z => decide (z.quota = 0)) := List.any_map
    simp only [List.map_cons, dropZeroQuota, hany, PartLevel.toBlock]
    split_ifs <;> simp [map_toBlock_dropZeroQuota rest, PartLevel.toBlock]

private theorem dropZeroQuota_append_zero {β : Type*} {q : β → ℕ} {pref suf : List β} {z : β}
    (hz : q z = 0) (hpos : ∀ x ∈ suf, 0 < q x) :
    dropZeroQuota q (pref ++ z :: suf) = suf := by
  induction pref with
  | nil =>
    have hno : suf.any (fun x => decide (q x = 0)) = false :=
      List.any_eq_false.mpr fun x hx => by simp [(hpos x hx).ne']
    simp [dropZeroQuota, hno, hz]
  | cons x pref ih =>
    have hany : (pref ++ z :: suf).any (fun y => decide (q y = 0)) = true :=
      List.any_eq_true.mpr ⟨z, by simp, by simp [hz]⟩
    simp [dropZeroQuota, hany, ih]

section Decidable

variable {α : Type} [DecidableEq α]

private theorem disjoint_of_sub_union {a b c d : Finset α} (h : a ⊆ b ∪ c)
    (hb : Disjoint b d) (hc : Disjoint c d) : Disjoint a d :=
  (Finset.disjoint_union_left.mpr ⟨hb, hc⟩).mono_left h

/-- Observable cache configuration of `PartMem`: `m.top ∪ lastMarks m.levels`. -/
@[expose]
def PartMem.cache (m : PartMem α) : Finset α :=
  m.top ∪ lastMarks m.levels

private def ValidMarks : Finset α → List (PartLevel α) → Prop
  | _, [] => True
  | prev, lv :: rest =>
    lv.marks ⊆ lv.pages ∪ prev ∧ lv.marks.card = lv.quota ∧ ValidMarks lv.marks rest

/-- Representation invariant of `PartMem` for cache capacity `k`. -/
def ValidPartMem (k : ℕ) (m : PartMem α) : Prop :=
  ValidPartTracker k m.toTracker ∧ ValidMarks ∅ m.levels

private theorem validMarks_card {prev : Finset α} {lvs : List (PartLevel α)}
    (h : ValidMarks prev lvs) :
    (lastMarksFrom prev lvs).card = lastQuotaFrom prev.card (lvs.map PartLevel.toBlock) := by
  induction lvs generalizing prev with
  | nil => rfl
  | cons lv rest ih =>
    simpa [lastMarksFrom, lastQuotaFrom, PartLevel.toBlock, h.2.1] using ih h.2.2

private theorem validMarks_subset {prev : Finset α} {lvs : List (PartLevel α)}
    (h : ValidMarks prev lvs) :
    lastMarksFrom prev lvs ⊆ blocksPages (lvs.map PartLevel.toBlock) ∪ prev := by
  induction lvs generalizing prev with
  | nil => simp [lastMarksFrom, blocksPages]
  | cons lv rest ih =>
    obtain ⟨hsub, _, hrest⟩ := h
    simp only [lastMarksFrom, List.map_cons, blocksPages, PartLevel.toBlock]
    exact (ih hrest).trans (by finset_card)

private theorem validMarks_append {prev : Finset α} {lvs₁ lvs₂ : List (PartLevel α)} :
    ValidMarks prev (lvs₁ ++ lvs₂) ↔
      ValidMarks prev lvs₁ ∧ ValidMarks (lastMarksFrom prev lvs₁) lvs₂ := by
  induction lvs₁ generalizing prev with
  | nil => simp [ValidMarks, lastMarksFrom]
  | cons lv rest ih =>
    simp only [List.cons_append, ValidMarks, lastMarksFrom, ih]
    tauto

private theorem validMarks_dropZeroQuota {lvs : List (PartLevel α)} (h : ValidMarks ∅ lvs) :
    ValidMarks ∅ (dropZeroQuota PartLevel.quota lvs) ∧
      lastMarks (dropZeroQuota PartLevel.quota lvs) = lastMarks lvs := by
  rcases dropZeroQuota_cases PartLevel.quota lvs with
    ⟨_, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, _, hdrop⟩
  · exact ⟨hdrop.symm ▸ h, congrArg lastMarks hdrop⟩
  · have hzsuf := (validMarks_append.mp h).2
    have hzm : z.marks = ∅ := Finset.card_eq_zero.mp (hzsuf.2.1.trans hz0)
    rw [hdrop]
    exact ⟨hzm ▸ hzsuf.2.2, by simp [lastMarks, lastMarksFrom, hzm]⟩

private theorem validPartMem_cache_card {k : ℕ} {m : PartMem α} (hm : ValidPartMem k m) :
    m.cache.card = m.top.card + lastQuota m.toTracker.blocks := by
  have hsub : lastMarks m.levels ⊆ blocksPages m.toTracker.blocks := by
    simpa [lastMarks, PartMem.toTracker] using validMarks_subset hm.2
  have hdisj : Disjoint m.top (lastMarks m.levels) := hm.1.2.1.mono_right hsub
  rw [PartMem.cache, Finset.card_union_of_disjoint hdisj]
  simpa [lastMarks, lastQuota, PartMem.toTracker] using validMarks_card hm.2

private noncomputable def hitOrPick (M : Finset α) (x : α) : PMF α :=
  if x ∈ M then
    PMF.pure x
  else if hM : M.Nonempty then
    uniformOfFinset M hM
  else
    PMF.pure x

private noncomputable def propagateLevels :
    List (PartLevel α) → α → PMF (List (PartLevel α) × α)
  | [], e => PMF.pure ([], e)
  | lv :: rest, e_in =>
    (hitOrPick lv.marks e_in).bind fun e =>
      (propagateLevels rest e).map fun res =>
        (⟨lv.pages, lv.quota - 1, lv.marks.erase e⟩ :: res.1, res.2)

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
  else if p ∈ blocksPages (m.levels.map PartLevel.toBlock) then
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

private theorem hitOrPick_step_marks {lv : PartLevel α} {rest : List (PartLevel α)}
    {prev pages' prev' : Finset α} {x e out : α}
    (hmsub : lv.marks ⊆ lv.pages ∪ prev) (hmcard : lv.marks.card = lv.quota)
    (hrest : ValidMarks lv.marks rest) (herase : (lv.pages ∪ prev).erase x = pages' ∪ prev')
    (hx_rest : x ∉ blocksPages (rest.map PartLevel.toBlock))
    (heM : e ∈ lv.marks) (he_iff : e = x ↔ x ∈ lv.marks)
    (hout_mem : out ∈ lastMarksFrom lv.marks rest)
    (hout_iff : out = e ↔ e ∈ lastMarksFrom lv.marks rest) :
    lv.marks.erase e ⊆ pages' ∪ prev' ∧
      (lv.marks.erase e).card = lv.quota - 1 ∧
      (out = x ↔ x ∈ lastMarksFrom lv.marks rest) := by
  refine ⟨?_, by rw [Finset.card_erase_of_mem heM, hmcard], ?_⟩
  · rw [← herase]
    intro y hy
    obtain ⟨hne, hyM⟩ := Finset.mem_erase.mp hy
    refine Finset.mem_erase.mpr ⟨fun hyx => ?_, hmsub hyM⟩
    subst hyx
    exact hne (he_iff.mpr hyM).symm
  · by_cases hxM : x ∈ lv.marks
    · simpa [he_iff.mpr hxM] using hout_iff
    · have hnot : x ∉ lastMarksFrom lv.marks rest := fun h =>
        (Finset.mem_union.mp (validMarks_subset hrest h)).elim hx_rest hxM
      have hne : out ≠ x := fun h => hnot (h ▸ hout_mem)
      simp [hnot, hne]

private theorem propagateLevels_spec {k : ℕ} {prev : Finset α} {lvs : List (PartLevel α)} {e_in : α}
    (hbs : ValidBlocks k 1 prev.card (lvs.map PartLevel.toBlock))
    (hmarks : ValidMarks prev lvs)
    (hprev : Disjoint prev (blocksPages (lvs.map PartLevel.toBlock)))
    (he_in : e_in ∈ prev)
    {res : List (PartLevel α) × α} (hres : res ∈ (propagateLevels lvs e_in).support) :
    res.1.map PartLevel.toBlock = decQuotas (lvs.map PartLevel.toBlock) ∧
      ValidMarks (prev.erase e_in) res.1 ∧
      res.2 ∈ lastMarksFrom prev lvs ∧
      lastMarksFrom (prev.erase e_in) res.1 = (lastMarksFrom prev lvs).erase res.2 ∧
      (res.2 = e_in ↔ e_in ∈ lastMarksFrom prev lvs) := by
  induction lvs generalizing prev e_in res with
  | nil =>
    supp_cases hres [propagateLevels]
    exact ⟨rfl, trivial, by simpa [lastMarksFrom] using he_in, rfl,
      by simp [lastMarksFrom, he_in]⟩
  | cons lv rest ih =>
    obtain ⟨hd, hqpos, _, _, hrest_bs⟩ := hbs
    obtain ⟨hmsub, hmcard, hrest⟩ := hmarks
    simp only [List.map_cons, blocksPages, PartLevel.toBlock, Finset.disjoint_union_right] at hprev
    supp_cases hres [propagateLevels] with ⟨e, he_supp, res₁, hres₁, rfl⟩
    obtain ⟨heM, he_iff⟩ := mem_support_hitOrPick (Finset.card_pos.mp (hmcard ▸ hqpos)) he_supp
    obtain ⟨hmap, hmarks₁, hout_mem, hlast, hout_iff⟩ := ih
      (by simpa [PartLevel.toBlock, hmcard] using hrest_bs) hrest
      (disjoint_of_sub_union hmsub hd hprev.2) heM hres₁
    have herase : (lv.pages ∪ prev).erase e_in = lv.pages ∪ prev.erase e_in := by
      rw [Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hprev.1 he_in)]
    obtain ⟨hsub', hcard', hiff'⟩ := hitOrPick_step_marks hmsub hmcard hrest herase
      (Finset.disjoint_left.mp hprev.2 he_in) heM he_iff hout_mem hout_iff
    exact ⟨by simp [PartLevel.toBlock, decQuotas, hmap], ⟨hsub', hcard', hmarks₁⟩,
      hout_mem, hlast, hiff'⟩

private theorem promoteLevels_spec {k : ℕ} {prev : Finset α} {lvs : List (PartLevel α)} {p : α}
    (hbs : ValidBlocks k 1 prev.card (lvs.map PartLevel.toBlock))
    (hmarks : ValidMarks prev lvs)
    (hprev : Disjoint prev (blocksPages (lvs.map PartLevel.toBlock)))
    (hp_lvs : p ∈ blocksPages (lvs.map PartLevel.toBlock))
    {res : List (PartLevel α) × α} (hres : res ∈ (promoteLevels lvs p).support) :
    res.1.map PartLevel.toBlock = promoteBlocks (lvs.map PartLevel.toBlock) p ∧
      ValidMarks prev res.1 ∧
      res.2 ∈ lastMarksFrom prev lvs ∧
      lastMarksFrom prev res.1 = (lastMarksFrom prev lvs).erase res.2 ∧
      (res.2 = p ↔ p ∈ lastMarksFrom prev lvs) := by
  induction lvs generalizing prev res with
  | nil => simp [blocksPages] at hp_lvs
  | cons lv rest ih =>
    obtain ⟨hd, hqpos, _, _, hrest_bs⟩ := hbs
    obtain ⟨hmsub, hmcard, hrest⟩ := hmarks
    simp only [List.map_cons, blocksPages, PartLevel.toBlock, Finset.disjoint_union_right] at hprev
    have hlv_disj := disjoint_of_sub_union hmsub hd hprev.2
    have hrest_bs' : ValidBlocks k 1 lv.marks.card (rest.map PartLevel.toBlock) := by
      simpa [PartLevel.toBlock, hmcard] using hrest_bs
    supp_cases hres [promoteLevels] with
      ⟨hp_lv, e, he_supp, res₁, hres₁, rfl⟩ | ⟨hp_lv, res₁, hres₁, rfl⟩
    · obtain ⟨heM, he_iff⟩ := mem_support_hitOrPick (Finset.card_pos.mp (hmcard ▸ hqpos)) he_supp
      obtain ⟨hmap, hmarks₁, hout_mem, hlast, hout_iff⟩ :=
        propagateLevels_spec hrest_bs' hrest hlv_disj heM hres₁
      have herase : (lv.pages ∪ prev).erase p = lv.pages.erase p ∪ prev := by
        rw [Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hprev.1 hp_lv)]
      obtain ⟨hsub', hcard', hiff'⟩ := hitOrPick_step_marks hmsub hmcard hrest herase
        (Finset.disjoint_left.mp hd hp_lv) heM he_iff hout_mem hout_iff
      exact ⟨by simp [PartLevel.toBlock, promoteBlocks, hp_lv, hmap], ⟨hsub', hcard', hmarks₁⟩,
        hout_mem, hlast, hiff'⟩
    · have hp_rest : p ∈ blocksPages (rest.map PartLevel.toBlock) :=
        (Finset.mem_union.mp hp_lvs).resolve_left hp_lv
      obtain ⟨hmap, hmarks₁, hout_mem, hlast, hout_iff⟩ := ih hrest_bs' hrest hlv_disj hp_rest hres₁
      exact ⟨by simp [PartLevel.toBlock, promoteBlocks, hp_lv, hmap], ⟨hmsub, hmcard, hmarks₁⟩,
        hout_mem, hlast, hout_iff⟩

private theorem validPartMem_init {k : ℕ} {s₀ : Finset α} (hs₀ : ValidCache k s₀) :
    ValidPartMem k ⟨[], s₀⟩ ∧ (⟨[], s₀⟩ : PartMem α).cache = s₀ :=
  ⟨⟨validPartTracker_init hs₀, trivial⟩, by simp [PartMem.cache, lastMarks, lastMarksFrom]⟩

private theorem validPartMem_step {k : ℕ} (hk : 0 < k) {m : PartMem α} (p : α)
    (hm : ValidPartMem k m) {m' : PartMem α} (hm' : m' ∈ (partitionStep k m p).support) :
    ValidPartMem k m' ∧ ValidStep k m.cache p m'.cache := by
  dsimp only [partitionStep] at hm'
  have hcard_cache := validPartMem_cache_card hm
  have hle_k : m.cache.card ≤ k := hcard_cache ▸ hm.1.2.2.1
  have htr_step := validPartTracker_step hk hm.1 p
  have hlast_sub : lastMarks m.levels ⊆ blocksPages m.toTracker.blocks := by
    simpa [lastMarks, PartMem.toTracker] using validMarks_subset hm.2
  supp_cases hm' with ⟨hp_top, rfl⟩ | ⟨hp_top, ⟨hp_lvs, res, hres, rfl⟩ | ⟨hp_lvs, hm'⟩⟩
  · exact ⟨hm, validStep_hit hle_k (Finset.mem_union_left _ hp_top)⟩
  · set lvs' := dropZeroQuota PartLevel.quota res.1
    obtain ⟨hmap, hmarks, hout_mem, hlast, hout_iff⟩ :=
      promoteLevels_spec hm.1.1 hm.2 (Finset.disjoint_empty_left _) hp_lvs hres
    obtain ⟨hdrop_marks, hdrop_last⟩ := validMarks_dropZeroQuota hmarks
    replace hdrop_last : lastMarks lvs' = (lastMarks m.levels).erase res.2 := hdrop_last.trans hlast
    have htr_eq : (⟨lvs', insert p m.top⟩ : PartMem α).toTracker =
        stepPartTracker k m.toTracker p := by
      simp [lvs', PartMem.toTracker, stepPartTracker, hp_top, hp_lvs,
        map_toBlock_dropZeroQuota, hmap]
    refine ⟨⟨htr_eq ▸ htr_step, hdrop_marks⟩, ?_⟩
    by_cases hp_cache : p ∈ m.cache
    · have hp_last : p ∈ lastMarks m.levels := (Finset.mem_union.mp hp_cache).resolve_left hp_top
      simpa [PartMem.cache, hdrop_last, hout_iff.mpr hp_last, Finset.insert_union,
        ← Finset.union_insert, Finset.insert_erase hp_last] using validStep_hit hle_k hp_cache
    · have hout_not_top : res.2 ∉ m.top :=
        Finset.disjoint_right.mp (hm.1.2.1.mono_right hlast_sub) hout_mem
      simpa [PartMem.cache, hdrop_last, Finset.insert_union, Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem hout_not_top] using
        validStep_replace hle_k hp_cache (Finset.mem_union_right _ hout_mem)
  · have hp_cache : p ∉ m.cache := fun h =>
      (Finset.mem_union.mp h).elim hp_top fun hl => hp_lvs (hlast_sub hl)
    rcases hm' with ⟨hlt, rfl⟩ | ⟨hlt, ⟨_, e, he_cache, rfl⟩ | ⟨hne, _⟩⟩
    · have htr_eq : (⟨m.levels, insert p m.top⟩ : PartMem α).toTracker =
          stepPartTracker k m.toTracker p := by
        simp [PartMem.toTracker, stepPartTracker, hp_top, hp_lvs,
          show m.top.card + lastQuota (m.levels.map PartLevel.toBlock) < k from hcard_cache ▸ hlt]
      refine ⟨⟨htr_eq ▸ htr_step, hm.2⟩, ?_⟩
      simpa [PartMem.cache, Finset.insert_union] using validStep_insert hlt hp_cache
    · have hCcard : m.cache.card = k := le_antisymm hle_k (Nat.not_lt.mp hlt)
      rw [mem_support_uniformOfFinset_iff] at he_cache
      set raw := m.levels ++ [⟨m.top, k - 1, m.cache.erase e⟩]
      set lvs' := dropZeroQuota PartLevel.quota raw
      have hraw_marks : ValidMarks ∅ raw := validMarks_append.mpr
        ⟨hm.2, Finset.erase_subset e m.cache,
          by rw [Finset.card_erase_of_mem he_cache, hCcard], trivial⟩
      obtain ⟨hdrop_marks, hdrop_last⟩ := validMarks_dropZeroQuota hraw_marks
      have htr_eq : (⟨lvs', {p}⟩ : PartMem α).toTracker = stepPartTracker k m.toTracker p := by
        simp [lvs', raw, PartMem.toTracker, stepPartTracker, hp_top, hp_lvs,
          show ¬ m.top.card + lastQuota (m.levels.map PartLevel.toBlock) < k from hcard_cache ▸ hlt,
          map_toBlock_dropZeroQuota, PartLevel.toBlock]
      have hcache_eq : (⟨lvs', {p}⟩ : PartMem α).cache = insert p (m.cache.erase e) := by
        rw [PartMem.cache, hdrop_last, lastMarks, lastMarksFrom_append]
        simp [lastMarksFrom, Finset.singleton_union]
      rw [hcache_eq]
      exact ⟨⟨htr_eq ▸ htr_step, hdrop_marks⟩, validStep_replace hle_k hp_cache he_cache⟩
    · exact absurd (Finset.card_pos.mp (le_antisymm hle_k (Nat.not_lt.mp hlt) ▸ hk)) hne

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

/-! ### Exact hierarchical mark distribution law (`partLaw`) -/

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

/-- `partLaw` on `initPartTracker s₀` is the point mass at `⟨[], s₀⟩`. -/
theorem partLaw_initPartTracker (s₀ : Finset α) :
    partLaw (initPartTracker s₀) = PMF.pure ⟨[], s₀⟩ := by
  simp [partLaw, initPartTracker, levelsLaw]

private theorem elig_card_and_nonempty {prev : Finset α} {b : PartBlock α}
    (hd : Disjoint b.pages prev) (hqeq : b.quota + 1 = b.pages.card + prev.card) :
    (b.pages ∪ prev).card = b.quota + 1 ∧ ((b.pages ∪ prev).powersetCard b.quota).Nonempty := by
  have hcard : (b.pages ∪ prev).card = b.quota + 1 := by
    rw [Finset.card_union_of_disjoint hd]
    omega
  exact ⟨hcard, Finset.powersetCard_nonempty.mpr (by omega)⟩

private theorem levelsLaw_cons {b : PartBlock α} {bs : List (PartBlock α)} {prev : Finset α}
    (hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty) :
    levelsLaw (b :: bs) prev =
      (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).bind fun M =>
        (levelsLaw bs M).map fun rest => ⟨b.pages, b.quota, M⟩ :: rest := by
  simp only [levelsLaw, dite_eq_left hne]

private theorem levelsLaw_support {k minQ : ℕ} {prev : Finset α} {bs : List (PartBlock α)}
    (hbs : ValidBlocks k minQ prev.card bs) (hprev : Disjoint prev (blocksPages bs))
    {lvs : List (PartLevel α)} (hlvs : lvs ∈ (levelsLaw bs prev).support) :
    lvs.map PartLevel.toBlock = bs ∧ ValidMarks prev lvs := by
  induction bs generalizing prev lvs with
  | nil =>
    supp_cases hlvs [levelsLaw]
    exact ⟨rfl, trivial⟩
  | cons b bs ih =>
    obtain ⟨hd, _, _, hqeq, hrest⟩ := hbs
    simp only [blocksPages, Finset.disjoint_union_right] at hprev
    obtain ⟨_, hne⟩ := elig_card_and_nonempty hprev.1.symm hqeq
    supp_cases hlvs [levelsLaw_cons hne] with ⟨M, hM, rest, hrest_supp, rfl⟩
    rw [mem_support_uniformOfFinset_iff, Finset.mem_powersetCard] at hM
    obtain ⟨hmap, hmarks⟩ :=
      ih (hM.2.symm ▸ hrest) (disjoint_of_sub_union hM.1 hd hprev.2) hrest_supp
    exact ⟨by simp [PartLevel.toBlock, hmap], ⟨hM.1, hM.2, hmarks⟩⟩

private theorem hitOrPick_map_erase {M : Finset α} {x : α} :
    (hitOrPick M x).map (fun e => M.erase e) =
      if x ∈ M then PMF.pure (M.erase x) else uniformErase M := by
  unfold hitOrPick uniformErase
  by_cases hx : x ∈ M
  · simp [hx]
  · by_cases hM : M.Nonempty
    · simp [hx, hM]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hM]

private theorem uniformOfFinset_bind_hitOrPick_propagate {prev pages' prev' : Finset α}
    {b : PartBlock α} {bs : List (PartBlock α)} {x : α}
    (hqpos : 0 < b.quota) (hx_elig : x ∈ b.pages ∪ prev)
    (herase_elig : (b.pages ∪ prev).erase x = pages' ∪ prev')
    (hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty)
    (hprop : ∀ M, M ⊆ b.pages ∪ prev → M.card = b.quota → ∀ e ∈ M,
      (levelsLaw bs M).bind (fun rest => (propagateLevels rest e).map Prod.fst) =
        levelsLaw (decQuotas bs) (M.erase e)) :
    (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).bind (fun M =>
      (levelsLaw bs M).bind fun rest =>
        (hitOrPick M x).bind fun e =>
          (propagateLevels rest e).map fun res =>
            ⟨pages', b.quota - 1, M.erase e⟩ :: res.1) =
    levelsLaw (⟨pages', b.quota - 1⟩ :: decQuotas bs) prev' := by
  have hle : b.quota ≤ (b.pages ∪ prev).card := Finset.powersetCard_nonempty.mp hne
  have hne' : ((pages' ∪ prev').powersetCard (b.quota - 1)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by
      rw [← herase_elig, Finset.card_erase_of_mem hx_elig]
      omega)
  calc
    _ = (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).bind (fun M =>
          (hitOrPick M x).bind fun e =>
            (levelsLaw (decQuotas bs) (M.erase e)).map fun rest' =>
              ⟨pages', b.quota - 1, M.erase e⟩ :: rest') := by
        refine bind_congr_on_support _ _ _ fun M hM => ?_
        rw [mem_support_uniformOfFinset_iff, Finset.mem_powersetCard] at hM
        rw [PMF.bind_comm]
        refine bind_congr_on_support _ _ _ fun e he => ?_
        simpa only [pmf_norm] using
          congrArg (PMF.map fun rest' => ⟨pages', b.quota - 1, M.erase e⟩ :: rest')
            (hprop M hM.1 hM.2 e (mem_support_hitOrPick (Finset.card_pos.mp (hM.2 ▸ hqpos)) he).1)
    _ = ((uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).bind fun M =>
          if x ∈ M then PMF.pure (M.erase x) else uniformErase M).bind fun M' =>
            (levelsLaw (decQuotas bs) M').map fun rest' =>
              ⟨pages', b.quota - 1, M'⟩ :: rest' := by
        rw [PMF.bind_bind]
        refine bind_congr_on_support _ _ _ fun M _ => ?_
        rw [← hitOrPick_map_erase]
        simp only [pmf_norm]
    _ = (uniformOfFinset ((pages' ∪ prev').powersetCard (b.quota - 1)) hne').bind fun M' =>
          (levelsLaw (decQuotas bs) M').map fun rest' =>
            ⟨pages', b.quota - 1, M'⟩ :: rest' := by
        congr 1
        rw [uniformOfFinset_powersetCard_hitOrErase hx_elig hqpos hle]
        congr 1
        simp only [herase_elig]
    _ = levelsLaw (⟨pages', b.quota - 1⟩ :: decQuotas bs) prev' :=
        (levelsLaw_cons (b := ⟨pages', b.quota - 1⟩) hne').symm

private theorem levelsLaw_bind_propagate {k : ℕ} {prev : Finset α} {bs : List (PartBlock α)} {x : α}
    (hbs : ValidBlocks k 1 prev.card bs) (hprev : Disjoint prev (blocksPages bs)) (hx : x ∈ prev) :
    (levelsLaw bs prev).bind (fun lvs => (propagateLevels lvs x).map Prod.fst) =
      levelsLaw (decQuotas bs) (prev.erase x) := by
  induction bs generalizing prev x with
  | nil => simp [levelsLaw, decQuotas, propagateLevels]
  | cons b bs ih =>
    obtain ⟨hd, hqpos, _, hqeq, hrest⟩ := hbs
    simp only [blocksPages, Finset.disjoint_union_right] at hprev
    obtain ⟨_, hne⟩ := elig_card_and_nonempty hprev.1.symm hqeq
    have herase : (b.pages ∪ prev).erase x = b.pages ∪ prev.erase x := by
      rw [Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hprev.1 hx)]
    simp only [levelsLaw_cons hne, decQuotas, propagateLevels, pmf_norm]
    exact uniformOfFinset_bind_hitOrPick_propagate hqpos (Finset.mem_union_right _ hx) herase hne
      fun M hMsub hMcard e heM =>
        ih (hMcard.symm ▸ hrest) (disjoint_of_sub_union hMsub hd hprev.2) heM

private theorem levelsLaw_bind_promote {k : ℕ} {prev : Finset α} {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocks k 1 prev.card bs) (hprev : Disjoint prev (blocksPages bs))
    (hp_bs : p ∈ blocksPages bs) :
    (levelsLaw bs prev).bind (fun lvs => (promoteLevels lvs p).map Prod.fst) =
      levelsLaw (promoteBlocks bs p) prev := by
  induction bs generalizing prev with
  | nil => simp [blocksPages] at hp_bs
  | cons b bs ih =>
    obtain ⟨hd, hqpos, _, hqeq, hrest⟩ := hbs
    simp only [blocksPages, Finset.disjoint_union_right] at hprev
    obtain ⟨_, hne⟩ := elig_card_and_nonempty hprev.1.symm hqeq
    by_cases hp_b : p ∈ b.pages
    · have herase : (b.pages ∪ prev).erase p = b.pages.erase p ∪ prev := by
        rw [Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hprev.1 hp_b)]
      simp only [promoteBlocks, hp_b, ↓reduceIte, levelsLaw_cons hne, promoteLevels, pmf_norm]
      exact uniformOfFinset_bind_hitOrPick_propagate hqpos (Finset.mem_union_left _ hp_b) herase hne
        fun M hMsub hMcard e heM =>
          levelsLaw_bind_propagate (hMcard.symm ▸ hrest) (disjoint_of_sub_union hMsub hd hprev.2)
            heM
    · have hp_rest : p ∈ blocksPages bs := (Finset.mem_union.mp hp_bs).resolve_left hp_b
      simp only [promoteBlocks, hp_b, ↓reduceIte, levelsLaw_cons hne, promoteLevels, pmf_norm]
      refine bind_congr_on_support _ _ _ fun M hM => ?_
      rw [mem_support_uniformOfFinset_iff, Finset.mem_powersetCard] at hM
      simpa only [pmf_norm] using
        congrArg (PMF.map fun rest' => ⟨b.pages, b.quota, M⟩ :: rest')
          (ih (hM.2.symm ▸ hrest) (disjoint_of_sub_union hM.1 hd hprev.2) hp_rest)

private theorem levelsLaw_append (bs₁ bs₂ : List (PartBlock α)) (prev : Finset α) :
    levelsLaw (bs₁ ++ bs₂) prev =
      (levelsLaw bs₁ prev).bind fun lvs₁ =>
        (levelsLaw bs₂ (lastMarksFrom prev lvs₁)).map fun lvs₂ => lvs₁ ++ lvs₂ := by
  induction bs₁ generalizing prev with
  | nil =>
    simp only [List.nil_append, levelsLaw, lastMarksFrom, PMF.pure_bind]
    exact (PMF.map_id _).symm
  | cons b bs ih =>
    simp only [List.cons_append, levelsLaw, lastMarksFrom, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun M => ?_)
    rw [ih M]
    simp only [pmf_norm]

private theorem levelsLaw_map_dropZeroQuota {k : ℕ} {bs : List (PartBlock α)}
    (hbs : ValidBlocks k 0 0 bs) :
    (levelsLaw bs ∅).map (dropZeroQuota PartLevel.quota) =
      levelsLaw (dropZeroQuota PartBlock.quota bs) ∅ := by
  rcases dropZeroQuota_cases PartBlock.quota bs with
    ⟨hpos, hdrop⟩ | ⟨pref, z, suf, rfl, hz0, hpos, hdrop⟩
  · rw [hdrop]
    refine (map_congr_on_support _ _ id fun lvs hlvs => ?_).trans (PMF.map_id _)
    have hmap := (levelsLaw_support hbs (Finset.disjoint_empty_left _) hlvs).1
    exact dropZeroQuota_eq_self fun lv hlv => hpos lv.toBlock (hmap ▸ List.mem_map_of_mem hlv)
  · rw [hdrop, levelsLaw_append, PMF.map_bind,
      ← PMF.bind_const (levelsLaw pref ∅) (levelsLaw suf ∅)]
    refine bind_congr_on_support _ _ _ fun lvs₁ _ => ?_
    have hpure : uniformOfFinset ({∅} : Finset (Finset α)) (Finset.singleton_nonempty ∅) =
        PMF.pure ∅ := by
      ext M
      by_cases hM : M = ∅ <;> simp [uniformOfFinset_apply, hM, PMF.pure_apply]
    have hzsuf : levelsLaw (z :: suf) (lastMarksFrom ∅ lvs₁) =
        (levelsLaw suf ∅).map fun rest => ⟨z.pages, 0, ∅⟩ :: rest := by
      simp only [levelsLaw, hz0, Finset.powersetCard_zero,
        dite_eq_left (Finset.singleton_nonempty ∅), hpure, PMF.pure_bind]
    have hsuf : ValidBlocks k 0 0 suf := hz0 ▸ hbs.of_append.2.2.2.2
    rw [hzsuf, PMF.map_comp, PMF.map_comp]
    refine (map_congr_on_support _ _ id fun lvs₂ hlvs₂ => ?_).trans (PMF.map_id _)
    have hmap₂ := (levelsLaw_support hsuf (Finset.disjoint_empty_left _) hlvs₂).1
    exact dropZeroQuota_append_zero (z := ⟨z.pages, 0, ∅⟩) rfl fun lv hlv =>
      hpos lv.toBlock (hmap₂ ▸ List.mem_map_of_mem hlv)

/-- **Exact distribution invariant of McGeoch–Sleator Partition.** Stepping `partLaw tr` by
`partitionStep` on any request `p` yields `partLaw (stepPartTracker k tr p)`. -/
theorem partLaw_bind_partitionStep {k : ℕ} (hk : 0 < k) {tr : PartTracker α}
    (htr : ValidPartTracker k tr) (p : α) :
    (partLaw tr).bind (fun m => partitionStep k m p) = partLaw (stepPartTracker k tr p) := by
  have ⟨hblocks, _, hsum_le, _⟩ := htr
  have hsupp : ∀ lvs ∈ (levelsLaw tr.blocks ∅).support,
      lvs.map PartLevel.toBlock = tr.blocks ∧
        (⟨lvs, tr.top⟩ : PartMem α).cache.card = tr.top.card + lastQuota tr.blocks := by
    intro lvs hlvs
    obtain ⟨hmap, hmarks⟩ := levelsLaw_support hblocks (Finset.disjoint_empty_left _) hlvs
    have hm : ValidPartMem k ⟨lvs, tr.top⟩ := ⟨by simpa [PartMem.toTracker, hmap] using htr, hmarks⟩
    exact ⟨hmap, by simpa [PartMem.toTracker, hmap] using validPartMem_cache_card hm⟩
  by_cases hp_top : p ∈ tr.top
  · simp only [stepPartTracker, hp_top, ↓reduceIte, partLaw, pmf_norm]
    conv_rhs => rw [← PMF.bind_pure_comp]
    exact bind_congr_on_support _ _ _ fun lvs _ => by
      simp [Function.comp_apply, partitionStep, hp_top]
  · by_cases hp_bs : p ∈ blocksPages tr.blocks
    · simp only [stepPartTracker, hp_top, hp_bs, ↓reduceIte, partLaw, pmf_norm]
      obtain ⟨hraw, _, _, _⟩ := promoteBlocks_spec hblocks hp_bs
      rw [← levelsLaw_map_dropZeroQuota hraw,
        ← levelsLaw_bind_promote hblocks (Finset.disjoint_empty_left _) hp_bs]
      simp only [pmf_norm]
      exact bind_congr_on_support _ _ _ fun lvs hlvs => by
        simp only [partitionStep, hp_top, (hsupp lvs hlvs).1, hp_bs, ↓reduceIte]
    · by_cases hlt : tr.top.card + lastQuota tr.blocks < k
      · simp only [stepPartTracker, hp_top, hp_bs, hlt, ↓reduceIte, partLaw, pmf_norm]
        conv_rhs => rw [← PMF.bind_pure_comp]
        refine bind_congr_on_support _ _ _ fun lvs hlvs => ?_
        obtain ⟨hmap, hccard⟩ := hsupp lvs hlvs
        simp [Function.comp_apply, partitionStep, hp_top, hmap, hp_bs, hccard, hlt]
      · simp only [stepPartTracker, hp_top, hp_bs, hlt, ↓reduceIte, partLaw, pmf_norm]
        have hsum_eq : tr.top.card + lastQuota tr.blocks = k :=
          le_antisymm hsum_le (Nat.not_lt.mp hlt)
        rw [← levelsLaw_map_dropZeroQuota (validBlocks_append_top hk htr hsum_eq), levelsLaw_append]
        simp only [pmf_norm]
        refine bind_congr_on_support _ _ _ fun lvs hlvs => ?_
        obtain ⟨hmap, hccard'⟩ := hsupp lvs hlvs
        have hccard : (⟨lvs, tr.top⟩ : PartMem α).cache.card = k := hccard'.trans hsum_eq
        have hCne : (⟨lvs, tr.top⟩ : PartMem α).cache.Nonempty := Finset.card_pos.mp (hccard ▸ hk)
        have hne_pc : ((tr.top ∪ lastMarksFrom ∅ lvs).powersetCard (k - 1)).Nonempty :=
          Finset.powersetCard_nonempty.mpr (by
            change (⟨lvs, tr.top⟩ : PartMem α).cache.card ≥ k - 1
            omega)
        simp only [partitionStep, hp_top, hmap, hp_bs, hccard, lt_irrefl, ↓reduceIte,
          dite_eq_left hCne, levelsLaw, dite_eq_left hne_pc]
        rw [← uniformOfFinset_powersetCard_sub_one (S := tr.top ∪ lastMarksFrom ∅ lvs) hk hccard]
        simp only [pmf_norm, PartMem.cache, lastMarks, ← PMF.bind_pure_comp, Function.comp_def]

/-! ### Exact rational single-step and multi-step expected cost -/

private theorem toOuterMeasure_levelsLaw_cons {b : PartBlock α} {bs : List (PartBlock α)}
    {prev : Finset α} (hne : ((b.pages ∪ prev).powersetCard b.quota).Nonempty)
    (P : Finset α → Prop) :
    (levelsLaw (b :: bs) prev).toOuterMeasure {lvs | P (lastMarksFrom prev lvs)} =
      ∑' M, uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne M *
        (levelsLaw bs M).toOuterMeasure {rest | P (lastMarksFrom M rest)} := by
  simp only [levelsLaw_cons hne, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  rfl

omit [DecidableEq α] in
private theorem toOuterMeasure_uniform_powersetCard_mem {S : Finset α} {p : α} {q : ℕ}
    (hp : p ∈ S) (hcard : S.card = q + 1) :
    (uniformOfFinset (S.powersetCard q)
        (Finset.powersetCard_nonempty.mpr (by omega))).toOuterMeasure {M | p ∈ M} =
      ENNReal.ofReal ((q : ℝ) / ((q : ℝ) + 1)) := by
  have hne : (S.powersetCard q).Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  have htot := toOuterMeasure_add_compl_ennreal (uniformOfFinset (S.powersetCard q) hne) {M | p ∈ M}
  have hnotmem : (uniformOfFinset (S.powersetCard q) hne).toOuterMeasure {M | p ∈ M}ᶜ =
      ((q + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simpa [hcard, Set.compl_ofPred] using
      toOuterMeasure_uniformOfFinset_powersetCard_notMem hp (t := q) (by omega)
  rw [hnotmem] at htot
  rw [ENNReal.eq_sub_of_add_eq (by simp [ENNReal.inv_eq_top]) htot]
  have hq1pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hsub_real : (1 : ℝ) - ((q : ℝ) + 1)⁻¹ = (q : ℝ) / ((q : ℝ) + 1) := by
    field_simp [hq1pos.ne']
    ring
  rw [← hsub_real, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos hq1pos]
  norm_cast

private theorem toOuterMeasure_levelsLaw_mem_cons {k : ℕ} {prev : Finset α}
    {b : PartBlock α} {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocks k 1 prev.card (b :: bs)) (hprev : Disjoint prev (blocksPages (b :: bs)))
    (hp_elig : p ∈ b.pages ∪ prev) (hp_not_bs : p ∉ blocksPages bs)
    (hrec : ∀ M : Finset α, M ⊆ b.pages ∪ prev → M.card = b.quota → p ∈ M →
      (levelsLaw bs M).toOuterMeasure {rest | p ∈ lastMarksFrom M rest} =
        ENNReal.ofReal (tailHitProb bs)) :
    (levelsLaw (b :: bs) prev).toOuterMeasure {lvs | p ∈ lastMarksFrom prev lvs} =
      ENNReal.ofReal (tailHitProb (b :: bs)) := by
  obtain ⟨hd, _, _, hqeq, hrest⟩ := hbs
  simp only [blocksPages, Finset.disjoint_union_right] at hprev
  obtain ⟨helig_card, hne⟩ := elig_card_and_nonempty hprev.1.symm hqeq
  rw [toOuterMeasure_levelsLaw_cons hne (p ∈ ·)]
  have hinner : ∀ M ∈ (uniformOfFinset ((b.pages ∪ prev).powersetCard b.quota) hne).support,
      (levelsLaw bs M).toOuterMeasure {rest | p ∈ lastMarksFrom M rest} =
        ({M' | p ∈ M'} : Set (Finset α)).indicator 1 M * ENNReal.ofReal (tailHitProb bs) := by
    intro M hM
    rw [mem_support_uniformOfFinset_iff, Finset.mem_powersetCard] at hM
    by_cases hpM : p ∈ M
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hpM, ↓reduceIte, Pi.one_apply, one_mul]
      exact hrec M hM.1 hM.2 hpM
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hpM, ↓reduceIte, zero_mul,
        PMF.toOuterMeasure_apply_eq_zero_iff]
      refine Set.disjoint_left.mpr fun rest hrest_supp hmem => ?_
      obtain ⟨hmap, hmarks⟩ := levelsLaw_support (hM.2.symm ▸ hrest)
        (disjoint_of_sub_union hM.1 hd hprev.2) hrest_supp
      exact (Finset.mem_union.mp (hmap ▸ validMarks_subset hmarks hmem)).elim hp_not_bs hpM
  rw [tsum_mul_congr_support _ hinner]
  simp_rw [← mul_assoc]
  rw [ENNReal.tsum_mul_right, ← toOuterMeasure_eq_tsum_mul_indicator,
    toOuterMeasure_uniform_powersetCard_mem hp_elig helig_card,
    ← ENNReal.ofReal_mul (by positivity)]
  simp [tailHitProb]

private theorem toOuterMeasure_levelsLaw_mem_of_mem_prev {k : ℕ} {prev : Finset α}
    {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocks k 1 prev.card bs) (hprev : Disjoint prev (blocksPages bs)) (hp : p ∈ prev) :
    (levelsLaw bs prev).toOuterMeasure {lvs | p ∈ lastMarksFrom prev lvs} =
      ENNReal.ofReal (tailHitProb bs) := by
  induction bs generalizing prev with
  | nil => simp [levelsLaw, lastMarksFrom, hp, tailHitProb]
  | cons b bs ih =>
    have hprev' := hprev
    simp only [blocksPages, Finset.disjoint_union_right] at hprev'
    exact toOuterMeasure_levelsLaw_mem_cons hbs hprev (Finset.mem_union_right _ hp)
      (Finset.disjoint_left.mp hprev'.2 hp) fun M hMsub hMcard hpM =>
        ih (hMcard.symm ▸ hbs.2.2.2.2) (disjoint_of_sub_union hMsub hbs.1 hprev'.2) hpM

private theorem toOuterMeasure_levelsLaw_notMem {k : ℕ} {prev : Finset α}
    {bs : List (PartBlock α)} {p : α}
    (hbs : ValidBlocks k 1 prev.card bs) (hprev : Disjoint prev (blocksPages bs))
    (hp_prev : p ∉ prev) :
    (levelsLaw bs prev).toOuterMeasure {lvs | p ∉ lastMarksFrom prev lvs} =
      ENNReal.ofReal (blocksMissProb p bs) := by
  induction bs generalizing prev with
  | nil => simp [levelsLaw, lastMarksFrom, hp_prev, blocksMissProb]
  | cons b bs ih =>
    have hprev' := hprev
    simp only [blocksPages, Finset.disjoint_union_right] at hprev'
    obtain ⟨_, hne⟩ := elig_card_and_nonempty hprev'.1.symm hbs.2.2.2.1
    simp only [blocksMissProb]
    by_cases hp_b : p ∈ b.pages
    · simp only [hp_b, ↓reduceIte]
      have hhit := toOuterMeasure_levelsLaw_mem_cons hbs hprev (Finset.mem_union_left _ hp_b)
        (Finset.disjoint_left.mp hbs.1 hp_b) fun M hMsub hMcard hpM =>
          toOuterMeasure_levelsLaw_mem_of_mem_prev (hMcard.symm ▸ hbs.2.2.2.2)
            (disjoint_of_sub_union hMsub hbs.1 hprev'.2) hpM
      have hsum := toOuterMeasure_add_compl_ennreal (levelsLaw (b :: bs) prev)
        {lvs | p ∈ lastMarksFrom prev lvs}
      rw [hhit, add_comm] at hsum
      have hsub := ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum
      rw [Set.compl_ofPred] at hsub
      have hnn : (0 : ℝ) ≤ (tailHitProb (b :: bs) : ℝ) := by exact_mod_cast tailHitProb_nonneg _
      rw [Rat.cast_sub, Rat.cast_one, ENNReal.ofReal_sub 1 hnn, ENNReal.ofReal_one]
      exact hsub
    · simp only [hp_b, ↓reduceIte]
      rw [toOuterMeasure_levelsLaw_cons hne (p ∉ ·)]
      refine tsum_mul_eq_const_of_support _ fun M hM => ?_
      rw [mem_support_uniformOfFinset_iff, Finset.mem_powersetCard] at hM
      exact ih (hM.2.symm ▸ hbs.2.2.2.2) (disjoint_of_sub_union hM.1 hbs.1 hprev'.2)
        fun hpM => (Finset.mem_union.mp (hM.1 hpM)).elim hp_b hp_prev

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
    have hmiss := toOuterMeasure_levelsLaw_notMem htr.1 (Finset.disjoint_empty_left _)
      (Finset.notMem_empty p)
    rw [toOuterMeasure_eq_tsum_mul_indicator] at hmiss
    refine (tsum_congr fun lvs => ?_).trans hmiss
    by_cases hp : p ∈ lastMarksFrom ∅ lvs <;> simp [hp]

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

end Decidable

end Cslib.DataStructure.Paging
