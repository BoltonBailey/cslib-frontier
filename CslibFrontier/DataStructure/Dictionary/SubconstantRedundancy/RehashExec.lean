/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SeedTruncExec
import CslibFrontier.Languages.Probabilistic.QueryCount.PiChain
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-Level Expected Resampling Query Bounds on Padded Update Histories

Intermediate building block toward `#5349` for [LiLiangYuZhou2024, Section 5.5, Lemma 5.3]
([arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 34–35 / printed pp. 33–34).
Under the repository's regime-switched `P.NodeSeed` adaptation (`trinomialPolyHash` below
`FeistelPerm.childRouterThreshold`) and `P.ConcentrationReady`, this module defines `noncomputable`
multi-step idealized seed-update envelopes (`runIdealTruncSteps`, `execIdealTruncHistory`,
`execIdealSeedSteps`), proves level-`0` and `ℓ → ℓ + 1` expected resampling query-count recurrences
and telescoping bounds across single-key padded update chains (`PaddedStep`, `ChainSteps`), and
transfers arbitrary level-weighted initialization bounds to uniform candidate draws (`seedDrawLaw`)
via `OracleComp.DomPartial`.

Material deviations from [LiLiangYuZhou2024, Section 5.5, Lemma 5.3]:
* Multi-step update bounds (`expectedCost_execIdealTruncHistory_zero_le`,
  `expectedCost_execIdealTruncHistory_succ_le`, `expectedCost_runIdealTruncSteps_le`,
  `expectedCost_execIdealSeedSteps_le`) hold on the `noncomputable` idealized `goodSeedLaw`
  envelope rather than full fuel-bounded dictionary tree execution.
* Multi-step `OracleComp.expectedCost` bounds measure `{0, 1}`-valued per-level query indicators
  (`TreeSchedule.levelQueryCost ℓ`), while `expectedCost_initIdealTrunc_eq_sum` and
  `expectedCost_execInitSeeds_le` measure arbitrary level weights `w : ℕ → ℝ≥0∞`; there are no
  Word-RAM running-time claims on `OracleComp`. Full tree execution and running-time bounds remain
  tracked under `#5349`.

## Main definitions

* `seedDrawLevelCost`, `TreeSchedule.levelQueryCost`: `{0, 1}`-valued per-level query indicators.
* `TreeSchedule.PaddedStep`, `TreeSchedule.mkInsertStep`, `TreeSchedule.mkDeleteStep`,
  `TreeSchedule.ChainSteps`: single-key sentinel-padded update steps and sequential chains.
* `TreeSchedule.runIdealTruncSteps`, `TreeSchedule.execIdealTruncHistory`,
  `TreeSchedule.execIdealSeedSteps`: `noncomputable` multi-step idealized seed update envelopes.

## Main results

* `TreeSchedule.mem_support_execIdealSeedSteps`: global goodness on the final key set.
* `TreeSchedule.expectedCost_initIdealTrunc_eq_sum`, `TreeSchedule.expectedCost_initIdealTrunc_eq`,
  `TreeSchedule.expectedCost_initIdealTrunc_le`: arbitrary-weight and per-level initialization
  `goodSeedSpec` query identities and bounds.
* `TreeSchedule.expectedCost_execIdealTruncHistory_zero_le`,
  `TreeSchedule.expectedCost_execIdealTruncHistory_succ_le`: level-`0` and `ℓ → ℓ + 1` recurrences.
* `TreeSchedule.expectedCost_runIdealTruncSteps_le`,
  `TreeSchedule.expectedCost_execIdealSeedSteps_le`: per-level `goodSeedSpec` telescoping bounds
  preserving the `1 / P.nFloor ℓ` factor.
* `TreeSchedule.expectedCost_execInitSeeds_le`: arbitrary level-weighted `seedDrawLaw`
  initialization bound via `OracleComp.DomPartial`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure Cslib.DataStructure.Dictionary Cslib.OracleComp Cslib.Probability Finset

/-- `{0, 1}`-valued indicator charging `1` on level-`k` candidate seed draws and `0` elsewhere. -/
@[expose] def seedDrawLevelCost (k ℓ : ℕ) : ℝ≥0∞ := if ℓ = k then 1 else 0

namespace TreeSchedule

/-! ## Section 1: Cost Indicators, Padded Update Steps, and Multi-Step Envelopes -/

/-- `{0, 1}`-valued indicator charging `1` on level-`k` good-seed oracle queries, `0` elsewhere. -/
abbrev levelQueryCost (P : TreeSchedule) (k : ℕ) (q : P.GoodSeedQuery) : ℝ≥0∞ :=
  seedDrawLevelCost k q.lvl

/-- Single-key sentinel-padded update step whose `postSet` satisfies the root window. -/
@[ext]
structure PaddedStep (P : TreeSchedule) where
  /-- Active padded key set before the update. -/
  preSet : Finset (Fin P.paddedUniv)
  /-- Active padded key set after the update. -/
  postSet : Finset (Fin P.paddedUniv)
  /-- Distinguished key whose membership may change. -/
  key : Fin P.paddedUniv
  /-- Every key other than `key` has unchanged membership. -/
  diff_key : ∀ x : Fin P.paddedUniv, (x ∈ postSet ↔ x ∈ preSet) ∨ x = key
  /-- Post-step key set satisfies the root occupancy window. -/
  post_bounds : P.nLow 0 ≤ #postSet ∧ #postSet ≤ P.nHigh 0

/-- Single-key insertion `PaddedStep` from `S` to `Insert.insert x S`. -/
abbrev mkInsertStep (P : TreeSchedule) (S : Finset (Fin P.paddedUniv)) (x : Fin P.paddedUniv)
    (hb : P.nLow 0 ≤ #(Insert.insert x S) ∧ #(Insert.insert x S) ≤ P.nHigh 0) : P.PaddedStep where
  preSet := S
  postSet := Insert.insert x S
  key := x
  diff_key y := if h : y = x then Or.inr h else Or.inl (by simp [Finset.mem_insert, h])
  post_bounds := hb

/-- Single-key deletion `PaddedStep` from `S` to `S.erase z`. -/
abbrev mkDeleteStep (P : TreeSchedule) (S : Finset (Fin P.paddedUniv)) (z : Fin P.paddedUniv)
    (hb : P.nLow 0 ≤ #(S.erase z) ∧ #(S.erase z) ≤ P.nHigh 0) : P.PaddedStep where
  preSet := S
  postSet := S.erase z
  key := z
  diff_key y := if h : y = z then Or.inr h else Or.inl (by simp [Finset.mem_erase, h])
  post_bounds := hb

/-- Sequential chaining predicate: each step's `preSet` equals the previous `postSet`, from `S`. -/
@[expose] def ChainSteps {P : TreeSchedule} : Finset (Fin P.paddedUniv) → List P.PaddedStep → Prop
  | _, [] => True
  | S, st :: sts => st.preSet = S ∧ ChainSteps st.postSet sts

/-- `noncomputable` multi-step idealized truncated seed update chain across `sts` on `0 ≤ j < ℓ`. -/
@[expose] noncomputable def runIdealTruncSteps (P : TreeSchedule) (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1)
    (sts : List P.PaddedStep) (ts : P.TruncSeeds ℓ) : OracleComp P.goodSeedSpec (P.TruncSeeds ℓ) :=
  sts.foldlM (fun cur st => StepTruncResult.seeds <$> P.stepIdealTrunc ℓ hℓ st.postSet cur) ts

/-- `noncomputable` idealized truncated execution over levels `0 ≤ j < ℓ` (`ℓ ≤ P.depth + 1`):
initializes prefix seeds on `S₀` via `initIdealTrunc` and runs `runIdealTruncSteps` on `sts`. -/
@[expose] noncomputable def execIdealTruncHistory (P : TreeSchedule) (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1)
    (S₀ : Finset (Fin P.paddedUniv)) (sts : List P.PaddedStep) :
    OracleComp P.goodSeedSpec (P.TruncSeeds ℓ) :=
  P.initIdealTrunc ℓ hℓ S₀ >>= P.runIdealTruncSteps ℓ hℓ sts

/-- `noncomputable` full-tree idealized seed execution across `sts` starting from `S₀`. -/
@[expose] noncomputable def execIdealSeedSteps (P : TreeSchedule) (S₀ : Finset (Fin P.paddedUniv))
    (sts : List P.PaddedStep) : OracleComp P.goodSeedSpec P.SeedAssignment :=
  TruncSeeds.toFull <$> P.execIdealTruncHistory (P.depth + 1) le_rfl S₀ sts

variable {P : TreeSchedule}

private theorem runIdealTruncSteps_cons (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1) (st : P.PaddedStep)
    (sts : List P.PaddedStep) (ts : P.TruncSeeds ℓ) :
    P.runIdealTruncSteps ℓ hℓ (st :: sts) ts =
      ((StepTruncResult.seeds <$> P.stepIdealTrunc ℓ hℓ st.postSet ts) >>=
        P.runIdealTruncSteps ℓ hℓ sts) :=
  List.foldlM_cons

private theorem mem_support_runIdealTruncSteps (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1) :
    ∀ (sts : List P.PaddedStep) {S : Finset (Fin P.paddedUniv)} {ts ts' : P.TruncSeeds ℓ},
      GoodTrunc ℓ S ts → ts' ∈ (P.runIdealTruncSteps ℓ hℓ sts ts).support →
        GoodTrunc ℓ ((sts.map PaddedStep.postSet).getLastD S) ts'
  | [], _, _, _, hg, hts' => eq_of_mem_supportWith_pure hts' ▸ hg
  | st :: sts, _, _, _, _, hts' => by
    supp_cases hts' [runIdealTruncSteps_cons] with ⟨_, ⟨res, hres, rfl⟩, hrest⟩
    simpa only [List.map_cons, List.getLastD_cons] using mem_support_runIdealTruncSteps ℓ hℓ sts
      (mem_support_stepIdealTrunc ℓ hℓ st.postSet st.post_bounds _ hres).1 hrest

/-- Every `seeds` in the support of `execIdealSeedSteps S₀ sts` satisfies `AllGoodSeeds` on the
final key set `(sts.map PaddedStep.postSet).getLastD S₀`. -/
theorem mem_support_execIdealSeedSteps {S₀ : Finset (Fin P.paddedUniv)}
    (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0) (sts : List P.PaddedStep)
    {seeds : P.SeedAssignment} (hs : seeds ∈ (P.execIdealSeedSteps S₀ sts).support) :
    seeds.AllGoodSeeds ((sts.map PaddedStep.postSet).getLastD S₀) := by
  supp_cases hs [execIdealSeedSteps, execIdealTruncHistory] with ⟨ts, ⟨_, hts₀, hrun⟩, rfl⟩
  have hg := mem_support_runIdealTruncSteps (P.depth + 1) le_rfl sts
    (mem_support_initIdealTrunc (P.depth + 1) le_rfl hS₀ hts₀) hrun
  exact ⟨hg.1, fun j hj u => by
    rw [ts.toFull_seed (Nat.lt_succ_of_le hj) hj u]
    exact hg.2 j (Nat.lt_succ_of_le hj) hj u⟩

/-! ## Section 2: Ancestor Traces, Single-Node Fold, and Schedule Arithmetic -/

private structure AncTraceItem (P : TreeSchedule) (k : ℕ) where
  step : P.PaddedStep
  res : P.StepTruncResult k

private noncomputable def ancTrace (k : ℕ) (hk : k ≤ P.depth + 1) :
    List P.PaddedStep → P.TruncSeeds k → OracleComp P.goodSeedSpec (List (AncTraceItem P k))
  | [], _ => pure []
  | st :: sts, a => do
    let res ← P.stepIdealTrunc k hk st.postSet a
    let tr ← ancTrace k hk sts res.seeds
    pure (⟨st, res⟩ :: tr)

private def traceMaskCount {k : ℕ} (tr : List (AncTraceItem P (k + 1))) : ℕ :=
  (tr.map fun item =>
    ∑ p : Fin (P.numNodes k), if item.res.rehashed (Nat.succ_pos k) p then 1 else 0).sum

private noncomputable abbrev traceEvs {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (tr : List (AncTraceItem P ℓ))
    (v : Fin (P.numNodes ℓ)) : List (ResetStep (Finset (P.PrimId ℓ))) :=
  tr.map fun item =>
    ResetStep.mk (item.res.seeds.toFull.primSetAt item.step.postSet ℓ hℓ v)
      (item.res.parentRehashed v)

private theorem stepIdealTrunc_seeds_succ {m : ℕ} (hm1 : m + 1 ≤ P.depth + 1)
    (S' : Finset (Fin P.paddedUniv)) (ts : P.TruncSeeds (m + 1)) :
    (StepTruncResult.seeds <$> P.stepIdealTrunc (m + 1) hm1 S' ts) =
      (P.stepIdealTrunc m (Nat.le_of_succ_le hm1) S' ts.restrict >>= fun res =>
        (fun row => res.seeds.extend row) <$> pi fun v =>
          P.singleNodeStep m (Nat.le_of_succ_le_succ hm1)
            ⟨res.seeds.toFull.primSetAt S' m (Nat.le_of_succ_le_succ hm1) v, res.parentRehashed v⟩
            (ts.lastRow (Nat.le_of_succ_le_succ hm1) v)) := by
  classical
  rw [stepIdealTrunc, map_bind]
  refine congrArg (_ >>= ·) (funext fun res => ?_)
  rw [Functor.map_map]
  refine congrArg (_ <$> ·) (congrArg pi (funext fun v => ?_))
  dsimp only [singleNodeStep]
  by_cases hp : res.parentRehashed v = true
  · simp [hp]
  · by_cases hg : P.IsGoodNodeSeed m (ts.lastRow (Nat.le_of_succ_le_succ hm1) v)
        (res.seeds.toFull.primSetAt S' m (Nat.le_of_succ_le_succ hm1) v) <;>
      simp [hp, hg]

private theorem sum_range_seedDrawLevelCost_mul (f : ℕ → ℝ≥0∞) (k ℓ : ℕ) :
    ∑ j ∈ range k, seedDrawLevelCost ℓ j * f j = if ℓ < k then f ℓ else 0 := by
  simp [seedDrawLevelCost, ite_mul, Finset.sum_ite_eq']

/-! ## Section 3: Level-Localized Expected-Cost Identities and Trace Conditioning -/

section OracleLaw

variable (h : (q : P.GoodSeedQuery) → PMF (P.goodSeedSpec q))

private theorem expectedCost_queryGoodOrArb_congr {L : ℕ} (hL : L ≤ P.depth)
    (s : Finset (P.PrimId L)) {c₁ c₂ : P.GoodSeedQuery → ℝ≥0∞}
    (hc : ∀ q, q.lvl = L → c₁ q = c₂ q) :
    expectedCost h c₁ (P.queryGoodOrArb L hL s) = expectedCost h c₂ (P.queryGoodOrArb L hL s) := by
  dsimp only [queryGoodOrArb]
  split_ifs
  · rw [expectedCost_query_bind, expectedCost_query_bind, hc _ rfl]
    simp
  · simp

private theorem expectedCost_singleNodeStep_congr {L : ℕ} (hL : L ≤ P.depth)
    (ev : ResetStep (Finset (P.PrimId L))) (g : P.NodeSeed L) {c₁ c₂ : P.GoodSeedQuery → ℝ≥0∞}
    (hc : ∀ q, q.lvl = L → c₁ q = c₂ q) :
    expectedCost h c₁ (P.singleNodeStep L hL ev g) =
      expectedCost h c₂ (P.singleNodeStep L hL ev g) := by
  dsimp only [singleNodeStep]
  split_ifs
  · exact expectedCost_queryGoodOrArb_congr h hL ev.val hc
  · simp
  · exact expectedCost_queryGoodOrArb_congr h hL ev.val hc

private theorem expectedCost_singleNodeFresh_level {L : ℕ} (hL : L ≤ P.depth)
    (s₀ : Finset (P.PrimId L)) (evs : List (ResetStep (Finset (P.PrimId L)))) :
    expectedCost h (P.levelQueryCost L) (P.singleNodeFresh L hL s₀ evs) =
      expectedCost h (fun _ => 1) (P.singleNodeFresh L hL s₀ evs) := by
  have hc : ∀ q : P.GoodSeedQuery, q.lvl = L → P.levelQueryCost L q = 1 :=
    fun _ hq => by simp [seedDrawLevelCost, hq]
  rw [P.singleNodeFresh_eq_foldlM L hL, expectedCost_bind, expectedCost_bind,
    expectedCost_queryGoodOrArb_congr h hL s₀ hc]
  exact congrArg (_ + ·) (tsum_congr fun g => congrArg (_ * ·)
    (expectedCost_foldlM_congr h evs g fun cur ev _ =>
      expectedCost_singleNodeStep_congr h hL ev cur hc))

private theorem expectedCost_stepIdealTrunc_zero {c : P.GoodSeedQuery → ℝ≥0∞} :
    ∀ {k : ℕ} (hk : k ≤ P.depth + 1) (_ : ∀ q, q.lvl < k → c q = 0)
      (S' : Finset (Fin P.paddedUniv)) (ts : P.TruncSeeds k),
      expectedCost h c (P.stepIdealTrunc k hk S' ts) = 0
  | 0, _, _, _, _ => by simp [stepIdealTrunc]
  | k + 1, hk1, hc, S', ts => by
    dsimp only [stepIdealTrunc]
    refine expectedCost_bind_of_zero h c _ _
      (expectedCost_stepIdealTrunc_zero (Nat.le_of_succ_le hk1)
        (fun q hq => hc q (Nat.lt_succ_of_lt hq)) S' ts.restrict) fun _ _ => ?_
    rw [expectedCost_map, expectedCost_pi]
    refine sum_eq_zero fun _ _ => ?_
    split_ifs
    · exact (expectedCost_queryGoodOrArb_congr h (Nat.le_of_succ_le_succ hk1) _ (c₂ := 0)
        fun q hq => hc q (hq ▸ Nat.lt_succ_self k)).trans (expectedCost_zero h _)
    · simp

private theorem expectedCost_ancTrace_zero {k : ℕ} (hk : k ≤ P.depth + 1)
    {c : P.GoodSeedQuery → ℝ≥0∞} (hc : ∀ q, q.lvl < k → c q = 0) :
    ∀ (sts : List P.PaddedStep) (a : P.TruncSeeds k), expectedCost h c (ancTrace k hk sts a) = 0
  | [], _ => by simp [ancTrace]
  | st :: sts, a => by
    dsimp only [ancTrace]
    refine expectedCost_bind_of_zero h c _ _
      (expectedCost_stepIdealTrunc_zero h hk hc st.postSet a) fun res _ => ?_
    exact expectedCost_bind_of_zero h c _ _ (expectedCost_ancTrace_zero hk hc sts res.seeds)
      fun _ _ => expectedCost_pure h c _

private theorem expectedCost_runIdealTruncSteps_succ_of_cost_zero {cost : P.GoodSeedQuery → ℝ≥0∞}
    {m : ℕ} (hm1 : m + 1 ≤ P.depth + 1) (hc : ∀ q : P.GoodSeedQuery, q.lvl = m → cost q = 0) :
    ∀ (sts : List P.PaddedStep) (ts : P.TruncSeeds (m + 1)),
      expectedCost h cost (P.runIdealTruncSteps (m + 1) hm1 sts ts) =
        expectedCost h cost (P.runIdealTruncSteps m (Nat.le_of_succ_le hm1) sts ts.restrict)
  | [], _ => by simp [runIdealTruncSteps]
  | st :: sts, ts => by
    rw [runIdealTruncSteps_cons, runIdealTruncSteps_cons, stepIdealTrunc_seeds_succ,
      bind_assoc, ← bind_pure_comp, bind_assoc]
    refine expectedCost_bind_congr h cost _ fun res _ => ?_
    rw [← bind_pure_comp, bind_assoc]
    refine expectedCost_bind_of_zero h cost _ _ ?_ fun row _ => ?_
    · rw [expectedCost_pi]
      exact sum_eq_zero fun _ _ =>
        (expectedCost_singleNodeStep_congr h _ _ _ (c₂ := 0) hc).trans (expectedCost_zero h _)
    · rw [pure_bind, pure_bind]
      simpa only [res.seeds.restrict_extend row] using
        expectedCost_runIdealTruncSteps_succ_of_cost_zero hm1 hc sts (res.seeds.extend row)

private theorem expectedCost_level_execIdealTrunc_desc {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    (S₀ : Finset (Fin P.paddedUniv)) (sts : List P.PaddedStep) :
    ∀ (k : ℕ), ℓ < k → (hk : k ≤ P.depth + 1) →
      expectedCost h (P.levelQueryCost ℓ) (P.execIdealTruncHistory k hk S₀ sts) =
        expectedCost h (P.levelQueryCost ℓ)
          (P.execIdealTruncHistory (ℓ + 1) (Nat.succ_le_succ hℓ) S₀ sts)
  | 0, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hlt, hk1 => by
    by_cases hlk : ℓ < k
    · have hne : ∀ q : P.GoodSeedQuery, q.lvl = k → P.levelQueryCost ℓ q = 0 :=
        fun _ hq => ite_eq_right (by omega)
      refine Eq.trans ?_
        (expectedCost_level_execIdealTrunc_desc hℓ S₀ sts k hlk (Nat.le_of_succ_le hk1))
      dsimp only [execIdealTruncHistory, initIdealTrunc]
      rw [bind_assoc]
      refine expectedCost_bind_congr h (P.levelQueryCost ℓ) _ fun anc _ => ?_
      rw [← bind_pure_comp, bind_assoc]
      refine expectedCost_bind_of_zero h (P.levelQueryCost ℓ) _ _ ?_ fun row _ => ?_
      · rw [expectedCost_pi]
        exact sum_eq_zero fun _ _ =>
          (expectedCost_queryGoodOrArb_congr h _ _ (c₂ := 0) hne).trans (expectedCost_zero h _)
      · rw [pure_bind]
        simpa only [anc.restrict_extend row] using
          expectedCost_runIdealTruncSteps_succ_of_cost_zero h hk1 hne sts (anc.extend row)
    · obtain rfl : k = ℓ := by omega
      rfl

/-- Exact level-weighted initialization query cost: for every oracle law `h`, level weight
`w : ℕ → ℝ≥0∞`, valid root set `S₀`, and `k ≤ P.depth + 1`, `initIdealTrunc k hk S₀` has expected
cost `∑ j ∈ Finset.range k, w j * (P.numNodes j : ℝ≥0∞)`. -/
theorem expectedCost_initIdealTrunc_eq_sum (w : ℕ → ℝ≥0∞)
    {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0) :
    ∀ (k : ℕ) (hk : k ≤ P.depth + 1),
      expectedCost h (fun q => w q.lvl) (P.initIdealTrunc k hk S₀) =
        ∑ j ∈ range k, w j * (P.numNodes j : ℝ≥0∞)
  | 0, _ => by simp [initIdealTrunc]
  | k + 1, hk1 => by
    dsimp only [initIdealTrunc]
    rw [expectedCost_bind, expectedCost_initIdealTrunc_eq_sum w hS₀ k (Nat.le_of_succ_le hk1),
      sum_range_succ]
    refine congrArg (_ + ·) (PMF.tsum_mul_eq_const_of_support _ fun anc hanc => ?_)
    have hg := mem_support_initIdealTrunc k _ hS₀ (mem_support_of_mem_support_evalWith hanc)
    rw [expectedCost_map, expectedCost_pi]
    have hq (v : Fin (P.numNodes k)) : expectedCost h (fun q => w q.lvl)
        (P.queryGoodOrArb k (Nat.le_of_succ_le_succ hk1)
          (anc.toFull.primSetAt S₀ k (Nat.le_of_succ_le_succ hk1) v)) = w k := by
      dsimp only [queryGoodOrArb]
      rw [dite_eq_left (hg.validPrimBounds _ v), expectedCost_query_bind]
      simp
    simp_rw [hq]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private theorem expectedCost_initIdealTrunc_le_sum (w : ℕ → ℝ≥0∞) :
    ∀ (k : ℕ) (hk : k ≤ P.depth + 1) (S₀ : Finset (Fin P.paddedUniv)),
      expectedCost h (fun q => w q.lvl) (P.initIdealTrunc k hk S₀) ≤
        ∑ j ∈ range k, w j * (P.numNodes j : ℝ≥0∞)
  | 0, _, _ => by simp [initIdealTrunc]
  | k + 1, hk1, S₀ => by
    dsimp only [initIdealTrunc]
    rw [expectedCost_bind, sum_range_succ]
    refine add_le_add (expectedCost_initIdealTrunc_le_sum w k (Nat.le_of_succ_le hk1) S₀)
      (PMF.tsum_mul_le_of_support _ fun _ _ => ?_)
    rw [expectedCost_map, expectedCost_pi]
    refine (sum_le_sum (g := fun _ => w k) fun _ _ => by
      dsimp only [queryGoodOrArb]
      split_ifs
      · rw [expectedCost_query_bind]
        simp
      · simp).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Exact per-level initialization query count: for every oracle law `h`, `ℓ < k ≤ P.depth + 1`,
and valid root set `S₀`, `initIdealTrunc k hk S₀` makes exactly `P.numNodes ℓ` level-`ℓ` queries. -/
theorem expectedCost_initIdealTrunc_eq {ℓ k : ℕ} (hℓk : ℓ < k) (hk : k ≤ P.depth + 1)
    {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0) :
    expectedCost h (P.levelQueryCost ℓ) (P.initIdealTrunc k hk S₀) = (P.numNodes ℓ : ℝ≥0∞) := by
  rw [expectedCost_initIdealTrunc_eq_sum h (seedDrawLevelCost ℓ) hS₀ k hk,
    sum_range_seedDrawLevelCost_mul, ite_eq_left hℓk]

/-- Per-level initialization query bound: for every oracle law `h`, `ℓ : ℕ`, `k ≤ P.depth + 1`,
and `S₀`, `P.nFloor ℓ` times expected level-`ℓ` queries of `initIdealTrunc k hk S₀` is `≤ P.cap`. -/
theorem expectedCost_initIdealTrunc_le (ℓ : ℕ) {k : ℕ} (hk : k ≤ P.depth + 1)
    (S₀ : Finset (Fin P.paddedUniv)) :
    (P.nFloor ℓ : ℝ≥0∞) * expectedCost h (P.levelQueryCost ℓ) (P.initIdealTrunc k hk S₀) ≤
      (P.cap : ℝ≥0∞) := by
  have hle := (expectedCost_initIdealTrunc_le_sum h (seedDrawLevelCost ℓ) k hk S₀).trans_eq
    (sum_range_seedDrawLevelCost_mul _ k ℓ)
  by_cases hℓk : ℓ < k
  · rw [ite_eq_left hℓk] at hle
    calc _ ≤ (P.nFloor ℓ : ℝ≥0∞) * (P.numNodes ℓ : ℝ≥0∞) := mul_le_mul_of_nonneg_left hle zero_le
      _ = ((P.numNodes ℓ * P.nFloor ℓ : ℕ) : ℝ≥0∞) := by rw [Nat.cast_mul, mul_comm]
      _ ≤ (P.cap : ℝ≥0∞) := by exact_mod_cast P.numNodes_mul_nFloor_le_cap (by omega)
  · rw [ite_eq_right hℓk] at hle
    rw [le_antisymm hle zero_le, mul_zero]
    exact zero_le

private theorem expectedCost_stepIdealTrunc_self {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    {S' : Finset (Fin P.paddedUniv)} (hS' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    (ts : P.TruncSeeds (ℓ + 1)) :
    expectedCost h (P.levelQueryCost ℓ) (P.stepIdealTrunc (ℓ + 1) (Nat.succ_le_succ hℓ) S' ts) =
      ∑' res, evalWith h (P.stepIdealTrunc (ℓ + 1) (Nat.succ_le_succ hℓ) S' ts) res *
        ((∑ p : Fin (P.numNodes ℓ),
          if res.rehashed (Nat.succ_pos ℓ) p then 1 else 0 : ℕ) : ℝ≥0∞) := by
  classical
  dsimp only [stepIdealTrunc]
  rw [expectedCost_bind, expectedCost_stepIdealTrunc_zero h (c := P.levelQueryCost ℓ) _
      (fun _ hq => ite_eq_right (by omega)) S' ts.restrict,
    zero_add, evalWith_bind, PMF.tsum_bind_mul]
  refine PMF.tsum_mul_congr_support _ fun res hres => ?_
  have hg := (mem_support_stepIdealTrunc ℓ _ S' hS' ts.restrict
    (mem_support_of_mem_support_evalWith hres)).1
  let rmask v := res.parentRehashed v ||
    !decide (P.IsGoodNodeSeed ℓ (ts.lastRow hℓ v) (res.seeds.toFull.primSetAt S' ℓ hℓ v))
  let pRow := pi fun v => if rmask v then P.queryGoodOrArb ℓ hℓ
    (res.seeds.toFull.primSetAt S' ℓ hℓ v) else pure (ts.lastRow hℓ v)
  let cRow : ℝ≥0∞ := ((∑ p : Fin (P.numNodes ℓ), if rmask p then 1 else 0 : ℕ) : ℝ≥0∞)
  rw [expectedCost_map, expectedCost_pi, evalWith_map, PMF.tsum_map_mul]
  refine Eq.trans ?_ (PMF.tsum_mul_const (evalWith h pRow) cRow).symm
  dsimp only [cRow]
  rw [Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  dsimp only [rmask]
  split_ifs
  · dsimp only [queryGoodOrArb]
    rw [dite_eq_left (hg.validPrimBounds hℓ v), expectedCost_query_bind]
    simp [seedDrawLevelCost]
  · simp

private theorem expectedCost_runIdealTruncSteps_eq_trace {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    ∀ (sts : List P.PaddedStep) (a : P.TruncSeeds (ℓ + 1)),
      expectedCost h (P.levelQueryCost ℓ)
          (P.runIdealTruncSteps (ℓ + 1) (Nat.succ_le_succ hℓ) sts a) =
        ∑' tr, evalWith h (ancTrace (ℓ + 1) (Nat.succ_le_succ hℓ) sts a) tr *
          (traceMaskCount tr : ℝ≥0∞)
  | [], _ => by
    simp only [runIdealTruncSteps, List.foldlM_nil, expectedCost_pure, ancTrace, evalWith_pure,
      PMF.tsum_pure_mul, traceMaskCount, List.map_nil, List.sum_nil, Nat.cast_zero]
  | st :: sts, a => by
    rw [runIdealTruncSteps_cons, expectedCost_bind, expectedCost_map, evalWith_map,
      PMF.tsum_map_mul, expectedCost_stepIdealTrunc_self h hℓ st.post_bounds a]
    dsimp only [ancTrace]
    rw [evalWith_bind, PMF.tsum_bind_mul, ← tsum_add]
    refine tsum_congr fun res => ?_
    rw [← mul_add, expectedCost_runIdealTruncSteps_eq_trace hℓ sts res.seeds]
    refine congrArg (_ * ·) ?_
    rw [evalWith_bind, PMF.tsum_bind_mul]
    simp_rw [evalWith_pure, PMF.tsum_pure_mul, traceMaskCount, List.map_cons, List.sum_cons,
      Nat.cast_add, mul_add, tsum_add, PMF.tsum_mul_const]

private theorem expectedCost_execIdealTruncHistory_eq_trace {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0)
    (sts : List P.PaddedStep) :
    expectedCost h (P.levelQueryCost ℓ)
        (P.execIdealTruncHistory (ℓ + 1) (Nat.succ_le_succ hℓ) S₀ sts) =
      ∑' a₀, evalWith h (P.initIdealTrunc (ℓ + 1) (Nat.succ_le_succ hℓ) S₀) a₀ *
        ∑' tr, evalWith h (ancTrace (ℓ + 1) (Nat.succ_le_succ hℓ) sts a₀) tr *
          ((P.numNodes ℓ + traceMaskCount tr : ℕ) : ℝ≥0∞) := by
  dsimp only [execIdealTruncHistory]
  rw [expectedCost_bind,
    expectedCost_initIdealTrunc_eq h (Nat.lt_succ_self ℓ) (Nat.succ_le_succ hℓ) hS₀]
  simp_rw [expectedCost_runIdealTruncSteps_eq_trace h hℓ sts, Nat.cast_add, mul_add, tsum_add,
    PMF.tsum_mul_const]
  simp_rw [mul_add, tsum_add, PMF.tsum_mul_const]

private theorem expectedCost_execIdealTruncHistory_eq_trace_cond {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    (S₀ : Finset (Fin P.paddedUniv)) (sts : List P.PaddedStep) :
    let hℓ1 : ℓ + 1 ≤ P.depth + 1 := Nat.succ_le_succ hℓ
    expectedCost h (P.levelQueryCost ℓ) (P.execIdealTruncHistory (ℓ + 1) hℓ1 S₀ sts) =
      ∑' a₀, evalWith h (P.initIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) S₀) a₀ *
        ∑' tr, evalWith h (ancTrace ℓ (Nat.le_of_succ_le hℓ1) sts a₀) tr *
          ∑ v : Fin (P.numNodes ℓ), expectedCost h (P.levelQueryCost ℓ)
            (P.singleNodeFresh ℓ hℓ (a₀.toFull.primSetAt S₀ ℓ hℓ v) (traceEvs hℓ tr v)) := by
  intro hℓ1
  let c := P.levelQueryCost ℓ
  let stepC (item : AncTraceItem P ℓ) (v : Fin (P.numNodes ℓ)) :=
    P.singleNodeStep ℓ hℓ
      ⟨item.res.seeds.toFull.primSetAt item.step.postSet ℓ hℓ v, item.res.parentRehashed v⟩
  have hrun_eq : ∀ ss anc row,
      expectedCost h c (P.runIdealTruncSteps (ℓ + 1) hℓ1 ss (anc.extend row)) = expectedCost h c
        (ancTrace ℓ (Nat.le_of_succ_le hℓ1) ss anc >>= fun tr => runPiChain stepC tr row) := by
    intro ss
    induction ss with
    | nil =>
      intro anc row
      simp [runIdealTruncSteps, ancTrace, runPiChain]
    | cons st ss ih =>
      intro anc row
      rw [runIdealTruncSteps_cons, stepIdealTrunc_seeds_succ, anc.restrict_extend row, bind_assoc]
      dsimp only [ancTrace]
      rw [bind_assoc]
      refine expectedCost_bind_congr h c _ fun res _ => ?_
      have hpi : (pi fun v => P.singleNodeStep ℓ hℓ
            ⟨res.seeds.toFull.primSetAt st.postSet ℓ hℓ v, res.parentRehashed v⟩
            ((anc.extend row).lastRow hℓ v)) =
          pi fun v => stepC ⟨st, res⟩ v (row v) :=
        congrArg pi (funext fun v => by rw [TruncSeeds.lastRow, anc.extend_seed_eq hℓ row v])
      rw [hpi, ← bind_pure_comp, bind_assoc]
      simp_rw [pure_bind]
      rw [expectedCost_bind_congr h c _ (fun row' _ => ih res.seeds row'),
        expectedCost_comm_independent]
      simp_rw [bind_assoc, pure_bind, runPiChain, List.foldlM_cons]
      rfl
  have hinit0 : expectedCost h c (P.initIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) S₀) = 0 :=
    le_antisymm ((expectedCost_initIdealTrunc_le_sum h (seedDrawLevelCost ℓ) ℓ _ S₀).trans_eq
      (by rw [sum_range_seedDrawLevelCost_mul, ite_eq_right (Nat.lt_irrefl ℓ)])) zero_le
  dsimp only [execIdealTruncHistory, initIdealTrunc]
  rw [bind_assoc, expectedCost_bind, hinit0, zero_add]
  refine tsum_congr fun a₀ => congrArg (_ * ·) ?_
  rw [← bind_pure_comp, bind_assoc]
  simp_rw [pure_bind]
  rw [expectedCost_bind_congr h c _ (fun b₀ _ => hrun_eq sts a₀ b₀), expectedCost_comm_independent,
    expectedCost_bind,
    expectedCost_ancTrace_zero h (c := c) _ (fun _ hq => ite_eq_right (by omega)) sts a₀, zero_add]
  refine tsum_congr fun tr => congrArg (_ * ·) ?_
  rw [expectedCost_pi_bind_runPiChain]
  refine sum_congr rfl fun v _ => ?_
  rw [P.singleNodeFresh_eq_foldlM ℓ hℓ]
  exact congrArg (expectedCost h c) (congrArg _ (funext fun _ =>
    (List.foldlM_map (g := fun cur ev => P.singleNodeStep ℓ hℓ ev cur)).symm))

end OracleLaw

/-! ## Section 4: Level-`0` Base Case and Parent-to-Child Recurrence -/

private theorem unresetChanges_le_length {α : Type*} [DecidableEq α] :
    ∀ (evs : List (ResetStep α)) (s₀ : α), unresetChanges s₀ evs ≤ evs.length
  | [], _ => le_rfl
  | ⟨s₁, true⟩ :: rest, _ => (unresetChanges_le_length rest s₁).trans (Nat.le_succ _)
  | ⟨s₁, false⟩ :: rest, s₀ => by
    have := unresetChanges_le_length rest s₁
    dsimp only [unresetChanges, List.length_cons]
    split_ifs <;> omega

private theorem ancTrace_zero : ∀ (sts : List P.PaddedStep) (a : P.TruncSeeds 0),
    ancTrace 0 (Nat.zero_le _) sts a =
      pure (sts.map fun st =>
        ⟨st, ⟨TruncSeeds.empty, fun h => absurd h (Nat.not_lt_zero 0)⟩⟩)
  | [], _ => rfl
  | st :: sts, a => by
    dsimp only [ancTrace]
    rw [show P.stepIdealTrunc 0 (Nat.zero_le _) st.postSet a =
      pure ⟨TruncSeeds.empty, fun h => absurd h (Nat.not_lt_zero 0)⟩ from rfl,
      pure_bind, ancTrace_zero sts, pure_bind]
    rfl

/-- Intermediate level-`0` base case toward [LiLiangYuZhou2024, Section 5.5, Lemma 5.3]
(tracked by `#5349`), not `Lemma 5.3` itself: under the regime-switched `P.NodeSeed` adaptation
and `P.ConcentrationReady`, bounds the pure `{0, 1}`-indicator level-`0` expected resampling query
count of `execIdealTruncHistory` under the idealized `goodSeedLaw` envelope (not a Word-RAM
running-time bound). -/
theorem expectedCost_execIdealTruncHistory_zero_le (hcr : P.ConcentrationReady)
    (S₀ : Finset (Fin P.paddedUniv)) (sts : List P.PaddedStep) :
    expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost 0)
        (P.execIdealTruncHistory 1 (Nat.succ_le_succ (Nat.zero_le _)) S₀ sts) ≤
      ENNReal.ofReal (1 + 20 * (sts.length : ℝ) / (P.nFloor 0 : ℝ) ^ 2) := by
  let B (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 + 20 * (n : ℝ) / (P.nFloor 0 : ℝ) ^ 2)
  have hB_succ (n : ℕ) : B n ≤ B (n + 1) := by
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact_mod_cast Nat.le_succ n
  have hfresh (s : Finset (P.PrimId 0)) (hs : P.validPrimBounds 0 s)
      (evs : List (ResetStep (Finset (P.PrimId 0))))
      (hevs : ∀ p ∈ evs, P.validPrimBounds 0 p.val ∧ p.reset = false) :
      expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost 0)
          (P.singleNodeFresh 0 (Nat.zero_le _) s evs) ≤ B evs.length := by
    rw [expectedCost_singleNodeFresh_level]
    refine (P.expectedCost_singleNodeFresh_le hcr (Nat.zero_le _) s evs hs
      (fun p hp => (hevs p hp).1)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcr0 : evs.countP ResetStep.reset = 0 :=
      List.countP_eq_zero.mpr fun p hp => by simp [(hevs p hp).2]
    have hchg : (unresetChanges s evs : ℝ) ≤ (evs.length : ℝ) := by
      exact_mod_cast unresetChanges_le_length evs s
    rw [hcr0, Nat.cast_zero, add_zero]
    gcongr
  have hfold (evs : List (ResetStep (Finset (P.PrimId 0))))
      (hall : ∀ p ∈ evs, P.validPrimBounds 0 p.val ∧ p.reset = false) (g : P.NodeSeed 0) :
      expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost 0)
          (evs.foldlM (fun cur ev => P.singleNodeStep 0 (Nat.zero_le _) ev cur) g) ≤
        B evs.length := by
    classical
    induction evs with
    | nil => simp
    | cons ev rest ih =>
      obtain ⟨hs₁, hb⟩ := hall ev List.mem_cons_self
      have hrest := fun p hp => hall p (List.mem_cons_of_mem _ hp)
      rw [List.foldlM_cons]
      by_cases hg : P.IsGoodNodeSeed 0 g ev.val
      · rw [show P.singleNodeStep 0 (Nat.zero_le _) ev g = pure g by
          simp [singleNodeStep, hb, hg], pure_bind]
        exact (ih hrest).trans (hB_succ rest.length)
      · rw [show P.singleNodeStep 0 (Nat.zero_le _) ev g = P.queryGoodOrArb 0 (Nat.zero_le _) ev.val
          by simp [singleNodeStep, hb, hg], ← P.singleNodeFresh_eq_foldlM 0 (Nat.zero_le _) ev.val]
        exact (hfresh ev.val hs₁ rest hrest).trans (hB_succ rest.length)
  let u0 : Fin (P.numNodes 0) := ⟨0, P.numNodes_pos 0⟩
  let sAt (S : Finset (Fin P.paddedUniv)) :=
    TruncSeeds.empty.toFull.primSetAt S 0 (Nat.zero_le _) u0
  let evs0 : List (ResetStep (Finset (P.PrimId 0))) := sts.map fun st => ⟨sAt st.postSet, false⟩
  rw [expectedCost_execIdealTruncHistory_eq_trace_cond (P.goodSeedLaw hcr) (Nat.zero_le _) S₀ sts]
  simp only [initIdealTrunc, ancTrace_zero, evalWith_pure, PMF.tsum_pure_mul,
    sum_eq_single u0 (fun u _ hne => absurd (Subsingleton.elim u u0) hne)
      (fun h => absurd (mem_univ _) h), traceEvs, List.map_map, Function.comp_def,
    StepTruncResult.parentRehashed]
  have hevs : ∀ p ∈ evs0, P.validPrimBounds 0 p.val ∧ p.reset = false := fun p hp => by
    obtain ⟨st, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨GoodTrunc.validPrimBounds (Nat.zero_le _)
      ⟨st.post_bounds, fun _ h => absurd h (Nat.not_lt_zero _)⟩ u0, rfl⟩
  rw [← List.length_map (f := fun st : P.PaddedStep => ResetStep.mk (sAt st.postSet) false)]
  by_cases hs₀ : P.validPrimBounds 0 (sAt S₀)
  · exact hfresh (sAt S₀) hs₀ evs0 hevs
  · rw [P.singleNodeFresh_eq_foldlM 0 (Nat.zero_le _)]
    dsimp only [queryGoodOrArb]
    rw [dite_eq_right hs₀, pure_bind]
    exact hfold evs0 hevs default

private def ValidAncTrace (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) :
    Finset (Fin P.paddedUniv) → P.TruncSeeds (ℓ + 1) → List (AncTraceItem P (ℓ + 1)) → Prop
  | S, a, [] => GoodTrunc (ℓ + 1) S a
  | S, a, item :: rest => GoodTrunc (ℓ + 1) S a ∧ item.step.preSet = S ∧
    (∀ u : Fin (P.numNodes ℓ), item.res.rehashed (Nat.succ_pos ℓ) u = false →
      ∀ (j : ℕ) (hj : j ≤ ℓ),
        item.res.seeds.seed j (Nat.lt_succ_of_le hj) (hj.trans hℓ) (P.ancestorAt hj u) =
          a.seed j (Nat.lt_succ_of_le hj) (hj.trans hℓ) (P.ancestorAt hj u)) ∧
    ValidAncTrace ℓ hℓ item.step.postSet item.res.seeds rest

private theorem validAncTrace_of_mem_support (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) :
    ∀ {sts : List P.PaddedStep} {S : Finset (Fin P.paddedUniv)} {a : P.TruncSeeds (ℓ + 1)}
      {tr : List (AncTraceItem P (ℓ + 1))},
      GoodTrunc (ℓ + 1) S a → ChainSteps S sts →
      tr ∈ (ancTrace (ℓ + 1) (Nat.succ_le_succ hℓ) sts a).support →
      tr.length = sts.length ∧ ValidAncTrace ℓ hℓ S a tr
  | [], _, _, tr, hg, _, htr => by
    supp_cases htr [ancTrace]
    exact ⟨rfl, hg⟩
  | st :: sts, S, a, tr, hg, ⟨hpre, hchain⟩, htr => by
    supp_cases htr [ancTrace] with ⟨res, hres, tr_tail, htail, rfl⟩
    obtain ⟨hg_res, hfix_res⟩ :=
      mem_support_stepIdealTrunc (ℓ + 1) (Nat.succ_le_succ hℓ) st.postSet st.post_bounds a hres
    obtain ⟨hlen, hval⟩ := validAncTrace_of_mem_support ℓ hℓ hg_res hchain htail
    exact ⟨congrArg Nat.succ hlen, hg, hpre,
      fun u hu j hj => hfix_res (Nat.succ_pos ℓ) u hu j hj, hval⟩

private theorem ValidAncTrace.validPrimBounds_succ {ℓ : ℕ} (hℓ1 : ℓ + 1 ≤ P.depth) :
    ∀ {tr : List (AncTraceItem P (ℓ + 1))} {S : Finset (Fin P.paddedUniv)}
      {a : P.TruncSeeds (ℓ + 1)}, ValidAncTrace ℓ (Nat.le_of_succ_le hℓ1) S a tr →
      ∀ (v : Fin (P.numNodes (ℓ + 1))) (p : ResetStep (Finset (P.PrimId (ℓ + 1)))),
        p ∈ traceEvs hℓ1 tr v → P.validPrimBounds (ℓ + 1) p.val
  | [], _, _, _, _, _, hp => nomatch hp
  | item :: rest, _, _, ⟨_, _, _, hval_rest⟩, v, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact (match rest, hval_rest with | [], h => h | _ :: _, h => h.1).validPrimBounds hℓ1 v
    · exact ValidAncTrace.validPrimBounds_succ hℓ1 hval_rest v p hmem

private theorem sum_unresetChanges_le {ℓ : ℕ} (hℓ1 : ℓ + 1 ≤ P.depth) :
    ∀ (tr : List (AncTraceItem P (ℓ + 1))) (S : Finset (Fin P.paddedUniv))
      (a : P.TruncSeeds (ℓ + 1)), ValidAncTrace ℓ (Nat.le_of_succ_le hℓ1) S a tr →
      (∑ v : Fin (P.numNodes (ℓ + 1)),
        unresetChanges (a.toFull.primSetAt S (ℓ + 1) hℓ1 v) (traceEvs hℓ1 tr v)) ≤ tr.length
  | [], _, _, _ => by simp [unresetChanges]
  | item :: rest, S, a, ⟨_, hpre, hfix, hval_rest⟩ => by
    classical
    let pPre v := a.toFull.primSetAt S (ℓ + 1) hℓ1 v
    let pPost v := item.res.seeds.toFull.primSetAt item.step.postSet (ℓ + 1) hℓ1 v
    let stepChg v : ℕ :=
      if item.res.parentRehashed v then 0 else if pPost v = pPre v then 0 else 1
    have hsplit v : unresetChanges (pPre v) (traceEvs hℓ1 (item :: rest) v) =
        stepChg v + unresetChanges (pPost v) (traceEvs hℓ1 rest v) := by
      dsimp only [stepChg, pPre, pPost, traceEvs]
      rw [List.map_cons]
      cases item.res.parentRehashed v with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      | true =>
        simp only [↓reduceIte, zero_add]
        rfl
    change (∑ v, unresetChanges (pPre v) (traceEvs hℓ1 (item :: rest) v)) ≤ _
    simp_rw [hsplit]
    rw [sum_add_distrib, List.length_cons]
    let v_key := item.res.seeds.toFull.nodeAt (ℓ + 1) hℓ1 item.step.key
    have hzero_off (v : Fin (P.numNodes (ℓ + 1))) (hne : v ≠ v_key) : stepChg v = 0 := by
      dsimp only [stepChg]
      cases hm : item.res.parentRehashed v with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpre_eq : item.res.seeds.toFull.primSetAt S (ℓ + 1) hℓ1 v = pPre v :=
          SeedAssignment.primSetAt_congr_ancestors S hℓ1 v fun j hj => by
            have hjℓ : j ≤ ℓ := Nat.le_of_lt_succ hj
            rw [item.res.seeds.toFull_seed hj, a.toFull_seed hj, P.ancestorAt_succ hjℓ v]
            exact hfix (P.parentNode ℓ v) hm j hjℓ
        have hact_eq : item.res.seeds.toFull.activeAt item.step.postSet (ℓ + 1) hℓ1 v =
            item.res.seeds.toFull.activeAt S (ℓ + 1) hℓ1 v := by
          ext y
          simp only [SeedAssignment.mem_activeAt_iff]
          rcases item.step.diff_key y with hiff | rfl
          · rw [hiff, hpre]
          · exact ⟨fun ⟨_, hn⟩ => absurd hn.symm hne, fun ⟨_, hn⟩ => absurd hn.symm hne⟩
        rw [show pPost v = item.res.seeds.toFull.primSetAt S (ℓ + 1) hℓ1 v by
          dsimp only [pPost, SeedAssignment.primSetAt]
          rw [hact_eq], hpre_eq, ite_eq_left rfl]
    have hsum_step : ∑ v : Fin (P.numNodes (ℓ + 1)), stepChg v ≤ 1 := by
      rw [sum_eq_single v_key (fun v _ hv => hzero_off v hv) (fun h => absurd (mem_univ _) h)]
      dsimp only [stepChg]
      split_ifs <;> omega
    have hih : (∑ v, unresetChanges (pPost v) (traceEvs hℓ1 rest v)) ≤ rest.length :=
      sum_unresetChanges_le hℓ1 rest item.step.postSet item.res.seeds hval_rest
    omega

private theorem sum_countP_reset_children_eq {ℓ : ℕ} (hℓ1 : ℓ + 1 ≤ P.depth)
    (tr : List (AncTraceItem P (ℓ + 1))) :
    (∑ v : Fin (P.numNodes (ℓ + 1)), (1 + (traceEvs hℓ1 tr v).countP ResetStep.reset)) =
      (P.numNodes ℓ + traceMaskCount tr) * P.branchFactor ℓ := by
  have hcr_eq (v : Fin (P.numNodes (ℓ + 1))) : (traceEvs hℓ1 tr v).countP ResetStep.reset =
      (tr.map fun item =>
        if item.res.rehashed (Nat.succ_pos ℓ) (P.parentNode ℓ v) then 1 else 0).sum := by
    induction tr with
    | nil => rfl
    | cons item rest ih =>
      dsimp only [traceEvs] at ih ⊢
      rw [List.map_cons, List.countP_cons, List.map_cons, List.sum_cons, ih]
      cases hm : item.res.rehashed (Nat.succ_pos ℓ) (P.parentNode ℓ v) <;>
        simp [StepTruncResult.parentRehashed, hm, Nat.add_comm]
  simp_rw [hcr_eq]
  clear hcr_eq
  rw [← Equiv.sum_comp (P.childNodeEquiv ℓ), Fintype.sum_prod_type]
  simp only [parentNode_childNodeEquiv, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← mul_sum, show P.branchFactor ℓ = 2 ^ P.branchBits ℓ from rfl, mul_comm (2 ^ P.branchBits ℓ)]
  refine congrArg (· * 2 ^ P.branchBits ℓ) ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  refine congrArg (P.numNodes ℓ + ·) ?_
  induction tr with
  | nil => simp [traceMaskCount]
  | cons item rest ih =>
    simp only [traceMaskCount, List.map_cons, List.sum_cons]
    rw [sum_add_distrib, ih]
    rfl

/-- Intermediate parent-to-child (`ℓ → ℓ + 1`) recurrence step toward
[LiLiangYuZhou2024, Section 5.5, Lemma 5.3] (tracked by `#5349`), not `Lemma 5.3` itself: under
the regime-switched `P.NodeSeed` adaptation and `P.ConcentrationReady`, relates the pure
`{0, 1}`-indicator expected resampling query counts of `execIdealTruncHistory` at adjacent levels
under the idealized `goodSeedLaw` envelope (not a Word-RAM running-time bound). -/
theorem expectedCost_execIdealTruncHistory_succ_le (hcr : P.ConcentrationReady) {ℓ : ℕ}
    (hlt : ℓ < P.depth) {S₀ : Finset (Fin P.paddedUniv)}
    (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0)
    {sts : List P.PaddedStep} (hchain : ChainSteps S₀ sts) :
    expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost (ℓ + 1))
        (P.execIdealTruncHistory (ℓ + 2) (Nat.succ_le_succ hlt) S₀ sts) ≤
      expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost ℓ)
          (P.execIdealTruncHistory (ℓ + 1) (Nat.succ_le_succ hlt.le) S₀ sts) *
          (P.branchFactor ℓ : ℝ≥0∞) +
        ENNReal.ofReal (20 * (sts.length : ℝ) / (P.nFloor (ℓ + 1) : ℝ) ^ 2) := by
  let h := P.goodSeedLaw hcr
  let remTerm := ENNReal.ofReal (20 * (sts.length : ℝ) / (P.nFloor (ℓ + 1) : ℝ) ^ 2)
  let boundFn (tr : List (AncTraceItem P (ℓ + 1))) : ℝ≥0∞ :=
    ((P.numNodes ℓ + traceMaskCount tr : ℕ) : ℝ≥0∞) * (P.branchFactor ℓ : ℝ≥0∞) + remTerm
  rw [expectedCost_execIdealTruncHistory_eq_trace_cond h hlt S₀ sts]
  refine (PMF.tsum_mul_mono_support _ (g := fun a₀ =>
    ∑' tr, evalWith h (ancTrace (ℓ + 1) (Nat.succ_le_succ hlt.le) sts a₀) tr * boundFn tr)
    fun a₀ ha₀ => PMF.tsum_mul_mono_support _ (g := boundFn) fun tr htr => ?_).trans_eq ?_
  · have hg_a0 := mem_support_initIdealTrunc (ℓ + 1) (Nat.succ_le_succ hlt.le) hS₀
      (mem_support_of_mem_support_evalWith ha₀)
    obtain ⟨hlen_tr, hval_tr⟩ :=
      validAncTrace_of_mem_support ℓ hlt.le hg_a0 hchain (mem_support_of_mem_support_evalWith htr)
    have hsq_pos : (0 : ℝ) < (P.nFloor (ℓ + 1) : ℝ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr (P.nFloor_pos (ℓ + 1) hlt))
    let p₀ v := a₀.toFull.primSetAt S₀ (ℓ + 1) hlt v
    let rst v := (traceEvs hlt tr v).countP ResetStep.reset
    let chg v := unresetChanges (p₀ v) (traceEvs hlt tr v)
    let denom : ℝ := (P.nFloor (ℓ + 1) : ℝ) ^ 2
    refine (sum_le_sum (g := fun v => ENNReal.ofReal ((1 + (rst v : ℝ)) + 20 * (chg v : ℝ) / denom))
      fun v _ => by
        rw [expectedCost_singleNodeFresh_level]
        exact P.expectedCost_singleNodeFresh_le hcr hlt _ _
          (hg_a0.validPrimBounds hlt v) (hval_tr.validPrimBounds_succ hlt v)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ =>
      add_nonneg (by positivity) (div_nonneg (by positivity) hsq_pos.le)]
    have hsum_real : (∑ v : Fin (P.numNodes (ℓ + 1)),
          ((1 + (rst v : ℝ)) + 20 * (chg v : ℝ) / denom)) ≤
        (((P.numNodes ℓ + traceMaskCount tr) * P.branchFactor ℓ : ℕ) : ℝ) +
          20 * (sts.length : ℝ) / denom := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum]
      have h1 : (∑ v : Fin (P.numNodes (ℓ + 1)), (1 + (rst v : ℝ))) =
          (((P.numNodes ℓ + traceMaskCount tr) * P.branchFactor ℓ : ℕ) : ℝ) := by
        exact_mod_cast sum_countP_reset_children_eq hlt tr
      have h2 : (∑ v : Fin (P.numNodes (ℓ + 1)), (chg v : ℝ)) ≤ (sts.length : ℝ) := by
        exact_mod_cast (sum_unresetChanges_le hlt tr S₀ a₀ hval_tr).trans hlen_tr.le
      rw [h1]
      gcongr
    refine (ENNReal.ofReal_le_ofReal hsum_real).trans_eq ?_
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (div_nonneg (by positivity) hsq_pos.le),
      ENNReal.ofReal_natCast, Nat.cast_mul]
  · rw [expectedCost_execIdealTruncHistory_eq_trace h hlt.le hS₀ sts]
    dsimp only [boundFn]
    simp_rw [mul_add, tsum_add, PMF.tsum_mul_const, ← mul_assoc, ENNReal.tsum_mul_right]
    simp_rw [mul_add, tsum_add, PMF.tsum_mul_const, ← mul_assoc, ENNReal.tsum_mul_right]
    rfl

/-! ## Section 5: Telescoping Per-Level Bounds and Uniform Candidate-Draw Transfers -/

/-- Sum of reciprocals `1 / P.nFloor j` over levels `0 ≤ j ≤ ℓ` is at most `2 / P.nFloor ℓ`. -/
theorem sum_inv_nFloor_le_two_div :
    ∀ {ℓ : ℕ}, ℓ ≤ P.depth → ∑ j ∈ range (ℓ + 1), (1 : ℝ) / (P.nFloor j : ℝ) ≤ 2 / (P.nFloor ℓ : ℝ)
  | 0, _ => by
    have hn0 : (0 : ℝ) < P.nFloor 0 := Nat.cast_pos.mpr (P.nFloor_pos 0 (Nat.zero_le _))
    rw [Nat.zero_add, range_one, sum_singleton, div_le_div_iff_of_pos_right hn0]
    norm_num
  | m + 1, hℓ => by
    have hm : m < P.depth := Nat.lt_of_succ_le hℓ
    have h2 : (2 : ℝ) * P.nFloor (m + 1) ≤ P.nFloor m := by
      exact_mod_cast (Nat.mul_le_mul_right _ ((show 2 = 2 ^ 1 by decide) ▸
        Nat.pow_le_pow_right Nat.two_pos (P.branchBits_pos m hm))).trans (P.nFloor_step_le m hm)
    have hdiv : 2 / (P.nFloor m : ℝ) ≤ 1 / (P.nFloor (m + 1) : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (P.nFloor_pos m hm.le))
        (Nat.cast_pos.mpr (P.nFloor_pos (m + 1) hℓ)), one_mul]
      exact h2
    have h11 : (1 : ℝ) / (P.nFloor (m + 1) : ℝ) + 1 / (P.nFloor (m + 1) : ℝ) =
        2 / (P.nFloor (m + 1) : ℝ) := by ring
    rw [sum_range_succ]
    linarith [sum_inv_nFloor_le_two_div hm.le]

private theorem expectedCost_runIdealTruncSteps_tele (hcr : P.ConcentrationReady)
    {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0)
    {sts : List P.PaddedStep} (hchain : ChainSteps S₀ sts) :
    ∀ {k : ℕ}, k ≤ P.depth →
      (P.nFloor k : ℝ≥0∞) *
          (∑' ts₀, evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc (P.depth + 1) le_rfl S₀) ts₀ *
            expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost k)
              (P.runIdealTruncSteps (P.depth + 1) le_rfl sts ts₀)) ≤
        ENNReal.ofReal
          (20 * (sts.length : ℝ) * ∑ j ∈ range (k + 1), (1 : ℝ) / (P.nFloor j : ℝ)) := by
  let h := P.goodSeedLaw hcr
  let postRaw (j : ℕ) : ℝ≥0∞ :=
    ∑' ts₀, evalWith h (P.initIdealTrunc (P.depth + 1) le_rfl S₀) ts₀ *
      expectedCost h (P.levelQueryCost j) (P.runIdealTruncSteps (P.depth + 1) le_rfl sts ts₀)
  have hdecomp (j : ℕ) (hj : j ≤ P.depth) : (P.numNodes j : ℝ≥0∞) + postRaw j =
      expectedCost h (P.levelQueryCost j)
        (P.execIdealTruncHistory (j + 1) (Nat.succ_le_succ hj) S₀ sts) := by
    rw [← expectedCost_level_execIdealTrunc_desc h hj S₀ sts (P.depth + 1)
        (Nat.lt_succ_of_le hj) le_rfl]
    dsimp only [execIdealTruncHistory]
    rw [expectedCost_bind, expectedCost_initIdealTrunc_eq h (Nat.lt_succ_of_le hj) le_rfl hS₀]
  have hscale (k : ℕ) (hk : k ≤ P.depth) : (P.nFloor k : ℝ≥0∞) *
        ENNReal.ofReal (20 * (sts.length : ℝ) / (P.nFloor k : ℝ) ^ 2) =
      ENNReal.ofReal (20 * (sts.length : ℝ) * ((1 : ℝ) / (P.nFloor k : ℝ))) := by
    have hk_pos : (0 : ℝ) < P.nFloor k := Nat.cast_pos.mpr (P.nFloor_pos k hk)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
  intro k
  induction k with
  | zero =>
    intro _
    have h0 := expectedCost_execIdealTruncHistory_zero_le hcr S₀ sts
    rw [← hdecomp 0 (Nat.zero_le _), P.numNodes_zero, Nat.cast_one,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one] at h0
    refine (mul_le_mul_of_nonneg_left
      ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h0) zero_le).trans_eq ?_
    rw [hscale 0 (Nat.zero_le _)]
    simp only [Nat.zero_add, range_one, sum_singleton]
  | succ m ih =>
    intro hm1
    have hm : m < P.depth := Nat.lt_of_succ_le hm1
    have hrec := expectedCost_execIdealTruncHistory_succ_le hcr hm hS₀ hchain
    rw [← hdecomp (m + 1) hm1, ← hdecomp m hm.le, add_mul, add_assoc, ← Nat.cast_mul,
      ← P.numNodes_succ m] at hrec
    have hstep : (P.nFloor (m + 1) : ℝ≥0∞) * postRaw (m + 1) ≤
        (P.nFloor (m + 1) : ℝ≥0∞) * (P.branchFactor m : ℝ≥0∞) * postRaw m +
          ENNReal.ofReal (20 * (sts.length : ℝ) * ((1 : ℝ) / (P.nFloor (m + 1) : ℝ))) := by
      rw [← hscale (m + 1) hm1]
      simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left
        ((ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top _)).mp hrec)
        (a := (P.nFloor (m + 1) : ℝ≥0∞)) zero_le
    have hbf : (P.nFloor (m + 1) : ℝ≥0∞) * (P.branchFactor m : ℝ≥0∞) ≤ (P.nFloor m : ℝ≥0∞) := by
      rw [mul_comm, ← Nat.cast_mul]
      exact_mod_cast P.nFloor_step_le m hm
    refine hstep.trans ((add_le_add
      ((mul_le_mul_of_nonneg_right hbf zero_le).trans (ih hm.le)) le_rfl).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [sum_range_succ (n := m + 1), mul_add]

/-- Per-level post-initialization expected resampling query bound for `runIdealTruncSteps`,
preserving the full `1 / P.nFloor ℓ` factor: for every `ℓ : ℕ`, `(P.nFloor ℓ) ^ 2` times expected
level-`ℓ` queries of `runIdealTruncSteps` starting from `initIdealTrunc (P.depth + 1) le_rfl S₀`
is at most `40 * sts.length`. -/
theorem expectedCost_runIdealTruncSteps_le (hcr : P.ConcentrationReady) (ℓ : ℕ)
    {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0)
    {sts : List P.PaddedStep} (hchain : ChainSteps S₀ sts) :
    (P.nFloor ℓ : ℝ≥0∞) ^ 2 *
        (∑' ts₀, evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc (P.depth + 1) le_rfl S₀) ts₀ *
          expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost ℓ)
            (P.runIdealTruncSteps (P.depth + 1) le_rfl sts ts₀)) ≤
      40 * (sts.length : ℝ≥0∞) := by
  by_cases hℓ : ℓ ≤ P.depth
  · have htele := expectedCost_runIdealTruncSteps_tele hcr hS₀ hchain hℓ
    have hinv := sum_inv_nFloor_le_two_div (P := P) hℓ
    have hn_pos : (0 : ℝ) < P.nFloor ℓ := Nat.cast_pos.mpr (P.nFloor_pos ℓ hℓ)
    calc (P.nFloor ℓ : ℝ≥0∞) ^ 2 * _
        = (P.nFloor ℓ : ℝ≥0∞) * ((P.nFloor ℓ : ℝ≥0∞) * _) := by rw [sq, mul_assoc]
      _ ≤ (P.nFloor ℓ : ℝ≥0∞) *
            ENNReal.ofReal
              (20 * (sts.length : ℝ) * ∑ j ∈ range (ℓ + 1), (1 : ℝ) / (P.nFloor j : ℝ)) :=
          mul_le_mul_of_nonneg_left htele zero_le
      _ ≤ (P.nFloor ℓ : ℝ≥0∞) *
            ENNReal.ofReal (20 * (sts.length : ℝ) * (2 / (P.nFloor ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by gcongr)) zero_le
      _ = 40 * (sts.length : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          have h40 : (P.nFloor ℓ : ℝ) * (20 * (sts.length : ℝ) * (2 / (P.nFloor ℓ : ℝ))) =
              40 * (sts.length : ℝ) := by
            field_simp
            ring
          rw [h40, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  · suffices ∀ ts₀, expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost ℓ)
        (P.runIdealTruncSteps (P.depth + 1) le_rfl sts ts₀) = 0 by simp [this]
    exact fun ts₀ => (expectedCost_foldlM_congr _ (c₂ := 0) sts ts₀ fun cur st _ => by
      rw [expectedCost_map, expectedCost_zero]
      exact expectedCost_stepIdealTrunc_zero _ le_rfl
        (fun _ hq => ite_eq_right (by omega)) _ _).trans (expectedCost_zero _ _)

/-- Intermediate per-level resampling query-count bound toward
[LiLiangYuZhou2024, Section 5.5, Lemma 5.3] (tracked by `#5349`), not `Lemma 5.3` itself: under
the regime-switched `P.NodeSeed` adaptation and `P.ConcentrationReady`, for every `ℓ ≤ P.depth`,
`P.nFloor ℓ` times the pure `{0, 1}`-indicator expected level-`ℓ` query count of
`execIdealSeedSteps S₀ sts` under the idealized `goodSeedLaw` envelope is at most
`P.cap + 40 * sts.length / P.nFloor ℓ` (not a Word-RAM running-time bound; full dictionary
execution remains tracked under `#5349`). -/
theorem expectedCost_execIdealSeedSteps_le (hcr : P.ConcentrationReady) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) {S₀ : Finset (Fin P.paddedUniv)}
    (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0)
    {sts : List P.PaddedStep} (hchain : ChainSteps S₀ sts) :
    (P.nFloor ℓ : ℝ≥0∞) *
        expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost ℓ) (P.execIdealSeedSteps S₀ sts) ≤
      (P.cap : ℝ≥0∞) + 40 * (sts.length : ℝ≥0∞) / (P.nFloor ℓ : ℝ≥0∞) := by
  dsimp only [execIdealSeedSteps, execIdealTruncHistory]
  rw [expectedCost_map, expectedCost_bind, mul_add]
  refine add_le_add (expectedCost_initIdealTrunc_le _ ℓ le_rfl S₀) ?_
  have hn_ne0 : (P.nFloor ℓ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (P.nFloor_pos ℓ hℓ))
  rw [ENNReal.le_div_iff_mul_le (Or.inl hn_ne0) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm, ← mul_assoc, ← sq]
  exact expectedCost_runIdealTruncSteps_le hcr ℓ hS₀ hchain

/-- Level-weighted expected uniform candidate-draw bound for `execInitSeeds`: for every
`fuel : ℕ`, level weight `w : ℕ → ℝ≥0∞`, and valid root set `S₀`, `execInitSeeds fuel S₀` has
expected cost at most `2 * ∑ ℓ ∈ Finset.range (P.depth + 1), w ℓ * (P.numNodes ℓ : ℝ≥0∞)`. -/
theorem expectedCost_execInitSeeds_le (hcr : P.ConcentrationReady) (fuel : ℕ)
    (w : ℕ → ℝ≥0∞) {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0) :
    expectedCost P.seedDrawLaw w (P.execInitSeeds fuel S₀) ≤
      2 * ∑ ℓ ∈ range (P.depth + 1), w ℓ * (P.numNodes ℓ : ℝ≥0∞) := by
  have hdom := (P.domPartial_execInitSeeds hcr fuel w hS₀).cost_le
  rwa [expectedCost_map, expectedCost_initIdealTrunc_eq_sum (P.goodSeedLaw hcr) w hS₀] at hdom

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
