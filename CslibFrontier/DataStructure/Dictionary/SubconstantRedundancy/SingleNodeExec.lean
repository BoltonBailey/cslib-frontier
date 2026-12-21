/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashBounds
public import CslibFrontier.Languages.Probabilistic.Retry
import CslibFrontier.Foundations.Analysis.ENNRealGeomSum
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Seed-Draw Retry Sampler and Single-Node `OracleComp` Reset Process

This module is an intermediate building block toward `#5349` for the subconstant-redundancy
dictionary tree of Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary
with Subconstant Wasted Bits per Key* ([LiLiangYuZhou2024, Section 5.5, Algorithm 4];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF p. 34 / printed p. 33). It
formalizes a fuel-bounded single-node rejection-sampling model of `Algorithm 4`, Lines 2–5 (which
in the paper resample until success, whereas the Lean program returns `none` upon fuel exhaustion)
and an original single-node online reset process over `OracleComp`, measuring pure unit-cost query
counts (`fun _ => 1`) with no running-time claims. Multi-level randomized tree execution
(`Algorithm 4`, Lines 6–10) and the full `Lemma 5.3` analysis remain tracked under `#5349`.

## Query-count model, adaptations, and original constructions

Throughout this module, `P.NodeSeed ℓ` uses the repository's regime-switched child-router
adaptation (`trinomialPolyHash` below `FeistelPerm.childRouterThreshold`) under
`P.ConcentrationReady`, and `OracleComp.expectedCost` is evaluated solely at unit per-query cost
`fun _ => (1 : ℝ≥0∞)` (counting actual candidate seed draws or good-seed resampling calls).

1. **Fuel-bounded rejection sampler (`Algorithm 4`, Lines 2–5 model):**
   `TreeSchedule.sampleGoodNodeSeed` accepts an arbitrary active set `s` and runs
   `OracleComp.retry` for at most `fuel` uniform draws from `NodeSeed ℓ`, returning `none` upon
   fuel exhaustion rather than resampling until success. Under `P.ConcentrationReady`,
   `ℓ ≤ P.depth`, and the occupancy premise `P.validPrimBounds ℓ s`,
   `evalWith_sampleGoodNodeSeed_none_le` proves `2⁻¹ ^ fuel` failure decay and
   `expectedCost_sampleGoodNodeSeed_le` proves at most `2` expected candidate seed draws at unit
   query cost (`fun _ => 1`).
2. **Good-seed dominance envelope (original):** `TreeSchedule.queryGoodOrArb` over `goodSeedSpec`
   dominates `sampleGoodNodeSeed` in pointwise `some`-outcome probability for every `fuel : ℕ`
   under `P.ConcentrationReady`, `ℓ ≤ P.depth`, and `P.validPrimBounds ℓ s`, and every seed in its
   `OracleComp.supportWith` satisfies `IsGoodNodeSeed`
   (`isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb`).
3. **Single-node online reset process (original):** `TreeSchedule.singleNodeFresh` initializes a
   level-`L` seed and steps through `List (ResetStep (Finset (P.PrimId L)))` according to its
   exported stepping equations (`singleNodeFresh_nil`, `singleNodeFresh_append_reset`,
   `singleNodeFresh_append_false`). Whenever the final active set satisfies `validPrimBounds`,
   every supported output seed satisfies `IsGoodNodeSeed` on that final set
   (`isGoodNodeSeed_of_mem_support_evalWith_singleNodeFresh`); whenever `s₀` satisfies
   `validPrimBounds`, it makes at least `1` expected good-seed call
   (`one_le_expectedCost_singleNodeFresh`); and under trace-wide `validPrimBounds`, it makes at
   most `(1 + evs.countP ResetStep.reset) + 20 * unresetChanges s₀ evs / (nFloor L) ^ 2` expected
   good-seed calls (`expectedCost_singleNodeFresh_le`).

## Main definitions

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.ResetStep`, `unresetChanges`: step values
  paired with forced parent-reset flags and their non-reset transition count.
* `TreeSchedule.seedDrawSpec`, `TreeSchedule.seedDrawLaw`, `TreeSchedule.sampleGoodNodeSeed`:
  uniform `NodeSeed ℓ` draw oracle and fuel-bounded `OracleComp.retry` model of `Algorithm 4`,
  Lines 2–5.
* `TreeSchedule.GoodSeedQuery`, `TreeSchedule.goodSeedSpec`, `TreeSchedule.goodSeedLaw`,
  `TreeSchedule.queryGoodOrArb`: good-seed dominance oracle for `sampleGoodNodeSeed`.
* `TreeSchedule.singleNodeStep`, `TreeSchedule.singleNodeFresh`: single-node `OracleComp`
  resampling step and full trace chain with forced parent-reset flags.

## Main results

* `TreeSchedule.evalWith_sampleGoodNodeSeed_none_le`,
  `TreeSchedule.expectedCost_sampleGoodNodeSeed_le`,
  `TreeSchedule.evalWith_sampleGoodNodeSeed_some_le`,
  `TreeSchedule.isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb`: under `P.ConcentrationReady`,
  `ℓ ≤ P.depth`, and `P.validPrimBounds ℓ s`, `2⁻¹ ^ fuel` failure decay, expected candidate-draw
  count `≤ 2` at unit query cost, pointwise `some`-probability dominance by `queryGoodOrArb`, and
  `supportWith` goodness of `queryGoodOrArb`.
* `TreeSchedule.isGoodNodeSeed_of_mem_support_evalWith_singleNodeFresh`,
  `TreeSchedule.one_le_expectedCost_singleNodeFresh`,
  `TreeSchedule.isQueryBounded_singleNodeFresh`, `TreeSchedule.expectedCost_singleNodeFresh_le`:
  output-goodness postcondition, non-trivial lower bound, worst-case query upper bound, and
  expected resampling-count bound across arbitrary forced-reset traces.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.OracleComp
open Cslib.Probability
open Finset
open Cslib.ForMathlib.ENNReal (one_sub_mul_geom_sum)

/-- One step value paired with a boolean flag indicating whether a forced parent reset occurs. -/
structure ResetStep (α : Type*) where
  /-- Active value observed at this step. -/
  val : α
  /-- Whether a forced parent reset triggers resampling at this step. -/
  reset : Bool
  deriving DecidableEq

/-- Number of non-reset transitions where the active value changes across `(s₀, evs)`. -/
@[expose]
def unresetChanges {α : Type*} [DecidableEq α] : α → List (ResetStep α) → ℕ
  | _, [] => 0
  | _, ⟨s₁, true⟩ :: rest => unresetChanges s₁ rest
  | s₀, ⟨s₁, false⟩ :: rest => (if s₁ = s₀ then 0 else 1) + unresetChanges s₁ rest

namespace TreeSchedule

variable (P : TreeSchedule)

/-- Uniform candidate-seed oracle specification answering level `ℓ` with `P.NodeSeed ℓ`. -/
abbrev seedDrawSpec : OracleSpec ℕ :=
  P.NodeSeed

/-- Uniform distribution `PMF.uniformOfFintype (P.NodeSeed ℓ)` over candidate seeds at level `ℓ`
(`Algorithm 4`, Line 2). -/
noncomputable def seedDrawLaw (ℓ : ℕ) : PMF (P.seedDrawSpec ℓ) :=
  PMF.uniformOfFintype (P.NodeSeed ℓ)

private theorem seedDrawLaw_apply (ℓ : ℕ) (g : P.NodeSeed ℓ) :
    P.seedDrawLaw ℓ g = (Fintype.card (P.NodeSeed ℓ) : ℝ≥0∞)⁻¹ :=
  PMF.uniformOfFintype_apply g

open scoped Classical in
/-- Fuel-bounded model of `Algorithm 4`, Lines 2–5: for an arbitrary active set `s`, draws at most
`fuel` uniform candidate seeds `g ∈ P.NodeSeed ℓ` and returns `some g` on the first draw satisfying
`P.IsGoodNodeSeed ℓ g s`, or `none` upon fuel exhaustion. -/
@[expose]
noncomputable def sampleGoodNodeSeed (fuel ℓ : ℕ) (s : Finset (P.PrimId ℓ)) :
    OracleComp P.seedDrawSpec (Option (P.NodeSeed ℓ)) :=
  OracleComp.retry (fun g => P.IsGoodNodeSeed ℓ g s)
    (OracleComp.query (spec := P.seedDrawSpec) ℓ) fuel

variable {P}

open scoped Classical in
private theorem toOuterMeasure_seedDrawLaw_not_isGoodNodeSeed_le (hcr : P.ConcentrationReady)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) {s : Finset (P.PrimId ℓ)} (hb : P.validPrimBounds ℓ s) :
    (OracleComp.evalWith P.seedDrawLaw
        (OracleComp.query (spec := P.seedDrawSpec) ℓ)).toOuterMeasure
      {g : P.NodeSeed ℓ | ¬ P.IsGoodNodeSeed ℓ g s} ≤ 2⁻¹ := by
  rw [OracleComp.evalWith_query]
  dsimp only [seedDrawLaw]
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_dens_le _
    ({g : P.NodeSeed ℓ | ¬ P.IsGoodNodeSeed ℓ g s} : Finset (P.NodeSeed ℓ))
    (fun g hg => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩))
    (P.dens_not_isGoodNodeSeed_lt_half hcr hℓ s hb.1 hb.2).le).trans_eq ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]

/-- Geometric failure decay: under `P.ConcentrationReady`, `ℓ ≤ P.depth`, and
`P.validPrimBounds ℓ s`, `sampleGoodNodeSeed fuel ℓ s` returns `none` with probability at most
`2⁻¹ ^ fuel`. -/
theorem evalWith_sampleGoodNodeSeed_none_le (hcr : P.ConcentrationReady)
    (fuel : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) {s : Finset (P.PrimId ℓ)} (hb : P.validPrimBounds ℓ s) :
    OracleComp.evalWith P.seedDrawLaw (P.sampleGoodNodeSeed fuel ℓ s) none ≤
      (2⁻¹ : ℝ≥0∞) ^ fuel := by
  classical
  exact OracleComp.evalWith_retry_none_le (fun g => P.IsGoodNodeSeed ℓ g s)
    (OracleComp.query (spec := P.seedDrawSpec) ℓ) P.seedDrawLaw
    (P.toOuterMeasure_seedDrawLaw_not_isGoodNodeSeed_le hcr hℓ hb) fuel

/-- Expected candidate-seed trial count: under `P.ConcentrationReady`, `ℓ ≤ P.depth`, and
`P.validPrimBounds ℓ s`, `sampleGoodNodeSeed fuel ℓ s` makes at most `2` candidate draws in
expectation at unit query cost (`fun _ => 1`) for every `fuel : ℕ`. -/
theorem expectedCost_sampleGoodNodeSeed_le (hcr : P.ConcentrationReady)
    (fuel : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) {s : Finset (P.PrimId ℓ)} (hb : P.validPrimBounds ℓ s) :
    OracleComp.expectedCost P.seedDrawLaw (fun _ => 1) (P.sampleGoodNodeSeed fuel ℓ s) ≤ 2 := by
  classical
  simpa only [sampleGoodNodeSeed, OracleComp.expectedCost_query, mul_one] using
    OracleComp.expectedCost_retry_le_two_mul (fun g => P.IsGoodNodeSeed ℓ g s)
      (OracleComp.query (spec := P.seedDrawSpec) ℓ) P.seedDrawLaw (fun _ => 1)
      (P.toOuterMeasure_seedDrawLaw_not_isGoodNodeSeed_le hcr hℓ hb) fuel

variable (P)

/-- Oracle query requesting a good node seed at level `lvl ≤ P.depth` for an active primitive-ID
set `primSet` satisfying `P.validPrimBounds lvl primSet`. -/
structure GoodSeedQuery where
  /-- Tree level `0 ≤ lvl ≤ P.depth` of the node being rehashed. -/
  lvl : ℕ
  /-- Level bound `lvl ≤ P.depth`. -/
  lvl_le : lvl ≤ P.depth
  /-- Active primitive-ID set routed to the node. -/
  primSet : Finset (P.PrimId lvl)
  /-- Occupancy window invariant `P.validPrimBounds lvl primSet`. -/
  card_bounds : P.validPrimBounds lvl primSet

/-- Good-seed oracle specification answering `q : P.GoodSeedQuery` with a seed satisfying
`P.IsGoodNodeSeed q.lvl g q.primSet`. -/
abbrev goodSeedSpec : OracleSpec P.GoodSeedQuery :=
  fun q => { g : P.NodeSeed q.lvl // P.IsGoodNodeSeed q.lvl g q.primSet }

open Classical in
private noncomputable instance instFintypeGoodSeedSpec (q : P.GoodSeedQuery) :
    Fintype (P.goodSeedSpec q) :=
  Subtype.fintype _

/-- Uniform distribution over good node seeds answering `q : P.GoodSeedQuery` under
`P.ConcentrationReady`. -/
noncomputable def goodSeedLaw (hcr : P.ConcentrationReady)
    (q : P.GoodSeedQuery) : PMF (P.goodSeedSpec q) :=
  have : Nonempty (P.goodSeedSpec q) :=
    let ⟨g, hg⟩ := P.exists_isGoodNodeSeed hcr q.lvl_le q.primSet q.card_bounds.1 q.card_bounds.2
    ⟨⟨g, hg⟩⟩
  PMF.uniformOfFintype (P.goodSeedSpec q)

open scoped Classical in
/-- Pointwise probability mass of `goodSeedLaw hcr q` on any good seed answer `a`. -/
theorem goodSeedLaw_apply (hcr : P.ConcentrationReady) (q : P.GoodSeedQuery)
    (a : P.goodSeedSpec q) :
    P.goodSeedLaw hcr q a =
      (#(Finset.univ.filter fun g : P.NodeSeed q.lvl =>
        P.IsGoodNodeSeed q.lvl g q.primSet) : ℝ≥0∞)⁻¹ := by
  simp [goodSeedLaw, PMF.uniformOfFintype_apply, Fintype.card_subtype]

/-- Query `goodSeedSpec` when `s` satisfies `validPrimBounds`, or return `default`. -/
@[expose]
noncomputable def queryGoodOrArb (L : ℕ) (hL : L ≤ P.depth)
    (s : Finset (P.PrimId L)) : OracleComp P.goodSeedSpec (P.NodeSeed L) :=
  if hb : P.validPrimBounds L s then do
    let r ← OracleComp.query (spec := P.goodSeedSpec) ⟨L, hL, s, hb⟩
    pure r.val
  else
    pure default

private theorem isQueryBounded_queryGoodOrArb (L : ℕ) (hL : L ≤ P.depth)
    (s : Finset (P.PrimId L)) :
    OracleComp.IsQueryBounded (P.queryGoodOrArb L hL s) 1 := by
  dsimp only [queryGoodOrArb]
  split_ifs with hb
  · simpa using (OracleComp.IsCostBounded.query (spec := P.goodSeedSpec) (cost := fun _ => 1)
      (⟨L, hL, s, hb⟩ : P.GoodSeedQuery)).bind fun r =>
        OracleComp.IsCostBounded.pure (spec := P.goodSeedSpec) (cost := fun _ => 1) r.val 0
  · exact OracleComp.IsCostBounded.pure (spec := P.goodSeedSpec) (cost := fun _ => 1) default 1

variable {P}

/-- Every seed in `supportWith possible (P.queryGoodOrArb L hL s)` satisfies `P.IsGoodNodeSeed L`
on `s` whenever `s` satisfies `P.validPrimBounds L`. -/
theorem isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb
    {possible : (q : P.GoodSeedQuery) → Set (P.goodSeedSpec q)}
    {L : ℕ} (hL : L ≤ P.depth) {s : Finset (P.PrimId L)} (hb : P.validPrimBounds L s)
    {g : P.NodeSeed L}
    (hg : g ∈ OracleComp.supportWith possible (P.queryGoodOrArb L hL s)) :
    P.IsGoodNodeSeed L g s := by
  simp only [queryGoodOrArb, dite_eq_left hb, OracleComp.mem_supportWith_bind_iff] at hg
  obtain ⟨r, _, hgr⟩ := hg
  exact OracleComp.eq_of_mem_supportWith_pure hgr ▸ r.property

/-- Pointwise `some`-outcome probability of `sampleGoodNodeSeed` is bounded by `queryGoodOrArb` for
every `fuel : ℕ`. -/
theorem evalWith_sampleGoodNodeSeed_some_le (hcr : P.ConcentrationReady)
    (fuel : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) {s : Finset (P.PrimId ℓ)}
    (hb : P.validPrimBounds ℓ s) (a : P.NodeSeed ℓ) :
    OracleComp.evalWith P.seedDrawLaw (P.sampleGoodNodeSeed fuel ℓ s) (some a) ≤
      OracleComp.evalWith (P.goodSeedLaw hcr) (P.queryGoodOrArb ℓ hℓ s) a := by
  classical
  dsimp only [sampleGoodNodeSeed, queryGoodOrArb]
  rw [dite_eq_left hb, OracleComp.evalWith_retry_some (fun g => P.IsGoodNodeSeed ℓ g s)
    (OracleComp.query (spec := P.seedDrawSpec) ℓ) P.seedDrawLaw fuel a]
  split_ifs with ha
  · rw [OracleComp.evalWith_query, OracleComp.evalWith_bind,
      Probability.PMF.bind_apply_eq_of_unique _ (a₀ := ⟨a, ha⟩) fun r _ hr => by
        simp [OracleComp.evalWith_pure, PMF.pure_apply,
          show a ≠ r.val from fun h => hr (Subtype.ext h.symm)],
      OracleComp.evalWith_query, OracleComp.evalWith_pure, PMF.pure_apply_self, mul_one,
      P.goodSeedLaw_apply hcr, P.seedDrawLaw_apply ℓ a]
    let C := Fintype.card (P.NodeSeed ℓ)
    let G₀ := Finset.univ.filter fun g : P.NodeSeed ℓ => P.IsGoodNodeSeed ℓ g s
    set q : ℝ≥0∞ := (P.seedDrawLaw ℓ).toOuterMeasure {g : P.NodeSeed ℓ | ¬ P.IsGoodNodeSeed ℓ g s}
    let p : ℝ≥0∞ := (#G₀ : ℝ≥0∞) * (C : ℝ≥0∞)⁻¹
    have hpq : p + q = 1 := by
      have hpart := (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (P.NodeSeed ℓ)))
        (p := fun g : P.NodeSeed ℓ => P.IsGoodNodeSeed ℓ g s)).trans Finset.card_univ
      rw [show q = _ from Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype _]
      simp only [p, G₀, C, Set.mem_ofPred_eq]
      rw [← add_mul, ← Nat.cast_add, hpart, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (ENNReal.natCast_ne_top C)]
    have hq_le : q ≤ 1 := le_add_self.trans_eq hpq
    change (C : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range fuel, q ^ i ≤ (#G₀ : ℝ≥0∞)⁻¹
    rw [← one_div (#G₀ : ℝ≥0∞), ENNReal.le_div_iff_mul_le
      (Or.inl (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩).ne'))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm, ← mul_assoc]
    change p * ∑ i ∈ Finset.range fuel, q ^ i ≤ 1
    rw [ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hq_le) hpq,
      one_sub_mul_geom_sum hq_le fuel]
    exact tsub_le_self
  · simp

variable (P)

open Classical in
/-- Single-step transition of the idealized single-node resampling process: resamples via
`queryGoodOrArb` on a forced parent reset or when the current seed `g` fails `IsGoodNodeSeed` on
`ev.val`, and keeps `g` otherwise. -/
@[expose]
noncomputable def singleNodeStep (L : ℕ) (hL : L ≤ P.depth)
    (ev : ResetStep (Finset (P.PrimId L))) (g : P.NodeSeed L) :
    OracleComp P.goodSeedSpec (P.NodeSeed L) :=
  if ev.reset then
    P.queryGoodOrArb L hL ev.val
  else if P.IsGoodNodeSeed L g ev.val then
    pure g
  else
    P.queryGoodOrArb L hL ev.val

private theorem isQueryBounded_singleNodeStep (L : ℕ) (hL : L ≤ P.depth)
    (ev : ResetStep (Finset (P.PrimId L))) (g : P.NodeSeed L) :
    OracleComp.IsQueryBounded (P.singleNodeStep L hL ev g) 1 := by
  classical
  dsimp only [singleNodeStep]
  split_ifs <;> first
    | exact P.isQueryBounded_queryGoodOrArb L hL ev.val
    | exact OracleComp.IsCostBounded.pure _ 1

private noncomputable def singleNodeRem (L : ℕ) (hL : L ≤ P.depth)
    (evs : List (ResetStep (Finset (P.PrimId L)))) (g : P.NodeSeed L) :
    OracleComp P.goodSeedSpec (P.NodeSeed L) :=
  evs.foldlM (fun cur ev => P.singleNodeStep L hL ev cur) g

private theorem isQueryBounded_singleNodeRem (L : ℕ) (hL : L ≤ P.depth)
    (evs : List (ResetStep (Finset (P.PrimId L)))) (g : P.NodeSeed L) :
    OracleComp.IsQueryBounded (P.singleNodeRem L hL evs g) evs.length := by
  dsimp only [singleNodeRem]
  simpa only [mul_one] using OracleComp.IsCostBounded.foldlM
    (fun cur ev => P.isQueryBounded_singleNodeStep L hL ev cur) g evs

/-- Freshly initialized single-node resampling execution on `(s₀, evs)`. -/
noncomputable def singleNodeFresh (L : ℕ) (hL : L ≤ P.depth)
    (s₀ : Finset (P.PrimId L)) (evs : List (ResetStep (Finset (P.PrimId L)))) :
    OracleComp P.goodSeedSpec (P.NodeSeed L) := do
  let g ← P.queryGoodOrArb L hL s₀
  P.singleNodeRem L hL evs g

/-- Unfolding of `singleNodeFresh` as an initial `queryGoodOrArb` draw followed by folding
`singleNodeStep` across `evs`. -/
theorem singleNodeFresh_eq_foldlM (L : ℕ) (hL : L ≤ P.depth)
    (s₀ : Finset (P.PrimId L)) (evs : List (ResetStep (Finset (P.PrimId L)))) :
    P.singleNodeFresh L hL s₀ evs =
      (P.queryGoodOrArb L hL s₀ >>= fun g =>
        evs.foldlM (fun cur ev => P.singleNodeStep L hL ev cur) g) := by
  rfl

/-- On an empty trace `[]`, `singleNodeFresh` performs a single `queryGoodOrArb` draw on `s₀`. -/
theorem singleNodeFresh_nil (L : ℕ) (hL : L ≤ P.depth) (s₀ : Finset (P.PrimId L)) :
    P.singleNodeFresh L hL s₀ [] = P.queryGoodOrArb L hL s₀ := by
  simp [singleNodeFresh, singleNodeRem]

/-- Program equality at a forced reset: the suffix discards the prefix seed and runs
`singleNodeFresh L hL s_r sfx` from scratch (probabilistic independence of the two runs arises
only when interpreted under a fixed oracle law such as `P.goodSeedLaw hcr`). -/
theorem singleNodeFresh_append_reset (L : ℕ) (hL : L ≤ P.depth)
    (s₀ s_r : Finset (P.PrimId L)) (pfx sfx : List (ResetStep (Finset (P.PrimId L)))) :
    P.singleNodeFresh L hL s₀ (pfx ++ ⟨s_r, true⟩ :: sfx) =
      (P.singleNodeFresh L hL s₀ pfx >>= fun _ => P.singleNodeFresh L hL s_r sfx) := by
  classical
  simp only [singleNodeFresh, singleNodeRem, List.foldlM_append, List.foldlM_cons,
    singleNodeStep, ↓reduceIte, bind_assoc]

open scoped Classical in
/-- Appending a non-reset step keeps the current seed when it is good on `s₁` and resamples via
`queryGoodOrArb` otherwise. -/
theorem singleNodeFresh_append_false (L : ℕ) (hL : L ≤ P.depth)
    (s₀ s₁ : Finset (P.PrimId L)) (evs : List (ResetStep (Finset (P.PrimId L)))) :
    P.singleNodeFresh L hL s₀ (evs ++ [⟨s₁, false⟩]) =
      (P.singleNodeFresh L hL s₀ evs >>= fun g =>
        if P.IsGoodNodeSeed L g s₁ then pure g else P.queryGoodOrArb L hL s₁) := by
  simp only [singleNodeFresh, singleNodeRem, List.foldlM_append, List.foldlM_cons,
    List.foldlM_nil, singleNodeStep, Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_pure]

/-- Worst-case query upper bound: `singleNodeFresh L hL s₀ evs` makes at most `evs.length + 1`
good-seed queries. -/
theorem isQueryBounded_singleNodeFresh (L : ℕ) (hL : L ≤ P.depth)
    (s₀ : Finset (P.PrimId L)) (evs : List (ResetStep (Finset (P.PrimId L)))) :
    OracleComp.IsQueryBounded (P.singleNodeFresh L hL s₀ evs) (evs.length + 1) := by
  rw [Nat.add_comm]
  exact (P.isQueryBounded_queryGoodOrArb L hL s₀).bind
    (P.isQueryBounded_singleNodeRem L hL evs)

variable {P}

/-- Output-goodness postcondition: whenever the final active set `(evs.map ResetStep.val).getLastD
s₀` satisfies `P.validPrimBounds L`, every seed in the support of `singleNodeFresh L hL s₀ evs`
satisfies `P.IsGoodNodeSeed L` on that final set. -/
theorem isGoodNodeSeed_of_mem_support_evalWith_singleNodeFresh (hcr : P.ConcentrationReady)
    {L : ℕ} (hL : L ≤ P.depth) (s₀ : Finset (P.PrimId L))
    (evs : List (ResetStep (Finset (P.PrimId L))))
    (hfinal : P.validPrimBounds L ((evs.map ResetStep.val).getLastD s₀)) {g : P.NodeSeed L}
    (hg : g ∈ (OracleComp.evalWith (P.goodSeedLaw hcr)
      (P.singleNodeFresh L hL s₀ evs)).support) :
    P.IsGoodNodeSeed L g ((evs.map ResetStep.val).getLastD s₀) := by
  classical
  cases evs using List.reverseRecOn with
  | nil =>
    exact isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb hL hfinal
      (OracleComp.support_evalWith _ _ ▸ P.singleNodeFresh_nil L hL s₀ ▸ hg)
  | append_singleton pfx ev =>
    simp only [List.map_append, List.map_singleton, List.getLastD_concat] at hfinal ⊢
    rcases ev with ⟨s₁, _ | _⟩
    · rw [P.singleNodeFresh_append_false, OracleComp.evalWith_bind, PMF.mem_support_bind_iff] at hg
      obtain ⟨cur, _, hgs⟩ := hg
      split_ifs at hgs with hgood
      · exact (Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ OracleComp.evalWith_pure .. ▸ hgs)) ▸
          hgood
      · exact isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb hL hfinal
          (OracleComp.support_evalWith _ _ ▸ hgs)
    · rw [P.singleNodeFresh_append_reset L hL s₀ s₁ pfx [], P.singleNodeFresh_nil,
        OracleComp.evalWith_bind, PMF.mem_support_bind_iff] at hg
      obtain ⟨_, _, hgs⟩ := hg
      exact isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb hL hfinal
        (OracleComp.support_evalWith _ _ ▸ hgs)

/-- Non-triviality lower bound: under valid `s₀`, `singleNodeFresh` makes at least one good-seed
query in expectation. -/
theorem one_le_expectedCost_singleNodeFresh (hcr : P.ConcentrationReady) {L : ℕ}
    (hL : L ≤ P.depth) (s₀ : Finset (P.PrimId L))
    (evs : List (ResetStep (Finset (P.PrimId L)))) (hs₀ : P.validPrimBounds L s₀) :
    1 ≤ OracleComp.expectedCost (P.goodSeedLaw hcr) (fun _ => 1)
      (P.singleNodeFresh L hL s₀ evs) := by
  dsimp only [singleNodeFresh, queryGoodOrArb]
  rw [dite_eq_left hs₀, bind_assoc, OracleComp.expectedCost_query_bind]
  exact le_self_add

private theorem unresetChanges_of_all_false {α : Type*} [DecidableEq α] :
    ∀ (evs : List (ResetStep α)) (s₀ : α), (∀ p ∈ evs, p.reset = false) →
      unresetChanges s₀ evs = listChanges s₀ (evs.map ResetStep.val)
  | [], _, _ => rfl
  | ⟨a, b⟩ :: rest, s₀, hall => by
    obtain rfl : b = false := hall ⟨a, b⟩ List.mem_cons_self
    simp only [unresetChanges, List.map_cons, listChanges_cons,
      unresetChanges_of_all_false rest a fun p hp => hall p (List.mem_cons_of_mem _ hp)]

private theorem unresetChanges_append_true {α : Type*} [DecidableEq α]
    (s_r : α) (sfx : List (ResetStep α)) :
    ∀ (pfx : List (ResetStep α)) (s₀ : α), (∀ p ∈ pfx, p.reset = false) →
      unresetChanges s₀ (pfx ++ ⟨s_r, true⟩ :: sfx) =
        unresetChanges s₀ pfx + unresetChanges s_r sfx
  | [], _, _ => by simp [unresetChanges]
  | ⟨s₁, b⟩ :: pfx, s₀, hall => by
    obtain rfl : b = false := hall ⟨s₁, b⟩ List.mem_cons_self
    simp only [List.cons_append, unresetChanges,
      unresetChanges_append_true s_r sfx pfx s₁ fun p hp => hall p (List.mem_cons_of_mem _ hp),
      Nat.add_assoc]

open scoped Classical in
private theorem expectedCost_queryGoodOrArb_bind (hcr : P.ConcentrationReady)
    {L : ℕ} (hL : L ≤ P.depth) {s₀ : Finset (P.PrimId L)} (hs₀ : P.validPrimBounds L s₀)
    (f : P.NodeSeed L → OracleComp P.goodSeedSpec (P.NodeSeed L))
    (gVal : P.NodeSeed L → ℝ) (hnn : ∀ g, 0 ≤ gVal g)
    (hf : ∀ g, OracleComp.expectedCost (P.goodSeedLaw hcr) (fun _ => 1) (f g) =
      ENNReal.ofReal (gVal g)) :
    OracleComp.expectedCost (P.goodSeedLaw hcr) (fun _ => 1)
        (P.queryGoodOrArb L hL s₀ >>= f) =
      ENNReal.ofReal
        (1 + (∑ g ∈ Finset.univ.filter fun g : P.NodeSeed L => P.IsGoodNodeSeed L g s₀,
          gVal g) /
          (#(Finset.univ.filter fun g : P.NodeSeed L => P.IsGoodNodeSeed L g s₀) : ℝ)) := by
  dsimp only [queryGoodOrArb]
  rw [dite_eq_left hs₀, bind_assoc, OracleComp.expectedCost_query_bind]
  simp only [pure_bind]
  let q₀ : P.GoodSeedQuery := ⟨L, hL, s₀, hs₀⟩
  let G₀ := Finset.univ.filter fun g : P.NodeSeed L => P.IsGoodNodeSeed L g s₀
  obtain ⟨g_wit, hg_wit⟩ := P.exists_isGoodNodeSeed hcr hL s₀ hs₀.1 hs₀.2
  have hG₀_real : (0 : ℝ) < #G₀ :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨g_wit, mem_filter.mpr ⟨mem_univ _, hg_wit⟩⟩)
  rw [tsum_fintype,
    Finset.sum_congr rfl fun (a : P.goodSeedSpec q₀) _ => by rw [P.goodSeedLaw_apply hcr q₀ a, hf],
    ← Finset.mul_sum,
    ← Finset.sum_subtype G₀ (fun _ => by simp [G₀]) (fun g => ENNReal.ofReal (gVal g)),
    ← ENNReal.ofReal_sum_of_nonneg fun g _ => hnn g,
    ENNReal.ofReal_add zero_le_one (div_nonneg (Finset.sum_nonneg fun g _ => hnn g) hG₀_real.le),
    ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hG₀_real, ENNReal.ofReal_natCast,
    ENNReal.div_eq_inv_mul]

private theorem expectedCost_singleNodeRem_noResets (hcr : P.ConcentrationReady)
    {L : ℕ} (hL : L ≤ P.depth) :
    ∀ (evs : List (ResetStep (Finset (P.PrimId L)))),
      (∀ p ∈ evs, P.validPrimBounds L p.val ∧ p.reset = false) →
      ∀ g : P.NodeSeed L,
        OracleComp.expectedCost (P.goodSeedLaw hcr) (fun _ => 1)
            (P.singleNodeRem L hL evs g) =
          ENNReal.ofReal (P.expectedRemRehashes L (evs.map ResetStep.val) g)
  | [], _, g => by simp [singleNodeRem]
  | ⟨s₁, b⟩ :: rest, hall, g => by
    classical
    obtain ⟨hs₁, rfl⟩ := hall ⟨s₁, b⟩ List.mem_cons_self
    have ih := expectedCost_singleNodeRem_noResets hcr hL rest
      fun p hp => hall p (List.mem_cons_of_mem _ hp)
    rw [List.map_cons, P.expectedRemRehashes_cons]
    change OracleComp.expectedCost (P.goodSeedLaw hcr) (fun _ => 1)
      ((if P.IsGoodNodeSeed L g s₁ then pure g else P.queryGoodOrArb L hL s₁) >>=
        P.singleNodeRem L hL rest) = _
    split_ifs with hg1
    · simpa only [pure_bind] using ih g
    · exact P.expectedCost_queryGoodOrArb_bind hcr hL hs₁ _ _
        (fun g' => P.expectedRemRehashes_nonneg L _ g') ih

private theorem expectedCost_singleNodeFresh_noResets_le (hcr : P.ConcentrationReady)
    {L : ℕ} (hL : L ≤ P.depth) (s₀ : Finset (P.PrimId L))
    (evs : List (ResetStep (Finset (P.PrimId L)))) (hs₀ : P.validPrimBounds L s₀)
    (hevs : ∀ p ∈ evs, P.validPrimBounds L p.val) (hfalse : ∀ p ∈ evs, p.reset = false) :
    OracleComp.expectedCost (P.goodSeedLaw hcr) (fun _ => 1)
        (P.singleNodeFresh L hL s₀ evs) ≤
      ENNReal.ofReal (1 + 20 * (unresetChanges s₀ evs : ℝ) / (P.nFloor L : ℝ) ^ 2) := by
  rw [show OracleComp.expectedCost (P.goodSeedLaw hcr) (fun _ => 1)
      (P.singleNodeFresh L hL s₀ evs) =
        ENNReal.ofReal (P.expectedSubseqSuccesses L s₀ (evs.map ResetStep.val)) from
      P.expectedCost_queryGoodOrArb_bind hcr hL hs₀ _ _
        (fun g => P.expectedRemRehashes_nonneg L _ g)
        (expectedCost_singleNodeRem_noResets hcr hL evs fun p hp => ⟨hevs p hp, hfalse p hp⟩),
    unresetChanges_of_all_false evs s₀ hfalse]
  exact ENNReal.ofReal_le_ofReal
    (P.expectedSubseqSuccesses_le hcr hL s₀ (evs.map ResetStep.val) hs₀ fun s hs =>
      let ⟨p, hp, hpe⟩ := List.mem_map.mp hs
      hpe ▸ hevs p hp)

/-- Expected good-seed query bound for `singleNodeFresh` across arbitrary forced-reset traces:
at most `(1 + evs.countP ResetStep.reset) + 20 * unresetChanges s₀ evs / (nFloor L) ^ 2`. -/
theorem expectedCost_singleNodeFresh_le (hcr : P.ConcentrationReady) {L : ℕ} (hL : L ≤ P.depth)
    (s₀ : Finset (P.PrimId L)) (evs : List (ResetStep (Finset (P.PrimId L))))
    (hs₀ : P.validPrimBounds L s₀) (hevs : ∀ p ∈ evs, P.validPrimBounds L p.val) :
    OracleComp.expectedCost (P.goodSeedLaw hcr) (fun _ => 1)
        (P.singleNodeFresh L hL s₀ evs) ≤
      ENNReal.ofReal
        ((1 + (evs.countP ResetStep.reset : ℝ)) +
          20 * (unresetChanges s₀ evs : ℝ) / (P.nFloor L : ℝ) ^ 2) := by
  let pfx := evs.takeWhile fun p => !p.reset
  let rest := evs.dropWhile fun p => !p.reset
  have hsplit : evs = pfx ++ rest := (List.takeWhile_append_dropWhile (l := evs)).symm
  have hpfx_false : ∀ p ∈ pfx, p.reset = false := fun p hp => by
    simpa using List.all_eq_true.mp List.all_takeWhile p hp
  cases hrest : rest with
  | nil =>
    rw [hrest, List.append_nil] at hsplit
    have hall : ∀ p ∈ evs, p.reset = false := fun p hp => hpfx_false p (hsplit ▸ hp)
    rw [List.countP_eq_zero.mpr fun p hp => by simp [hall p hp], Nat.cast_zero, add_zero]
    exact expectedCost_singleNodeFresh_noResets_le hcr hL s₀ evs hs₀ hevs hall
  | cons hd sfx =>
    have hhd_true : hd.reset = true := by
      simpa [rest, hrest] using List.head_dropWhile_not
        (fun p : ResetStep (Finset (P.PrimId L)) => !p.reset) (l := evs) (by simp [rest, hrest])
    rcases hd with ⟨s_r, _⟩
    cases hhd_true
    rw [hrest] at hsplit
    have hsfx_lt : sfx.length < evs.length := by
      rw [hsplit, List.length_append, List.length_cons]
      omega
    rw [hsplit, P.singleNodeFresh_append_reset L hL s₀ s_r pfx sfx, OracleComp.expectedCost_bind]
    simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    refine (add_le_add
      (expectedCost_singleNodeFresh_noResets_le hcr hL s₀ pfx hs₀
        (fun p hp => hevs p (hsplit ▸ List.mem_append_left _ hp)) hpfx_false)
      (expectedCost_singleNodeFresh_le hcr hL s_r sfx
        (hevs ⟨s_r, true⟩ (hsplit ▸ List.mem_append_right _ List.mem_cons_self))
        (fun p hp => hevs p (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp))))
      ).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show (pfx ++ ⟨s_r, true⟩ :: sfx).countP ResetStep.reset = 1 + sfx.countP ResetStep.reset by
        rw [List.countP_append, (List.countP_eq_zero (l := pfx) (p := ResetStep.reset)).mpr
            fun p hp => by simp [hpfx_false p hp],
          Nat.zero_add, List.countP_cons_of_pos rfl, Nat.add_comm],
      unresetChanges_append_true s_r sfx pfx s₀ hpfx_false]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    push_cast
    ring
termination_by evs.length

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
