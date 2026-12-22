/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SingleNodeExec
public import CslibFrontier.Languages.Probabilistic.QueryCount.DomPartial
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Tactic.SuppCases

/-!
# Fuel-Bounded Breadth-First Subtree Seed Samplers and Idealized Truncated Envelopes

Intermediate building block toward `#5349` for the subconstant-redundancy dictionary tree of
Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant
Wasted Bits per Key* ([LiLiangYuZhou2024, Section 5.5, Algorithm 4];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF p. 34 / printed p. 33).

Under the repository's regime-switched `P.NodeSeed` adaptation and `P.ConcentrationReady`, this
module formalizes truncated seed tables (`TruncSeeds`, storing levels `j < ℓ`), `noncomputable`
idealized top-down good-seed envelopes (`initIdealTrunc`, `stepIdealTrunc`), and `noncomputable`
fuel-bounded uniform-seed breadth-first subtree samplers (`execRehashSubtreeSeeds`, `execInitSeeds`,
relying on classical decidability of `IsGoodNodeSeed` and noncomputable coordinate routing
`primSetAt`).

Material deviations from [LiLiangYuZhou2024, Section 5.5, Algorithm 4]:
* Source `Algorithm 4` resamples unboundedly until success (Las Vegas); here
  `execRehashSubtreeSeeds` and `execInitSeeds` truncate each node's rejection loop at `fuel`
  attempts and return `none` upon exhaustion.
* Source `Algorithm 4` traverses subtrees recursively depth-first while reconstructing node tables
  and routing keys; here `execRehashSubtreeSeeds` and `execInitSeeds` perform breadth-first
  level-by-level seed-only sampling without key/table reconstruction.
* Cost bounds measure pure `OracleComp.expectedCost` under arbitrary level weights `w : ℕ → ℝ≥0∞`
  (with no Word-RAM running-time claim). Multi-step randomized histories (`Claim 5.4`, `Lemma 5.3`)
  remain tracked under `#5349`.

## Main definitions

* `TreeSchedule.TruncSeeds`, `TreeSchedule.GoodTrunc`, `TreeSchedule.sumNumNodes`,
  `TreeSchedule.StepTruncResult`: prefix seed tables (`j < ℓ`), prefix goodness, cumulative node
  counts, and single-step mask output.
* `TreeSchedule.initIdealTrunc`, `TreeSchedule.stepIdealTrunc`: idealized top-down good-seed
  initialization and single-step update envelopes.
* `TreeSchedule.execRehashSubtreeSeeds`, `TreeSchedule.execInitSeeds`: fuel-bounded uniform-seed
  breadth-first subtree and root initialization samplers.

## Main results

* `TreeSchedule.GoodTrunc.validPrimBounds`, `TreeSchedule.mem_support_initIdealTrunc`,
  `TreeSchedule.mem_support_stepIdealTrunc`, `TreeSchedule.stepIdealTrunc_need_eq`,
  `TreeSchedule.stepIdealTrunc_rehashed_eq`: occupancy, support, and resampling-mask invariants
  of the idealized envelopes.
* `TreeSchedule.execRehashSubtreeSeeds_of_depth_lt`,
  `TreeSchedule.execRehashSubtreeSeeds_fuel_zero`, `TreeSchedule.execInitSeeds_fuel_zero`:
  out-of-range level failure (`P.depth < ℓ₀`) and immediate abort at `fuel = 0`.
* `TreeSchedule.queriesSatisfy_execRehashSubtreeSeeds`, `TreeSchedule.queriesSatisfy_execInitSeeds`:
  level-range query containment (`ℓ₀ ≤ j ≤ P.depth` and `j ≤ P.depth`).
* `TreeSchedule.mem_support_execRehashSubtreeSeeds`, `TreeSchedule.mem_support_execInitSeeds`:
  global goodness and verbatim off-subtree seed preservation on supported `some` outputs.
* `TreeSchedule.evalWith_execRehashSubtreeSeeds_none_le`,
  `TreeSchedule.evalWith_execInitSeeds_none_le`: geometric failure decay
  `sumNumNodes (depth + 1) * 2⁻¹ ^ fuel`.
* `TreeSchedule.domPartial_execInitSeeds`,
  `TreeSchedule.domPartial_execRehashSubtreeSeeds_stepIdealTrunc`: pointwise `some`-probability and
  factor-`2` level-weighted expected-cost domination by the idealized envelopes.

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

namespace TreeSchedule

/-! ## Section 1: Prefix Seed Assignments and Prefix Goodness -/

/-- Truncated forest seed assignment storing node seeds at levels `0 ≤ j < ℓ`. -/
@[ext]
structure TruncSeeds (P : TreeSchedule) (ℓ : ℕ) where
  /-- Per-node hash seed at `(j, u)` for `j < ℓ` (`j ≤ P.depth`). -/
  seed : ∀ (j : ℕ), j < ℓ → j ≤ P.depth → Fin (P.numNodes j) → P.NodeSeed j

/-- Empty truncated seed assignment at level `0`. -/
@[expose]
def TruncSeeds.empty {P : TreeSchedule} : P.TruncSeeds 0 where
  seed _ h := absurd h (Nat.not_lt_zero _)

/-- Extend `ts : P.TruncSeeds ℓ` to a full `SeedAssignment` via `default` at levels `≥ ℓ`. -/
@[expose]
def TruncSeeds.toFull {P : TreeSchedule} {ℓ : ℕ} (ts : P.TruncSeeds ℓ) : P.SeedAssignment where
  seed j hj u := if h : j < ℓ then ts.seed j h hj u else default

/-- Reading `ts.toFull` at any stored level `j < ℓ` recovers `ts.seed`. -/
theorem TruncSeeds.toFull_seed {P : TreeSchedule} {ℓ j : ℕ} (ts : P.TruncSeeds ℓ)
    (hjℓ : j < ℓ) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    ts.toFull.seed j hj u = ts.seed j hjℓ hj u := by
  simp [toFull, hjℓ]

/-- Restrict `ts : P.TruncSeeds (ℓ + 1)` to levels `0 ≤ j < ℓ`. -/
@[expose]
def TruncSeeds.restrict {P : TreeSchedule} {ℓ : ℕ} (ts : P.TruncSeeds (ℓ + 1)) :
    P.TruncSeeds ℓ where
  seed j hj := ts.seed j (Nat.lt_succ_of_lt hj)

/-- Extract the level-`ℓ` seed row from `ts : P.TruncSeeds (ℓ + 1)`. -/
@[expose]
def TruncSeeds.lastRow {P : TreeSchedule} {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    (ts : P.TruncSeeds (ℓ + 1)) : Fin (P.numNodes ℓ) → P.NodeSeed ℓ :=
  ts.seed ℓ (Nat.lt_succ_self ℓ) hℓ

/-- Extend `anc : P.TruncSeeds ℓ` with a level-`ℓ` seed row; when `ℓ > P.depth`, no stored level
`j ≤ P.depth` reaches `j = ℓ`, so `row` is unused and `anc.extend row` widens the level bound. -/
@[expose]
def TruncSeeds.extend {P : TreeSchedule} {ℓ : ℕ} (anc : P.TruncSeeds ℓ)
    (row : Fin (P.numNodes ℓ) → P.NodeSeed ℓ) : P.TruncSeeds (ℓ + 1) where
  seed j hj hjd u :=
    if h : j < ℓ then anc.seed j h hjd u
    else
      have heq : j = ℓ := by omega
      Eq.ndrec (motive := fun m => Fin (P.numNodes m) → P.NodeSeed m) row heq.symm u

/-- Extending `anc` by a level-`ℓ` row preserves all strictly shallower levels `j < ℓ`. -/
theorem TruncSeeds.extend_seed_lt {P : TreeSchedule} {ℓ j : ℕ} (anc : P.TruncSeeds ℓ)
    (row : Fin (P.numNodes ℓ) → P.NodeSeed ℓ) (hj : j < ℓ) (hjd : j ≤ P.depth)
    (u : Fin (P.numNodes j)) :
    (anc.extend row).seed j (Nat.lt_succ_of_lt hj) hjd u = anc.seed j hj hjd u := by
  simp [extend, hj]

/-- Extending `anc` by `row` stores `row` at level `ℓ ≤ P.depth`. -/
theorem TruncSeeds.extend_seed_eq {P : TreeSchedule} {ℓ : ℕ} (anc : P.TruncSeeds ℓ)
    (hℓ : ℓ ≤ P.depth) (row : Fin (P.numNodes ℓ) → P.NodeSeed ℓ) (v : Fin (P.numNodes ℓ)) :
    (anc.extend row).seed ℓ (Nat.lt_succ_self ℓ) hℓ v = row v := by
  simp [extend]

/-- Restricting `anc.extend row` back to levels `j < ℓ` recovers `anc`. -/
theorem TruncSeeds.restrict_extend {P : TreeSchedule} {ℓ : ℕ} (anc : P.TruncSeeds ℓ)
    (row : Fin (P.numNodes ℓ) → P.NodeSeed ℓ) :
    (anc.extend row).restrict = anc := by
  ext j hj hjd u
  exact anc.extend_seed_lt row hj hjd u

/-- Reading `lastRow` of an extended truncated seed assignment recovers `row`. -/
theorem TruncSeeds.lastRow_extend {P : TreeSchedule} {ℓ : ℕ} (anc : P.TruncSeeds ℓ)
    (hℓ : ℓ ≤ P.depth) (row : Fin (P.numNodes ℓ) → P.NodeSeed ℓ) :
    (anc.extend row).lastRow hℓ = row := by
  funext v
  exact anc.extend_seed_eq hℓ row v

/-- Extending `ts.restrict` by `ts.lastRow hℓ` recovers `ts`. -/
theorem TruncSeeds.extend_restrict_lastRow {P : TreeSchedule} {ℓ : ℕ} (ts : P.TruncSeeds (ℓ + 1))
    (hℓ : ℓ ≤ P.depth) :
    ts.restrict.extend (ts.lastRow hℓ) = ts := by
  ext j hj hjd u
  by_cases hjℓ : j < ℓ
  · exact ts.restrict.extend_seed_lt (ts.lastRow hℓ) hjℓ hjd u
  · obtain rfl : j = ℓ := by omega
    exact ts.restrict.extend_seed_eq hjd (ts.lastRow hℓ) u

/-- Extending `anc` by `row` preserves `primSetAt` at every level `j ≤ ℓ`. -/
theorem TruncSeeds.primSetAt_extend_eq {P : TreeSchedule} {ℓ j : ℕ} (anc : P.TruncSeeds ℓ)
    (row : Fin (P.numNodes ℓ) → P.NodeSeed ℓ) (S : Finset (Fin P.paddedUniv))
    (hjℓ : j ≤ ℓ) (hjd : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    (anc.extend row).toFull.primSetAt S j hjd u = anc.toFull.primSetAt S j hjd u := by
  refine SeedAssignment.primSetAt_congr_ancestors S hjd u fun i hi => ?_
  have hiℓ : i < ℓ := Nat.lt_of_lt_of_le hi hjℓ
  rw [(anc.extend row).toFull_seed (Nat.lt_succ_of_lt hiℓ), anc.toFull_seed hiℓ,
    anc.extend_seed_lt row hiℓ]

/-- Restricting `ts` preserves `primSetAt` at every level `j ≤ ℓ`. -/
theorem TruncSeeds.primSetAt_restrict_eq {P : TreeSchedule} {ℓ j : ℕ}
    (ts : P.TruncSeeds (ℓ + 1)) (S : Finset (Fin P.paddedUniv))
    (hjℓ : j ≤ ℓ) (hjd : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    ts.restrict.toFull.primSetAt S j hjd u = ts.toFull.primSetAt S j hjd u := by
  refine SeedAssignment.primSetAt_congr_ancestors S hjd u fun i hi => ?_
  have hiℓ : i < ℓ := Nat.lt_of_lt_of_le hi hjℓ
  rw [ts.restrict.toFull_seed hiℓ, ts.toFull_seed (Nat.lt_succ_of_lt hiℓ)]
  rfl

/-- Project a full `SeedAssignment` onto `TruncSeeds P ℓ`. -/
@[expose]
def truncOfSeeds (P : TreeSchedule) (ℓ : ℕ) (s : P.SeedAssignment) : P.TruncSeeds ℓ where
  seed j _ := s.seed j

/-- Full-depth projection `truncOfSeeds (P.depth + 1)` followed by `toFull` is the identity. -/
theorem toFull_truncOfSeeds {P : TreeSchedule} (g : P.SeedAssignment) :
    (P.truncOfSeeds (P.depth + 1) g).toFull = g := by
  ext j hj v
  exact (P.truncOfSeeds (P.depth + 1) g).toFull_seed (Nat.lt_succ_of_le hj) hj v

/-- Projecting `ts.toFull` onto `TruncSeeds ℓ` recovers `ts`. -/
theorem truncOfSeeds_toFull {P : TreeSchedule} {ℓ : ℕ} (ts : P.TruncSeeds ℓ) :
    P.truncOfSeeds ℓ ts.toFull = ts := by
  ext j hj hjd u
  exact ts.toFull_seed hj hjd u

/-- Truncated seed-goodness invariant on `S` at all levels `j < ℓ`. -/
@[expose]
def GoodTrunc {P : TreeSchedule} (ℓ : ℕ) (S : Finset (Fin P.paddedUniv))
    (ts : P.TruncSeeds ℓ) : Prop :=
  (P.nLow 0 ≤ #S ∧ #S ≤ P.nHigh 0) ∧
    ∀ (j : ℕ) (hj : j < ℓ) (hjd : j ≤ P.depth) (u : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (ts.seed j hj hjd u) (ts.toFull.primSetAt S j hjd u)

/-- Under `GoodTrunc ℓ S anc`, every level-`ℓ` node (`ℓ ≤ P.depth`) receives a `validPrimBounds`
primitive-ID set. -/
theorem GoodTrunc.validPrimBounds {P : TreeSchedule} {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    {S : Finset (Fin P.paddedUniv)} {anc : P.TruncSeeds ℓ} (hg : GoodTrunc ℓ S anc)
    (v : Fin (P.numNodes ℓ)) :
    P.validPrimBounds ℓ (anc.toFull.primSetAt S ℓ hℓ v) :=
  anc.toFull.card_primSetAt_bounds_of_ancestorsGood hg.1 hℓ v fun j hj => by
    rw [anc.toFull_seed hj]
    exact hg.2 j hj (hj.le.trans hℓ) (P.ancestorAt hj.le v)

/-- Cumulative node count across levels `0 ≤ j < ℓ`. -/
@[expose]
def sumNumNodes (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ, P.numNodes j

/-! ## Section 2: Idealized Top-Down Truncated Oracle Processes -/

/-- Output of one level-`ℓ` truncated update step: updated prefix seeds (`j < ℓ`) and a
resampling-request mask on level `ℓ - 1` (vacuously unique when `ℓ = 0`). Outside valid
`validPrimBounds` inputs, `queryGoodOrArb` may return a default seed without issuing a query even
when the corresponding mask bit is `true`. -/
@[ext]
structure StepTruncResult (P : TreeSchedule) (ℓ : ℕ) where
  /-- Updated truncated seed assignment at levels `0 ≤ j < ℓ`. -/
  seeds : P.TruncSeeds ℓ
  /-- Boolean mask recording which level-`(ℓ - 1)` nodes were scheduled for resampling at this step
  (guarded by `0 < ℓ`, so uniquely inhabited at `ℓ = 0`); outside valid `validPrimBounds` inputs,
  `true` denotes a resampling request whose `queryGoodOrArb` call may return a default seed without
  issuing an oracle query. -/
  rehashed : 0 < ℓ → Fin (P.numNodes (ℓ - 1)) → Bool

/-- Whether the parent of a level-`ℓ` node `v` was marked for resampling in
`res : P.StepTruncResult ℓ` (`false` at the root level `ℓ = 0`). -/
@[expose]
def StepTruncResult.parentRehashed {P : TreeSchedule} {ℓ : ℕ} (res : P.StepTruncResult ℓ)
    (v : Fin (P.numNodes ℓ)) : Bool :=
  match ℓ, res, v with
  | 0, _, _ => false
  | m + 1, res, v => res.rehashed (Nat.succ_pos m) (P.parentNode m v)

/-- `noncomputable` top-down idealized initial seed envelope covering levels `0 ≤ j < ℓ`
(`ℓ ≤ P.depth + 1`) on initial padded set `S₀` using `P.goodSeedSpec` and noncomputable routing
`primSetAt` (original). -/
@[expose]
noncomputable def initIdealTrunc (P : TreeSchedule) :
    ∀ (ℓ : ℕ), ℓ ≤ P.depth + 1 → Finset (Fin P.paddedUniv) →
      OracleComp P.goodSeedSpec (P.TruncSeeds ℓ)
  | 0, _, _ => pure TruncSeeds.empty
  | ℓ + 1, hℓ1, S₀ => do
    let anc ← P.initIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) S₀
    let hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    anc.extend <$> OracleComp.pi fun v : Fin (P.numNodes ℓ) =>
      P.queryGoodOrArb ℓ hℓ (anc.toFull.primSetAt S₀ ℓ hℓ v)

open Classical in
/-- `noncomputable` single-step top-down idealized seed update envelope covering levels `0 ≤ j < ℓ`
on target padded key set `S'` using `P.goodSeedSpec`, classical decidability of `IsGoodNodeSeed`,
and noncomputable routing `primSetAt`, returning updated `TruncSeeds ℓ` together with the
last-level resampling-request mask (on valid inputs where `GoodTrunc` holds, every `true` entry
triggers a `goodSeedSpec` query; outside valid `validPrimBounds` inputs, `queryGoodOrArb` may
return a default seed without issuing a query while the mask bit is still set) (original). -/
@[expose]
noncomputable def stepIdealTrunc (P : TreeSchedule) :
    ∀ (ℓ : ℕ), ℓ ≤ P.depth + 1 → Finset (Fin P.paddedUniv) → P.TruncSeeds ℓ →
      OracleComp P.goodSeedSpec (P.StepTruncResult ℓ)
  | 0, _, _, _ => pure ⟨TruncSeeds.empty, fun h => absurd h (Nat.not_lt_zero 0)⟩
  | ℓ + 1, hℓ1, S', ts => do
    let res ← P.stepIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) S' ts.restrict
    let hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    let need (v : Fin (P.numNodes ℓ)) : Bool :=
      res.parentRehashed v ||
        !decide (P.IsGoodNodeSeed ℓ (ts.lastRow hℓ v) (res.seeds.toFull.primSetAt S' ℓ hℓ v))
    (fun row => ⟨res.seeds.extend row, fun _ => need⟩) <$>
      OracleComp.pi fun v : Fin (P.numNodes ℓ) =>
      if need v then P.queryGoodOrArb ℓ hℓ (res.seeds.toFull.primSetAt S' ℓ hℓ v)
      else pure (ts.lastRow hℓ v)

/-- Every output in the support of `initIdealTrunc ℓ hℓ S₀` satisfies `GoodTrunc ℓ S₀`. -/
theorem mem_support_initIdealTrunc {P : TreeSchedule} :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1) {S₀ : Finset (Fin P.paddedUniv)},
      (P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0) → ∀ {ts : P.TruncSeeds ℓ},
      ts ∈ (P.initIdealTrunc ℓ hℓ S₀).support → GoodTrunc ℓ S₀ ts
  | 0, _, _, hS₀, _, _ => ⟨hS₀, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | ℓ + 1, hℓ1, S₀, hS₀, _, hts => by
    supp_cases hts [initIdealTrunc] with ⟨anc, hanc, row, hrow, rfl⟩
    have hg_anc := mem_support_initIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) hS₀ hanc
    rw [OracleComp.mem_supportWith_pi_iff] at hrow
    refine ⟨hS₀, fun j hj hjd u => ?_⟩
    rw [anc.primSetAt_extend_eq row S₀ (Nat.le_of_lt_succ hj) hjd u]
    by_cases hjℓ : j < ℓ
    · rw [anc.extend_seed_lt row hjℓ hjd u]
      exact hg_anc.2 j hjℓ hjd u
    · obtain rfl : j = ℓ := by omega
      rw [anc.extend_seed_eq hjd row u]
      exact P.isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb hjd
        (hg_anc.validPrimBounds hjd u) (hrow u)

private theorem mem_support_stepIdealTrunc_ancestors {P : TreeSchedule} :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1) (S' : Finset (Fin P.paddedUniv)) (ts : P.TruncSeeds ℓ)
      {res : P.StepTruncResult ℓ},
      res ∈ (P.stepIdealTrunc ℓ hℓ S' ts).support →
      ∀ (hpos : 0 < ℓ) (v : Fin (P.numNodes (ℓ - 1))), res.rehashed hpos v = false →
        ∀ (j : ℕ) (hj : j ≤ ℓ - 1),
          res.seeds.seed j (by omega) (by omega) (P.ancestorAt hj v) =
            ts.seed j (by omega) (by omega) (P.ancestorAt hj v)
  | 0, _, _, _, _, _, hpos, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | ℓ + 1, hℓ1, S', ts, _, hres, _, v, hv, j, hj => by
    classical
    supp_cases hres [stepIdealTrunc] with ⟨res_m, hres_m, row, hrow, rfl⟩
    rw [OracleComp.mem_supportWith_pi_iff] at hrow
    have hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    obtain ⟨hp, _⟩ := Bool.or_eq_false_iff.mp hv
    by_cases hjℓ : j < ℓ
    · cases ℓ with
      | zero => omega
      | succ m =>
        have hjm : j ≤ m := Nat.le_of_lt_succ hjℓ
        rw [res_m.seeds.extend_seed_lt row hjℓ (by omega), P.ancestorAt_succ hjm v]
        exact mem_support_stepIdealTrunc_ancestors (m + 1) (Nat.le_of_succ_le hℓ1) S'
          ts.restrict hres_m (Nat.succ_pos m) (P.parentNode m v) hp j hjm
    · obtain rfl : j = ℓ := by omega
      have hv' := hrow v
      rw [ite_eq_right (Bool.eq_false_iff.mp hv)] at hv'
      simpa only [P.ancestorAt_refl, res_m.seeds.extend_seed_eq hℓ row v, TruncSeeds.lastRow] using
        OracleComp.eq_of_mem_supportWith_pure hv'

/-- Every supported output `res` of `stepIdealTrunc ℓ hℓ S' ts` satisfies `GoodTrunc ℓ S'`, and
when `hpos : 0 < ℓ` preserves all ancestor seeds along any un-rehashed node `v`
(`res.rehashed hpos v = false`). -/
theorem mem_support_stepIdealTrunc {P : TreeSchedule} :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1) (S' : Finset (Fin P.paddedUniv)),
      (P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) → ∀ (ts : P.TruncSeeds ℓ) {res : P.StepTruncResult ℓ},
      res ∈ (P.stepIdealTrunc ℓ hℓ S' ts).support →
        GoodTrunc ℓ S' res.seeds ∧
          ∀ (hpos : 0 < ℓ) (v : Fin (P.numNodes (ℓ - 1))), res.rehashed hpos v = false →
            ∀ (j : ℕ) (hj : j ≤ ℓ - 1),
              res.seeds.seed j (by omega) (by omega) (P.ancestorAt hj v) =
                ts.seed j (by omega) (by omega) (P.ancestorAt hj v)
  | 0, _, _, hS', _, _, _ =>
    ⟨⟨hS', fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | ℓ + 1, hℓ1, S', hS', ts, _, hres => by
    refine ⟨?_, mem_support_stepIdealTrunc_ancestors (ℓ + 1) hℓ1 S' ts hres⟩
    classical
    supp_cases hres [stepIdealTrunc] with ⟨res_m, hres_m, row, hrow, rfl⟩
    have hg_m := (mem_support_stepIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) S' hS' ts.restrict hres_m).1
    rw [OracleComp.mem_supportWith_pi_iff] at hrow
    have hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    refine ⟨hS', fun j hj hjd u => ?_⟩
    rw [res_m.seeds.primSetAt_extend_eq row S' (Nat.le_of_lt_succ hj) hjd u]
    by_cases hjℓ : j < ℓ
    · exact (res_m.seeds.extend_seed_lt row hjℓ hjd u).symm ▸ hg_m.2 j hjℓ hjd u
    · obtain rfl : j = ℓ := by omega
      rw [res_m.seeds.extend_seed_eq hjd row u]
      have hv := hrow u
      split_ifs at hv with hneed
      · exact P.isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb hjd
          (hg_m.validPrimBounds hjd u) hv
      · rw [OracleComp.eq_of_mem_supportWith_pure hv]
        simpa only [Bool.not_eq_false', decide_eq_true_eq] using
          (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hneed)).2

/-! ## Section 3: Fuel-Bounded Uniform-Seed Breadth-First Subtree Samplers -/

private noncomputable def execRehashSubtreeTrunc (P : TreeSchedule) (fuel : ℕ)
    (S' : Finset (Fin P.paddedUniv)) (ℓ₀ : ℕ) (u₀ : Fin (P.numNodes ℓ₀))
    (seeds : P.SeedAssignment) :
    ∀ (ℓ : ℕ), ℓ ≤ P.depth + 1 → OracleComp P.seedDrawSpec (Option (P.TruncSeeds ℓ))
  | 0, _ => pure (some TruncSeeds.empty)
  | ℓ + 1, hℓ1 => do
    let oanc ← P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds ℓ (Nat.le_of_succ_le hℓ1)
    let hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    oanc.elim (pure none) fun anc =>
      Option.map anc.extend <$> OracleComp.piOption fun v : Fin (P.numNodes ℓ) =>
        if P.InSubtree ℓ₀ u₀ ℓ v then
          P.sampleGoodNodeSeed fuel ℓ (anc.toFull.primSetAt S' ℓ hℓ v)
        else pure (some (seeds.seed ℓ hℓ v))

/-- `noncomputable` fuel-bounded breadth-first subtree seed sampler (intermediate seed-only model
of [LiLiangYuZhou2024, Section 5.5, Algorithm 4], deviating from the paper's unbounded depth-first
resampling and key/table reconstruction): when `ℓ₀ ≤ P.depth`, resamples uniform candidate seeds
in `InSubtree ℓ₀ u₀` top-down up to `fuel` attempts per node using classical decidability of
`IsGoodNodeSeed` while preserving `seeds` verbatim outside `InSubtree ℓ₀ u₀`, returning `none`
upon fuel exhaustion; when `ℓ₀ > P.depth`, fails immediately with `pure none`. -/
noncomputable def execRehashSubtreeSeeds (P : TreeSchedule) (fuel : ℕ)
    (S' : Finset (Fin P.paddedUniv)) (ℓ₀ : ℕ) (u₀ : Fin (P.numNodes ℓ₀))
    (seeds : P.SeedAssignment) : OracleComp P.seedDrawSpec (Option P.SeedAssignment) :=
  if ℓ₀ ≤ P.depth then
    Option.map TruncSeeds.toFull <$> P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds (P.depth + 1)
      le_rfl
  else pure none

/-- `noncomputable` fuel-bounded top-down initial seed sampler (seed-only model of
[LiLiangYuZhou2024, Section 5.5, Algorithm 4] from the root): specializes `execRehashSubtreeSeeds`
to the full tree rooted at `(0, 0)`. -/
@[expose]
noncomputable def execInitSeeds (P : TreeSchedule) (fuel : ℕ) (S₀ : Finset (Fin P.paddedUniv)) :
    OracleComp P.seedDrawSpec (Option P.SeedAssignment) :=
  P.execRehashSubtreeSeeds fuel S₀ 0 ⟨0, P.numNodes_pos 0⟩ ⟨fun _ _ _ => default⟩

/-- Out-of-range subtree roots (`P.depth < ℓ₀`) fail immediately with `pure none`. -/
theorem execRehashSubtreeSeeds_of_depth_lt (P : TreeSchedule) (fuel : ℕ)
    (S' : Finset (Fin P.paddedUniv)) {ℓ₀ : ℕ} (hgt : P.depth < ℓ₀) (u₀ : Fin (P.numNodes ℓ₀))
    (seeds : P.SeedAssignment) :
    P.execRehashSubtreeSeeds fuel S' ℓ₀ u₀ seeds = pure none := by
  simp [execRehashSubtreeSeeds, Nat.not_le_of_gt hgt]

private theorem inSubtree_zero (P : TreeSchedule) (u₀ : Fin (P.numNodes 0)) (j : ℕ)
    (v : Fin (P.numNodes j)) : P.InSubtree 0 u₀ j v :=
  ⟨Nat.zero_le j, Subsingleton.elim _ _⟩

private theorem execRehashSubtreeTrunc_le (P : TreeSchedule) (fuel : ℕ)
    (S' : Finset (Fin P.paddedUniv)) {ℓ₀ : ℕ} (u₀ : Fin (P.numNodes ℓ₀))
    (seeds : P.SeedAssignment) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1), ℓ ≤ ℓ₀ →
      P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds ℓ hℓ = pure (some (P.truncOfSeeds ℓ seeds))
  | 0, _, _ => congrArg (pure ∘ some) (by ext j hj; omega)
  | ℓ + 1, hℓ1, hle => by
    have hnot (v : Fin (P.numNodes ℓ)) : ¬ P.InSubtree ℓ₀ u₀ ℓ v := fun ⟨h, _⟩ => by omega
    simp only [execRehashSubtreeTrunc,
      execRehashSubtreeTrunc_le P fuel S' u₀ seeds ℓ (Nat.le_of_succ_le hℓ1)
        (Nat.le_of_succ_le hle),
      pure_bind, Option.elim_some, hnot, ↓reduceIte, OracleComp.piOption_pure_some, map_pure]
    refine congrArg (fun t => (pure (some t) : OracleComp P.seedDrawSpec _)) ?_
    ext j hj hjd u
    by_cases hjℓ : j < ℓ
    · exact (P.truncOfSeeds ℓ seeds).extend_seed_lt (seeds.seed ℓ _) hjℓ hjd u
    · obtain rfl : ℓ = j := by omega
      exact (P.truncOfSeeds ℓ seeds).extend_seed_eq hjd (seeds.seed ℓ _) u

private theorem execRehashSubtreeTrunc_fuel_zero (P : TreeSchedule)
    (S' : Finset (Fin P.paddedUniv)) {ℓ₀ : ℕ} (u₀ : Fin (P.numNodes ℓ₀))
    (seeds : P.SeedAssignment) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1), ℓ₀ < ℓ →
      P.execRehashSubtreeTrunc 0 S' ℓ₀ u₀ seeds ℓ hℓ = pure none
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | ℓ + 1, hℓ1, hlt => by
    dsimp only [execRehashSubtreeTrunc]
    by_cases hprev : ℓ₀ < ℓ
    · rw [execRehashSubtreeTrunc_fuel_zero P S' u₀ seeds ℓ (Nat.le_of_succ_le hℓ1) hprev,
        pure_bind, Option.elim_none]
    · obtain rfl : ℓ = ℓ₀ := by omega
      rw [execRehashSubtreeTrunc_le P 0 S' u₀ seeds ℓ (Nat.le_of_succ_le hℓ1) le_rfl,
        pure_bind, Option.elim_some,
        OracleComp.piOption_eq_pure_none_of_pure u₀
          (fun v hv => ⟨some (seeds.seed ℓ (Nat.le_of_succ_le_succ hℓ1) v),
            ite_eq_right fun hsub => hv.ne (by simpa only [P.ancestorAt_refl] using hsub.2)⟩)
          (by rw [ite_eq_left (P.inSubtree_refl u₀)]; rfl),
        map_pure]
      rfl

/-- With `fuel = 0`, `execRehashSubtreeSeeds` aborts immediately with `pure none`. -/
theorem execRehashSubtreeSeeds_fuel_zero (P : TreeSchedule) (S' : Finset (Fin P.paddedUniv))
    (ℓ₀ : ℕ) (u₀ : Fin (P.numNodes ℓ₀)) (seeds : P.SeedAssignment) :
    P.execRehashSubtreeSeeds 0 S' ℓ₀ u₀ seeds = pure none := by
  dsimp only [execRehashSubtreeSeeds]
  split_ifs with hℓ₀
  · simp only [execRehashSubtreeTrunc_fuel_zero P S' u₀ seeds (P.depth + 1) le_rfl
      (Nat.lt_succ_of_le hℓ₀), map_pure, Option.map_none]
  · rfl

/-- With `fuel = 0`, `execInitSeeds` aborts immediately with `pure none`. -/
theorem execInitSeeds_fuel_zero (P : TreeSchedule) (S₀ : Finset (Fin P.paddedUniv)) :
    P.execInitSeeds 0 S₀ = pure none :=
  P.execRehashSubtreeSeeds_fuel_zero S₀ 0 ⟨0, P.numNodes_pos 0⟩ ⟨fun _ _ _ => default⟩

private theorem queriesSatisfy_sampleGoodNodeSeed {P : TreeSchedule} {p : ℕ → Prop}
    (fuel ℓ : ℕ) (s : Finset (P.PrimId ℓ)) (hℓ : p ℓ) :
    OracleComp.QueriesSatisfy p (P.sampleGoodNodeSeed fuel ℓ s) := by
  classical
  induction fuel with
  | zero => exact OracleComp.QueriesSatisfy.pure none
  | succ fuel ih =>
    rw [sampleGoodNodeSeed, OracleComp.retry_succ]
    refine (OracleComp.QueriesSatisfy.query hℓ).bind fun g => ?_
    split_ifs <;> first | exact OracleComp.QueriesSatisfy.pure (some g) | exact ih

private theorem queriesSatisfy_execRehashSubtreeTrunc (P : TreeSchedule) (fuel : ℕ)
    (S' : Finset (Fin P.paddedUniv)) (ℓ₀ : ℕ) (u₀ : Fin (P.numNodes ℓ₀))
    (seeds : P.SeedAssignment) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1),
      OracleComp.QueriesSatisfy (fun j => ℓ₀ ≤ j ∧ j < ℓ)
        (P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds ℓ hℓ)
  | 0, _ => OracleComp.QueriesSatisfy.pure _
  | ℓ + 1, hℓ1 => by
    dsimp only [execRehashSubtreeTrunc]
    refine ((P.queriesSatisfy_execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds ℓ
      (Nat.le_of_succ_le hℓ1)).mono fun _ ⟨h1, h2⟩ => ⟨h1, Nat.lt_succ_of_lt h2⟩).bind fun
      | none => OracleComp.QueriesSatisfy.pure none
      | some _ => (OracleComp.queriesSatisfy_map_iff _ _).mpr
          (OracleComp.queriesSatisfy_piOption fun v => by
            split_ifs with hsub
            · exact queriesSatisfy_sampleGoodNodeSeed fuel ℓ _ ⟨hsub.1, Nat.lt_succ_self ℓ⟩
            · exact OracleComp.QueriesSatisfy.pure _)

/-- Level-range query containment: every seed-draw query issued by `execRehashSubtreeSeeds` targets
a level `j` in `[ℓ₀, P.depth]` (zero queries at levels `< ℓ₀` or `> P.depth`). -/
theorem queriesSatisfy_execRehashSubtreeSeeds (P : TreeSchedule) (fuel : ℕ)
    (S' : Finset (Fin P.paddedUniv)) (ℓ₀ : ℕ) (u₀ : Fin (P.numNodes ℓ₀))
    (seeds : P.SeedAssignment) :
    OracleComp.QueriesSatisfy (fun j => ℓ₀ ≤ j ∧ j ≤ P.depth)
      (P.execRehashSubtreeSeeds fuel S' ℓ₀ u₀ seeds) := by
  dsimp only [execRehashSubtreeSeeds]
  split_ifs
  · exact ((OracleComp.queriesSatisfy_map_iff _ _).mpr
      (P.queriesSatisfy_execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds (P.depth + 1) le_rfl)).mono
      fun _ ⟨h1, h2⟩ => ⟨h1, Nat.le_of_lt_succ h2⟩
  · exact OracleComp.QueriesSatisfy.pure none

/-- Level-range query containment: every seed-draw query issued by `execInitSeeds` targets a valid
tree level `j ≤ P.depth`. -/
theorem queriesSatisfy_execInitSeeds (P : TreeSchedule) (fuel : ℕ)
    (S₀ : Finset (Fin P.paddedUniv)) :
    OracleComp.QueriesSatisfy (fun j => j ≤ P.depth) (P.execInitSeeds fuel S₀) :=
  (P.queriesSatisfy_execRehashSubtreeSeeds fuel S₀ 0 ⟨0, P.numNodes_pos 0⟩
    ⟨fun _ _ _ => default⟩).mono fun _ h => h.2

private theorem mem_support_execRehashSubtreeTrunc {P : TreeSchedule} {fuel : ℕ}
    {S' : Finset (Fin P.paddedUniv)} {ℓ₀ : ℕ} {u₀ : Fin (P.numNodes ℓ₀)}
    {seeds : P.SeedAssignment} :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1) {ts : P.TruncSeeds ℓ},
      some ts ∈ (P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds ℓ hℓ).support →
        (∀ (j : ℕ) (hj : j < ℓ) (hjd : j ≤ P.depth) (w : Fin (P.numNodes j)),
          P.InSubtree ℓ₀ u₀ j w →
            P.IsGoodNodeSeed j (ts.seed j hj hjd w) (ts.toFull.primSetAt S' j hjd w)) ∧
        (∀ (j : ℕ) (hj : j < ℓ) (hjd : j ≤ P.depth) (w : Fin (P.numNodes j)),
          ¬ P.InSubtree ℓ₀ u₀ j w → ts.seed j hj hjd w = seeds.seed j hjd w)
  | 0, _, _, _ =>
    ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | ℓ + 1, hℓ1, _, hts => by
    classical
    supp_cases hts [execRehashSubtreeTrunc] with ⟨_ | anc, hoanc, hts1⟩
    · supp_cases hts1 [Option.elim]
    · supp_cases hts1 [Option.elim] with ⟨_ | row, horow, hmap⟩
      · simp at hmap
      · obtain rfl : anc.extend row = _ := Option.some.inj hmap
        obtain ⟨hsub_anc, hoff_anc⟩ :=
          mem_support_execRehashSubtreeTrunc ℓ (Nat.le_of_succ_le hℓ1) hoanc
        have hrow := (OracleComp.mem_supportWith_piOption_iff _).mp horow
        refine ⟨fun j hj hjd u hsub => ?_, fun j hj hjd u hnot => ?_⟩
        · rw [anc.primSetAt_extend_eq row S' (Nat.le_of_lt_succ hj) hjd u]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjℓ | rfl
          · exact (anc.extend_seed_lt row hjℓ hjd u).symm ▸ hsub_anc j hjℓ hjd u hsub
          · exact anc.extend_seed_eq hjd row u ▸ (OracleComp.mem_supportWith_retry
              (good := fun g => P.IsGoodNodeSeed j g _)
              (by simpa only [ite_eq_left hsub, sampleGoodNodeSeed] using hrow u)).1
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjℓ | rfl
          · exact (anc.extend_seed_lt row hjℓ hjd u).trans (hoff_anc j hjℓ hjd u hnot)
          · exact (anc.extend_seed_eq hjd row u).trans (Option.some.inj
              (OracleComp.eq_of_mem_supportWith_pure (ite_eq_right hnot ▸ hrow u)))

/-- Support goodness and verbatim off-subtree seed preservation for `execRehashSubtreeSeeds`. -/
theorem mem_support_execRehashSubtreeSeeds {P : TreeSchedule} {fuel : ℕ}
    {S' : Finset (Fin P.paddedUniv)} (hS' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    {ℓ₀ : ℕ} {u₀ : Fin (P.numNodes ℓ₀)} {seeds : P.SeedAssignment}
    (hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j w →
        P.IsGoodNodeSeed j (seeds.seed j hj w) (seeds.primSetAt S' j hj w))
    {seeds' : P.SeedAssignment}
    (hs' : some seeds' ∈ (P.execRehashSubtreeSeeds fuel S' ℓ₀ u₀ seeds).support) :
    seeds'.AllGoodSeeds S' ∧
      ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
        ¬ P.InSubtree ℓ₀ u₀ j w → seeds'.seed j hj w = seeds.seed j hj w := by
  dsimp only [execRehashSubtreeSeeds] at hs'
  split_ifs at hs'
  · supp_cases hs' with ⟨_ | ts, hots, hmap⟩
    · simp at hmap
    · obtain rfl : ts.toFull = seeds' := Option.some.inj hmap
      obtain ⟨hsub, hloc⟩ := mem_support_execRehashSubtreeTrunc (P.depth + 1) le_rfl hots
      have hloc' (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j))
          (hnot : ¬ P.InSubtree ℓ₀ u₀ j w) : ts.toFull.seed j hj w = seeds.seed j hj w :=
        (ts.toFull_seed (Nat.lt_succ_of_le hj) hj w).trans (hloc j (Nat.lt_succ_of_le hj) hj w hnot)
      refine ⟨⟨hS', fun j hj w => ?_⟩, hloc'⟩
      by_cases hs : P.InSubtree ℓ₀ u₀ j w
      · exact (ts.toFull_seed (Nat.lt_succ_of_le hj) hj w).symm ▸
          hsub j (Nat.lt_succ_of_le hj) hj w hs
      · rw [hloc' j hj w hs, SeedAssignment.primSetAt_congr_ancestors S' hj w fun i hi =>
          hloc' i (hi.le.trans hj) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi.le hs)]
        exact hoff j hj w hs
  · simp at hs'

/-- Every `some seeds` in the support of `execInitSeeds fuel S₀` satisfies `AllGoodSeeds S₀`. -/
theorem mem_support_execInitSeeds {P : TreeSchedule} {fuel : ℕ}
    {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0)
    {seeds : P.SeedAssignment}
    (hs : some seeds ∈ (P.execInitSeeds fuel S₀).support) :
    seeds.AllGoodSeeds S₀ :=
  (mem_support_execRehashSubtreeSeeds hS₀
    (fun j _ w hnot => False.elim (hnot (P.inSubtree_zero ⟨0, P.numNodes_pos 0⟩ j w))) hs).1

private theorem evalWith_execRehashSubtreeTrunc_none_le {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (fuel : ℕ) {S' : Finset (Fin P.paddedUniv)}
    (hS' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} {seeds : P.SeedAssignment}
    (hanc₀ : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (seeds.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))
        (seeds.primSetAt S' j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1),
      OracleComp.evalWith P.seedDrawLaw
          (P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds ℓ hℓ) none ≤
        (P.sumNumNodes ℓ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel
  | 0, _ => by simp [execRehashSubtreeTrunc, sumNumNodes]
  | ℓ + 1, hℓ1 => by
    dsimp only [execRehashSubtreeTrunc]
    have hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    rw [show (P.sumNumNodes (ℓ + 1) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel =
        (P.sumNumNodes ℓ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel +
          (P.numNodes ℓ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel by
      simp [sumNumNodes, Finset.sum_range_succ, add_mul]]
    refine (OracleComp.evalWith_bind_elim_none_le P.seedDrawLaw _ _
      fun anc hanc => ?_).trans (add_le_add
        (evalWith_execRehashSubtreeTrunc_none_le hcr fuel hS' hℓ₀ hanc₀ ℓ
          (Nat.le_of_succ_le hℓ1)) le_rfl)
    obtain ⟨hsub_anc, hoff_anc⟩ := mem_support_execRehashSubtreeTrunc ℓ (Nat.le_of_succ_le hℓ1)
      (OracleComp.mem_support_of_mem_support_evalWith hanc)
    rw [OracleComp.evalWith_map_option_none]
    refine (OracleComp.evalWith_piOption_none_le P.seedDrawLaw _).trans
      ((Finset.sum_le_sum (g := fun _ => (2⁻¹ : ℝ≥0∞) ^ fuel) fun v _ => ?_).trans_eq (by simp))
    split_ifs with hv
    · exact P.evalWith_sampleGoodNodeSeed_none_le hcr fuel hℓ
        (anc.toFull.card_primSetAt_bounds_of_ancestorsGood hS' hℓ v
          (SeedAssignment.ancestorsGood_of_subtree_and_base hℓ hv
            (fun j hj w => (anc.toFull_seed (hj.trans_le hv.1) _ w).trans
              (hoff_anc j (hj.trans_le hv.1) _ w fun ⟨hge, _⟩ => by omega))
            (fun j hj w hsub => (anc.toFull_seed hj _ w).symm ▸ hsub_anc j hj _ w hsub)
            hanc₀))
    · simp

/-- Geometric failure decay for `execRehashSubtreeSeeds`: under `P.ConcentrationReady`, root
occupancy bounds on `S'`, and strict-ancestor goodness `< ℓ₀` along `u₀`'s ancestor path,
`execRehashSubtreeSeeds` returns `none` with probability at most
`sumNumNodes (depth + 1) * 2⁻¹ ^ fuel`. -/
theorem evalWith_execRehashSubtreeSeeds_none_le {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (fuel : ℕ) {S' : Finset (Fin P.paddedUniv)} (hS' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)} {seeds : P.SeedAssignment}
    (hanc₀ : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (seeds.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))
        (seeds.primSetAt S' j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))) :
    OracleComp.evalWith P.seedDrawLaw
        (P.execRehashSubtreeSeeds fuel S' ℓ₀ u₀ seeds) none ≤
      (P.sumNumNodes (P.depth + 1) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel := by
  dsimp only [execRehashSubtreeSeeds]
  rw [ite_eq_left hℓ₀, OracleComp.evalWith_map_option_none]
  exact evalWith_execRehashSubtreeTrunc_none_le hcr fuel hS' hℓ₀ hanc₀ (P.depth + 1) le_rfl

/-- Geometric failure decay for `execInitSeeds`: under `P.ConcentrationReady` and root occupancy
bounds on `S₀`, `execInitSeeds fuel S₀` returns `none` with probability at most
`sumNumNodes (depth + 1) * 2⁻¹ ^ fuel`. -/
theorem evalWith_execInitSeeds_none_le {P : TreeSchedule} (hcr : P.ConcentrationReady) (fuel : ℕ)
    {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0) :
    OracleComp.evalWith P.seedDrawLaw (P.execInitSeeds fuel S₀) none ≤
      (P.sumNumNodes (P.depth + 1) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel :=
  evalWith_execRehashSubtreeSeeds_none_le hcr fuel hS₀ (Nat.zero_le _) fun _ hj =>
    False.elim (Nat.not_lt_zero _ hj)

private theorem domPartial_sampleGoodNodeSeed {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (fuel : ℕ) (w : ℕ → ℝ≥0∞) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) {s : Finset (P.PrimId ℓ)}
    (hb : P.validPrimBounds ℓ s) :
    OracleComp.DomPartial P.seedDrawLaw w (P.goodSeedLaw hcr) (fun q => w q.lvl) 2
      (P.sampleGoodNodeSeed fuel ℓ s) (P.queryGoodOrArb ℓ hℓ s) where
  eval_some_le a := P.evalWith_sampleGoodNodeSeed_some_le hcr fuel hℓ hb a
  cost_le := by
    classical
    rw [show OracleComp.expectedCost (P.goodSeedLaw hcr) (fun q => w q.lvl)
        (P.queryGoodOrArb ℓ hℓ s) = w ℓ by
        simp [queryGoodOrArb, dite_eq_left hb],
      show OracleComp.expectedCost P.seedDrawLaw w (P.sampleGoodNodeSeed fuel ℓ s) =
        w ℓ * OracleComp.expectedCost P.seedDrawLaw (fun _ => 1)
          (P.sampleGoodNodeSeed fuel ℓ s) by
        simp [sampleGoodNodeSeed, OracleComp.expectedCost_retry],
      mul_comm 2]
    exact mul_le_mul_right (P.expectedCost_sampleGoodNodeSeed_le hcr fuel hℓ hb) (w ℓ)

private theorem domPartial_execInitTrunc {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (fuel : ℕ) (w : ℕ → ℝ≥0∞) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1) {S₀ : Finset (Fin P.paddedUniv)},
      (P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0) →
      OracleComp.DomPartial P.seedDrawLaw w (P.goodSeedLaw hcr) (fun q => w q.lvl) 2
        (P.execRehashSubtreeTrunc fuel S₀ 0 ⟨0, P.numNodes_pos 0⟩ ⟨fun _ _ _ => default⟩ ℓ hℓ)
        (P.initIdealTrunc ℓ hℓ S₀)
  | 0, _, _, _ => OracleComp.DomPartial.pure _ _ _ _ 2 _
  | ℓ + 1, hℓ1, S₀, hS₀ => by
    dsimp only [execRehashSubtreeTrunc, initIdealTrunc]
    have hprev := domPartial_execInitTrunc hcr fuel w ℓ (Nat.le_of_succ_le hℓ1) hS₀
    refine hprev.bind_elim fun anc hanc => ?_
    have hg_anc := mem_support_initIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) hS₀
      (OracleComp.mem_support_of_mem_support_evalWith (hprev.mem_support_evalWith_of_some hanc))
    have hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    simp only [P.inSubtree_zero ⟨0, P.numNodes_pos 0⟩, ↓reduceIte]
    exact (OracleComp.domPartial_piOption fun v =>
      domPartial_sampleGoodNodeSeed hcr fuel w hℓ (hg_anc.validPrimBounds hℓ v)).map
      anc.extend

/-- Pointwise `some`-probability and factor-`2` level-weighted expected-cost domination of
`execInitSeeds fuel S₀` by `TruncSeeds.toFull <$> initIdealTrunc (depth + 1) le_rfl S₀` for every
level weight `w : ℕ → ℝ≥0∞` (intermediate step toward
[LiLiangYuZhou2024, Section 5.5, Algorithm 4], tracked by `#5349`). -/
theorem domPartial_execInitSeeds {P : TreeSchedule} (hcr : P.ConcentrationReady) (fuel : ℕ)
    (w : ℕ → ℝ≥0∞) {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0) :
    OracleComp.DomPartial P.seedDrawLaw w (P.goodSeedLaw hcr) (fun q => w q.lvl) 2
      (P.execInitSeeds fuel S₀)
      (TruncSeeds.toFull <$> P.initIdealTrunc (P.depth + 1) le_rfl S₀) := by
  dsimp only [execInitSeeds, execRehashSubtreeSeeds]
  rw [ite_eq_left (Nat.zero_le _)]
  exact (domPartial_execInitTrunc hcr fuel w (P.depth + 1) le_rfl hS₀).map TruncSeeds.toFull

section StepCoupling

variable {P : TreeSchedule} {S' : Finset (Fin P.paddedUniv)} {ℓ₀ : ℕ} {u₀ : Fin (P.numNodes ℓ₀)}
  {seeds : P.SeedAssignment} (hℓ₀ : ℓ₀ ≤ P.depth)
  (hbad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds.seed ℓ₀ hℓ₀ u₀) (seeds.primSetAt S' ℓ₀ hℓ₀ u₀))
  (hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j v →
      P.IsGoodNodeSeed j (seeds.seed j hj v) (seeds.primSetAt S' j hj v))

include hℓ₀ hbad hoff

/-- Whenever `(ℓ₀, u₀)` fails on `S'` and every node outside `InSubtree ℓ₀ u₀` remains good on
`S'`, the level-`ℓ` resampling indicator in `stepIdealTrunc` agrees with `InSubtree ℓ₀ u₀ ℓ`. -/
theorem stepIdealTrunc_need_eq {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (t_cur : P.TruncSeeds (ℓ + 1))
    (ht_eq : ∀ j (hj : j < ℓ + 1) hjd w, t_cur.seed j hj hjd w = seeds.seed j hjd w)
    {res : P.StepTruncResult ℓ}
    (hres : res ∈ (P.stepIdealTrunc ℓ (Nat.le_succ_of_le hℓ) S' t_cur.restrict).support)
    (hmask : ∀ (hpos : 0 < ℓ) w, res.rehashed hpos w = decide (P.InSubtree ℓ₀ u₀ (ℓ - 1) w))
    (v : Fin (P.numNodes ℓ)) :
    (res.parentRehashed v ||
      open scoped Classical in
      !decide (P.IsGoodNodeSeed ℓ (t_cur.lastRow hℓ v)
        (res.seeds.toFull.primSetAt S' ℓ hℓ v))) =
      decide (P.InSubtree ℓ₀ u₀ ℓ v) := by
  classical
  have hfix := mem_support_stepIdealTrunc_ancestors ℓ (Nat.le_succ_of_le hℓ) S' t_cur.restrict hres
  have hprim_off : res.parentRehashed v = false →
      res.seeds.toFull.primSetAt S' ℓ hℓ v = seeds.primSetAt S' ℓ hℓ v := fun hpr => by
    refine SeedAssignment.primSetAt_congr_ancestors S' hℓ v fun j hj => ?_
    cases ℓ with
    | zero => omega
    | succ m =>
      have hjm : j ≤ m := Nat.le_of_lt_succ hj
      rw [res.seeds.toFull_seed hj, P.ancestorAt_succ hjm v,
        hfix (Nat.succ_pos m) (P.parentNode m v) hpr j hjm]
      exact ht_eq j (Nat.lt_succ_of_lt hj) _ _
  have hpr_eq : res.parentRehashed v = decide (ℓ₀ < ℓ ∧ P.InSubtree ℓ₀ u₀ ℓ v) := by
    cases ℓ with
    | zero => simp [StepTruncResult.parentRehashed]
    | succ m =>
      rw [StepTruncResult.parentRehashed, hmask (Nat.succ_pos m)]
      exact decide_eq_decide.mpr
        ⟨fun ⟨h0m, hanc⟩ => ⟨by omega, h0m.trans (Nat.le_succ m),
            (P.ancestorAt_succ h0m v).trans hanc⟩,
          fun ⟨h0lt, hsub⟩ => ⟨Nat.le_of_lt_succ h0lt,
            (P.ancestorAt_succ (Nat.le_of_lt_succ h0lt) v).symm.trans hsub.2⟩⟩
  rw [hpr_eq]
  by_cases hpr : ℓ₀ < ℓ ∧ P.InSubtree ℓ₀ u₀ ℓ v
  · simp [hpr]
  · rw [decide_eq_false hpr, Bool.false_or, hprim_off (hpr_eq.trans (decide_eq_false hpr)),
      show t_cur.lastRow hℓ v = seeds.seed ℓ hℓ v from ht_eq ℓ (Nat.lt_succ_self ℓ) hℓ v]
    by_cases hsub : P.InSubtree ℓ₀ u₀ ℓ v
    · obtain rfl : ℓ = ℓ₀ := le_antisymm (Nat.le_of_not_lt fun hlt => hpr ⟨hlt, hsub⟩) hsub.1
      simp [show v = u₀ by simpa only [P.ancestorAt_refl] using hsub.2, hbad, P.inSubtree_refl]
    · simp [hsub, hoff ℓ hℓ v hsub]

/-- Whenever `(ℓ₀, u₀)` fails on `S'` and every node outside `InSubtree ℓ₀ u₀` remains good on
`S'`, every supported output `res` of `stepIdealTrunc L hL S' t_cur` (for any prefix matching
`seeds`) marks exactly `InSubtree ℓ₀ u₀ (L - 1)` in its level-`(L - 1)` resampling mask. -/
theorem stepIdealTrunc_rehashed_eq :
    ∀ (L : ℕ) (hL : L ≤ P.depth + 1) (t_cur : P.TruncSeeds L),
      (∀ j (hj : j < L) hjd w, t_cur.seed j hj hjd w = seeds.seed j hjd w) →
      ∀ {res : P.StepTruncResult L},
        res ∈ (P.stepIdealTrunc L hL S' t_cur).support →
        ∀ (hpos : 0 < L) (w : Fin (P.numNodes (L - 1))),
          res.rehashed hpos w = decide (P.InSubtree ℓ₀ u₀ (L - 1) w)
  | 0, _, _, _, _, _, hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | ℓ + 1, hℓ1, t_cur, ht_eq, _, hres, _, v => by
    supp_cases hres [stepIdealTrunc] with ⟨res_m, hres_m, _, _, rfl⟩
    exact stepIdealTrunc_need_eq hℓ₀ hbad hoff (Nat.le_of_succ_le_succ hℓ1) t_cur ht_eq hres_m
      (stepIdealTrunc_rehashed_eq ℓ (Nat.le_of_succ_le hℓ1) t_cur.restrict
        (fun j hj => ht_eq j (Nat.lt_succ_of_lt hj)) hres_m) v

private theorem domPartial_execRehashSubtreeTrunc_stepIdealTrunc
    (hS' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) (hcr : P.ConcentrationReady)
    (fuel : ℕ) (w : ℕ → ℝ≥0∞) :
    ∀ (L : ℕ) (hL : L ≤ P.depth + 1) (t_cur : P.TruncSeeds L),
      (∀ j (hj : j < L) hjd v, t_cur.seed j hj hjd v = seeds.seed j hjd v) →
      OracleComp.DomPartial P.seedDrawLaw w (P.goodSeedLaw hcr) (fun q => w q.lvl) 2
        (Option.map (fun ts => StepTruncResult.mk ts fun _ v =>
          decide (P.InSubtree ℓ₀ u₀ (L - 1) v)) <$>
          P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds L hL)
        (P.stepIdealTrunc L hL S' t_cur)
  | 0, _, _, _ => by
    simp only [execRehashSubtreeTrunc, stepIdealTrunc, map_pure, Option.map_some]
    rw [show (⟨TruncSeeds.empty, fun _ v => decide (P.InSubtree ℓ₀ u₀ (0 - 1) v)⟩ :
        P.StepTruncResult 0) = ⟨TruncSeeds.empty, fun h => absurd h (Nat.not_lt_zero 0)⟩ from
        StepTruncResult.ext rfl (funext fun h => absurd h (Nat.not_lt_zero 0))]
    exact OracleComp.DomPartial.pure _ _ _ _ 2 _
  | ℓ + 1, hℓ1, t_cur, ht_eq => by
    dsimp only [execRehashSubtreeTrunc, stepIdealTrunc]
    have hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    have ht_res : ∀ j (hj : j < ℓ) hjd v, t_cur.restrict.seed j hj hjd v = seeds.seed j hjd v :=
      fun j hj => ht_eq j (Nat.lt_succ_of_lt hj)
    let wrap (k : ℕ) (ts : P.TruncSeeds k) : P.StepTruncResult k :=
      ⟨ts, fun _ v => decide (P.InSubtree ℓ₀ u₀ (k - 1) v)⟩
    let rowP (anc : P.TruncSeeds ℓ) := OracleComp.piOption fun v : Fin (P.numNodes ℓ) =>
      if P.InSubtree ℓ₀ u₀ ℓ v then P.sampleGoodNodeSeed fuel ℓ (anc.toFull.primSetAt S' ℓ hℓ v)
      else pure (some (seeds.seed ℓ hℓ v))
    have hlhs : (Option.map (wrap (ℓ + 1)) <$>
        (P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds ℓ (Nat.le_of_succ_le hℓ1) >>= fun oanc =>
          oanc.elim (pure none) fun anc => Option.map anc.extend <$> rowP anc)) =
        ((Option.map (wrap ℓ) <$>
          P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds ℓ (Nat.le_of_succ_le hℓ1)) >>= fun ores =>
          ores.elim (pure none) fun res =>
            Option.map (fun row => wrap (ℓ + 1) (res.seeds.extend row)) <$> rowP res.seeds) := by
      simp only [← bind_pure_comp, bind_assoc]
      exact congrArg _ (funext fun
        | none => by simp [Option.elim]
        | some anc => by
          simp only [Option.elim, pure_bind, bind_assoc]
          exact congrArg (rowP anc >>= ·) (funext fun | none => rfl | some _ => rfl))
    rw [show _ = _ from hlhs]
    have hprev := domPartial_execRehashSubtreeTrunc_stepIdealTrunc hS' hcr fuel w ℓ
      (Nat.le_of_succ_le hℓ1) t_cur.restrict ht_res
    refine hprev.bind_elim fun res hres => ?_
    have hres' :=
      OracleComp.mem_support_of_mem_support_evalWith (hprev.mem_support_evalWith_of_some hres)
    have hg_res :=
      (mem_support_stepIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) S' hS' t_cur.restrict hres').1
    simp only [stepIdealTrunc_need_eq hℓ₀ hbad hoff hℓ t_cur ht_eq hres'
      (stepIdealTrunc_rehashed_eq hℓ₀ hbad hoff ℓ (Nat.le_of_succ_le hℓ1)
        t_cur.restrict ht_res hres'), wrap]
    refine (OracleComp.domPartial_piOption fun v => ?_).map _
    rw [show t_cur.lastRow hℓ v = seeds.seed ℓ hℓ v from ht_eq ℓ (Nat.lt_succ_self ℓ) hℓ v]
    by_cases hsub : P.InSubtree ℓ₀ u₀ ℓ v
    · simpa only [hsub, decide_true, ↓reduceIte] using
        domPartial_sampleGoodNodeSeed hcr fuel w hℓ (hg_res.validPrimBounds hℓ v)
    · simpa only [hsub, decide_false, Bool.false_eq_true, ↓reduceIte] using
        OracleComp.DomPartial.pure P.seedDrawLaw w (P.goodSeedLaw hcr) (fun q => w q.lvl) 2 _

end StepCoupling

/-- Pointwise `some`-probability and factor-`2` level-weighted expected-cost domination of
`execRehashSubtreeSeeds` by `(fun res => res.seeds.toFull) <$> stepIdealTrunc` when `(ℓ₀, u₀)`
fails on `S'` and every node outside `InSubtree ℓ₀ u₀` remains good on `S'` (intermediate step
toward [LiLiangYuZhou2024, Section 5.5, Algorithm 4], tracked by `#5349`). -/
theorem domPartial_execRehashSubtreeSeeds_stepIdealTrunc {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (fuel : ℕ) (w : ℕ → ℝ≥0∞)
    {S' : Finset (Fin P.paddedUniv)} (hS' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)} {seeds : P.SeedAssignment}
    (hbad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds.seed ℓ₀ hℓ₀ u₀) (seeds.primSetAt S' ℓ₀ hℓ₀ u₀))
    (hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v →
        P.IsGoodNodeSeed j (seeds.seed j hj v) (seeds.primSetAt S' j hj v)) :
    OracleComp.DomPartial P.seedDrawLaw w (P.goodSeedLaw hcr) (fun q => w q.lvl) 2
      (P.execRehashSubtreeSeeds fuel S' ℓ₀ u₀ seeds)
      ((fun res => res.seeds.toFull) <$>
        P.stepIdealTrunc (P.depth + 1) le_rfl S' (P.truncOfSeeds (P.depth + 1) seeds)) := by
  have h := (domPartial_execRehashSubtreeTrunc_stepIdealTrunc hℓ₀ hbad hoff hS' hcr fuel w
    (P.depth + 1) le_rfl (P.truncOfSeeds (P.depth + 1) seeds) fun _ _ _ _ => rfl).map
    fun res => res.seeds.toFull
  rw [Functor.map_map] at h
  have heq : (Option.map (fun res : P.StepTruncResult (P.depth + 1) => res.seeds.toFull) ∘
      Option.map (fun ts => StepTruncResult.mk ts fun _ v =>
        decide (P.InSubtree ℓ₀ u₀ (P.depth + 1 - 1) v)))
      <$> P.execRehashSubtreeTrunc fuel S' ℓ₀ u₀ seeds (P.depth + 1) le_rfl =
      P.execRehashSubtreeSeeds fuel S' ℓ₀ u₀ seeds := by
    dsimp only [execRehashSubtreeSeeds]
    rw [ite_eq_left hℓ₀]
    exact congrArg (· <$> _) (funext fun o => by cases o <;> rfl)
  exact heq ▸ h

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
