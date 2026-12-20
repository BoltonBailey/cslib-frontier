/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Pre-resolving a finite list of lazy random-oracle queries

`RandomOracle.answerList` sequentially resolves every fresh query in a finite list `qs : List Query`
against a lazy `Cache Response`, preserving any already-populated entries. Two lazy
`RandomOracle.answer` queries always commute (`answer_comm`), and lifting that commutation over
`qs` lets a trailing `RandomOracle.answer` query move before `answerList`
(`answerList_bind_answer`) so game hops can pre-populate future trapdoor queries before a protocol
step executes.

## Main definitions

* `Cslib.RandomOracle.answerList`: sequentially populate every query in `qs` against `cache`
  (unfolding at the head `q :: qs` via `Cslib.RandomOracle.answerList_cons`).
* `Cslib.RandomOracle.updateList`: batch-update a lazy cache along paired query and value lists
  with last-write-wins semantics on repeated keys (unfolding via
  `Cslib.RandomOracle.updateList_nil_left`, `Cslib.RandomOracle.updateList_nil_right`, and
  `Cslib.RandomOracle.updateList_cons`).

## Main results

* `Cslib.RandomOracle.answer_comm`: two `RandomOracle.answer` calls commute on joint outcome and
  cache.
* `Cslib.RandomOracle.answerList_bind_answer`: commute a trailing `RandomOracle.answer` step before
  `answerList`.
* `Cslib.RandomOracle.answer_update_of_ne`: updating an unrelated cache key commutes with
  `RandomOracle.answer`.
* `Cslib.RandomOracle.answerList_cons_of_some`, `Cslib.RandomOracle.answerList_cons_of_mem`,
  `Cslib.RandomOracle.answerList_append`, `Cslib.RandomOracle.answerList_perm`,
  `Cslib.RandomOracle.answerList_eq_of_all_some`, `Cslib.RandomOracle.mem_support_answerList`,
  `Cslib.RandomOracle.mem_support_answerList_dom_sub`,
  `Cslib.RandomOracle.answerList_bind_map_getD_comm`,
  `Cslib.RandomOracle.runWith_answer_mapM_query`,
  `Cslib.RandomOracle.answerList_fresh`,
  `Cslib.RandomOracle.answerList_congr_fresh`,
  `Cslib.RandomOracle.answerList_fresh_fin_inj`,
  `Cslib.RandomOracle.answerList_fresh_nodup_map`,
  `Cslib.RandomOracle.ofList_eq_of_mem_iff`: cache-hit elimination, idempotence, concatenation,
  permutation invariance, support coverage/domain growth, readout commutation, batch
  `List.mapM ProbOracleComp.query` evaluation, i.i.d. fresh-list sampling via
  `OracleComp.replicate` or injective `PMF.uniformOfFintype` lookup overlays, and key-consistent
  `ofList` rearrangement.
* `Cslib.RandomOracle.updateList_of_notMem`, `Cslib.RandomOracle.updateList_update_of_mem`,
  `Cslib.RandomOracle.updateList_map_getD`: frame, overwrite, and lookup laws for `updateList`.
-/

public section

namespace Cslib.RandomOracle

open Probability

universe u

variable {Query : Type u} {Response : Query → Type u}

/-- Sequentially answer every fresh query in `qs` from `distribution` against `cache`, leaving
already-cached queries unchanged. -/
@[expose] noncomputable def answerList [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) :
    List Query → Cache Response → PMF (Cache Response)
  | [], cache => PMF.pure cache
  | q :: qs, cache =>
    match cache q with
    | some _ => answerList distribution qs cache
    | none => (distribution q).bind fun v =>
        answerList distribution qs (Function.update cache q (some v))

/-- Unfold `answerList` at the head `q :: qs` via a single `RandomOracle.answer` step. -/
theorem answerList_cons [DecidableEq Query] (distribution : (q : Query) → PMF (Response q))
    (q : Query) (qs : List Query) (cache : Cache Response) :
    answerList distribution (q :: qs) cache =
      (answer distribution q cache).bind fun (_, cache') => answerList distribution qs cache' := by
  cases hq : cache q with
  | some _ => simp [answerList, answer, hq]
  | none => simp only [answerList, answer, hq, PMF.bind_map, Function.comp_def]

/-- Two lazy `RandomOracle.answer` queries on `cache` commute, producing the same joint
distribution over both answers and the updated cache. -/
theorem answer_comm [DecidableEq Query] (distribution : (q : Query) → PMF (Response q))
    (q₁ q₂ : Query) (cache : Cache Response) :
    ((answer distribution q₁ cache).bind fun (v₁, cache₁) =>
        (answer distribution q₂ cache₁).map fun (v₂, cache₂) => ((v₁, v₂), cache₂)) =
      (answer distribution q₂ cache).bind fun (v₂, cache₁) =>
        (answer distribution q₁ cache₁).map fun (v₁, cache₂) => ((v₁, v₂), cache₂) := by
  by_cases h12 : q₁ = q₂
  · subst h12
    cases h : cache q₁ <;> simp only [answer, h, pmf_norm, Function.update_self]
  · cases h1 : cache q₁ <;> cases h2 : cache q₂ <;>
      simp only [answer, h1, h2, Function.update_of_ne h12, Function.update_of_ne (Ne.symm h12),
        pmf_norm, PMF.map]
    pmf_swap with v₂ v₁
    rw [Function.update_comm h12]

/-- Commuting a trailing `RandomOracle.answer` query before `answerList`. -/
theorem answerList_bind_answer [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    (qs : List Query) (q : Query) (cache : Cache Response) :
    (answerList distribution qs cache).bind (fun cache₁ => answer distribution q cache₁) =
      (answer distribution q cache).bind fun (v, cache₁) =>
        (answerList distribution qs cache₁).map fun cache₂ => (v, cache₂) := by
  induction qs generalizing cache with
  | nil =>
    simp only [answerList, pmf_norm]
    exact (PMF.bind_pure _).symm
  | cons q' qs' ih =>
    simp only [answerList_cons, PMF.bind_bind, ih]
    simpa only [pmf_norm] using congrArg
      (PMF.bind · fun ((_, v), c) => (answerList distribution qs' c).map (v, ·))
      (answer_comm distribution q' q cache)

/-- Skip a head query in `answerList` when `cache` already assigns it a value. -/
theorem answerList_cons_of_some [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    {q : Query} {v : Response q} (qs : List Query) {cache : Cache Response}
    (hq : cache q = some v) :
    answerList distribution (q :: qs) cache = answerList distribution qs cache := by
  rw [answerList_cons, answer_of_some _ cache q v hq, PMF.pure_bind]

private theorem mem_support_answer_step [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) (q : Query)
    {cache cache₁ : Cache Response} {v : Response q}
    (hm : (v, cache₁) ∈ (answer distribution q cache).support) :
    cache₁ q = some v ∧
      (∀ q' v', cache q' = some v' → cache₁ q' = some v') ∧
      (∀ q', cache₁ q' ≠ none → cache q' ≠ none ∨ q' = q) := by
  cases hq : cache q <;> simp only [answer, hq, PMF.mem_support_pure_iff,
    PMF.mem_support_map_iff, Prod.mk.injEq] at hm
  · obtain ⟨w, -, rfl, rfl⟩ := hm
    exact ⟨Function.update_self ..,
      fun q' v' hq' => by rcases eq_or_ne q' q with rfl | hne <;> simp_all,
      fun q' hq' => (eq_or_ne q' q).symm.imp
        (fun hne => by rwa [Function.update_of_ne hne] at hq') id⟩
  · rcases hm with ⟨rfl, rfl⟩
    exact ⟨hq, fun _ _ h => h, fun _ h => Or.inl h⟩

/-- `answerList` is invariant under permutations of its query list. -/
theorem answerList_perm [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    {qs₁ qs₂ : List Query} (h : qs₁.Perm qs₂) (cache : Cache Response) :
    answerList distribution qs₁ cache = answerList distribution qs₂ cache := by
  induction h generalizing cache with
  | nil => rfl
  | cons q _ ih => simp only [answerList_cons, ih]
  | swap q₁ q₂ qs =>
    simp only [answerList_cons]
    simpa [pmf_norm] using congrArg
      (PMF.bind · fun ((_, _), c₂) => answerList distribution qs c₂)
      (answer_comm distribution q₂ q₁ cache)
  | trans _ _ ih₁ ih₂ => exact (ih₁ cache).trans (ih₂ cache)

/-- A repeated query already present in `qs` leaves `answerList` unchanged. -/
theorem answerList_cons_of_mem [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    {q : Query} {qs : List Query} (hq : q ∈ qs) (cache : Cache Response) :
    answerList distribution (q :: qs) cache = answerList distribution qs cache := by
  have hp := List.perm_cons_erase hq
  rw [answerList_perm distribution (hp.cons q), answerList_perm distribution hp,
    answerList_cons, answerList_cons]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ hm =>
    answerList_cons_of_some distribution _ (mem_support_answer_step distribution q hm).1

/-- Any cache in the support of `answerList distribution qs cache` preserves all entries already in
`cache` and assigns `some` to every query in `qs`. -/
theorem mem_support_answerList [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    (qs : List Query) (cache : Cache Response) {cache' : Cache Response}
    (hm : cache' ∈ (answerList distribution qs cache).support) :
    (∀ q v, cache q = some v → cache' q = some v) ∧ (∀ q ∈ qs, (cache' q).isSome = true) := by
  induction qs generalizing cache with
  | nil => exact ⟨fun _ _ h => (PMF.mem_support_pure_iff ..).mp hm ▸ h, fun _ hq => nomatch hq⟩
  | cons y ys ih =>
    supp_cases hm [answerList_cons] with ⟨⟨v, cache₁⟩, hy, hys⟩
    obtain ⟨hy_v, hkeep₁, -⟩ := mem_support_answer_step distribution y hy
    obtain ⟨hkeep₂, hdom⟩ := ih cache₁ hys
    exact ⟨fun q v' hq => hkeep₂ q v' (hkeep₁ q v' hq), fun q hq =>
      (List.mem_cons.mp hq).elim
        (fun h => Option.isSome_iff_exists.mpr (h.symm ▸ ⟨v, hkeep₂ y v hy_v⟩)) (hdom q)⟩

/-- Updating an unrelated cache entry commutes with `RandomOracle.answer`. -/
theorem answer_update_of_ne [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) {q target : Query} (hne : q ≠ target)
    (w : Response target) (cache : Cache Response) :
    answer distribution q (Function.update cache target (some w)) =
      (answer distribution q cache).map fun (v, c') =>
        (v, Function.update c' target (some w)) := by
  cases hlk : cache q with
  | some v => simp [answer, Function.update_of_ne hne, hlk]
  | none =>
    simp only [answer, Function.update_of_ne hne, hlk, PMF.map_comp, Function.comp_def,
      Function.update_comm hne]

/-- `answerList` splits over list concatenation via `PMF.bind`. -/
theorem answerList_append [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    (qs₁ qs₂ : List Query) (cache : Cache Response) :
    answerList distribution (qs₁ ++ qs₂) cache =
      (answerList distribution qs₁ cache).bind (answerList distribution qs₂) := by
  induction qs₁ generalizing cache with
  | nil => simp [answerList]
  | cons q qs ih => simp only [List.cons_append, answerList_cons, PMF.bind_bind, ih]

/-- `answerList` returns the cache unchanged when every query in `qs` is already populated. -/
theorem answerList_eq_of_all_some [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) (qs : List Query) {cache : Cache Response}
    (hsome : ∀ q ∈ qs, (cache q).isSome = true) :
    answerList distribution qs cache = PMF.pure cache := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome q List.mem_cons_self)
    exact (answerList_cons_of_some distribution qs hv).trans
      (ih fun q' hq' => hsome q' (List.mem_cons_of_mem _ hq'))

/-- Any newly populated entry in the support of `answerList distribution qs cache` comes from
`qs`. -/
theorem mem_support_answerList_dom_sub [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) (qs : List Query)
    {cache cache' : Cache Response} (hm : cache' ∈ (answerList distribution qs cache).support) :
    ∀ q', cache' q' ≠ none → cache q' ≠ none ∨ q' ∈ qs := by
  induction qs generalizing cache with
  | nil => exact fun _ hq' => Or.inl ((PMF.mem_support_pure_iff ..).mp hm ▸ hq')
  | cons q0 qs0 ih =>
    intro q' hq'
    supp_cases hm [answerList_cons] with ⟨⟨v0, c1⟩, hstep0, hrest0⟩
    exact (ih hrest0 q' hq').elim
      (fun hc1 => ((mem_support_answer_step distribution q0 hstep0).2.2 q' hc1).imp id
        (fun h : q' = q0 => h ▸ List.mem_cons_self))
      (fun h => Or.inr (List.mem_cons_of_mem _ h))

/-- Batch-update a homogeneous lazy cache along paired query and value lists, stopping at the end
of the shorter list (silently ignoring any trailing unpaired elements). Repeated keys are
last-write-wins (unlike first-match `ofList` and `answerList`). -/
def updateList [DecidableEq Query] {G : Type u} (c : Cache fun _ : Query => G) :
    List Query → List G → Cache fun _ : Query => G
  | [], _ => c
  | _, [] => c
  | q :: qs, d :: ds => updateList (Function.update c q (some d)) qs ds

/-- `updateList` with an empty query list leaves the cache unchanged. -/
@[simp] theorem updateList_nil_left [DecidableEq Query] {G : Type u}
    (c : Cache fun _ : Query => G) (ds : List G) :
    updateList c [] ds = c := by rfl

/-- `updateList` with an empty value list leaves the cache unchanged. -/
@[simp] theorem updateList_nil_right [DecidableEq Query] {G : Type u}
    (c : Cache fun _ : Query => G) (qs : List Query) :
    updateList c qs [] = c := by
  cases qs <;> rfl

/-- `updateList` at a cons pair updates the head entry then processes the tail. -/
@[simp] theorem updateList_cons [DecidableEq Query] {G : Type u}
    (c : Cache fun _ : Query => G) (q : Query) (qs : List Query) (d : G) (ds : List G) :
    updateList c (q :: qs) (d :: ds) = updateList (Function.update c q (some d)) qs ds := by rfl

/-- `updateList` leaves every key outside `qs` unchanged. -/
theorem updateList_of_notMem [DecidableEq Query] {G : Type u}
    (c : Cache fun _ : Query => G) (qs : List Query) (ds : List G) {q' : Query}
    (hq' : q' ∉ qs) :
    updateList c qs ds q' = c q' := match qs, ds with
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: qs, _ :: ds =>
    (updateList_of_notMem _ qs ds fun h => hq' (List.mem_cons_of_mem _ h)).trans
      (Function.update_of_ne (fun h : q' = q => hq' (h ▸ List.mem_cons_self)) ..)

/-- An initial cache update at `q ∈ qs` is overwritten by `updateList` whenever
`qs.length ≤ ds.length`. -/
theorem updateList_update_of_mem [DecidableEq Query] {G : Type u}
    (c : Cache fun _ : Query => G) {q : Query} (v : Option G) {qs : List Query} {ds : List G}
    (hq : q ∈ qs) (hlen : qs.length ≤ ds.length) :
    updateList (Function.update c q v) qs ds = updateList c qs ds := match qs, ds with
  | [], _ => nomatch hq
  | _ :: _, [] => nomatch Nat.not_succ_le_zero _ hlen
  | q' :: qs, _ :: ds =>
    (eq_or_ne q q').elim
      (fun h => h ▸ congrArg (updateList · qs ds) (Function.update_idem ..))
      (fun hne => by
        rw [updateList_cons, updateList_cons, Function.update_comm hne]
        exact updateList_update_of_mem _ v ((List.mem_cons.mp hq).resolve_left hne)
          (Nat.le_of_succ_le_succ hlen))

/-- Reading back `qs` after `updateList c qs ds` recovers `ds` whenever `qs` is `Nodup` and
`ds.length = qs.length`. -/
theorem updateList_map_getD [DecidableEq Query] {G : Type u}
    (c : Cache fun _ : Query => G) (d0 : G) {qs : List Query} {ds : List G}
    (hnd : qs.Nodup) (hlen : ds.length = qs.length) :
    qs.map (fun q => (updateList c qs ds q).getD d0) = ds := match qs, ds with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => by simp at hlen
  | _ :: qs, _ :: ds => by
    obtain ⟨hq_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, updateList_cons, updateList_of_notMem _ qs ds hq_not,
      Function.update_self, Option.getD_some, updateList_map_getD _ d0 hqs_nd (Nat.succ.inj hlen)]

/-- Commuting a readout kernel `f` over `qs₁` past a subsequent `answerList` over `qs₂`. -/
theorem answerList_bind_map_getD_comm [DecidableEq Query] {G β γ : Type u}
    (distribution : Query → PMF G) (d0 : G) (qs₁ qs₂ : List Query)
    (cache : Cache fun _ : Query => G)
    (f : List G → PMF β) (k : β → Cache (fun _ : Query => G) → PMF γ) :
    ((answerList distribution qs₁ cache).bind fun cache₁ =>
      (f (qs₁.map fun q => (cache₁ q).getD d0)).bind fun b =>
        (answerList distribution qs₂ cache₁).bind fun cache₂ => k b cache₂) =
    (answerList distribution (qs₁ ++ qs₂) cache).bind fun cache₂ =>
      (f (qs₁.map fun q => (cache₂ q).getD d0)).bind fun b => k b cache₂ := by
  rw [answerList_append, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun cache₁ hc₁ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun cache₂ hc₂ => ?_
  congr 2
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
    ((mem_support_answerList distribution qs₁ _ hc₁).2 q hq)
  rw [hd, (mem_support_answerList distribution qs₂ cache₁ hc₂).1 q d hd]

/-- Evaluating a batch `List.mapM ProbOracleComp.query` under `answer dist` equals `answerList`
paired with reading back the final cache at `qs`. -/
theorem runWith_answer_mapM_query {Q G : Type} [DecidableEq Q]
    (dist : Q → PMF G) (d0 : G) (qs : List Q) (c : Cache fun _ : Q => G) :
    ProbOracleComp.runWith (answer dist)
        (qs.mapM fun q => ProbOracleComp.query (spec := fun _ : Q => G) q) c =
      (answerList dist qs c).map fun c' =>
        (qs.map fun q => (c' q).getD d0, c') := by
  induction qs generalizing c with
  | nil => simp [List.mapM_nil, ProbOracleComp.runWith_pure, answerList]
  | cons q qs ih =>
    rw [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      answerList_cons, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨v, c₁⟩ hmem => ?_
    simp only [ProbOracleComp.runWith_bind, ih c₁, ProbOracleComp.runWith_pure, pmf_norm,
      List.map_cons]
    refine Probability.PMF.map_congr_on_support _ _ _ fun c₂ hc₂ => ?_
    rw [(mem_support_answerList dist qs c₁ hc₂).1 q v (mem_support_answer_step dist q hmem).1,
      Option.getD_some]

/-- Answering a list of uncached queries from a constant sampler `sample : ProbComp G` equals
drawing `qs.length` independent samples via `OracleComp.replicate` and batch-updating the cache
with `updateList` (without requiring `qs.Nodup`). -/
theorem answerList_fresh {Q G : Type} [DecidableEq Q]
    (sample : ProbComp G) (qs : List Q) (c : Cache fun _ : Q => G)
    (hnone : ∀ q ∈ qs, c q = none) :
    answerList (fun _ : Q => ProbComp.eval sample) qs c =
      (ProbComp.eval (OracleComp.replicate qs.length sample)).map (updateList c qs) := by
  induction qs generalizing c with
  | nil => simp [answerList, OracleComp.replicate_zero]
  | cons q qs ih =>
    simp only [List.length_cons, OracleComp.replicate_succ, pmf_norm, updateList_cons]
    by_cases hmem : q ∈ qs
    · rw [answerList_cons_of_mem _ hmem c, ih c fun q' hq' => hnone q' (List.mem_cons_of_mem _ hq')]
      exact (PMF.bind_const (ProbComp.eval sample) _).symm.trans (congrArg (PMF.bind _)
        (funext fun d => Probability.PMF.map_congr_on_support _ _ _ fun ds hds =>
          (updateList_update_of_mem c (some d) hmem
            ((ProbComp.mem_support_replicate_iff qs.length sample ds).mp hds).1.symm.le).symm))
    · rw [answerList_cons, answer_of_none _ c q (hnone q List.mem_cons_self), PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun d => ih _ fun q' hq' => ?_)
      rw [Function.update_of_ne (fun h : q' = q => hmem (h ▸ hq'))]
      exact hnone q' (List.mem_cons_of_mem _ hq')

private theorem answerList_eq_dedup {Q G : Type} [DecidableEq Q]
    (dist : Q → PMF G) (qs : List Q) (c : Cache fun _ : Q => G) :
    answerList dist qs c = answerList dist qs.dedup c := by
  induction qs generalizing c with
  | nil => rfl
  | cons q qs ih =>
    by_cases hmem : q ∈ qs
    · rw [List.dedup_cons_of_mem hmem, answerList_cons_of_mem dist hmem c, ih]
    · simp only [List.dedup_cons_of_notMem hmem, answerList_cons, ih]

private theorem answerList_filter_none_of_nodup {Q G : Type} [DecidableEq Q]
    (dist : Q → PMF G) {qs : List Q} (hnd : qs.Nodup) (c : Cache fun _ : Q => G) :
    answerList dist qs c = answerList dist (qs.filter fun q => (c q).isNone) c := by
  induction qs generalizing c with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq_not, hnd'⟩ := List.nodup_cons.mp hnd
    cases hc : c q with
    | some v =>
      rw [List.filter_cons_of_neg (by simp [hc]), answerList_cons_of_some dist qs hc, ih hnd' c]
    | none =>
      rw [List.filter_cons_of_pos (by simp [hc])]
      simp only [answerList_cons, answer_of_none dist c q hc, PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun v => (ih hnd' _).trans <|
        congrArg (answerList dist · _) (List.filter_congr fun x hx => by
          rw [Function.update_of_ne (fun h : x = q => hq_not (h ▸ hx))]))

/-- Two query lists with the same uncached elements induce identical `answerList` distributions on
cache `c`. -/
theorem answerList_congr_fresh {Q G : Type} [DecidableEq Q]
    (dist : Q → PMF G) {qs₁ qs₂ : List Q} {c : Cache fun _ : Q => G}
    (h : ∀ q, c q = none → (q ∈ qs₁ ↔ q ∈ qs₂)) :
    answerList dist qs₁ c = answerList dist qs₂ c := by
  rw [answerList_eq_dedup dist qs₁ c, answerList_filter_none_of_nodup dist (List.nodup_dedup qs₁) c,
    answerList_eq_dedup dist qs₂ c, answerList_filter_none_of_nodup dist (List.nodup_dedup qs₂) c]
  exact answerList_perm dist ((List.perm_ext_iff_of_nodup ((List.nodup_dedup qs₁).filter _)
    ((List.nodup_dedup qs₂).filter _)).mpr fun q => by
      simp only [List.mem_filter, List.mem_dedup, Option.isNone_iff_eq_none]
      exact ⟨fun ⟨hq, hc⟩ => ⟨(h q hc).mp hq, hc⟩, fun ⟨hq, hc⟩ => ⟨(h q hc).mpr hq, hc⟩⟩) c

/-- Answering `n` distinct uncached queries from `PMF.uniformOfFintype G` matches sampling a
uniform function `Fin n → G` and prepending its lookup table onto `c` via `Option.or`. Unlike
`answerList_fresh` (which handles arbitrary `ProbComp G` and repeated queries via
`OracleComp.replicate` and `updateList`), this form exposes a `Fin n → G` draw directly and
composes with `RandomOracle.ofList` via `List.lookup_append`. -/
theorem answerList_fresh_fin_inj {Q G : Type} [DecidableEq Q] [Fintype G] [Nonempty G]
    {n : ℕ} (q : Fin n → Q) (hq : Function.Injective q)
    (c : Cache fun _ : Q => G) (hnone : ∀ i : Fin n, c (q i) = none) :
    answerList (fun _ : Q => PMF.uniformOfFintype G) ((List.finRange n).map q) c =
      (PMF.uniformOfFintype (Fin n → G)).map fun vals =>
        fun x => (((List.finRange n).map fun i => (q i, vals i)).lookup x).or (c x) := by
  induction n generalizing c with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, answerList, List.lookup_nil, Option.none_or]
    exact (PMF.map_const (PMF.uniformOfFintype (Fin 0 → G)) c).symm
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, answerList_cons, answer_of_none _ c (q 0) (hnone 0),
      PMF.uniformOfFintype_fin_succ m, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun v0 => ?_)
    simp only [List.map_map, Function.comp_def]
    rw [ih (fun i => q i.succ) (fun _ _ h => Fin.succ_inj.mp (hq h)) _
      (fun i => by rw [Function.update_of_ne (fun h => Fin.succ_ne_zero i (hq h)), hnone i.succ]),
      PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun vt => funext fun x => ?_)
    simp only [Function.comp_def, List.map_cons, List.map_map, List.lookup_cons,
      Fin.cons_zero, Fin.cons_succ]
    rcases eq_or_ne x (q 0) with rfl | hx
    · have hmiss : ((List.finRange m).map fun i => (q i.succ, vt i)).lookup (q 0) = none :=
        List.lookup_eq_none_iff.mpr fun _ hp => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
          exact bne_iff_ne.mpr fun h => Fin.succ_ne_zero i (hq h.symm)
      simp only [beq_self_eq_true, Option.some_or, Function.update_self, hmiss, Option.none_or]
    · simp [beq_false_of_ne hx, Function.update_of_ne hx]

/-- Answering an injective family of uncached queries indexed by a `Nodup` exhaustive list `l`
over `Fintype ι` matches sampling a uniform function `ι → G` and prepending its lookup table onto
`c` via `Option.or`. -/
theorem answerList_fresh_nodup_map {ι Q G : Type} [DecidableEq ι] [DecidableEq Q]
    [Fintype ι] [Fintype G] [Nonempty G]
    (l : List ι) (hl_nd : l.Nodup) (hl_all : ∀ i : ι, i ∈ l)
    (q : ι → Q) (hq : Function.Injective q)
    (c : Cache fun _ : Q => G) (hnone : ∀ i : ι, c (q i) = none) :
    answerList (fun _ : Q => PMF.uniformOfFintype G) (l.map q) c =
      (PMF.uniformOfFintype (ι → G)).map fun vals =>
        fun x => ((l.map fun i => (q i, vals i)).lookup x).or (c x) := by
  let e : Fin l.length ≃ ι := List.Nodup.getEquivOfForallMemList l hl_nd hl_all
  have hl_eq : l = (List.finRange l.length).map e :=
    List.ext_getElem (by simp) fun _ _ _ => by simp [e]
  rw [hl_eq, List.map_map,
    answerList_fresh_fin_inj (q ∘ e) (hq.comp e.injective) c (fun k => hnone (e k))]
  symm
  relabel_uniform (Equiv.arrowCongr e (Equiv.refl G)) with f
  funext x
  simp [List.map_map, Function.comp_def]

/-- Two association lists with the same membership induce identical `RandomOracle.ofList` caches
whenever `l₂` assigns at most one value per key. -/
theorem ofList_eq_of_mem_iff {Q G : Type} [DecidableEq Q] {l₁ l₂ : List (Q × G)}
    (hcons : ∀ a b, a ∈ l₂ → b ∈ l₂ → a.1 = b.1 → a.2 = b.2)
    (hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂) :
    ofList l₁ = ofList l₂ := by
  funext q
  simp only [ofList]
  cases hl : l₁.lookup q <;> cases hr : l₂.lookup q
  · rfl
  · exact absurd ((hmem _).mpr (List.mem_of_lookup_eq_some hr))
      fun h => by simpa using List.lookup_eq_none_iff.mp hl _ h
  · exact absurd ((hmem _).mp (List.mem_of_lookup_eq_some hl))
      fun h => by simpa using List.lookup_eq_none_iff.mp hr _ h
  · exact congrArg some (hcons _ _ ((hmem _).mp (List.mem_of_lookup_eq_some hl))
      (List.mem_of_lookup_eq_some hr) rfl)

end Cslib.RandomOracle

end
