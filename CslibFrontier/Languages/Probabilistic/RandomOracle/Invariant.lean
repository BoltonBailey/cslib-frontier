/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Cache invariants of the lazy random oracle

A run of an oracle program under the lazy random oracle `RandomOracle.answer dist` only extends
its cache, keeps every cached answer in the support of `dist`, and returns what the program
computes against any total oracle extending the final cache
(`OracleComp.mem_support_runWith_answer_invariant`). Completing the final cache to a total oracle
with `OracleComp.cacheOracle` turns facts about deterministic evaluation (`OracleComp.evalPure`)
into facts about the lazy random-oracle run: a program that returns `a` against every oracle drawn
from the pointwise support of `dist` returns `PMF.pure a` under `RandomOracle.answer dist`
(`OracleComp.map_fst_runWith_answer_eq_pure`).

For the association-list implementation `memoize dist`, `RandomOracle.mem_support_memoize_lookup`,
`RandomOracle.nodup_fst_of_mem_support_memoize`, and `RandomOracle.mem_support_run_memoize_lookup`
provide the analogous single-step key-distinctness preservation, first-occurrence `List.lookup`
monotonicity, entry retention, pure-evaluation, and deterministic replay invariants on arbitrary
initial association lists without requiring `Nodup` keys or support invariants. For
`ProbOracleComp.runWith`, `RandomOracle.runWith_memoize_map_fst_eq_answer` and
`RandomOracle.runWith_memoize_bind_answer` provide direct left-to-right rewrite bridges from
`memoize dist` to `answer dist` via `ofList`.

## Main definitions

* `Cslib.OracleComp.cacheOracle`: a total oracle extending a cache, answering uncached queries
  with an element of the support of `dist`.

## Main results

* `Cslib.OracleComp.mem_support_runWith_answer_invariant`: the cache invariant of supported runs.
* `Cslib.OracleComp.map_fst_runWith_answer_eq_pure`: oracle programs that are constant on the
  support of `dist` are deterministic under the lazy random oracle.
* `Cslib.OracleComp.map_fst_runWith_answer_eq_of_evalPure`: two oracle programs with equal
  `evalPure` on the pointwise support of `dist` have the same output marginal under
  `RandomOracle.answer dist` from any support-valid cache.
* `Cslib.RandomOracle.mem_support_memoize_lookup`,
  `Cslib.RandomOracle.nodup_fst_of_mem_support_memoize`,
  `Cslib.RandomOracle.mem_support_run_memoize_lookup`: single-step key-distinctness preservation
  and single-step / multi-step `List.lookup` monotonicity, entry retention, pure simulation, and
  deterministic replay for `memoize` on arbitrary initial traces.
* `Cslib.RandomOracle.mem_support_runWith_memoize_lookup_of_some`,
  `Cslib.RandomOracle.mem_support_runWith_memoize_mapM_query`,
  `Cslib.RandomOracle.runWith_memoize_bind_query_of_none`,
  `Cslib.RandomOracle.runWith_memoize_lookup_congr_gen`,
  `Cslib.RandomOracle.runWith_memoize_lookup_congr`,
  `Cslib.RandomOracle.answer_none_of_ne`,
  `Cslib.RandomOracle.answer_cache_none_of_not_mem_transcript`,
  `Cslib.RandomOracle.answer_decide_eq_true`,
  `Cslib.RandomOracle.runWith_answer_discard_prefix_withTranscript`,
  `Cslib.RandomOracle.runWith_memoize_discard_prog`: lookup preservation, list-query support
  implication, post-run query marginal, cache lookup-equivalence congruence, unqueried-key
  freshness and single-guess probability, and discarding unused prefix programs under
  `ProbOracleComp.runWith`.
-/

public section

namespace Cslib

/-- Commutation step for dropping a single unused lazy-RO query `q` past a subsequent query `q'`. -/
private theorem answer_drop_query_step.{u} {ι : Type u} {spec : ι → Type u} {β : Type u}
    [DecidableEq ι] (dist : (q : ι) → PMF (spec q)) (q q' : ι)
    (cache : RandomOracle.Cache spec) (k : spec q' → RandomOracle.Cache spec → PMF β)
    (ih : ∀ v c, ((RandomOracle.answer dist q c).bind fun p => k v p.2) = k v c) :
    ((RandomOracle.answer dist q cache).bind fun p =>
        (RandomOracle.answer dist q' p.2).bind fun p' => k p'.1 p'.2) =
      (RandomOracle.answer dist q' cache).bind fun p' => k p'.1 p'.2 := by
  have hc := congrArg (PMF.bind · fun z : (spec q × spec q') × RandomOracle.Cache spec =>
      k z.1.2 z.2)
    (RandomOracle.answer_comm dist q q' cache)
  simp only [pmf_norm] at hc
  rw [hc]
  exact congrArg _ (funext fun p => ih p.1 p.2)

namespace OracleComp

universe u

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {α : Type u}

/-- Single-step characterization of `RandomOracle.answer` on an arbitrary cache. -/
private theorem mem_support_answer_iff [DecidableEq ι] (dist : (q : ι) → PMF (spec q)) (q : ι)
    {cache cache₁ : RandomOracle.Cache spec} {ans : spec q} :
    (ans, cache₁) ∈ (RandomOracle.answer dist q cache).support ↔
      (cache q = some ans ∧ cache₁ = cache) ∨
        (cache q = none ∧ ans ∈ (dist q).support ∧
          cache₁ = Function.update cache q (some ans)) := by
  cases hq : cache q <;>
    simp [RandomOracle.answer, hq, Prod.ext_iff, eq_comm]

/-- Multi-step extension, pure-evaluation, and stateful-replay invariant of
`runWith (RandomOracle.answer dist)` on an arbitrary initial cache (without requiring initial
entries to lie in the sampling support). -/
private theorem mem_support_runWith_answer_ext [DecidableEq ι] (dist : (q : ι) → PMF (spec q))
    (prog : OracleComp spec α) {cache cache' : RandomOracle.Cache spec} {res : α}
    (hmem : (res, cache') ∈ (runWith (RandomOracle.answer dist) prog cache).support) :
    (∀ q' v', cache q' = some v' → cache' q' = some v') ∧
      (∀ h : (q : ι) → spec q,
        (∀ q' v', cache' q' = some v' → h q' = v') → res = evalPure h prog) ∧
      (∀ {σ : Type u} (handler : (q : ι) → StateT σ PMF (spec q)) (s : σ),
        (∀ q' v', cache' q' = some v' → handler q' s = PMF.pure (v', s)) →
        (interpret handler prog).run s = PMF.pure (res, s)) := by
  induction prog using OracleComp.induction generalizing cache with
  | pure a =>
    supp_cases hmem [runWith_pure] with ⟨rfl, rfl⟩
    exact ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | query_bind q cont ih =>
    rw [runWith_freeMBind, runWith_query] at hmem
    supp_cases hmem with ⟨⟨ans, cache₁⟩, hans, hcont⟩
    obtain ⟨hq_ans, hsub₁⟩ :
        cache₁ q = some ans ∧ ∀ q' v', cache q' = some v' → cache₁ q' = some v' := by
      rcases (mem_support_answer_iff dist q).mp hans with ⟨hq, rfl⟩ | ⟨hq, -, rfl⟩
      · exact ⟨hq, fun _ _ h => h⟩
      · refine ⟨Function.update_self q (some ans) cache, fun q' v' hq' => ?_⟩
        rw [Function.update_of_ne (by rintro rfl; simp [hq] at hq'), hq']
    obtain ⟨hsub₂, heval, hreplay⟩ := ih ans hcont
    refine ⟨fun q' v' h => hsub₂ q' v' (hsub₁ q' v' h), fun h hh => ?_,
      fun handler s hrep => ?_⟩
    · simp only [PFunctor.FreeM.bind_eq_bind, evalPure_bind, evalPure_query,
        hh q ans (hsub₂ q ans hq_ans)]
      exact heval h hh
    · rw [← runWith_eq_run_interpret, runWith_freeMBind, runWith_query,
        hrep q ans (hsub₂ q ans hq_ans), PMF.pure_bind, runWith_eq_run_interpret]
      exact hreplay handler s hrep

/-- Multi-step invariant of `runWith (RandomOracle.answer dist)`: any outcome `(res, cache')` in
the support of a run from `cache` produces a final cache `cache'` extending `cache` whose entries
lie in `(dist q).support`, and `res = evalPure h prog` for every total function `h` extending
`cache'`. -/
theorem mem_support_runWith_answer_invariant [DecidableEq ι] (dist : (q : ι) → PMF (spec q))
    (prog : OracleComp spec α) {cache cache' : RandomOracle.Cache spec} {res : α}
    (hsupp : ∀ q' v', cache q' = some v' → v' ∈ (dist q').support)
    (hmem : (res, cache') ∈ (runWith (RandomOracle.answer dist) prog cache).support) :
    (∀ q' v', cache q' = some v' → cache' q' = some v') ∧
      (∀ q' v', cache' q' = some v' → v' ∈ (dist q').support) ∧
      (∀ h : (q : ι) → spec q,
        (∀ q' v', cache' q' = some v' → h q' = v') → res = evalPure h prog) := by
  obtain ⟨hsub, heval, -⟩ := mem_support_runWith_answer_ext dist prog hmem
  refine ⟨hsub, ?_, heval⟩
  refine run_interpret_invariant (RandomOracle.answer dist)
    (fun c => ∀ q' v', c q' = some v' → v' ∈ (dist q').support)
    (fun q c hc _ _ hstep q' v' hq' => ?_) prog cache hsupp res cache'
    (runWith_eq_run_interpret (RandomOracle.answer dist) prog cache ▸ hmem)
  rcases (mem_support_answer_iff dist q).mp hstep with ⟨-, rfl⟩ | ⟨-, hv, rfl⟩
  · exact hc q' v' hq'
  · by_cases hne : q' = q
    · subst hne
      rw [Function.update_self] at hq'
      cases hq'
      exact hv
    · rw [Function.update_of_ne hne] at hq'
      exact hc q' v' hq'

/-- Extend a partial cache `cache` to a total deterministic oracle by returning `v` when
`cache q = some v` and otherwise choosing an element in `(dist q).support`. -/
noncomputable def cacheOracle (dist : (q : ι) → PMF (spec q))
    (cache : RandomOracle.Cache spec) (q : ι) : spec q :=
  (cache q).getD (Classical.choose (dist q).support_nonempty)

theorem cacheOracle_eq_of_eq_some (dist : (q : ι) → PMF (spec q))
    (cache : RandomOracle.Cache spec) {q : ι} {v : spec q} (h : cache q = some v) :
    cacheOracle dist cache q = v := by
  simp [cacheOracle, h]

theorem cacheOracle_mem_support (dist : (q : ι) → PMF (spec q))
    {cache : RandomOracle.Cache spec}
    (hsupp : ∀ q' v', cache q' = some v' → v' ∈ (dist q').support) (q : ι) :
    cacheOracle dist cache q ∈ (dist q).support := by
  unfold cacheOracle
  cases h : cache q with
  | none => exact Classical.choose_spec (dist q).support_nonempty
  | some v => exact hsupp q v h

/-- If an oracle program evaluates to `a` under every deterministic oracle drawn from the
point-wise support of `dist`, then running it under the lazy random oracle
`RandomOracle.answer dist` from the empty cache yields `PMF.pure a`. -/
theorem map_fst_runWith_answer_eq_pure [DecidableEq ι] (dist : (q : ι) → PMF (spec q))
    (prog : OracleComp spec α) (a : α)
    (hprog : ∀ h : (q : ι) → spec q, (∀ q, h q ∈ (dist q).support) → evalPure h prog = a) :
    (runWith (RandomOracle.answer dist) prog (fun _ => none)).map Prod.fst = PMF.pure a := by
  refine (Probability.PMF.map_congr_on_support _ Prod.fst (Function.const _ a) ?_).trans
    (PMF.map_const _ a)
  rintro ⟨res, cache'⟩ hmem
  obtain ⟨-, hsupp', heval⟩ := mem_support_runWith_answer_invariant dist prog (by simp) hmem
  have heq := heval (cacheOracle dist cache')
    (fun _ _ h => cacheOracle_eq_of_eq_some dist cache' h)
  exact heq.trans (hprog (cacheOracle dist cache') (cacheOracle_mem_support dist hsupp'))

/-- Dropping a single unused lazy-RO query leaves the output marginal of `prog` unchanged. -/
private theorem runWith_answer_drop_query {β : Type u} [DecidableEq ι]
    (dist : (q : ι) → PMF (spec q)) (q : ι) (prog : OracleComp spec β)
    (cache : RandomOracle.Cache spec) :
    ((RandomOracle.answer dist q cache).bind fun p =>
        (runWith (RandomOracle.answer dist) prog p.2).map Prod.fst) =
      (runWith (RandomOracle.answer dist) prog cache).map Prod.fst := by
  induction prog using OracleComp.induction generalizing cache with
  | pure _ =>
    simp only [runWith_pure, PMF.pure_map]
    exact PMF.bind_const _ _
  | query_bind q' cont ih =>
    simp only [runWith_freeMBind, runWith_query, PMF.map_bind]
    exact answer_drop_query_step dist q q' cache
      (fun v c => (runWith (RandomOracle.answer dist) (cont v) c).map Prod.fst) ih

/-- Dropping an unused preceding lazy-RO program leaves the output marginal of `prog₂` unchanged. -/
private theorem runWith_answer_drop_left {β : Type u} [DecidableEq ι]
    (dist : (q : ι) → PMF (spec q)) (prog₁ : OracleComp spec α) (prog₂ : OracleComp spec β)
    (cache : RandomOracle.Cache spec) :
    ((runWith (RandomOracle.answer dist) prog₁ cache).bind fun p =>
        (runWith (RandomOracle.answer dist) prog₂ p.2).map Prod.fst) =
      (runWith (RandomOracle.answer dist) prog₂ cache).map Prod.fst := by
  induction prog₁ using OracleComp.induction generalizing cache with
  | pure _ => simp only [runWith_pure, PMF.pure_bind]
  | query_bind q cont ih =>
    simp only [runWith_freeMBind, runWith_query, PMF.bind_bind]
    simp_rw [fun p : spec q × RandomOracle.Cache spec => ih p.1 p.2]
    exact runWith_answer_drop_query dist q prog₂ cache

/-- Lazy-RO extensionality: two oracle programs with equal `evalPure` on every deterministic oracle
drawn from the pointwise support of `dist` induce the same output marginal under
`RandomOracle.answer dist` from any support-valid initial cache. -/
theorem map_fst_runWith_answer_eq_of_evalPure [DecidableEq ι]
    (dist : (q : ι) → PMF (spec q)) {prog₁ prog₂ : OracleComp spec α}
    (cache : RandomOracle.Cache spec)
    (hsupp : ∀ q v, cache q = some v → v ∈ (dist q).support)
    (heq : ∀ h : (q : ι) → spec q, (∀ q, h q ∈ (dist q).support) →
      evalPure h prog₁ = evalPure h prog₂) :
    (runWith (RandomOracle.answer dist) prog₁ cache).map Prod.fst =
      (runWith (RandomOracle.answer dist) prog₂ cache).map Prod.fst := by
  calc (runWith (RandomOracle.answer dist) prog₁ cache).map Prod.fst
      = (runWith (RandomOracle.answer dist) prog₁ cache).bind fun p₁ =>
          (runWith (RandomOracle.answer dist) prog₂ p₁.2).map (Function.const _ p₁.1) := by
        simp only [PMF.map_const]
        rfl
    _ = (runWith (RandomOracle.answer dist) prog₁ cache).bind fun p₁ =>
          (runWith (RandomOracle.answer dist) prog₂ p₁.2).map Prod.fst := by
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, c₁⟩ hm₁ => ?_
        rcases mem_support_runWith_answer_invariant dist prog₁ hsupp hm₁ with ⟨_, hs₁, hv₁⟩
        refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨b, c₂⟩ hm₂ => ?_
        rcases mem_support_runWith_answer_invariant dist prog₂ hs₁ hm₂ with ⟨hext, hs₂, hv₂⟩
        let h := cacheOracle dist c₂
        exact (hv₁ h fun q v hv => cacheOracle_eq_of_eq_some dist c₂ (hext q v hv)).trans
          ((heq h (cacheOracle_mem_support dist hs₂)).trans
            (hv₂ h fun q v hv => cacheOracle_eq_of_eq_some dist c₂ hv).symm)
    _ = (runWith (RandomOracle.answer dist) prog₂ cache).map Prod.fst :=
        runWith_answer_drop_left dist prog₁ prog₂ cache

end OracleComp

namespace RandomOracle

open scoped ENNReal

universe u

/-- Single-step lookup preservation and entry retention for `memoize` on arbitrary initial
association lists (without requiring `Nodup` keys or support invariants). -/
theorem mem_support_memoize_lookup {Query Value : Type u} [BEq Query] [LawfulBEq Query]
    (dist : Query → PMF Value) (q : Query) {tr tr₁ : List (Query × Value)} {ans : Value}
    (hmem : (ans, tr₁) ∈ (memoize dist q tr).support) :
    tr₁.lookup q = some ans ∧
      (∀ k v, tr.lookup k = some v → tr₁.lookup k = some v) ∧
      (∀ e ∈ tr, e ∈ tr₁) := by
  supp_cases hmem [mem_support_memoize_iff] with ⟨hlk, rfl⟩ | ⟨hlk, -, rfl⟩
  · exact ⟨hlk, fun _ _ h => h, fun _ h => h⟩
  · refine ⟨by simp, fun k v hk => ?_, fun _ h => List.mem_cons_of_mem _ h⟩
    have hne : k ≠ q := fun h => by subst h; simp [hlk] at hk
    simpa [List.lookup_cons_of_ne hne] using hk

/-- A single `memoize` call preserves distinctness of cache keys `(tr.map Prod.fst).Nodup`,
since hits leave the trace unchanged and misses prepend an uncached key. -/
theorem nodup_fst_of_mem_support_memoize {Query Value : Type u} [BEq Query] [LawfulBEq Query]
    (dist : Query → PMF Value) (q : Query) {tr tr₁ : List (Query × Value)} {ans : Value}
    (hnodup : (tr.map Prod.fst).Nodup)
    (hmem : (ans, tr₁) ∈ (memoize dist q tr).support) :
    (tr₁.map Prod.fst).Nodup := by
  supp_cases hmem [mem_support_memoize_iff] with ⟨-, rfl⟩ | ⟨hlk, -, rfl⟩
  · exact hnodup
  · refine List.nodup_cons.mpr ⟨fun hq => ?_, hnodup⟩
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hq
    exact absurd (List.lookup_isSome_iff.mpr ⟨e, he, beq_iff_eq.mpr heq.symm⟩) (by simp [hlk])

/-- Multi-step lookup monotonicity, entry retention, pure simulation, and deterministic replay for
`memoize` on arbitrary initial association lists (without requiring `Nodup` keys or support
invariants). -/
theorem mem_support_run_memoize_lookup {Query Value α : Type u} [BEq Query] [LawfulBEq Query]
    (dist : Query → PMF Value) (prog : OracleComp (fun _ : Query => Value) α)
    {tr tr' : List (Query × Value)} {res : α}
    (hmem : (res, tr') ∈ ((OracleComp.interpret (memoize dist) prog).run tr).support) :
    (∀ k v, tr.lookup k = some v → tr'.lookup k = some v) ∧
      (∀ e ∈ tr, e ∈ tr') ∧
      (∀ h : Query → Value, (∀ k v, tr'.lookup k = some v → h k = v) →
        res = OracleComp.evalPure h prog) ∧
      (∀ trFinal : List (Query × Value),
        (∀ k v, tr'.lookup k = some v → trFinal.lookup k = some v) →
        (OracleComp.interpret (memoize dist) prog).run trFinal = PMF.pure (res, trFinal)) := by
  classical
  have hmap : (res, ofList tr') ∈
      (OracleComp.runWith (answer dist) prog (ofList tr)).support := by
    rw [OracleComp.runWith_eq_run_interpret, ← run_interpret_memoize dist prog tr]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(res, tr'), hmem, rfl⟩
  obtain ⟨hlk, heval, hreplay⟩ := OracleComp.mem_support_runWith_answer_ext dist prog hmap
  have hsub : ∀ e ∈ tr, e ∈ tr' :=
    OracleComp.run_interpret_invariant (memoize dist) (fun s => ∀ e ∈ tr, e ∈ s)
      (fun q _ hs _ _ hstep e he => (mem_support_memoize_lookup dist q hstep).2.2 e (hs e he))
      prog tr (fun _ h => h) res tr' hmem
  exact ⟨hlk, hsub, heval, fun trFinal hfinal =>
    hreplay (memoize dist) trFinal fun q v hv => memoize_of_some dist q trFinal v (hfinal q v hv)⟩

/-- Any key already mapped to `some v` by `c.lookup` keeps the same `List.lookup` value after any
supported `ProbOracleComp.runWith (memoize dist)` run. -/
theorem mem_support_runWith_memoize_lookup_of_some {Q G α : Type} [BEq Q] [LawfulBEq Q]
    (dist : Q → PMF G) (prog : ProbOracleComp (fun _ : Q => G) α)
    {c c' : List (Q × G)} {a : α} {q₀ : Q} {v : G}
    (hc : c.lookup q₀ = some v)
    (hmem : (a, c') ∈ (ProbOracleComp.runWith (memoize dist) prog c).support) :
    c'.lookup q₀ = some v :=
  ProbOracleComp.runWith_invariant (memoize dist) (fun s => s.lookup q₀ = some v)
    (fun q _ hs _ _ hstep => (mem_support_memoize_lookup dist q hstep).2.1 q₀ v hs)
    prog c hc a c' hmem

/-- Running a `ProbOracleComp` against `memoize dist` from two initial caches with identical
first-match `List.lookup` maps produces identical distributions under any continuation `k`
invariant under `List.lookup` equivalence. -/
theorem runWith_memoize_lookup_congr_gen {Q G α γ : Type} [BEq Q]
    (dist : Q → PMF G) (prog : ProbOracleComp (fun _ : Q => G) α)
    (k : α → List (Q × G) → PMF γ)
    (hk : ∀ a c₁ c₂, (∀ q, c₁.lookup q = c₂.lookup q) → k a c₁ = k a c₂)
    {c₁ c₂ : List (Q × G)} (h : ∀ q, c₁.lookup q = c₂.lookup q) :
    ((ProbOracleComp.runWith (memoize dist) prog c₁).bind fun r => k r.1 r.2) =
      ((ProbOracleComp.runWith (memoize dist) prog c₂).bind fun r => k r.1 r.2) := by
  induction prog using ProbOracleComp.induction generalizing c₁ c₂ with
  | pure a => simpa only [ProbOracleComp.runWith_pure, PMF.pure_bind] using hk a c₁ c₂ h
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun x => ih x h)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    rcases hq : c₁.lookup q with _ | v
    · have hq2 : c₂.lookup q = none := by rw [← h q, hq]
      simp only [memoize_of_none dist q c₁ hq, memoize_of_none dist q c₂ hq2, pmf_norm]
      refine congrArg (PMF.bind (dist q)) (funext fun v => ih v fun z => ?_)
      simp only [List.lookup_cons, h z]
    · have hq2 : c₂.lookup q = some v := by rw [← h q, hq]
      simp only [memoize_of_some dist q c₁ v hq, memoize_of_some dist q c₂ v hq2, pmf_norm]
      exact ih v h

/-- Running a `ProbOracleComp` against `memoize dist` from two initial caches with identical
first-match `List.lookup` maps yields the same output marginal. -/
theorem runWith_memoize_lookup_congr {Q G α : Type} [BEq Q]
    (dist : Q → PMF G) (prog : ProbOracleComp (fun _ : Q => G) α)
    {c₁ c₂ : List (Q × G)} (h : ∀ q, c₁.lookup q = c₂.lookup q) :
    (ProbOracleComp.runWith (memoize dist) prog c₁).map Prod.fst =
      (ProbOracleComp.runWith (memoize dist) prog c₂).map Prod.fst := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact runWith_memoize_lookup_congr_gen dist prog (fun a _ => PMF.pure a) (fun _ _ _ _ => rfl) h

/-- The output marginal of `ProbOracleComp.runWith (memoize dist)` equals that of
`ProbOracleComp.runWith (answer dist)` from `ofList c`. -/
theorem runWith_memoize_map_fst_eq_answer {Q G α : Type} [BEq Q] [LawfulBEq Q] [DecidableEq Q]
    (dist : Q → PMF G) (prog : ProbOracleComp (fun _ : Q => G) α) (c : List (Q × G)) :
    (ProbOracleComp.runWith (memoize dist) prog c).map Prod.fst =
      (ProbOracleComp.runWith (answer dist) prog (ofList c)).map Prod.fst := by
  have h := congrArg (PMF.map Prod.fst) (run_interpret_memoize_prob dist prog c)
  simpa only [PMF.map_comp, Function.comp_def] using h

/-- Continuing after `ProbOracleComp.runWith (memoize dist)` through `ofList` equals continuing
after `ProbOracleComp.runWith (answer dist)`. -/
theorem runWith_memoize_bind_answer {Q G α β : Type} [BEq Q] [LawfulBEq Q] [DecidableEq Q]
    (dist : Q → PMF G) (prog : ProbOracleComp (fun _ : Q => G) α) (c : List (Q × G))
    (k : α → Cache (fun _ : Q => G) → PMF β) :
    ((ProbOracleComp.runWith (memoize dist) prog c).bind fun r => k r.1 (ofList r.2)) =
      ((ProbOracleComp.runWith (answer dist) prog (ofList c)).bind fun r => k r.1 r.2) := by
  rw [← run_interpret_memoize_prob dist prog c, PMF.bind_map]
  rfl

/-- Support implication for batch `List.mapM ProbOracleComp.query` under `memoize dist`: any
supported output list has length `qs.length`, matches `c'.lookup` on queried keys, and only
populates keys already in `c` or listed in `qs`. -/
theorem mem_support_runWith_memoize_mapM_query {Q G : Type} [BEq Q] [LawfulBEq Q]
    (dist : Q → PMF G) (qs : List Q) (c : List (Q × G)) {ts : List G} {c' : List (Q × G)}
    (hmem : (ts, c') ∈ (ProbOracleComp.runWith (memoize dist)
      (qs.mapM fun q => ProbOracleComp.query (spec := fun _ : Q => G) q) c).support) :
    ∃ hlen : ts.length = qs.length,
      (∀ i (hi : i < qs.length), c'.lookup qs[i] = some (ts[i]'(hlen.symm ▸ hi))) ∧
      (∀ q, c'.lookup q ≠ none → c.lookup q ≠ none ∨ q ∈ qs) := by
  induction qs generalizing c ts with
  | nil =>
    supp_cases hmem [List.mapM_nil, ProbOracleComp.runWith_pure] with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ h => Or.inl h⟩
  | cons q qs ih =>
    rw [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hmem
    supp_cases hmem with ⟨⟨v, c₁⟩, hstep, hrest⟩
    rw [ProbOracleComp.runWith_bind] at hrest
    supp_cases hrest with ⟨⟨ts', c₂⟩, hmap, hret⟩
    supp_cases hret [ProbOracleComp.runWith_pure] with ⟨rfl, rfl⟩
    obtain ⟨hlen, hlk, hkeys⟩ := ih c₁ hmap
    obtain ⟨hq1, _, _⟩ := mem_support_memoize_lookup dist q hstep
    refine ⟨by simp [hlen], fun i hi => ?_, fun k hk => ?_⟩
    · cases i with
      | zero => exact mem_support_runWith_memoize_lookup_of_some dist _ hq1 hmap
      | succ j => exact hlk j (Nat.lt_of_succ_lt_succ hi)
    · rcases hkeys k hk with hc1 | hmem'
      · cases hq : c.lookup q with
        | some v₀ =>
          supp_cases hstep [memoize_of_some dist q c v₀ hq]
          exact Or.inl hc1
        | none =>
          supp_cases hstep [memoize_of_none dist q c hq] with ⟨w, -, rfl, rfl⟩
          by_cases hkq : k = q
          · exact Or.inr (hkq ▸ List.mem_cons_self)
          · rw [List.lookup_cons, beq_false_of_ne hkq] at hc1
            exact Or.inl hc1
      · exact Or.inr (List.mem_cons_of_mem _ hmem')

/-- A single `RandomOracle.answer` step at `q` preserves `none` at any distinct key `q' ≠ q`. -/
theorem answer_none_of_ne {Query : Type u} {Response : Query → Type u} [DecidableEq Query]
    (dist : (q : Query) → PMF (Response q)) {c c₁ : Cache Response} {q q' : Query}
    {v : Response q} (hmem : (v, c₁) ∈ (answer dist q c).support) (hne : q' ≠ q)
    (hc : c q' = none) :
    c₁ q' = none := by
  rcases (OracleComp.mem_support_answer_iff dist q).mp hmem with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
  · exact hc
  · rw [Function.update_of_ne hne, hc]

/-- Lazy random-oracle freshness invariant: if query `q` is uncached before running `prog` under
`withTranscript (RandomOracle.answer dist)` and never appears in the recorded transcript `tr`,
then `q` remains uncached (`c' q = none`) in the resulting cache `c'`. -/
theorem answer_cache_none_of_not_mem_transcript {Q R α : Type} [DecidableEq Q]
    (dist : Q → PMF R) (prog : ProbOracleComp (fun _ : Q => R) α)
    {c c' : Cache (fun _ : Q => R)} {res : α} {tr : OracleComp.Transcript (fun _ : Q => R)}
    (hmem : (res, (c', tr)) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (answer dist)) prog (c, [])).support)
    (q : Q) (hc : c q = none) (hnot : ∀ e ∈ tr, e.1 ≠ q) :
    c' q = none := by
  refine ProbOracleComp.runWith_invariant (OracleComp.withTranscript (answer dist))
    (fun st => (∀ e ∈ st.2, e.1 ≠ q) → st.1 q = none) ?_ prog (c, []) (fun _ => hc)
    res (c', tr) hmem hnot
  rintro q' ⟨cur, seen⟩ h0 ans ⟨cur', seen'⟩ hp hnot'
  supp_cases hp [OracleComp.withTranscript] with ⟨⟨v, cur₁⟩, hv, rfl, hst⟩
  rcases hst with ⟨rfl, rfl⟩
  exact answer_none_of_ne dist hv (Ne.symm (hnot' ⟨q', v⟩ (by simp)))
    (h0 fun e he => hnot' e (by simp [he]))

/-- Answering an uncached query `q` from a lazy random oracle matches a fixed target value `target`
with probability `dist q target`. -/
theorem answer_decide_eq_true {Query : Type u} {Response : Query → Type u}
    [DecidableEq Query] (dist : (q : Query) → PMF (Response q))
    (c : Cache Response) (q : Query) [DecidableEq (Response q)]
    (target : Response q) (hc : c q = none) :
    ((answer dist q c).map fun y => decide (target = y.1)) true = dist q target := by
  rw [answer_of_none _ _ _ hc, PMF.map_comp, PMF.map_apply,
    tsum_eq_single target fun v hv => by simp [Ne.symm hv]]
  simp

/-- Unpredictability of an uncached lazy random-oracle point: running `prog` against `answer dist`
from a cache with `c q = none` and then guessing the value of `answer dist q` succeeds with
probability at most the probability that `prog` queried `q` plus `ε` (any upper bound on `dist q`).
-/
theorem runWith_answer_predict_le {Q R α : Type} [DecidableEq Q] [DecidableEq R]
    (dist : Q → PMF R) (prog : ProbOracleComp (fun _ : Q => R) α) (guess : α → R)
    (c : Cache (fun _ : Q => R)) (q : Q) (ε : ℝ≥0∞)
    (hdist : ∀ r, dist q r ≤ ε) (hc : c q = none) :
    ((ProbOracleComp.runWith (answer dist) prog c).bind fun (a, c') =>
      (answer dist q c').map fun y => decide (guess a = y.1)) true ≤
    ((ProbOracleComp.runWith (OracleComp.withTranscript (answer dist)) prog (c, [])).map
      fun (_, (_, tr)) => tr.any fun e => decide (e.1 = q)) true + ε := by
  rw [← ProbOracleComp.run_interpret_withTranscript (answer dist) prog c [], PMF.bind_map]
  refine Probability.PMF.bind_apply_le_add_const_on_support
    (ProbOracleComp.runWith (OracleComp.withTranscript (answer dist)) prog (c, []))
    (g := fun (_, (_, tr)) => PMF.pure (tr.any fun e => decide (e.1 = q))) true
    fun ⟨a, c', tr⟩ hm => ?_
  cases hhit : tr.any fun e => decide (e.1 = q) with
  | true => exact (PMF.coe_le_one _ _).trans (by simp [hhit])
  | false =>
    have hc' := answer_cache_none_of_not_mem_transcript dist prog hm q hc (by simpa using hhit)
    dsimp only [Function.comp_def]
    rw [answer_decide_eq_true dist c' q (guess a) hc']
    exact (hdist (guess a)).trans le_add_self

/-- Dropping a single unused lazy-RO query leaves the joint `(output, transcript)` marginal of any
subsequent `ProbOracleComp` unchanged under `withTranscript (answer dist)`. -/
private theorem runWith_answer_drop_query_withTranscript {Q R β : Type} [DecidableEq Q]
    (dist : Q → PMF R) (q : Q) (prog : ProbOracleComp (fun _ : Q => R) β)
    (cache : Cache (fun _ : Q => R)) (tr₀ : OracleComp.Transcript (fun _ : Q => R)) :
    ((answer dist q cache).bind fun p =>
        (ProbOracleComp.runWith (OracleComp.withTranscript (answer dist)) prog (p.2, tr₀)).map
          fun (b, (_, tr)) => (b, tr)) =
      (ProbOracleComp.runWith (OracleComp.withTranscript (answer dist)) prog (cache, tr₀)).map
        fun (b, (_, tr)) => (b, tr) := by
  induction prog using ProbOracleComp.induction generalizing cache tr₀ with
  | pure _ =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.bind_const]
  | sample_bind _ cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    pmf_swap with i
    exact ih i cache tr₀
  | query_bind q' cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      OracleComp.withTranscript, PMF.bind_map, PMF.map_bind]
    exact answer_drop_query_step dist q q' cache
      (fun v c => (ProbOracleComp.runWith (OracleComp.withTranscript (answer dist))
        (cont v) (c, ⟨q', v⟩ :: tr₀)).map fun (b, (_, tr)) => (b, tr))
      (fun v c => ih v c (⟨q', v⟩ :: tr₀))

/-- Running an unused prefix `ProbOracleComp` against `answer dist` and discarding its output leaves
the joint `(output, transcript)` marginal of any subsequent `ProbOracleComp` unchanged under
`withTranscript (answer dist)`. -/
theorem runWith_answer_discard_prefix_withTranscript {Q R α β : Type} [DecidableEq Q]
    (dist : Q → PMF R) (prefixProg : ProbOracleComp (fun _ : Q => R) α)
    (prog : ProbOracleComp (fun _ : Q => R) β)
    (cache : Cache (fun _ : Q => R)) (tr₀ : OracleComp.Transcript (fun _ : Q => R)) :
    ((ProbOracleComp.runWith (answer dist) prefixProg cache).bind fun p =>
        (ProbOracleComp.runWith (OracleComp.withTranscript (answer dist)) prog (p.2, tr₀)).map
          fun (b, (_, tr)) => (b, tr)) =
      (ProbOracleComp.runWith (OracleComp.withTranscript (answer dist)) prog (cache, tr₀)).map
        fun (b, (_, tr)) => (b, tr) := by
  induction prefixProg using ProbOracleComp.induction generalizing cache with
  | pure _ => simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
  | sample_bind _ cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    simp_rw [ih]
    exact PMF.bind_const _ _
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    simp_rw [fun p : R × Cache (fun _ : Q => R) => ih p.1 p.2]
    exact runWith_answer_drop_query_withTranscript dist q prog cache tr₀

/-- Running an unused prefix `ProbOracleComp` against `memoize dist` and discarding its output
leaves the output marginal of any subsequent `ProbOracleComp` unchanged. -/
theorem runWith_memoize_discard_prog {Q G α β : Type} [BEq Q] [LawfulBEq Q]
    (dist : Q → PMF G) (prefixProg : ProbOracleComp (fun _ : Q => G) α)
    (prog : ProbOracleComp (fun _ : Q => G) β) (c : List (Q × G)) :
    ((ProbOracleComp.runWith (memoize dist) prefixProg c).bind fun r =>
        (ProbOracleComp.runWith (memoize dist) prog r.2).map Prod.fst) =
      (ProbOracleComp.runWith (memoize dist) prog c).map Prod.fst := by
  classical
  simp_rw [runWith_memoize_map_fst_eq_answer dist prog]
  rw [runWith_memoize_bind_answer dist prefixProg c
    (fun _ c' => (ProbOracleComp.runWith (answer dist) prog c').map Prod.fst)]
  have h := congrArg (PMF.map Prod.fst)
    (runWith_answer_discard_prefix_withTranscript dist prefixProg prog (ofList c) [])
  simpa only [← ProbOracleComp.run_interpret_withTranscript (answer dist) prog _ [],
    PMF.map_bind, PMF.map_comp, Function.comp_def] using h

/-- Querying `q₀` after any adaptive `ProbOracleComp` run against `memoize dist` has marginal
`dist q₀` whenever `c.lookup q₀ = none` at the start (regardless of whether `prog` queried `q₀`). -/
theorem runWith_memoize_bind_query_of_none {Q G α : Type} [BEq Q] [LawfulBEq Q]
    (dist : Q → PMF G) (q₀ : Q) (prog : ProbOracleComp (fun _ : Q => G) α)
    {c : List (Q × G)} (hc : c.lookup q₀ = none) :
    ((ProbOracleComp.runWith (memoize dist) prog c).bind fun (_, c') =>
        (memoize dist q₀ c').map Prod.fst) = dist q₀ := by
  have h := runWith_memoize_discard_prog dist prog
    (ProbOracleComp.query (spec := fun _ : Q => G) q₀) c
  simpa only [ProbOracleComp.runWith_query, memoize_of_none dist q₀ c hc, pmf_norm,
    PMF.bind_pure] using h

end RandomOracle

end Cslib
