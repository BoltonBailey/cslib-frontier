/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.RandomPermutation.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.SuppCases

/-!
# Bidirectional query deduplication for permutation oracles

For any `[DecidableEq α]`, `bidirDedupStep` and `bidirDedup` wrap a bidirectional permutation oracle
program so that forward hits in `dom(cache)` and inverse hits in `ran(cache)` are answered from
`cache` without invoking the underlying oracle. Against `evalPerm π`, deduplication preserves the
output distribution (`map_fst_interpret_bidirDedup_evalPerm`), preserves query bounds
(`isQueryBounded_bidirDedup`), records non-repeating underlying queries and the exact
reverse-chronological transcript (`nodup_transcript_of_mem_support_withTranscript_bidirDedup`,
`cache_eq_of_mem_support_withTranscript_bidirDedup`), bounds cache length
(`length_cache_le_of_mem_support_bidirDedup`), and maintains pairwise-distinct domain and range
entries (`agreesWith_and_pairwise_of_mem_support_bidirDedup`).

## Main definitions

* `Cslib.RandomPermutation.bidirDedupStep`, `Cslib.RandomPermutation.bidirDedup`: stateful
  bidirectional query deduplication over a partial-permutation cache.

## Main results

* `Cslib.RandomPermutation.isQueryBounded_bidirDedupStep`,
  `Cslib.RandomPermutation.isQueryBounded_run_bidirDedupStep`,
  `Cslib.RandomPermutation.isQueryBounded_bidirDedup`: query-bound preservation.
* `Cslib.RandomPermutation.map_fst_interpret_bidirDedupStep_evalPerm`,
  `Cslib.RandomPermutation.map_fst_interpret_bidirDedup_evalPerm`: exact `evalPerm` equivalence.
* `Cslib.RandomPermutation.cache_eq_of_mem_support_withTranscript_bidirDedup`,
  `Cslib.RandomPermutation.nodup_transcript_of_mem_support_withTranscript_bidirDedup`,
  `Cslib.RandomPermutation.length_cache_le_of_mem_support_bidirDedup`: transcript-cache provenance,
  query non-repetition, and cache-length invariants.
* `Cslib.RandomPermutation.agreesWith_and_pairwise_of_mem_support_bidirDedup`: agreement and
  pairwise-distinct domain/range invariants under `evalPerm π`.
-/

public section

namespace Cslib.RandomPermutation

open Probability OracleComp

variable {α : Type} [DecidableEq α]

/-- One step of stateful bidirectional query deduplication over a partial-permutation cache
`cache`: answer `.forward x` from `cache.lookup x` and `.inverse y` from `invLookup cache y` on
hits, and otherwise forward the query to the underlying `PermOracleSpec α` oracle and prepend
`(x, y)` to `cache`. -/
@[expose] def bidirDedupStep (q : PermQuery α) :
    StateT (Cache α) (OracleComp (PermOracleSpec α)) α :=
  cacheStep (fun _ q => OracleComp.query (spec := PermOracleSpec α) q) q

/-- On a cache hit `cachedAnswer cache q = some a`, `bidirDedupStep` returns `(a, cache)` without
issuing an oracle query. -/
theorem bidirDedupStep_of_cachedAnswer_eq_some {q : PermQuery α} {cache : Cache α} {a : α}
    (h : cachedAnswer cache q = some a) :
    bidirDedupStep q cache = pure (a, cache) :=
  cacheStep_of_some (fun _ q => OracleComp.query (spec := PermOracleSpec α) q) h

/-- On a cache miss `cachedAnswer cache q = none`, `bidirDedupStep` queries `q` and prepends
`PermQuery.toCacheEntry ⟨q, a⟩` to `cache`. -/
theorem bidirDedupStep_of_cachedAnswer_eq_none {q : PermQuery α} {cache : Cache α}
    (h : cachedAnswer cache q = none) :
    bidirDedupStep q cache = (do
      let a ← OracleComp.query (spec := PermOracleSpec α) q
      pure (a, PermQuery.toCacheEntry ⟨q, a⟩ :: cache)) :=
  cacheStep_of_none (fun _ q => OracleComp.query (spec := PermOracleSpec α) q) h

/-- On a forward cache hit `cache.lookup x = some y`, `bidirDedupStep` returns `(y, cache)` without
issuing an oracle query. -/
theorem bidirDedupStep_forward_of_some {x y : α} {cache : Cache α}
    (h : cache.lookup x = some y) :
    bidirDedupStep (.forward x) cache = pure (y, cache) :=
  bidirDedupStep_of_cachedAnswer_eq_some h

/-- On a forward cache miss `cache.lookup x = none`, `bidirDedupStep` queries `.forward x` and
prepends `(x, y)` to `cache`. -/
theorem bidirDedupStep_forward_of_none {x : α} {cache : Cache α}
    (h : cache.lookup x = none) :
    bidirDedupStep (.forward x) cache = (do
      let y ← OracleComp.query (spec := PermOracleSpec α) (.forward x)
      pure (y, (x, y) :: cache)) :=
  bidirDedupStep_of_cachedAnswer_eq_none h

/-- On an inverse cache hit `invLookup cache y = some x`, `bidirDedupStep` returns `(x, cache)`
without issuing an oracle query. -/
theorem bidirDedupStep_inverse_of_some {y x : α} {cache : Cache α}
    (h : invLookup cache y = some x) :
    bidirDedupStep (.inverse y) cache = pure (x, cache) :=
  bidirDedupStep_of_cachedAnswer_eq_some h

/-- On an inverse cache miss `invLookup cache y = none`, `bidirDedupStep` queries `.inverse y` and
prepends `(x, y)` to `cache`. -/
theorem bidirDedupStep_inverse_of_none {y : α} {cache : Cache α}
    (h : invLookup cache y = none) :
    bidirDedupStep (.inverse y) cache = (do
      let x ← OracleComp.query (spec := PermOracleSpec α) (.inverse y)
      pure (x, (x, y) :: cache)) :=
  bidirDedupStep_of_cachedAnswer_eq_none h

/-- Deduplicate a bidirectional permutation program starting from the empty cache `[]`, returning
both the program output and the final `(input, output)` cache. Forward queries in `dom(cache)` and
inverse queries in `ran(cache)` are answered from `cache` without calling the underlying oracle. -/
@[expose] def bidirDedup {β : Type} (program : OracleComp (PermOracleSpec α) β) :
    OracleComp (PermOracleSpec α) (β × Cache α) :=
  (OracleComp.interpret bidirDedupStep program).run []

/-- One step of `bidirDedupStep` issues at most `1` underlying oracle query. -/
theorem isQueryBounded_bidirDedupStep (q : PermQuery α) (cache : Cache α) :
    IsQueryBounded (bidirDedupStep q cache) 1 := by
  cases h : cachedAnswer cache q
  · rw [bidirDedupStep_of_cachedAnswer_eq_none h]
    simpa using (IsCostBounded.query (spec := PermOracleSpec α) q).bind
      fun a => IsCostBounded.pure (a, PermQuery.toCacheEntry ⟨q, a⟩ :: cache) 0
  · exact bidirDedupStep_of_cachedAnswer_eq_some h ▸ IsCostBounded.pure (_, cache) 1

/-- Running `bidirDedupStep` from any initial `cache` preserves `Q`-query bounds. -/
theorem isQueryBounded_run_bidirDedupStep {β : Type}
    {program : OracleComp (PermOracleSpec α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q) (cache : Cache α) :
    IsQueryBounded ((OracleComp.interpret bidirDedupStep program).run cache) Q :=
  hQ.run_interpret isQueryBounded_bidirDedupStep cache

/-- Bidirectional query deduplication `bidirDedup` preserves `Q`-query bounds. -/
theorem isQueryBounded_bidirDedup {β : Type}
    {program : OracleComp (PermOracleSpec α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q) :
    IsQueryBounded (bidirDedup program) Q :=
  isQueryBounded_run_bidirDedupStep hQ []

/-- Evaluating a `bidirDedupStep`-wrapped program against `evalPerm π` from any cache agreeing with
`π` produces the exact same output distribution as evaluating the original program against
`evalPerm π`. -/
theorem map_fst_interpret_bidirDedupStep_evalPerm {β : Type} (π : Equiv.Perm α)
    (program : OracleComp (PermOracleSpec α) β)
    {cache : Cache α} (hcache : AgreesWith cache π) :
    (OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
      ((OracleComp.interpret bidirDedupStep program).run cache)).map Prod.fst =
    OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) program := by
  induction program using OracleComp.induction generalizing cache with
  | pure a => simp [PMF.pure_map]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [interp_norm, StateT.run_bind, Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
    cases h : cachedAnswer cache q
    · simp only [StateT.run, bidirDedupStep_of_cachedAnswer_eq_none h, interp_norm, pmf_norm]
      exact ih (evalPerm π q) (agreesWith_cons_toCacheEntry_iff.mpr ⟨rfl, hcache⟩)
    · simp only [StateT.run, bidirDedupStep_of_cachedAnswer_eq_some h, interp_norm, pmf_norm,
        hcache.evalPerm_eq_of_cachedAnswer_eq_some h]
      exact ih _ hcache

/-- **Exact `evalPerm` equivalence for `bidirDedup`**: deduplicating a bidirectional permutation
program does not change its output distribution against `evalPerm π`. -/
theorem map_fst_interpret_bidirDedup_evalPerm {β : Type} (π : Equiv.Perm α)
    (program : OracleComp (PermOracleSpec α) β) :
    (OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
      (bidirDedup program)).map Prod.fst =
    OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) program :=
  map_fst_interpret_bidirDedupStep_evalPerm π program (agreesWith_nil π)

private theorem bidirDedupStep_transcript_inv {β σ : Type}
    (oracle : (q : PermQuery α) → StateT σ PMF α)
    (program : OracleComp (PermOracleSpec α) β)
    {cache cache' : Cache α} {s s' : σ} {result : β}
    {transcript : OracleComp.Transcript (PermOracleSpec α)}
    (hmem : ((result, cache'), (s', transcript)) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        ((OracleComp.interpret bidirDedupStep program).run cache)).run (s, [])).support) :
    cache' = transcript.map PermQuery.toCacheEntry ++ cache ∧
      (transcript.map Sigma.fst).Nodup ∧
      ∀ q ∈ transcript.map Sigma.fst, cachedAnswer cache q = none := by
  induction program using OracleComp.induction generalizing cache s transcript with
  | pure a =>
    supp_cases hmem [OracleComp.run_interpret_pure]
    exact ⟨rfl, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hmem
    simp only [interp_norm, StateT.run_bind, Probability.PMF.monad_bind_eq_bind] at hmem
    cases hq : cachedAnswer cache q with
    | some a =>
      simp only [show (bidirDedupStep q).run cache = bidirDedupStep q cache from rfl,
        bidirDedupStep_of_cachedAnswer_eq_some hq, interp_norm, pmf_norm] at hmem
      exact ih a hmem
    | none =>
      rw [show (bidirDedupStep q).run cache = bidirDedupStep q cache from rfl,
        bidirDedupStep_of_cachedAnswer_eq_none hq] at hmem
      supp_cases hmem [pmf_norm, interp_norm] with ⟨⟨a, s₁, tr₁⟩, hfirst, hrest⟩
      supp_cases hfirst [StateT.run, OracleComp.withTranscript] with ⟨⟨a', _⟩, -, rfl, rfl, rfl⟩
      rw [OracleComp.run_interpret_withTranscript_append] at hrest
      supp_cases hrest with ⟨⟨⟨_, _⟩, _, fresh⟩, hfresh, ⟨rfl, rfl⟩, rfl, rfl⟩
      obtain ⟨hceq, hnodup, hmiss⟩ := ih a' hfresh
      have hold (q' : PermQuery α) (hq' : q' ∈ fresh.map Sigma.fst) :
          q' ≠ q ∧ cachedAnswer cache q' = none := by
        have h := hmiss q' hq'
        cases q' <;> simp only [cachedAnswer, lookup_eq_none_iff, invLookup_eq_none_iff,
          List.forall_mem_cons] at h ⊢ <;>
          exact ⟨fun hEq => h.1 (by cases hEq; rfl), h.2⟩
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, List.nodup_append, List.nodup_singleton, List.mem_append,
        List.mem_singleton, hceq]
      exact ⟨trivial, ⟨hnodup, trivial, fun q' hq' _ hq'' => hq'' ▸ (hold q' hq').1⟩,
        fun q' hq' => hq'.elim (fun h => (hold q' h).2) (· ▸ hq)⟩

/-- Against any stateful handler `oracle`, the final deduplication cache after running
`bidirDedupStep` from `cache` equals `transcript.map PermQuery.toCacheEntry ++ cache`. -/
theorem cache_eq_of_mem_support_withTranscript_bidirDedupStep {β σ : Type}
    (oracle : (q : PermQuery α) → StateT σ PMF α)
    (program : OracleComp (PermOracleSpec α) β)
    {cache cache' : Cache α} {s s' : σ} {result : β}
    {transcript : OracleComp.Transcript (PermOracleSpec α)}
    (hmem : ((result, cache'), (s', transcript)) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        ((OracleComp.interpret bidirDedupStep program).run cache)).run (s, [])).support) :
    cache' = transcript.map PermQuery.toCacheEntry ++ cache :=
  (bidirDedupStep_transcript_inv oracle program hmem).1

/-- Against any stateful handler `oracle`, the final deduplication cache produced by `bidirDedup`
equals `transcript.map PermQuery.toCacheEntry`. -/
theorem cache_eq_of_mem_support_withTranscript_bidirDedup {β σ : Type}
    (oracle : (q : PermQuery α) → StateT σ PMF α)
    (program : OracleComp (PermOracleSpec α) β)
    {cache' : Cache α} {s s' : σ} {result : β}
    {transcript : OracleComp.Transcript (PermOracleSpec α)}
    (hmem : ((result, cache'), (s', transcript)) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        (bidirDedup program)).run (s, [])).support) :
    cache' = transcript.map PermQuery.toCacheEntry := by
  simpa only [List.append_nil] using
    cache_eq_of_mem_support_withTranscript_bidirDedupStep oracle program hmem

/-- Against any stateful handler `oracle`, `bidirDedupStep` never forwards the same underlying
`PermQuery α` twice. -/
theorem nodup_transcript_of_mem_support_withTranscript_bidirDedupStep {β σ : Type}
    (oracle : (q : PermQuery α) → StateT σ PMF α)
    (program : OracleComp (PermOracleSpec α) β)
    {cache cache' : Cache α} {s s' : σ} {result : β}
    {transcript : OracleComp.Transcript (PermOracleSpec α)}
    (hmem : ((result, cache'), (s', transcript)) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        ((OracleComp.interpret bidirDedupStep program).run cache)).run (s, [])).support) :
    (transcript.map Sigma.fst).Nodup :=
  (bidirDedupStep_transcript_inv oracle program hmem).2.1

/-- Against any stateful handler `oracle`, `bidirDedup` never forwards the same underlying
`PermQuery α` twice. -/
theorem nodup_transcript_of_mem_support_withTranscript_bidirDedup {β σ : Type}
    (oracle : (q : PermQuery α) → StateT σ PMF α)
    (program : OracleComp (PermOracleSpec α) β)
    {cache' : Cache α} {s s' : σ} {result : β}
    {transcript : OracleComp.Transcript (PermOracleSpec α)}
    (hmem : ((result, cache'), (s', transcript)) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        (bidirDedup program)).run (s, [])).support) :
    (transcript.map Sigma.fst).Nodup :=
  nodup_transcript_of_mem_support_withTranscript_bidirDedupStep oracle program hmem

/-- Against any stateful handler `oracle`, running `bidirDedupStep` on a `Q`-query-bounded program
from `cache` adds at most `Q` entries to `cache`. -/
theorem length_cache_le_of_mem_support_run_bidirDedupStep {β σ : Type}
    {program : OracleComp (PermOracleSpec α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q)
    (oracle : (q : PermQuery α) → StateT σ PMF α)
    {cache cache' : Cache α} {s s' : σ} {result : β}
    (hmem : ((result, cache'), s') ∈
      ((OracleComp.interpret oracle
        ((OracleComp.interpret bidirDedupStep program).run cache)).run s).support) :
    cache'.length ≤ cache.length + Q := by
  rw [← OracleComp.run_interpret_withTranscript oracle
    ((OracleComp.interpret bidirDedupStep program).run cache) s []] at hmem
  supp_cases hmem with ⟨⟨⟨_, _⟩, _, transcript⟩, htr, ⟨rfl, rfl⟩, rfl⟩
  rw [cache_eq_of_mem_support_withTranscript_bidirDedupStep oracle program htr,
    List.length_append, List.length_map, Nat.add_comm]
  exact Nat.add_le_add_left
    ((isQueryBounded_run_bidirDedupStep hQ cache).length_transcript_le oracle htr) cache.length

/-- Against any stateful handler `oracle`, running `bidirDedup` on a `Q`-query-bounded program
produces a cache of length at most `Q`. -/
theorem length_cache_le_of_mem_support_bidirDedup {β σ : Type}
    {program : OracleComp (PermOracleSpec α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q)
    (oracle : (q : PermQuery α) → StateT σ PMF α)
    {cache' : Cache α} {s s' : σ} {result : β}
    (hmem : ((result, cache'), s') ∈
      ((OracleComp.interpret oracle (bidirDedup program)).run s).support) :
    cache'.length ≤ Q := by
  simpa only [List.length_nil, Nat.zero_add] using
    length_cache_le_of_mem_support_run_bidirDedupStep hQ oracle hmem

/-- Evaluating `bidirDedupStep` against `evalPerm π` from any cache agreeing with `π` whose domain
entries are pairwise distinct preserves `AgreesWith` and maintains pairwise-distinct domain and
range entries. -/
theorem agreesWith_and_pairwise_of_mem_support_run_bidirDedupStep {β : Type} (π : Equiv.Perm α)
    (program : OracleComp (PermOracleSpec α) β) {cache cache' : Cache α} {result : β}
    (hπ : AgreesWith cache π) (hp1 : cache.Pairwise (fun a b => a.1 ≠ b.1))
    (hmem : (result, cache') ∈
      (OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
        ((OracleComp.interpret bidirDedupStep program).run cache)).support) :
    AgreesWith cache' π ∧
      cache'.Pairwise (fun a b => a.1 ≠ b.1) ∧
      cache'.Pairwise (fun a b => a.2 ≠ b.2) := by
  induction program using OracleComp.induction generalizing cache with
  | pure a =>
    supp_cases hmem [OracleComp.interpret_pure, StateT.run_pure]
    exact ⟨hπ, hp1, hπ.pairwise_snd_of_pairwise_fst hp1⟩
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hmem
    simp only [interp_norm, StateT.run_bind, Probability.PMF.monad_bind_eq_bind] at hmem
    cases hq : cachedAnswer cache q
    · simp only [StateT.run, bidirDedupStep_of_cachedAnswer_eq_none hq,
        interp_norm, pmf_norm] at hmem
      have hx : cache.lookup (PermQuery.toCacheEntry ⟨q, evalPerm π q⟩).1 = none := by
        cases q <;> [exact hq; exact hπ.lookup_symm_apply_eq_none hq]
      exact ih (evalPerm π q) (agreesWith_cons_toCacheEntry_iff.mpr ⟨rfl, hπ⟩)
        (List.pairwise_cons.mpr ⟨fun e he => (lookup_eq_none_iff.mp hx e he).symm, hp1⟩) hmem
    · simp only [StateT.run, bidirDedupStep_of_cachedAnswer_eq_some hq,
        interp_norm, pmf_norm] at hmem
      exact ih _ hπ hp1 hmem

/-- Evaluating `bidirDedup` against `evalPerm π` produces a cache agreeing with `π` whose domain and
range entries are both pairwise distinct. -/
theorem agreesWith_and_pairwise_of_mem_support_bidirDedup {β : Type} (π : Equiv.Perm α)
    (program : OracleComp (PermOracleSpec α) β) {cache' : Cache α} {result : β}
    (hmem : (result, cache') ∈
      (OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
        (bidirDedup program)).support) :
    AgreesWith cache' π ∧
      cache'.Pairwise (fun a b => a.1 ≠ b.1) ∧
      cache'.Pairwise (fun a b => a.2 ≠ b.2) :=
  agreesWith_and_pairwise_of_mem_support_run_bidirDedupStep π program (agreesWith_nil π)
    List.Pairwise.nil hmem

end Cslib.RandomPermutation
