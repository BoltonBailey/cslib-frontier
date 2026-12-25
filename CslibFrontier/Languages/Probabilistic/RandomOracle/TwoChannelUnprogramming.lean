/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Two-channel single-point random-oracle unprogramming and query-hit averaging

When an adaptive probabilistic program interacts with a two-channel oracle
`((fun _ : Req => Ans) ⊕ₒ (fun _ : Query => Digest))` whose right channel is a lazy random oracle
`memoize dist` and whose left channel (such as a simulated signing or decryption oracle) only
writes cache keys satisfying an invariant `leftPred : Query → Prop`, pre-seeding a single entry
`(q₀, c₁)` with `leftPred q₀` can be unprogrammed to an empty-cache logged execution
(`twoChannelLogHandler`) at additive cost equal to twice the probability that a direct
right-channel query hits `tag q₀` (`twoChannelUnprogram_append_le`).

Averaging any `k * Pr[m ∈ roTags] + ε` bound over `(m, aux) ← D` when `D` has statistical
conditional min-entropy `Pr[m | aux] ≤ δ` and the adversary makes at most `Qro` direct
right-channel queries yields `k * Qro * δ + ε` (`twoChannelLog_avg_condMinEnt_le`). Combining
these with stateless lazy-to-overwrite random-oracle programming (`twoChannelLazyHandler`) yields
end-to-end bounds for both unused initial entries (`twoChannelLazy_bind_discard_unprogrammed_le`)
and programmed initial entries (`twoChannelLazy_bind_unprogram_le`).

## Main definitions

* `Cslib.RandomOracle.twoChannelLogHandler`: unprogrammed two-channel handler logging `tag q` on
  every direct right-channel random-oracle query while leaving left-channel queries unlogged
  (`twoChannelLogHandler_inl`, `twoChannelLogHandler_inr`).
* `Cslib.RandomOracle.twoChannelLazyHandler`: stateless two-channel lazy random-oracle programming
  handler (`twoChannelLazyHandler_inl`, `twoChannelLazyHandler_inr`).

## Main results

* `Cslib.RandomOracle.twoChannelUnprogram_append_le`: single-point append-unprogramming bound from
  `[(q₀, c₁)]` to an empty-cache logged execution under `twoChannelLogHandler`.
* `Cslib.RandomOracle.twoChannelLog_avg_condMinEnt_le`: statistical conditional-min-entropy
  averaging of direct-query tag-hit bounds under a right-channel query budget.
* `Cslib.RandomOracle.twoChannelLazy_bind_discard_unprogrammed_le`: unused-initial-entry dropping
  (via `runWith_memoize_discard_prog`) and conditional-min-entropy averaging for `c₁`-independent
  `twoChannelLazyHandler` executions.
* `Cslib.RandomOracle.twoChannelLazy_bind_unprogram_le`: end-to-end bound combining stateless
  lazy-to-overwrite random-oracle programming with single-point append-unprogramming and
  conditional-min-entropy query-hit averaging.
-/

public section

namespace Cslib.RandomOracle

open Probability OracleComp
open scoped ENNReal

section TwoChannelUnprogramming

variable {Req Query Ans Digest Tag α : Type} [DecidableEq Query]

/-- Unprogrammed two-channel handler on `List (Query × Digest) × List Tag`: left requests run
`leftH req` against the association-list cache without modifying the direct-query tag log, while
right requests evaluate `memoize dist q` and prepend `tag q` to the log. -/
noncomputable def twoChannelLogHandler
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans) :
    (q : Req ⊕ Query) → StateT (List (Query × Digest) × List Tag) PMF
      (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q)
  | .inl req => fun (cache, log) =>
      (leftH req cache).map fun (ans, cache') => (ans, (cache', log))
  | .inr q => fun (cache, log) =>
      (memoize dist q cache).map fun (c, cache') => (c, (cache', tag q :: log))

/-- Left-channel transition equation for `twoChannelLogHandler`. -/
@[simp] theorem twoChannelLogHandler_inl
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans)
    (req : Req) (cache : List (Query × Digest)) (log : List Tag) :
    twoChannelLogHandler dist tag leftH (.inl req) (cache, log) =
      (leftH req cache).map fun (ans, cache') => (ans, (cache', log)) := by
  rfl

/-- Right-channel transition equation for `twoChannelLogHandler`. -/
@[simp] theorem twoChannelLogHandler_inr
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans)
    (q : Query) (cache : List (Query × Digest)) (log : List Tag) :
    twoChannelLogHandler dist tag leftH (.inr q) (cache, log) =
      (memoize dist q cache).map fun (c, cache') => (c, (cache', tag q :: log)) := by
  rfl

/-- Forgetting the direct-query tag log of `twoChannelLogHandler` recovers any two-channel handler
`fullH` whose left channel is `leftH` and right channel is `memoize dist`. -/
private theorem runWith_twoChannelLogHandler_map_fst
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (fullH : (q : Req ⊕ Query) → StateT (List (Query × Digest)) PMF
      (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q))
    {leftH : Req → StateT (List (Query × Digest)) PMF Ans}
    (hleft : ∀ req, fullH (.inl req) = leftH req)
    (hright : ∀ q, fullH (.inr q) = memoize dist q)
    (prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α)
    (cache : List (Query × Digest)) (log : List Tag) :
    (ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) prog (cache, log)).map
        (Prod.map id Prod.fst) =
      ProbOracleComp.runWith fullH prog cache :=
  ProbOracleComp.runWith_map_state _ _ Prod.fst
    (fun req ⟨s, l⟩ => by
      rcases req with req | q <;>
        simp only [twoChannelLogHandler_inl, twoChannelLogHandler_inr, hleft, hright] <;>
        exact (PMF.map_comp _ _ _).trans (PMF.map_id _))
    prog (cache, log)

/-- Mapping the cache of `memoize dist q` by `f` commutes with `memoize` whenever `f` preserves
`lookup q` and commutes with prepending `(q, c)` on a cache miss. -/
private theorem memoize_map_cache_of_lookup
    (dist : Query → PMF Digest) (f : List (Query × Digest) → List (Query × Digest))
    (q : Query) (cache : List (Query × Digest))
    (hlk : (f cache).lookup q = cache.lookup q)
    (hcons : cache.lookup q = none → ∀ c, f ((q, c) :: cache) = (q, c) :: f cache) :
    (memoize dist q cache).map (Prod.map id f) = memoize dist q (f cache) := by
  cases h : cache.lookup q with
  | some v =>
    simp [memoize_of_some _ _ _ _ h, memoize_of_some _ _ _ _ (hlk.trans h),
      PMF.monad_pure_eq_pure]
  | none =>
    simp [memoize_of_none _ _ _ h, memoize_of_none _ _ _ (hlk.trans h),
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, hcons h]

/-- Flagged real step wrapping `leftH`: returns `c₁` and latches `true` whenever a direct `.inr q`
query hits an unassigned target key `q₀`, otherwise evaluates `memoize dist q`. -/
private noncomputable def twoChannelRealStep
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans)
    (q₀ : Query) (c₁ : Digest) :
    (q : Req ⊕ Query) → List (Query × Digest) × List Tag →
      PMF ((((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q) ×
        ((List (Query × Digest) × List Tag) × Bool))
  | .inl req, (cache, log) =>
      (leftH req cache).map fun (ans, cache') => (ans, ((cache', log), false))
  | .inr q, (cache, log) =>
      if decide (q = q₀ ∧ cache.lookup q₀ = none) then
        PMF.pure (c₁, ((cache, tag q :: log), true))
      else
        (memoize dist q cache).map fun (c, cache') => (c, ((cache', tag q :: log), false))

/-- Flagged ideal step with the same `(reply, (cache', log'))` marginal as
`twoChannelLogHandler dist tag leftH`, latching `true` on the first direct `.inr q₀` miss. -/
private noncomputable def twoChannelIdealStep
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans) (q₀ : Query) :
    (q : Req ⊕ Query) → List (Query × Digest) × List Tag →
      PMF ((((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q) ×
        ((List (Query × Digest) × List Tag) × Bool))
  | .inl req, (cache, log) =>
      (leftH req cache).map fun (ans, cache') => (ans, ((cache', log), false))
  | .inr q, (cache, log) =>
      (memoize dist q cache).map fun (c, cache') =>
        (c, ((cache', tag q :: log), decide (q = q₀ ∧ cache.lookup q₀ = none)))

/-- Appending `[(q₀, c₁)]` to the cache of `withBadFlag (twoChannelRealStep ...)` recovers
`ProbOracleComp.runWith fullH prog [(q₀, c₁)]` whenever `fullH (.inl ·)` commutes with appending
`[(q₀, c₁)]`. -/
private theorem twoChannelRealStep_map_cache
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (fullH : (q : Req ⊕ Query) → StateT (List (Query × Digest)) PMF
      (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q))
    (hright : ∀ q, fullH (.inr q) = memoize dist q)
    (q₀ : Query) (c₁ : Digest)
    (hleft_append : ∀ req cache,
      (fullH (.inl req) cache).map (Prod.map id (· ++ [(q₀, c₁)])) =
        fullH (.inl req) (cache ++ [(q₀, c₁)]))
    (prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α) :
    (ProbOracleComp.runWith
        (OracleComp.withBadFlag
          (twoChannelRealStep (Ans := Ans) dist tag (fun req => fullH (.inl req)) q₀ c₁))
        prog (([], []), false)).map (Prod.map id fun ((cache, _), _) => cache ++ [(q₀, c₁)]) =
      ProbOracleComp.runWith fullH prog [(q₀, c₁)] := by
  refine ProbOracleComp.runWith_map_state _ _
    (fun st : (List (Query × Digest) × List Tag) × Bool =>
      match st with | ((cache, _), _) => cache ++ [(q₀, c₁)])
    (fun req ⟨⟨cache, _⟩, _⟩ => ?_) prog (([], []), false)
  rcases req with req | q
  · dsimp only [OracleComp.withBadFlag, twoChannelRealStep]
    simp only [PMF.map_comp]
    exact hleft_append req cache
  · dsimp only [OracleComp.withBadFlag, twoChannelRealStep]
    simp only [hright, PMF.map_comp]
    cases h : decide (q = q₀ ∧ cache.lookup q₀ = none)
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
      refine memoize_map_cache_of_lookup dist (· ++ [(q₀, c₁)]) q cache ?_ fun _ _ => rfl
      cases hlk : cache.lookup q with
      | some _ => simp [List.lookup_append, hlk]
      | none => simp [List.lookup_append, List.lookup_cons, hlk,
          beq_eq_false_iff_ne.mpr fun e : q = q₀ => of_decide_eq_false h ⟨e, e ▸ hlk⟩]
    · have hlk : (cache ++ [(q₀, c₁)]).lookup q = some c₁ := by
        simp [List.lookup_append, (of_decide_eq_true h).1, (of_decide_eq_true h).2]
      simp [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure]

/-- Direct right-channel queries logged by `twoChannelLogHandler` are bounded by any external cost
budget `Qro` charging at least `1` per `.inr` query. -/
private theorem twoChannelLogHandler_length_le
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans)
    {rightCost : Req ⊕ Query → ℕ} (hrc : ∀ q, 1 ≤ rightCost (.inr q))
    {prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α} {Qro : ℕ}
    (hQro : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) rightCost) prog Qro) :
    ∀ out cache roTags,
      (out, (cache, roTags)) ∈
        (ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) prog ([], [])).support →
      roTags.length ≤ Qro := fun out cache roTags hy => by
  simpa using ProbOracleComp.IsCostBounded.measure_runWith_le hQro
    (twoChannelLogHandler dist tag leftH) (fun (_, log) => log.length)
    (fun req ⟨s, log⟩ _ ⟨s', log'⟩ hstep => by
      rcases req with req | q <;>
        simp only [twoChannelLogHandler_inl, twoChannelLogHandler_inr, PMF.mem_support_map_iff,
          Prod.mk.injEq] at hstep <;>
        rcases hstep with ⟨⟨_, _⟩, -, -, rfl, rfl⟩
      · exact Nat.le_add_right _ _
      · exact Nat.add_le_add_left (hrc q) _) hy

/-- Every cache entry written by `twoChannelLogHandler dist tag leftH` starting from `([], [])`
either satisfies `leftPred` (when `leftH` only adds `leftPred` entries) or has its `tag` recorded
in `roTags`. -/
private theorem twoChannelLogHandler_cache_inv
    (dist : Query → PMF Digest) (tag : Query → Tag) (leftPred : Query → Prop)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans)
    (hleft : ∀ req cache ans cache', (ans, cache') ∈ (leftH req cache).support →
      ∀ e ∈ cache', e ∈ cache ∨ leftPred e.1)
    (prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α)
    {out : α} {cache : List (Query × Digest)} {roTags : List Tag}
    (hy : (out, (cache, roTags)) ∈
      (ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) prog ([], [])).support) :
    ∀ e ∈ cache, leftPred e.1 ∨ tag e.1 ∈ roTags :=
  ProbOracleComp.runWith_invariant (twoChannelLogHandler dist tag leftH)
    (fun (cache, roTags) => ∀ e ∈ cache, leftPred e.1 ∨ tag e.1 ∈ roTags)
    (fun req ⟨s, _⟩ hs _ ⟨_, _⟩ hstep => by
      rcases req with req | q <;>
        simp only [twoChannelLogHandler_inl, twoChannelLogHandler_inr, PMF.mem_support_map_iff,
          Prod.mk.injEq] at hstep <;>
        obtain ⟨⟨r, s₁⟩, hr, -, rfl, rfl⟩ := hstep
      · exact fun e he => (hleft req s r s₁ hr e he).elim (hs e) Or.inl
      · rcases (mem_support_memoize_iff dist q s (r, s₁)).mp hr with ⟨-, hs₁⟩ | ⟨-, -, hs₁⟩
        · exact fun e he => (hs e (hs₁ ▸ he)).imp_right (List.mem_cons_of_mem _)
        · exact fun e he => (List.mem_cons.mp (show e ∈ (q, r) :: s from hs₁ ▸ he)).elim
            (fun h => h.symm ▸ Or.inr List.mem_cons_self)
            (fun h => (hs e h).imp_right (List.mem_cons_of_mem _)))
    prog ([], []) (fun _ h => nomatch h) out (cache, roTags) hy

/-- `withBadFlag (twoChannelRealStep ...)` and `withBadFlag (twoChannelIdealStep ...)` are
`IdenticalUntilBad` with respect to `OracleComp.FlagBad`. -/
private theorem twoChannel_identicalUntilBad
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans)
    (q₀ : Query) (c₁ : Digest) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (twoChannelRealStep dist tag leftH q₀ c₁))
      (OracleComp.withBadFlag (twoChannelIdealStep dist tag leftH q₀))
      OracleComp.FlagBad :=
  ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun req ⟨cache, _⟩ _ _ => by
    rcases req with _ | q
    · rfl
    · dsimp only [twoChannelRealStep, twoChannelIdealStep]
      cases decide (q = q₀ ∧ cache.lookup q₀ = none) <;> simp [PMF.pure_apply, PMF.map_apply]

/-- Whenever `FlagBad` holds after running `withBadFlag (twoChannelIdealStep ...)` from
`(([], []), false)`, `tag q₀` belongs to `roTags`. -/
private theorem twoChannelIdealStep_bad_mem
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans) (q₀ : Query)
    (prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α)
    {out : α} {cache : List (Query × Digest)} {roTags : List Tag} {b : Bool}
    (hy : (out, ((cache, roTags), b)) ∈ (ProbOracleComp.runWith
        (OracleComp.withBadFlag (twoChannelIdealStep dist tag leftH q₀)) prog
        (([], []), false)).support) :
    OracleComp.FlagBad ((cache, roTags), b) → tag q₀ ∈ roTags :=
  ProbOracleComp.runWith_invariant _ (fun ((_, roTags), b) => b = true → tag q₀ ∈ roTags)
    (fun req ⟨⟨cache, _⟩, _⟩ hs _ ⟨⟨_, _⟩, _⟩ hstep => by
      rcases req with _ | q <;>
        dsimp only [OracleComp.withBadFlag, twoChannelIdealStep] at hstep <;>
        simp only [PMF.map_comp, PMF.mem_support_map_iff, Function.comp_def] at hstep <;>
        rcases hstep with ⟨⟨_, _⟩, -, -, ⟨-, rfl⟩, rfl⟩
      · simpa using hs
      · exact fun hb => (Bool.or_eq_true_iff.mp hb).elim
          (fun hb => List.mem_cons_of_mem _ (hs hb))
          (fun hhit => congrArg tag (of_decide_eq_true hhit).1 ▸ List.mem_cons_self))
    prog (([], []), false) (fun h => Bool.noConfusion h) out ((cache, roTags), b) hy

/-- Ideal-world win bound under `twoChannelLogHandler`: whenever `m ∉ roTags`, every query `q` with
`¬ leftPred q` and `tag q = m` misses `cache`, so any continuation `finish` bounded by `ε` on fresh
target queries succeeds with probability at most `Pr[m ∈ roTags] + ε`. -/
private theorem twoChannelLog_ideal_le
    (dist : Query → PMF Digest) (tag : Query → Tag) (leftPred : Query → Prop) (m : Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans)
    (hleft : ∀ req cache ans cache', (ans, cache') ∈ (leftH req cache).support →
      ∀ e ∈ cache', e ∈ cache ∨ leftPred e.1)
    (finish : α × List (Query × Digest) → PMF Bool) {ε : ℝ≥0∞}
    (hfinish : ∀ out cache,
      (∀ q, ¬ leftPred q → tag q = m → cache.lookup q = none) →
      finish (out, cache) true ≤ ε)
    (prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α) :
    ((ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) prog ([], [])).bind
        fun (out, (cache, _)) => finish (out, cache)) true ≤
      (ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) prog ([], [])).toOuterMeasure
        (Set.ofPred fun (_, (_, roTags)) => m ∈ roTags) + ε := by
  classical
  let μ := ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) prog ([], [])
  have hg : (μ.bind fun (_, (_, roTags)) => PMF.pure (decide (m ∈ roTags))) true =
      μ.toOuterMeasure (Set.ofPred fun (_, (_, roTags)) => m ∈ roTags) := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun ⟨_, _, roTags⟩ => ?_
    by_cases hm : m ∈ roTags <;> simp [Set.indicator, hm]
  rw [← hg]
  refine Probability.PMF.bind_apply_le_add_const_on_support μ true fun ⟨out, cache, roTags⟩ hy => ?_
  by_cases hhit : m ∈ roTags
  · exact (PMF.coe_le_one _ _).trans (by simp [hhit])
  · simp only [hhit, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
    refine hfinish out cache fun q hnp htag =>
      List.lookup_eq_none_iff.mpr fun e he => bne_iff_ne.mpr fun hqe => ?_
    rcases twoChannelLogHandler_cache_inv dist tag leftPred leftH hleft prog hy e he with
      hlp | hmem
    · exact hnp (hqe ▸ hlp)
    · exact hhit (htag ▸ hqe ▸ hmem)

/-- Unprogrammed empty-cache win bound for a two-channel handler `fullH`: starting from `[]`,
`((ProbOracleComp.runWith fullH prog []).bind finish) true` is at most `Pr[m ∈ roTags] + ε`. -/
private theorem twoChannelUnprogrammed_nil_le
    (dist : Query → PMF Digest) (tag : Query → Tag) (leftPred : Query → Prop) (m : Tag)
    (fullH : (q : Req ⊕ Query) → StateT (List (Query × Digest)) PMF
      (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q))
    (hright : ∀ q, fullH (.inr q) = memoize dist q)
    (hleft : ∀ req cache ans cache', (ans, cache') ∈ (fullH (.inl req) cache).support →
      ∀ e ∈ cache', e ∈ cache ∨ leftPred e.1)
    (finish : α × List (Query × Digest) → PMF Bool) {ε : ℝ≥0∞}
    (hfinish : ∀ out cache',
      (∀ q, ¬ leftPred q → tag q = m → cache'.lookup q = none) →
      finish (out, cache') true ≤ ε)
    (prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α) :
    ((ProbOracleComp.runWith fullH prog []).bind finish) true ≤
      (ProbOracleComp.runWith
          (twoChannelLogHandler (Ans := Ans) dist tag (fun req => fullH (.inl req)))
          prog ([], [])).toOuterMeasure
        (Set.ofPred fun (_, (_, roTags)) => m ∈ roTags) + ε := by
  rw [← runWith_twoChannelLogHandler_map_fst (Ans := Ans) dist tag fullH (fun _ => rfl) hright prog
    [] [], PMF.bind_map]
  exact twoChannelLog_ideal_le (Ans := Ans) dist tag leftPred m (fun req => fullH (.inl req)) hleft
    finish hfinish prog

/-- Single-point append-unprogramming bound: for an overwrite-style two-channel handler `fullH`
whose left channel commutes with appending `[(q₀, c₁)]` and only writes `leftPred` keys (with
`leftPred q₀`), pre-seeding `[(q₀, c₁)]` yields win probability at most
`2 * Pr[tag q₀ ∈ roTags] + ε`. -/
theorem twoChannelUnprogram_append_le
    (dist : Query → PMF Digest) (tag : Query → Tag) (leftPred : Query → Prop)
    (q₀ : Query) (hq₀ : leftPred q₀) (c₁ : Digest)
    (fullH : (q : Req ⊕ Query) → StateT (List (Query × Digest)) PMF
      (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q))
    (hright : ∀ q, fullH (.inr q) = memoize dist q)
    (hleft : ∀ req cache ans cache', (ans, cache') ∈ (fullH (.inl req) cache).support →
      ∀ e ∈ cache', e ∈ cache ∨ leftPred e.1)
    (hleft_append : ∀ req cache,
      (fullH (.inl req) cache).map (Prod.map id (· ++ [(q₀, c₁)])) =
        fullH (.inl req) (cache ++ [(q₀, c₁)]))
    (finish : α × List (Query × Digest) → PMF Bool) {ε : ℝ≥0∞}
    (hfinish : ∀ out cache',
      (∀ q, ¬ leftPred q → tag q = tag q₀ → cache'.lookup q = none) →
      finish (out, cache') true ≤ ε)
    (prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α) :
    ((ProbOracleComp.runWith fullH prog [(q₀, c₁)]).bind finish) true ≤
      (2 : ℝ≥0∞) * (ProbOracleComp.runWith
          (twoChannelLogHandler (Ans := Ans) dist tag (fun req => fullH (.inl req))) prog
          ([], [])).toOuterMeasure
        (Set.ofPred fun (_, (_, roTags)) => tag q₀ ∈ roTags) + ε := by
  let leftH : Req → StateT (List (Query × Digest)) PMF Ans := fun req => fullH (.inl req)
  let μLog := ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) prog ([], [])
  let μI := ProbOracleComp.runWith
    (OracleComp.withBadFlag (twoChannelIdealStep dist tag leftH q₀)) prog (([], []), false)
  let cont : α × ((List (Query × Digest) × List Tag) × Bool) → PMF Bool :=
    fun (out, ((cache, _), _)) => finish (out, cache ++ [(q₀, c₁)])
  have hIUB := twoChannel_identicalUntilBad dist tag leftH q₀ c₁
  have hdrop : μI.map (Prod.map id Prod.fst) = μLog := ProbOracleComp.runWith_withBadFlag_map_fst
    (twoChannelIdealStep dist tag leftH q₀) (twoChannelLogHandler dist tag leftH)
    (fun req ⟨_, _⟩ => by cases req <;> simp [twoChannelIdealStep, PMF.map_comp, Function.comp_def])
    prog ([], []) false
  have hbad_le : (ProbOracleComp.runWith (OracleComp.withBadFlag
        (twoChannelRealStep dist tag leftH q₀ c₁)) prog (([], []), false)).toOuterMeasure
        {r | OracleComp.FlagBad r.2} ≤
      μLog.toOuterMeasure (Set.ofPred fun (_, (_, roTags)) => tag q₀ ∈ roTags) := by
    rw [hIUB.bad_eq, ← hdrop, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
      PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun ⟨out, ⟨cache, roTags⟩, b⟩ => ?_
    by_cases hy : (out, ((cache, roTags), b)) ∈ μI.support
    · by_cases hb : OracleComp.FlagBad ((cache, roTags), b)
      · simp [Set.indicator, ite_eq_left hb, μI,
          twoChannelIdealStep_bad_mem dist tag leftH q₀ prog hy hb]
      · simp [Set.indicator, hb]
    · simp [Set.indicator, (PMF.apply_eq_zero_iff _ _).mpr hy, μI]
  have hcont : μI.bind cont =
      μLog.bind fun (out, (cache, _)) => finish (out, cache ++ [(q₀, c₁)]) := by
    rw [← hdrop, PMF.bind_map]
    rfl
  have hideal := (congrArg (· true) hcont).trans_le
    (twoChannelLog_ideal_le dist tag leftPred (tag q₀) leftH hleft
      (fun (out, cache) => finish (out, cache ++ [(q₀, c₁)]))
      (fun out cache hnone => hfinish out _ fun q hnp htag => by
        simp [List.lookup_append, List.lookup_cons, hnone q hnp htag,
          beq_eq_false_iff_ne.mpr fun e : q = q₀ => hnp (e ▸ hq₀)]) prog)
  rw [← twoChannelRealStep_map_cache (Ans := Ans) dist tag fullH hright q₀ c₁ hleft_append prog,
    PMF.bind_map]
  exact ((hIUB.bind_apply_le prog (([], []), false) cont true).trans
    (add_le_add hideal hbad_le)).trans_eq (by rw [two_mul, add_right_comm])

/-- The sum of single-tag query-hit probabilities under `twoChannelLogHandler` is bounded by any
external right-channel query budget `Qro` charging at least `1` per `.inr` query. -/
private theorem twoChannelLog_hit_tsum_le
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans)
    {rightCost : Req ⊕ Query → ℕ} (hrc : ∀ q, 1 ≤ rightCost (.inr q))
    {prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α} {Qro : ℕ}
    (hQro : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) rightCost) prog Qro) :
    ∑' m : Tag, (ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) prog
        ([], [])).toOuterMeasure
      (Set.ofPred fun (_, (_, roTags)) => m ∈ roTags) ≤ (Qro : ℝ≥0∞) := by
  classical
  let μ := ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) prog ([], [])
  simp_rw [PMF.toOuterMeasure_apply]
  rw [tsum_comm]
  refine (tsum_le_tsum (g := fun y => μ y * (Qro : ℝ≥0∞)) fun ⟨out, cache, roTags⟩ => ?_).trans
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  by_cases hy : (out, (cache, roTags)) ∈ μ.support
  · rw [tsum_eq_sum (s := roTags.toFinset) fun m hm => by
        simp [Set.indicator, List.mem_toFinset.not.mp hm],
      Finset.sum_congr rfl (g := fun _ => μ (out, (cache, roTags))) fun m hm => by
        simp [Set.indicator, List.mem_toFinset.mp hm, μ],
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr <|
      (List.toFinset_card_le _).trans
        (twoChannelLogHandler_length_le dist tag leftH hrc hQro _ _ _ hy)) zero_le
  · simp [Set.indicator, (PMF.apply_eq_zero_iff _ _).mpr hy, μ]

/-- Averaging any pointwise `k * Pr[m ∈ roTags] + ε` bound over `(m, aux) ← D` under statistical
conditional min-entropy `∀ aux m, D (m, aux) ≤ δ * (D.map Prod.snd) aux` and right-channel query
budget `Qro` yields at most `k * Qro * δ + ε`. -/
theorem twoChannelLog_avg_condMinEnt_le {Aux : Type}
    (dist : Query → PMF Digest) (tag : Query → Tag)
    (leftH : Req → StateT (List (Query × Digest)) PMF Ans)
    (D : PMF (Tag × Aux)) {δ : ℝ≥0∞}
    (hD : ∀ aux m, D (m, aux) ≤ δ * (D.map Prod.snd) aux)
    {rightCost : Req ⊕ Query → ℕ} (hrc : ∀ q, 1 ≤ rightCost (.inr q))
    {prog : Aux → ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α} {Qro : ℕ}
    (hQro : ∀ aux, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) rightCost) (prog aux) Qro)
    (k ε : ℝ≥0∞) (f : Tag → Aux → ℝ≥0∞)
    (hf : ∀ m aux, f m aux ≤
      k * (ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) (prog aux)
          ([], [])).toOuterMeasure
        (Set.ofPred fun (_, (_, roTags)) => m ∈ roTags) + ε) :
    ∑' p : Tag × Aux, D p * f p.1 p.2 ≤ k * (Qro : ℝ≥0∞) * δ + ε := by
  let logRun aux := ProbOracleComp.runWith (twoChannelLogHandler dist tag leftH) (prog aux) ([], [])
  calc ∑' p : Tag × Aux, D p * f p.1 p.2
      ≤ ∑' p : Tag × Aux, D p * (k * (logRun p.2).toOuterMeasure
          (Set.ofPred fun (_, (_, roTags)) => p.1 ∈ roTags) + ε) :=
        tsum_le_tsum fun ⟨m, aux⟩ => mul_le_mul_of_nonneg_left (hf m aux) zero_le
    _ = k * (∑' aux : Aux, ∑' m : Tag, D (m, aux) * (logRun aux).toOuterMeasure
          (Set.ofPred fun (_, (_, roTags)) => m ∈ roTags)) + ε := by
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          ← mul_assoc, mul_comm _ k, mul_assoc, ENNReal.tsum_mul_left]
        rw [tsum_prod', tsum_comm]
    _ ≤ k * (Qro : ℝ≥0∞) * δ + ε := by
        rw [mul_assoc]
        gcongr
        refine (tsum_le_tsum fun aux => (tsum_le_tsum fun m =>
          mul_le_mul_of_nonneg_right (hD aux m) zero_le).trans ?_).trans_eq
          (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe (D.map Prod.snd), one_mul, mul_comm])
        simp_rw [mul_assoc, ENNReal.tsum_mul_left]
        rw [mul_comm δ, mul_assoc, mul_comm _ δ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (twoChannelLog_hit_tsum_le dist tag leftH hrc (hQro aux)) zero_le) zero_le

/-- Averaging an unprogrammed empty-cache two-channel execution over `(m, aux) ← D` and an
`m`-independent coin draw `s ← coins` yields win probability at most `Qro * δ + ε` under
statistical conditional min-entropy `Pr[m | aux] ≤ δ` and direct right-channel budget `Qro`. -/
private theorem twoChannelBind_unprogrammed_nil_le {Aux Coins : Type}
    (dist : Query → PMF Digest) (tag : Query → Tag) (leftPred : Query → Prop)
    (D : PMF (Tag × Aux)) {δ : ℝ≥0∞}
    (hD : ∀ aux m, D (m, aux) ≤ δ * (D.map Prod.snd) aux)
    (coins : PMF Coins)
    (fullH : (q : Req ⊕ Query) → StateT (List (Query × Digest)) PMF
      (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q))
    (hright : ∀ q, fullH (.inr q) = memoize dist q)
    (hleft : ∀ req cache ans cache', (ans, cache') ∈ (fullH (.inl req) cache).support →
      ∀ e ∈ cache', e ∈ cache ∨ leftPred e.1)
    {rightCost : Req ⊕ Query → ℕ} (hrc : ∀ q, 1 ≤ rightCost (.inr q))
    {prog : Coins → Aux → ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α}
    {Qro : ℕ}
    (hQro : ∀ s aux, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) rightCost) (prog s aux) Qro)
    (finish : Tag → α × List (Query × Digest) → PMF Bool) {ε : ℝ≥0∞}
    (hfinish : ∀ m out cache',
      (∀ q, ¬ leftPred q → tag q = m → cache'.lookup q = none) →
      finish m (out, cache') true ≤ ε) :
    (D.bind fun p =>
      coins.bind fun s =>
        (ProbOracleComp.runWith fullH (prog s p.2) []).bind (finish p.1)) true ≤
      (Qro : ℝ≥0∞) * δ + ε := by
  refine (congrArg (· true) (PMF.bind_comm D coins _)).trans_le <|
    Probability.PMF.bind_apply_le_on_support coins fun s _ => ?_
  rw [PMF.bind_apply, ← one_mul (Qro : ℝ≥0∞)]
  exact twoChannelLog_avg_condMinEnt_le (Ans := Ans) dist tag (fun req => fullH (.inl req)) D hD
    hrc (hQro s) 1 ε
    (fun m aux => ((ProbOracleComp.runWith fullH (prog s aux) []).bind (finish m)) true)
    fun m aux => by
      rw [one_mul]
      exact twoChannelUnprogrammed_nil_le (Ans := Ans) dist tag leftPred m fullH hright hleft
        (finish m) (hfinish m) (prog s aux)

/-- Averaging a single-point programmed two-channel execution over `(m, aux) ← D`,
`c₁ ← dist₀`, and `s ← coins` after a `CloseTo` hop of cost `err` from `realH` to an
overwrite-style handler `simH` yields win probability at most `2 * Qro * δ + err + ε`. -/
private theorem twoChannelBind_unprogram_append_le {Aux Coins : Type}
    (dist : Query → PMF Digest) (tag : Query → Tag) (leftPred : Query → Prop)
    (D : PMF (Tag × Aux)) {δ : ℝ≥0∞}
    (hD : ∀ aux m, D (m, aux) ≤ δ * (D.map Prod.snd) aux)
    (dist₀ : PMF Digest) (coins : PMF Coins)
    (pt : Tag → Digest → Coins → Query)
    (hpt_pred : ∀ m c₁ s, leftPred (pt m c₁ s))
    (hpt_tag : ∀ m c₁ s, tag (pt m c₁ s) = m)
    (realH simH : (q : Req ⊕ Query) → StateT (List (Query × Digest)) PMF
      (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q))
    (hright : ∀ q, simH (.inr q) = memoize dist q)
    (hleft : ∀ req cache ans cache', (ans, cache') ∈ (simH (.inl req) cache).support →
      ∀ e ∈ cache', e ∈ cache ∨ leftPred e.1)
    (hleft_append : ∀ req cache q₀ c₁,
      (simH (.inl req) cache).map (Prod.map id (· ++ [(q₀, c₁)])) =
        simH (.inl req) (cache ++ [(q₀, c₁)]))
    {rightCost : Req ⊕ Query → ℕ} (hrc : ∀ q, 1 ≤ rightCost (.inr q))
    {prog : Coins → Digest → Aux →
      ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α}
    {Qro : ℕ}
    (hQro : ∀ s c₁ aux,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) rightCost) (prog s c₁ aux) Qro)
    {err : ℝ≥0∞}
    (hhop : ∀ m aux c₁ s,
      CloseTo (ProbOracleComp.runWith realH (prog s c₁ aux) [(pt m c₁ s, c₁)])
        (ProbOracleComp.runWith simH (prog s c₁ aux) [(pt m c₁ s, c₁)]) err)
    (finish : Tag → α × List (Query × Digest) → PMF Bool) {ε : ℝ≥0∞}
    (hfinish : ∀ m out cache',
      (∀ q, ¬ leftPred q → tag q = m → cache'.lookup q = none) →
      finish m (out, cache') true ≤ ε) :
    (D.bind fun p =>
      dist₀.bind fun c₁ =>
        coins.bind fun s =>
          (ProbOracleComp.runWith realH (prog s c₁ p.2) [(pt p.1 c₁ s, c₁)]).bind
            (finish p.1)) true ≤
      2 * (Qro : ℝ≥0∞) * δ + err + ε := by
  refine ((Probability.PMF.bind_apply_le_add_const_on_support D true
    (g := fun p => dist₀.bind fun c₁ => coins.bind fun s =>
      (ProbOracleComp.runWith simH (prog s c₁ p.2) [(pt p.1 c₁ s, c₁)]).bind (finish p.1))
    (c := err) fun ⟨m, aux⟩ _ =>
      Probability.PMF.bind_apply_le_add_const_on_support dist₀ true fun c₁ _ =>
        Probability.PMF.bind_apply_le_add_const_on_support coins true fun s _ => by
          simpa only [PMF.toOuterMeasure_apply_singleton] using
            (hhop m aux c₁ s).bind_left (finish m) {true}).trans ?_).trans_eq
    (by rw [add_right_comm])
  refine add_le_add_left ((congrArg (· true) (PMF.bind_comm D dist₀ _)).trans_le <|
    Probability.PMF.bind_apply_le_on_support dist₀ fun c₁ _ =>
      (congrArg (· true) (PMF.bind_comm D coins _)).trans_le <|
        Probability.PMF.bind_apply_le_on_support coins fun s _ => ?_) err
  rw [PMF.bind_apply]
  exact twoChannelLog_avg_condMinEnt_le (Ans := Ans) dist tag (fun req => simH (.inl req)) D hD
    hrc (hQro s c₁) 2 ε
    (fun m aux => ((ProbOracleComp.runWith simH (prog s c₁ aux) [(pt m c₁ s, c₁)]).bind
      (finish m)) true)
    fun m aux => by
      simpa only [hpt_tag m c₁ s] using
        twoChannelUnprogram_append_le (Ans := Ans) dist tag leftPred (pt m c₁ s) (hpt_pred m c₁ s)
          c₁ simH hright hleft (fun req cache => hleft_append req cache _ _) (finish m)
          (by simpa only [hpt_tag m c₁ s] using hfinish m) (prog s c₁ aux)

/-- Stateless two-channel lazy programming handler: left requests draw `r ← samplePre req`,
query `memoize (fun _ => dist) (point req r)`, and return `reply req r c`; right requests evaluate
`memoize (fun _ => dist) q`. -/
noncomputable def twoChannelLazyHandler {Coins : Type}
    (dist : PMF Digest) (samplePre : Req → PMF Coins)
    (point : Req → Coins → Query) (reply : Req → Coins → Digest → Ans) :
    (q : Req ⊕ Query) → StateT (List (Query × Digest)) PMF
      (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q)
  | .inl req => fun cache =>
      (samplePre req).bind fun r =>
        (memoize (fun _ => dist) (point req r) cache).map fun (c, cache') =>
          (reply req r c, cache')
  | .inr q => memoize (fun _ => dist) q

/-- Left-channel transition equation for `twoChannelLazyHandler`. -/
@[simp] theorem twoChannelLazyHandler_inl {Coins : Type}
    (dist : PMF Digest) (samplePre : Req → PMF Coins)
    (point : Req → Coins → Query) (reply : Req → Coins → Digest → Ans)
    (req : Req) (cache : List (Query × Digest)) :
    twoChannelLazyHandler dist samplePre point reply (.inl req) cache =
      (samplePre req).bind fun r =>
        (memoize (fun _ => dist) (point req r) cache).map fun (c, cache') =>
          (reply req r c, cache') := by
  rfl

/-- Right-channel transition equation for `twoChannelLazyHandler`. -/
@[simp] theorem twoChannelLazyHandler_inr {Coins : Type}
    (dist : PMF Digest) (samplePre : Req → PMF Coins)
    (point : Req → Coins → Query) (reply : Req → Coins → Digest → Ans)
    (q : Query) (cache : List (Query × Digest)) :
    twoChannelLazyHandler dist samplePre point reply (.inr q) cache =
      memoize (fun _ => dist) q cache := by
  rfl

/-- Stateless two-channel fresh-overwrite programming handler: left requests draw
`r ← samplePre req` and `c ← dist` independently and prepend `(point req r, c)` to the cache;
right requests evaluate `memoize (fun _ => dist) q`. -/
private noncomputable def twoChannelOverwriteHandler {Coins : Type}
    (dist : PMF Digest) (samplePre : Req → PMF Coins)
    (point : Req → Coins → Query) (reply : Req → Coins → Digest → Ans) :
    (q : Req ⊕ Query) → StateT (List (Query × Digest)) PMF
      (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) q)
  | .inl req => fun cache =>
      (samplePre req).bind fun r =>
        dist.map fun c => (reply req r c, (point req r, c) :: cache)
  | .inr q => memoize (fun _ => dist) q

/-- Every cache entry written by `twoChannelLazyHandler` on `.inl req` either already belonged to
`cache` or satisfies `leftPred` whenever `∀ req r, leftPred (point req r)`. -/
private theorem twoChannelLazyHandler_cache_step {Coins : Type}
    (dist : PMF Digest) (leftPred : Query → Prop) (samplePre : Req → PMF Coins)
    (point : Req → Coins → Query) (hpoint : ∀ req r, leftPred (point req r))
    (reply : Req → Coins → Digest → Ans)
    (req : Req) (cache : List (Query × Digest)) (ans : Ans) (cache' : List (Query × Digest))
    (h : (ans, cache') ∈
      (twoChannelLazyHandler dist samplePre point reply (.inl req) cache).support) :
    ∀ e ∈ cache', e ∈ cache ∨ leftPred e.1 := by
  simp only [twoChannelLazyHandler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    Prod.mk.injEq] at h
  obtain ⟨r, -, ⟨ch, s₁⟩, hc, -, rfl⟩ := h
  rcases (mem_support_memoize_iff _ (point req r) cache (ch, s₁)).mp hc
    with ⟨-, hc₁⟩ | ⟨-, -, hc₁⟩
  · exact fun _ he => Or.inl (hc₁ ▸ he)
  · exact fun e he =>
      (List.mem_cons.mp (show e ∈ (point req r, ch) :: cache from hc₁ ▸ he)).elim
        (fun h0 => Or.inr (h0.symm ▸ hpoint req r)) Or.inl

/-- Every cache entry written by `twoChannelOverwriteHandler` on `.inl req` either already belonged
to `cache` or satisfies `leftPred` whenever `∀ req r, leftPred (point req r)`. -/
private theorem twoChannelOverwriteHandler_cache_step {Coins : Type}
    (dist : PMF Digest) (leftPred : Query → Prop) (samplePre : Req → PMF Coins)
    (point : Req → Coins → Query) (hpoint : ∀ req r, leftPred (point req r))
    (reply : Req → Coins → Digest → Ans)
    (req : Req) (cache : List (Query × Digest)) (ans : Ans) (cache' : List (Query × Digest))
    (h : (ans, cache') ∈
      (twoChannelOverwriteHandler dist samplePre point reply (.inl req) cache).support) :
    ∀ e ∈ cache', e ∈ cache ∨ leftPred e.1 := by
  simp only [twoChannelOverwriteHandler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    Prod.mk.injEq] at h
  obtain ⟨r, -, _, -, -, rfl⟩ := h
  exact fun e he => (List.mem_cons.mp he).elim
    (fun h0 => Or.inr (h0.symm ▸ hpoint req r)) Or.inl

/-- `twoChannelOverwriteHandler` commutes on `.inl req` with appending any suffix `tail` to the
association-list cache. -/
private theorem twoChannelOverwriteHandler_append {Coins : Type}
    (dist : PMF Digest) (samplePre : Req → PMF Coins)
    (point : Req → Coins → Query) (reply : Req → Coins → Digest → Ans)
    (req : Req) (cache tail : List (Query × Digest)) :
    (twoChannelOverwriteHandler dist samplePre point reply (.inl req) cache).map
        (Prod.map id (· ++ tail)) =
      twoChannelOverwriteHandler dist samplePre point reply (.inl req) (cache ++ tail) := by
  simp [twoChannelOverwriteHandler, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Stateless projection of
`closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two`: replacing
`twoChannelLazyHandler` by `twoChannelOverwriteHandler` changes the joint `(α × cache)` law by at
most `(q_S * cache.length + q_S * q_H + q_S.choose 2) * δ_sign`. -/
private theorem closeTo_runWith_twoChannelLazy_overwrite_choose_two {Coins : Type}
    (dist : PMF Digest) (samplePre : Req → PMF Coins)
    (point : Req → Coins → Query) (reply : Req → Coins → Digest → Ans)
    {δ_sign : ℝ≥0∞} (hminEnt : ∀ req q, ((samplePre req).map (point req)) q ≤ δ_sign)
    {leftCost rightCost : Req ⊕ Query → ℕ}
    (hlc : ∀ x, Sum.elim (fun _ => 1) (fun _ => 0) x ≤ leftCost x)
    (hrc : ∀ x, Sum.elim (fun _ => 0) (fun _ => 1) x ≤ rightCost x)
    {prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) leftCost) prog q_S)
    (hqH : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) rightCost) prog q_H)
    (cache : List (Query × Digest)) :
    CloseTo
      (ProbOracleComp.runWith (twoChannelLazyHandler dist samplePre point reply) prog cache)
      (ProbOracleComp.runWith (twoChannelOverwriteHandler dist samplePre point reply) prog cache)
      ((q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ_sign) := by
  have hclose := (closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two
    dist (fun _ : Req => true) (fun _ h (_ : Unit) => Bool.noConfusion h)
    samplePre point (fun req r c (_ : Unit) => (reply req r c, ()))
    (fun req _ q => hminEnt req q)
    (hqS.of_le (Sum.rec (fun _ => le_rfl) hlc))
    (hqH.of_le (Sum.rec (fun _ => le_rfl) hrc)) cache ()).map (fun (a, (s, _)) => (a, s))
  rwa [ProbOracleComp.runWith_map_state _
      (twoChannelLazyHandler dist samplePre point reply) Prod.fst
      (fun req ⟨s, _⟩ => by
        rcases req with req | _
        · dsimp only [lazyProgramHandler, twoChannelLazyHandler]
          simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
        · exact (PMF.map_comp _ _ _).trans (PMF.map_id _)) prog (cache, ()),
    ProbOracleComp.runWith_map_state _
      (twoChannelOverwriteHandler dist samplePre point reply) Prod.fst
      (fun req ⟨s, _⟩ => by
        rcases req with req | _
        · dsimp only [overwriteProgramHandler, twoChannelOverwriteHandler]
          simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
        · exact (PMF.map_comp _ _ _).trans (PMF.map_id _)) prog (cache, ())] at hclose

private noncomputable def twoChannelLazySim {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (point : Req → Coins → Query) (reply : Req → Coins → Digest → Ans) :
    (req : Req ⊕ Query) →
      ProbOracleComp (fun _ : Query => Digest)
        (((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) req)
  | .inl req => do
      let i ← ProbOracleComp.sample (ProbComp.unifFin (Fintype.card Coins - 1))
      let r : Coins := (Fintype.equivFin Coins).symm
        (finCongr (Nat.sub_add_cancel Fintype.card_pos) i)
      let c ← ProbOracleComp.query (point req r)
      return reply req r c
  | .inr q => ProbOracleComp.query q

private theorem runWith_twoChannelLazySim {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (dist : PMF Digest) (point : Req → Coins → Query) (reply : Req → Coins → Digest → Ans) :
    (fun req =>
      ProbOracleComp.runWith (memoize (fun _ => dist))
        (twoChannelLazySim (Ans := Ans) point reply req)) =
      twoChannelLazyHandler dist (fun _ => PMF.uniformOfFintype Coins) point reply := by
  funext req cache
  rcases req with req | q
  · simp only [twoChannelLazySim, twoChannelLazyHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    exact Probability.PMF.uniformOfFintype_bind_bijective
      ((finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans
        (Fintype.equivFin Coins).symm).bijective fun _ => rfl
  · exact ProbOracleComp.runWith_query _ _ _

/-- Pre-seeding an unused initial random-oracle entry `[(q₀, c₁)]` with `c₁ ← dist` before a
`c₁`-independent `twoChannelLazyHandler` execution followed by any `memoize`-simulated
post-processing `finish` equals running from `[]` (via `runWith_memoize_discard_prog`). -/
private theorem twoChannelLazyHandler_discard_init {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (dist : PMF Digest) (point : Req → Coins → Query) (reply : Req → Coins → Digest → Ans)
    (q₀ : Query)
    (prog : ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α)
    (verify : α → ProbOracleComp (fun _ : Query => Digest) Bool)
    (finish : α × List (Query × Digest) → PMF Bool)
    (hfinish : ∀ out cache, finish (out, cache) =
      (ProbOracleComp.runWith (memoize (fun _ => dist)) (verify out) cache).map Prod.fst) :
    (dist.bind fun c₁ =>
      (ProbOracleComp.runWith
        (twoChannelLazyHandler dist (fun _ => PMF.uniformOfFintype Coins) point reply)
        prog [(q₀, c₁)]).bind finish) =
    (ProbOracleComp.runWith
      (twoChannelLazyHandler dist (fun _ => PMF.uniformOfFintype Coins) point reply)
      prog []).bind finish := by
  let full := ProbOracleComp.simulate (twoChannelLazySim (Ans := Ans) point reply) prog >>= verify
  have hfull (s) : (ProbOracleComp.runWith
      (twoChannelLazyHandler dist (fun _ => PMF.uniformOfFintype Coins) point reply)
        prog s).bind finish =
      (ProbOracleComp.runWith (memoize (fun _ => dist)) full s).map Prod.fst := by
    simp only [full, ← runWith_twoChannelLazySim (Ans := Ans), ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_simulate, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun ⟨out, cache⟩ => hfinish out cache)
  simp_rw [hfull]
  simpa only [ProbOracleComp.runWith_query, memoize_of_none _ _ [] rfl, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
    runWith_memoize_discard_prog (fun _ => dist) (ProbOracleComp.query q₀) full []

/-- Averaging a `twoChannelLazyHandler` execution with an unused initial random-oracle entry
`[(pt₀ m s, c₁)]` (`c₁ ← dist`, `prog s aux` independent of `c₁`) over `(m, aux) ← D` and
`s ← coins` drops `[(pt₀ m s, c₁)]` to `[]` via `twoChannelLazyHandler_discard_init` and yields win
probability at most `Qro * δ + ε`. -/
theorem twoChannelLazy_bind_discard_unprogrammed_le {Aux Coins SignCoins : Type}
    [Fintype SignCoins] [Nonempty SignCoins]
    (dist : PMF Digest) (tag : Query → Tag) (leftPred : Query → Prop)
    (D : PMF (Tag × Aux)) {δ : ℝ≥0∞}
    (hD : ∀ aux m, D (m, aux) ≤ δ * (D.map Prod.snd) aux)
    (coins : PMF Coins) (pt₀ : Tag → Coins → Query)
    (point : Req → SignCoins → Query) (hpoint : ∀ req r, leftPred (point req r))
    (reply : Req → SignCoins → Digest → Ans)
    {rightCost : Req ⊕ Query → ℕ} (hrc : ∀ q, 1 ≤ rightCost (.inr q))
    {prog : Coins → Aux →
      ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α}
    {Qro : ℕ}
    (hQro : ∀ s aux,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) rightCost) (prog s aux) Qro)
    (verify : Tag → α → ProbOracleComp (fun _ : Query => Digest) Bool)
    (finish : Tag → α × List (Query × Digest) → PMF Bool)
    (hfinish_eq : ∀ m out cache, finish m (out, cache) =
      (ProbOracleComp.runWith (memoize (fun _ => dist)) (verify m out) cache).map Prod.fst)
    {ε : ℝ≥0∞}
    (hfinish : ∀ m out cache',
      (∀ q, ¬ leftPred q → tag q = m → cache'.lookup q = none) →
      finish m (out, cache') true ≤ ε) :
    (D.bind fun p =>
      dist.bind fun c₁ =>
        coins.bind fun s =>
          (ProbOracleComp.runWith
            (twoChannelLazyHandler dist (fun _ => PMF.uniformOfFintype SignCoins) point reply)
            (prog s p.2) [(pt₀ p.1 s, c₁)]).bind (finish p.1)) true ≤
      (Qro : ℝ≥0∞) * δ + ε := by
  have hdrop : (D.bind fun p => dist.bind fun c₁ => coins.bind fun s =>
      (ProbOracleComp.runWith
        (twoChannelLazyHandler dist (fun _ => PMF.uniformOfFintype SignCoins) point reply)
        (prog s p.2) [(pt₀ p.1 s, c₁)]).bind (finish p.1)) =
      D.bind fun p => coins.bind fun s =>
        (ProbOracleComp.runWith
          (twoChannelLazyHandler dist (fun _ => PMF.uniformOfFintype SignCoins) point reply)
          (prog s p.2) []).bind (finish p.1) :=
    congrArg D.bind (funext fun p => (PMF.bind_comm dist coins _).trans <|
      congrArg coins.bind (funext fun s =>
        twoChannelLazyHandler_discard_init (Ans := Ans) dist point reply (pt₀ p.1 s)
          (prog s p.2) (verify p.1) (finish p.1) (hfinish_eq p.1)))
  rw [hdrop]
  exact twoChannelBind_unprogrammed_nil_le (Ans := Ans) (fun _ => dist) tag leftPred D hD coins
    _ (fun _ => rfl) (twoChannelLazyHandler_cache_step dist leftPred _ point hpoint reply)
    hrc hQro finish hfinish

/-- End-to-end bound for a single-point programmed `twoChannelLazyHandler` execution: combines the
`(Qs + Qs * Qro + Qs.choose 2) * δ_sign` lazy-to-overwrite programming hop with single-point
append-unprogramming and conditional-min-entropy averaging over `(m, aux) ← D` to yield
`2 * Qro * δ + (Qs + Qs * Qro + Qs.choose 2) * δ_sign + ε`. -/
theorem twoChannelLazy_bind_unprogram_le {Aux Coins SignCoins : Type}
    (dist : PMF Digest) (tag : Query → Tag) (leftPred : Query → Prop)
    (D : PMF (Tag × Aux)) {δ : ℝ≥0∞}
    (hD : ∀ aux m, D (m, aux) ≤ δ * (D.map Prod.snd) aux)
    (coins : PMF Coins)
    (pt : Tag → Digest → Coins → Query)
    (hpt_pred : ∀ m c₁ s, leftPred (pt m c₁ s))
    (hpt_tag : ∀ m c₁ s, tag (pt m c₁ s) = m)
    (samplePre : Req → PMF SignCoins)
    (point : Req → SignCoins → Query) (hpoint : ∀ req r, leftPred (point req r))
    (reply : Req → SignCoins → Digest → Ans)
    {δ_sign : ℝ≥0∞} (hminEnt : ∀ req q, ((samplePre req).map (point req)) q ≤ δ_sign)
    {leftCost rightCost : Req ⊕ Query → ℕ}
    (hlc : ∀ x, Sum.elim (fun _ => 1) (fun _ => 0) x ≤ leftCost x)
    (hrc : ∀ x, Sum.elim (fun _ => 0) (fun _ => 1) x ≤ rightCost x)
    {prog : Coins → Digest → Aux →
      ProbOracleComp ((fun _ : Req => Ans) ⊕ₒ fun _ : Query => Digest) α}
    {Qs Qro : ℕ}
    (hQs : ∀ s c₁ aux,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) leftCost) (prog s c₁ aux) Qs)
    (hQro : ∀ s c₁ aux,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) rightCost) (prog s c₁ aux) Qro)
    (finish : Tag → α × List (Query × Digest) → PMF Bool) {ε : ℝ≥0∞}
    (hfinish : ∀ m out cache',
      (∀ q, ¬ leftPred q → tag q = m → cache'.lookup q = none) →
      finish m (out, cache') true ≤ ε) :
    (D.bind fun p =>
      dist.bind fun c₁ =>
        coins.bind fun s =>
          (ProbOracleComp.runWith (twoChannelLazyHandler dist samplePre point reply)
            (prog s c₁ p.2) [(pt p.1 c₁ s, c₁)]).bind (finish p.1)) true ≤
      2 * (Qro : ℝ≥0∞) * δ +
        ((Qs + Qs * Qro + Qs.choose 2 : ℕ) : ℝ≥0∞) * δ_sign + ε :=
  twoChannelBind_unprogram_append_le (Ans := Ans) (fun _ => dist) tag leftPred D hD dist coins
    pt hpt_pred hpt_tag (twoChannelLazyHandler dist samplePre point reply)
    (twoChannelOverwriteHandler dist samplePre point reply) (fun _ => rfl)
    (twoChannelOverwriteHandler_cache_step dist leftPred samplePre point hpoint reply)
    (fun req cache q₀ c₁ =>
      twoChannelOverwriteHandler_append dist samplePre point reply req cache [(q₀, c₁)])
    (fun q => hrc (.inr q)) hQro
    (fun m aux c₁ s => by
      simpa only [List.length_singleton, mul_one] using
        closeTo_runWith_twoChannelLazy_overwrite_choose_two dist samplePre point reply hminEnt
          hlc hrc (hQs s c₁ aux) (hQro s c₁ aux) [(pt m c₁ s, c₁)])
    finish hfinish

end TwoChannelUnprogramming

end Cslib.RandomOracle
