/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.RomExtract
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import Mathlib.Tactic.NormNum

/-!
# Consistent Lazy-RO + Verifier Query Wrapper (`Q → Q + 1`) for `romTreeExtract1`

Bridges any `Q`-query adversary `A : S → OracleComp (fun _ : Query => H) β` running against a
consistent random oracle `Cslib.RandomOracle.answer (fun _ => PMF.uniformOfFintype H)`, together
with a deterministic verifier challenge query `verQ : S → β → Query` (even when `verQ s b` was
never queried by `A`, including `Q = 0`), into `romTreeExtract1 default (Q + 1) k`.

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.dedupRoStep`: memoizing oracle step on top of raw
  `OracleComp` queries.
* `Cslib.Crypto.Protocols.TreeSpecialSound.findCachePos?`: 0-based position lookup in the
  deduplicated query log.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romConsistentWrap`: deduplicating `(Q + 1)`-bounded
  wrapper for `(A, verQ)`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romConsistentAcceptProb`: acceptance probability under
  consistent lazy-RO `Cslib.RandomOracle.answer (fun _ => PMF.uniformOfFintype H)`.

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.isQueryBounded_romConsistentWrap`: `A.IsQueryBounded Q →
  (romConsistentWrap A verQ s).IsQueryBounded (Q + 1)`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romConsistentWrap_namedAcceptProb_eq`: exact probability
  match between `romNamedAcceptProb default (Q + 1) first (romConsistentWrap A verQ) accept` and
  `romConsistentAcceptProb first A verQ accept`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1Consistent_sound`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1Consistent_expected_runs_le`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.le_romTreeExtract1Consistent_prob`:
  soundness (including `verQ w.coins (w.resps i) = w.query`), expected prover executions
  `≤ 1 + (Q + 1) * (k - 1)`, and consistent lazy-RO extraction probability
  `≥ ε_consistent - (Q + 1) * (k - 1) / |H|`.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version of TCC 2022 (LNCS
  13747, pp. 113-142), Section 2.3 (Definitions 8-9, `Q`-query NIROP model, printed/PDF pp. 10-11)
  and Section 4 (printed/PDF pp. 21-23: `(Q + 1)`-query verifier-check wrapper `A` on p. 21,
  Figure 3 on p. 22, Lemma 4 on pp. 22-23, and Theorem 1 on p. 23).
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Section 3, Lemma 1 (General Forking Lemma, 10-page author PDF pp. 4-5;
  ACM CCS 2006 printed pp. 393-394) and Section 5, Proof of Theorem 4 (10-page author PDF pp. 7-9 /
  CCS 2006 printed pp. 396-398; lazy-RO-to-presampled-tape wrapper `A` performing final
  verification hash queries on author PDF p. 8 / CCS 2006 printed p. 397).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Consistent deduplicating wrapper (`dedupRoStep`, `romConsistentWrap`) -/

/-- Memoizing adapter on top of raw distinct `OracleComp` queries: cached queries reuse their
stored answer without issuing a raw query; unseen queries issue one raw `OracleComp.query q` and
prepend `(q, h)` in `O(1)` onto the reverse-chronological `cache`. -/
@[expose] def dedupRoStep {Query H : Type} [DecidableEq Query] (q : Query) :
    StateT (List (Query × H)) (OracleComp (fun _ : Query => H)) H := fun cache =>
  match cache.lookup q with
  | some h => pure (h, cache)
  | none => do
    let h ← OracleComp.query q
    return (h, (q, h) :: cache)

/-- Tail-recursive accumulator helper for `findCachePos?`. -/
@[expose] def findCachePos?.go {Query H : Type} [DecidableEq Query] (q : Query)
    (idx : ℕ) : List (Query × H) → Option (ℕ × H)
  | [] => none
  | (q', h') :: rest =>
    if q' = q then some (idx, h') else findCachePos?.go q (idx + 1) rest

/-- Find the 0-based position and cached value of `q` in an association list `cache`. -/
@[expose] def findCachePos? {Query H : Type} [DecidableEq Query] (q : Query)
    (cache : List (Query × H)) : Option (ℕ × H) :=
  findCachePos?.go q 0 cache

/-- Wrap a `Q`-query adversary `A` and verifier query selector `verQ` into a deduplicated
`(Q + 1)`-bounded `Option ℕ × β` program naming the chronological index of `verQ s b`. Even
when `Q = 0` or `verQ s b` was never queried by `A`, the final `OracleComp.query (verQ s b)`
supplies a valid `j < Q + 1` slot. -/
@[expose] def romConsistentWrap {Query H S β : Type} [DecidableEq Query]
    (A : S → OracleComp (fun _ : Query => H) β) (verQ : S → β → Query) (s : S) :
    OracleComp (fun _ : Query => H) (Option ℕ × β) := do
  let (b, revCache) ← (OracleComp.interpret dedupRoStep (A s)).run []
  let qv := verQ s b
  match findCachePos? qv revCache with
  | some (revIdx, _) => return (some (revCache.length - 1 - revIdx), b)
  | none =>
    let _ ← OracleComp.query qv
    return (some revCache.length, b)

/-- Acceptance probability of `(A s, verQ s)` evaluated against the genuine consistent lazy random
oracle `Cslib.RandomOracle.answer (fun _ => PMF.uniformOfFintype H)`. -/
@[expose] noncomputable def romConsistentAcceptProb {Query H S β : Type}
    [DecidableEq Query] [Fintype H] [Nonempty H]
    (first : PMF S) (A : S → OracleComp (fun _ : Query => H) β)
    (verQ : S → β → Query) (accept : S → Query → H → β → Bool) : ℝ :=
  ((first.bind fun s =>
    ((OracleComp.interpret (RandomOracle.answer fun _ => PMF.uniformOfFintype H) (do
      let b ← A s
      let hv ← OracleComp.query (verQ s b)
      return (b, hv))).run (fun _ => none)).map
      fun ((b, hv), _) => accept s (verQ s b) hv b) true).toReal

private theorem dedup_run_costBounded {Query H β : Type} [DecidableEq Query]
    (P : OracleComp (fun _ : Query => H) β) :
    ∀ {Q : ℕ} (cache : List (Query × H)),
      P.IsQueryBounded Q →
      ((OracleComp.interpret dedupRoStep P).run cache).IsQueryBounded Q := by
  intro Q cache hB
  induction hB generalizing cache with
  | pure a n =>
    simpa only [OracleComp.run_interpret_pure] using
      OracleComp.IsCostBounded.pure (a, cache) n
  | liftBind q cont n _ ih =>
    change ((OracleComp.interpret dedupRoStep (OracleComp.query q >>= cont)).run
      cache).IsQueryBounded (n + 1)
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    cases hl : cache.lookup q with
    | some h =>
      simp only [dedupRoStep, hl, pure_bind]
      exact (ih h cache).mono (Nat.le_succ n)
    | none =>
      simp only [dedupRoStep, hl, bind_assoc, pure_bind]
      exact OracleComp.IsCostBounded.liftBind q _ n fun h => ih h _

private theorem dedup_then_lookup_costBounded {Query H β γ : Type} [DecidableEq Query]
    {P : OracleComp (fun _ : Query => H) β} {Q : ℕ} (hP : P.IsQueryBounded Q)
    (qOf : β → Query) (onSome : List (Query × H) → ℕ → H → β → γ)
    (onNone : List (Query × H) → β → H → γ) :
    (do
      let (b, cache) ← (OracleComp.interpret dedupRoStep P).run []
      match findCachePos? (qOf b) cache with
      | some (idx, h) => return onSome cache idx h b
      | none =>
        let h ← OracleComp.query (qOf b)
        return onNone cache b h).IsQueryBounded (Q + 1) := by
  refine OracleComp.IsCostBounded.bind (dedup_run_costBounded P [] hP) fun bc => ?_
  dsimp only
  cases findCachePos? (qOf bc.1) bc.2 with
  | some _ => exact OracleComp.IsCostBounded.pure _ 1
  | none =>
    simpa only [Nat.zero_add] using
      OracleComp.IsCostBounded.liftBind (cost := fun _ => 1) (qOf bc.1) _ 0
        fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Every execution of `romConsistentWrap A verQ s` asks at most `Q + 1` raw queries when
`A s` asks at most `Q` queries. -/
theorem isQueryBounded_romConsistentWrap {Query H S β : Type} [DecidableEq Query]
    {A : S → OracleComp (fun _ : Query => H) β} {Q : ℕ}
    (hA : ∀ s, (A s).IsQueryBounded Q) (verQ : S → β → Query) (s : S) :
    (romConsistentWrap A verQ s).IsQueryBounded (Q + 1) :=
  dedup_then_lookup_costBounded (hA s) (verQ s) (fun cache revIdx _ b =>
    (some (cache.length - 1 - revIdx), b)) (fun cache b _ => (some cache.length, b))

private theorem findCachePosAux_iff_lookup {Query H : Type} [DecidableEq Query] (q : Query) :
    ∀ (base : ℕ) (cache : List (Query × H)),
      (findCachePos?.go q base cache = none ↔ cache.lookup q = none) ∧
      ∀ idx h, findCachePos?.go q base cache = some (idx, h) →
        base ≤ idx ∧ idx - base < cache.length ∧
          cache[idx - base]? = some (q, h) ∧ cache.lookup q = some h
  | _, [] =>
    ⟨⟨fun _ => rfl, fun _ => rfl⟩,
      fun _ _ h => by simp only [findCachePos?.go, reduceCtorEq] at h⟩
  | base, (q', h') :: rest => by
    have ih := findCachePosAux_iff_lookup q (base + 1) rest
    by_cases hEq : q' = q
    · subst hEq
      refine ⟨⟨fun h => by simp only [findCachePos?.go, ↓reduceIte, reduceCtorEq] at h,
        fun h => by simp only [List.lookup_cons, beq_self_eq_true, reduceCtorEq] at h⟩,
        fun idx h hSome => ?_⟩
      simp only [findCachePos?.go, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSome
      obtain ⟨rfl, rfl⟩ := hSome
      exact ⟨le_rfl, by simp only [Nat.sub_self, List.length_cons, Nat.zero_lt_succ],
        by simp only [Nat.sub_self, List.getElem?_cons_zero],
        by simp only [List.lookup_cons, beq_self_eq_true]⟩
    · have hNe : (q == q') = false := beq_false_of_ne (Ne.symm hEq)
      refine ⟨?_, fun idx h hSome => ?_⟩
      · simp only [findCachePos?.go, hEq, ↓reduceIte, List.lookup_cons, hNe]
        exact ih.1
      · simp only [findCachePos?.go, hEq, ↓reduceIte] at hSome
        obtain ⟨hLe, hLt, hGet, hLk⟩ := ih.2 idx h hSome
        have hSub : idx - base = (idx - (base + 1)) + 1 := by omega
        refine ⟨by omega, by simp only [List.length_cons]; omega, ?_,
          by simp only [List.lookup_cons, hNe, hLk]⟩
        rw [hSub, List.getElem?_cons_succ]
        exact hGet

private theorem findCachePos?_iff_lookup {Query H : Type} [DecidableEq Query] (q : Query)
    (cache : List (Query × H)) :
    (findCachePos? q cache = none ↔ cache.lookup q = none) ∧
    ∀ idx h, findCachePos? q cache = some (idx, h) →
      idx < cache.length ∧ cache[idx]? = some (q, h) ∧ cache.lookup q = some h := by
  obtain ⟨hNone, hSome⟩ := findCachePosAux_iff_lookup q 0 cache
  exact ⟨hNone, fun idx h hs => by
    obtain ⟨_, hLt, hGet, hLk⟩ := hSome idx h hs
    exact ⟨by simpa only [Nat.sub_zero] using hLt, by simpa only [Nat.sub_zero] using hGet, hLk⟩⟩

private theorem interpret_dedup_eq_answer {Query H α : Type} [DecidableEq Query]
    [Fintype H] [Nonempty H] (P : OracleComp (fun _ : Query => H) α)
    (cache : List (Query × H)) :
    ((OracleComp.interpret (fun _ => PMF.uniformOfFintype H)
        ((OracleComp.interpret dedupRoStep P).run cache)).map
      fun (a, c') => (a, RandomOracle.ofList c')) =
      (OracleComp.interpret (RandomOracle.answer fun _ => PMF.uniformOfFintype H) P).run
        (RandomOracle.ofList cache) := by
  induction P generalizing cache with
  | pure a =>
    change ((OracleComp.interpret (fun _ => PMF.uniformOfFintype H)
        ((OracleComp.interpret dedupRoStep (pure a)).run cache)).map
      fun (a, c') => (a, RandomOracle.ofList c')) =
      (OracleComp.interpret (RandomOracle.answer fun _ => PMF.uniformOfFintype H)
        (pure a)).run (RandomOracle.ofList cache)
    simp only [OracleComp.interpret_pure, StateT.run_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.pure_map]
  | liftBind q cont ih =>
    change ((OracleComp.interpret (fun _ => PMF.uniformOfFintype H)
      ((OracleComp.interpret dedupRoStep (OracleComp.query q >>= cont)).run cache)).map
        fun (a, c') => (a, RandomOracle.ofList c')) =
      (OracleComp.interpret (RandomOracle.answer fun _ => PMF.uniformOfFintype H)
        (OracleComp.query q >>= cont)).run (RandomOracle.ofList cache)
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    cases hl : cache.lookup q with
    | some h =>
      simp only [dedupRoStep, hl, pure_bind, Probability.PMF.monad_bind_eq_bind,
        PMF.pure_bind, RandomOracle.answer, RandomOracle.ofList]
      exact ih h cache
    | none =>
      simp only [dedupRoStep, hl, bind_assoc, pure_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, Probability.PMF.monad_bind_eq_bind,
        PMF.map_bind, RandomOracle.answer, RandomOracle.ofList, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun h => ?_)
      have hUpd := RandomOracle.ofList_cons cache q h
      simpa only [hUpd] using ih h ((q, h) :: cache)

private theorem runWithAnswers_dedup_inv {Query H α : Type} [DecidableEq Query] (default : H)
    (P : OracleComp (fun _ : Query => H) α) :
    ∀ (answers : List H) (cache : List (Query × H)),
      let res := OracleComp.runWithAnswers default ((OracleComp.interpret dedupRoStep P).run cache)
        answers
      ∃ ext : List (Query × H),
        res.1.2 = ext.reverse ++ cache ∧
        ext.map Prod.fst = res.2 ∧
        ∀ (i : ℕ) (hi : i < ext.length) (hq : i < res.2.length),
          ext[i]'hi = (res.2[i]'hq, answers.getD i default) := by
  induction P with
  | pure a =>
    intro answers cache
    refine ⟨[], ?_, rfl, fun i hi _ => absurd hi (Nat.not_lt_zero i)⟩
    change (OracleComp.runWithAnswers default
      ((OracleComp.interpret dedupRoStep (pure a)).run cache) answers).1.2 = [].reverse ++ cache
    simp only [OracleComp.run_interpret_pure, OracleComp.runWithAnswers_pure, List.reverse_nil,
      List.nil_append]
  | liftBind q cont ih =>
    intro answers cache
    have hStep : (OracleComp.interpret dedupRoStep (PFunctor.FreeM.liftBind q cont)).run cache =
        dedupRoStep q cache >>= fun (h, c') =>
          (OracleComp.interpret dedupRoStep (cont h)).run c' := by
      change (OracleComp.interpret dedupRoStep (OracleComp.query q >>= cont)).run cache = _
      rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    cases hl : cache.lookup q with
    | some h =>
      simp only [dedupRoStep, hl, pure_bind] at hStep
      simpa only [hStep] using ih h answers cache
    | none =>
      simp only [dedupRoStep, hl, bind_assoc, pure_bind] at hStep
      dsimp only
      rw [hStep, OracleComp.runWithAnswers_query_bind]
      obtain ⟨ext', hC', hM', hE'⟩ :=
        ih (answers.headD default) answers.tail ((q, answers.headD default) :: cache)
      refine ⟨(q, answers.headD default) :: ext',
        by rw [hC', List.reverse_cons, List.append_assoc, List.singleton_append],
        by simpa only [List.map_cons] using congrArg (q :: ·) hM', fun i hi hq => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        cases answers <;> rfl
      | succ k =>
        have hk : k < ext'.length := Nat.lt_of_succ_lt_succ hi
        have hkq : k < (OracleComp.runWithAnswers default ((OracleComp.interpret dedupRoStep
            (cont (answers.headD default))).run ((q, answers.headD default) :: cache))
            answers.tail).2.length := Nat.lt_of_succ_lt_succ hq
        simp only [List.getElem_cons_succ, hE' k hk hkq]
        cases answers <;> rfl

/-- Helper running `A s` through `dedupRoStep` and then reading `verQ s b` consistently (using the
cached reply if present, or querying the raw oracle once if absent). -/
private def romConsistentValProg {Query H S β : Type} [DecidableEq Query]
    (A : S → OracleComp (fun _ : Query => H) β) (verQ : S → β → Query) (s : S) :
    OracleComp (fun _ : Query => H) (β × H) := do
  let (b, cache) ← (OracleComp.interpret dedupRoStep (A s)).run []
  let qv := verQ s b
  match findCachePos? qv cache with
  | some (_, hv) => return (b, hv)
  | none =>
    let hv ← OracleComp.query qv
    return (b, hv)

private theorem interpret_romConsistentValProg_eq {Query H S β : Type} [DecidableEq Query]
    [Fintype H] [Nonempty H] (A : S → OracleComp (fun _ : Query => H) β)
    (verQ : S → β → Query) (s : S) :
    OracleComp.interpret (fun _ => PMF.uniformOfFintype H) (romConsistentValProg A verQ s) =
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype H)
        ((OracleComp.interpret dedupRoStep (A s)).run [])).bind fun (b, cache) =>
          match RandomOracle.ofList cache (verQ s b) with
          | some hv => PMF.pure (b, hv)
          | none => (PMF.uniformOfFintype H).map fun hv => (b, hv) := by
  simp only [romConsistentValProg, OracleComp.interpret_bind, Probability.PMF.monad_bind_eq_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨b, cache⟩ => ?_)
  dsimp only
  cases hf : findCachePos? (verQ s b) cache with
  | none =>
    have hl : RandomOracle.ofList cache (verQ s b) = none :=
      (findCachePos?_iff_lookup (verQ s b) cache).1.mp hf
    rw [hl]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
    rfl
  | some p =>
    have hl : RandomOracle.ofList cache (verQ s b) = some p.2 :=
      ((findCachePos?_iff_lookup (verQ s b) cache).2 p.1 p.2 hf).2.2
    rw [hl]
    simp only [OracleComp.interpret_pure, Probability.PMF.monad_pure_eq_pure]

private theorem interpret_lazyRO_with_verQ_map_fst {Query H S β : Type} [DecidableEq Query]
    [Fintype H] [Nonempty H] (A : S → OracleComp (fun _ : Query => H) β)
    (verQ : S → β → Query) (s : S) :
    ((OracleComp.interpret (RandomOracle.answer fun _ => PMF.uniformOfFintype H) (do
        let b ← A s
        let hv ← OracleComp.query (verQ s b)
        return (b, hv))).run (fun _ => none)).map Prod.fst =
      ((OracleComp.interpret (RandomOracle.answer fun _ => PMF.uniformOfFintype H) (A s)).run
        (fun _ => none)).bind fun (b, cacheRO) =>
          match cacheRO (verQ s b) with
          | some hv => PMF.pure (b, hv)
          | none => (PMF.uniformOfFintype H).map fun hv => (b, hv) := by
  rw [OracleComp.run_interpret_bind, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨b, cacheRO⟩ => ?_)
  rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
  cases hca : cacheRO (verQ s b) with
  | some hv =>
    simp only [RandomOracle.answer, hca, Probability.PMF.monad_pure_eq_pure,
      OracleComp.run_interpret_pure, PMF.pure_bind, PMF.pure_map]
  | none =>
    simp only [RandomOracle.answer, hca, Probability.PMF.monad_pure_eq_pure,
      OracleComp.run_interpret_pure, PMF.pure_map, PMF.bind_map, Function.comp_def]
    exact PMF.bind_pure_comp (fun hv => (b, hv)) (PMF.uniformOfFintype H)

private theorem romConsistentValProg_accept_eq_lazyRO {Query H S β : Type} [DecidableEq Query]
    [Fintype H] [Nonempty H] (A : S → OracleComp (fun _ : Query => H) β)
    (verQ : S → β → Query) (accept : S → Query → H → β → Bool) (s : S) :
    ((OracleComp.interpret (fun _ => PMF.uniformOfFintype H)
        (romConsistentValProg A verQ s)).map
      fun (b, hv) => accept s (verQ s b) hv b) =
    (((OracleComp.interpret (RandomOracle.answer fun _ => PMF.uniformOfFintype H) (do
        let b ← A s
        let hv ← OracleComp.query (verQ s b)
        return (b, hv))).run (fun _ => none)).map
      fun ((b, hv), _) => accept s (verQ s b) hv b) := by
  have hEq0 := interpret_dedup_eq_answer (A s) []
  rw [RandomOracle.ofList_nil] at hEq0
  have hComb : OracleComp.interpret (fun _ => PMF.uniformOfFintype H)
        (romConsistentValProg A verQ s) =
      ((OracleComp.interpret (RandomOracle.answer fun _ => PMF.uniformOfFintype H) (do
        let b ← A s
        let hv ← OracleComp.query (verQ s b)
        return (b, hv))).run (fun _ => none)).map Prod.fst := by
    rw [interpret_romConsistentValProg_eq, interpret_lazyRO_with_verQ_map_fst, ← hEq0, PMF.bind_map]
    rfl
  rw [hComb, PMF.map_comp]
  rfl

private theorem namedAccept_isSome_of_trace_eq {Query H S β : Type}
    (default : H) (Q : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (ans : Fin Q → H)
    {tr : RomRunTrace Query β} (htr : romRunTrace default P s ans = tr)
    {j : Fin Q} (hIdx : OracleComp.validIndex Q tr.queries.length tr.namedIdx = some j) :
    (namedAccept default Q P accept s ans).isSome =
      accept s (tr.queries[j.val]'((OracleComp.validIndex_eq_some hIdx).2)) (ans j) tr.output := by
  have hAux : ∀ t : RomRunTrace Query β,
      romRunTrace default P s ans = t →
      (hI : OracleComp.validIndex Q t.queries.length t.namedIdx = some j) →
      (namedAccept default Q P accept s ans).isSome =
        accept s (t.queries[j.val]'((OracleComp.validIndex_eq_some hI).2)) (ans j) t.output := by
    intro t ht hI
    subst ht
    dsimp only [namedAccept]
    split
    · next hNone => rw [hI] at hNone; cases hNone
    · next j' hSome =>
      rw [hI, Option.some.injEq] at hSome
      subst hSome
      cases accept s ((romRunTrace default P s ans).queries[j.val]'
          ((OracleComp.validIndex_eq_some hI).2)) (ans j)
          (romRunTrace default P s ans).output <;> rfl
  exact hAux tr htr hIdx

private theorem romRunTrace_consistentWrap_eq {Query H S β : Type} [DecidableEq Query]
    (A : S → OracleComp (fun _ : Query => H) β) (verQ : S → β → Query)
    (default : H) (Q : ℕ) (s : S) (ans : Fin (Q + 1) → H)
    {b : β} {cache : List (Query × H)} {qs : List Query}
    (hrA : OracleComp.runWithAnswers default
      ((OracleComp.interpret dedupRoStep (A s)).run []) (List.ofFn ans) = ((b, cache), qs)) :
    match findCachePos? (verQ s b) cache with
    | some (revIdx, hv) =>
      romRunTrace default (romConsistentWrap A verQ) s ans =
        { namedIdx := some (cache.length - 1 - revIdx), output := b, queries := qs } ∧
      (OracleComp.runWithAnswers default (romConsistentValProg A verQ s) (List.ofFn ans)).1 =
        (b, hv)
    | none =>
      romRunTrace default (romConsistentWrap A verQ) s ans =
        { namedIdx := some cache.length, output := b, queries := qs ++ [verQ s b] } ∧
      (OracleComp.runWithAnswers default (romConsistentValProg A verQ s) (List.ofFn ans)).1 =
        (b, ((List.ofFn ans).drop qs.length).headD default) := by
  cases hf : findCachePos? (verQ s b) cache with
  | some p =>
    constructor
    · dsimp only [romRunTrace, romConsistentWrap]
      rw [OracleComp.runWithAnswers_bind, hrA]
      dsimp only
      rw [hf]
      simp only [OracleComp.runWithAnswers_pure, List.append_nil]
    · dsimp only [romConsistentValProg]
      rw [OracleComp.runWithAnswers_bind, hrA]
      dsimp only
      rw [hf]
      simp only [OracleComp.runWithAnswers_pure]
  | none =>
    constructor
    · dsimp only [romRunTrace, romConsistentWrap]
      rw [OracleComp.runWithAnswers_bind, hrA]
      dsimp only
      rw [hf]
      simp only [OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure]
    · dsimp only [romConsistentValProg]
      rw [OracleComp.runWithAnswers_bind, hrA]
      dsimp only
      rw [hf]
      simp only [OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure]

private theorem romConsistentWrap_namedAccept_some {Query H S β : Type} [DecidableEq Query]
    {A : S → OracleComp (fun _ : Query => H) β} {Q : ℕ}
    (verQ : S → β → Query) (accept : S → Query → H → β → Bool) (default : H) (s : S)
    (ans : Fin (Q + 1) → H) (ext : List (Query × H)) {b : β} {cache : List (Query × H)}
    {qs : List Query}
    (hrA : OracleComp.runWithAnswers default
      ((OracleComp.interpret dedupRoStep (A s)).run []) (List.ofFn ans) = ((b, cache), qs))
    (hQLe : qs.length ≤ Q) (hCache : cache = ext.reverse) (hMapFst : ext.map Prod.fst = qs)
    (hExt : ∀ (i : ℕ) (hi : i < ext.length) (hq : i < qs.length),
      ext[i]'hi = (qs[i]'hq, (List.ofFn ans).getD i default))
    {revIdx : ℕ} {hv : H} (hf : findCachePos? (verQ s b) cache = some (revIdx, hv)) :
    (namedAccept default (Q + 1) (romConsistentWrap A verQ) accept s ans).isSome =
      (let p := (OracleComp.runWithAnswers default (romConsistentValProg A verQ s)
        (List.ofFn ans)).1
      accept s (verQ s p.1) p.2 p.1) := by
  have hLenExt : ext.length = qs.length := by rw [← hMapFst, List.length_map]
  have hLenCache : cache.length = ext.length := by rw [hCache, List.length_reverse]
  have ⟨hLt, hGet, _⟩ := (findCachePos?_iff_lookup (verQ s b) cache).2 revIdx hv hf
  let idx := cache.length - 1 - revIdx
  have hRevLt : revIdx < ext.reverse.length := hCache ▸ hLt
  have hIdxLt : idx < ext.length := by omega
  have hExtIdx := hExt idx hIdxLt (hLenExt ▸ hIdxLt)
  have hRevPair : ext.reverse[revIdx]'hRevLt = (verQ s b, hv) :=
    Option.some.inj ((List.getElem?_eq_getElem hRevLt).symm.trans (hCache ▸ hGet))
  have hPair : ext[idx]'hIdxLt = (verQ s b, hv) := by
    have hEq := List.getElem_reverse (l := ext) (i := revIdx) hRevLt
    simpa only [idx, hLenCache, hRevPair] using hEq.symm
  rw [hPair] at hExtIdx
  obtain ⟨hqEq, hvEq⟩ := Prod.mk.inj hExtIdx
  have hvAns : hv = ans ⟨idx, by omega⟩ := by
    rw [hvEq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), Option.getD_some,
      List.getElem_ofFn]
  have hTr := romRunTrace_consistentWrap_eq A verQ default Q s ans hrA
  rw [hf] at hTr
  rw [hTr.2]
  have hValIdx : OracleComp.validIndex (Q + 1) qs.length (some idx) = some ⟨idx, by omega⟩ := by
    simp only [OracleComp.validIndex, Option.bind_some]
    exact dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)
  rw [namedAccept_isSome_of_trace_eq default (Q + 1) (romConsistentWrap A verQ) accept s ans
    hTr.1 hValIdx]
  dsimp only
  rw [← hqEq, hvAns]

private theorem romConsistentWrap_namedAccept_none {Query H S β : Type} [DecidableEq Query]
    {A : S → OracleComp (fun _ : Query => H) β} {Q : ℕ}
    (verQ : S → β → Query) (accept : S → Query → H → β → Bool) (default : H) (s : S)
    (ans : Fin (Q + 1) → H) (ext : List (Query × H)) {b : β} {cache : List (Query × H)}
    {qs : List Query}
    (hrA : OracleComp.runWithAnswers default
      ((OracleComp.interpret dedupRoStep (A s)).run []) (List.ofFn ans) = ((b, cache), qs))
    (hQLe : qs.length ≤ Q) (hCache : cache = ext.reverse) (hMapFst : ext.map Prod.fst = qs)
    (hf : findCachePos? (verQ s b) cache = none) :
    (namedAccept default (Q + 1) (romConsistentWrap A verQ) accept s ans).isSome =
      (let p := (OracleComp.runWithAnswers default (romConsistentValProg A verQ s)
        (List.ofFn ans)).1
      accept s (verQ s p.1) p.2 p.1) := by
  have hPosEq : cache.length = qs.length := by
    rw [hCache, List.length_reverse, ← hMapFst, List.length_map]
  have hL2 : cache.length < (qs ++ [verQ s b]).length := by
    rw [hPosEq, List.length_append, List.length_singleton]
    omega
  have hQat : (qs ++ [verQ s b])[cache.length]'hL2 = verQ s b := by
    simp only [hPosEq, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
  have hAnsAt : ans ⟨cache.length, by omega⟩ = ((List.ofFn ans).drop qs.length).headD default := by
    have hOfFnLt : qs.length < (List.ofFn ans).length := by rw [List.length_ofFn]; omega
    have hDrop : ((List.ofFn ans).drop qs.length)[0]? = some (ans ⟨cache.length, by omega⟩) := by
      simp only [List.getElem?_drop, Nat.add_zero]
      rw [List.getElem?_eq_getElem hOfFnLt, List.getElem_ofFn]
      simp only [hPosEq]
    cases hD : (List.ofFn ans).drop qs.length with
    | nil => rw [hD] at hDrop; cases hDrop
    | cons hd tl =>
      rw [hD, List.getElem?_cons_zero, Option.some.injEq] at hDrop
      exact hDrop.symm
  have hTr := romRunTrace_consistentWrap_eq A verQ default Q s ans hrA
  rw [hf] at hTr
  rw [hTr.2]
  have hValIdx : OracleComp.validIndex (Q + 1) (qs ++ [verQ s b]).length
      (some cache.length) = some ⟨cache.length, by omega⟩ := by
    simp only [OracleComp.validIndex, Option.bind_some]
    exact dite_eq_left_of_eq_true (eq_true ⟨by omega, hL2⟩)
  rw [namedAccept_isSome_of_trace_eq default (Q + 1) (romConsistentWrap A verQ) accept s ans
    hTr.1 hValIdx]
  dsimp only
  rw [hQat, hAnsAt]

private theorem romConsistentWrap_namedAccept_isSome_eq {Query H S β : Type} [DecidableEq Query]
    {A : S → OracleComp (fun _ : Query => H) β} {Q : ℕ}
    (hA : ∀ s, (A s).IsQueryBounded Q) (verQ : S → β → Query)
    (accept : S → Query → H → β → Bool) (default : H) (s : S) (ans : Fin (Q + 1) → H) :
    (namedAccept default (Q + 1) (romConsistentWrap A verQ) accept s ans).isSome =
      (let p := (OracleComp.runWithAnswers default (romConsistentValProg A verQ s)
        (List.ofFn ans)).1
      accept s (verQ s p.1) p.2 p.1) := by
  have hQLen : (OracleComp.runWithAnswers default
      ((OracleComp.interpret dedupRoStep (A s)).run []) (List.ofFn ans)).2.length ≤ Q :=
    (dedup_run_costBounded (A s) [] (hA s)).length_runWithAnswers_le default (List.ofFn ans)
  obtain ⟨ext, hCache, hMapFst, hExt⟩ :=
    runWithAnswers_dedup_inv (Query := Query) default (A s) (List.ofFn ans) []
  simp only [List.append_nil] at hCache
  cases hrA : OracleComp.runWithAnswers default
      ((OracleComp.interpret dedupRoStep (A s)).run []) (List.ofFn ans) with
  | mk resA qs =>
    rcases resA with ⟨b, cache⟩
    rw [hrA] at hQLen hCache hMapFst hExt
    dsimp only at hQLen hCache hMapFst hExt
    cases hf : findCachePos? (verQ s b) cache with
    | some p =>
      exact romConsistentWrap_namedAccept_some verQ accept default s ans ext hrA
        hQLen hCache hMapFst hExt hf
    | none =>
      exact romConsistentWrap_namedAccept_none verQ accept default s ans ext hrA
        hQLen hCache hMapFst hf

/-- **Exact probability bridge (`Q → Q + 1`)**: `romNamedAcceptProb` on `romConsistentWrap A verQ`
with `Q + 1` tape entries equals `romConsistentAcceptProb` against the consistent lazy RO. -/
theorem romConsistentWrap_namedAcceptProb_eq {Query H S β : Type}
    [DecidableEq Query] [Fintype H] [Nonempty H] (default : H) {Q : ℕ} (first : PMF S)
    {A : S → OracleComp (fun _ : Query => H) β} (hA : ∀ s, (A s).IsQueryBounded Q)
    (verQ : S → β → Query) (accept : S → Query → H → β → Bool) :
    romNamedAcceptProb default (Q + 1) first (romConsistentWrap A verQ) accept =
      romConsistentAcceptProb first A verQ accept := by
  dsimp only [romNamedAcceptProb, romConsistentAcceptProb]
  congr 1
  refine congrArg (fun f => (first.bind f) true) (funext fun s => ?_)
  have h1 : (PMF.uniformOfFintype (Fin (Q + 1) → H)).map
        (fun ans => (namedAccept default (Q + 1) (romConsistentWrap A verQ) accept s ans).isSome) =
      (PMF.uniformOfFintype (Fin (Q + 1) → H)).map
        (fun ans => (let p := (OracleComp.runWithAnswers default (romConsistentValProg A verQ s)
          (List.ofFn ans)).1; accept s (verQ s p.1) p.2 p.1)) :=
    congrArg (fun f => PMF.map f (PMF.uniformOfFintype (Fin (Q + 1) → H)))
      (funext fun ans => romConsistentWrap_namedAccept_isSome_eq hA verQ accept default s ans)
  have hB : (romConsistentValProg A verQ s).IsQueryBounded (Q + 1) :=
    dedup_then_lookup_costBounded (hA s) (verQ s) (fun _ _ hv b => (b, hv)) (fun _ b hv => (b, hv))
  have hU := OracleComp.interpret_uniform_eq default (romConsistentValProg A verQ s) hB
  have hComp : (fun ans : Fin (Q + 1) → H =>
        let p := (OracleComp.runWithAnswers default (romConsistentValProg A verQ s)
          (List.ofFn ans)).1
        accept s (verQ s p.1) p.2 p.1) =
      (fun p : β × H => accept s (verQ s p.1) p.2 p.1) ∘
        (fun ans => (OracleComp.runWithAnswers default (romConsistentValProg A verQ s)
          (List.ofFn ans)).1) := rfl
  rw [h1, hComp, ← PMF.map_comp, ← hU]
  exact romConsistentValProg_accept_eq_lazyRO A verQ accept s

private theorem romConsistentWrap_namedAccept_verQ {Query H S β : Type} [DecidableEq Query]
    {default : H} {Q : ℕ} {A : S → OracleComp (fun _ : Query => H) β}
    {verQ : S → β → Query} {accept : S → Query → H → β → Bool}
    {s : S} {ans : Fin (Q + 1) → H} {j : Fin (Q + 1)} {q : Query} {bOut : β}
    (hNamed : namedAccept default (Q + 1) (romConsistentWrap A verQ) accept s ans =
      some (j, q, bOut)) :
    verQ s bOut = q := by
  obtain ⟨hIdx, hOut, hlt, hQuery, _⟩ := namedAccept_eq_some hNamed
  obtain ⟨hPos, _⟩ := OracleComp.validIndex_eq_some hIdx
  obtain ⟨ext, hCache, hMapFst, _⟩ :=
    runWithAnswers_dedup_inv (Query := Query) default (A s) (List.ofFn ans) []
  simp only [List.append_nil] at hCache
  cases hrA : OracleComp.runWithAnswers default
      ((OracleComp.interpret dedupRoStep (A s)).run []) (List.ofFn ans) with
  | mk resA qs =>
    rcases resA with ⟨b, cache⟩
    rw [hrA] at hCache hMapFst
    dsimp only at hCache hMapFst
    have hLenCache : cache.length = ext.length := by rw [hCache, List.length_reverse]
    have hLen : cache.length = qs.length := by rw [hLenCache, ← hMapFst, List.length_map]
    have hQSome : (romRunTrace default (romConsistentWrap A verQ) s ans).queries[j.val]? =
        some q := by rw [List.getElem?_eq_getElem hlt, hQuery]
    have hTr := romRunTrace_consistentWrap_eq A verQ default Q s ans hrA
    cases hf : findCachePos? (verQ s b) cache with
    | some p =>
      rw [hf] at hTr
      rw [hTr.1] at hOut hPos hQSome
      have hpIdx : cache.length - 1 - p.1 = j.val := Option.some.inj hPos
      have ⟨hLt, hGetC, _⟩ := (findCachePos?_iff_lookup (verQ s b) cache).2 p.1 p.2 hf
      have hRevLt : p.1 < ext.reverse.length := hCache ▸ hLt
      have hIdxLt : j.val < ext.length := by omega
      have hRevPair : ext.reverse[p.1]'hRevLt = (verQ s b, p.2) :=
        Option.some.inj ((List.getElem?_eq_getElem hRevLt).symm.trans (hCache ▸ hGetC))
      have hExtPair : ext[j.val]'hIdxLt = (verQ s b, p.2) := by
        have hEq := List.getElem_reverse (l := ext) (i := p.1) hRevLt
        simpa only [← hLenCache, hpIdx, hRevPair] using hEq.symm
      have hQGet : qs[j.val]? = some (verQ s b) := by
        rw [← hMapFst, List.getElem?_map, List.getElem?_eq_getElem hIdxLt, hExtPair,
          Option.map_some]
      rw [hQSome, Option.some.injEq] at hQGet
      exact hOut ▸ hQGet.symm
    | none =>
      rw [hf] at hTr
      rw [hTr.1] at hOut hPos hQSome
      have hcIdx : cache.length = j.val := Option.some.inj hPos
      have hAt : (qs ++ [verQ s b])[qs.length]? = some (verQ s b) := by
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      rw [← hLen, hcIdx, hQSome, Option.some.injEq] at hAt
      exact hOut ▸ hAt.symm

/-- **Soundness of consistent lazy-RO `romTreeExtract1` wrapper**: every extracted witness has
`w.coins ∈ first.support`, `k` distinct replies `w.chals`, `accept` holding on all `k` branches,
and `verQ w.coins (w.resps i) = w.query` for all `i : Fin k`. -/
theorem romTreeExtract1Consistent_sound {Query H S β : Type}
    [DecidableEq Query] [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q k : ℕ} {first : PMF S}
    {A : S → OracleComp (fun _ : Query => H) β}
    {verQ : S → β → Query} {accept : S → Query → H → β → Bool}
    {w : RomExtractedWitness Query H S β (Q + 1) k} {cost : ℕ}
    (hw : (some w, cost) ∈ (romTreeExtract1 default (Q + 1) k first
      (romConsistentWrap A verQ) accept).support) :
    w.coins ∈ first.support ∧ Function.Injective w.chals ∧
      (∀ i : Fin k, accept w.coins w.query (w.chals i) (w.resps i) = true) ∧
      ∀ i : Fin k, verQ w.coins (w.resps i) = w.query := by
  obtain ⟨hC, hInj, hAcc⟩ := romTreeExtract1_sound hw
  refine ⟨hC, hInj, fun i => (hAcc i).1, fun i => ?_⟩
  obtain ⟨ans, _, hNamed⟩ := (hAcc i).2
  exact romConsistentWrap_namedAccept_verQ hNamed

/-- **Expected prover runs (`≤ 1 + (Q + 1) * (k - 1)`) for consistent lazy-RO extraction**. -/
theorem romTreeExtract1Consistent_expected_runs_le {Query H S β : Type}
    [DecidableEq Query] [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k : ℕ) (first : PMF S)
    (A : S → OracleComp (fun _ : Query => H) β)
    (verQ : S → β → Query) (accept : S → Query → H → β → Bool) :
    ∑' out : Option (RomExtractedWitness Query H S β (Q + 1) k) × ℕ,
        (romTreeExtract1 default (Q + 1) k first (romConsistentWrap A verQ) accept out).toReal *
          (out.2 : ℝ) ≤
      1 + ((Q + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) :=
  romTreeExtract1_expected_runs_le default (Q + 1) k first (romConsistentWrap A verQ) accept

/-- **Consistent lazy-RO extraction probability bound (`Q → Q + 1`, works even at `Q = 0`)**:
for any `Q`-query adversary `A` against a consistent lazy random oracle,
`romConsistentAcceptProb - (Q + 1) * (k - 1) / |H| ≤ Pr[Extracted]`. -/
theorem le_romTreeExtract1Consistent_prob {Query H S β : Type}
    [DecidableEq Query] [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) {Q : ℕ} (k : ℕ) (first : PMF S)
    {A : S → OracleComp (fun _ : Query => H) β} (hA : ∀ s, (A s).IsQueryBounded Q)
    (verQ : S → β → Query) (accept : S → Query → H → β → Bool) :
    romConsistentAcceptProb first A verQ accept -
      ((Q + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) / Fintype.card H ≤
      ((romTreeExtract1 default (Q + 1) k first (romConsistentWrap A verQ) accept).map
        (fun x => x.1.isSome) true).toReal := by
  rw [← romConsistentWrap_namedAcceptProb_eq default first hA verQ accept]
  exact romTreeExtract1_prob_ge default (Q + 1) k first (romConsistentWrap A verQ) accept

-- Concrete non-vacuous `Q = 0`, `k = 2` witness over `H = Fin 3`:
-- `A` makes zero queries (`IsQueryBounded 0`) while `verQ` queries `()`, exercising the `Q → Q + 1`
-- verifier slot with `romConsistentAcceptProb = 2 / 3`, `E[runs] ≤ 2`, `1 / 3 ≤ Pr[Extracted]`.
private example :
    let first : PMF Unit := PMF.pure ()
    let A : Unit → OracleComp (fun _ : Unit => Fin 3) Unit := fun _ => pure ()
    let verQ : Unit → Unit → Unit := fun _ _ => ()
    let accept : Unit → Unit → Fin 3 → Unit → Bool := fun _ _ h _ => decide (h ≠ 0)
    romConsistentAcceptProb first A verQ accept = 2 / 3 ∧
      (∑' out : Option (RomExtractedWitness Unit (Fin 3) Unit Unit 1 2) × ℕ,
        (romTreeExtract1 (0 : Fin 3) 1 2 first (romConsistentWrap A verQ) accept out).toReal *
          (out.2 : ℝ)) ≤ 2 ∧
      (1 / 3 : ℝ) ≤ ((romTreeExtract1 (0 : Fin 3) 1 2 first
        (romConsistentWrap A verQ) accept).map (fun x => x.1.isSome) true).toReal := by
  intro first A verQ accept
  have hA : ∀ s, (A s).IsQueryBounded 0 := fun _ => OracleComp.IsCostBounded.pure () 0
  have hProb : romConsistentAcceptProb first A verQ accept = 2 / 3 := by
    simp only [romConsistentAcceptProb, first, A, verQ, accept, PMF.pure_bind,
      OracleComp.run_interpret_bind, OracleComp.run_interpret_pure, OracleComp.run_interpret_query,
      Probability.PMF.monad_pure_eq_pure, Probability.PMF.monad_bind_eq_bind,
      RandomOracle.answer, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
    rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_three]
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin, ne_eq,
      not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte, mul_zero, Fin.isValue,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true, decide_true, mul_one,
      Fin.reduceEq, zero_add]
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  have hExp := romTreeExtract1Consistent_expected_runs_le (0 : Fin 3) 0 2 first A verQ accept
  have hExt := le_romTreeExtract1Consistent_prob (0 : Fin 3) 2 first hA verQ accept
  rw [hProb, Fintype.card_fin] at hExt
  refine ⟨hProb, hExp.trans (by norm_num), ?_⟩
  exact (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3 - ((0 + 1 : ℕ) : ℝ) * ((2 - 1 : ℕ) : ℝ) / (3 : ℕ)).trans
    hExt

-- Concrete checks for tail-recursive `findCachePos?` (hit at index 0, hit at index 2, miss) and
-- reverse-accumulating `dedupRoStep` / `romConsistentWrap` (deduplicated repeat query preserving
-- chronological index `0`, plus unqueried `verQ` appending at slot `2`).
private example :
    findCachePos? (10 : ℕ) [(10, (1 : ℕ)), (20, 2), (30, 3)] = some (0, 1) ∧
    findCachePos? (30 : ℕ) [(10, (1 : ℕ)), (20, 2), (30, 3)] = some (2, 3) ∧
    findCachePos? (99 : ℕ) [(10, (1 : ℕ)), (20, 2), (30, 3)] = none ∧
    let A : Unit → OracleComp (fun _ : ℕ => ℕ) ℕ := fun _ => do
      let h0 ← OracleComp.query 10
      let h1 ← OracleComp.query 20
      let h2 ← OracleComp.query 10
      return h0 + h1 + h2
    OracleComp.runWithAnswers 0 (romConsistentWrap A (fun _ _ => 10) ()) [5, 7, 9] =
      ((some 0, 17), [10, 20]) ∧
    OracleComp.runWithAnswers 0 (romConsistentWrap A (fun _ _ => 30) ()) [5, 7, 9] =
      ((some 2, 17), [10, 20, 30]) := by
  decide

end Cslib.Crypto.Protocols.TreeSpecialSound
