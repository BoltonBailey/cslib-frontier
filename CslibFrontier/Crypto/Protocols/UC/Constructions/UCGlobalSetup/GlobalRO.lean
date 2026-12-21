/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.Norm.Init
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
public import CslibFrontier.Languages.Probabilistic.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-!
# Shared Non-Programmable Global Random Oracle Setup (`gRO`)

This module defines the shared non-programmable global random oracle setup `gRO` as a
`GlobalSetup (netSpec (List Bool) (List Bool))`. The oracle is shared through a single read-only
query port at the protocol level and stores an association list `List (List Bool × List Bool)` as
internal state via `Cslib.memoize`.

Only a cache miss draws a fresh uniform `outLen κ`-bit word (`BitString.uniformBits (outLen κ)`);
a cache hit returns the stored value without sampling, including for any arbitrary supplied cache.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gRO`: shared non-programmable global random oracle with list cache.

## Main results

* `Cslib.Crypto.Protocols.UC.gRO_isBounded`: constant per-activation call budget (`1`).
* `Cslib.Crypto.Protocols.UC.closeEval_gRO_handle`: memoized single-step distribution law.
* `Cslib.Crypto.Protocols.UC.gRO_runFrom_query_bind_query`: repeated-query collapse on `gRO`.
* `Cslib.Crypto.Protocols.UC.gRO_mem_support_closeEval_handle`,
  `Cslib.Crypto.Protocols.UC.gRO_lookup_ne_of_mem_support`,
  `Cslib.Crypto.Protocols.UC.gRO_lookup_some_preserved`,
  `Cslib.Crypto.Protocols.UC.gRO_runFrom_preserves_cached`,
  `Cslib.Crypto.Protocols.UC.gRO_runFrom_lookup_preserved_of_ne`,
  `Cslib.Crypto.Protocols.UC.gRO_runFrom_cache_length_le`: single-step support, cache
  immutability, cross-key preservation, and external-query cache-growth bounds for `gRO`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (full version ePrint 2006/432, October 3, 2007, §2.2.3, pp. 17–18,
  Definition 2; see also §3.1, p. 24, for the public random oracle remark; published TCC 2007
  LNCS 4392 pagination not inspected): single shared functionality instance and direct environment
  access (the `gRO` construction and laws here are original library infrastructure).
* [R. Canetti, *Universally Composable Security*][Canetti2020], §4.1: protocol and experiment
  framework (adapted in this Lean model to call-bounded ports; this module supplies the oracle
  construction and its laws).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Shared non-programmable global random oracle `gRO` -/

/-- Shared non-programmable global random oracle `gRO outLen` on arbitrary bitstring queries
returning uniform `outLen κ`-bit bitstrings via `Cslib.memoize`. The state holds only the lazy
association list `List (List Bool × List Bool)`. -/
def gRO (outLen : ℕ → ℕ) : GlobalSetup (netSpec (List Bool) (List Bool)) := fun κ =>
  { State := List (List Bool × List Bool)
    init := pure []
    handle := fun q cache =>
      ProbOracleComp.sample ((memoize (fun _ => BitString.uniformBits (outLen κ)) q).run cache) }

/-- The initial state of `gRO outLen κ` is the empty cache `[]`. -/
@[simp, scoped grind =, uc_norm]
theorem gRO_init (outLen : ℕ → ℕ) (κ : ℕ) : (gRO outLen κ).init = pure [] := rfl

/-- Evaluating `(gRO outLen κ).run prog` starts from the empty cache `[]`. -/
@[simp, scoped grind =, uc_norm]
theorem gRO_eval_run (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α) :
    ((gRO outLen κ).run prog).eval =
      (Machine.closeEval ((gRO outLen κ).runFrom prog [])).map Prod.fst :=
  Machine.eval_run_of_init_pure (gRO outLen κ) prog rfl

/-- `gRO outLen κ` makes at most `1` call per activation on every cache state. -/
theorem gRO_isBounded (outLen : ℕ → ℕ) (κ : ℕ) : (gRO outLen κ).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q cache => ?_⟩
  dsimp only [gRO, StateT.run]
  exact Machine.isQueryBounded_sample
    (OracleComp.IsCostBounded.memoize _ q cache (BitString.uniformBits_isQueryBounded (outLen κ)))

/-- Closed evaluation of one `gRO outLen κ` activation reduces directly to `Cslib.memoize` over
`BitString.uniformList (outLen κ)`. -/
@[simp, scoped grind =, uc_norm]
theorem closeEval_gRO_handle (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    Machine.closeEval (((gRO outLen κ).handle q).run cache) =
      memoize (fun _ => BitString.uniformList (outLen κ)) q cache := by
  dsimp only [gRO, StateT.run]
  rw [Machine.closeEval_sample, ProbComp.eval_memoize]
  simp only [BitString.eval_uniformBits]

/-- Querying `gRO` twice in sequence at the same key `q` from any `cache` equals making one
query and passing the single sampled digest `(v, v)` to the continuation. -/
theorem gRO_runFrom_query_bind_query (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) {α : Type}
    (cont : List Bool → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) α) :
    (gRO outLen κ).runFrom
        (do let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
            let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
            cont v₁ v₂) cache =
      (gRO outLen κ).runFrom
        (do let v ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
            cont v v) cache := by
  simp only [Machine.runFrom_bind, Machine.runFrom_query, gRO, StateT.run]
  have h := congrArg
    (fun p => ProbOracleComp.sample (spec := OracleSpec.empty) p >>=
      fun ⟨⟨first, second⟩, cache'⟩ => (gRO outLen κ).runFrom (cont first second) cache')
    (memoize_repeat (fun _ => BitString.uniformBits (outLen κ)) q cache)
  simpa only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
    gRO, StateT.run] using h

/-- Every supported single-step transition `(v, cache')` of `gRO` is either a cache hit leaving
`cache` unchanged or a cache miss drawing a length-`outLen κ` digest and prepending `(q, v)`. -/
theorem gRO_mem_support_closeEval_handle (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) (res : List Bool × List (List Bool × List Bool)) :
    res ∈ (Machine.closeEval (((gRO outLen κ).handle q).run cache)).support ↔
      (cache.lookup q = some res.1 ∧ res.2 = cache) ∨
        (cache.lookup q = none ∧ res.1.length = outLen κ ∧ res.2 = (q, res.1) :: cache) := by
  have hmem :
      res ∈ (memoize (fun _ => BitString.uniformList (outLen κ)) q cache).support ↔
        (cache.lookup q = some res.1 ∧ res.2 = cache) ∨
          (cache.lookup q = none ∧ res.1.length = outLen κ ∧ res.2 = (q, res.1) :: cache) := by
    rw [RandomOracle.mem_support_memoize_iff]
    simp only [BitString.mem_support_uniformList_iff]
  have hsupp :
      (Machine.closeEval (((gRO outLen κ).handle q).run cache)).support =
        (memoize (fun _ => BitString.uniformList (outLen κ)) q cache).support :=
    congrArg PMF.support (closeEval_gRO_handle outLen κ q cache)
  exact (Iff.of_eq (congrArg (res ∈ ·) hsupp)).trans hmem

/-- Querying `gRO` at `q₁` preserves `cache.lookup q₂` for every `q₂ ≠ q₁`. -/
theorem gRO_lookup_ne_of_mem_support (outLen : ℕ → ℕ) (κ : ℕ) {q₁ q₂ : List Bool}
    (hne : q₁ ≠ q₂) (cache : List (List Bool × List Bool))
    {v : List Bool} {cache' : List (List Bool × List Bool)}
    (h : (v, cache') ∈ (Machine.closeEval (((gRO outLen κ).handle q₁).run cache)).support) :
    cache'.lookup q₂ = cache.lookup q₂ := by
  rcases (gRO_mem_support_closeEval_handle outLen κ q₁ cache (v, cache')).mp h with
    ⟨_, hEq⟩ | ⟨_, _, hEq⟩
  · dsimp only at hEq
    rw [hEq]
  · dsimp only at hEq
    rw [hEq]
    have hbeq : (q₂ == q₁) = false := beq_false_of_ne (Ne.symm hne)
    simp [List.lookup, hbeq]

/-- Every previously cached answer in `gRO` is immutable across any single activation. -/
theorem gRO_lookup_some_preserved (outLen : ℕ → ℕ) (κ : ℕ) (q q' : List Bool)
    (cache : List (List Bool × List Bool)) {v v' : List Bool}
    {cache' : List (List Bool × List Bool)}
    (hcached : cache.lookup q = some v)
    (h : (v', cache') ∈ (Machine.closeEval (((gRO outLen κ).handle q').run cache)).support) :
    cache'.lookup q = some v := by
  rcases eq_or_ne q' q with rfl | hne
  · rcases (gRO_mem_support_closeEval_handle outLen κ q' cache (v', cache')).mp h with
      ⟨_, hEq⟩ | ⟨hnone, _, _⟩
    · dsimp only at hEq
      rw [hEq]
      exact hcached
    · exact absurd (hcached.symm.trans hnone) (by simp)
  · rw [gRO_lookup_ne_of_mem_support outLen κ hne cache h, hcached]

/-- **Non-programmability / immutability of `gRO`**: any adaptive program running against `gRO`
preserves every previously cached key-value pair. -/
theorem gRO_runFrom_preserves_cached (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (cache : List (List Bool × List Bool)) {a : α} {cache' : List (List Bool × List Bool)}
    (h : (a, cache') ∈ (Machine.closeEval ((gRO outLen κ).runFrom prog cache)).support) :
    ∀ q v, cache.lookup q = some v → cache'.lookup q = some v := by
  have hrun : (a, cache') ∈ (ProbOracleComp.runWith
      (fun q st => Machine.closeEval (((gRO outLen κ).handle q).run st)) prog cache).support := by
    rwa [← Machine.closeEval_runFrom (gRO outLen κ) prog cache]
  exact ProbOracleComp.runWith_invariant
    (fun q st => Machine.closeEval (((gRO outLen κ).handle q).run st))
    (fun st => ∀ q v, cache.lookup q = some v → st.lookup q = some v)
    (fun q' st hst v' st' hstep q v hqv =>
      gRO_lookup_some_preserved outLen κ q q' st (hst q v hqv) hstep)
    prog cache (fun _ _ hqv => hqv) a cache' hrun

/-- **Cross-key freshness for `gRO`**: if every external query made by `prog` avoids `target`,
then `cache.lookup target` is unchanged across the entire run. -/
theorem gRO_runFrom_lookup_preserved_of_ne (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (target : List Bool) (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (hne : ProbOracleComp.QueriesSatisfy (fun q => q ≠ target) prog)
    (cache : List (List Bool × List Bool)) {a : α} {cache' : List (List Bool × List Bool)}
    (h : (a, cache') ∈ (Machine.closeEval ((gRO outLen κ).runFrom prog cache)).support) :
    cache'.lookup target = cache.lookup target := by
  induction prog using ProbOracleComp.induction generalizing cache with
  | pure x =>
    rcases Machine.mem_support_closeEval_pure.mp h with ⟨rfl, rfl⟩
    rfl
  | sample_bind n cont ih =>
    have hcont : ∀ i, ProbOracleComp.QueriesSatisfy (fun q => q ≠ target) (cont i) := by
      intro i
      rw [ProbOracleComp.sample_unifFin] at hne
      exact (OracleComp.QueriesSatisfy.liftBind_iff.mp hne).2 i
    have hs : (a, cache') ∈ ((ProbComp.unifFin n).eval.bind
        fun i => Machine.closeEval ((gRO outLen κ).runFrom (cont i) cache)).support := by
      rwa [← Machine.closeEval_runFrom_sample_bind (gRO outLen κ) (ProbComp.unifFin n) cont cache]
    obtain ⟨i, _, hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    exact ih i (hcont i) cache hi
  | query_bind q cont ih =>
    have hq_cont := OracleComp.QueriesSatisfy.liftBind_iff.mp hne
    have hs : (a, cache') ∈ ((Machine.closeEval (((gRO outLen κ).handle q).run cache)).bind
        fun x => Machine.closeEval ((gRO outLen κ).runFrom (cont x.1) x.2)).support := by
      rwa [← Machine.closeEval_runFrom_query_bind (gRO outLen κ) q cont cache]
    obtain ⟨⟨v, cache₁⟩, hstep, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    exact (ih v (hq_cont.2 v) cache₁ hrest).trans
      (gRO_lookup_ne_of_mem_support outLen κ hq_cont.1 cache hstep)

/-- Running a `b`-external-query-bounded program (`ProbOracleComp.IsQueryBounded`) against `gRO`
adds at most `b` entries to the cache; private coin draws leave the cache unchanged. -/
theorem gRO_runFrom_cache_length_le (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α) {b : ℕ}
    (hb : ProbOracleComp.IsQueryBounded prog b) (cache : List (List Bool × List Bool))
    {a : α} {cache' : List (List Bool × List Bool)}
    (h : (a, cache') ∈ (Machine.closeEval ((gRO outLen κ).runFrom prog cache)).support) :
    cache'.length ≤ cache.length + b := by
  have hrun : (a, cache') ∈ (ProbOracleComp.runWith
      (fun q st => Machine.closeEval (((gRO outLen κ).handle q).run st)) prog cache).support := by
    rwa [← Machine.closeEval_runFrom (gRO outLen κ) prog cache]
  refine ProbOracleComp.IsCostBounded.measure_runWith_le hb _ List.length
    (fun q st v st' hstep => ?_) hrun
  rcases (gRO_mem_support_closeEval_handle outLen κ q st (v, st')).mp hstep with
    ⟨_, hEq⟩ | ⟨_, _, hEq⟩
  · dsimp only at hEq
    rw [hEq]
    exact Nat.le_succ _
  · dsimp only at hEq
    rw [hEq]
    exact le_rfl

end Cslib.Crypto.Protocols.UC
