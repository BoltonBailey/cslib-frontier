/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic

/-!
# Query-membership equivalence between lazy memoization and eager random-oracle logs

For an adaptive probabilistic client querying a uniform random function `Q → V` on finite `Q` and
nonempty finite `V`, testing whether a target point `s : Q` appears among the keys of the
association-list cache produced by `memoize` has the same distribution as sampling an eager table
`table ← uniformOfFintype (Q → V)` and testing whether `s` appears in the `runLog` transcript.

## Main results

* `Cslib.RandomOracle.runWith_memoize_mem_eq_eager_runLog`: equality of query-membership indicator
  distributions between lazy list memoization and eager-table `runLog`.
* `Cslib.RandomOracle.eager_log_any_eq_memoize_any`: equality of arbitrary predicate-hit indicators
  between eager uniform-table query logs and lazy `memoize` cache keys.
* `Cslib.RandomOracle.eager_log_eq_memoize_log`: equality of full prepended query-log distributions
  between an eager uniform table and a lazy `memoize` cache paired with its query log.
-/

public section

open Cslib Probability
open Cslib.Probability.PMF (uniformOfFintype)

namespace Cslib.RandomOracle

private def trackHit {Q V α : Type} (pred : Q → Bool)
    (prog : ProbOracleComp (fun _ : Q => V) α) : ProbOracleComp (fun _ : Q => V) Bool :=
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (fun q hit => (·, hit || pred q) <$> ProbOracleComp.query q))
    prog).run false

private theorem interpret_trackHit_eager {Q V α : Type} (pred : Q → Bool)
    (table : Q → V) (prog : ProbOracleComp (fun _ : Q => V) α) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (table q)))
        (trackHit pred prog) =
      (ProbOracleComp.runWith (fun q log => PMF.pure (table q, q :: log)) prog []).map
        (fun res => res.2.any pred) := by
  rw [← OracleComp.evalWith_eq_interpret, ← ProbOracleComp.runWith_map_fst_of_reply
    (fun q (u : Unit) => (PMF.pure (table q)).map (·, u)) (fun q => PMF.pure (table q))
    (fun _ _ => by simp) (trackHit pred prog) (),
    trackHit, ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp,
    PMF.map_comp]
  have hsim := congrArg (PMF.map fun x : α × Bool × Unit => x.2.1) <|
    ProbOracleComp.runWith_map_state (fun q log => PMF.pure (table q, q :: log))
      (fun q (st : Bool × Unit) => (ProbOracleComp.runWith
        (fun q' (u : Unit) => (PMF.pure (table q')).map (·, u))
        ((fun v => (v, st.1 || pred q)) <$> ProbOracleComp.query q) st.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
      (fun log => (log.any pred, ()))
      (fun q log => by simp [ProbOracleComp.runWith_query, Bool.or_comm]) prog []
  simpa only [PMF.map_comp, Function.comp_def, List.any_nil, StateT.run, Prod.map] using hsim.symm

private theorem runWith_memoize_trackHit {Q V α : Type} [BEq Q] [LawfulBEq Q]
    (pred : Q → Bool) (dist : Q → PMF V) (prog : ProbOracleComp (fun _ : Q => V) α) :
    (ProbOracleComp.runWith (Cslib.memoize dist) (trackHit pred prog) []).map Prod.fst =
      (ProbOracleComp.runWith (Cslib.memoize dist) prog []).map
        (fun res => res.2.any fun e => pred e.1) := by
  rw [trackHit, ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp,
    PMF.map_comp]
  have hsim := congrArg (PMF.map fun x : α × Bool × List (Q × V) => x.2.1) <|
    ProbOracleComp.runWith_map_state (Cslib.memoize dist)
      (fun q (st : Bool × List (Q × V)) => (ProbOracleComp.runWith (Cslib.memoize dist)
        ((fun v => (v, st.1 || pred q)) <$> ProbOracleComp.query q) st.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
      (fun c => (c.any fun e => pred e.1, c))
      (fun q c => by
        simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
          Function.comp_def]
        cases hlook : c.lookup q with
        | some v =>
          rw [Cslib.memoize_of_some _ _ _ _ hlook]
          obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hlook
          have hhit : ((c.any fun e => pred e.1) || pred q) = (c.any fun e => pred e.1) := by
            cases hp : pred q
            · simp
            · have hany : (c.any fun e => pred e.1) = true :=
                List.any_eq_true.mpr ⟨(q, v), by simp [hlist], hp⟩
              simp [hany]
          simp [hhit]
        | none =>
          rw [Cslib.memoize_of_none _ _ _ hlook]
          simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
            Bool.or_comm])
      prog []
  simpa only [PMF.map_comp, Function.comp_def, List.any_nil, StateT.run, Prod.map] using hsim.symm

/-- Testing whether any query issued by an adaptive probabilistic client satisfies `pred : Q → Bool`
has the same distribution under an eager uniform table with prepended query log as over the keys of
a lazy `Cslib.memoize` association-list cache starting from `[]`. -/
theorem eager_log_any_eq_memoize_any {Q V α : Type}
    [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V]
    (pred : Q → Bool) (prog : ProbOracleComp (fun _ : Q => V) α) :
    (uniformOfFintype (Q → V)).bind (fun table =>
        (ProbOracleComp.runWith (fun q log => PMF.pure (table q, q :: log)) prog []).map
          fun res => res.2.any pred) =
      (ProbOracleComp.runWith (Cslib.memoize fun _ => uniformOfFintype V) prog []).map
        fun res => res.2.any fun e => pred e.1 := by
  have heq := interpret_prob_eq_memoize
    (fun _ : Q => uniformOfFintype V) (trackHit pred prog)
  rw [PMF.pi_uniformOfFintype, PMF.monad_bind_eq_bind] at heq
  simpa only [interpret_trackHit_eager pred _ prog, runWith_memoize_trackHit pred _ prog] using heq

/-- Testing whether `s : Q` belongs to the cached keys of a lazy `memoize` run from `[]` against
`uniformOfFintype V` has the same distribution as sampling an eager table
`table ← uniformOfFintype (Q → V)` and testing whether `s` belongs to the `runLog` query log. -/
theorem runWith_memoize_mem_eq_eager_runLog {Q V α : Type} [Fintype Q] [DecidableEq Q]
    [Fintype V] [Nonempty V] (M : ProbOracleComp (fun _ : Q => V) α) (s : Q) :
    ((ProbOracleComp.runWith (memoize fun _ : Q => uniformOfFintype V) M []).map
        fun (_, c) => decide (s ∈ c.map Prod.fst)) =
      (uniformOfFintype (Q → V)).bind fun table =>
        (ProbComp.eval (M.runLog fun q => pure (table q))).map
          fun (_, log) => decide (s ∈ log.map Prod.fst) := by
  have hmem (l : List (Q × V)) :
      decide (s ∈ l.map Prod.fst) = l.any fun e => decide (e.1 = s) := Bool.eq_iff_iff.mpr <|
    by simp only [decide_eq_true_eq, List.mem_map, List.any_eq_true, Prod.exists]
  simp only [hmem]
  rw [← eager_log_any_eq_memoize_any (fun q => decide (q = s)) M]
  refine congrArg ((uniformOfFintype (Q → V)).bind ·) (funext fun table => ?_)
  have hlog := congrArg (PMF.map fun res => res.2.any fun q => decide (q = s)) <|
    ProbOracleComp.runWith_map_state
      (fun q log => ProbComp.eval ((fun r => (r, log ++ [(q, r)])) <$> pure (table q)))
      (fun q log => PMF.pure (table q, q :: log)) (fun log => log.reverse.map Prod.fst)
      (fun q log => by simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]) M []
  simpa only [ProbOracleComp.runLog, ProbOracleComp.eval_runState, List.any_map, List.any_reverse,
    PMF.map_comp, Function.comp_def, List.reverse_nil, List.map_nil] using hlog.symm

private def trackLog {Q V α : Type}
    (prog : ProbOracleComp (fun _ : Q => V) α) : ProbOracleComp (fun _ : Q => V) (List Q) :=
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (fun q log => (·, q :: log) <$> ProbOracleComp.query q))
    prog).run []

private theorem interpret_trackLog_eager {Q V α : Type}
    (table : Q → V) (prog : ProbOracleComp (fun _ : Q => V) α) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (table q)))
        (trackLog prog) =
      (ProbOracleComp.runWith (fun q log => PMF.pure (table q, q :: log)) prog []).map
        Prod.snd := by
  rw [← OracleComp.evalWith_eq_interpret, ← ProbOracleComp.runWith_map_fst_of_reply
    (fun q (u : Unit) => (PMF.pure (table q)).map (·, u)) (fun q => PMF.pure (table q))
    (fun _ _ => by simp) (trackLog prog) (),
    trackLog, ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp,
    PMF.map_comp]
  have hsim := congrArg (PMF.map fun x : α × List Q × Unit => x.2.1) <|
    ProbOracleComp.runWith_map_state (fun q log => PMF.pure (table q, q :: log))
      (fun q (st : List Q × Unit) => (ProbOracleComp.runWith
        (fun q' (u : Unit) => (PMF.pure (table q')).map (·, u))
        ((fun v => (v, q :: st.1)) <$> ProbOracleComp.query q) st.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
      (fun log => (log, ()))
      (fun q log => by simp [ProbOracleComp.runWith_query]) prog []
  simpa only [PMF.map_comp, Function.comp_def, StateT.run, Prod.map] using hsim.symm

private theorem runWith_memoize_trackLog {Q V α : Type} [BEq Q]
    (dist : Q → PMF V) (prog : ProbOracleComp (fun _ : Q => V) α) :
    (ProbOracleComp.runWith (Cslib.memoize dist) (trackLog prog) []).map Prod.fst =
      (ProbOracleComp.runWith
        (fun q (st : List (Q × V) × List Q) =>
          (Cslib.memoize dist q st.1).map fun (v, c') => (v, (c', q :: st.2)))
        prog ([], [])).map fun ⟨_, _, log⟩ => log := by
  rw [trackLog, ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp,
    PMF.map_comp]
  have hsim := congrArg (PMF.map fun x : α × List Q × List (Q × V) => x.2.1) <|
    ProbOracleComp.runWith_map_state
      (fun q (st : List (Q × V) × List Q) =>
        (Cslib.memoize dist q st.1).map fun (v, c') => (v, (c', q :: st.2)))
      (fun q (st : List Q × List (Q × V)) => (ProbOracleComp.runWith (Cslib.memoize dist)
        ((fun v => (v, q :: st.1)) <$> ProbOracleComp.query q) st.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
      (fun st => (st.2, st.1))
      (fun q ⟨c, log⟩ => by
        simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
          Function.comp_def, Prod.map, id_eq])
      prog ([], [])
  simpa only [PMF.map_comp, Function.comp_def, StateT.run, Prod.map] using hsim.symm

/-- The full prepended query-log distribution of an adaptive probabilistic client against an eager
uniform random oracle `Q → V` equals the query-log distribution produced alongside a lazy
`Cslib.memoize` cache starting from `([], [])`. -/
theorem eager_log_eq_memoize_log {Q V α : Type}
    [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V]
    (prog : ProbOracleComp (fun _ : Q => V) α) :
    (uniformOfFintype (Q → V)).bind (fun table =>
        (ProbOracleComp.runWith (fun q log => PMF.pure (table q, q :: log)) prog []).map
          Prod.snd) =
      (ProbOracleComp.runWith
        (fun q (st : List (Q × V) × List Q) =>
          (Cslib.memoize (fun _ => uniformOfFintype V) q st.1).map fun (v, c') =>
            (v, (c', q :: st.2)))
        prog ([], [])).map fun ⟨_, _, log⟩ => log := by
  have heq := interpret_prob_eq_memoize
    (fun _ : Q => uniformOfFintype V) (trackLog prog)
  rw [PMF.pi_uniformOfFintype, PMF.monad_bind_eq_bind] at heq
  simpa only [interpret_trackLog_eager _ prog, runWith_memoize_trackLog _ prog] using heq

end Cslib.RandomOracle
