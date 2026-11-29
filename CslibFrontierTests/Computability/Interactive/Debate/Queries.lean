/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Interactive.Debate

/-!
# Tests for the query counts of the debate interpreter

For the "Query counts" section of `CslibFrontier/Computability/Interactive/Debate.lean`: the
verifier's check at `Params.figure1` with `K = 1` and one step; the whole run with the honest
players there; the run with players that make no query, which is bounded by the verifier's share
alone; and the verifier's sample counts at `K = 1`.
-/

public section

namespace CslibFrontierTests.DebateQueries

open Cslib.Interactive.Debate

/-- The verifier's check at `Params.figure1 1 1` makes at most `verifierSamples` queries. -/
example (bits : List Bool) (claim : Fin ((Params.figure1 1 1).grid + 1)) :
    (verdict (Params.figure1 1 1) bits claim).IsQueryBounded
      (Params.figure1 1 1).verifierSamples :=
  isQueryBounded_verdict _ bits claim

/-- The run with the honest players at `Params.figure1 1 1`: the proposer's claim costs `grid`,
the challenger's abort costs `challengerSamples`, and the two coins are free. -/
example : (run (Params.figure1 1 1) (honestProposer _) (honestChallenger _)).IsQueryBounded
    ((Params.figure1 1 1).rounds *
        ((Params.figure1 1 1).grid + 0 + (Params.figure1 1 1).challengerSamples + 0) +
      (Params.figure1 1 1).verifierSamples) :=
  isQueryBounded_run_of_isQueryBounded _ _ _
    (isQueryBounded_honestProposer_claim _) (isQueryBounded_honestProposer_coin _)
    (isQueryBounded_honestChallenger_abort _) (isQueryBounded_honestChallenger_coin _)

/-- A proposer that always claims `0` and whose copy always answers `0`, with no query. -/
noncomputable def constProposer (N : ℕ) : Proposer N where
  State := Unit
  init := ()
  claim _ := pure 0
  coin _ _ := pure 0

/-- A challenger that always aborts and whose copy always answers `0`, with no query. -/
noncomputable def constChallenger (N : ℕ) : Challenger N where
  State := Unit
  init := ()
  abort _ _ := pure true
  coin _ _ := pure 0

/-- With players that make no query, the run makes at most the verifier's samples. -/
example (P : Params) :
    (run P (constProposer P.grid) (constChallenger P.grid)).IsQueryBounded P.verifierSamples :=
  isQueryBounded_run_of_isQueryBounded_zero P _ _ (fun _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
    (fun _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)

/-- At `Params.figure1` with `K = 1` the verifier draws at most `42001868` samples. -/
example (T : ℕ) : ((Params.figure1 1 T).verifierSamples : ℝ) ≤ 42001868 := by
  have := Params.figure1_verifierSamples_le_mul_sq 1 T
  norm_num at this ⊢
  exact_mod_cast this

/-- At the default constants with `K = 1` the verifier draws at most `111001` samples. -/
example (T : ℕ) : ((Params.default 1 T).verifierSamples : ℝ) ≤ 111001 := by
  have := Params.default_verifierSamples_le_mul_sq 1 T
  norm_num at this ⊢
  exact_mod_cast this

end CslibFrontierTests.DebateQueries
