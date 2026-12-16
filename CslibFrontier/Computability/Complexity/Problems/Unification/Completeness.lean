/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification.Hardness
public import CslibFrontier.Computability.Complexity.Problems.Unification.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# P-completeness of explicit finite first-order unifiability

The input consists of two terms in prefix order, with each symbol numbered
in binary. We prove the decision result for strings discussed on pp. 35–36
of [DworkKanellakisMitchell1984], for a fixed signature on a multitape machine.

## Reading alongside Dwork, Kanellakis and Mitchell

* §2.1 (pp. 37–38). `TermEncoding` starts from explicit terms. The graph is
  implicit in `nodes` and `children`. Equal subterms share a vertex, even
  when the prefix traversal visits that vertex several times.
* §2.2 (p. 39). `ValidEquivalence` proves the finite case of Proposition 1
  on this graph and reduces the criterion to the least c-e relation.
* §3 (p. 42). `Membership` implements the decision steps of `naive-unification`
  by Horn forward chaining. DKM cite earlier work for membership in P (p. 40).
* §4 (pp. 45–46). `Hardness` adapts Theorem 2's paired wire endpoints and
  output clash. DKM's circuit problem accepts output zero (p. 41), so we
  reduce the complement of `MonotoneCircuitValue`. Our circuits allow constants,
  repeated inputs, arbitrary fan-out and a designated output. Packing equations
  into two terms with a slot per gate argument on each wire replaces the patch board.

This proves a decision result for well-formed explicit inputs. DKM's `UNIFY`
also asks for a most general unifier graph on success (p. 40). For possibly infinite
solutions on the same explicit inputs, see `Unification.unrestrictedUnifiable_logSpaceComplete`
in `TermGraphUnification`, which derives membership in P from the simple DAG case.

## Main results

* `computableInPolyTime_symbolTag` supplies the parser's time hypothesis
  for the fixed numbering.
* `logSpaceComplete` combines polynomial-time membership with the logspace
  reduction from false monotone circuit value for one binary constructor and two constants.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], §§1–4.
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Complexity.Unification

/-- The fixed numbering supports polynomial-time tag and arity queries.
The pair constructor has code 0, the constants have codes 1 and 2, and every larger
number denotes a variable. -/
@[fun_prop]
theorem computableInPolyTime_symbolTag :
    ComputableInPolyTime symbolTag (encSymbol symbolCode) encNat := by
  have h : ComputableInPolyTime (fun n : ℕ => if n = 0 then 3 else if n ≤ 2 then 1 else 0)
      encNat encNat := by fun_prop
  have hc : ComputableInPolyTime symbolCode (encSymbol symbolCode) encNat :=
    .of_eq fun _ => rfl
  refine (h.comp hc).of_enc_eq ?_
  rintro (x | ⟨n, f⟩)
  · simp [symbolTag, symbolCode]
  · cases f <;> rfl

/-- Deciding whether two explicit finite terms unify is P-complete under
deterministic logspace many-one reductions, even over one binary constructor
and two constants. Variables are natural numbers written in binary. -/
theorem logSpaceComplete :
    LogSpaceComplete @P (encUnificationInstance language ℕ symbolCode) (Unifiable language ℕ) :=
  ⟨mem_P computableInPolyTime_symbolTag, logSpaceHard⟩

end Cslib.Complexity.Unification
