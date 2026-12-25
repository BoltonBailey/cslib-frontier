/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution

/-!
# Monotonicity of the oracle classes under reductions

If the oracle language `A` reduces to `B` by a polynomial-time map `g`, a computation relative to
`A` becomes one relative to `B`: every request `w` is replaced by the request `g w`, of which one
reply bit is kept (`Cslib.Complexity.ComputableInPolyTimeWithOracle.of_polyTimeReducible`). The
certificate is stateless open oracle substitution
(`Cslib.Probability.IsOraclePPTOn.interpret_bitQueries`): the handler answering requests to `A` is
itself an oracle program querying `B`, charged for computing `g w` and for reading one bit of the
reply. Hence `P^A ⊆ P^B` and `NP^A ⊆ NP^B`
(`Cslib.Complexity.PolyTimeReducible.PWithOracle_subset`,
`Cslib.Complexity.PolyTimeReducible.NPWithOracle_subset`), and polynomial-time equivalent oracles
give the same classes.

## Main results

* `Cslib.Complexity.IsOraclePolyTimeOn.exists_polyTimeReducible_program`: shared handler
  substitution preserving oracle outputs and query counts under a polynomial-time oracle reduction.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_polyTimeReducible`: oracle monotonicity.
* `Cslib.Complexity.PolyTimeReducible.PWithOracle_subset`,
  `Cslib.Complexity.PolyTimeReducible.NPWithOracle_subset`: `P^A ⊆ P^B` and `NP^A ⊆ NP^B`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 3.4.
-/

public section

namespace Cslib.Complexity

open Probability _root_.Turing.MultiTapeTM

variable {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}

open Classical in
private theorem interpret_bitQuery_languageOracle {A B : Set (List Bool)}
    {g : List Bool → List Bool} (hgAB : ∀ w, w ∈ A ↔ g w ∈ B) (q : Unit × List Bool) :
    OracleComp.interpret (m := Id) (languageOracle B)
      (List.take 1 <$> OracleComp.query ((), g q.2)) = languageOracle A q := by
  simp only [OracleComp.interpret_map, OracleComp.interpret_query, languageOracle_apply]
  rw [show decide (g q.2 ∈ B) = decide (q.2 ∈ A) from decide_eq_decide.mpr (hgAB q.2).symm]
  rfl

open Classical in
/-- Replacing each oracle call to `A` by a single reduced call to `B` preserves the number of
queries made along the deterministic run. -/
private theorem length_queriesWith_interpret_bitQuery {A B : Set (List Bool)}
    {g : List Bool → List Bool} (hgAB : ∀ w, w ∈ A ↔ g w ∈ B) {γ : Type}
    (p : WordQueryComp Unit γ) :
    (OracleComp.queriesWith (languageOracle B)
      (OracleComp.interpret (fun q => List.take 1 <$> OracleComp.query ((), g q.2)) p)).length =
      (OracleComp.queriesWith (languageOracle A) p).length := by
  induction p using PFunctor.FreeM.induction with
  | pure _ => rfl
  | lift_bind q cont ih =>
    rw [show (PFunctor.FreeM.lift q).bind cont = OracleComp.query q >>= cont from rfl,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.queriesWith_query_bind,
      OracleComp.queriesWith_bind, interpret_bitQuery_languageOracle hgAB q,
      OracleComp.queriesWith_map, OracleComp.queriesWith_query]
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
      ih (languageOracle A q), Nat.add_comm]

open Classical in
/-- **Handler substitution under a polynomial-time oracle reduction.** Given
`PolyTimeReducible encBits encBits A B` and a certified deterministic oracle program `program`,
replacing each request `((), w)` with `((), g w)` and reading one reply bit yields a certified
program `program'` agreeing with `program` in outputs and query counts against `B` vs. `A`. -/
theorem IsOraclePolyTimeOn.exists_polyTimeReducible_program {A B : Set (List Bool)}
    {program : α → WordQueryComp Unit β}
    (hAB : PolyTimeReducible encBits encBits A B)
    (hcert : IsOraclePolyTimeOn input output program) :
    ∃ program' : α → WordQueryComp Unit β,
      IsOraclePolyTimeOn input output program' ∧
      ∀ a,
        OracleComp.interpret (m := Id) (languageOracle B) (program' a) =
          OracleComp.interpret (m := Id) (languageOracle A) (program a) ∧
        (OracleComp.queriesWith (languageOracle B) (program' a)).length =
          (OracleComp.queriesWith (languageOracle A) (program a)).length := by
  obtain ⟨g, hg, hgAB⟩ := hAB
  let G : Unit × List Bool → WordQueryComp Unit (List Bool) := fun q =>
    List.take 1 <$> OracleComp.query ((), g q.2)
  refine ⟨fun a => OracleComp.interpret G (program a),
    (hcert.isOraclePPTOn.interpret_bitQueries hg).isOraclePolyTimeOn, fun a => ⟨?_, ?_⟩⟩
  · rw [OracleComp.interpret_interpret]
    congr 1 with q : 1
    exact interpret_bitQuery_languageOracle hgAB q
  · exact length_queriesWith_interpret_bitQuery hgAB (program a)

/-- **Oracle monotonicity.** If `A` reduces to `B` in polynomial time, then polynomial time
relative to `A` is polynomial time relative to `B`: every request `w` is replaced by the request
`g w`, keeping one bit of the reply. -/
theorem ComputableInPolyTimeWithOracle.of_polyTimeReducible {A B : Set (List Bool)} {f : α → β}
    (hAB : PolyTimeReducible encBits encBits A B)
    (hf : ComputableInPolyTimeWithOracle A f input output) :
    ComputableInPolyTimeWithOracle B f input output :=
  let ⟨_, hcert, hprogram⟩ := hf
  let ⟨program', hcert', hspec⟩ := hcert.exists_polyTimeReducible_program hAB
  ⟨program', hcert', fun a => (hspec a).1.trans (hprogram a)⟩

/-- **`P` relative to an oracle is monotone under polynomial-time reductions of the oracle.** -/
theorem PolyTimeReducible.PWithOracle_subset {A B : Set (List Bool)}
    (hAB : PolyTimeReducible encBits encBits A B) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ PWithOracle B enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.of_polyTimeReducible hAB, hL⟩

/-- **`NP` relative to an oracle is monotone under polynomial-time reductions of the oracle.** -/
theorem PolyTimeReducible.NPWithOracle_subset {A B : Set (List Bool)}
    (hAB : PolyTimeReducible encBits encBits A B) (enc : α ↪ List Bool) :
    NPWithOracle A enc ⊆ NPWithOracle B enc := fun _ hL =>
  let ⟨p, V, hV, hL⟩ := Cslib.Complexity.mem_NPWithOracle.1 hL
  Cslib.Complexity.mem_NPWithOracle.2 ⟨p, V, hV.of_polyTimeReducible hAB, hL⟩

end Cslib.Complexity
