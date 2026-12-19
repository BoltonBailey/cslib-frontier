/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.Grammar
public import CslibFrontier.Computability.Languages.ContextSensitive.LinearBoundedAutomaton
import CslibFrontier.Computability.Languages.ContextSensitive.LBAToGrammar.Completeness
import CslibFrontier.Computability.Languages.ContextSensitive.LBAToGrammar.Soundness
import CslibFrontier.Computability.Languages.ContextSensitive.NormalForm

/-!
# Translating linear-bounded automata to context-sensitive grammars

Every linear-bounded automaton `M : LinearBoundedAutomaton T` is simulated by a noncontracting
grammar (with all rules of left-hand-side length at most `2`), and hence by a context-sensitive
grammar via `Cslib.Language.PhraseStructureGrammar.IsNoncontracting.exists_contextSensitive`
[Mateescu and Salomaa][MateescuSalomaa1997].

For any nonempty input `w : List T` of length `n ≥ 1`, every reachable configuration visits at most
`s(n) = M.spaceCoeff * n + M.spaceConst` work-tape cells. Setting
`K = M.spaceCoeff + M.spaceConst + 1`, the folded interval `[-(K * n), K * n - 1]` fits into `n`
grammar cells each carrying two tracks of `K` work cells, the original terminal symbol `w[j]`,
boundary tags, and head-presence markers.

The internal construction is decomposed under
`CslibFrontier/Computability/Languages/ContextSensitive/LBAToGrammar/`:

* `LBAToGrammar.Grammar`: cell encoding, local sweep operators, `LbaRule`, `lbaGrammar`,
  `ValidCells`, and cell-array rewriting and matching wrappers.
* `LBAToGrammar.Sweep`: `TapeRep`, head-movement correctness, and unified right/left sweep
  invariants.
* `LBAToGrammar.Soundness`: global invariant `LbaInv` and `lbaGrammar_sound`.
* `LBAToGrammar.Completeness`: step-by-step derivation simulation and `lbaGrammar_complete`.

## Main results

* `Cslib.LinearBoundedAutomaton.exists_noncontractingGrammar`: every linear-bounded automaton has
  an equivalent noncontracting grammar.
* `Cslib.LinearBoundedAutomaton.exists_contextSensitiveGrammar`: every linear-bounded automaton has
  an equivalent context-sensitive grammar.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Handbook of Formal Languages, Vol. 1, Ch. 4][MateescuSalomaa1997]
-/

public section

namespace Cslib

open _root_.Cslib.Language _root_.Cslib.Language.PhraseStructureGrammar
open Cslib.LBAToGrammar.Internal

private theorem exists_noncontractingGrammar_type {T : Type} (M : LinearBoundedAutomaton T) :
    ∃ G : PhraseStructureGrammar T, G.IsNoncontracting ∧ G.language = M.language := by
  refine ⟨lbaGrammar M, lbaGrammar_isNoncontracting M, ?_⟩
  ext w
  simp only [LinearBoundedAutomaton.mem_language_iff]
  exact ⟨lbaGrammar_sound M, lbaGrammar_complete M⟩

/-- **LBA-to-noncontracting-grammar translation**
[Mateescu and Salomaa][MateescuSalomaa1997]: every linear-bounded automaton has an equivalent
noncontracting grammar generating the exact same language. -/
theorem LinearBoundedAutomaton.exists_noncontractingGrammar {T : Type*}
    (M : LinearBoundedAutomaton T) :
    ∃ G : PhraseStructureGrammar T, G.IsNoncontracting ∧ G.language = M.language := by
  have : Finite T := M.finiteInput
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  let M₀ : LinearBoundedAutomaton (Fin n) := M.reindex e.symm.toEmbedding
  obtain ⟨G₀, hnc₀, hlang₀⟩ := exists_noncontractingGrammar_type M₀
  refine ⟨G₀.mapTerminals e.symm, hnc₀.mapTerminals e.symm.injective, ?_⟩
  ext w
  have hw : (w.map e).map e.symm = w := by simp [List.map_map]
  conv_lhs => rw [← hw]
  rw [G₀.mem_mapTerminals_language_iff e.symm.injective, hlang₀,
    LinearBoundedAutomaton.mem_reindex_language_iff, Equiv.coe_toEmbedding, hw]

/-- **LBA-to-context-sensitive-grammar translation**
[Mateescu and Salomaa][MateescuSalomaa1997]: every linear-bounded automaton has an equivalent
context-sensitive grammar generating the exact same language. -/
theorem LinearBoundedAutomaton.exists_contextSensitiveGrammar {T : Type*}
    (M : LinearBoundedAutomaton T) :
    ∃ G : PhraseStructureGrammar T, G.IsContextSensitive ∧ G.language = M.language := by
  obtain ⟨G, hnc, hlang⟩ := M.exists_noncontractingGrammar
  obtain ⟨G', hcs, hlang'⟩ := hnc.exists_contextSensitive
  exact ⟨G', hcs, hlang'.trans hlang⟩

end Cslib
