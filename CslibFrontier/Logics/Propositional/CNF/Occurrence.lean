/-
Copyright (c) 2026 Erik Demaine, Stefan Langerman, GPT 5.6. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman, GPT 5.6
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Foundations.Data.List.NodupFlatMap

/-!
# Uniqueness of indexed literal occurrences

The proof follows the indexed-copy uniqueness argument in `CNF.ThreeOccurrence`.

## Main results

* `Cslib.Logic.PL.occurrences_nodup`: clause and literal indices distinguish all occurrences.
-/

public section

namespace Cslib.Logic.PL

/-- Clause and literal indices distinguish every source occurrence, including repeated literals. -/
theorem occurrences_nodup {V : Type*} (φ : CNF V) : (occurrences φ).Nodup :=
  List.nodup_flatMap_zipIdx φ id (fun e : Occurrence V => (e.clause, e.pos)) fun _ _ => rfl

end Cslib.Logic.PL

