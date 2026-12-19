/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.InfiniteTerm
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph

/-!
# Possibly infinite solutions of ranked graphs

Motivated by [DworkKanellakisMitchell1984], §2.2, Proposition 1, p. 39, we
consider lists of equations on a possibly cyclic graph with an arbitrary vertex type.
We unfold the quotient by the least downward equivalence into possibly infinite
trees, using one variable name for all classes without constructors.

## Main result

* `exists_infiniteModel_iff_clashFree`: only incompatible constructors prevent a solution.
-/

public section

open FirstOrder

namespace Cslib.TermRewriting.RankedTermGraph

variable {L : Language} {V : Type*}

/-- The unrestricted problem needs no occurs check. One variable name suffices for
all classes without a constructor, even if the language has no symbols. -/
theorem exists_infiniteModel_iff_clashFree (G : RankedTermGraph L V)
    (requests : List (V × V)) (X : Type*) [Nonempty X] :
    (∃ value : V → InfiniteTerm L X, G.Realizes requests InfiniteTerm.func value) ↔
      G.ClashFree (G.closure requests) := by
  constructor
  · rintro ⟨_, model⟩
    exact (model.closure_spec InfiniteTerm.func_inj).1
  intro free
  let s := G.closure requests
  let layer (q : Quotient s) : (InfiniteTerm.shape L X) (Quotient s) :=
    match (G.quotientGraph s).node q with
    | .var => .mk (.inl (Classical.arbitrary X)) Fin.elim0
    | .app f xs => .mk (.inr ⟨_, f⟩) xs
  refine ⟨PFunctor.M.corec layer ∘ Quotient.mk s, ?_, ?_⟩
  · intro x n f xs hx
    change PFunctor.M.corec layer (Quotient.mk s x) = _
    rw [PFunctor.M.corec_def]
    dsimp only [layer]
    rw [quotientGraph_app free (G.closure_childClosed requests) hx]
    rfl
  · intro a b e
    exact congrArg (PFunctor.M.corec layer) (Quotient.sound (closure_request e))

-- The self-reference x = f(x) has an infinite solution.
private example (f : L.Functions 1) :
    let G : RankedTermGraph L (Fin 1) := ⟨fun _ => .app f id⟩
    ∃ value : Fin 1 → InfiniteTerm L Unit, G.Realizes [] InfiniteTerm.func value := by
  intro G
  exact (G.exists_infiniteModel_iff_clashFree [] Unit).mpr
    (G.clashFree_of_single_symbol f (fun _ => .inr ⟨id, rfl⟩) _)

end Cslib.TermRewriting.RankedTermGraph
