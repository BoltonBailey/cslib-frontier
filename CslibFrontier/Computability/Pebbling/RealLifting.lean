/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.ComparisonSimulation
public import CslibFrontier.Computability.Pebbling.Clause
public import CslibFrontier.Computability.Pebbling.Reversible
public import CslibFrontier.Init
import CslibFrontier.Computability.Communication.Lifting.SubcubeSimulation
import CslibFrontier.Computability.Pebbling.LiftedRank

/-!
# Real comparison complexity of lifted pebbling search

The target clause and the propagation clauses are subcube answers. Combining the
subcube simulation with the alternating-tree bound gives linear real communication
in the reversible visiting price, with a fixed eight-bit index.
-/

public section

namespace Cslib.Pebbling

open Communication.Lifting Cslib.Logic.PL.StabbingPlanes

/-- A real comparison tree for the lifted pebbling contradiction has depth linear
in the reversible visiting price. It may compare arbitrary functions of the two
private inputs. No bound on the indegree is needed. -/
theorem le_real_depth_of_pebblingClause {V : Type*} [Finite V] [DecidableEq V]
    {G : Digraph V} {t : V} {d : ℕ} (hne : ¬ ReversiblePebblable G (d - 1) t)
    (p : RealProtocol (V → IndexAddress) (V → IndexAddress → Bool) (Option V))
    (hp : ∀ x y, PebblingClause G t (fun v => y v (x v)) (p.run x y)) :
    d ≤ 3100 * p.depth + 15 := by
  classical
  let := Fintype.ofFinite V
  let S : Option V → Finset V
    | none => {t}
    | some v => insert v (Finset.univ.filter fun u => G.Adj u v)
  have hs (i : Option V) (z z' : V → Bool) (hz : PebblingClause G t z i) :
      PebblingClause G t z' i ↔ ∀ j ∈ S i, z' j = z j := by
    cases i with
    | none => simp [S, PebblingClause, show z t = true from hz]
    | some v =>
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hz' j hj
        rcases hj with rfl | h
        · exact hz'.1.trans hz.1.symm
        · exact (hz'.2 _ h).trans (hz.2 _ h).symm
      · intro h
        exact ⟨(h v (.inl rfl)).trans hz.1, fun j hj => (h j (.inr hj)).trans (hz.2 j hj)⟩
  obtain ⟨q, hq, hv⟩ := exists_protocol_of_subcube_search (PebblingClause G t) S hs p hp
  have := le_depth_of_pebblingClause hne q hv
  omega

end Cslib.Pebbling
