/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.Geometry.LampGraph

/-! Tests for lists as lamp reports. -/

namespace CslibFrontierTests.LampGraph

open Cslib Cslib.Placement Cslib.Placement.Lamp

-- Changing the label is a move.
example : Adj (d := 2) (J := 1) (fun _ : Unit => (∅ : Finset (Fin 2))) (fun _ => 0, none)
    (fun _ => 0, some ()) :=
  ⟨by simp, .inl (some ()), trivial, rfl⟩

-- With a list holding every increment, the graph is connected.
example (u v : State 3 2 Unit) :
    Relation.ReflTransGen (Adj (fun _ : Unit => (Finset.univ : Finset (Fin 3)))) u v :=
  reflTransGen_adj _ (fun δ => ⟨(), Finset.mem_univ δ⟩) u v

end CslibFrontierTests.LampGraph
