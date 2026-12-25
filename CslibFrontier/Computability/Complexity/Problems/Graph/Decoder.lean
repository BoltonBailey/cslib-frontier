/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph

/-!
# Total decoder for encoded graphs

Provides the total polynomial-time decoder `Cslib.Complexity.Graph.decoder` along
`Cslib.Complexity.encGraph` (definitions only).

## Main definitions

* `Cslib.Complexity.Graph.decoder`: total polynomial-time decoder for `encGraph`.
-/

public section

namespace Cslib.Complexity.Graph

open Turing.MultiTapeTM

/-- The total decoder of `encGraph`. -/
def decoder : Decoder encGraph :=
  (Decoder.pair (.list .nat) (.list (.pair .nat .nat))).map (fun p => ⟨p.1, p.2⟩)
    (fun G => (G.vertices, G.edges)) (fun _ => rfl) fun _ => rfl

end Cslib.Complexity.Graph
