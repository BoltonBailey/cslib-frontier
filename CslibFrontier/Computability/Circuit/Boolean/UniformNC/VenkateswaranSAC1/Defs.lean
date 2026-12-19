/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded

/-!
# Semi-unbounded negation-normal Boolean circuits

Defines `Cslib.Circuits.Circuit.IsSemiUnboundedNNF`, the semi-unbounded negation-normal form
predicate for circuits over `Unbounded.signature` used by Venkateswaran's characterization
`LogCFL = L`-uniform `SAC¹` ([Venkateswaran1991], [Vollmer1999]).

## Main definitions

* `Cslib.Circuits.Circuit.IsSemiUnboundedNNF`: every `.and m` gate has fan-in `m ≤ 2` and every
  `.not` gate reads an input wire `.input i` directly.

## References

* [H. Venkateswaran, *Properties that characterize LOGCFL*, J. Comput. Syst. Sci. 43(2):380–404,
  1991][Venkateswaran1991]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

namespace Cslib.Circuits.Boolean

open Cslib.Circuits

/-- A circuit over `Unbounded.signature` is in *semi-unbounded negation-normal form* when every
conjunction has fan-in at most `2` and every negation reads an input wire directly (so negations
never appear above unbounded disjunctions). -/
@[expose] public def _root_.Cslib.Circuits.Circuit.IsSemiUnboundedNNF {n o : ℕ}
    (C : Circuit Unbounded.signature n o) : Prop :=
  ∀ k : Fin C.size,
    match (C.program.lines k).op with
    | .and m => m ≤ 2
    | .not => ∀ a, ∃ i : Fin n, (C.program.lines k).wires a = .input i
    | .or _ => True

end Cslib.Circuits.Boolean
