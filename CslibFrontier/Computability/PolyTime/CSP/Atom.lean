/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.AtomProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Polynomial-time atom/probe rotation certificate

The input count is unary. The output has exactly four entries per argument, with each
entry computed using binary arithmetic. The occurrence initializer supplies this count
from the length of the scope list.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Graph Turing.MultiTapeTM

/-- Construct the complete numeric atom/probe table in plain polynomial time from a unary
argument count. Binary arithmetic never supplies the range clock. -/
theorem computableInPolyTime_atomBoundaryCertificate :
    ComputableInPolyTime atomBoundaryCertificate encUnary encRotationCertificate := by
  have hn : ComputableInPolyTime (fun n : ℕ => 4 * n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const 4) .id'
  have hr := ComputableInPolyTime.unary_range' hn
  have hentry : ComputableInPolyTime (fun p : ℕ × ℕ => atomBoundaryEntry p.1 p.2)
      (encPair encUnary encUnary) encNat := by
    have hN := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.fst encUnary encUnary)
    have hD := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encUnary encUnary)
    have he := ComputableInPolyTime.binary_div' hD (ComputableInPolyTime.const 2)
    have hmod := ComputableInPolyTime.binary_mod' hD (ComputableInPolyTime.const 2)
    have htwo := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hN
    have hreverse := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_sub' htwo (ComputableInPolyTime.const 1)) he)
    have hb := ComputableInPolyTime.ite_decide (ComputableInPolyTime.binary_lt' he hN)
      (ComputableInPolyTime.const 0) hN
    have hk := ComputableInPolyTime.binary_sub' he hb
    have hk1 := ComputableInPolyTime.binary_add' hk (ComputableInPolyTime.const 1)
    have hwrap := ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hk1 hN)
      (ComputableInPolyTime.const 0) hk1
    have hodd := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.binary_add' hb hwrap)) (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hmod (ComputableInPolyTime.const 0)) hreverse hodd
  have htable := ComputableInPolyTime.mapWithInput (f := atomBoundaryEntry) hr hentry
  exact (encRotationCertificate_mk_polyTime htable).of_enc_eq (fun _ => rfl)

end Cslib.Complexity.CSP.OrderedBoundary
