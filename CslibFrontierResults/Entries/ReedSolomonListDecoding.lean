/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.PolyTime.FieldOps.ListDecoding

/-!
# Reed–Solomon list decoding

An independent machine formulation of Sudan and Guruswami–Sudan decoding using
Roth–Ruckenstein root finding. See [GuruswamiRudraSudan2019, §12.2] for the algorithms.
-/

register_result "reed-solomon-list-decoding" where
  title := "Polynomial-time Sudan and Guruswami–Sudan decoding with unary field size"
  topic := "coding theory"
  original := true
  sources := []
  theorems := [
    Cslib.FieldOps.Lawful.mem_sudanDecode_iff,
    Cslib.FieldOps.Lawful.mem_gsDecode_iff,
    Cslib.FieldOps.Lawful.length_rsDecode_mul_le,
    Cslib.FieldOps.sudanDecode_polyTime,
    Cslib.FieldOps.gsDecode_polyTime
  ]
  scope := "At n distinct points over a represented finite field, recover exactly the \
    polynomials of degree below k ≥ 1 within e errors when (n − e)² exceeds 2n(k − 1) \
    or n(k − 1), respectively, using natural subtraction. The multi-tape bounds over \
    varying prime fields charge the modulus, dimension and radius in unary and field \
    elements in binary. Enumeration costs polynomial time in the field size. The \
    general binary-modulus runtime and soft-decision decoding are outside this entry."
