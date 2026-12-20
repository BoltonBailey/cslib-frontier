/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Languages.Digital.NetlistText
import CslibFrontier.Languages.Digital.Period
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IterateMulVec

/-! # Tests for the period of a 23-bit LFSR, by the factorization route

The feedback polynomial `x^23 + x^18 + 1` (code `lfsr23Poly`) is certified primitive from the
factorization `2^23 - 1 = 47 * 178481`, with Pratt certificates for both factors
(`Cslib.OrderCert.irreducible_and_orderOf_root`). The Fibonacci and the Galois LFSR are read from
text, their state matrices are checked to be companion matrices, both have period
`2^23 - 1 = 8388607` from every nonzero state, and a similarity certificate relates them.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DigitalLfsr23

open Cslib Cslib.Digital Cslib.Digital.Text
open scoped Matrix

/-- `x^23 + x^18 + 1` as a code. -/
abbrev lfsr23Poly : ℕ := 2 ^ 23 + 2 ^ 18 + 1

theorem lfsr23Poly_log2 : lfsr23Poly.log2 = 23 := by decide +kernel

/-- The Pratt certificate for `47` and `178481`, the prime factors of `2^23 - 1`. -/
def pratt23 : List Pratt.Step :=
  [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩, ⟨11, 2, [2, 5]⟩, ⟨23, 5, [2, 11]⟩,
    ⟨47, 5, [2, 23]⟩, ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩, ⟨178481, 3, [2, 2, 2, 2, 5, 23, 97]⟩]

/-- **`178481` is prime**, by its Pratt certificate checked in the kernel. -/
theorem prime_178481 : Nat.Prime 178481 :=
  Pratt.prime_of_certifies (cert := pratt23) (by decide +kernel)

/-- The order certificate: `2^23 - 1 = 47 * 178481`. -/
def cert23 : OrderCert where
  factors := [47, 178481]
  primes := pratt23

/-- **`x^23 + x^18 + 1` is primitive**, by the factorization route. -/
theorem lfsr23Poly_primitive : Irreducible (polyOfCode lfsr23Poly) ∧
    orderOf (AdjoinRoot.root (polyOfCode lfsr23Poly)) = 2 ^ lfsr23Poly.log2 - 1 :=
  OrderCert.irreducible_and_orderOf_root (c := cert23) (by decide +kernel)

/-! ### The Fibonacci form -/

/-- A Fibonacci LFSR for `x^23 + x^18 + 1`: `s(t+23) = s(t+18) + s(t)`. -/
def fibText : String := ".title 23-bit Fibonacci LFSR, x^23 + x^18 + 1
FF0 dff q0 q1
FF1 dff q1 q2
FF2 dff q2 q3
FF3 dff q3 q4
FF4 dff q4 q5
FF5 dff q5 q6
FF6 dff q6 q7
FF7 dff q7 q8
FF8 dff q8 q9
FF9 dff q9 q10
FF10 dff q10 q11
FF11 dff q11 q12
FF12 dff q12 q13
FF13 dff q13 q14
FF14 dff q14 q15
FF15 dff q15 q16
FF16 dff q16 q17
FF17 dff q17 q18
FF18 dff q18 q19
FF19 dff q19 q20
FF20 dff q20 q21
FF21 dff q21 q22
FF22 dff q22 fb
U1 xor fb q18 q0
.end
"

/-- The netlist that `fibText` describes: signals `0` to `22` are `q0` to `q22`, `23` is `fb`. -/
abbrev fibParsed : ParsedNetlist where
  netlist := { inputs := 0
               next := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
                 21, 22, 23]
               gates := [(.xor, [18, 0])] }
  inputNames := []
  regInsts := ["FF0".toList, "FF1".toList, "FF2".toList, "FF3".toList, "FF4".toList, "FF5".toList,
    "FF6".toList, "FF7".toList, "FF8".toList, "FF9".toList, "FF10".toList, "FF11".toList,
    "FF12".toList, "FF13".toList, "FF14".toList, "FF15".toList, "FF16".toList, "FF17".toList,
    "FF18".toList, "FF19".toList, "FF20".toList, "FF21".toList, "FF22".toList]
  regNames := ["q0".toList, "q1".toList, "q2".toList, "q3".toList, "q4".toList, "q5".toList,
    "q6".toList, "q7".toList, "q8".toList, "q9".toList, "q10".toList, "q11".toList,
    "q12".toList, "q13".toList, "q14".toList, "q15".toList, "q16".toList, "q17".toList,
    "q18".toList, "q19".toList, "q20".toList, "q21".toList, "q22".toList]
  gateInsts := ["U1".toList]
  gateNames := ["fb".toList]

/-- The Fibonacci LFSR. -/
abbrev fib : Netlist := fibParsed.netlist

/-- The reading of the text. -/
theorem fibText_parse : parse fibText = .ok fibParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **Companion check** for the Fibonacci form. -/
theorem fib_stateMatrix : fib.stateMatrix = companion 23 lfsr23Poly.testBit := by
  decide +kernel

/-- **The 23-bit Fibonacci LFSR has period `2^23 - 1` from every nonzero state.** -/
theorem fib_minimalPeriod {x : BitString 23} (hx : x ≠ 0) :
    Function.minimalPeriod (fib.step 0) x = 8388607 := by
  have h := fib.minimalPeriod_step_of_primitive (by decide +kernel) (by decide +kernel)
    (by rw [fib_stateMatrix]; exact aeval_companion lfsr23Poly_log2)
    lfsr23Poly_primitive hx
  rwa [lfsr23Poly_log2] at h

/-! ### The Galois form -/

/-- A Galois LFSR for `x^23 + x^18 + 1`: the register shifts up, `q0` takes `q22`, and `q18`
takes `q17 + q22`. -/
def galText : String := ".title 23-bit Galois LFSR, x^23 + x^18 + 1
FF0 dff q0 q22
FF1 dff q1 q0
FF2 dff q2 q1
FF3 dff q3 q2
FF4 dff q4 q3
FF5 dff q5 q4
FF6 dff q6 q5
FF7 dff q7 q6
FF8 dff q8 q7
FF9 dff q9 q8
FF10 dff q10 q9
FF11 dff q11 q10
FF12 dff q12 q11
FF13 dff q13 q12
FF14 dff q14 q13
FF15 dff q15 q14
FF16 dff q16 q15
FF17 dff q17 q16
FF18 dff q18 t
FF19 dff q19 q18
FF20 dff q20 q19
FF21 dff q21 q20
FF22 dff q22 q21
U1 xor t q17 q22
.end
"

/-- The netlist that `galText` describes: signals `0` to `22` are `q0` to `q22`, `23` is `t`. -/
abbrev galParsed : ParsedNetlist :=
  { fibParsed with
    netlist := { inputs := 0
                 next := [22, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 18,
                   19, 20, 21]
                 gates := [(.xor, [17, 22])] }
    gateNames := ["t".toList] }

/-- The Galois LFSR. -/
abbrev gal : Netlist := galParsed.netlist

/-- The reading of the text. -/
theorem galText_parse : parse galText = .ok galParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **Companion check** for the Galois form: the transposed companion matrix. -/
theorem gal_stateMatrix : gal.stateMatrix = (companion 23 lfsr23Poly.testBit)ᵀ := by
  decide +kernel

/-- **The 23-bit Galois LFSR has period `2^23 - 1` from every nonzero state.** -/
theorem gal_minimalPeriod {x : BitString 23} (hx : x ≠ 0) :
    Function.minimalPeriod (gal.step 0) x = 8388607 := by
  have h := gal.minimalPeriod_step_of_primitive (by decide +kernel) (by decide +kernel)
    (by rw [gal_stateMatrix]; exact aeval_companion_transpose lfsr23Poly_log2)
    lfsr23Poly_primitive hx
  rwa [lfsr23Poly_log2] at h

/-! ### The similarity certificate -/

/-- The similarity certificate `T`, with `T C_F = C_G T`. -/
abbrev simT : Matrix (Fin 23) (Fin 23) Bool :=
  ofRows 23 [1, 4325376, 2162688, 1081344, 540672, 270336,
    135168, 67584, 33792, 16896, 8448, 4224,
    2112, 1056, 528, 264, 132, 66,
    32, 16, 8, 4, 2]

/-- The left inverse of `simT`. -/
abbrev simT' : Matrix (Fin 23) (Fin 23) Bool :=
  ofRows 23 [1, 4194304, 2097152, 1048576, 524288, 262144,
    4325376, 2162688, 1081344, 540672, 270336, 4329472,
    2164736, 1082368, 541184, 270592, 4329600, 2164800,
    1082400, 541200, 270600, 4329604, 2164802]

/-- **The similarity certificate checks**: `T' T = 1` and `T C_F = C_G T`. -/
theorem sim_check : simT' * simT = 1 ∧
    simT * companion 23 lfsr23Poly.testBit = (companion 23 lfsr23Poly.testBit)ᵀ * simT := by
  decide +kernel

/-- **The two forms generate the same sequences**: `T` maps each Fibonacci state to a Galois
state with the same period, and each readout of one is a readout of the other. -/
theorem fib_gal (x : BitString 23) (t : ℕ) :
    Function.minimalPeriod (gal.step 0) (simT *ᵥ x) = Function.minimalPeriod (fib.step 0) x ∧
      ∀ w : BitString 23, w ⬝ᵥ (fib.step 0)^[t] x =
        (w ᵥ* simT') ⬝ᵥ (gal.step 0)^[t] (simT *ᵥ x) := by
  rw [fib.step_zero_eq_mulVec (by decide +kernel) (by decide +kernel),
    gal.step_zero_eq_mulVec (by decide +kernel) (by decide +kernel),
    Cslib.ForMathlib.Matrix.iterate_mulVec, Cslib.ForMathlib.Matrix.iterate_mulVec,
    fib_stateMatrix, gal_stateMatrix]
  exact ⟨minimalPeriod_mulVec_of_similar sim_check.1 sim_check.2 x,
    fun w => (readout_of_similar sim_check.1 sim_check.2 t).1 w x⟩

end CslibFrontierTests.DigitalLfsr23
