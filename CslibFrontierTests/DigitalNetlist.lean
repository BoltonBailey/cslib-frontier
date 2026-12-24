/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Digital.Circuit
meta import CslibFrontier.Languages.Digital.Cone
import CslibFrontier.Languages.Digital.Period
import CslibFrontier.Languages.Digital.NetlistPrint
import CslibFrontier.Computability.Circuit.Boolean.Iteration
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IterateMulVec
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import Mathlib.NumberTheory.LucasLehmer
import CslibFrontier.Tactic.DecideParse

/-! # Tests for digital netlist text, step maps and linearity by structure

* **A 7-bit Fibonacci LFSR** with feedback polynomial `x^7 + x^6 + 1` (`lfsrText`): the text is
  read as the explicit netlist `lfsrParsed`, which is in the printable normal form, so it is
  also read back from its printed text (the other texts are not printed). Its next-state logic
  is one `XOR` gate, so its step map is `𝔽₂`-linear by `Cslib.Digital.Netlist.isLinearMap_step`,
  with no evaluation on any state.
  The step map is computed on a few states by `decide +kernel`, and its state returns after
  `127 = 2^7 - 1` cycles from a unit state.
* **An affine variant** with an `XNOR` tap (`xnorText`, gates written before the flip-flops
  they feed): affine by `Cslib.Digital.Netlist.isAffine_step`, not linear by structure, and it
  maps `0` to a nonzero state, with the all-ones state fixed.
* **An LFSR with an input** XORed into the feedback (`inputText`, its two dependent gates
  written in reverse order, which the reader sorts): linear in the input and the state together.
* **A malformed netlist**, built directly (`rawNetlist`): a missing operand, a read of a gate
  not yet evaluated and a read of a nonexistent signal all give `false`.
* **Rejections**: a combinational loop, with the nets of the loop in the message; a net with two
  drivers, a net without a driver, two instances with one name, an unsupported instance type, a
  wrong number of pins and a missing `.end`.
* **The iteration library**: the LFSR's step map is a De Morgan circuit with at most `6` gates,
  so `Cslib.Circuits.Boolean.Iteration.fixed_power` bounds circuits for its iterates.
* **The period**: the LFSR's state matrix is the companion matrix of `x^7 + x^6 + 1`, which is
  primitive by Lucas-Lehmer for `127 = 2^7 - 1` and the order check, so every nonzero state has
  period `127`. A Galois form read from text has the transposed companion matrix and the same
  periods, related to the Fibonacci form by a checked similarity certificate.
* **A refuted variant**: with the tap moved, `x^7 + x^5 + 1` is reducible, the order check fails,
  `X` has order `93`, every state returns after `93` cycles and the unit state has period `93`.
* **Coprimality**: run together with a system of period `2^k`, the LFSR has combined period
  `127 * 2^k`.
* **Materialized multi-cycle simulation**: executable `#guard` checks exercise `Netlist.run`,
  `Netlist.step`, and `Netlist.value` up to cycles `64`, `65`, `109`, `127`, `128`, and `254` on
  7-, 8-, and 64-flip-flop netlists (including multi-output `List.ofFn` projections) as well as
  malformed and 0-register boundary netlists, alongside a kernel-checked boundary witness.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DigitalNetlist

open Cslib Cslib.Digital Cslib.Digital.Text
open scoped Matrix

/-! ### A 7-bit Fibonacci LFSR, `x^7 + x^6 + 1` -/

/-- A Fibonacci LFSR for `x^7 + x^6 + 1`: the register holds `s_t` to `s_{t+6}` in `q0` to `q6`
and shifts down, with `s_{t+7} = s_{t+6} + s_t` entering at `q6`. -/
def lfsrText : String := ".title 7-bit Fibonacci LFSR, x^7 + x^6 + 1
* the register shifts towards q0
FF0 dff q0 q1
FF1 dff q1 q2
FF2 dff q2 q3
FF3 dff q3 q4
FF4 dff q4 q5
FF5 dff q5 q6
FF6 dff q6 fb
* the feedback s(t+7) = s(t+6) + s(t)
U1 xor fb q6 q0
.end
"

/-- The netlist that `lfsrText` describes: signals `0` to `6` are `q0` to `q6` and signal `7`
is `fb`. -/
abbrev lfsrParsed : ParsedNetlist where
  netlist := { inputs := 0, next := [1, 2, 3, 4, 5, 6, 7], gates := [(.xor, [6, 0])] }
  inputNames := []
  regInsts := ["FF0".toList, "FF1".toList, "FF2".toList, "FF3".toList, "FF4".toList,
    "FF5".toList, "FF6".toList]
  regNames := ["q0".toList, "q1".toList, "q2".toList, "q3".toList, "q4".toList, "q5".toList,
    "q6".toList]
  gateInsts := ["U1".toList]
  gateNames := ["fb".toList]

/-- The LFSR. -/
abbrev lfsr : Netlist := lfsrParsed.netlist

/-- **The reading of the text.** -/
theorem lfsrText_parse : parse lfsrText = .ok lfsrParsed := by
  decide_parse

/-- The netlist is in the printable normal form, so its printed text reads back. -/
theorem lfsr_print : parse (print lfsrParsed) = .ok lfsrParsed :=
  parse_print (by decide +kernel)

/-- **The LFSR's step map is `𝔽₂`-linear**, by structure. -/
theorem lfsr_isLinearMap :
    IsLinearMap Bool fun z : BitString lfsr.inputs × BitString lfsr.regs => lfsr.step z.1 z.2 :=
  lfsr.isLinearMap_step (by decide +kernel)

/-- The unit state `1 0 0 0 0 0 0` steps to `0 0 0 0 0 0 1`, and that to `0 0 0 0 0 1 1`. -/
theorem lfsr_step :
    lfsr.step 0 (![true, false, false, false, false, false, false] : BitString 7) =
        ![false, false, false, false, false, false, true] ∧
      lfsr.step 0 (![false, false, false, false, false, false, true] : BitString 7) =
        ![false, false, false, false, false, true, true] := by
  decide +kernel

/-- From a unit state, the state returns after `2^7 - 1 = 127` cycles. -/
theorem lfsr_iterate_127 :
    (lfsr.step 0)^[127] (![true, false, false, false, false, false, false] : BitString 7) =
      ![true, false, false, false, false, false, false] := by
  decide +kernel

/-- **The matrix of the LFSR**, read off from the steps from the unit states: the companion
matrix of `x^7 + x^6 + 1` (ones above the diagonal, and the last row `1 0 0 0 0 0 1`). -/
theorem lfsr_stateMatrix :
    lfsr.stateMatrix = Matrix.of ![![false, true, false, false, false, false, false],
      ![false, false, true, false, false, false, false],
      ![false, false, false, true, false, false, false],
      ![false, false, false, false, true, false, false],
      ![false, false, false, false, false, true, false],
      ![false, false, false, false, false, false, true],
      ![true, false, false, false, false, false, true]] := by
  decide +kernel

/-- So the step map is `x ↦ C x` with this matrix. -/
theorem lfsr_step_eq_mulVec (x : BitString 7) :
    lfsr.step 0 x = lfsr.stateMatrix *ᵥ x := by
  have h := lfsr.step_eq_mulVec (by decide +kernel) 0 x
  have h0 : lfsr.step 0 0 = 0 := by decide +kernel
  rw [h, h0, Matrix.mulVec_zero, zero_add, add_zero]

/-- **The iteration library applies**: every iterate of the LFSR's step map has a De Morgan
circuit within the budget of `Cslib.Circuits.Boolean.Iteration.fixed_power`, for a step circuit
of `4 * 1 + 2 = 6` gates. -/
example (T L : ℕ) (hL : 0 < L) (hLN : L ≤ 2 ^ 7) :
    ∃ out : Circuits.Circuit Circuits.Boolean.signature 7 7,
      out.Computes Circuits.Boolean.interpretation (lfsr.step 0)^[T] ∧
      out.size ≤ 40000 * Circuits.Boolean.Iteration.powerBudget 7 6 (2 ^ 7) L := by
  obtain ⟨c, hc, hsize⟩ := lfsr.exists_circuit_step 0
  obtain ⟨out, hout, hosize⟩ := Circuits.Boolean.Iteration.fixed_power 7 c T L hL hLN
  have heq : c.eval Circuits.Boolean.interpretation = lfsr.step 0 := funext hc
  refine ⟨out, by rwa [heq] at hout, hosize.trans ?_⟩
  unfold Circuits.Boolean.Iteration.powerBudget
  have : c.size ≤ 6 := hsize
  gcongr

/-! ### An affine variant with an `XNOR` tap -/

/-- The LFSR with an `XNOR` tap, its gate written before the flip-flops. -/
def xnorText : String := ".title 7-bit LFSR with an XNOR tap
U1 XNOR fb q6 q0
FF0 DFF q0 q1
FF1 DFF q1 q2
FF2 DFF q2 q3
FF3 DFF q3 q4
FF4 DFF q4 q5
FF5 DFF q5 q6
FF6 DFF q6 fb
.END
"

/-- The netlist that `xnorText` describes. -/
abbrev xnorParsed : ParsedNetlist :=
  { lfsrParsed with netlist := { lfsr with gates := [(.xnor, [6, 0])] } }

/-- The LFSR with an `XNOR` tap. -/
abbrev xnorLfsr : Netlist := xnorParsed.netlist

/-- The reading of the text, with the gate sorted before the flip-flops' numbering. -/
theorem xnorText_parse : parse xnorText = .ok xnorParsed := by
  decide_parse

/-- **The `XNOR` variant's step map is affine**, by structure. -/
theorem xnor_isAffine :
    BitString.IsAffine fun z : BitString xnorLfsr.inputs × BitString xnorLfsr.regs =>
      xnorLfsr.step z.1 z.2 :=
  xnorLfsr.isAffine_step (by decide +kernel)

/-- The structure is not linear: the step map sends `0` to the state `0 0 0 0 0 0 1`. -/
theorem xnor_step_zero :
    xnorLfsr.isLinear = false ∧
      xnorLfsr.step 0 0 = (![false, false, false, false, false, false, true] : BitString 7) := by
  decide +kernel

/-- The all-ones state is fixed. -/
theorem xnor_step_ones : xnorLfsr.step 0 (fun _ => true) = fun _ => true := by
  decide +kernel

/-! ### An LFSR with an input -/

/-- The LFSR with the input `din` XORed into its feedback, with its two gates written in the
reverse of their order of evaluation. -/
def inputText : String := ".title 7-bit LFSR with an input
.input din
FF0 dff q0 q1
FF1 dff q1 q2
FF2 dff q2 q3
FF3 dff q3 q4
FF4 dff q4 q5
FF5 dff q5 q6
FF6 dff q6 fb2
* the gates are written in reverse order: the reader sorts them
U2 xor fb2 fb din
U1 xor fb q6 q0
.end
"

/-- The netlist that `inputText` describes: signal `0` is `din`, `1` to `7` are `q0` to `q6`,
`8` is `fb` and `9` is `fb2`. -/
abbrev inputParsed : ParsedNetlist where
  netlist := { inputs := 1, next := [2, 3, 4, 5, 6, 7, 9]
               gates := [(.xor, [7, 1]), (.xor, [8, 0])] }
  inputNames := ["din".toList]
  regInsts := lfsrParsed.regInsts
  regNames := lfsrParsed.regNames
  gateInsts := ["U1".toList, "U2".toList]
  gateNames := ["fb".toList, "fb2".toList]

/-- The reading of the text, with `U1` sorted before `U2`, which reads its output. -/
theorem inputText_parse : parse inputText = .ok inputParsed := by
  decide_parse

/-- **Linear in the input and the state together.** -/
theorem input_isLinearMap :
    IsLinearMap Bool fun z : BitString inputParsed.netlist.inputs ×
        BitString inputParsed.netlist.regs => inputParsed.netlist.step z.1 z.2 :=
  inputParsed.netlist.isLinearMap_step (by decide +kernel)

/-! ### A malformed netlist: reads that default to `false` -/

/-- A netlist that is not well formed, built directly: gate `0` (signal `4`) has no operand,
gate `1` (signal `5`) reads gate `2` (signal `6`), which is evaluated after it, gate `2` reads
the signal `100`, which does not exist, and flip-flop `3` reads it too. -/
abbrev rawNetlist : Netlist where
  inputs := 0
  next := [4, 5, 6, 100]
  gates := [(.not, []), (.not, [6]), (.not, [100])]

/-- The netlist is not well formed, and the reader's text could not describe it. -/
theorem rawNetlist_not_wellFormed : rawNetlist.WellFormed = false := by
  decide +kernel

/-- **Every such read gives `false`**, from any state (here all ones): the missing operand, the
read of gate `2` before it is evaluated (its value in the same cycle is `true`) and the
nonexistent signal, so the three `NOT` gates give `true`, while flip-flop `3` reads `false`. -/
theorem rawNetlist_step :
    rawNetlist.signals 0 (fun _ => true) = [true, true, true, true, true, true, true] ∧
      rawNetlist.step 0 (fun _ => true) = (![true, true, true, false] : BitString 4) := by
  decide +kernel

/-! ### Rejections -/

/-- **A combinational loop** `x → y → x` through an `AND` and an `OR` gate. -/
def loopText : String := ".title a loop
.input a
FF1 dff q y
U1 and x a y
U2 or y x q
.end
"

/-- The loop is rejected, with its nets in the message. -/
theorem loopText_rejected :
    parse loopText = .error "combinational loop: x -> y -> x" := by
  decide_parse

/-- A loop through a flip-flop is not combinational, and is accepted. -/
theorem shift_accepted : (parse ".title
FF1 dff q y
U1 not y q
.end").toOption.isSome = true := by
  decide +kernel

/-- A net driven by an input and by a flip-flop is rejected. -/
theorem twoDrivers_rejected :
    parse ".title\n.input a\nFF1 dff a a\n.end" =
      .error "net with two drivers: a" := by
  decide_parse

/-- A pin on a net without a driver is rejected. -/
theorem undriven_rejected :
    parse ".title\nFF1 dff q z\n.end" = .error "net without a driver: z" := by
  decide_parse

/-- Resolution checks flip-flop inputs before gate operands even when the gate is earlier. -/
theorem flipFlop_undriven_first :
    parse ".title\ng not y z\nff dff q w\n.end" = .error "net without a driver: w" := by
  decide_parse

/-- Two instances with one name are rejected. -/
theorem twoInstances_rejected :
    parse ".title\nFF1 dff q r\nFF1 dff r q\n.end" = .error "two instances named FF1" := by
  decide_parse

/-- An unsupported instance type is rejected. -/
theorem nand_rejected :
    parse ".title\nFF1 dff q y\nU1 nand y q q\n.end" =
      .error "unsupported instance: U1 nand" := by
  decide_parse

/-- A gate with the wrong number of pins is rejected. -/
theorem pins_rejected :
    parse ".title\nFF1 dff q y\nU1 not y q q\n.end" =
      .error "wrong number of pins: U1" := by
  decide_parse

/-- A text without `.end` is rejected. -/
theorem missingEnd_rejected : parse ".title\nFF1 dff q q\n" = .error "missing .end" := by
  decide_parse

/-! ### The period of the 7-bit LFSR, by Lucas-Lehmer -/

/-- The feedback polynomial `x^7 + x^6 + 1` as a code. -/
abbrev lfsrPoly : ℕ := 0b11000001

/-- **Companion check**: the extracted state matrix is the Fibonacci companion matrix of
`x^7 + x^6 + 1`. -/
theorem lfsr_stateMatrix_companion : lfsr.stateMatrix = companion 7 lfsrPoly.testBit := by
  decide +kernel

theorem lfsrPoly_log2 : lfsrPoly.log2 = 7 := by decide +kernel

/-- **Lucas-Lehmer**: `2^7 - 1 = 127` is prime, by Mathlib's test evaluated in the kernel. -/
theorem mersenne_seven_prime : (mersenne 7).Prime :=
  lucas_lehmer_sufficiency 7 (by decide) (show lucasLehmerResidue 7 = 0 by decide +kernel)

/-- **`x^7 + x^6 + 1` is primitive**: the order check with the single factor `127`, a Mersenne
prime. -/
theorem lfsrPoly_primitive : Irreducible (polyOfCode lfsrPoly) ∧
    orderOf (AdjoinRoot.root (polyOfCode lfsrPoly)) = 2 ^ lfsrPoly.log2 - 1 :=
  irreducible_and_orderOf_root_of_checkOrder (factors := [mersenne 7])
    (List.forall_mem_singleton.2 mersenne_seven_prime) (by decide +kernel)

/-- **The 7-bit LFSR has period `127` from every nonzero state.** -/
theorem lfsr_minimalPeriod {x : BitString 7} (hx : x ≠ 0) :
    Function.minimalPeriod (lfsr.step 0) x = 127 := by
  have h := lfsr.minimalPeriod_step_of_primitive (by decide +kernel) (by decide +kernel)
    (by rw [lfsr_stateMatrix_companion]; exact aeval_companion lfsrPoly_log2)
    lfsrPoly_primitive hx
  rwa [lfsrPoly_log2] at h

/-! ### The Galois form, and the similarity certificate -/

/-- A Galois LFSR for `x^7 + x^6 + 1`: the register shifts up, `q0` takes `q6`, and `q6` takes
`q5 + q6`. -/
def galoisText : String := ".title 7-bit Galois LFSR, x^7 + x^6 + 1
FF0 dff q0 q6
FF1 dff q1 q0
FF2 dff q2 q1
FF3 dff q3 q2
FF4 dff q4 q3
FF5 dff q5 q4
FF6 dff q6 t
U1 xor t q5 q6
.end
"

/-- The netlist that `galoisText` describes: signals `0` to `6` are `q0` to `q6`, `7` is `t`. -/
abbrev galoisParsed : ParsedNetlist :=
  { lfsrParsed with
    netlist := { inputs := 0, next := [6, 0, 1, 2, 3, 4, 7], gates := [(.xor, [5, 6])] }
    gateNames := ["t".toList] }

/-- The Galois LFSR. -/
abbrev galois : Netlist := galoisParsed.netlist

/-- The reading of the text. -/
theorem galoisText_parse : parse galoisText = .ok galoisParsed := by
  decide_parse

/-- **Companion check**: the Galois state matrix is the transposed companion matrix. -/
theorem galois_stateMatrix_companion : galois.stateMatrix = (companion 7 lfsrPoly.testBit)ᵀ := by
  decide +kernel

/-- **The Galois LFSR has period `127` from every nonzero state.** -/
theorem galois_minimalPeriod {x : BitString 7} (hx : x ≠ 0) :
    Function.minimalPeriod (galois.step 0) x = 127 := by
  have h := galois.minimalPeriod_step_of_primitive (by decide +kernel) (by decide +kernel)
    (by rw [galois_stateMatrix_companion]
        exact aeval_companion_transpose lfsrPoly_log2)
    lfsrPoly_primitive hx
  rwa [lfsrPoly_log2] at h

/-- The similarity certificate `T`, with `T C_F = C_G T`. -/
abbrev simT : Matrix (Fin 7) (Fin 7) Bool := ofRows 7 [1, 96, 48, 24, 12, 6, 2]

/-- The left inverse of `simT`. -/
abbrev simT' : Matrix (Fin 7) (Fin 7) Bool := ofRows 7 [1, 64, 96, 112, 120, 124, 126]

/-- **The similarity certificate checks**: `T' T = 1` and `T C_F = C_G T`. -/
theorem sim_check : simT' * simT = 1 ∧ simT * lfsr.stateMatrix = galois.stateMatrix * simT := by
  decide +kernel

/-- **Fibonacci and Galois forms generate the same sequences**: `T` maps each Fibonacci state to
a Galois state with the same period, and each readout of one form is a readout of the other. -/
theorem fibonacci_galois (x : BitString 7) (t : ℕ) :
    Function.minimalPeriod (galois.step 0) (simT *ᵥ x) =
        Function.minimalPeriod (lfsr.step 0) x ∧
      ∀ w : BitString 7, w ⬝ᵥ (lfsr.step 0)^[t] x =
        (w ᵥ* simT') ⬝ᵥ (galois.step 0)^[t] (simT *ᵥ x) := by
  rw [lfsr.step_zero_eq_mulVec (by decide +kernel) (by decide +kernel),
    galois.step_zero_eq_mulVec (by decide +kernel) (by decide +kernel),
    Cslib.ForMathlib.Matrix.iterate_mulVec, Cslib.ForMathlib.Matrix.iterate_mulVec]
  exact ⟨minimalPeriod_mulVec_of_similar sim_check.1 sim_check.2 x,
    fun w => (readout_of_similar sim_check.1 sim_check.2 t).1 w x⟩

/-! ### A refuted variant: `x^7 + x^5 + 1` is not primitive -/

/-- The LFSR with the tap moved to `q5`: feedback polynomial `x^7 + x^5 + 1`. -/
abbrev shortLfsr : Netlist := { lfsr with gates := [(.xor, [5, 0])] }

/-- `x^7 + x^5 + 1` as a code. -/
abbrev shortPoly : ℕ := 0b10100001

theorem shortLfsr_stateMatrix_companion :
    shortLfsr.stateMatrix = companion 7 shortPoly.testBit := by
  decide +kernel

/-- The order check for `127` fails. -/
theorem shortPoly_checkOrder : checkOrder [127] shortPoly 127 = false := by decide +kernel

/-- **`x^7 + x^5 + 1` is reducible** (it is `(x^2 + x + 1)(x^5 + x^4 + x^3 + x + 1)`), by trial
division. -/
theorem shortPoly_not_irreducible : ¬Irreducible (polyOfCode shortPoly) := by
  rw [← isIrreducibleCode_iff]
  decide +kernel

/-- The order certificate for `93 = 3 * 31`. -/
def shortCert : OrderCert where
  factors := [3, 31]
  primes := [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩, ⟨31, 3, [2, 3, 5]⟩]

/-- **`X` has order `93` modulo `x^7 + x^5 + 1`**, not `127`. -/
theorem shortPoly_orderOf : orderOf (AdjoinRoot.root (polyOfCode shortPoly)) = 93 :=
  OrderCert.orderOf_root (c := shortCert) (by decide +kernel)

/-- **Every state of the refuted variant returns after `93 < 127` cycles.** -/
theorem shortLfsr_isPeriodicPt (x : BitString 7) :
    Function.IsPeriodicPt (shortLfsr.step 0) 93 x :=
  shortLfsr.isPeriodicPt_step (by decide +kernel) (by decide +kernel)
    (by rw [shortLfsr_stateMatrix_companion]; exact aeval_companion (by decide +kernel))
    (by rw [← shortPoly_orderOf]; exact pow_orderOf_eq_one _) x

/-- The unit state has period exactly `93`. -/
theorem shortLfsr_minimalPeriod :
    Function.minimalPeriod (shortLfsr.step 0)
      (![true, false, false, false, false, false, false] : BitString 7) = 93 := by
  set x : BitString 7 := ![true, false, false, false, false, false, false]
  have h3 : ¬Function.IsPeriodicPt (shortLfsr.step 0) 3 x := by
    unfold Function.IsPeriodicPt Function.IsFixedPt; decide +kernel
  have h31 : ¬Function.IsPeriodicPt (shortLfsr.step 0) 31 x := by
    unfold Function.IsPeriodicPt Function.IsFixedPt; decide +kernel
  have hd := (shortLfsr_isPeriodicPt x).minimalPeriod_dvd
  have hdiv : Function.minimalPeriod (shortLfsr.step 0) x ∈ Nat.divisors 93 :=
    Nat.mem_divisors.2 ⟨hd, by decide⟩
  rw [show Nat.divisors 93 = {1, 3, 31, 93} by decide] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  rcases hdiv with h | h | h | h
  · exact absurd (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 (h ▸ one_dvd 3)) h3
  · exact absurd (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 (h ▸ dvd_rfl)) h3
  · exact absurd (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 (h ▸ dvd_rfl)) h31
  · exact h

/-! ### Coprimality with a modulator's period -/

/-- **Combined period with a power-of-two modulator**: run together with any system `g` whose
state `y` has period `2 ^ k`, the 7-bit LFSR from a nonzero state has combined period
`127 * 2 ^ k`. -/
theorem lfsr_combined_period {β : Type*} (g : β → β) (y : β) (k : ℕ)
    (hy : Function.minimalPeriod g y = 2 ^ k) {x : BitString 7} (hx : x ≠ 0) :
    Function.minimalPeriod (Prod.map (lfsr.step 0) g) (x, y) = 127 * 2 ^ k := by
  rw [Function.minimalPeriod_prodMap, lfsr_minimalPeriod hx, hy]
  exact ((by decide : Nat.Coprime 127 2).pow_right k).lcm_eq_mul

/-! ### Materialized multi-cycle simulation (`Netlist.run` and `Netlist.value`) -/

/-- An 8-flip-flop netlist whose first seven registers hold their state and whose eighth register
toggles via an `XOR` gate with input `0`. -/
private def toggle8Netlist : Netlist where
  inputs := 1
  next := [1, 2, 3, 4, 5, 6, 7, 9]
  gates := [(.xor, [0, 8])]

/-- An 8-flip-flop shift-feedback netlist (`q0` shifts out, `q7` takes `din ^^ q0`). -/
private def shiftFeedback8Netlist : Netlist where
  inputs := 1
  next := [2, 3, 4, 5, 6, 7, 8, 9]
  gates := [(.xor, [0, 1])]

/-- A 64-flip-flop shift-feedback netlist exercising multi-output `List.ofFn` state projections. -/
private def shiftFeedback64Netlist : Netlist where
  inputs := 1
  next := (List.range 64).map (· + 2)
  gates := [(.xor, [0, 1])]

private def loadThenRotate64 : ℕ → BitString shiftFeedback64Netlist.inputs :=
  fun t _ => decide (t < 64) && (t % 5 == 0)

private def zero64 : BitString shiftFeedback64Netlist.regs := fun _ => false

/-- A 0-register combinational `XOR` netlist exercising the `regs = 0` boundary. -/
private def combXorNetlist : Netlist where
  inputs := 2
  next := []
  gates := [(.xor, [0, 1])]

private def unit7 : BitString 7 := ![true, false, false, false, false, false, false]

-- Runtime regressions: multi-cycle `Netlist.run` and `Netlist.value` complete in milliseconds
-- without exponential per-register re-evaluation across cycles (`t = 9, 64, 65, 127, 254`).
set_option linter.hashCommand false in
#guard
  let constTrue : ℕ → BitString toggle8Netlist.inputs := fun _ _ => true
  let zero8 : BitString toggle8Netlist.regs := fun _ => false
  toggle8Netlist.value constTrue zero8 0 1 == false &&
    toggle8Netlist.value constTrue zero8 0 8 == false &&
    toggle8Netlist.value constTrue zero8 0 9 == true &&
    toggle8Netlist.value constTrue zero8 9 1 == false &&
    toggle8Netlist.value constTrue zero8 9 8 == true &&
    toggle8Netlist.value constTrue zero8 9 9 == false &&
    toggle8Netlist.run constTrue zero8 9 ⟨7, by decide⟩ == true &&
    toggle8Netlist.value constTrue zero8 64 1 == false &&
    toggle8Netlist.value constTrue zero8 64 8 == false &&
    toggle8Netlist.value constTrue zero8 64 9 == true &&
    toggle8Netlist.value constTrue zero8 65 8 == true &&
    toggle8Netlist.run constTrue zero8 65 ⟨7, by decide⟩ == true

set_option linter.hashCommand false in
#guard
  let pulse3 : ℕ → BitString shiftFeedback8Netlist.inputs := fun t _ => t % 3 == 0
  let zero8 : BitString shiftFeedback8Netlist.regs := fun _ => false
  List.ofFn (shiftFeedback8Netlist.run pulse3 zero8 9) ==
      [false, false, true, false, false, true, false, true] &&
    shiftFeedback8Netlist.value pulse3 zero8 9 3 == true &&
    shiftFeedback8Netlist.value pulse3 zero8 9 9 == true &&
    shiftFeedback8Netlist.value pulse3 zero8 9 99 == false &&
    List.ofFn (shiftFeedback8Netlist.run pulse3 zero8 64) ==
      [true, true, false, true, true, false, true, true] &&
    shiftFeedback8Netlist.value pulse3 zero8 64 9 == true &&
    shiftFeedback8Netlist.value pulse3 zero8 64 99 == false

set_option linter.hashCommand false in
#guard
  let zeroIn : ℕ → BitString lfsr.inputs := fun _ => 0
  List.ofFn (lfsr.run zeroIn unit7 0) == [true, false, false, false, false, false, false] &&
    List.ofFn (lfsr.run zeroIn unit7 1) == [false, false, false, false, false, false, true] &&
    List.ofFn (lfsr.run zeroIn unit7 127) == [true, false, false, false, false, false, false] &&
    List.ofFn (lfsr.run zeroIn unit7 254) == [true, false, false, false, false, false, false] &&
    lfsr.value zeroIn unit7 127 0 == true &&
    lfsr.value zeroIn unit7 127 1 == false &&
    lfsr.value zeroIn unit7 127 7 == true &&
    lfsr.value zeroIn unit7 128 0 == false &&
    lfsr.value zeroIn unit7 128 6 == true

-- Larger-register (`R = 64`, `t = 109, 128`) multi-output regressions exercising hoisted
-- `Netlist.runVec` and `Netlist.stepVec` materialization across `List.ofFn` and `Netlist.signals`.
set_option linter.hashCommand false in
#guard List.ofFn (shiftFeedback64Netlist.run loadThenRotate64 zero64 109) ==
  (List.range 64).map (fun j => ((j + 45) % 64) % 5 == 0)

set_option linter.hashCommand false in
#guard List.ofFn (shiftFeedback64Netlist.step (fun _ => false)
    (shiftFeedback64Netlist.run loadThenRotate64 zero64 109)) ==
  (List.range 64).map (fun j => ((j + 46) % 64) % 5 == 0)

set_option linter.hashCommand false in
#guard (shiftFeedback64Netlist.signals (loadThenRotate64 109)
    (shiftFeedback64Netlist.run loadThenRotate64 zero64 109)).drop 1 ==
  (List.range 64).map (fun j => ((j + 45) % 64) % 5 == 0) ++ [true]

set_option linter.hashCommand false in
#guard List.ofFn (shiftFeedback64Netlist.run loadThenRotate64 zero64 128) ==
  (List.range 64).map (fun j => j % 5 == 0)

-- Malformed netlist and 0-register boundary checks under compiled execution.
set_option linter.hashCommand false in
#guard
  let ones4 : BitString rawNetlist.regs := fun _ => true
  let zeroIn : ℕ → BitString rawNetlist.inputs := fun _ => 0
  rawNetlist.signals 0 ones4 == [true, true, true, true, true, true, true] &&
    List.ofFn (rawNetlist.step 0 ones4) == [true, true, true, false] &&
    List.ofFn (rawNetlist.run zeroIn ones4 1) == [true, true, true, false] &&
    List.ofFn (rawNetlist.run zeroIn ones4 16) == [true, true, true, false] &&
    rawNetlist.value zeroIn ones4 16 3 == false &&
    rawNetlist.value zeroIn ones4 16 4 == true &&
    rawNetlist.value zeroIn ones4 16 100 == false

set_option linter.hashCommand false in
#guard
  let altIn : ℕ → BitString combXorNetlist.inputs :=
    fun t i => if i.val == 0 then t % 2 == 1 else true
  combXorNetlist.value altIn Fin.elim0 0 2 == true &&
    combXorNetlist.value altIn Fin.elim0 1 2 == false &&
    combXorNetlist.value altIn Fin.elim0 16 2 == true &&
    combXorNetlist.value altIn Fin.elim0 17 2 == false

/-- Kernel-checked boundary witness for `shiftFeedback8Netlist` at cycles `0`, `1`, and `2`. -/
theorem shiftFeedback8_kernel_boundary :
    let pulse3 : ℕ → BitString shiftFeedback8Netlist.inputs := fun t _ => t % 3 == 0
    let zero8 : BitString shiftFeedback8Netlist.regs := fun _ => false
    shiftFeedback8Netlist.value pulse3 zero8 0 9 = true ∧
      shiftFeedback8Netlist.value pulse3 zero8 1 8 = true ∧
      shiftFeedback8Netlist.value pulse3 zero8 2 7 = true ∧
      shiftFeedback8Netlist.value pulse3 zero8 2 8 = false := by
  decide +kernel

end CslibFrontierTests.DigitalNetlist
