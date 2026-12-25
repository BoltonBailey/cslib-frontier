/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.FunctionOracle
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.IntVerification
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.LaplaceCheck
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
import CslibFrontier.Computability.Circuit.Boolean.Tseitin
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
import CslibFrontier.Computability.Complexity.Problems.CircuitValue
import CslibFrontier.Computability.Complexity.Problems.Permanent.ZeroOne
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Probabilistic.Sampling.F4

/-!
# Tests for circuits as data, code checking, prefix substitution, and Tseitin encoding

Concrete codes, decoding boundaries, evaluation, certificates, CircuitValue, CircuitSAT, MCSP,
generic binary-arity code checking, prefix-hardwiring, and Tseitin CNF satisfiability, plus the
restricted-axiom guard for `Circuit.ofCode_code`, and integer arithmetic circuit codes: checking
and decoding with constants of unbounded length, `IntPIT` membership, evaluation modulo a runtime
modulus, a family without circuits of polynomial bit size, Laplace self-reducibility checks
for permanent circuits and their polynomial-time code builders, permanent bit-graph boundary checks,
and bounded existential projection in `NP`, plus subexponential permanent verification, delimited
integer-matrix permanent verification (`bitGraph` and `EncTuringReducible`), and `NSUBEXP`
closure.
Also checks the `2 ^ size` formal degree bound and concrete rational `PIT` witnesses.
-/

namespace Cslib.Complexity.Tests.CircuitCode

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Codes and decoding -/

/-- The circuit `x₀ ∧ ¬x₁` on two inputs. -/
def andNot : Circuit signature 2 1 :=
  ⟨(Program.empty.gate ⟨Op.not, ![Wire.input 1]⟩).gate ⟨Op.and, ![Wire.input 0, Wire.gate 0]⟩,
    fun _ => Wire.gate 1⟩

example :
    andNot.code = ([(.not, [1]), (.and, [0, 2])], [3]) ∧
      (Circuit.ofCode 2 1 andNot.code : Option (Circuit signature 2 1)) = some andNot ∧
      (Circuit.ofCode 2 1 ([(.not, [2])], [2]) : Option (Circuit signature 2 1)) = none ∧
      (Circuit.ofCode 2 1 ([(.not, [1])], [3]) : Option (Circuit signature 2 1)) = none ∧
      (Circuit.ofCode 2 1 ([(.not, [0, 1])], [2]) : Option (Circuit signature 2 1)) = none ∧
      (Circuit.ofCode 2 1 ([(.not, [1])], []) : Option (Circuit signature 2 1)) = none ∧
      Program.IsCodeFrom signature 2 0 andNot.code.1 ∧
      ¬Program.IsCodeFrom signature 2 0 [(Op.and, [0, 3])] ∧
      (encCircuit 1 ⟨2, andNot⟩).take 5 = [true, true, true, true, false] :=
  ⟨by decide, Circuit.ofCode_code andNot, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-! ### Evaluation -/

example :
    evalCode interpretation false [true, false] andNot.code.1 = [true, false, true, true] ∧
      andNot.eval interpretation ![true, false] 0 = true ∧
      andNot.eval interpretation ![true, true] 0 = false ∧
      evalCode interpretation false [true] [(.and, [0]), (.or, [5, 0])] = [true, false, true] ∧
      evalCode interpretation true [false] [(.and, [7, 7])] = [false, true] :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ### Certificates -/

example :
    readCertificate 2 3 (certificate 2 3 andNot.code.1 3 ++ [true, true]) = (andNot.code.1, 3) ∧
      (certificate 2 3 andNot.code.1 3).length = certLength 2 3 ∧
      readCertificate 2 0 [true, true, true] = ([], 2) :=
  ⟨readCertificate_certificate_append (by decide) (by decide) (by decide) _,
    by decide, by decide⟩

/-! ### The circuit value problem -/

-- Encoded words of `CircuitValueInstance` match the pre-migration sigma-tuple encoding verbatim.
example (x : CircuitValueInstance) :
    encCircuitValue x =
      encProd (encCircuit 1) encBits (⟨x.arity, x.circuit⟩, List.ofFn x.input) ∧
    encCircuitValue x =
      encProd (encProd encUnary encCode) encBits
        ((x.arity, x.circuit.code), List.ofFn x.input) :=
  ⟨rfl, rfl⟩

example :
    ({ arity := 2, circuit := andNot, input := ![true, false] } : CircuitValueInstance) ∈
      CircuitValue ∧
    ({ arity := 2, circuit := andNot, input := ![false, false] } : CircuitValueInstance) ∉
      CircuitValue ∧
    encCircuitValue { arity := 2, circuit := andNot, input := ![true, false] } ≠
      encCircuitValue { arity := 2, circuit := andNot, input := ![false, false] } :=
  ⟨mem_CircuitValue.2 (by decide), fun h => absurd (mem_CircuitValue.1 h) (by decide),
    by decide⟩

/-! ### Circuit satisfiability -/

example : (⟨2, andNot⟩ : Σ n, Circuit signature n 1) ∈ CircuitSAT := ⟨![true, false], by decide⟩

/-- The unsatisfiable circuit `x₀ ∧ ¬x₀`. -/
def contradiction : Circuit signature 1 1 :=
  ⟨(Program.empty.gate ⟨Op.not, ![Wire.input 0]⟩).gate ⟨Op.and, ![Wire.input 0, Wire.gate 0]⟩,
    fun _ => Wire.gate 1⟩

example : (⟨1, contradiction⟩ : Σ n, Circuit signature n 1) ∉ CircuitSAT := by
  rintro ⟨x, hx⟩
  have : ∀ y : BitString 1, contradiction.eval interpretation y 0 = false := by decide
  exact absurd hx (by rw [this x]; decide)

-- A circuit with no inputs is satisfiable exactly when it outputs true.
example : (⟨0, ⟨Program.empty.gate ⟨Op.const true, ![]⟩, fun _ => Wire.gate 0⟩⟩ :
    Σ n, Circuit signature n 1) ∈ CircuitSAT := ⟨![], rfl⟩

/-! ### The circuit of a formula -/

open Cslib.Logic.PL in
/-- `(x₃ ∨ ¬x₇) ∧ x₇`, with arbitrary variable numbers. -/
def φ : CNF ℕ := [[(3, true), (7, false)], [(7, true)]]

example :
    (SAT.toCircuit φ).1 = 3 ∧
      (SAT.circuitGates φ).length = 18 ∧
      (SAT.toCircuit φ).2.eval interpretation (fun i => [true, true, false].getD i false) 0 =
        true ∧
      (SAT.toCircuit φ).2.eval interpretation (fun i => [false, true, true].getD i false) 0 =
        false ∧
      (SAT.toCircuit []).2.eval interpretation (fun _ => false) 0 = true ∧
      (SAT.toCircuit [[]]).2.eval interpretation (fun _ => false) 0 = false :=
  ⟨rfl, by decide,
    by rw [SAT.eval_toCircuit]; decide,
    by rw [SAT.eval_toCircuit]; decide,
    by rw [SAT.eval_toCircuit]; rfl,
    by rw [SAT.eval_toCircuit]; rfl⟩

/-! ### MCSP -/

-- Verifier evaluations and positive MCSP instances for the zero-gate identity and one-gate
-- negation circuits on one input.
example :
    MCSP.verifier (⟨1, ![false, true], 0⟩, certificate 1 0 [] 0) = true ∧
      MCSP.verifier (⟨1, ![true, false], 0⟩, certificate 1 0 [] 0) = false ∧
      MCSP.verifier (⟨1, ![true, false], 1⟩, certificate 1 1 [(.not, [0])] 1) = true ∧
      MCSP.verifier (⟨1, ![true, false], 1⟩, certificate 1 1 [(.not, [1])] 1) = false ∧
      (⟨1, ![false, true], 0⟩ : MCSP.Instance) ∈ MCSP ∧
      (⟨1, ![true, false], 1⟩ : MCSP.Instance) ∈ MCSP :=
  ⟨by decide, by decide, by decide, by decide,
    MCSP.mem_of_verifier_eq_true (w := certificate 1 0 [] 0) (by decide),
    MCSP.mem_of_verifier_eq_true (w := certificate 1 1 [(.not, [0])] 1) (by decide)⟩

example : (⟨1, ![true, false], 0⟩ : MCSP.Instance) ∉ MCSP := by
  intro hx
  obtain ⟨_ | ⟨b, _ | _⟩, hu, hV⟩ := MCSP.exists_verifier_append hx
  · revert hu; decide
  · have := hV []; revert this; cases b <;> decide
  · simp [certLength, MCSP.budget] at hu

example : [false, true] ∈ (GapMCSP (fun _ => 0) (fun _ => 0) fun _ => le_rfl).yes :=
  (GapMCSP.ofFn_mem_yesSet_iff_mem_MCSP (n := 1) (T := ![false, true])).mpr
    (MCSP.mem_of_verifier_eq_true (x := ⟨1, ![false, true], 0⟩) (w := certificate 1 0 [] 0)
      (by decide))

example : [true, false] ∈ (GapMCSP (fun _ => 0) (fun _ => 0) fun _ => le_rfl).no := by
  refine (GapMCSP.ofFn_mem_noSet_iff_notMem_MCSP (n := 1) (T := ![true, false])).mpr ?_
  intro hx
  obtain ⟨_ | ⟨b, _ | _⟩, hu, hV⟩ := MCSP.exists_verifier_append hx
  · revert hu; decide
  · have := hV []; revert this; cases b <;> decide
  · simp [certLength, MCSP.budget] at hu

-- `MCSP.tableVerifier` enforces `T.length = 2 ^ n`, rejecting non-power-of-two bit lists (even when
-- the `2 ^ n`-bit prefix matches a small circuit) and the empty bit list, while accepting valid
-- power-of-two truth tables (`2 ^ 0 = 1` and `2 ^ 1 = 2`).
example :
    MCSP.tableVerifier (([false, false, true], 1), certificate 1 1 [(.const false, [])] 1) = false ∧
      MCSP.tableVerifier (([], 1), certificate 0 1 [(.const false, [])] 0) = false ∧
      MCSP.tableVerifier (([false], 1), certificate 0 1 [(.const false, [])] 0) = true ∧
      MCSP.tableVerifier (([false, true], 0), certificate 1 0 [] 0) = true ∧
      MCSP.checkCertificateOn [([false], false), ([true], true)] Prod.fst
        (fun p out => out == p.2) 1 0 (certificate 1 0 [] 0) = true ∧
      MCSP.checkCertificateOn [([false], false), ([true], false)] Prod.fst
        (fun p out => out == p.2) 1 0 (certificate 1 0 [] 0) = false := by
  decide

-- Universal rejection of empty and non-power-of-two truth tables, and unconditional soundness of
-- `MCSP.tableVerifier` on arbitrary bit lists.
example (s : ℕ) (w : List Bool) : MCSP.tableVerifier (([], s), w) = false := by
  simp [MCSP.tableVerifier]

example (T : List Bool) (s : ℕ) (w : List Bool) (h : ∀ m, T.length ≠ 2 ^ m) :
    MCSP.tableVerifier ((T, s), w) = false := by
  simp [MCSP.tableVerifier, h (Nat.log 2 T.length)]

example (T : List Bool) (s : ℕ) (w : List Bool) (h : MCSP.tableVerifier ((T, s), w) = true) :
    ∃ m, T.length = 2 ^ m ∧
      complexity interpretation (single (MCSP.tableFunction m T)) ≤ s := by
  have hlen : T.length = 2 ^ Nat.log 2 T.length := by
    simp only [MCSP.tableVerifier, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  exact ⟨Nat.log 2 T.length, hlen, MCSP.complexity_le_of_tableVerifier hlen h⟩

/-! ### Axioms -/

/--
info: 'Cslib.Circuits.Circuit.ofCode_code' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Circuits.Circuit.ofCode_code

end Cslib.Complexity.Tests.CircuitCode

namespace CslibFrontierTests.CircuitCodeCheck

open Cslib Cslib.Circuits Turing.MultiTapeTM

private abbrev F := QuadraticAlgebra (ZMod 2) 1 1

-- A varying number of repeated multiplication gates remains valid.
example (k : ℕ) : codeCheck (arithSignature F) 1
    (List.replicate k (.mul, [0, 0])) = true := by
  apply codeCheck_eq_true_iff.mpr
  apply Program.isCodeFrom_of_getElem
  intro j hj
  simp [arithSignature]

example : codeCheck (arithSignature F) 1
    [(.mul, [0, 0]), (.add, [1, 0]), (.const 1, []), (.mul, [2, 3])] = true := by decide
example : codeCheck (arithSignature F) 1 [(.mul, [0])] = false := by decide
example : codeCheck (arithSignature F) 1 [(.mul, [0, 0, 0])] = false := by decide
example : codeCheck (arithSignature F) 1 [(.add, [1, 0])] = false := by decide
example : codeCheck (arithSignature F) 1 [(.add, [2 ^ 100, 0])] = false := by decide
example : codeCheck (arithSignature F) 0 [(.const 1, [])] = true := by decide

-- Every canonical typed program passes the same generic checker.
example {σ : Signature} {n k : ℕ} (p : Program σ n k) :
    codeCheck σ n p.code = true := by
  apply codeCheck_eq_true_iff.mpr
  rw [← Program.isSome_ofCode_iff, Program.ofCode_code]
  rfl

-- Operators can themselves be binary arities: no finite carrier or unary-arity assumption.
private abbrev variableArity : Signature where
  Op := ℕ
  Arity := id

example : codeCheck variableArity 0 [(2 ^ 100, [])] = false := by decide
example : codeCheck variableArity 1 [(3, [0, 0, 0])] = true := by decide
example : codeCheck variableArity 1 [(2, [0, 0, 0])] = false := by decide
example : codeCheck variableArity 1 [(2, [0])] = false := by decide
example : codeCheck variableArity 1 [(0, []), (2, [0, 1])] = true := by decide

end CslibFrontierTests.CircuitCodeCheck

namespace CslibFrontierTests.CodeSubstitution

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

private def exampleCode : List (Op × List ℕ) × List ℕ :=
  ([(.and, [0, 2]), (.or, [3, 1])], [4, 0, 2, 4])

private def exampleCircuit : Circuit signature 3 4 :=
  (Circuit.ofCode 3 4 exampleCode).get (by decide +kernel)

example : exampleCircuit.code = exampleCode := by decide +kernel

example : prefixCode [true, false] 1 exampleCode =
    ([(.const false, []), (.const true, []), (.and, [2, 0]), (.or, [3, 1])],
      [4, 2, 0, 4]) := by decide +kernel

example : (prefixCircuit (n := 1) [true, false] exampleCircuit).size = 4 := by decide +kernel

example : List.ofFn
    ((prefixCircuit (n := 1) [true, false] exampleCircuit).eval interpretation ![false]) =
    [false, true, false, false] := by decide +kernel

example : List.ofFn
    ((prefixCircuit (n := 1) [true, false] exampleCircuit).eval interpretation ![true]) =
    [true, true, true, true] := by decide +kernel

example (x : Fin 1 → Bool) :
    (prefixCode [true, false] 1 exampleCircuit.code).2.map
        (evalOutput (List.ofFn x) (prefixCode [true, false] 1 exampleCircuit.code).1) =
      List.ofFn
        ((prefixCircuit (n := 1) [true, false] exampleCircuit).eval interpretation x) := by
  rw [evalOutputs_prefixCode, eval_prefixCircuit]

example : prefixCode [false, true] 0 ([], [0, 1, 0]) =
    ([(.const false, []), (.const true, [])], [0, 1, 0]) := by decide +kernel

-- Input counts use binary encodings; the certificate does not enumerate all input wires.
example : ComputableInPolyTime
    (fun p : (List Bool × ℕ) × (List (Op × List ℕ) × List ℕ) => prefixCode p.1.1 p.1.2 p.2)
    (encProd (encProd encBits encNat) encCode) encCode := by fun_prop

end CslibFrontierTests.CodeSubstitution

namespace CslibFrontierTests.CircuitTseitin

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL

/-- `x₀ ∧ ¬x₁`: the negation at wire `2`, the conjunction at wire `3`. -/
private def gates : List (Op × List ℕ) := [(.not, [1]), (.and, [0, 2])]

private theorem isCodeFrom_gates : Program.IsCodeFrom signature 2 0 gates := by decide

example : (tseitinSatCNF [false] 2 gates 3).length = 8 := by
  rw [length_tseitinSatCNF]; rfl

-- With the output fixed to `true`, the formula is satisfiable: the input `[true, false]`.
example : (tseitinSatCNF [] 2 gates 3).Satisfiable :=
  (satisfiable_tseitinSatCNF_iff isCodeFrom_gates (by simp) (by decide)).2
    ⟨[true, false], rfl, List.nil_prefix, by decide⟩

-- Fixing the first input to `false` leaves no satisfying input, so no satisfying assignment.
example : ¬ (tseitinSatCNF [false] 2 gates 3).Satisfiable := by
  rw [satisfiable_tseitinSatCNF_iff isCodeFrom_gates (by simp) (by decide)]
  rintro ⟨y, hy, ⟨r, rfl⟩, hout⟩
  rcases r with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp at hy
  cases b <;> revert hout <;> decide

-- The assignment that evaluates the gates on `[true, false]` satisfies the Tseitin formula.
example : (tseitinCNF 2 gates).eval (fun w => [true, false, true, true].getD w false) = true := by
  decide

-- An assignment that is not consistent with the negation gate does not.
example :
    (tseitinCNF 2 gates).eval (fun w => [true, false, false, false].getD w false) = false := by
  decide

end CslibFrontierTests.CircuitTseitin

namespace CslibFrontierTests.IntArithCircuitCode

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Turing.MultiTapeTM

/-! ### Integer arithmetic circuit codes -/

-- Integer constants of any bit length pass the gate check; the carrier is not finite.
example : codeCheck (arithSignature ℤ) 1 [(.const (-2 ^ 100), []), (.mul, [0, 1])] = true := by
  decide
example : ComputableInPolyTime
    (fun p : ℕ × List (ArithOp ℤ × List ℕ) => codeCheck (arithSignature ℤ) p.1 p.2)
    (encProd encUnary (encList (Circuit.encGate (ArithOp.encoding encIntBin)))) encBool :=
  Arithmetic.computableInPolyTime_codeCheck (.fst _ _) (.snd _ _)

-- A complete raw code decodes exactly when its outputs are `m` wires of the program.
example :
    (Circuit.ofCode (σ := arithSignature ℤ) 1 1
        ([(.const (-3), []), (.mul, [0, 1])], [2])).isSome = true ∧
      (Circuit.ofCode (σ := arithSignature ℤ) 1 1
        ([(.const (-3), []), (.mul, [0, 1])], [3])).isSome = false ∧
      (Circuit.ofCode (σ := arithSignature ℤ) 1 1
        ([(.const (-3), []), (.mul, [0, 1])], [])).isSome = false ∧
      (Circuit.ofCode (σ := arithSignature ℤ) 1 1
        ([(.const (-3), [0]), (.mul, [0, 1])], [2])).isSome = false :=
  ⟨by decide, by decide, by decide, by decide⟩

-- The strict decoder recovers a concrete encoded raw code and rejects the empty malformed word.
example :
    let sampleCode : List (ArithOp ℤ × List ℕ) × List ℕ :=
      ([(.const (-3), []), (.mul, [0, 1])], [2])
    partialDecoderIntCode.decode (encIntArithCode sampleCode) = some sampleCode ∧
      partialDecoderIntCode.decode [] = none := by
  intro sampleCode
  refine ⟨partialDecoderIntCode.decode_enc sampleCode, ?_⟩
  rw [PartialDecoder.decode_eq_none_iff]
  rintro ⟨c, hc⟩
  have hlen := congrArg List.length hc
  rw [encIntArithCode, Circuit.encCode, length_encProd] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The circuit `x₀ + x₀ * (-1)` on one input: three gates computing the zero polynomial. -/
private def cancel : Circuit (arithSignature ℤ) 1 1 :=
  (Circuit.oneGate (σ := arithSignature ℤ) .add ![0, 1]).comp
    (Circuit.pi ![Circuit.wiring _ fun _ => 0,
      (Circuit.oneGate (σ := arithSignature ℤ) .mul ![0, 1]).comp
        (Circuit.pi ![Circuit.wiring _ fun _ => 0, Circuit.oneGate (.const (-1)) Fin.elim0])])

private theorem eval_cancel (x : Fin 1 → ℤ) (j : Fin 1) :
    cancel.eval (arithInterpretation ℤ) x j = 0 := by
  simp [cancel, arithInterpretation, arithInterpretationWith]

-- `IntPIT` holds for a circuit with gates that computes zero, and fails for the identity wiring.
example : (⟨1, cancel⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∈ IntPIT :=
  (mem_IntPIT_iff_forall_eval_zero cancel).mpr fun x => eval_cancel x 0
example : (⟨1, Circuit.wiring _ id⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∉ IntPIT := fun h =>
  one_ne_zero ((mem_IntPIT_iff_forall_eval_zero _).mp h fun _ => 1)

-- Negative and long constants are reduced before evaluation: `5 * (-3) + 2 ^ 70 ≡ 1 (mod 7)`.
example : intModularOutputs 7 [5]
    ([(.const (-3), []), (.mul, [0, 1]), (.const (2 ^ 70), []), (.add, [2, 3])], [4]) = [1] := by
  decide
-- Modulus zero uses modulus one, and an output index beyond the trace reads zero.
example : intModularOutputs 0 [5] ([(.const (-3), []), (.mul, [0, 1])], [2]) = [0] := by decide
example : intModularOutputs 7 [5] ([(.const (-3), []), (.mul, [0, 1])], [2, 9]) = [6, 0] := by
  decide

-- On the code of a typed circuit the evaluator returns the residues of its integer outputs.
example (x : Fin 1 → ℤ) :
    intModularOutputs 7 (List.ofFn fun i => ((x i : ℤ) : ZMod 7).val) cancel.code = [0] := by
  rw [intModularOutputs_code]
  simp [eval_cancel]

-- A family in exponentially many variables has no circuits of polynomial bit size.
example : ¬ (⟨fun n => 2 ^ n, fun _ => 0⟩ : PolynomialFamily ℤ).HasPolyBitSizeIntCircuits :=
  fun h => by
    obtain ⟨n, hn⟩ := h.polynomiallyBounded_vars.eventually_lt_two_pow.exists
    exact lt_irrefl _ hn

/-! ### Laplace check of permanent circuits -/

/-- The constant circuit `z` on `n` inputs. -/
private def constant (n : ℕ) (z : ℤ) : Circuit (arithSignature ℤ) n 1 :=
  Circuit.oneGate (.const z) Fin.elim0

private theorem polynomial_constant (n : ℕ) (z : ℤ) :
    (constant n z).polynomial 0 = MvPolynomial.C z := rfl

/-- The generic `1 × 1` permanent is the single entry. -/
private theorem polynomial_wiring_id :
    (Circuit.wiring (arithSignature ℤ) (id : Fin (1 * 1) → Fin (1 * 1))).polynomial 0 =
      (genericMatrix ℤ 1).permanent := by
  rw [Matrix.permanent_unique]
  exact congrArg MvPolynomial.X (Subsingleton.elim (α := Fin 1) _ _)

-- The empty matrix has permanent `1`: the base check accepts the constant `1` and rejects `2`.
example :
    (⟨0, laplaceBaseCircuit (constant 0 1)⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∈ IntPIT := by
  simp [polynomial_laplaceBaseCircuit, polynomial_constant]
example :
    (⟨0, laplaceBaseCircuit (constant 0 2)⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∉ IntPIT := by
  intro h
  rw [mem_IntPIT, polynomial_laplaceBaseCircuit, polynomial_constant, sub_eq_zero] at h
  exact absurd (MvPolynomial.C_injective _ _ (h.trans MvPolynomial.C_1.symm)) (by decide)

/-- A chain of two candidates whose second member is `second`. -/
private def chain (second : Circuit (arithSignature ℤ) (1 * 1) 1) :
    (k : Fin 2) → Circuit (arithSignature ℤ) (k * k) 1
  | ⟨0, _⟩ => constant 0 1
  | ⟨1, _⟩ => second

-- Completeness: the chain `1`, `x₀₀` computes the permanents and passes both checks.
example (k : Fin 2) :
    (⟨k * k, laplaceCheck (chain (Circuit.wiring _ id)) k⟩ :
      Σ n, Circuit (arithSignature ℤ) n 1) ∈ IntPIT := by
  refine (forall_laplaceCheck_mem_IntPIT_iff _).mpr (fun k => ?_) k
  match k with
  | ⟨0, _⟩ => exact (polynomial_constant 0 1).trans Matrix.permanent_isEmpty.symm
  | ⟨1, _⟩ => exact polynomial_wiring_id

-- Soundness: the chain `1`, `1` fails a check, since `1` is not the `1 × 1` permanent `x₀₀`.
example : ¬ ∀ k : Fin 2,
    (⟨k * k, laplaceCheck (chain (constant 1 1)) k⟩ :
      Σ n, Circuit (arithSignature ℤ) n 1) ∈ IntPIT := fun h => by
  have h1 : (constant 1 1).polynomial 0 = (genericMatrix ℤ 1).permanent :=
    (forall_laplaceCheck_mem_IntPIT_iff _).mp h ⟨1, by decide⟩
  rw [← polynomial_wiring_id, polynomial_constant] at h1
  simpa [Circuit.polynomial] using congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h1

-- The step check of `C` and `C'` has the gates of `C'`, `k + 1` copies of `C` and `2 * k + 4` more.
example : (laplaceStepCircuit 0 (constant 0 1) (constant 1 5)).size = 6 := by
  rw [size_laplaceStepCircuit]
  rfl

-- The base check adds four gates, and `laplaceCheck` rewrites at `0` and `k.succ`.
example : (laplaceBaseCircuit (constant 0 1)).size = 5 ∧
    (laplaceCheck (chain (Circuit.wiring _ id)) 0).code =
      laplaceBaseCode 0 (constant 0 1).code ∧
    (laplaceCheck (chain (Circuit.wiring _ id)) (0 : Fin 1).succ).size = 5 := by
  rw [size_laplaceBaseCircuit, laplaceCheck_zero, code_laplaceBaseCircuit,
    laplaceCheck_succ, size_laplaceStepCircuit]
  exact ⟨rfl, rfl, rfl⟩

-- The base check code agrees with `laplaceBaseCircuit.code` and is polynomial-time computable.
example :
    (laplaceBaseCircuit (constant 0 1)).code = laplaceBaseCode 0 (constant 0 1).code ∧
      ComputableInPolyTime
        (fun p : ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ) =>
          (laplaceBaseCode p.1 p.2 : List (ArithOp ℤ × List ℕ) × List ℕ))
        (encProd encNat encIntArithCode) encIntArithCode :=
  ⟨code_laplaceBaseCircuit _,
    computableInPolyTime_laplaceBaseCode (.fst _ _) (.snd _ _)⟩

-- The step check code is computed from the unary dimension and the two encoded integer codes.
example : ComputableInPolyTime
    (fun p : ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) =>
      (laplaceStepCode p.1 p.2.1 p.2.2 : List (ArithOp ℤ × List ℕ) × List ℕ))
    (encProd encUnary (encProd encIntArithCode encIntArithCode)) encIntArithCode :=
  computableInPolyTime_laplaceStepCode (.fst _ _) ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
    ((ComputableInPolyTime.snd _ _).comp (.snd _ _))

-- The encoded step check code admits a uniform polynomial length bound over all raw codes.
example : ∃ c d : ℕ, ∀ (k : ℕ) (a b : List (ArithOp ℤ × List ℕ) × List ℕ),
    (encIntArithCode (laplaceStepCode k a b)).length ≤
      c * (k + (encIntArithCode a).length + (encIntArithCode b).length + 1) ^ d :=
  exists_length_encCode_laplaceStepCode_le (ArithOp.encoding encIntBin)

-- `minorIndex 1 j` sends `(0, 0)` of the minor to `(1, 1)` (`j = 0`) and `(1, 0)` (`j = 1`).
example :
    minorIndex 1 0 (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) =
        finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) ∧
      minorIndex 1 1 (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) =
        finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) := by
  rw [minorIndex_finProdFinEquiv, minorIndex_finProdFinEquiv]
  constructor <;> decide

/-- A `2 × 2` permanent circuit computing `x₀₀ * x₁₁ + x₀₁ * x₁₀`. -/
private def perm2 : Circuit (arithSignature ℤ) (2 * 2) 1 :=
  (Circuit.oneGate (σ := arithSignature ℤ) ArithOp.add _root_.id).comp
    (((Circuit.oneGate (σ := arithSignature ℤ) ArithOp.mul _root_.id).comp
        ((Circuit.wiring (arithSignature ℤ) fun _ : Fin 1 => (0 : Fin 4)).append
          (Circuit.wiring (arithSignature ℤ) fun _ : Fin 1 => (3 : Fin 4)))).append
      ((Circuit.oneGate (σ := arithSignature ℤ) ArithOp.mul _root_.id).comp
        ((Circuit.wiring (arithSignature ℤ) fun _ : Fin 1 => (1 : Fin 4)).append
          (Circuit.wiring (arithSignature ℤ) fun _ : Fin 1 => (2 : Fin 4)))))

private theorem polynomial_perm2 :
    perm2.polynomial 0 = (genericMatrix ℤ 2).permanent := by
  have hlhs : perm2.polynomial 0 =
      MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2 := by
    simp only [perm2, Circuit.polynomial, Circuit.eval_comp, Circuit.eval_append,
      Circuit.eval_oneGate, arithInterpretationWith_add, id_eq]
    rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
      show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl]
    simp only [Fin.append_left, Fin.append_right, Circuit.eval_oneGate, Circuit.eval_wiring,
      arithInterpretationWith_mul, id_eq]
    rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
      show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl]
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
  rw [hlhs, Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
  simp only [Matrix.permanent_unique, genericMatrix, Matrix.of_apply, Matrix.submatrix_apply]
  have hd : (default : Fin 1) = 0 := rfl
  have h0 : Fin.succAbove (0 : Fin 2) 0 = 1 := by decide
  have h1 : Fin.succAbove (1 : Fin 2) 0 = 0 := by decide
  rw [hd, h0, h1]
  rfl

/-- A three-step chain up to `2 × 2`: `1`, `x₀₀`, `x₀₀ * x₁₁ + x₀₁ * x₁₀`. -/
private def chain3 : (k : Fin 3) → Circuit (arithSignature ℤ) (k * k) 1
  | ⟨0, _⟩ => constant 0 1
  | ⟨1, _⟩ => Circuit.wiring _ id
  | ⟨2, _⟩ => perm2

-- At `k = 1` (`2 × 2`), the step check exercises `minorIndex` wiring and two-term `sumCircuit`.
example (k : Fin 3) :
    (⟨k * k, laplaceCheck chain3 k⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∈ IntPIT := by
  refine (forall_laplaceCheck_mem_IntPIT_iff _).mpr (fun k => ?_) k
  match k with
  | ⟨0, _⟩ => exact (polynomial_constant 0 1).trans Matrix.permanent_isEmpty.symm
  | ⟨1, _⟩ => exact polynomial_wiring_id
  | ⟨2, _⟩ => exact polynomial_perm2

-- End to end: compiled `1 × 1` (`k = 0`) and `2 × 2` (`k = 1`) step checks vanish mod `7`.
example (x : Fin (1 * 1) → ℤ) :
    intModularOutputs 7 (List.ofFn fun i => ((x i : ℤ) : ZMod 7).val)
      (laplaceStepCode 0 (constant 0 1).code
        (Circuit.wiring (arithSignature ℤ) (id : Fin (1 * 1) → Fin (1 * 1))).code) = [0] := by
  have hzero := (polynomial_laplaceStepCircuit_eq_zero_iff (k := 0)
    ((polynomial_constant 0 1).trans Matrix.permanent_isEmpty.symm) _).mpr polynomial_wiring_id
  have hx (j : Fin 1) : (laplaceStepCircuit 0 (constant 0 1)
      (Circuit.wiring (arithSignature ℤ) id)).eval (arithInterpretation ℤ) x j = 0 := by
    rw [Subsingleton.elim j 0, ← Circuit.eval_polynomial, hzero, map_zero]
  rw [← code_laplaceStepCircuit, intModularOutputs_code]
  simp [hx]

example (x : Fin (2 * 2) → ℤ) :
    intModularOutputs 7 (List.ofFn fun i => ((x i : ℤ) : ZMod 7).val)
      (laplaceStepCode 1 (Circuit.wiring (arithSignature ℤ) (id : Fin (1 * 1) → Fin (1 * 1))).code
        perm2.code) = [0] := by
  have hzero := (polynomial_laplaceStepCircuit_eq_zero_iff (k := 1)
    polynomial_wiring_id perm2).mpr polynomial_perm2
  have hx (j : Fin 1) : (laplaceStepCircuit 1
      (Circuit.wiring (arithSignature ℤ) id) perm2).eval (arithInterpretation ℤ) x j = 0 := by
    rw [Subsingleton.elim j 0, ← Circuit.eval_polynomial, hzero, map_zero]
  rw [← code_laplaceStepCircuit, intModularOutputs_code]
  simp [hx]

/-! ### Formal degree bound and rational `PIT` concrete witnesses -/

-- The `2 ^ size` formal total-degree bound is sharp: `3` squaring gates reach degree `8 = 2 ^ 3`.
example : ∃ c : Circuit (arithSignature ℚ) 1 1,
    c.size = 3 ∧ (c.polynomial 0).totalDegree = 2 ^ c.size := by
  obtain ⟨c, hc, hs⟩ := exists_circuit_pow_two_pow (K := ℚ) 3
  have hdeg : (c.polynomial 0).totalDegree = 8 := by
    rw [hc]
    simp [powTwoPowFamily, MvPolynomial.totalDegree_X_pow]
  have hle := c.totalDegree_polynomial_le_two_pow 0
  have hsize : c.size = 3 := by
    have : 8 ≤ 2 ^ c.size := hdeg ▸ hle
    have : 3 ≤ c.size := by
      by_contra hlt
      have : c.size ≤ 2 := by omega
      have : 2 ^ c.size ≤ 4 := (Nat.pow_le_pow_right (by omega) this).trans (by norm_num)
      omega
    omega
  exact ⟨c, hsize, by rw [hdeg, hsize]; norm_num⟩

-- Concrete rational cancellation instance (with non-unit denominators) vs nonzero circuit in `PIT`.
example :
    let c : Circuit (arithSignature ℚ) 1 1 :=
      (Circuit.oneGate (σ := arithSignature ℚ) .add ![0, 1]).comp
        (Circuit.pi ![
          (Circuit.oneGate (σ := arithSignature ℚ) .mul ![0, 1]).comp
            (Circuit.pi ![Circuit.wiring _ fun _ => 0,
              Circuit.oneGate (.const (1 / 3 : ℚ)) Fin.elim0]),
          (Circuit.oneGate (σ := arithSignature ℚ) .mul ![0, 1]).comp
            (Circuit.pi ![Circuit.wiring _ fun _ => 0,
              Circuit.oneGate (.const (-1 / 3 : ℚ)) Fin.elim0])])
    (⟨1, c⟩ : Σ n, Circuit (arithSignature ℚ) n 1) ∈ PIT ∧
      (⟨1, Circuit.wiring _ id⟩ : Σ n, Circuit (arithSignature ℚ) n 1) ∉ PIT := by
  intro c
  refine ⟨(mem_PIT_iff_forall_eval_zero c).mpr fun x => ?_, fun h =>
    one_ne_zero ((mem_PIT_iff_forall_eval_zero _).mp h fun _ => 1)⟩
  simp [c, arithInterpretation, arithInterpretationWith]
  ring

/-! ### Permanent verification and bounded existential projection in `NP` -/

section PermanentVerification

open Cslib.Complexity

-- Positive and negative `bitGraph encBoolTable ZeroOnePermanent` checks: empty table (`perm = 1`),
-- `2 × 2` all-ones (`perm = 2`, bit 1 set, bit 0 clear), asymmetric `2 × 2` (`perm = 1`),
-- ragged table (`perm = 0`), and a non-canonical word outside the encoding image.
example :
    encProd encBoolTable encNat ([], 0) ∈ bitGraph encBoolTable ZeroOnePermanent ∧
      encProd encBoolTable encNat ([[true, true], [true, true]], 1) ∈
        bitGraph encBoolTable ZeroOnePermanent ∧
      encProd encBoolTable encNat ([[true, true], [true, true]], 0) ∉
        bitGraph encBoolTable ZeroOnePermanent ∧
      encProd encBoolTable encNat ([[true, false], [true, true]], 0) ∈
        bitGraph encBoolTable ZeroOnePermanent ∧
      encProd encBoolTable encNat ([[true], []], 0) ∉
        bitGraph encBoolTable ZeroOnePermanent ∧
      ([] : List Bool) ∉ bitGraph encBoolTable ZeroOnePermanent := by
  have h0 : ZeroOnePermanent [] = 1 := by decide
  have h1 : ZeroOnePermanent [[true, true], [true, true]] = 2 := by decide
  have h2 : ZeroOnePermanent [[true, false], [true, true]] = 1 := by decide
  have h3 : ZeroOnePermanent [[true], []] = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (answersBits_bitGraph encBoolTable ZeroOnePermanent [] 0).mpr (by rw [h0]; decide)
  · exact (answersBits_bitGraph encBoolTable ZeroOnePermanent _ 1).mpr (by rw [h1]; decide)
  · intro h
    exact absurd ((answersBits_bitGraph encBoolTable ZeroOnePermanent _ 0).mp h)
      (by rw [h1]; decide)
  · exact (answersBits_bitGraph encBoolTable ZeroOnePermanent _ 0).mpr (by rw [h2]; decide)
  · intro h
    exact absurd ((answersBits_bitGraph encBoolTable ZeroOnePermanent _ 0).mp h)
      (by rw [h3]; decide)
  · rintro ⟨x, -, hx⟩
    have hlen := congrArg List.length hx
    simp only [length_encProd, List.length_nil] at hlen
    omega

-- Non-vacuous projection via `mem_NP_setOf_exists_mem`: words starting with `true` form a problem
-- in `NP encBits`, with concrete positive (`[true, false]`) and negative (`[false]`) witnesses.
example :
    {w : List Bool | ∃ u : List Bool, (encBits u).length ≤ Polynomial.X.eval (encBits w).length ∧
      w = true :: u} ∈ NP encBits ∧
    [true, false] ∈ {w : List Bool | ∃ u : List Bool,
      (encBits u).length ≤ Polynomial.X.eval (encBits w).length ∧ w = true :: u} ∧
    [false] ∉ {w : List Bool | ∃ u : List Bool,
      (encBits u).length ≤ Polynomial.X.eval (encBits w).length ∧ w = true :: u} := by
  have hcons : ComputableInPolyTime (fun p : List Bool × List Bool => true :: p.2)
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) (.snd _ _)
  have hB : {p : List Bool × List Bool | p.1 = true :: p.2} ∈ NP (encProd encBits encBits) :=
    P_subset_NP ⟨fun p => decide (p.1 = true :: p.2),
      ComputableInPolyTime.decide_eq' (.fst _ _) hcons, fun p => by simp⟩
  refine ⟨mem_NP_setOf_exists_mem Decoder.bits hB Polynomial.X, ⟨[false], by simp, rfl⟩, ?_⟩
  rintro ⟨u, -, hu⟩
  cases hu

-- External client check: `PITInP` (via `polyTimeReducible_IntPIT_PIT`) and polynomial bit-size
-- permanent circuits place the permanent bit graph in `NP ∩ coNP` via
-- `PWithOracle_bitGraph_zeroOnePermanent_subset`.
example (hPIT : PITInP) (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits ∩ coNP encBits :=
  PWithOracle_bitGraph_zeroOnePermanent_subset
    (polyTimeReducible_IntPIT_PIT.mem_NP (P_subset_NP hPIT)) hperm encBits
    (mem_PWithOracle_self _)

-- External client checks for both subexponential verification regimes via
-- `polyTimeReducible_IntPIT_PIT`: `PIT ∈ NSUBEXP` with polynomial bit-size circuits, and `PITInP`
-- with subexponential bit-size circuits.
example (hPIT : PIT ∈ NSUBEXP (encRatArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits ∧
      (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits :=
  let hInt : IntPIT ∈ NSUBEXP (encIntArithCircuit 1) :=
    polyTimeReducible_IntPIT_PIT.polyTimeCTTReducible.mem_NSUBEXP hPIT
  ⟨bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hInt hperm,
    compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hInt hperm⟩

example (hPIT : PITInP) (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits ∧
      (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits :=
  let hInt : IntPIT ∈ NP (encIntArithCircuit 1) :=
    polyTimeReducible_IntPIT_PIT.mem_NP (P_subset_NP hPIT)
  ⟨bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hInt hperm,
    compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hInt hperm⟩

-- Non-vacuous check of `NSUBEXP` witness projection, image, and complement-image closure on
-- `encBool '' {true}`: `[true]` lies in the image, while `[false]` and the non-canonical word `[]`
-- lie in its complement.
example :
    encBool '' {true} ∈ NSUBEXP encBits ∧
      (encBool '' {true})ᶜ ∈ NSUBEXP encBits ∧
      [true] ∈ encBool '' {true} ∧
      [false] ∈ (encBool '' {true})ᶜ ∧
      ([] : List Bool) ∈ (encBool '' {true})ᶜ := by
  have hmem (b : Bool) : ({b} : Set Bool) ∈ NSUBEXP encBool :=
    mem_NSUBEXP_of_NP_subexp_witness Decoder.bool (B := {p : Bool × Bool | p.1 = b})
      (P_subset_NP ⟨fun p => decide (p.1 = b),
        ComputableInPolyTime.decide_eq' (.fst _ _) (.const b), fun p => by simp⟩)
      (fun _ _ h => h)
      fun _ _ => ⟨0, fun _ h _ => ⟨b, h, by simp⟩⟩
  refine ⟨mem_NSUBEXP_image Decoder.bool (hmem true),
    compl_image_mem_NSUBEXP Decoder.bool
      (by convert hmem false using 1; ext b; cases b <;> simp),
    ⟨true, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨b, rfl, hb⟩; cases hb
  · rintro ⟨b, -, hb⟩; cases hb

-- Non-vacuous check of `image_PIT_mem_coRP`: the bit-string image lies in `coRP encBits` (hence
-- `BPP encBits`), contains the encoding of the constant-zero rational circuit, excludes the
-- encoding of the constant-one circuit, and excludes the malformed empty word `[]`.
example :
    let c0 : Σ n, Circuit (arithSignature ℚ) n 1 :=
      ⟨0, Circuit.oneGate (σ := arithSignature ℚ) (.const 0) Fin.elim0⟩
    let c1 : Σ n, Circuit (arithSignature ℚ) n 1 :=
      ⟨0, Circuit.oneGate (σ := arithSignature ℚ) (.const 1) Fin.elim0⟩
    encRatArithCircuit 1 '' PIT ∈ coRP encBits ∧
      encRatArithCircuit 1 '' PIT ∈ BPP encBits ∧
      encRatArithCircuit 1 c0 ∈ encRatArithCircuit 1 '' PIT ∧
      encRatArithCircuit 1 c1 ∉ encRatArithCircuit 1 '' PIT ∧
      ([] : List Bool) ∉ encRatArithCircuit 1 '' PIT := by
  intro c0 c1
  refine ⟨image_PIT_mem_coRP, coRP_subset_BPP image_PIT_mem_coRP,
    ⟨c0, by simp [c0, Circuit.polynomial, Circuit.eval_oneGate], rfl⟩, ?_, ?_⟩
  · rintro ⟨p, hp, heq⟩
    have hp1 : p = c1 := (encRatArithCircuit 1).injective heq
    subst hp1
    simp [c1, Circuit.polynomial, Circuit.eval_oneGate] at hp
  · rintro ⟨p, -, hnil⟩
    have hlen := congrArg List.length hnil
    simp only [Circuit.encCircuit_apply, length_encProd, List.length_nil] at hlen
    omega

-- External client check of the `BPP = P`, `coRP ⊆ P`, `coRP ⊆ NP`, and `coRP ⊆ NSUBEXP`
-- Kabanets–Impagliazzo corollaries (including `PITInP`, `IntPIT ∈ P`, and both subexponential and
-- polynomial permanent circuit lower bounds).
example (hBPP : BPP encBits = P encBits) :
    PITInP ∧ IntPIT ∈ P (encIntArithCircuit 1) ∧
      ((∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ Circuits.Boolean.PPoly) ∨
        ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits) ∧
      ((∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ Circuits.Boolean.PPoly) ∨
        ¬ (permFamily ℤ).HasPolyBitSizeIntCircuits) := by
  have hcoRP : coRP encBits ⊆ P encBits := coRP_subset_BPP.trans hBPP.subset
  have hPIT : PITInP := PITInP_of_coRP_subset_P hcoRP
  exact ⟨hPIT, polyTimeReducible_IntPIT_PIT.mem_P hPIT,
    kabanets_impagliazzo_of_BPP_eq_P hBPP,
    (kabanets_impagliazzo_of_coRP_subset_NP (hcoRP.trans P_subset_NP)).imp_right fun hnot hp =>
      hnot hp.subexp⟩

example (hcoRP : coRP encBits ⊆ NSUBEXP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ Circuits.Boolean.PPoly) ∨
      ¬ (permFamily ℤ).HasPolyBitSizeIntCircuits :=
  kabanets_impagliazzo_of_coRP_subset_NSUBEXP hcoRP

-- External client check via `EncTuringReducible`: deciding nonnegativity of `IntPermanent`
-- reduces to `IntPermanent`, placing `{A | 0 ≤ IntPermanent A}` in `NP ∩ coNP` under `PIT ∈ NP`
-- and polynomial bit-size integer permanent circuits (distinguishing `Aneg` from `Apos`).
example (hPIT : PIT ∈ NP (encRatArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    let L : Set (List (List ℤ)) := {A | 0 ≤ IntPermanent A}
    L ∈ NP encIntTable ∩ coNP encIntTable ∧
      ([[-3, 5], [-2, 1]] : List (List ℤ)) ∉ L ∧
      ([[-3, 2], [5, -1]] : List (List ℤ)) ∈ L := by
  intro L
  have hIntPIT : IntPIT ∈ NP (encIntArithCircuit 1) :=
    polyTimeReducible_IntPIT_PIT.mem_NP hPIT
  have hbound : ComputableInPolyTime (fun A => (permanentModulus A).size + 1)
      encIntTable encUnary := by
    have hb : ComputableInPolyTime (fun A => (permanentModulus A).size)
        encIntTable encUnary :=
      ComputableInPolyTime.binary_size.comp computableInPolyTime_permanentModulus
    exact ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1)
  have hcomb : ComputableInPolyTime
      (fun p : List (List ℤ) × List ℤ => decide (0 ≤ p.2.headD 0))
      (encProd encIntTable (encList encIntBin)) encBool := by
    have hhead : ComputableInPolyTime (fun p : List (List ℤ) × List ℤ => p.2.headD 0)
        (encProd encIntTable (encList encIntBin)) encIntBin :=
      (ComputableInPolyTime.headD 0).comp (ComputableInPolyTime.snd _ _)
    rw [show (fun p : List (List ℤ) × List ℤ => decide (0 ≤ p.2.headD 0)) =
        fun p => !(decide (p.2.headD 0 < 0)) by
      funext p
      exact Bool.eq_iff_iff.mpr (by simp [not_lt])]
    exact (ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
      (ComputableInPolyTime.intBin_isNeg.comp hhead)
  have hred : EncTuringReducible encIntTable encIntTable encBool encIntBin
      (fun A => decide (A ∈ L)) IntPermanent := by
    refine EncTuringReducible.of_batchEncBits Decoder.bool Decoder.intBin
      (fun A => [A]) (fun A => (permanentModulus A).size + 1)
      (fun p => decide (0 ≤ p.2.headD 0)) (by polytime) hbound hcomb ?_ ?_
    · intro A B hB
      rw [List.mem_singleton.mp hB, length_encIntBin]
      have habs : (IntPermanent A).natAbs ≤ permanentModulus A := by
        have hle := abs_intPermanent_le A
        rw [Int.abs_eq_natAbs] at hle
        have hnat : (IntPermanent A).natAbs ≤
            A.length.factorial * intTableAbsSum A ^ A.length :=
          Int.ofNat_le.mp hle
        rw [permanentModulus, mul_assoc]
        exact hnat.trans (Nat.le_add_right _ _ |>.trans' (Nat.le_mul_of_pos_left _ two_pos))
      exact Nat.add_le_add_right (Nat.size_le_size habs) 1
    · intro A
      simp [L]
  refine ⟨mem_NP_inter_coNP_of_encTuringReducible_intPermanent hIntPIT hperm hred, ?_, ?_⟩ <;>
    decide

-- External client check of `bitGraph_intPermanent_mem_{NP,coNP}`,
-- `PWithOracle_bitGraph_intPermanent_subset`, and the subexponential integer-permanent regimes.
example (hPIT : PIT ∈ NP (encRatArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits)
    {α : Type} {enc : α ↪ List Bool} :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈
        NP encBits ∩ coNP encBits ∧
      PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
        NP enc ∩ coNP enc :=
  let hIntPIT : IntPIT ∈ NP (encIntArithCircuit 1) := polyTimeReducible_IntPIT_PIT.mem_NP hPIT
  ⟨⟨bitGraph_intPermanent_mem_NP hIntPIT hperm, bitGraph_intPermanent_mem_coNP hIntPIT hperm⟩,
    PWithOracle_bitGraph_intPermanent_subset hIntPIT hperm enc⟩

example (hPIT : PIT ∈ NSUBEXP (encRatArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits ∧
      (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  let hInt : IntPIT ∈ NSUBEXP (encIntArithCircuit 1) :=
    polyTimeReducible_IntPIT_PIT.polyTimeCTTReducible.mem_NSUBEXP hPIT
  ⟨bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hInt hperm,
    compl_bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hInt hperm⟩

example (hPIT : PITInP) (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits ∧
      (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  let hInt : IntPIT ∈ NP (encIntArithCircuit 1) :=
    polyTimeReducible_IntPIT_PIT.mem_NP (P_subset_NP hPIT)
  ⟨bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hInt hperm,
    compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hInt hperm⟩

end PermanentVerification

section FunctionOracleTests

open Cslib.Complexity Cslib.Circuits.Arithmetic Cslib.Circuits.Boolean Probability
open Turing.MultiTapeTM

/-! ### Word-returning permanent function oracles -/

private theorem not_encList_cons_eq_true {β : Type} (e : β ↪ List Bool)
    (A : List (List β)) : encList (encList e) A ≠ [true] := by
  intro h
  cases A with
  | nil => simp [encList_nil] at h
  | cons r rs =>
    have hf : false ∈ encList (encList e) (r :: rs) := by
      simp [encList_cons, delimit_eq]
    rw [h] at hf
    simp at hf

/-- Concrete `intPermanentOracle` evaluation on a non-trivial `2 × 2` matrix with a negative entry
(`IntPermanent [[2, -1], [3, 4]] = 5`), empty-table boundary (`1`), and malformed `[true]` (`[]`).
-/
example :
    intPermanentOracle (encIntTable [[2, -1], [3, 4]]) = encIntBin 5 ∧
      intPermanentOracle (encIntTable []) = encIntBin 1 ∧
      intPermanentOracle [true] = [] := by
  have h5 : IntPermanent [[2, -1], [3, 4]] = 5 := by
    rw [IntPermanent, Matrix.permanent_succ_row_zero]
    simp [Matrix.permanent, tableMatrix]
  have h1 : IntPermanent [] = 1 := by
    simp [IntPermanent, Matrix.permanent]
  refine ⟨by rw [intPermanentOracle_encIntTable, h5], by rw [intPermanentOracle_encIntTable, h1],
    intPermanentOracle_nonCanonical (not_encList_cons_eq_true encIntBin)⟩

/-- Concrete `zeroOnePermanentOracle` evaluation on `[[true, true], [true, true]]` (`2`) and
malformed `[true]` (`[]`). -/
example :
    zeroOnePermanentOracle (encBoolTable [[true, true], [true, true]]) = encNat 2 ∧
      zeroOnePermanentOracle [true] = [] := by
  have h2 : ZeroOnePermanent [[true, true], [true, true]] = 2 := by
    rw [ZeroOnePermanent, Matrix.permanent_succ_row_zero]
    simp [Matrix.permanent, boolTableMatrix]
  exact ⟨by rw [zeroOnePermanentOracle_encBoolTable, h2],
    zeroOnePermanentOracle_nonCanonical (not_encList_cons_eq_true encBool)⟩

/-- The concrete non-trivial language `{A : List (List ℤ) | IntPermanent A = 5}` belongs to
`PWithFunctionOracle intPermanentOracle encIntTable` via one 5-bit `query_take`, hence lies in
`NP ∩ coNP` under both division-free and rational-division hypotheses. -/
example :
    let L : Set (List (List ℤ)) := {A | IntPermanent A = 5}
    L ∈ PWithFunctionOracle intPermanentOracle encIntTable ∧
      (IntPIT ∈ NP (encIntArithCircuit 1) →
        (permFamily ℤ).HasPolyBitSizeIntCircuits → L ∈ NP encIntTable ∩ coNP encIntTable) ∧
      (IntPIT ∈ NP (encIntArithCircuit 1) →
        (permFamily ℚ).HasPolyBitSizeRatDivCircuits → L ∈ NP encIntTable ∩ coNP encIntTable) := by
  let L : Set (List (List ℤ)) := {A | IntPermanent A = 5}
  let prog : List (List ℤ) → WordQueryComp Unit Bool := fun A =>
    (fun reply => decide (reply = encIntBin 5)) <$>
      (List.take 5 <$> OracleComp.query ((), encIntTable A))
  have hL : L ∈ PWithFunctionOracle intPermanentOracle encIntTable := by
    refine ⟨prog, ?_, fun A => ?_⟩
    · have hq : IsOraclePPTOn encIntTable encBits
          (fun A => List.take 5 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), encIntTable A)) :=
        IsOraclePPTOn.query_take (input := encIntTable) ()
          (ComputableInPolyTime.of_eq (f := fun A : List (List ℤ) => encIntTable A)
            (encIn := encIntTable) (encOut := encBits) fun _ => rfl)
          (ComputableInPolyTime.const 5)
      have hm := hq.map (output := encBool)
        (ComputableInPolyTime.id'.decide_eq' (ComputableInPolyTime.const (encIntBin 5)))
      refine hm.congr fun A _ x _ => ?_
      simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query]
    · simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query]
      change IntPermanent A = 5 ↔
        decide (List.take 5 (intPermanentOracle (encIntTable A)) = encIntBin 5) = true
      rw [intPermanentOracle_encIntTable, decide_eq_true_eq]
      constructor
      · intro h
        rw [h]
        decide
      · intro h
        have hlen4 : (encIntBin 5).length = 4 := by decide
        have hlt : (encIntBin (IntPermanent A)).length ≤ 5 := by
          by_contra hge
          have hge' : 5 ≤ (encIntBin (IntPermanent A)).length := by omega
          have htake := congrArg List.length h
          rw [List.length_take_of_le hge', hlen4] at htake
          omega
        rw [List.take_of_length_le hlt] at h
        exact encIntBin.injective h
  refine ⟨hL,
    fun hPIT hperm =>
      PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP hPIT hperm encIntTable hL,
    fun hPIT hperm =>
      PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP_of_ratDiv
        hPIT hperm encIntTable hL⟩

end FunctionOracleTests

end CslibFrontierTests.IntArithCircuitCode
