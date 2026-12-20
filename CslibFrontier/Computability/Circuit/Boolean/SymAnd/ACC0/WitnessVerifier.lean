/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.SAT
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.FramedDecode
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.FastSATSimulation
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial

/-!
# Witness verification and `NTIME` diagonalization transfer for `ACC⁰`

This module formalizes the constant-depth witness-verification and nondeterministic-time
diagonalization bridge from Williams's proof that `ACC⁰-SAT` algorithms imply witness-circuit lower
bounds ([Williams2014], Section 3, Theorem 3.2, statement p. 8 and proof p. 13 of the author's
July 31, 2012 version).

Given a succinct 3-CNF decoder circuit `D` over `Unbounded.extSignature` (`ACC⁰[m]`) on `q` inputs
describing `2 ^ q` clauses over `2 ^ r` variables in the interleaved address/sign layout of
`Cslib.Circuits.Boolean.SuccinctVerifier`, and a candidate witness circuit `W` on `r` inputs:

1. **Constant-depth bad-clause verifier (`badClauseExt`)**: plugs three copies of `W` and one copy
   of `D` into the embedded 3-literal violation test `SuccinctVerifier.violationTest`. The resulting
   `ACC⁰[m]` circuit has `q` inputs, `D.size + 3 * W.size + 17` gates, depth at most
   `D.depth + W.depth + 5`, and is unsatisfiable precisely when `W`'s truth table satisfies
   `toCNFExt m D` (`not_mem_SignatureCircuitSAT_badClauseExt_iff`).
2. **Depth-capped certificate compilation (`certificateCircuitExt`)**: decodes a framed canonical
   circuit code at the start of a bit string (`Unbounded.decodeExtCircuit`) to a valid depth-`≤ d`
   witness circuit `W` (rejecting non-canonical or malformed codes and circuits exceeding depth `d`
   by emitting the always-satisfiable constant-`true` circuit), with a native polynomial-time
   compilation certificate (`computableInPolyTime_certificateCircuitExt`).
3. **Subexponential-savings `NTIME` simulation (`smallACC0WitnessLanguage_mem_NTIME_of_acc0SAT`)**:
   combines `certificateCircuitExt` with Williams's `ACC⁰-SAT` algorithm (`exists_acc0SAT_decider`,
   [Williams2014], Theorem 4.1) to decide in `NTIME(⌊2 ^ (n - c₀ * n ^ δ)⌋₊)` whether a quasilinear
   uniform depth-`≤ dD` `ACC⁰[m]` succinct 3-CNF has a satisfying assignment computable by a
   depth-`≤ dW` `ACC⁰[m]` circuit of code length at most `2 ^ Nat.nthRoot r_w n`.
4. **Hard-witness transfer (`exists_hard_acc0Witness_of_quasilinear_reduction`)**: combines the
   simulation with the fine nondeterministic exponential time hierarchy at arbitrarily large
   lengths (`Cslib.Complexity.exists_mem_NTIME_two_pow_forall_exists_length_ge`, [Zak1983]) to
   produce a single language `H ∈ NTIME(2 ^ n)` such that every polynomial-time
   uniform depth-`≤ dD` `ACC⁰[m]` quasilinear succinct 3-CNF reduction of `H` has satisfiable
   instances `x ∈ H` of arbitrarily large length admitting no depth-`≤ dW`,
   code-length-`≤ 2 ^ Nat.nthRoot r_w |x|` `ACC⁰[m]` satisfying witness circuit.
5. **Checked decoders (`CheckedACC0Decoders`, `checkedACC0WitnessLanguage_mem_NTIME_of_acc0SAT`,
   `exists_hard_checkedACC0Witness`)**: the same simulation and transfer when the decoder
   `D (x, e)` depends on a guessed certificate `e` of quasi-polynomial length `ℓ x`, which a second
   constant-depth `ACC⁰[m]` circuit `C₁ (x, e)` must certify by being unsatisfiable. The machine
   guesses `e` and the witness certificate, pads `C₁ (x, e)` and `certificateCircuitExt (D (x, e))`
   to a common input count, and runs `exists_acc0SAT_decider` once on their disjunction. Items 3
   and 4 are the case without a certificate, with the constant `false` check circuit.

## Scope note

This layer supplies the witness-verification and diagonalization-transfer steps, proved
unconditionally. The other steps are other layers of the stack: the quasilinear succinct 3-CNF
reduction for `NTIME(2 ^ n)` ([Williams2014], Fact 3.1,
`Cslib.Complexity.CookLevin.Quasilinear.exists_polySuccinctReduction`); the compression of its
decoders into checked `ACC⁰` decoders ([Williams2014], Lemma 3.1, `SymAnd.exists_checkedDecoders`);
and the separations, `E^NP ⊄ ACC⁰` in `SymAnd.ENPNotACC0`, which combines them with
`exists_hard_checkedACC0Witness`, and `NEXP ⊄ ACC⁰` ([Williams2014], Theorem 1.1) in
`SymAnd.NEXPNotACC0`, which also needs the easy-witness lemma of Impagliazzo, Kabanets and
Wigderson.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.clauseExt`, `Cslib.Circuits.Boolean.SymAnd.toCNFExt`:
  succinct 3-CNF represented by an `ACC⁰[m]` decoder circuit.
* `Cslib.Circuits.Boolean.SymAnd.variableIndex`: the number of a variable of `r` bits.
* `Cslib.Circuits.Boolean.SymAnd.CheckedACC0Decoders`: polynomial-time uniform constant-depth
  decoders `D (x, e)` with check circuits `C₁ (x, e)`, for a certificate `e` of quasi-polynomial
  length.
* `Cslib.Circuits.Boolean.SymAnd.badClauseExt`: constant-depth `ACC⁰[m]` bad-clause verifier.
* `Cslib.Circuits.Boolean.SymAnd.certificateCircuitExt`: total depth-capped verifier circuit
  compiler backed by `Unbounded.decodeExtCircuit`.
* `Cslib.Circuits.Boolean.SymAnd.smallACC0WitnessLanguage`: language of inputs whose succinct
  3-CNF admits a small constant-depth `ACC⁰[m]` satisfying witness circuit.
* `Cslib.Circuits.Boolean.SymAnd.checkedACC0WitnessLanguage`: the checked-decoder variant, where
  the decoder depends on a certificate `e` that a second circuit `C₁ (x, e)` must reject.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.size_badClauseExt`,
  `Cslib.Circuits.Boolean.SymAnd.depth_badClauseExt_le`,
  `Cslib.Circuits.Boolean.SymAnd.eval_badClauseExt`,
  `Cslib.Circuits.Boolean.SymAnd.not_mem_SignatureCircuitSAT_badClauseExt_iff`: size, depth, and
  correctness of `badClauseExt`.
* `Cslib.Circuits.Boolean.SymAnd.exists_cert_not_mem_SignatureCircuitSAT_iff`,
  `Cslib.Circuits.Boolean.SymAnd.computableInPolyTime_certificateCircuitExt`: witness equivalence
  and native polynomial-time compilation.
* `Cslib.Circuits.Boolean.SymAnd.smallACC0WitnessLanguage_mem_NTIME_of_acc0SAT`: unconditional
  `NTIME(⌊2 ^ (n - c₀ * n ^ δ)⌋₊)` upper bound via `exists_acc0SAT_decider`.
* `Cslib.Circuits.Boolean.SymAnd.exists_hard_acc0Witness_of_quasilinear_reduction`: witness-circuit
  lower bound for every quasilinear `ACC⁰[m]` succinct 3-CNF reduction of a hard language in
  `NTIME(2 ^ n)`.
* `Cslib.Circuits.Boolean.SymAnd.checkedACC0WitnessLanguage_mem_NTIME_of_acc0SAT`,
  `Cslib.Circuits.Boolean.SymAnd.exists_hard_checkedACC0Witness`,
  `Cslib.Circuits.Boolean.SymAnd.exists_hard_checkedACC0Witness_subexp`: the same `NTIME` upper
  bound and hard-witness lower bound for checked decoders, including subexponential certificate
  lengths `O(2 ^ Nat.nthRoot r_w |x|)`.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Section 3,
  Theorem 3.2 (pp. 8, 13) and Section 4, Theorem 4.1 (p. 17)][Williams2014]
* [S. Žák, *A Turing Machine Time Hierarchy*][Zak1983]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Succinct 3-CNF over `Unbounded.extSignature` and `badClauseExt` -/

section BadClause

variable {q r : ℕ}

/-- The clause at address `x` decoded by an `ACC⁰[m]` circuit `D` on `q` inputs, using the
interleaved address/sign layout of `SuccinctVerifier`. -/
@[expose] def clauseExt (m : ℕ) (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    (x : BitString q) : Clause (BitString r) :=
  List.ofFn fun j : Fin 3 =>
    (fun i => D.eval (Unbounded.extInterpretation (modGate m)) x
        (SuccinctVerifier.addressWire r j i),
      D.eval (Unbounded.extInterpretation (modGate m)) x (SuccinctVerifier.signWire r j))

/-- Expand every `q`-bit clause address of an `ACC⁰[m]` decoder `D` into a 3-CNF on `2 ^ r`
variables. -/
@[expose] def toCNFExt (m : ℕ) (D : Circuit Unbounded.extSignature q (3 * (r + 1))) :
    CNF (BitString r) :=
  (BitString.enum q).map (clauseExt m D)

/-- The number of an `r`-bit variable: its bits read most significant first. -/
@[expose] def variableIndex {r : ℕ} (v : BitString r) : ℕ :=
  Cslib.BitString.binaryValue (List.ofFn v)

/-- The expanded formula `toCNFExt m D` holds on an assignment `a` iff every clause address is
satisfied. -/
theorem eval_toCNFExt_eq_true_iff (m : ℕ) (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    (a : BitString r → Bool) :
    (toCNFExt m D).eval a = true ↔ ∀ x : BitString q, (clauseExt m D x).eval a = true := by
  simp [toCNFExt, CNF.eval_map_eq_true_iff]

/-- The De Morgan signature embedded into `Unbounded.extSignature`. -/
private def deMorganToExt : Boolean.signature.Hom Unbounded.extSignature :=
  Unbounded.toExt.comp Unbounded.deMorganToUnbounded

private instance preserves_deMorganToExt (m : ℕ) :
    deMorganToExt.Preserves Boolean.interpretation (Unbounded.extInterpretation (modGate m)) :=
  Signature.Hom.Preserves.comp (Unbounded.preserves_toExt (modGate m))
    Unbounded.preserves_deMorganToUnbounded

/-- Fixed 17-gate, depth-5 three-literal violation test over `Unbounded.extSignature`, lifted from
`SuccinctVerifier.violationTest`. -/
private def violationTestExt : Circuit Unbounded.extSignature 6 1 :=
  SuccinctVerifier.violationTest.toCircuit.mapOp deMorganToExt

private theorem size_violationTestExt : violationTestExt.size = 17 := by
  simp [violationTestExt, Circuit.size_mapOp]

private theorem depth_violationTestExt_le : violationTestExt.depth ≤ 5 := by
  rw [violationTestExt, Circuit.depth_mapOp]
  exact SuccinctVerifier.violationTest.depth_toCircuit_le.trans (by decide)

private theorem eval_violationTestExt (m : ℕ) (values signs : Fin 3 → Bool) :
    violationTestExt.eval (Unbounded.extInterpretation (modGate m))
      (Fin.append values signs) 0 =
      ((values 0 ^^ signs 0) && ((values 1 ^^ signs 1) && (values 2 ^^ signs 2))) := by
  rw [violationTestExt,
    @Circuit.eval_mapOp _ _ _ _ _ deMorganToExt Boolean.interpretation
      (Unbounded.extInterpretation (modGate m)) (preserves_deMorganToExt m),
    Formula.eval_toCircuit]
  exact SuccinctVerifier.eval_violationTest values signs

/-- **Constant-depth `ACC⁰` bad-clause circuit**: evaluates the decoder `D` once, feeds each of
the three decoded variable addresses into a copy of `W`, and checks whether all three literals of
the addressed clause are violated. -/
def badClauseExt (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    (W : Circuit Unbounded.extSignature r 1) : Circuit Unbounded.extSignature q 1 :=
  (violationTestExt.comp
    ((Circuit.pi fun j : Fin 3 =>
        W.comp (Circuit.wiring Unbounded.extSignature (SuccinctVerifier.addressWire r j))).append
      (Circuit.wiring Unbounded.extSignature (SuccinctVerifier.signWire r)))).comp D

/-- **Exact gate count of `badClauseExt`.** -/
@[simp] theorem size_badClauseExt (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    (W : Circuit Unbounded.extSignature r 1) :
    (badClauseExt D W).size = D.size + 3 * W.size + 17 := by
  simp [badClauseExt, size_violationTestExt, Finset.sum_const, Nat.mul_comm, Nat.add_assoc]

/-- **Constant additive depth overhead of `badClauseExt`.** -/
theorem depth_badClauseExt_le (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    (W : Circuit Unbounded.extSignature r 1) :
    (badClauseExt D W).depth ≤ D.depth + W.depth + 5 := by
  have := depth_violationTestExt_le
  circuit_bound [badClauseExt]

/-- **Pointwise correctness of `badClauseExt`**: returns `true` on clause address `x` iff `W`'s
truth table violates clause `x`. -/
theorem eval_badClauseExt (m : ℕ) (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    (W : Circuit Unbounded.extSignature r 1) (x : BitString q) :
    (badClauseExt D W).eval (Unbounded.extInterpretation (modGate m)) x 0 =
      !(clauseExt m D x).eval
        (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) := by
  simp only [badClauseExt, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_pi,
    Circuit.eval_wiring, eval_violationTestExt, Function.comp_def]
  simp only [clauseExt, List.ofFn_succ, List.ofFn_zero, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false]
  simp only [← Bool.bne_eq_xor, bne, Bool.not_or, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]

/-- **Verification by `ACC⁰` circuit unsatisfiability**: `badClauseExt D W` is unsatisfiable iff
`W`'s truth table satisfies `toCNFExt m D`. -/
theorem not_mem_SignatureCircuitSAT_badClauseExt_iff (m : ℕ)
    (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    (W : Circuit Unbounded.extSignature r 1) :
    (⟨q, badClauseExt D W⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) ↔
      (toCNFExt m D).eval
        (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
  simp [mem_SignatureCircuitSAT, eval_badClauseExt, eval_toCNFExt_eq_true_iff]

end BadClause

/-! ### 2. Total certificate decoding and polynomial-time verifier compilation -/

section CertDecode

/-- The constant `true` circuit is always satisfiable. -/
private theorem constCircuit_true_mem_SignatureCircuitSAT (m q : ℕ) :
    ⟨q, Unbounded.constCircuit Unbounded.toExt true⟩ ∈
      SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) := by
  rw [mem_SignatureCircuitSAT]
  exact ⟨fun _ => false, Unbounded.eval_constCircuit _ _ _⟩

/-- The constant `false` circuit is never satisfiable. -/
private theorem constCircuit_false_not_mem_SignatureCircuitSAT (m q : ℕ) :
    ⟨q, Unbounded.constCircuit Unbounded.toExt false⟩ ∉
      SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) := by
  rw [mem_SignatureCircuitSAT]
  rintro ⟨_, hx⟩
  rw [Unbounded.eval_constCircuit] at hx
  exact Bool.false_ne_true hx

/-- **Total depth-capped verifier circuit**: decodes `w` as a depth-`≤ d` witness circuit `W` and
emits `badClauseExt D W`; if `w` is malformed or exceeds depth `d`, emits the always-satisfiable
constant-`true` circuit so the verifier rejects `w`. -/
def certificateCircuitExt {q r : ℕ}
    (D : Circuit Unbounded.extSignature q (3 * (r + 1))) (d : ℕ) (w : List Bool) :
    Circuit Unbounded.extSignature q 1 :=
  match Unbounded.decodeExtCircuit d r 1 w with
  | some W => badClauseExt D W
  | none => Unbounded.constCircuit Unbounded.toExt true

/-- `certificateCircuitExt D d w` always has depth at most `D.depth + d + 5`. -/
theorem depth_certificateCircuitExt_le {q r : ℕ}
    (D : Circuit Unbounded.extSignature q (3 * (r + 1))) (d : ℕ) (w : List Bool) :
    (certificateCircuitExt D d w).depth ≤ D.depth + d + 5 := by
  unfold certificateCircuitExt
  cases h : Unbounded.decodeExtCircuit d r 1 w with
  | none => exact (Unbounded.depth_constCircuit_le true).trans (by omega)
  | some W =>
    have hW := (Unbounded.depth_and_codeLength_of_decodeExtCircuit_eq_some h).1
    exact (depth_badClauseExt_le D W).trans (by omega)

/-- `certificateCircuitExt D d w` is unsatisfiable iff `w` decodes to a depth-`≤ d` witness
circuit whose truth table satisfies `toCNFExt m D`. -/
theorem not_mem_SignatureCircuitSAT_certificateCircuitExt_iff {q r : ℕ} (m : ℕ)
    (D : Circuit Unbounded.extSignature q (3 * (r + 1))) (d : ℕ) (w : List Bool) :
    (⟨q, certificateCircuitExt D d w⟩ ∉
        SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) ↔
      ∃ W : Circuit Unbounded.extSignature r 1, Unbounded.decodeExtCircuit d r 1 w = some W ∧
        (toCNFExt m D).eval
          (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
  unfold certificateCircuitExt
  cases h : Unbounded.decodeExtCircuit d r 1 w with
  | none =>
    simp [constCircuit_true_mem_SignatureCircuitSAT]
  | some W =>
    simp only [Option.some.injEq, exists_eq_left']
    exact not_mem_SignatureCircuitSAT_badClauseExt_iff m D W

/-- **Certificate-length witness equivalence**: a certificate `w` of exact length `2 * L + 1` makes
`certificateCircuitExt D d w` unsatisfiable iff there is a depth-`≤ d` `ACC⁰[m]` witness circuit
`W` of code length at most `L` whose truth table satisfies `toCNFExt m D`. -/
theorem exists_cert_not_mem_SignatureCircuitSAT_iff {q r : ℕ} (m : ℕ)
    (D : Circuit Unbounded.extSignature q (3 * (r + 1))) (d L : ℕ) :
    (∃ w : List Bool, w.length = 2 * L + 1 ∧
      ⟨q, certificateCircuitExt D d w⟩ ∉
        SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) ↔
    ∃ W : Circuit Unbounded.extSignature r 1,
      W.depth ≤ d ∧ (Circuit.encCode Unbounded.encExtOp W.code).length ≤ L ∧
      (toCNFExt m D).eval
        (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
  constructor
  · rintro ⟨w, hwlen, hunsat⟩
    obtain ⟨W, hdec, hsat⟩ :=
      (not_mem_SignatureCircuitSAT_certificateCircuitExt_iff m D d w).1 hunsat
    obtain ⟨hdepth, hlen⟩ := Unbounded.depth_and_codeLength_of_decodeExtCircuit_eq_some hdec
    exact ⟨W, hdepth, by omega, hsat⟩
  · rintro ⟨W, hdepth, hlen, hsat⟩
    set w := delimit (Circuit.encCode Unbounded.encExtOp W.code) ++
      List.replicate (2 * L + 1 - (delimit (Circuit.encCode Unbounded.encExtOp W.code)).length)
        false
    have hflen := length_delimit (Circuit.encCode Unbounded.encExtOp W.code)
    refine ⟨w, ?_, (not_mem_SignatureCircuitSAT_certificateCircuitExt_iff m D d w).2
      ⟨W, Unbounded.decodeExtCircuit_delimit_append W hdepth _, hsat⟩⟩
    simp only [w, List.length_append, List.length_replicate]
    omega

/-- Raw code builder matching `(badClauseExt D W).code`. -/
private def badClauseExtCode (q r : ℕ)
    (Dcode Wcode : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  let nMid := 3 * (r + 1)
  let c0 := Circuit.compCode nMid Wcode ([], (List.range r).map fun i => 0 * (r + 1) + i)
  let c1 := Circuit.compCode nMid Wcode ([], (List.range r).map fun i => 1 * (r + 1) + i)
  let c2 := Circuit.compCode nMid Wcode ([], (List.range r).map fun i => 2 * (r + 1) + i)
  let piCode := Circuit.appendCodes nMid [c0, c1, c2]
  let signCode : List (Unbounded.ExtOp × List ℕ) × List ℕ :=
    ([], [0 * (r + 1) + r, 1 * (r + 1) + r, 2 * (r + 1) + r])
  let appCode := Circuit.appendCode nMid piCode signCode
  let midCode := Circuit.compCode nMid violationTestExt.code appCode
  Circuit.compCode q midCode Dcode

private theorem code_badClauseExt {q r : ℕ}
    (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    (W : Circuit Unbounded.extSignature r 1) :
    (badClauseExt D W).code = badClauseExtCode q r D.code W.code := by
  have haddr (j : Fin 3) :
      (Circuit.wiring Unbounded.extSignature (SuccinctVerifier.addressWire r j)).code =
        ([], (List.range r).map fun i => j.val * (r + 1) + i) :=
    Circuit.code_wiring_eq_map fun _ => rfl
  have hsign : (Circuit.wiring Unbounded.extSignature (SuccinctVerifier.signWire r)).code =
      ([], [0 * (r + 1) + r, 1 * (r + 1) + r, 2 * (r + 1) + r]) := by
    simp only [Circuit.code_wiring, List.ofFn_succ, List.ofFn_zero, SuccinctVerifier.signWire,
      Fin.val_zero, Fin.succ_zero_eq_one, Fin.val_one, Fin.succ_one_eq_two, Fin.val_two]
  unfold badClauseExt badClauseExtCode
  simp only [Circuit.code_comp, Circuit.code_append, Circuit.code_pi, hsign,
    List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, haddr,
    Fin.val_zero, Fin.val_one, Fin.val_two]

private theorem computableInPolyTime_badClauseExtCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((List (Unbounded.ExtOp × List ℕ) × List ℕ) ×
          (List (Unbounded.ExtOp × List ℕ) × List ℕ)) =>
        badClauseExtCode p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encUnary)
        (encProd (Circuit.encCode Unbounded.encExtOp) (Circuit.encCode Unbounded.encExtOp)))
      (Circuit.encCode Unbounded.encExtOp) := by
  open ComputableInPolyTime in
  let encC := Circuit.encCode Unbounded.encExtOp
  have h1 := fst (encProd encUnary encUnary) (encProd encC encC)
  have h2 := snd (encProd encUnary encUnary) (encProd encC encC)
  have hr1 := unary_add' h1.snd' (const 1)
  have hnMid := unary_to_binary.comp (unary_mul' (const 3) hr1)
  have hnil := const (encIn := encProd (encProd encUnary encUnary) (encProd encC encC))
    (encOut := encList (encProd Unbounded.encExtOp (encList encNat))) []
  have mkCopy (k : ℕ) := Circuit.computableInPolyTime_compCode hnMid h2.snd' <|
    hnil.prod ((listTabulate (g := fun p i => k * (p.1.2 + 1) + i) h1.snd' (unary_add'
      (unary_mul' (const k) (hr1.comp (fst _ _))) (snd _ _))).reencodeList unary_to_binary)
  have mkSign (k : ℕ) := unary_to_binary.comp (unary_add' (unary_mul' (const k) hr1) h1.snd')
  exact Circuit.computableInPolyTime_compCode (unary_to_binary.comp h1.fst')
    (Circuit.computableInPolyTime_compCode hnMid (const violationTestExt.code)
      (Circuit.computableInPolyTime_appendCode hnMid
        (Circuit.computableInPolyTime_appendCodes hnMid ((cons encC).comp ((mkCopy 0).prod
          ((cons encC).comp ((mkCopy 1).prod ((cons encC).comp ((mkCopy 2).prod (const []))))))))
        (hnil.prod ((cons encNat).comp ((mkSign 0).prod ((cons encNat).comp
          ((mkSign 1).prod ((cons encNat).comp ((mkSign 2).prod (const [])))))))))) h2.fst'

/-- The code of the constant-`true` circuit on `q a` inputs is polynomial-time computable. -/
private theorem computableInPolyTime_constTrue_raw {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime
      (fun a : α => (q a, (Unbounded.constCircuit Unbounded.toExt true : Circuit _ (q a) 1).code))
      enc (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) := by
  have hcodeConst (k : ℕ) :
      (Unbounded.constCircuit Unbounded.toExt true : Circuit _ k 1).code =
        ([(Unbounded.ExtOp.ac (.and 0), [])], [k]) := rfl
  simp only [hcodeConst]
  exact hq.prod ((ComputableInPolyTime.const [(Unbounded.ExtOp.ac (.and 0), [])]).prod
    ((ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.unary_to_binary.comp hq).prod (.const []))))

/-- The code of `badClauseExt (D a) W` is polynomial-time computable from `a` and `W.code`. -/
private theorem computableInPolyTime_badClauseExt_raw {α : Type} {enc : α ↪ List Bool}
    {q r : α → ℕ} (D : (a : α) → Circuit Unbounded.extSignature (q a) (3 * (r a + 1)))
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hD : ComputableInPolyTime (fun a => (D a).code) enc (Circuit.encCode Unbounded.encExtOp)) :
    ComputableInPolyTime
      (fun s : α × (List (Unbounded.ExtOp × List ℕ) × List ℕ) =>
        (q s.1, badClauseExtCode (q s.1) (r s.1) (D s.1).code s.2))
      (encProd enc (Circuit.encCode Unbounded.encExtOp))
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) := by
  have h1 := ComputableInPolyTime.fst enc (Circuit.encCode Unbounded.encExtOp)
  exact (hq.comp h1).prod (computableInPolyTime_badClauseExtCode.comp
    (((hq.comp h1).prod (hr.comp h1)).prod ((hD.comp h1).prod (.snd _ _))))

/-- Compiling `a ↦ ⟨q a, certificateCircuitExt (D a) d (w a)⟩` is computable in polynomial time
for a polynomial-time uniform family of decoders `D` and a polynomial-time certificate map `w`. -/
private theorem computableInPolyTime_certificateCircuitExt_of {α : Type} {enc : α ↪ List Bool}
    {q r : α → ℕ}
    (D : (a : α) → Circuit Unbounded.extSignature (q a) (3 * (r a + 1))) {w : α → List Bool}
    (hq : ComputableInPolyTime q enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hD : ComputableInPolyTime (fun a => (D a).code) enc (Circuit.encCode Unbounded.encExtOp))
    (hw : ComputableInPolyTime w enc encBits) (d : ℕ) :
    ComputableInPolyTime
      (fun a : α =>
        (⟨q a, certificateCircuitExt (D a) d (w a)⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      enc (Unbounded.encExtCircuit 1) := by
  have hfinal : ComputableInPolyTime
      (fun a : α => ((Unbounded.decodeExtCircuit d (r a) 1 (w a)).map Circuit.code).elim
        (q a, (Unbounded.constCircuit Unbounded.toExt true : Circuit _ (q a) 1).code)
        (fun c => (q a, badClauseExtCode (q a) (r a) (D a).code c)))
      enc (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) :=
    ComputableInPolyTime.optionElimWithInput
      (Unbounded.computableInPolyTime_decodeExtCircuitCode hr (.const 1) hw d)
      (computableInPolyTime_constTrue_raw hq)
      (computableInPolyTime_badClauseExt_raw D hq hr hD)
  refine hfinal.of_enc_eq fun a => ?_
  dsimp only [certificateCircuitExt]
  cases Unbounded.decodeExtCircuit d (r a) 1 (w a) with
  | none =>
    simp only [Option.map_none, Option.elim_none, Unbounded.encExtCircuit, Circuit.encCircuit_apply]
  | some W =>
    simp only [Option.map_some, Option.elim_some, Unbounded.encExtCircuit, Circuit.encCircuit_apply,
      code_badClauseExt]

/-- **Native polynomial-time compilation of `certificateCircuitExt`**: given any polynomial-time
uniform family of `ACC⁰` succinct 3-CNF decoders `D` and fixed depth cap `d`, compiling `(x, w)`
to `⟨q x, certificateCircuitExt (D x) d w⟩` is computable in polynomial time. -/
theorem computableInPolyTime_certificateCircuitExt
    {q r : List Bool → ℕ}
    (D : (x : List Bool) → Circuit Unbounded.extSignature (q x) (3 * (r x + 1)))
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits (Circuit.encCode Unbounded.encExtOp))
    (d : ℕ) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (⟨q p.1, certificateCircuitExt (D p.1) d p.2⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      (encProd encBits encBits) (Unbounded.encExtCircuit 1) :=
  computableInPolyTime_certificateCircuitExt_of (fun p : List Bool × List Bool => D p.1)
    (hq.comp (.fst _ _)) (hr.comp (.fst _ _)) (hD.comp (.fst _ _)) (.snd _ _) d


end CertDecode

/-! ### 3. Input padding and asymptotic estimates -/

section PadAndAsymptotics

/-- The binary disjunction gate on two wires. -/
private def orGate : Circuit Unbounded.extSignature 2 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) fun i => i

/-- Disjunction of two single-output circuits on the same inputs. -/
private def orExt {n : ℕ} (A B : Circuit Unbounded.extSignature n 1) :
    Circuit Unbounded.extSignature n 1 :=
  orGate.comp (A.append B)

private theorem orExt_mem_SignatureCircuitSAT_iff {n : ℕ} (m : ℕ)
    (A B : Circuit Unbounded.extSignature n 1) :
    (⟨n, orExt A B⟩ ∈ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) ↔
      ⟨n, A⟩ ∈ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) ∨
        ⟨n, B⟩ ∈ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) := by
  simp only [mem_SignatureCircuitSAT, orExt, orGate, Circuit.eval_comp, Circuit.eval_oneGate,
    Circuit.eval_append, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
    Fin.exists_fin_two, ← exists_or]
  refine exists_congr fun x => ?_
  have h0 : ∀ f g : Fin 1 → Bool, Fin.append f g (0 : Fin (1 + 1)) = f 0 := fun f g => rfl
  have h1 : ∀ f g : Fin 1 → Bool, Fin.append f g (1 : Fin (1 + 1)) = g 0 := fun f g => rfl
  simp only [h0, h1, decide_eq_true_eq]

private theorem code_orExt {n : ℕ} (A B : Circuit Unbounded.extSignature n 1) :
    (orExt A B).code = Circuit.compCode n orGate.code (Circuit.appendCode n A.code B.code) := by
  simp only [orExt, Circuit.code_comp, Circuit.code_append]

/-- The padded disjunction of a check circuit `C₁` on `q₁` inputs and the certificate verifier
`certificateCircuitExt D dW w`, both lifted to `N` inputs. -/
private def checkedCircuit {q₁ q r : ℕ} (C₁ : Circuit Unbounded.extSignature q₁ 1)
    (D : Circuit Unbounded.extSignature q (3 * (r + 1))) (dW : ℕ) (w : List Bool) (N : ℕ)
    (h₁ : q₁ ≤ N) (h₂ : q ≤ N) : Circuit Unbounded.extSignature N 1 :=
  orExt (Unbounded.padTo C₁ N h₁) (Unbounded.padTo (certificateCircuitExt D dW w) N h₂)

private theorem depth_checkedCircuit_le {q₁ q r : ℕ} (C₁ : Circuit Unbounded.extSignature q₁ 1)
    (D : Circuit Unbounded.extSignature q (3 * (r + 1))) (dW : ℕ) (w : List Bool) (N : ℕ)
    (h₁ : q₁ ≤ N) (h₂ : q ≤ N) :
    (checkedCircuit C₁ D dW w N h₁ h₂).depth ≤ max C₁.depth (D.depth + dW + 5) + 1 := by
  have := depth_certificateCircuitExt_le D dW w
  have := Unbounded.depth_padTo_le C₁ N h₁
  have := Unbounded.depth_padTo_le (certificateCircuitExt D dW w) N h₂
  circuit_bound [checkedCircuit, orExt, orGate]

private theorem checkedCircuit_not_mem_SignatureCircuitSAT_iff {q₁ q r : ℕ} (m : ℕ)
    (C₁ : Circuit Unbounded.extSignature q₁ 1)
    (D : Circuit Unbounded.extSignature q (3 * (r + 1))) (dW : ℕ) (w : List Bool) (N : ℕ)
    (h₁ : q₁ ≤ N) (h₂ : q ≤ N) :
    (⟨N, checkedCircuit C₁ D dW w N h₁ h₂⟩ ∉
        SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) ↔
      (⟨q₁, C₁⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) ∧
        ⟨q, certificateCircuitExt D dW w⟩ ∉
          SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) := by
  simp only [checkedCircuit, orExt_mem_SignatureCircuitSAT_iff,
    Unbounded.padTo_mem_SignatureCircuitSAT_iff, not_or]

/-- Splitting the second component of a pair at a length computed in binary from the first is
polynomial-time, since the length can be clamped to that of the second component. -/
private theorem computableInPolyTime_take_and_drop {ℓ : List Bool → ℕ}
    (hℓ : ComputableInPolyTime ℓ encBits encNat) :
    ComputableInPolyTime (fun p : List Bool × List Bool => p.2.take (ℓ p.1))
        (encProd encBits encBits) encBits ∧
      ComputableInPolyTime (fun p : List Bool × List Bool => p.2.drop (ℓ p.1))
        (encProd encBits encBits) encBits := by
  have hmin := binary_min_unary_left' (hℓ.comp (.fst encBits encBits))
    (ComputableInPolyTime.length_bits.comp (.snd encBits encBits))
  exact ⟨(ComputableInPolyTime.bitsTakeWithInput (.snd encBits encBits) hmin).of_enc_eq fun _ =>
      List.take_eq_take_min,
    (ComputableInPolyTime.bitsDropWithInput (.snd encBits encBits) hmin).of_enc_eq fun _ =>
      List.drop_eq_drop_min⟩

/-- The padded checked-decoder circuit for the certificate `p.2 = e ++ w` with `|e| = ℓ p.1`: the
check circuit `C₁ (p.1, e)` and the certificate verifier of the decoder `D (p.1, e)` for the
witness `w`, lifted to `max (max (q₁ p.1) (q p.1)) |p.1|` inputs. -/
private def checkedPad {q₁ q r ℓ : List Bool → ℕ} (dW : ℕ)
    (C₁ : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q₁ p.1) 1)
    (D : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q p.1) (3 * (r p.1 + 1)))
    (p : List Bool × List Bool) : Σ n, Circuit Unbounded.extSignature n 1 :=
  ⟨max (max (q₁ p.1) (q p.1)) p.1.length,
    checkedCircuit (C₁ (p.1, p.2.take (ℓ p.1))) (D (p.1, p.2.take (ℓ p.1))) dW
      (p.2.drop (ℓ p.1)) _ ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))⟩

private theorem computableInPolyTime_checkedPad {q₁ q r ℓ : List Bool → ℕ}
    (C₁ : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q₁ p.1) 1)
    (D : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q p.1) (3 * (r p.1 + 1)))
    (hq₁ : ComputableInPolyTime q₁ encBits encUnary) (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary) (hℓ : ComputableInPolyTime ℓ encBits encNat)
    (hC₁ : ComputableInPolyTime (fun p => (C₁ p).code) (encProd encBits encBits)
      (Circuit.encCode Unbounded.encExtOp))
    (hD : ComputableInPolyTime (fun p => (D p).code) (encProd encBits encBits)
      (Circuit.encCode Unbounded.encExtOp)) (dW : ℕ) :
    ComputableInPolyTime (checkedPad (ℓ := ℓ) dW C₁ D) (encProd encBits encBits)
      (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  let encP := encProd encBits encBits
  obtain ⟨htake, hdrop⟩ := computableInPolyTime_take_and_drop hℓ
  have harg := (fst encBits encBits).prod htake
  have hcert := computableInPolyTime_certificateCircuitExt_of (enc := encP)
    (q := fun p : List Bool × List Bool => q p.1) (r := fun p : List Bool × List Bool => r p.1)
    (w := fun p : List Bool × List Bool => p.2.drop (ℓ p.1))
    (fun p : List Bool × List Bool => D (p.1, p.2.take (ℓ p.1)))
    (hq.comp (.fst _ _)) (hr.comp (.fst _ _)) (hD.comp harg) hdrop dW
  have hC₁s : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (⟨q₁ p.1, C₁ (p.1, p.2.take (ℓ p.1))⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encP (Unbounded.encExtCircuit 1) :=
    ((hq₁.comp (.fst _ _)).prod (hC₁.comp harg)).of_enc_eq fun p => rfl
  have hmax : ComputableInPolyTime
      (fun p : List Bool × List Bool => max (max (q₁ p.1) (q p.1)) p.1.length) encP encUnary :=
    unary_max' (unary_max' (hq₁.comp (.fst _ _)) (hq.comp (.fst _ _)))
      (((encoding_length encBits).comp (.fst _ _)).of_enc_eq fun _ => rfl)
  have hac := (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1).snd'
  have hmaxBin := unary_to_binary.comp hmax
  exact (hmax.prod (Circuit.computableInPolyTime_compCode hmaxBin (.const orGate.code)
    (Circuit.computableInPolyTime_appendCode hmaxBin
      (hac.comp (Unbounded.computableInPolyTime_padTo
        (fun _ => (le_max_left _ _).trans (le_max_left _ _)) hC₁s hmax))
      (hac.comp (Unbounded.computableInPolyTime_padTo
        (fun _ => (le_max_right _ _).trans (le_max_left _ _)) hcert hmax))))).of_enc_eq
    fun _ => by
      rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, checkedPad, checkedCircuit, code_orExt]
      rfl

end PadAndAsymptotics

/-! ### 4. Unconditional `NTIME` simulation and hard-witness transfer -/

section WitnessTransfer

/-- **Small-`ACC⁰`-witness language** of a succinct 3-CNF family `D`: the set of inputs `x` whose
represented 3-CNF `toCNFExt m (D x)` has a satisfying assignment computable by an `ACC⁰[m]` circuit
of depth at most `dW` and canonical code length at most `L x`. -/
@[expose] def smallACC0WitnessLanguage (m dW : ℕ) {q r : List Bool → ℕ}
    (D : (x : List Bool) → Circuit Unbounded.extSignature (q x) (3 * (r x + 1)))
    (L : List Bool → ℕ) : Set (List Bool) :=
  {x | ∃ W : Circuit Unbounded.extSignature (r x) 1,
    W.depth ≤ dW ∧ (Circuit.encCode Unbounded.encExtOp W.code).length ≤ L x ∧
    (toCNFExt m (D x)).eval
      (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true}

/-- **Checked `ACC⁰` decoders of a succinct 3-CNF**: for an instance `x`, a certificate `e` of
length `certLength x`, quasi-polynomial in `|x|`, selects a decoder `decoder (x, e)` of `J x`
output bits on `q x` inputs and a check circuit `check (x, e)` on `q₁ x` inputs; the decoder is only
to be trusted when the check circuit is unsatisfiable. Both families are polynomial-time uniform and
of constant depth. This is the form in which Williams compresses the polynomial-size decoders of a
succinct reduction into `ACC⁰[m]` under `P ⊆ ACC⁰` ([Williams2014], Lemma 3.1), whose certificates
are the codes of the guessed circuits, quasi-polynomially long when `P` has quasi-polynomial-size
circuits; `exists_checkedDecoders` builds it. -/
structure CheckedACC0Decoders (dC dD : ℕ) (q₁ q J : List Bool → ℕ) where
  /-- The length of the certificate `e` of an instance. -/
  certLength : List Bool → ℕ
  /-- The constant in the quasi-polynomial bound on the certificate length. -/
  slack : ℕ
  /-- The degree in the quasi-polynomial bound on the certificate length. -/
  degree : ℕ
  /-- The check circuit `check (x, e)`; the certificate `e` is good when it is unsatisfiable. -/
  check : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q₁ p.1) 1
  /-- The decoder `decoder (x, e)` of the bits of a clause from its address. -/
  decoder : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q p.1) (J p.1)
  /-- The certificate length is computable in binary in polynomial time. -/
  certLength_polyTime : ComputableInPolyTime certLength encBits encNat
  /-- The certificate length is quasi-polynomial. -/
  certLength_le : ∀ x, certLength x ≤ 2 ^ (slack * (Nat.log 2 x.length + 1) ^ degree)
  /-- The code of the check circuit is computable in polynomial time. -/
  check_polyTime : ComputableInPolyTime (fun p => (check p).code) (encProd encBits encBits)
    (Circuit.encCode Unbounded.encExtOp)
  /-- The code of the decoder is computable in polynomial time. -/
  decoder_polyTime : ComputableInPolyTime (fun p => (decoder p).code) (encProd encBits encBits)
    (Circuit.encCode Unbounded.encExtOp)
  /-- The check circuits have depth at most `dC`. -/
  depth_check_le : ∀ p, (check p).depth ≤ dC
  /-- The decoders have depth at most `dD`. -/
  depth_decoder_le : ∀ p, (decoder p).depth ≤ dD

/-- **Checked-decoder small-witness language**: inputs `x` with a certificate `e` of length
`ℓ x` such that the check circuit `C₁ (x, e)` is unsatisfiable and the formula of the decoder
`D (x, e)` has a satisfying assignment computable by an `ACC⁰[m]` circuit of depth at most `dW` and
canonical code length at most `L x`. -/
@[expose] def checkedACC0WitnessLanguage (m dW : ℕ) {q₁ q r : List Bool → ℕ}
    (C₁ : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q₁ p.1) 1)
    (D : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q p.1) (3 * (r p.1 + 1)))
    (ℓ L : List Bool → ℕ) : Set (List Bool) :=
  {x | ∃ e : List Bool, e.length = ℓ x ∧
    (⟨q₁ x, C₁ (x, e)⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) ∧
    ∃ W : Circuit Unbounded.extSignature (r x) 1, W.depth ≤ dW ∧
      (Circuit.encCode Unbounded.encExtOp W.code).length ≤ L x ∧
      (toCNFExt m (D (x, e))).eval
        (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true}

/-- The bounds on `n + 1`, on `P ≥ 1` and on a certificate length `L ≤ c P`, all in terms of
`(n + 1) ^ (c + 1) * P`. -/
private theorem le_succ_pow_mul {n c P L : ℕ} (hP : 1 ≤ P) (hL : L ≤ c * P) :
    n + 1 ≤ (n + 1) ^ (c + 1) * P ∧ P ≤ (n + 1) ^ (c + 1) * P ∧
      L ≤ c * ((n + 1) ^ (c + 1) * P) := by
  have hn : n + 1 ≤ (n + 1) ^ (c + 1) := Nat.le_self_pow (by omega) _
  have hP' : P ≤ (n + 1) ^ (c + 1) * P := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
  exact ⟨hn.trans (Nat.le_mul_of_pos_right _ hP), hP', hL.trans (Nat.mul_le_mul_left c hP')⟩

/-- **Subexponential-savings `NTIME` simulation of checked small `ACC⁰` witnesses with
subexponential certificates**: generalizes `checkedACC0WitnessLanguage_mem_NTIME_of_acc0SAT` to any
binary-polynomial-time certificate length `ℓ x ≤ c * 2 ^ Nat.nthRoot r_w |x|`. -/
private theorem checkedACC0WitnessLanguage_mem_NTIME_subexp (dC dD dW : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (r_w : ℕ) (δ c₀ : ℝ), 0 < r_w ∧ 0 < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∀ {q₁ q r ℓ : List Bool → ℕ}
        (C₁ : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q₁ p.1) 1)
        (D : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q p.1) (3 * (r p.1 + 1)))
        (c : ℕ),
        ComputableInPolyTime q₁ encBits encUnary →
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime ℓ encBits encNat →
        ComputableInPolyTime (fun p => (C₁ p).code) (encProd encBits encBits)
          (Circuit.encCode Unbounded.encExtOp) →
        ComputableInPolyTime (fun p => (D p).code) (encProd encBits encBits)
          (Circuit.encCode Unbounded.encExtOp) →
        (∀ p, (C₁ p).depth ≤ dC) →
        (∀ p, (D p).depth ≤ dD) →
        (∀ x, q₁ x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, ℓ x ≤ c * 2 ^ Nat.nthRoot r_w x.length) →
        checkedACC0WitnessLanguage m dW C₁ D ℓ (fun x => 2 ^ Nat.nthRoot r_w x.length) ∈
          NTIME encBits fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ := by
  obtain ⟨ε, δ', c₀', hε, hεδ, hδ1', hc₀', decideSAT, T_sat, hSAT_O, hSAT_corr, M_sat, hSAT_time⟩ :=
    exists_acc0SAT_decider (max dC (dD + dW + 5) + 1) hm
  obtain ⟨r_w, δ, c₀, hrw_pos, hδ0, hδ1, hc₀, hgen⟩ := exists_ntime_of_padded_unsat_of_fastSAT
    (encC := Unbounded.encExtCircuit 1) (vars := Sigma.fst)
    (Valid := fun c => c.2.depth ≤ max dC (dD + dW + 5) + 1)
    (SAT := SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)))
    ⟨ε, δ', c₀', hε, hεδ, hδ1', hc₀', decideSAT, T_sat, T_sat, hSAT_O, hSAT_corr, M_sat, hSAT_time⟩
  refine ⟨r_w, δ, c₀, hrw_pos, hδ0, hδ1, hc₀, ?_⟩
  intro q₁ q r ℓ C₁ D c hq₁ hq hr hℓ hC₁ hD hdC hdD hq₁_le hq_le hℓ_le
  obtain ⟨T, S, C, d, hℓ₂O, hT⟩ := exists_computableInO_two_pow_nthRoot r_w 2 1
  obtain ⟨Tℓ, _, hTℓ, -, hℓaO⟩ := hℓ.exists_computableInO
  obtain ⟨Cℓ, dℓ, hTℓ_le⟩ := hTℓ.exists_le
  obtain ⟨Ta, _, hTa, -, haddO⟩ := ComputableInPolyTime.unary_add.exists_computableInO
  obtain ⟨Ca, da, hTa_le⟩ := hTa.exists_le
  let a : ℕ := (c + d + dℓ + 8) * (da + 1)
  have ha1 : c + d + dℓ + 8 ≤ a := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hpowΦ (n k₁ k₂ : ℕ) (hk₁ : k₁ ≤ a) (hk₂ : k₂ ≤ a) :
      (n + 1) ^ k₁ * 2 ^ (k₂ * Nat.nthRoot r_w n) ≤
        (n + 1) ^ a * 2 ^ (a * Nat.nthRoot r_w n) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) hk₁)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk₂))
  have hΛO :
      ComputableInOWithOutput (fun x : List Bool => ℓ x + (2 * 2 ^ Nat.nthRoot r_w x.length + 1))
        encBits encUnary _ _ :=
    haddO.comp ((ComputableInOWithOutput.natToUnary.comp hℓaO).prod hℓ₂O)
  have hΛO' := hΛO.mono_time
      (T' := fun x => a * ((x.length + 1) ^ a * 2 ^ (a * Nat.nthRoot r_w x.length)))
      (Cℓ + c + C + Ca * (2 * c + 7) ^ da) fun x => by
    set n := x.length
    set P := 2 ^ Nat.nthRoot r_w n
    obtain ⟨hY1, hPY, hcY⟩ := le_succ_pow_mul (n := n) (P := P) Nat.one_le_two_pow (hℓ_le x)
    set Y := (n + 1) ^ (c + 1) * P
    set Φ := (n + 1) ^ a * 2 ^ (a * Nat.nthRoot r_w n)
    have h1 : Tℓ x ≤ Cℓ * Φ :=
      (show Tℓ x ≤ Cℓ * (n + 1) ^ dℓ by simpa [encBits_apply] using hTℓ_le x).trans
        (Nat.mul_le_mul_left _ (by simpa using hpowΦ n dℓ 0 (by omega) (Nat.zero_le _)))
    have h0 : ℓ x ≤ c * Φ := (hℓ_le x).trans
      (Nat.mul_le_mul_left _ (by simpa using hpowΦ n 0 1 (Nat.zero_le _) (by omega)))
    have h2 : T x ≤ C * Φ := (show T x ≤ C * ((n + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w n)) by
      simpa only [Nat.mul_assoc] using hT x).trans
      (Nat.mul_le_mul_left _ (hpowΦ n d d (by omega) (by omega)))
    have h3 : Ta (ℓ x, 2 * P + 1) ≤ Ca * (2 * c + 7) ^ da * Φ :=
      (((hTa_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (show (encProd encUnary encUnary (ℓ x, 2 * P + 1)).length + 1 ≤ (2 * c + 7) * Y by
          simp only [length_encProd, encUnary_apply, List.length_replicate,
            Nat.add_mul, Nat.mul_assoc]
          omega) da))).trans_eq (by rw [mul_pow, Nat.mul_assoc])).trans (Nat.mul_le_mul_left _ <| by
        simpa only [Y, P, mul_pow, ← pow_mul, Nat.mul_comm (Nat.nthRoot r_w n) da] using
          hpowΦ n ((c + 1) * da) da (Nat.mul_le_mul (by omega) (Nat.le_succ _))
            ((Nat.le_succ da).trans (Nat.le_mul_of_pos_left _ (by omega))))
    have hK := Nat.mul_le_mul_left (Cℓ + c + C + Ca * (2 * c + 7) ^ da)
      ((Nat.le_mul_of_pos_left Φ (show 0 < a by omega)).trans (Nat.le_add_right _ 1))
    have heq : (Cℓ + c + C + Ca * (2 * c + 7) ^ da) * Φ =
        Cℓ * Φ + c * Φ + C * Φ + Ca * (2 * c + 7) ^ da * Φ := by simp only [Nat.add_mul]
    dsimp only [Function.comp_apply, id_eq]
    omega
  refine hgen (checkedPad (ℓ := ℓ) dW C₁ D) (checkedACC0WitnessLanguage m dW C₁ D ℓ
    fun x => 2 ^ Nat.nthRoot r_w x.length) a c hΛO'
    (computableInPolyTime_checkedPad (ℓ := ℓ) C₁ D hq₁ hq hr hℓ hC₁ hD dW) (fun x w hw => ?_)
    (fun x w => (depth_checkedCircuit_le (C₁ (x, w.take (ℓ x))) (D (x, w.take (ℓ x))) dW
      (w.drop (ℓ x)) _ ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))).trans (Nat.add_le_add_right
        (max_le_max (hdC _) (Nat.add_le_add_right (Nat.add_le_add_right (hdD _) dW) 5)) 1))
    (fun _ _ => le_max_right _ _)
    (fun x _ => max_le (max_le (hq₁_le x) (hq_le x)) (by change x.length ≤ _; omega)) fun x => ?_
  · obtain ⟨hY1, hPY, hcY⟩ := le_succ_pow_mul (n := x.length) (P := 2 ^ Nat.nthRoot r_w x.length)
      Nat.one_le_two_pow (hℓ_le x)
    exact (show (encProd encBits encBits (x, w)).length + 1 ≤
        (c + 7) * ((x.length + 1) ^ (c + 1) * 2 ^ Nat.nthRoot r_w x.length) by
      simp only [length_encProd, encBits_apply, show w.length = _ from hw, Nat.add_mul]
      omega).trans (Nat.mul_le_mul (by omega)
        (by simpa only [one_mul] using hpowΦ x.length (c + 1) 1 (by omega) (by omega)))
  · exact ⟨fun ⟨e, he, hC, W, hWd, hWl, hWs⟩ =>
      let ⟨w, hw, hcert⟩ := (exists_cert_not_mem_SignatureCircuitSAT_iff m (D (x, e)) dW
        (2 ^ Nat.nthRoot r_w x.length)).2 ⟨W, hWd, hWl, hWs⟩
      ⟨e ++ w, by simp only [List.length_append, he, hw],
        (checkedCircuit_not_mem_SignatureCircuitSAT_iff m _ _ dW _ _ _ _).2 <| by
          rw [List.take_left' he, List.drop_left' he]
          exact ⟨hC, hcert⟩⟩,
      fun ⟨w', hw', hunsat⟩ =>
      let ⟨h1, h2⟩ := (checkedCircuit_not_mem_SignatureCircuitSAT_iff m _ _ dW _ _ _ _).1 hunsat
      ⟨w'.take (ℓ x), List.length_take_of_le (le_of_le_of_eq (Nat.le_add_right _ _) hw'.symm), h1,
        (exists_cert_not_mem_SignatureCircuitSAT_iff m (D (x, w'.take (ℓ x))) dW
          (2 ^ Nat.nthRoot r_w x.length)).1
          ⟨w'.drop (ℓ x), by rw [List.length_drop, show w'.length = _ from hw',
            Nat.add_sub_cancel_left], h2⟩⟩⟩

/-- Combine a quasilinear input bound with a quasi-polynomial certificate bound under one constant
for `2 ^ Nat.nthRoot r_w |x|`. -/
private theorem exists_common_subexp_const {q₁ q : List Bool → ℕ} {dC dD r_w : ℕ}
    (hrw : 0 < r_w) {J : List Bool → ℕ} (R : CheckedACC0Decoders dC dD q₁ q J) {c₁ : ℕ}
    (hq₁_le : ∀ x, q₁ x ≤ x.length + c₁ * Nat.log 2 (x.length + 2) + c₁)
    (hq_le : ∀ x, q x ≤ x.length + c₁ * Nat.log 2 (x.length + 2) + c₁) :
    ∃ c : ℕ,
      (∀ x, q₁ x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      ∀ x, R.certLength x ≤ c * 2 ^ Nat.nthRoot r_w x.length := by
  obtain ⟨cℓ, hℓ_le₀⟩ := QuasipolynomiallyBounded.exists_le_mul_two_pow_nthRoot
    (f := fun n => 2 ^ (R.slack * (Nat.log 2 n + 1) ^ R.degree))
    (.of_le_two_pow_log_succ fun _ => le_rfl) hrw
  have hmono (x : List Bool) : x.length + c₁ * Nat.log 2 (x.length + 2) + c₁ ≤
      x.length + (c₁ + cℓ) * Nat.log 2 (x.length + 2) + (c₁ + cℓ) :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)
      (Nat.le_add_right _ _)
  exact ⟨c₁ + cℓ, fun x => (hq₁_le x).trans (hmono x), fun x => (hq_le x).trans (hmono x),
    fun x => ((R.certLength_le x).trans (hℓ_le₀ x.length)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

/-- **Subexponential-savings `NTIME` simulation of checked small `ACC⁰` witnesses**: the
checked-decoder analogue of `smallACC0WitnessLanguage_mem_NTIME_of_acc0SAT`. The decoder
`R.decoder (x, e)` may depend on a certificate `e` of quasi-polynomial length `R.certLength x`,
which a second constant-depth `ACC⁰[m]` circuit `R.check (x, e)` must certify by being
unsatisfiable. For every depth bounds `dC`, `dD`, `dW` and modulus `m > 0` there are `r_w > 0`,
`0 < δ < 1`, `c₀ > 0` such that for every polynomial-time uniform such family with quasilinear
input counts `q₁`, `q` the language `checkedACC0WitnessLanguage m dW R.check R.decoder R.certLength
(fun x => 2 ^ Nat.nthRoot r_w |x|)` lies in `NTIME(⌊2 ^ (n - c₀ * n ^ δ)⌋₊)`. The machine guesses
`e` and the witness circuit and runs the `ACC⁰-SAT` algorithm once on the disjunction of the two
padded circuits. -/
theorem checkedACC0WitnessLanguage_mem_NTIME_of_acc0SAT (dC dD dW : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (r_w : ℕ) (δ c₀ : ℝ), 0 < r_w ∧ 0 < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∀ {q₁ q r : List Bool → ℕ} (R : CheckedACC0Decoders dC dD q₁ q fun x => 3 * (r x + 1))
        (c : ℕ),
        ComputableInPolyTime q₁ encBits encUnary →
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        (∀ x, q₁ x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        checkedACC0WitnessLanguage m dW R.check R.decoder R.certLength
          (fun x => 2 ^ Nat.nthRoot r_w x.length) ∈
          NTIME encBits fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ := by
  obtain ⟨r_w, δ, c₀, hrw_pos, hδ0, hδ1, hc₀, hsim⟩ :=
    checkedACC0WitnessLanguage_mem_NTIME_subexp dC dD dW hm
  refine ⟨r_w, δ, c₀, hrw_pos, hδ0, hδ1, hc₀, fun R c₁ hq₁ hq hr hq₁_le hq_le => ?_⟩
  obtain ⟨c, hq₁', hq', hℓ'⟩ := exists_common_subexp_const hrw_pos R hq₁_le hq_le
  exact hsim R.check R.decoder c hq₁ hq hr R.certLength_polyTime R.check_polyTime
    R.decoder_polyTime R.depth_check_le R.depth_decoder_le hq₁' hq' hℓ'

/-- **Hard-witness transfer for checked quasilinear `ACC⁰` succinct 3-CNF reductions with
subexponential certificates**: generalizes `exists_hard_checkedACC0Witness` from quasi-polynomial
certificate lengths to any binary-polynomial-time certificate length
`ℓ x ≤ c * 2 ^ Nat.nthRoot r_w |x|`. Used for the exponential size-depth tradeoff for `E ^ NP`
([Williams2014], Theorem 1.2), where the guessed circuit for the run-bit language has
subexponential code length. -/
theorem exists_hard_checkedACC0Witness_subexp (dC dD dW : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (r_w : ℕ) (H : Set (List Bool)), 0 < r_w ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ∀ {q₁ q r ℓ : List Bool → ℕ}
        (C₁ : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q₁ p.1) 1)
        (D : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (q p.1) (3 * (r p.1 + 1)))
        (c : ℕ),
        ComputableInPolyTime q₁ encBits encUnary →
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime ℓ encBits encNat →
        ComputableInPolyTime (fun p => (C₁ p).code) (encProd encBits encBits)
          (Circuit.encCode Unbounded.encExtOp) →
        ComputableInPolyTime (fun p => (D p).code) (encProd encBits encBits)
          (Circuit.encCode Unbounded.encExtOp) →
        (∀ p, (C₁ p).depth ≤ dC) →
        (∀ p, (D p).depth ≤ dD) →
        (∀ x, q₁ x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, ℓ x ≤ c * 2 ^ Nat.nthRoot r_w x.length) →
        (∀ x e, e.length = ℓ x →
          ⟨q₁ x, C₁ (x, e)⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) →
          (toCNFExt m (D (x, e))).Satisfiable → x ∈ H) →
        ∀ N₀ : ℕ, ∃ x ∈ H, N₀ ≤ x.length ∧ ¬ ∃ e : List Bool, e.length = ℓ x ∧
          (⟨q₁ x, C₁ (x, e)⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) ∧
          ∃ W : Circuit Unbounded.extSignature (r x) 1, W.depth ≤ dW ∧
            (Circuit.encCode Unbounded.encExtOp W.code).length ≤ 2 ^ Nat.nthRoot r_w x.length ∧
            (toCNFExt m (D (x, e))).eval
              (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
  obtain ⟨r_w, δ, c₀, hrw_pos, hδ, _, hc₀, hsim⟩ :=
    checkedACC0WitnessLanguage_mem_NTIME_subexp dC dD dW hm
  obtain ⟨H, hH_mem, hH_ne⟩ := exists_mem_NTIME_two_pow_forall_exists_length_ge hδ hc₀
  refine ⟨r_w, H, hrw_pos, hH_mem, ?_⟩
  intro q₁ q r ℓ C₁ D c hq₁ hq hr hℓ hC₁ hD hdC hdD hq₁_le hq_le hℓ_le hred N₀
  obtain ⟨x, hx, hne⟩ :=
    hH_ne _ (hsim C₁ D c hq₁ hq hr hℓ hC₁ hD hdC hdD hq₁_le hq_le hℓ_le) N₀
  have hsub : x ∈ checkedACC0WitnessLanguage m dW C₁ D ℓ
      (fun x => 2 ^ Nat.nthRoot r_w x.length) → x ∈ H :=
    fun ⟨e, he, hC, W, _, _, hsat⟩ =>
      hred x e he hC ⟨fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0, hsat⟩
  by_cases hxH : x ∈ H
  · exact ⟨x, hxH, hx, fun hW => hne ⟨fun _ => hW, fun _ => hxH⟩⟩
  · exact absurd (hne ⟨fun h => absurd h hxH, fun h => absurd (hsub h) hxH⟩) id

/-- **Hard-witness transfer for checked quasilinear `ACC⁰` succinct 3-CNF reductions**: the
checked-decoder analogue of `exists_hard_acc0Witness_of_quasilinear_reduction`. For every depth
bounds `dC`, `dD`, `dW` and modulus `m > 0` there are `r_w > 0` and a language
`H ∈ NTIME encBits (2 ^ n)` such that whenever checked decoders `R` with quasilinear input counts
`q₁`, `q` reduce `H` in the sense that every certificate `e` of length `R.certLength x` passing the
check `R.check (x, e)` and whose formula `toCNFExt m (R.decoder (x, e))` is satisfiable puts `x`
in `H`, there are `x ∈ H` of arbitrarily large length with no certificate `e` passing the check
and admitting a depth-`≤ dW`, code-length-`≤ 2 ^ Nat.nthRoot r_w |x|` `ACC⁰[m]` satisfying
witness circuit. -/
theorem exists_hard_checkedACC0Witness (dC dD dW : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (r_w : ℕ) (H : Set (List Bool)), 0 < r_w ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ∀ {q₁ q r : List Bool → ℕ} (R : CheckedACC0Decoders dC dD q₁ q fun x => 3 * (r x + 1))
        (c : ℕ),
        ComputableInPolyTime q₁ encBits encUnary →
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        (∀ x, q₁ x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x e, e.length = R.certLength x →
          ⟨q₁ x, R.check (x, e)⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) →
          (toCNFExt m (R.decoder (x, e))).Satisfiable → x ∈ H) →
        ∀ N₀ : ℕ, ∃ x ∈ H, N₀ ≤ x.length ∧ ¬ ∃ e : List Bool, e.length = R.certLength x ∧
          (⟨q₁ x, R.check (x, e)⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) ∧
          ∃ W : Circuit Unbounded.extSignature (r x) 1, W.depth ≤ dW ∧
            (Circuit.encCode Unbounded.encExtOp W.code).length ≤ 2 ^ Nat.nthRoot r_w x.length ∧
            (toCNFExt m (R.decoder (x, e))).eval
              (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
  obtain ⟨r_w, H, hrw_pos, hH_mem, hhard⟩ := exists_hard_checkedACC0Witness_subexp dC dD dW hm
  refine ⟨r_w, H, hrw_pos, hH_mem, fun R c₁ hq₁ hq hr hq₁_le hq_le hred N₀ => ?_⟩
  obtain ⟨c, hq₁', hq', hℓ'⟩ := exists_common_subexp_const hrw_pos R hq₁_le hq_le
  exact hhard R.check R.decoder c hq₁ hq hr R.certLength_polyTime R.check_polyTime
    R.decoder_polyTime R.depth_check_le R.depth_decoder_le hq₁' hq' hℓ' hred N₀

/-- The checked decoders of an unchecked family `D`: no certificate, and the constant `false`
check circuit, which is unsatisfiable. -/
private def uncheckedDecoders {dD : ℕ} {q r : List Bool → ℕ}
    (D : (x : List Bool) → Circuit Unbounded.extSignature (q x) (3 * (r x + 1)))
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits (Circuit.encCode Unbounded.encExtOp))
    (hdepth : ∀ x, (D x).depth ≤ dD) :
    CheckedACC0Decoders 1 dD (fun _ => 0) q fun x => 3 * (r x + 1) where
  certLength _ := 0
  slack := 0
  degree := 0
  check _ := Unbounded.constCircuit Unbounded.toExt false
  decoder p := D p.1
  certLength_polyTime := ComputableInPolyTime.const 0
  certLength_le _ := Nat.zero_le _
  check_polyTime := ComputableInPolyTime.const _
  decoder_polyTime := hD.comp (ComputableInPolyTime.fst encBits encBits)
  depth_check_le _ := Unbounded.depth_constCircuit_le false
  depth_decoder_le p := hdepth p.1

/-- **Subexponential-savings `NTIME` simulation of small `ACC⁰` witnesses** ([Williams2014],
Theorem 3.2 witness-checking step combined with Theorem 4.1 `exists_acc0SAT_decider`): for every
constant decoder depth `dD`, witness depth `dW`, and modulus `m > 0`, there exist `r_w > 0`,
`0 < δ < 1`, and `c₀ > 0` (depending only on `dD`, `dW`, and `m`) such that for every
polynomial-time uniform depth-`≤ dD` `ACC⁰[m]` succinct 3-CNF family `D` with quasilinear
clause-index count `q x ≤ |x| + c * Nat.log 2 (|x| + 2) + c`, deciding whether `toCNFExt m (D x)`
has a depth-`≤ dW`, code-length-`≤ 2 ^ Nat.nthRoot r_w |x|` `ACC⁰[m]` satisfying witness lies in
`NTIME(⌊2 ^ (n - c₀ * n ^ δ)⌋₊)`. This is the checked version
(`checkedACC0WitnessLanguage_mem_NTIME_of_acc0SAT`) with no certificate `e` and the check circuit
the constant `false`. -/
theorem smallACC0WitnessLanguage_mem_NTIME_of_acc0SAT (dD dW : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (r_w : ℕ) (δ c₀ : ℝ), 0 < r_w ∧ 0 < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∀ {q r : List Bool → ℕ}
        (D : (x : List Bool) → Circuit Unbounded.extSignature (q x) (3 * (r x + 1)))
        (c : ℕ),
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime (fun x => (D x).code) encBits (Circuit.encCode Unbounded.encExtOp) →
        (∀ x, (D x).depth ≤ dD) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        smallACC0WitnessLanguage m dW D (fun x => 2 ^ Nat.nthRoot r_w x.length) ∈
          NTIME encBits fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ := by
  obtain ⟨r_w, δ, c₀, hrw, hδ0, hδ1, hc₀, hsim⟩ :=
    checkedACC0WitnessLanguage_mem_NTIME_of_acc0SAT 1 dD dW hm
  refine ⟨r_w, δ, c₀, hrw, hδ0, hδ1, hc₀, fun D c hq hr hD hdepth hq_le => ?_⟩
  rw [show smallACC0WitnessLanguage m dW D (fun x => 2 ^ Nat.nthRoot r_w x.length) =
      checkedACC0WitnessLanguage m dW (q₁ := fun _ => 0) (q := _) (r := _)
        (uncheckedDecoders D hD hdepth).check (uncheckedDecoders D hD hdepth).decoder
        (uncheckedDecoders D hD hdepth).certLength (fun x => 2 ^ Nat.nthRoot r_w x.length) from
    Set.ext fun _ => ⟨fun ⟨W, hW⟩ => ⟨[], rfl, constCircuit_false_not_mem_SignatureCircuitSAT m 0,
      W, hW⟩, fun ⟨_, _, _, W, hW⟩ => ⟨W, hW⟩⟩]
  exact hsim (uncheckedDecoders D hD hdepth) c (ComputableInPolyTime.const 0) hq hr
    (fun _ => Nat.zero_le _) hq_le

/-- **Hard-witness transfer for quasilinear `ACC⁰` succinct 3-CNF reductions** ([Williams2014],
Section 3, Theorem 3.2 diagonalization step): for every constant decoder depth `dD`, witness
depth `dW`, and modulus `m > 0`, there exist `r_w > 0` and a single language
`H ∈ NTIME encBits (2 ^ n)` such that every polynomial-time uniform depth-`≤ dD` `ACC⁰[m]`
quasilinear succinct 3-CNF reduction `D` of `H` has satisfiable instances `x ∈ H` of arbitrarily
large length whose represented 3-CNF `toCNFExt m (D x)` admits **no** satisfying
assignment computable by a depth-`≤ dW` `ACC⁰[m]` circuit of code length at most
`2 ^ Nat.nthRoot r_w x.length`. Hard instances of arbitrarily large length, rather than one, are
what an assumed asymptotic circuit bound can contradict: the witness budget is too small for any
circuit at short lengths. This is the checked version (`exists_hard_checkedACC0Witness`) with no
certificate `e` and the check circuit the constant `false`. -/
theorem exists_hard_acc0Witness_of_quasilinear_reduction (dD dW : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (r_w : ℕ) (H : Set (List Bool)), 0 < r_w ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ∀ {q r : List Bool → ℕ}
        (D : (x : List Bool) → Circuit Unbounded.extSignature (q x) (3 * (r x + 1)))
        (c : ℕ),
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime (fun x => (D x).code) encBits (Circuit.encCode Unbounded.encExtOp) →
        (∀ x, (D x).depth ≤ dD) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, x ∈ H ↔ (toCNFExt m (D x)).Satisfiable) →
        ∀ N₀ : ℕ, ∃ x ∈ H, N₀ ≤ x.length ∧ ¬ ∃ W : Circuit Unbounded.extSignature (r x) 1,
          W.depth ≤ dW ∧
          (Circuit.encCode Unbounded.encExtOp W.code).length ≤ 2 ^ Nat.nthRoot r_w x.length ∧
          (toCNFExt m (D x)).eval
            (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
  obtain ⟨r_w, H, hrw, hH, hhard⟩ := exists_hard_checkedACC0Witness 1 dD dW hm
  refine ⟨r_w, H, hrw, hH, ?_⟩
  intro q r D c hq hr hD hdepth hq_le hred N₀
  obtain ⟨x, hxH, hx, hno⟩ := hhard (uncheckedDecoders D hD hdepth) c
    (ComputableInPolyTime.const 0) hq hr (fun _ => Nat.zero_le _) hq_le
    (fun x _ _ _ hsat => (hred x).2 hsat) N₀
  exact ⟨x, hxH, hx, fun ⟨W, hWd, hWl, hWe⟩ =>
    hno ⟨[], rfl, constCircuit_false_not_mem_SignatureCircuitSAT m 0, W, hWd, hWl, hWe⟩⟩

end WitnessTransfer

end Cslib.Circuits.Boolean.SymAnd
