/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.CircuitCounting
public import CslibFrontier.Computability.Complexity.FineGrained.ContractionCounting
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.SqrtLog.Shifted

/-!
# Counting satisfying inputs of circuits by tensor contraction

For every finite Boolean signature, one native machine computes the number of satisfying inputs
of every circuit with `s` gates in time `2 ^ (A (s + 1) / √⌊log₂ (s + 2)⌋)` times a polynomial in
the encoding length, and in polynomial space
(`ContractionCounting.exists_circuitSatCounter`). On circuits with at most `C n + C` gates, for
`n` inputs, this is time `2 ^ O_C(n / √log n)` times a polynomial
(`ContractionCounting.exists_linearSizeCircuitSatCounter`), with the machine fixed before `C`.

The machine compiles the circuit with the frontier compiler (`Frontier.Compiler.toCNF`), which
introduces one variable for each reachable wire and preserves the count up to the factor
`2 ^ Compiler.freeShift` (`Compiler.acceptCount_eq_two_pow_freeShift_mul_modelCount`), and counts
the models of the formula with the tensor-contraction counter
`ContractionCounting.exists_modelCounter`. That counter runs in time
`2 ^ (A (m + 1) / √⌊log₂ (n + 2)⌋)` for `m` clauses on `n` variables, so it needs the formula to be
sparse: every reachable gate's wire is a variable, so a circuit of fan-in `k` with `o` outputs
compiles to at most `2 ^ (k + 1) (n + o)` clauses on `n` variables
(`Compiler.length_toCNF_le_numVars`). The number of variables is at most `k s + o`.

This replaces the `interpolationScale` rate of `CircuitCounting.exists_circuitSatCounter`, the
§6.4 rate of [OpenAI2026ETH], by the fixed-density rate of its Theorem 1.1.

### Source relation

Appendix C.1 of [OpenAI2026ETH] (p. 51) encodes a circuit with `n` inputs and `s` gates as a
3-CNF with a variable for each gate and `O(n + s)` variables and clauses, to decide satisfiability
of linear-size circuits in time `2 ^ o(n)`; Theorem 1.1 (p. 2) gives the fixed-density counting
rate `2 ^ O(n / √log n)` for `#k-SAT` with at most `D n` clauses. Exact counting over arbitrary
finite signatures, with the exponent in the number of gates, is a library extension.

## Main results

* `ContractionCounting.exists_shiftedCounter_of_polyTime_toCNF`: compose the tensor-contraction
  counter with a polynomial-time compilation to sparse bounded-width formulas and a power-of-two
  factor.
* `ContractionCounting.exists_circuitAcceptCounter`, `ContractionCounting.exists_circuitSatCounter`,
  `ContractionCounting.exists_booleanCircuitSatCounter`: the counter, with exponent
  `A (s + 1) / √⌊log₂ (s + 2)⌋` for `s` gates.
* `ContractionCounting.exists_linearSizeCircuitSatCounter`,
  `ContractionCounting.exists_linearSizeBooleanCircuitSatCounter`: for each size constant `C`,
  exponent `A (n + 1) / √⌊log₂ (n + 2)⌋` on circuits with at most `C n + C` gates.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem 1.1 (p. 2) and
  Appendix C.1 (p. 51).
-/

public section

namespace Cslib.Complexity.ContractionCounting

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Frontier Turing.MultiTapeTM
  Cslib.GenericRAM.NativeCertificate

/-! ### Composing the counter with a compilation to sparse formulas -/

/-- The time and space bookkeeping of `exists_shiftedCounter_of_polyTime_toCNF`: a model counter
with time `F ψ * (|ψ| + 1) ^ e₀`, run on a polynomial-time compilation `φ x` and multiplied by
`2 ^ shift x`, runs in time `G x * (|x| + 1) ^ e` whenever `F (φ x) ≤ G x`. -/
private theorem shiftedCount_inO {α : Type} {encA : α ↪ List Bool}
    {φ : α → CNF ℕ} (hφ : ComputableInPolyTime φ encA encCNF)
    {shift : α → ℕ} (hshift : ComputableInPolyTime shift encA encUnary)
    {countCNF F : CNF ℕ → ℕ} {e₀ b₀ : ℕ}
    (hcount : ComputableInOWithOutput countCNF encCNF encNat
      (fun ψ => F ψ * ((encCNF ψ).length + 1) ^ e₀) (fun ψ => ((encCNF ψ).length + 1) ^ b₀))
    (G : α → ℕ) (hG : ∀ x, F (φ x) ≤ G x) (hG1 : ∀ x, 1 ≤ G x) :
    ∃ e b, ComputableInOWithOutput (fun x => 2 ^ shift x * countCNF (φ x)) encA encNat
      (fun x => G x * ((encA x).length + 1) ^ e) (fun x => ((encA x).length + 1) ^ b) := by
  have hpow : ComputableInPolyTime (fun x => 2 ^ shift x) encA encNat := by fun_prop
  have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
      (encProd encNat encNat) encNat := by fun_prop
  let cCount : Cslib.GenericRAM.NativeCertificate countCNF encCNF encNat := ⟨_, _, hcount⟩
  have hc : cCount.FactorTimePolySpace F :=
    .of_polyBounded (.of_forall_le 1 e₀ fun _ => (one_mul _).ge)
      (.of_forall_le 1 b₀ fun _ => (one_mul _).ge) fun _ => le_rfl
  have hcφ := ((FactorTimePolySpace.ofPolyTime hφ).comp hc).mono_const (K' := G) 2 fun x => by
    linarith [hG x, hG1 x]
  obtain ⟨e, he⟩ :=
    ((((FactorTimePolySpace.ofPolyTime hpow).mono hG1).prod_same hcφ).comp_ofPolyTime
      hG1 hmul).computableInO
  exact ⟨e, e, he⟩

/-- **Counting through a sparse compilation.** Given a polynomial-time compilation `φ` to
formulas whose clauses have at most `k` literals, with at most `D (n + 1)` clauses on `n`
variables and at most `C μ + C` variables, and a polynomial-time shift, one machine computes
`2 ^ shift x * (φ x).modelCount` in time `2 ^ (A (μ x + 1) / √⌊log₂ (μ x + 2)⌋)` times a
polynomial in the encoding length, and in polynomial space. -/
theorem exists_shiftedCounter_of_polyTime_toCNF {α : Type} {encA : α ↪ List Bool} (k D C : ℕ)
    {φ : α → CNF ℕ} (hφ : ComputableInPolyTime φ encA encCNF)
    {shift : α → ℕ} (hshift : ComputableInPolyTime shift encA encUnary) (μ : α → ℕ)
    (hwidth : ∀ x, ∀ cl ∈ φ x, cl.length ≤ k)
    (hdense : ∀ x, (φ x).length ≤ D * ((φ x).numVars + 1))
    (hvars : ∀ x, (φ x).numVars ≤ C * μ x + C) :
    ∃ (count : α → ℕ) (A e b : ℕ),
      (∀ x, count x = 2 ^ shift x * (φ x).modelCount) ∧
      ComputableInOWithOutput count encA encNat
        (fun x => 2 ^ (A * (μ x + 1) / Nat.sqrt (Nat.log 2 (μ x + 2))) *
          ((encA x).length + 1) ^ e)
        (fun x => ((encA x).length + 1) ^ b) := by
  obtain ⟨countCNF, A₀, e₀, b₀, hspec, hinO⟩ := exists_modelCounter k
  set A := A₀ * (D + 1) * (8 * C + 14)
  have hG (x : α) : 2 ^ (A₀ * ((φ x).length + 1) / Nat.sqrt (Nat.log 2 ((φ x).numVars + 2))) ≤
      2 ^ (A * (μ x + 1) / Nat.sqrt (Nat.log 2 (μ x + 2))) :=
    Nat.pow_le_pow_right (by norm_num) <|
      (Nat.div_le_div_right <| (Nat.mul_assoc _ _ _).symm ▸
        Nat.mul_le_mul_left A₀ (by nlinarith [hdense x])).trans
        (Nat.mul_succ_div_sqrt_log_two_le (hvars x))
  obtain ⟨e, b, h⟩ := shiftedCount_inO hφ hshift hinO _ hG fun _ => Nat.one_le_two_pow
  exact ⟨_, A, e, b, fun x => by rw [hspec _ (hwidth x)], h⟩

/-! ### Circuits -/

/-- **Acceptance counting for circuits by tensor contraction.** For every finite Boolean
signature `σ` and output predicate `acc`, one machine computes `c.2.acceptCount I acc` on every
circuit `c`, in time `2 ^ (A (s + 1) / √⌊log₂ (s + 2)⌋)` times a polynomial in the encoding
length, where `s` is the number of gates, and in polynomial space. -/
theorem exists_circuitAcceptCounter {σ : Signature} [Finite σ.Op]
    (encOp : σ.Op ↪ List Bool) (I : Interpretation σ Bool) {m : ℕ}
    (acc : Fin m → Bool → Bool) :
    ∃ (count : (Σ n, Circuit σ n m) → ℕ) (A e b : ℕ),
      (∀ c, count c = c.2.acceptCount I acc) ∧
      ComputableInOWithOutput count (Circuit.encCircuit encOp m) encNat
        (fun c => 2 ^ (A * (c.2.size + 1) / Nat.sqrt (Nat.log 2 (c.2.size + 2))) *
          ((Circuit.encCircuit encOp m c).length + 1) ^ e)
        (fun c => ((Circuit.encCircuit encOp m c).length + 1) ^ b) := by
  obtain ⟨k, hk⟩ := Circuit.exists_fanInAtMost σ
  obtain ⟨count, A, e, b, hspec, hinO⟩ :=
    exists_shiftedCounter_of_polyTime_toCNF (k + 1) (2 ^ (k + 1) * (m + 1)) (k + m)
      (CircuitCounting.computableInPolyTime_toCNF encOp I acc)
      (CircuitCounting.computableInPolyTime_freeShift encOp I acc) (fun c => c.2.size)
      (fun c _ hcl => Compiler.length_le_of_mem_toCNF I acc (hk c.2) hcl)
      (fun c => (Compiler.length_toCNF_le_numVars I acc (hk c.2)).trans <|
        (Nat.mul_le_mul_left (2 ^ (k + 1)) (by nlinarith)).trans_eq (Nat.mul_assoc _ _ _).symm)
      (fun c => (Compiler.numVars_toCNF_le I acc (hk c.2)).trans (by nlinarith))
  exact ⟨count, A, e, b, fun c => by
    rw [hspec, Compiler.acceptCount_eq_two_pow_freeShift_mul_modelCount], hinO⟩

/-- **`#Circuit-SAT` by tensor contraction.** For every finite Boolean signature `σ`, one
machine computes the number `c.2.satCount I` of satisfying inputs of every circuit `c`, in time
`2 ^ (A (s + 1) / √⌊log₂ (s + 2)⌋)` times a polynomial in the encoding length, where `s` is the
number of gates, and in polynomial space. -/
theorem exists_circuitSatCounter {σ : Signature} [Finite σ.Op]
    (encOp : σ.Op ↪ List Bool) (I : Interpretation σ Bool) :
    ∃ (count : (Σ n, Circuit σ n 1) → ℕ) (A e b : ℕ),
      (∀ c, count c = c.2.satCount I) ∧
      ComputableInOWithOutput count (Circuit.encCircuit encOp 1) encNat
        (fun c => 2 ^ (A * (c.2.size + 1) / Nat.sqrt (Nat.log 2 (c.2.size + 2))) *
          ((Circuit.encCircuit encOp 1 c).length + 1) ^ e)
        (fun c => ((Circuit.encCircuit encOp 1 c).length + 1) ^ b) := by
  obtain ⟨count, A, e, b, hspec, hinO⟩ := exists_circuitAcceptCounter encOp I (m := 1) fun _ b => b
  exact ⟨count, A, e, b, fun c => by rw [hspec, c.2.satCount_eq_acceptCount I], hinO⟩

/-- **De Morgan `#Circuit-SAT` by tensor contraction.** One machine computes the number of
satisfying inputs of every De Morgan circuit with `s` gates in time
`2 ^ (A (s + 1) / √⌊log₂ (s + 2)⌋)` times a polynomial in the encoding length, and in polynomial
space. -/
theorem exists_booleanCircuitSatCounter :
    ∃ (count : (Σ n, Circuit Boolean.signature n 1) → ℕ) (A e b : ℕ),
      (∀ c, count c = c.2.satCount Boolean.interpretation) ∧
      ComputableInOWithOutput count (Boolean.encCircuit 1) encNat
        (fun c => 2 ^ (A * (c.2.size + 1) / Nat.sqrt (Nat.log 2 (c.2.size + 2))) *
          ((Boolean.encCircuit 1 c).length + 1) ^ e)
        (fun c => ((Boolean.encCircuit 1 c).length + 1) ^ b) :=
  exists_circuitSatCounter (σ := Boolean.signature) Boolean.encOp Boolean.interpretation

/-- **`#Circuit-SAT` for linear-size circuits.** For every finite Boolean signature `σ`, one
machine computes `c.2.satCount I` on every circuit `c`, in polynomial space, and for each size
constant `C` its time on circuits with at most `C n + C` gates, for `n` inputs, is
`2 ^ (A (n + 1) / √⌊log₂ (n + 2)⌋)` times a polynomial in the encoding length. The machine, its
time and space functions and the degree `e` of the polynomial are fixed before `C`; only `A`
depends on `C`. -/
theorem exists_linearSizeCircuitSatCounter {σ : Signature} [Finite σ.Op]
    (encOp : σ.Op ↪ List Bool) (I : Interpretation σ Bool) :
    ∃ (count T S : (Σ n, Circuit σ n 1) → ℕ) (e b : ℕ),
      (∀ c, count c = c.2.satCount I) ∧
      ComputableInOWithOutput count (Circuit.encCircuit encOp 1) encNat T S ∧
      (∀ c, S c = ((Circuit.encCircuit encOp 1 c).length + 1) ^ b) ∧
      ∀ C : ℕ, ∃ A : ℕ, ∀ c : Σ n, Circuit σ n 1, c.2.size ≤ C * c.1 + C →
        T c ≤ 2 ^ (A * (c.1 + 1) / Nat.sqrt (Nat.log 2 (c.1 + 2))) *
          ((Circuit.encCircuit encOp 1 c).length + 1) ^ e := by
  obtain ⟨count, A, e, b, hspec, hinO⟩ := exists_circuitSatCounter encOp I
  exact ⟨count, _, _, e, b, hspec, hinO, fun _ => rfl, fun C => ⟨A * (8 * C + 14), fun c hc =>
    Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_succ_div_sqrt_log_two_le hc))⟩⟩

/-- **De Morgan `#Circuit-SAT` for linear-size circuits.** One machine computes the number of
satisfying inputs of every De Morgan circuit, in polynomial space, and for each size constant `C`
its time on circuits with at most `C n + C` gates, for `n` inputs, is
`2 ^ (A (n + 1) / √⌊log₂ (n + 2)⌋)` times a polynomial in the encoding length. The machine, its
time and space functions and the degree `e` are fixed before `C`; only `A` depends on `C`. -/
theorem exists_linearSizeBooleanCircuitSatCounter :
    ∃ (count T S : (Σ n, Circuit Boolean.signature n 1) → ℕ) (e b : ℕ),
      (∀ c, count c = c.2.satCount Boolean.interpretation) ∧
      ComputableInOWithOutput count (Boolean.encCircuit 1) encNat T S ∧
      (∀ c, S c = ((Boolean.encCircuit 1 c).length + 1) ^ b) ∧
      ∀ C : ℕ, ∃ A : ℕ, ∀ c : Σ n, Circuit Boolean.signature n 1, c.2.size ≤ C * c.1 + C →
        T c ≤ 2 ^ (A * (c.1 + 1) / Nat.sqrt (Nat.log 2 (c.1 + 2))) *
          ((Boolean.encCircuit 1 c).length + 1) ^ e :=
  exists_linearSizeCircuitSatCounter (σ := Boolean.signature) Boolean.encOp Boolean.interpretation

end Cslib.Complexity.ContractionCounting
