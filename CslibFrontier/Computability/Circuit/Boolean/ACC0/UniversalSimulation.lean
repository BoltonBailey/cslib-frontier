/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Gadgets
public import CslibFrontier.Computability.Circuit.Boolean.Decoding
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Tactic.EncLen

/-!
# Universal circuit simulation from circuits for `CircuitEval`

Pointwise hardwiring step of the folklore universal simulation ([Williams2014], Section 5,
Lemma 5.1 and following remark, pp. 18–19 of the July 31, 2012 version): given one evaluator
circuit family for `circuitEvalLanguage` (which belongs to `P` by `circuitEvalLanguage_mem_P`) with
explicit depth and size functions `d, S : ℕ → ℕ` over a Boolean basis containing the unbounded
fan-in basis `AC⁰`, every single-output fan-in-two De Morgan circuit `C` on `n` inputs has an
equivalent circuit over that basis obtained by hardwiring the framed encoding `evalPrefix C` into
the evaluator at input length `N = (evalPrefix C).length + n`.

Concretely, `circuitEvalLanguage` encodes a De Morgan gate list and output wire number as a framed
prefix (`evalPrefix C`) followed by the raw input bit string `x`. Evaluating the gate list is in
`P` (`circuitEvalLanguage_mem_P`), and `evalPrefix C` satisfies the local framed-encoding bound
`(evalPrefix C).length ≤ 124 * (C.size + 1) * (Nat.log 2 (n + C.size + 1) + 1)`
(`length_evalPrefix_le`), where the input width `n` appears inside the logarithm because wire
indices address both input and gate wires. Hardwiring `evalPrefix C` via
`Unbounded.substituteCircuit` costs two constant gates and at most one layer of depth
(`exists_circuit_of_circuitEval_circuits`), yielding depth at most `d N + 1` and size at most
`S N + 2`. The `AC⁰[m]` family specialization (`exists_circuits_of_circuitEval_circuits`) applies
this step for a monotone size bound `S` and uniform depth `d` via the coarse polynomial prefix
bound `length_evalPrefix_le_of_le`. Deriving Williams's full Lemma 5.1 family bound
`S(n + O(T(n) log T(n)))^c` from nonuniform `S(n)^O(1)`-size circuits for every language in `P`
additionally requires instantiating that premise on `circuitEvalLanguage`, eliminating `n` from
the logarithm (e.g. under `n ≤ O(T(n))` or by pruning unused inputs), and using monotonicity plus
polynomial closure to absorb the additive `+ 2` gates into the exponent `c`. Following the remark
on p. 19 of [Williams2014], instantiating the family specialization when `P ⊆ ACC⁰` gives the
fixed-depth `P/poly` corollary: all of `P/poly` has polynomial-size `AC⁰[m]` circuits of a single
uniform depth `d` and modulus `m ≥ 2` (`exists_uniform_depth_ACC0_of_P_subset_ACC0`).

## Main definitions

* `Cslib.Circuits.Boolean.hardwirePrefix`: fix the first input wires of a circuit to the bits of
  a prefix, with eval, size, depth and wire-count lemmas (`eval_hardwirePrefix`,
  `size_hardwirePrefix`, `depth_hardwirePrefix_le`, `totalFanIn_hardwirePrefix`).
* `Cslib.Circuits.Boolean.evalPrefix`: the framed prefix encoding a single-output De Morgan
  circuit's gate list and output wire for `circuitEvalLanguage`.
* `Cslib.Circuits.Boolean.circuitEvalLanguage`: the polynomial-time De Morgan circuit evaluation
  language on framed circuit prefixes followed by raw input words.
* `Cslib.Circuits.Boolean.evalCircuitWord`: its polynomial-time evaluator
  (`computableInPolyTime_evalCircuitWord`, `eval_evalPrefix_iff`).

## Main results

* `Cslib.Circuits.Boolean.circuitEvalLanguage_mem_P`: `circuitEvalLanguage ∈ P encBits`.
* `Cslib.Circuits.Boolean.length_evalPrefix_le`: exact local framed-encoding bound
  `(evalPrefix C).length ≤ 124 * (C.size + 1) * (Nat.log 2 (n + C.size + 1) + 1)` (retaining `n`
  in the logarithm); `length_evalPrefix_le_of_le` gives a coarse polynomial bound for at most `M`
  inputs and `R` gates.
* `Cslib.Circuits.Boolean.exists_circuit_of_circuitEval_circuits`: pointwise hardwiring step of
  [Williams2014], Lemma 5.1 (p. 18); one evaluator family for `circuitEvalLanguage` with depth `d`
  and size `S` over any basis containing `AC⁰` simulates a single De Morgan circuit `C` on `n`
  inputs at exact input length `N = (evalPrefix C).length + n` with depth `≤ d N + 1`, size
  `≤ S N + 2`, and `N ≤ n + 124 * (C.size + 1) * (Nat.log 2 (n + C.size + 1) + 1)`.
* `Cslib.Circuits.Boolean.exists_circuits_of_circuitEval_circuits`: `AC⁰[m]` family specialization
  of the pointwise hardwiring step for a uniform depth `d` and monotone size bound `S`, using
  `length_evalPrefix_le_of_le` to bound `N` by `n + 124 * (p n + 1) * (n + p n + 2)`.
* `Cslib.Circuits.Boolean.exists_uniform_depth_ACC0_of_P_subset_ACC0`: fixed-depth `P/poly`
  corollary following the remark after Lemma 5.1 in [Williams2014], p. 19; if `P ⊆ ACC⁰`, then
  there exist fixed `d` and `m ≥ 2` such that every language in `P/poly` has polynomial-size
  depth-`d` `AC⁰[m]` circuits.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Section 5,
  Lemma 5.1 and following remark, pp. 18–19][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Cslib.Complexity

/-! ### The `CircuitEval` language in `P` -/

/-- The framed prefix encoding a single-output De Morgan circuit's gate list and output wire
number. Appending `List.ofFn x` yields a word of length `(evalPrefix C).length + n` whose
membership in `circuitEvalLanguage` equals `C.eval interpretation x 0`. -/
@[expose] def evalPrefix {n : ℕ} (C : Circuit signature n 1) : List Bool :=
  delimit (gatesOutputWord C)

/-- Total polynomial-time evaluator of a word `delimit (enc (gates, o)) ++ x`. -/
def evalCircuitWord (w : List Bool) : Bool :=
  let go := decGatesOutput.decode (undelimit w)
  evalOutput (dropDelimited w) go.1 go.2

/-- The De Morgan circuit-evaluation language on words `delimit (enc (gates, o)) ++ x`. -/
def circuitEvalLanguage : Language Bool :=
  {w | evalCircuitWord w = true}

/-- The evaluator `evalCircuitWord` is computable in polynomial time. -/
theorem computableInPolyTime_evalCircuitWord :
    ComputableInPolyTime evalCircuitWord encBits encBool := by
  have hdec := decGatesOutput.computableInPolyTime
  unfold evalCircuitWord
  fun_prop

/-- The evaluator `evalCircuitWord` decides the circuit evaluation language. -/
private theorem mem_circuitEvalLanguage_iff (w : List Bool) :
    w ∈ circuitEvalLanguage ↔ evalCircuitWord w = true :=
  Iff.rfl

/-- **`CircuitEval ∈ P`**: evaluating a framed De Morgan gate list and output wire on the trailing
input bits is computable in polynomial time. -/
theorem circuitEvalLanguage_mem_P : (circuitEvalLanguage : Set (List Bool)) ∈ P encBits :=
  ⟨evalCircuitWord, computableInPolyTime_evalCircuitWord, fun _ => Iff.rfl⟩

/-- On `evalPrefix C ++ List.ofFn x`, `circuitEvalLanguage` agrees with `C.eval`. -/
theorem mem_circuitEvalLanguage_evalPrefix {n : ℕ} (C : Circuit signature n 1)
    (x : BitString n) :
    evalPrefix C ++ List.ofFn x ∈ circuitEvalLanguage ↔ C.eval interpretation x 0 = true := by
  change evalCircuitWord (evalPrefix C ++ List.ofFn x) = true ↔ _
  rw [evalCircuitWord, evalPrefix, undelimit_delimit_append, dropDelimited_delimit_append,
    decode_gatesOutputWord, ← C.eval_eq_evalOutput x 0]

/-- A circuit code followed by an input word of the circuit's width is accepted by the evaluator
exactly when the circuit accepts that word. -/
theorem eval_evalPrefix_iff {L : Language Bool} {m : ℕ} (C : Circuit signature m 1)
    (hC : C.Computes interpretation (single (L.slice m))) {y : List Bool}
    (hy : y.length = m) : evalCircuitWord (evalPrefix C ++ y) = true ↔ y ∈ L := by
  rw [← mem_circuitEvalLanguage_iff]
  have h := mem_circuitEvalLanguage_evalPrefix C (Cslib.BitString.ofList m y)
  rw [Cslib.BitString.ofFn_ofList hy] at h
  rw [h, hC, single_apply, Language.slice_eq_true_iff, Cslib.BitString.ofFn_ofList hy]

/-! ### Local `O((T + 1) log(n + T + 2))` prefix length bound -/

/-- Local framed-encoding length bound for `evalPrefix C`:
`124 * (C.size + 1) * (Nat.log 2 (n + C.size + 1) + 1)`. Unlike the `O(T log T)` description
length in [Williams2014], Lemma 5.1 (p. 18), this bound retains the input width `n` inside the
logarithm because wire indices address both the `n` inputs and the `C.size` gates without assuming
`n ≤ O(C.size)` or pruning unused inputs. -/
theorem length_evalPrefix_le {n : ℕ} (C : Circuit signature n 1) :
    (evalPrefix C).length ≤ 124 * (C.size + 1) * (Nat.log 2 (n + C.size + 1) + 1) := by
  set L := Nat.log 2 (n + C.size + 1) + 1 with hLdef
  have hL1 : 1 ≤ L := Nat.le_add_left 1 _
  have hpair : (gatesOutputWord C).length ≤ 2 * (C.size * (23 + 8 * L)) + 1 + L :=
    length_gatesOutputWord_le C
  have hframe : (evalPrefix C).length ≤ 4 * (C.size * (23 + 8 * L)) + 3 + 2 * L := by
    enc_len [evalPrefix]
  have h23 : 23 + 8 * L ≤ 31 * L := by omega
  have hC1 : C.size * (23 + 8 * L) ≤ C.size * (31 * L) := Nat.mul_le_mul_left _ h23
  have h4 : 4 * (C.size * (23 + 8 * L)) ≤ 124 * C.size * L := by
    calc 4 * (C.size * (23 + 8 * L)) ≤ 4 * (C.size * (31 * L)) := Nat.mul_le_mul_left 4 hC1
      _ = 124 * C.size * L := by ring
  have h5 : 3 + 2 * L ≤ 124 * L := by omega
  calc (evalPrefix C).length ≤ 4 * (C.size * (23 + 8 * L)) + (3 + 2 * L) := by omega
    _ ≤ 124 * C.size * L + 124 * L := Nat.add_le_add h4 h5
    _ = 124 * (C.size + 1) * L := by ring

/-- A bound on the length of a circuit code at input length at most `M`, for a circuit of size at
most `R`. -/
theorem length_evalPrefix_le_of_le {m R M : ℕ} (hm : m ≤ M) (C : Circuit signature m 1)
    (hC : C.size ≤ R) : (evalPrefix C).length ≤ 124 * (R + 1) * (M + R + 2) := by
  refine (length_evalPrefix_le C).trans ?_
  have hlog := Nat.log_le_self 2 (m + C.size + 1)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

/-! ### Prefix hardwiring step of Williams Lemma 5.1 -/

/-- Hardwire the first `p.length` input wires of `U` to the fixed bits of `p`, leaving the last
`n` wires as live inputs: `U` composed with the projection circuit of the substitution
`prependInputs` (`Unbounded.substituteCircuit`), which uses two constant gates and adds at most one
layer of depth. -/
def hardwirePrefix {σ : Signature} (φ : Unbounded.signature.Hom σ) {n : ℕ}
    (p : List Bool) (U : Circuit σ (p.length + n) 1) : Circuit σ n 1 :=
  U.comp (Unbounded.substituteCircuit φ (prependInputs (n := n) fun i : Fin p.length => p[i]))

/-- The hardwired circuit evaluates `U` on the prefix `p` followed by its live inputs. -/
theorem eval_hardwirePrefix {σ : Signature} {φ : Unbounded.signature.Hom σ}
    {I : Interpretation σ Bool} [φ.Preserves Unbounded.interpretation I] {n : ℕ}
    (p : List Bool) (U : Circuit σ (p.length + n) 1) (x : BitString n) :
    (hardwirePrefix φ p U).eval I x =
      U.eval I (BitString.ofList (p.length + n) (p ++ List.ofFn x)) := by
  rw [hardwirePrefix, Circuit.eval_comp, Unbounded.eval_substituteCircuit,
    substitute_prependInputs]
  congr 1
  funext k
  simp only [BitString.ofList, Fin.append, Fin.addCases, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k.val < (p ++ List.ofFn x).length by simp), Option.getD_some]
  split_ifs with hk
  · simp [List.getElem_append_left hk]
  · simp [List.getElem_append_right (Nat.not_lt.1 hk), Fin.subNat]

/-- Hardwiring a prefix adds two constant gates. -/
theorem size_hardwirePrefix {σ : Signature} (φ : Unbounded.signature.Hom σ) {n : ℕ}
    (p : List Bool) (U : Circuit σ (p.length + n) 1) :
    (hardwirePrefix φ p U).size = U.size + 2 := by
  rw [hardwirePrefix, Circuit.size_comp, Unbounded.size_substituteCircuit]
  omega

/-- Hardwiring a prefix adds at most one layer of depth. -/
theorem depth_hardwirePrefix_le {σ : Signature} (φ : Unbounded.signature.Hom σ) {n : ℕ}
    (p : List Bool) (U : Circuit σ (p.length + n) 1) :
    (hardwirePrefix φ p U).depth ≤ U.depth + 1 := by
  have := Unbounded.depth_substituteCircuit_le (φ := φ)
    (prependInputs (n := n) fun i : Fin p.length => p[i])
  circuit_bound [hardwirePrefix]

/-- Hardwiring a prefix uses only nullary constant gates and adds zero incoming wires. -/
theorem totalFanIn_hardwirePrefix {σ : Signature} (φ : Unbounded.signature.Hom σ) {n : ℕ}
    (p : List Bool) (U : Circuit σ (p.length + n) 1) :
    (hardwirePrefix φ p U).totalFanIn = U.totalFanIn := by
  have hconst (b : Bool) : (Unbounded.constCircuit (n := n) φ b).totalFanIn = 0 := by
    cases b <;>
      rw [Unbounded.constCircuit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
        Circuit.cost_program_oneGate]
  rw [hardwirePrefix, Circuit.totalFanIn, Circuit.cost_program_comp,
    Unbounded.substituteCircuit, cost_program_projectionCircuit, Circuit.cost_program_append]
  change (Unbounded.constCircuit (n := n) φ false).totalFanIn +
    (Unbounded.constCircuit (n := n) φ true).totalFanIn + U.totalFanIn = U.totalFanIn
  rw [hconst false, hconst true, zero_add, zero_add]

/-- Hardwiring the prefix `evalPrefix C` into a circuit for `circuitEvalLanguage` gives a circuit
computing `C`. -/
private theorem hardwirePrefix_computes_eval {σ : Signature} {φ : Unbounded.signature.Hom σ}
    {I : Interpretation σ Bool} [φ.Preserves Unbounded.interpretation I] {n : ℕ}
    (C : Circuit signature n 1) (U : Circuit σ ((evalPrefix C).length + n) 1)
    (hUc : U.Computes I (single (circuitEvalLanguage.slice ((evalPrefix C).length + n)))) :
    (hardwirePrefix φ (evalPrefix C) U).Computes I (C.eval interpretation) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0, eval_hardwirePrefix,
    congrFun (hUc (BitString.ofList _ (evalPrefix C ++ List.ofFn x))) 0]
  simp [single, Language.slice, BitString.ofFn_ofList, mem_circuitEvalLanguage_evalPrefix]

/-- **Pointwise hardwiring step of universal circuit simulation** (the hardwiring step of
[Williams2014], Lemma 5.1, Section 5, p. 18 of the July 31, 2012 version): given one evaluator
circuit family for `circuitEvalLanguage` (which belongs to `P` by `circuitEvalLanguage_mem_P`) over
a basis `I` containing `AC⁰` with explicit depth bound `d N` and size bound `S N` at input length
`N`, hardwiring `evalPrefix C` via `Unbounded.substituteCircuit` turns a single De Morgan circuit
`C` on `n` inputs into an equivalent circuit `C'` over `I` of depth at most
`d ((evalPrefix C).length + n) + 1` and size at most `S ((evalPrefix C).length + n) + 2`, with the
local framed-encoding bound
`(evalPrefix C).length + n ≤ n + 124 * (C.size + 1) * (Nat.log 2 (n + C.size + 1) + 1)` (retaining
`n` inside the logarithm). Deriving the paper's full `S(n + O(T(n) log T(n)))^c` family bound from
nonuniform `S(n)^O(1)`-size circuits for every language in `P` additionally requires instantiating
that premise on `circuitEvalLanguage`, eliminating `n` from the logarithm (e.g. under
`n ≤ O(T(n))` or by pruning unused inputs), and using monotonicity plus polynomial closure to
absorb the additive `+ 2` gates into the exponent `c`. -/
theorem exists_circuit_of_circuitEval_circuits {σ : Signature} (φ : Unbounded.signature.Hom σ)
    {I : Interpretation σ Bool} [φ.Preserves Unbounded.interpretation I]
    {d S : ℕ → ℕ}
    (hU : ∀ N, ∃ U : Circuit σ N 1,
      U.Computes I (single (circuitEvalLanguage.slice N)) ∧ U.depth ≤ d N ∧ U.size ≤ S N)
    {n : ℕ} (C : Circuit signature n 1) :
    ∃ C' : Circuit σ n 1,
      C'.Computes I (C.eval interpretation) ∧
      C'.depth ≤ d ((evalPrefix C).length + n) + 1 ∧
      C'.size ≤ S ((evalPrefix C).length + n) + 2 ∧
      (evalPrefix C).length + n ≤ n + 124 * (C.size + 1) * (Nat.log 2 (n + C.size + 1) + 1) := by
  obtain ⟨U, hUc, hUd, hUs⟩ := hU ((evalPrefix C).length + n)
  refine ⟨hardwirePrefix φ (evalPrefix C) U, hardwirePrefix_computes_eval C U hUc,
    (depth_hardwirePrefix_le φ _ U).trans (Nat.add_le_add_right hUd 1),
    (size_hardwirePrefix φ _ U).trans_le (Nat.add_le_add_right hUs 2), ?_⟩
  have := length_evalPrefix_le C
  omega

/-- **`AC⁰[m]` family specialization of the pointwise hardwiring step** (for the hardwiring step of
[Williams2014], Lemma 5.1, p. 18, at uniform depth `d`). Given one `AC⁰[m]` evaluator family for
`circuitEvalLanguage` of depth at most `d` and monotone size bound `S`, every language with
De Morgan circuits of size at most `p n` has `AC⁰[m]` circuits of depth at most `d + 1` and size at
most `S (n + 124 * (p n + 1) * (n + p n + 2)) + 2`, using `length_evalPrefix_le_of_le` in place of
the exact prefix length. Compared to the full `S(n + O(T(n) log T(n)))^c` family bound of
[Williams2014], Lemma 5.1, this specialization takes an explicit monotone size function `S` for
`circuitEvalLanguage` directly, uses the coarse polynomial prefix bound with `n`, and leaves the
additive `+ 2` gates explicit. -/
theorem exists_circuits_of_circuitEval_circuits {d m : ℕ} {S p : ℕ → ℕ} (hS : Monotone S)
    (hU : ∀ N, ∃ U : Circuit Unbounded.extSignature N 1,
      U.Computes (Unbounded.extInterpretation (modGate m)) (single (circuitEvalLanguage.slice N)) ∧
      U.depth ≤ d ∧ U.size ≤ S N)
    {L : Language Bool}
    (hL : ∀ n, ∃ C : Circuit signature n 1,
      C.size ≤ p n ∧ C.Computes interpretation (single (L.slice n)))
    (n : ℕ) :
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) ∧
      C.depth ≤ d + 1 ∧ C.size ≤ S (n + 124 * (p n + 1) * (n + p n + 2)) + 2 := by
  obtain ⟨D, hDs, hDc⟩ := hL n
  obtain ⟨C', hC'c, hC'd, hC's, -⟩ :=
    exists_circuit_of_circuitEval_circuits (d := fun _ => d) Unbounded.toExt hU D
  refine ⟨C', fun x => (hC'c x).trans (hDc x), hC'd, hC's.trans (Nat.add_le_add_right (hS ?_) 2)⟩
  exact (Nat.add_le_add_right (length_evalPrefix_le_of_le le_rfl D hDs) n).trans_eq
    (Nat.add_comm _ _)

/-- **Fixed-depth `ACC⁰` collapse of `P/poly` when `P ⊆ ACC⁰`** (following the remark after
Lemma 5.1 in [Williams2014], Section 5, p. 19 of the July 31, 2012 version): if `P ⊆ ACC⁰`, then
instantiating the hypothesis on `circuitEvalLanguage` fixes a single depth `d` and modulus `m ≥ 2`
such that every language in `P/poly` is decided by polynomial-size, depth-`≤ d` `AC⁰[m]` circuits.
In particular `P/poly ⊆ AC⁰[m] ⊆ ACC⁰`. -/
theorem exists_uniform_depth_ACC0_of_P_subset_ACC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ ACC0) :
    ∃ (d m : ℕ), 2 ≤ m ∧ ∀ L ∈ PPoly, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
      ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) ∧
        C.depth ≤ d ∧ C.size ≤ s n := by
  obtain ⟨m, hm, hEval⟩ := mem_ACC0_iff.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  obtain ⟨d, sE, hsE, hU⟩ := ConstDepth.mem_iff.1 hEval
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE
  refine ⟨d + 1, m, hm, fun L hL => ?_⟩
  obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
  refine ⟨fun n => cE * (n + 124 * (p n + 1) * (n + p n + 2) + 1) ^ kE + 2, by fun_prop,
    exists_circuits_of_circuitEval_circuits (S := fun N => cE * (N + 1) ^ kE)
      (fun a b h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _))
      (fun N => ?_) (fun n => ⟨Cfam n, hCfam n⟩)⟩
  obtain ⟨U, hUc, hUd, hUs⟩ := hU N
  exact ⟨U, hUc, hUd, hUs.trans (hsE_le N)⟩

end Cslib.Circuits.Boolean
