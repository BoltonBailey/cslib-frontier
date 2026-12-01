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
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Universal circuit simulation from circuits for `P`

Folklore universal simulation ([Williams2014], Lemma 5.1, Section 5, p. 18 of the July 31, 2012
version): if every language in `P` admits small circuits over a Boolean basis containing the
unbounded fan-in basis `AC⁰`, then every unrestricted fan-in-two De Morgan circuit `C` of size `T`
on `n` inputs has an equivalent circuit over that basis obtained by hardwiring the encoding of `C`
into the circuit for `CircuitEval` at input length `n + O((T + 1) log(n + T + 2))`.

Concretely, `circuitEvalLanguage` encodes a De Morgan gate list and output wire number as a framed
prefix (`evalPrefix C`) followed by the raw input bit string `x`. Evaluating the gate list is in
`P` (`circuitEvalLanguage_mem_P`), and `evalPrefix C` has length
`O((C.size + 1) * (log₂(n + C.size + 1) + 1))` (`length_evalPrefix_le`). Hardwiring `evalPrefix C`
via `Unbounded.substituteCircuit` costs two constant gates and at most one layer of depth
(`exists_circuit_of_P_circuits`), yielding in particular that `P ⊆ ACC⁰` implies all of `P/poly`
has polynomial-size `AC⁰[m]` circuits of a single uniform depth `d` and modulus `m ≥ 2`
(`exists_uniform_depth_ACC0_of_P_subset_ACC0`).

## Main definitions

* `Cslib.Circuits.Boolean.hardwirePrefix`: fix the first input wires of a circuit to the bits of
  a prefix, with eval, size and depth lemmas (`eval_hardwirePrefix`, `size_hardwirePrefix`,
  `depth_hardwirePrefix_le`).
* `Cslib.Circuits.Boolean.evalPrefix`: the framed prefix encoding a single-output De Morgan
  circuit's gate list and output wire for `circuitEvalLanguage`.
* `Cslib.Circuits.Boolean.circuitEvalLanguage`: the polynomial-time De Morgan circuit evaluation
  language on framed circuit prefixes followed by raw input words.

## Main results

* `Cslib.Circuits.Boolean.circuitEvalLanguage_mem_P`: `circuitEvalLanguage ∈ P encBits`.
* `Cslib.Circuits.Boolean.length_evalPrefix_le`: `(evalPrefix C).length` is
  `O((C.size + 1) * (log₂(n + C.size + 1) + 1))`; `length_evalPrefix_le_of_le` bounds it for at
  most `M` inputs and `R` gates.
* `Cslib.Circuits.Boolean.exists_circuit_of_P_circuits`: [Williams2014], Lemma 5.1 — circuits for
  `P` over any basis containing `AC⁰` simulate arbitrary De Morgan circuits with input length
  `n + O((C.size + 1) * log₂(n + C.size + 2))`, additive depth `+ 1`, and additive size `+ 2`.
* `Cslib.Circuits.Boolean.exists_uniform_depth_ACC0_of_P_subset_ACC0`: [Williams2014], remark
  after Lemma 5.1, p. 19 — if `P ⊆ ACC⁰`, then there exist fixed `d` and `m ≥ 2` such that every
  language in `P/poly` has polynomial-size depth-`d` `AC⁰[m]` circuits.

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
  frame (gatesOutputWord C)

/-- Total polynomial-time evaluator of a word `frame (enc (gates, o)) ++ x`. -/
private def evalCircuitWord (w : List Bool) : Bool :=
  let go := decGatesOutput.decode (undelimit w)
  evalOutput (dropDelimited w) go.1 go.2

/-- The De Morgan circuit-evaluation language on words `frame (enc (gates, o)) ++ x`. -/
def circuitEvalLanguage : Language Bool :=
  {w | evalCircuitWord w = true}

/-- **`CircuitEval ∈ P`**: evaluating a framed De Morgan gate list and output wire on the trailing
input bits is computable in polynomial time. -/
theorem circuitEvalLanguage_mem_P : (circuitEvalLanguage : Set (List Bool)) ∈ P encBits := by
  refine ⟨evalCircuitWord, ?_, fun _ => Iff.rfl⟩
  have hdec := decGatesOutput.computableInPolyTime
  unfold evalCircuitWord
  fun_prop

/-- On `evalPrefix C ++ List.ofFn x`, `circuitEvalLanguage` agrees with `C.eval`. -/
theorem mem_circuitEvalLanguage_evalPrefix {n : ℕ} (C : Circuit signature n 1)
    (x : BitString n) :
    evalPrefix C ++ List.ofFn x ∈ circuitEvalLanguage ↔ C.eval interpretation x 0 = true := by
  change evalCircuitWord (evalPrefix C ++ List.ofFn x) = true ↔ _
  rw [evalCircuitWord, evalPrefix, undelimit_delimit_append, dropDelimited_delimit_append,
    decode_gatesOutputWord, ← C.eval_eq_evalOutput x 0]

/-! ### Tight `O((T + 1) log(n + T + 2))` prefix length bound -/

/-- The framed circuit prefix `evalPrefix C` has length `O((C.size + 1) * log₂(n + C.size + 2))`,
matching the `O(T log T)` description length in [Williams2014], Lemma 5.1. -/
theorem length_evalPrefix_le {n : ℕ} (C : Circuit signature n 1) :
    (evalPrefix C).length ≤ 124 * (C.size + 1) * (Nat.log 2 (n + C.size + 1) + 1) := by
  set L := Nat.log 2 (n + C.size + 1) + 1 with hLdef
  have hL1 : 1 ≤ L := Nat.le_add_left 1 _
  have hpair : (gatesOutputWord C).length ≤ 2 * (C.size * (23 + 8 * L)) + 1 + L :=
    length_gatesOutputWord_le C
  have hframe : (evalPrefix C).length ≤ 4 * (C.size * (23 + 8 * L)) + 3 + 2 * L := by
    rw [evalPrefix, length_frame]
    omega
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

/-! ### Prefix hardwiring and Williams Lemma 5.1 -/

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
  have h := Circuit.depth_comp_le U
    (Unbounded.substituteCircuit φ (prependInputs (n := n) fun i : Fin p.length => p[i]))
  have h' := Unbounded.depth_substituteCircuit_le (φ := φ)
    (prependInputs (n := n) fun i : Fin p.length => p[i])
  rw [hardwirePrefix]
  omega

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

/-- **Universal circuit simulation from circuits for `P`** ([Williams2014], Lemma 5.1, Section 5,
p. 18 of the July 31, 2012 version): if `circuitEvalLanguage` (in particular every language in `P`)
has circuits over a basis `I` containing the unbounded fan-in basis `AC⁰` of depth at most `d N`
and size at most `S N` at input length `N`, then every single-output De Morgan circuit `C` on `n`
inputs has an equivalent circuit `C'` over `I` of depth at most `d N + 1` and size at most
`S N + 2`, where `N = (evalPrefix C).length + n` satisfies
`N ≤ n + 124 * (C.size + 1) * (log₂(n + C.size + 1) + 1)`.
The two additive constant gates and `+ 1` depth come from hardwiring `evalPrefix C` via
`Unbounded.substituteCircuit`. -/
theorem exists_circuit_of_P_circuits {σ : Signature} (φ : Unbounded.signature.Hom σ)
    {I : Interpretation σ Bool} [φ.Preserves Unbounded.interpretation I]
    {d S : ℕ → ℕ}
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits →
      ∀ N, ∃ U : Circuit σ N 1,
        U.Computes I (single (L.slice N)) ∧ U.depth ≤ d N ∧ U.size ≤ S N)
    {n : ℕ} (C : Circuit signature n 1) :
    ∃ (N : ℕ) (C' : Circuit σ n 1),
      N ≤ n + 124 * (C.size + 1) * (Nat.log 2 (n + C.size + 1) + 1) ∧
      C'.Computes I (C.eval interpretation) ∧
      C'.depth ≤ d N + 1 ∧
      C'.size ≤ S N + 2 := by
  obtain ⟨U, hUc, hUd, hUs⟩ := hP circuitEvalLanguage circuitEvalLanguage_mem_P
    ((evalPrefix C).length + n)
  refine ⟨_, hardwirePrefix φ (evalPrefix C) U, ?_, hardwirePrefix_computes_eval C U hUc,
    (depth_hardwirePrefix_le φ _ U).trans (Nat.add_le_add_right hUd 1),
    (size_hardwirePrefix φ _ U).trans_le (Nat.add_le_add_right hUs 2)⟩
  have := length_evalPrefix_le C
  omega

/-- **Uniform-depth `ACC⁰` collapse of `P/poly` when `P ⊆ ACC⁰`** ([Williams2014], remark after
Lemma 5.1, Section 5, p. 19 of the July 31, 2012 version): if `P ⊆ ACC⁰`, then there exist a single
fixed depth `d` and modulus `m ≥ 2` (from the `ACC⁰` circuits for `circuitEvalLanguage`) such that
every language in `P/poly` is decided by polynomial-size, depth-`≤ d` `AC⁰[m]` circuits. In
particular `P/poly ⊆ AC⁰[m] ⊆ ACC⁰`. -/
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
  let Nbound : ℕ → ℕ := fun n => n + 124 * (p n + 1) * (n + p n + 2)
  refine ⟨fun n => cE * (Nbound n + 1) ^ kE + 2, by dsimp [Nbound]; fun_prop, fun n => ?_⟩
  obtain ⟨hCs, hCc⟩ := hCfam n
  obtain ⟨U, hUc, hUd, hUs⟩ := hU ((evalPrefix (Cfam n)).length + n)
  refine ⟨hardwirePrefix Unbounded.toExt (evalPrefix (Cfam n)) U,
    fun x => (hardwirePrefix_computes_eval (Cfam n) U hUc x).trans (hCc x),
    (depth_hardwirePrefix_le _ _ U).trans (Nat.add_le_add_right hUd 1), ?_⟩
  have hNle : (evalPrefix (Cfam n)).length + n ≤ Nbound n := by
    have := length_evalPrefix_le (Cfam n)
    have hlog : Nat.log 2 (n + (Cfam n).size + 1) + 1 ≤ n + p n + 2 :=
      Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 124 (Nat.add_le_add_right hCs 1)) hlog
    dsimp only [Nbound]
    omega
  rw [size_hardwirePrefix]
  exact Nat.add_le_add_right ((hUs.trans (hsE_le _)).trans
    (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hNle 1) kE))) 2

end Cslib.Circuits.Boolean
