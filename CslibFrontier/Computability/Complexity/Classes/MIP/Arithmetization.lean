/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Assembly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Arithmetization of `NEXP` via succinct tableau decoding

The tableau argument in [Babai, Fortnow and Lund, §4.2, Proposition 4.2][BabaiFortnowLund1991]
reduces a nondeterministic exponential-time computation to a formula tested with three assignment
oracle calls. Here a circuit returns the three signed variable addresses of an indexed tableau
clause. For the circuit indexing local clauses, see the proof sketch of Theorem 6.1 in
[Williams, p. 20][Williams2010]. The construction provides the following parts of the
two-prover simulation:

1. **Unconditional `NEXP` to succinct tableau CNF reduction** (`exists_succinctCNF_of_mem_NEXP`):
   every language `A ∈ NEXP enc` reduces to satisfiability of the uniform bit-field tableau CNF
   `Cslib.Circuits.Boolean.Tableau.succinctCNF tm (delimit (enc a)) (n a) (T a)` for a fixed
   deterministic multi-tape machine `tm` and binary polynomial-time functions `n, T : α → ℕ` whose
   bit widths `colBits (T a)` and `timeBits (T a)` are polynomially bounded in `(enc a).length`.
2. **Uniform polynomial-time decoder construction** (`computableInPolyTime_decoderCode`,
   `exists_succinctDecoder_of_mem_NEXP`): `Tableau.Decoder.decoderCode tm` is computable in
   polynomial time from `(x, n, T)` under `(encBits, encNat, encNat)`—in time polynomial in
   `x.length + log n + log T` even when `n` and `T` are exponential.
3. **Algebraic gate-and-clause arithmetization and sumcheck reduction**:
   given a De Morgan decoder `c : Circuit signature Q (3 * (L + 1))` and an assignment
   polynomial `A : MvPolynomial (Fin L) F`, the polynomial `tableauConstraintPoly c A r` on
   `Q + c.size` variables checks gate consistency (`gateTracePoly R c`), 3-literal clause
   violation (`clauseUnsatPoly c A`), and a random multilinear equality weight (`eqPoly r`). It
   has individual degree at most `1 + 3 * c.size + 3 * (L + 1)`, vanishes identically on the cube
   iff `A` induces a satisfying assignment of `SuccinctVerifier.toCNF c` (or `succinctCNF`), and
   on unsatisfiable formulas induces a nonzero multilinear polynomial detected by Schwartz–Zippel
   and `Cslib.Interactive.Sumcheck.proof`.

The proof-oracle verifier in `Cslib.Complexity.NEXP_subset_PCPPoly` applies this arithmetization
to the uniformly constructed succinct decoder for every `NEXP` language.

## Main definitions

* `Cslib.Complexity.MIP.opEvalField`, `Cslib.Complexity.MIP.eqBit`: field-valued De Morgan gate
  semantics and multilinear bit-equality indicator.
* `Cslib.Complexity.MIP.gateTracePoly`, `Cslib.Complexity.MIP.clauseUnsatPoly`,
  `Cslib.Complexity.MIP.tableauConstraintPoly`: algebraic
  arithmetization polynomials for a succinct 3CNF decoder.
* `Cslib.Complexity.MIP.evalGateTraceMod`, `Cslib.Complexity.MIP.evalConstraintMod`: uniform
  natural-number mod-`p` evaluators computable in polynomial time over growing fields `ZMod p`.

## Main results

* `Cslib.Complexity.MIP.exists_succinctCNF_of_mem_NEXP`: unconditional `NEXP` to `succinctCNF`
  reduction.
* `Cslib.Complexity.MIP.computableInPolyTime_decoderCode`: `Tableau.Decoder.decoderCode tm` is
  polynomial-time under binary `(n, T)`.
* `Cslib.Complexity.MIP.exists_succinctDecoder_of_mem_NEXP`: `NEXP` reduction bundled with its
  polynomial-time succinct decoder circuit.
* `Cslib.Complexity.MIP.eval_toCNF_ofBits_of_eval_succinctCNF`,
  `Cslib.Complexity.MIP.satisfiable_toCNF_iff_succinctCNF`: the formula of a decoder circuit is
  satisfied by a satisfying assignment of the succinct tableau formula read on the bits of the
  labels, and is satisfiable exactly when the succinct formula is.
* `Cslib.Complexity.MIP.tableauConstraintPoly_degreeOf_le`: individual degree bound.
* `Cslib.Complexity.MIP.satisfiable_toCNF_iff_forall_eval_base_eq_zero`,
  `Cslib.Complexity.MIP.satisfiable_succinctCNF_iff_forall_eval_base_eq_zero`: exact Boolean
  soundness and completeness of the arithmetized constraint polynomial.
* `Cslib.Complexity.MIP.sumcheck_proof_complete_of_satisfiable`,
  `Cslib.Complexity.MIP.sumcheck_sound_of_not_satisfiable`: completeness and Schwartz–Zippel +
  Sumcheck soundness.
* `Cslib.Complexity.MIP.computableInPolyTime_evalConstraintMod`: uniform polynomial-time
  verification of the final Sumcheck evaluation over `ZMod p`.

## References

* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*][BabaiFortnowLund1991]
* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010]
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open Cslib.Logic.PL Cslib.Interactive MvPolynomial Turing Turing.MultiTapeTM
open ComputableInPolyTime
open scoped BigOperators ENNReal

/-! ### Reduction from `NEXP` to succinct tableau CNF -/

/-- **Unconditional `NEXP` to succinct tableau CNF reduction**: every `A ∈ NEXP enc` is decided
by satisfiability of `Tableau.succinctCNF tm (delimit (enc a)) (n a) (T a)` for one deterministic
multi-tape machine `tm` and binary polynomial-time bounds `n, T : α → ℕ` whose bit-widths are
polynomially bounded in `(enc a).length`. This is the tableau step from the proof of
[Babai, Fortnow and Lund, §4.2, Proposition 4.2][BabaiFortnowLund1991]. -/
theorem exists_succinctCNF_of_mem_NEXP {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ NEXP enc) :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
      (tm : MultiTapeTM k Bool State) (n T : α → ℕ),
      ComputableInPolyTime n enc encNat ∧
      ComputableInPolyTime T enc encNat ∧
      PolyBounded (fun a => (enc a).length) (fun a => colBits (T a) + timeBits (T a)) ∧
      ∀ a : α, (delimit (enc a)).length ≤ n a ∧ n a < 2 * T a ∧
        (a ∈ A ↔ (Tableau.succinctCNF tm (delimit (enc a)) (n a) (T a)).Satisfiable) := by
  obtain ⟨d, c₁, c₂, m, State₀, hfin₀, ntm, hdec⟩ := mem_NEXP_iff.mp hA
  obtain ⟨C, hbigO, -⟩ := MultiTapePTM.computableInO_decide_runClosedCoins (enc := enc)
    ntm.choiceTable
  obtain ⟨k, State, hfin, tm, htm⟩ := hbigO
  let hF : Fintype State := Fintype.ofFinite State
  let hD : DecidableEq State := Classical.decEq State
  let M : ℕ := Nat.card (Turing.Action m Bool State₀)
  let n : α → ℕ := fun a => 2 * (enc a).length + 1 + M * (c₁ * 2 ^ (enc a).length ^ d + c₂)
  let T : α → ℕ := fun a => C * (n a + 1) + n a + 1
  have hn_len (a : α) : (delimit (enc a)).length ≤ n a := by enc_len [n]
  have hn_T (a : α) : n a < 2 * T a := by
    simp only [T]
    omega
  have hn_pt : ComputableInPolyTime n enc encNat := by polytime [n]
  have hT_pt : ComputableInPolyTime T enc encNat := by polytime [T]
  have h2T_pt : ComputableInPolyTime (fun a => 2 * T a) enc encNat := by polytime
  have hbits_poly : PolyBounded (fun a => (enc a).length)
      (fun a => colBits (T a) + timeBits (T a)) := by
    have h1 := h2T_pt.polyBounded_length
    have h2 := hT_pt.polyBounded_length
    have heq : (fun a => colBits (T a) + timeBits (T a)) =
        fun a => (encNat (2 * T a)).length + (encNat (T a)).length := by
      funext a
      simp only [colBits, timeBits, ← length_encNat_eq_size]
    rw [heq]
    exact h1.add h2
  refine ⟨k, State, hF, hD, tm, n, T, hn_pt, hT_pt, hbits_poly, fun a =>
    ⟨hn_len a, hn_T a, ?_⟩⟩
  rw [@Tableau.satisfiable_succinctCNF_iff k State hF hD tm (n a) (T a) (hn_T a)
    (delimit (enc a)) (hn_len a), hdec.mem_iff_exists_checkChoices le_rfl]
  constructor
  · rintro ⟨w, hw, hcheck⟩
    have hw_len : w.length = M * (c₁ * 2 ^ (enc a).length ^ d + c₂) := hw
    refine ⟨delimit (enc a) ++ w, ?_, List.prefix_append _ _, ?_⟩
    · simp only [n, List.length_append, length_delimit, hw_len]
    · have hrun := (htm (a, w)).runFrom_of_le (J := T a) (by
        enc_len [T, n, hw_len])
      simp only [encProd_apply, encBits_apply] at hrun
      rw [hrun.2,
        show decide (ntm.choiceTable.runClosedCoins w (enc a) = [true]) = true from hcheck]
      rfl
  · rintro ⟨y, hy, ⟨w, hw⟩, hout⟩
    have hw_len : w.length = M * (c₁ * 2 ^ (enc a).length ^ d + c₂) := by
      have hlen := congrArg List.length hw
      enc_len [n, hy] at hlen
    refine ⟨w, hw_len, ?_⟩
    have hrun := (htm (a, w)).runFrom_of_le (J := T a) (by
      enc_len [T, n, hw_len])
    have heq : encProd enc encBits (a, w) = y := by
      simpa [encProd_apply, encBits_apply] using hw
    rw [← heq, hrun.2] at hout
    simp only [encBool, OutView.ofList] at hout
    exact OutView.one.inj hout

/-! ### Uniform polynomial-time construction of the succinct decoder -/

section DecoderPolyTime

private abbrev DecoderArg : Type := List Bool × ℕ × ℕ

private abbrev encDecoderArg : DecoderArg ↪ List Bool :=
  encProd encBits (encProd encNat encNat)

@[local fun_prop]
private theorem computableInPolyTime_colBits {α : Type} {enc : α ↪ List Bool}
    {T : α → ℕ} (hT : ComputableInPolyTime T enc encNat) :
    ComputableInPolyTime (fun a => colBits (T a)) enc encUnary :=
  binary_size.comp (binary_mul' (const 2) hT)

@[local fun_prop]
private theorem computableInPolyTime_timeBits {α : Type} {enc : α ↪ List Bool}
    {T : α → ℕ} (hT : ComputableInPolyTime T enc encNat) :
    ComputableInPolyTime (fun a => timeBits (T a)) enc encUnary :=
  binary_size.comp hT

private theorem computableInPolyTime_chainFields (s j : ℕ) :
    let fn := fun a : DecoderArg =>
      Decoder.chain s (colBits a.2.2) (timeBits a.2.2) a.1.length a.2.1 a.2.2 j
    ComputableInPolyTime (fun a => (fn a).K) encDecoderArg encNat ∧
    ComputableInPolyTime (fun a => (fn a).gt) encDecoderArg encBool ∧
    ComputableInPolyTime (fun a => (fn a).init) encDecoderArg encBool ∧
    ComputableInPolyTime (fun a => (fn a).off) encDecoderArg encNat ∧
    ComputableInPolyTime (fun a => (fn a).width) encDecoderArg encNat := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    exact ⟨by polytime [Decoder.chain], by polytime [Decoder.chain],
      by polytime [Decoder.chain], by polytime [Decoder.chain], by polytime [Decoder.chain]⟩

@[local fun_prop]
private theorem computableInPolyTime_fieldGates (s : ℕ) :
    ComputableInPolyTime
      (fun a : DecoderArg =>
        Decoder.fieldGates s (colBits a.2.2) (timeBits a.2.2) a.1 a.2.1 a.2.2)
      encDecoderArg (encList encGate) := by
  have hm : ComputableInPolyTime (fun a : DecoderArg => Nat.size a.1.length)
      encDecoderArg encUnary :=
    binary_size.comp (by polytime)
  let P (a : DecoderArg) := s + colBits a.2.2 + timeBits a.2.2
  let N (a : DecoderArg) := 4 + P a
  let base (a : DecoderArg) := Decoder.treeBase (N a) (P a)
  let depth (a : DecoderArg) := Nat.size a.1.length
  have hchains : ComputableInPolyTime (fun a : DecoderArg =>
      (List.range 14).flatMap fun j =>
        (List.range (P a)).map
          (Decoder.chainGate (N a) (P a) j
            (Decoder.chain s (colBits a.2.2) (timeBits a.2.2) a.1.length a.2.1 a.2.2 j)))
      encDecoderArg (encList encGate) := by
    refine flatMapConst (List.range 14) fun j _ => ?_
    obtain ⟨hK, hgt, hinit, hoff, hwidth⟩ := computableInPolyTime_chainFields s j
    have _ : ComputableInPolyTime Decoder.andOr encBool encOp := of_finite _
    have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
        (Decoder.chain s (colBits p.1.2.2) (timeBits p.1.2.2)
          p.1.1.length p.1.2.1 p.1.2.2 j).K.testBit p.2)
        (encProd encDecoderArg encUnary) encBool :=
      binary_testBit (hK.comp (fst _ _)) (snd _ _)
    have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
        decide (p.2 < (Decoder.chain s (colBits p.1.2.2) (timeBits p.1.2.2)
          p.1.1.length p.1.2.1 p.1.2.2 j).width))
        (encProd encDecoderArg encUnary) encBool :=
      binary_lt' (by polytime) (hwidth.comp (fst _ _))
    polytime [Decoder.chainGate, Decoder.chainBase, N, P]
  have htree : ComputableInPolyTime (fun a : DecoderArg =>
      Decoder.treeGates (N a) (base a) (depth a))
      encDecoderArg (encList encGate) := by
    let treeBounded (a : DecoderArg) : List (Op × List ℕ) :=
      (List.range (depth a + 1)).flatMap fun ℓ =>
        (List.range (min (2 * a.1.length + 1) (2 ^ ℓ))).map
          (Decoder.treeGate (N a) (base a) ℓ)
    have hteq' (a : DecoderArg) :
        Decoder.treeGates (N a) (base a) (depth a) = treeBounded a := by
      unfold Decoder.treeGates treeBounded
      refine List.flatMap_congr fun ℓ hℓ => ?_
      rw [List.mem_range] at hℓ
      have hle := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hℓ)).trans
        (Nat.two_pow_size_le a.1.length)
      rw [min_eq_right hle]
    rw [funext hteq']
    have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
        min (2 * p.1.1.length + 1) (2 ^ p.2))
        (encProd encDecoderArg encUnary) encUnary :=
      binary_min_unary' (by polytime) (by polytime)
    have _ : ComputableInPolyTime (fun q : (DecoderArg × ℕ) × ℕ => q.2.testBit (q.1.2 - 1))
        (encProd (encProd encDecoderArg encUnary) encUnary) encBool :=
      binary_testBit (by polytime) (by polytime)
    polytime [treeBounded, Decoder.treeGate, base, Decoder.treeBase, Decoder.chainBase, N, P, depth]
  have hor : ComputableInPolyTime (fun a : DecoderArg =>
      (List.range a.1.length).map (Decoder.orGate (N a) (base a) (depth a)
        (Decoder.orBase (N a) (P a) (depth a)) a.1))
      encDecoderArg (encList encGate) := by
    polytime [Decoder.orGate, Decoder.orBase, base, Decoder.treeBase, Decoder.chainBase,
      N, P, depth]
  dsimp only [N, P, base, depth] at hchains htree hor
  polytime [Decoder.fieldGates]

@[local fun_prop]
private theorem computableInPolyTime_aWidth (s : ℕ) :
    ComputableInPolyTime
      (fun a : DecoderArg => Decoder.aWidth s (colBits a.2.2) (timeBits a.2.2) a.1 a.2.1 a.2.2)
      encDecoderArg encUnary := by
  polytime [Decoder.aWidth]

private theorem computableInPolyTime_wireNat (s : ℕ) (j : Fin 28) :
    ComputableInPolyTime
      (fun p : DecoderArg × ℕ =>
        Decoder.wireNat s (colBits p.1.2.2) (timeBits p.1.2.2) p.1.1 p.1.2.1 p.1.2.2 p.2 j)
      (encProd encDecoderArg encUnary) encNat := by
  let encP := encProd encDecoderArg encUnary
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ => Nat.size p.1.1.length) encP encUnary :=
    binary_size.comp (by polytime)
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      (2 * p.1.2.2).testBit
        (p.2 % (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) - 2 - s)) encP encBool :=
    binary_testBit (by polytime) (by polytime)
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      p.1.2.2.testBit
        (p.2 % (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) - 2 - s - colBits p.1.2.2))
      encP encBool :=
    binary_testBit (by polytime) (by polytime)
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      decide (p.2 % (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) - 2 < colBits p.1.2.2))
      encP encBool := by polytime
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      decide (p.2 % (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) - 2 - s < colBits p.1.2.2))
      encP encBool := by polytime
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      decide (p.2 % (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) - 2 - s - colBits p.1.2.2 <
        timeBits p.1.2.2)) encP encBool := by polytime
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      Decoder.lookW s (colBits p.1.2.2) (timeBits p.1.2.2) p.1.1) encP encNat := by
    polytime [Decoder.lookW, Decoder.orBase, Decoder.treeBase, Decoder.chainBase]
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      Decoder.uWire s (colBits p.1.2.2) (timeBits p.1.2.2) p.1.2.2
        (p.2 % (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) - 2) ((j.val - 1) / 3))
      encP encNat := by
    polytime [Decoder.uWire, Decoder.bitW, Decoder.constW]
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      Decoder.vWire s (colBits p.1.2.2) (timeBits p.1.2.2)
        (p.2 % (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) - 2) ((j.val - 1) / 3))
      encP encNat := by
    polytime [Decoder.vWire, Decoder.chainW, Decoder.chainBase]
  have _ : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      Decoder.aWidth s (colBits p.1.2.2) (timeBits p.1.2.2) p.1.1 p.1.2.1 p.1.2.2)
      encP encUnary := (computableInPolyTime_aWidth s).comp (fst _ _)
  have hmid (c : ℕ) : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      Decoder.aWidth s (colBits p.1.2.2) (timeBits p.1.2.2) p.1.1 p.1.2.1 p.1.2.2 +
        p.2 / (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) * (13 + s) + c)
      encP encNat := unary_to_binary.comp (by polytime)
  have hmidPos : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      Decoder.aWidth s (colBits p.1.2.2) (timeBits p.1.2.2) p.1.1 p.1.2.1 p.1.2.2 +
        p.2 / (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) * (13 + s) +
        p.2 % (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1))
      encP encNat := unary_to_binary.comp (by polytime)
  unfold Decoder.wireNat
  refine ite_decide (by polytime) (ite_decide (const (decide (j.val = 0))) hmidPos (by polytime))
    (ite_decide (by polytime) ?_
      (ite_decide (const (decide (j.val = 0))) (hmid (2 + s + 9))
        (ite_decide (const (decide (j.val = 1))) (hmid (2 + s + 10))
          (ite_decide (const (decide (j.val = 2))) (by polytime) (by polytime)))))
  refine ite_decide (const (decide (j.val = 0)))
    (ite_decide (by polytime) hmidPos (by polytime))
    (ite_decide (const (decide ((j.val - 1) % 3 = 0))) (hmid (2 + s + (j.val - 1) / 3))
      (ite_decide (const (decide ((j.val - 1) % 3 = 1))) (by polytime) (by polytime)))

private theorem computableInPolyTime_keyWires (k : ℕ) (State : Type) [Fintype State] :
    ComputableInPolyTime (fun a : DecoderArg =>
      (([] : List (Op × List ℕ)),
        (List.range (4 + slotBits k State + 14)).map
          (Decoder.keyWire (slotBits k State) (colBits a.2.2) (timeBits a.2.2))))
      encDecoderArg encCode := by
  refine (const []).prod (mapConst (List.range (4 + slotBits k State + 14)) fun i _ => ?_)
  polytime [Decoder.keyWire, Decoder.chainBase]

private theorem computableInPolyTime_midCode {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (fun a : DecoderArg =>
      compCode (4 + (slotBits k State + colBits a.2.2 + timeBits a.2.2))
        (appendCode (Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2)
            a.1 a.2.1 a.2.2)
          ([], List.range (Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2)
            a.1 a.2.1 a.2.2))
          (compCode (Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2)
              a.1 a.2.1 a.2.2)
            (Decoder.tableCircuit tm).code
            ([], (List.range (4 + slotBits k State + 14)).map
              (Decoder.keyWire (slotBits k State) (colBits a.2.2) (timeBits a.2.2)))))
        (Decoder.fieldGates (slotBits k State) (colBits a.2.2) (timeBits a.2.2) a.1 a.2.1 a.2.2,
          List.range (Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2)
            a.1 a.2.1 a.2.2)))
      encDecoderArg encCode := by
  have haW := computableInPolyTime_aWidth (slotBits k State)
  have haWB : ComputableInPolyTime (fun a : DecoderArg =>
      Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2) a.1 a.2.1 a.2.2)
      encDecoderArg encNat := unary_to_binary.comp haW
  have haRange : ComputableInPolyTime (fun a : DecoderArg =>
      List.range (Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2)
        a.1 a.2.1 a.2.2)) encDecoderArg (encList encNat) :=
    (mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true)
      (range.comp haW)).of_enc_eq fun _ => congrArg (encList encNat) (by simp)
  have h1 := computableInPolyTime_compCode haWB (const (Decoder.tableCircuit tm).code)
    (computableInPolyTime_keyWires k State)
  have h2 := computableInPolyTime_appendCode haWB ((const []).prod haRange) h1
  exact computableInPolyTime_compCode (by polytime) h2
    ((computableInPolyTime_fieldGates (slotBits k State)).prod haRange)

private theorem computableInPolyTime_outStage (k : ℕ) (State : Type) [Fintype State] :
    ComputableInPolyTime (fun a : DecoderArg =>
      appendCodes (Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2)
          a.1 a.2.1 a.2.2 + 3 * (13 + slotBits k State))
        ((List.range (3 * (2 + (slotBits k State + colBits a.2.2 + timeBits a.2.2) + 1))).map
          fun o => formulaCode (Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2)
              a.1 a.2.1 a.2.2 + 3 * (13 + slotBits k State))
            Decoder.outTemplate
            (fun j => Decoder.wireNat (slotBits k State) (colBits a.2.2) (timeBits a.2.2)
              a.1 a.2.1 a.2.2 o j)))
      encDecoderArg encCode := by
  have haWB : ComputableInPolyTime (fun a : DecoderArg =>
      Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2) a.1 a.2.1 a.2.2)
      encDecoderArg encNat := unary_to_binary.comp (computableInPolyTime_aWidth (slotBits k State))
  exact computableInPolyTime_appendCodes (binary_add' haWB (const _))
    (mapWithInput (by polytime)
      (computableInPolyTime_formulaCode Decoder.outTemplate
        (binary_add' (haWB.comp (fst _ _)) (const _))
        (computableInPolyTime_wireNat (slotBits k State))))

/-- **Uniform polynomial-time construction of the succinct tableau decoder**: for every multi-tape
machine `tm`, `Tableau.Decoder.decoderCode tm (x, n, T)` is computable in polynomial time in
`x.length + (encNat n).length + (encNat T).length` (`O(|x| + log n + log T)`), without expanding
exponentially large runs or CNFs [Williams, Theorem 6.1][Williams2010]. -/
theorem computableInPolyTime_decoderCode {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (Decoder.decoderCode tm)
      (encProd encBits (encProd encNat encNat)) encCode := by
  change ComputableInPolyTime (Decoder.decoderCode tm) encDecoderArg encCode
  have hNB : ComputableInPolyTime (fun a : DecoderArg =>
      4 + (slotBits k State + colBits a.2.2 + timeBits a.2.2)) encDecoderArg encNat := by polytime
  refine (computableInPolyTime_compCode hNB
    (computableInPolyTime_outStage k State) (computableInPolyTime_midCode tm)).of_enc_eq
      fun ⟨_, _, _⟩ => congrArg encCode (by rw [Decoder.decoderCode])

/-- Every native `NEXP` language has a polynomial-time succinct decoder. The gate code and both
unary address widths are computable in polynomial time. The frame length and clock bounds let
the caller relate the decoded clauses to the satisfiable tableau of the fixed machine. -/
theorem exists_succinctDecoder_of_mem_NEXP {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ NEXP enc) :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
      (tm : MultiTapeTM k Bool State) (n T : α → ℕ),
      ComputableInPolyTime (fun a => Decoder.decoderCode tm (delimit (enc a), n a, T a))
        enc encCode ∧
      ComputableInPolyTime (fun a => Tableau.clauseBits k State (T a)) enc encUnary ∧
      ComputableInPolyTime (fun a => Tableau.labelBits k State (T a)) enc encUnary ∧
      ∀ a : α, (delimit (enc a)).length ≤ n a ∧ n a < 2 * T a ∧
        (a ∈ A ↔ (Tableau.succinctCNF tm (delimit (enc a)) (n a) (T a)).Satisfiable) ∧
        ∃ c : Circuit signature (Tableau.clauseBits k State (T a))
          (3 * (Tableau.labelBits k State (T a) + 1)),
          c.code = Decoder.decoderCode tm (delimit (enc a), n a, T a) ∧
          c.size ≤ Decoder.sizeConst tm *
            (colBits (T a) + timeBits (T a) + (delimit (enc a)).length + 1) ∧
          ∀ idx < 2 ^ Tableau.clauseBits k State (T a),
            List.ofFn (c.eval interpretation fun i => idx.testBit i) =
              (Tableau.clauseAt tm (delimit (enc a)) (n a) (T a) idx).flatMap
                (Decoder.litBits (Tableau.labelBits k State (T a))) := by
  obtain ⟨k, State, hfin, hdecEq, tm, n, T, hn_pt, hT_pt, _, hmem⟩ :=
    exists_succinctCNF_of_mem_NEXP hA
  have _ := @computableInPolyTime_decoderCode k State hfin hdecEq tm
  refine ⟨k, State, hfin, hdecEq, tm, n, T, by polytime,
    by polytime [Tableau.clauseBits], by polytime [Tableau.labelBits], fun a => ?_⟩
  obtain ⟨hle, hlt, hsat⟩ := hmem a
  exact ⟨hle, hlt, hsat,
    @Decoder.exists_decoder k State hfin hdecEq tm (delimit (enc a)) (n a) (T a) hlt hle⟩

end DecoderPolyTime

/-! ### Algebraic arithmetization of decoded succinct 3CNF formulas -/

section AlgebraicArith

/-- Field-valued semantics of a De Morgan gate operation `Op` on two ring elements:
`.const v ↦ bitVal R v`, `.not a _ ↦ 1 - a`, `.and a b ↦ a * b`, `.or a b ↦ a + b - a * b`. -/
def opEvalField {R : Type*} [CommRing R] : Op → R → R → R
  | .const v, _, _ => bitVal R v
  | .not, a, _ => 1 - a
  | .and, a, b => a * b
  | .or, a, b => a + b - a * b

@[simp] theorem opEvalField_bitVal {R : Type*} [CommRing R] (op : Op) (a b : Bool) :
    opEvalField op (bitVal R a) (bitVal R b) = bitVal R (op.value a b) := by
  cases op with
  | const v => cases v <;> simp [opEvalField, Op.value, bitVal]
  | not => cases a <;> cases b <;> simp [opEvalField, Op.value, bitVal]
  | and => cases a <;> cases b <;> simp [opEvalField, Op.value, bitVal]
  | or => cases a <;> cases b <;> simp [opEvalField, Op.value, bitVal]

@[simp] theorem map_opEvalField {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (op : Op) (a b : R) :
    φ (opEvalField op a b) = opEvalField op (φ a) (φ b) := by
  cases op with
  | const v => cases v <;> simp [opEvalField, bitVal]
  | not => simp [opEvalField]
  | and => simp [opEvalField]
  | or => simp [opEvalField]

/-- Multilinear bit-equality indicator `u * v + (1 - u) * (1 - v)`: equals `1` if `u = v` and `0`
if `u ≠ v` for `u, v ∈ {0, 1}`. -/
def eqBit {R : Type*} [CommRing R] (u v : R) : R :=
  u * v + (1 - u) * (1 - v)

@[simp] theorem eqBit_bitVal {R : Type*} [CommRing R] (a b : Bool) :
    eqBit (bitVal R a) (bitVal R b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [eqBit, bitVal]

@[simp] theorem map_eqBit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : R) :
    φ (eqBit u v) = eqBit (φ u) (φ v) := by
  simp [eqBit]

/-- Variable `X ⟨w, _⟩` when `w < N`, and `0` otherwise. -/
noncomputable def wireX {R : Type*} [CommRing R] (N w : ℕ) : MvPolynomial (Fin N) R :=
  if h : w < N then X ⟨w, h⟩ else 0

/-- Polynomial checking that every gate `j < c.size` of a De Morgan circuit `c` satisfies its
algebraic gate equation on wires `(idx, w) ∈ F^{Q + c.size}`. -/
noncomputable def gateTracePoly {Q M : ℕ} (R : Type*) [CommRing R]
    (c : Circuit signature Q M) : MvPolynomial (Fin (Q + c.size)) R :=
  ∏ j : Fin c.size,
    let gate := c.code.1.getD j.val (.const false, [])
    let a := wireX (R := R) (Q + c.size) (gate.2.getD 0 0)
    let b := wireX (R := R) (Q + c.size) (gate.2.getD 1 0)
    eqBit (X ⟨Q + j.val, by omega⟩) (opEvalField gate.1 a b)

/-- Polynomial checking that all three decoded literals output by `c` are falsified under the
assignment polynomial `A : MvPolynomial (Fin L) R`. -/
noncomputable def clauseUnsatPoly {Q L : ℕ} {R : Type*} [CommRing R]
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) R) :
    MvPolynomial (Fin (Q + c.size)) R :=
  ∏ r : Fin 3,
    let addr : Fin L → Fin (Q + c.size) :=
      fun i => ⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat, Wire.toNat_lt _⟩
    let sign : MvPolynomial (Fin (Q + c.size)) R :=
      X ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat, Wire.toNat_lt _⟩
    let val : MvPolynomial (Fin (Q + c.size)) R := rename addr A
    sign * (1 - val) + (1 - sign) * val

/-- Combined arithmetized constraint polynomial
`eqPoly r * gateTracePoly c * clauseUnsatPoly c A` for succinct 3CNF verification over `R`. -/
noncomputable def tableauConstraintPoly {Q L : ℕ} {R : Type*} [CommRing R]
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) R)
    (r : Fin (Q + c.size) → R) : MvPolynomial (Fin (Q + c.size)) R :=
  eqPoly r * gateTracePoly R c * clauseUnsatPoly c A

/-! ### Degree bounds -/

private theorem totalDegree_wireX_le {R : Type*} [CommRing R] {N w : ℕ} :
    (wireX (R := R) N w).totalDegree ≤ 1 := by
  unfold wireX
  split_ifs with h
  · exact (totalDegree_monomial_le _ _).trans (by simp)
  · simp

private theorem totalDegree_opEvalField_le {R : Type*} [CommRing R] {op : Op} {N : ℕ}
    {a b : MvPolynomial (Fin N) R} (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
    (opEvalField op a b).totalDegree ≤ 2 := by
  cases op with
  | const v =>
    unfold opEvalField
    cases v <;> simp [bitVal]
  | not => exact (totalDegree_sub _ _).trans (max_le (by simp) (ha.trans (by omega)))
  | and => exact (totalDegree_mul _ _).trans (by omega)
  | or =>
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      (ha.trans (by omega)) (hb.trans (by omega)))) ((totalDegree_mul _ _).trans (by omega)))

/-- Total degree of `gateTracePoly R c` is at most `3 * c.size`. -/
theorem gateTracePoly_totalDegree_le {Q M : ℕ} (R : Type*) [CommRing R]
    (c : Circuit signature Q M) :
    (gateTracePoly R c).totalDegree ≤ 3 * c.size := by
  unfold gateTracePoly
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ j : Fin c.size,
        (eqBit (X (⟨Q + j.val, by omega⟩ : Fin (Q + c.size)))
          (opEvalField (c.code.1.getD j.val (.const false, [])).1
            (wireX (R := R) (Q + c.size) ((c.code.1.getD j.val (.const false, [])).2.getD 0 0))
            (wireX (R := R) (Q + c.size)
              ((c.code.1.getD j.val (.const false, [])).2.getD 1 0)))).totalDegree
      ≤ ∑ _j : Fin c.size, 3 := Finset.sum_le_sum fun j _ => by
        dsimp only
        have hw :
            (X ⟨Q + j.val, by omega⟩ : MvPolynomial (Fin (Q + c.size)) R).totalDegree ≤ 1 :=
          (totalDegree_monomial_le _ _).trans (by simp)
        have hg : (opEvalField (c.code.1.getD j.val (.const false, [])).1
            (wireX (R := R) (Q + c.size) ((c.code.1.getD j.val (.const false, [])).2.getD 0 0))
            (wireX (R := R) (Q + c.size)
              ((c.code.1.getD j.val (.const false, [])).2.getD 1 0))).totalDegree ≤ 2 :=
          totalDegree_opEvalField_le totalDegree_wireX_le totalDegree_wireX_le
        unfold eqBit
        refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by omega)) ?_)
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (1 - (X ⟨Q + j.val, by omega⟩ :
            MvPolynomial (Fin (Q + c.size)) R)).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le (by simp) hw)
        have h2 : (1 - opEvalField (c.code.1.getD j.val (.const false, [])).1
            (wireX (R := R) (Q + c.size) ((c.code.1.getD j.val (.const false, [])).2.getD 0 0))
            (wireX (R := R) (Q + c.size)
              ((c.code.1.getD j.val (.const false, [])).2.getD 1 0))).totalDegree ≤ 2 :=
          (totalDegree_sub _ _).trans (max_le (by simp) hg)
        omega
    _ = 3 * c.size := by simp [Nat.mul_comm]

/-- If `A ∈ restrictDegree (Fin L) R 1`, then
`(clauseUnsatPoly c A).totalDegree ≤ 3 * (L + 1)`. -/
theorem clauseUnsatPoly_totalDegree_le {Q L : ℕ} {R : Type*} [CommRing R]
    (c : Circuit signature Q (3 * (L + 1))) {A : MvPolynomial (Fin L) R}
    (hA : A ∈ restrictDegree (Fin L) R 1) :
    (clauseUnsatPoly c A).totalDegree ≤ 3 * (L + 1) := by
  have hAtot : A.totalDegree ≤ L := by
    refine Finset.sup_le fun s hs => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i : Fin L, s i
        ≤ ∑ _i : Fin L, 1 :=
          Finset.sum_le_sum fun i _ => (mem_restrictDegree _ _ 1).mp hA s hs i
      _ = L := by simp
  unfold clauseUnsatPoly
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ r : Fin 3, _ ≤ ∑ _r : Fin 3, (L + 1) := Finset.sum_le_sum fun r _ => by
        dsimp only
        let addr : Fin L → Fin (Q + c.size) :=
          fun i => ⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat, Wire.toNat_lt _⟩
        let sign : MvPolynomial (Fin (Q + c.size)) R :=
          X ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat, Wire.toNat_lt _⟩
        have hval : (rename addr A).totalDegree ≤ L := (totalDegree_rename_le addr A).trans hAtot
        have hsign : sign.totalDegree ≤ 1 := (totalDegree_monomial_le _ _).trans (by simp)
        have h1val : (1 - rename addr A).totalDegree ≤ L :=
          (totalDegree_sub _ _).trans (max_le (by simp) hval)
        have h1sign : (1 - sign).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le (by simp) hsign)
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_mul _ _).trans ((Nat.add_le_add hsign h1val).trans (by omega))
        · exact (totalDegree_mul _ _).trans ((Nat.add_le_add h1sign hval).trans (by omega))
    _ = 3 * (L + 1) := by simp [Nat.mul_comm]

/-- Individual degree bound on `tableauConstraintPoly c A r`: every variable has degree at most
`1 + 3 * c.size + 3 * (L + 1)`, polynomial in instance length for succinct `NEXP` decoders. -/
theorem tableauConstraintPoly_degreeOf_le {Q L : ℕ} {R : Type*} [CommRing R]
    (c : Circuit signature Q (3 * (L + 1))) {A : MvPolynomial (Fin L) R}
    (hA : A ∈ restrictDegree (Fin L) R 1) (r : Fin (Q + c.size) → R)
    (v : Fin (Q + c.size)) :
    (tableauConstraintPoly c A r).degreeOf v ≤ 1 + 3 * c.size + 3 * (L + 1) := by
  unfold tableauConstraintPoly
  have h1 := degreeOf_eqPoly_le_one r v
  have h2 :=
    (degreeOf_le_totalDegree (gateTracePoly R c) v).trans (gateTracePoly_totalDegree_le R c)
  have h3 := (degreeOf_le_totalDegree (clauseUnsatPoly c A) v).trans
    (clauseUnsatPoly_totalDegree_le c hA)
  refine (degreeOf_mul_le v _ _).trans ?_
  have h12 := degreeOf_mul_le v (eqPoly r) (gateTracePoly R c)
  omega

/-! ### Boolean soundness and completeness -/

private theorem isCodeFrom_circuit_code {Q M : ℕ} (c : Circuit signature Q M) :
    Program.IsCodeFrom signature Q 0 c.code.1 := by
  have hs : (Circuit.ofCode (σ := signature) Q M c.code).isSome := by simp
  exact (Circuit.isSome_ofCode_iff.1 hs).1

/-- On a Boolean input `(idx, w) ∈ {0, 1}^{Q + c.size}`, `gateTracePoly R c` equals `1` if `w` is
the exact wire-by-wire evaluation trace of `c` on `idx`, and `0` otherwise. -/
theorem eval_gateTracePoly_bitPoint {Q M : ℕ} (R : Type*) [CommRing R]
    (c : Circuit signature Q M) (idx : Fin Q → Bool) (w : Fin c.size → Bool) :
    MvPolynomial.eval (bitPoint (Fin.append idx w)) (gateTracePoly R c) =
      if (∀ j : Fin c.size,
        w j = (evalCode interpretation false (List.ofFn idx) c.code.1).getD (Q + j.val) false)
      then 1 else 0 := by
  classical
  have hwf := isCodeFrom_circuit_code c
  set trace := evalCode interpretation false (List.ofFn idx) c.code.1
  have htrace_in (i : Fin Q) : trace.getD i.val false = idx i := by
    rw [getD_evalCode_of_lt interpretation false (List.ofFn idx) c.code.1 (by simp)]
    simp
  have htrace_gate (j : Fin c.size) :
      trace.getD (Q + j.val) false =
        (c.code.1[j.val]'(c.length_code_fst.symm ▸ j.isLt)).1.value
          (trace.getD ((c.code.1[j.val]'(c.length_code_fst.symm ▸ j.isLt)).2.getD 0 0) false)
          (trace.getD ((c.code.1[j.val]'(c.length_code_fst.symm ▸ j.isLt)).2.getD 1 0) false) := by
    have hj : j.val < c.code.1.length := c.length_code_fst.symm ▸ j.isLt
    have hwf' : Program.IsCodeFrom signature (List.ofFn idx).length 0 c.code.1 := by
      simpa [List.length_ofFn] using hwf
    have hg := getD_evalCode interpretation false (List.ofFn idx) hwf' (List.getElem?_eq_getElem hj)
    simp only [List.length_ofFn] at hg
    rw [hg, interpretation_eq_value _ (hwf.getElem j.val hj).1 _ false]
  have heval_gate (j : Fin c.size)
      (hagree : ∀ k : ℕ, (hk : k < j.val) →
        w ⟨k, by omega⟩ = trace.getD (Q + k) false) :
      MvPolynomial.eval (bitPoint (Fin.append idx w))
        (opEvalField (c.code.1.getD j.val (.const false, [])).1
          (wireX (R := R) (Q + c.size) ((c.code.1.getD j.val (.const false, [])).2.getD 0 0))
          (wireX (R := R) (Q + c.size)
            ((c.code.1.getD j.val (.const false, [])).2.getD 1 0))) =
        bitVal R (trace.getD (Q + j.val) false) := by
    have hj : j.val < c.code.1.length := c.length_code_fst.symm ▸ j.isLt
    have hgetD : c.code.1.getD j.val (.const false, []) = c.code.1[j.val]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hargs := (hwf.getElem j.val hj).2
    have hstep (u : ℕ) (hu : u < Q + j.val) :
        MvPolynomial.eval (bitPoint (Fin.append idx w))
          (wireX (R := R) (Q + c.size) u) = bitVal R (trace.getD u false) := by
      simp only [wireX, show u < Q + c.size by omega, ↓reduceDIte, eval_X, bitPoint]
      by_cases huQ : u < Q
      · have hca : (⟨u, show u < Q + c.size by omega⟩ : Fin (Q + c.size)) =
            Fin.castAdd c.size ⟨u, huQ⟩ := rfl
        rw [hca, Fin.append_left, htrace_in ⟨u, huQ⟩]
      · have hk : u - Q < j.val := by omega
        have hna : (⟨u, show u < Q + c.size by omega⟩ : Fin (Q + c.size)) =
            Fin.natAdd Q ⟨u - Q, by omega⟩ := Fin.ext (by simp; omega)
        rw [hna, Fin.append_right, hagree (u - Q) hk, show Q + (u - Q) = u by omega]
    have harg_lt (idx : ℕ) (hidx : idx < signature.Arity (c.code.1[j.val]'hj).1) :
        (c.code.1[j.val]'hj).2.getD idx 0 < Q + j.val := by
      have hlen : idx < (c.code.1[j.val]'hj).2.length := by
        have := (hwf.getElem j.val hj).1; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      exact hargs _ (List.getElem_mem hlen)
    rw [hgetD, htrace_gate j]
    cases hop : (c.code.1[j.val]'hj).1 with
    | const v => cases v <;> simp [opEvalField, Op.value, bitVal]
    | not =>
      have h0 : (c.code.1[j.val]'hj).2.getD 0 0 < Q + j.val := harg_lt 0 (by simp [hop])
      simp only [opEvalField, map_sub, map_one]
      rw [hstep _ h0, ← opEvalField_bitVal Op.not]
      simp [opEvalField]
    | and =>
      have h0 : (c.code.1[j.val]'hj).2.getD 0 0 < Q + j.val := harg_lt 0 (by simp [hop])
      have h1 : (c.code.1[j.val]'hj).2.getD 1 0 < Q + j.val := harg_lt 1 (by simp [hop])
      simp only [opEvalField, map_mul]
      rw [hstep _ h0, hstep _ h1, ← opEvalField_bitVal Op.and]
      rfl
    | or =>
      have h0 : (c.code.1[j.val]'hj).2.getD 0 0 < Q + j.val := harg_lt 0 (by simp [hop])
      have h1 : (c.code.1[j.val]'hj).2.getD 1 0 < Q + j.val := harg_lt 1 (by simp [hop])
      simp only [opEvalField, map_sub, map_add, map_mul]
      rw [hstep _ h0, hstep _ h1, ← opEvalField_bitVal Op.or]
      rfl
  rw [gateTracePoly, map_prod]
  split_ifs with hfull
  · refine Finset.prod_eq_one fun j _ => ?_
    have hwj : MvPolynomial.eval (bitPoint (Fin.append idx w))
        (X ⟨Q + j.val, by omega⟩ : MvPolynomial (Fin (Q + c.size)) R) = bitVal R (w j) := by
      have hna : (⟨Q + j.val, by omega⟩ : Fin (Q + c.size)) = Fin.natAdd Q j := Fin.ext rfl
      simp only [eval_X, bitPoint, hna, Fin.append_right]
    simp only [map_eqBit, hwj, heval_gate j fun k hk => hfull ⟨k, by omega⟩, hfull j, eqBit_bitVal,
      ↓reduceIte]
  · push Not at hfull
    have hex : ∃ n : ℕ, ∃ hn : n < c.size, w ⟨n, hn⟩ ≠ trace.getD (Q + n) false := by
      obtain ⟨j, hj⟩ := hfull
      exact ⟨j.val, j.isLt, hj⟩
    let j0 := Nat.find hex
    have hj0_spec : ∃ hn : j0 < c.size, w ⟨j0, hn⟩ ≠ trace.getD (Q + j0) false :=
      Nat.find_spec hex
    obtain ⟨hj0_lt, hj0_ne⟩ := hj0_spec
    have hmin (k : ℕ) (hk : k < j0) : w ⟨k, by omega⟩ = trace.getD (Q + k) false := by
      by_contra hne
      exact Nat.find_min hex hk ⟨by omega, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨j0, hj0_lt⟩ : Fin c.size)) ?_
    have hwj : MvPolynomial.eval (bitPoint (Fin.append idx w))
        (X ⟨Q + j0, by omega⟩ : MvPolynomial (Fin (Q + c.size)) R) =
        bitVal R (w ⟨j0, hj0_lt⟩) := by
      have hna : (⟨Q + j0, by omega⟩ : Fin (Q + c.size)) = Fin.natAdd Q ⟨j0, hj0_lt⟩ :=
        Fin.ext rfl
      simp only [eval_X, bitPoint, hna, Fin.append_right]
    simp only [map_eqBit, hwj, heval_gate ⟨j0, hj0_lt⟩ hmin, eqBit_bitVal, hj0_ne, ↓reduceIte]

/-- At the honest gate trace `w` of circuit `c` on input `idx`, `clauseUnsatPoly c A` evaluates
to the product of the three literal violation weights under `A`. -/
theorem eval_clauseUnsatPoly_trace {Q L : ℕ} {R : Type*} [CommRing R]
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) R) (idx : Fin Q → Bool)
    {w : Fin c.size → Bool}
    (hw : ∀ j : Fin c.size,
      w j = (evalCode interpretation false (List.ofFn idx) c.code.1).getD (Q + j.val) false) :
    MvPolynomial.eval (bitPoint (Fin.append idx w)) (clauseUnsatPoly c A) =
      ∏ r : Fin 3,
        let v : MvPolynomial (Fin L) R → R := fun P =>
          MvPolynomial.eval (bitPoint fun i => c.eval interpretation idx
            (SuccinctVerifier.addressWire L r i)) P
        if c.eval interpretation idx (SuccinctVerifier.signWire L r) then 1 - v A else v A := by
  have hwire {u : Fin (3 * (L + 1))} :
      (Fin.append idx w ⟨(c.outputs u).toNat, Wire.toNat_lt _⟩) = c.eval interpretation idx u := by
    rw [c.eval_eq_evalOutput idx u, evalOutput]
    set o := (c.outputs u).toNat
    by_cases ho : o < Q
    · have hcast : (⟨o, Wire.toNat_lt _⟩ : Fin (Q + c.size)) = Fin.castAdd c.size ⟨o, ho⟩ := rfl
      rw [hcast, Fin.append_left, getD_evalCode_of_lt interpretation false (List.ofFn idx) c.code.1
        (by simpa [List.length_ofFn] using ho)]
      simp only [show (c.outputs u).toNat < Q from ho, ↓reduceDIte, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, Option.getD_some]
      rfl
    · have hj : o - Q < c.size := by have := Wire.toNat_lt (c.outputs u); omega
      have hnat : (⟨o, Wire.toNat_lt _⟩ : Fin (Q + c.size)) = Fin.natAdd Q ⟨o - Q, hj⟩ := by
        ext; simp; omega
      rw [hnat, Fin.append_right, hw ⟨o - Q, hj⟩, show Q + (o - Q) = o by omega]
  rw [clauseUnsatPoly, map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [map_add, map_mul, map_sub, map_one, eval_X, eval_rename]
  unfold bitPoint
  simp only [Function.comp_def, hwire]
  cases c.eval interpretation idx (SuccinctVerifier.signWire L r) <;> simp [bitVal]

private theorem satisfiable_toCNF_of_forall_eval_base_eq_zero {Q L : ℕ} {F : Type*} [Field F]
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) F)
    (hA : ∀ y : Fin (Q + c.size) → Bool,
      MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A) = 0) :
    (SuccinctVerifier.toCNF c).Satisfiable := by
  classical
  refine ⟨fun b => decide (MvPolynomial.eval (bitPoint b) A = 1), ?_⟩
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff]
  intro idx
  rw [SuccinctVerifier.eval_clause_eq_true_iff]
  let trace := evalCode interpretation false (List.ofFn idx) c.code.1
  let w : Fin c.size → Bool := fun j => trace.getD (Q + j.val) false
  have hw : ∀ j : Fin c.size, w j = trace.getD (Q + j.val) false := fun _ => rfl
  have h0 := hA (Fin.append idx w)
  rw [map_mul, eval_gateTracePoly_bitPoint] at h0
  split_ifs at h0 with hok
  · rw [one_mul, eval_clauseUnsatPoly_trace c A idx hw] at h0
    obtain ⟨r, -, hr0⟩ := Finset.prod_eq_zero_iff.mp h0
    refine ⟨r, ?_⟩
    dsimp only at hr0
    cases hs : c.eval interpretation idx (SuccinctVerifier.signWire L r)
    · rw [hs] at hr0
      simp only [Bool.false_eq_true, ↓reduceIte] at hr0
      simp [hr0]
    · rw [hs] at hr0
      simp only [↓reduceIte, sub_eq_zero] at hr0
      simp [hr0.symm]
  · exact absurd hw hok

/-- **Exact Boolean soundness and completeness of `gateTracePoly * clauseUnsatPoly`** over any
field `F` against `SuccinctVerifier.toCNF c`: a satisfying assignment exists iff some multilinear
polynomial `A ∈ restrictDegree (Fin L) F 1` makes the product vanish at every Boolean point of
`{0, 1}^{Q + c.size}`. -/
theorem satisfiable_toCNF_iff_forall_eval_base_eq_zero {Q L : ℕ} {F : Type*} [Field F]
    (c : Circuit signature Q (3 * (L + 1))) :
    (SuccinctVerifier.toCNF c).Satisfiable ↔
      ∃ A ∈ restrictDegree (Fin L) F 1,
        ∀ y : Fin (Q + c.size) → Bool,
          MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A) = 0 := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨multilinearExtension fun b => bitVal F (σ b),
      multilinearExtension_mem_restrictDegree _, fun y => ?_⟩
    obtain ⟨idx, w, rfl⟩ : ∃ (idx : Fin Q → Bool) (w : Fin c.size → Bool),
        y = Fin.append idx w :=
      ⟨fun i => y (Fin.castAdd c.size i), fun j => y (Fin.natAdd Q j), by
        funext u
        induction u using Fin.addCases with
        | left i => simp
        | right j => simp⟩
    rw [map_mul, eval_gateTracePoly_bitPoint]
    split_ifs with htrace
    · rw [one_mul, eval_clauseUnsatPoly_trace c _ idx htrace]
      have hclause : (SuccinctVerifier.clause c idx).eval σ = true := by
        rw [SuccinctVerifier.eval_toCNF_eq_true_iff] at hσ
        exact hσ idx
      obtain ⟨r, hr⟩ := (SuccinctVerifier.eval_clause_eq_true_iff c σ idx).1 hclause
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      dsimp only
      rw [eval_multilinearExtension]
      cases hs : c.eval interpretation idx (SuccinctVerifier.signWire L r) <;>
        simp [hs, hr, bitVal]
    · exact zero_mul _
  · rintro ⟨A, _, hA⟩
    exact satisfiable_toCNF_of_forall_eval_base_eq_zero c A hA

/-- Literal `r` of the clause that a circuit decoding `clauseAt tm x n T` writes at the address
`idx`: its address bits read little-endian are the variable of literal `r` of
`clauseAt tm x n T idx`, and its sign bit is the sign. -/
private theorem ofBits_addressWire_and_signWire {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ} (hn : n < 2 * T)
    (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T)
      (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Decoder.litBits (Tableau.labelBits k State T)))
    (idx : ℕ) (hidx : idx < 2 ^ Tableau.clauseBits k State T) (r : Fin 3) :
    (Nat.ofBits fun i : Fin (Tableau.labelBits k State T) =>
        c.eval interpretation (fun i => idx.testBit i)
          (SuccinctVerifier.addressWire (Tableau.labelBits k State T) r i)) =
      ((Tableau.clauseAt tm x n T idx).getD r.val (0, false)).1 ∧
    c.eval interpretation (fun i => idx.testBit i)
        (SuccinctVerifier.signWire (Tableau.labelBits k State T) r) =
      ((Tableau.clauseAt tm x n T idx).getD r.val (0, false)).2 := by
  let L := Tableau.labelBits k State T
  have hcl_mem : Tableau.clauseAt tm x n T idx ∈ Tableau.succinctCNF tm x n T := by
    simp only [Tableau.succinctCNF, List.mem_map, List.mem_range]
    exact ⟨idx, hidx, rfl⟩
  have hr_lt : r.val < (Tableau.clauseAt tm x n T idx).length :=
    (Tableau.length_of_mem_succinctCNF tm hcl_mem).symm ▸ r.isLt
  have hget_lit : (Tableau.clauseAt tm x n T idx).getD r.val (0, false) =
      (Tableau.clauseAt tm x n T idx)[r.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
  have hmem : (Tableau.clauseAt tm x n T idx)[r.val] ∈ Tableau.clauseAt tm x n T idx :=
    List.getElem_mem hr_lt
  have hlt : (Tableau.clauseAt tm x n T idx)[r.val].1 < 2 ^ L :=
    Tableau.lt_two_pow_labelBits_of_mem_vars tm hn hx
      (CNF.mem_vars.mpr ⟨_, hcl_mem, _, hmem⟩)
  -- output `r * (L + 1) + j` of the circuit is bit `j` of literal `r`
  have hbit (j : ℕ) (hj : j < L + 1) (h : r.val * (L + 1) + j < 3 * (L + 1)) :
      some (c.eval interpretation (fun i => idx.testBit i) ⟨r.val * (L + 1) + j, h⟩) =
        (Decoder.litBits L (Tableau.clauseAt tm x n T idx)[r.val])[j]? := by
    rw [← List.getElem?_flatMap_mul_add _ _ (L + 1) (fun l _ => by simp [Decoder.litBits]) hr_lt hj,
      ← hc idx hidx, List.getElem?_ofFn, dite_eq_left h]
  have haddr (i : Fin L) :
      c.eval interpretation (fun j => idx.testBit j) (SuccinctVerifier.addressWire L r i) =
        (Tableau.clauseAt tm x n T idx)[r.val].1.testBit i.val := by
    refine Option.some.inj ((hbit i (Nat.lt_succ_of_lt i.isLt)
      (SuccinctVerifier.addressWire L r i).isLt).trans ?_)
    rw [Decoder.litBits, List.getElem?_append_left (by simp), List.getElem?_ofFn,
      dite_eq_left i.isLt]
  have hsign : c.eval interpretation (fun j => idx.testBit j) (SuccinctVerifier.signWire L r) =
      (Tableau.clauseAt tm x n T idx)[r.val].2 := by
    refine Option.some.inj ((hbit L (Nat.lt_succ_self L)
      (SuccinctVerifier.signWire L r).isLt).trans ?_)
    rw [Decoder.litBits, List.getElem?_append_right (by simp)]
    simp
  rw [hget_lit]
  refine ⟨?_, hsign⟩
  rw [funext haddr, Nat.ofBits_testBit, Nat.mod_eq_of_lt hlt]

/-- **A satisfying assignment of the succinct tableau formula satisfies the decoded formula**: for
a circuit `c` decoding `clauseAt tm x n T`, if `σ` satisfies `Tableau.succinctCNF tm x n T`, then
giving each variable of `SuccinctVerifier.toCNF c` the value of `σ` on the label that its bits read
little-endian (`Nat.ofBits`) satisfies `toCNF c`. -/
theorem eval_toCNF_ofBits_of_eval_succinctCNF {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ} (hn : n < 2 * T)
    (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T)
      (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Decoder.litBits (Tableau.labelBits k State T)))
    {σ : ℕ → Bool} (hσ : (Tableau.succinctCNF tm x n T).eval σ = true) :
    (SuccinctVerifier.toCNF c).eval (fun b => σ (Nat.ofBits b)) = true := by
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff]
  intro xbits
  let idx := Nat.ofBits xbits
  have hidx : idx < 2 ^ Tableau.clauseBits k State T := Nat.ofBits_lt_two_pow xbits
  have htest : (fun i : Fin (Tableau.clauseBits k State T) => idx.testBit i.val) = xbits :=
    funext fun i => by
      simp only [idx, Nat.testBit_ofBits,
        show (i : ℕ) < Tableau.clauseBits k State T from i.isLt, ↓reduceDIte, Fin.eta]
  have hcl_t : (Tableau.clauseAt tm x n T idx).eval σ = true := by
    rw [Tableau.succinctCNF, CNF.eval_map_eq_true_iff] at hσ
    exact hσ idx (List.mem_range.mpr hidx)
  obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).1 hcl_t
  have hcl_len : (Tableau.clauseAt tm x n T idx).length = 3 :=
    Tableau.length_of_mem_succinctCNF tm (by
      simp only [Tableau.succinctCNF, List.mem_map, List.mem_range]
      exact ⟨idx, hidx, rfl⟩)
  obtain ⟨r_nat, hr_lt, rfl⟩ := List.mem_iff_getElem.1 hl
  let r : Fin 3 := ⟨r_nat, by omega⟩
  obtain ⟨h1, h2⟩ := ofBits_addressWire_and_signWire tm hn hx c hc idx hidx r
  rw [SuccinctVerifier.eval_clause_eq_true_iff]
  refine ⟨r, ?_⟩
  have hget_lit : (Tableau.clauseAt tm x n T idx).getD r.val (0, false) =
      (Tableau.clauseAt tm x n T idx)[r_nat]'hr_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
  rw [← htest, h1, h2, hget_lit]
  exact hlσ

/-- **A satisfying assignment of the decoded formula transports to the succinct tableau formula**:
for a circuit `c` decoding `clauseAt tm x n T`, if `σ` satisfies `SuccinctVerifier.toCNF c`, then
reading each label's bits via `testBit` satisfies `Tableau.succinctCNF tm x n T`. -/
theorem eval_succinctCNF_of_eval_toCNF {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ} (hn : n < 2 * T) (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T)
      (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Decoder.litBits (Tableau.labelBits k State T)))
    {σ : BitString (Tableau.labelBits k State T) → Bool}
    (hσ : (SuccinctVerifier.toCNF c).eval σ = true) :
    (Tableau.succinctCNF tm x n T).eval
      (fun v => σ fun i : Fin (Tableau.labelBits k State T) => v.testBit i) = true := by
  rw [Tableau.succinctCNF, CNF.eval_map_eq_true_iff]
  intro idx hidx
  rw [List.mem_range] at hidx
  have hcl_c : (SuccinctVerifier.clause c (fun i => idx.testBit i)).eval σ = true :=
    (SuccinctVerifier.eval_toCNF_eq_true_iff c σ).1 hσ _
  obtain ⟨r, hr⟩ := (SuccinctVerifier.eval_clause_eq_true_iff c σ _).1 hcl_c
  obtain ⟨h1, h2⟩ := ofBits_addressWire_and_signWire tm hn hx c hc idx hidx r
  have hcl_mem : Tableau.clauseAt tm x n T idx ∈ Tableau.succinctCNF tm x n T := by
    simp only [Tableau.succinctCNF, List.mem_map, List.mem_range]
    exact ⟨idx, hidx, rfl⟩
  have hcl_len : (Tableau.clauseAt tm x n T idx).length = 3 :=
    Tableau.length_of_mem_succinctCNF tm hcl_mem
  have hr_lt : r.val < (Tableau.clauseAt tm x n T idx).length := by omega
  have hget_lit : (Tableau.clauseAt tm x n T idx).getD r.val (0, false) =
      (Tableau.clauseAt tm x n T idx)[r.val]'hr_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
  rw [Clause.eval_eq_true_iff]
  refine ⟨(Tableau.clauseAt tm x n T idx).getD r.val (0, false),
    by rw [hget_lit]; exact List.getElem_mem hr_lt, ?_⟩
  have hfun : (fun i : Fin (Tableau.labelBits k State T) =>
      c.eval interpretation (fun j => idx.testBit j)
        (SuccinctVerifier.addressWire (Tableau.labelBits k State T) r i)) = fun i =>
        ((Tableau.clauseAt tm x n T idx).getD r.val (0, false)).1.testBit i.val := by
    funext i
    rw [← h1, Nat.testBit_ofBits]
    simp only [i.isLt, ↓reduceDIte]
  rw [← h2, ← hr]
  congr 1
  exact hfun.symm

/-- A circuit decoding `clauseAt tm x n T` produces a `SuccinctVerifier.toCNF c` equisatisfiable
with `Tableau.succinctCNF tm x n T`. -/
theorem satisfiable_toCNF_iff_succinctCNF {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ} (hn : n < 2 * T) (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T)
      (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Decoder.litBits (Tableau.labelBits k State T))) :
    (SuccinctVerifier.toCNF c).Satisfiable ↔ (Tableau.succinctCNF tm x n T).Satisfiable :=
  ⟨fun ⟨_, hσ⟩ => ⟨_, eval_succinctCNF_of_eval_toCNF tm hn hx c hc hσ⟩,
    fun ⟨_, hσ⟩ => ⟨_, eval_toCNF_ofBits_of_eval_succinctCNF tm hn hx c hc hσ⟩⟩

/-- Exact algebraic equivalence for `Tableau.succinctCNF`: `succinctCNF tm x n T` is satisfiable
iff some multilinear polynomial `A ∈ restrictDegree (Fin (labelBits k State T)) F 1` makes
`gateTracePoly F c * clauseUnsatPoly c A` vanish on the Boolean cube `{0, 1}^{Q + c.size}`. -/
theorem satisfiable_succinctCNF_iff_forall_eval_base_eq_zero {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ}
    (hn : n < 2 * T) (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T)
      (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Decoder.litBits (Tableau.labelBits k State T)))
    (F : Type*) [Field F] :
    (Tableau.succinctCNF tm x n T).Satisfiable ↔
      ∃ A ∈ restrictDegree (Fin (Tableau.labelBits k State T)) F 1,
        ∀ y : Fin (Tableau.clauseBits k State T + c.size) → Bool,
          MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A) = 0 :=
  (satisfiable_toCNF_iff_succinctCNF tm hn hx c hc).symm.trans
    (satisfiable_toCNF_iff_forall_eval_base_eq_zero c)

/-! ### Sumcheck and Schwartz–Zippel soundness -/

/-- For every verifier challenge `r : Fin (Q + c.size) → F`, the sumcheck sum of
`tableauConstraintPoly c A r` over `{0, 1}^{Q + c.size}` equals the multilinear extension of
`gateTracePoly F c * clauseUnsatPoly c A` evaluated at `r`. -/
theorem partialSum_tableauConstraintPoly_eq {Q L : ℕ} {F : Type} [Field F]
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) F)
    (r : Fin (Q + c.size) → F) :
    Sumcheck.partialSum (tableauConstraintPoly c A r) Fin.elim0 =
      MvPolynomial.eval r (multilinearExtension fun y : Fin (Q + c.size) → Bool =>
        MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A)) := by
  rw [Sumcheck.partialSum_zero_eq_sum, eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tableauConstraintPoly, mul_assoc, map_mul, eval_eqPoly_bitPoint, mul_comm]

/-- **Completeness of Sumcheck for the arithmetized succinct 3CNF**: when `SuccinctVerifier.toCNF c`
is satisfiable, some multilinear `A` makes
`Sumcheck.rel (tableauConstraintPoly c A r) 0 ⟨Fin.elim0, 0⟩ ()`
hold for every challenge `r`, and `Sumcheck.proof d (tableauConstraintPoly c A r)` is accepted with
probability `1` whenever `1 + 3 * c.size + 3 * (L + 1) ≤ d`. -/
theorem sumcheck_proof_complete_of_satisfiable {Q L : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (c : Circuit signature Q (3 * (L + 1)))
    (hsat : (SuccinctVerifier.toCNF c).Satisfiable) {d : ℕ}
    (hd : 1 + 3 * c.size + 3 * (L + 1) ≤ d) :
    ∃ A ∈ restrictDegree (Fin L) F 1, ∀ r : Fin (Q + c.size) → F,
      Sumcheck.rel (tableauConstraintPoly c A r) 0 ⟨Fin.elim0, 0⟩ () ∧
      (Sumcheck.proof d (tableauConstraintPoly c A r)).Complete
        Interactive.World.plain (Sumcheck.rel (tableauConstraintPoly c A r) 0)
        Interactive.Accept 0 := by
  obtain ⟨A, hAmem, hA⟩ := (satisfiable_toCNF_iff_forall_eval_base_eq_zero (F := F) c).1 hsat
  refine ⟨A, hAmem, fun r => ⟨?_, Sumcheck.proof_complete d (tableauConstraintPoly c A r)
    fun v => (tableauConstraintPoly_degreeOf_le c hAmem r v).trans hd⟩⟩
  rw [Sumcheck.rel, partialSum_tableauConstraintPoly_eq]
  simp [hA, multilinearExtension]

/-- **Schwartz–Zippel + Sumcheck soundness**: when `SuccinctVerifier.toCNF c` is unsatisfiable, for
EVERY assignment polynomial `A : MvPolynomial (Fin L) F`:
1. at a uniformly random challenge `r : Fin (Q + c.size) → F`, the arithmetized Sumcheck sum
   vanishes with probability at most `(Q + c.size) / |F|`; and
2. for every `r` where the sum does not vanish, `Sumcheck.proof d (tableauConstraintPoly c A r)`
   is `((Q + c.size) * (d / |F|))`-sound against every interactive prover. -/
theorem sumcheck_sound_of_not_satisfiable {Q L : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (c : Circuit signature Q (3 * (L + 1)))
    (hunsat : ¬ (SuccinctVerifier.toCNF c).Satisfiable) (A : MvPolynomial (Fin L) F) {d : ℕ}
    (hd : ∀ r v, (tableauConstraintPoly c A r).degreeOf v ≤ d) :
    ((Finset.univ : Finset (Fin (Q + c.size) → F)).filter fun r =>
        Sumcheck.partialSum (tableauConstraintPoly c A r) Fin.elim0 = 0).card *
        Fintype.card F ≤ (Q + c.size) * Fintype.card F ^ (Q + c.size) ∧
      ∀ r : Fin (Q + c.size) → F,
        Sumcheck.partialSum (tableauConstraintPoly c A r) Fin.elim0 ≠ 0 →
        (Sumcheck.proof d (tableauConstraintPoly c A r)).verifier.Sound
          (oP := OracleSpec.empty) Interactive.World.plain
          (Interactive.language (Sumcheck.rel (tableauConstraintPoly c A r) 0)) Set.univ
          ((Q + c.size) * ((d : ℝ≥0∞) / Fintype.card F)) := by
  let E : MvPolynomial (Fin (Q + c.size)) F := multilinearExtension fun y =>
    MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A)
  have hE_ne : E ≠ 0 := by
    intro h0
    have hall : ∀ y : Fin (Q + c.size) → Bool,
        MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A) = 0 := by
      intro y
      have := congrArg (MvPolynomial.eval (bitPoint y)) h0
      simpa [E, eval_multilinearExtension] using this
    exact hunsat (satisfiable_toCNF_of_forall_eval_base_eq_zero c A hall)
  constructor
  · have hdeg : E.totalDegree ≤ Q + c.size :=
      (totalDegree_multilinearExtension_le (R := F) fun y : Fin (Q + c.size) → Bool =>
        MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A)).trans (by simp)
    have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hE_ne hdeg
    simpa only [E, partialSum_tableauConstraintPoly_eq] using hsz
  · intro r _
    simpa only [Nat.cast_add] using Sumcheck.proof_sound d (tableauConstraintPoly c A r) (hd r)

/-! ### Uniform polynomial-time verifier evaluation over `ZMod p` -/

/-- Modular multiplication `(x * y) % p`, totalized to `0` at `p = 0`. -/
def mulMod (p x y : ℕ) : ℕ :=
  if p = 0 then 0 else (x * y) % p

/-- At `p = 0`, `mulMod` evaluates to `0`. -/
@[simp]
theorem mulMod_zero_left (x y : ℕ) : mulMod 0 x y = 0 :=
  rfl

private theorem mulMod_le (p x y : ℕ) : mulMod p x y ≤ p := by
  unfold mulMod
  split_ifs with hp
  · omega
  · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le

private theorem natCast_mulMod {p : ℕ} (hp : 0 < p) (x y : ℕ) :
    ((mulMod p x y : ℕ) : ZMod p) = (x : ZMod p) * (y : ZMod p) := by
  rw [mulMod]
  simp only [Nat.ne_of_gt hp, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]

private theorem foldl_mulMod_eq {ι : Type} {p : ℕ} (hp : 0 < p) (f : ι → ℕ) (l : List ι)
    (init : ℕ) :
    ((l.foldl (fun prod a => mulMod p prod (f a)) init : ℕ) : ZMod p) =
      (init : ZMod p) * (l.map fun a => (f a : ZMod p)).prod := by
  rw [List.prod_eq_foldl, ← List.foldl_assoc (op := fun x y : ZMod p => x * y),
    mul_one, List.foldl_map]
  exact (List.foldl_hom (fun n : ℕ => (n : ZMod p))
    (fun n a => (natCast_mulMod hp n (f a)).symm)).symm

private theorem natCast_mod_eq {p : ℕ} (x : ℕ) : ((x % p : ℕ) : ZMod p) = (x : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Nat.mod_modEq x p)

private theorem natCast_complementMod {p : ℕ} (hp : 0 < p) (x : ℕ) :
    ((p + 1 - x % p : ℕ) : ZMod p) = 1 - (x : ZMod p) := by
  have hle : x % p ≤ p + 1 := (Nat.mod_lt x hp).le.trans (Nat.le_succ p)
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, natCast_mod_eq]

/-- Natural-number mod-`p` evaluation of a De Morgan gate operation, matching `opEvalField` in
`ZMod p` and bounded by `p` even at `p = 0`. -/
def opEvalMod (p : ℕ) : Op → ℕ → ℕ → ℕ
  | .const false, _, _ => 0
  | .const true, _, _ => if p = 0 then 0 else 1 % p
  | .not, a, _ => if p = 0 then 0 else (p + 1 - a % p) % p
  | .and, a, b => if p = 0 then 0 else (a * b) % p
  | .or, a, b => if p = 0 then 0 else (a + b + (p - (a * b) % p)) % p

/-- Multilinear bit-equality mod `p`, matching `eqBit` in `ZMod p`. -/
def eqBitMod (p u v : ℕ) : ℕ :=
  if p = 0 then 0 else (u * v + (p + 1 - u % p) * (p + 1 - v % p)) % p

/-- Multilinear literal-violation factor `s * (1 - v) + (1 - s) * v` mod `p`. -/
def evalLitUnsatMod (p s v : ℕ) : ℕ :=
  if p = 0 then 0 else (s * (p + 1 - v % p) + (p + 1 - s % p) * v) % p

@[simp] theorem natCast_opEvalMod {p : ℕ} (hp : 0 < p) (op : Op) (a b : ℕ) :
    ((opEvalMod p op a b : ℕ) : ZMod p) = opEvalField op (a : ZMod p) (b : ZMod p) := by
  have hp0 : p ≠ 0 := Nat.ne_of_gt hp
  cases op with
  | const v =>
    cases v
    · simp [opEvalMod, opEvalField, bitVal]
    · simp [opEvalMod, opEvalField, bitVal, hp0]
  | not =>
    simp only [opEvalMod, hp0, ↓reduceIte, opEvalField, natCast_mod_eq, natCast_complementMod hp]
  | and =>
    simp only [opEvalMod, hp0, ↓reduceIte, opEvalField, natCast_mod_eq, Nat.cast_mul]
  | or =>
    have hle : (a * b) % p ≤ p := (Nat.mod_lt (a * b) hp).le
    simp only [opEvalMod, hp0, ↓reduceIte, opEvalField]
    rw [natCast_mod_eq, Nat.cast_add, Nat.cast_add, Nat.cast_sub hle, natCast_mod_eq]
    push_cast
    simp [sub_eq_add_neg]

@[simp] theorem natCast_eqBitMod {p : ℕ} (hp : 0 < p) (u v : ℕ) :
    ((eqBitMod p u v : ℕ) : ZMod p) = eqBit (u : ZMod p) (v : ZMod p) := by
  simp only [eqBitMod, Nat.ne_of_gt hp, ↓reduceIte, eqBit, natCast_mod_eq, Nat.cast_add,
    Nat.cast_mul, natCast_complementMod hp]

@[simp] theorem natCast_evalLitUnsatMod {p : ℕ} (hp : 0 < p) (s v : ℕ) :
    ((evalLitUnsatMod p s v : ℕ) : ZMod p) =
      (s : ZMod p) * (1 - (v : ZMod p)) + (1 - (s : ZMod p)) * (v : ZMod p) := by
  simp only [evalLitUnsatMod, Nat.ne_of_gt hp, ↓reduceIte, natCast_mod_eq, Nat.cast_add,
    Nat.cast_mul, natCast_complementMod hp]

/-- Evaluate the product `gateTracePoly` mod `p` on wire residue vector `z : List ℕ`. -/
def evalGateTraceMod (p Q : ℕ) (z : List ℕ) (gates : List (Op × List ℕ)) : ℕ :=
  (gates.foldl (fun (acc : ℕ × ℕ) (g : Op × List ℕ) =>
    let a := z.getD (g.2.getD 0 0) 0
    let b := z.getD (g.2.getD 1 0) 0
    let w := z.getD (Q + acc.1) 0
    (acc.1 + 1, mulMod p acc.2 (eqBitMod p w (opEvalMod p g.1 a b))))
    (0, mulMod p 1 1)).2

/-- Evaluate the multilinear equality indicator `eqPoly r` at `z` mod `p`. -/
def eqCubeMod (p : ℕ) (rVec z : List ℕ) : ℕ :=
  (rVec.zip z).foldl (fun prod rz => mulMod p prod (eqBitMod p rz.1 rz.2)) (mulMod p 1 1)

/-- Evaluate the clause falsification product `clauseUnsatPoly` mod `p` given the wire residue
vector `z`, the three sign wire indices `signWires`, and the oracle values `litVals`. -/
def evalClauseUnsatMod (p : ℕ) (z signWires litVals : List ℕ) : ℕ :=
  (signWires.zip litVals).foldl
    (fun prod sl => mulMod p prod (evalLitUnsatMod p (z.getD sl.1 0) sl.2))
    (mulMod p 1 1)

/-- Evaluate the full verifier constraint `tableauConstraintPoly c A r` at `z` mod `p` given
circuit gates `gates`, challenge `rVec`, point `z`, sign output wires `signWires`, and three oracle
evaluations `litVals`. -/
def evalConstraintMod (p Q : ℕ) (gates : List (Op × List ℕ))
    (rVec z signWires litVals : List ℕ) : ℕ :=
  mulMod p (mulMod p (eqCubeMod p rVec z) (evalGateTraceMod p Q z gates))
    (evalClauseUnsatMod p z signWires litVals)

/-- `evalGateTraceMod` agrees with evaluating `gateTracePoly (ZMod p) c` in `ZMod p`. -/
theorem natCast_evalGateTraceMod {p Q M : ℕ} (hp : 0 < p) (c : Circuit signature Q M)
    (z : Fin (Q + c.size) → ℕ) :
    ((evalGateTraceMod p Q (List.ofFn z) c.code.1 : ℕ) : ZMod p) =
      MvPolynomial.eval (fun i => (z i : ZMod p)) (gateTracePoly (ZMod p) c) := by
  let step (acc : ℕ × ℕ) (g : Op × List ℕ) : ℕ × ℕ :=
    let a := (List.ofFn z).getD (g.2.getD 0 0) 0
    let b := (List.ofFn z).getD (g.2.getD 1 0) 0
    let w := (List.ofFn z).getD (Q + acc.1) 0
    (acc.1 + 1, mulMod p acc.2 (eqBitMod p w (opEvalMod p g.1 a b)))
  have hfold (n : ℕ) (hn : n ≤ c.code.1.length) :
      ((c.code.1.take n).foldl step (0, mulMod p 1 1)).1 = n ∧
      ((((c.code.1.take n).foldl step (0, mulMod p 1 1)).2 : ℕ) : ZMod p) =
        ∏ j : Fin n,
          let gate := c.code.1.getD j.val (.const false, [])
          eqBit (z ⟨Q + j.val, by have := c.length_code_fst; omega⟩ : ZMod p)
            (opEvalField gate.1
              (if h : gate.2.getD 0 0 < Q + c.size then (z ⟨gate.2.getD 0 0, h⟩ : ZMod p) else 0)
              (if h : gate.2.getD 1 0 < Q + c.size
                then (z ⟨gate.2.getD 1 0, h⟩ : ZMod p) else 0)) := by
    induction n with
    | zero =>
      refine ⟨rfl, ?_⟩
      simp [natCast_mulMod hp]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨?_, ?_⟩
      · change ((List.take n c.code.1).foldl step (0, mulMod p 1 1)).1 + 1 = n + 1
        rw [h1]
      · have hlen : c.size = c.code.1.length := c.length_code_fst.symm
        have hget : c.code.1[n]'(by omega) = c.code.1.getD n (.const false, []) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        change ((step ((List.take n c.code.1).foldl step (0, mulMod p 1 1)) c.code.1[n]).2 : ZMod p)
          = _
        simp only [step, h1, natCast_mulMod hp, h2]
        rw [Fin.prod_univ_castSucc]
        congr 1
        have hw : ((List.ofFn z).getD (Q + n) 0 : ZMod p) =
            (z ⟨Q + n, by omega⟩ : ZMod p) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            show Q + n < Q + c.size by omega, ↓reduceDIte, Option.getD_some]
        have hwire (u : ℕ) : ((List.ofFn z).getD u 0 : ZMod p) =
            if h : u < Q + c.size then (z ⟨u, h⟩ : ZMod p) else 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
          split_ifs with hu <;> simp
        rw [natCast_eqBitMod hp, hw, natCast_opEvalMod hp, hget, hwire, hwire]
        rfl
  obtain ⟨_, hdone⟩ := hfold c.code.1.length le_rfl
  rw [List.take_length] at hdone
  change ((List.foldl step (0, mulMod p 1 1) c.code.1).2 : ZMod p) = _
  refine hdone.trans ?_
  rw [gateTracePoly, map_prod]
  refine Fintype.prod_equiv (Fin.castOrderIso c.length_code_fst).toEquiv _ _ fun j => ?_
  simp only [map_eqBit, map_opEvalField, eval_X]
  have hval : ((Fin.castOrderIso c.length_code_fst).toEquiv j).val = j.val := rfl
  simp only [hval]
  congr 1
  congr 1 <;> (unfold wireX; split_ifs <;> simp)

private theorem natCast_foldl_mulMod_zip_ofFn {p N : ℕ} (hp : 0 < p) (f g : Fin N → ℕ)
    (k : ℕ × ℕ → ℕ) :
    ((((List.ofFn f).zip (List.ofFn g)).foldl (fun (prod : ℕ) xy => mulMod p prod (k xy))
        (mulMod p 1 1) : ℕ) : ZMod p) =
      ∏ i : Fin N, (k (f i, g i) : ZMod p) := by
  rw [Cslib.ForMathlib.List.zip_ofFn, foldl_mulMod_eq hp, natCast_mulMod hp]
  simp only [Nat.cast_one, mul_one, one_mul, List.map_ofFn, List.prod_ofFn]
  rfl

/-- `eqCubeMod` agrees with evaluating `eqPoly r` in `ZMod p`. -/
theorem natCast_eqCubeMod {p N : ℕ} (hp : 0 < p) (r z : Fin N → ℕ) :
    ((eqCubeMod p (List.ofFn r) (List.ofFn z) : ℕ) : ZMod p) =
      MvPolynomial.eval (fun i => (z i : ZMod p)) (eqPoly fun i => (r i : ZMod p)) := by
  rw [eqCubeMod, natCast_foldl_mulMod_zip_ofFn hp, eval_eqPoly]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [natCast_eqBitMod hp, eqBit]

/-- `evalClauseUnsatMod` agrees with evaluating `clauseUnsatPoly c A` in `ZMod p` when supplied
with the three oracle evaluations `val j = eval (addr_j(z)) A`. -/
theorem natCast_evalClauseUnsatMod {p Q L : ℕ} (hp : 0 < p)
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) (ZMod p))
    (z : Fin (Q + c.size) → ℕ) (val : Fin 3 → ℕ)
    (hval : ∀ r : Fin 3, (val r : ZMod p) =
      MvPolynomial.eval
        (fun i : Fin L =>
          (z ⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat, Wire.toNat_lt _⟩ : ZMod p))
        A) :
    ((evalClauseUnsatMod p (List.ofFn z)
        (List.ofFn fun r : Fin 3 => (c.outputs (SuccinctVerifier.signWire L r)).toNat)
        (List.ofFn val) : ℕ) : ZMod p) =
      MvPolynomial.eval (fun i => (z i : ZMod p)) (clauseUnsatPoly c A) := by
  rw [evalClauseUnsatMod, natCast_foldl_mulMod_zip_ofFn hp, clauseUnsatPoly, map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hs :
      ((List.ofFn z).getD (c.outputs (SuccinctVerifier.signWire L r)).toNat 0 : ZMod p) =
        (z ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat, Wire.toNat_lt _⟩ : ZMod p) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Wire.toNat_lt _, ↓reduceDIte,
      Option.getD_some]
  simp only [Function.comp_def, natCast_evalLitUnsatMod hp, hs, map_add, map_mul, map_sub,
    map_one, eval_X, eval_rename, hval r]

/-- `evalConstraintMod` agrees with evaluating `tableauConstraintPoly c A r` in `ZMod p`. -/
theorem natCast_evalConstraintMod {p Q L : ℕ} (hp : 0 < p)
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) (ZMod p))
    (r z : Fin (Q + c.size) → ℕ) (val : Fin 3 → ℕ)
    (hval : ∀ j : Fin 3, (val j : ZMod p) =
      MvPolynomial.eval
        (fun i : Fin L =>
          (z ⟨(c.outputs (SuccinctVerifier.addressWire L j i)).toNat, Wire.toNat_lt _⟩ : ZMod p))
        A) :
    ((evalConstraintMod p Q c.code.1 (List.ofFn r) (List.ofFn z)
        (List.ofFn fun j : Fin 3 => (c.outputs (SuccinctVerifier.signWire L j)).toNat)
        (List.ofFn val) : ℕ) : ZMod p) =
      MvPolynomial.eval (fun i => (z i : ZMod p))
        (tableauConstraintPoly c A fun i => (r i : ZMod p)) := by
  rw [evalConstraintMod, natCast_mulMod hp, natCast_mulMod hp, natCast_eqCubeMod hp,
    natCast_evalGateTraceMod hp, natCast_evalClauseUnsatMod hp c A z val hval,
    tableauConstraintPoly, map_mul, map_mul]

section EvalModPolyTime

@[local fun_prop]
private theorem computableInPolyTime_decide_eq_zero {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => decide (p a = 0)) enc encBool :=
  decide_eq' hp (const 0)

attribute [local fun_prop] binary_mod'

@[local fun_prop]
private theorem computableInPolyTime_mulMod {α : Type} {enc : α ↪ List Bool}
    {p x y : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => mulMod (p a) (x a) (y a)) enc encNat := by
  polytime [mulMod]

@[local fun_prop]
private theorem computableInPolyTime_opEvalMod {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} {op : α → Op} {x y : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hop : ComputableInPolyTime op enc encOp)
    (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => opEvalMod (p a) (op a) (x a) (y a)) enc encNat := by
  have _ : ComputableInPolyTime (fun a => (op a).toNat) enc encUnary :=
    (of_eq (f := Op.toNat) fun _ => rfl).comp hop
  refine (by polytime : ComputableInPolyTime (fun a =>
    if (op a).toNat = 0 then 0
    else if (op a).toNat = 1 then if p a = 0 then 0 else 1 % p a
    else if (op a).toNat = 2 then if p a = 0 then 0 else (p a + 1 - x a % p a) % p a
    else if (op a).toNat = 3 then if p a = 0 then 0 else (x a * y a) % p a
    else if p a = 0 then 0 else (x a + y a + (p a - (x a * y a) % p a)) % p a)
    enc encNat).of_enc_eq fun a => congrArg encNat ?_
  cases hop_a : op a with
  | const v => cases v <;> simp [opEvalMod, Op.toNat]
  | not => simp [opEvalMod, Op.toNat]
  | and => simp [opEvalMod, Op.toNat]
  | or => simp [opEvalMod, Op.toNat]

@[local fun_prop]
private theorem computableInPolyTime_eqBitMod {α : Type} {enc : α ↪ List Bool}
    {p u v : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => eqBitMod (p a) (u a) (v a)) enc encNat := by
  polytime [eqBitMod]

@[local fun_prop]
private theorem computableInPolyTime_evalLitUnsatMod {α : Type} {enc : α ↪ List Bool}
    {p s v : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hs : ComputableInPolyTime s enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => evalLitUnsatMod (p a) (s a) (v a)) enc encNat := by
  unfold evalLitUnsatMod
  exact ite_decide (by polytime) (const 0) (by polytime)

private theorem computableInPolyTime_foldlMulMod {γ α π : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encL : List α ↪ List Bool}
    {encP : π ↪ List Bool} [ListEncoding encA encL] [SizedListEncoding encA encL]
    {p : γ → ℕ} {par : γ → π} {list : γ → List α} {factor : π → α → ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hpar : ComputableInPolyTime par encIn encP)
    (hlist : ComputableInPolyTime list encIn encL)
    (hfac : ComputableInPolyTime (fun q : π × α => factor q.1 q.2) (encProd encP encA) encNat) :
    ComputableInPolyTime
      (fun x => (list x).foldl (fun prod el => mulMod (p x) prod (factor (par x) el))
        (mulMod (p x) 1 1))
      encIn encNat :=
  (foldlWith_spec (encA := encA) (par := fun x => (p x, par x))
    (step := fun (q : ℕ × π) prod el => mulMod q.1 prod (factor q.2 el))
    (by polytime) hlist (by polytime) (by polytime)
    (fun x _ prod => prod ≤ p x)
    (fun x => mulMod_le (p x) 1 1)
    (fun x _ _ _ _ _ => mulMod_le (p x) _ _)
    hp.polyBounded_length
    (fun x _ prod _ hle => length_encNat_mono hle)).1

/-- `eqCubeMod` is computable in polynomial time over growing binary modulus `p`, `rVec`, and
`z`. -/
@[fun_prop]
theorem computableInPolyTime_eqCubeMod {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} {rVec z : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hr : ComputableInPolyTime rVec enc (encList encNat))
    (hz : ComputableInPolyTime z enc (encList encNat)) :
    ComputableInPolyTime (fun a => eqCubeMod (p a) (rVec a) (z a)) enc encNat :=
  computableInPolyTime_foldlMulMod (encA := encProd encNat encNat)
    (encL := encList (encProd encNat encNat)) (encP := encNat)
    (factor := fun (p : ℕ) (rz : ℕ × ℕ) => eqBitMod p rz.1 rz.2)
    hp hp (by polytime) (by polytime)

/-- `evalClauseUnsatMod` is computable in polynomial time over growing binary modulus `p`. -/
@[fun_prop]
theorem computableInPolyTime_evalClauseUnsatMod {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} {z signWires litVals : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hz : ComputableInPolyTime z enc (encList encNat))
    (hsign : ComputableInPolyTime signWires enc (encList encNat))
    (hlit : ComputableInPolyTime litVals enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => evalClauseUnsatMod (p a) (z a) (signWires a) (litVals a)) enc encNat :=
  computableInPolyTime_foldlMulMod (encA := encProd encNat encNat)
    (encL := encList (encProd encNat encNat)) (encP := encProd encNat (encList encNat))
    (factor := fun (q : ℕ × List ℕ) (sl : ℕ × ℕ) =>
      evalLitUnsatMod q.1 (q.2.getD sl.1 0) sl.2)
    hp (hp.prod hz) (by polytime)
      (computableInPolyTime_evalLitUnsatMod (by polytime)
        (listGetD_binary 0 (by polytime) (by polytime)) (by polytime))

/-- `evalGateTraceMod` is computable in polynomial time uniformly over growing binary modulus
`p`, binary circuit input count `Q`, residue vector `z`, and raw De Morgan code `gates`. -/
@[fun_prop]
theorem computableInPolyTime_evalGateTraceMod {α : Type} {enc : α ↪ List Bool}
    {p Q : α → ℕ} {z : α → List ℕ} {gates : α → List (Op × List ℕ)}
    (hp : ComputableInPolyTime p enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hz : ComputableInPolyTime z enc (encList encNat))
    (hgates : ComputableInPolyTime gates enc (encList encGate)) :
    ComputableInPolyTime (fun a => evalGateTraceMod (p a) (Q a) (z a) (gates a)) enc encNat := by
  let stepFn (par : ℕ × ℕ × List ℕ) (acc : ℕ × ℕ) (g : Op × List ℕ) : ℕ × ℕ :=
    let a := par.2.2.getD (g.2.getD 0 0) 0
    let b := par.2.2.getD (g.2.getD 1 0) 0
    let w := par.2.2.getD (par.2.1 + acc.1) 0
    (acc.1 + 1, mulMod par.1 acc.2 (eqBitMod par.1 w (opEvalMod par.1 g.1 a b)))
  have hbound : PolyBounded (fun x => (enc x).length)
      (fun x => 2 * (encList encGate (gates x)).length + 1 + (encNat (p x)).length) :=
    (by polytime : ComputableInPolyTime
      (fun x => 2 * (encList encGate (gates x)).length + 1 + (encNat (p x)).length)
      enc encUnary).polyBounded
  let encArg := encProd (encProd (encProd encNat (encProd encNat (encList encNat)))
    (encProd encUnary encNat)) encGate
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × ℕ × List ℕ) × (ℕ × ℕ)) × (Op × List ℕ) => stepFn r.1.1 r.1.2 r.2)
      encArg (encProd encUnary encNat) := by
    have hz_r : ComputableInPolyTime
        (fun r : ((ℕ × ℕ × List ℕ) × (ℕ × ℕ)) × (Op × List ℕ) => r.1.1.2.2)
        encArg (encList encNat) := by polytime
    have hwires : ComputableInPolyTime
        (fun r : ((ℕ × ℕ × List ℕ) × (ℕ × ℕ)) × (Op × List ℕ) => r.2.2)
        encArg (encList encNat) := by polytime
    have ha := listGetD_binary (encA := encNat) 0 hz_r
      (listGetDWithInput (encA := encNat) hwires (const 0) 0)
    have hb := listGetD_binary (encA := encNat) 0 hz_r
      (listGetDWithInput (encA := encNat) hwires (const 1) 0)
    have hw := listGetD_binary (encA := encNat) 0 hz_r
      (by polytime : ComputableInPolyTime
        (fun r : ((ℕ × ℕ × List ℕ) × (ℕ × ℕ)) × (Op × List ℕ) => r.1.1.2.1 + r.1.2.1)
        encArg encNat)
    exact prod (by polytime) (computableInPolyTime_mulMod (by polytime) (by polytime)
      (computableInPolyTime_eqBitMod (by polytime) hw
        (computableInPolyTime_opEvalMod (by polytime) (by polytime) ha hb)))
  exact (foldlWith_spec (par := fun x => (p x, Q x, z x)) (step := stepFn)
    (encP := encProd encNat (encProd encNat (encList encNat)))
    (encB := encProd encUnary encNat)
    (by polytime) hgates (by polytime) hstep
    (fun x consumed acc => acc.1 = consumed.length ∧ acc.2 ≤ p x)
    (fun x => ⟨rfl, mulMod_le (p x) 1 1⟩)
    (fun x consumed acc g _ ⟨h1, _⟩ => ⟨by simp [stepFn, h1], mulMod_le (p x) _ _⟩)
    hbound
    (fun x consumed acc hpref ⟨h1, h2⟩ => by
      have hlen1 : acc.1 ≤ (encList encGate (gates x)).length :=
        h1 ▸ hpref.length_le.trans (SizedListEncoding.length_le (encA := encGate) (gates x))
      have hlen2 : (encNat acc.2).length ≤ (encNat (p x)).length := length_encNat_mono h2
      enc_len)).1.snd'

/-- **Uniform polynomial-time verifier evaluation of `tableauConstraintPoly`**: evaluates
`eqPoly * gateTracePoly * clauseUnsatPoly` mod `p` from
`(p, Q, gates, rVec, z, signWires, litVals)` in time polynomial in their binary lengths. -/
@[fun_prop]
theorem computableInPolyTime_evalConstraintMod {α : Type} {enc : α ↪ List Bool}
    {p Q : α → ℕ} {gates : α → List (Op × List ℕ)} {rVec z signWires litVals : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hgates : ComputableInPolyTime gates enc (encList encGate))
    (hr : ComputableInPolyTime rVec enc (encList encNat))
    (hz : ComputableInPolyTime z enc (encList encNat))
    (hsign : ComputableInPolyTime signWires enc (encList encNat))
    (hlit : ComputableInPolyTime litVals enc (encList encNat)) :
    ComputableInPolyTime
      (fun a =>
        evalConstraintMod (p a) (Q a) (gates a) (rVec a) (z a) (signWires a) (litVals a))
      enc encNat := by
  polytime [evalConstraintMod]

end EvalModPolyTime

end AlgebraicArith

end Cslib.Complexity.MIP
