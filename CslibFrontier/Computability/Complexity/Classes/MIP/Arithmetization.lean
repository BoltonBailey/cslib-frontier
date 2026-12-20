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
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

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
  obtain ⟨C, ⟨k, State, hfin, tm, htm⟩, -⟩ :=
    MultiTapePTM.computableInO_decide_runClosedCoins (enc := enc) ntm.choiceTable
  let hF : Fintype State := Fintype.ofFinite State
  let hD : DecidableEq State := Classical.decEq State
  let M : ℕ := Nat.card (Turing.Action m Bool State₀)
  let n : α → ℕ := fun a => 2 * (enc a).length + 1 + M * (c₁ * 2 ^ (enc a).length ^ d + c₂)
  let T : α → ℕ := fun a => C * (n a + 1) + n a + 1
  have hT_pt : ComputableInPolyTime T enc encNat := by polytime [T, n]
  refine ⟨k, State, hF, hD, tm, n, T, by polytime [n], hT_pt, by
    simpa only [colBits, timeBits, ← length_encNat_eq_size] using
      (by polytime : ComputableInPolyTime (fun a => 2 * T a) enc encNat).polyBounded_length.add
        hT_pt.polyBounded_length, fun a => ?_⟩
  have hn_len : (delimit (enc a)).length ≤ n a := by enc_len [n]
  have hn_T : n a < 2 * T a := by simp only [T]; omega
  refine ⟨hn_len, hn_T, ?_⟩
  rw [@Tableau.satisfiable_succinctCNF_iff k State hF hD tm (n a) (T a) hn_T
    (delimit (enc a)) hn_len, hdec.mem_iff_exists_checkChoices le_rfl]
  refine ⟨fun ⟨w, hw, hcheck⟩ => ?_, fun ⟨y, hy, ⟨w, hpre⟩, hout⟩ => ?_⟩
  · exact ⟨delimit (enc a) ++ w, by simp only [n, M, List.length_append, length_delimit, hw],
      List.prefix_append _ _, by
        rw [show delimit (enc a) ++ w = encProd enc encBits (a, w) from rfl,
          ((htm (a, w)).runFrom_of_le (J := T a) (by enc_len [T, n, M, hw])).2]
        exact congrArg (OutView.ofList ∘ encBool) hcheck⟩
  · subst hpre
    have hw : w.length = M * (c₁ * 2 ^ (enc a).length ^ d + c₂) := by enc_len [n] at hy
    rw [show delimit (enc a) ++ w = encProd enc encBits (a, w) from rfl,
      ((htm (a, w)).runFrom_of_le (J := T a) (by enc_len [T, n, hw])).2] at hout
    exact ⟨w, hw, OutView.one.inj hout⟩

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
      encDecoderArg encUnary := binary_size.comp (by polytime)
  let P (a : DecoderArg) := s + colBits a.2.2 + timeBits a.2.2
  let N (a : DecoderArg) := 4 + P a
  let base (a : DecoderArg) := Decoder.treeBase (N a) (P a)
  let depth (a : DecoderArg) := Nat.size a.1.length
  have hchains : ComputableInPolyTime (fun a : DecoderArg =>
      (List.range 14).flatMap fun j => (List.range (P a)).map
        (Decoder.chainGate (N a) (P a) j
          (Decoder.chain s (colBits a.2.2) (timeBits a.2.2) a.1.length a.2.1 a.2.2 j)))
      encDecoderArg (encList encGate) :=
    flatMapConst (List.range 14) fun j _ => by
      obtain ⟨hK, hgt, hinit, hoff, hwidth⟩ := computableInPolyTime_chainFields s j
      have handOr : ComputableInPolyTime Decoder.andOr encBool encOp := of_finite _
      have htest : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
          (Decoder.chain s (colBits p.1.2.2) (timeBits p.1.2.2) p.1.1.length p.1.2.1
            p.1.2.2 j).K.testBit p.2)
          (encProd encDecoderArg encUnary) encBool := binary_testBit (hK.comp (fst _ _)) (snd _ _)
      have hlt : ComputableInPolyTime (fun p : DecoderArg × ℕ => decide (p.2 < (Decoder.chain s
          (colBits p.1.2.2) (timeBits p.1.2.2) p.1.1.length p.1.2.1 p.1.2.2 j).width))
          (encProd encDecoderArg encUnary) encBool :=
        binary_lt' (by polytime) (hwidth.comp (fst _ _))
      polytime [Decoder.chainGate, Decoder.chainBase, N, P]
  have htree : ComputableInPolyTime (fun a : DecoderArg =>
      Decoder.treeGates (N a) (base a) (depth a)) encDecoderArg (encList encGate) := by
    let treeBounded (a : DecoderArg) : List (Op × List ℕ) :=
      (List.range (depth a + 1)).flatMap fun ℓ =>
        (List.range (min (2 * a.1.length + 1) (2 ^ ℓ))).map (Decoder.treeGate (N a) (base a) ℓ)
    have hteq (a : DecoderArg) : Decoder.treeGates (N a) (base a) (depth a) = treeBounded a :=
      List.flatMap_congr fun ℓ hℓ => by
        rw [min_eq_right ((Nat.pow_le_pow_right (by decide)
          (Nat.le_of_lt_succ (List.mem_range.1 hℓ))).trans (Nat.two_pow_size_le a.1.length))]
    rw [funext hteq]
    have hmin : ComputableInPolyTime
        (fun p : DecoderArg × ℕ => min (2 * p.1.1.length + 1) (2 ^ p.2))
        (encProd encDecoderArg encUnary) encUnary := binary_min_unary' (by polytime) (by polytime)
    have hbit : ComputableInPolyTime (fun q : (DecoderArg × ℕ) × ℕ => q.2.testBit (q.1.2 - 1))
        (encProd (encProd encDecoderArg encUnary) encUnary) encBool :=
      binary_testBit (by polytime) (by polytime)
    polytime [treeBounded, Decoder.treeGate, base, Decoder.treeBase, Decoder.chainBase, N, P, depth]
  have hor : ComputableInPolyTime (fun a : DecoderArg => (List.range a.1.length).map
      (Decoder.orGate (N a) (base a) (depth a) (Decoder.orBase (N a) (P a) (depth a)) a.1))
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
  let pos (p : DecoderArg × ℕ) := p.2 % (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1)
  have hsz : ComputableInPolyTime (fun p : DecoderArg × ℕ => Nat.size p.1.1.length)
      encP encUnary := binary_size.comp (by polytime)
  have hb1 : ComputableInPolyTime
      (fun p : DecoderArg × ℕ => (2 * p.1.2.2).testBit (pos p - 2 - s)) encP encBool :=
    binary_testBit (by polytime) (by polytime)
  have hb2 : ComputableInPolyTime (fun p : DecoderArg × ℕ =>
      p.1.2.2.testBit (pos p - 2 - s - colBits p.1.2.2)) encP encBool :=
    binary_testBit (by polytime) (by polytime)
  have haW := (computableInPolyTime_aWidth s).comp (fst encDecoderArg encUnary)
  have hmid (f : DecoderArg × ℕ → ℕ) (hf : ComputableInPolyTime f encP encUnary) :
      ComputableInPolyTime (fun p : DecoderArg × ℕ => Decoder.aWidth s (colBits p.1.2.2)
        (timeBits p.1.2.2) p.1.1 p.1.2.1 p.1.2.2 +
        p.2 / (2 + (s + colBits p.1.2.2 + timeBits p.1.2.2) + 1) * (13 + s) + f p)
        encP encNat := unary_to_binary.comp (by polytime)
  have huW : ComputableInPolyTime (fun p : DecoderArg × ℕ => Decoder.uWire s (colBits p.1.2.2)
      (timeBits p.1.2.2) p.1.2.2 (pos p - 2) ((j.val - 1) / 3)) encP encNat := by
    polytime [Decoder.uWire, Decoder.bitW, Decoder.constW, pos]
  have hvW : ComputableInPolyTime (fun p : DecoderArg × ℕ => Decoder.vWire s (colBits p.1.2.2)
      (timeBits p.1.2.2) (pos p - 2) ((j.val - 1) / 3)) encP encNat := by
    polytime [Decoder.vWire, Decoder.chainW, Decoder.chainBase, pos]
  have hlook : ComputableInPolyTime (fun p : DecoderArg × ℕ => Decoder.lookW s (colBits p.1.2.2)
      (timeBits p.1.2.2) p.1.1) encP encNat := by
    polytime [Decoder.lookW, Decoder.orBase, Decoder.treeBase, Decoder.chainBase]
  unfold Decoder.wireNat
  refine ite_decide (by polytime)
    (ite_decide (const (decide (j.val = 0))) (hmid pos (by polytime [pos])) (by polytime))
    (ite_decide (by polytime)
      (ite_decide (const (decide (j.val = 0)))
        (ite_decide (by polytime) (hmid pos (by polytime [pos])) (by polytime))
        (ite_decide (const (decide ((j.val - 1) % 3 = 0))) (hmid _ (const _))
          (ite_decide (const (decide ((j.val - 1) % 3 = 1))) (by polytime) (by polytime))))
      (ite_decide (const (decide (j.val = 0))) (hmid _ (const _))
        (ite_decide (const (decide (j.val = 1))) (hmid _ (const _))
          (ite_decide (const (decide (j.val = 2))) (by polytime) (by polytime)))))

/-- **Uniform polynomial-time construction of the succinct tableau decoder**: for every multi-tape
machine `tm`, `Tableau.Decoder.decoderCode tm (x, n, T)` is computable in polynomial time in
`x.length + (encNat n).length + (encNat T).length` (`O(|x| + log n + log T)`), without expanding
exponentially large runs or CNFs [Williams, Theorem 6.1][Williams2010]. -/
theorem computableInPolyTime_decoderCode {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (Decoder.decoderCode tm)
      (encProd encBits (encProd encNat encNat)) encCode := by
  change ComputableInPolyTime (Decoder.decoderCode tm) encDecoderArg encCode
  have hclause : ComputableInPolyTime (fun a : DecoderArg =>
      4 + (slotBits k State + colBits a.2.2 + timeBits a.2.2)) encDecoderArg encNat := by polytime
  let aW (a : DecoderArg) :=
    Decoder.aWidth (slotBits k State) (colBits a.2.2) (timeBits a.2.2) a.1 a.2.1 a.2.2
  have haW : ComputableInPolyTime aW encDecoderArg encUnary :=
    computableInPolyTime_aWidth (slotBits k State)
  have haWB : ComputableInPolyTime aW encDecoderArg encNat := unary_to_binary.comp haW
  have haRange : ComputableInPolyTime (fun a => List.range (aW a)) encDecoderArg (encList encNat) :=
    (mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true)
      (range.comp haW)).of_enc_eq fun _ => congrArg (encList encNat) (by simp)
  have hkeys : ComputableInPolyTime (fun a : DecoderArg =>
      (([] : List (Op × List ℕ)), (List.range (4 + slotBits k State + 14)).map
        (Decoder.keyWire (slotBits k State) (colBits a.2.2) (timeBits a.2.2))))
      encDecoderArg encCode :=
    (const []).prod (mapConst (List.range (4 + slotBits k State + 14)) fun _ _ => by
      polytime [Decoder.keyWire, Decoder.chainBase])
  have hmid := computableInPolyTime_compCode hclause
    (computableInPolyTime_appendCode haWB ((const []).prod haRange)
      (computableInPolyTime_compCode haWB (const (Decoder.tableCircuit tm).code) hkeys))
    ((computableInPolyTime_fieldGates (slotBits k State)).prod haRange)
  have hout := computableInPolyTime_appendCodes
    (binary_add' haWB (const (3 * (13 + slotBits k State))))
    (mapWithInput (list := fun a : DecoderArg =>
        List.range (3 * (2 + (slotBits k State + colBits a.2.2 + timeBits a.2.2) + 1)))
      (f := fun (a : DecoderArg) o => formulaCode (aW a + 3 * (13 + slotBits k State))
        Decoder.outTemplate (fun j => Decoder.wireNat (slotBits k State) (colBits a.2.2)
          (timeBits a.2.2) a.1 a.2.1 a.2.2 o j))
      (by polytime) (computableInPolyTime_formulaCode Decoder.outTemplate
        (binary_add' (haWB.comp (fst _ _)) (const (3 * (13 + slotBits k State))))
        (computableInPolyTime_wireNat (slotBits k State))))
  exact (computableInPolyTime_compCode hclause hout hmid).of_enc_eq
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
  have hdec := @computableInPolyTime_decoderCode k State hfin hdecEq tm
  exact ⟨k, State, hfin, hdecEq, tm, n, T, by polytime,
    by polytime [Tableau.clauseBits], by polytime [Tableau.labelBits], fun a =>
    let ⟨hle, hlt, hsat⟩ := hmem a
    ⟨hle, hlt, hsat,
      @Decoder.exists_decoder k State hfin hdecEq tm (delimit (enc a)) (n a) (T a) hlt hle⟩⟩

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
  | _ => cases a <;> cases b <;> simp [opEvalField, Op.value, bitVal]

@[simp] theorem map_opEvalField {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (op : Op) (a b : R) :
    φ (opEvalField op a b) = opEvalField op (φ a) (φ b) := by
  cases op with
  | const v => cases v <;> simp [opEvalField, bitVal]
  | _ => simp [opEvalField]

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

/-- Total degree of `gateTracePoly R c` is at most `3 * c.size`. -/
theorem gateTracePoly_totalDegree_le {Q M : ℕ} (R : Type*) [CommRing R]
    (c : Circuit signature Q M) :
    (gateTracePoly R c).totalDegree ≤ 3 * c.size := by
  have hX (i : Fin (Q + c.size)) : (X i : MvPolynomial _ R).totalDegree ≤ 1 :=
    (totalDegree_monomial_le _ _).trans (by simp)
  have hwire (w : ℕ) : (wireX (R := R) (Q + c.size) w).totalDegree ≤ 1 := by
    unfold wireX
    split_ifs <;> simp [hX]
  have hsub {p : MvPolynomial (Fin (Q + c.size)) R} {k} (hp : p.totalDegree ≤ k) :
      (1 - p).totalDegree ≤ k := (totalDegree_sub _ _).trans (max_le (by simp) hp)
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 3 fun j _ => ?_).trans (by simp [Nat.mul_comm]))
  set g := c.code.1.getD j.val (.const false, [])
  set a := wireX (R := R) (Q + c.size) (g.2.getD 0 0)
  set b := wireX (R := R) (Q + c.size) (g.2.getD 1 0)
  change (eqBit (X ⟨Q + j.val, by omega⟩) (opEvalField g.1 a b)).totalDegree ≤ 3
  have ha : a.totalDegree ≤ 1 := hwire _
  have hb : b.totalDegree ≤ 1 := hwire _
  have hw := hX ⟨Q + j.val, by omega⟩
  have hg : (opEvalField g.1 a b).totalDegree ≤ 2 := by
    cases g.1 with
    | const v => cases v <;> simp [opEvalField, bitVal]
    | not => exact hsub (by omega)
    | and => exact (totalDegree_mul _ _).trans (by omega)
    | or => exact (totalDegree_sub _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le (by omega) (by omega)))
        ((totalDegree_mul _ _).trans (by omega)))
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by omega))
    ((totalDegree_mul _ _).trans (Nat.add_le_add (hsub hw) (hsub hg))))

/-- If `A ∈ restrictDegree (Fin L) R 1`, then
`(clauseUnsatPoly c A).totalDegree ≤ 3 * (L + 1)`. -/
theorem clauseUnsatPoly_totalDegree_le {Q L : ℕ} {R : Type*} [CommRing R]
    (c : Circuit signature Q (3 * (L + 1))) {A : MvPolynomial (Fin L) R}
    (hA : A ∈ restrictDegree (Fin L) R 1) :
    (clauseUnsatPoly c A).totalDegree ≤ 3 * (L + 1) := by
  have hAtot : A.totalDegree ≤ L := Finset.sup_le fun s hs => by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum fun i _ => (mem_restrictDegree _ _ 1).mp hA s hs i).trans (by simp)
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (L + 1) fun r _ => ?_).trans (by simp))
  dsimp only
  have hval := (totalDegree_rename_le
    (fun i : Fin L => (⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat, Wire.toNat_lt _⟩ :
      Fin (Q + c.size))) A).trans hAtot
  have hsign : (X ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat, Wire.toNat_lt _⟩ :
      MvPolynomial (Fin (Q + c.size)) R).totalDegree ≤ 1 :=
    (totalDegree_monomial_le _ _).trans (by simp)
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans ((Nat.add_le_add hsign
      ((totalDegree_sub _ _).trans (max_le (by simp) hval))).trans_eq (Nat.add_comm 1 L)))
    ((totalDegree_mul _ _).trans ((Nat.add_le_add
      ((totalDegree_sub _ _).trans (max_le (by simp) hsign)) hval).trans_eq (Nat.add_comm 1 L))))

/-- Individual degree bound on `tableauConstraintPoly c A r`: every variable has degree at most
`1 + 3 * c.size + 3 * (L + 1)`, polynomial in instance length for succinct `NEXP` decoders. -/
theorem tableauConstraintPoly_degreeOf_le {Q L : ℕ} {R : Type*} [CommRing R]
    (c : Circuit signature Q (3 * (L + 1))) {A : MvPolynomial (Fin L) R}
    (hA : A ∈ restrictDegree (Fin L) R 1) (r : Fin (Q + c.size) → R)
    (v : Fin (Q + c.size)) :
    (tableauConstraintPoly c A r).degreeOf v ≤ 1 + 3 * c.size + 3 * (L + 1) := by
  have h1 := degreeOf_eqPoly_le_one r v
  have h2 := (degreeOf_le_totalDegree (gateTracePoly R c) v).trans
    (gateTracePoly_totalDegree_le R c)
  have h3 := (degreeOf_le_totalDegree (clauseUnsatPoly c A) v).trans
    (clauseUnsatPoly_totalDegree_le c hA)
  have h12 := degreeOf_mul_le v (eqPoly r) (gateTracePoly R c)
  exact (degreeOf_mul_le v _ _).trans (by omega)

/-! ### Boolean soundness and completeness -/

private theorem finAppend_eq_getD_evalCode {Q M : ℕ} (c : Circuit signature Q M)
    (idx : Fin Q → Bool) (w : Fin c.size → Bool) {bound u : ℕ} (hbu : bound ≤ c.size)
    (hu : u < Q + bound)
    (hagree : ∀ k : ℕ, (hk : k < bound) →
      w ⟨k, hk.trans_le hbu⟩ =
        (evalCode interpretation false (List.ofFn idx) c.code.1).getD (Q + k) false) :
    Fin.append idx w ⟨u, by omega⟩ =
      (evalCode interpretation false (List.ofFn idx) c.code.1).getD u false := by
  by_cases huQ : u < Q
  · rw [show (⟨u, by omega⟩ : Fin (Q + c.size)) = Fin.castAdd c.size ⟨u, huQ⟩ from rfl,
      Fin.append_left, getD_evalCode_of_lt _ _ _ _ (by simp [huQ])]
    simp [huQ]
  · rw [show (⟨u, by omega⟩ : Fin (Q + c.size)) = Fin.natAdd Q ⟨u - Q, by omega⟩ from
        Fin.ext (by simp only [Fin.val_natAdd]; omega), Fin.append_right,
      hagree (u - Q) (by omega), show Q + (u - Q) = u by omega]

/-- On a Boolean input `(idx, w) ∈ {0, 1}^{Q + c.size}`, `gateTracePoly R c` equals `1` if `w` is
the exact wire-by-wire evaluation trace of `c` on `idx`, and `0` otherwise. -/
theorem eval_gateTracePoly_bitPoint {Q M : ℕ} (R : Type*) [CommRing R]
    (c : Circuit signature Q M) (idx : Fin Q → Bool) (w : Fin c.size → Bool) :
    MvPolynomial.eval (bitPoint (Fin.append idx w)) (gateTracePoly R c) =
      if (∀ j : Fin c.size,
        w j = (evalCode interpretation false (List.ofFn idx) c.code.1).getD (Q + j.val) false)
      then 1 else 0 := by
  classical
  have hwf : Program.IsCodeFrom signature Q 0 c.code.1 :=
    (Circuit.isSome_ofCode_iff.1 (by simp : (Circuit.ofCode (σ := signature) Q M c.code).isSome)).1
  set trace := evalCode interpretation false (List.ofFn idx) c.code.1
  have hwj (j : Fin c.size) :
      MvPolynomial.eval (bitPoint (Fin.append idx w))
        (X ⟨Q + j.val, by omega⟩ : MvPolynomial (Fin (Q + c.size)) R) = bitVal R (w j) :=
    (eval_X (Fin.natAdd Q j)).trans (congrArg (bitVal R) (Fin.append_right idx w j))
  have heval_gate (j : Fin c.size)
      (hagree : ∀ k : ℕ, (hk : k < j.val) → w ⟨k, by omega⟩ = trace.getD (Q + k) false) :
      MvPolynomial.eval (bitPoint (Fin.append idx w))
        (opEvalField (c.code.1.getD j.val (.const false, [])).1
          (wireX (R := R) (Q + c.size) ((c.code.1.getD j.val (.const false, [])).2.getD 0 0))
          (wireX (R := R) (Q + c.size) ((c.code.1.getD j.val (.const false, [])).2.getD 1 0))) =
        bitVal R (trace.getD (Q + j.val) false) := by
    have hj : j.val < c.code.1.length := c.length_code_fst.symm ▸ j.isLt
    have htrace_gate : trace.getD (Q + j.val) false = (c.code.1[j.val]'hj).1.value
        (trace.getD ((c.code.1[j.val]'hj).2.getD 0 0) false)
        (trace.getD ((c.code.1[j.val]'hj).2.getD 1 0) false) := by
      have hg := getD_evalCode interpretation false (List.ofFn idx)
        (by simpa [List.length_ofFn] using hwf) (List.getElem?_eq_getElem hj)
      rw [List.length_ofFn] at hg
      rw [hg, interpretation_eq_value _ (hwf.getElem j.val hj).1 _ false]
    have hstep (k : ℕ) (hk : k < signature.Arity (c.code.1[j.val]'hj).1) :
        MvPolynomial.eval (bitPoint (Fin.append idx w))
          (wireX (R := R) (Q + c.size) ((c.code.1[j.val]'hj).2.getD k 0)) =
          bitVal R (trace.getD ((c.code.1[j.val]'hj).2.getD k 0) false) := by
      have hlen : k < (c.code.1[j.val]'hj).2.length := (hwf.getElem j.val hj).1 ▸ hk
      have hu : (c.code.1[j.val]'hj).2.getD k 0 < Q + j.val := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] using
          (hwf.getElem j.val hj).2 _ (List.getElem_mem hlen)
      simp only [wireX, show (c.code.1[j.val]'hj).2.getD k 0 < Q + c.size by omega, ↓reduceDIte,
        eval_X, bitPoint, finAppend_eq_getD_evalCode c idx w j.isLt.le hu hagree, trace]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      htrace_gate, map_opEvalField]
    cases hop : (c.code.1[j.val]'hj).1 with
    | const v => cases v <;> simp [opEvalField, Op.value, bitVal]
    | not =>
      rw [hstep 0 (by simp [hop])]
      cases trace.getD ((c.code.1[j.val]'hj).2.getD 0 0) false <;>
        simp [opEvalField, Op.value, bitVal]
    | and | or => rw [hstep 0 (by simp [hop]), hstep 1 (by simp [hop]), opEvalField_bitVal]
  rw [gateTracePoly, map_prod]
  split_ifs with hfull
  · refine Finset.prod_eq_one fun j _ => ?_
    simp only [map_eqBit, hwj, heval_gate j fun k hk => hfull ⟨k, by omega⟩, hfull j, eqBit_bitVal,
      ↓reduceIte]
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 hfull
    have hex : ∃ n : ℕ, ∃ hn : n < c.size, w ⟨n, hn⟩ ≠ trace.getD (Q + n) false :=
      ⟨j.val, j.isLt, hj⟩
    obtain ⟨hj0_lt, hj0_ne⟩ := Nat.find_spec hex
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨Nat.find hex, hj0_lt⟩ : Fin c.size)) ?_
    rw [map_eqBit, hwj,
      heval_gate _ fun k hk => not_not.1 fun hne => Nat.find_min hex hk ⟨by omega, hne⟩,
      eqBit_bitVal, ite_eq_right fun h => absurd h hj0_ne]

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
      Fin.append idx w ⟨(c.outputs u).toNat, Wire.toNat_lt _⟩ = c.eval interpretation idx u := by
    rw [c.eval_eq_evalOutput idx u, evalOutput]
    exact finAppend_eq_getD_evalCode c idx w le_rfl (Wire.toNat_lt _) fun k hk => hw ⟨k, hk⟩
  rw [clauseUnsatPoly, map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [map_add, map_mul, map_sub, map_one, eval_X, eval_rename, bitPoint,
    Function.comp_def, hwire]
  unfold bitPoint
  cases c.eval interpretation idx (SuccinctVerifier.signWire L r) <;> simp [bitVal]

private theorem satisfiable_toCNF_of_forall_eval_base_eq_zero {Q L : ℕ} {F : Type*} [Field F]
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) F)
    (hA : ∀ y : Fin (Q + c.size) → Bool,
      MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A) = 0) :
    (SuccinctVerifier.toCNF c).Satisfiable := by
  classical
  refine ⟨fun b => decide (MvPolynomial.eval (bitPoint b) A = 1),
    (SuccinctVerifier.eval_toCNF_eq_true_iff _ _).2 fun idx =>
      (SuccinctVerifier.eval_clause_eq_true_iff _ _ _).2 ?_⟩
  have h0 := hA (Fin.append idx fun j =>
    (evalCode interpretation false (List.ofFn idx) c.code.1).getD (Q + j.val) false)
  simp only [map_mul, eval_gateTracePoly_bitPoint, implies_true, ↓reduceIte, one_mul,
    eval_clauseUnsatPoly_trace c A idx (fun _ => rfl), Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and] at h0
  obtain ⟨r, hr0⟩ := h0
  refine ⟨r, ?_⟩
  cases hs : c.eval interpretation idx (SuccinctVerifier.signWire L r)
  · simp_all
  · simp [(sub_eq_zero.1 (by simpa [hs] using hr0)).symm]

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
  refine ⟨fun ⟨σ, hσ⟩ => ⟨multilinearExtension fun b => bitVal F (σ b),
    multilinearExtension_mem_restrictDegree _, fun y => ?_⟩,
    fun ⟨A, _, hA⟩ => satisfiable_toCNF_of_forall_eval_base_eq_zero c A hA⟩
  obtain ⟨⟨idx, w⟩, rfl⟩ := (Fin.appendEquiv Q c.size).surjective y
  rw [show (Fin.appendEquiv Q c.size) (idx, w) = Fin.append idx w from
      funext (Fin.appendEquiv_apply _ _ _), map_mul, eval_gateTracePoly_bitPoint]
  split_ifs with htrace
  · rw [one_mul, eval_clauseUnsatPoly_trace c _ idx htrace]
    obtain ⟨r, hr⟩ := (SuccinctVerifier.eval_clause_eq_true_iff c σ idx).1
      ((SuccinctVerifier.eval_toCNF_eq_true_iff c σ).1 hσ idx)
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    cases hs : c.eval interpretation idx (SuccinctVerifier.signWire L r) <;>
      simp [hs, hr, eval_multilinearExtension, bitVal]
  · exact zero_mul _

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
  have hcl_mem : Tableau.clauseAt tm x n T idx ∈ Tableau.succinctCNF tm x n T :=
    List.mem_map.2 ⟨idx, List.mem_range.2 hidx, rfl⟩
  have hr_lt : r.val < (Tableau.clauseAt tm x n T idx).length :=
    (Tableau.length_of_mem_succinctCNF tm hcl_mem).symm ▸ r.isLt
  have hbit (j : ℕ) (hj : j < L + 1) (h : r.val * (L + 1) + j < 3 * (L + 1)) :
      some (c.eval interpretation (fun i => idx.testBit i) ⟨r.val * (L + 1) + j, h⟩) =
        (Decoder.litBits L (Tableau.clauseAt tm x n T idx)[r.val])[j]? := by
    rw [← List.getElem?_flatMap_mul_add _ _ (L + 1) (fun l _ => by simp [Decoder.litBits]) hr_lt hj,
      ← hc idx hidx, List.getElem?_ofFn, dite_eq_left h]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
  refine ⟨?_, Option.some.inj
    ((hbit L (Nat.lt_succ_self L) (SuccinctVerifier.signWire L r).isLt).trans
      (by simp [Decoder.litBits]))⟩
  rw [show (fun i : Fin L => c.eval interpretation (fun j => idx.testBit j)
        (SuccinctVerifier.addressWire L r i)) =
        fun i : Fin L => (Tableau.clauseAt tm x n T idx)[r.val].1.testBit i.val from
      funext fun i => Option.some.inj ((hbit i (Nat.lt_succ_of_lt i.isLt)
        (SuccinctVerifier.addressWire L r i).isLt).trans (by
          rw [Decoder.litBits, List.getElem?_append_left (by simp), List.getElem?_ofFn,
            dite_eq_left i.isLt])),
    Nat.ofBits_testBit]
  exact Nat.mod_eq_of_lt (Tableau.lt_two_pow_labelBits_of_mem_vars tm hn hx
    (CNF.mem_vars.mpr ⟨_, hcl_mem, _, List.getElem_mem hr_lt⟩))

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
  refine (SuccinctVerifier.eval_toCNF_eq_true_iff _ _).2 fun xbits => ?_
  have hidx := Nat.ofBits_lt_two_pow xbits
  obtain ⟨_, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).1
    ((CNF.eval_map_eq_true_iff ..).1 hσ _ (List.mem_range.2 hidx))
  have hcl_len : (Tableau.clauseAt tm x n T (Nat.ofBits xbits)).length = 3 :=
    Tableau.length_of_mem_succinctCNF tm
      (List.mem_map.2 ⟨Nat.ofBits xbits, List.mem_range.2 hidx, rfl⟩)
  obtain ⟨r_nat, hr_lt, rfl⟩ := List.mem_iff_getElem.1 hl
  obtain ⟨h1, h2⟩ := ofBits_addressWire_and_signWire tm hn hx c hc _ hidx ⟨r_nat, by omega⟩
  refine (SuccinctVerifier.eval_clause_eq_true_iff ..).2 ⟨⟨r_nat, by omega⟩, ?_⟩
  have htest : (fun i : Fin (Tableau.clauseBits k State T) => (Nat.ofBits xbits).testBit i.val) =
      xbits := funext fun i => by simp
  rw [htest] at h1 h2
  simpa [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt] using hlσ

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
  refine (CNF.eval_map_eq_true_iff ..).2 fun idx hidx => ?_
  rw [List.mem_range] at hidx
  obtain ⟨r, hr⟩ := (SuccinctVerifier.eval_clause_eq_true_iff c σ _).1
    ((SuccinctVerifier.eval_toCNF_eq_true_iff c σ).1 hσ _)
  obtain ⟨h1, h2⟩ := ofBits_addressWire_and_signWire tm hn hx c hc idx hidx r
  have hr_lt : r.val < (Tableau.clauseAt tm x n T idx).length :=
    (Tableau.length_of_mem_succinctCNF tm
      (List.mem_map.2 ⟨idx, List.mem_range.2 hidx, rfl⟩)).symm ▸ r.isLt
  refine (Clause.eval_eq_true_iff ..).2 ⟨(Tableau.clauseAt tm x n T idx).getD r.val (0, false),
    by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt], ?_⟩
  rw [← h2, ← hr]
  exact congrArg σ (funext fun i => (congrArg (·.testBit i.val) h1.symm).trans
    (by simp only [Nat.testBit_ofBits, i.isLt, ↓reduceDIte]))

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
  have hE_ne : E ≠ 0 := fun h0 =>
    hunsat (satisfiable_toCNF_of_forall_eval_base_eq_zero c A fun y => by
      simpa [E, eval_multilinearExtension] using congrArg (MvPolynomial.eval (bitPoint y)) h0)
  exact ⟨by
      simpa only [E, partialSum_tableauConstraintPoly_eq] using
        MvPolynomial.card_filter_eval_eq_zero_mul_card_le hE_ne
          ((totalDegree_multilinearExtension_le (R := F) _).trans (by simp)),
    fun r _ => by simpa only [Nat.cast_add] using
      Sumcheck.proof_sound d (tableauConstraintPoly c A r) (hd r)⟩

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
  split_ifs with hp <;> [omega; exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le]

private theorem natCast_mulMod {p : ℕ} (hp : 0 < p) (x y : ℕ) :
    ((mulMod p x y : ℕ) : ZMod p) = (x : ZMod p) * (y : ZMod p) := by
  simp [mulMod, Nat.ne_of_gt hp, ZMod.natCast_mod]

private theorem foldl_mulMod_eq {ι : Type} {p : ℕ} (hp : 0 < p) (f : ι → ℕ) (l : List ι)
    (init : ℕ) :
    ((l.foldl (fun prod a => mulMod p prod (f a)) init : ℕ) : ZMod p) =
      (init : ZMod p) * (l.map fun a => (f a : ZMod p)).prod := by
  rw [List.prod_eq_foldl, ← List.foldl_assoc (op := fun x y : ZMod p => x * y),
    mul_one, List.foldl_map]
  exact (List.foldl_hom (fun n : ℕ => (n : ZMod p))
    (fun n a => (natCast_mulMod hp n (f a)).symm)).symm

private theorem natCast_complementMod {p : ℕ} (hp : 0 < p) (x : ℕ) :
    ((p + 1 - x % p : ℕ) : ZMod p) = 1 - (x : ZMod p) := by
  rw [Nat.cast_sub ((Nat.mod_lt x hp).le.trans (Nat.le_succ p)), Nat.cast_succ, ZMod.natCast_self,
    zero_add, ZMod.natCast_mod]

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
  cases op with
  | const v => cases v <;> simp [opEvalMod, opEvalField, bitVal, Nat.ne_of_gt hp]
  | not =>
    simp [opEvalMod, opEvalField, Nat.ne_of_gt hp, ZMod.natCast_mod, natCast_complementMod hp]
  | and => simp [opEvalMod, opEvalField, Nat.ne_of_gt hp, ZMod.natCast_mod]
  | or =>
    simp [opEvalMod, opEvalField, Nat.ne_of_gt hp, ZMod.natCast_mod,
      Nat.cast_sub (Nat.mod_lt (a * b) hp).le, sub_eq_add_neg]

@[simp] theorem natCast_eqBitMod {p : ℕ} (hp : 0 < p) (u v : ℕ) :
    ((eqBitMod p u v : ℕ) : ZMod p) = eqBit (u : ZMod p) (v : ZMod p) := by
  simp only [eqBitMod, Nat.ne_of_gt hp, ↓reduceIte, eqBit, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_mul, natCast_complementMod hp]

@[simp] theorem natCast_evalLitUnsatMod {p : ℕ} (hp : 0 < p) (s v : ℕ) :
    ((evalLitUnsatMod p s v : ℕ) : ZMod p) =
      (s : ZMod p) * (1 - (v : ZMod p)) + (1 - (s : ZMod p)) * (v : ZMod p) := by
  simp only [evalLitUnsatMod, Nat.ne_of_gt hp, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add,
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
    (acc.1 + 1, mulMod p acc.2 (eqBitMod p ((List.ofFn z).getD (Q + acc.1) 0)
      (opEvalMod p g.1 ((List.ofFn z).getD (g.2.getD 0 0) 0)
        ((List.ofFn z).getD (g.2.getD 1 0) 0))))
  have hwire (u : ℕ) : ((List.ofFn z).getD u 0 : ZMod p) =
      MvPolynomial.eval (fun i => (z i : ZMod p)) (wireX (R := ZMod p) (Q + c.size) u) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, wireX]
    split_ifs <;> simp
  have hfold (n : ℕ) (hn : n ≤ c.code.1.length) :
      ((c.code.1.take n).foldl step (0, mulMod p 1 1)).1 = n ∧
      ((((c.code.1.take n).foldl step (0, mulMod p 1 1)).2 : ℕ) : ZMod p) =
        ∏ j : Fin n, MvPolynomial.eval (fun i => (z i : ZMod p))
          (eqBit (X ⟨Q + j.val, by have := c.length_code_fst; omega⟩)
            (opEvalField (c.code.1.getD j.val (.const false, [])).1
              (wireX (R := ZMod p) (Q + c.size)
                ((c.code.1.getD j.val (.const false, [])).2.getD 0 0))
              (wireX (R := ZMod p) (Q + c.size)
                ((c.code.1.getD j.val (.const false, [])).2.getD 1 0)))) := by
    induction n with
    | zero => exact ⟨rfl, by simp [natCast_mulMod hp]⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hn)
      rw [List.take_add_one, List.getElem?_eq_getElem (Nat.lt_of_succ_le hn), Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by simpa only [step] using congrArg (· + 1) h1, ?_⟩
      rw [Fin.prod_univ_castSucc]
      simp only [step, h1, natCast_mulMod hp, h2, natCast_eqBitMod hp, natCast_opEvalMod hp,
        show c.code.1[n]'(Nat.lt_of_succ_le hn) = c.code.1.getD n (.const false, []) by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_succ_le hn)],
        hwire, map_eqBit, map_opEvalField, eval_X, wireX, Fin.val_last,
        show Q + n < Q + c.size by have := c.length_code_fst; omega, ↓reduceDIte]
      rfl
  rw [evalGateTraceMod, ← List.take_length (l := c.code.1), gateTracePoly, map_prod]
  exact (hfold c.code.1.length le_rfl).2.trans
    (Fintype.prod_equiv (Fin.castOrderIso c.length_code_fst).toEquiv _ _ fun _ => rfl)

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
  simp only [Function.comp_def, natCast_evalLitUnsatMod hp, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, Wire.toNat_lt _, ↓reduceDIte, Option.getD_some, map_add, map_mul, map_sub,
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
  have hopN : ComputableInPolyTime (fun a => (op a).toNat) enc encUnary :=
    (of_eq (f := Op.toNat) fun _ => rfl).comp hop
  refine (by polytime : ComputableInPolyTime (fun a =>
    if (op a).toNat = 0 then 0
    else if (op a).toNat = 1 then if p a = 0 then 0 else 1 % p a
    else if (op a).toNat = 2 then if p a = 0 then 0 else (p a + 1 - x a % p a) % p a
    else if (op a).toNat = 3 then if p a = 0 then 0 else (x a * y a) % p a
    else if p a = 0 then 0 else (x a + y a + (p a - (x a * y a) % p a)) % p a)
    enc encNat).of_enc_eq fun a => congrArg encNat ?_
  cases op a with
  | const v => cases v <;> simp [opEvalMod, Op.toNat]
  | _ => simp [opEvalMod, Op.toNat]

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
    (acc.1 + 1, mulMod par.1 acc.2 (eqBitMod par.1 (par.2.2.getD (par.2.1 + acc.1) 0)
      (opEvalMod par.1 g.1 (par.2.2.getD (g.2.getD 0 0) 0) (par.2.2.getD (g.2.getD 1 0) 0))))
  let encArg := encProd (encProd (encProd encNat (encProd encNat (encList encNat)))
    (encProd encUnary encNat)) encGate
  have hget (idx : ((ℕ × ℕ × List ℕ) × (ℕ × ℕ)) × (Op × List ℕ) → ℕ)
      (hi : ComputableInPolyTime idx encArg encNat) :
      ComputableInPolyTime (fun r => r.1.1.2.2.getD (idx r) 0) encArg encNat :=
    listGetD_binary (encA := encNat) 0 (by polytime) hi
  have hwires : ComputableInPolyTime (fun r => r.2.2) encArg (encList encNat) := by polytime
  have hstep : ComputableInPolyTime (fun r => stepFn r.1.1 r.1.2 r.2) encArg
      (encProd encUnary encNat) :=
    (by polytime : ComputableInPolyTime (fun r => r.1.2.1 + 1) encArg encUnary).prod
      (computableInPolyTime_mulMod (by polytime) (by polytime)
        (computableInPolyTime_eqBitMod (by polytime)
          (hget (fun r => r.1.1.2.1 + r.1.2.1) (by polytime))
          (computableInPolyTime_opEvalMod (by polytime) (by polytime)
            (hget _ (listGetDWithInput (encA := encNat) hwires (const 0) 0))
            (hget _ (listGetDWithInput (encA := encNat) hwires (const 1) 0)))))
  exact (foldlWith_spec (par := fun x => (p x, Q x, z x)) (step := stepFn) (encA := encGate)
    (encP := encProd encNat (encProd encNat (encList encNat))) (encB := encProd encUnary encNat)
    (by polytime) hgates (by polytime) hstep
    (fun x consumed acc => acc.1 = consumed.length ∧ acc.2 ≤ p x)
    (fun x => ⟨rfl, mulMod_le (p x) 1 1⟩)
    (fun x _ _ _ _ ⟨h1, _⟩ => ⟨by simp [stepFn, h1], mulMod_le (p x) _ _⟩)
    ((((PolyBounded.const 2).mul hgates.polyBounded_length).add (.const 1)).add
      hp.polyBounded_length)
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
