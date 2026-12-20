/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.FastSATSimulation
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CNFCheck
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.CookLevin.IndexBound
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth

/-!
# Non-composing witness verification and hard-formula transfer for `ACC⁰ ∘ THR`

In `CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier`, verifying a witness
circuit `W` against a succinct 3-CNF decoder `D` plugs three copies of `W` onto `D`
(`badClauseExt`). For `ACC⁰ ∘ THR`, plugging an `ACC⁰ ∘ THR` witness on top of an `ACC⁰ ∘ THR`
decoder would stack a second threshold layer above `ACC⁰`, leaving the class `ACC⁰ ∘ THR`.

Instead, we avoid composing `ACC⁰ ∘ THR` altogether:

1. **Plain De Morgan witnesses (`deMorganWordAssign`, `badClauseDeMorganFn`)**: keep the guessed
   witness `W` as a fan-in-two De Morgan circuit word `uW` (which the quasi-polynomial easy-witness
   lemma produces directly from any De Morgan simulation). One deterministic polynomial-time
   function `badClauseDeMorganFn` computes clause `i` of `R` on `x` and evaluates `uW` on its three
   variables to return `true` iff `uW` violates clause `i`.
2. **Single-layer `ACC⁰ ∘ THR` Cook–Levin check circuit (`accThrCheckCircuit`)**: compress the
   single-bit run tableau of `badClauseDeMorganFn` (with the unit output clause `[(outVar, false)]`
   enforcing no violation). Given a single guessed `AccThrCircuit` `G` computing the tableau bits,
   `AccThrCircuit.evalTable` hardwires variable indices by shifting bottom thresholds (zero extra
   top depth), unit-weight projection threshold gates expose the live clause-index inputs (zero
   extra top depth), and `AccThrCircuit.compTop` places `Unbounded.cnfCheck` on top, producing a
   single `AccThrCircuit` of `topDepth ≤ G.topDepth + 3`.
3. **Parametric hard-formula transfer (`exists_hard_formula_deMorgan_of_accThrSAT`)**: assuming a
   faster-than-brute-force `ACC⁰[m] ∘ THR`-SAT algorithm (`HasFastAccThrSAT m (d + 3)`) and
   quasi-polynomial-size depth-`d` real-weight `ACC⁰[m] ∘ THR` circuits for `circuitEvalLanguage`,
   produces a language `H ∈ NTIME encBits (2 ^ ·)` and a quasilinear succinct 3-CNF reduction `R`
   whose formulas at arbitrarily large `x ∈ H` have no satisfying De Morgan witness circuit of size
   `c * 2 ^ Nat.nthRoot r |x|`. Together with `exists_accThrSAT_decider` in
   `CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrSAT`, this yields the unconditional
   lower bounds `not_forall_NQuasiP_quasiPoly_ACC0Thr` ([MurrayWilliams2018], Theorem 1.3) and
   `not_forall_NQuasiP_mem_ACC0Thr` in
   `CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr`.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.AccThrSAT`: satisfiable single-output `ACC⁰[m] ∘ THR` circuits.
* `Cslib.Circuits.Boolean.SymAnd.HasFastAccThrSAT`: promise-form faster-than-brute-force
  satisfiability hypothesis for `ACC⁰[m] ∘ THR` circuits, matching `exists_acc0SAT_decider`.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.exists_hard_formula_deMorgan_of_accThrSAT`: parametric
  hard-formula transfer against subexponential De Morgan witnesses from `HasFastAccThrSAT m (d+3)`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 1.3.
* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Lemma 3.1 and
  Theorem 3.2][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.CookLevin
  Cslib.Logic.PL Filter

/-! ### 1. Satisfiability predicate and parametric `ACC⁰ ∘ THR`-SAT hypothesis -/

/-- Single-output `ACC⁰[m] ∘ THR` circuits admitting a satisfying Boolean input assignment. -/
@[expose] def AccThrSAT (m : ℕ) : Set (Σ n, AccThrCircuit n 1) :=
  {c | ∃ x : BitString c.1, c.2.eval m x 0 = true}

/-- Promise-form faster-than-brute-force satisfiability algorithm for `ACC⁰[m] ∘ THR` circuits of
top depth at most `d`, matching the parameter convention of `exists_acc0SAT_decider`: there exist
`0 < ε < δ < 1`, `c₀ > 0`, and a multi-tape Turing machine decider `decideSAT` deciding
`AccThrSAT m` on circuits of `topDepth ≤ d` and weight-counting encoding length at most
`2 ^ (n ^ ε)` in time `O(2 ^ (n - c₀ * n ^ δ))`. -/
@[expose] def HasFastAccThrSAT (m d : ℕ) : Prop :=
  HasFastSAT (encAccThrCircuit 1) Sigma.fst (fun c => c.2.topDepth ≤ d) (AccThrSAT m)

/-! ### 2. Polynomial-time bad-clause verifier for plain De Morgan witnesses -/

/-- Truth assignment on `ℕ` obtained by evaluating a raw De Morgan circuit word `uW` on the `r`-bit
binary encoding of each variable index. -/
private def deMorganWordAssign (r : ℕ) (uW : List Bool) (v : ℕ) : Bool :=
  let go := decGatesOutput.decode uW
  evalOutput (Cslib.BitString.binaryWord r v) go.1 go.2

private theorem deMorganWordAssign_gatesOutputWord {r : ℕ} (W : Circuit signature r 1) {v : ℕ}
    (hv : v < 2 ^ r) :
    deMorganWordAssign r (gatesOutputWord W) v =
      W.eval interpretation (BitString.ofList r (Cslib.BitString.binaryWord r v)) 0 := by
  rw [deMorganWordAssign, decode_gatesOutputWord, W.eval_eq_evalOutput,
    BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hv)]

/-- Deterministic polynomial-time bad-clause evaluator for a succinct 3-CNF reduction `R` and a
plain De Morgan witness word: on `delimit (delimit x ++ uW) ++ i`, returns `true` iff
`deMorganWordAssign (R.variableBits x) uW` violates clause `binaryValue i` of `R` on `x`. -/
private def badClauseDeMorganFn {H : Set (List Bool)}
    (R : CookLevin.Quasilinear.PolySuccinctReduction H) (w : List Bool) : Bool :=
  let xw := undelimit w
  let x := undelimit xw
  let uW := dropDelimited xw
  let i := dropDelimited w
  let go := decGatesOutput.decode uW
  let cl := R.clause (x, Cslib.BitString.binaryValue i)
  !(cl.any fun l => evalOutput (Cslib.BitString.binaryWord (R.variableBits x) l.1) go.1 go.2 == l.2)

private theorem badClauseDeMorganFn_delimit {H : Set (List Bool)}
    (R : CookLevin.Quasilinear.PolySuccinctReduction H) (x uW i : List Bool) :
    badClauseDeMorganFn R (delimit (delimit x ++ uW) ++ i) =
      !(R.clause (x, Cslib.BitString.binaryValue i)).eval
        (deMorganWordAssign (R.variableBits x) uW) := by
  simp only [badClauseDeMorganFn, undelimit_delimit_append, dropDelimited_delimit_append,
    Clause.eval]
  rfl

private theorem computableInPolyTime_badClauseDeMorganFn {H : Set (List Bool)}
    (R : CookLevin.Quasilinear.PolySuccinctReduction H) :
    ComputableInPolyTime (badClauseDeMorganFn R) encBits encBool := by
  open ComputableInPolyTime in
  have hx := ComputableInPolyTime.undelimit.comp ComputableInPolyTime.undelimit
  have hgo := decGatesOutput.computableInPolyTime.comp
    (ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.undelimit)
  have hcl := R.clause_polyTime.comp
    (hx.prod (bitsBinaryValue.comp ComputableInPolyTime.dropDelimited))
  have hp1 := fst encBits (encProd encNat encBool)
  have hp2 := snd encBits (encProd encNat encBool)
  exact bool_not.comp (anyWithInput hcl
    ((computableInPolyTime_evalOutput
      (Cslib.Complexity.binaryWord_polyTime (R.variableBits_polyTime.comp (hx.comp hp1))
        ((fst encNat encBool).comp hp2))
      ((fst _ _).comp (hgo.comp hp1)) ((snd _ _).comp (hgo.comp hp1))).beq
      ((snd encNat encBool).comp hp2)))

/-! ### 3. Non-composing `ACC⁰ ∘ THR` check circuit and raw code combinators -/

/-- Unit-weight linear threshold gate reading a single input bit `x t`. -/
private def projLTF (a : ℕ) (t : Fin a) : IntLTF a where
  weights j := if j = t then 1 else 0
  threshold := 1

private theorem eval_projLTF (a : ℕ) (t : Fin a) (x : BitString a) :
    (projLTF a t).eval x = x t := by
  rw [IntLTF.eval, Bool.eq_iff_iff, decide_eq_true_eq,
    show (∑ j : Fin a, if x j then (projLTF a t).weights j else 0) =
      ∑ j : Fin a, if j = t then (if x j then (1 : ℤ) else 0) else 0 from
      Finset.sum_congr rfl fun j _ => by cases x j <;> simp [projLTF],
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, projLTF]
  cases x t <;> decide

/-- Append the `a` live input bits after the `P` outputs of `E : AccThrCircuit a P` using `a`
unit-weight projection threshold gates at the bottom and zero extra top depth. -/
private def accThrWithInputs {a P : ℕ} (E : AccThrCircuit a P) : AccThrCircuit a (P + a) where
  bottomCount := E.bottomCount + a
  bottom := Fin.append E.bottom (projLTF a)
  top :=
    (E.top.comp (Circuit.wiring Unbounded.extSignature (Fin.castAdd a))).append
      (Circuit.wiring Unbounded.extSignature (Fin.natAdd E.bottomCount))

private theorem eval_accThrWithInputs {a P : ℕ} (E : AccThrCircuit a P) (m : ℕ) (x : BitString a) :
    (accThrWithInputs E).eval m x = Fin.append (E.eval m x) x := by
  simp only [AccThrCircuit.eval, accThrWithInputs, Circuit.eval_append, Circuit.eval_comp,
    Circuit.eval_wiring]
  exact congrArg₂ Fin.append (congrArg _ (funext fun j => by simp [Fin.append_left]))
    (funext fun t => by simp [Fin.append_right, eval_projLTF])

private theorem topDepth_accThrWithInputs_le {a P : ℕ} (E : AccThrCircuit a P) :
    (accThrWithInputs E).topDepth ≤ E.topDepth := by
  dsimp only [AccThrCircuit.topDepth, accThrWithInputs]
  circuit_bound

/-- Non-composing `ACC⁰ ∘ THR` check circuit: evaluates `P` prefix-hardwired copies of `G` in
parallel (`AccThrCircuit.evalTable`), exposes the `a` live inputs via unit-weight projection
threshold gates, and composes `Unbounded.cnfCheck (P + a) Φ` on top (`AccThrCircuit.compTop`).
Never stacks a threshold gate above `ACC⁰`. -/
private def accThrCheckCircuit {K a : ℕ} (G : AccThrCircuit (K + a) 1) (P : ℕ)
    (bits : Fin P → BitString K) (Φ : CNF ℕ) : AccThrCircuit a 1 :=
  (accThrWithInputs (G.evalTable P bits)).compTop (Unbounded.cnfCheck (P + a) Φ)

private theorem topDepth_accThrCheckCircuit_le {K a : ℕ} (G : AccThrCircuit (K + a) 1) (P : ℕ)
    (bits : Fin P → BitString K) (Φ : CNF ℕ) :
    (accThrCheckCircuit G P bits Φ).topDepth ≤ G.topDepth + 3 := by
  have h1 := (accThrWithInputs (G.evalTable P bits)).topDepth_compTop_le
    (Unbounded.cnfCheck (P + a) Φ)
  have h2 := Unbounded.depth_cnfCheck_le (P + a) Φ
  have h3 := (topDepth_accThrWithInputs_le (G.evalTable P bits)).trans
    (G.topDepth_evalTable_le P bits)
  rw [accThrCheckCircuit]
  omega

private theorem eval_accThrCheckCircuit {K a : ℕ} (m : ℕ) (G : AccThrCircuit (K + a) 1) (P : ℕ)
    (bits : Fin P → BitString K) (Φ : CNF ℕ) (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < P + a)
    (i : BitString a) :
    (accThrCheckCircuit G P bits Φ).eval m i 0 =
      !Φ.eval (fun v => if h : v < P + a then
        Fin.append (fun p : Fin P => G.eval m (Fin.append (bits p) i) 0) i ⟨v, h⟩ else false) := by
  rw [accThrCheckCircuit, AccThrCircuit.eval_compTop, Unbounded.eval_cnfCheck m (P + a) Φ hΦ,
    eval_accThrWithInputs]
  exact congrArg (fun f => !Φ.eval f) (funext fun v => dite_congr rfl (fun _ =>
    congrArg (fun f => Fin.append f i _) (funext fun p => G.eval_evalTable P bits m i p))
    fun _ => rfl)

private theorem not_mem_AccThrSAT_accThrCheckCircuit_iff {K a : ℕ} (m : ℕ)
    (G : AccThrCircuit (K + a) 1) (P : ℕ) (bits : Fin P → BitString K) (Φ : CNF ℕ)
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < P + a) :
    (⟨a, accThrCheckCircuit G P bits Φ⟩ ∉ AccThrSAT m) ↔
      ∀ i : BitString a,
        Φ.eval (fun v => if h : v < P + a then
          Fin.append (fun p : Fin P => G.eval m (Fin.append (bits p) i) 0) i ⟨v, h⟩
          else false) = true := by
  simp only [AccThrSAT, Set.mem_ofPred_eq, not_exists, Bool.not_eq_true,
    eval_accThrCheckCircuit m G P bits Φ hΦ, Bool.not_eq_false']

/-- Pad an `AccThrCircuit` on `a` inputs with unused trailing inputs up to `N ≥ a` by appending
zero weights to every bottom threshold gate (zero extra gates and zero extra top depth). -/
private def padToAccThr {a : ℕ} (C : AccThrCircuit a 1) (N : ℕ) :
    AccThrCircuit N 1 where
  bottomCount := C.bottomCount
  bottom j :=
    { weights := fun i => if hi : i.val < a then (C.bottom j).weights ⟨i.val, hi⟩ else 0
      threshold := (C.bottom j).threshold }
  top := C.top

private theorem eval_padToAccThr {a : ℕ} (C : AccThrCircuit a 1) (N : ℕ) (h : a ≤ N) (m : ℕ)
    (x : BitString N) :
    (padToAccThr C N).eval m x = C.eval m (fun i => x (Fin.castLE h i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [AccThrCircuit.eval, padToAccThr]
  congr 1
  funext j
  simp only [IntLTF.eval, Fin.sum_univ_add, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
    Fin.val_natAdd, show ∀ i : Fin k, ¬ a + i.val < a by intro i; omega, ite_self,
    Finset.sum_const_zero, add_zero]
  rfl

private theorem padToAccThr_mem_AccThrSAT_iff {a : ℕ} (m : ℕ) (C : AccThrCircuit a 1) (N : ℕ)
    (h : a ≤ N) :
    (⟨N, padToAccThr C N⟩ ∈ AccThrSAT m) ↔ ⟨a, C⟩ ∈ AccThrSAT m := by
  simp only [AccThrSAT, Set.mem_ofPred_eq, eval_padToAccThr C N h]
  refine ⟨fun ⟨x, hx⟩ => ⟨fun i => x (Fin.castLE h i), hx⟩,
    fun ⟨y, hy⟩ => ⟨fun i => if hi : i.val < a then y ⟨i.val, hi⟩ else false, ?_⟩⟩
  simpa only [show (fun i : Fin a =>
      if hi : (Fin.castLE h i).val < a then y ⟨(Fin.castLE h i).val, hi⟩ else false) = y from
    funext fun i => by simp [i.isLt]] using hy

/-- Constant-`true` `AccThrCircuit` on `n` inputs (`topDepth = 0`, always satisfiable). -/
private def constTrueAccThr (n : ℕ) : AccThrCircuit n 1 where
  bottomCount := 1
  bottom _ := ⟨fun _ => 0, 0⟩
  top := Circuit.wiring Unbounded.extSignature id

private theorem constTrueAccThr_mem_AccThrSAT (m n : ℕ) :
    ⟨n, constTrueAccThr n⟩ ∈ AccThrSAT m := by
  refine ⟨fun _ => false, ?_⟩
  simp [constTrueAccThr, AccThrCircuit.eval, IntLTF.eval]

/-! #### Raw code builders and polynomial-time certificates for `AccThrCircuit` -/

private def hardwireIntLTFCode (b : List Bool) (g : IntLTFCode) : IntLTFCode :=
  ⟨g.weights.drop b.length,
   g.threshold - ((List.range b.length).map fun i =>
     if b.getD i false then g.weights.getD i 0 else 0).sum⟩

private theorem code_hardwirePrefix_intLTF {k n : ℕ} (p : BitString k) (g : IntLTF (k + n)) :
    (g.hardwirePrefix p).code = hardwireIntLTFCode (List.ofFn p) g.code := by
  simp only [IntLTF.hardwirePrefix, IntLTF.code, hardwireIntLTFCode, List.length_ofFn,
    IntLTFCode.mk.injEq]
  refine ⟨List.ext_getElem (by simp) fun i _ _ => by simp [Fin.natAdd],
    congrArg (g.threshold - ·) ?_⟩
  let f : ℕ → ℤ := fun i =>
    if (List.ofFn p).getD i false then (List.ofFn g.weights).getD i 0 else 0
  have h1 : (∑ i : Fin k, if p i then g.weights (Fin.castAdd n i) else 0) =
      ∑ i : Fin k, f i.val := Finset.sum_congr rfl fun i _ => by
    simp only [f, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
      show i.val < k + n by omega, ↓reduceDIte, Option.getD_some]
    rfl
  rw [h1, Fin.sum_univ_eq_sum_range f k, ← List.toFinset_range,
    List.sum_toFinset f List.nodup_range]

private def evalTableAccThrCode (G : AccThrCode) (bits : List (List Bool)) : AccThrCode :=
  let P := bits.length
  let b := G.bottom.length
  ⟨bits.flatMap fun pref => G.bottom.map (hardwireIntLTFCode pref),
   Circuit.appendCodes (P * b)
     ((List.range P).map fun a =>
       Circuit.compCode (P * b) G.top ([], (List.range b).map fun j => a * b + j))⟩

private theorem code_evalTableAccThr {k n P : ℕ} (G : AccThrCircuit (k + n) 1)
    (bits : Fin P → BitString k) :
    (G.evalTable P bits).code =
      evalTableAccThrCode G.code (List.ofFn fun p => List.ofFn (bits p)) := by
  simp only [AccThrCircuit.code, AccThrCircuit.evalTable, evalTableAccThrCode,
    List.length_ofFn, AccThrCode.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [← List.flatMap_ofFn_prod (f := fun (a : Fin P) (j : Fin G.bottomCount) =>
        ((G.bottom j).hardwirePrefix (bits a)).code),
      List.ofFn_eq_map (f := fun p : Fin P => List.ofFn (bits p)), List.flatMap_map]
    refine List.flatMap_congr fun a _ => ?_
    simp only [List.ofFn_eq_map, List.map_map]
    exact List.map_congr_left fun j _ => by
      rw [Function.comp_apply, ← List.ofFn_eq_map]
      exact code_hardwirePrefix_intLTF (bits a) (G.bottom j)
  · rw [Circuit.code_pi]
    refine congrArg _ (List.ext_getElem (by simp) fun a _ _ => ?_)
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Circuit.code_comp]
    exact congrArg _ (Circuit.code_wiring_eq_map fun j => by
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])

private def projLTFCode (a t : ℕ) : IntLTFCode :=
  ⟨(List.range a).map fun j => if j = t then (1 : ℤ) else 0, 1⟩

private def accThrWithInputsCode (a : ℕ) (E : AccThrCode) : AccThrCode :=
  let b := E.bottom.length
  ⟨E.bottom ++ (List.range a).map (projLTFCode a),
   Circuit.appendCode (b + a)
     (Circuit.compCode (b + a) E.top ([], List.range b))
     ([], (List.range a).map fun t => b + t)⟩

private theorem code_accThrWithInputs {a P : ℕ} (E : AccThrCircuit a P) :
    (accThrWithInputs E).code = accThrWithInputsCode a E.code := by
  simp only [AccThrCircuit.code, accThrWithInputs, accThrWithInputsCode, List.length_ofFn,
    AccThrCode.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [show (fun j : Fin (E.bottomCount + a) => (Fin.append E.bottom (projLTF a) j).code) =
        Fin.append (fun j => (E.bottom j).code) (fun t => (projLTF a t).code) from
      funext fun j => Fin.addCases (fun _ => by simp) (fun _ => by simp) j,
      List.ofFn_fin_append]
    congr 1
    refine List.ext_getElem (by simp) fun t _ _ => ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, IntLTF.code, projLTF,
      projLTFCode, IntLTFCode.mk.injEq, and_true]
    exact List.ext_getElem (by simp) fun j _ _ => by simp [Fin.ext_iff]
  · rw [Circuit.code_append, Circuit.code_comp,
      Circuit.code_wiring_eq_map (f := Fin.castAdd a) (g := id) fun _ => rfl,
      Circuit.code_wiring_eq_map (f := Fin.natAdd E.bottomCount) (g := (E.bottomCount + ·))
        fun _ => rfl, List.map_id]

private def accThrCheckCode (a : ℕ) (G : AccThrCode) (bits : List (List Bool)) (Φ : CNF ℕ) :
    AccThrCode :=
  let E := accThrWithInputsCode a (evalTableAccThrCode G bits)
  ⟨E.bottom, Circuit.compCode E.bottom.length (Unbounded.cnfCheckCode (bits.length + a) Φ) E.top⟩

private theorem code_accThrCheckCircuit {K a P : ℕ} (G : AccThrCircuit (K + a) 1)
    (bits : Fin P → BitString K) (Φ : CNF ℕ) :
    (accThrCheckCircuit G P bits Φ).code =
      accThrCheckCode a G.code (List.ofFn fun p => List.ofFn (bits p)) Φ := by
  have hE := code_accThrWithInputs (G.evalTable P bits)
  have hT := code_evalTableAccThr G bits
  dsimp only [accThrCheckCircuit, AccThrCircuit.compTop, accThrCheckCode]
  rw [← hT, ← hE]
  simp only [AccThrCircuit.code, Circuit.code_comp, Unbounded.code_cnfCheck, List.length_ofFn]

private def padToAccThrCode (a N : ℕ) (c : AccThrCode) : AccThrCode :=
  ⟨c.bottom.map fun g => ⟨g.weights ++ List.replicate (N - a) 0, g.threshold⟩, c.top⟩

private theorem code_padToAccThr {a : ℕ} (C : AccThrCircuit a 1) (N : ℕ) (h : a ≤ N) :
    (padToAccThr C N).code = padToAccThrCode a N C.code := by
  simp only [AccThrCircuit.code, padToAccThr, padToAccThrCode, AccThrCode.mk.injEq, and_true]
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  simp only [List.getElem_ofFn, List.getElem_map, IntLTF.code, IntLTFCode.mk.injEq, and_true]
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  simp only [List.getElem_ofFn]
  by_cases hi : i < a
  · rw [List.getElem_append_left (by simp [hi])]
    simp [hi]
  · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
    simp [hi]

private theorem computableInPolyTime_hardwireIntLTFCode :
    ComputableInPolyTime (fun p : List Bool × IntLTFCode => hardwireIntLTFCode p.1 p.2)
      (encProd encBits encIntLTFCode) encIntLTFCode := by
  open ComputableInPolyTime in
  have hb := fst encBits encIntLTFCode
  have hg := snd encBits encIntLTFCode
  have hw := encIntLTFCode_weights_polyTime hg
  have hlen := length_bits.comp hb
  have hp1 := fst (encProd encBits encIntLTFCode) encUnary
  exact encIntLTFCode_mk_polyTime (listDropWithInput hw hlen)
    (intBin_sub' (encIntLTFCode_threshold_polyTime hg)
      (intBin_sum.comp (mapWithInput (range.comp hlen)
        (ite (bitsGetDWithInput (hb.comp hp1) (snd _ _) false)
          (listGetDWithInput (hw.comp hp1) (snd _ _) 0) (const 0)))))

private theorem computableInPolyTime_evalTableAccThrCode :
    ComputableInPolyTime (fun p : AccThrCode × List (List Bool) => evalTableAccThrCode p.1 p.2)
      (encProd encAccThrCode (encList encBits)) encAccThrCode := by
  open ComputableInPolyTime in
  let encP := encProd encAccThrCode (encList encBits)
  have hG := fst encAccThrCode (encList encBits)
  have hbits := snd encAccThrCode (encList encBits)
  have hb := length_list' (encAccThrCode_bottom_polyTime hG)
  have hPb := unary_to_binary.comp (unary_mul' (length_list' hbits) hb)
  have ha1 := fst encP encUnary
  exact encAccThrCode_mk_polyTime
    (flatMapWithInput hbits (mapWithInput (encAccThrCode_bottom_polyTime (hG.comp (fst _ _)))
      (computableInPolyTime_hardwireIntLTFCode.comp
        (((snd encP encBits).comp (fst _ _)).prod (snd _ _)))))
    (Circuit.computableInPolyTime_appendCodes hPb (mapWithInput (range.comp (length_list' hbits))
      (Circuit.computableInPolyTime_compCode (hPb.comp ha1)
        (encAccThrCode_top_polyTime (hG.comp ha1))
        ((const (encOut := encList (Circuit.encGate Unbounded.encExtOp)) []).prod
          ((mapWithInput (range.comp (hb.comp ha1))
            (unary_add'
              (unary_mul' ((snd encP encUnary).comp (fst _ _)) (hb.comp (ha1.comp (fst _ _))))
              (snd _ _))).reencodeList unary_to_binary)))))

private theorem computableInPolyTime_accThrWithInputsCode :
    ComputableInPolyTime (fun p : ℕ × AccThrCode => accThrWithInputsCode p.1 p.2)
      (encProd encUnary encAccThrCode) encAccThrCode := by
  open ComputableInPolyTime in
  have ha := fst encUnary encAccThrCode
  have hbot := encAccThrCode_bottom_polyTime (snd encUnary encAccThrCode)
  have hb := length_list' hbot
  have hna := unary_to_binary.comp (unary_add' hb ha)
  have hnil := const (encIn := encProd encUnary encAccThrCode)
    (encOut := encList (Circuit.encGate Unbounded.encExtOp)) []
  exact encAccThrCode_mk_polyTime
    ((listAppend encIntLTFCode).comp (hbot.prod (mapWithInput (range.comp ha)
      (encIntLTFCode_mk_polyTime (mapWithInput (range.comp (ha.comp (fst _ _)))
        (ite_decide (decide_eq' (snd _ _)
            ((snd (encProd encUnary encAccThrCode) encUnary).comp (fst _ _)))
          (const 1) (const 0))) (const 1)))))
    (Circuit.computableInPolyTime_appendCode hna
      (Circuit.computableInPolyTime_compCode hna
        (encAccThrCode_top_polyTime (snd encUnary encAccThrCode))
        (hnil.prod ((range.comp hb).reencodeList unary_to_binary)))
      (hnil.prod ((mapWithInput (range.comp ha)
        (unary_add' (hb.comp (fst _ _)) (snd _ _))).reencodeList unary_to_binary)))

private theorem computableInPolyTime_accThrCheckCode :
    ComputableInPolyTime
      (fun p : (ℕ × AccThrCode) × (List (List Bool) × CNF ℕ) =>
        accThrCheckCode p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encAccThrCode) (encProd (encList encBits) encCNF))
      encAccThrCode := by
  open ComputableInPolyTime in
  have hp1 := fst (encProd encUnary encAccThrCode) (encProd (encList encBits) encCNF)
  have hp2 := snd (encProd encUnary encAccThrCode) (encProd (encList encBits) encCNF)
  have ha := (fst encUnary encAccThrCode).comp hp1
  have hbits := (fst (encList encBits) encCNF).comp hp2
  have hE := computableInPolyTime_accThrWithInputsCode.comp
    (ha.prod (computableInPolyTime_evalTableAccThrCode.comp
      (((snd encUnary encAccThrCode).comp hp1).prod hbits)))
  exact encAccThrCode_mk_polyTime (encAccThrCode_bottom_polyTime hE)
    (Circuit.computableInPolyTime_compCode
      (unary_to_binary.comp (length_list' (encAccThrCode_bottom_polyTime hE)))
      (Unbounded.computableInPolyTime_cnfCheckCode
        (unary_to_binary.comp (unary_add' (length_list' hbits) ha))
        ((snd (encList encBits) encCNF).comp hp2)) (encAccThrCode_top_polyTime hE))

private theorem computableInPolyTime_padToAccThrCode :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × AccThrCode => padToAccThrCode p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encAccThrCode) encAccThrCode := by
  open ComputableInPolyTime in
  have hp1 := fst (encProd encUnary encUnary) encAccThrCode
  have hc := snd (encProd encUnary encUnary) encAccThrCode
  exact encAccThrCode_mk_polyTime (mapWithInput (encAccThrCode_bottom_polyTime hc)
    (encIntLTFCode_mk_polyTime ((listAppend encIntBin).comp
      ((encIntLTFCode_weights_polyTime (snd _ _)).prod
        (replicate ((unary_sub' ((snd _ _).comp hp1) ((fst _ _).comp hp1)).comp (fst _ _))
          (const 0))))
      (encIntLTFCode_threshold_polyTime (snd _ _)))) (encAccThrCode_top_polyTime hc)

private theorem computableInPolyTime_accThrCircuit_code :
    ComputableInPolyTime (fun c : Σ k, AccThrCircuit k 1 => c.2.code)
      (encAccThrCircuit 1) encAccThrCode :=
  (ComputableInPolyTime.snd encUnary encAccThrCode).comp
    (ComputableInPolyTime.of_eq (f := fun c : Σ k, AccThrCircuit k 1 => (c.1, c.2.code))
      fun _ => rfl)

/-! ### 4. Total depth-capped `AccThrCircuit` witness decoder -/

/-- Decode a raw certificate bit string `w` into an `AccThrCircuit n 1` of `topDepth ≤ d` by
reading the canonical framed `encAccThrCode` at the start of `w`. Returns `none` on non-canonical,
malformed, wrong-arity, or over-depth inputs. -/
private def decodeAccThrWitness (d n : ℕ) (w : List Bool) : Option (AccThrCircuit n 1) :=
  let u := undelimit w
  let c := decAccThrCode.decode u
  if encAccThrCode c = u then
    match AccThrCircuit.ofCode n 1 c with
    | some G => if G.topDepth ≤ d then some G else none
    | none => none
  else none

private theorem decodeAccThrWitness_delimit_append {d n : ℕ} (G : AccThrCircuit n 1)
    (hdepth : G.topDepth ≤ d) (pad : List Bool) :
    decodeAccThrWitness d n (delimit (encAccThrCode G.code) ++ pad) = some G := by
  simp only [decodeAccThrWitness, undelimit_delimit_append, decAccThrCode.decode_enc, ↓reduceIte,
    AccThrCircuit.ofCode_code, hdepth]

private theorem decodeAccThrWitness_eq_none_of_topDepth_gt {d n : ℕ} (G : AccThrCircuit n 1)
    (hdepth : d < G.topDepth) (pad : List Bool) :
    decodeAccThrWitness d n (delimit (encAccThrCode G.code) ++ pad) = none := by
  have hnot : ¬ G.topDepth ≤ d := Nat.not_le.mpr hdepth
  simp only [decodeAccThrWitness, undelimit_delimit_append, decAccThrCode.decode_enc, ↓reduceIte,
    AccThrCircuit.ofCode_code, hnot]

private theorem depth_of_decodeAccThrWitness_eq_some {d n : ℕ} {w : List Bool}
    {G : AccThrCircuit n 1} (h : decodeAccThrWitness d n w = some G) : G.topDepth ≤ d := by
  unfold decodeAccThrWitness at h
  dsimp only at h
  split_ifs at h with h1
  rcases hof : AccThrCircuit.ofCode n 1 (decAccThrCode.decode (undelimit w)) with _ | G'
  · simp [hof] at h
  · rw [hof] at h
    dsimp only at h
    split_ifs at h with hd
    exact Option.some.inj h ▸ hd

private theorem isSome_ofCode_accThr_iff {n : ℕ} (c : AccThrCode) :
    (AccThrCircuit.ofCode n 1 c).isSome = true ↔
      ((c.bottom.all fun g => decide (g.weights.length = n)) &&
        codeCheck Unbounded.extSignature c.bottom.length c.top.1 &&
        decide (c.top.2.length = 1) &&
        decide (c.top.2.getD 0 0 < c.bottom.length + c.top.1.length)) = true := by
  rw [AccThrCircuit.ofCode]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, codeCheck_eq_true_iff]
  by_cases hw : ∀ g ∈ c.bottom, g.weights.length = n
  · rw [dite_eq_left hw]
    simp only [Option.isSome_map, Circuit.isSome_ofCode_iff]
    rcases c.top.2 with _ | ⟨a, _ | _⟩
    · simp
    · simp only [List.length_cons, List.length_nil, List.getD_cons_zero, List.mem_singleton,
        forall_eq, and_true, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hw, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
    · simp
  · rw [dite_eq_right hw]
    simp [hw]

private theorem computableInPolyTime_decodeAccThrWitness {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool} (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) (d : ℕ) :
    ComputableInPolyTime
      (fun a : α => (decodeAccThrWitness d (n a) (w a)).map
        fun G => (⟨n a, G⟩ : Σ k, AccThrCircuit k 1))
      enc (encSilentOption (encAccThrCircuit 1)) := by
  open ComputableInPolyTime in
  let dec (a : α) := decAccThrCode.decode (undelimit (w a))
  have hu : ComputableInPolyTime (fun a : α => undelimit (w a)) enc encBits :=
    ComputableInPolyTime.undelimit.comp hw
  have hc : ComputableInPolyTime dec enc encAccThrCode := decAccThrCode.computableInPolyTime.comp hu
  have hbot := encAccThrCode_bottom_polyTime hc
  have htop := encAccThrCode_top_polyTime hc
  have hcan : ComputableInPolyTime
      (fun a : α => decide (encAccThrCode (dec a) = undelimit (w a))) enc encBool :=
    decide_eq' (hc.of_enc_eq (encD := encBits) fun _ => rfl) hu
  let rawOpt (a : α) : Option (Σ k, AccThrCircuit k 1) :=
    if encAccThrCode (dec a) = undelimit (w a) then
      (AccThrCircuit.ofCode (n a) 1 (dec a)).map fun G => ⟨n a, G⟩
    else none
  have hraw : ComputableInPolyTime rawOpt enc (encSilentOption (encAccThrCircuit 1)) :=
    ((bool_and' hcan
      (bool_and' (bool_and' (bool_and'
        (allWith (decide_eq' (length_list' (encIntLTFCode_weights_polyTime (snd _ _))) (fst _ _))
            hn hbot)
        (Circuits.computableInPolyTime_codeCheck Unbounded.computableInPolyTime_extArity
          (length_list' hbot) ((fst _ _).comp htop)))
        (decide_eq' (length_list' ((snd _ _).comp htop)) (const 1)))
        (binary_lt' (listGetDWithInput ((snd _ _).comp htop) (const 0) 0)
          (unary_to_binary.comp
            (unary_add' (length_list' hbot) (length_list' ((fst _ _).comp htop))))))).ite
      ((optionSome (encProd encUnary encAccThrCode)).comp (hn.prod hc)) (const none)).of_enc_eq
      fun a => by
        dsimp only [rawOpt, Function.comp_apply]
        by_cases hcanp : encAccThrCode (dec a) = undelimit (w a)
        · have hval := Bool.eq_iff_iff.mpr (isSome_ofCode_accThr_iff (n := n a) (dec a))
          simp only [hcanp, ↓reduceIte, decide_true, Bool.true_and, ← hval]
          rcases hof : AccThrCircuit.ofCode (n a) 1 (dec a) with _ | G
          · simp
          · simp [encAccThrCircuit_apply, AccThrCircuit.code_of_ofCode_eq_some hof, dec]
        · simp only [hcanp, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true,
            encSilentOption_none]
  have hdepth : ComputableInPolyTime (fun c : Σ k, AccThrCircuit k 1 => c.2.topDepth)
      (encAccThrCircuit 1) encUnary :=
    (Circuit.computableInPolyTime_circuitDepth (σ := Unbounded.extSignature)
      Unbounded.encExtOp 1).comp ((((length_list _).comp
        (encAccThrCode_bottom_polyTime computableInPolyTime_accThrCircuit_code)).prod
        (encAccThrCode_top_polyTime computableInPolyTime_accThrCircuit_code)).of_enc_eq
        (g := fun c : Σ k, AccThrCircuit k 1 =>
          (⟨c.2.bottomCount, c.2.top⟩ : Σ k, Circuit Unbounded.extSignature k 1))
        fun c => by simp [Circuit.encCircuit_apply, AccThrCircuit.code])
  refine (optionElimWithInput (body := fun _ c => if c.2.topDepth ≤ d then some c else none)
    hraw (const none)
    (ite_decide (unary_le' (hdepth.comp (snd enc (encAccThrCircuit 1))) (const d))
      ((optionSome (encAccThrCircuit 1)).comp (snd enc (encAccThrCircuit 1)))
      (const none))).of_enc_eq
    fun a => congrArg (encSilentOption (encAccThrCircuit 1)) ?_
  dsimp only [rawOpt, decodeAccThrWitness, dec]
  split_ifs with hcanp
  · cases AccThrCircuit.ofCode (n a) 1 (decAccThrCode.decode (undelimit (w a))) with
    | none => rfl
    | some G =>
      simp only [Option.map_some, Option.elim_some]
      split_ifs <;> rfl
  · rfl

/-! ### 5. Single-bit Cook–Levin compression for `badClauseDeMorganFn` -/

section ThrCompression

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  (tm : MultiTapeTM k Bool State) (cT dT cI : ℕ)

/-- Length of the query word `delimit xw ++ i` for a clause index `i` of `q` bits. -/
private def thrWordLen (xw : List Bool) (q : ℕ) : ℕ := 2 * xw.length + 1 + q

/-- Step bound of `tm` on the query words of `(xw, q)`. -/
private def thrSteps (xw : List Bool) (q : ℕ) : ℕ := cT * (thrWordLen xw q + 1) ^ dT

/-- Bound on all determined Cook–Levin variable indices of the run on `(xw, q)`. -/
private def thrWidth (xw : List Bool) (q : ℕ) : ℕ :=
  cI * (thrWordLen xw q + thrWordLen xw q + thrSteps cT dT xw q + 1) ^ cI

/-- Binary bit-width encoding variable indices `< thrWidth cT dT cI xw q`. -/
private def thrVarBits (xw : List Bool) (q : ℕ) : ℕ := Nat.log 2 (thrWidth cT dT cI xw q) + 1

/-- Index of the output variable `[true]` at the final step of the run. -/
private noncomputable def thrOutVar (xw : List Bool) (q : ℕ) : ℕ :=
  Var.index (Var.holds (k := k) (State := State) (thrSteps cT dT xw q) (.out (.one true)))

/-- Run-bit language for binary variable index `v` and live input `i`: on
`delimit xw ++ binaryWord (K xw) v ++ i`, decides whether variable `v` is true in `tm`'s run on
`delimit xw ++ i`. -/
private noncomputable def thrRunBit (K : List Bool → ℕ) (w : List Bool) : Bool :=
  let xw := undelimit w
  let rest := dropDelimited w
  let v := Cslib.BitString.binaryValue (rest.take (K xw))
  let i := rest.drop (K xw)
  let u := delimit xw ++ i
  decide (v ∈ (trueVars tm [] u (cT * (u.length + 1) ^ dT)).map Var.index)

omit [DecidableEq State] in
private theorem thrRunBit_eq {K : List Bool → ℕ} {xw i : List Bool} {v : ℕ} (hv : v < 2 ^ K xw) :
    thrRunBit tm cT dT K (delimit xw ++ (Cslib.BitString.binaryWord (K xw) v ++ i)) =
      decide (v ∈ (trueVars tm [] (delimit xw ++ i)
        (cT * ((delimit xw ++ i).length + 1) ^ dT)).map Var.index) := by
  have hlen := Cslib.BitString.length_binaryWord hv
  simp only [thrRunBit, undelimit_delimit_append, dropDelimited_delimit_append,
    List.take_left' hlen, List.drop_left' hlen, Cslib.BitString.binaryValue_binaryWord]

/-- Input-consistency clauses tying tableau cert bit `p` to `delimit xw` or live bit `i`. -/
private def thrCertClauses (xw : List Bool) (q p : ℕ) : CNF ℕ :=
  let W := thrWidth cT dT cI xw q
  if p < 2 * xw.length + 1 then
    [[(Nat.pair 1 p, (delimit xw).getD p false)]]
  else
    [[(Nat.pair 1 p, true), (W + (p - (2 * xw.length + 1)), false)],
     [(Nat.pair 1 p, false), (W + (p - (2 * xw.length + 1)), true)]]

/-- Single-bit Cook–Levin check formula: run tableau, input consistency clauses, and the unit
clause `[(thrOutVar, false)]` enforcing that the bad-clause evaluator returns `false`. -/
private noncomputable def thrCheckFormula (xw : List Bool) (q : ℕ) : CNF ℕ :=
  (runTableau tm [] (thrWordLen xw q) (thrSteps cT dT xw q)).relabel Var.index ++
    (List.range (thrWordLen xw q)).flatMap (thrCertClauses cT dT cI xw q) ++
    [[(thrOutVar (k := k) (State := State) cT dT xw q, false)]]

/-- Binary variable-index prefixes for the `thrWidth` copies of `G`. -/
private def thrCheckPrefixes (xw : List Bool) (q : ℕ) : List (List Bool) :=
  (List.range (thrWidth cT dT cI xw q)).map
    (Cslib.BitString.binaryWord (thrVarBits cT dT cI xw q))

private def thrCheckBits (xw : List Bool) (q : ℕ) :
    Fin (thrWidth cT dT cI xw q) → BitString (thrVarBits cT dT cI xw q) :=
  fun v => BitString.ofList _ (Cslib.BitString.binaryWord (thrVarBits cT dT cI xw q) v.val)

private theorem list_ofFn_thrCheckBits (xw : List Bool) (q : ℕ) :
    List.ofFn (fun p => List.ofFn (thrCheckBits cT dT cI xw q p)) =
      thrCheckPrefixes cT dT cI xw q := by
  refine List.ext_getElem (by simp [thrCheckPrefixes]) fun p _ h₂ => ?_
  have hp : p < thrWidth cT dT cI xw q := by simpa [thrCheckPrefixes] using h₂
  have hlt : p < 2 ^ thrVarBits cT dT cI xw q :=
    hp.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
  simp only [List.getElem_ofFn, thrCheckBits, thrCheckPrefixes, List.getElem_map,
    List.getElem_range]
  exact BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt)

omit [DecidableEq State] in
private theorem determined_thrOutVar (xw : List Bool) (q : ℕ) :
    Determined (([] : List Bool).length + thrWordLen xw q) (thrWordLen xw q) (thrSteps cT dT xw q)
      (Var.holds (k := k) (State := State) (thrSteps cT dT xw q) (.out (.one true))) :=
  Or.inr (Or.inl ⟨_, le_rfl, _, Feature.out_mem_basic _, rfl⟩)

private theorem vars_thrCheckFormula_lt
    (hI : ∀ n L T : ℕ, ∀ v : Var k State, Determined n L T v →
      Var.index v < cI * (n + L + T + 1) ^ cI)
    (xw : List Bool) (q : ℕ) :
    ∀ c ∈ thrCheckFormula tm cT dT cI xw q, ∀ l ∈ c, l.1 < thrWidth cT dT cI xw q + q := by
  have hind : ∀ v : Var k State, Determined (([] : List Bool).length + thrWordLen xw q)
      (thrWordLen xw q) (thrSteps cT dT xw q) v → Var.index v < thrWidth cT dT cI xw q :=
    fun v hv => by simpa [thrWidth] using hI _ _ _ v hv
  intro c hc l hl
  simp only [thrCheckFormula, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at hc
  rcases hc with (hc | ⟨p, hp, hc⟩) | rfl
  · simp only [CNF.relabel, List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    simp only [Clause.relabel, List.mem_map] at hl
    obtain ⟨⟨v, b⟩, hvb, rfl⟩ := hl
    have hv := hind v (determined_of_mem_vars_runTableau (CNF.mem_vars.2 ⟨c', hc', b, hvb⟩))
    simp only [Prod.map_fst]
    omega
  · have hcert : Nat.pair 1 p < thrWidth cT dT cI xw q := hind (Var.cert p) (Or.inl ⟨p, hp, rfl⟩)
    unfold thrCertClauses at hc
    dsimp only at hc
    have hpL : p < 2 * xw.length + 1 + q := hp
    split_ifs at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      simp only [List.mem_singleton] at hl
      subst hl
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl <;> dsimp only <;> omega
  · simp only [List.mem_singleton] at hl
    subst hl
    have hout : thrOutVar (k := k) (State := State) cT dT xw q < thrWidth cT dT cI xw q :=
      hind _ (determined_thrOutVar cT dT xw q)
    omega

private theorem eval_thrCertClauses (xw : List Bool) (q p : ℕ) (y : ℕ → Bool) :
    (thrCertClauses cT dT cI xw q p).eval y = true ↔
      y (Nat.pair 1 p) =
        if p < 2 * xw.length + 1 then (delimit xw).getD p false
        else y (thrWidth cT dT cI xw q + (p - (2 * xw.length + 1))) := by
  unfold thrCertClauses
  dsimp only
  split_ifs
  · simp [CNF.eval, Clause.eval, Literal.eval]
  · simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
      Bool.and_true, Bool.or_false]
    generalize y (Nat.pair 1 p) = u
    generalize y (thrWidth cT dT cI xw q + (p - (2 * xw.length + 1))) = v
    cases u <;> cases v <;> decide

private theorem eval_thrCheckFormula (xw : List Bool) (q : ℕ) (y : ℕ → Bool) :
    (thrCheckFormula tm cT dT cI xw q).eval y = true ↔
      (runTableau tm [] (thrWordLen xw q) (thrSteps cT dT xw q)).eval
          (fun v => y (Var.index v)) = true ∧
      (∀ p < thrWordLen xw q, y (Nat.pair 1 p) =
        if p < 2 * xw.length + 1 then (delimit xw).getD p false
        else y (thrWidth cT dT cI xw q + (p - (2 * xw.length + 1)))) ∧
      y (thrOutVar (k := k) (State := State) cT dT xw q) = false := by
  simp only [thrCheckFormula, CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel,
    CNF.eval_flatMap_eq_true_iff, List.mem_range, eval_thrCertClauses, CNF.eval_cons, CNF.eval_nil,
    Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true,
    beq_iff_eq, and_assoc]
  rfl

/-- Evaluation assignment fed to `Unbounded.cnfCheck` inside `accThrCheckCircuit`. -/
private def thrEvalAssign (m : ℕ) (xw : List Bool) (q : ℕ)
    (G : AccThrCircuit (thrVarBits cT dT cI xw q + q) 1) (i : BitString q) (v : ℕ) : Bool :=
  if h : v < thrWidth cT dT cI xw q + q then
    Fin.append (fun p : Fin (thrWidth cT dT cI xw q) =>
      G.eval m (Fin.append (thrCheckBits cT dT cI xw q p) i) 0) i ⟨v, h⟩
  else false

private theorem thrEvalAssign_certBit (m : ℕ) (xw : List Bool) (q : ℕ)
    (G : AccThrCircuit (thrVarBits cT dT cI xw q + q) 1) (i : BitString q) {p : ℕ}
    (hp : p < thrWordLen xw q) :
    (if p < 2 * xw.length + 1 then (delimit xw).getD p false
      else thrEvalAssign cT dT cI m xw q G i (thrWidth cT dT cI xw q + (p - (2 * xw.length + 1)))) =
      (delimit xw ++ List.ofFn i).getD p false := by
  have hfl : (delimit xw).length = 2 * xw.length + 1 := length_delimit xw
  split_ifs with hpo
  · simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : p < (delimit xw).length)]
  · have ht : p - (2 * xw.length + 1) < q := by
      unfold thrWordLen at hp
      omega
    have hlt : thrWidth cT dT cI xw q + (p - (2 * xw.length + 1)) < thrWidth cT dT cI xw q + q := by
      omega
    simp only [thrEvalAssign, hlt, ↓reduceDIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : (delimit xw).length ≤ p), hfl, List.getElem?_ofFn, ht,
      Option.getD_some]
    exact Fin.append_right _ i ⟨p - (2 * xw.length + 1), ht⟩

private theorem thrCheckCircuit_sound (m : ℕ) {f : List Bool → Bool}
    (hrun : ∀ w, (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).state = none ∧
      (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).output = [f w])
    (hI : ∀ n L T : ℕ, ∀ v : Var k State, Determined n L T v →
      Var.index v < cI * (n + L + T + 1) ^ cI)
    (xw : List Bool) (q : ℕ) (G : AccThrCircuit (thrVarBits cT dT cI xw q + q) 1)
    (hunsat : ⟨q, accThrCheckCircuit G (thrWidth cT dT cI xw q)
      (thrCheckBits cT dT cI xw q) (thrCheckFormula tm cT dT cI xw q)⟩ ∉ AccThrSAT m)
    (i : BitString q) :
    f (delimit xw ++ List.ofFn i) = false := by
  have hΦ := vars_thrCheckFormula_lt tm cT dT cI hI xw q
  have hev := (not_mem_AccThrSAT_accThrCheckCircuit_iff m G _ _ _ hΦ).1 hunsat i
  obtain ⟨hσ, hcertBit, houtF⟩ :=
    (eval_thrCheckFormula tm cT dT cI xw q (thrEvalAssign cT dT cI m xw q G i)).1 hev
  have hlen : (delimit xw ++ List.ofFn i).length = thrWordLen xw q := by simp [thrWordLen]
  have hcert : certWord (fun v : Var k State => thrEvalAssign cT dT cI m xw q G i (Var.index v))
      (thrWordLen xw q) = delimit xw ++ List.ofFn i := by
    refine List.ext_getElem (by simp [certWord, hlen]) fun p h₁ h₂ => ?_
    have hp : p < thrWordLen xw q := by simpa [certWord] using h₁
    simp only [certWord, List.getElem_map, List.getElem_range]
    change thrEvalAssign cT dT cI m xw q G i (Nat.pair 1 p) = _
    rw [hcertBit p hp, thrEvalAssign_certBit cT dT cI m xw q G i hp, List.getD_eq_getElem _ _ h₂]
  have heq := eq_runAssignment_of_eval_runTableau hσ (determined_thrOutVar cT dT xw q)
  rw [hcert] at heq
  have hT : thrSteps cT dT xw q = cT * ((delimit xw ++ List.ofFn i).length + 1) ^ dT := by
    rw [hlen]
    rfl
  obtain ⟨-, hout⟩ := hrun (delimit xw ++ List.ofFn i)
  have hval : thrEvalAssign cT dT cI m xw q G i
      (thrOutVar (k := k) (State := State) cT dT xw q) = f (delimit xw ++ List.ofFn i) := by
    rw [thrOutVar, heq, hT]
    simp only [runAssignment, List.nil_append, Feature.holds_out, hout]
    cases f (delimit xw ++ List.ofFn i) <;> rfl
  rw [← hval, houtF]

private theorem thrCheckCircuit_complete (m : ℕ) {f : List Bool → Bool} {K : List Bool → ℕ}
    (hrun : ∀ w, (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).state = none ∧
      (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).output = [f w])
    (hI : ∀ n L T : ℕ, ∀ v : Var k State, Determined n L T v →
      Var.index v < cI * (n + L + T + 1) ^ cI)
    (xw : List Bool) (q : ℕ) (hKq : K xw = thrVarBits cT dT cI xw q)
    (G : AccThrCircuit (thrVarBits cT dT cI xw q + q) 1)
    (hG : ∀ z, G.eval m z 0 = thrRunBit tm cT dT K (delimit xw ++ List.ofFn z))
    (hf : ∀ i : BitString q, f (delimit xw ++ List.ofFn i) = false) :
    ⟨q, accThrCheckCircuit G (thrWidth cT dT cI xw q)
      (thrCheckBits cT dT cI xw q) (thrCheckFormula tm cT dT cI xw q)⟩ ∉ AccThrSAT m := by
  have hΦ := vars_thrCheckFormula_lt tm cT dT cI hI xw q
  rw [not_mem_AccThrSAT_accThrCheckCircuit_iff m G _ _ _ hΦ]
  intro i
  set u := delimit xw ++ List.ofFn i
  have hlen : u.length = thrWordLen xw q := by simp [u, thrWordLen]
  have hT : thrSteps cT dT xw q = cT * (u.length + 1) ^ dT := by
    rw [hlen]
    rfl
  have hrunv : ∀ v : Var k State, Determined (([] : List Bool).length + thrWordLen xw q)
      (thrWordLen xw q) (thrSteps cT dT xw q) v →
      thrEvalAssign cT dT cI m xw q G i (Var.index v) = runAssignment tm [] u v := by
    intro v hv
    have hw : Var.index v < thrWidth cT dT cI xw q := by simpa [thrWidth] using hI _ _ _ v hv
    have hlt2 : Var.index v < 2 ^ thrVarBits cT dT cI xw q :=
      hw.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
    have hsumlt : Var.index v < thrWidth cT dT cI xw q + q := by omega
    simp only [thrEvalAssign, hsumlt, ↓reduceDIte]
    have hcast : (⟨Var.index v, hsumlt⟩ : Fin (thrWidth cT dT cI xw q + q)) =
        Fin.castAdd q ⟨Var.index v, hw⟩ := rfl
    rw [hcast, Fin.append_left _ i ⟨Var.index v, hw⟩, hG, List.ofFn_fin_append, thrCheckBits,
      BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt2), ← hKq,
      thrRunBit_eq tm cT dT (hKq.symm ▸ hlt2)]
    rw [← hlen, hT] at hv
    rw [← decide_mem_trueVars_eq_runAssignment hv]
    exact decide_eq_decide.2 (List.mem_map_of_injective Var.index_injective)
  refine (eval_thrCheckFormula tm cT dT cI xw q (thrEvalAssign cT dT cI m xw q G i)).2
    ⟨?_, fun p hp => ?_, ?_⟩
  · rw [CNF.eval_congr fun v hv => hrunv v (determined_of_mem_vars_runTableau hv)]
    exact eval_runTableau_runAssignment hlen
  · have h1 := hrunv (Var.cert p) (Or.inl ⟨p, hp, rfl⟩)
    change thrEvalAssign cT dT cI m xw q G i (Nat.pair 1 p) = u.getD p false at h1
    rw [h1, thrEvalAssign_certBit cT dT cI m xw q G i hp]
  · rw [thrOutVar, hrunv _ (determined_thrOutVar cT dT xw q), hT]
    obtain ⟨-, hout⟩ := hrun u
    simp only [runAssignment, List.nil_append, Feature.holds_out, hout]
    rw [show f u = false from hf i]
    rfl

private theorem computableInPolyTime_thrWordLen :
    ComputableInPolyTime (fun p : List Bool × ℕ => thrWordLen p.1 p.2)
      (encProd encBits encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2)
        (ComputableInPolyTime.length_bits.comp (.fst _ _)))
      (.const 1))
    (.snd _ _)

private theorem computableInPolyTime_thrSteps :
    ComputableInPolyTime (fun p : List Bool × ℕ => thrSteps cT dT p.1 p.2)
      (encProd encBits encUnary) encUnary :=
  ComputableInPolyTime.unary_mul' (.const cT)
    ((ComputableInPolyTime.unary_pow dT).comp
      (ComputableInPolyTime.unary_add' computableInPolyTime_thrWordLen (.const 1)))

private theorem computableInPolyTime_thrWidth :
    ComputableInPolyTime (fun p : List Bool × ℕ => thrWidth cT dT cI p.1 p.2)
      (encProd encBits encUnary) encUnary :=
  ComputableInPolyTime.unary_mul' (.const cI)
    ((ComputableInPolyTime.unary_pow cI).comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' computableInPolyTime_thrWordLen
            computableInPolyTime_thrWordLen)
          (computableInPolyTime_thrSteps cT dT))
        (.const 1)))

private theorem computableInPolyTime_thrVarBits :
    ComputableInPolyTime (fun p : List Bool × ℕ => thrVarBits cT dT cI p.1 p.2)
      (encProd encBits encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_log_two.comp (computableInPolyTime_thrWidth cT dT cI)) (.const 1)

attribute [local irreducible] thrVarBits

omit [DecidableEq State] in
private theorem computableInPolyTime_thrRunBit {K : List Bool → ℕ}
    (hK : ComputableInPolyTime K encBits encUnary) :
    ComputableInPolyTime (thrRunBit tm cT dT K) encBits encBool := by
  open ComputableInPolyTime in
  have hpref := ComputableInPolyTime.undelimit
  have hrest := ComputableInPolyTime.dropDelimited
  have hk := hK.comp hpref
  have hidx := bitsBinaryValue.comp (bitsTakeWithInput hrest hk)
  have hxw := bitsAppend (ComputableInPolyTime.delimit.comp hpref) (bitsDropWithInput hrest hk)
  have htv := (computableInPolyTime_trueVars tm).comp
    (((const []).prod hxw).prod
      (unary_mul' (const cT) ((unary_pow dT).comp (unary_add' (length_bits.comp hxw) (const 1)))))
  exact (anyWithInput
    (test := fun w v =>
      decide (v.index = Cslib.BitString.binaryValue (List.take (K (Encoding.undelimit w))
        (Encoding.dropDelimited w))))
    htv (decide_eq' ((@CookLevin.computableInPolyTime_index k State _).comp (snd _ _))
      (hidx.comp (fst _ _)))).of_enc_eq fun w => congrArg encBool <| by
        rw [thrRunBit, Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true, List.mem_map]
        exact exists_congr fun v => and_congr_right fun _ => by
          rw [decide_eq_true_eq, eq_comm]

private theorem computableInPolyTime_thrCheckFormula :
    ComputableInPolyTime (fun p : List Bool × ℕ => thrCheckFormula tm cT dT cI p.1 p.2)
      (encProd encBits encUnary) encCNF := by
  open ComputableInPolyTime in
  let encP := encProd encBits encUnary
  let encLit : Literal ℕ ↪ List Bool := encProd encNat encBool
  let encCl : Clause ℕ ↪ List Bool := encList encLit
  have hL := computableInPolyTime_thrWordLen
  have hS := computableInPolyTime_thrSteps cT dT
  have hq1 := fst encP encUnary
  have hp := snd encP encUnary
  have hxw := (fst encBits encUnary).comp hq1
  have hpre := unary_add' (unary_mul' (const 2) (length_bits.comp hxw)) (const 1)
  have hpair := unary_to_binary.comp (unary_pair.comp ((const 1).prod hp))
  have hvar2 := unary_to_binary.comp
    (unary_add' ((computableInPolyTime_thrWidth cT dT cI).comp hq1) (unary_sub' hp hpre))
  have mk1 {β γ : Type} {eb : β ↪ List Bool} {e : γ ↪ List Bool} {g : β → γ}
      (f : ComputableInPolyTime g eb e) := (cons e).comp (f.prod (const []))
  have hclauses : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => thrCertClauses cT dT cI q.1.1 q.1.2 q.2)
      (encProd encP encUnary) encCNF :=
    ite_decide (unary_lt' hp hpre)
      (mk1 (mk1 (hpair.prod (bitsGetDWithInput (ComputableInPolyTime.delimit.comp hxw) hp false))))
      ((cons encCl).comp ((((cons encLit).comp ((hpair.prod (const true)).prod
          (mk1 (hvar2.prod (const false))))).prod
        (mk1 ((cons encLit).comp ((hpair.prod (const false)).prod
          (mk1 (hvar2.prod (const true)))))))))
  exact (listAppend encCl).comp (((listAppend encCl).comp
    (((@CookLevin.computableInPolyTime_relabel k State _).comp
      ((computableInPolyTime_runTableau tm).comp ((const []).prod (hL.prod hS)))).prod
    (flatMapWithInput (range.comp hL) hclauses))).prod
    (mk1 (mk1 (((@CookLevin.computableInPolyTime_index k State _).comp
      ((@CookLevin.computableInPolyTime_holds k State _).comp
        (hS.prod (const (Feature.out (.one true)))))).prod (const false)))))

private theorem computableInPolyTime_thrCheckPrefixes :
    ComputableInPolyTime (fun p : List Bool × ℕ => thrCheckPrefixes cT dT cI p.1 p.2)
      (encProd encBits encUnary) (encList encBits) :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_thrWidth cT dT cI))
    (Cslib.Complexity.binaryWord_polyTime
      ((computableInPolyTime_thrVarBits cT dT cI).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))

/-- Total padded `ACC⁰ ∘ THR` certificate circuit for `(x, cert)`: splits `cert` in half into
`eW` (framing `uW`) and `eG` (framing the guessed `AccThrCircuit` `G` of `topDepth ≤ d`), and emits
either the padded `accThrCheckCircuit` or the always-satisfiable `constTrueAccThr`. -/
private noncomputable def thrCertCircuit (a : List Bool → ℕ) (d : ℕ)
    (p : List Bool × List Bool) : Σ n, AccThrCircuit n 1 :=
  let eW := p.2.take (p.2.length / 2)
  let eG := p.2.drop (p.2.length / 2)
  let xw := delimit p.1 ++ undelimit eW
  let q := a p.1
  let N := max q p.1.length
  let C : AccThrCircuit N 1 :=
    match decodeAccThrWitness d (thrVarBits cT dT cI xw q + q) eG with
    | some G =>
      padToAccThr (accThrCheckCircuit G (thrWidth cT dT cI xw q)
        (thrCheckBits cT dT cI xw q) (thrCheckFormula tm cT dT cI xw q)) N
    | none => constTrueAccThr N
  ⟨N, C⟩

private theorem topDepth_thrCertCircuit_le (a : List Bool → ℕ) (d : ℕ)
    (p : List Bool × List Bool) :
    (thrCertCircuit tm cT dT cI a d p).2.topDepth ≤ d + 3 := by
  dsimp only [thrCertCircuit]
  cases h : decodeAccThrWitness d
      (thrVarBits cT dT cI (delimit p.1 ++ undelimit (p.2.take (p.2.length / 2))) (a p.1) + a p.1)
      (p.2.drop (p.2.length / 2)) with
  | none => simp [constTrueAccThr, AccThrCircuit.topDepth]
  | some G =>
    have hGd := depth_of_decodeAccThrWitness_eq_some h
    have hchk := topDepth_accThrCheckCircuit_le G
      (thrWidth cT dT cI (delimit p.1 ++ undelimit (p.2.take (p.2.length / 2))) (a p.1))
      (thrCheckBits cT dT cI (delimit p.1 ++ undelimit (p.2.take (p.2.length / 2))) (a p.1))
      (thrCheckFormula tm cT dT cI (delimit p.1 ++ undelimit (p.2.take (p.2.length / 2))) (a p.1))
    change (accThrCheckCircuit G _ _ _).topDepth ≤ d + 3
    omega

private theorem computableInPolyTime_thrCertCircuit {a : List Bool → ℕ} (d : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary) :
    ComputableInPolyTime (thrCertCircuit tm cT dT cI a d)
      (encProd encBits encBits) (encAccThrCircuit 1) := by
  open ComputableInPolyTime in
  let encP := encProd encBits encBits
  let xw (p : List Bool × List Bool) := delimit p.1 ++ undelimit (p.2.take (p.2.length / 2))
  let N (p : List Bool × List Bool) := max (a p.1) p.1.length
  have hp1 := fst encBits encBits
  have hp2 := snd encBits encBits
  have hhalf := unary_div' (length_bits.comp hp2) (const 2)
  have hxw : ComputableInPolyTime xw encP encBits :=
    bitsAppend (ComputableInPolyTime.delimit.comp hp1)
      (ComputableInPolyTime.undelimit.comp (bitsTakeWithInput hp2 hhalf))
  have ha1 := ha.comp hp1
  have hxwa := hxw.prod ha1
  have hdec := computableInPolyTime_decodeAccThrWitness (enc := encP)
    (n := fun p => thrVarBits cT dT cI (xw p) (a p.1) + a p.1)
    (w := fun p => p.2.drop (p.2.length / 2))
    (unary_add' ((computableInPolyTime_thrVarBits cT dT cI).comp hxwa) ha1)
    (bitsDropWithInput hp2 hhalf) d
  have hN : ComputableInPolyTime N encP encUnary := unary_max' ha1 (length_bits.comp hp1)
  have hconst : ComputableInPolyTime (fun p => (N p, (constTrueAccThr (N p)).code))
      encP (encProd encUnary encAccThrCode) :=
    (hN.prod (encAccThrCode_mk_polyTime ((cons encIntLTFCode).comp
      ((encIntLTFCode_mk_polyTime (replicate hN (const 0)) (const 0)).prod (const [])))
      (const ([], [0])))).of_enc_eq fun p => congrArg (encProd encUnary encAccThrCode)
        (Prod.ext rfl (by
          simp [constTrueAccThr, AccThrCircuit.code, IntLTF.code, Circuit.code_wiring]))
  have hs1 := fst encP (encAccThrCircuit 1)
  have hbody : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × (Σ k, AccThrCircuit k 1) =>
        (N q.1, padToAccThrCode (a q.1.1) (N q.1) (accThrCheckCode (a q.1.1) q.2.2.code
          (thrCheckPrefixes cT dT cI (xw q.1) (a q.1.1))
          (thrCheckFormula tm cT dT cI (xw q.1) (a q.1.1)))))
      (encProd encP (encAccThrCircuit 1)) (encProd encUnary encAccThrCode) :=
    (hN.comp hs1).prod (computableInPolyTime_padToAccThrCode.comp
      (((ha1.comp hs1).prod (hN.comp hs1)).prod (computableInPolyTime_accThrCheckCode.comp
        (((ha1.comp hs1).prod (computableInPolyTime_accThrCircuit_code.comp
            (snd encP (encAccThrCircuit 1)))).prod
          (((computableInPolyTime_thrCheckPrefixes cT dT cI).comp (hxwa.comp hs1)).prod
            ((computableInPolyTime_thrCheckFormula tm cT dT cI).comp (hxwa.comp hs1)))))))
  refine (optionElimWithInput
    (body := fun (p : List Bool × List Bool) (c : Σ k, AccThrCircuit k 1) =>
      (N p, padToAccThrCode (a p.1) (N p) (accThrCheckCode (a p.1) c.2.code
        (thrCheckPrefixes cT dT cI (xw p) (a p.1)) (thrCheckFormula tm cT dT cI (xw p) (a p.1)))))
    hdec hconst hbody).of_enc_eq
    fun p => by
      dsimp only [thrCertCircuit, Function.comp_apply, xw, N]
      cases decodeAccThrWitness d (thrVarBits cT dT cI (xw p) (a p.1) + a p.1)
          (p.2.drop (p.2.length / 2)) with
      | none => simp [encAccThrCircuit_apply]
      | some G =>
        simp only [Option.map_some, Option.elim_some, encAccThrCircuit_apply]
        exact congrArg (encProd encUnary encAccThrCode) (Prod.ext rfl <| by
          rw [code_padToAccThr _ _ (le_max_left _ _), code_accThrCheckCircuit,
            list_ofFn_thrCheckBits])

private theorem thrCertCircuit_not_mem_imp {a : List Bool → ℕ} (m d : ℕ) {f : List Bool → Bool}
    (hrun : ∀ w, (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).state = none ∧
      (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).output = [f w])
    (hI : ∀ n L T : ℕ, ∀ v : Var k State, Determined n L T v →
      Var.index v < cI * (n + L + T + 1) ^ cI)
    {x cert : List Bool} (hunsat : thrCertCircuit tm cT dT cI a d (x, cert) ∉ AccThrSAT m)
    (i : BitString (a x)) :
    f (delimit (delimit x ++ undelimit (cert.take (cert.length / 2))) ++ List.ofFn i) = false := by
  dsimp only [thrCertCircuit] at hunsat
  cases hdec : decodeAccThrWitness d
      (thrVarBits cT dT cI (delimit x ++ undelimit (cert.take (cert.length / 2))) (a x) + a x)
      (cert.drop (cert.length / 2)) with
  | none => exact absurd (constTrueAccThr_mem_AccThrSAT m _) (hdec ▸ hunsat)
  | some G =>
    rw [hdec] at hunsat
    dsimp only at hunsat
    exact thrCheckCircuit_sound tm cT dT cI m hrun hI _ (a x) G
      ((padToAccThr_mem_AccThrSAT_iff m _ _ (le_max_left _ _)).2.mt hunsat) i

private theorem thrCertCircuit_not_mem_of {a : List Bool → ℕ} (m d : ℕ) {f : List Bool → Bool}
    {K : List Bool → ℕ}
    (hrun : ∀ w, (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).state = none ∧
      (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).output = [f w])
    (hI : ∀ n L T : ℕ, ∀ v : Var k State, Determined n L T v →
      Var.index v < cI * (n + L + T + 1) ^ cI)
    {x cert uW : List Bool} (huW : undelimit (cert.take (cert.length / 2)) = uW)
    (hKq : K (delimit x ++ uW) = thrVarBits cT dT cI (delimit x ++ uW) (a x))
    (G : AccThrCircuit (thrVarBits cT dT cI (delimit x ++ uW) (a x) + a x) 1)
    (hdec : decodeAccThrWitness d (thrVarBits cT dT cI (delimit x ++ uW) (a x) + a x)
      (cert.drop (cert.length / 2)) = some G)
    (hG : ∀ z, G.eval m z 0 = thrRunBit tm cT dT K (delimit (delimit x ++ uW) ++ List.ofFn z))
    (hf : ∀ i : BitString (a x), f (delimit (delimit x ++ uW) ++ List.ofFn i) = false) :
    thrCertCircuit tm cT dT cI a d (x, cert) ∉ AccThrSAT m := by
  subst huW
  dsimp only [thrCertCircuit]
  rw [hdec]
  dsimp only
  exact (padToAccThr_mem_AccThrSAT_iff m _ _ (le_max_left _ _)).1.mt
    (thrCheckCircuit_complete tm cT dT cI m hrun hI _ (a x) hKq G hG hf)

end ThrCompression

/-! ### 6. Universal `ACC⁰ ∘ THR` circuits for `P` and parametric hard-formula transfer -/

/-- Prefix-hardwired `AccThrCircuit` with quasi-polynomial weight-counting code length for any
language `L ∈ P encBits`, assuming quasi-polynomial `RealAccThrCircuit` of `topDepth ≤ d` for
`circuitEvalLanguage`. Hardwiring adds zero extra top depth. -/
private theorem exists_accThr_prefix_of_circuitEval {d m : ℕ} {s : ℕ → ℕ}
    (hs : QuasipolynomiallyBounded s)
    (hEval : ∀ N, ∃ C : RealAccThrCircuit N 1,
      (∀ x, C.eval m x = single (circuitEvalLanguage.slice N) x) ∧
      C.topDepth ≤ d ∧ C.size ≤ s N)
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ P encBits) :
    ∃ cG kG : ℕ, ∀ (p : List Bool) (n : ℕ), ∃ G : AccThrCircuit n 1,
      (∀ z : BitString n, G.eval m z 0 = true ↔ p ++ List.ofFn z ∈ L) ∧
      G.topDepth ≤ d ∧
      (encAccThrCode G.code).length ≤ 2 ^ (cG * (Nat.log 2 (p.length + n) + 1) ^ kG) := by
  obtain ⟨t, htm, htq, hst⟩ := hs.exists_monotone
  obtain ⟨D, poly, hpoly, hD⟩ := mem_PPoly_iff_exists_circuits.1
    (mem_PPolyOn_encBits_iff.1 (P_subset_PPolyOn hL))
  obtain ⟨cp, kp, hpoly_le⟩ := polynomiallyBounded_iff_le.1 hpoly
  let P_in (N : ℕ) : ℕ := N + 124 * (cp * (N + 1) ^ kp + 1) * (N + cp * (N + 1) ^ kp + 2)
  let U (N : ℕ) : ℕ := t (P_in N) + P_in N + 2
  have hP_poly : PolynomiallyBounded P_in := by
    dsimp only [P_in]
    fun_prop
  obtain ⟨cG, kG, hB_le⟩ := ((QuasipolynomiallyBounded.const (81 + 128 * (m + 1))).mul
    ((((htq.comp (.of_polynomiallyBounded hP_poly)).add
      (.of_polynomiallyBounded hP_poly)).add (.const 2)).pow 4)).exists_le_two_pow_log_succ
  refine ⟨cG, kG, fun p n => ?_⟩
  set N := p.length + n
  set M := (evalPrefix (D N)).length + N
  obtain ⟨U_real, hUeval, hUd, hUs⟩ := hEval M
  obtain ⟨U₀, hU₀eval, -, hU₀s, hU₀d, hU₀w, hU₀t⟩ := U_real.exists_intLTF_equiv
  let U_L : AccThrCircuit N 1 := U₀.hardwirePrefix (BitString.ofList _ (evalPrefix (D N)))
  let G₀ : AccThrCircuit n 1 := U_L.hardwirePrefix (BitString.ofList _ p)
  obtain ⟨G, hGe, -, -, hGd, -, hGcode⟩ := G₀.exists_length_encCode_le m
  refine ⟨G, fun z => ?_,
    hGd.trans (by simpa [G₀, U_L, AccThrCircuit.topDepth_hardwirePrefix, hU₀d] using hUd), ?_⟩
  · rw [congrFun hGe z, AccThrCircuit.eval_hardwirePrefix, AccThrCircuit.eval_hardwirePrefix,
      hU₀eval, hUeval, single_apply, Language.slice_eq_true_iff, List.ofFn_fin_append,
      BitString.ofFn_ofList rfl, mem_circuitEvalLanguage_evalPrefix,
      congrFun ((hD N).2 (Fin.append (BitString.ofList _ p) z)) 0,
      single_apply, Language.slice_eq_true_iff, List.ofFn_fin_append, BitString.ofFn_ofList rfl]
  · have hM_le : M ≤ P_in N := by
      have := length_evalPrefix_le_of_le (m := N) (M := N) le_rfl (D N)
        ((hD N).1.trans (hpoly_le N))
      dsimp only [M, P_in]
      omega
    set u := U N
    have hG₀s : G₀.size ≤ t (P_in N) := hU₀s.le.trans ((hUs.trans (hst M)).trans (htm hM_le))
    have hG₀u : G₀.size + 1 ≤ u := by
      dsimp only [u, U]
      omega
    have hMu : M + 2 ≤ u := by
      dsimp only [u, U]
      omega
    have hwb : G₀.maxWeightBits + 1 ≤ 4 * u ^ 2 := by
      have hU₀wb := maxWeightBits_le_of_weightBound U₀ hU₀w hU₀t
      have h1 : G₀.maxWeightBits ≤
          U₀.maxWeightBits + ((evalPrefix (D N)).length + 1).size + (p.length + 1).size :=
        (U_L.maxWeightBits_hardwirePrefix_le (BitString.ofList _ p)).trans
          (Nat.add_le_add_right
            (U₀.maxWeightBits_hardwirePrefix_le (BitString.ofList _ (evalPrefix (D N)))) _)
      have h5 : (M + 1) * (Nat.log 2 (M + 1) + 1) ≤ u ^ 2 :=
        (Nat.mul_le_mul (by omega)
          ((Nat.add_le_add_right (Nat.log_le_self 2 _) 1).trans (by omega))).trans_eq (sq u).symm
      have hu2 := Nat.le_self_pow two_ne_zero u
      have hs1 := Nat.size_le_self ((evalPrefix (D N)).length + 1)
      have hs2 := Nat.size_le_self (p.length + 1)
      dsimp only [M] at hMu ⊢
      omega
    have h1 : 20 * G₀.bottomCount * (n + 1) * (G₀.maxWeightBits + 1) ≤ 80 * u ^ 4 :=
      (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 20 ((Nat.le_add_right _ _).trans (by omega : G₀.size ≤ u)))
        (show n + 1 ≤ u by
          dsimp only [M, N] at hMu
          omega)) hwb).trans_eq <| by
        rw [show u ^ 4 = u * (u * u ^ 2) by rw [pow_succ', pow_succ']]
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm u 4, Nat.mul_left_comm u 4, ← Nat.mul_assoc 20 4]
    have h2 : 32 * (max m 1 * G₀.size + 1) * (G₀.size + 1) * (G₀.top.size + 1 + 1) ≤
        128 * (m + 1) * u ^ 4 := by
      have ha : max m 1 * G₀.size + 1 ≤ (m + 1) * u :=
        (Nat.add_le_add_left (le_max_right m 1) _).trans
          ((Nat.mul_add_one (max m 1) G₀.size).symm.le.trans (Nat.mul_le_mul (by omega) hG₀u))
      have hGt : G₀.top.size ≤ u := (Nat.le_add_left _ _).trans (by omega : G₀.size ≤ u)
      exact ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 32 ha) hG₀u)
          (by omega : G₀.top.size + 1 + 1 ≤ 2 * u)).trans_eq <| by
            rw [show u ^ 3 = u * (u * u) by rw [pow_succ', pow_succ', pow_one]]
            simp only [Nat.mul_assoc]
            rw [Nat.mul_left_comm u 2, Nat.mul_left_comm u 2, Nat.mul_left_comm (m + 1) 2,
              ← Nat.mul_assoc 32 2]).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 64 ≤ 128))
          (Nat.pow_le_pow_right (by omega) (by decide)))
    exact (hGcode.trans (show _ ≤ (81 + 128 * (m + 1)) * u ^ 4 by
      have hu4 := Nat.one_le_pow 4 u (by omega)
      rw [Nat.add_mul]
      omega)).trans (hB_le N)

private theorem length_gatesOutputWord_le_two_pow_nthRoot {r_W cr kr c n r : ℕ}
    (W : Circuit signature r 1) (hr : r ≤ cr * (n + 1) ^ kr)
    (hWs : W.size ≤ c * 2 ^ Nat.nthRoot (2 * r_W) n)
    (hNW : 62 * (c + 1) * (cr + c + 2) * (n + 1) ^ kr * 2 ^ (2 * Nat.nthRoot (2 * r_W) n) ≤
      2 ^ Nat.nthRoot r_W n) :
    (gatesOutputWord W).length ≤ 2 ^ Nat.nthRoot r_W n := by
  set tW := Nat.nthRoot (2 * r_W) n
  have h1 : 1 ≤ 2 ^ tW := Nat.one_le_two_pow
  have h2 : 1 ≤ (n + 1) ^ kr := Nat.pow_pos (Nat.succ_pos _)
  have hfa : c * 2 ^ tW + 1 ≤ (c + 1) * 2 ^ tW := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hfb : cr * (n + 1) ^ kr + c * 2 ^ tW + 2 ≤ (cr + c + 2) * (n + 1) ^ kr * 2 ^ tW := by
    have ha := Nat.mul_le_mul_left cr (Nat.le_mul_of_pos_right ((n + 1) ^ kr) h1)
    have hb := Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left (2 ^ tW) h2)
    have hc := Nat.mul_le_mul_left 2 (Nat.mul_pos h2 h1)
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  exact ((Boolean.length_gatesOutputWord_le_of_le hr W hWs).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 62 hfa) hfb).trans_eq <| by
      rw [two_mul, pow_add]
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (2 ^ tW), Nat.mul_left_comm (2 ^ tW)])).trans hNW

private theorem exists_cert_split (uW cG : List Bool) {k : ℕ}
    (huW : uW.length ≤ 2 ^ k) (hcG : cG.length ≤ 2 ^ k) :
    ∃ cert : List Bool, cert.length = 8 * 2 ^ k + 0 ∧
      undelimit (cert.take (cert.length / 2)) = uW ∧
      ∃ pad : List Bool, cert.drop (cert.length / 2) = delimit cG ++ pad := by
  set B := 2 ^ k
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hpad (v : List Bool) (hv : v.length ≤ B) :
      (delimit v ++ List.replicate (4 * B - (delimit v).length) false).length = 4 * B := by
    simp only [List.length_append, length_delimit, List.length_replicate]
    omega
  set eW := delimit uW ++ List.replicate (4 * B - (delimit uW).length) false
  set eG := delimit cG ++ List.replicate (4 * B - (delimit cG).length) false
  have hW : eW.length = 4 * B := hpad uW huW
  have hG : eG.length = 4 * B := hpad cG hcG
  have hhalf : (eW ++ eG).length / 2 = eW.length := by
    simp only [List.length_append, hW, hG]
    omega
  exact ⟨eW ++ eG, by
      rw [List.length_append, hW, hG, Nat.add_zero, ← two_mul, ← Nat.mul_assoc]
      rfl,
    by rw [hhalf, List.take_left, undelimit_delimit_append],
    List.replicate (4 * B - (delimit cG).length) false, by rw [hhalf, List.drop_left]⟩

attribute [local irreducible] thrVarBits

/-- **Parametric hard-formula transfer for `ACC⁰[m] ∘ THR`**: the hard-formula step for
[MurrayWilliams2018], Theorem 1.3 (composed with `exists_accThrSAT_decider` from
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrSAT` to prove
`not_forall_NQuasiP_quasiPoly_ACC0Thr` and `not_forall_NQuasiP_mem_ACC0Thr` in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr`). If satisfiability of
`ACC⁰[m] ∘ THR` circuits of top depth
at most `d + 3` has a faster-than-brute-force algorithm (`HasFastAccThrSAT m (d + 3)`), and
`circuitEvalLanguage` has real-weight `ACC⁰[m] ∘ THR` circuits of top depth at most `d` and
quasi-polynomial size `s`, then there exist `r > 0`, a language `H` in `NTIME encBits (2 ^ ·)`,
and a quasilinear succinct 3-CNF reduction `R : CookLevin.Quasilinear.PolySuccinctReduction H` such
that for every `c` and `N₀`, some `x ∈ H` of length at least `N₀` has a formula satisfied by no De
Morgan circuit of size at most `c * 2 ^ Nat.nthRoot r |x|`, with variables read in binary. -/
theorem exists_hard_formula_deMorgan_of_accThrSAT {d m : ℕ}
    (hSAT : HasFastAccThrSAT m (d + 3))
    {s : ℕ → ℕ} (hs : QuasipolynomiallyBounded s)
    (hEval : ∀ N, ∃ C : RealAccThrCircuit N 1,
      (∀ x, C.eval m x = single (circuitEvalLanguage.slice N) x) ∧
      C.topDepth ≤ d ∧ C.size ≤ s N) :
    ∃ (r : ℕ) (H : Set (List Bool)) (R : CookLevin.Quasilinear.PolySuccinctReduction H),
      0 < r ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧ ∀ c N₀ : ℕ, ∃ x ∈ H, N₀ ≤ x.length ∧
        ∀ C : Circuit signature (R.variableBits x) 1,
          C.size ≤ c * 2 ^ Nat.nthRoot r x.length →
          (R.formula x).eval (fun v => C.eval interpretation
            (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = false := by
  classical
  obtain ⟨r_G, δ, c₀, hrG_pos, hδ, -, hc₀, hNTIME⟩ :=
    exists_ntime_of_padded_unsat_of_fastSAT hSAT
  obtain ⟨H, hH_mem, hH_ne⟩ := exists_mem_NTIME_two_pow_forall_exists_length_ge hδ hc₀
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH_mem
  obtain ⟨t, s₀, ht, -, k, State, hfin, tm, htm⟩ := computableInPolyTime_badClauseDeMorganFn R
  obtain ⟨cT, dT, ht_le⟩ := polynomiallyBounded_iff_le.mp ht
  have := Fintype.ofFinite State
  have hrun : ∀ w, (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).state = none ∧
      (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).output = [badClauseDeMorganFn R w] :=
    fun w => (htm w).runFrom_of_le (ht_le _)
  obtain ⟨cI, hI⟩ := exists_index_lt_of_determined k State
  let K : List Bool → ℕ := fun xw => thrVarBits cT dT cI xw (R.addressBits (undelimit xw))
  have hK_poly0 := (computableInPolyTime_thrVarBits cT dT cI).comp
    ((ComputableInPolyTime.id' (encIn := encBits)).prod
      (R.addressBits_polyTime.comp ComputableInPolyTime.undelimit))
  have hK_poly : ComputableInPolyTime K encBits encUnary :=
    hK_poly0.of_enc_eq fun _ => congrArg encUnary rfl
  let L_run : Language Bool := {w | thrRunBit tm cT dT K w = true}
  obtain ⟨cG, kG, hG_circ⟩ := exists_accThr_prefix_of_circuitEval hs hEval (L := L_run)
    ⟨_, computableInPolyTime_thrRunBit tm cT dT hK_poly, fun _ => Iff.rfl⟩
  obtain ⟨cN, kN, hN_le⟩ :=
    (((((ComputableInPolyTime.encoding_length encBits).comp
        .delimit).of_enc_eq fun _ => rfl).unary_add' hK_poly).unary_add'
      (R.addressBits_polyTime.comp .undelimit)).polyBounded_length.exists_le
  obtain ⟨cG', kG', hQG_le⟩ :=
    ((QuasipolynomiallyBounded.of_le_two_pow_log_succ (c := cG) (k := kG) fun _ => le_rfl).comp
      (.of_polynomiallyBounded (by fun_prop : PolynomiallyBounded fun z =>
        cN * (2 * z + 2) ^ kN))).exists_le_two_pow_log_succ
  set r_W : ℕ := (kG' + 1) * r_G
  have hrW_pos : 0 < r_W := Nat.mul_pos (Nat.succ_pos _) hrG_pos
  obtain ⟨Tℓ, Sℓ, Cℓ, dℓ, hℓO, hTℓ⟩ := exists_computableInO_two_pow_nthRoot r_G 8 0
  let a : ℕ := dℓ + 10
  have hℓO' := hℓO.mono_time
    (T' := fun x => a * ((x.length + 1) ^ a * 2 ^ (a * Nat.nthRoot r_G x.length))) Cℓ fun x => by
    have h1 : Tℓ x ≤ Cℓ * ((x.length + 1) ^ a * 2 ^ (a * Nat.nthRoot r_G x.length)) :=
      (hTℓ x).trans ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left Cℓ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right dℓ 10))
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_right dℓ 10))))))
    exact h1.trans (Nat.mul_le_mul_left Cℓ
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_succ _)))
  let L_check : Set (List Bool) := {x | ∃ cert : List Bool,
    cert.length = 8 * 2 ^ Nat.nthRoot r_G x.length + 0 ∧
      thrCertCircuit tm cT dT cI R.addressBits d (x, cert) ∉ AccThrSAT m}
  have hL_ntime : L_check ∈
      NTIME encBits (fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊) :=
    hNTIME (thrCertCircuit tm cT dT cI R.addressBits d) L_check a (5 + R.slack)
      hℓO' (computableInPolyTime_thrCertCircuit tm cT dT cI d R.addressBits_polyTime)
      (fun x w hw => by
        have ha1 := Nat.le_mul_of_pos_right (x.length + 1)
          (Nat.one_le_two_pow (n := Nat.nthRoot r_G x.length))
        have hb1 := Nat.le_mul_of_pos_left (2 ^ Nat.nthRoot r_G x.length)
          (show 0 < x.length + 1 from Nat.succ_pos _)
        have hpair : (encProd encBits encBits (x, w)).length + 1 ≤
            10 * ((x.length + 1) * 2 ^ Nat.nthRoot r_G x.length) := by
          simp only [length_encProd, encBits_apply, hw]
          omega
        exact hpair.trans (Nat.mul_le_mul (Nat.le_add_left 10 dℓ) (Nat.mul_le_mul
          (Nat.le_self_pow (Nat.succ_ne_zero _) _)
          (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))))
      (fun x w => topDepth_thrCertCircuit_le tm cT dT cI R.addressBits d (x, w))
      (fun x _ => le_max_right (R.addressBits x) x.length)
      (fun x _ => max_le (R.addressBits_le_mul x)
        ((Nat.le_add_right x.length _).trans (Nat.le_add_right _ _)))
      (fun _ => Iff.rfl)
  have hL_sub : L_check ⊆ H := fun x ⟨cert, _, hunsat⟩ =>
    (R.mem_iff x).2 ⟨deMorganWordAssign (R.variableBits x)
      (undelimit (cert.take (cert.length / 2))),
      (CNF.eval_map_eq_true_iff _ _ _).2 fun idx hidx => by
      have hbad := thrCertCircuit_not_mem_imp tm cT dT cI m d hrun hI hunsat
        (BitString.ofList (R.addressBits x) (Cslib.BitString.binaryWord (R.addressBits x) idx))
      rwa [BitString.ofFn_ofList (Cslib.BitString.length_binaryWord (List.mem_range.1 hidx)),
        badClauseDeMorganFn_delimit, Cslib.BitString.binaryValue_binaryWord,
        Bool.not_eq_false'] at hbad⟩
  obtain ⟨cr, kr, hr_le⟩ := R.variableBits_polyTime.polyBounded_length.exists_le
  refine ⟨2 * r_W, H, R, Nat.mul_pos (by decide) hrW_pos, hH_mem, fun c N₀ => ?_⟩
  obtain ⟨N_W, hNW⟩ := eventually_atTop.1 (Nat.eventually_mul_pow_mul_two_pow_nthRoot_le
    hrW_pos (by omega : r_W < 2 * r_W) (62 * (c + 1) * (cr + c + 2)) kr 2)
  obtain ⟨N_G, hNG⟩ := eventually_atTop.1
    (Nat.eventually_two_pow_log_pow_le_two_pow_nthRoot hrG_pos cG' kG' 1 1 1)
  obtain ⟨x, hxlen, hne⟩ := hH_ne L_check hL_ntime (max N₀ (max N_G N_W))
  obtain ⟨hxN₀, hxG, hxW⟩ : N₀ ≤ x.length ∧ N_G ≤ x.length ∧ N_W ≤ x.length := by
    simpa only [max_le_iff] using hxlen
  have hxH : x ∈ H := by_contra fun h => hne ⟨fun h' => absurd h' h, fun h' => absurd (hL_sub h') h⟩
  refine ⟨x, hxH, hxN₀, fun W hWs => Bool.eq_false_iff.2 fun hWsat =>
      hne ⟨fun _ => ?_, fun _ => hxH⟩⟩
  set uW := gatesOutputWord W
  have hWlen : uW.length ≤ 2 ^ Nat.nthRoot r_W x.length :=
    length_gatesOutputWord_le_two_pow_nthRoot W (by simpa [encUnary_apply] using hr_le x) hWs
      (hNW x.length hxW)
  set xw := delimit x ++ uW
  have hux : undelimit xw = x := undelimit_delimit_append x uW
  have hKq : K xw = thrVarBits cT dT cI xw (R.addressBits x) := by simp only [K, hux]
  obtain ⟨G, hGeval, hGd, hGcode⟩ :=
    hG_circ (delimit xw) (thrVarBits cT dT cI xw (R.addressBits x) + R.addressBits x)
  have hGlen : (encAccThrCode G.code).length ≤ 2 ^ Nat.nthRoot r_G x.length := by
    have harg : (delimit xw).length + (thrVarBits cT dT cI xw (R.addressBits x) + R.addressBits x) ≤
        cN * (2 * (x.length + uW.length) + 2) ^ kN := by
      rw [← hKq, ← Nat.add_assoc, ← congrArg R.addressBits hux]
      exact (show (delimit xw).length + K xw + R.addressBits (undelimit xw) ≤
          cN * (xw.length + 1) ^ kN by simpa [encUnary_apply, encBits_apply] using hN_le xw).trans
        (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left
          (by simp only [xw, List.length_append, length_delimit]; omega) kN))
    exact (hGcode.trans ((Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.log_mono_right (b := 2) harg) 1) kG))).trans
      (hQG_le (x.length + uW.length)))).trans
      (hNG x.length hxG x.length uW.length (by simp) (by simpa using hWlen))
  obtain ⟨cert, hcert_len, huW_eq, pad, hcert_drop⟩ := exists_cert_split uW (encAccThrCode G.code)
    (hWlen.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_self_pow (Nat.succ_ne_zero kG') _).trans
        (Nat.nthRoot_pow_le_nthRoot (Nat.succ_ne_zero kG') hrG_pos.ne' x.length)))) hGlen
  refine ⟨cert, hcert_len,
    thrCertCircuit_not_mem_of tm cT dT cI m d hrun hI huW_eq hKq G
      (hcert_drop.symm ▸ decodeAccThrWitness_delimit_append G hGd pad)
      (fun z => Bool.eq_iff_iff.2 (hGeval z)) fun i => ?_⟩
  rw [badClauseDeMorganFn_delimit, Bool.not_eq_false']
  rw [CookLevin.Quasilinear.PolySuccinctReduction.formula, CNF.eval_map_eq_true_iff] at hWsat
  rw [← hWsat _ (List.mem_range.2 (by simpa [List.length_ofFn] using
      Cslib.BitString.binaryValue_lt_two_pow (List.ofFn i))),
    Clause.eval, Clause.eval, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact exists_congr fun l => and_congr_right fun hl => by
    simp only [Literal.eval, uW, deMorganWordAssign_gatesOutputWord W (R.clause_lt x _ l hl)]

/-! ### 7. Checked boundary witnesses -/

private theorem eval_cnf_contradiction (assign : ℕ → Bool) :
    CNF.eval assign [[(0, true)], [(0, false)]] = false := by
  cases h : assign 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h]

private theorem eval_cnf_tautology (assign : ℕ → Bool) :
    CNF.eval assign [[(0, true), (0, false)]] = true := by
  cases h : assign 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h]

/-- Concrete `accThrCheckCircuit` on a 1-bit prefix, 1-bit live input, depth-1 `MOD_2` circuit
with negative weights: verifies `topDepth ≤ G.topDepth + 3` (`≤ 1 + 3`), satisfiability on a
violated formula, unsatisfiability on a satisfied formula, and `decodeAccThrWitness` roundtrip and
depth rejection. -/
private example :
    let g₀ : IntLTF (1 + 1) := ⟨![2, -1], 1⟩
    let g₁ : IntLTF (1 + 1) := ⟨![-1, 2], 1⟩
    let G : AccThrCircuit (1 + 1) 1 :=
      ⟨2, ![g₀, g₁], Circuit.oneGate (σ := Unbounded.extSignature) (.gate 2) id⟩
    let bits : Fin 2 → BitString 1 := ![![false], ![true]]
    let Φ_bad : CNF ℕ := [[(0, true)], [(0, false)]]
    let Φ_ok : CNF ℕ := [[(0, true), (0, false)]]
    let C_bad : AccThrCircuit 1 1 := accThrCheckCircuit G 2 bits Φ_bad
    let C_ok : AccThrCircuit 1 1 := accThrCheckCircuit G 2 bits Φ_ok
    C_bad.topDepth ≤ G.topDepth + 3 ∧
    C_bad.topDepth ≤ 1 + 3 ∧
    (⟨1, C_bad⟩ ∈ AccThrSAT 2) ∧
    (⟨1, C_ok⟩ ∉ AccThrSAT 2) ∧
    decodeAccThrWitness 1 (1 + 1) (delimit (encAccThrCode G.code) ++ [true]) = some G ∧
    decodeAccThrWitness 0 (1 + 1) (delimit (encAccThrCode G.code) ++ [true]) = none :=
  let g₀ : IntLTF (1 + 1) := ⟨![2, -1], 1⟩
  let g₁ : IntLTF (1 + 1) := ⟨![-1, 2], 1⟩
  let G : AccThrCircuit (1 + 1) 1 :=
    ⟨2, ![g₀, g₁], Circuit.oneGate (σ := Unbounded.extSignature) (.gate 2) id⟩
  let bits : Fin 2 → BitString 1 := ![![false], ![true]]
  let Φ_bad : CNF ℕ := [[(0, true)], [(0, false)]]
  let Φ_ok : CNF ℕ := [[(0, true), (0, false)]]
  have hGd : G.topDepth = 1 :=
    Circuit.depth_oneGate (σ := Unbounded.extSignature) (.gate 2) id
  have hΦ_bad : ∀ c ∈ Φ_bad, ∀ l ∈ c, l.1 < 2 + 1 := by decide
  have hΦ_ok : ∀ c ∈ Φ_ok, ∀ l ∈ c, l.1 < 2 + 1 := by decide
  ⟨topDepth_accThrCheckCircuit_le G 2 bits Φ_bad,
   (topDepth_accThrCheckCircuit_le G 2 bits Φ_bad).trans (Nat.add_le_add_right hGd.le 3),
   ⟨![false], (eval_accThrCheckCircuit 2 G 2 bits Φ_bad hΦ_bad ![false]).trans
     (congrArg Bool.not (eval_cnf_contradiction _))⟩,
   (not_mem_AccThrSAT_accThrCheckCircuit_iff 2 G 2 bits Φ_ok hΦ_ok).2 fun _ =>
     eval_cnf_tautology _,
   decodeAccThrWitness_delimit_append G hGd.le [true],
   decodeAccThrWitness_eq_none_of_topDepth_gt G (Nat.lt_of_lt_of_eq Nat.zero_lt_one hGd.symm)
     [true]⟩

end Cslib.Circuits.Boolean.SymAnd
