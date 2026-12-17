/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.List.GetD

/-!
# Encodings and polynomial-time evaluation for unbounded-fan-in rational formulas and circuits

This module provides canonical binary encodings and certified multi-tape polynomial-time
evaluators and syntactic predicates for unbounded-fan-in arithmetic formulas (`SPFormula ℚ n`)
and circuits (`SPCircuit ℚ n`):

1. **Operation encoding (`SigmaPiOp.equivSum`, `SigmaPiOp.encoding`):** encodes
   `SigmaPiOp K` via `List K ⊕ (ℕ ⊕ K)`, mapping `.add _ c` to `List.ofFn c`, `.mul m` to
   binary `m`, and `.const a` to `a`.
2. **Formula encoding (`SPFormula.toRPN`, `encRatSPFormula`):** serializes an `SPFormula ℚ n`
   by its unary input count `n` and its injective postorder (Reverse Polish Notation) token list
   `SPFormula.toRPN F : List (ℕ ⊕ SigmaPiOp ℚ)` of exact length `F.nodeCount`. Computing
   `F.nodeCount` and `F.productDepth` in unary, and exact rational evaluation at any natural-number
   input vector `xs : List ℕ`, all run in deterministic polynomial time
   (`computableInPolyTime_spFormula_nodeCount`, `computableInPolyTime_spFormula_productDepth`,
   `computableInPolyTime_evalSPFormula`) with no depth restriction, because every formula constant
   and input leaf enters the tree once.
3. **Circuit encoding (`encRatSPCircuit`):** reuses
   `Circuit.encCircuit (SigmaPiOp.encoding encRat) 1`. Computing `C.productDepth`, `C.wireCount`,
   and `C.wireSize` in unary and deciding `C.IsSimple` run in polynomial time
   (`computableInPolyTime_spCircuit_productDepth`, `computableInPolyTime_spCircuit_isSimple`,
   `computableInPolyTime_spCircuit_wireCount`, `computableInPolyTime_spCircuit_wireSize`), with
   linear encoding bound `wireSize_add_one_le_length_encRatSPCircuit`. For every fixed product-depth
   bound `Δ`, `evalSPCircuitBounded Δ` precomputes the per-wire product-depth table via
   `Circuit.rawDepthWithTable SigmaPiOp.mulCost` and zeroes any gate with product-depth `> Δ`
   (including unreachable dead gates), guaranteeing polynomial bit-length unconditionally across
   all inputs (`computableInPolyTime_evalSPCircuitBounded`) while agreeing exactly with
   `C.eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ)) 0` whenever
   `C.productDepth ≤ Δ` (`evalSPCircuitBounded_eq_eval`).

## Main definitions

* `Cslib.Circuits.Arithmetic.SigmaPiOp.equivSum`,
  `Cslib.Circuits.Arithmetic.SigmaPiOp.encoding`: binary encoding of `SigmaPiOp`.
* `Cslib.Circuits.Arithmetic.SPFormula.toRPN`: injective postorder token list of an `SPFormula`.
* `Cslib.Circuits.Arithmetic.encRatSPToken`,
  `Cslib.Circuits.Arithmetic.encRatSPFormula`,
  `Cslib.Circuits.Arithmetic.encRatSPFormulaInput`: encodings of rational `SPFormula`s and
  formula-input pairs.
* `Cslib.Circuits.Arithmetic.encRatSPCircuit`,
  `Cslib.Circuits.Arithmetic.encRatSPCircuitInput`: encodings of rational `SPCircuit`s and
  circuit-input pairs.
* `Cslib.Circuits.Arithmetic.SPCircuit.instDecidableIsSimple`: term-mode `Decidable` instance for
  `SPCircuit.IsSimple`.
* `Cslib.Circuits.Arithmetic.evalSPCircuitBounded`: depth-guarded rational circuit evaluator.

## Main results

* `Cslib.Circuits.Arithmetic.SPFormula.length_toRPN`,
  `Cslib.Circuits.Arithmetic.SPFormula.toRPN_injective`: exact length and injectivity of `toRPN`.
* `Cslib.Circuits.Arithmetic.le_length_encRatSPFormula`,
  `Cslib.Circuits.Arithmetic.nodeCount_le_length_encRatSPFormula`: encoding length lower bounds.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_spFormula_nodeCount`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_spFormula_productDepth`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_evalSPFormula`: polynomial-time formula
  metadata and exact rational evaluation.
* `Cslib.Circuits.Arithmetic.wireSize_add_one_le_length_encRatSPCircuit`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_spCircuit_productDepth`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_spCircuit_isSimple`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_spCircuit_wireCount`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_spCircuit_wireSize`: circuit encoding length
  bound and polynomial-time product-depth, simplicity, wire-count, and wire-size certificates.
* `Cslib.Circuits.Arithmetic.evalSPCircuitBounded_eq_eval`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_evalSPCircuitBounded`: exactness on circuits of
  product-depth `≤ Δ` and unconditional polynomial-time certification.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM ComputableInPolyTime

/-- Dispatch a three-way sum decomposition into `ComputableInPolyTime` branches with input
context. -/
theorem sum3ElimWithInput {γ α β δ ε : Type}
    {eg : γ ↪ List Bool} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ed : δ ↪ List Bool} {ee : ε ↪ List Bool}
    {value : γ → α ⊕ (β ⊕ δ)} {fA : γ × α → ε} {fB : γ × β → ε} {fD : γ × δ → ε}
    (hv : ComputableInPolyTime value eg (encSum ea (encSum eb ed)))
    (hA : ComputableInPolyTime fA (encProd eg ea) ee)
    (hB : ComputableInPolyTime fB (encProd eg eb) ee)
    (hD : ComputableInPolyTime fD (encProd eg ed) ee) :
    ComputableInPolyTime
      (fun x => (value x).elim (fun a => fA (x, a))
        (Sum.elim (fun b => fB (x, b)) (fun d => fD (x, d)))) eg ee := by
  have hB' : ComputableInPolyTime (fun p : (γ × (β ⊕ δ)) × β => fB (p.1.1, p.2))
      (encProd (encProd eg (encSum eb ed)) eb) ee := by polytime
  have hD' : ComputableInPolyTime (fun p : (γ × (β ⊕ δ)) × δ => fD (p.1.1, p.2))
      (encProd (encProd eg (encSum eb ed)) ed) ee := by polytime
  have hBC : ComputableInPolyTime
      (fun q : γ × (β ⊕ δ) => Sum.elim (fun b => fB (q.1, b)) (fun d => fD (q.1, d)) q.2)
      (encProd eg (encSum eb ed)) ee :=
    sumElimWithInput (eg := encProd eg (encSum eb ed)) (ea := eb) (eb := ed)
      (left := fun q b => fB (q.1, b)) (right := fun q d => fD (q.1, d))
      (by polytime) hB' hD'
  exact sumElimWithInput (left := fun x a => fA (x, a))
    (right := fun x s => Sum.elim (fun b => fB (x, b)) (fun d => fD (x, d)) s) hv hA hBC

@[local fun_prop]
private theorem unary_foldl_max_zero {α : Type} {enc : α ↪ List Bool} {l : α → List ℕ}
    (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun x => (l x).foldl max 0) enc encUnary :=
  (unary_foldl_max 0).comp hl

/-! ### Encoding `SigmaPiOp` -/

namespace SigmaPiOp

variable {K : Type*}

/-- Equivalence between `SigmaPiOp K` and `List K ⊕ (ℕ ⊕ K)`: a sum gate carries its coefficient
list, a product gate its arity, and a constant gate its scalar value. -/
@[expose] def equivSum : SigmaPiOp K ≃ List K ⊕ (ℕ ⊕ K) where
  toFun
    | .add _ c => .inl (List.ofFn c)
    | .mul m => .inr (.inl m)
    | .const a => .inr (.inr a)
  invFun
    | .inl cs => .add cs.length fun i => cs[i.val]
    | .inr (.inl m) => .mul m
    | .inr (.inr a) => .const a
  left_inv op := by
    cases op with
    | add m c =>
      dsimp only
      have h : ∀ (l : List K) (hm : l.length = m),
          (∀ i : Fin m, l[i.val]'(hm ▸ i.isLt) = c i) →
          SigmaPiOp.add l.length (fun i => l[i.val]) = SigmaPiOp.add m c := by
        intro l hm hget
        subst hm
        congr 1
        funext i
        exact hget i
      exact h (List.ofFn c) List.length_ofFn fun i => by simp
    | mul m => rfl
    | const a => rfl
  right_inv x := by
    rcases x with cs | m | a
    · simp [List.ofFn_getElem]
    · rfl
    · rfl

/-- Binary encoding of `SigmaPiOp K` from a scalar encoding `eK`: a sum tag followed by the
framed coefficient list (`encList eK`), or a second sum tag followed by binary arity (`encNat`)
or the encoded constant (`eK`). -/
@[expose] def encoding (eK : K ↪ List Bool) : SigmaPiOp K ↪ List Bool :=
  equivSum.toEmbedding.trans (encSum (encList eK) (encSum encNat eK))

private theorem encoding_const (eK : K ↪ List Bool) (a : K) :
    encoding eK (.const a) = encSum (encList eK) (encSum encNat eK) (.inr (.inr a)) := rfl

private theorem encoding_add (eK : K ↪ List Bool) (m : ℕ) (c : Fin m → K) :
    encoding eK (.add m c) = encSum (encList eK) (encSum encNat eK) (.inl (List.ofFn c)) := rfl

end SigmaPiOp

/-! ### Encoding rational `SPFormula` and `SPCircuit` -/

/-- Binary encoding of single-output unbounded-fan-in rational arithmetic circuits
(`SPCircuit ℚ n`): unary input count `n` paired with
`Circuit.encCode (SigmaPiOp.encoding encRat)`. -/
abbrev encRatSPCircuit : (Σ n, SPCircuit ℚ n) ↪ List Bool :=
  Circuit.encCircuit (SigmaPiOp.encoding encRat) 1

/-- Binary encoding of `(C, xs)` pairs for rational `SPCircuit`s and binary natural input
vectors `xs : List ℕ`. -/
abbrev encRatSPCircuitInput : (Σ n, SPCircuit ℚ n) × List ℕ ↪ List Bool :=
  encProd encRatSPCircuit (encList encNat)

/-- Encoded token of a rational `SPFormula`: a sum tag selecting either a binary variable index
(`encNat`) or an encoded `SigmaPiOp ℚ`. -/
abbrev encRatSPToken : (ℕ ⊕ SigmaPiOp ℚ) ↪ List Bool :=
  encSum encNat (SigmaPiOp.encoding encRat)

namespace SPFormula

/-- Postorder (Reverse Polish Notation) token list of an `SPFormula`: an input leaf `i` emits
`Sum.inl i.val`, and a gate `op` emits its children's postorder token lists in index order
followed by `Sum.inr op`. -/
@[expose] def toRPN {K : Type*} {n : ℕ} : SPFormula K n → List (ℕ ⊕ SigmaPiOp K)
  | .input i => [.inl i.val]
  | .gate op args => ((List.finRange op.arity).flatMap fun j => toRPN (args j)) ++ [.inr op]

/-- The postorder token list of `F` has length exactly `F.nodeCount`. -/
@[simp] theorem length_toRPN {K : Type*} {n : ℕ} (F : SPFormula K n) :
    (toRPN F).length = F.nodeCount := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [toRPN, List.length_append, List.length_singleton, List.length_flatMap,
      Formula.nodeCount_gate]
    congr 1
    rw [List.map_congr_left fun j _ => ih j, ← List.ofFn_eq_map, List.sum_ofFn]

private def parseRPNStep {K : Type*} (n : ℕ) (st : Option (List (SPFormula K n)))
    (tok : ℕ ⊕ SigmaPiOp K) : Option (List (SPFormula K n)) := do
  let s ← st
  match tok with
  | .inl i =>
    if h : i < n then some (.input ⟨i, h⟩ :: s) else none
  | .inr op =>
    if h : op.arity ≤ s.length then
      let children := (s.take op.arity).reverse
      have hlen : children.length = op.arity := by
        simp [children, List.length_take, Nat.min_eq_left h]
      some (.gate op (fun j => children[j.val]'(hlen ▸ j.isLt)) :: s.drop op.arity)
    else none

/-- Evaluating `foldl step` over a `flatMap` pushes each mapped sub-result in reverse onto `s`. -/
theorem foldl_flatMap_push {ι α β : Type*} (step : List β → α → List β)
    (l : ι → List α) (v : ι → β) (hl : ∀ j s, (l j).foldl step s = v j :: s)
    (xs : List ι) (s : List β) :
    (xs.flatMap l).foldl step s = (xs.map v).reverse ++ s := by
  rw [List.foldl_flatMap]
  induction xs generalizing s with
  | nil => simp
  | cons x t ih => simp [hl]

private theorem foldl_parseRPNStep {K : Type*} {n : ℕ} (F : SPFormula K n)
    (s : List (SPFormula K n)) :
    (toRPN F).foldl (parseRPNStep n) (some s) = some (F :: s) := by
  induction F generalizing s with
  | input i =>
    simp [toRPN, parseRPNStep, i.isLt]
  | gate op args ih =>
    rw [toRPN, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hch : ∀ (xs : List (Fin op.arity)) (u : List (SPFormula K n)),
        (xs.flatMap fun j => toRPN (args j)).foldl (parseRPNStep n) (some u) =
          some ((xs.map args).reverse ++ u) := by
      intro xs
      induction xs with
      | nil => simp
      | cons j t iht =>
        intro u
        simp [List.flatMap_cons, List.foldl_append, ih j u, iht]
    rw [hch (List.finRange op.arity) s, ← List.ofFn_eq_map]
    have hle : op.arity ≤ ((List.ofFn args).reverse ++ s).length := by simp
    simp only [parseRPNStep, bind, Option.bind_some, hle, ↓reduceDIte,
      List.take_left' (by simp : (List.ofFn args).reverse.length = op.arity),
      List.reverse_reverse,
      List.drop_left' (by simp : (List.ofFn args).reverse.length = op.arity)]
    congr 2
    congr 1
    funext j
    simp

/-- Postorder serialization `SPFormula.toRPN` is injective. -/
theorem toRPN_injective {K : Type*} {n : ℕ} :
    Function.Injective (toRPN : SPFormula K n → List (ℕ ⊕ SigmaPiOp K)) := by
  intro F₁ F₂ h
  have h1 := foldl_parseRPNStep F₁ []
  have h2 := foldl_parseRPNStep F₂ []
  rw [h] at h1
  exact (List.cons.inj (Option.some.inj (h1.symm.trans h2))).1

end SPFormula

/-- Binary encoding of rational unbounded-fan-in arithmetic formulas (`SPFormula ℚ n`):
the input count `n` in unary (`encUnary`), paired with the framed postorder token list
`SPFormula.toRPN F` under `encRatSPToken`. -/
@[expose] def encRatSPFormula : (Σ n, SPFormula ℚ n) ↪ List Bool :=
  encSigma encUnary fun n =>
    (⟨SPFormula.toRPN, SPFormula.toRPN_injective⟩ : SPFormula ℚ n ↪ _).trans
      (encList encRatSPToken)

/-- Binary encoding of `(F, xs)` pairs for rational `SPFormula`s and binary natural input
vectors `xs : List ℕ`. -/
abbrev encRatSPFormulaInput : (Σ n, SPFormula ℚ n) × List ℕ ↪ List Bool :=
  encProd encRatSPFormula (encList encNat)

/-- Unfolding formula for `encRatSPFormula`. -/
@[simp] theorem encRatSPFormula_apply (F : Σ n, SPFormula ℚ n) :
    encRatSPFormula F = encProd encUnary (encList encRatSPToken) (F.1, SPFormula.toRPN F.2) :=
  rfl

/-- The encoding of a rational `SPFormula` is at least as long as its number of inputs. -/
theorem le_length_encRatSPFormula (F : Σ n, SPFormula ℚ n) :
    F.1 ≤ (encRatSPFormula F).length := by
  rw [encRatSPFormula_apply, length_encProd]
  enc_len

/-- The encoding of a rational `SPFormula` is at least as long as its node count. -/
theorem nodeCount_le_length_encRatSPFormula (F : Σ n, SPFormula ℚ n) :
    F.2.nodeCount ≤ (encRatSPFormula F).length := by
  have h1 : (SPFormula.toRPN F.2).length ≤ (encList encRatSPToken (SPFormula.toRPN F.2)).length :=
    SizedListEncoding.length_le (encA := encRatSPToken) (encL := encList encRatSPToken) _
  rw [SPFormula.length_toRPN] at h1
  enc_len [encRatSPFormula_apply]

/-! ### Polynomial-time metadata and evaluation for `SPFormula` -/

/-- Computing `(F.1, SPFormula.toRPN F.2)` from `encRatSPFormula F` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_spFormula_arity_rpn :
    ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => (F.1, SPFormula.toRPN F.2))
      encRatSPFormula (encProd encUnary (encList encRatSPToken)) := by
  unfold encRatSPFormula
  exact sigmaView encUnary (encList encRatSPToken) (fun _ F => SPFormula.toRPN F) fun _ _ => rfl

/-- Computing `F.2.nodeCount` in unary from `encRatSPFormula F` runs in polynomial time. -/
theorem computableInPolyTime_spFormula_nodeCount :
    ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => F.2.nodeCount)
      encRatSPFormula encUnary := by
  have h := (length_list encRatSPToken).comp computableInPolyTime_spFormula_arity_rpn.snd'
  exact h.of_enc_eq fun F => congrArg encUnary (SPFormula.length_toRPN F.2).symm

private def productDepthRPNStep (st : List ℕ) (tok : ℕ ⊕ SigmaPiOp ℚ) : List ℕ :=
  match tok with
  | .inl _ => 0 :: st
  | .inr (.const _) => 0 :: st
  | .inr (.add m _) => (st.take m).foldl max 0 :: st.drop m
  | .inr (.mul m) =>
    let k := min st.length m
    ((st.take k).foldl max 0 + 1) :: st.drop k

private theorem foldl_productDepthRPNStep {n : ℕ} (F : SPFormula ℚ n) (s : List ℕ) :
    (SPFormula.toRPN F).foldl productDepthRPNStep s = SPFormula.productDepth F :: s := by
  induction F generalizing s with
  | input i => rfl
  | gate op args ih =>
    rw [SPFormula.toRPN, List.foldl_append, List.foldl_cons, List.foldl_nil,
      SPFormula.foldl_flatMap_push productDepthRPNStep (fun j => SPFormula.toRPN (args j))
        (fun j => SPFormula.productDepth (args j)) ih (List.finRange op.arity) s,
      ← List.ofFn_eq_map]
    have hlen : (List.ofFn fun j => SPFormula.productDepth (args j)).reverse.length = op.arity := by
      simp
    have hsup :
        (List.ofFn fun j : Fin op.arity => SPFormula.productDepth (args j)).reverse.foldl max 0 =
        (Finset.univ.sup fun j : Fin op.arity => SPFormula.productDepth (args j) : ℕ) := by
      refine le_antisymm
        (List.foldl_max_le (Nat.zero_le _) fun v hv => by
          rw [List.mem_reverse] at hv
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
          exact Finset.le_sup (f := fun j : Fin op.arity => SPFormula.productDepth (args j))
            (Finset.mem_univ j))
        (Finset.sup_le fun j _ => List.mem_le_foldl_max
          (List.mem_reverse.2 (List.mem_ofFn.2 ⟨j, rfl⟩)))
    cases op with
    | const a => simp [productDepthRPNStep, SPFormula.productDepth]
    | add m c =>
      simp only [productDepthRPNStep, List.take_left' hlen, List.drop_left' hlen, hsup]
      rfl
    | mul m =>
      have hmin :
          min ((List.ofFn fun j : Fin m => SPFormula.productDepth (args j)).reverse ++ s).length m =
            m := Nat.min_eq_right (by simp)
      simp only [productDepthRPNStep, hmin, List.take_left' hlen, List.drop_left' hlen, hsup]
      rfl

private theorem computableInPolyTime_productDepthRPNStep :
    ComputableInPolyTime (fun p : List ℕ × (ℕ ⊕ SigmaPiOp ℚ) => productDepthRPNStep p.1 p.2)
      (encProd (encList encUnary) encRatSPToken) (encList encUnary) := by
  let encSt := encList encUnary
  let encOp := SigmaPiOp.encoding encRat
  let encInOp := encProd encSt encOp
  have hraw : ComputableInPolyTime (fun p : List ℕ × SigmaPiOp ℚ => SigmaPiOp.equivSum p.2)
      encInOp (encSum (encList encRat) (encSum encNat encRat)) :=
    (snd encSt encOp).of_enc_eq fun _ => rfl
  have hop : ComputableInPolyTime
      (fun p : List ℕ × SigmaPiOp ℚ => productDepthRPNStep p.1 (.inr p.2)) encInOp encSt := by
    refine (sum3ElimWithInput hraw
      (fA := fun q : (List ℕ × SigmaPiOp ℚ) × List ℚ =>
        (q.1.1.take q.2.length).foldl max 0 :: q.1.1.drop q.2.length)
      (fB := fun q : (List ℕ × SigmaPiOp ℚ) × ℕ =>
        let k := min q.1.1.length q.2
        ((q.1.1.take k).foldl max 0 + 1) :: q.1.1.drop k)
      (fD := fun q : (List ℕ × SigmaPiOp ℚ) × ℚ => 0 :: q.1.1)
      (by polytime) (by polytime) (by polytime)).of_enc_eq ?_
    rintro ⟨st, op⟩
    cases op <;> (simp only [SigmaPiOp.equivSum, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      productDepthRPNStep, List.length_ofFn]; rfl)
  have hop' : ComputableInPolyTime
      (fun q : (List ℕ × (ℕ ⊕ SigmaPiOp ℚ)) × SigmaPiOp ℚ => productDepthRPNStep q.1.1 (.inr q.2))
      (encProd (encProd encSt encRatSPToken) encOp) encSt :=
    hop.comp (show ComputableInPolyTime
      (fun q : (List ℕ × (ℕ ⊕ SigmaPiOp ℚ)) × SigmaPiOp ℚ => (q.1.1, q.2))
      (encProd (encProd encSt encRatSPToken) encOp) encInOp by polytime)
  refine (sumElimWithInput (eg := encProd encSt encRatSPToken) (ea := encNat) (eb := encOp)
    (value := Prod.snd) (left := fun p _ => 0 :: p.1)
    (right := fun p op => productDepthRPNStep p.1 (.inr op))
    (by polytime) (by polytime) hop').of_enc_eq ?_
  rintro ⟨st, i | op⟩ <;> rfl

/-- Computing `F.2.productDepth` in unary from `encRatSPFormula F` runs in polynomial time. -/
theorem computableInPolyTime_spFormula_productDepth :
    ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => SPFormula.productDepth F.2)
      encRatSPFormula encUnary := by
  have hrpn := computableInPolyTime_spFormula_arity_rpn.snd'
  have hfold := (foldl_spec hrpn (const ([] : List ℕ)) computableInPolyTime_productDepthRPNStep
    (invariant := fun _ consumed st =>
      st.length ≤ consumed.length ∧ ∀ d ∈ st, d ≤ consumed.length)
    (fun _ => ⟨le_rfl, by simp⟩)
    (fun _ consumed st tok _ hinv => by
      have hpush : ∀ k a, a ≤ consumed.length + 1 →
          (a :: st.drop k).length ≤ (consumed ++ [tok]).length ∧
            ∀ d ∈ a :: st.drop k, d ≤ (consumed ++ [tok]).length := fun k a ha =>
        ⟨by simp; omega, fun d hd => by
          rcases List.mem_cons.1 hd with rfl | hd
          · simpa using ha
          · exact (hinv.2 d (List.mem_of_mem_drop hd)).trans (by simp)⟩
      have hmax : ∀ k, (st.take k).foldl max 0 ≤ consumed.length := fun k =>
        List.foldl_max_le (Nat.zero_le _) fun v hv => hinv.2 v (List.mem_of_mem_take hv)
      cases tok with
      | inl _ => simpa [productDepthRPNStep] using hpush 0 0 (Nat.zero_le _)
      | inr op =>
        cases op with
        | const _ => simpa [productDepthRPNStep] using hpush 0 0 (Nat.zero_le _)
        | add m _ => exact hpush m _ ((hmax m).trans (Nat.le_succ _))
        | mul m => exact hpush (min st.length m) _ (Nat.add_le_add_right (hmax _) 1))
    (size := fun F => (encRatSPFormula F).length * (2 * (encRatSPFormula F).length + 1))
    (by growth_poly)
    (fun F consumed st hpre hinv => by
      have hlen : consumed.length ≤ (encRatSPFormula F).length :=
        hpre.length_le.trans (by
          rw [SPFormula.length_toRPN]
          exact nodeCount_le_length_encRatSPFormula F)
      exact length_encList_unary_le (hinv.1.trans hlen) fun d hd => (hinv.2 d hd).trans hlen)).1
  exact (listHeadDWithInput hfold (const 0)).of_enc_eq fun F => by
    simp [foldl_productDepthRPNStep]

/-! ### Exact polynomial-time evaluation of `SPFormula ℚ` at natural points -/

private def evalRPNStep (xs : List ℕ) (st : List ℚ) (tok : ℕ ⊕ SigmaPiOp ℚ) : List ℚ :=
  match tok with
  | .inl i => (xs.getD i 0 : ℚ) :: st
  | .inr (.const a) => a :: st
  | .inr (.add _ c) =>
    let cs := List.ofFn c
    ((cs.zip (st.take cs.length).reverse).map fun p => p.1 * p.2).sum :: st.drop cs.length
  | .inr (.mul m) =>
    let k := min st.length m
    (st.take k).prod :: st.drop k

private theorem foldl_evalRPNStep {n : ℕ} (F : SPFormula ℚ n) (xs : List ℕ) (s : List ℚ) :
    (SPFormula.toRPN F).foldl (evalRPNStep xs) s =
      F.eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ)) :: s := by
  induction F generalizing s with
  | input i => rfl
  | gate op args ih =>
    let v : Fin op.arity → ℚ := fun j =>
      (args j).eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ))
    rw [SPFormula.toRPN, List.foldl_append, List.foldl_cons, List.foldl_nil,
      SPFormula.foldl_flatMap_push (evalRPNStep xs) (fun j => SPFormula.toRPN (args j))
        v ih (List.finRange op.arity) s, ← List.ofFn_eq_map]
    have hlen : (List.ofFn v).reverse.length = op.arity := by simp
    cases op with
    | const a => simp [evalRPNStep, sigmaPiInterpretation, sigmaPiInterpretationWith]
    | add m c =>
      have hclen : (List.ofFn c).length = m := List.length_ofFn
      simp only [evalRPNStep, hclen, List.take_left' hlen, List.drop_left' hlen,
        List.reverse_reverse, List.sum_map_zip_ofFn]
      rfl
    | mul m =>
      have hmin : min ((List.ofFn v).reverse ++ s).length m = m := Nat.min_eq_right (by simp)
      simp only [evalRPNStep, hmin, List.take_left' hlen, List.drop_left' hlen, List.prod_reverse,
        List.prod_ofFn]
      rfl

/-! #### Bit-length bounds for `SPFormula` RPN evaluation -/

private theorem mem_le_two_pow_length_encList {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    x ≤ 2 ^ (encList encNat xs).length :=
  (Nat.lt_size_self x).le.trans (Nat.pow_le_pow_right two_pos (by
    have h := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) xs x hx
    rwa [encNat_apply, Nat.size_eq_bits_len] at h))

private theorem list_prod_height_pos (l : List ℚ) : 0 < (l.map Rat.height).prod :=
  List.prod_pos fun _ hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact Rat.one_le_height q

private theorem height_le_two_pow_length_encRat (q : ℚ) : q.height ≤ 2 ^ (encRat q).length :=
  max_le (natAbs_num_lt_two_pow_length_encRat q).le (den_lt_two_pow_length_encRat q).le

private theorem two_pow_mul_prod_height_le (l : List ℚ) :
    2 ^ l.length * (l.map Rat.height).prod ≤ 2 ^ (encList encRat l).length := by
  induction l with
  | nil => simp
  | cons q rest ih =>
    have hq : 2 * q.height ≤ 2 ^ ((encRat q).length + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (height_le_two_pow_length_encRat q)
    calc 2 ^ (rest.length + 1) * (q.height * (rest.map Rat.height).prod)
        = (2 * q.height) * (2 ^ rest.length * (rest.map Rat.height).prod) := by rw [pow_succ']; ring
      _ ≤ 2 ^ ((encRat q).length + 1) * 2 ^ (encList encRat rest).length := Nat.mul_le_mul hq ih
      _ = 2 ^ ((encRat q).length + 1 + (encList encRat rest).length) := (pow_add ..).symm
      _ ≤ 2 ^ (encList encRat (q :: rest)).length := Nat.pow_le_pow_right two_pos (by enc_len)

private theorem height_sum_zip_le (a b : List ℚ) :
    Rat.height ((a.zip b).map fun p : ℚ × ℚ => p.1 * p.2).sum ≤
      2 ^ a.length * (a.map Rat.height).prod * (b.map Rat.height).prod := by
  induction a generalizing b with
  | nil =>
    simp only [List.zip_nil_left, List.map_nil, List.sum_nil, Rat.height_zero,
      List.length_nil, pow_zero, List.prod_nil, mul_one, one_mul]
    exact list_prod_height_pos b
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.zip_nil_right, List.map_nil, List.sum_nil, Rat.height_zero,
        List.prod_nil, mul_one]
      exact Nat.mul_pos (Nat.two_pow_pos _) (list_prod_height_pos _)
    | cons y ys =>
      calc Rat.height (x * y + ((xs.zip ys).map fun p : ℚ × ℚ => p.1 * p.2).sum)
          ≤ 2 * Rat.height (x * y) *
              Rat.height ((xs.zip ys).map fun p : ℚ × ℚ => p.1 * p.2).sum := Rat.height_add_le _ _
        _ ≤ 2 * (x.height * y.height) *
              (2 ^ xs.length * (xs.map Rat.height).prod * (ys.map Rat.height).prod) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Rat.height_mul_le x y)) (ih ys)
        _ = 2 ^ (xs.length + 1) * (x.height * (xs.map Rat.height).prod) *
              (y.height * (ys.map Rat.height).prod) := by rw [pow_succ]; ring

private theorem evalRPNStep_height_le (xs : List ℕ) (st : List ℚ) (tok : ℕ ⊕ SigmaPiOp ℚ) :
    ((evalRPNStep xs st tok).map Rat.height).prod ≤
      2 ^ ((encList encNat xs).length + (encRatSPToken tok).length) * (st.map Rat.height).prod := by
  have hprod_h : ∀ l : List ℚ, l.prod.height ≤ (l.map Rat.height).prod := fun l => by
    induction l with
    | nil => simp
    | cons q r ih => exact (Rat.height_mul_le q r.prod).trans (Nat.mul_le_mul_left _ ih)
  have hsplit : ∀ k, ((st.take k).map Rat.height).prod * ((st.drop k).map Rat.height).prod =
      (st.map Rat.height).prod := fun k => by
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  cases tok with
  | inl i =>
    have hxi : Rat.height (xs.getD i 0 : ℚ) ≤ 2 ^ (encList encNat xs).length := by
      have hle := List.getD_le_of_forall_le (l := xs)
        (fun _ hx => mem_le_two_pow_length_encList hx) i
      exact max_le (by simpa using hle) (by simpa using Nat.one_le_two_pow)
    exact Nat.mul_le_mul_right _
      (hxi.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  | inr op =>
    cases op with
    | const a =>
      have hlen : (encRat a).length ≤ (encRatSPToken (.inr (.const a))).length := by
        enc_len [encRatSPToken, SigmaPiOp.encoding_const]
      exact Nat.mul_le_mul_right _ ((height_le_two_pow_length_encRat a).trans
        (Nat.pow_le_pow_right two_pos (hlen.trans (Nat.le_add_left _ _))))
    | mul m =>
      set k := min st.length m
      calc ((st.take k).prod.height) * ((st.drop k).map Rat.height).prod
          ≤ ((st.take k).map Rat.height).prod * ((st.drop k).map Rat.height).prod :=
            Nat.mul_le_mul_right _ (hprod_h _)
        _ = 1 * (st.map Rat.height).prod := by rw [one_mul, hsplit k]
        _ ≤ _ := Nat.mul_le_mul_right _ Nat.one_le_two_pow
    | add m c =>
      set cs := List.ofFn c
      set rev := (st.take cs.length).reverse
      have hcs : 2 ^ cs.length * (cs.map Rat.height).prod ≤
          2 ^ ((encList encNat xs).length + (encRatSPToken (.inr (.add m c))).length) :=
        (two_pow_mul_prod_height_le cs).trans (Nat.pow_le_pow_right two_pos
          (by enc_len [cs, encRatSPToken, SigmaPiOp.encoding_add]))
      calc Rat.height ((cs.zip rev).map fun p : ℚ × ℚ => p.1 * p.2).sum *
              ((st.drop cs.length).map Rat.height).prod
          ≤ (2 ^ cs.length * (cs.map Rat.height).prod * (rev.map Rat.height).prod) *
              ((st.drop cs.length).map Rat.height).prod :=
            Nat.mul_le_mul_right _ (height_sum_zip_le cs rev)
        _ = (2 ^ cs.length * (cs.map Rat.height).prod) * (st.map Rat.height).prod := by
            rw [mul_assoc, show (rev.map Rat.height).prod =
              ((st.take cs.length).map Rat.height).prod by
                simp [rev, List.map_reverse, List.prod_reverse], hsplit cs.length]
        _ ≤ _ := Nat.mul_le_mul_right _ hcs

private theorem computableInPolyTime_evalRPNStep_op :
    ComputableInPolyTime (fun p : (List ℕ × List ℚ) × SigmaPiOp ℚ =>
      evalRPNStep p.1.1 p.1.2 (.inr p.2))
      (encProd (encProd (encList encNat) (encList encRat)) (SigmaPiOp.encoding encRat))
      (encList encRat) := by
  let encP := encProd (encList encNat) (encList encRat)
  let encOp := SigmaPiOp.encoding encRat
  let encInOp := encProd encP encOp
  have hraw : ComputableInPolyTime (fun p : (List ℕ × List ℚ) × SigmaPiOp ℚ =>
      SigmaPiOp.equivSum p.2) encInOp (encSum (encList encRat) (encSum encNat encRat)) :=
    (snd encP encOp).of_enc_eq fun _ => rfl
  refine (sum3ElimWithInput hraw
    (fA := fun q : ((List ℕ × List ℚ) × SigmaPiOp ℚ) × List ℚ =>
      ((q.2.zip (q.1.1.2.take q.2.length).reverse).map fun p => p.1 * p.2).sum ::
        q.1.1.2.drop q.2.length)
    (fB := fun q : ((List ℕ × List ℚ) × SigmaPiOp ℚ) × ℕ =>
      let k := min q.1.1.2.length q.2
      (q.1.1.2.take k).prod :: q.1.1.2.drop k)
    (fD := fun q : ((List ℕ × List ℚ) × SigmaPiOp ℚ) × ℚ => q.2 :: q.1.1.2)
    (by polytime) (by polytime) (by polytime)).of_enc_eq ?_
  rintro ⟨⟨xs, st⟩, op⟩
  cases op <;> simp only [SigmaPiOp.equivSum, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
    evalRPNStep, List.length_ofFn]

private theorem computableInPolyTime_evalRPNStep :
    ComputableInPolyTime (fun p : (List ℕ × List ℚ) × (ℕ ⊕ SigmaPiOp ℚ) =>
      evalRPNStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encNat) (encList encRat)) encRatSPToken) (encList encRat) := by
  let encP := encProd (encList encNat) (encList encRat)
  let encIn := encProd encP encRatSPToken
  have hinl : ComputableInPolyTime
      (fun q : ((List ℕ × List ℚ) × (ℕ ⊕ SigmaPiOp ℚ)) × ℕ => (q.1.1.1.getD q.2 0 : ℚ) :: q.1.1.2)
      (encProd encIn encNat) (encList encRat) := by
    have _ : ComputableInPolyTime
        (fun q : ((List ℕ × List ℚ) × (ℕ ⊕ SigmaPiOp ℚ)) × ℕ => q.1.1.1.getD q.2 0)
        (encProd encIn encNat) encNat :=
      listGetD_binary 0 (encA := encNat) (encL := encList encNat) (by polytime) (by polytime)
    polytime
  have hinr : ComputableInPolyTime
      (fun q : ((List ℕ × List ℚ) × (ℕ ⊕ SigmaPiOp ℚ)) × SigmaPiOp ℚ =>
        evalRPNStep q.1.1.1 q.1.1.2 (.inr q.2))
      (encProd encIn (SigmaPiOp.encoding encRat)) (encList encRat) :=
    computableInPolyTime_evalRPNStep_op.comp (show ComputableInPolyTime
      (fun q : ((List ℕ × List ℚ) × (ℕ ⊕ SigmaPiOp ℚ)) × SigmaPiOp ℚ => (q.1.1, q.2))
      (encProd encIn (SigmaPiOp.encoding encRat))
      (encProd encP (SigmaPiOp.encoding encRat)) by polytime)
  refine (sumElimWithInput (eg := encIn) (ea := encNat) (eb := SigmaPiOp.encoding encRat)
    (value := Prod.snd) (left := fun p i => (p.1.1.getD i 0 : ℚ) :: p.1.2)
    (right := fun p op => evalRPNStep p.1.1 p.1.2 (.inr op))
    (by polytime) hinl hinr).of_enc_eq ?_
  rintro ⟨⟨xs, st⟩, i | op⟩ <;> rfl

/-- **Exact rational evaluation of any encoded `SPFormula ℚ` at a natural-number point runs in
polynomial time** (without any depth restriction). -/
theorem computableInPolyTime_evalSPFormula :
    ComputableInPolyTime
      (fun p : (Σ n, SPFormula ℚ n) × List ℕ =>
        p.1.2.eval (sigmaPiInterpretation ℚ) (fun i => (p.2.getD i.val 0 : ℚ)))
      encRatSPFormulaInput encRat := by
  have hfold := (foldlWith_spec (encIn := encRatSPFormulaInput) (encA := encRatSPToken)
    (encB := encList encRat) (encL := encList encRatSPToken) (encP := encList encNat)
    (par := Prod.snd) (list := fun p => SPFormula.toRPN p.1.2)
    (init := fun _ => ([] : List ℚ)) (step := evalRPNStep)
    (by polytime) (computableInPolyTime_spFormula_arity_rpn.snd'.comp (by polytime))
    (by polytime) computableInPolyTime_evalRPNStep
    (invariant := fun p consumed st =>
      st.length ≤ consumed.length ∧
      (st.map Rat.height).prod ≤
        2 ^ (consumed.length * (encList encNat p.2).length +
          (encList encRatSPToken consumed).length))
    (fun _ => ⟨le_rfl, by simp⟩)
    (fun p consumed st tok _ hinv => by
      have hlen' : (evalRPNStep p.2 st tok).length ≤ st.length + 1 := by
        cases tok with
        | inl _ => simp [evalRPNStep]
        | inr op => cases op <;> simp [evalRPNStep]
      have htok_enc : (encList encRatSPToken consumed).length + (encRatSPToken tok).length ≤
          (encList encRatSPToken (consumed ++ [tok])).length := by
        rw [encList_append, List.length_append]
        exact Nat.add_le_add_left (by enc_len) _
      refine ⟨by simpa using hlen'.trans (Nat.add_le_add_right hinv.1 1),
        (evalRPNStep_height_le p.2 st tok).trans
          ((Nat.mul_le_mul_left _ hinv.2).trans ?_)⟩
      rw [← pow_add]
      refine Nat.pow_le_pow_right two_pos ?_
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega)
    (size := fun p =>
      let L := (encRatSPFormula p.1).length
      let B := (encList encNat p.2).length
      L * (2 * (3 * (L * (B + 1) + 1) + 3) + 1))
    (by growth_poly)
    (fun p consumed st hpre hinv => by
      set L := (encRatSPFormula p.1).length
      set B := (encList encNat p.2).length
      have hclen : consumed.length ≤ L :=
        (hpre.length_le.trans (SPFormula.length_toRPN p.1.2).le).trans
          (nodeCount_le_length_encRatSPFormula p.1)
      have hcons_le : (encList encRatSPToken consumed).length ≤ L := by
        obtain ⟨_, hrest⟩ := hpre
        have h1 : (encList encRatSPToken (SPFormula.toRPN p.1.2)).length ≤ L := by
          change _ ≤ (encRatSPFormula p.1).length; enc_len [encRatSPFormula_apply]
        rw [← hrest, encList_append, List.length_append] at h1
        omega
      refine length_encList_le_mul encRat (hinv.1.trans hclen) fun v hv => ?_
      have hvh : v.height ≤ 2 ^ (L * (B + 1)) :=
        ((Nat.le_of_dvd (list_prod_height_pos st)
            (List.dvd_prod (List.mem_map_of_mem hv))).trans hinv.2).trans
          (Nat.pow_le_pow_right two_pos (by nlinarith))
      have hlenv := length_encRat_le v ((Rat.natAbs_num_le_height v).trans hvh)
        ((Rat.den_le_height v).trans hvh)
      simp only [Nat.size_pow] at hlenv
      omega)).1
  exact (listHeadDWithInput hfold (const 0)).of_enc_eq fun p => by
    simp [foldl_evalRPNStep]

/-! ### Polynomial-time metadata and bounded-depth evaluation for `SPCircuit` -/

/-- Projecting the arity `C.1` of a polynomial-time encoded `SPCircuit` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_spCircuit_arity {α : Type} {enc : α ↪ List Bool}
    {C : α → Σ n, SPCircuit ℚ n} (hC : ComputableInPolyTime C enc encRatSPCircuit) :
    ComputableInPolyTime (fun a => (C a).1) enc encUnary :=
  (Circuit.computableInPolyTime_arity_code (σ := sigmaPiSignature ℚ)
    (SigmaPiOp.encoding encRat) 1).fst'.comp hC

@[local fun_prop]
private theorem computableInPolyTime_spCircuit_code {α : Type} {enc : α ↪ List Bool}
    {C : α → Σ n, SPCircuit ℚ n} (hC : ComputableInPolyTime C enc encRatSPCircuit) :
    ComputableInPolyTime (fun a => (C a).2.code) enc
      (Circuit.encCode (SigmaPiOp.encoding encRat)) :=
  (Circuit.computableInPolyTime_arity_code (σ := sigmaPiSignature ℚ)
    (SigmaPiOp.encoding encRat) 1).snd'.comp hC

@[local fun_prop]
private theorem computableInPolyTime_spCircuit_gates {α : Type} {enc : α ↪ List Bool}
    {C : α → Σ n, SPCircuit ℚ n} (hC : ComputableInPolyTime C enc encRatSPCircuit) :
    ComputableInPolyTime (fun a => (C a).2.code.1) enc
      (encList (Circuit.encGate (SigmaPiOp.encoding encRat))) :=
  (computableInPolyTime_spCircuit_code hC).fst'

@[local fun_prop]
private theorem computableInPolyTime_spCircuit_outputs {α : Type} {enc : α ↪ List Bool}
    {C : α → Σ n, SPCircuit ℚ n} (hC : ComputableInPolyTime C enc encRatSPCircuit) :
    ComputableInPolyTime (fun a => (C a).2.code.2) enc (encList encNat) :=
  (computableInPolyTime_spCircuit_code hC).snd'

@[local fun_prop]
private theorem computableInPolyTime_mulCost :
    ComputableInPolyTime (SigmaPiOp.mulCost : SigmaPiOp ℚ → ℕ)
      (SigmaPiOp.encoding encRat) encUnary := by
  have hraw : ComputableInPolyTime (SigmaPiOp.equivSum : SigmaPiOp ℚ → _)
      (SigmaPiOp.encoding encRat) (encSum (encList encRat) (encSum encNat encRat)) :=
    (id' (encIn := SigmaPiOp.encoding encRat)).of_enc_eq fun _ => rfl
  have h : ComputableInPolyTime
      (fun op : SigmaPiOp ℚ =>
        (SigmaPiOp.equivSum op).elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (SigmaPiOp.encoding encRat) encUnary :=
    sum3ElimWithInput hraw (fA := fun _ => 0) (fB := fun _ => 1) (fD := fun _ => 0)
      (by polytime) (by polytime) (by polytime)
  refine h.of_enc_eq fun op => ?_
  cases op <;> rfl

/-- Computing `C.2.productDepth` in unary from `encRatSPCircuit C` runs in polynomial time. -/
theorem computableInPolyTime_spCircuit_productDepth :
    ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.2.productDepth)
      encRatSPCircuit encUnary :=
  (Circuit.computableInPolyTime_circuitDepthWith (σ := sigmaPiSignature ℚ)
    (SigmaPiOp.encoding encRat) 1 SigmaPiOp.mulCost computableInPolyTime_mulCost).of_enc_eq
    fun _ => rfl

private def isSimpleGate {K : Type*} (g : SigmaPiOp K × List ℕ) : Bool :=
  match g.1 with
  | .mul _ => decide g.2.Nodup
  | _ => true

private def isSimpleCode {K : Type*} (gates : List (SigmaPiOp K × List ℕ)) : Bool :=
  gates.all isSimpleGate

private theorem isSimpleCode_iff {K : Type*} {n : ℕ} (C : SPCircuit K n) :
    isSimpleCode C.code.1 = true ↔ C.IsSimple := by
  simp only [isSimpleCode, isSimpleGate, List.all_eq_true, SPCircuit.IsSimple, Circuit.code,
    Program.code_eq_ofFn_lines, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun k => ?_
  rcases C.program.lines k with ⟨op, wires⟩
  cases op with
  | add _ _ => simp [Line.code]
  | const _ => simp [Line.code]
  | mul m =>
    simp only [Line.code, decide_eq_true_eq, List.nodup_ofFn, SigmaPiOp.mul.injEq,
      forall_eq']
    exact Wire.toNat_injective.of_comp_iff wires

/-- Computable decidability of `SPCircuit.IsSimple`. -/
instance SPCircuit.instDecidableIsSimple {K : Type*} {n : ℕ} (C : SPCircuit K n) :
    Decidable C.IsSimple :=
  letI : ∀ k : Fin C.size, Decidable (∀ m, (C.program.lines k).op = .mul m →
      Function.Injective (C.program.lines k).wires) := fun k =>
    match C.program.lines k with
    | ⟨.add _ _, _⟩ => isTrue fun _ h => nomatch h
    | ⟨.const _, _⟩ => isTrue fun _ h => nomatch h
    | ⟨.mul m, wires⟩ =>
      decidable_of_iff (Function.Injective wires)
        ⟨fun hinj _ h => match h with | rfl => hinj, fun hall => hall m rfl⟩
  Fintype.decidableForallFintype

/-- Deciding `C.2.IsSimple` from `encRatSPCircuit C` runs in polynomial time. -/
theorem computableInPolyTime_spCircuit_isSimple :
    ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => decide C.2.IsSimple)
      encRatSPCircuit encBool := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  have hgate : ComputableInPolyTime (isSimpleGate : SigmaPiOp ℚ × List ℕ → Bool) encG encBool := by
    have hraw : ComputableInPolyTime (fun g : SigmaPiOp ℚ × List ℕ => SigmaPiOp.equivSum g.1)
        encG (encSum (encList encRat) (encSum encNat encRat)) := (fst _ _).of_enc_eq fun _ => rfl
    refine (sum3ElimWithInput (ee := encBool) hraw (fA := fun _ => true)
      (fB := fun q : (SigmaPiOp ℚ × List ℕ) × ℕ => decide q.1.2.Nodup) (fD := fun _ => true)
      (by polytime)
      (decide_nodup (encIn := encProd encG encNat) (encA := encNat)
        (list := fun q : (SigmaPiOp ℚ × List ℕ) × ℕ => q.1.2) (by polytime))
      (by polytime)).of_enc_eq ?_
    rintro ⟨op, ws⟩
    cases op <;> rfl
  have hall : ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => isSimpleCode C.2.code.1)
      encRatSPCircuit encBool :=
    allWithInput (encA := encG) (test := fun _ g => isSimpleGate g) (by polytime)
      (hgate.comp (snd encRatSPCircuit encG))
  exact hall.of_enc_eq fun C => congrArg encBool (Bool.eq_iff_iff.2 (by
    rw [isSimpleCode_iff, decide_eq_true_iff]))

private theorem wireCount_eq_sum_code_length {n : ℕ} (C : SPCircuit ℚ n) :
    C.wireCount = (C.code.1.map fun g => g.2.length).sum := by
  rw [SPCircuit.wireCount, ← List.sum_ofFn]
  change _ = (C.program.code.map fun g => g.2.length).sum
  rw [Program.code_eq_ofFn_lines, List.map_ofFn]
  congr 1
  exact congrArg List.ofFn (funext fun k => (Line.length_code_snd (C.program.lines k)).symm)

/-- The encoding length of `encRatSPCircuit C` bounds `C.2.wireSize + 1` linearly from above. -/
theorem wireSize_add_one_le_length_encRatSPCircuit (C : Σ n, SPCircuit ℚ n) :
    C.2.wireSize + 1 ≤ (encRatSPCircuit C).length := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  have hwire : C.2.wireCount ≤ (encList encG C.2.code.1).length := by
    rw [wireCount_eq_sum_code_length]
    refine (List.sum_le_sum fun g _ => ?_).trans (sum_length_le_length_encList encG C.2.code.1)
    exact (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2).trans
      (length_le_encProd_right (SigmaPiOp.encoding encRat) (encList encNat) g)
  have hsize : C.2.size ≤ (encList encG C.2.code.1).length := by
    rw [← Circuit.length_code_fst C.2]
    exact SizedListEncoding.length_le (encA := encG) (encL := encList encG) C.2.code.1
  have hlen : (encRatSPCircuit C).length =
      2 * C.1 + 1 +
        (2 * (encList encG C.2.code.1).length + 1 + (encList encNat C.2.code.2).length) := by
    simp only [encRatSPCircuit, Circuit.encCircuit_apply, length_encProd, Circuit.encCode,
      encUnary_apply, List.length_replicate, encG]
  unfold SPCircuit.wireSize
  omega

/-- Computing `C.2.wireCount` in unary from `encRatSPCircuit C` runs in polynomial time. -/
theorem computableInPolyTime_spCircuit_wireCount :
    ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.2.wireCount)
      encRatSPCircuit encUnary := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  have hmap : ComputableInPolyTime
      (fun C : Σ n, SPCircuit ℚ n => C.2.code.1.map fun g => g.2.length)
      encRatSPCircuit (encList encUnary) := by
    refine mapWithInput (by polytime) ?_
    have hws : ComputableInPolyTime
        (fun q : (Σ n, SPCircuit ℚ n) × (SigmaPiOp ℚ × List ℕ) => q.2.2)
        (encProd encRatSPCircuit encG) (encList encNat) := by polytime
    polytime
  exact (unary_sum.comp hmap).of_enc_eq fun C =>
    congrArg encUnary (wireCount_eq_sum_code_length C.2)

/-- Computing `C.2.wireSize` in unary from `encRatSPCircuit C` runs in polynomial time. -/
theorem computableInPolyTime_spCircuit_wireSize :
    ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.2.wireSize)
      encRatSPCircuit encUnary := by
  have hsize : ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.2.size)
      encRatSPCircuit encUnary :=
    (show ComputableInPolyTime (fun C : Σ n, SPCircuit ℚ n => C.2.code.1.length)
        encRatSPCircuit encUnary by polytime).of_enc_eq
      fun C => congrArg encUnary (Circuit.length_code_fst C.2).symm
  have hwc := computableInPolyTime_spCircuit_wireCount
  exact (show ComputableInPolyTime
      (fun C : Σ n, SPCircuit ℚ n => C.2.size + C.2.wireCount + C.1)
      encRatSPCircuit encUnary by polytime).of_enc_eq
    fun _ => rfl

/-! ### Depth-guarded rational evaluation of `SPCircuit ℚ` -/

private def evalSigmaPiGate (vals : List ℚ) (op : SigmaPiOp ℚ) (ws : List ℕ) : ℚ :=
  match op with
  | .const a => a
  | .add _ c => (((List.ofFn c).zip (ws.map fun w => vals.getD w 0)).map fun p => p.1 * p.2).sum
  | .mul _ => (ws.map fun w => vals.getD w 0).prod

private def evalSPCircuitStep (Δ : ℕ) (pd : List ℕ) (vals : List ℚ)
    (g : SigmaPiOp ℚ × List ℕ) : List ℚ :=
  vals ++ [if pd.getD vals.length 0 ≤ Δ then evalSigmaPiGate vals g.1 g.2 else 0]

/-- Depth-guarded rational evaluator for `SPCircuit ℚ n`: precomputes the per-wire product-depth
table via `Circuit.rawDepthWithTable SigmaPiOp.mulCost`, evaluating every gate of product-depth
`≤ Δ` exactly and zeroing gates of product-depth `> Δ` (including unreachable dead gates). -/
def evalSPCircuitBounded (Δ : ℕ) (C : Σ n, SPCircuit ℚ n) (xs : List ℕ) : ℚ :=
  let pd := Circuit.rawDepthWithTable SigmaPiOp.mulCost C.1 C.2.code.1
  let initVals := (List.range C.1).map fun i => (xs.getD i 0 : ℚ)
  let vals := C.2.code.1.foldl (evalSPCircuitStep Δ pd) initVals
  vals.getD (C.2.code.2.getD 0 0) 0

private theorem length_foldl_evalSPCircuitStep (Δ : ℕ) (pd : List ℕ) (init : List ℚ)
    (gates : List (SigmaPiOp ℚ × List ℕ)) :
    (gates.foldl (evalSPCircuitStep Δ pd) init).length = init.length + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp
  | append_singleton gates g ih => simp [evalSPCircuitStep, ih, Nat.add_assoc]

private theorem map_getD_eq_ofFn {vals full : List ℚ} {ws : List ℕ} {m : ℕ}
    (hgm : ws.length = m) (hw : ∀ w ∈ ws, vals.getD w 0 = full.getD w 0) :
    ws.map (fun w => vals.getD w 0) =
      List.ofFn fun j : Fin m => full.getD (ws[j.val]'(hgm ▸ j.isLt)) 0 :=
  List.ext_getElem (by simp [hgm]) fun j hj _ => by
    simp only [List.length_map] at hj
    simp only [List.getElem_map, List.getElem_ofFn]
    exact hw _ (List.getElem_mem hj)

private theorem evalSigmaPiGate_eq_interpretation {vals full : List ℚ} {op : SigmaPiOp ℚ}
    {ws : List ℕ} (har : ws.length = op.arity)
    (hw : ∀ w ∈ ws, vals.getD w 0 = full.getD w 0) :
    evalSigmaPiGate vals op ws =
      (sigmaPiInterpretation ℚ) op (fun a => ws[a.val]?.elim 0 (full.getD · 0)) := by
  cases op with
  | const a => rfl
  | mul m =>
    simp only [evalSigmaPiGate, sigmaPiInterpretation, sigmaPiInterpretationWith]
    rw [← List.prod_ofFn, map_getD_eq_ofFn har hw]
    congr 1
    exact congrArg List.ofFn (funext fun a => by
      simp [List.getElem?_eq_getElem (show a.val < ws.length by rw [har]; exact a.isLt)])
  | add m c =>
    simp only [evalSigmaPiGate, sigmaPiInterpretation, sigmaPiInterpretationWith]
    have hofFn : (List.ofFn fun j : Fin m => full.getD (ws[j.val]'(har ▸ j.isLt)) 0) =
        List.ofFn fun a : Fin m => ws[a.val]?.elim 0 (full.getD · 0) :=
      congrArg List.ofFn (funext fun a => by
        simp [List.getElem?_eq_getElem (show a.val < ws.length by rw [har]; exact a.isLt)])
    rw [map_getD_eq_ofFn har hw, hofFn, List.sum_map_zip_ofFn]
    rfl

private theorem evalSPCircuitStep_exact (Δ : ℕ) {n : ℕ} (C : SPCircuit ℚ n) (xs : List ℕ) :
    let pd := Circuit.rawDepthWithTable SigmaPiOp.mulCost n C.code.1
    let initVals := (List.range n).map fun i => (xs.getD i 0 : ℚ)
    let fullVal := evalCode (sigmaPiInterpretation ℚ) 0
      (List.ofFn fun i : Fin n => (xs.getD i.val 0 : ℚ)) C.code.1
    ∀ (k : ℕ), k ≤ C.size →
      ∀ u < n + k, pd.getD u 0 ≤ Δ →
        ((C.code.1.take k).foldl (evalSPCircuitStep Δ pd) initVals).getD u 0 =
          fullVal.getD u 0 := by
  intro pd initVals fullVal k hk
  have hcodeLen : C.code.1.length = C.size := Circuit.length_code_fst C
  induction k with
  | zero =>
    intro u hu _
    obtain ⟨_, ht⟩ := prefix_evalCode (sigmaPiInterpretation ℚ) 0
      (List.ofFn fun i : Fin n => (xs.getD i.val 0 : ℚ)) C.code.1
    rw [show fullVal = _ from ht.symm,
      List.getD_append _ _ _ _ (by simp [Nat.lt_of_lt_of_eq hu (Nat.add_zero n)])]
    simp [initVals, List.getD_eq_getElem?_getD, Nat.lt_of_lt_of_eq hu (Nat.add_zero n)]
  | succ k ih =>
    have hkt : k < C.code.1.length := by omega
    set vals := (C.code.1.take k).foldl (evalSPCircuitStep Δ pd) initVals with hvals
    have hlen : vals.length = n + k := by
      simp [hvals, length_foldl_evalSPCircuitStep, initVals, Nat.min_eq_left hkt.le]
    have hg_wf := C.isCodeFrom_code.getElem k hkt
    rw [List.take_succ_eq_append_getElem hkt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← hvals]
    intro u hu hpd_u
    by_cases huk : u < n + k
    · exact (List.getD_append _ _ _ _ (hlen ▸ huk)).trans (ih (Nat.le_of_succ_le hk) u huk hpd_u)
    · obtain rfl : u = n + k := by omega
      simp only [evalSPCircuitStep, hlen, hpd_u, ↓reduceIte]
      rw [← hlen, List.getD_append_cons_length, hlen, show fullVal.getD (n + k) 0 = _ by
        simpa only [List.length_ofFn] using getD_evalCode (sigmaPiInterpretation ℚ) 0
          (List.ofFn fun i : Fin n => (xs.getD i.val 0 : ℚ))
          (by simpa using C.isCodeFrom_code) (List.getElem?_eq_getElem hkt)]
      refine evalSigmaPiGate_eq_interpretation hg_wf.1 fun w hw => ?_
      have hwin : w < n + k := by simpa only [Nat.add_zero] using hg_wf.2 w hw
      have hpd_w : pd.getD w 0 + C.code.1[k].1.mulCost ≤ pd.getD (n + k) 0 :=
        Circuit.getD_rawDepthWithTable_wire_le (σ := sigmaPiSignature ℚ)
          SigmaPiOp.mulCost n C.code.1 hkt hw hwin
      exact ih (Nat.le_of_succ_le hk) w hwin (by omega)

/-- Whenever `C.2.productDepth ≤ Δ`, `evalSPCircuitBounded Δ C xs` computes the exact rational
evaluation of `C.2` at `i ↦ (xs.getD i 0 : ℚ)`. -/
theorem evalSPCircuitBounded_eq_eval {Δ : ℕ} {C : Σ n, SPCircuit ℚ n}
    (hΔ : C.2.productDepth ≤ Δ) (xs : List ℕ) :
    evalSPCircuitBounded Δ C xs =
      C.2.eval (sigmaPiInterpretation ℚ) (fun i => (xs.getD i.val 0 : ℚ)) 0 := by
  have hcodeLen : C.2.code.1.length = C.2.size := Circuit.length_code_fst C.2
  have hex := evalSPCircuitStep_exact Δ C.2 xs C.2.size le_rfl
  rw [show C.2.code.1.take C.2.size = C.2.code.1 from List.take_of_length_le hcodeLen.le] at hex
  have hout_eq : C.2.code.2.getD 0 0 = (C.2.outputs 0).toNat := by simp [Circuit.code]
  have hout_pd : (Circuit.rawDepthWithTable SigmaPiOp.mulCost C.1 C.2.code.1).getD
      (C.2.outputs 0).toNat 0 ≤ Δ := by
    have hpd_le : (Circuit.rawDepthWithTable SigmaPiOp.mulCost C.1 C.2.code.1).getD
        (C.2.outputs 0).toNat 0 ≤ Circuit.rawDepthWithCode SigmaPiOp.mulCost C.1 C.2.code := by
      simp only [Circuit.rawDepthWithCode, Circuit.code, List.ofFn_succ, List.ofFn_zero,
        List.foldl_cons, List.foldl_nil, Nat.zero_max]
      rfl
    exact hpd_le.trans (by
      rwa [Circuit.rawDepthWithCode_code_eq_depthWith SigmaPiOp.mulCost C.2,
        ← SPCircuit.productDepth])
  rw [evalSPCircuitBounded, hout_eq, hex _ (C.2.outputs 0).toNat_lt hout_pd, Circuit.eval_eq_getD]

/-! #### Bit-length invariant for `evalSPCircuitBounded Δ` -/

private theorem rat_abs_le_natAbs_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  conv_lhs => rw [← Rat.num_div_den q]
  rw [abs_div, abs_of_nonneg (a := (q.den : ℚ)) (Nat.cast_nonneg q.den),
    show |(q.num : ℚ)| = (q.num.natAbs : ℚ) by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
  exact div_le_self (Nat.cast_nonneg _) hd

private theorem length_encRat_le_of_abs_den (v : ℚ) {a b : ℕ}
    (habs : |v| ≤ ((2 ^ a : ℕ) : ℚ)) (hden : v.den ≤ 2 ^ b) :
    (encRat v).length ≤ 2 * (a + b + 1) + (b + 1) + 3 := by
  have hnum_eq : (v.num.natAbs : ℚ) = |v| * (v.den : ℚ) := by
    conv_rhs => lhs; rw [← Rat.num_div_den v]
    rw [abs_div, abs_of_nonneg (a := (v.den : ℚ)) (Nat.cast_nonneg v.den),
      div_mul_cancel₀ _ (by exact_mod_cast v.den_pos.ne'), ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  have hnum : v.num.natAbs ≤ 2 ^ (a + b) := by
    rw [pow_add]
    have hq : (v.num.natAbs : ℚ) ≤ ((2 ^ a * 2 ^ b : ℕ) : ℚ) := by
      rw [hnum_eq, Nat.cast_mul]
      exact mul_le_mul habs (by exact_mod_cast hden) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast hq
  have hlen := length_encRat_le v hnum hden
  simp only [Nat.size_pow] at hlen
  omega

private def opDenProd : SigmaPiOp ℚ → ℕ
  | .const a => a.den
  | .add _ c => ∏ j, (c j).den
  | .mul _ => 1

private theorem opDenProd_pos (op : SigmaPiOp ℚ) : 0 < opDenProd op := by
  cases op with
  | const a => exact a.den_pos
  | add _ c => exact Finset.prod_pos fun j _ => (c j).den_pos
  | mul _ => exact Nat.one_pos

private theorem opDenProd_le_two_pow (op : SigmaPiOp ℚ) :
    opDenProd op ≤ 2 ^ (SigmaPiOp.encoding encRat op).length := by
  cases op with
  | const a =>
    exact (den_lt_two_pow_length_encRat a).le.trans
      (Nat.pow_le_pow_right two_pos (by enc_len [SigmaPiOp.encoding_const]))
  | mul _ => exact Nat.one_le_two_pow
  | add m c =>
    have hprod : ∏ j : Fin m, (c j).den ≤ ((List.ofFn c).map Rat.height).prod := by
      rw [List.map_ofFn, List.prod_ofFn]
      exact Finset.prod_le_prod fun j _ => Rat.den_le_height (c j)
    exact (hprod.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans
      ((two_pow_mul_prod_height_le (List.ofFn c)).trans
        (Nat.pow_le_pow_right two_pos (by enc_len [SigmaPiOp.encoding_add])))

private def circuitDenProd (gates : List (SigmaPiOp ℚ × List ℕ)) : ℕ :=
  (gates.map fun g => opDenProd g.1).prod

private theorem circuitDenProd_pos (gates : List (SigmaPiOp ℚ × List ℕ)) :
    0 < circuitDenProd gates :=
  List.prod_pos fun _ hx => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    exact opDenProd_pos g.1

private theorem circuitDenProd_le_two_pow {n : ℕ} (C : SPCircuit ℚ n) :
    circuitDenProd C.code.1 ≤ 2 ^ (encRatSPCircuit ⟨n, C⟩).length := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  have hgates : ∀ l, circuitDenProd l ≤ 2 ^ (encList encG l).length := fun l => by
    induction l with
    | nil => simp [circuitDenProd]
    | cons g rest ih =>
      have hg : opDenProd g.1 ≤ 2 ^ (encG g).length :=
        (opDenProd_le_two_pow g.1).trans (Nat.pow_le_pow_right two_pos (length_le_encProd_left ..))
      exact ((Nat.mul_le_mul hg ih).trans_eq (pow_add ..).symm).trans
        (Nat.pow_le_pow_right two_pos (by enc_len))
  exact (hgates C.code.1).trans (Nat.pow_le_pow_right two_pos (by
    enc_len [encG, encRatSPCircuit, Circuit.encCircuit_apply, Circuit.encCode]))

private def depthExp (W S : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g + 1
  | r + 1, g => W * depthExp W S r S + (g + 1)

private theorem depthExp_mono_g {W S r g₁ g₂ : ℕ} (h : g₁ ≤ g₂) :
    depthExp W S r g₁ ≤ depthExp W S r g₂ := by
  cases r <;> simp only [depthExp] <;> omega

private theorem depthExp_mono_r {W S g r₁ r₂ : ℕ} (hW : 1 ≤ W) (hg : g ≤ S) (h : r₁ ≤ r₂) :
    depthExp W S r₁ g ≤ depthExp W S r₂ g := by
  induction h with
  | refl => exact le_rfl
  | @step r _ ih =>
    refine ih.trans ?_
    have h1 : depthExp W S r g ≤ depthExp W S r S := depthExp_mono_g hg
    simp only [depthExp]
    have h2 : depthExp W S r S ≤ W * depthExp W S r S := Nat.le_mul_of_pos_left _ hW
    omega

private theorem depthExp_le_pow {W S : ℕ} :
    ∀ r : ℕ, depthExp W S r S ≤ (W + 1) ^ r * (S + 1)
  | 0 => by simp [depthExp]
  | r + 1 => by
    have ih := depthExp_le_pow (W := W) (S := S) r
    have h1 : S + 1 ≤ (W + 1) ^ r * (S + 1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    simp only [depthExp, pow_succ']
    nlinarith

private theorem depthExp_succ_g (W S r k : ℕ) :
    depthExp W S r (k + 1) = depthExp W S r k + 1 := by
  cases r with
  | zero => simp [depthExp]
  | succ _ => simp [depthExp]; omega

private def WireValBound (W S A D₀ : ℕ) (v : ℚ) (r k : ℕ) : Prop :=
  v.den ∣ D₀ ^ depthExp W S r k ∧ |v| ≤ ((W * A : ℕ) : ℚ) ^ depthExp W S r k

private theorem WireValBound.mono {W S A D₀ r₁ r₂ k₁ k₂ : ℕ} {v : ℚ}
    (hW1 : 1 ≤ W) (hA1 : 1 ≤ A) (hk₁ : k₁ ≤ S) (hr : r₁ ≤ r₂) (hk : k₁ ≤ k₂)
    (hv : WireValBound W S A D₀ v r₁ k₁) : WireValBound W S A D₀ v r₂ k₂ := by
  have hmono := (depthExp_mono_r hW1 hk₁ hr).trans (depthExp_mono_g hk)
  exact ⟨hv.1.trans (pow_dvd_pow D₀ hmono),
    hv.2.trans (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos hW1 hA1) hmono)⟩

private theorem wireValBound_zero (W S A D₀ r k : ℕ) : WireValBound W S A D₀ 0 r k :=
  ⟨by simp, by positivity⟩

private theorem spCircuit_gate_bounds {n : ℕ} (C : SPCircuit ℚ n) (B : ℕ) :
    let L := (encRatSPCircuit ⟨n, C⟩).length
    let A := 2 ^ (L + B + 2)
    ∀ g ∈ C.code.1,
      g.2.length ≤ max L 1 ∧
      (∀ a : ℚ, g.1 = .const a → a.num.natAbs ≤ A) ∧
      (∀ m (c : Fin m → ℚ), g.1 = .add m c → ∀ j, (c j).num.natAbs ≤ A) ∧
      opDenProd g.1 ∣ circuitDenProd C.code.1 := by
  intro L A g hg
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  have hgateL : (encG g).length ≤ L :=
    (SizedListEncoding.length_elem_le (encA := encG) (encL := encList encG) C.code.1 g hg).trans
      (by change _ ≤ (encRatSPCircuit ⟨n, C⟩).length
          enc_len [encG, encRatSPCircuit, Circuit.encCircuit_apply, Circuit.encCode])
  have hge : (SigmaPiOp.encoding encRat g.1).length ≤ L :=
    (length_le_encProd_left _ _ g).trans hgateL
  refine ⟨?_, fun a ha => ?_, fun m c hc j => ?_, List.dvd_prod (List.mem_map.2 ⟨g, hg, rfl⟩)⟩
  · exact ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2).trans
      ((length_le_encProd_right _ _ g).trans hgateL)).trans (le_max_left _ _)
  · rw [ha] at hge
    have : (encRat a).length ≤ L := by enc_len [SigmaPiOp.encoding_const] at hge ⊢
    exact (natAbs_num_lt_two_pow_length_encRat a).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  · rw [hc] at hge
    have := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
      (List.ofFn c) (c j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    have : (encList encRat (List.ofFn c)).length ≤ L := by enc_len [SigmaPiOp.encoding_add] at hge ⊢
    exact (natAbs_num_lt_two_pow_length_encRat (c j)).le.trans
      (Nat.pow_le_pow_right two_pos (by omega))

private theorem rat_den_sum_common_dvd {m : ℕ} (c v : Fin m → ℚ) (R : ℕ)
    (hv : ∀ j, (v j).den ∣ R) :
    (∑ j : Fin m, c j * v j).den ∣ (∏ j : Fin m, (c j).den) * R :=
  (Finset.Rat.den_sum_dvd_lcm_den Finset.univ _).trans <| Finset.lcm_dvd fun j _ =>
    ((Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul_left _ (hv j))).trans
      (Nat.mul_dvd_mul_right (Finset.dvd_prod_of_mem (fun k => (c k).den) (Finset.mem_univ j)) R)

private theorem evalSPCircuitStep_bound_add {W S A D₀ r k m : ℕ} (hmW : m ≤ W)
    {vals : List ℚ} {ws : List ℕ} (hgm : ws.length = m) (c : Fin m → ℚ)
    (hcA : ∀ j, (c j).num.natAbs ≤ A) (hcdvd : ∏ j : Fin m, (c j).den ∣ D₀)
    (hv : ∀ j : Fin m, WireValBound W S A D₀ (vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0) r k) :
    WireValBound W S A D₀ (evalSigmaPiGate vals (.add m c) ws) r (k + 1) := by
  have hsum_eq : evalSigmaPiGate vals (.add m c) ws =
      ∑ j : Fin m, c j * vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0 := by
    simp only [evalSigmaPiGate, map_getD_eq_ofFn hgm fun _ _ => rfl, List.sum_map_zip_ofFn]
  rw [WireValBound, hsum_eq, depthExp_succ_g, pow_succ', pow_succ']
  refine ⟨(rat_den_sum_common_dvd c _ _ fun j => (hv j).1).trans (Nat.mul_dvd_mul_right hcdvd _),
    ?_⟩
  calc |∑ j : Fin m, c j * vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0|
      ≤ ∑ j : Fin m, |c j * vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, (A : ℚ) * ((W * A : ℕ) : ℚ) ^ depthExp W S r k :=
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul ((rat_abs_le_natAbs_num _).trans (by exact_mod_cast hcA j))
            (hv j).2 (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (m : ℚ) * ((A : ℚ) * ((W * A : ℕ) : ℚ) ^ depthExp W S r k) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (W : ℚ) * ((A : ℚ) * ((W * A : ℕ) : ℚ) ^ depthExp W S r k) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmW) (by positivity)
    _ = ((W * A : ℕ) : ℚ) * ((W * A : ℕ) : ℚ) ^ depthExp W S r k := by push_cast; ring

private theorem evalSPCircuitStep_bound_mul {W S A D₀ r k m : ℕ} (hW1 : 1 ≤ W) (hA1 : 1 ≤ A)
    (hmW : m ≤ W) {vals : List ℚ} {ws : List ℕ} (hgm : ws.length = m)
    (hv : ∀ j : Fin m, WireValBound W S A D₀ (vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0) r S) :
    WireValBound W S A D₀ (evalSigmaPiGate vals (.mul m) ws) (r + 1) (k + 1) := by
  have hprod_eq : evalSigmaPiGate vals (.mul m) ws =
      ∏ j : Fin m, vals.getD (ws[j.val]'(hgm ▸ j.isLt)) 0 := by
    simp only [evalSigmaPiGate, map_getD_eq_ofFn hgm fun _ _ => rfl, List.prod_ofFn]
  have hexp_le : m * depthExp W S r S ≤ depthExp W S (r + 1) (k + 1) :=
    (Nat.mul_le_mul_right _ hmW).trans (Nat.le_add_right _ _)
  rw [WireValBound, hprod_eq]
  refine ⟨?_, ?_⟩
  · have hd := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _ fun j : Fin m => fun _ => (hv j).1
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm] at hd
    exact ((Finset.Rat.den_prod_dvd_prod_den _ _).trans hd).trans (pow_dvd_pow D₀ hexp_le)
  · rw [Finset.abs_prod]
    exact ((Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => (hv j).2).trans_eq (by
        simp [Finset.prod_const, ← pow_mul, Nat.mul_comm])).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos hW1 hA1) hexp_le)

private theorem evalSPCircuitStep_bound_gate {Δ n W S A D₀ k r : ℕ} (hW1 : 1 ≤ W) (hA1 : 1 ≤ A)
    (hkS : k ≤ S) {pd : List ℕ} {vals : List ℚ} {g : SigmaPiOp ℚ × List ℕ}
    (hg_len : g.2.length ≤ W) (hg_ar : g.2.length = g.1.arity) (hg_in : ∀ w ∈ g.2, w < n + k)
    (hcost_le : g.1.mulCost ≤ r) (harg_le : ∀ w ∈ g.2, pd.getD w 0 + g.1.mulCost ≤ r)
    (hconst : ∀ a : ℚ, g.1 = .const a → a.num.natAbs ≤ A)
    (haddc : ∀ m (c : Fin m → ℚ), g.1 = .add m c → ∀ j, (c j).num.natAbs ≤ A)
    (hop_dvd : opDenProd g.1 ∣ D₀)
    (hu_inv : ∀ u < n + k, WireValBound W S A D₀ (vals.getD u 0) (min (pd.getD u 0) Δ) k) :
    WireValBound W S A D₀ (evalSigmaPiGate vals g.1 g.2) r (k + 1) := by
  cases hop : g.1 with
  | const a =>
    have hge1 : 1 ≤ depthExp W S r (k + 1) := by rw [depthExp_succ_g]; omega
    have hdvd : a.den ∣ D₀ := by rwa [hop, opDenProd] at hop_dvd
    have habs : |a| ≤ ((W * A : ℕ) : ℚ) := (rat_abs_le_natAbs_num a).trans
      (by exact_mod_cast (hconst a hop).trans (Nat.le_mul_of_pos_left _ hW1))
    exact ⟨hdvd.trans (dvd_pow_self D₀ (by omega)),
      habs.trans (le_self_pow₀ (by exact_mod_cast Nat.mul_pos hW1 hA1) (by omega))⟩
  | add m c =>
    have hgm : g.2.length = m := by simpa [hop] using hg_ar
    refine evalSPCircuitStep_bound_add (hgm ▸ hg_len) hgm c (haddc m c hop)
      (by rwa [hop, opDenProd] at hop_dvd) fun j => ?_
    have hwmem : g.2[j.val]'(hgm ▸ j.isLt) ∈ g.2 := List.getElem_mem _
    exact (hu_inv _ (hg_in _ hwmem)).mono hW1 hA1 hkS
      ((Nat.min_le_left _ _).trans (by simpa [hop] using harg_le _ hwmem)) le_rfl
  | mul m =>
    have hgm : g.2.length = m := by simpa [hop] using hg_ar
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp [hop] at hcost_le; omega : r ≠ 0)
    refine evalSPCircuitStep_bound_mul hW1 hA1 (hgm ▸ hg_len) hgm fun j => ?_
    have hwmem : g.2[j.val]'(hgm ▸ j.isLt) ∈ g.2 := List.getElem_mem _
    have hwr : min (pd.getD (g.2[j.val]'(hgm ▸ j.isLt)) 0) Δ ≤ r' := by
      have := harg_le _ hwmem; simp only [hop, SigmaPiOp.mulCost] at this; omega
    exact (hu_inv _ (hg_in _ hwmem)).mono hW1 hA1 hkS hwr hkS

private theorem evalSPCircuitStep_bound (Δ : ℕ) {n : ℕ} (C : SPCircuit ℚ n) (xs : List ℕ) :
    let L := (encRatSPCircuit ⟨n, C⟩).length
    let B := (encList encNat xs).length
    let W := max L 1
    let A := 2 ^ (L + B + 2)
    let D₀ := circuitDenProd C.code.1
    let pd := Circuit.rawDepthWithTable SigmaPiOp.mulCost n C.code.1
    let initVals := (List.range n).map fun i => (xs.getD i 0 : ℚ)
    ∀ (k : ℕ), k ≤ C.size →
      ∀ u < n + k, WireValBound W C.size A D₀
        (((C.code.1.take k).foldl (evalSPCircuitStep Δ pd) initVals).getD u 0)
        (min (pd.getD u 0) Δ) k := by
  intro L B W A D₀ pd initVals k hk
  have hW1 : 1 ≤ W := le_max_right _ _
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hcodeLen : C.code.1.length = C.size := Circuit.length_code_fst C
  induction k with
  | zero =>
    intro u hu
    have hun : u < n := by omega
    have hpd0 : pd.getD u 0 = 0 :=
      Circuit.getD_rawDepthWithTable_input (σ := sigmaPiSignature ℚ)
        SigmaPiOp.mulCost n C.code.1 hun
    have hinit : initVals.getD u 0 = (xs.getD u 0 : ℚ) := by
      simp [initVals, List.getD_eq_getElem?_getD, hun]
    simp only [List.take_zero, List.foldl_nil, hpd0, Nat.zero_min, WireValBound, depthExp,
      Nat.zero_add, pow_one, hinit]
    refine ⟨by simp, ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast
      (List.getD_le_of_forall_le (fun _ hx => mem_le_two_pow_length_encList hx) u).trans
        ((Nat.pow_le_pow_right two_pos (by omega : B ≤ L + B + 2)).trans
          (Nat.le_mul_of_pos_left _ hW1))
  | succ k ih =>
    have hkt : k < C.code.1.length := by omega
    have hg_wf := C.isCodeFrom_code.getElem k hkt
    set vals := (C.code.1.take k).foldl (evalSPCircuitStep Δ pd) initVals with hvals
    have hlen : vals.length = n + k := by
      simp [hvals, length_foldl_evalSPCircuitStep, initVals, Nat.min_eq_left hkt.le]
    rw [List.take_succ_eq_append_getElem hkt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← hvals]
    intro u hu
    by_cases huk : u < n + k
    · simp only [evalSPCircuitStep]
      rw [List.getD_append _ _ _ _ (hlen ▸ huk)]
      exact (ih (Nat.le_of_succ_le hk) u huk).mono hW1 hA1 (Nat.le_of_succ_le hk) le_rfl
        (Nat.le_succ k)
    · obtain rfl : u = n + k := by omega
      simp only [evalSPCircuitStep, hlen]
      rw [← hlen, List.getD_append_cons_length, hlen]
      split_ifs with hpdΔ
      · rw [Nat.min_eq_left hpdΔ]
        obtain ⟨hg_len, hc1, hc2, hdvd⟩ := spCircuit_gate_bounds C B _ (List.getElem_mem hkt)
        exact evalSPCircuitStep_bound_gate hW1 hA1 (Nat.le_of_succ_le hk) hg_len hg_wf.1
          (fun w hw => by have := hg_wf.2 w hw; omega)
          (by rw [Circuit.getD_rawDepthWithTable_gate (σ := sigmaPiSignature ℚ)
                SigmaPiOp.mulCost n C.code.1 hkt]; exact Nat.le_add_left _ _)
          (fun w hw => Circuit.getD_rawDepthWithTable_wire_le (σ := sigmaPiSignature ℚ)
            SigmaPiOp.mulCost n C.code.1 hkt hw (by have := hg_wf.2 w hw; omega))
          hc1 hc2 hdvd (ih (Nat.le_of_succ_le hk))
      · exact wireValBound_zero ..

private theorem computableInPolyTime_evalSigmaPiGate :
    ComputableInPolyTime (fun p : List ℚ × (SigmaPiOp ℚ × List ℕ) =>
      evalSigmaPiGate p.1 p.2.1 p.2.2)
      (encProd (encList encRat) (Circuit.encGate (SigmaPiOp.encoding encRat))) encRat := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  let encIn := encProd (encList encRat) encG
  have hraw : ComputableInPolyTime (fun p : List ℚ × (SigmaPiOp ℚ × List ℕ) =>
      SigmaPiOp.equivSum p.2.1) encIn (encSum (encList encRat) (encSum encNat encRat)) :=
    (snd (encList encRat) encG).fst'.of_enc_eq fun _ => rfl
  have hvals : ComputableInPolyTime (fun p : List ℚ × (SigmaPiOp ℚ × List ℕ) =>
      p.2.2.map fun w => p.1.getD w 0) encIn (encList encRat) :=
    mapWithInput (encA := encNat) (by polytime)
      (listGetD_binary 0 (encA := encRat) (encL := encList encRat) (by polytime) (by polytime))
  have _ : ComputableInPolyTime
      (fun q : (List ℚ × (SigmaPiOp ℚ × List ℕ)) × List ℚ =>
        q.1.2.2.map fun w => q.1.1.getD w 0) (encProd encIn (encList encRat)) (encList encRat) :=
    hvals.comp (by polytime)
  have _ : ComputableInPolyTime
      (fun q : (List ℚ × (SigmaPiOp ℚ × List ℕ)) × ℕ =>
        q.1.2.2.map fun w => q.1.1.getD w 0) (encProd encIn encNat) (encList encRat) :=
    hvals.comp (by polytime)
  refine (sum3ElimWithInput hraw
    (fA := fun q : (List ℚ × (SigmaPiOp ℚ × List ℕ)) × List ℚ =>
      ((q.2.zip (q.1.2.2.map fun w => q.1.1.getD w 0)).map fun p => p.1 * p.2).sum)
    (fB := fun q : (List ℚ × (SigmaPiOp ℚ × List ℕ)) × ℕ =>
      (q.1.2.2.map fun w => q.1.1.getD w 0).prod)
    (fD := fun q : (List ℚ × (SigmaPiOp ℚ × List ℕ)) × ℚ => q.2)
    (by polytime) (by polytime) (by polytime)).of_enc_eq ?_
  rintro ⟨vals, op, ws⟩
  cases op <;> simp only [SigmaPiOp.equivSum, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
    evalSigmaPiGate]

@[local fun_prop]
private theorem computableInPolyTime_evalSigmaPiGate' {α : Type} {enc : α ↪ List Bool}
    {vals : α → List ℚ} {op : α → SigmaPiOp ℚ} {ws : α → List ℕ}
    (hvals : ComputableInPolyTime vals enc (encList encRat))
    (hop : ComputableInPolyTime op enc (SigmaPiOp.encoding encRat))
    (hws : ComputableInPolyTime ws enc (encList encNat)) :
    ComputableInPolyTime (fun a => evalSigmaPiGate (vals a) (op a) (ws a)) enc encRat :=
  computableInPolyTime_evalSigmaPiGate.comp (show ComputableInPolyTime
    (fun a => (vals a, op a, ws a)) enc
    (encProd (encList encRat) (encProd (SigmaPiOp.encoding encRat) (encList encNat))) by polytime)

private theorem computableInPolyTime_evalSPCircuitStep (Δ : ℕ) :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℚ) × (SigmaPiOp ℚ × List ℕ) =>
        evalSPCircuitStep Δ p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encUnary) (encList encRat))
        (Circuit.encGate (SigmaPiOp.encoding encRat)))
      (encList encRat) := by
  have _ : ComputableInPolyTime
      (fun p : (List ℕ × List ℚ) × (SigmaPiOp ℚ × List ℕ) => p.1.1.getD p.1.2.length 0)
      (encProd (encProd (encList encUnary) (encList encRat))
        (Circuit.encGate (SigmaPiOp.encoding encRat))) encUnary :=
    listGetD_binary 0 (encA := encUnary) (encL := encList encUnary) (by polytime) (by polytime)
  unfold evalSPCircuitStep
  polytime

private theorem length_encVals_evalSPCircuitStep_le (Δ : ℕ)
    (p : (Σ n, SPCircuit ℚ n) × List ℕ) {k : ℕ} (hk : k ≤ p.1.2.size) :
    let L := (encRatSPCircuit p.1).length
    let B := (encList encNat p.2).length
    let E := (L + 2) ^ (Δ + 1)
    let pd := Circuit.rawDepthWithTable SigmaPiOp.mulCost p.1.1 p.1.2.code.1
    let initVals := (List.range p.1.1).map fun i => (p.2.getD i 0 : ℚ)
    (encList encRat ((p.1.2.code.1.take k).foldl (evalSPCircuitStep Δ pd) initVals)).length ≤
      2 * L * (2 * (2 * ((3 * L + B + 4) * E + 1) + (L * E + 1) + 3) + 1) := by
  intro L B E pd initVals
  set W := max L 1
  set vals := (p.1.2.code.1.take k).foldl (evalSPCircuitStep Δ pd) initVals
  have hnL : p.1.1 ≤ L := Circuit.le_length_encCircuit _ p.1
  have hsL : p.1.2.size ≤ L := Circuit.size_le_length_encCircuit _ p.1
  have hlen : vals.length = p.1.1 + k := by
    simp [vals, length_foldl_evalSPCircuitStep, initVals,
      Nat.min_eq_left (hk.trans_eq (Circuit.length_code_fst p.1.2).symm)]
  have hW1 : 1 ≤ W := le_max_right _ _
  have hWA : W * 2 ^ (L + B + 2) ≤ 2 ^ (2 * L + B + 3) := by
    have hW_pow : W ≤ 2 ^ (L + 1) := max_le
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ L)))
      Nat.one_le_two_pow
    exact (Nat.mul_le_mul_right _ hW_pow).trans_eq (by rw [← pow_add]; ring_nf)
  refine length_encList_le_mul encRat (by omega) fun v hv => ?_
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv
  rw [show vals[u] = vals.getD u 0 from (List.getD_eq_getElem _ _ hu).symm]
  have hinv_u := evalSPCircuitStep_bound Δ p.1.2 p.2 k hk u (by omega)
  have hdep : depthExp W p.1.2.size (min (pd.getD u 0) Δ) k ≤ E :=
    (((depthExp_mono_r hW1 hk (Nat.min_le_right _ _)).trans (depthExp_mono_g (r := Δ) hk)).trans
      (depthExp_le_pow (W := W) (S := p.1.2.size) Δ)).trans
      ((Nat.mul_le_mul (Nat.pow_le_pow_left (by dsimp only [W]; omega) Δ) (by omega)).trans
        (pow_succ (L + 2) Δ).symm.le)
  have hvden : (vals.getD u 0).den ≤ 2 ^ (L * E) :=
    ((Nat.le_of_dvd (pow_pos (circuitDenProd_pos _) _) hinv_u.1).trans
      (Nat.pow_le_pow_left (circuitDenProd_le_two_pow p.1.2) _)).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left L hdep))
  have hvabs : |vals.getD u 0| ≤ ((2 ^ ((2 * L + B + 3) * E) : ℕ) : ℚ) :=
    hinv_u.2.trans (by
      exact_mod_cast ((Nat.pow_le_pow_left hWA _).trans_eq (pow_mul 2 _ _).symm).trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hdep)))
  have := length_encRat_le_of_abs_den (vals.getD u 0) hvabs hvden
  have : (2 * L + B + 3) * E + L * E ≤ (3 * L + B + 4) * E := by
    rw [← add_mul]; exact Nat.mul_le_mul_right E (by omega)
  omega

/-- **Polynomial-time bounded-depth evaluation of rational `SPCircuit`s:** for every fixed
product-depth bound `Δ`, `evalSPCircuitBounded Δ` runs in deterministic polynomial time across
all encoded `(C, xs)` pairs. -/
theorem computableInPolyTime_evalSPCircuitBounded (Δ : ℕ) :
    ComputableInPolyTime (fun p : (Σ n, SPCircuit ℚ n) × List ℕ =>
      evalSPCircuitBounded Δ p.1 p.2) encRatSPCircuitInput encRat := by
  let encG := Circuit.encGate (SigmaPiOp.encoding encRat)
  have hfold := foldlWith (encIn := encRatSPCircuitInput) (encA := encG) (encB := encList encRat)
    (encL := encList encG) (encP := encList encUnary)
    (par := fun p => Circuit.rawDepthWithTable SigmaPiOp.mulCost p.1.1 p.1.2.code.1)
    (list := fun p => p.1.2.code.1)
    (init := fun p => (List.range p.1.1).map fun i => (p.2.getD i 0 : ℚ))
    (step := evalSPCircuitStep Δ)
    (((Circuit.computableInPolyTime_rawDepthWithTable (σ := sigmaPiSignature ℚ)
      (SigmaPiOp.encoding encRat) SigmaPiOp.mulCost computableInPolyTime_mulCost).comp
      (show ComputableInPolyTime
        (fun p : (Σ n, SPCircuit ℚ n) × List ℕ => (p.1.1, p.1.2.code.1))
        encRatSPCircuitInput (encProd encUnary (encList encG)) by polytime)).of_enc_eq fun _ => rfl)
    (by polytime) (by polytime) (computableInPolyTime_evalSPCircuitStep Δ)
    (B := fun p =>
      let L := (encRatSPCircuit p.1).length
      let B := (encList encNat p.2).length
      let E := (L + 2) ^ (Δ + 1)
      2 * L * (2 * (2 * ((3 * L + B + 4) * E + 1) + (L * E + 1) + 3) + 1))
    (by growth_poly)
    fun p k hk => length_encVals_evalSPCircuitStep_le Δ p (Circuit.length_code_fst p.1.2 ▸ hk)
  exact listGetD_binary 0 (encA := encRat) (encL := encList encRat) hfold (by polytime)

/-! ### Checked boundary examples -/

/-- A dead `mul` gate of product-depth `1` does not affect `evalSPCircuitBounded 0` when the
output wire is an input wire (product-depth `0`), and `SPCircuit.IsSimple` is decidable. -/
private example :
    let prog : Program (sigmaPiSignature ℚ) 1 1 :=
      Program.empty.gate ⟨.mul 2, ![.input 0, .input 0]⟩
    let C : SPCircuit ℚ 1 := ⟨prog, ![.input 0]⟩
    C.productDepth = 0 ∧ ¬ C.IsSimple ∧ evalSPCircuitBounded 0 ⟨1, C⟩ [7] = 7 := by
  decide

private example :
    let prog : Program (sigmaPiSignature ℚ) 2 1 :=
      Program.empty.gate ⟨.mul 2, ![.input 0, .input 1]⟩
    let C : SPCircuit ℚ 2 := ⟨prog, ![.gate 0]⟩
    C.IsSimple ∧ C.productDepth = 1 ∧ evalSPCircuitBounded 1 ⟨2, C⟩ [3, 5] = 15 ∧
      evalSPCircuitBounded 0 ⟨2, C⟩ [3, 5] = 0 := by
  intro prog C
  refine ⟨by decide, by decide, ?_, by decide⟩
  rw [evalSPCircuitBounded_eq_eval (by decide)]
  simp [C, prog, Circuit.eval, Program.eval, Thunk.get, Program.evalVector, Line.eval,
    sigmaPiInterpretation, sigmaPiInterpretationWith, Fin.prod_univ_two]
  norm_num

private example :
    let F : SPFormula ℚ 2 := SPFormula.add ![1, -1] ![.input 0, .input 0]
    (SPFormula.toRPN F).length = 3 ∧ F.eval (sigmaPiInterpretation ℚ) ![5, 9] = 0 := by
  refine ⟨by decide, ?_⟩
  simp [SPFormula.add, sigmaPiInterpretation, sigmaPiInterpretationWith, Fin.sum_univ_two]

end Cslib.Circuits.Arithmetic
