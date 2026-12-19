/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.LinePoly
public import CslibFrontier.Computability.Interactive.GKR.Verifier
public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic honest prover for the core GKR rounds

This module replaces the `noncomputable` core GKR honest prover with explicit, division-free
modular algorithms and a deterministic `Prover.ofHistoryFun` prover
(`Cslib.Interactive.GKR.coreHistoryProver`):

1. **Bottom-up layer evaluation** (`evalLayerTable`): computes the layer value table `W_m` modulo
   `max p 1` from `input` and a Boolean wiring recognizer `wiring : WiringQuery I → Bool` by
   folding modular gate sums layer by layer.
2. **Sumcheck round polynomial** (`sumcheckRoundCoeffs`): computes the 3 coefficients (degree
   `≤ 2`) of `Sumcheck.roundPoly (C.summand i W_i z) r` modulo `max p 1` without division,
   summing over the `2 ^ (width (i + 1) + 2 * width i)` Boolean wiring triples.
3. **Line-restriction polynomial** (`linePolyCoeffs`, re-exported from
   `CslibFrontier.Computability.Interactive.GKR.LinePoly`): computes the `width i + 1` coefficients
   of `restrictLine y w W_i` modulo `max p 1` without division.
4. **Core completeness.** The deterministic prover achieves exact `acceptProb = 1` against
   `verifierWithLineCheck C (fun q => pure (check q)) inst` whenever `inst.modulus.Prime`,
   `minModulus (C inst.index) ≤ inst.modulus`, `inst.CorrectOutputFor C`, `wiring` recognizes
   the circuit's wiring on valid layer queries, and `check` accepts all correct line equations.
5. **Prover cost.** Both runtime theorems require polynomial-time wiring. The padded version
   also requires polynomial-time depth and width functions, with `S` bounding both the natural
   index and the circuit's `sizeBound`. The `IsLogSpaceUniform` version takes `S` equal to
   `sizeBound`. Both certify native multi-tape time and space polynomial in
   `S + |encReplyInput|` per message and total prover time polynomial in `S + |encInstance|`
   over the core interaction. The delegated line-equation subprotocol prover remains open
   under #892.

## Main definitions

* `Cslib.Interactive.GKR.LayeredCircuit.sizeBound`: uniform size parameter
  `max depth (max_{i ≤ depth} 2 ^ width i)` (at least `1`).
* `Cslib.Interactive.GKR.evalLayerTable`: bottom-up modular evaluation of layer `m`.
* `Cslib.Interactive.GKR.sumcheckRoundCoeffs`: 3-coefficient honest GKR sumcheck round polynomial.
* `Cslib.Interactive.GKR.coreHistoryReply`, `Cslib.Interactive.GKR.coreHistoryProver`:
  `Prover.ofHistoryFun` deterministic core GKR honest prover.

## Main results

* `Cslib.Interactive.GKR.tableFn_evalLayerTable`: `evalLayerTable` computes `LayeredCircuit.value`.
* `Cslib.Interactive.GKR.ofNatCoeffList_sumcheckRoundCoeffs`: `sumcheckRoundCoeffs` computes the
  exact honest GKR sumcheck round polynomial.
* `Cslib.Interactive.GKR.length_coreHistoryReply_le`,
  `Cslib.Interactive.GKR.length_coreHistoryReply_le_of_width_le`: reply-length bounds
  `≤ (sizeBound + 3) * elemWidth p` (unconditional) and `≤ (W + 3) * elemWidth p` (under a
  per-layer width bound `∀ i < depth, width i ≤ W`).
* `Cslib.Interactive.GKR.support_run_verifierWithLineCheck_coreHistoryProver_bounds`: transcript
  length and message/reply length bounds on every core GKR execution.
* `Cslib.Interactive.GKR.acceptProb_verifierWithLineCheck_coreHistoryProver`: exact completeness
  under the modulus, output, wiring and line-check conditions above.
* `Cslib.Interactive.GKR.exists_computableInO_coreHistoryReply_of_paddedWiring`,
  `Cslib.Interactive.GKR.exists_polyTimeCoreProver_of_paddedWiring`: native multi-tape
  `ComputableInOWithOutput` per-message and total-interaction `poly(S, log p, |encInstance|)`
  runtime certificates under the padded wiring, depth and width hypotheses above.
* `Cslib.Interactive.GKR.exists_computableInO_coreHistoryReply_of_isLogSpaceUniform`,
  `Cslib.Interactive.GKR.exists_polyTimeCoreProver_of_isLogSpaceUniform`: matching per-message and
  total-interaction `poly(sizeBound, log p, |encInstance|)` certificates for a
  `LayeredCircuit.IsLogSpaceUniform` family with polynomial-time wiring.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022]
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### Uniform circuit size bound -/

/-- Uniform size parameter `max C.depth (max_{i ≤ C.depth} 2 ^ C.width i)` (at least `1`). -/
@[expose] def LayeredCircuit.sizeBound (C : LayeredCircuit) : ℕ :=
  max C.depth (((List.range (C.depth + 1)).map fun i => 2 ^ C.width i).foldl max 1)

theorem LayeredCircuit.one_le_sizeBound (C : LayeredCircuit) : 1 ≤ C.sizeBound :=
  (List.le_foldl_max_self _ 1).trans (le_max_right _ _)

theorem LayeredCircuit.depth_le_sizeBound (C : LayeredCircuit) : C.depth ≤ C.sizeBound :=
  le_max_left _ _

theorem LayeredCircuit.two_pow_width_le_sizeBound (C : LayeredCircuit) {i : ℕ}
    (hi : i ≤ C.depth) : 2 ^ C.width i ≤ C.sizeBound := by
  have hmem : 2 ^ C.width i ∈ (List.range (C.depth + 1)).map fun j => 2 ^ C.width j :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  exact (List.mem_le_foldl_max hmem).trans (le_max_right _ _)

theorem LayeredCircuit.width_le_sizeBound (C : LayeredCircuit) {i : ℕ}
    (hi : i ≤ C.depth) : C.width i ≤ C.sizeBound :=
  (Nat.le_of_lt Nat.lt_two_pow_self).trans (C.two_pow_width_le_sizeBound hi)

theorem LayeredCircuit.sizeBound_le (C : LayeredCircuit) {S : ℕ} (hd : C.depth ≤ S)
    (hw : ∀ i ≤ C.depth, 2 ^ C.width i ≤ S) : C.sizeBound ≤ S := by
  have h1 : 1 ≤ S := Nat.one_le_two_pow.trans (hw 0 (Nat.zero_le _))
  refine max_le hd (List.foldl_max_le h1 ?_)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hw i (Nat.lt_succ_iff.mp (List.mem_range.mp hi))

/-! ### Shared enumeration and modular-sum helpers -/

private theorem sum_range_pair {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → ℕ → M) :
    (∑ t ∈ Finset.range (a * b), f (t / b) (t % b)) =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f x y := by
  simp_rw [← Fin.sum_univ_eq_sum_range]
  exact (finProdFinEquiv.symm.sum_comp (fun t : Fin a × Fin b => f t.1.val t.2.val)).trans
    (Fintype.sum_prod_type _)

private theorem foldl_congr_mem {α β : Type} {l : List α} {f g : β → α → β} {init : β}
    (h : ∀ acc x, x ∈ l → f acc x = g acc x) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, h init a List.mem_cons_self]
    exact ih fun acc x hx => h acc x (List.mem_cons_of_mem a hx)

private theorem aeval_C_comp {R : Type*} [CommRing R] {σ : Type*}
    (f : σ → R) (P : MvPolynomial σ R) :
    MvPolynomial.aeval (Polynomial.C ∘ f) P = Polynomial.C (MvPolynomial.eval f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ### Bottom-up layer value table evaluation -/

/-- Query parameters for evaluating a single gate of layer `layer + 1` from layer `layer`'s table
`prevTable` modulo `max modulus 1`. -/
private structure GateEvalQuery (I : Type) where
  index : I
  layer : ℕ
  kIn : ℕ
  modulus : ℕ
  prevTable : List ℕ
  outGate : List Bool

/-- Tuple encoding of `GateEvalQuery I`. -/
private enc_structure encGateEvalQuery (I : Type) (encI : I ↪ List Bool) : GateEvalQuery I where
  index : encI,
  layer : encNat,
  kIn : encUnary,
  modulus : encNat,
  prevTable : encNatList,
  outGate : encBits

/-- Contribution of in-neighbour index pair `t` to gate `q.outGate` modulo `max q.modulus 1`. -/
private def gatePairTerm {I : Type} (wiring : WiringQuery I → Bool)
    (q : GateEvalQuery I) (t : ℕ) : ℕ :=
  let n := 2 ^ q.kIn
  let m := max q.modulus 1
  let bIdx := t / n
  let cIdx := t % n
  let bBits := binaryWord q.kIn bIdx
  let cBits := binaryWord q.kIn cIdx
  let wb := q.prevTable.getD bIdx 0
  let wc := q.prevTable.getD cIdx 0
  let addVal :=
    if wiring ⟨q.index, .add, q.layer, q.outGate, bBits, cBits⟩ then (wb + wc) % m else 0
  let mulVal :=
    if wiring ⟨q.index, .mul, q.layer, q.outGate, bBits, cBits⟩ then (wb * wc) % m else 0
  (addVal + mulVal) % m

/-- Evaluate a single gate modulo `max q.modulus 1` by streaming over all in-neighbour pairs. -/
private def evalGateMod {I : Type} (wiring : WiringQuery I → Bool) (q : GateEvalQuery I) : ℕ :=
  rangeModSum (gatePairTerm wiring q) (max q.modulus 1) (2 ^ q.kIn * 2 ^ q.kIn)

private theorem evalGateMod_lt {I : Type} (wiring : WiringQuery I → Bool) (q : GateEvalQuery I) :
    evalGateMod wiring q < max q.modulus 1 :=
  rangeModSum_lt _ (by omega) _

private theorem natCast_evalGateMod {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) [NeZero p]
    (W : List ℕ) (a : Fin ((C ι).width (r + 1)) → Bool)
    (hw : ∀ g (b c : Fin ((C ι).width r) → Bool),
      wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    ((evalGateMod wiring ⟨ι, r, (C ι).width r, p, W, List.ofFn a⟩ : ℕ) : ZMod p) =
      (C ι).step r (tableFn p ((C ι).width r) W) a := by
  classical
  set kIn := (C ι).width r
  set n := 2 ^ kIn
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [evalGateMod, natCast_rangeModSum]
  let term (bBits cBits : List Bool) : ZMod p :=
    (if wiring ⟨ι, .add, r, List.ofFn a, bBits, cBits⟩ then
        ((W.getD (binaryValue bBits) 0 : ℕ) : ZMod p) + (W.getD (binaryValue cBits) 0 : ℕ)
      else 0) +
    (if wiring ⟨ι, .mul, r, List.ofFn a, bBits, cBits⟩ then
        ((W.getD (binaryValue bBits) 0 : ℕ) : ZMod p) * (W.getD (binaryValue cBits) 0 : ℕ)
      else 0)
  have hcast (t : ℕ) :
      ((gatePairTerm wiring ⟨ι, r, kIn, p, W, List.ofFn a⟩ t : ℕ) : ZMod p) =
        term (binaryWord kIn (t / n)) (binaryWord kIn (t % n)) := by
    simp only [gatePairTerm, n, hm, term, ZMod.natCast_mod, Nat.cast_add, binaryValue_binaryWord]
    congr 1 <;> split_ifs <;> simp [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  rw [Finset.sum_congr rfl fun t _ => hcast t,
    sum_range_pair n n (fun b c => term (binaryWord kIn b) (binaryWord kIn c)),
    sum_binaryWord kIn (fun bBits => ∑ c ∈ Finset.range n, term bBits (binaryWord kIn c))]
  conv_lhs => arg 2; ext b; rw [sum_binaryWord kIn (fun cBits => term (List.ofFn b) cBits)]
  rw [Finset.sum_eq_single ((C ι).left r a)]
  · rw [Finset.sum_eq_single ((C ι).right r a)]
    · simp only [term, hw, LayeredCircuit.isWiring, tableFn, LayeredCircuit.step]
      cases (C ι).gate r a <;> simp
    · intro c _ hc; simp [term, hw, LayeredCircuit.isWiring, hc.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [term, hw, LayeredCircuit.isWiring, hb.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Layer-`0` value table of length `2 ^ k0`, reducing entries of `input` modulo `max p 1`. -/
private def initLayerTable (p k0 : ℕ) (input : List ℕ) : List ℕ :=
  (List.range (2 ^ k0)).map fun idx => input.getD idx 0 % max p 1

/-- Advance one layer from `W` (layer `r`) to layer `r + 1` modulo `max p 1`. -/
private def stepLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (r p : ℕ) (W : List ℕ) : List ℕ :=
  let kIn := (C ι).width r
  let kOut := (C ι).width (r + 1)
  (List.range (2 ^ kOut)).map fun aIdx =>
    evalGateMod wiring ⟨ι, r, kIn, p, W, binaryWord kOut aIdx⟩

/-- Evaluate layer `m` of `C ι` bottom-up from `input` modulo `max p 1` using `wiring`. -/
def evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).foldl (fun W r => stepLayerTable C wiring ι r p W)
    (initLayerTable p ((C ι).width 0) input)

private theorem length_initLayerTable (p k0 : ℕ) (input : List ℕ) :
    (initLayerTable p k0 input).length = 2 ^ k0 := by
  simp [initLayerTable]

private theorem mem_initLayerTable_lt (p k0 : ℕ) (input : List ℕ) {v : ℕ}
    (hv : v ∈ initLayerTable p k0 input) : v < max p 1 := by
  rw [initLayerTable, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact Nat.mod_lt _ (by omega)

private theorem tableFn_initLayerTable {p : ℕ} [NeZero p] (k0 : ℕ) (input : List ℕ) :
    tableFn p k0 (initLayerTable p k0 input) = tableFn p k0 input := by
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  funext a
  have hlt : binaryValue (List.ofFn a) < 2 ^ k0 := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  rw [tableFn, tableFn, initLayerTable, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hlt]
  simp [hm, ZMod.natCast_mod]

private theorem length_stepLayerTable {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) (W : List ℕ) :
    (stepLayerTable C wiring ι r p W).length = 2 ^ (C ι).width (r + 1) := by
  simp [stepLayerTable]

private theorem mem_stepLayerTable_lt {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) (W : List ℕ) {v : ℕ}
    (hv : v ∈ stepLayerTable C wiring ι r p W) : v < max p 1 := by
  rw [stepLayerTable, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact evalGateMod_lt wiring _

private theorem tableFn_stepLayerTable {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) [NeZero p] (W : List ℕ)
    (hw : ∀ g (a : Fin ((C ι).width (r + 1)) → Bool) (b c : Fin ((C ι).width r) → Bool),
      wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    tableFn p ((C ι).width (r + 1)) (stepLayerTable C wiring ι r p W) =
      (C ι).step r (tableFn p ((C ι).width r) W) := by
  funext a
  have hlt : binaryValue (List.ofFn a) < 2 ^ (C ι).width (r + 1) := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  have hbw : binaryWord ((C ι).width (r + 1)) (binaryValue (List.ofFn a)) = List.ofFn a := by
    simpa only [List.length_ofFn] using binaryWord_binaryValue (List.ofFn a)
  rw [tableFn, stepLayerTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some, hbw]
  exact natCast_evalGateMod C wiring ι r p W a (fun g b c => hw g a b c)

private theorem evalLayerTable_succ {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) :
    evalLayerTable C wiring ι p input (m + 1) =
      stepLayerTable C wiring ι m p (evalLayerTable C wiring ι p input m) := by
  simp only [evalLayerTable, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) :
    (evalLayerTable C wiring ι p input m).length = 2 ^ (C ι).width m := by
  cases m with
  | zero => exact length_initLayerTable p _ input
  | succ m => rw [evalLayerTable_succ]; exact length_stepLayerTable C wiring ι m p _

theorem mem_evalLayerTable_lt {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) {v : ℕ}
    (hv : v ∈ evalLayerTable C wiring ι p input m) : v < max p 1 := by
  cases m with
  | zero => exact mem_initLayerTable_lt p _ input hv
  | succ m => rw [evalLayerTable_succ] at hv; exact mem_stepLayerTable_lt C wiring ι m p _ hv

/-- Bottom-up modular table evaluation computes `LayeredCircuit.value` on
`tableFn p (width 0) input` for every layer `m ≤ (C ι).depth`. -/
theorem tableFn_evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) [NeZero p] (input : List ℕ)
    (hw : ∀ g r, r < (C ι).depth →
      ∀ (a : Fin ((C ι).width (r + 1)) → Bool) (b c : Fin ((C ι).width r) → Bool),
        wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    ∀ m, m ≤ (C ι).depth →
      tableFn p ((C ι).width m) (evalLayerTable C wiring ι p input m) =
        (C ι).value (tableFn p ((C ι).width 0) input) m
  | 0, _ => tableFn_initLayerTable _ input
  | m + 1, hm => by
    rw [evalLayerTable_succ, LayeredCircuit.value,
      tableFn_stepLayerTable C wiring ι m p _ (fun g => hw g m (by omega)),
      tableFn_evalLayerTable C wiring ι p input hw m (by omega)]

/-! ### Division-free honest GKR sumcheck round polynomial -/

/-- Query parameters for computing one coefficient (`coeffIdx ∈ {0, 1, 2}`) of a GKR sumcheck
round polynomial modulo `max modulus 1`. -/
private structure SumcheckRoundQuery (I : Type) where
  index : I
  layer : ℕ
  kIn : ℕ
  kOut : ℕ
  modulus : ℕ
  table : List ℕ
  point : List ℕ
  challenges : List ℕ
  coeffIdx : ℕ

/-- Tuple encoding of `SumcheckRoundQuery I`. -/
private enc_structure encSumcheckRoundQuery (I : Type) (encI : I ↪ List Bool) :
    SumcheckRoundQuery I where
  index : encI,
  layer : encNat,
  kIn : encUnary,
  kOut : encUnary,
  modulus : encNat,
  table : encNatList,
  point : encNatList,
  challenges : encNatList,
  coeffIdx : encUnary

/-- Linear evaluations `((L0, L1), (R0, R1))` of the two `valuePoly` halves for a wiring triple
`(uBits, vBits)` at challenges `ch` modulo `max p 1`. -/
private def sumcheckLinearCoeffs (p kIn : ℕ) (tbl ch : List ℕ) (uBits vBits : List Bool)
    (vIdx : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let m := max p 1
  let j := ch.length
  let L0 :=
    if j < kIn then
      evalTableMLEMod p kIn tbl (ch ++ 0 :: (uBits.drop (j + 1)).map Bool.toNat)
    else evalTableMLEMod p kIn tbl (ch.take kIn)
  let L1 :=
    if j < kIn then
      subModNat p (evalTableMLEMod p kIn tbl (ch ++ 1 :: (uBits.drop (j + 1)).map Bool.toNat)) L0
    else 0
  let R0 :=
    if j < kIn then tbl.getD vIdx 0 % m
    else
      let j' := j - kIn
      evalTableMLEMod p kIn tbl (ch.drop kIn ++ 0 :: (vBits.drop (j' + 1)).map Bool.toNat)
  let R1 :=
    if j < kIn then 0
    else
      let j' := j - kIn
      subModNat p
        (evalTableMLEMod p kIn tbl (ch.drop kIn ++ 1 :: (vBits.drop (j' + 1)).map Bool.toNat)) R0
  ((L0, L1), (R0, R1))

/-- Combine the gate flags, linear half-evaluations, indicator weight, and current bit into
coefficient `coeffIdx ∈ {0, 1, 2}` modulo `max p 1`. -/
private def sumcheckCombineCoeff (p : ℕ) (isAdd isMul uvBit : Bool)
    (coeffIdx weight L0 L1 R0 R1 : ℕ) : ℕ :=
  let m := max p 1
  let add0 := if isAdd then (L0 + R0) % m else 0
  let add1 := if isAdd then (L1 + R1) % m else 0
  let mul0 := if isMul then (L0 * R0) % m else 0
  let mul1 := if isMul then (L0 * R1 + L1 * R0) % m else 0
  let A0 := (add0 + mul0) % m
  let A1 := (add1 + mul1) % m
  if uvBit then
    match coeffIdx with
    | 0 => 0
    | 1 => (weight * A0) % m
    | _ => (weight * A1) % m
  else
    match coeffIdx with
    | 0 => (weight * A0) % m
    | 1 => (weight * subModNat p A1 A0) % m
    | _ => (weight * subModNat p 0 A1) % m

/-- Coefficient `q.coeffIdx` (`0`, `1`, or `2`) of the contribution of bit-label triple
`(aBits, uBits, vBits)` to the GKR sumcheck round polynomial modulo `max q.modulus 1`. -/
private def sumcheckTripleCoeffBits {I : Type} (wiring : WiringQuery I → Bool)
    (q : SumcheckRoundQuery I) (aBits uBits vBits : List Bool) (vIdx : ℕ) : ℕ :=
  let m := max q.modulus 1
  let isAdd := wiring ⟨q.index, .add, q.layer, aBits, uBits, vBits⟩
  let isMul := wiring ⟨q.index, .mul, q.layer, aBits, uBits, vBits⟩
  if !(isAdd || isMul) then 0
  else
    let uvBits := uBits ++ vBits
    let j := q.challenges.length
    let zWeight := evalIndicatorMod q.modulus aBits q.point
    let chWeight := evalIndicatorMod q.modulus (uvBits.take j) q.challenges
    let weight := (zWeight * chWeight) % m
    let lr := sumcheckLinearCoeffs q.modulus q.kIn q.table q.challenges uBits vBits vIdx
    sumcheckCombineCoeff q.modulus isAdd isMul (uvBits.getD j false) q.coeffIdx weight
      lr.1.1 lr.1.2 lr.2.1 lr.2.2

/-- Coefficient `q.coeffIdx` of wiring triple `t` modulo `max q.modulus 1`. -/
private def sumcheckTripleCoeff {I : Type} (wiring : WiringQuery I → Bool)
    (q : SumcheckRoundQuery I) (t : ℕ) : ℕ :=
  let n := 2 ^ q.kIn
  sumcheckTripleCoeffBits wiring q
    (binaryWord q.kOut (t / n / n)) (binaryWord q.kIn (t / n % n)) (binaryWord q.kIn (t % n))
    (t % n)

/-- Single coefficient `d ∈ {0, 1, 2}` of the honest GKR sumcheck round polynomial. -/
private def sumcheckRoundCoeff {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (i p : ℕ) (W z ch : List ℕ) (d : ℕ) : ℕ :=
  let kIn := (C ι).width i
  let kOut := (C ι).width (i + 1)
  rangeModSum (sumcheckTripleCoeff wiring ⟨ι, i, kIn, kOut, p, W, z, ch, d⟩)
    (max p 1) (2 ^ kOut * 2 ^ kIn * 2 ^ kIn)

/-- Compute the 3 coefficients `[c₀, c₁, c₂]` (modulo `max p 1`) of the honest GKR sumcheck round
polynomial for layer `i`, table `W`, layer-`i + 1` point `z`, and challenges `ch`. -/
def sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (i p : ℕ) (W z ch : List ℕ) : List ℕ :=
  [0, 1, 2].map fun d => sumcheckRoundCoeff C wiring ι i p W z ch d

theorem length_sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) (W z ch : List ℕ) :
    (sumcheckRoundCoeffs C wiring ι i p W z ch).length = 3 := by
  simp [sumcheckRoundCoeffs]

theorem mem_sumcheckRoundCoeffs_lt {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) (W z ch : List ℕ) {c : ℕ}
    (hc : c ∈ sumcheckRoundCoeffs C wiring ι i p W z ch) : c < max p 1 := by
  simp only [sumcheckRoundCoeffs, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨_, _, rfl⟩ := hc
  exact rangeModSum_lt _ (by omega) _

private theorem aeval_indicatorAt_mul_eq_prod {R : Type*} [CommRing R] {kIn : ℕ}
    (φ : Fin (kIn + kIn) → Polynomial R) (u v : Fin kIn → Bool) :
    MvPolynomial.aeval φ
        (indicatorAt (R := R) (Fin.castAdd kIn) u * indicatorAt (R := R) (Fin.natAdd kIn) v) =
      ∏ l : Fin (kIn + kIn), if Fin.append u v l then φ l else 1 - φ l := by
  rw [map_mul, indicatorAt, indicatorAt, map_prod, map_prod, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun m _ => ?_
    simp only [Fin.append_left]; cases u m <;> simp
  · refine Finset.prod_congr rfl fun m _ => ?_
    simp only [Fin.append_right]; cases v m <;> simp

private theorem prod_litFactor_phi_match {R : Type*} [CommRing R] {kIn j : ℕ}
    (hj : j < kIn + kIn) (r : Fin j → R) (uv : Fin (kIn + kIn) → Bool) :
    let φ : Fin (kIn + kIn) → Polynomial R := fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if uv ⟨j + 1 + (l.val - (j + 1)), by have := l.isLt; omega⟩ then 1 else 0)
    (∏ l : Fin (kIn + kIn), if uv l then φ l else 1 - φ l) =
      Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) *
        (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) := by
  intro φ
  have hsplit : (Finset.univ : Finset (Fin (kIn + kIn))) =
      Finset.univ.filter (fun l : Fin (kIn + kIn) => l.val < j) ∪
        ({⟨j, hj⟩} ∪ Finset.univ.filter (fun l : Fin (kIn + kIn) => j < l.val)) := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff, Fin.ext_iff]
    omega
  rw [hsplit, Finset.prod_union (by
      rw [Finset.disjoint_left]; intro l hl hr
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hl hr
      omega),
    Finset.prod_union (by
      rw [Finset.disjoint_left]; intro l hl hr
      simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hl hr
      omega),
    Finset.prod_singleton]
  have hgt : ∏ l ∈ Finset.univ.filter (fun l : Fin (kIn + kIn) => j < l.val),
      (if uv l then φ l else 1 - φ l) = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    have hlj : j < l.val := (Finset.mem_filter.mp hl).2
    have hidx : (⟨j + 1 + (l.val - (j + 1)), by have := l.isLt; omega⟩ : Fin (kIn + kIn)) = l :=
      Fin.ext (by simp; omega)
    simp only [φ, show ¬ l.val < j by omega, ↓reduceDIte, show ¬ l.val = j by omega, hidx]
    cases uv l <;> simp
  have hlt : ∏ l ∈ Finset.univ.filter (fun l : Fin (kIn + kIn) => l.val < j),
      (if uv l then φ l else 1 - φ l) =
      Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) := by
    rw [map_prod]
    refine Finset.prod_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun l₁ _ l₂ _ h => Fin.ext (Fin.mk.inj h))
      (fun m _ => ⟨⟨m.val, by omega⟩, by simp [m.isLt], rfl⟩)
      (fun l hl => ?_)
    have hlj : l.val < j := (Finset.mem_filter.mp hl).2
    simp only [φ, hlj, ↓reduceDIte, WireLit.litFactor]
    cases uv l <;> simp
  have heq : (if uv ⟨j, hj⟩ then φ ⟨j, hj⟩ else 1 - φ ⟨j, hj⟩) =
      (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) := by
    simp [φ]
  rw [hgt, mul_one, hlt, heq]

private theorem aeval_indicatorAt_mul_phi {R : Type*} [CommRing R] {kIn j : ℕ}
    (hj : j < kIn + kIn) (r : Fin j → R) (u v : Fin kIn → Bool)
    (b : Fin (kIn + kIn - (j + 1)) → Bool) :
    let uv : Fin (kIn + kIn) → Bool := Fin.append u v
    let φ : Fin (kIn + kIn) → Polynomial R := fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
    MvPolynomial.aeval φ
        (indicatorAt (R := R) (Fin.castAdd kIn) u * indicatorAt (R := R) (Fin.natAdd kIn) v) =
      if b = fun m => uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩ then
        Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) *
          (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X)
      else 0 := by
  intro uv φ
  rw [aeval_indicatorAt_mul_eq_prod]
  by_cases hb : b = fun m => uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩
  · subst hb
    simpa only [↓reduceIte, φ] using prod_litFactor_phi_match hj r uv
  · simp only [hb, ↓reduceIte]
    have hex : ∃ m : Fin (kIn + kIn - (j + 1)),
        b m ≠ uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩ := by
      by_contra hall; push Not at hall; exact hb (funext hall)
    obtain ⟨m, hm⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j + 1 + m.val, by have := m.isLt; omega⟩) ?_
    have hsub : (⟨j + 1 + m.val - (j + 1), by have := m.isLt; omega⟩ :
        Fin (kIn + kIn - (j + 1))) = m := Fin.ext (by simp)
    simp only [φ, show ¬ j + 1 + m.val < j by omega, ↓reduceDIte,
      show ¬ j + 1 + m.val = j by omega, hsub]
    cases hb' : b m <;> cases huv : uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩ <;>
      simp_all [uv]

private theorem evalIndicatorMod_take_append {p kIn j : ℕ} [NeZero p] (hj : j < kIn + kIn)
    (u v : Fin kIn → Bool) (ch : List ℕ) :
    ((evalIndicatorMod p ((List.ofFn u ++ List.ofFn v).take j) ch : ℕ) : ZMod p) =
      ∏ l : Fin j, WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (vecOfList p j ch l) := by
  let pref : Fin j → Bool := fun l => Fin.append u v ⟨l.val, by omega⟩
  have htake : (List.ofFn u ++ List.ofFn v).take j = List.ofFn pref := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_append, List.length_ofFn, Nat.min_eq_left hj.le]
    · intro idx h1 h2
      have hidx : idx < j := by simpa only [List.length_ofFn] using h2
      rw [List.getElem_take, List.getElem_ofFn]
      by_cases hlt : idx < kIn
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
        simpa [pref] using (Fin.append_left u v ⟨idx, hlt⟩).symm
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        have h' : (⟨idx, by omega⟩ : Fin (kIn + kIn)) = Fin.natAdd kIn ⟨idx - kIn, by omega⟩ :=
          Fin.ext (by simp; omega)
        dsimp only [pref]
        rw [h', Fin.append_right]
        congr 1; exact Fin.ext (by simp)
  rw [htake, natCast_evalIndicatorMod, eval_indicatorPoly_apply]
  rfl

private theorem aeval_valuePoly_linear {p kIn : ℕ} [Fact p.Prime] (W ch : List ℕ)
    (hj : ch.length < kIn + kIn) (u v : Fin kIn → Bool) :
    let b : Fin (kIn + kIn - (ch.length + 1)) → Bool :=
      fun m => Fin.append u v ⟨ch.length + 1 + m.val, by have := m.isLt; omega⟩
    let φ : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < ch.length then Polynomial.C (vecOfList p ch.length ch ⟨l.val, h⟩)
      else if h' : l.val = ch.length then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (ch.length + 1), by have := l.isLt; omega⟩ then 1 else 0)
    let L0 : ℕ := if ch.length < kIn then
      evalTableMLEMod p kIn W (ch ++ 0 :: ((List.ofFn u).drop (ch.length + 1)).map Bool.toNat)
      else evalTableMLEMod p kIn W (ch.take kIn)
    let L1 : ℕ := if ch.length < kIn then subModNat p
      (evalTableMLEMod p kIn W (ch ++ 1 :: ((List.ofFn u).drop (ch.length + 1)).map Bool.toNat))
      L0 else 0
    let R0 : ℕ := if ch.length < kIn then W.getD (binaryValue (List.ofFn v)) 0 % p
      else evalTableMLEMod p kIn W
        (ch.drop kIn ++ 0 :: ((List.ofFn v).drop (ch.length - kIn + 1)).map Bool.toNat)
    let R1 : ℕ := if ch.length < kIn then 0 else subModNat p (evalTableMLEMod p kIn W
      (ch.drop kIn ++ 1 :: ((List.ofFn v).drop (ch.length - kIn + 1)).map Bool.toNat)) R0
    MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) (tableFn p kIn W)) =
        Polynomial.C (L0 : ZMod p) + Polynomial.C (L1 : ZMod p) * Polynomial.X ∧
      MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) (tableFn p kIn W)) =
        Polynomial.C (R0 : ZMod p) + Polynomial.C (R1 : ZMod p) * Polynomial.X ∧
      (L1 : ZMod p) * (R1 : ZMod p) = 0 := by
  intro b φ L0 L1 R0 R1
  have hvp {e : Fin kIn → Fin (kIn + kIn)} :
      MvPolynomial.aeval φ (LayeredCircuit.valuePoly e (tableFn p kIn W)) =
        MvPolynomial.aeval (φ ∘ e) (multilinearExtension (tableFn p kIn W)) := by
    simp [LayeredCircuit.valuePoly, multilinearExtension, indicatorAt, indicatorPoly,
      map_sum, map_mul, map_prod, apply_ite]
  rw [hvp, hvp]
  by_cases hlt : ch.length < kIn
  · have hφL : φ ∘ Fin.castAdd kIn = fun m =>
        if h : m.val < ch.length then Polynomial.C (vecOfList p ch.length ch ⟨m.val, h⟩)
        else if m.val = ch.length then Polynomial.X
        else Polynomial.C (if u m then 1 else 0) := by
      funext m
      simp only [Function.comp_apply, φ, Fin.val_castAdd]
      by_cases h1 : m.val < ch.length
      · simp [h1]
      · by_cases h2 : m.val = ch.length
        · simp [h2]
        · have hidx : (⟨ch.length + 1 + (m.val - (ch.length + 1)), by omega⟩ :
              Fin (kIn + kIn)) = Fin.castAdd kIn m := Fin.ext (Nat.add_sub_of_le (by omega))
          simp [h1, h2, b, hidx, Fin.append_left]
    have hφR : φ ∘ Fin.natAdd kIn = Polynomial.C ∘ (bitPoint v : Fin kIn → ZMod p) := by
      funext m
      have hidx : (⟨ch.length + 1 + (kIn + m.val - (ch.length + 1)), by omega⟩ :
          Fin (kIn + kIn)) = Fin.natAdd kIn m := Fin.ext (Nat.add_sub_of_le (by omega))
      simp only [Function.comp_apply, φ, Fin.val_natAdd, show ¬ kIn + m.val < ch.length by omega,
        ↓reduceDIte, show ¬ kIn + m.val = ch.length by omega, b, hidx, Fin.append_right,
        bitPoint, bitVal]
    refine ⟨?_, ?_, by simp [R1, hlt]⟩
    · simpa only [hφL, L0, L1, hlt, ↓reduceIte] using aeval_multilinearExtension_slice W ch hlt u
    · rw [hφR, aeval_C_comp, eval_multilinearExtension]
      simp [R0, R1, hlt, tableFn, ZMod.natCast_mod]
  · have hdropLen : (ch.drop kIn).length = ch.length - kIn := by simp
    have hφL : φ ∘ Fin.castAdd kIn = Polynomial.C ∘ vecOfList p kIn (ch.take kIn) := by
      funext m
      simp [φ, vecOfList, List.getD_eq_getElem?_getD, show m.val < ch.length by omega]
    have hφR : φ ∘ Fin.natAdd kIn = fun m =>
        if h : m.val < (ch.drop kIn).length then
          Polynomial.C (vecOfList p (ch.drop kIn).length (ch.drop kIn) ⟨m.val, h⟩)
        else if m.val = (ch.drop kIn).length then Polynomial.X
        else Polynomial.C (if v m then 1 else 0) := by
      funext m
      simp only [Function.comp_apply, φ, Fin.val_natAdd]
      by_cases h1 : kIn + m.val < ch.length
      · simp only [h1, show m.val < (ch.drop kIn).length by omega, ↓reduceDIte,
          vecOfList, List.getD_eq_getElem?_getD, List.getElem?_drop]
      · by_cases h2 : kIn + m.val = ch.length
        · simp only [h1, show ¬ m.val < (ch.drop kIn).length by omega, eq_true h2,
            eq_true (show m.val = (ch.drop kIn).length by omega), ↓reduceDIte, ↓reduceIte]
        · have hidx : (⟨ch.length + 1 + (kIn + m.val - (ch.length + 1)), by omega⟩ :
              Fin (kIn + kIn)) = Fin.natAdd kIn m := Fin.ext (Nat.add_sub_of_le (by omega))
          simp only [h1, h2, show ¬ m.val < (ch.drop kIn).length by omega,
            show m.val ≠ (ch.drop kIn).length by omega, ↓reduceDIte, ↓reduceIte, b, hidx,
            Fin.append_right]
    refine ⟨?_, ?_, by simp [L1, hlt]⟩
    · rw [hφL, aeval_C_comp, ← natCast_evalTableMLEMod]
      simp [L0, L1, hlt]
    · simpa only [hφR, R0, R1, hlt, ↓reduceIte, hdropLen] using
        aeval_multilinearExtension_slice W (ch.drop kIn) (by omega) v

private theorem ofNatCoeffList_three {p : ℕ} (a b c : ℕ) :
    Polynomial.ofNatCoeffList p [a, b, c] =
      Polynomial.C (a : ZMod p) + Polynomial.C (b : ZMod p) * Polynomial.X +
        Polynomial.C (c : ZMod p) * Polynomial.X ^ 2 := by
  simp only [Polynomial.ofNatCoeffList, List.map_cons, List.map_nil, Polynomial.ofCoeffList_cons,
    Polynomial.ofCoeffList_nil, mul_zero, add_zero]
  ring

private theorem getD_append_ofFn_eq {kIn j : ℕ} (hj : j < kIn + kIn)
    (u v : Fin kIn → Bool) :
    (List.ofFn u ++ List.ofFn v).getD j false = Fin.append u v ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : j < kIn
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_ofFn]
    simpa [hlt] using (Fin.append_left u v ⟨j, hlt⟩).symm
  · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn, List.getElem?_ofFn]
    have h' : (⟨j, hj⟩ : Fin (kIn + kIn)) = Fin.natAdd kIn ⟨j - kIn, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [h', Fin.append_right]
    simp [show j - kIn < kIn by omega]

private theorem linear_mul_linear_of_mul_eq_zero {R : Type*} [CommRing R] {a₀ a₁ b₀ b₁ : R}
    (h0 : a₁ * b₁ = 0) :
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
      (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) =
      Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X := by
  have hX2 : (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) = 0 := by
    rw [show (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) =
      Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2 by rw [map_mul]; ring, h0, map_zero, zero_mul]
  calc _ = Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X +
        (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) := by
          simp only [map_add, map_mul]; ring
    _ = _ := by rw [hX2, add_zero]

private theorem sumcheckTripleCoeffBits_poly {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) [Fact p.Prime]
    (W z ch : List ℕ) (hj : ch.length < (C ι).width i + (C ι).width i)
    (a : Fin ((C ι).width (i + 1)) → Bool) (u v : Fin ((C ι).width i) → Bool)
    (hw : ∀ g, wiring ⟨ι, g, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ =
      (C ι).isWiring g i a u v) :
    let kIn := (C ι).width i
    let kOut := (C ι).width (i + 1)
    let q d : SumcheckRoundQuery I := ⟨ι, i, kIn, kOut, p, W, z, ch, d⟩
    let b : Fin (kIn + kIn - (ch.length + 1)) → Bool :=
      fun m => Fin.append u v ⟨ch.length + 1 + m.val, by have := m.isLt; omega⟩
    let φ : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < ch.length then Polynomial.C (vecOfList p ch.length ch ⟨l.val, h⟩)
      else if h' : l.val = ch.length then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (ch.length + 1), by have := l.isLt; omega⟩ then 1 else 0)
    let Wf := tableFn p kIn W
    let zf := vecOfList p kOut z
    Polynomial.ofNatCoeffList p
        ([0, 1, 2].map fun d =>
          sumcheckTripleCoeffBits wiring (q d) (List.ofFn a) (List.ofFn u) (List.ofFn v)
            (binaryValue (List.ofFn v))) =
      Polynomial.C (MvPolynomial.eval zf (indicatorPoly a)) *
        Polynomial.C (∏ l : Fin ch.length,
          WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (vecOfList p ch.length ch l)) *
        (if Fin.append u v ⟨ch.length, hj⟩ then Polynomial.X else 1 - Polynomial.X) *
        ((if (C ι).isWiring .add i a u v then
            MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) +
              MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf)
          else 0) +
         (if (C ι).isWiring .mul i a u v then
            MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) *
              MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf)
          else 0)) := by
  intro kIn kOut q b φ Wf zf
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  have hbit : (List.ofFn u ++ List.ofFn v).getD ch.length false = Fin.append u v ⟨ch.length, hj⟩ :=
    getD_append_ofFn_eq hj u v
  have hadd := hw .add
  have hmul := hw .mul
  simp only [List.map_cons, List.map_nil, ofNatCoeffList_three]
  by_cases hact : ((C ι).isWiring .add i a u v || (C ι).isWiring .mul i a u v) = false
  · have h1 : (C ι).isWiring .add i a u v = false := by
      cases h : (C ι).isWiring .add i a u v <;> simp_all
    have h2 : (C ι).isWiring .mul i a u v = false := by
      cases h : (C ι).isWiring .mul i a u v <;> simp_all
    simp [sumcheckTripleCoeffBits, q, hadd, hmul, h1, h2]
  · have hact' : ((C ι).isWiring .add i a u v || (C ι).isWiring .mul i a u v) = true :=
      Bool.eq_true_of_not_eq_false hact
    obtain ⟨hL, hR, hLR0⟩ := aeval_valuePoly_linear (p := p) W ch hj u v
    rw [hL, hR, linear_mul_linear_of_mul_eq_zero hLR0]
    dsimp only [sumcheckTripleCoeffBits, sumcheckLinearCoeffs, sumcheckCombineCoeff, q]
    rw [hadd, hmul, hact', hm, hbit]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← natCast_evalIndicatorMod a z, ← evalIndicatorMod_take_append hj u v ch]
    cases hA : (C ι).isWiring .add i a u v <;> cases hM : (C ι).isWiring .mul i a u v
    · simp [hA, hM] at hact'
    all_goals
      cases (Fin.append u v ⟨ch.length, hj⟩) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add,
          Nat.cast_mul, Nat.cast_zero, natCast_subModNat, map_mul, map_add, map_sub, map_zero,
          add_zero, zero_add] <;> ring

private theorem wiringPoly_eq_sum_triples {I : Type} (C : I → LayeredCircuit) (ι : I)
    (g : Gate) (i p : ℕ) [Fact p.Prime] (z : Fin ((C ι).width (i + 1)) → ZMod p) :
    let kIn := (C ι).width i
    (C ι).wiringPoly g i z =
      ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
        if (C ι).isWiring g i a u v then
          MvPolynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
            (indicatorAt (Fin.castAdd kIn) u * indicatorAt (Fin.natAdd kIn) v)
        else 0 := by
  intro kIn
  rw [LayeredCircuit.wiringPoly]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single ((C ι).left i a)]
  · rw [Finset.sum_eq_single ((C ι).right i a)]
    · by_cases hg : (C ι).gate i a = g <;> simp [kIn, LayeredCircuit.isWiring, hg]
    · intro v _ hv; simp [LayeredCircuit.isWiring, hv.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [LayeredCircuit.isWiring, hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem roundPoly_summand_eq_sum_triples {I : Type} (C : I → LayeredCircuit) (ι : I)
    (i p : ℕ) [Fact p.Prime] (W : (Fin ((C ι).width i) → Bool) → ZMod p)
    (z : Fin ((C ι).width (i + 1)) → ZMod p) {j : ℕ} (hj : j < (C ι).width i + (C ι).width i)
    (r : Fin j → ZMod p) :
    let kIn := (C ι).width i
    let b (u v : Fin kIn → Bool) : Fin (kIn + kIn - (j + 1)) → Bool :=
      fun m => Fin.append u v ⟨j + 1 + m.val, by have := m.isLt; omega⟩
    let φ (u v : Fin kIn → Bool) : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if b u v ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
    Sumcheck.roundPoly ((C ι).summand i W z) r =
      ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
        Polynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
          Polynomial.C (∏ l : Fin j,
            WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (r l)) *
          (if Fin.append u v ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) *
          ((if (C ι).isWiring .add i a u v then
              MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) +
                MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
            else 0) +
           (if (C ι).isWiring .mul i a u v then
              MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) *
                MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
            else 0)) := by
  classical
  intro kIn b φ
  let φb (b' : Fin (kIn + kIn - (j + 1)) → Bool) : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
    if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
    else if h' : l.val = j then Polynomial.X
    else Polynomial.C (if b' ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
  have hterm (b' : Fin (kIn + kIn - (j + 1)) → Bool) :
      MvPolynomial.aeval (φb b') ((C ι).summand i W z) =
        ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
          Polynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
            MvPolynomial.aeval (φb b')
              (indicatorAt (R := ZMod p) (Fin.castAdd kIn) u *
                indicatorAt (R := ZMod p) (Fin.natAdd kIn) v) *
            ((if (C ι).isWiring .add i a u v then
                MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) +
                  MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
              else 0) +
             (if (C ι).isWiring .mul i a u v then
                MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) *
                  MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
              else 0)) := by
    simp only [LayeredCircuit.summand, wiringPoly_eq_sum_triples, map_add, map_mul, map_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    cases (C ι).isWiring .add i a u v <;> cases (C ι).isWiring .mul i a u v <;>
      simp [kIn, Polynomial.algebraMap_eq]
    ring
  rw [Sumcheck.roundPoly]
  change (∑ b', MvPolynomial.aeval (φb b') ((C ι).summand i W z)) = _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (b u v)]
  · rw [aeval_indicatorAt_mul_phi hj r u v (b u v),
      ite_eq_left_iff.mpr fun h => absurd rfl h]
    simp only [φ, φb, mul_assoc]
  · intro b' _ hb'
    rw [aeval_indicatorAt_mul_phi hj r u v b', ite_eq_right_iff.mpr fun h => absurd h hb']
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `sumcheckRoundCoeffs` computes the exact honest GKR sumcheck round polynomial for layer `i`. -/
theorem ofNatCoeffList_sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) [Fact p.Prime]
    (W z ch : List ℕ) (hj : ch.length < (C ι).width i + (C ι).width i)
    (hw : ∀ g (a : Fin ((C ι).width (i + 1)) → Bool) (u v : Fin ((C ι).width i) → Bool),
      wiring ⟨ι, g, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ = (C ι).isWiring g i a u v) :
    Polynomial.ofNatCoeffList p (sumcheckRoundCoeffs C wiring ι i p W z ch) =
      Sumcheck.roundPoly
        ((C ι).summand i (tableFn p ((C ι).width i) W) (vecOfList p ((C ι).width (i + 1)) z))
        (vecOfList p ch.length ch) := by
  set kIn := (C ι).width i
  set kOut := (C ι).width (i + 1)
  set n := 2 ^ kIn
  set m := 2 ^ kOut
  let q d : SumcheckRoundQuery I := ⟨ι, i, kIn, kOut, p, W, z, ch, d⟩
  let termPoly (aBits uBits vBits : List Bool) : Polynomial (ZMod p) :=
    Polynomial.ofNatCoeffList p ([0, 1, 2].map fun d =>
      sumcheckTripleCoeffBits wiring (q d) aBits uBits vBits (binaryValue vBits))
  have hlhs : Polynomial.ofNatCoeffList p (sumcheckRoundCoeffs C wiring ι i p W z ch) =
      ∑ t ∈ Finset.range (m * n * n),
        termPoly (binaryWord kOut (t / n / n)) (binaryWord kIn (t / n % n))
          (binaryWord kIn (t % n)) := by
    simp only [sumcheckRoundCoeffs, List.map_cons, List.map_nil, ofNatCoeffList_three,
      sumcheckRoundCoeff, natCast_rangeModSum, map_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [termPoly, List.map_cons, List.map_nil, ofNatCoeffList_three, sumcheckTripleCoeff,
      q, n, kIn, kOut, binaryValue_binaryWord]
  rw [hlhs, roundPoly_summand_eq_sum_triples C ι i p _ _ hj]
  rw [sum_range_pair (m * n) n (fun au vIdx =>
      termPoly (binaryWord kOut (au / n)) (binaryWord kIn (au % n)) (binaryWord kIn vIdx)),
    sum_range_pair m n (fun aIdx uIdx => ∑ vIdx ∈ Finset.range n,
      termPoly (binaryWord kOut aIdx) (binaryWord kIn uIdx) (binaryWord kIn vIdx)),
    sum_binaryWord kOut (fun aBits => ∑ uIdx ∈ Finset.range n, ∑ vIdx ∈ Finset.range n,
      termPoly aBits (binaryWord kIn uIdx) (binaryWord kIn vIdx))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_binaryWord kIn (fun uBits => ∑ vIdx ∈ Finset.range n,
    termPoly (List.ofFn a) uBits (binaryWord kIn vIdx))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_binaryWord kIn (fun vBits => termPoly (List.ofFn a) (List.ofFn u) vBits)]
  exact Finset.sum_congr rfl fun v _ =>
    sumcheckTripleCoeffBits_poly C wiring ι i p W z ch hj a u v (fun g => hw g a u v)

/-! ### Explicit deterministic core GKR honest prover -/

/-- Internal state tracked by the deterministic core GKR honest prover across the output challenge,
sumcheck rounds, and line-restriction steps. -/
private structure CoreState where
  started : Bool
  remaining : ℕ
  point : List ℕ
  challenges : List ℕ
  awaitingChallenge : Bool

/-- Tuple encoding of `CoreState`. -/
private enc_structure encCoreState : CoreState where
  started : encBool,
  remaining : encNat,
  point : encNatList,
  challenges : encNatList,
  awaitingChallenge : encBool

private def coreInit : CoreState := ⟨false, 0, [], [], false⟩

private def coreStep {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (s : CoreState) (msg : List Bool) : CoreState :=
  if !s.started then
    ⟨true, (C inst.index).depth, (Decoder.list Decoder.nat).decode msg, [], false⟩
  else if s.remaining = 0 then
    s
  else if !s.awaitingChallenge then
    { s with awaitingChallenge := true }
  else
    let r := Decoder.nat.decode msg
    let i := s.remaining - 1
    let kIn := (C inst.index).width i
    if s.challenges.length < 2 * kIn then
      { s with challenges := s.challenges ++ [r], awaitingChallenge := false }
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      ⟨true, i, lineMod inst.modulus kIn y w r, [], false⟩

private def coreReply {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (inst : Instance I) (s : CoreState) : List Bool :=
  if !s.started || s.remaining = 0 || s.awaitingChallenge then
    []
  else
    let i := s.remaining - 1
    let kIn := (C inst.index).width i
    let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
    if s.challenges.length < 2 * kIn then
      encodeResidues inst.modulus
        (sumcheckRoundCoeffs C wiring inst.index i inst.modulus W s.point s.challenges)
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      encodeResidues inst.modulus (linePolyCoeffs inst.modulus kIn W y w)

private def coreStateOfHistory {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (h : Interaction.History) : CoreState :=
  h.foldl (fun s pair => coreStep C inst s pair.1) coreInit

/-- History-function reply for `Prover.ofHistoryFun`: reconstructs the core GKR round state from
`h` and computes the honest sumcheck or line-restriction polynomial reply. -/
def coreHistoryReply {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (inst : Instance I) (h : Interaction.History) (_msg : List Bool) : List Bool :=
  coreReply C wiring inst (coreStateOfHistory C inst h)

/-- `Prover.ofHistoryFun` presentation of the deterministic core GKR honest prover. -/
@[expose] noncomputable def coreHistoryProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) : Complexity.Prover Unit :=
  Prover.ofHistoryFun (coreHistoryReply C wiring inst)

@[simp] theorem coreHistoryProver_eq {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) :
    coreHistoryProver C wiring inst = Prover.ofHistoryFun (coreHistoryReply C wiring inst) := rfl

@[simp] theorem coreHistoryReply_nil {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) (msg : List Bool) :
    coreHistoryReply C wiring inst [] msg = [] := by
  unfold coreHistoryReply coreStateOfHistory coreReply coreInit
  rfl

private theorem coreStateOfHistory_remaining_le {I : Type} (C : I → LayeredCircuit)
    (inst : Instance I) (h : Interaction.History) :
    (coreStateOfHistory C inst h).remaining ≤ (C inst.index).depth := by
  have hstep (s : CoreState) (msg : List Bool) (hs : s.remaining ≤ (C inst.index).depth) :
      (coreStep C inst s msg).remaining ≤ (C inst.index).depth := by
    dsimp only [coreStep]
    split_ifs <;> (try dsimp only) <;> omega
  have hfold : ∀ (l : Interaction.History) (s : CoreState),
      s.remaining ≤ (C inst.index).depth →
      (l.foldl (fun st p => coreStep C inst st p.1) s).remaining ≤ (C inst.index).depth := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons p l ih => intro s hs; exact ih _ (hstep s p.1 hs)
  exact hfold h coreInit (Nat.zero_le _)

/-- Every reply produced by `coreHistoryReply` has bit length at most
`(W + 3) * elemWidth inst.modulus` whenever every layer `i < (C inst.index).depth` has width at
most `W`. -/
theorem length_coreHistoryReply_le_of_width_le {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) (h : Interaction.History)
    (msg : List Bool) {W : ℕ} (hW : ∀ i < (C inst.index).depth, (C inst.index).width i ≤ W) :
    (coreHistoryReply C wiring inst h msg).length ≤ (W + 3) * elemWidth inst.modulus := by
  have hrem := coreStateOfHistory_remaining_le C inst h
  dsimp only [coreHistoryReply, coreReply]
  set s := coreStateOfHistory C inst h
  split_ifs with hskip hsc
  · simp
  · rw [length_encodeResidues (fun _ hc =>
        mem_sumcheckRoundCoeffs_lt C wiring inst.index _ inst.modulus _ _ _ hc),
      length_sumcheckRoundCoeffs]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hi : s.remaining - 1 < (C inst.index).depth := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
      omega
    have hw : (C inst.index).width (s.remaining - 1) ≤ W := hW (s.remaining - 1) hi
    rw [length_encodeResidues (fun _ hc => mem_linePolyCoeffs_lt inst.modulus _ _ _ _ hc),
      length_linePolyCoeffs]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Every reply produced by `coreHistoryReply` has bit length at most
`((C inst.index).sizeBound + 3) * elemWidth inst.modulus`. -/
theorem length_coreHistoryReply_le {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) (h : Interaction.History)
    (msg : List Bool) :
    (coreHistoryReply C wiring inst h msg).length ≤
      ((C inst.index).sizeBound + 3) * elemWidth inst.modulus :=
  length_coreHistoryReply_le_of_width_le C wiring inst h msg fun _ hi =>
    (C inst.index).width_le_sizeBound hi.le

/-- On every execution of `verifierWithLineCheck` (with a deterministic line checker) against
`coreHistoryProver`, the transcript has at most `1 + depth * (4 * sizeBound + 2)` rounds, every
verifier message has length at most `sizeBound * (2 * (encNat p).length + 1)`, and every prover
reply has length at most `(sizeBound + 3) * elemWidth p`. -/
theorem support_run_verifierWithLineCheck_coreHistoryProver_bounds {I : Type}
    (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool) (check : LineEquation I → Bool)
    (inst : Instance I) {out : Bool × Interaction.History}
    (hout : out ∈ ((coreHistoryProver C wiring inst).run
      (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support) :
    out.2.length ≤ 1 + (C inst.index).depth * (4 * (C inst.index).sizeBound + 2) ∧
    (∀ e ∈ out.2,
      e.1.length ≤ (C inst.index).sizeBound * (2 * (encNat inst.modulus).length + 1) ∧
      e.2.length ≤ ((C inst.index).sizeBound + 3) * elemWidth inst.modulus) := by
  obtain ⟨hlen, hmsg, hrep⟩ :=
    support_runWith_verifierWithLineCheck_historyReply C check inst
      (coreHistoryReply C wiring inst) hout
  have hsum : ∑ i ∈ Finset.range (C inst.index).depth, (4 * (C inst.index).width i + 2) ≤
      (C inst.index).depth * (4 * (C inst.index).sizeBound + 2) := by
    calc _ ≤ ∑ _i ∈ Finset.range (C inst.index).depth, (4 * (C inst.index).sizeBound + 2) :=
          Finset.sum_le_sum fun i hi => by
            have := (C inst.index).width_le_sizeBound (Finset.mem_range.mp hi).le
            omega
      _ = _ := by simp
  have hmax : max 1 ((C inst.index).width (C inst.index).depth) ≤ (C inst.index).sizeBound :=
    max_le (C inst.index).one_le_sizeBound ((C inst.index).width_le_sizeBound le_rfl)
  refine ⟨hlen.trans (Nat.add_le_add_left hsum 1), fun e he => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨(hmsg _ (List.getElem_mem hk)).trans (Nat.mul_le_mul_right _ hmax), ?_⟩
  rw [hrep k hk]
  exact length_coreHistoryReply_le C wiring inst _ _

/-! ### Perfect completeness of `coreHistoryProver` -/

private theorem run_ofHistoryFun_filtered_eq_stateful {S α : Type} (init : S)
    (step : S → List Bool → S) (reply : S → List Bool)
    (isCore : List Bool → Bool) (delReply : List Bool → List Bool)
    (comp : FunctionOracleComp Unit α) (h : Interaction.History) :
    let P_hist := Prover.ofHistoryFun fun hist msg =>
      if isCore msg then
        reply ((hist.filter fun e => isCore e.1).foldl (fun s p => step s p.1) init)
      else delReply msg
    let P_st : Complexity.Prover Unit :=
      { State := S, init := init, respond := fun q s =>
          if isCore q.2 then PMF.pure (reply s, step s q.2) else PMF.pure (delReply q.2, s) }
    (P_hist.run comp h).map Prod.fst =
      (P_st.run comp ((h.filter fun e => isCore e.1).foldl (fun s p => step s p.1) init)).map
        Prod.fst := by
  intro P_hist P_st
  let repr (hist : Interaction.History) : S :=
    (hist.filter fun e => isCore e.1).foldl (fun s p => step s p.1) init
  have heq := ProbOracleComp.runWith_map_state P_hist.respond P_st.respond repr
    (fun q hist => by
      cases hm : isCore q.2 <;>
        simp [P_hist, P_st, Complexity.Prover.ofHistoryFun, repr, hm]) comp h
  simpa only [Prover.run_eq_runWith, PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map Prod.fst) heq

private theorem acceptProb_verifierWithLineCheck_coreProver_withCheck {I : Type}
    (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (isCore : List Bool → Bool) (delReply : List Bool → List Bool)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c)
    (hcore : ∀ w, ((∃ n, w = encNat n) ∨ (∃ ns, w = encNatList ns) ∨ w = []) →
      isCore w = true)
    (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.modulus = inst.modulus →
      q.Correct C →
      ∀ (State : Type) (r : Unit × List Bool → StateT State PMF (List Bool)),
        (∀ w s, isCore w = false → r ((), w) s = PMF.pure (delReply w, s)) →
        ∀ s, ProbOracleComp.runWith r (check q) s = PMF.pure (true, s)) :
    let P : Complexity.Prover Unit :=
      { State := CoreState, init := coreInit, respond := fun q s =>
          if isCore q.2 then PMF.pure (coreReply C wiring inst s, coreStep C inst s q.2)
          else PMF.pure (delReply q.2, s) }
    acceptProb (verifierWithLineCheck C check inst) P = 1 := by
  intro P
  have : Fact inst.modulus.Prime := ⟨hp⟩
  have hm : max inst.modulus 1 = inst.modulus := max_eq_left hp.pos
  refine acceptProb_verifierWithLineCheck_of_honestProver_withCheck C check inst hmin hcorr
    P (fun q hidx hmod hq s => hcheck q hidx hmod hq CoreState P.respond
      (fun w s' hw0 => by simp [P, hw0]) s)
    (fun rem pt ch wait => ⟨true, rem, pt, ch, wait⟩) ?_ ?_
  · intro r _ _
    have hc : isCore (encNatList r) = true := hcore _ (Or.inr (Or.inl ⟨r, rfl⟩))
    exact ⟨[], by simp [P, hc, coreInit, coreReply, coreStep,
      (Decoder.list Decoder.nat).decode_enc]⟩
  intro i hi z _
  have hreq : isCore [] = true := hcore _ (Or.inr (Or.inr rfl))
  let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
  exact
    { sumcheckRequest := by
        intro ch hch
        refine ⟨sumcheckRoundCoeffs C wiring inst.index i inst.modulus W z ch,
          by simp [length_sumcheckRoundCoeffs],
          fun c hc => hm ▸ mem_sumcheckRoundCoeffs_lt C wiring inst.index i inst.modulus W z ch hc,
          ?_, ?_⟩
        · rw [ofNatCoeffList_sumcheckRoundCoeffs C wiring inst.index i inst.modulus W z ch
            (by omega) (fun g => hw g i hi),
            tableFn_evalLayerTable C wiring inst.index inst.modulus inst.input hw i (by omega)]
        · simp [P, hreq, coreReply, coreStep, hch, W]
      sumcheckChallenge := by
        intro ch hch r _
        have hc : isCore (encNat r) = true := hcore _ (Or.inl ⟨r, rfl⟩)
        refine ⟨[], ?_⟩
        simp only [P, hc, ↓reduceIte, coreReply, coreStep, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, Bool.or_true,
          Nat.add_sub_cancel, hch, Decoder.nat.decode_enc]
      lineRequest := by
        intro ch hch
        set kIn := (C inst.index).width i
        let y := ch.take kIn
        let w := (ch.drop kIn).take kIn
        refine ⟨linePolyCoeffs inst.modulus kIn W y w,
          by simp [length_linePolyCoeffs, kIn],
          fun c hc => hm ▸ mem_linePolyCoeffs_lt inst.modulus kIn W y w hc,
          ?_, ?_⟩
        · rw [ofNatCoeffList_linePolyCoeffs,
            tableFn_evalLayerTable C wiring inst.index inst.modulus inst.input hw i (by omega)]
        · simp [P, hreq, coreReply, coreStep, hch, W, kIn, y, w]
      lineChallenge := by
        intro ch hch t _
        have hc : isCore (encNat t) = true := hcore _ (Or.inl ⟨t, rfl⟩)
        refine ⟨[], ?_⟩
        simp only [P, hc, ↓reduceIte, coreReply, coreStep, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, Bool.or_true,
          Nat.add_sub_cancel, hch, lt_self_iff_false, Decoder.nat.decode_enc] }

/-- **Perfect completeness of a multiplexed `coreHistoryReply` prover.** Assume a correct output,
a prime modulus meeting `minModulus` and correct wiring on valid layer queries. The prover
answers core messages with `coreHistoryReply` on the filtered core history and other messages
with `delReply`. It is accepted with certainty if `isCore` recognizes the empty word and all
encoded naturals and lists of naturals, and `check` accepts every correct same-index,
same-modulus line equation with certainty and preserves state whenever non-core messages
are answered by `delReply` without changing state. -/
theorem acceptProb_verifierWithLineCheck_coreHistoryProver_withCheck {I : Type}
    (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (isCore : List Bool → Bool) (delReply : List Bool → List Bool)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c)
    (hcore : ∀ w, ((∃ n, w = encNat n) ∨ (∃ ns, w = encNatList ns) ∨ w = []) →
      isCore w = true)
    (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.modulus = inst.modulus →
      q.Correct C →
      ∀ (State : Type) (r : Unit × List Bool → StateT State PMF (List Bool)),
        (∀ w s, isCore w = false → r ((), w) s = PMF.pure (delReply w, s)) →
        ∀ s, ProbOracleComp.runWith r (check q) s = PMF.pure (true, s)) :
    acceptProb (verifierWithLineCheck C check inst)
      (Prover.ofHistoryFun fun h msg =>
        if isCore msg then
          coreHistoryReply C wiring inst (h.filter fun e => isCore e.1) msg
        else delReply msg) = 1 := by
  have heq := congrArg (fun μ : PMF Bool => μ true)
    (run_ofHistoryFun_filtered_eq_stateful coreInit (coreStep C inst)
      (coreReply C wiring inst) isCore delReply (verifierWithLineCheck C check inst) [])
  exact heq.trans (acceptProb_verifierWithLineCheck_coreProver_withCheck C wiring check isCore
    delReply inst hp hmin hcorr hw hcore hcheck)

/-- **Perfect completeness of `coreHistoryProver`**: against `verifierWithLineCheck` with any
line-equation checker accepting all correct equations, `coreHistoryProver C wiring inst` is
accepted with probability `1` whenever `inst.modulus` is prime, meets `minModulus`, and `inst`
carries the true circuit output, provided `wiring` is correct on valid layer queries. -/
theorem acceptProb_verifierWithLineCheck_coreHistoryProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.Correct C → check q = true)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c) :
    acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
      (coreHistoryProver C wiring inst) = 1 := by
  simpa only [coreHistoryProver, ↓reduceIte, List.filter_true] using
    acceptProb_verifierWithLineCheck_coreHistoryProver_withCheck C wiring
      (fun q => pure (check q)) (fun _ => true) (fun _ => []) inst hp hmin hcorr hw
      (fun _ _ => rfl) fun q _ _ hq _ _ _ s => by simp [ProbOracleComp.runWith_pure, hcheck q hq]

/-! ### Native multi-tape runtime certificates via unary size padding -/

section Runtime

open ComputableInPolyTime

private theorem length_encNat_max_one (p : ℕ) :
    (encNat (max p 1)).length ≤ (encNat p).length + 1 := by
  by_cases hp : p = 0
  · subst hp; decide
  · rw [max_eq_left (by omega)]; omega

private theorem length_encNat_lt_max_one {v p : ℕ} (hv : v < max p 1) :
    (encNat v).length ≤ (encNat p).length + 1 :=
  (length_encNat_mono hv.le).trans (length_encNat_max_one p)

private theorem exists_poly_mono {α : Type} {size f : α → ℕ} (h : PolyBounded size f) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧ ∀ a, f a ≤ P (size a) := by
  obtain ⟨c, d, hle⟩ := h.exists_le
  refine ⟨fun n => c * (n + 1) ^ d, by fun_prop, fun _ _ hab =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d), hle⟩

@[fun_prop]
private theorem computableInPolyTime_max_one {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun x => max (f x) 1) enc encNat :=
  binary_max' hf (const 1)

private theorem computableInPolyTime_foldl_max_nat {α : Type} {enc : α ↪ List Bool}
    {l : α → List ℕ} (hl : ComputableInPolyTime l enc encNatList) :
    ComputableInPolyTime (fun x => (l x).foldl max 1) enc encNat := by
  refine foldl_inv (encA := encNat) hl (by polytime) (binary_max' (by polytime) (by polytime))
    (fun x acc => acc = 1 ∨ acc ∈ l x) (fun _ => Or.inl rfl)
    (fun x acc a ha hinv => by
      rcases max_choice acc a with h | h <;> rw [h]
      · exact hinv
      · exact Or.inr ha)
    (size := fun x => (encNatList (l x)).length + 1)
    (hl.polyBounded_length.add (.const 1)) fun x acc hinv => ?_
  rcases hinv with rfl | hmem
  · simp [encNat_apply]
  · exact (length_le_encList_of_mem encNat hmem).trans (Nat.le_succ _)

/-- Polynomial-time access to a circuit family's depth, widths, and Boolean wiring once a unary
size pad `pad ≥ W ι + (C ι).sizeBound` is supplied alongside the input. -/
private structure PaddedCoreAccess {I : Type} (encI : I ↪ List Bool) (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (W : I → ℕ) where
  depthP : I × ℕ → ℕ
  widthP : (I × ℕ) × ℕ → ℕ
  wiringP : WiringQuery I × ℕ → Bool
  depthP_polyTime : ComputableInPolyTime depthP (encProd encI encUnary) encUnary
  widthP_polyTime : ComputableInPolyTime widthP (encProd (encProd encI encUnary) encNat) encUnary
  wiringP_polyTime :
    ComputableInPolyTime wiringP (encProd (encWiringQuery I encI encNat) encUnary) encBool
  depthP_le : ∀ ι pad, depthP (ι, pad) ≤ pad
  widthP_le : ∀ ι pad i, widthP ((ι, pad), i) ≤ pad
  depthP_eq : ∀ ι pad, W ι + (C ι).sizeBound ≤ pad → depthP (ι, pad) = (C ι).depth
  widthP_eq : ∀ ι pad i, W ι + (C ι).sizeBound ≤ pad → i ≤ (C ι).depth →
    widthP ((ι, pad), i) = (C ι).width i
  wiringP_eq : ∀ q pad, W q.index + (C q.index).sizeBound ≤ pad → q.layer < (C q.index).depth →
    wiringP (q, pad) = wiring q

private def PaddedCoreAccess.powWidthP {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (u : (I × ℕ) × ℕ) : ℕ :=
  min u.1.2 (2 ^ acc.widthP u)

private theorem PaddedCoreAccess.powWidthP_polyTime {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime acc.powWidthP (encProd (encProd encI encUnary) encNat) encUnary := by
  have hw := acc.widthP_polyTime
  unfold PaddedCoreAccess.powWidthP
  polytime

private theorem PaddedCoreAccess.powWidthP_eq_two_pow {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) {ι : I} {pad i : ℕ}
    (hpad : W ι + (C ι).sizeBound ≤ pad) (hi : i ≤ (C ι).depth) :
    acc.powWidthP ((ι, pad), i) = 2 ^ (C ι).width i := by
  dsimp only [PaddedCoreAccess.powWidthP]
  rw [acc.widthP_eq ι pad i hpad hi]
  exact Nat.min_eq_right (((C ι).two_pow_width_le_sizeBound hi).trans (by omega))

private def paddedEvalGateMod {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (q : GateEvalQuery I) (pad : ℕ) : ℕ :=
  let n := min pad (2 ^ q.kIn)
  rangeModSum (gatePairTerm (fun wq => acc.wiringP (wq, pad)) q) (max q.modulus 1) (n * n)

private theorem paddedEvalGateMod_eq {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (q : GateEvalQuery I) (pad : ℕ)
    (hpad : W q.index + (C q.index).sizeBound ≤ pad) (hqk : q.kIn = (C q.index).width q.layer)
    (hql : q.layer < (C q.index).depth) :
    paddedEvalGateMod acc q pad = evalGateMod wiring q := by
  have hpow : 2 ^ q.kIn ≤ pad := by
    rw [hqk]; exact ((C q.index).two_pow_width_le_sizeBound hql.le).trans (by omega)
  have hmin : min pad (2 ^ q.kIn) = 2 ^ q.kIn := Nat.min_eq_right hpow
  simp only [paddedEvalGateMod, evalGateMod, hmin]
  refine rangeModSum_congr fun t _ => ?_
  dsimp only [gatePairTerm]
  have hA := acc.wiringP_eq ⟨q.index, .add, q.layer, q.outGate, binaryWord q.kIn (t / 2 ^ q.kIn),
    binaryWord q.kIn (t % 2 ^ q.kIn)⟩ pad hpad hql
  have hM := acc.wiringP_eq ⟨q.index, .mul, q.layer, q.outGate, binaryWord q.kIn (t / 2 ^ q.kIn),
    binaryWord q.kIn (t % 2 ^ q.kIn)⟩ pad hpad hql
  simp only [hA, hM]

private theorem computableInPolyTime_paddedEvalGateMod {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime (fun u : GateEvalQuery I × ℕ => paddedEvalGateMod acc u.1 u.2)
      (encProd (encGateEvalQuery I encI) encUnary) encNat := by
  let encU := encProd (encGateEvalQuery I encI) encUnary
  let encP := encProd encU encNat
  have hwp := acc.wiringP_polyTime
  have hterm : ComputableInPolyTime
      (fun p : (GateEvalQuery I × ℕ) × ℕ =>
        gatePairTerm (fun wq => acc.wiringP (wq, p.1.2)) p.1.1 p.2) encP encNat := by
    have hk : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.kIn) encP encUnary :=
      by polytime
    have hprev : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.prevTable)
        encP encNatList := by polytime
    have hdiv : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.2 / 2 ^ p.1.1.kIn)
        encP encNat := by polytime
    have hmod : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.2 % 2 ^ p.1.1.kIn)
        encP encNat := by polytime
    have hbw1 := binaryWord_polyTime hk hdiv
    have hbw2 := binaryWord_polyTime hk hmod
    have hgb := listGetD_binary (encA := encNat) 0 hprev hdiv
    have hgc := listGetD_binary (encA := encNat) 0 hprev hmod
    have hidx : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.index)
        encP encI := by polytime
    have hlay : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.layer)
        encP encNat := by polytime
    have hout : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.outGate)
        encP encBits := by polytime
    have hpad : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.2)
        encP encUnary := by polytime
    have hwA := hwp.comp ((encWiringQuery_mk_polyTime I encI encNat hidx (const Gate.add)
      hlay hout hbw1 hbw2).prod hpad)
    have hwM := hwp.comp ((encWiringQuery_mk_polyTime I encI encNat hidx (const Gate.mul)
      hlay hout hbw1 hbw2).prod hpad)
    unfold gatePairTerm
    polytime
  unfold paddedEvalGateMod
  exact rangeModSum_pt_of_range hterm (by polytime) (range_binary' (by polytime))

private def paddedStepLayerTable {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (ι : I) (p pad : ℕ) (tbl : List ℕ) (r : ℕ) :
    List ℕ :=
  let kIn := acc.widthP ((ι, pad), r)
  let kOut := acc.widthP ((ι, pad), r + 1)
  let nOut := acc.powWidthP ((ι, pad), r + 1)
  (List.range nOut).map fun aIdx =>
    paddedEvalGateMod acc ⟨ι, r, kIn, p, tbl, binaryWord kOut aIdx⟩ pad

private def paddedEvalLayerTable {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (ι : I) (p : ℕ) (input : List ℕ) (m pad : ℕ) :
    List ℕ :=
  let n0 := acc.powWidthP ((ι, pad), 0)
  let init := (List.range n0).map fun idx => input.getD idx 0 % max p 1
  (List.range (min pad m)).foldl (paddedStepLayerTable acc ι p pad) init

private theorem paddedEvalLayerTable_eq {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (ι : I) (p : ℕ) (input : List ℕ) (m pad : ℕ)
    (hpad : W ι + (C ι).sizeBound ≤ pad) (hm : m ≤ (C ι).depth) :
    paddedEvalLayerTable acc ι p input m pad = evalLayerTable C wiring ι p input m := by
  have hmin : min pad m = m :=
    Nat.min_eq_right (hm.trans ((C ι).depth_le_sizeBound.trans (by omega)))
  have hinit : (List.range (acc.powWidthP ((ι, pad), 0))).map
      (fun idx => input.getD idx 0 % max p 1) = initLayerTable p ((C ι).width 0) input := by
    rw [acc.powWidthP_eq_two_pow hpad (Nat.zero_le _), initLayerTable]
  simp only [paddedEvalLayerTable, evalLayerTable, hmin, hinit]
  refine foldl_congr_mem fun tbl r hr => ?_
  have hrlt : r < (C ι).depth := (List.mem_range.mp hr).trans_le hm
  simp only [paddedStepLayerTable, stepLayerTable, acc.widthP_eq ι pad r hpad hrlt.le,
    acc.widthP_eq ι pad (r + 1) hpad hrlt, acc.powWidthP_eq_two_pow hpad hrlt]
  refine List.map_congr_left fun aIdx _ => ?_
  exact paddedEvalGateMod_eq acc _ pad hpad rfl hrlt

private theorem computableInPolyTime_paddedStepLayerTable {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun q : (((I × ℕ) × ℕ) × List ℕ) × ℕ =>
        paddedStepLayerTable acc q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd (encProd encI encNat) encUnary) encNatList) encNat)
      encNatList := by
  let Z := ((((I × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ
  let encP := encProd (encProd encI encNat) encUnary
  let encS := encProd (encProd encP encNatList) encNat
  let encZ := encProd encS encNat
  have hwP := acc.widthP_polyTime
  have hpowP := acc.powWidthP_polyTime
  have hgate := computableInPolyTime_paddedEvalGateMod acc
  have hrg : ComputableInPolyTime
      (fun q : (((I × ℕ) × ℕ) × List ℕ) × ℕ =>
        List.range (acc.powWidthP ((q.1.1.1.1, q.1.1.2), q.2 + 1))) encS encNatList :=
    range_binary' (by polytime)
  have hidx : ComputableInPolyTime (fun z : Z => z.1.1.1.1.1) encZ encI := by polytime
  have hlay : ComputableInPolyTime (fun z : Z => z.1.2) encZ encNat := by polytime
  have hkIn : ComputableInPolyTime (fun z : Z => acc.widthP ((z.1.1.1.1.1, z.1.1.1.2), z.1.2))
      encZ encUnary := by polytime
  have hkOut : ComputableInPolyTime
      (fun z : Z => acc.widthP ((z.1.1.1.1.1, z.1.1.1.2), z.1.2 + 1)) encZ encUnary := by polytime
  have hmod : ComputableInPolyTime (fun z : Z => z.1.1.1.1.2) encZ encNat := by polytime
  have htbl : ComputableInPolyTime (fun z : Z => z.1.1.2) encZ encNatList := by polytime
  have hpad : ComputableInPolyTime (fun z : Z => z.1.1.1.2) encZ encUnary := by polytime
  have hgq := encGateEvalQuery_mk_polyTime I encI hidx hlay hkIn hmod htbl
    (binaryWord_polyTime hkOut (snd encS encNat))
  unfold paddedStepLayerTable
  exact mapWithInput hrg (hgate.comp (hgq.prod hpad))

private theorem computableInPolyTime_paddedEvalLayerTable {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ =>
        paddedEvalLayerTable acc u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2 u.2)
      (encProd (encProd (encProd (encProd encI encNat) encNatList) encNat) encUnary)
      encNatList := by
  let encIn := encProd (encProd (encProd (encProd encI encNat) encNatList) encNat) encUnary
  let encP := encProd (encProd encI encNat) encUnary
  have hpowP := acc.powWidthP_polyTime
  have hinit : ComputableInPolyTime
      (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ =>
        (List.range (acc.powWidthP ((u.1.1.1.1, u.2), 0))).map fun idx =>
          u.1.1.2.getD idx 0 % max u.1.1.1.2 1) encIn encNatList := by
    have hrg : ComputableInPolyTime
        (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ => List.range (acc.powWidthP ((u.1.1.1.1, u.2), 0)))
        encIn encNatList := range_binary' (by polytime)
    have hget := listGetD_binary (encA := encNat) 0
      (by polytime : ComputableInPolyTime
        (fun q : ((((I × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
        (encProd encIn encNat) encNatList)
      (snd encIn encNat)
    exact mapWithInput hrg (by polytime)
  have hlist := range_binary'
    (by polytime : ComputableInPolyTime (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ => min u.2 u.1.2)
      encIn encUnary)
  have hpar : ComputableInPolyTime
      (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ => ((u.1.1.1.1, u.1.1.1.2), u.2)) encIn encP := by
    polytime
  have hres := foldlWith_inv (encP := encP)
    (par := fun u => ((u.1.1.1.1, u.1.1.1.2), u.2))
    (step := fun par tbl r => paddedStepLayerTable acc par.1.1 par.1.2 par.2 tbl r)
    hpar hlist hinit (computableInPolyTime_paddedStepLayerTable acc)
    (fun u tbl => tbl.length ≤ u.2 ∧ ∀ v ∈ tbl, v < max u.1.1.1.2 1)
    (fun u => ⟨by simp [PaddedCoreAccess.powWidthP], fun v hv => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact Nat.mod_lt _ (by omega)⟩)
    (fun u _ _ _ _ => ⟨by simp [paddedStepLayerTable, PaddedCoreAccess.powWidthP], fun v hv => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact rangeModSum_lt _ (by omega) _⟩)
    (size := fun u => u.2 * (2 * ((encNat u.1.1.1.2).length + 1) + 1))
    (by
      have h1 (u : (((I × ℕ) × List ℕ) × ℕ) × ℕ) : u.2 ≤ (encIn u).length := by enc_len [encIn]
      have h2 (u : (((I × ℕ) × List ℕ) × ℕ) × ℕ) :
          (encNat u.1.1.1.2).length ≤ (encIn u).length := by enc_len [encIn]
      growth_poly [h1, h2])
    fun u tbl ⟨hlen, hlt⟩ =>
      length_encList_le_mul encNat hlen fun v hv => length_encNat_lt_max_one (hlt v hv)
  exact hres

private def paddedSumcheckRoundCoeff {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (q : SumcheckRoundQuery I) (pad : ℕ) : ℕ :=
  let nIn := min pad (2 ^ q.kIn)
  let nOut := min pad (2 ^ q.kOut)
  rangeModSum (sumcheckTripleCoeff (fun wq => acc.wiringP (wq, pad)) q)
    (max q.modulus 1) (nOut * nIn * nIn)

private theorem paddedSumcheckRoundCoeff_eq {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (ι : I) (i p : ℕ) (tbl z ch : List ℕ) (d pad : ℕ)
    (hpad : W ι + (C ι).sizeBound ≤ pad) (hi : i < (C ι).depth) :
    paddedSumcheckRoundCoeff acc
        ⟨ι, i, (C ι).width i, (C ι).width (i + 1), p, tbl, z, ch, d⟩ pad =
      sumcheckRoundCoeff C wiring ι i p tbl z ch d := by
  have h1 : min pad (2 ^ (C ι).width i) = 2 ^ (C ι).width i :=
    Nat.min_eq_right (((C ι).two_pow_width_le_sizeBound hi.le).trans (by omega))
  have h2 : min pad (2 ^ (C ι).width (i + 1)) = 2 ^ (C ι).width (i + 1) :=
    Nat.min_eq_right (((C ι).two_pow_width_le_sizeBound hi).trans (by omega))
  simp only [paddedSumcheckRoundCoeff, sumcheckRoundCoeff, h1, h2]
  refine rangeModSum_congr fun t _ => ?_
  dsimp only [sumcheckTripleCoeff, sumcheckTripleCoeffBits]
  have hA := acc.wiringP_eq ⟨ι, .add, i,
    binaryWord ((C ι).width (i + 1)) (t / 2 ^ (C ι).width i / 2 ^ (C ι).width i),
    binaryWord ((C ι).width i) (t / 2 ^ (C ι).width i % 2 ^ (C ι).width i),
    binaryWord ((C ι).width i) (t % 2 ^ (C ι).width i)⟩ pad hpad hi
  have hM := acc.wiringP_eq ⟨ι, .mul, i,
    binaryWord ((C ι).width (i + 1)) (t / 2 ^ (C ι).width i / 2 ^ (C ι).width i),
    binaryWord ((C ι).width i) (t / 2 ^ (C ι).width i % 2 ^ (C ι).width i),
    binaryWord ((C ι).width i) (t % 2 ^ (C ι).width i)⟩ pad hpad hi
  simp only [hA, hM]

private structure SumcheckLinArgs where
  modulus : ℕ
  kIn : ℕ
  table : List ℕ
  challenges : List ℕ
  uBits : List Bool
  vBits : List Bool
  vIdx : ℕ

private enc_structure encSumcheckLinArgs : SumcheckLinArgs where
  modulus : encNat,
  kIn : encUnary,
  table : encNatList,
  challenges : encNatList,
  uBits : encBits,
  vBits : encBits,
  vIdx : encNat

private theorem computableInPolyTime_sumcheckLinearCoeffs :
    ComputableInPolyTime
      (fun a : SumcheckLinArgs =>
        sumcheckLinearCoeffs a.modulus a.kIn a.table a.challenges a.uBits a.vBits a.vIdx)
      encSumcheckLinArgs (encProd (encProd encNat encNat) (encProd encNat encNat)) := by
  have htbl : ComputableInPolyTime SumcheckLinArgs.table encSumcheckLinArgs encNatList := by
    polytime
  have hvIdx : ComputableInPolyTime SumcheckLinArgs.vIdx encSumcheckLinArgs encNat := by polytime
  have hgv := listGetD_binary (encA := encNat) 0 htbl hvIdx
  have hu : ComputableInPolyTime SumcheckLinArgs.uBits encSumcheckLinArgs encBits := by polytime
  have hv : ComputableInPolyTime SumcheckLinArgs.vBits encSumcheckLinArgs encBits := by polytime
  have hch : ComputableInPolyTime SumcheckLinArgs.challenges encSumcheckLinArgs encNatList := by
    polytime
  have hk : ComputableInPolyTime SumcheckLinArgs.kIn encSumcheckLinArgs encUnary := by polytime
  have hp : ComputableInPolyTime SumcheckLinArgs.modulus encSumcheckLinArgs encNat := by polytime
  have hbToNat2 : ComputableInPolyTime (fun p : SumcheckLinArgs × Bool => p.2.toNat)
      (encProd encSumcheckLinArgs encBool) encNat := by polytime
  have huDrop : ComputableInPolyTime
      (fun a : SumcheckLinArgs => (a.uBits.drop (a.challenges.length + 1)).map Bool.toNat)
      encSumcheckLinArgs encNatList :=
    mapWithInput (bitsToList.comp (bitsDropWithInput hu (by polytime))) hbToNat2
  have hvDrop : ComputableInPolyTime
      (fun a : SumcheckLinArgs => (a.vBits.drop (a.challenges.length - a.kIn + 1)).map Bool.toNat)
      encSumcheckLinArgs encNatList :=
    mapWithInput (bitsToList.comp (bitsDropWithInput hv (by polytime))) hbToNat2
  have hchT := listTakeWithInput hch hk
  have hchD := listDropWithInput hch hk
  have hmkMle : ∀ {pt : SumcheckLinArgs → List ℕ},
      ComputableInPolyTime pt encSumcheckLinArgs encNatList →
      ComputableInPolyTime
        (fun a : SumcheckLinArgs => evalTableMLEMod a.modulus a.kIn a.table (pt a))
        encSumcheckLinArgs encNat := fun hpt =>
    evalTableMLEMod_pt hp hk htbl hpt
  have hL0a := hmkMle (pt := fun a =>
    a.challenges ++ 0 :: (a.uBits.drop (a.challenges.length + 1)).map Bool.toNat) (by polytime)
  have hL0b := hmkMle hchT
  have hL1a := hmkMle (pt := fun a =>
    a.challenges ++ 1 :: (a.uBits.drop (a.challenges.length + 1)).map Bool.toNat) (by polytime)
  have hR0b := hmkMle (pt := fun a =>
    a.challenges.drop a.kIn ++ 0 :: (a.vBits.drop (a.challenges.length - a.kIn + 1)).map Bool.toNat)
    (by polytime)
  have hR1b := hmkMle (pt := fun a =>
    a.challenges.drop a.kIn ++ 1 :: (a.vBits.drop (a.challenges.length - a.kIn + 1)).map Bool.toNat)
    (by polytime)
  have hL0 : ComputableInPolyTime
      (fun a : SumcheckLinArgs =>
        if a.challenges.length < a.kIn then
          evalTableMLEMod a.modulus a.kIn a.table
            (a.challenges ++ 0 :: (a.uBits.drop (a.challenges.length + 1)).map Bool.toNat)
        else evalTableMLEMod a.modulus a.kIn a.table (a.challenges.take a.kIn))
      encSumcheckLinArgs encNat := by polytime
  have hR0 : ComputableInPolyTime
      (fun a : SumcheckLinArgs =>
        if a.challenges.length < a.kIn then a.table.getD a.vIdx 0 % max a.modulus 1
        else evalTableMLEMod a.modulus a.kIn a.table
          (a.challenges.drop a.kIn ++
            0 :: (a.vBits.drop (a.challenges.length - a.kIn + 1)).map Bool.toNat))
      encSumcheckLinArgs encNat := by polytime
  have hsubL := computableInPolyTime_subModNat (by polytime) hL1a hL0
  have hsubR := computableInPolyTime_subModNat (by polytime) hR1b hR0
  unfold sumcheckLinearCoeffs
  polytime

private structure SumcheckCombArgs where
  modulus : ℕ
  isAdd : Bool
  isMul : Bool
  uvBit : Bool
  coeffIdx : ℕ
  weight : ℕ
  L0 : ℕ
  L1 : ℕ
  R0 : ℕ
  R1 : ℕ

private enc_structure encSumcheckCombArgs : SumcheckCombArgs where
  modulus : encNat,
  isAdd : encBool,
  isMul : encBool,
  uvBit : encBool,
  coeffIdx : encUnary,
  weight : encNat,
  L0 : encNat,
  L1 : encNat,
  R0 : encNat,
  R1 : encNat

private def sumcheckCombA0 (a : SumcheckCombArgs) : ℕ :=
  ((if a.isAdd then (a.L0 + a.R0) % max a.modulus 1 else 0) +
    (if a.isMul then (a.L0 * a.R0) % max a.modulus 1 else 0)) % max a.modulus 1

private def sumcheckCombA1 (a : SumcheckCombArgs) : ℕ :=
  ((if a.isAdd then (a.L1 + a.R1) % max a.modulus 1 else 0) +
    (if a.isMul then (a.L0 * a.R1 + a.L1 * a.R0) % max a.modulus 1 else 0)) % max a.modulus 1

private theorem computableInPolyTime_sumcheckCombineCoeff :
    ComputableInPolyTime
      (fun a : SumcheckCombArgs =>
        sumcheckCombineCoeff a.modulus a.isAdd a.isMul a.uvBit a.coeffIdx a.weight
          a.L0 a.L1 a.R0 a.R1)
      encSumcheckCombArgs encNat := by
  have hmatch : ∀ {f0 f1 f2 : SumcheckCombArgs → ℕ},
      ComputableInPolyTime f0 encSumcheckCombArgs encNat →
      ComputableInPolyTime f1 encSumcheckCombArgs encNat →
      ComputableInPolyTime f2 encSumcheckCombArgs encNat →
      ComputableInPolyTime (fun a => match a.coeffIdx with | 0 => f0 a | 1 => f1 a | _ => f2 a)
        encSumcheckCombArgs encNat := fun h0 h1 h2 =>
    (ite_decide
      (by polytime : ComputableInPolyTime (fun a : SumcheckCombArgs => decide (a.coeffIdx = 0))
        encSumcheckCombArgs encBool) h0
      (ite_decide
        (by polytime : ComputableInPolyTime (fun a : SumcheckCombArgs => decide (a.coeffIdx = 1))
          encSumcheckCombArgs encBool) h1 h2)).of_enc_eq fun a => by
      cases a.coeffIdx with
      | zero => rfl
      | succ d => cases d <;> rfl
  have hA0 : ComputableInPolyTime sumcheckCombA0 encSumcheckCombArgs encNat := by
    unfold sumcheckCombA0; polytime
  have hA1 : ComputableInPolyTime sumcheckCombA1 encSumcheckCombArgs encNat := by
    unfold sumcheckCombA1; polytime
  have hsub1 := computableInPolyTime_subModNat (by polytime) hA1 hA0
  have hsub2 := computableInPolyTime_subModNat (by polytime) (const 0) hA1
  have hbr1 : ComputableInPolyTime
      (fun a : SumcheckCombArgs => match a.coeffIdx with
        | 0 => 0
        | 1 => (a.weight * sumcheckCombA0 a) % max a.modulus 1
        | _ => (a.weight * sumcheckCombA1 a) % max a.modulus 1)
      encSumcheckCombArgs encNat := hmatch (const 0) (by polytime) (by polytime)
  have hbr2 : ComputableInPolyTime
      (fun a : SumcheckCombArgs => match a.coeffIdx with
        | 0 => (a.weight * sumcheckCombA0 a) % max a.modulus 1
        | 1 => (a.weight * subModNat a.modulus (sumcheckCombA1 a) (sumcheckCombA0 a)) %
            max a.modulus 1
        | _ => (a.weight * subModNat a.modulus 0 (sumcheckCombA1 a)) % max a.modulus 1)
      encSumcheckCombArgs encNat := hmatch (by polytime) (by polytime) (by polytime)
  have huv : ComputableInPolyTime SumcheckCombArgs.uvBit encSumcheckCombArgs encBool := by polytime
  exact ite' huv hbr1 hbr2

private theorem computableInPolyTime_paddedSumcheckTriple {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun p : (SumcheckRoundQuery I × ℕ) × ℕ =>
        sumcheckTripleCoeff (fun wq => acc.wiringP (wq, p.1.2)) p.1.1 p.2)
      (encProd (encProd (encSumcheckRoundQuery I encI) encUnary) encNat) encNat := by
  let P := (SumcheckRoundQuery I × ℕ) × ℕ
  let encP := encProd (encProd (encSumcheckRoundQuery I encI) encUnary) encNat
  have hwp := acc.wiringP_polyTime
  have hkIn : ComputableInPolyTime (fun p : P => p.1.1.kIn) encP encUnary := by polytime
  have hkOut : ComputableInPolyTime (fun p : P => p.1.1.kOut) encP encUnary := by polytime
  have hvIdx : ComputableInPolyTime (fun p : P => p.2 % 2 ^ p.1.1.kIn) encP encNat := by polytime
  have haBits := binaryWord_polyTime hkOut
    (by polytime : ComputableInPolyTime (fun p : P => p.2 / 2 ^ p.1.1.kIn / 2 ^ p.1.1.kIn)
      encP encNat)
  have huBits := binaryWord_polyTime hkIn
    (by polytime : ComputableInPolyTime (fun p : P => p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn)
      encP encNat)
  have hvBits := binaryWord_polyTime hkIn hvIdx
  have hidx : ComputableInPolyTime (fun p : P => p.1.1.index) encP encI := by polytime
  have hlay : ComputableInPolyTime (fun p : P => p.1.1.layer) encP encNat := by polytime
  have hmod : ComputableInPolyTime (fun p : P => p.1.1.modulus) encP encNat := by polytime
  have htbl : ComputableInPolyTime (fun p : P => p.1.1.table) encP encNatList := by polytime
  have hpt : ComputableInPolyTime (fun p : P => p.1.1.point) encP encNatList := by polytime
  have hch : ComputableInPolyTime (fun p : P => p.1.1.challenges) encP encNatList := by polytime
  have hci : ComputableInPolyTime (fun p : P => p.1.1.coeffIdx) encP encUnary := by polytime
  have hpad : ComputableInPolyTime (fun p : P => p.1.2) encP encUnary := by polytime
  have hisAdd := hwp.comp ((encWiringQuery_mk_polyTime I encI encNat hidx (const Gate.add)
    hlay haBits huBits hvBits).prod hpad)
  have hisMul := hwp.comp ((encWiringQuery_mk_polyTime I encI encNat hidx (const Gate.mul)
    hlay haBits huBits hvBits).prod hpad)
  have huvBits : ComputableInPolyTime
      (fun p : P => binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn) ++
        binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)) encP encBits := by polytime
  have hchLen : ComputableInPolyTime (fun p : P => p.1.1.challenges.length) encP encUnary := by
    polytime
  have htakeBits := bitsTakeWithInput huvBits hchLen
  have huvBit := bitsGetDWithInput huvBits hchLen false
  have hzW := computableInPolyTime_evalIndicatorMod hmod haBits hpt
  have hchW := computableInPolyTime_evalIndicatorMod hmod htakeBits hch
  have hwt : ComputableInPolyTime
      (fun p : P => (evalIndicatorMod p.1.1.modulus
          (binaryWord p.1.1.kOut (p.2 / 2 ^ p.1.1.kIn / 2 ^ p.1.1.kIn)) p.1.1.point *
          evalIndicatorMod p.1.1.modulus
            ((binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn) ++
              binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)).take p.1.1.challenges.length)
            p.1.1.challenges) % max p.1.1.modulus 1) encP encNat := by polytime
  have hlr := computableInPolyTime_sumcheckLinearCoeffs.comp
    (encSumcheckLinArgs_mk_polyTime hmod hkIn htbl hch huBits hvBits hvIdx)
  have hcomb := computableInPolyTime_sumcheckCombineCoeff.comp
    (encSumcheckCombArgs_mk_polyTime hmod hisAdd hisMul huvBit hci hwt
      ((fst encNat encNat).comp ((fst (encProd encNat encNat) (encProd encNat encNat)).comp hlr))
      ((snd encNat encNat).comp ((fst (encProd encNat encNat) (encProd encNat encNat)).comp hlr))
      ((fst encNat encNat).comp ((snd (encProd encNat encNat) (encProd encNat encNat)).comp hlr))
      ((snd encNat encNat).comp ((snd (encProd encNat encNat) (encProd encNat encNat)).comp hlr)))
  unfold sumcheckTripleCoeff sumcheckTripleCoeffBits
  polytime

private theorem computableInPolyTime_paddedSumcheckRoundCoeff {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime (fun u : SumcheckRoundQuery I × ℕ => paddedSumcheckRoundCoeff acc u.1 u.2)
      (encProd (encSumcheckRoundQuery I encI) encUnary) encNat := by
  unfold paddedSumcheckRoundCoeff
  exact rangeModSum_pt_of_range (computableInPolyTime_paddedSumcheckTriple acc)
    (by polytime) (range_binary' (by polytime))

private def paddedCoreStep {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (par : Instance I × ℕ)
    (s : CoreState) (msg : List Bool) : CoreState :=
  let inst := par.1
  let pad := par.2
  if !s.started then
    ⟨true, acc.depthP (inst.index, pad), (Decoder.list Decoder.nat).decode msg, [], false⟩
  else if s.remaining = 0 then
    s
  else if !s.awaitingChallenge then
    { s with awaitingChallenge := true }
  else
    let r := Decoder.nat.decode msg
    let i := s.remaining - 1
    let kIn := acc.widthP ((inst.index, pad), i)
    if s.challenges.length < 2 * kIn then
      { s with challenges := s.challenges ++ [r], awaitingChallenge := false }
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      ⟨true, i, lineMod inst.modulus kIn y w r, [], false⟩

private def paddedCoreStateOfHistory {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (inst : Instance I) (h : Interaction.History)
    (pad : ℕ) : CoreState :=
  h.foldl (fun s pair => paddedCoreStep acc (inst, pad) s pair.1) coreInit

private theorem paddedCoreStateOfHistory_eq {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (inst : Instance I) (h : Interaction.History)
    (pad : ℕ) (hpad : W inst.index + (C inst.index).sizeBound ≤ pad) :
    paddedCoreStateOfHistory acc inst h pad = coreStateOfHistory C inst h := by
  have hstep (s : CoreState) (msg : List Bool) (hs : s.remaining ≤ (C inst.index).depth) :
      paddedCoreStep acc (inst, pad) s msg = coreStep C inst s msg ∧
      (coreStep C inst s msg).remaining ≤ (C inst.index).depth := by
    unfold paddedCoreStep coreStep
    cases hst : s.started
    · simp [acc.depthP_eq inst.index pad hpad]
    · by_cases hr0 : s.remaining = 0
      · simp [hr0]
      · cases haw : s.awaitingChallenge
        · simp [hr0, hs]
        · have hi : s.remaining - 1 ≤ (C inst.index).depth := by omega
          simp only [Bool.not_true, Bool.false_eq_true, hr0, ↓reduceIte,
            acc.widthP_eq inst.index pad _ hpad hi]
          split_ifs <;> exact ⟨trivial, by dsimp only; omega⟩
  have hfold : ∀ (l : Interaction.History) (s : CoreState),
      s.remaining ≤ (C inst.index).depth →
      l.foldl (fun st p => paddedCoreStep acc (inst, pad) st p.1) s =
        l.foldl (fun st p => coreStep C inst st p.1) s := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons p l ih =>
      intro s hs
      obtain ⟨heq, hle⟩ := hstep s p.1 hs
      simp only [List.foldl_cons, heq]
      exact ih _ hle
  exact hfold h coreInit (Nat.zero_le _)

private theorem computableInPolyTime_paddedCoreStep {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        paddedCoreStep acc q.1.1 q.1.2 q.2.1)
      (encProd (encProd (encProd (encInstance I encI) encUnary) encCoreState)
        (encProd encBits encBits)) encCoreState := by
  let encS := encProd (encProd (encProd (encInstance I encI) encUnary) encCoreState)
    (encProd encBits encBits)
  have hdP := acc.depthP_polyTime
  have hwP := acc.widthP_polyTime
  have hdecL := (Decoder.list Decoder.nat).computableInPolyTime
  have hdecN := Decoder.nat.computableInPolyTime
  have hchS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) => q.1.2.challenges)
      encS encNatList := by polytime
  have hkInS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1)) encS encUnary := by polytime
  have hmodS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) => q.1.1.1.modulus)
      encS encNat := by polytime
  have hrS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        Decoder.nat.decode q.2.1) encS encNat := by polytime
  have htake := listTakeWithInput hchS hkInS
  have hdrop := listTakeWithInput (listDropWithInput hchS hkInS) hkInS
  have hline := lineMod_pt hmodS hkInS htake hdrop hrS
  have hdS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        acc.depthP (q.1.1.1.index, q.1.1.2)) encS encNat :=
    unary_to_binary.comp (by polytime)
  have hbr1 : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        (⟨true, acc.depthP (q.1.1.1.index, q.1.1.2), (Decoder.list Decoder.nat).decode q.2.1, [],
          false⟩ : CoreState)) encS encCoreState :=
    encCoreState_mk_polyTime (const true) hdS (by polytime) (const []) (const false)
  have hbr2 : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        { q.1.2 with awaitingChallenge := true }) encS encCoreState :=
    encCoreState_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (const true)
  have hbr3 : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        (⟨q.1.2.started, q.1.2.remaining, q.1.2.point,
          q.1.2.challenges ++ [Decoder.nat.decode q.2.1], false⟩ : CoreState))
      encS encCoreState :=
    encCoreState_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (const false)
  have hbr4 : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        (⟨true, q.1.2.remaining - 1,
          lineMod q.1.1.1.modulus (acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1))
            (q.1.2.challenges.take (acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1)))
            ((q.1.2.challenges.drop
              (acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1))).take
              (acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1)))
            (Decoder.nat.decode q.2.1), [], false⟩ : CoreState)) encS encCoreState :=
    encCoreState_mk_polyTime (const true) (by polytime) hline (const []) (const false)
  unfold paddedCoreStep
  polytime

private theorem length_encNatList_lineMod_le (p k pad : ℕ) (y w : List ℕ) (t : ℕ) (hk : k ≤ pad) :
    (encNatList (lineMod p k y w t)).length ≤ pad * (2 * ((encNat p).length + 1) + 1) := by
  refine length_encList_le_mul encNat (by rw [length_lineMod]; exact hk) fun v hv => ?_
  by_cases hp0 : p = 0
  · simp only [lineMod, hp0, ↓reduceIte, List.mem_replicate] at hv
    rw [hv.2]; simp [encNat_apply]
  · exact length_encNat_lt_max_one
      ((mem_lineMod_lt (Nat.pos_of_ne_zero hp0) _ _ _ v hv).trans_le (le_max_left _ _))

private theorem computableInPolyTime_paddedCoreStateOfHistory {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun u : (Instance I × Interaction.History) × ℕ =>
        paddedCoreStateOfHistory acc u.1.1 u.1.2 u.2)
      (encProd (encProd (encInstance I encI) (encList (encProd encBits encBits))) encUnary)
      encCoreState := by
  let U := (Instance I × Interaction.History) × ℕ
  let encHist := encList (encProd encBits encBits)
  let encIn := encProd (encProd (encInstance I encI) encHist) encUnary
  obtain ⟨pL, hpL, hmL, hbL⟩ :=
    exists_poly_mono (Decoder.list Decoder.nat).computableInPolyTime.polyBounded_length
  obtain ⟨pN, hpN, hmN, hbN⟩ :=
    exists_poly_mono Decoder.nat.computableInPolyTime.polyBounded_length
  let ptCap (u : U) : ℕ :=
    max (pL (encHist u.1.2).length) (u.2 * (2 * ((encNat u.1.1.modulus).length + 1) + 1))
  let inv (u : U) (pre : Interaction.History) (s : CoreState) : Prop :=
    s.remaining ≤ u.2 ∧ (encNatList s.point).length ≤ ptCap u ∧ s.challenges.length ≤ pre.length ∧
      ∀ v ∈ s.challenges, (encNat v).length ≤ pN (encHist u.1.2).length
  have hstep_inv (u : U) (pre : Interaction.History) (s : CoreState) (a : List Bool × List Bool)
      (hpre : pre ++ [a] <+: u.1.2) (hinv : inv u pre s) :
      inv u (pre ++ [a]) (paddedCoreStep acc (u.1.1, u.2) s a.1) := by
    obtain ⟨hrem, hpt, hclen, hcmem⟩ := hinv
    have hmlen : a.1.length ≤ (encHist u.1.2).length := by
      have h1 := length_le_encList_of_mem (encProd encBits encBits)
        (hpre.subset (List.mem_append_right _ (List.mem_singleton_self a)))
      enc_len [encHist] at h1 ⊢
    dsimp only [paddedCoreStep]
    split_ifs with h1 h2 h3 h4
    · exact ⟨acc.depthP_le _ _, ((hbL a.1).trans (hmL hmlen)).trans (le_max_left _ _),
        Nat.zero_le _, by simp⟩
    · exact ⟨hrem, hpt, hclen.trans (by simp), hcmem⟩
    · exact ⟨hrem, hpt, hclen.trans (by simp), hcmem⟩
    · exact ⟨hrem, hpt, by simp; omega, fun v hv => (List.mem_append.mp hv).elim (hcmem v)
        (fun heq => (List.mem_singleton.mp heq) ▸ (hbN a.1).trans (hmN hmlen))⟩
    · exact ⟨by dsimp only; omega,
        (length_encNatList_lineMod_le _ _ _ _ _ _ (acc.widthP_le _ _ _)).trans (le_max_right _ _),
        Nat.zero_le _, by simp⟩
  unfold paddedCoreStateOfHistory
  refine (foldlWith_spec (encP := encProd (encInstance I encI) encUnary)
    (par := fun u => (u.1.1, u.2)) (list := fun u => u.1.2)
    (step := fun par s a => paddedCoreStep acc par s a.1)
    (by polytime) (by polytime) (by polytime) (computableInPolyTime_paddedCoreStep acc) inv
    (fun _ => ⟨Nat.zero_le _, by simp [coreInit], le_rfl, by simp [coreInit]⟩) hstep_inv
    (size := fun u => 2 * (u.2 + 1) + 2 * (pL (encHist u.1.2).length +
      u.2 * (2 * ((encNat u.1.1.modulus).length + 1) + 1)) +
      2 * ((encHist u.1.2).length * (2 * pN (encHist u.1.2).length + 1)) + 16)
    (by
      have h1 (u : _) : u.2 ≤ (encIn u).length := by enc_len [encIn]
      have h2 (u : _) : (encHist u.1.2).length ≤ (encIn u).length := by enc_len [encIn, encHist]
      have h3 (u : _) : (encNat u.1.1.modulus).length ≤ (encIn u).length := by
        enc_len [encIn, encInstance_apply, encInstanceFields]
      growth_poly [h1, h2, h3])
    fun u pre s hpre ⟨hrem, hpt, hclen, hcmem⟩ => ?_).1
  have hremLen : (encNat s.remaining).length ≤ u.2 + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (hrem.trans_lt Nat.lt_two_pow_self)).trans (Nat.le_succ _)
  have hchLen : (encNatList s.challenges).length ≤
      (encHist u.1.2).length * (2 * pN (encHist u.1.2).length + 1) :=
    length_encList_le_mul encNat (hclen.trans (hpre.length_le.trans
      (SizedListEncoding.length_le (encA := encProd encBits encBits) (encL := encHist) u.1.2)))
      hcmem
  have hpt' : (encNatList s.point).length ≤
      pL (encHist u.1.2).length + u.2 * (2 * ((encNat u.1.1.modulus).length + 1) + 1) :=
    hpt.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  enc_len [encCoreState_apply, encCoreStateFields]

private def paddedCoreHistoryReply {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W)
    (x : Instance I × (Interaction.History × List Bool)) (pad : ℕ) : List Bool :=
  let inst := x.1
  let s := paddedCoreStateOfHistory acc inst x.2.1 pad
  if !s.started || s.remaining = 0 || s.awaitingChallenge then
    []
  else
    let i := s.remaining - 1
    let kIn := acc.widthP ((inst.index, pad), i)
    let kOut := acc.widthP ((inst.index, pad), i + 1)
    let tbl := paddedEvalLayerTable acc inst.index inst.modulus inst.input i pad
    if s.challenges.length < 2 * kIn then
      let c0 := paddedSumcheckRoundCoeff acc ⟨inst.index, i, kIn, kOut, inst.modulus, tbl, s.point,
        s.challenges, 0⟩ pad
      let c1 := paddedSumcheckRoundCoeff acc ⟨inst.index, i, kIn, kOut, inst.modulus, tbl, s.point,
        s.challenges, 1⟩ pad
      let c2 := paddedSumcheckRoundCoeff acc ⟨inst.index, i, kIn, kOut, inst.modulus, tbl, s.point,
        s.challenges, 2⟩ pad
      encodeResidues inst.modulus [c0, c1, c2]
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      encodeResidues inst.modulus (linePolyCoeffs inst.modulus kIn tbl y w (min pad (2 ^ kIn)))

private theorem paddedCoreHistoryReply_eq {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W)
    (x : Instance I × (Interaction.History × List Bool)) (pad : ℕ)
    (hpad : W x.1.index + (C x.1.index).sizeBound ≤ pad) :
    paddedCoreHistoryReply acc x pad = coreHistoryReply C wiring x.1 x.2.1 x.2.2 := by
  have hst := paddedCoreStateOfHistory_eq acc x.1 x.2.1 pad hpad
  have hrem := coreStateOfHistory_remaining_le C x.1 x.2.1
  dsimp only [paddedCoreHistoryReply, coreHistoryReply, coreReply]
  rw [hst]
  set s := coreStateOfHistory C x.1 x.2.1
  by_cases hskip : !s.started || s.remaining = 0 || s.awaitingChallenge
  · simp [hskip]
  · have hr0 : s.remaining ≠ 0 := by intro h; simp [h] at hskip
    have hi : s.remaining - 1 < (C x.1.index).depth := by omega
    simp only [hskip, Bool.false_eq_true, ↓reduceIte,
      acc.widthP_eq x.1.index pad _ hpad hi.le,
      acc.widthP_eq x.1.index pad (s.remaining - 1 + 1) hpad hi,
      paddedEvalLayerTable_eq acc x.1.index x.1.modulus x.1.input (s.remaining - 1) pad hpad hi.le]
    split_ifs with hsc
    · simp only [sumcheckRoundCoeffs, List.map_cons, List.map_nil,
        paddedSumcheckRoundCoeff_eq acc x.1.index (s.remaining - 1) x.1.modulus _ s.point
          s.challenges _ pad hpad hi]
    · rw [acc.widthP_eq x.1.index pad _ hpad hi.le,
        Nat.min_eq_right (((C x.1.index).two_pow_width_le_sizeBound hi.le).trans (by omega))]

private theorem computableInPolyTime_paddedCoreHistoryReply {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun u : (Instance I × (Interaction.History × List Bool)) × ℕ =>
        paddedCoreHistoryReply acc u.1 u.2)
      (encProd (Interaction.encReplyInput (encInstance I encI)) encUnary) encBits := by
  let encIn := encProd (Interaction.encReplyInput (encInstance I encI)) encUnary
  let s (u : (Instance I × (Interaction.History × List Bool)) × ℕ) : CoreState :=
    paddedCoreStateOfHistory acc u.1.1 u.1.2.1 u.2
  let kIn (u : (Instance I × (Interaction.History × List Bool)) × ℕ) : ℕ :=
    acc.widthP ((u.1.1.index, u.2), (s u).remaining - 1)
  let tbl (u : (Instance I × (Interaction.History × List Bool)) × ℕ) : List ℕ :=
    paddedEvalLayerTable acc u.1.1.index u.1.1.modulus u.1.1.input ((s u).remaining - 1) u.2
  have hwP := acc.widthP_polyTime
  have hst := computableInPolyTime_paddedCoreStateOfHistory acc
  have htbl := computableInPolyTime_paddedEvalLayerTable acc
  have hsc := computableInPolyTime_paddedSumcheckRoundCoeff acc
  have hres : ComputableInPolyTime (fun q : ℕ × List ℕ => encodeResidues q.1 q.2)
      (encProd encNat encNatList) encBits := encodeResidues_pt (fst _ _) (snd _ _)
  have hstate : ComputableInPolyTime s encIn encCoreState := by polytime
  have hkIn : ComputableInPolyTime kIn encIn encUnary := by polytime
  have hkOut : ComputableInPolyTime
      (fun u => acc.widthP ((u.1.1.index, u.2), (s u).remaining - 1 + 1)) encIn encUnary := by
    polytime
  have htblU : ComputableInPolyTime tbl encIn encNatList := by polytime
  have hqSc : ∀ d : ℕ, ComputableInPolyTime
      (fun u => paddedSumcheckRoundCoeff acc ⟨u.1.1.index, (s u).remaining - 1, kIn u,
        acc.widthP ((u.1.1.index, u.2), (s u).remaining - 1 + 1), u.1.1.modulus, tbl u,
        (s u).point, (s u).challenges, d⟩ u.2) encIn encNat := fun d =>
    hsc.comp ((encSumcheckRoundQuery_mk_polyTime I encI (by polytime) (by polytime) hkIn hkOut
      (by polytime) htblU (by polytime) (by polytime) (const d)).prod (by polytime))
  have hc0 := hqSc 0
  have hc1 := hqSc 1
  have hc2 := hqSc 2
  have htake : ComputableInPolyTime (fun u => (s u).challenges.take (kIn u)) encIn encNatList :=
    listTakeWithInput (by polytime) hkIn
  have hdrop : ComputableInPolyTime
      (fun u => ((s u).challenges.drop (kIn u)).take (kIn u)) encIn encNatList :=
    listTakeWithInput (listDropWithInput (by polytime) hkIn) hkIn
  have hlnCoeffs : ComputableInPolyTime
      (fun u => linePolyCoeffs u.1.1.modulus (kIn u) (tbl u) ((s u).challenges.take (kIn u))
        (((s u).challenges.drop (kIn u)).take (kIn u)) (min u.2 (2 ^ kIn u))) encIn encNatList :=
    linePolyCoeffs_pt (by polytime) hkIn htblU htake hdrop (by polytime)
  unfold paddedCoreHistoryReply
  polytime

private theorem exists_computableInO_of_paddedAccess {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W)
    (pad : I → ℕ) (hpad_ge : ∀ ι, W ι + (C ι).sizeBound ≤ pad ι)
    (hpad_le : ∀ ι, pad ι ≤ W ι + (C ι).sizeBound)
    (hpad_comp : ∃ P₀ : ℕ → ℕ, Cslib.PolynomiallyBounded P₀ ∧ Monotone P₀ ∧
      ComputableInOWithOutput pad encI encUnary
        (fun ι => P₀ (W ι + (C ι).sizeBound + (encI ι).length))
        (fun ι => P₀ (W ι + (C ι).sizeBound + (encI ι).length))) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun x : Instance I × (Interaction.History × List Bool) =>
          coreHistoryReply C wiring x.1 x.2.1 x.2.2)
        (Interaction.encReplyInput (encInstance I encI)) encBits
        (fun x => P (W x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length))
        (fun x => P (W x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length)) := by
  let encIn := Interaction.encReplyInput (encInstance I encI)
  obtain ⟨P₀, hP₀, hmP₀, hpadO⟩ := hpad_comp
  obtain ⟨Tidx, Sidx, hTidx, hSidx, hidxO⟩ :=
    (by polytime : ComputableInPolyTime
      (fun x : Instance I × (Interaction.History × List Bool) => x.1.index)
      encIn encI).exists_computableInO
  have hidO : ComputableInOWithOutput id encIn encIn (fun x => (encIn x).length)
      (fun x => (encIn x).length) :=
    ComputableInOWithOutput.of_linear (ComputableInDegree.of_eq fun _ => rfl)
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ :=
    (computableInPolyTime_paddedCoreHistoryReply acc).exists_computableInO
  have hcomp := hfO.comp (hidO.prod (hpadO.comp hidxO))
  let sz (x : Instance I × (Interaction.History × List Bool)) : ℕ :=
    W x.1.index + (C x.1.index).sizeBound + (encIn x).length
  have hW : PolyBounded sz (fun x => W x.1.index) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hS : PolyBounded sz (fun x => (C x.1.index).sizeBound) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hL : PolyBounded sz (fun x => (encIn x).length) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hidxL : PolyBounded sz (fun x => (encI x.1.index).length) :=
    hL.mono fun x => by
      enc_len [encIn, Interaction.encReplyInput, encInstance_apply, encInstanceFields]
  have hmidL : PolyBounded sz (fun x => (encProd encIn encUnary (x, pad x.1.index)).length) := by
    have hpadB : PolyBounded sz (fun x => pad x.1.index) :=
      (hW.add hS).mono fun x => hpad_le x.1.index
    exact (by growth_poly [hL, hpadB] :
      PolyBounded sz (fun x => 2 * (encIn x).length + pad x.1.index + 2)).mono
      fun x => by enc_len [encUnary_apply]
  have hP0B : PolyBounded sz (fun x =>
      P₀ (W x.1.index + (C x.1.index).sizeBound + (encI x.1.index).length)) :=
    (PolyBounded.of_polynomiallyBounded
      (fun x : Instance I × (Interaction.History × List Bool) =>
        W x.1.index + (C x.1.index).sizeBound + (encI x.1.index).length) hP₀).comp
      (by growth_poly [hW, hS, hidxL])
  have hTB : PolyBounded sz (fun x =>
      ((encIn x).length + (Tidx x + P₀ (W x.1.index + (C x.1.index).sizeBound +
        (encI x.1.index).length))) + Tf (x, pad x.1.index)) := by
    have hT1 := hTidx.comp hL
    have hT2 := hTf.comp hmidL
    growth_poly [hL, hT1, hP0B, hT2]
  have hSB : PolyBounded sz (fun x =>
      ((encIn x).length + (Sidx x + P₀ (W x.1.index + (C x.1.index).sizeBound +
        (encI x.1.index).length))) + Sf (x, pad x.1.index)) := by
    have hS1 := hSidx.comp hL
    have hS2 := hSf.comp hmidL
    growth_poly [hL, hS1, hP0B, hS2]
  obtain ⟨P, hP, hmP, hPle⟩ := exists_poly_mono (hTB.add hSB)
  refine ⟨P, hP, hmP, ?_⟩
  have hEq : (fun x : Instance I × (Interaction.History × List Bool) =>
      paddedCoreHistoryReply acc x (pad x.1.index)) =
      fun x => coreHistoryReply C wiring x.1 x.2.1 x.2.2 :=
    funext fun x => paddedCoreHistoryReply_eq acc x (pad x.1.index) (hpad_ge x.1.index)
  rw [← hEq]
  exact hcomp.mono_le (fun x => (Nat.le_add_right _ _).trans (hPle x))
    (fun x => (Nat.le_add_left _ _).trans (hPle x))

/-- Lift a per-message `poly(W + sizeBound + |encReplyInput|)` runtime bound to a total
`poly(W + sizeBound + |encInstance|)` prover-time bound across all rounds of every execution
against `verifierWithLineCheck`. -/
private theorem exists_totalTime_of_perMessage {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    {time : Instance I × (Interaction.History × List Bool) → ℕ} {P : ℕ → ℕ}
    (hP : Cslib.PolynomiallyBounded P) (hmP : Monotone P)
    (htime : ∀ x, time x ≤ P (W x.1.index + (C x.1.index).sizeBound +
      (Interaction.encReplyInput (encInstance I encI) x).length)) :
    ∃ P_tot : ℕ → ℕ, Cslib.PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ∀ (check : LineEquation I → Bool) (inst : Instance I)
        {out : Bool × Interaction.History},
        out ∈ ((coreHistoryProver C wiring inst).run
          (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support →
        (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot (W inst.index + (C inst.index).sizeBound + (encInstance I encI inst).length) := by
  let Q₀ (M : ℕ) : ℕ :=
    2 * M + 2 * ((1 + M * (4 * M + 2)) *
      (2 * (2 * (M * (2 * M + 1)) + (M + 3) * (M + 1) + 2) + 1)) + M * (2 * M + 1) + 4
  let P_tot (M : ℕ) : ℕ := (1 + M * (4 * M + 2)) * P (M + Q₀ M)
  have hQ₀_mono : Monotone Q₀ := fun _ _ _ => by dsimp only [Q₀]; gcongr
  refine ⟨P_tot, by dsimp only [P_tot, Q₀]; fun_prop,
    fun _ _ hab => Nat.mul_le_mul (by gcongr) (hmP (Nat.add_le_add hab (hQ₀_mono hab))),
    fun check inst out hout => ?_⟩
  obtain ⟨hlen, hentry⟩ :=
    support_run_verifierWithLineCheck_coreHistoryProver_bounds C wiring check inst hout
  set S := (C inst.index).sizeBound
  set L := (encInstance I encI inst).length
  set M := W inst.index + S + L
  have hd : (C inst.index).depth ≤ M := (C inst.index).depth_le_sizeBound.trans (by omega)
  have hpL : (encNat inst.modulus).length ≤ L := by
    enc_len [L, encInstance_apply, encInstanceFields]
  have hewL : elemWidth inst.modulus ≤ L + 1 := by
    have hlog : Nat.log 2 inst.modulus ≤ (encNat inst.modulus).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len, Nat.log2_eq_log_two] using
        Nat.log2_le_size inst.modulus
    dsimp only [elemWidth]; omega
  have hround (k : Fin out.2.length) :
      time (inst, out.2.take k.val, (out.2[k.val]).1) ≤ P (M + Q₀ M) := by
    have hpre_len : out.2.length ≤ 1 + M * (4 * M + 2) := hlen.trans (by gcongr; omega)
    have hpre_el : ∀ e ∈ out.2,
        e.1.length ≤ M * (2 * M + 1) ∧ e.2.length ≤ (M + 3) * (M + 1) := fun e he => by
      obtain ⟨h1, h2⟩ := hentry e he
      exact ⟨h1.trans (by gcongr <;> omega), h2.trans (by gcongr <;> omega)⟩
    have hin_len : (Interaction.encReplyInput (encInstance I encI)
        (inst, out.2.take k.val, (out.2[k.val]).1)).length ≤ Q₀ M := by
      refine (Interaction.length_encReplyInput_take_le (encInstance I encI) inst
        hpre_len hpre_el k).trans ?_
      have hInst : (encInstance I encI inst).length ≤ M := by dsimp only [L, M]; omega
      have hInner : 2 * (M * (2 * M + 1)) + 1 + (M + 3) * (M + 1) ≤
          2 * (M * (2 * M + 1)) + (M + 3) * (M + 1) + 2 := by omega
      have hProd : (1 + M * (4 * M + 2)) *
            (2 * (2 * (M * (2 * M + 1)) + 1 + (M + 3) * (M + 1)) + 1) ≤
          (1 + M * (4 * M + 2)) *
            (2 * (2 * (M * (2 * M + 1)) + (M + 3) * (M + 1) + 2) + 1) := by gcongr
      dsimp only [Q₀]
      omega
    exact (htime _).trans (hmP (by dsimp only [M, S] at *; omega))
  calc (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1))
      ≤ ∑ _k : Fin out.2.length, P (M + Q₀ M) := Finset.sum_le_sum fun k _ => hround k
    _ = out.2.length * P (M + Q₀ M) := by simp
    _ ≤ P_tot M := Nat.mul_le_mul_right _ (hlen.trans (by gcongr; omega))

private theorem sizeBound_def (C : LayeredCircuit) :
    C.sizeBound =
      max C.depth (((List.range (C.depth + 1)).map fun i => 2 ^ C.width i).foldl max 1) :=
  rfl

private theorem exists_computableInO_paddedSizeBound (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary) :
    ∃ P₀ : ℕ → ℕ, Cslib.PolynomiallyBounded P₀ ∧ Monotone P₀ ∧
      ComputableInOWithOutput (fun n => n + (C n).sizeBound) encNat encUnary
        (fun n => P₀ (n + (C n).sizeBound + (encNat n).length))
        (fun n => P₀ (n + (C n).sizeBound + (encNat n).length)) := by
  obtain ⟨Td, Sd, hTd, hSd, hdO⟩ := hd.exists_computableInO
  have hidN : ComputableInOWithOutput id encNat encNat (fun n => (encNat n).length)
      (fun n => (encNat n).length) :=
    ComputableInOWithOutput.of_linear (ComputableInDegree.of_eq fun _ => rfl)
  have hpadBin_pt : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        p.1 + max p.2 (((List.range (p.2 + 1)).map fun i => 2 ^ (C p.1).width i).foldl max 1))
      (encProd encNat encUnary) encNat := by
    have hrg : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.2 + 1))
        (encProd encNat encUnary) encNatList := range_binary' (by polytime)
    have hmap : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range (p.2 + 1)).map fun i => 2 ^ (C p.1).width i)
        (encProd encNat encUnary) encNatList :=
      mapWithInput hrg (binary_two_pow.comp
        (hw.comp (((fst encNat encUnary).comp (fst (encProd encNat encUnary) encNat)).prod
          (snd (encProd encNat encUnary) encNat))))
    exact binary_add' (fst encNat encUnary)
      (binary_max' (unary_to_binary.comp (snd encNat encUnary))
        (computableInPolyTime_foldl_max_nat hmap))
  obtain ⟨Tp, Sp, hTp, hSp, hpO⟩ := hpadBin_pt.exists_computableInO
  have hpadO :=
    ComputableInOWithOutput.natToUnary.comp
      (hpO.comp (hidN.prod (ComputableInOWithOutput.natToUnary.comp hdO)))
  let sz (n : ℕ) : ℕ := n + (C n).sizeBound + (encNat n).length
  have hN : PolyBounded sz (fun n => n) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hS : PolyBounded sz (fun n => (C n).sizeBound) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hL : PolyBounded sz (fun n => (encNat n).length) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hD : PolyBounded sz (fun n => (C n).depth) := hS.mono fun n => (C n).depth_le_sizeBound
  have hmidL : PolyBounded sz (fun n => (encProd encNat encUnary (n, (C n).depth)).length) :=
    (by growth_poly [hL, hD] :
      PolyBounded sz (fun n => 2 * (encNat n).length + (C n).depth + 2)).mono
      fun n => by enc_len [encUnary_apply]
  have hTbd : PolyBounded sz (fun n =>
      (((encNat n).length + (Td n + (C n).depth)) + Tp (n, (C n).depth)) +
        (n + (C n).sizeBound)) := by
    have h1 := hTd.comp hL
    have h2 := hTp.comp hmidL
    growth_poly [hL, h1, hD, h2, hN, hS]
  have hSbd : PolyBounded sz (fun n =>
      (((encNat n).length + (Sd n + (C n).depth)) + Sp (n, (C n).depth)) +
        (n + (C n).sizeBound)) := by
    have h1 := hSd.comp hL
    have h2 := hSp.comp hmidL
    growth_poly [hL, h1, hD, h2, hN, hS]
  obtain ⟨P₀, hP₀, hmP₀, hP₀le⟩ := exists_poly_mono (hTbd.add hSbd)
  have hpadO' : ComputableInOWithOutput (fun n => n + (C n).sizeBound) encNat encUnary
      (fun n => (((encNat n).length + (Td n + (C n).depth)) + Tp (n, (C n).depth)) +
        (n + (C n).sizeBound))
      (fun n => (((encNat n).length + (Sd n + (C n).depth)) + Sp (n, (C n).depth)) +
        (n + (C n).sizeBound)) := by
    dsimp only [Function.comp_def, id_eq] at hpadO
    simpa only [← sizeBound_def] using hpadO
  exact ⟨P₀, hP₀, hmP₀, hpadO'.mono_le (fun n => (Nat.le_add_right _ _).trans (hP₀le n))
    (fun n => (Nat.le_add_left _ _).trans (hP₀le n))⟩

private theorem computableInPolyTime_paddedWiring_lookup {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool) :
    ComputableInPolyTime
      (fun p : WiringQuery ℕ × ℕ => wiring { p.1 with index := min p.2 p.1.index })
      (encProd (encWiringQuery ℕ encNat encNat) encUnary) encBool := by
  have hmin : ComputableInPolyTime
      (fun p : WiringQuery ℕ × ℕ => min p.2 p.1.index)
      (encProd (encWiringQuery ℕ encNat encNat) encUnary) encUnary :=
    binary_min_unary' (snd _ encUnary) (by polytime)
  polytime

/-- **Native `poly(S, log p, |encReplyInput|)` runtime certificate for the core GKR honest prover**
under polynomial-time binary-layer / unary-index wiring. Each message of
`coreHistoryProver C wiring inst` is computed deterministically in time and space polynomial in
`inst.index + (C inst.index).sizeBound + |encReplyInput|`. -/
theorem exists_computableInO_coreHistoryReply_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance ℕ encNat)) encBits
        (fun x => P (x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance ℕ encNat) x).length))
        (fun x => P (x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance ℕ encNat) x).length)) := by
  let acc : PaddedCoreAccess encNat C wiring id := {
    depthP := fun p => min p.2 (C p.1).depth
    widthP := fun u => min u.1.2 ((C u.1.1).width u.2)
    wiringP := fun p => wiring { p.1 with index := min p.2 p.1.index }
    depthP_polyTime := binary_min_unary' (snd encNat encUnary) (hd.comp (fst encNat encUnary))
    widthP_polyTime := by polytime
    wiringP_polyTime := computableInPolyTime_paddedWiring_lookup hlookup
    depthP_le := fun _ _ => Nat.min_le_left _ _
    widthP_le := fun _ _ _ => Nat.min_le_left _ _
    depthP_eq := fun n pad hpad =>
      Nat.min_eq_right ((C n).depth_le_sizeBound.trans (by dsimp only [id] at hpad; omega))
    widthP_eq := fun n pad i hpad hi => by
      dsimp only
      exact Nat.min_eq_right (((C n).width_le_sizeBound hi).trans
        (by dsimp only [id] at hpad; omega))
    wiringP_eq := fun q pad hpad _ => by
      have : min pad q.index = q.index := Nat.min_eq_right (by dsimp only [id] at hpad; omega)
      simp [this]
  }
  have hres := exists_computableInO_of_paddedAccess acc (fun n => n + (C n).sizeBound)
    (fun _ => le_rfl) (fun _ => le_rfl) (exists_computableInO_paddedSizeBound C hd hw)
  exact hres

/-- **Complete `poly(S, log p, |encInstance|)` core GKR honest prover** under polynomial-time
padded wiring: combines perfect completeness (`acceptProb = 1` against `verifierWithLineCheck`
whenever `check` accepts all correct line equations), the native multi-tape
`ComputableInOWithOutput`
per-message runtime bound `≤ P (2 * S + |encReplyInput|)`, the reply-length bound
`≤ (S + 3) * elemWidth p`, and the total prover-time bound `≤ P_tot (2 * S + |encInstance|)`
across all rounds of every execution. The delegated line-equation subprotocol prover remains open
under #892. -/
theorem exists_polyTimeCoreProver_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c) :
    ∃ (time : Instance ℕ × (Interaction.History × List Bool) → ℕ) (P P_tot : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      Cslib.PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance ℕ encNat)) encBits time time ∧
      (∀ (inst : Instance ℕ) (h : Interaction.History) (msg : List Bool) (S : ℕ),
        inst.index ≤ S → (C inst.index).depth ≤ S →
        (∀ i ≤ (C inst.index).depth, 2 ^ (C inst.index).width i ≤ S) →
        time (inst, h, msg) ≤
            P (2 * S + (Interaction.encReplyInput (encInstance ℕ encNat) (inst, h, msg)).length) ∧
        (coreHistoryReply C wiring inst h msg).length ≤ (S + 3) * elemWidth inst.modulus) ∧
      (∀ (check : LineEquation ℕ → Bool) (inst : Instance ℕ) (S : ℕ),
        inst.index ≤ S → (C inst.index).depth ≤ S →
        (∀ i ≤ (C inst.index).depth, 2 ^ (C inst.index).width i ≤ S) →
        ∀ (out : Bool × Interaction.History),
          out ∈ ((coreHistoryProver C wiring inst).run
            (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support →
          out.2.length ≤ 1 + S * (4 * S + 2) ∧
          (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
            P_tot (2 * S + (encInstance ℕ encNat inst).length)) ∧
      (∀ (check : LineEquation ℕ → Bool),
        (∀ q : LineEquation ℕ, q.Correct C → check q = true) →
        ∀ (inst : Instance ℕ), inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
          inst.CorrectOutputFor C →
          acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
            (coreHistoryProver C wiring inst) = 1) := by
  obtain ⟨P, hP, hmP, hcomp⟩ :=
    exists_computableInO_coreHistoryReply_of_paddedWiring C hd hw hlookup
  obtain ⟨P_tot, hP_tot, hmP_tot, htot⟩ :=
    exists_totalTime_of_perMessage (W := id) hP hmP (fun _ => le_rfl)
  refine ⟨_, P, P_tot, hP, hmP, hP_tot, hmP_tot, hcomp, fun inst h msg S hS1 hS2 hS3 => ?_,
    fun check inst S hS1 hS2 hS3 out hout => ?_,
    fun check hcheck inst hp hmin hcorr =>
      acceptProb_verifierWithLineCheck_coreHistoryProver C wiring check hcheck inst hp hmin hcorr
        (fun g r hr a b c => hcorrect inst.index g r hr a b c)⟩
  · have hsb : (C inst.index).sizeBound ≤ S := LayeredCircuit.sizeBound_le _ hS2 hS3
    exact ⟨hmP (by dsimp only; omega),
      (length_coreHistoryReply_le C wiring inst h msg).trans (Nat.mul_le_mul_right _ (by omega))⟩
  · have hsb : (C inst.index).sizeBound ≤ S := LayeredCircuit.sizeBound_le _ hS2 hS3
    have hlen := (support_run_verifierWithLineCheck_coreHistoryProver_bounds C wiring check inst
      hout).1
    refine ⟨hlen.trans (by gcongr), (htot check inst hout).trans (hmP_tot (by dsimp [id]; omega))⟩

/-- **Native `poly(S, log p, |encReplyInput|)` runtime certificate for `IsLogSpaceUniform` circuit
families**: for any index type `I` with encoding `encI`, log-space uniform `C : I → LayeredCircuit`,
and polynomial-time Boolean wiring recognizer `wiring`, `coreHistoryReply C wiring` runs in time
and space polynomial in `(C inst.index).sizeBound + |encReplyInput|`. -/
theorem exists_computableInO_coreHistoryReply_of_isLogSpaceUniform {I : Type}
    {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hu : LayeredCircuit.IsLogSpaceUniform encI C) {wiring : WiringQuery I → Bool}
    (hw : ComputableInPolyTime wiring (encWiringQuery I encI encUnary) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance I encI)) encBits
        (fun x => P ((C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length))
        (fun x => P ((C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length)) := by
  have hdU : ComputableInPolyTime (fun ι => (C ι).depth) encI encUnary :=
    hu.depth.computableInPolyTime
  have hwU : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encUnary) encUnary := hu.width.computableInPolyTime
  let acc : PaddedCoreAccess encI C wiring (fun _ => 0) := {
    depthP := fun p => min p.2 (C p.1).depth
    widthP := fun u => min u.1.2 ((C u.1.1).width (min u.1.2 u.2))
    wiringP := fun p => wiring { p.1 with layer := min p.2 p.1.layer }
    depthP_polyTime := by polytime
    widthP_polyTime := by polytime
    wiringP_polyTime := by polytime
    depthP_le := fun _ _ => Nat.min_le_left _ _
    widthP_le := fun _ _ _ => Nat.min_le_left _ _
    depthP_eq := fun ι pad hpad => Nat.min_eq_right ((C ι).depth_le_sizeBound.trans (by omega))
    widthP_eq := fun ι pad i hpad hi => by
      have hmi : min pad i = i :=
        Nat.min_eq_right (hi.trans ((C ι).depth_le_sizeBound.trans (by omega)))
      dsimp only
      rw [hmi]
      exact Nat.min_eq_right (((C ι).width_le_sizeBound hi).trans (by omega))
    wiringP_eq := fun q pad hpad hql => by
      have : min pad q.layer = q.layer :=
        Nat.min_eq_right (hql.le.trans ((C q.index).depth_le_sizeBound.trans (by omega)))
      simp [this]
  }
  have hsb_pt : ComputableInPolyTime (fun ι => (C ι).sizeBound) encI encNat := by
    have hmap : ComputableInPolyTime
        (fun ι => (List.range ((C ι).depth + 1)).map fun i => 2 ^ (C ι).width i)
        encI encNatList := mapWithInput (by polytime) (by polytime)
    have hmax := computableInPolyTime_foldl_max_nat hmap
    unfold LayeredCircuit.sizeBound
    exact binary_max' (unary_to_binary.comp hdU) hmax
  obtain ⟨Ts, Ss, hTs, hSs, hsO⟩ := hsb_pt.exists_computableInO
  have hpadO := ComputableInOWithOutput.natToUnary.comp hsO
  let sz (ι : I) : ℕ := 0 + (C ι).sizeBound + (encI ι).length
  have hS : PolyBounded sz (fun ι => (C ι).sizeBound) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hL : PolyBounded sz (fun ι => (encI ι).length) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hTbd : PolyBounded sz (fun ι => Ts ι + (C ι).sizeBound) := (hTs.comp hL).add hS
  have hSbd : PolyBounded sz (fun ι => Ss ι + (C ι).sizeBound) := (hSs.comp hL).add hS
  obtain ⟨P₀, hP₀, hmP₀, hP₀le⟩ := exists_poly_mono (hTbd.add hSbd)
  obtain ⟨P, hP, hmP, hcomp⟩ := exists_computableInO_of_paddedAccess acc
    (fun ι => (C ι).sizeBound) (fun _ => by omega) (fun _ => by omega)
    ⟨P₀, hP₀, hmP₀, hpadO.mono_le (fun ι => (Nat.le_add_right _ _).trans (hP₀le ι))
      (fun ι => (Nat.le_add_left _ _).trans (hP₀le ι))⟩
  exact ⟨P, hP, hmP, by simpa only [zero_add] using hcomp⟩

/-- **Complete `poly(sizeBound, log p, |encInstance|)` core GKR honest prover** for any
`IsLogSpaceUniform` circuit family: combines perfect completeness, per-message
`ComputableInOWithOutput`
runtime, reply-length bound, and total prover-time bound across all rounds of every execution. -/
theorem exists_polyTimeCoreProver_of_isLogSpaceUniform {I : Type}
    {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hu : LayeredCircuit.IsLogSpaceUniform encI C) {wiring : WiringQuery I → Bool}
    (hw : ComputableInPolyTime wiring (encWiringQuery I encI encUnary) encBool)
    (hcorrect : ∀ ι g i, i < (C ι).depth →
      ∀ (a : Fin ((C ι).width (i + 1)) → Bool) (b c : Fin ((C ι).width i) → Bool),
        wiring ⟨ι, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g i a b c) :
    ∃ (time : Instance I × (Interaction.History × List Bool) → ℕ) (P P_tot : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      Cslib.PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance I encI)) encBits time time ∧
      (∀ (inst : Instance I) (h : Interaction.History) (msg : List Bool),
        time (inst, h, msg) ≤ P ((C inst.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) (inst, h, msg)).length) ∧
        (coreHistoryReply C wiring inst h msg).length ≤
          ((C inst.index).sizeBound + 3) * elemWidth inst.modulus) ∧
      (∀ (check : LineEquation I → Bool) (inst : Instance I),
        ∀ (out : Bool × Interaction.History),
          out ∈ ((coreHistoryProver C wiring inst).run
            (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support →
          out.2.length ≤ 1 + (C inst.index).depth * (4 * (C inst.index).sizeBound + 2) ∧
          (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
            P_tot ((C inst.index).sizeBound + (encInstance I encI inst).length)) ∧
      (∀ (check : LineEquation I → Bool),
        (∀ q : LineEquation I, q.Correct C → check q = true) →
        ∀ (inst : Instance I), inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
          inst.CorrectOutputFor C →
          acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
            (coreHistoryProver C wiring inst) = 1) := by
  obtain ⟨P, hP, hmP, hcomp⟩ := exists_computableInO_coreHistoryReply_of_isLogSpaceUniform hu hw
  let time (x : Instance I × (Interaction.History × List Bool)) : ℕ :=
    P ((C x.1.index).sizeBound + (Interaction.encReplyInput (encInstance I encI) x).length)
  obtain ⟨P_tot, hP_tot, hmP_tot, htot⟩ :=
    exists_totalTime_of_perMessage (W := fun _ => 0) (time := time) hP hmP
      (fun x => by dsimp only [time]; rw [zero_add])
  exact ⟨time, P, P_tot, hP, hmP, hP_tot, hmP_tot, hcomp,
    fun inst h msg => ⟨le_rfl, length_coreHistoryReply_le C wiring inst h msg⟩,
    fun check inst out hout =>
      ⟨(support_run_verifierWithLineCheck_coreHistoryProver_bounds C wiring check inst hout).1,
        by simpa only [zero_add] using htot check inst hout⟩,
    fun check hcheck inst hp hmin hcorr =>
      acceptProb_verifierWithLineCheck_coreHistoryProver C wiring check hcheck inst hp hmin hcorr
        (fun g r hr a b c => hcorrect inst.index g r hr a b c)⟩

end Runtime

end Cslib.Interactive.GKR
