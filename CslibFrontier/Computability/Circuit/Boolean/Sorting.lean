/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Trace
public import CslibFrontier.Computability.Circuit.Boolean.CompareSwap
public import CslibFrontier.Computability.Circuit.Parallel
public import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Circuit.Boolean.Simps

/-!
# Batcher sorting circuits

Records occupy consecutive blocks of input wires. The key selects coordinates in
lexicographic order, with coordinate zero most significant. Each comparison moves whole
records and shares its comparison flag across the record bits. Descending layers reverse
ascending pairs, including ties; the complete sorter is not stable.
Traced outputs prepend each comparison decision and its complement to the record blocks,
sharing the original negation. Ordinary sorting selects the record outputs by free wiring.
Empty records bypass the traced construction and use identity wiring; traced sorting still
computes its control pairs.
At depth `d` there are `2^d` records and `d * (d + 1) * 2^d / 4` comparisons.
The circuit constructor is executable; the gate-count theorems do not certify its running time.

## Main definitions

* `Cslib.Circuits.Boolean.bitonicLayerCircuit`,
  `Cslib.Circuits.Boolean.bitonicLayerCircuit.pairInput`,
  `Cslib.Circuits.Boolean.bitonicLayerCircuit.gather`,
  `Cslib.Circuits.Boolean.bitonicLayerCircuit.scatter`: compare corresponding records in two halves.
* `Cslib.Circuits.Boolean.bitonicMergeCircuit`,
  `Cslib.Circuits.Boolean.bitonicMergeCircuit.firstHalf`,
  `Cslib.Circuits.Boolean.bitonicMergeCircuit.secondHalf`,
  `Cslib.Circuits.Boolean.bitonicMergeTraceCircuit`: merge a bitonic record array, with or without
  retaining comparison controls.
* `Cslib.Circuits.Boolean.bitonicSortCircuit`: sort a power-of-two record array.
* `Cslib.Circuits.Boolean.bitonicSortTraceCircuit`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.layer`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.pair`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.comparator`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.pairs`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.halves`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.collect`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.chain`: sort and retain the comparison controls.
* `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.layerScatter`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.collectWiring` and
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.chainWiring` map each traced output wire to its
  source in a comparison layer, two parallel stages or two sequential stages.
* `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.flatten`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.controls`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.records`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.pack`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.layout`: wire layout of controls followed by
  records.

## Main results

* `Cslib.Circuits.Boolean.cost_program_bitonicSortTraceCircuit`: exact cost of the traced sort.
* `Cslib.Circuits.Boolean.eval_bitonicSortCircuit`: agreement with the generic algorithm.
* `Cslib.Circuits.Boolean.eval_bitonicSortTraceCircuit`: exact trace and record semantics.
* `Cslib.Circuits.Boolean.monotone_bitonicSortCircuit` and
  `Cslib.Circuits.Boolean.antitone_bitonicSortCircuit`: key sortedness in both directions.
* `Cslib.Circuits.Boolean.bitonicSortCircuit_perm`: preservation of complete records.
* `Cslib.Circuits.Boolean.four_mul_cost_program_bitonicSortCircuit`: exact weighted gate cost.
* `Cslib.Circuits.Boolean.cost_program_bitonicSortTraceCircuit_eq`: retaining controls adds
  no gates at nonzero record width, under arbitrary gate weights.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968].
* Adapted from MassProduction/SortingNetwork.lean and MassProduction/SortingCorrectness.lean in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction].
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

namespace bitonicLayerCircuit

/-- Read a comparison's two records from the two halves. -/
def pairInput {n r : ℕ} (j : Fin n) : Fin (r + r) → Fin ((n + n) * r) :=
  Fin.addCases (fun b => finProdFinEquiv (Fin.castAdd n j, b))
    (fun b => finProdFinEquiv (Fin.natAdd n j, b))

/-- Gather corresponding records into adjacent pairs. -/
def gather (n r : ℕ) : Fin (n * (r + r)) → Fin ((n + n) * r) :=
  fun i => pairInput (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Scatter the compared pairs back into the two record halves. -/
def scatter (n r : ℕ) : Fin ((n + n) * r) → Fin (n * (r + r)) :=
  fun i =>
    let jb := finProdFinEquiv.symm i
    Fin.addCases (fun j => finProdFinEquiv (j, Fin.castAdd r jb.2))
      (fun j => finProdFinEquiv (j, Fin.natAdd r jb.2)) jb.1

end bitonicLayerCircuit

open bitonicLayerCircuit

/-- Gather reads corresponding records from the two halves without changing their bits. -/
private theorem bitonicLayerCircuit.gather_pair {n r : ℕ} (x : BitString ((n + n) * r))
    (j : Fin n) :
    BitString.block (x ∘ gather n r) j =
      Fin.append (BitString.block x (Fin.castAdd n j))
        (BitString.block x (Fin.natAdd n j)) := by
  funext b
  cases b using Fin.addCases <;>
    simp [BitString.block, gather, pairInput, -Fin.natAdd_eq_addNat]

namespace bitonicMergeCircuit

/-- Select the first half of a flat record array. -/
def firstHalf (n r : ℕ) : Fin (n * r) → Fin ((n + n) * r) :=
  fun i => finProdFinEquiv (Fin.castAdd n (finProdFinEquiv.symm i).1,
    (finProdFinEquiv.symm i).2)

/-- Select the second half of a flat record array. -/
def secondHalf (n r : ℕ) : Fin (n * r) → Fin ((n + n) * r) :=
  fun i => finProdFinEquiv (Fin.natAdd n (finProdFinEquiv.symm i).1,
    (finProdFinEquiv.symm i).2)

/-- The first half uses the original flat bit indices. -/
theorem firstHalf_val (n r : ℕ) (i : Fin (n * r)) : (firstHalf n r i).val = i.val := by
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp [firstHalf, finProdFinEquiv_apply_val]

/-- The second half starts exactly one block of records later. -/
theorem secondHalf_val (n r : ℕ) (i : Fin (n * r)) : (secondHalf n r i).val = n * r + i.val := by
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp [secondHalf, finProdFinEquiv_apply_val, Nat.mul_add, Nat.mul_comm, Nat.add_comm,
    Nat.add_left_comm]

end bitonicMergeCircuit

open bitonicMergeCircuit

/-- The first flat input block is the first half of the record array. -/
private theorem bitonicMergeCircuit.records_firstHalf {n r : ℕ} (x : BitString ((n + n) * r)) :
    BitString.block (x ∘ firstHalf n r) = BitString.block x ∘ Fin.castAdd n := by
  funext j b
  simp only [firstHalf, BitString.block, Function.comp_apply, Equiv.symm_apply_apply]

/-- The second flat input block is the second half of the record array. -/
private theorem bitonicMergeCircuit.records_secondHalf {n r : ℕ} (x : BitString ((n + n) * r)) :
    BitString.block (x ∘ secondHalf n r) = BitString.block x ∘ Fin.natAdd n := by
  funext j b
  simp only [secondHalf, BitString.block, Function.comp_apply, Equiv.symm_apply_apply]

namespace bitonicSortTraceCircuit

/-- Flatten a finite array of equal-width records: the inverse of cutting into blocks,
`BitString.blocksEquiv.symm`. -/
abbrev flatten {n r : ℕ} (x : Fin n → BitString r) : BitString (n * r) :=
  BitString.blocksEquiv.symm x

/-- The controls retain both a decision and its complement. -/
def controls {t n r : ℕ} (x : BitString (t * 2 + n * r)) : Fin t → BitString 2 :=
  BitString.block (x ∘ Fin.castAdd (n * r))

/-- The payload records following the controls. -/
def records {t n r : ℕ} (x : BitString (t * 2 + n * r)) : Fin n → BitString r :=
  BitString.block (x ∘ Fin.natAdd (t * 2))

/-- Encode control pairs followed by records. -/
def pack {t n r : ℕ} (c : Fin t → BitString 2) (x : Fin n → BitString r) :
    BitString (t * 2 + n * r) :=
  Fin.append (flatten c) (flatten x)

/-- Reading the controls of `pack c x` recovers `c`. -/
@[simp] theorem controls_pack {t n r : ℕ} (c : Fin t → BitString 2)
    (x : Fin n → BitString r) : controls (pack c x) = c := by
  simp only [controls, pack, Fin.append_comp_castAdd, BitString.block_blocksEquiv_symm]

/-- Reading the records of `pack c x` recovers `x`. -/
@[simp] theorem records_pack {t n r : ℕ} (c : Fin t → BitString 2)
    (x : Fin n → BitString r) : records (pack c x) = x := by
  simp only [records, pack, Fin.append_comp_natAdd, BitString.block_blocksEquiv_symm]

/-- Restricting `pack c x` to the suffix past the control wires yields `flatten x`. -/
@[simp] theorem pack_comp_natAdd {t n r : ℕ} (c : Fin t → BitString 2)
    (x : Fin n → BitString r) : pack c x ∘ Fin.natAdd (t * 2) = flatten x :=
  Fin.append_comp_natAdd _ _

/-- Apply a circuit to the payload while retaining every control pair by free wiring. -/
theorem eval_parallel_pack {t n m r v : ℕ}
    (f : Circuit signature (n * r) (m * v)) (c : Fin t → BitString 2)
    (x : Fin n → BitString r) :
    ((Circuit.id signature (t * 2)).parallel f).eval interpretation (pack c x) =
      pack c (BitString.block (f.eval interpretation (flatten x))) := by
  simp only [Circuit.eval_parallel, Circuit.id, Circuit.eval_wiring, Function.comp_id,
    pack, Fin.append_comp_castAdd, Fin.append_comp_natAdd, BitString.blocksEquiv_symm_block]

/-- Control pairs and payload records determine the complete wire assignment. -/
theorem ext {t n r : ℕ} {x y : BitString (t * 2 + n * r)}
    (hc : controls x = controls y) (hd : records x = records y) : x = y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  exacts [congrFun (congrFun hc j) b, congrFun (congrFun hd j) b]

/-- The explicit numbering of control-pair and record coordinates. -/
def layout (t n r : ℕ) : (Fin t × Fin 2) ⊕ (Fin n × Fin r) ≃
    Fin (t * 2 + n * r) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- The output wiring of `bitonicSortTraceCircuit.collect`: both controls, then both record
arrays. -/
def collectWiring (a b n m r : ℕ) :
    Fin ((a + b) * 2 + (n + m) * r) → Fin (a * 2 + n * r + (b * 2 + m * r)) :=
  let src := ((layout a n r).sumCongr (layout b m r)).trans finSumFinEquiv
  let dst := ((finSumFinEquiv.prodCongr (Equiv.refl _)).sumCongr
    (finSumFinEquiv.prodCongr (Equiv.refl _))).trans (layout (a + b) (n + m) r)
  let perm := ((Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 2)).sumCongr
    (Equiv.sumProdDistrib (Fin n) (Fin m) (Fin r))).trans (Equiv.sumSumSumComm _ _ _ _)
  src ∘ perm ∘ dst.symm

/-- Collect two circuits' controls before their concatenated record outputs. -/
def collect {input a b n m r : ℕ}
    (left : Circuit signature input (a * 2 + n * r))
    (right : Circuit signature input (b * 2 + m * r)) :
    Circuit signature input ((a + b) * 2 + (n + m) * r) :=
  (Circuit.wiring signature (collectWiring a b n m r)).comp (left.append right)

private theorem controls_collect {input a b n m r : ℕ}
    (left : Circuit signature input (a * 2 + n * r))
    (right : Circuit signature input (b * 2 + m * r)) (x : BitString input) :
    controls ((collect left right).eval interpretation x) =
      Fin.append (controls (left.eval interpretation x))
        (controls (right.eval interpretation x)) := by
  funext j bit
  cases j using Fin.addCases <;>
    simp [circuit_simps, controls, collect, collectWiring, layout, BitString.block,
      Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]

private theorem records_collect {input a b n m r : ℕ}
    (left : Circuit signature input (a * 2 + n * r))
    (right : Circuit signature input (b * 2 + m * r)) (x : BitString input) :
    records ((collect left right).eval interpretation x) =
      Fin.append (records (left.eval interpretation x))
        (records (right.eval interpretation x)) := by
  funext j bit
  cases j using Fin.addCases <;>
    simp [circuit_simps, records, collect, collectWiring, layout, BitString.block,
      Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]

private theorem cost_collect {input a b n m r : ℕ}
    (left : Circuit signature input (a * 2 + n * r))
    (right : Circuit signature input (b * 2 + m * r)) (cost : signature.Op → ℕ) :
    (collect left right).program.cost cost = left.program.cost cost + right.program.cost cost := by
  simp only [circuit_simps, collect, Nat.add_zero]

/-- The output wiring of `bitonicSortTraceCircuit.chain`: retained controls, new controls, then
the records. -/
def chainWiring (a b m r : ℕ) : Fin ((a + b) * 2 + m * r) → Fin (a * 2 + (b * 2 + m * r)) :=
  let src := (finProdFinEquiv.sumCongr (layout b m r)).trans finSumFinEquiv
  let dst := ((finSumFinEquiv.prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _)).trans
    (layout (a + b) m r)
  let perm := ((Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 2)).sumCongr (Equiv.refl _)).trans
    (Equiv.sumAssoc _ _ _)
  src ∘ perm ∘ dst.symm

/-- Preserve the first controls while executing the second circuit on its payload. -/
def chain {input a b n m r : ℕ}
    (first : Circuit signature input (a * 2 + n * r))
    (second : Circuit signature (n * r) (b * 2 + m * r)) :
    Circuit signature input ((a + b) * 2 + m * r) :=
  (Circuit.wiring signature (chainWiring a b m r)).comp
    (((Circuit.id signature (a * 2)).parallel second).comp first)

private theorem controls_chain {input a b n m r : ℕ}
    (first : Circuit signature input (a * 2 + n * r))
    (second : Circuit signature (n * r) (b * 2 + m * r)) (x : BitString input) :
    controls ((chain first second).eval interpretation x) =
      Fin.append (controls (first.eval interpretation x))
        (controls (second.eval interpretation
          (first.eval interpretation x ∘ Fin.natAdd (a * 2)))) := by
  funext j bit
  cases j using Fin.addCases <;>
    simp [circuit_simps, controls, chain, chainWiring, layout, BitString.block,
      -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]

private theorem records_chain {input a b n m r : ℕ}
    (first : Circuit signature input (a * 2 + n * r))
    (second : Circuit signature (n * r) (b * 2 + m * r)) (x : BitString input) :
    records ((chain first second).eval interpretation x) =
      records (second.eval interpretation (first.eval interpretation x ∘ Fin.natAdd (a * 2))) := by
  funext j bit
  simp [circuit_simps, records, chain, chainWiring, layout, BitString.block,
    -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]

private theorem cost_chain {input a b n m r : ℕ}
    (first : Circuit signature input (a * 2 + n * r))
    (second : Circuit signature (n * r) (b * 2 + m * r)) (cost : signature.Op → ℕ) :
    (chain first second).program.cost cost =
      first.program.cost cost + second.program.cost cost := by
  simp only [circuit_simps, chain, Circuit.cost_program_parallel, Nat.zero_add, Nat.add_zero]

private theorem eval_collect {input a b n m r : ℕ}
    (left : Circuit signature input (a * 2 + n * r))
    (right : Circuit signature input (b * 2 + m * r)) (x : BitString input) :
    (collect left right).eval interpretation x =
      pack (Fin.append (controls (left.eval interpretation x))
        (controls (right.eval interpretation x)))
        (Fin.append (records (left.eval interpretation x))
          (records (right.eval interpretation x))) := by
  apply ext <;> simp only [controls_collect, records_collect, controls_pack, records_pack]

private theorem eval_chain {input a b n m r : ℕ}
    (first : Circuit signature input (a * 2 + n * r))
    (second : Circuit signature (n * r) (b * 2 + m * r))
    (x : BitString input) (c : Fin a → BitString 2) (y : Fin n → BitString r)
    (h : first.eval interpretation x = pack c y) :
    (chain first second).eval interpretation x =
      pack (Fin.append c (controls (second.eval interpretation (flatten y))))
        (records (second.eval interpretation (flatten y))) := by
  apply ext <;>
    simp only [controls_chain, records_chain, controls_pack, records_pack, h, pack_comp_natAdd]

/-- Pair each decision with its complement. -/
def pairs {n : ℕ} (flags : BitString n) : Fin n → BitString 2 :=
  fun i => ![flags i, !flags i]

private theorem pairs_append {n m : ℕ} (x : BitString n) (y : BitString m) :
    pairs (Fin.append x y) = Fin.append (pairs x) (pairs y) := by
  funext i b
  cases i using Fin.addCases <;> simp only [pairs, Fin.append_left, Fin.append_right]

/-- Descending compare-exchange reverses both the payload and the two control wires. -/
def pair {r : ℕ} (flag : Circuit signature (r + r) 1) (ascending : Bool) :
    Circuit signature (r + r) (2 + (r + r)) :=
  if ascending then compareSwapCircuit.record flag else
    (Circuit.wiring signature (Fin.addCases
      (Fin.castAdd (r + r) ∘ Fin.rev)
      (Fin.natAdd 2 ∘ compareSwapCircuit.swapInput r))).comp
        (compareSwapCircuit.record flag)

private theorem eval_pair {r : ℕ} (flag : Circuit signature (r + r) 1) (ascending : Bool)
    (x y : BitString r) :
    (pair flag ascending).eval interpretation (Fin.append x y) =
      let b := if ascending then flag.eval interpretation (Fin.append x y) 0
        else !flag.eval interpretation (Fin.append x y) 0
      Fin.append ![b, !b] (if b then Fin.append y x else Fin.append x y) := by
  cases ascending <;> cases h : flag.eval interpretation (Fin.append x y) 0 <;>
    funext i
  all_goals
    cases i using Fin.addCases with
    | left i =>
      fin_cases i <;> simp [pair, compareSwapCircuit.eval_record, h]
    | right i =>
      cases i using Fin.addCases <;>
        simp [pair, compareSwapCircuit.eval_record, h, compareSwapCircuit.swapInput,
          -Fin.natAdd_eq_addNat]

private theorem cost_pair {r : ℕ} (flag : Circuit signature (r + r) 1) (ascending : Bool)
    (cost : signature.Op → ℕ) :
    (pair flag ascending).program.cost cost =
      (compareSwapCircuit.record flag).program.cost cost := by
  cases ascending
  · rw [pair, ite_eq_right Bool.false_ne_true, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, Nat.add_zero]
  · rfl

/-- The output wiring of `bitonicSortTraceCircuit.layer`: controls, then scattered records. -/
def layerScatter (n r : ℕ) : Fin (n * 2 + (n + n) * r) → Fin (n * (2 + (r + r))) :=
  Fin.addCases
    (fun i =>
      let jb := finProdFinEquiv.symm i
      finProdFinEquiv (jb.1, Fin.castAdd (r + r) jb.2))
    (fun i =>
      let jb := finProdFinEquiv.symm i
      Fin.addCases
        (fun j => finProdFinEquiv (j, Fin.natAdd 2 (Fin.castAdd r jb.2)))
        (fun j => finProdFinEquiv (j, Fin.natAdd 2 (Fin.natAdd r jb.2))) jb.1)

/-- The comparator (compare-exchange element) that `layer` replicates: `pair` with the flag that
the second record's key is lexicographically smaller than the first's. -/
def comparator {k r : ℕ} (key : Fin k → Fin r) (ascending : Bool) :
    Circuit signature (r + r) (2 + (r + r)) :=
  pair (Formula.lexLt (Fin.natAdd r ∘ key) (Fin.castAdd r ∘ key)).toCircuit ascending

/-- Compare a layer and retain all of its controls before the payload. -/
def layer {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (ascending : Bool) :
    Circuit signature ((n + n) * r) (n * 2 + (n + n) * r) :=
  (Circuit.wiring signature (layerScatter n r)).comp
    (((comparator key ascending).replicate n).comp
      (Circuit.wiring signature (bitonicLayerCircuit.gather n r)))

private theorem flag_eq_decide {k r : ℕ} (key : Fin k → Fin r) (x y : BitString r)
    [Decidable (toLex (y ∘ key) < toLex (x ∘ key))] :
    (Formula.lexLt (Fin.natAdd r ∘ key) (Fin.castAdd r ∘ key)).toCircuit.eval interpretation
      (Fin.append x y) 0 = decide (toLex (y ∘ key) < toLex (x ∘ key)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Formula.eval_toCircuit, Formula.eval_lexLt_iff, Function.comp_def,
    Fin.append_left, Fin.append_right, decide_eq_true_eq]

private theorem eval_layer {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (ascending : Bool)
    (x : BitString ((n + n) * r)) :
    (layer key n ascending).eval interpretation x =
      pack (pairs (BitonicSort.layerFlags (fun row : BitString r => toLex (row ∘ key))
        ascending (BitString.block x)))
        (BitonicSort.compareLayer (fun row : BitString r => toLex (row ∘ key))
          ascending (BitString.block x)) := by
  classical
  apply ext
  · rw [controls_pack]
    funext j bit
    simp only [circuit_simps, controls, layer, comparator, layerScatter, BitString.block,
      Fin.addCases_left, Equiv.symm_apply_apply, Circuit.eval_replicate_apply,
      bitonicLayerCircuit.gather_pair, eval_pair, flag_eq_decide, pairs, BitonicSort.layerFlags]
    cases ascending <;>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_not, Bool.not_not] <;>
      congr 2 <;> first
      | exact Bool.decide_congr Iff.rfl
      | exact congrArg Bool.not (Bool.decide_congr Iff.rfl)
  · rw [records_pack]
    funext j bit
    cases j using Fin.addCases <;>
      simp only [circuit_simps, records, layer, comparator, layerScatter, BitString.block,
        Fin.addCases_right, Fin.addCases_left, Equiv.symm_apply_apply, Circuit.eval_replicate_apply,
        bitonicLayerCircuit.gather_pair, eval_pair, flag_eq_decide, BitonicSort.compareLayer,
        BitonicSort.compareLayer.source]
    all_goals
      cases ascending <;>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not] <;>
        split_ifs <;>
        simp_all only [Fin.append_left, Fin.append_right, BitString.block] <;>
        contradiction

private theorem cost_layer {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (ascending : Bool)
    (cost : signature.Op → ℕ) :
    (layer key n ascending).program.cost cost = n * (comparator key true).program.cost cost := by
  simp only [circuit_simps, layer, comparator, Circuit.cost_program_replicate, cost_pair,
    Nat.zero_add, Nat.add_zero]

/-- Run one traced circuit on each half of a record array. -/
def halves {a b n r : ℕ} (left : Circuit signature (n * r) (a * 2 + n * r))
    (right : Circuit signature (n * r) (b * 2 + n * r)) :
    Circuit signature ((n + n) * r) ((a + b) * 2 + (n + n) * r) :=
  collect (left.comp (Circuit.wiring signature (bitonicMergeCircuit.firstHalf n r)))
    (right.comp (Circuit.wiring signature (bitonicMergeCircuit.secondHalf n r)))

private theorem eval_halves {a b n r : ℕ} (left : Circuit signature (n * r) (a * 2 + n * r))
    (right : Circuit signature (n * r) (b * 2 + n * r)) (x : BitString ((n + n) * r)) :
    (halves left right).eval interpretation x =
      pack (Fin.append
        (controls (left.eval interpretation (x ∘ bitonicMergeCircuit.firstHalf n r)))
        (controls (right.eval interpretation (x ∘ bitonicMergeCircuit.secondHalf n r))))
        (Fin.append
          (records (left.eval interpretation (x ∘ bitonicMergeCircuit.firstHalf n r)))
          (records (right.eval interpretation (x ∘ bitonicMergeCircuit.secondHalf n r)))) := by
  simp only [circuit_simps, halves, eval_collect]

private theorem cost_halves {a b n r : ℕ} (left : Circuit signature (n * r) (a * 2 + n * r))
    (right : Circuit signature (n * r) (b * 2 + n * r)) (cost : signature.Op → ℕ) :
    (halves left right).program.cost cost = left.program.cost cost + right.program.cost cost := by
  simp only [circuit_simps, halves, cost_collect, Nat.zero_add]

end bitonicSortTraceCircuit

open bitonicSortTraceCircuit
open BitonicSort (arity mergeTraceSize sortTraceSize)

/-- Bitonic merge, retaining comparison decisions before the merged records. -/
def bitonicMergeTraceCircuit {k r : ℕ} (key : Fin k → Fin r) : (d : ℕ) → Bool →
    Circuit signature (arity d * r) (mergeTraceSize d * 2 + arity d * r)
  | 0, _ => Circuit.wiring signature (Fin.addCases Fin.elim0 id)
  | d + 1, ascending =>
    chain (layer key (arity d) ascending)
      (halves (bitonicMergeTraceCircuit key d ascending) (bitonicMergeTraceCircuit key d ascending))

/-- Bitonic sorting, retaining comparison decisions before the sorted records. -/
def bitonicSortTraceCircuit {k r : ℕ} (key : Fin k → Fin r) : (d : ℕ) → Bool →
    Circuit signature (arity d * r) (sortTraceSize d * 2 + arity d * r)
  | 0, _ => Circuit.wiring signature (Fin.addCases Fin.elim0 id)
  | d + 1, ascending =>
    chain (halves (bitonicSortTraceCircuit key d true) (bitonicSortTraceCircuit key d false))
      (bitonicMergeTraceCircuit key (d + 1) ascending)

/-- The forward merge exposes exactly the semantic trace and merged records. -/
theorem eval_bitonicMergeTraceCircuit {k r : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (ascending : Bool) (x : BitString (arity d * r)) :
    (bitonicMergeTraceCircuit key d ascending).eval interpretation x =
      pack (pairs (BitonicSort.mergeTrace (fun row : BitString r => toLex (row ∘ key))
        d ascending (BitString.block x)))
        (BitonicSort.merge (fun row : BitString r => toLex (row ∘ key))
          d ascending (BitString.block x)) := by
  induction d with
  | zero =>
    dsimp only [bitonicMergeTraceCircuit, mergeTraceSize, BitonicSort.merge, BitonicSort.mergeTrace]
    refine funext (Fin.addCases (fun i => i.elim0) fun i => ?_)
    simp only [Circuit.eval_wiring, Function.comp_apply, Fin.addCases_right, pack, Fin.append_right,
      BitString.blocksEquiv_symm_apply, BitString.block, Prod.mk.eta,
      Equiv.apply_symm_apply, id_eq]
  | succ d ih =>
    dsimp only [bitonicMergeTraceCircuit, mergeTraceSize, arity,
      BitonicSort.mergeTrace, BitonicSort.merge] at x ⊢
    rw [eval_chain _ _ _ _ _ (eval_layer key (arity d) ascending x), eval_halves]
    simp only [ih, controls_pack, records_pack, bitonicMergeCircuit.records_firstHalf,
      bitonicMergeCircuit.records_secondHalf, BitString.block_blocksEquiv_symm, pairs_append]

/-- The forward sorter exposes exactly the semantic trace and sorted records. -/
theorem eval_bitonicSortTraceCircuit {k r : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (ascending : Bool) (x : BitString (arity d * r)) :
    (bitonicSortTraceCircuit key d ascending).eval interpretation x =
      pack (pairs (BitonicSort.sortTrace (fun row : BitString r => toLex (row ∘ key))
        d ascending (BitString.block x)))
        (BitonicSort.sort (fun row : BitString r => toLex (row ∘ key))
          d ascending (BitString.block x)) := by
  induction d generalizing ascending with
  | zero =>
    dsimp only [bitonicSortTraceCircuit, sortTraceSize, BitonicSort.sort, BitonicSort.sortTrace]
    refine funext (Fin.addCases (fun i => i.elim0) fun i => ?_)
    simp only [Circuit.eval_wiring, Function.comp_apply, Fin.addCases_right, pack, Fin.append_right,
      BitString.blocksEquiv_symm_apply, BitString.block, Prod.mk.eta,
      Equiv.apply_symm_apply, id_eq]
  | succ d ih =>
    let L := (bitonicSortTraceCircuit key d true).eval interpretation
      (x ∘ bitonicMergeCircuit.firstHalf (arity d) r)
    let R := (bitonicSortTraceCircuit key d false).eval interpretation
      (x ∘ bitonicMergeCircuit.secondHalf (arity d) r)
    let M := (bitonicMergeTraceCircuit key (d + 1) ascending).eval interpretation
      (flatten (Fin.append (records L) (records R)))
    have hch : (bitonicSortTraceCircuit key (d + 1) ascending).eval interpretation x =
        pack (Fin.append (Fin.append (controls L) (controls R)) (controls M)) (records M) :=
      eval_chain (halves _ _) (bitonicMergeTraceCircuit key (d + 1) ascending) x _ _
        (eval_halves _ _ x)
    refine hch.trans ?_
    dsimp only [M, L, R]
    rw [eval_bitonicMergeTraceCircuit, controls_pack, records_pack]
    dsimp only [arity, sortTraceSize, BitonicSort.sortTrace, BitonicSort.sort] at x ⊢
    simp only [ih, controls_pack, records_pack, bitonicMergeCircuit.records_firstHalf,
      bitonicMergeCircuit.records_secondHalf, flatten, BitString.block_blocksEquiv_symm,
      pairs_append]

/-- A traced merge computes each comparator once, retaining its existing control pair. -/
private theorem cost_program_bitonicMergeTraceCircuit {k r : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (ascending : Bool) (cost : signature.Op → ℕ) :
    (bitonicMergeTraceCircuit key d ascending).program.cost cost = mergeTraceSize d *
      (compareSwapCircuit.record
        (Formula.lexLt (Fin.natAdd r ∘ key) (Fin.castAdd r ∘ key)).toCircuit).program.cost
          cost := by
  induction d with
  | zero => simp [bitonicMergeTraceCircuit, mergeTraceSize]
  | succ d ih =>
    dsimp only [bitonicMergeTraceCircuit, mergeTraceSize, arity]
    rw [cost_chain, cost_layer, cost_halves, ih]
    simp only [comparator, cost_pair]
    ring

/-- A traced sort computes each comparator once, retaining its existing control pair. -/
theorem cost_program_bitonicSortTraceCircuit {k r : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (ascending : Bool) (cost : signature.Op → ℕ) :
    (bitonicSortTraceCircuit key d ascending).program.cost cost = sortTraceSize d *
      (compareSwapCircuit.record
        (Formula.lexLt (Fin.natAdd r ∘ key) (Fin.castAdd r ∘ key)).toCircuit).program.cost
          cost := by
  induction d generalizing ascending with
  | zero => simp [bitonicSortTraceCircuit, sortTraceSize]
  | succ d ih =>
    have hch : (bitonicSortTraceCircuit key (d + 1) ascending).program.cost cost =
        (halves (bitonicSortTraceCircuit key d true)
          (bitonicSortTraceCircuit key d false)).program.cost cost +
        (bitonicMergeTraceCircuit key (d + 1) ascending).program.cost cost :=
      cost_chain _ (bitonicMergeTraceCircuit key (d + 1) ascending) cost
    rw [hch, cost_halves, ih, ih, cost_program_bitonicMergeTraceCircuit, sortTraceSize]
    ring

/-- Compare corresponding records, discarding the saved controls. Empty records use no gates. -/
def bitonicLayerCircuit {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (ascending : Bool) :
    Circuit signature ((n + n) * r) ((n + n) * r) :=
  if r = 0 then Circuit.id signature _ else
    (Circuit.wiring signature (Fin.natAdd (n * 2))).comp (layer key n ascending)

/-- Merge a bitonic array by selecting its traced merge's record outputs. -/
def bitonicMergeCircuit {k r : ℕ} (key : Fin k → Fin r) (depth : ℕ) (ascending : Bool) :
    Circuit signature (arity depth * r) (arity depth * r) :=
  if r = 0 then Circuit.id signature _ else
    (Circuit.wiring signature (Fin.natAdd (mergeTraceSize depth * 2))).comp
      (bitonicMergeTraceCircuit key depth ascending)

/-- Sort complete records, retaining the traced construction's sharing internally. -/
def bitonicSortCircuit {k r : ℕ} (key : Fin k → Fin r) (depth : ℕ) (ascending : Bool) :
    Circuit signature (arity depth * r) (arity depth * r) :=
  if r = 0 then Circuit.id signature _ else
    (Circuit.wiring signature (Fin.natAdd (sortTraceSize depth * 2))).comp
      (bitonicSortTraceCircuit key depth ascending)

/-- Reading complete output records agrees with the generic bitonic comparison layer. -/
theorem eval_bitonicLayerCircuit {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (ascending : Bool)
    (x : BitString ((n + n) * r)) :
    BitString.block ((bitonicLayerCircuit key n ascending).eval interpretation x) =
      BitonicSort.compareLayer (fun record : BitString r => toLex (record ∘ key)) ascending
        (BitString.block x) := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact funext fun _ => funext fun i => Fin.elim0 i
  · rw [bitonicLayerCircuit, ite_eq_right hr, Circuit.eval_comp, Circuit.eval_wiring, eval_layer]
    exact records_pack _ _

/-- The native circuit realizes bitonic merge on complete records. -/
theorem eval_bitonicMergeCircuit {k r : ℕ} (key : Fin k → Fin r) (depth : ℕ)
    (ascending : Bool) (x : BitString (BitonicSort.arity depth * r)) :
    BitString.block ((bitonicMergeCircuit key depth ascending).eval interpretation x) =
      BitonicSort.merge (fun record : BitString r => toLex (record ∘ key)) depth ascending
        (BitString.block x) := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact funext fun _ => funext fun i => Fin.elim0 i
  · rw [bitonicMergeCircuit, ite_eq_right hr, Circuit.eval_comp, Circuit.eval_wiring,
      eval_bitonicMergeTraceCircuit, pack_comp_natAdd, BitString.block_blocksEquiv_symm]

/-- The native circuit realizes Batcher sorting on complete records. -/
theorem eval_bitonicSortCircuit {k r : ℕ} (key : Fin k → Fin r) (depth : ℕ)
    (ascending : Bool) (x : BitString (BitonicSort.arity depth * r)) :
    BitString.block ((bitonicSortCircuit key depth ascending).eval interpretation x) =
      BitonicSort.sort (fun record : BitString r => toLex (record ∘ key)) depth ascending
        (BitString.block x) := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact funext fun _ => funext fun i => Fin.elim0 i
  · rw [bitonicSortCircuit, ite_eq_right hr, Circuit.eval_comp, Circuit.eval_wiring,
      eval_bitonicSortTraceCircuit, pack_comp_natAdd, BitString.block_blocksEquiv_symm]

/-- The output keys of ascending sorting are nondecreasing. -/
theorem monotone_bitonicSortCircuit {k r : ℕ} (key : Fin k → Fin r) (depth : ℕ)
    (x : BitString (BitonicSort.arity depth * r)) :
    Monotone (fun j => toLex (BitString.block
      ((bitonicSortCircuit key depth true).eval interpretation x) j ∘ key)) := by
  rw [eval_bitonicSortCircuit]
  exact BitonicSort.monotone_sort (fun record : BitString r => toLex (record ∘ key)) depth _

/-- The output keys of descending sorting are nonincreasing. -/
theorem antitone_bitonicSortCircuit {k r : ℕ} (key : Fin k → Fin r) (depth : ℕ)
    (x : BitString (BitonicSort.arity depth * r)) :
    Antitone (fun j => toLex (BitString.block
      ((bitonicSortCircuit key depth false).eval interpretation x) j ∘ key)) := by
  rw [eval_bitonicSortCircuit]
  exact BitonicSort.antitone_sort (fun record : BitString r => toLex (record ∘ key)) depth _

/-- Sorting preserves the multiset of complete input records, including payload and duplicates. -/
theorem bitonicSortCircuit_perm {k r : ℕ} (key : Fin k → Fin r) (depth : ℕ)
    (ascending : Bool) (x : BitString (BitonicSort.arity depth * r)) :
    (List.ofFn (BitString.block
      ((bitonicSortCircuit key depth ascending).eval interpretation x))).Perm
        (List.ofFn (BitString.block x)) := by
  rw [eval_bitonicSortCircuit]
  exact BitonicSort.sort_perm _ _ _ _

/-- A layer uses `n` copies of the comparator under any assignment of gate costs. -/
theorem cost_program_bitonicLayerCircuit {k r : ℕ} (key : Fin k → Fin r) (n : ℕ)
    (ascending : Bool) (cost : signature.Op → ℕ) :
    (bitonicLayerCircuit key n ascending).program.cost cost =
      n * (compareSwapCircuit key).program.cost cost := by
  rcases Decidable.eq_or_ne r 0 with rfl | hr
  · simp [bitonicLayerCircuit, compareSwapCircuit, Circuit.id]
  · rw [bitonicLayerCircuit, ite_eq_right hr, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, Nat.add_zero, cost_layer, comparator, cost_pair,
      compareSwapCircuit.cost_record_eq_exchange, compareSwapCircuit, ite_eq_right hr]

/-- Exact merge cost: `depth * 2^depth / 2` comparisons, stated without natural division. -/
theorem two_mul_cost_program_bitonicMergeCircuit {k r : ℕ} (key : Fin k → Fin r)
    (depth : ℕ) (ascending : Bool) (cost : signature.Op → ℕ) :
    2 * (bitonicMergeCircuit key depth ascending).program.cost cost =
      depth * 2 ^ depth * (compareSwapCircuit key).program.cost cost := by
  rcases Decidable.eq_or_ne r 0 with rfl | hr
  · simp [bitonicMergeCircuit, compareSwapCircuit, Circuit.id]
  · rw [bitonicMergeCircuit, ite_eq_right hr, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, Nat.add_zero, cost_program_bitonicMergeTraceCircuit,
      ← Nat.mul_assoc, BitonicSort.two_mul_mergeTraceSize,
      compareSwapCircuit.cost_record_eq_exchange, compareSwapCircuit, ite_eq_right hr]

/-- Exact sorting cost: `depth * (depth + 1) * 2^depth / 4` comparisons. The identity includes
depth zero, empty keys, empty records, and arbitrary gate costs. -/
theorem four_mul_cost_program_bitonicSortCircuit {k r : ℕ} (key : Fin k → Fin r)
    (depth : ℕ) (ascending : Bool) (cost : signature.Op → ℕ) :
    4 * (bitonicSortCircuit key depth ascending).program.cost cost =
      depth * (depth + 1) * 2 ^ depth * (compareSwapCircuit key).program.cost cost := by
  rcases Decidable.eq_or_ne r 0 with rfl | hr
  · simp [bitonicSortCircuit, compareSwapCircuit, Circuit.id]
  · rw [bitonicSortCircuit, ite_eq_right hr, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, Nat.add_zero, cost_program_bitonicSortTraceCircuit,
      ← Nat.mul_assoc, BitonicSort.four_mul_sortTraceSize,
      compareSwapCircuit.cost_record_eq_exchange, compareSwapCircuit, ite_eq_right hr]

/-- Each of the `n` comparisons is charged once, including constants and negations. -/
@[simp] theorem size_bitonicLayerCircuit {k r : ℕ} (key : Fin k → Fin r) (n : ℕ)
    (ascending : Bool) :
    (bitonicLayerCircuit key n ascending).size = n * (compareSwapCircuit key).size := by
  simpa only [Program.cost_const, one_mul] using
    cost_program_bitonicLayerCircuit key n ascending (fun _ => 1)

/-- Exact total gate count, including constants and negations. -/
theorem four_mul_size_bitonicSortCircuit {k r : ℕ} (key : Fin k → Fin r) (depth : ℕ)
    (ascending : Bool) :
    4 * (bitonicSortCircuit key depth ascending).size =
      depth * (depth + 1) * 2 ^ depth * (if r = 0 then 0 else 6 * k + 6 * r + 2) := by
  simpa only [Program.cost_const, one_mul, size_compareSwapCircuit] using
    four_mul_cost_program_bitonicSortCircuit key depth ascending (fun _ => 1)

/-- Retaining the trace adds no gates to ordinary sorting when records are nonempty. -/
theorem cost_program_bitonicSortTraceCircuit_eq {k r : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (ascending : Bool) (hr : r ≠ 0) (cost : signature.Op → ℕ) :
    (bitonicSortTraceCircuit key d ascending).program.cost cost =
      (bitonicSortCircuit key d ascending).program.cost cost := by
  rw [bitonicSortCircuit, ite_eq_right hr, Circuit.cost_program_comp,
    Circuit.cost_program_wiring, Nat.add_zero]

/-- Exact gate count, including the comparison constant and shared negation at empty width. -/
theorem size_bitonicSortTraceCircuit {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) (ascending : Bool) :
    (bitonicSortTraceCircuit key d ascending).size = sortTraceSize d * (6 * k + 6 * r + 2) := by
  have h := cost_program_bitonicSortTraceCircuit key d ascending (fun _ => 1)
  rw [compareSwapCircuit.cost_record] at h
  simp only [Program.cost_const, one_mul, Formula.size_toCircuit, Formula.size_lexLt] at h
  exact h.trans (by ring)

end Cslib.Circuits.Boolean
