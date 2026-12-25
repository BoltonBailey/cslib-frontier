/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer

/-!
# Output and argument wires of compare-exchange codes

A circuit `Dag` stores the comparator of a traced bitonic sort, and the switch of its reverse,
as leaves holding their serialized codes. Bounds on the searches `Dag.outPreimagesDesc` and
`Dag.argPrevDesc` at such a leaf need three facts about its code: every output wire is a gate
wire rather than an input, no two outputs coincide, and a gate reads each input wire. This file
computes the codes and proves the first two facts for both leaves and the third for the
comparator. The comparator reads some wire even on empty records, through the negation of its
flag.

The switch has one three-gate selector per output bit, and its outputs are the last gates of
the selectors. The comparator is `bitonicSortTraceCircuit.pair` applied to a lexicographic
comparison flag. For any flag circuit, `pair` computes the flag and its negation, outputs both,
and feeds them with the records into the switch. In descending order it permutes the outputs of
the ascending element by a wiring, which adds no gates. The distinctness and reading facts hold
for every flag; the gate bound needs the flag's output to be a gate wire.

## Main results

* `Cslib.Circuits.Boolean.compareSwapCircuit.le_of_mem_switch_code_snd`,
  `Cslib.Circuits.Boolean.compareSwapCircuit.nodup_switch_code_snd`: the outputs of the switch
  are distinct gate wires.
* `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.nodup_pair_code_snd`: the outputs of a
  compare-exchange element are distinct, for any flag circuit.
* `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.le_of_mem_pair_code_snd`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.le_of_mem_comparator_code_snd`: they are gate
  wires when the flag's output is, in particular for the comparator.
* `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.mem_argWires_pair_code`,
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.argWires_pair_code_ne_nil`: a gate of a
  compare-exchange element reads each input wire, and some gate reads a wire.
-/

public section

namespace Cslib.Circuits.Boolean

namespace compareSwapCircuit

/-! ### The switch -/

private theorem code_and_inputs {n : ℕ} (a b : Fin n) :
    ((Formula.input a).and (Formula.input b)).toCircuit.code = ([(.and, [a.val, b.val])], [n]) := by
  rw [Formula.and, Formula.toCircuit, Circuit.code_comp, Circuit.code_oneGate, Circuit.code_pi]
  simp [Formula.toCircuit, Circuit.code_wiring, Circuit.appendCodes, Circuit.appendCode,
    Circuit.compCode, Circuit.compCodeWire, Circuit.shiftCodeWire, List.ofFn_succ, List.ofFn_zero]

private theorem code_selectBit {n : ℕ} (left right : Fin n) :
    (selectBit left right).toCircuit.code =
      ([(.and, [0, 2 + right.val]), (.and, [1, 2 + left.val]), (.or, [2 + n, 2 + n + 1])],
        [2 + n + 2]) := by
  rw [selectBit, Formula.or, Formula.toCircuit, Circuit.code_comp, Circuit.code_oneGate,
    Circuit.code_pi]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, code_and_inputs, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero,
    Fin.val_one]
  simp [Circuit.appendCodes, Circuit.appendCode, Circuit.compCode, Circuit.compCodeWire,
    Circuit.shiftCodeWire]
  omega

private theorem switch_code_eq (r : ℕ) :
    (switch r).code = Circuit.appendCodes (2 + (r + r))
      ((List.range (r + r)).map fun j =>
        if h : j < r + r then (selectBit ⟨j, h⟩ (swapInput r ⟨j, h⟩)).toCircuit.code
        else ([], [])) := by
  simp only [switch, Circuit.code_pi]
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.length_map, List.length_range] at hi
  simp [hi]

/-- Appending codes of three gates whose output is their last gate. -/
private theorem appendCodes_three_gates (n k : ℕ) (f : ℕ → List (Op × List ℕ) × List ℕ)
    (hf : ∀ j < k, (f j).1.length = 3 ∧ (f j).2 = [n + 2]) :
    (Circuit.appendCodes n ((List.range k).map f)).1.length = 3 * k ∧
      (Circuit.appendCodes n ((List.range k).map f)).2 =
        (List.range k).map fun j => n + 3 * j + 2 := by
  induction k with
  | zero => simp [Circuit.appendCodes]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih fun j hj => hf j (by omega)
    rw [List.range_succ, List.map_append, List.map_singleton,
      Circuit.appendCodes_append_singleton, List.map_append, List.map_singleton]
    simp only [Circuit.appendCode, List.length_append, List.length_map, ih1, ih2,
      (hf k (Nat.lt_succ_self k)).1, (hf k (Nat.lt_succ_self k)).2, List.map_cons, List.map_nil,
      Circuit.shiftCodeWire]
    rw [ite_eq_right (by omega)]
    exact ⟨by omega, by congr 2; omega⟩

private theorem switch_code_snd (r : ℕ) :
    (switch r).code.2 = (List.range (r + r)).map fun j => 2 + (r + r) + 3 * j + 2 := by
  rw [switch_code_eq]
  refine (appendCodes_three_gates _ _ _ fun j hj => ?_).2
  rw [dite_eq_left hj, code_selectBit]
  exact ⟨rfl, rfl⟩

/-- Every output of the switch is a gate wire. -/
theorem le_of_mem_switch_code_snd (r : ℕ) :
    ∀ w ∈ (switch r).code.2, 2 + (r + r) ≤ w := by
  intro w hw
  rw [switch_code_snd, List.mem_map] at hw
  obtain ⟨j, _, rfl⟩ := hw
  omega

/-- The outputs of the switch are distinct. -/
theorem nodup_switch_code_snd (r : ℕ) : (switch r).code.2.Nodup := by
  rw [switch_code_snd]
  exact List.nodup_range.map fun a b h => by omega

private theorem mem_argWires_switch_code (r : ℕ) {u : ℕ} (hu : u < r + r) :
    (2 + u) ∈ argWires (switch r).code := by
  rw [switch_code_eq, argWires_appendCodes, List.mem_flatMap]
  refine ⟨u, List.mem_range.2 hu, List.mem_map.2 ⟨2 + u, ?_, ?_⟩⟩
  · simp [dite_eq_left hu, code_selectBit, argWires]
  · simp [Circuit.shiftCodeWire, show 2 + u < 2 + (r + r) by omega]

/-! ### The recorded exchange -/

section Record

variable {r fout : ℕ} {flag : Circuit signature (r + r) 1}

private theorem exists_code_snd_eq (flag : Circuit signature (r + r) 1) :
    ∃ fout, flag.code.2 = [fout] :=
  List.length_eq_one_iff.mp (by simp [Circuit.code])

/-- The flag pair and the records that `record` feeds into the switch. -/
private abbrev base (flag : Circuit signature (r + r) 1) :
    List (Op × List ℕ) × List ℕ :=
  ((flagPair.comp flag).append (Circuit.id signature (r + r))).code

private theorem flagPair_code : flagPair.code = ([(.not, [0])], [0, 1]) := by
  rw [flagPair, Circuit.code_append, Circuit.id, Circuit.code_wiring, Formula.not,
    Formula.toCircuit, Circuit.code_comp, Circuit.code_oneGate, Circuit.code_pi]
  simp [Formula.toCircuit, Circuit.code_wiring, Circuit.appendCodes, Circuit.appendCode,
    Circuit.compCode, Circuit.compCodeWire, Circuit.shiftCodeWire, List.ofFn_succ,
    List.ofFn_zero]

private theorem base_code (hfout : flag.code.2 = [fout]) :
    (base flag).1.length = flag.code.1.length + 1 ∧
      (base flag).2 = [fout, r + r + flag.code.1.length] ++ List.range (r + r) := by
  have hfpCode : (flagPair.comp flag).code.1.length = flag.code.1.length + 1 ∧
      (flagPair.comp flag).code.2 = [fout, r + r + flag.code.1.length] := by
    rw [Circuit.code_comp, flagPair_code]
    simp [Circuit.compCode, Circuit.compCodeWire, hfout]
  rw [base, Circuit.code_append, Circuit.id, Circuit.code_wiring]
  simp only [Circuit.appendCode, List.length_append, List.length_map, List.length_nil,
    Nat.add_zero, hfpCode.1, hfpCode.2, true_and]
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ hi2
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, id_eq,
    Circuit.shiftCodeWire]
  rw [ite_eq_left (by simp at hi2; omega)]

/-- Where `record` sends the wires of the switch: the two controls, the records, then the gates
of the switch after those of `base`. -/
private theorem compCodeWire_base (hfout : flag.code.2 = [fout]) (v : ℕ) :
    Circuit.compCodeWire (r + r) (base flag) v =
      if v = 0 then fout else if v = 1 then r + r + flag.code.1.length
      else if v < 2 + (r + r) then v - 2
      else r + r + (base flag).1.length + (v - (2 + (r + r))) := by
  have hlen : (base flag).2.length = 2 + (r + r) := by simp [(base_code hfout).2]; omega
  unfold Circuit.compCodeWire
  rw [hlen, List.getD_eq_getElem?_getD, (base_code hfout).2]
  rcases v with _ | _ | v
  · simp
  · simp [show 1 < 2 + (r + r) by omega]
  · simp only [show v + 2 ≠ 0 by omega, show v + 2 ≠ 1 by omega, ↓reduceIte]
    split_ifs with hlt
    · simp [List.getElem?_range (show v < r + r by omega)]
    · rfl

private theorem record_code (flag : Circuit signature (r + r) 1) :
    (record flag).code = Circuit.compCode (r + r)
      (Circuit.appendCode (2 + (r + r)) ([], [0, 1]) (switch r).code) (base flag) := by
  rw [record, Circuit.code_comp, Circuit.code_append, Circuit.code_wiring_castAdd]
  rfl

private theorem record_code_snd (flag : Circuit signature (r + r) 1) :
    (record flag).code.2 = ([0, 1] ++ (switch r).code.2).map
      (Circuit.compCodeWire (r + r) (base flag)) := by
  simp [record_code, Circuit.compCode, Circuit.appendCode, Circuit.shiftCodeWire_zero]

private theorem compCodeWire_base_switch (hfout : flag.code.2 = [fout]) {v : ℕ}
    (hv : v ∈ (switch r).code.2) :
    Circuit.compCodeWire (r + r) (base flag) v =
      r + r + (base flag).1.length + (v - (2 + (r + r))) := by
  have := le_of_mem_switch_code_snd r v hv
  rw [compCodeWire_base hfout]
  split_ifs <;> omega

/-- If the flag is a gate wire, every output of `record` is a gate wire. -/
private theorem le_of_mem_record_code_snd (hflag : ∀ w ∈ flag.code.2, r + r ≤ w) :
    ∀ w ∈ (record flag).code.2, r + r ≤ w := by
  obtain ⟨fout, hfout⟩ := exists_code_snd_eq flag
  have hge := hflag fout (by simp [hfout])
  intro w hw
  simp only [record_code_snd, List.mem_map, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  obtain ⟨v, (rfl | rfl) | hv, rfl⟩ := hw
  · simp [compCodeWire_base hfout, hge]
  · simp [compCodeWire_base hfout]
  · rw [compCodeWire_base_switch hfout hv]
    omega

private theorem nodup_record_code_snd (flag : Circuit signature (r + r) 1) :
    (record flag).code.2.Nodup := by
  obtain ⟨fout, hfout⟩ := exists_code_snd_eq flag
  have hlt : fout < r + r + flag.code.1.length :=
    (codeBounded_circuit flag).2 fout (by simp [hfout])
  have hbase := (base_code hfout).1
  rw [record_code_snd, List.map_append, List.nodup_append]
  refine ⟨by simp [compCodeWire_base hfout]; omega,
    (nodup_switch_code_snd r).map_on fun a ha b hb heq => ?_, fun x hx y hy => ?_⟩
  · rw [compCodeWire_base_switch hfout ha, compCodeWire_base_switch hfout hb] at heq
    have := le_of_mem_switch_code_snd r a ha
    have := le_of_mem_switch_code_snd r b hb
    omega
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    rw [compCodeWire_base_switch hfout hv]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [compCodeWire_base hfout] <;> omega

private theorem mem_argWires_record_code (flag : Circuit signature (r + r) 1) {u : ℕ}
    (hu : u < r + r) : u ∈ argWires (record flag).code := by
  obtain ⟨fout, hfout⟩ := exists_code_snd_eq flag
  rw [record_code, argWires_compCode, List.mem_append]
  refine .inr (List.mem_map.2 ⟨2 + u, ?_, by rw [compCodeWire_base hfout]; split_ifs <;> omega⟩)
  rw [argWires_appendCode]
  simp only [argWires, List.flatMap_nil, List.nil_append, List.length_nil, List.mem_map]
  exact ⟨2 + u, mem_argWires_switch_code r hu, by
    unfold Circuit.shiftCodeWire; split_ifs <;> omega⟩

-- The negation gate of the flag pair reads the flag, so `record` reads some wire.
private theorem argWires_record_code_ne_nil (flag : Circuit signature (r + r) 1) :
    argWires (record flag).code ≠ [] := by
  rw [record_code, argWires_compCode, base, Circuit.code_append, argWires_appendCode,
    Circuit.code_comp, argWires_compCode, flagPair_code]
  simp

end Record

end compareSwapCircuit

/-! ### The comparator -/

namespace bitonicSortTraceCircuit

open compareSwapCircuit

private theorem gate_toCircuit_output_ge {n : ℕ} (op : signature.Op)
    (args : Fin (signature.Arity op) → Formula signature n) :
    ∀ w ∈ (Formula.gate op args).toCircuit.code.2, n ≤ w := by
  intro w hw
  rw [Formula.toCircuit, Circuit.code_comp, Circuit.code_oneGate] at hw
  set argsCode := (Circuit.pi fun a => (args a).toCircuit).code
  have hblen : argsCode.2.length = signature.Arity op := by simp [argsCode, Circuit.code]
  simp only [Circuit.compCode, List.mem_map, List.mem_singleton] at hw
  obtain ⟨_, rfl, rfl⟩ := hw
  simp only [Circuit.compCodeWire, hblen, lt_self_iff_false, ↓reduceIte]
  omega

private theorem lexLt_output_ge {n k : ℕ} (left right : Fin k → Fin n) :
    ∀ w ∈ (Formula.lexLt left right).toCircuit.code.2, n ≤ w := by
  cases k with
  | zero => exact gate_toCircuit_output_ge (.const false) Fin.elim0
  | succ k => exact gate_toCircuit_output_ge .or _

/-- The descending comparator reverses the controls and swaps the records of `record`. -/
private abbrev descPerm (r : ℕ) : Fin (2 + (r + r)) → Fin (2 + (r + r)) :=
  Fin.addCases (Fin.castAdd (r + r) ∘ Fin.rev) (Fin.natAdd 2 ∘ swapInput r)

private theorem descPerm_injective (r : ℕ) : Function.Injective (descPerm r) :=
  Function.Involutive.injective fun x => by
    refine Fin.addCases (fun _ => by simp only [descPerm, Function.comp_apply,
      Fin.addCases_left, Fin.rev_rev]) (fun a => ?_) x
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) a <;>
      simp only [descPerm, swapInput, Function.comp_apply, Fin.addCases_left, Fin.addCases_right]

/-- The outputs of `pair`: those of `record`, permuted in descending order. -/
private theorem pair_code_snd {r : ℕ} (flag : Circuit signature (r + r) 1) (ascending : Bool) :
    ∃ hlen : (record flag).code.2.length = 2 + (r + r), (pair flag ascending).code.2 =
      if ascending then (record flag).code.2
      else List.ofFn fun i =>
        (record flag).code.2[(descPerm r i).val]'(by rw [hlen]; exact (descPerm r i).isLt) := by
  have hlen : (record flag).code.2.length = 2 + (r + r) := by simp [Circuit.code]
  refine ⟨hlen, ?_⟩
  unfold pair
  cases ascending
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.code_comp, Circuit.code_wiring,
      Circuit.compCode, List.map_ofFn]
    congr 1
    funext i
    simp [Circuit.compCodeWire, hlen, List.getD_eq_getElem?_getD]
  · rfl

/-- If the flag is a gate wire, every output of `pair` is a gate wire. -/
theorem le_of_mem_pair_code_snd {r : ℕ} {flag : Circuit signature (r + r) 1}
    (hflag : ∀ w ∈ flag.code.2, r + r ≤ w) (ascending : Bool) :
    ∀ w ∈ (pair flag ascending).code.2, r + r ≤ w := by
  have hrec := le_of_mem_record_code_snd hflag
  obtain ⟨hlen, hcode⟩ := pair_code_snd flag ascending
  rw [hcode]
  cases ascending
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact hrec _ (List.getElem_mem _)
  · exact hrec

/-- The outputs of `pair` are distinct. -/
theorem nodup_pair_code_snd {r : ℕ} (flag : Circuit signature (r + r) 1) (ascending : Bool) :
    (pair flag ascending).code.2.Nodup := by
  have hrec := nodup_record_code_snd flag
  obtain ⟨hlen, hcode⟩ := pair_code_snd flag ascending
  rw [hcode]
  cases ascending
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine List.nodup_ofFn.2 fun i j h => descPerm_injective r (Fin.ext ?_)
    exact (List.Nodup.getElem_inj_iff hrec).1 h
  · exact hrec

/-- A gate of `pair` reads each input wire. -/
theorem mem_argWires_pair_code {r : ℕ} (flag : Circuit signature (r + r) 1) (ascending : Bool)
    {u : ℕ} (hu : u < r + r) : u ∈ argWires (pair flag ascending).code := by
  unfold pair
  cases ascending
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.code_comp, argWires_compCode]
    exact List.mem_append_left _ (mem_argWires_record_code _ hu)
  · exact mem_argWires_record_code _ hu

/-- A gate of `pair` reads some wire, even when the records are empty. -/
theorem argWires_pair_code_ne_nil {r : ℕ} (flag : Circuit signature (r + r) 1)
    (ascending : Bool) : argWires (pair flag ascending).code ≠ [] := by
  unfold pair
  cases ascending
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.code_comp, argWires_compCode, ne_eq,
      List.append_eq_nil_iff, not_and]
    exact fun h => absurd h (argWires_record_code_ne_nil _)
  · exact argWires_record_code_ne_nil _

/-- Every output of the comparator is a gate wire. -/
theorem le_of_mem_comparator_code_snd {k r : ℕ} (key : Fin k → Fin r) (ascending : Bool) :
    ∀ w ∈ (comparator key ascending).code.2, r + r ≤ w :=
  le_of_mem_pair_code_snd (lexLt_output_ge _ _) ascending

end bitonicSortTraceCircuit

end Cslib.Circuits.Boolean
