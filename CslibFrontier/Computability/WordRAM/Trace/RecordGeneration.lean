/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit
public import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork
-- Keep width, rowPin, addrPin, wordPin, initPin and payloadPin private while
-- compiling adjacentCheck and traceCheck here, so AdjacentCircuit needs no PolyTime imports.
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit
import CslibFrontier.Computability.Circuit.Boolean.Sorting.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
-- The timestamp offset uses the polynomial-time rule for binary addition.
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Generating the sorting records of the public memory checker

Only a write tag, address and word occur on the input pins. The sorting key reuses the
address bits and appends the fixed row number. The initial word is zero. Initializing
a finite advice table by public writes makes its values available to later reads.

## Main definitions

* `readProbe` decodes a public row. `recordSources` wires the address, timestamp, data and
  initial bits of every row into `rawTraceCheck`.
* `routedProbe` gives the same layout for one row. `routedProbe_apply` describes each
  resulting bit in terms of `rawBit` and the timestamp.

## Main results

* `substitute_recordSources` identifies the routed records after wiring, and
  `recordSources_apply` gives the source of each record pin in scalar order.
* `eval_rawTraceCheck` and `size_rawTraceCheck` give semantics and gate count.
* `rawTraceCheck_uniform` generates the circuit code in polynomial time.
* `exists_trivalent_raw_trace_check` gives the corresponding open network.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14, public memory trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.Probe

open Circuits Circuits.Boolean BitonicSort BitString

open Turing.MultiTapeTM ComputableInPolyTime

private theorem fieldPin_uniform {α : Type} {enc : α ↪ List Bool} {n k r pos base : α → ℕ}
    {sel : (x : α) → Fin (k x) → Fin (n x)}
    (hr : ComputableInPolyTime r enc encUnary) (hp : ComputableInPolyTime pos enc encUnary)
    (hb : ComputableInPolyTime base enc encUnary)
    (hs : ∀ x j, (sel x j).val = j.val + base x + r x * pos x) :
    ComputableInPolyTime (fun q : Σ x, Fin (k x) => (sel q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat := by
  let ei := Circuit.encWithFinUnary enc k
  have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  simp only [hs]
  apply unary_to_binary.comp
  polytime

private theorem rowCheck_uniform {α : Type} {enc : α ↪ List Bool} {n a w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun q : Σ x, Fin (n x) => (rowCheck (a q.1) (w q.1) q.2).toCircuit.code)
      (Circuit.encWithFinUnary enc n) encCode := by
  let ei := Circuit.encWithFinUnary enc n
  have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hw' := hw.comp hx
  have ha' := ha.comp hx
  have hstride := unary_add' (unary_add' ha' (unary_add' hw' hw')) (const 1)
  have hinputs := unary_mul' (hn.comp hx) hstride
  have hin := unary_to_binary.comp hinputs
  let prev (q : Σ x, Fin (n x)) : Fin (n q.1) := ⟨q.2.val - 1, by
    have := q.2.isLt
    omega⟩
  have hprev := unary_sub' hi (const 1)
  have haddr {row : (q : Σ x, Fin (n x)) → Fin (n q.1)}
      (hrow : ComputableInPolyTime (fun q => (row q).val) ei encUnary) :=
    fieldPin_uniform (sel := fun q => addrPin (a q.1) (w q.1) (row q))
      hstride hrow (const 1) (fun _ _ => rfl)
  have hword {row : (q : Σ x, Fin (n x)) → Fin (n q.1)}
      (hrow : ComputableInPolyTime (fun q => (row q).val) ei encUnary) :=
    fieldPin_uniform (sel := fun q => wordPin (a q.1) (w q.1) (row q))
      hstride hrow (unary_add' ha' (const 1)) (fun q j => by
        simp [wordPin, rowPin, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]; omega)
  have hinit := fieldPin_uniform (sel := fun q : Σ x, Fin (n x) => initPin (a q.1) (w q.1) q.2)
    hstride hi (unary_add' (unary_add' ha' hw') (const 1)) (fun q j => by
      simp [initPin, rowPin, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]; omega)
  have htag := computableInPolyTime_code_input_toCircuit
    (w := fun q : Σ x, Fin (n x) => rowPin (a q.1) (w q.1) q.2 0)
    ((unary_to_binary.comp (unary_mul' hstride hi)).of_enc_eq
      (fun _ => congrArg encNat (by simp [rowPin, finProdFinEquiv_apply_val])))
  have hsame := equalBits_uniform
    (l := fun q : Σ x, Fin (n x) => addrPin (a q.1) (w q.1) (prev q))
    (r := fun q : Σ x, Fin (n x) => addrPin (a q.1) (w q.1) q.2)
    hin ha' (haddr (row := prev) hprev) (haddr (row := fun q => q.2) hi)
  have hfirst := equalBits_uniform
    (l := fun q : Σ x, Fin (n x) => wordPin (a q.1) (w q.1) q.2)
    (r := fun q : Σ x, Fin (n x) => initPin (a q.1) (w q.1) q.2)
    hin hw' (hword (row := fun q => q.2) hi) hinit
  have hlast := equalBits_uniform
    (l := fun q : Σ x, Fin (n x) => wordPin (a q.1) (w q.1) q.2)
    (r := fun q : Σ x, Fin (n x) => wordPin (a q.1) (w q.1) (prev q))
    hin hw' (hword (row := fun q => q.2) hi) (hword (row := prev) hprev)
  have hzero := computableInPolyTime_code_or_toCircuit hin htag hfirst
  have hnext := computableInPolyTime_code_or_toCircuit hin htag
    (computableInPolyTime_code_or_toCircuit hin
      (computableInPolyTime_code_and_toCircuit hin hsame hlast)
      (computableInPolyTime_code_and_toCircuit hin
        (computableInPolyTime_code_not_toCircuit hin hsame) hfirst))
  refine (ite_decide (unary_lt' (const 0) hi) hnext hzero).of_enc_eq ?_
  intro q
  unfold rowCheck
  split_ifs <;> rfl

/-- Generate the balanced gate code that checks every sorted memory row. -/
theorem adjacentCheck_uniform {α : Type} {enc : α ↪ List Bool} {n a w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun x => (adjacentCheck (n x) (a x) (w x)).toCircuit.code)
      enc encCode := by
  unfold adjacentCheck
  apply computableInPolyTime_code_andList_toCircuit
  · polytime
  simpa only [List.map_ofFn, Function.comp_def] using
    Circuit.computableInPolyTime_ofFn_unary hn (rowCheck_uniform hn ha hw)

private theorem payloadPin_val (d k r : ℕ) (i : Fin (2 ^ d * r)) :
    (payloadPin d k r i).val = k + i.val % r + (k + r) * (i.val / r) := rfl

/-- Generate the exact address/time sorter and adjacency checker from unary dimensions. -/
theorem traceCheck_uniform {α : Type} {enc : α ↪ List Bool} {d a w : α → ℕ}
    (hn : ComputableInPolyTime (fun x => arity (d x)) enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun x => (traceCheck (d x) (a x) (w x)).code) enc encCode := by
  have hpower : ComputableInPolyTime (fun x => 2 ^ d x) enc encUnary := by
    simpa only [arity_eq_two_pow] using hn
  have hk := unary_add' ha (bitonicSortTraceCircuit.depth_uniform hn)
  have hr := unary_add' (unary_add' ha (unary_add' hw hw)) (const 1)
  have hrow := unary_add' hk hr
  have hb := unary_to_binary.comp (unary_mul' hn hrow)
  unfold traceCheck
  apply Circuit.computableInPolyTime_code_comp hb (adjacentCheck_uniform hpower ha hw)
  apply Circuit.computableInPolyTime_code_comp hb
  · apply Circuit.computableInPolyTime_code_wiring (unary_mul' hpower hr)
    let ei := Circuit.encWithFinUnary enc (fun x => 2 ^ d x * width (a x) (w x))
    have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have i := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    have w' := hr.comp hx
    simp only [payloadPin_val]
    exact unary_to_binary.comp (unary_add' (unary_add' (hk.comp hx) (unary_mod' i w'))
      (unary_mul' (hrow.comp hx) (unary_div' i w')))
  · exact bitonicSortCircuit.uniform (key := fun x => Fin.castAdd (width (a x) (w x)))
      hn hk hrow (Circuit.computableInPolyTime_withFinUnary_val_binary id')

private theorem highBits_packed {a d u t : ℕ} (hu : u < 2 ^ a) (ht : t < 2 ^ d) :
    highBits (a + d) (u * 2 ^ d + t) = Fin.append (highBits a u) (highBits d t) := by
  have hp : u * 2 ^ d + t < 2 ^ (a + d) := by
    rw [pow_add]
    exact (Nat.add_lt_add_left ht _).trans_le ((Nat.succ_mul u _).symm ▸ Nat.mul_le_mul_right _ hu)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, highBits_apply_testBit hp, highBits_apply_testBit hu, Nat.mul_comm,
      Nat.testBit_two_pow_mul_add _ ht]
    simp only [Fin.val_rev, Fin.val_castAdd]
    rw [ite_eq_right (by omega : ¬a + d - (j.val + 1) < d)]
    congr 1
    omega
  · rw [Fin.append_right, highBits_apply_testBit hp, highBits_apply_testBit ht, Nat.mul_comm,
      Nat.testBit_two_pow_mul_add _ ht]
    simp only [Fin.val_rev, Fin.val_natAdd]
    rw [ite_eq_left (by omega : a + d - (a + j.val + 1) < d)]
    congr 1
    omega

/-- Decode a most-significant-bit-first word without a range check. -/
@[expose] def readHigh {w : ℕ} (x : BitString w) : Fin (2 ^ w) := BitString.equivFin w (x ∘ Fin.rev)

private theorem highBits_readHigh {w : ℕ} (x : BitString w) : highBits w (readHigh x) = x := by
  rw [readHigh, BitString.highBits_equivFin]
  funext i
  simp

/-- Decoding the fixed binary digits of an address or word recovers its value. -/
theorem readHigh_highBits {w : ℕ} (v : Fin (2 ^ w)) : readHigh (highBits w v) = v := by
  have he : highBits w v ∘ Fin.rev = (BitString.equivFin w).symm v := by
    funext j
    simp only [Function.comp_apply, highBits_apply_testBit v.isLt, Fin.rev_rev,
      BitString.equivFin_symm_apply]
  exact (congrArg (BitString.equivFin w) he).trans ((BitString.equivFin w).apply_symm_apply v)

/-- A single bit in the least significant position decodes to its natural value. -/
theorem readHigh_eq_bit {w : ℕ} (b : Bool) :
    (readHigh (fun j : Fin (w + 1) => if j = Fin.last w then b else false) : ℕ) = b.toNat := by
  have h : b.toNat < 2 ^ (w + 1) := by
    cases b
    · exact Nat.two_pow_pos (w + 1)
    · change 1 < 2 ^ (w + 1)
      rw [pow_succ]
      have hw := Nat.two_pow_pos w
      omega
  let v : Fin (2 ^ (w + 1)) := ⟨b.toNat, h⟩
  have hv : (fun j : Fin (w + 1) => if j = Fin.last w then b else false) = highBits _ v := by
    funext j
    change (if j = Fin.last w then b else false) = highBits _ b.toNat j
    rw [highBits_apply_testBit h]
    by_cases hj : j = Fin.last w
    · subst j
      cases b <;> simp [Bool.toNat, Fin.rev]
    · cases b
      · simp [hj, Bool.toNat]
      · rw [ite_eq_right hj, eq_comm, Bool.eq_false_iff]
        change ¬Nat.testBit 1 (j.rev : ℕ) = true
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
        simp only [Fin.ext_iff, Fin.val_last] at hj
        simp only [Fin.rev]
        omega
  rw [hv, readHigh_highBits]

/-- Interpret exactly one tag, one address and one observed word in a raw memory record. -/
@[expose] def readProbe (a w : ℕ) (x : BitString ((a + w) + 1)) : Probe :=
  let addr := readHigh (fun i => x (Fin.succ (Fin.castAdd w i)))
  let v := readHigh (fun i => x (Fin.succ (Fin.natAdd a i)))
  if x 0 then write addr v else read addr v

private theorem readProbe_address (a w : ℕ) (x : BitString ((a + w) + 1)) :
    (readProbe a w x).address = (readHigh (fun i => x (Fin.succ (Fin.castAdd w i))) : ℕ) := by
  cases h : x 0 <;> simp [readProbe, h, address]

private theorem readProbe_value (a w : ℕ) (x : BitString ((a + w) + 1)) :
    (readProbe a w x).value = (readHigh (fun i => x (Fin.succ (Fin.natAdd a i))) : ℕ) := by
  cases h : x 0 <;> simp [readProbe, h, value]

private theorem readProbe_isWrite (a w : ℕ) (x : BitString ((a + w) + 1)) :
    (readProbe a w x).isWrite = x 0 := by
  cases h : x 0 <;> simp [readProbe, h, isWrite]

private abbrev rawWidth (a w : ℕ) := (a + w) + 1
private abbrev routedWidth (d a w : ℕ) := (a + d) + ((a + (w + w)) + 1)

private def rowFields {α : Type} {a d w : ℕ} (tag : α) (addr : Fin a → α) (time : Fin d → α)
    (word initial : Fin w → α) : Fin (routedWidth d a w) → α :=
  Fin.append (Fin.append addr time) (Fin.cons tag (Fin.append addr (Fin.append word initial)))

private theorem comp_rowFields {α β : Type} {a d w : ℕ} (f : α → β) (tag : α)
    (addr : Fin a → α) (time : Fin d → α) (word initial : Fin w → α) :
    f ∘ rowFields tag addr time word initial =
      rowFields (f tag) (f ∘ addr) (f ∘ time) (f ∘ word) (f ∘ initial) := by
  simp only [rowFields, Fin.comp_append, Fin.comp_cons]

/-- Fixed wiring from a raw memory record to both occurrences of the address, the observed
word, the actual row number and blank initial contents. -/
private def rowSources (d a w : ℕ) (i : Fin (2 ^ d)) :
    Fin (routedWidth d a w) → Fin (2 ^ d * rawWidth a w) ⊕ Bool :=
  let pin (j : Fin (rawWidth a w)) : Fin (2 ^ d * rawWidth a w) ⊕ Bool :=
    .inl (finProdFinEquiv (i, j))
  rowFields (pin 0) (fun j => pin (Fin.succ (Fin.castAdd w j)))
    (fun j => .inr (highBits d i.val j)) (fun j => pin (Fin.succ (Fin.natAdd a j)))
    (fun _ : Fin w => .inr false)

/-- For each pin of the encoded chronological array select a raw input pin or a fixed bit. -/
def recordSources (d a w : ℕ) : Fin (arity d * ((a + d) + ((a + (w + w)) + 1))) →
    Fin (2 ^ d * ((a + w) + 1)) ⊕ Bool :=
  BitString.blocksEquiv.symm (rowSources d a w ∘ finArityEquiv d)

/-- Decode every raw row. This is defined on all assignments of the input pins. -/
@[expose] def rawProbes (d a w : ℕ) (x : BitString (2 ^ d * ((a + w) + 1))) : Fin (2 ^ d) → Probe :=
  readProbe a w ∘ BitString.block x

private theorem highBits_zero (w : ℕ) : highBits w 0 = fun _ => false := by
  funext i
  simp [highBits_apply_testBit (Nat.two_pow_pos w)]

/-- The literal wiring of one timestamped probe, with the address copied into
the sorting key and the initial memory word fixed to zero. -/
def routedProbe (d a w : ℕ) (i : Fin (2 ^ d)) (b : BitString ((a + w) + 1)) :
    BitString ((a + d) + ((a + (w + w)) + 1)) :=
  rowFields (b 0) (fun j => b (Fin.succ (Fin.castAdd w j))) (highBits d i.val)
    (fun j => b (Fin.succ (Fin.natAdd a j))) (fun _ => false)

/-- The direct pin wiring gives the exact keyed memory word at the supplied time. -/
theorem keyedRow_readProbe (d a w : ℕ) (i : Fin (2 ^ d)) (b : BitString ((a + w) + 1)) :
    let q := readProbe a w b
    keyedRow a (fun _ => q) (fun _ => memoryRow a w (fun _ => 0) q) i =
      routedProbe d a w i b := by
  intro q
  simp only [q, keyedRow, timeKey, memoryRow, readProbe_isWrite, readProbe_address, readProbe_value,
    highBits_packed (readHigh _).isLt i.isLt, highBits_readHigh, highBits_zero, routedProbe,
    rowFields]

/-- Index a raw probe by its scalar bit address. Out-of-range indices read zero. -/
@[expose] def rawBit (a w : ℕ) (b : BitString ((a + w) + 1)) (j : ℕ) : Bool :=
  if h : j < (a + w) + 1 then b ⟨j, h⟩ else false

private theorem routedRow_apply {α : Type} {d : ℕ} (a w : ℕ) (i : Fin (2 ^ d))
    (raw : ℕ → α) (fixed : Bool → α) (j : Fin (routedWidth d a w)) :
    rowFields (raw 0) (fun x : Fin a => raw (x.val + 1)) (fixed ∘ highBits d i.val)
        (fun x : Fin w => raw (a + x.val + 1)) (fun _ => fixed false) j =
      if j.val < a then raw (j.val + 1)
      else if j.val < a + d then fixed (i.val.testBit (d - (j.val - a + 1)))
      else if j.val - (a + d) < rawWidth a w then raw (j.val - (a + d))
      else fixed false := by
  refine Fin.addCases (fun k => Fin.addCases (fun x => ?_) (fun x => ?_) k)
    (fun k => Fin.cases ?_ (fun x => Fin.addCases (fun v => ?_)
      (fun v => Fin.addCases (fun y => ?_) (fun y => ?_) v) x) k) j
  all_goals
    simp only [rowFields, Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ,
      Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_succ, Function.comp_apply,
      highBits_apply_testBit i.isLt, Fin.val_rev, rawWidth]
    split_ifs <;> first | omega | simp

/-- Address, timestamp, duplicated probe and blank memory in their physical scalar order. -/
theorem routedProbe_apply (d a w : ℕ) (i : Fin (2 ^ d)) (b : BitString ((a + w) + 1))
    (j : Fin ((a + d) + ((a + (w + w)) + 1))) :
    routedProbe d a w i b j =
      if j.val < a then rawBit a w b (1 + j.val)
      else if j.val < a + d then i.val.testBit (a + d - (j.val + 1))
      else if j.val < (a + d) + (a + w + 1) then rawBit a w b (j.val - (a + d))
      else false := by
  have hraw (x : Fin (rawWidth a w)) : rawBit a w b x.val = b x := by
    simp [rawBit, x.isLt]
  have h := routedRow_apply a w i (rawBit a w b) id j
  have ha (x : Fin a) : rawBit a w b (x.val + 1) = b (Fin.succ (Fin.castAdd w x)) :=
    hraw (Fin.succ (Fin.castAdd w x))
  have hw (x : Fin w) : rawBit a w b (a + x.val + 1) = b (Fin.succ (Fin.natAdd a x)) :=
    hraw (Fin.succ (Fin.natAdd a x))
  simp only [ha, hw, show rawBit a w b 0 = b 0 from hraw 0, id_eq, Function.id_comp] at h
  rw [routedProbe, h]
  unfold rawWidth
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Record generation produces exactly the input expected by the sorting and adjacency
checker on every raw assignment, including zero-width addresses or words. -/
theorem substitute_recordSources (d a w : ℕ) (x : BitString (2 ^ d * ((a + w) + 1))) :
    substitute (recordSources d a w) x = traceInput d a w (rawProbes d a w x) (fun _ => 0) := by
  let rows := rawProbes d a w x
  have hrow (i : Fin (2 ^ d)) : (fun v : Fin (2 ^ d * rawWidth a w) ⊕ Bool => v.elim x id) ∘
      rowSources d a w i = keyedRow a rows (memoryRow a w (fun _ => 0) ∘ rows) i := by
    let b := BitString.block x i
    rw [rowSources, comp_rowFields]
    exact (keyedRow_readProbe d a w i b).symm
  funext j
  obtain ⟨⟨r, s⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hbit {n u : ℕ} {α : Type} (vals : Fin n → Fin u → α) (i : Fin n) (b : Fin u) :
      BitString.blocksEquiv.symm vals (finProdFinEquiv (i, b)) = vals i b :=
    congrFun (congrFun (BitString.block_blocksEquiv_symm _) i) b
  simpa only [substitute, recordSources, traceInput, packRows, hbit, Function.comp_apply, rows]
    using congrFun (hrow (finArityEquiv d r)) s

/-- Pin `j` of record `i` reads raw pin `j + 1` of row `i` (an address bit) for `j < a`, then
bit `j - a` of the row number (most significant first) for `j < a + d`, then raw pin
`j - (a + d)` of row `i` (the tag, address and word), and is blank in the initial word. -/
theorem recordSources_apply (d a w : ℕ) (i : Fin (arity d))
    (j : Fin ((a + d) + ((a + (w + w)) + 1))) :
    (recordSources d a w (finProdFinEquiv (i, j))).map Fin.val id =
      if j.val < a then .inl (j.val + 1 + ((a + w) + 1) * i)
      else if j.val < a + d then .inr ((i : ℕ).testBit (a + d - (j.val + 1)))
      else if j.val < (a + d) + ((a + w) + 1) then .inl (j.val - (a + d) + ((a + w) + 1) * i)
      else .inr false := by
  rw [show recordSources d a w (finProdFinEquiv (i, j)) = rowSources d a w (finArityEquiv d i) j
    from congrFun (congrFun (BitString.block_blocksEquiv_symm _) i) j]
  change (Sum.map Fin.val id ∘ rowSources d a w (finArityEquiv d i)) j = _
  rw [rowSources, comp_rowFields]
  refine (routedRow_apply a w (finArityEquiv d i) (fun k => .inl (k + ((a + w) + 1) * i))
    Sum.inr j).trans ?_
  unfold rawWidth
  split_ifs <;> first | rfl | omega | (congr 2; omega)

/-- The raw-trace circuit reads only the chronological write tags, addresses and words. -/
@[expose] def rawTraceCheck (d a w : ℕ) : Circuit signature (2 ^ d * ((a + w) + 1)) 1 :=
  (traceCheck d a w).comp (substituteCircuit (recordSources d a w))

/-- The fixed constants are shared across every record. All duplicated address inputs and
all timestamp and initialization bits together cost exactly two gates. -/
theorem size_rawTraceCheck (d a w : ℕ) :
    (rawTraceCheck d a w).size = (traceCheck d a w).size + 2 := by
  simp [rawTraceCheck, Nat.add_comm]

/-- Every assignment of the raw pins is accepted exactly when its decoded chronological
probes replay correctly from zero memory. No key, timestamp or initialization pins are free. -/
theorem eval_rawTraceCheck (d a w : ℕ) (x : BitString (2 ^ d * ((a + w) + 1))) :
    (rawTraceCheck d a w).eval interpretation x 0 = true ↔
      (replayMemory (List.ofFn (rawProbes d a w x)) (fun _ => 0)).isSome := by
  rw [rawTraceCheck, Circuit.eval_comp, eval_substituteCircuit, substitute_recordSources]
  apply eval_traceCheck
  · intro i
    rw [rawProbes, Function.comp_apply, readProbe_address]
    exact (readHigh _).isLt
  · intro i
    rw [rawProbes, Function.comp_apply, readProbe_value]
    exact (readHigh _).isLt
  · exact fun _ => Nat.two_pow_pos _

open Turing.MultiTapeTM ComputableInPolyTime

private def routedWire (d a w input row bit : ℕ) (raw : List ℕ) : ℕ :=
  let rawRef := fun j => raw.getD (j + rawWidth a w * row) 0
  if bit < a then rawRef (bit + 1)
  else if bit < a + d then input + if row.testBit (d - (bit - a + 1)) then 1 else 0
  else if bit - (a + d) < rawWidth a w then rawRef (bit - (a + d)) else input

private theorem routedWire_eq {n d a w : ℕ} (ρ : Fin (2 ^ d * rawWidth a w) → Fin n ⊕ Bool)
    (i : Fin (arity d * routedWidth d a w)) :
    ((substituteCircuit (fun j => (recordSources d a w j).elim ρ Sum.inr)).outputs i).toNat =
      routedWire d a w n (i.val / routedWidth d a w) (i.val % routedWidth d a w)
        (List.ofFn fun j => ((substituteCircuit ρ).outputs j).toNat) := by
  obtain ⟨⟨row, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hpair := finProdFinEquiv.symm_apply_apply (row, bit)
  have hd : (finProdFinEquiv (row, bit)).val / routedWidth d a w = row.val :=
    congrArg (fun p => p.1.val) hpair
  have hm : (finProdFinEquiv (row, bit)).val % routedWidth d a w = bit.val :=
    congrArg (fun p => p.2.val) hpair
  let route := finArityEquiv d row
  have hget (j : Fin (rawWidth a w)) :
      (List.ofFn fun i => ((substituteCircuit ρ).outputs i).toNat).getD
        (j.val + rawWidth a w * row.val) 0 =
      (ρ (finProdFinEquiv (route, j))).elim Fin.val (fun b => n + if b then 1 else 0) := by
    have hj : j.val + rawWidth a w * row.val = (finProdFinEquiv (route, j)).val := rfl
    rw [hj, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    rw [dite_eq_left (finProdFinEquiv (route, j)).isLt, Option.getD_some]
    exact toNat_outputs_substituteCircuit ρ _
  rw [toNat_outputs_substituteCircuit, hd, hm]
  simp only [recordSources, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
    Function.comp_apply]
  let output := fun u : Fin (2 ^ d * rawWidth a w) ⊕ Bool =>
    (u.elim ρ Sum.inr).elim Fin.val (fun b => n + if b then 1 else 0)
  change (output ∘ rowSources d a w route) bit = _
  rw [rowSources, comp_rowFields]
  have h := routedRow_apply a w route
    (fun j => (List.ofFn fun i => ((substituteCircuit ρ).outputs i).toNat).getD
      (j + rawWidth a w * row.val) 0)
    (fun b => n + if b then 1 else 0) bit
  convert h using 1
  · apply congrFun
    congr 1
    · exact (hget 0).symm
    · exact funext fun j => (hget (Fin.succ (Fin.castAdd w j))).symm
    · exact funext fun j => (hget (Fin.succ (Fin.natAdd a j))).symm
  · rfl

private theorem routedWire_uniform {α : Type} {enc : α ↪ List Bool}
    {d a w input row bit : α → ℕ} {raw : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hn : ComputableInPolyTime input enc encNat)
    (hr : ComputableInPolyTime row enc encUnary) (hb : ComputableInPolyTime bit enc encUnary)
    (hraw : ComputableInPolyTime raw enc (encList encNat)) :
    ComputableInPolyTime (fun x => routedWire (d x) (a x) (w x) (input x) (row x) (bit x) (raw x))
      enc encNat := by
  polytime [routedWire, rawWidth]

/-- Generate the memory record wiring composed with an input substitution. The input
substitution supplies its raw- or constant-wire reference for each chronological probe bit.
Only the row count and field widths are unary. The outer input width is binary. -/
theorem recordSubstitution_uniform {α : Type} {enc : α ↪ List Bool} {d a w n : α → ℕ}
    {ρ : (x : α) → Fin (2 ^ d x * ((a x + w x) + 1)) → Fin (n x) ⊕ Bool}
    (ha : ComputableInPolyTime a enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hn : ComputableInPolyTime n enc encNat)
    (hrows : ComputableInPolyTime (fun x => arity (d x)) enc encUnary)
    (hρ : ComputableInPolyTime
      (fun q : Σ x, Fin (2 ^ d x * ((a x + w x) + 1)) =>
        ((substituteCircuit (ρ q.1)).outputs q.2).toNat)
      (Circuit.encWithFinUnary enc (fun x => 2 ^ d x * ((a x + w x) + 1))) encNat) :
    ComputableInPolyTime (fun x => (substituteCircuit
      (fun j => (recordSources (d x) (a x) (w x) j).elim (ρ x) Sum.inr)).code) enc encCode := by
  have hd := bitonicSortTraceCircuit.depth_uniform hrows
  let stride := unary_add' (unary_add' ha hd)
    (unary_add' (unary_add' ha (unary_add' hw hw)) (const 1))
  have hpow : ComputableInPolyTime (fun x => 2 ^ d x) enc encUnary := by
    simpa only [arity_eq_two_pow] using hrows
  have hraw := Circuit.computableInPolyTime_ofFn_unary
    (f := fun x j => ((substituteCircuit (ρ x)).outputs j).toNat)
    (unary_mul' hpow (unary_add' (unary_add' ha hw) (const 1))) hρ
  apply computableInPolyTime_substituteCircuit (unary_mul' hrows stride)
  let ei := Circuit.encWithFinUnary enc (fun x => arity (d x) * routedWidth (d x) (a x) (w x))
  have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have i := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have s := stride.comp hx
  simp only [routedWire_eq]
  exact routedWire_uniform (hd.comp hx) (ha.comp hx) (hw.comp hx) (hn.comp hx)
    (unary_div' i s) (unary_mod' i s) (hraw.comp hx)

/-- Generate the native memory checker with raw probes and blank initial memory. -/
theorem rawTraceCheck_uniform {α : Type} {enc : α ↪ List Bool} {d a w : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary)
    (hrows : ComputableInPolyTime (fun x => arity (d x)) enc encUnary) :
    ComputableInPolyTime (fun x => (rawTraceCheck (d x) (a x) (w x)).code) enc encCode := by
  have hpow : ComputableInPolyTime (fun x => 2 ^ d x) enc encUnary := by
    simpa only [arity_eq_two_pow] using hrows
  have hn := unary_mul' hpow (unary_add' (unary_add' ha hw) (const 1))
  have hρ : ComputableInPolyTime
      (fun q : Σ x, Fin (2 ^ d x * rawWidth (a x) (w x)) =>
        ((substituteCircuit (Sum.inl : Fin (2 ^ d q.1 * rawWidth (a q.1) (w q.1)) →
          Fin (2 ^ d q.1 * rawWidth (a q.1) (w q.1)) ⊕ Bool)).outputs q.2).toNat)
      (Circuit.encWithFinUnary enc (fun x => 2 ^ d x * rawWidth (a x) (w x))) encNat := by
    simp only [toNat_outputs_substituteCircuit, Sum.elim_inl]
    exact Circuit.computableInPolyTime_withFinUnary_val_binary id'
  unfold rawTraceCheck
  apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hn)
    (traceCheck_uniform hrows ha hw)
  have hρeq (x : α) :
      (fun j => (recordSources (d x) (a x) (w x) j).elim Sum.inl Sum.inr) =
        recordSources (d x) (a x) (w x) := by
    funext j
    cases recordSources (d x) (a x) (w x) j <;> rfl
  simpa only [hρeq] using
    recordSubstitution_uniform (ρ := fun _ => Sum.inl) ha hw (unary_to_binary.comp hn) hrows hρ

open Circuits.Frontier

/-- A trivalent network with only raw trace bits on its boundary checks a blank-initialized
RAM memory, with the exact replay indicator as its contraction over every commutative semiring. -/
theorem exists_trivalent_raw_trace_check (R : Type*) [CommSemiring R] (d a w : ℕ) :
    let t := 2 ^ d * ((a + w) + 1)
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin t) V E), N.Trivalent ∧
      N.volume ≤ 2 * t + 8 * (traceCheck d a w).size + 21 ∧
      ∀ x, N.contraction x =
        if (replayMemory (List.ofFn (rawProbes d a w x)) (fun _ => 0)).isSome then 1 else 0 := by
  obtain ⟨V, E, _, _, _, N, ht, hvol, he⟩ :=
    Compiler.exists_trivalent_openBitNetwork (rawTraceCheck d a w) interpretation R
      (rawTraceCheck d a w).fanInAtMost_two
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, ht, ?_, fun x => ?_⟩
  · rw [size_rawTraceCheck] at hvol
    omega
  · rw [he]
    exact if_congr (eval_rawTraceCheck d a w x) rfl rfl

end Cslib.WordRAM.Probe
