/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RecordGeneration
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

/-!
# Fixed advice writes for the public memory trace

Hardwiring a list of advice writes in front of the live trace realizes finite initial
memory internally. Repeated addresses use the last write. Harmless blank reads before
initialization pad the trace to the least power of two accommodating it.

## Main definitions

* `paddedAdviceRows` prepends blank reads to the advice writes.
* `probeBits` encodes a tagged probe as a raw row; `readProbe_probeBits` decodes it.
* `adviceRows` lists the padding and advice rows; `prefixSources` wires fixed rows in front of the
  live rows.
* `adviceMemory` is the memory after the advice writes; `adviceTraceCheck` is the checker with
  the advice rows hardwired.

## Main results

* `length_paddedAdviceRows` counts the rows and `replay_paddedAdviceRows` recovers advice memory.
* `adviceMemory_fits` bounds all cells and `adviceMemory_zero` describes untouched ones.
* `eval_adviceTraceCheck` and `size_adviceTraceCheck` give semantics and gate count.
* `adviceTraceCheck_uniform` generates the circuit code in polynomial time.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14, public memory trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.Probe

open Circuits Circuits.Boolean BitonicSort BitString

/-- Encode a probe from its write tag and bounded address and value. -/
@[expose] def probeBits {a w : ℕ} (tag : Bool) (addr : Fin (2 ^ a)) (v : Fin (2 ^ w)) :
    BitString ((a + w) + 1) := Fin.cons tag (Fin.append (highBits a addr) (highBits w v))

/-- The raw row decoder recovers the tag, address and value of an encoded probe. -/
theorem readProbe_probeBits {a w : ℕ} (b : Bool) (addr : Fin (2 ^ a)) (v : Fin (2 ^ w)) :
    readProbe a w (probeBits b addr v) = if b then write addr v else read addr v := by
  cases b <;> simp only [readProbe, probeBits, Fin.cons_zero, Fin.cons_succ, Fin.append_left,
    Fin.append_right, readHigh_highBits, ↓reduceIte, Bool.false_eq_true]

/-- Initialize the blank RAM by the listed advice writes, in order. -/
@[expose] def adviceMemory {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) : ℕ → ℕ :=
  advice.foldl (fun m e => Function.update m e.1.val e.2.val) fun _ => 0

/-- Every cell left by the advice writes fits, including repeated writes. -/
theorem adviceMemory_fits {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) (i : ℕ) :
    Fits w (adviceMemory advice i) := by
  induction advice using List.reverseRecOn with
  | nil => exact fits_zero w
  | append_singleton xs e ih =>
    rw [adviceMemory, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Function.update_apply]
    split
    · exact e.2.isLt
    · exact ih

/-- A location that is absent from the advice retains its initial value. -/
theorem adviceMemory_zero {a w i : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (free : ∀ e ∈ advice, e.1.val ≠ i) : adviceMemory advice i = 0 := by
  induction advice using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    rw [adviceMemory, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Function.update_of_ne (free e (by simp)).symm]
    exact ih fun z h => free z (by simp [h])

/-- Pad the advice to a given capacity before the live ticks. The embedding chooses
whether to keep each probe alone or include it in a larger event word. -/
@[expose] def paddedAdviceRows {a w : ℕ} {α : Type} (capacity n : ℕ)
    (embed : BitString ((a + w) + 1) → α) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    List α :=
  List.replicate (capacity - (advice.length + n))
    (embed (probeBits (a := a) (w := w) false 0 0)) ++
    advice.map (fun e => embed (probeBits true e.1 e.2))

/-- When the advice and ticks fit, the padded prefix fills the remaining capacity. -/
theorem length_paddedAdviceRows {a w capacity n : ℕ} {α : Type}
    (embed : BitString ((a + w) + 1) → α) (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (cap : advice.length + n ≤ capacity) :
    (paddedAdviceRows capacity n embed advice).length + n = capacity := by
  simp only [paddedAdviceRows, List.length_append, List.length_replicate, List.length_map]
  omega

/-- The raw rows of `adviceTraceCheck` before the `n` live rows: blank reads up to the least
power of two holding the advice and the live rows, then one write row per advice entry. -/
@[expose] def adviceRows {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) (n : ℕ) :
    List (BitString ((a + w) + 1)) :=
  paddedAdviceRows (2 ^ Nat.clog 2 (advice.length + n)) n id advice

/-- The advice rows and the live rows fill the least power of two holding them. -/
theorem length_adviceRows_add {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) (n : ℕ) :
    (adviceRows advice n).length + n = 2 ^ Nat.clog 2 (advice.length + n) :=
  length_paddedAdviceRows id advice (Nat.le_pow_clog (by decide : 1 < 2) (advice.length + n))

/-- Padding reads from blank memory leave it unchanged before the advice writes. -/
theorem replay_paddedAdviceRows {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (capacity n : ℕ) :
    replayMemory ((paddedAdviceRows capacity n id advice).map (readProbe a w)) (fun _ => 0) =
      some (adviceMemory advice) := by
  have hpad (k : ℕ) : replayMemory (List.replicate k (read 0 0)) (fun _ => 0) =
      some (fun _ => 0) := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, replayMemory, ih]
  simp only [paddedAdviceRows, id_eq, List.map_append, List.map_replicate,
    readProbe_probeBits, Bool.false_eq_true,
    ↓reduceIte, Fin.val_zero, List.map_map, Function.comp_def, replayMemory_append, hpad,
    Option.bind_some, adviceMemory]
  exact replay_writes advice (fun e => e.1.val) (fun e => e.2.val) _

/-- Wire `N` rows of width `r` from the fixed rows `pre` (as constants) followed by the `n` input
rows, in order. -/
@[expose] def prefixSources {r n N : ℕ} (pre : List (BitString r)) (h : pre.length + n = N) :
    Fin (N * r) → Fin (n * r) ⊕ Bool :=
  let rows := Fin.append (fun (i : Fin pre.length) (b : Fin r) => Sum.inr (pre.get i b))
    (fun (i : Fin n) (b : Fin r) => Sum.inl (finProdFinEquiv (i, b)))
  BitString.blocksEquiv.symm (rows ∘ Fin.cast h.symm)

private theorem ofFn_prefixSources {r n N : ℕ} (pre : List (BitString r))
    (h : pre.length + n = N) (x : BitString (n * r)) :
    List.ofFn (BitString.block (substitute (prefixSources pre h) x)) =
      pre ++ List.ofFn (BitString.block x) := by
  subst N
  have hb : BitString.block (substitute (prefixSources pre rfl) x) =
      Fin.append pre.get (BitString.block x) := by
    funext i j
    refine Fin.addCases (fun v => ?_) (fun v => ?_) i
    all_goals
      simp only [BitString.block, substitute, prefixSources, BitString.blocksEquiv_symm_apply,
        Equiv.symm_apply_apply, Function.comp_apply, Fin.cast_refl, id_eq, Fin.append_left,
        Fin.append_right, Sum.elim_inl, Sum.elim_inr]
  rw [hb, List.ofFn_fin_append, List.ofFn_get]

/-- The live input contains only the chronological records of the run. The advice writes, padding,
keys and timestamps are supplied by one substitution into the full memory checker. -/
@[expose] def adviceTraceCheck (a w n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    Circuit signature (n * ((a + w) + 1)) 1 :=
  let d := Nat.clog 2 (advice.length + n)
  let pins := prefixSources (adviceRows advice n) (length_adviceRows_add advice n)
  (traceCheck d a w).comp
    (substituteCircuit (fun j => (recordSources d a w j).elim pins Sum.inr))

/-- Loading fixed advice takes the same two shared constant gates, including timestamp
and blank-padding bits, regardless of the advice length. -/
theorem size_adviceTraceCheck (a w n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    (adviceTraceCheck a w n advice).size =
      (traceCheck (Nat.clog 2 (advice.length + n)) a w).size + 2 := by
  simp [adviceTraceCheck, Nat.add_comm]

/-- Every live bit string is accepted exactly when the probes it decodes replay from the
given finite advice memory. The advice cells and their order are fixed by the circuit. -/
theorem eval_adviceTraceCheck (a w n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (x : BitString (n * ((a + w) + 1))) :
    (adviceTraceCheck a w n advice).eval interpretation x 0 = true ↔
      (replayMemory (List.ofFn (readProbe a w ∘ BitString.block x))
        (adviceMemory advice)).isSome := by
  let d := Nat.clog 2 (advice.length + n)
  let pins := prefixSources (adviceRows advice n) (length_adviceRows_add advice n)
  let y := substitute pins x
  have he : (adviceTraceCheck a w n advice).eval interpretation x =
      (rawTraceCheck d a w).eval interpretation y := by
    simp only [adviceTraceCheck, Circuit.eval_comp, eval_substituteCircuit, substitute_bind,
      rawTraceCheck, d, y, pins]
  rw [he, eval_rawTraceCheck]
  have hs := congrArg (List.map (readProbe a w)) (ofFn_prefixSources (adviceRows advice n)
    (length_adviceRows_add advice n) x)
  change (replayMemory (List.ofFn (readProbe a w ∘ BitString.block y)) _).isSome = true ↔ _
  rw [← List.map_ofFn]
  rw [show (List.ofFn (BitString.block y)).map (readProbe a w) = _ from hs]
  simp only [List.map_append, replayMemory_append, adviceRows, replay_paddedAdviceRows,
    Option.bind_some, List.map_ofFn]

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev encCell := encProd encNat encNat

private def prefixBits {r : ℕ} (pre : List (BitString r)) : List Bool :=
  List.ofFn (BitString.blocksEquiv.symm pre.get)

private theorem prefixWire_eq {r n N : ℕ} (pre : List (BitString r)) (h : pre.length + n = N)
    (i : Fin (N * r)) :
    ((substituteCircuit (prefixSources pre h)).outputs i).toNat =
      if i.val < pre.length * r then n * r + if (prefixBits pre).getD i.val false then 1 else 0
      else i.val - pre.length * r := by
  subst N
  rw [toNat_outputs_substituteCircuit]
  obtain ⟨⟨row, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [prefixSources, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
    Function.comp_apply, Fin.cast_refl, id_eq]
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) row
  · let j := finProdFinEquiv (lo, bit)
    have hval : (finProdFinEquiv (Fin.castAdd n lo, bit)).val = j.val := rfl
    have hread : (prefixBits pre).getD j.val false = pre.get lo bit := by
      unfold prefixBits
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [dite_eq_left j.isLt, Option.getD_some]
      exact congrFun (congrFun (BitString.block_blocksEquiv_symm _) lo) bit
    simp only [Fin.append_left, Sum.elim_inr, hval, ite_eq_left j.isLt, hread]
  · have hval : (finProdFinEquiv (Fin.natAdd pre.length hi, bit)).val =
        pre.length * r + (finProdFinEquiv (hi, bit)).val := by
      simp only [finProdFinEquiv_apply_val, Fin.val_natAdd, Nat.mul_add, Nat.mul_comm r pre.length]
      omega
    simp only [Fin.append_right, Sum.elim_inl, hval, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      ite_false, Nat.add_sub_cancel_left]

private def digits (w z : ℕ) : List Bool :=
  List.ofFn (fun i : Fin w => z.testBit i.rev)

private theorem digits_uniform {α : Type} {enc : α ↪ List Bool} {w z : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) (hz : ComputableInPolyTime z enc encNat) :
    ComputableInPolyTime (fun x => digits (w x) (z x)) enc (encList encBool) := by
  unfold digits
  apply Circuit.computableInPolyTime_ofFn_unary (f := fun x i => (z x).testBit i.rev) hw
  let ei := Circuit.encWithFinUnary enc w
  have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  exact binary_testBit (hz.comp hx) (unary_sub' (hw.comp hx) (unary_add' hi (const 1)))

private theorem prefixBits_adviceRows {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (n : ℕ) :
    prefixBits (adviceRows advice n) =
      List.replicate ((2 ^ Nat.clog 2 (advice.length + n) - (advice.length + n)) *
          ((a + w) + 1)) false ++
        (advice.map fun p => (p.1.val, p.2.val)).flatMap
          (fun p => true :: (digits a p.1 ++ digits w p.2)) := by
  have row (tag : Bool) (addr : Fin (2 ^ a)) (v : Fin (2 ^ w)) :
      List.ofFn (probeBits tag addr v) = tag :: (digits a addr ++ digits w v) := by
    have ha : highBits a addr = fun i => addr.val.testBit i.rev :=
      funext (highBits_apply_testBit addr.isLt)
    have hw : highBits w v = fun i => v.val.testBit i.rev :=
      funext (highBits_apply_testBit v.isLt)
    simp only [probeBits, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_fin_append,
      ha, hw, digits]
  have zeroDigits (w : ℕ) : digits w 0 = List.replicate w false := by simp [digits]
  unfold prefixBits
  rw [BitString.ofFn_blocksEquiv_symm]
  change (List.ofFn ((fun b => List.ofFn b) ∘ (adviceRows advice n).get)).flatten = _
  rw [← List.map_ofFn, List.ofFn_get, List.flatten_eq_flatMap]
  simp only [List.flatMap_map, adviceRows, paddedAdviceRows, List.flatMap_append,
    List.flatMap_replicate, id_eq, row,
    Fin.val_zero, zeroDigits, List.replicate_append_replicate, ← List.replicate_succ,
    List.flatten_replicate_replicate]

private theorem prefixBits_uniform {α : Type} {enc : α ↪ List Bool} {a w n : α → ℕ}
    {advice : (x : α) → List (Fin (2 ^ a x) × Fin (2 ^ w x))}
    (ha : ComputableInPolyTime a enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime (fun x => (advice x).length) enc encUnary)
    (ht : ComputableInPolyTime (fun x => (advice x).map fun p => (p.1.val, p.2.val))
      enc (encList encCell))
    (hpow : ComputableInPolyTime (fun x => 2 ^ Nat.clog 2 ((advice x).length + n x)) enc encUnary) :
    ComputableInPolyTime (fun x => prefixBits (adviceRows (advice x) (n x))) enc
      (encList encBool) := by
  have hpad := unary_sub' hpow (unary_add' hs hn)
  have hblank := replicate (unary_mul' hpad (unary_add' (unary_add' ha hw) (const 1)))
    (const (encOut := encBool) false)
  have htab := flatMapWithInput (f := fun x (e : ℕ × ℕ) =>
    true :: (digits (a x) e.1 ++ digits (w x) e.2)) ht (by
      have hx := fst enc encCell
      have hv := snd enc encCell
      exact (const true).cons' (listAppend'
        (digits_uniform (ha.comp hx) hv.fst') (digits_uniform (hw.comp hx) hv.snd')))
  simpa only [prefixBits_adviceRows] using listAppend' hblank htab

/-- Generate the exact memory-checker code from unary widths and clock, with a framed list of
binary address/value pairs for the advice writes. -/
theorem adviceTraceCheck_uniform {α : Type} {enc : α ↪ List Bool} {a w n : α → ℕ}
    {advice : (x : α) → List (Fin (2 ^ a x) × Fin (2 ^ w x))}
    (ha : ComputableInPolyTime a enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime (fun x => (advice x).map fun p => (p.1.val, p.2.val))
      enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => (adviceTraceCheck (a x) (w x) (n x) (advice x)).code)
      enc encCode := by
  let d := fun x => Nat.clog 2 ((advice x).length + n x)
  have hs : ComputableInPolyTime (fun x => (advice x).length) enc encUnary := by
    simpa only [Function.comp_def, List.length_map] using (length_list encCell).comp ht
  have htotal := unary_add' hs hn
  have hd : ComputableInPolyTime d enc encUnary :=
    binary_clog_two.comp (unary_to_binary.comp htotal)
  have hpow : ComputableInPolyTime (fun x => 2 ^ d x) enc encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hd)
      (unary_mul' (const 2) (unary_add' htotal (const 1))) (fun x => by
        by_cases h : (advice x).length + n x = 0
        · simp [d, h]
        · exact (Nat.pow_clog_le_mul Nat.one_lt_two h).trans (by omega))
  have hrows : ComputableInPolyTime (fun x => arity (d x)) enc encUnary := by
    simpa only [arity_eq_two_pow] using hpow
  have hstride := unary_add' (unary_add' ha hw) (const 1)
  have hin := unary_mul' hn hstride
  let ρ := fun x =>
    prefixSources (adviceRows (advice x) (n x)) (length_adviceRows_add (advice x) (n x))
  let ei := Circuit.encWithFinUnary enc (fun x => 2 ^ d x * ((a x + w x) + 1))
  have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hpre : ComputableInPolyTime
      (fun x => (adviceRows (advice x) (n x)).length * ((a x + w x) + 1)) enc encUnary := by
    have he (x : α) : (adviceRows (advice x) (n x)).length = 2 ^ d x - n x := by
      have h := length_adviceRows_add (advice x) (n x)
      change _ + n x = 2 ^ d x at h
      omega
    simp only [he]
    exact unary_mul' (unary_sub' hpow hn) hstride
  have hρ : ComputableInPolyTime
      (fun q : Σ x, Fin (2 ^ d x * ((a x + w x) + 1)) =>
        ((substituteCircuit (ρ q.1)).outputs q.2).toNat) ei encNat := by
    simp only [ρ, prefixWire_eq]
    let hp := hpre.comp hx
    let hb := listGetDWithInput ((prefixBits_uniform ha hw hn hs ht hpow).comp hx) hi false
    exact unary_to_binary.comp (ite_decide (unary_lt' hi hp)
      (unary_add' (hin.comp hx) (hb.ite' (const 1) (const 0))) (unary_sub' hi hp))
  unfold adviceTraceCheck
  exact Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hin)
    (traceCheck_uniform hrows ha hw)
    (recordSubstitution_uniform (ρ := ρ) ha hw (unary_to_binary.comp hin) hrows hρ)

end Cslib.WordRAM.Probe
