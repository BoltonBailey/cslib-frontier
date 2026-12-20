/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SortingTrace
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Boolean.Sorting.StepEncoding
import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Polynomial-time generation of traced bitonic networks

The row count is supplied in unary, so taking its binary logarithm recovers the depth.
Each iteration constructs ascending and descending merge and sort circuits together with
the two inverse circuits. The final row count and record widths bound all intermediate
codes. This accounts for the size of the input to each iteration, even when one record
has width zero.

## Main results

* `bitonicSortTraceCircuit.uniform_with_inverse` generates the traced sorter and the
  circuit that reverses its saved decisions on new payloads.
* `bitonicSortTraceCircuit.sortTraceSize_uniform` computes the number of decisions in unary.
* `bitonicSortCircuit.uniform` generates the ascending circuit without the trace outputs.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968].
* The sorting backend builds on
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction].
-/

public section

namespace Cslib.Circuits.Boolean.bitonicSortTraceCircuit

open Turing.MultiTapeTM ComputableInPolyTime BitonicSort

/-- The circuits for one depth, with the public input retained for the key and widths. -/
private structure State (α : Type) (r v : α → ℕ) where
  input : α
  rows : ℕ
  mergeControls : ℕ
  sortControls : ℕ
  mergeUp : Circuit signature (rows * r input) (mergeControls * 2 + rows * r input)
  mergeDown : Circuit signature (rows * r input) (mergeControls * 2 + rows * r input)
  sortUp : Circuit signature (rows * r input) (sortControls * 2 + rows * r input)
  sortDown : Circuit signature (rows * r input) (sortControls * 2 + rows * r input)
  unmerge : Circuit signature (mergeControls * 2 + rows * v input) (rows * v input)
  unsort : Circuit signature (sortControls * 2 + rows * v input) (rows * v input)

private def codeWord {n m : ℕ} (c : Circuit signature n m) : List Bool := encCode c.code

private theorem codeWord_injective {n m : ℕ} :
    Function.Injective (codeWord : Circuit signature n m → List Bool) :=
  encCode.injective.comp Circuit.code_injective

section Encoding

variable {α : Type}

/-- The state frames its original input, unary counts, and six gate codes in field order. -/
private enc_structure encState (r : α → ℕ) (v : α → ℕ) (enc : α ↪ List Bool) :
    State α r v where
  input : enc, rows : encUnary, mergeControls : encUnary, sortControls : encUnary,
  mergeUp : (@codeWord (rows * r input) (mergeControls * 2 + rows * r input))
    using codeWord_injective,
  mergeDown : codeWord using codeWord_injective,
  sortUp : codeWord using codeWord_injective,
  sortDown : codeWord using codeWord_injective,
  unmerge : (@codeWord (mergeControls * 2 + rows * v input) (rows * v input))
    using codeWord_injective,
  unsort : codeWord using codeWord_injective

end Encoding

private def stateAt {α : Type} {r k : α → ℕ} (v : α → ℕ)
    (key : (x : α) → Fin (k x) → Fin (r x)) (i : ℕ) (x : α) : State α r v :=
  ⟨x, arity i, mergeTraceSize i, sortTraceSize i,
    bitonicMergeTraceCircuit (key x) i true, bitonicMergeTraceCircuit (key x) i false,
    bitonicSortTraceCircuit (key x) i true, bitonicSortTraceCircuit (key x) i false,
    bitonicUnmergeCircuit (v x) i, bitonicUnsortCircuit (v x) i⟩

private def next {α : Type} {r k v : α → ℕ} (key : (x : α) → Fin (k x) → Fin (r x))
    (s : State α r v) : State α r v :=
  let mu := chain (layer (key s.input) s.rows true) (halves s.mergeUp s.mergeUp)
  let md := chain (layer (key s.input) s.rows false) (halves s.mergeDown s.mergeDown)
  let su := halves s.sortUp s.sortDown
  let um := unchain (unlayer s.rows (v s.input)) (unhalves s.unmerge s.unmerge)
  ⟨s.input, s.rows + s.rows, s.rows + (s.mergeControls + s.mergeControls),
    (s.sortControls + s.sortControls) + (s.rows + (s.mergeControls + s.mergeControls)),
    mu, md, chain su mu, chain su md, um, unchain (unhalves s.unsort s.unsort) um⟩

private theorem iterate_next {α : Type} {r k v : α → ℕ}
    (key : (x : α) → Fin (k x) → Fin (r x)) (i : ℕ) (x : α) :
    (next (v := v) key)^[i] (stateAt v key 0 x) = stateAt v key i x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem init_uniform {α : Type} {enc : α ↪ List Bool} {k r v : α → ℕ}
    (key : (x : α) → Fin (k x) → Fin (r x))
    (hr : ComputableInPolyTime r enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (stateAt v key 0) enc (encState r v enc) := by
  let f (x : α) : Circuit signature (arity 0 * r x) (0 + arity 0 * r x) :=
    Circuit.wiring signature (Fin.addCases Fin.elim0 id)
  let u (x : α) : Circuit signature (0 + arity 0 * v x) (arity 0 * v x) :=
    Circuit.wiring signature (Fin.natAdd 0)
  have hf : ComputableInPolyTime (fun x => (f x).code) enc encCode := by
    unfold f
    apply Circuit.computableInPolyTime_code_wiring
      (unary_add' (const 0) (unary_mul' (const (arity 0)) hr))
    refine (Circuit.computableInPolyTime_withFinUnary_val_binary id').of_enc_eq ?_
    rintro ⟨x, j⟩
    refine Fin.addCases (fun i => i.elim0) (fun i => ?_) j
    simp only [Fin.addCases_right, id_eq, Fin.val_natAdd, Nat.zero_add]
  have hu : ComputableInPolyTime (fun x => (u x).code) enc encCode := by
    unfold u
    apply Circuit.computableInPolyTime_code_wiring (unary_mul' (const (arity 0)) hv)
    exact (Circuit.computableInPolyTime_withFinUnary_val_binary id').of_enc_eq (fun _ => by simp)
  have hfw := hf.of_enc_eq (encD := encBits) (g := fun x => codeWord (f x)) (fun _ => rfl)
  have hbw := hu.of_enc_eq (encD := encBits) (g := fun x => codeWord (u x)) (fun _ => rfl)
  exact encState_mk_polyTime r v enc id' (const (arity 0)) (const 0) (const 0)
    hfw hfw hfw hfw hbw hbw

private theorem next_uniform {α : Type} {enc : α ↪ List Bool} {k r v : α → ℕ}
    {key : (x : α) → Fin (k x) → Fin (r x)}
    (hr : ComputableInPolyTime r enc encUnary) (hv : ComputableInPolyTime v enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hkey : ComputableInPolyTime (fun q : Σ x, Fin (k x) => (key q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (next (v := v) key) (encState r v enc) (encState r v enc) := by
  let es := encState r v enc
  have hx := encState_input_polyTime r v enc (id' (encIn := es))
  have hn := encState_rows_polyTime r v enc (id' (encIn := es))
  have hm := encState_mergeControls_polyTime r v enc (id' (encIn := es))
  have hs := encState_sortControls_polyTime r v enc (id' (encIn := es))
  have hrow := hr.comp hx
  have hval := hv.comp hx
  have htwo := unary_add' hn hn
  have hhalf := unary_to_binary.comp (unary_mul' hn hrow)
  have htotal := unary_to_binary.comp (unary_mul' htwo hrow)
  have hkeys : ComputableInPolyTime (fun q : Σ s : State α r v, Fin (k s.input) =>
      (key q.1.input q.2).val) (Circuit.encWithFinUnary es (k ∘ State.input)) encNat := by
    let ei := Circuit.encWithFinUnary es (k ∘ State.input)
    have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have hq := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    exact hkey.comp (((hx.comp hp).prod hq).of_enc_eq
      (g := fun q => ⟨q.1.input, q.2⟩) (fun _ => rfl))
  have hmu := (encState_mergeUp_polyTime r v enc (id' (encIn := es))).of_enc_eq
    (encD := encCode) (g := fun s => s.mergeUp.code) (fun _ => rfl)
  have hmd := (encState_mergeDown_polyTime r v enc (id' (encIn := es))).of_enc_eq
    (encD := encCode) (g := fun s => s.mergeDown.code) (fun _ => rfl)
  have hsu := (encState_sortUp_polyTime r v enc (id' (encIn := es))).of_enc_eq
    (encD := encCode) (g := fun s => s.sortUp.code) (fun _ => rfl)
  have hsd := (encState_sortDown_polyTime r v enc (id' (encIn := es))).of_enc_eq
    (encD := encCode) (g := fun s => s.sortDown.code) (fun _ => rfl)
  have hum := (encState_unmerge_polyTime r v enc (id' (encIn := es))).of_enc_eq
    (encD := encCode) (g := fun s => s.unmerge.code) (fun _ => rfl)
  have hus := (encState_unsort_polyTime r v enc (id' (encIn := es))).of_enc_eq
    (encD := encCode) (g := fun s => s.unsort.code) (fun _ => rfl)
  have layerCode (up : Bool) :=
    layer_uniform (key := fun s : State α r v => key s.input) up hn hrow (hk.comp hx) hkeys
  have mu := chain_uniform htotal (unary_to_binary.comp hn) (layerCode true)
    (halves_uniform hhalf hmu hmu)
  have md := chain_uniform htotal (unary_to_binary.comp hn) (layerCode false)
    (halves_uniform hhalf hmd hmd)
  have sh := halves_uniform hhalf hsu hsd
  have cm := unary_add' hn (unary_add' hm hm)
  have cs := unary_add' hs hs
  have su := chain_uniform htotal (unary_to_binary.comp cs) sh mu
  have sd := chain_uniform htotal (unary_to_binary.comp cs) sh md
  have um := unchain_uniform hn (unary_add' hm hm)
    (unlayer_uniform hn hval) (unhalves_uniform hm hm hum hum)
  have us := unchain_uniform cs cm (unhalves_uniform hs hs hus hus) um
  exact encState_mk_polyTime r v enc hx htwo cm (unary_add' cs cm)
    (mu.of_enc_eq (fun _ => rfl)) (md.of_enc_eq (fun _ => rfl))
    (su.of_enc_eq (fun _ => rfl)) (sd.of_enc_eq (fun _ => rfl))
    (um.of_enc_eq (fun _ => rfl)) (us.of_enc_eq (fun _ => rfl))

private theorem size_chain {input a b n m r : ℕ}
    (first : Circuit signature input (a * 2 + n * r))
    (second : Circuit signature (n * r) (b * 2 + m * r)) :
    (chain first second).size = first.size + second.size := by
  simp only [chain, Circuit.id, Circuit.size_comp, Circuit.size_parallel, Circuit.size_wiring,
    Nat.zero_add, Nat.add_zero]

private theorem size_unchain {a b n r : ℕ}
    (first : Circuit signature (a * 2 + n * r) (n * r))
    (second : Circuit signature (b * 2 + n * r) (n * r)) :
    (unchain first second).size = second.size + first.size := by
  simp only [unchain, select, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_wiringOn, Nat.zero_add]

private theorem merge_size_le {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) (up : Bool) :
    (bitonicMergeTraceCircuit key d up).size ≤ (bitonicSortTraceCircuit key d up).size := by
  cases d with
  | zero => exact le_rfl
  | succ d =>
    have hsz : (bitonicSortTraceCircuit key (d + 1) up).size =
        (halves (bitonicSortTraceCircuit key d true)
          (bitonicSortTraceCircuit key d false)).size +
        (bitonicMergeTraceCircuit key (d + 1) up).size :=
      size_chain _ (bitonicMergeTraceCircuit key (d + 1) up)
    omega

private theorem unmerge_size_le (r d : ℕ) :
    (bitonicUnmergeCircuit r d).size ≤ (bitonicUnsortCircuit r d).size := by
  cases d with
  | zero => exact le_rfl
  | succ d =>
    have hsz : (bitonicUnsortCircuit r (d + 1)).size =
        (bitonicUnmergeCircuit r (d + 1)).size +
        (unhalves (bitonicUnsortCircuit r d) (bitonicUnsortCircuit r d)).size :=
      size_unchain _ (bitonicUnmergeCircuit r (d + 1))
    omega

private def codeBound (ports gates : ℕ) : ℕ :=
  2 * gates * (23 + 8 * (ports + gates)) + 1 + ports * (2 * (ports + gates) + 1)

private theorem codeBound_le {n m ports gates : ℕ} (c : Circuit signature n m)
    (hi : n ≤ ports) (ho : m ≤ ports) (hg : c.size ≤ gates) :
    (codeWord c).length ≤ codeBound ports gates := by
  refine (length_encCode_le c).trans ?_
  unfold codeBound
  gcongr

private def stateBudget (inputLength d n k r v : ℕ) : ℕ :=
  let t := d * (d + 1) * n
  let ports := 2 * t + n * (r + v)
  let gates := t * (6 * k + 6 * r + 6 * v + 2)
  2 * inputLength + 2 * n + 4 * t + 11 * codeBound ports gates + 9

private theorem stateBudget_uniform {α : Type} {enc : α ↪ List Bool} {d n k r v : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => stateBudget (enc x).length (d x) (n x) (k x) (r x) (v x))
      enc encUnary := by
  let hlen := encoding_length enc
  let ht := unary_mul' (unary_mul' hd (unary_add' hd (const 1))) hn
  let hp := unary_add' (unary_mul' (const 2) ht) (unary_mul' hn (unary_add' hr hv))
  let h6 {f : α → ℕ} (h : ComputableInPolyTime f enc encUnary) := unary_mul' (const 6) h
  let hg := unary_mul' ht (unary_add' (unary_add' (unary_add' (h6 hk) (h6 hr)) (h6 hv)) (const 2))
  let hpg := unary_add' hp hg
  let hcode := unary_add'
    (unary_add' (unary_mul' (unary_mul' (const 2) hg)
      (unary_add' (const 23) (unary_mul' (const 8) hpg))) (const 1))
    (unary_mul' hp (unary_add' (unary_mul' (const 2) hpg) (const 1)))
  exact unary_add' (unary_add' (unary_add'
    (unary_add' (unary_mul' (const 2) hlen) (unary_mul' (const 2) hn))
    (unary_mul' (const 4) ht)) (unary_mul' (const 11) hcode)) (const 9)

private theorem stateAt_bounded {α : Type} (enc : α ↪ List Bool) {k r v : α → ℕ}
    (key : (x : α) → Fin (k x) → Fin (r x)) (x : α) {i d : ℕ} (hi : i ≤ d) :
    (encState r v enc (stateAt v key i x)).length ≤
      stateBudget (enc x).length d (arity d) (k x) (r x) (v x) := by
  let n := arity d
  let t := d * (d + 1) * n
  let ports := 2 * t + n * (r x + v x)
  let gates := t * (6 * k x + 6 * r x + 6 * v x + 2)
  have hn : arity i ≤ n := by
    simpa only [n, arity_eq_two_pow] using Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have hm : mergeTraceSize i ≤ sortTraceSize i := by
    cases i <;> simp [mergeTraceSize, sortTraceSize]
  have ht : sortTraceSize i ≤ t := by
    have h : i * (i + 1) * arity i ≤ t := by dsimp only [t]; gcongr
    rw [arity_eq_two_pow, ← four_mul_sortTraceSize] at h
    omega
  have hports {j w : ℕ} (hj : j ≤ t) (hw : w ≤ r x + v x) :
      j * 2 + arity i * w ≤ ports := by
    dsimp only [ports]
    rw [Nat.mul_comm 2 t]
    gcongr
  have hrp : arity i * r x ≤ ports := (Nat.le_add_left _ _).trans
    (hports (j := 0) (by omega) (Nat.le_add_right _ _))
  have hvp : arity i * v x ≤ ports := (Nat.le_add_left _ _).trans
    (hports (j := 0) (by omega) (Nat.le_add_left _ _))
  have hsg (up : Bool) : (bitonicSortTraceCircuit (key x) i up).size ≤ gates := by
    rw [size_bitonicSortTraceCircuit]
    exact Nat.mul_le_mul ht (by omega)
  have hug : (bitonicUnsortCircuit (v x) i).size ≤ gates := by
    rw [size_bitonicUnsortCircuit]
    exact Nat.mul_le_mul ht (by omega)
  have hmerge (up : Bool) :=
    codeBound_le (bitonicMergeTraceCircuit (key x) i up) hrp
      (hports (hm.trans ht) (Nat.le_add_right _ _)) ((merge_size_le _ _ _).trans (hsg up))
  have hsort (up : Bool) :=
    codeBound_le (bitonicSortTraceCircuit (key x) i up) hrp
      (hports ht (Nat.le_add_right _ _)) (hsg up)
  have hunmerge :=
    codeBound_le (bitonicUnmergeCircuit (v x) i) (hports (hm.trans ht) (Nat.le_add_left _ _))
      hvp ((unmerge_size_le _ _).trans hug)
  have hunsort :=
    codeBound_le (bitonicUnsortCircuit (v x) i) (hports ht (Nat.le_add_left _ _)) hvp hug
  have hmu := hmerge true
  have hmd := hmerge false
  have hsu := hsort true
  have hsd := hsort false
  simp only [encState_apply, encStateFields, stateAt, length_encProd, encUnary_apply,
    List.length_replicate, encBits_apply]
  change _ ≤ 2 * (enc x).length + 2 * n + 4 * t + 11 * codeBound ports gates + 9
  omega

/-- Compute the sorter depth in unary from its unary row count. -/
theorem depth_uniform {α : Type} {enc : α ↪ List Bool} {d : α → ℕ}
    (hn : ComputableInPolyTime (fun x => arity (d x)) enc encUnary) :
    ComputableInPolyTime d enc encUnary := by
  simpa only [Function.comp_def, arity_eq_two_pow, Nat.log_pow (by decide : 1 < 2)]
    using unary_log_two.comp hn

/-- Given the actual row count in unary, generate the exact traced sorter and its inverse
in polynomial time. The inverse can act on payloads of a different width. -/
theorem uniform_with_inverse {α : Type} {enc : α ↪ List Bool} {d k r v : α → ℕ}
    {key : (x : α) → Fin (k x) → Fin (r x)}
    (hn : ComputableInPolyTime (fun x => arity (d x)) enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hv : ComputableInPolyTime v enc encUnary)
    (hkey : ComputableInPolyTime (fun q : Σ x, Fin (k x) => (key q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (fun x => (bitonicSortTraceCircuit (key x) (d x) true).code) enc encCode ∧
    ComputableInPolyTime (fun x => (bitonicUnsortCircuit (v x) (d x)).code) enc encCode := by
  have hd := depth_uniform hn
  have hb := stateBudget_uniform hd hn hk hr hv
  let start := stateAt v key 0
  let step := next (v := v) key
  have h : ComputableInPolyTime (fun x => step^[d x] (start x)) enc (encState r v enc) :=
    iterate (init := start) (step := step) hd (init_uniform key hr hv) (next_uniform hr hv hk hkey)
      (polyBounded hb) (fun x i hi => (congrArg (fun s => (encState r v enc s).length)
        (iterate_next (v := v) key i x)).le.trans (stateAt_bounded enc key x hi))
  have h' : ComputableInPolyTime (fun x => stateAt v key (d x) x) enc (encState r v enc) :=
    funext (fun x => iterate_next (v := v) key (d x) x) ▸ h
  constructor
  · exact (encState_sortUp_polyTime r v enc h').of_enc_eq (fun _ => rfl)
  · exact (encState_unsort_polyTime r v enc h').of_enc_eq (fun _ => rfl)

/-- Compute in unary the number of controls retained by the sorter from its row count. -/
theorem sortTraceSize_uniform {α : Type} {enc : α ↪ List Bool} {d : α → ℕ}
    (hn : ComputableInPolyTime (fun x => arity (d x)) enc encUnary) :
    ComputableInPolyTime (fun x => sortTraceSize (d x)) enc encUnary := by
  have hd := depth_uniform hn
  have he (i : ℕ) : sortTraceSize i = i * (i + 1) * arity i / 4 := by
    rw [arity_eq_two_pow, ← four_mul_sortTraceSize]
    omega
  simp only [he]
  exact unary_div' (unary_mul' (unary_mul' hd (unary_add' hd (const 1))) hn) (const 4)

end Cslib.Circuits.Boolean.bitonicSortTraceCircuit

namespace Cslib.Circuits.Boolean.bitonicSortCircuit

open Turing.MultiTapeTM ComputableInPolyTime BitonicSort bitonicSortTraceCircuit

/-- Generate the exact ascending sorter code, retaining only its record outputs. -/
theorem uniform {α : Type} {enc : α ↪ List Bool} {d k r : α → ℕ}
    {key : (x : α) → Fin (k x) → Fin (r x)}
    (hn : ComputableInPolyTime (fun x => arity (d x)) enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hkey : ComputableInPolyTime (fun q : Σ x, Fin (k x) => (key q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (fun x => (bitonicSortCircuit (key x) (d x) true).code) enc encCode := by
  have htr := (uniform_with_inverse (v := fun _ => 0) hn hk hr (const 0) hkey).1
  have hs := unary_mul' (sortTraceSize_uniform hn) (const 2)
  have hw := unary_mul' hn hr
  let ei := Circuit.encWithFinUnary enc (fun x => arity (d x) * r x)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have he : ComputableInPolyTime (fun x => decide (r x = 0)) enc encBool := by
    exact (unary_beq hr (const 0)).of_enc_eq
      (fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by simp)))
  unfold bitonicSortCircuit
  apply Circuit.computableInPolyTime_code_ite he (Circuit.computableInPolyTime_code_id hw)
  apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hw) _ htr
  exact Circuit.computableInPolyTime_code_wiring hw
    (unary_to_binary.comp (unary_add' (hs.comp hp) hi))

end Cslib.Circuits.Boolean.bitonicSortCircuit
