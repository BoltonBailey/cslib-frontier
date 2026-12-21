/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowAdjacency
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Uniform public RAM row wiring

A generated circuit turns each guessed status and PC into a request to the single shared
instruction table. Terminal and rejected rows request its one-past-end sentinel.
The correctness theorem covers each slot, including a program counter outside the table.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev params := encProd encNat encUnary

/-- Uniform gates for a tape transformation with a binary parameter and unary width. -/
structure BusFamily (n m : ℕ × ℕ → ℕ) (tape : ℕ × ℕ → List Bool → List Bool) where
  /-- Physical multi-output circuit. -/
  circuitry : (p : ℕ × ℕ) → Circuit signature (n p) (m p)
  /-- Native polynomial-time generation of all gates and outputs. -/
  uniform : ComputableInPolyTime (fun p => (circuitry p).code) (encProd encNat encUnary) encCode
  /-- Uniform polynomial gate bound. -/
  bound : Polynomial ℕ
  /-- Size on the complete parameter encoding. -/
  size_le : ∀ p, (circuitry p).size ≤ bound.eval (2 * (encNat p.1).length + 1 + p.2)
  /-- Correctness at every input, including invalid guesses. -/
  correct : ∀ p x, List.ofFn ((circuitry p).eval interpretation x) = tape p (List.ofFn x)

private theorem compile {n m : ℕ × ℕ → ℕ} {tape : ℕ × ℕ → List Bool → List Bool}
    (hn : ComputableInPolyTime n params encUnary) (hm : ComputableInPolyTime m params encUnary)
    (ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => tape p.1 p.2)
      (encProd params encBits) encBits) (hlen : ∀ p u, (tape p u).length = m p) :
    Nonempty (BusFamily n m tape) := by
  obtain ⟨cs,P,hc,hs,ho⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hn hm ht (fun p u _ => hlen p u)
  refine ⟨⟨cs,hc,P,?_,?_⟩⟩
  · intro p; simpa [params, length_encProd, encUnary_apply] using hs p
  · intro p x
    simpa only [Complexity.evalCircuitOutputs_code] using ho p (List.ofFn x) (by simp)

/-- Parallel array of equal-width word buses. -/
@[expose] def buses {N : ℕ} (k : ℕ) (v : Fin N → ℕ) : BitString (N * k) :=
  BitString.blocksEquiv.symm (fun i => word k (v i))

private def getWord (k : ℕ) (u : List Bool) (i : ℕ) : ℕ :=
  ofBits (BitString.listBlock k u i)

private theorem getWord_buses {N k : ℕ} (v : Fin N → ℕ) (i : Fin N) (hi : Fits k (v i)) :
    getWord k (List.ofFn (buses k v)) i.val = v i := by
  simp only [getWord, BitString.listBlock_ofFn, buses, BitString.block_blocksEquiv_symm,
    ofBits_ofFn, val_equivFin_word hi]

private theorem getWord_poly {α : Type} {enc : α ↪ List Bool} {k : α → ℕ} {u : α → List Bool}
    (hk : ComputableInPolyTime k enc encUnary) (hu : ComputableInPolyTime u enc encBits) (i : ℕ) :
    ComputableInPolyTime (fun p => getWord (k p) (u p) i) enc encNat :=
  bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hu (unary_mul' (const i) hk)) hk)

/-- Compute the capped address of a running row, or the reserved address of an inactive row. -/
def addressTape (p : ℕ × ℕ) (u : List Bool) : List Bool :=
  BitString.lowBits (pcBits p.1) (if getWord p.2 u 0 = 0 then min (getWord p.2 u 1) p.1 else p.1)

/-- Generated address-request circuit, with fields for the guessed status and PC. -/
abbrev AddressFamily := BusFamily (fun p => 2 * p.2) (fun p => pcBits p.1) addressTape

/-- Compile real address-request gates from binary ROM length and unary physical row width. -/
theorem exists_address : Nonempty AddressFamily := by
  have hl := fst encNat encUnary
  have hk := snd encNat encUnary
  have hbits : ComputableInPolyTime (fun p : ℕ × ℕ => pcBits p.1) params encUnary := by
    unfold pcBits; exact binary_clog_two.comp (binary_add' hl (const 1))
  apply compile (unary_mul' (const 2) hk) hbits _ (by simp [addressTape])
  let par := fst params encBits
  have hlen := hl.comp par
  have hx := snd params encBits
  have h0 := getWord_poly (hk.comp par) hx 0
  have h1 := getWord_poly (hk.comp par) hx 1
  unfold addressTape
  apply bitsLow (hbits.comp par)
  exact ite_decide (by fun_prop) (binary_min' h1 hlen) hlen

/-- The public status, value and register columns of a trace row at fixed word width. -/
abbrev Row (r k : ℕ) := Column r → Fin (2 ^ k)

/-- Read the two certified header fields in physical bit order. -/
@[expose] def header {r k : ℕ} (y : Row r k) : BitString (2 * k) :=
  buses k ![(y .status).val,(y .value).val]

private theorem lowBits_word (n x : ℕ) :
    BitString.lowBits n x = List.ofFn (word n x) := by
  rw [word, ← BitString.lowBits_eq_ofFn_equivFin_symm, Fin.val_ofNat,
    BitString.lowBits_mod_two_pow]

/-- The computed address is exact, including the out-of-bounds and terminal cases. -/
theorem address_correct (f : AddressFamily) {r k : ℕ} (L : ℕ) (y : Row r k) :
    (f.circuitry (L,k)).eval interpretation (header y) =
      word (pcBits L) (if (y .status).val = 0 then min (y .value).val L else L) := by
  apply List.ofFn_inj.mp
  rw [f.correct]
  have h0 := getWord_buses (k := k) ![(y .status).val,(y .value).val] 0 (y .status).isLt
  have h1 := getWord_buses (k := k) ![(y .status).val,(y .value).val] 1 (y .value).isLt
  simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  unfold header
  simp only [addressTape, h0, h1]
  exact lowBits_word _ _

/-- Attach the generated address bank to one shared ROM and all of its request outputs. -/
@[expose] def fetchRows (f : AddressFamily) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r)) :
    Circuit signature (t * (2 * k)) (t * aluWidth w) :=
  (fetch w t p).comp ((f.circuitry (p.length, k)).replicate t)

/-- The complete address preparation has additive per-row cost and keeps the single ROM. -/
theorem size_fetchRows (f : AddressFamily) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r)) :
    (fetchRows f w k t p).size ≤ (fetch w t p).size +
      t * f.bound.eval (2 * (encNat p.length).length + 1 + k) := by
  simp only [fetchRows, Circuit.size_comp, Circuit.size_replicate]
  have h := Nat.mul_le_mul_left t (f.size_le (p.length,k))
  dsimp only at h
  omega

/-- Each row returns the requested instruction fields with operands truncated to `w` bits.
A terminal row always selects the faulting sentinel, even when its value aliases a valid PC. -/
theorem fetchRows_correct (f : AddressFamily) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r))
    (ys : Fin t → Row r k) (j : Fin t) :
    let bits := BitString.blocksEquiv.symm (fun i => header (ys i))
    BitString.block ((fetchRows f w k t p).eval interpretation bits) j =
      decoded w (fields (if ((ys j) .status).val = 0 then p[((ys j) .value).val]? else none)) := by
  dsimp only
  rw [fetchRows, Circuit.eval_comp, eval_fetch, Circuit.eval_replicate, block_blockMap]
  simp only [BitString.block_blocksEquiv_symm, address_correct]
  have cap : Fits (pcBits p.length)
      (if ((ys j) .status).val = 0 then min ((ys j) .value).val p.length else p.length) := by
    split
    · exact (min_le_right _ _).trans_lt (pc_table_bounds _).1
    · exact (pc_table_bounds _).1
  simp only [val_equivFin_word cap]
  split
  · by_cases hs : ((ys j) .value).val < p.length
    · rw [min_eq_left hs.le]
    · rw [min_eq_right (by omega),
        List.getElem?_eq_none (by omega : p.length ≤ ((ys j) .value).val)]
      simp
  · simp

/-! ## Selecting the running or terminal comparison words -/

private def words (k : ℕ) (v : Fin 10 → ℕ) : List Bool :=
  (List.finRange 10).flatMap (fun i => BitString.lowBits k (v i))

private theorem words_poly {α : Type} {enc : α ↪ List Bool} {k : α → ℕ}
    (v : α → Fin 10 → ℕ) (hk : ComputableInPolyTime k enc encUnary)
    (hv : ∀ i, ComputableInPolyTime (fun x => v x i) enc encNat) :
    ComputableInPolyTime (fun x => words (k x) (v x)) enc encBits := by
  suffices ∀ is : List (Fin 10), ComputableInPolyTime
      (fun x => is.flatMap (fun i => BitString.lowBits (k x) (v x i))) enc encBits from
    this (List.finRange 10)
  intro is
  induction is with
  | nil => exact const []
  | cons i is ih => exact bitsAppend (bitsLow hk (hv i)) ih

private theorem words_eq {k : ℕ} (v : Fin 10 → ℕ) :
    words k v = List.ofFn (buses k v) := by
  rw [buses, BitString.ofFn_blocksEquiv_symm]
  simp only [words, List.flatMap_def, List.ofFn_eq_map, lowBits_word]

/-- Terminal selection on thirteen physical words. The first ten words are an unchanged
running comparison. The final three are the prior status, load claim, and binary choice. -/
@[expose] def normalize (v : Fin 13 → ℕ) (i : Fin 10) : ℕ :=
  if v 10 = 0 then v (Fin.castLE (by decide) i)
  else
    let ok := v 11 = 0 ∧ v 12 = 0
    let mode := if ok then (if v 10 = 1 then 4 else if v 10 = 2 then 2 else 0) else 0
    let a := if ok ∧ v 10 = 1 then v 5 else 0
    if i = 0 then mode else if i = 1 then a else if i = 4 then v 4 else if i = 9 then v 9 else 0

/-- Tape evaluator selecting the complete inputs of one successor-word comparator. -/
def selectTape (p : ℕ × ℕ) (u : List Bool) : List Bool :=
  words p.2 (normalize (fun i => getWord p.2 u i.val))

/-- The row width controls both the terminal selector and its physical output buses. -/
abbrev SelectFamily := BusFamily (fun p => 13 * p.2) (fun p => 10 * p.2) selectTape

/-- Generate the terminal/active choice gates, including both canonical padding tests. -/
theorem exists_select : Nonempty SelectFamily := by
  have hk := snd encNat encUnary
  apply compile (unary_mul' (const 13) hk) (unary_mul' (const 10) hk) _ ?_
  · let par := fst params encBits
    have hw := hk.comp par
    have hu := snd params encBits
    apply words_poly _ hw
    intro i
    have hv (j : Fin 13) := getWord_poly hw hu j.val
    have hcmp := hv (Fin.castLE (by decide) i)
    have h4 := hv 4
    have h5 := hv 5
    have h9 := hv 9
    have h10 := hv 10
    have h11 := hv 11
    have h12 := hv 12
    unfold normalize
    dsimp only
    apply ite_decide (by fun_prop) hcmp
    split_ifs <;> fun_prop
  · intro p u
    unfold selectTape words
    simp [List.length_flatMap]
    omega

/-- The selector reads the status, claim and choice exactly. The forwarded words and the
output modes need no fit hypotheses because both buses retain the same low bits. -/
theorem select_correct (f : SelectFamily) (k : ℕ) (v : Fin 13 → ℕ)
    (hs : Fits k (v 10)) (hq : Fits k (v 11)) (hb : Fits k (v 12)) :
    (f.circuitry (0, k)).eval interpretation (buses k v) = buses k (normalize v) := by
  apply List.ofFn_inj.mp
  rw [f.correct, selectTape, words_eq]
  let u : Fin 13 → ℕ := fun i => getWord k (List.ofFn (buses k v)) i.val
  have hu (i : Fin 13) : word k (u i) = word k (v i) := by
    simp only [u, getWord, BitString.listBlock_ofFn, buses, BitString.block_blocksEquiv_symm,
      ofBits_ofFn, word, Equiv.apply_symm_apply]
    apply congrArg (BitString.equivFin k).symm
    apply Fin.ext
    simp only [Fin.val_ofNat, Nat.mod_mod]
  change List.ofFn (buses k (normalize u)) = _
  apply congrArg List.ofFn
  apply congrArg BitString.blocksEquiv.symm
  funext i
  have h10 : u 10 = v 10 := getWord_buses v 10 hs
  have h11 : u 11 = v 11 := getWord_buses v 11 hq
  have h12 : u 12 = v 12 := getWord_buses v 12 hb
  simp only [normalize, h10, h11, h12]
  split_ifs <;> first | rfl | exact hu _

end Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring
