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

private theorem lowBits_word (n x : ℕ) (h : Fits n x) :
    BitString.lowBits n x = List.ofFn (word n x) := by
  have e : (Fin.ofNat (2 ^ n) x) = (⟨x,h⟩ : Fin (2 ^ n)) := Fin.ext (Nat.mod_eq_of_lt h)
  unfold word
  rw [e]
  exact BitString.lowBits_eq_ofFn_equivFin_symm n (⟨x,h⟩ : Fin (2 ^ n))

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
  apply lowBits_word
  split <;> exact (by first | exact (min_le_right _ _).trans_lt (pc_table_bounds L).1
                            | exact (pc_table_bounds L).1)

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

end Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring
