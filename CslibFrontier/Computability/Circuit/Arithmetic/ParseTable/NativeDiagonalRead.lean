/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalInput
public import CslibFrontier.Computability.WordRAM.ListArray

/-!
# Reading the fixed diagonal verifier input

The layout puts the extra words at a program-dependent address, the seed
immediately after them and the target after all of the graph advice.
The static tables may be shorter than the allotted space for extra words.

## Main results

* `diagonalStore_read_seed` reads the seed without inspecting the graph advice.
* `diagonalStore_read_padded` recovers the original static region as a memory block.
* `diagonalStore_serialize_length` locates the target for `description_read_target`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 17 and 19][OpenAI2026HamiltonianPermanent]
-/

public noncomputable section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open NativeBoundary CartierRow Jobs
open Turing.MultiTapeTM.Universal.Signed

/-- The fixed start address of `words` inside `description (diagonalStore ...) param target`
when loaded at memory address `0`. -/
@[expose] def diagonalWordsPtr {r : ℕ} (program : List (Jobs.Instruction .exact r)) : ℕ :=
  3 + 4 * program.length + 8

section DiagonalStore

variable {r v h a H : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι]
  [Field F] {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
  (program : List (Jobs.Instruction .exact r))
  (words : List (Fin (2 ^ v))) (param : ι ≃ Fin h) (seed : Index ι (Fin a) H)

/-- The target starts after the seed and the graph advice. -/
theorem diagonalStore_serialize_length
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F) :
    (diagonalStore n R s L program words param seed B e).serialize.length =
      diagonalWordsPtr program + words.length + (h + 2) + (graphColumnAdviceWords B e).length := by
  obtain ⟨front, size, split⟩ := diagonalStore_split n R s L program words param seed B e
  rw [split]
  simp only [List.length_append, List.length_map, List.length_ofFn, diagonalWordsPtr, size,
    Nat.add_assoc]

variable (target : Index ι (Fin a) H) (B : Module.Basis (Fin a) (ZMod p₀) F)
  (e : GraphEvaluatorAdvice ι F)

/-- The extra words occur unchanged at the fixed offset. -/
theorem diagonalStore_read_word {j : ℕ} (hj : j < words.length) :
    let desc := description (diagonalStore n R s L program words param seed B e) param target
    desc[diagonalWordsPtr program + j]?.getD 0 = (words[j]).val := by
  obtain ⟨front, size, split⟩ := diagonalStore_split n R s L program words param seed B e
  dsimp only [description]
  rw [split, diagonalWordsPtr, ← size, List.append_assoc, ← List.getElem?_drop, List.drop_left,
    List.append_assoc, List.getElem?_append_left (by simpa using hj)]
  simp [List.getElem?_eq_getElem hj]

/-- Each word of the seed follows the extra words. -/
theorem diagonalStore_read_seed (j : Fin (h + 2)) :
    let desc := description (diagonalStore n R s L program words param seed B e) param target
    desc[diagonalWordsPtr program + words.length + j.val]?.getD 0 =
      indexWords param (Equiv.refl _) seed j := by
  obtain ⟨front, size, split⟩ := diagonalStore_split n R s L program words param seed B e
  dsimp only [description]
  rw [split, diagonalWordsPtr, ← size, List.append_assoc, Nat.add_assoc,
    ← List.getElem?_drop, List.drop_left, List.append_assoc, List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [List.append_assoc, List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp only [List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some, Fin.eta]

end DiagonalStore

/-- Store the first `size` words, filling unused cells with zero. -/
@[expose] def padWords (v size : ℕ) (raw : List ℕ) (fits : ∀ x ∈ raw, Fits v x) :
    List (Fin (2 ^ v)) :=
  List.ofFn fun i : Fin size =>
    if h : i.val < raw.length then ⟨raw[i.val], fits _ (List.getElem_mem h)⟩
    else ⟨0, Nat.two_pow_pos v⟩

/-- The allocated length is independent of the static data. -/
theorem padWords_length (v size : ℕ) (raw : List ℕ) (fits : ∀ x ∈ raw, Fits v x) :
    (padWords v size raw fits).length = size :=
  List.length_ofFn

/-- An in-range lookup reads the original word or zero beyond the end. -/
theorem padWords_read (v size : ℕ) (raw : List ℕ) (fits : ∀ x ∈ raw, Fits v x)
    {j : ℕ} (hj : j < size) :
    ((padWords v size raw fits)[j]'(by rwa [padWords_length])).val = raw[j]?.getD 0 := by
  simp only [padWords, List.getElem_ofFn]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

/-- A padded description contains the whole static table when its allocation suffices. -/
theorem diagonalStore_read_padded {r v h a H size : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
    (program : List (Jobs.Instruction .exact r)) (raw : List ℕ) (fits : ∀ x ∈ raw, Fits v x)
    (room : raw.length ≤ size) (param : ι ≃ Fin h) (seed target : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F) :
    let store := diagonalStore n R s L program (padWords v size raw fits) param seed B e
    Block.HoldsList (diagonalWordsPtr program) raw
      (fun i => (description store param target)[i]?.getD 0) := by
  intro store j
  have hj := j.isLt.trans_le room
  exact (diagonalStore_read_word n R s L program (padWords v size raw fits) param seed
    target B e (j := j.val) (by rwa [padWords_length])).trans
    ((padWords_read v size raw fits hj).trans (by rw [List.getElem?_eq_getElem j.isLt]; rfl))

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
