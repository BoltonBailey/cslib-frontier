/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordVerifier

/-!
# The packed coefficient-verifier input

Reserve zeroed record storage before the signed wiring bits and dense exponent query.
After the guessed records are installed the checker can read all three regions without
overwriting them. The packed layout also includes every scratch bank and the pending stack.

## Main results

* `packedLayout_valid` verifies the layout against the coefficient checker.
* `inputMemory_fits` bounds the stored words and `initial_bounded` bounds the machine state.
* `space_eq` and `ticks_eq` give the exact workspace size and the configured clock budget.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
open Cslib.WordRAM Traversal

/-- A contiguous allocation for all read-only inputs, followed by the reusable leaf bank,
address stream, shared parameter bank and the preorder stack. -/
@[expose] def packedLayout (s n k p : ℕ) : CoefficientQuery.Layout :=
  let wires := (p * k) * 6
  let query := wires + p * n
  let leaves := query + counterSpan (n * 2) s n
  let addresses := leaves + n * 2
  ⟨0, wires, query, leaves, addresses, addresses + p * k⟩

/-- Total number of memory cells, including the largest pending stack. -/
@[expose] def space (s n k p : ℕ) := stackBase (packedLayout s n k p) s n + 2 * (1 + k)

/-- The wire array ends at the dense query, before all the scratch regions. -/
theorem packedLayout_query_le_space (s n k p : ℕ) :
    (packedLayout s n k p).query ≤ space s n k p := by
  dsimp only [space, stackBase, packedLayout]
  omega

/-- The guessed words occupy the initial segment before the wires. -/
theorem records_fit {w s n k p : ℕ} (h : Fits w (space s n k p)) :
    Fits w (p * k * 6) :=
  h.of_le ((Nat.le_add_right _ (p * n)).trans (packedLayout_query_le_space s n k p))

/-- The packed layout satisfies the native checker's separation and capacity bounds. -/
theorem packedLayout_valid {s n k p w : ℕ} (h : Fits w (space s n k p)) (hp : Fits w p) :
    (packedLayout s n k p).Valid w s n k p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hp⟩
  · change 0 + p * (6 * k) ≤ p * k * 6 + p * n + _
    rw [Nat.mul_comm 6 k, ← Nat.mul_assoc, Nat.zero_add]
    omega
  · exact Nat.le_add_right _ _
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact h.of_le (Nat.le_add_right _ _)

private abbrev cells (s n k p : ℕ) := p * k * 6 + (p * n + counterSpan (n * 2) s n)

private def image {s n p : ℕ} (k : ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) :
    Fin (cells s n k p) → ℕ :=
  Fin.append (fun _ : Fin (p * k * 6) => 0) (Fin.append (fun j : Fin (p * n) =>
      let (i, k) := finProdFinEquiv.symm j
      (words i k).toNat) (fun j => ν ((counterIndex (n * 2) s n).symm j)))

/-- The initial memory reserves six zero words per record, then stores one bit per signed
wiring position, and one target multiplicity per parameter in mixed-radix order. -/
def inputMemory {s n p : ℕ} (k : ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (a : ℕ) : ℕ :=
  if h : a < cells s n k p then image k words ν ⟨a, h⟩ else 0

private theorem read_image {s n p : ℕ} (k : ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ)
    (j : Fin (cells s n k p)) :
    inputMemory k words ν j.val = image k words ν j := by simp [inputMemory, j.isLt]

/-- Until the record area is populated, every certificate field reads as zero. -/
theorem inputMemory_blank {s n p : ℕ} (k : ℕ) (words : Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) (a : ℕ) (ha : a < p * k * 6) :
    inputMemory k words ν a = 0 := by
  let i : Fin (p * k * 6) := ⟨a, ha⟩
  change inputMemory k words ν (Fin.castAdd (p * n + counterSpan (n * 2) s n) i).val = 0
  rw [read_image, image, Fin.append_left]

/-- Every address beyond the packed query starts at zero. -/
theorem inputMemory_of_cells_le {s n p : ℕ} (k : ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (a : ℕ)
    (ha : p * k * 6 + (p * n + counterSpan (n * 2) s n) ≤ a) :
    inputMemory k words ν a = 0 := by
  rw [inputMemory, dite_eq_right (Nat.not_lt.mpr ha)]

/-- Read one signed wiring bit of one processor. -/
theorem inputMemory_wire {s n p : ℕ} (k : ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (i : Fin p) (j : Fin n) :
    inputMemory k words ν ((packedLayout s n k p).wires + i.val * n + j.val) =
      (words i j).toNat := by
  let pos := finProdFinEquiv (i, j)
  let ix := Fin.natAdd (p * k * 6) (Fin.castAdd (counterSpan (n * 2) s n) pos)
  have he : (packedLayout s n k p).wires + i.val * n + j.val = ix.val := by
    simp only [packedLayout, ix, pos, finProdFinEquiv, Fin.val_natAdd, Fin.val_castAdd,
      Equiv.coe_fn_mk]
    ac_rfl
  rw [he, read_image]
  simp only [ix, image, Fin.append_left, Fin.append_right, pos, Equiv.symm_apply_apply]

/-- Read the target exponent of one parameter. -/
theorem inputMemory_query {s n p : ℕ} (k : ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (a : Param (n * 2) s n) :
    inputMemory k words ν ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) =
      ν a := by
  let ix := Fin.natAdd (p * k * 6) (Fin.natAdd (p * n) (counterIndex (n * 2) s n a))
  rw [show (packedLayout s n k p).query + (counterIndex (n * 2) s n a).val = ix.val from
    Nat.add_assoc _ _ _, read_image]
  simp [ix, image, Fin.append_right]

/-- Exact number of memory cells in the contiguous layout. -/
theorem space_eq (s n k p : ℕ) :
    space s n k p = (7 * k + n) * p + 2 * counterSpan (n * 2) s n + 2 * n + 2 * (1 + k) := by
  unfold space stackBase packedLayout
  dsimp only
  ring

/-- The clock budget is linear in the records and one dense parameter scan. -/
theorem ticks_eq (s n k p : ℕ) :
    ticks s n k p = (104 * k + 22 * n + 60) * p + 14 * counterSpan (n * 2) s n + 16 := by
  unfold ticks CoefficientQuery.ticks LeafBatch.ticks
  ring

/-- For the actual certificate length, the processor-dependent part of the clock costs at
most `230 * n + 60` ticks per processor. -/
theorem ticks_parse_le (s n p : ℕ) :
    ticks s n (2 * n - 1) p ≤ (230 * n + 60) * p + 14 * counterSpan (n * 2) s n + 16 := by
  rw [ticks_eq]
  gcongr
  omega

/-- Every cell in the input image fits as soon as the bits and query entries do. -/
theorem inputMemory_fits {s n p w : ℕ} (k : ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (hw : Fits w 1)
    (hq : ∀ a, Fits w (ν a)) (a : ℕ) : Fits w (inputMemory k words ν a) := by
  unfold inputMemory
  split
  · rename_i ha
    let ix : Fin (cells s n k p) := ⟨a, ha⟩
    change Fits w (image k words ν ix)
    refine Fin.addCases (m := p * k * 6) (n := p * n + counterSpan (n * 2) s n)
      (motive := fun j => Fits w (image k words ν j)) ?_ ?_ ix
    · intro j
      simp only [image, Fin.append_left]
      exact fits_zero _
    · intro j
      refine Fin.addCases (m := p * n) (n := counterSpan (n * 2) s n) ?_ ?_ j
      · intro q
        simp only [image, Fin.append_right, Fin.append_left]
        exact hw.of_le (Bool.toNat_le _)
      · intro q
        simp only [image, Fin.append_right]
        exact hq _
  · exact fits_zero _

/-- Any bounded memory works for the packed register initialization, including a memory
that already contains a linker tape in the reserved region. -/
theorem initial_bounded {s n k p w : ℕ} (mem : ℕ → ℕ)
    (hp : Fits w p) (hc : Fits w (space s n k p)) (hstr : Fits w (6 * k))
    (hmem : ∀ a, Fits w (mem a)) :
    (initial (packedLayout s n k p) s n k p mem).Bounded w := by
  let L := packedLayout s n k p
  have h := packedLayout_valid hc hp
  have h6 : Fits w 6 := by
    have hspan : 0 < counterSpan (n * 2) s n := by unfold counterSpan; positivity
    have h4 : Fits w 4 := hc.of_le (by rw [space_eq]; omega)
    have hw : 3 ≤ w := by
      by_contra! hw
      exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show w ≤ 2 by omega))) h4
    exact lt_of_lt_of_le (by decide : 6 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw)
  have hone : Fits w 1 := h6.of_le (by decide)
  have hstack : Fits w (stackBase L s n) := h.end_fits
  have hspan := hstack.of_le (Nat.le_add_left (counterSpan (n * 2) s n) L.parameters)
  obtain ⟨_, hm, hs, hn⟩ := counterSpan_fits_dimensions hspan
  have hk : Fits w k := hstr.of_le (by omega)
  have htwo : Fits w 2 := h6.of_le (by decide)
  have hz := fits_zero w
  refine ⟨fun i => ?_, hmem⟩
  refine Fin.addCases (m := 25) (n := 72)
    (motive := fun i => Fits w ((initial L s n k p mem).regs i)) ?_ ?_ i
  · intro j
    simp only [initial, Data.banks, Fin.addCases_left]
    fin_cases j <;> first
      | exact hz
      | exact hone
      | exact htwo
      | exact hm
      | exact hs
      | exact hn
      | exact hstr
      | exact hp
      | exact hstack
      | exact hk
  · intro j
    simp only [initial, Data.banks, Fin.addCases_right]
    exact CoefficientQuery.initial_fits L h mem hstr h6 j

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
