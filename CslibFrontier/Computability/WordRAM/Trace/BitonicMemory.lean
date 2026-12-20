/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Flat
public import CslibFrontier.Computability.WordRAM.Trace.SortedMemory
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.StrideOmega

/-!
# Fixed-layer bitonic routing for public memory probes

Pack the address and original row index in one key. The bitonic network on these keys
groups probes by address and preserves chronological order within each address. Its local
word constraints consequently characterize memory consistency with unique propagated fields.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.Probe

open BitonicSort

/-- The high bits specify an address and the low `d` bits specify the original time row. -/
@[expose] def timeKey {d : ℕ} (rows : Fin (2 ^ d) → Probe) (i : Fin (2 ^ d)) : ℕ :=
  (rows i).address * 2 ^ d + i.val

/-- The packed key fits in the sum of the address width and the row-index width. -/
theorem timeKey_lt {d w : ℕ} (rows : Fin (2 ^ d) → Probe) (i : Fin (2 ^ d))
    (hi : (rows i).address < 2 ^ w) : timeKey rows i < 2 ^ (w + d) := by
  rw [timeKey, pow_add]
  stride_omega [i.isLt]

/-- The low `d` bits of a packed key recover the original time row. -/
theorem timeKey_injective {d : ℕ} (rows : Fin (2 ^ d) → Probe) :
    Function.Injective (timeKey rows) := fun i j h => by
  unfold timeKey at h
  exact Fin.ext (by stride_omega [i.isLt, j.isLt])

/-- The fixed `d × d` flat comparator layers route the chronological probe indices. -/
@[expose] def bitonicOrder (d : ℕ) (rows : Fin (2 ^ d) → Probe) : Fin (2 ^ d) → Fin (2 ^ d) :=
  flatBitonicSort (timeKey rows) d d true id

/-- Deterministic row contents after each fixed comparator layer. -/
private def layerStates (d : ℕ) (rows : Fin (2 ^ d) → Probe) : ℕ → Fin (2 ^ d) → Fin (2 ^ d)
  | 0 => id
  | l + 1 => flatBitonicLayer (timeKey rows) d (l / d) (l % d) true (layerStates d rows l)

/-- Local constraints on all the guessed intermediate row labels in the network. -/
def ValidLayers (d : ℕ) (rows : Fin (2 ^ d) → Probe)
    (lay : Fin (d * d + 1) → Fin (2 ^ d) → Fin (2 ^ d)) : Prop :=
  lay 0 = id ∧ ∀ l : Fin (d * d), lay l.succ =
    flatBitonicLayer (timeKey rows) d (l.val / d) (l.val % d) true (lay l.castSucc)

/-- No satisfying assignment to the comparator row labels adds a spurious path. -/
theorem unique_layers (d : ℕ) (rows : Fin (2 ^ d) → Probe) :
    ∃! lay, ValidLayers d rows lay := by
  refine ⟨fun l => layerStates d rows l.val, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro lay h
  funext l
  induction l using Fin.induction with
  | zero => exact h.1
  | succ i ih => exact (h.2 i).trans (congrArg _ ih)

/-- The terminal labels of the layer checks are the correctly routed original time indices. -/
theorem ValidLayers.last {d : ℕ} {rows : Fin (2 ^ d) → Probe}
    {lay : Fin (d * d + 1) → Fin (2 ^ d) → Fin (2 ^ d)} (h : ValidLayers d rows lay) :
    lay (Fin.last (d * d)) = bitonicOrder d rows := by
  have hc : ValidLayers d rows (fun l => layerStates d rows l.val) := ⟨rfl, fun _ => rfl⟩
  have he := (unique_layers d rows).unique h hc
  rw [he]
  apply flatBitonicSort_of_layers (timeKey rows) d d true (layerStates d rows)
  intro s hs sub hsub
  simp [layerStates, show (s * d + sub) / d = s by stride_omega,
    show (s * d + sub) % d = sub by stride_omega]

/-- The addressed rows form contiguous blocks in the network output. -/
theorem monotone_bitonic_address (d : ℕ) (rows : Fin (2 ^ d) → Probe) :
    Monotone (fun i => (rows (bitonicOrder d rows i)).address) := by
  have hd (i : Fin (2 ^ d)) : timeKey rows i / 2 ^ d = (rows i).address := by
    unfold timeKey
    stride_omega [i.isLt]
  intro i j hij
  change (rows (bitonicOrder d rows i)).address ≤ (rows (bitonicOrder d rows j)).address
  rw [← hd (bitonicOrder d rows i), ← hd (bitonicOrder d rows j)]
  exact Nat.div_le_div_right (monotone_flatBitonicSort (timeKey rows) d d le_rfl id hij)

/-- The network's final row order restricted to each address is chronological. -/
theorem bitonicOrder_address (d : ℕ) (rows : Fin (2 ^ d) → Probe) (a : ℕ) :
    let keep (i : Fin (2 ^ d)) := (rows i).address == a
    (List.ofFn (bitonicOrder d rows)).filter keep = (List.ofFn id).filter keep := by
  let keep (i : Fin (2 ^ d)) := (rows i).address == a
  have hs : (List.ofFn (bitonicOrder d rows)).Pairwise
      (fun i j => timeKey rows i ≤ timeKey rows j) :=
    List.pairwise_ofFn.mpr fun _ _ hij => monotone_flatBitonicSort (timeKey rows) d d le_rfl id
      (le_of_lt hij)
  have ht : (List.ofFn (id : Fin (2 ^ d) → _)).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij => le_of_lt hij
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
  · refine (hs.filter keep).imp_of_mem (fun {i j} hi hj hij => ?_)
    have hi' : (rows i).address = a := by simpa [keep] using (List.mem_filter.mp hi).2
    have hj' : (rows j).address = a := by simpa [keep] using (List.mem_filter.mp hj).2
    change i.val ≤ j.val
    simpa only [timeKey, hi', hj', Nat.add_le_add_iff_left] using hij
  · exact ht.filter keep
  · exact (flatBitonicSort_perm (timeKey rows) d d le_rfl id).filter keep

/-- Reading the routed probes gives exactly the original chronological list in every cell. -/
theorem addressBlock_bitonic (d : ℕ) (rows : Fin (2 ^ d) → Probe) (a : ℕ) :
    addressBlock a (List.ofFn (rows ∘ bitonicOrder d rows)) =
      addressBlock a (List.ofFn rows) := by
  have hs := congrArg (List.map rows) (bitonicOrder_address d rows a)
  have hm : (List.ofFn (id : Fin (2 ^ d) → _)).map rows = List.ofFn rows := by
    rw [List.map_ofFn, Function.comp_id]
  rw [addressBlock, addressBlock, ← hm, ← List.map_ofFn, List.filter_map, List.filter_map]
  exact hs

/-- The local checks in the actual bitonic network certify exactly the global memory
transition, with uniquely determined propagated word fields. -/
theorem replayMemory_iff_bitonic_fields (d : ℕ) (rows : Fin (2 ^ d) → Probe) (m m' : ℕ → ℕ) :
    replayMemory (List.ofFn rows) m = some m' ↔
      ∀ a, ∃! fields, ValidFields (addressBlock a (List.ofFn (rows ∘ bitonicOrder d rows)))
        (m a) fields (m' a) := by
  simp only [← replayCell_iff_unique_fields, addressBlock_bitonic, ← replayMemory_iff_blocks]

/-- Pad a trace to the specified power of two using reads of the known initial word at
address zero. These fixed rows precede all real accesses. -/
@[expose] def padded (d : ℕ) (ts : List Probe) (m : ℕ → ℕ) : List Probe :=
  List.replicate (2 ^ d - ts.length) (read 0 (m 0)) ++ ts

/-- Repeating the harmless initial read preserves both rejection and the final memory. -/
theorem replayMemory_padded (d : ℕ) (ts : List Probe) (m : ℕ → ℕ) :
    replayMemory (padded d ts m) m = replayMemory ts m := by
  have h (n : ℕ) : replayMemory (List.replicate n (read 0 (m 0))) m = some m := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, replayMemory, ih]
  simp [padded, replayMemory_append, h]

/-- The first `2 ^ d` entries of `padded d ts m`. When the trace fits, these are reads of the
initial word at address zero followed by the trace. -/
@[expose] def reservedRows (d : ℕ) (ts : List Probe) (m : ℕ → ℕ) : Fin (2 ^ d) → Probe :=
  fun i => ((padded d ts m)[i.val]?).getD (read 0 (m 0))

/-- When the trace fits, enumerating the reserved rows gives exactly the padded trace. -/
theorem ofFn_reservedRows (d : ℕ) (ts : List Probe) (m : ℕ → ℕ) (h : ts.length ≤ 2 ^ d) :
    List.ofFn (reservedRows d ts m) = padded d ts m := by
  have hlen : (padded d ts m).length = 2 ^ d := by simp [padded, Nat.sub_add_cancel h]
  apply List.ext_getElem (by simp [hlen])
  intro i hi hj
  simp [reservedRows, List.getElem?_eq_getElem hj]

/-- Every reserved row is the padding read or a probe of the trace. -/
theorem reservedRows_eq_or_mem (d : ℕ) (ts : List Probe) (m : ℕ → ℕ) (i : Fin (2 ^ d)) :
    reservedRows d ts m i = read 0 (m 0) ∨ reservedRows d ts m i ∈ ts := by
  unfold reservedRows
  cases hq : (padded d ts m)[i.val]? with
  | none => exact .inl rfl
  | some q => exact (List.mem_append.mp (List.mem_of_getElem? hq)).imp_left List.eq_of_mem_replicate

/-- Canonical input rows at the least power of two at least the original trace length. -/
@[expose] def paddedRows (ts : List Probe) (m : ℕ → ℕ) : Fin (2 ^ Nat.clog 2 ts.length) → Probe :=
  reservedRows (Nat.clog 2 ts.length) ts m

/-- The reserved power-of-two row count is at most twice the number of probes, allowing
one row for an empty trace. -/
theorem padded_row_bound (ts : List Probe) :
    2 ^ Nat.clog 2 ts.length ≤ 2 * max 1 ts.length := by
  by_cases h : ts.length = 0
  · simp [h]
  · nat_log

/-- Enumerating the input rows introduces exactly the fixed padding. -/
theorem ofFn_paddedRows (ts : List Probe) (m : ℕ → ℕ) :
    List.ofFn (paddedRows ts m) = padded (Nat.clog 2 ts.length) ts m :=
  ofFn_reservedRows _ ts m (Nat.le_pow_clog (by decide : 1 < 2) ts.length)

/-- For an arbitrary trace length, the fixed bitonic layers and their local memory fields
certify exactly chronological replay. The current-word assignment is unique in every cell. -/
theorem replayMemory_iff_padded_bitonic (ts : List Probe) (m m' : ℕ → ℕ) :
    let d := Nat.clog 2 ts.length
    let rows := paddedRows ts m
    replayMemory ts m = some m' ↔
      ∀ a, ∃! fields, ValidFields (addressBlock a (List.ofFn (rows ∘ bitonicOrder d rows)))
        (m a) fields (m' a) := by
  simpa only [ofFn_paddedRows, replayMemory_padded] using
    replayMemory_iff_bitonic_fields _ (paddedRows ts m) m m'

/-- The complete sorting-and-memory portion of the trace certificate. The final blocks are
read from the guessed final layer. Both intermediate row labels and propagated cell fields
are uniquely determined whenever the chronological memory transition succeeds. -/
theorem replayMemory_iff_unique_network (ts : List Probe) (m m' : ℕ → ℕ) :
    let d := Nat.clog 2 ts.length
    let rows := paddedRows ts m
    replayMemory ts m = some m' ↔ ∃! lay, ValidLayers d rows lay ∧
      ∀ a, ∃! fields, ValidFields (addressBlock a (List.ofFn (rows ∘ lay (Fin.last (d * d)))))
        (m a) fields (m' a) := by
  let d := Nat.clog 2 ts.length
  let rows := paddedRows ts m
  refine (replayMemory_iff_padded_bitonic ts m m').trans ?_
  constructor
  · intro h
    obtain ⟨lay, hl, hu⟩ := unique_layers d rows
    refine ⟨lay, ⟨hl, ?_⟩, fun l hh => hu l hh.1⟩
    rw [hl.last]
    exact h
  · rintro ⟨lay, ⟨hl, h⟩, _⟩
    rw [hl.last] at h
    exact h

end Cslib.WordRAM.Probe
