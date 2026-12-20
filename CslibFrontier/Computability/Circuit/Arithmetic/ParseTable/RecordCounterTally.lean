/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
public import CslibFrontier.Computability.WordRAM.RecordTally

/-!
# Counting parse-table parameters in a dense counter bank

Each word in the source array holds the physical address of its parameter's counter.
The array precedes the zeroed counter bank. Repeated parameters may share a counter.

## Main results

* `packed_histogram_exec` computes the decoded multiplicities in exactly eight steps
  per parameter plus two steps and preserves memory outside the bank.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords

open Cslib.WordRAM

variable {m s n : ℕ}

/-- Index the native tally by the physical mixed-radix counter order. -/
theorem packed_histogram_exec {w : ℕ} (xs : List (Param m s n)) (src base : ℕ)
    (mem : ℕ → ℕ) (hsep : src + xs.length ≤ base)
    (hin : ∀ i (hi : i < xs.length),
      mem (src + i) = base + (counterIndex m s n xs[i]).val)
    (hzero : ∀ j < counterSpan m s n, mem (base + j) = 0)
    (hfit : Fits w (base + counterSpan m s n)) :
    ∃ y, Exec w RecordTally.code (RecordTally.initial src xs.length mem) y (8 * xs.length + 2) ∧
      (∀ a, y.mem (base + (counterIndex m s n a).val) =
        Multiset.toFinsupp (xs : Multiset (Param m s n)) a) ∧
      ∀ j, j < base ∨ base + counterSpan m s n ≤ j → y.mem j = mem j := by
  let index := counterIndex m s n
  have hlen : Fits w xs.length :=
    hfit.of_le ((Nat.le_add_left ..).trans (hsep.trans (Nat.le_add_right ..)))
  obtain ⟨y, run, counts, outside⟩ := RecordTally.add_numbered_exec src base (index ∘ xs.get)
    mem hsep hfit (fun i => hin i i.isLt) (fun i => by
      rw [hzero _ ((index ∘ xs.get) i).isLt, Nat.zero_add]
      exact hlen.of_le ((List.count_le_length ..).trans_eq List.length_ofFn))
  refine ⟨y, run, fun a => ?_, outside⟩
  rw [counts, hzero _ (index a).isLt, Nat.zero_add, Multiset.toFinsupp_apply, Multiset.coe_count]
  simp only [List.count_ofFn, Function.comp_apply, index, (counterIndex m s n).injective.eq_iff]
  simpa only [List.ofFn_get] using (List.count_ofFn xs.get a).symm

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords

end
