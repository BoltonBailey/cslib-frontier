/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.List.Swap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Runtime of adjacent swaps on framed lists

An adjacent swap caps its binary index by the unary length of the list before
accessing it. Executing a supplied list of swaps preserves the list's encoded
length at every prefix, independent of the magnitudes of the binary requests.

## Main results

* `swapAdjacent_binary` certifies one swap.
* `foldl_swapAdjacent_binary` certifies a list of swaps.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- A binary-indexed adjacent swap is polynomial-time for any framed list encoding.
Invalid indices leave the list intact. -/
theorem swapAdjacent_binary {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × ℕ => p.1.swap p.2 (p.2 + 1))
      (encProd (encList enc) encNat) (encList enc) := by
  let implement (p : List α × ℕ) :=
    let k := min p.1.length p.2
    if p.2 + 1 < p.1.length then
      p.1.take k ++ (p.1.drop (k + 1)).take 1 ++ (p.1.drop k).take 1 ++
        p.1.drop (k + 2)
    else p.1
  have h : ComputableInPolyTime implement (encProd (encList enc) encNat) (encList enc) := by
    polytime [implement]
  refine h.of_enc_eq fun ⟨xs, j⟩ => congrArg (encList enc) ?_
  simp only [implement, Cslib.ForMathlib.List.swap_adjacent_eq_take_drop]
  split_ifs with hj
  · have hj' : j < xs.length := by omega
    simp [Nat.min_eq_right hj'.le, List.take_one_drop_eq_of_lt_length hj,
      List.take_one_drop_eq_of_lt_length hj', List.append_assoc]
  · rfl

/-- A list of binary adjacent swaps can be executed in polynomial time. No prefix of
the fold grows the list's encoded length. -/
theorem foldl_swapAdjacent_binary {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List ℕ =>
      p.2.foldl (fun row j => row.swap j (j + 1)) p.1)
      (encProd (encList enc) (encList encNat)) (encList enc) := by
  exact (foldl_spec (snd (encList enc) (encList encNat)) (fst (encList enc) (encList encNat))
    (swapAdjacent_binary enc) (fun p js row => List.Perm row p.1)
    (fun _ => List.Perm.refl _) (fun _ _ row j _ h => (List.swap_perm row j (j + 1)).trans h)
    (size := fun p => (encList enc p.1).length)
    (fst (encList enc) (encList encNat)).polyBounded_length
    (fun _ _ _ _ h => (h.flatMap_right _).length_eq.le)).1

end Turing.MultiTapeTM.ComputableInPolyTime
