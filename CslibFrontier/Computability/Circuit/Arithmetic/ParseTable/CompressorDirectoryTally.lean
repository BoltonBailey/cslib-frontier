/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorNetworkTally

/-!
# Tallying selected networks on directory tapes

`sum_value_eq_directoryTally` expresses the sum over accepted selections
using the actual list read at each vertex. On a publicly valid tape it
suffices to check the departing widths at vertices with a supported claim.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape

open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

/-- Sum the selected values by local claim counts. The public level fixes
the routing of the reads before decoding. Each supported local count must
certify only the outgoing widths of its own vertex. -/
theorem sum_value_eq_directoryTally {n d r q size : ℕ} {R Ix Tape : Type}
    [CommSemiring R] [Fintype Tape]
    {L : Ix → Level n d r} (M : (j : Ix) → (L j).Network R)
    (hq : ∀ j e, (M j).width e < 2 ^ q)
    (fits : ∀ j, (layout (M j).width).extent ≤ size)
    (decode : Tape → Option Ix) (admit : Tape → Prop) [DecidablePred admit]
    (admitted : ∀ t, admit t ↔ (decode t).isSome)
    (level : Tape → Level n d r) (routing : ∀ t j, decode t = some j → L j = level t)
    {scalars digits : ℕ} (scalar : Fin scalars → R)
    (cnt : Tape → NumberedPosition n r → List Bool → Claim scalars digits → ℕ)
    (expand : ∀ t j, decode t = some j → ∀ u (words : (e : Arc n d r) → BitString ((M j).width e)),
      (M j).tensor u words =
        ∑ c, (cnt t u (cleanList q (L j) (M j).width u words) c : R) *
          ∏ i, scalar i ^ (c i).val)
    (stray : ∀ t j, decode t = some j → ∀ u (rec : Rec n d r q size) c, PubOK rec →
      cnt t u (recvList (level t) u rec) c ≠ 0 →
        ∀ k : Fin d, width rec ((u.1, k), u.2) = (M j).width ((u.1, k), u.2)) :
    ∑ t, (decode t).elim 0 (fun j => (M j).value) =
      ∑ t, if admit t then ∑ rec : Rec n d r q size, if PubOK rec then
        ∑ claims : NumberedPosition n r → Claim scalars digits,
          (∏ u, (cnt t u (recvList (level t) u rec) (claims u) : R)) *
            ∏ i, scalar i ^ ∑ u, (claims u i).val
        else 0
      else 0 := by
  refine Finset.sum_congr rfl fun t _ => ?_
  cases hit : decode t with
  | none => simp [admitted, hit]
  | some j =>
    rw [ite_eq_left ((admitted t).mpr (by simp [hit]))]
    refine WidthNetwork.value_eq_pubCleanTally (M j) scalar
      (fun rec => (layout (M j).width).unpackPrefix (fits j) rec.2)
      (Clean (M j).width) (clean_bijective (hq j) (fits j)) PubOK (fun _ h => h.2)
      (fun u rec => cnt t u (recvList (level t) u rec)) ?_ ?_
    · intro u rec clean
      rw [← routing t j hit, recvList_eq_cleanList _ _ rec clean.1 (fits j)]
      exact expand t j hit u _
    · intro rec pub support
      refine clean_of_sources pub fun u => ?_
      obtain ⟨c, hc⟩ := support u
      exact stray t j hit u rec c pub hc

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape
