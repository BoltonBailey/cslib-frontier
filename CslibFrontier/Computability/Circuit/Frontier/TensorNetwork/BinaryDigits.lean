/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Truncated
public import CslibFrontier.Foundations.Data.Polynomial.BinaryDigits
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.SumBounds
import Mathlib.Data.List.GetD

/-!
# Recovering natural tensor contractions from binary-digit polynomials

Replace each natural table entry by the polynomial of its binary digits. Its value at `2` is
the original entry, so evaluating the polynomial contraction at `2` recovers the natural
contraction. The coefficients of a local polynomial sum to at most the bit length of its entry.

If every entry has at most `B` bits, the polynomial contraction has degree at most
`(B - 1) * G.vertices.length` and coefficient sum at most
`2 ^ G.numEdges * B ^ G.vertices.length`. Refining the coefficient-sum bound vertex by vertex
using each table's maximum binary population count `tablePopcount v.2` yields the tighter local
precision `G.localPrecision = G.numEdges + ∑ v, Nat.clog 2 (tablePopcount v.2) + 1`, which never
exceeds the uniform precision `G.numEdges + G.vertices.length * B.size + 1` and charges zero
additional bits for tables whose entries are zero or powers of two. The bounds apply to arbitrary
explicit networks, including empty tables and isolated edges.

## Main definitions

* `ExplicitTensorNetwork.binaryEntry`: a table lookup returned as binary-digit coefficients.
* `ExplicitTensorNetwork.binaryDegreeBound`: the total degree bound.
* `ExplicitTensorNetwork.binaryPrecision`: a sufficient uniform coefficient precision.
* `ExplicitTensorNetwork.tablePopcount`: the maximum binary population count in a table.
* `ExplicitTensorNetwork.localPrecision`: a sufficient coefficient precision from local popcounts.

## Main results

* `ExplicitTensorNetwork.eval_two_polyContraction_binaryEntry`: evaluation recovers contraction.
* `ExplicitTensorNetwork.natDegree_polyContraction_binaryEntry_le`: the degree bound.
* `ExplicitTensorNetwork.eval_one_polyContraction_binaryEntry_le`: the uniform coefficient-sum
  bound.
* `ExplicitTensorNetwork.eval_one_polyContraction_binaryEntry_lt_localPrecision`: the local
  precision strictly exceeds the coefficient sum (original result).
* `ExplicitTensorNetwork.localPrecision_le_binaryPrecision`: local popcount precision never
  exceeds the uniform bit-length precision (original result).
* `ExplicitTensorNetwork.evalCoeffList_truncContraction_localPrecision`: exact recovery at the
  local popcount precision and any truncation order exceeding the polynomial degree (original
  result).
* `ExplicitTensorNetwork.evalCoeffList_truncContraction_binaryEntry`: exact recovery from the
  truncated contraction at the derived uniform degree and precision.
-/

public section

namespace Cslib.Circuits.Frontier.ExplicitTensorNetwork

open Polynomial Cslib.ForMathlib.Polynomial DescribedNetwork

/-- The binary digits of a table entry, least significant first, as natural coefficients. -/
@[expose] def binaryEntry (table : List ℕ) (bs : List Bool) : List ℕ :=
  (entry table bs).bits.map Bool.toNat

/-- The coefficient list has exactly the bit length of the entry. -/
@[simp] theorem length_binaryEntry (table : List ℕ) (bs : List Bool) :
    (binaryEntry table bs).length = (entry table bs).size := by
  simp only [binaryEntry, List.length_map, Nat.size_eq_bits_len]

/-- The degree bound when every table entry has at most `B` bits. -/
@[expose] def binaryDegreeBound (B : ℕ) (G : ExplicitTensorNetwork ℕ) : ℕ :=
  (B - 1) * G.vertices.length

/-- A coefficient precision for a network whose entries have at most `B` bits. -/
@[expose] def binaryPrecision (B : ℕ) (G : ExplicitTensorNetwork ℕ) : ℕ :=
  G.numEdges + G.vertices.length * B.size + 1

/-- Maximum binary population count among the stored entries, or `0` for an empty table. -/
@[expose] def tablePopcount (table : List ℕ) : ℕ :=
  (table.map fun n => n.bits.count true).foldl max 0

/-- Local coefficient precision: the edge count, plus the sum over vertices of
`Nat.clog 2 (tablePopcount v.2)`, plus `1`. Tables whose entries are all `0` or powers of `2`
have `tablePopcount ≤ 1` and contribute `0` bits to the sum. -/
@[expose] def localPrecision (G : ExplicitTensorNetwork ℕ) : ℕ :=
  G.numEdges + (G.vertices.map fun v => Nat.clog 2 (tablePopcount v.2)).sum + 1

/-- A table entry satisfies any bit-length bound satisfied by every stored table value. -/
theorem size_entry_le {table : List ℕ} {B : ℕ}
    (h : ∀ n ∈ table, n.size ≤ B) (bs : List Bool) : (entry table bs).size ≤ B := by
  unfold entry
  rcases lt_or_ge (BitString.lsbValue bs) table.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi, Nat.size_zero]
    exact Nat.zero_le _

/-- Evaluation of the binary-digit contraction at `2` is the original natural contraction. -/
@[simp] theorem eval_two_polyContraction_binaryEntry (G : ExplicitTensorNetwork ℕ) :
    (G.polyContraction binaryEntry).eval 2 = G.contraction := by
  change (evalRingHom 2) (DescribedNetwork.contraction
    (fun t bs => binaryDigits (entry t bs)) G) = _
  rw [map_contraction]
  simpa only [coe_evalRingHom, eval_two_binaryDigits] using contraction_entry G

variable {G : ExplicitTensorNetwork ℕ} {B : ℕ}

/-- The degree of the binary-digit contraction is bounded by the entry bit lengths. -/
theorem natDegree_polyContraction_binaryEntry_le
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    (G.polyContraction binaryEntry).natDegree ≤ G.binaryDegreeBound B := by
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_list_prod_le _).trans ?_
  rw [List.map_map, binaryDegreeBound, mul_comm]
  exact List.sum_map_le_length_mul fun v hv =>
    (natDegree_binaryDigits_le _).trans (Nat.sub_le_sub_right (size_entry_le (h v hv) _) 1)

/-- The coefficient sum uses only the maximum digit mass needed at each vertex. -/
private theorem eval_one_polyContraction_binaryEntry_le_prod
    (b : List ℕ × List ℕ → ℕ)
    (h : ∀ v ∈ G.vertices, ∀ bs, bs.length = v.1.length →
      (entry v.2 bs).bits.count true ≤ b v) :
    (G.polyContraction binaryEntry).eval 1 ≤ 2 ^ G.numEdges * (G.vertices.map b).prod := by
  change (evalRingHom 1) (DescribedNetwork.contraction
    (fun t bs => binaryDigits (entry t bs)) G) ≤ _
  rw [map_contraction, DescribedNetwork.contraction]
  refine (Finset.sum_le_card_nsmul _ _ (G.vertices.map b).prod fun x _ => ?_).trans_eq ?_
  · exact List.prod_le_prod fun v hv => by
      simpa only [coe_evalRingHom, eval_one_binaryDigits] using
        h v hv (wordBits (List.ofFn x) v.1) (List.length_map _)
  · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]

/-- The coefficient sum is at most the number of edge assignments times `B` per vertex. -/
theorem eval_one_polyContraction_binaryEntry_le
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    (G.polyContraction binaryEntry).eval 1 ≤ 2 ^ G.numEdges * B ^ G.vertices.length := by
  simpa only [List.map_const', List.prod_replicate] using
    (eval_one_polyContraction_binaryEntry_le_prod (G := G) (fun _ => B) fun v hv bs _ =>
      (Nat.size_eq_bits_len _ ▸ List.count_le_length).trans (size_entry_le (h v hv) bs))

/-- The local precision strictly exceeds the coefficient sum of the polynomial contraction. -/
theorem eval_one_polyContraction_binaryEntry_lt_localPrecision (G : ExplicitTensorNetwork ℕ) :
    (G.polyContraction binaryEntry).eval 1 < 2 ^ G.localPrecision := by
  have hmass (v) (_ : v ∈ G.vertices) (bs) (_ : bs.length = v.1.length) :
      (entry v.2 bs).bits.count true ≤ tablePopcount v.2 := by
    unfold entry
    rcases lt_or_ge (BitString.lsbValue bs) v.2.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      exact List.mem_le_foldl_max (List.mem_map_of_mem (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ hi]
      exact Nat.zero_le _
  have hprod (vs : List (List ℕ × List ℕ)) :
      (vs.map fun v => tablePopcount v.2).prod ≤
        2 ^ (vs.map fun v => Nat.clog 2 (tablePopcount v.2)).sum := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simpa only [List.map_cons, List.prod_cons, List.sum_cons, pow_add] using
        Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) (tablePopcount v.2)) ih
  calc (G.polyContraction binaryEntry).eval 1
      ≤ 2 ^ G.numEdges * (G.vertices.map fun v => tablePopcount v.2).prod :=
        eval_one_polyContraction_binaryEntry_le_prod (fun v => tablePopcount v.2) hmass
    _ ≤ 2 ^ G.numEdges * 2 ^ (G.vertices.map fun v => Nat.clog 2 (tablePopcount v.2)).sum :=
        Nat.mul_le_mul_left _ (hprod G.vertices)
    _ = 2 ^ (G.numEdges + (G.vertices.map fun v => Nat.clog 2 (tablePopcount v.2)).sum) :=
        (pow_add _ _ _).symm
    _ < 2 ^ G.localPrecision := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

/-- The local popcount precision never exceeds the uniform bit-length precision. -/
theorem localPrecision_le_binaryPrecision
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    G.localPrecision ≤ G.binaryPrecision B := by
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) 1
  refine List.sum_map_le_length_mul fun v hv => Nat.clog_le_of_le_pow ?_
  refine (List.foldl_max_le (Nat.zero_le B) fun m hm => ?_).trans (Nat.lt_size_self B).le
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
  exact (Nat.size_eq_bits_len n ▸ List.count_le_length).trans (h v hv n hn)

/-- The derived precision strictly exceeds every coefficient of the polynomial contraction. -/
theorem eval_one_polyContraction_binaryEntry_lt_two_pow
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    (G.polyContraction binaryEntry).eval 1 < 2 ^ G.binaryPrecision B :=
  (eval_one_polyContraction_binaryEntry_lt_localPrecision G).trans_le
    (Nat.pow_le_pow_right (by decide) (localPrecision_le_binaryPrecision h))

/-- Exact natural contraction by Horner evaluation of the truncated contraction at
`G.localPrecision` and any truncation order exceeding the polynomial degree. -/
theorem evalCoeffList_truncContraction_localPrecision {ℓ : ℕ}
    (hdeg : (G.polyContraction binaryEntry).natDegree < ℓ) :
    evalCoeffList 2 (G.truncContraction binaryEntry G.localPrecision ℓ) = G.contraction := by
  have hpoly : ofCoeffList (G.truncContraction binaryEntry G.localPrecision ℓ) =
      G.polyContraction binaryEntry :=
    ofCoeffList_coeffsBelow_mod hdeg (eval_one_polyContraction_binaryEntry_lt_localPrecision G)
  rw [← eval_ofCoeffList, hpoly, eval_two_polyContraction_binaryEntry]

/-- The truncated contraction at the derived parameters recovers the whole polynomial. -/
theorem ofCoeffList_truncContraction_binaryEntry
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    ofCoeffList (G.truncContraction binaryEntry (G.binaryPrecision B)
      (G.binaryDegreeBound B + 1)) = G.polyContraction binaryEntry :=
  ofCoeffList_coeffsBelow_mod
    (Nat.lt_succ_of_le (natDegree_polyContraction_binaryEntry_le h))
    (eval_one_polyContraction_binaryEntry_lt_two_pow h)

/-- Exact natural contraction by Horner evaluation of the recovered coefficient residues. -/
theorem evalCoeffList_truncContraction_binaryEntry
    (h : ∀ v ∈ G.vertices, ∀ n ∈ v.2, n.size ≤ B) :
    evalCoeffList 2 (G.truncContraction binaryEntry (G.binaryPrecision B)
      (G.binaryDegreeBound B + 1)) = G.contraction := by
  rw [← eval_ofCoeffList, ofCoeffList_truncContraction_binaryEntry h,
    eval_two_polyContraction_binaryEntry]

end Cslib.Circuits.Frontier.ExplicitTensorNetwork
