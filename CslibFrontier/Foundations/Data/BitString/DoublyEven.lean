/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.WordOps
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.DoublyEven

/-!
# Doubly even encoders on bit vectors

An XOR-linear encoder is doubly even if the images of the single-bit messages have weight
divisible by four and pairwise even overlaps. The same criterion applies after appending
a parity bit, since parity extension preserves XOR. Here the extra bit occupies
the least significant position. The function `Cslib.BitString.parityComplete`
uses the last index of a bit string.

## Main results

* `Cslib.BitString.codeWordWeight_toZModSpace` identifies the two weight functions.
* `Cslib.BitString.hammingDist_extendParity` rounds distances up to an even number.
* `Cslib.BitString.four_dvd_weight_of_xor` reduces the divisibility check to the
  existing doubly even span criterion for binary linear codes.
-/

public section

namespace Cslib.BitString

open Code.TietavainenGolay

variable {k n : ℕ}

/-- The coordinate change from Boolean bits to the binary field preserves Hamming weight. -/
theorem codeWordWeight_toZModSpace (v : BitString n) :
    codeWordWeight (toZModSpace _ v) = weight v := by
  unfold codeWordWeight weight
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [toZModSpace_apply]
  cases v i <;> decide

/-- Append the overall parity in the least significant bit. -/
@[expose] def extendParity (v : BitVec n) : BitVec (n + 1) :=
  v ++ BitVec.ofNat 1 (weight (equivBitVec.symm v))

/-- Parity extension commutes with binary addition. -/
theorem extendParity_xor (u v : BitVec n) :
    extendParity (u ^^^ v) = extendParity u ^^^ extendParity v := by
  rw [extendParity, extendParity, extendParity, BitVec.xor_append]
  congr 1
  rw [← BitVec.add_eq_xor, ← BitVec.ofNat_add]
  exact BitVec.eq_of_toNat_eq (weight_equivBitVec_symm_xor_mod_two u v)

/-- Parity extension rounds Hamming weight up to the next even number. -/
theorem weight_extendParity (v : BitVec n) :
    weight (equivBitVec.symm (extendParity v)) =
      weight (equivBitVec.symm v) + weight (equivBitVec.symm v) % 2 := by
  rw [extendParity, weight_equivBitVec_symm_append]
  congr 1
  exact (show ∀ b : BitVec 1, weight (equivBitVec.symm b) = b.toNat by decide)
    (BitVec.ofNat 1 (weight (equivBitVec.symm v)))

/-- Parity extension rounds pairwise Hamming distances up to the next even number. -/
theorem hammingDist_extendParity (u v : BitVec n) :
    hammingDist (equivBitVec.symm (extendParity u)) (equivBitVec.symm (extendParity v)) =
      hammingDist (equivBitVec.symm u) (equivBitVec.symm v) +
        hammingDist (equivBitVec.symm u) (equivBitVec.symm v) % 2 := by
  rw [hammingDist_equivBitVec_symm, ← extendParity_xor, weight_extendParity,
    hammingDist_equivBitVec_symm]

/-- A doubly even extension rounds a strict lower bound at a multiple of four
up to the next multiple of four. -/
theorem le_weight_extendParity_of_four_dvd (v : BitVec n) {d : ℕ}
    (h : 4 * d < weight (equivBitVec.symm v))
    (hd : 4 ∣ weight (equivBitVec.symm (extendParity v))) :
    4 * (d + 1) ≤ weight (equivBitVec.symm (extendParity v)) := by
  rw [weight_extendParity] at hd ⊢
  omega

/-- Removing the appended parity bit decreases weight by at most one. -/
theorem le_weight_of_le_weight_extendParity (v : BitVec n) {d : ℕ}
    (h : d + 1 ≤ weight (equivBitVec.symm (extendParity v))) :
    d ≤ weight (equivBitVec.symm v) := by
  rw [weight_extendParity] at h
  omega

/-- A row criterion for doubly even XOR-linear encoders. Only the single-bit messages
and the intersections of pairs of their images need to be checked. -/
theorem four_dvd_weight_of_xor (f : BitVec k → BitVec n)
    (hadd : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hwt : ∀ i : Fin k, 4 ∣ weight (equivBitVec.symm (f (1#k <<< i.val))))
    (hpair : ∀ i j : Fin k, 2 ∣ weight (equivBitVec.symm
      (f (1#k <<< i.val) &&& f (1#k <<< j.val)))) (m : BitVec k) :
    4 ∣ weight (equivBitVec.symm (f m)) := by
  let L : BitString k →+ (Fin n → ZMod 2) := AddMonoidHom.mk'
    (fun x => toZModSpace _ (equivBitVec.symm (f (equivBitVec x)))) (by
      intro a b
      rw [equivBitVec_add, hadd, equivBitVec_symm_xor, map_add])
  let row (i : Fin k) := L (Pi.single i true)
  have hrow (i : Fin k) : row i = toZModSpace _ (equivBitVec.symm (f (1#k <<< i.val))) := by
    rw [← equivBitVec_single]
    rfl
  have orth (i j) : dotProduct (row i) (row j) = 0 := by
    rw [hrow, hrow, toZModSpace_dotProduct_eq_weight_mul, ← equivBitVec_symm_and,
      ZMod.natCast_eq_zero_iff]
    exact hpair i j
  have wt (i) : 4 ∣ codeWordWeight (row i) := by
    rw [hrow, codeWordWeight_toZModSpace]
    exact hwt i
  have mem (x : BitString k) : L x ∈ Submodule.span (ZMod 2) (Set.range row) := by
    rw [← Finset.univ_sum_single x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    cases x i
    · rw [show false = (0 : Bool) from rfl, Pi.single_zero, map_zero]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨i, rfl⟩
  have h := four_dvd_codeWordWeight_of_mem_span
    (Set.forall_mem_range.2 fun i => Set.forall_mem_range.2 (orth i))
    (Set.forall_mem_range.2 wt) (mem (equivBitVec.symm m))
  change 4 ∣ codeWordWeight (toZModSpace _ (equivBitVec.symm (f (equivBitVec _)))) at h
  rwa [Equiv.apply_symm_apply, codeWordWeight_toZModSpace] at h

-- The two rows 00111 and 11001 overlap in one bit. Appending parity changes
-- both weights from three to four and their overlap from one to two.
private example :
    let f := fun x : BitVec 2 =>
      (if x[0] then 7#5 else 0) ^^^ (if x[1] then 25#5 else 0)
    ∀ m, 4 ∣ weight (equivBitVec.symm (extendParity (f m))) := by
  intro f
  refine four_dvd_weight_of_xor (extendParity ∘ f) ?_ ?_ ?_
  · intro a b
    simp only [Function.comp_apply, ← extendParity_xor]
    exact congrArg extendParity ((show ∀ x y, f (x ^^^ y) = f x ^^^ f y by decide) a b)
  · decide
  · decide

end Cslib.BitString
