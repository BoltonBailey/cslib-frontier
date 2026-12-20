/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Concatenation
public import CslibFrontier.Foundations.Data.Code.NearestDecoding

/-!
# Hard decisions for concatenated codes

Decode each block to a nearest inner symbol and apply the outer decoder to the resulting
word. The re-encoded blocks are at least as close to the received word as the transmitted
blocks. Thus the distance between the two concatenations is at most twice the error count.

The proof of [GuruswamiRudraSudan2025], Proposition 14.1.1, needs the number of incorrect
inner decisions. A received block may differ from the transmitted block and still decode
correctly. The bound below counts disagreements after decoding.
-/

public section

namespace Cslib.Code

open BitString

variable {ι κ A B : Type*} [Fintype ι] [Fintype κ] [DecidableEq A] [DecidableEq B]
  {inner : A → κ → B} {dec : (κ → B) → A} {d D : ℕ}

private theorem hardDecision_distance_le
    (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : IsNearestDecoder inner dec) (c : ι → A) (y : ι × κ → B) :
    d * hammingDist (fun i => dec fun j => y (i, j)) c ≤
      2 * hammingDist (concat inner c) y := by
  let z := fun i => dec fun j => y (i, j)
  have near : hammingDist (concat inner z) y ≤ hammingDist (concat inner c) y := by
    have rows (x : ι × κ → B) :
        hammingDist x y = ∑ i, hammingDist (fun j => x (i, j)) (fun j => y (i, j)) :=
      hammingDist_concat id (Function.curry x) (Function.curry y)
    rw [rows, rows]
    exact Finset.sum_le_sum fun i _ => hd (fun j => y (i, j)) (c i)
  refine (mul_hammingDist_le_hammingDist_concat hinner z c).trans ?_
  rw [two_mul]
  exact (hammingDist_triangle_right _ _ y).trans (Nat.add_le_add near le_rfl)

/-- [GuruswamiRudraSudan2025], Algorithm 14.1.1 and Proposition 14.1.1. A hard
decision per inner block followed by an outer unique decoder recovers the message
when four times the error count is less than `d * D`. Here `d` bounds the inner distance
from below and the supplied outer decoder corrects fewer than `D / 2` errors. -/
theorem hardDecision_decode_eq {M : Type*} {encode : M → ι → A} {decode : (ι → A) → M}
    (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : IsNearestDecoder inner dec)
    (hout : ∀ m w, 2 * hammingDist w (encode m) < D → decode w = m)
    {m : M} {y : ι × κ → B} (hy : 4 * hammingDist (concat inner (encode m)) y < d * D) :
    decode (fun i => dec fun j => y (i, j)) = m := by
  apply hout
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
  rw [Nat.mul_left_comm d 2]
  exact (Nat.mul_le_mul_left 2 (hardDecision_distance_le hinner hd _ _)).trans_lt (by omega)

end Cslib.Code
