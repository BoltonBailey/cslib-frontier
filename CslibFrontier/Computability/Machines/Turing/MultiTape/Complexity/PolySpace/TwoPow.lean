/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Basic
import CslibFrontier.Tactic.EncLen

/-!
# Exponential unary padding in polynomial space

If `f` is computable in polynomial space on pairs `(a, N)` with `N` in unary, and `ν a` is
computable in unary in polynomial time, then `a ↦ f (a, 2 ^ ν a)` is computable within charged
workspace `O((|encIn a| + 1) ^ E * 2 ^ (E * ν a))` for some natural exponent `E`
(`Turing.MultiTapeTM.ComputableInPolySpace.exists_inSpace_pad`), the space counterpart of
`Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolySpace.exists_inSpace_pad`: polynomial space on inputs padded
  by `2 ^ ν a` in unary gives charged workspace `O((|encIn a| + 1) ^ E * 2 ^ (E * ν a))`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolySpace

/-- **Polynomial space on unary-padded inputs.** If `f` is computable in polynomial space on pairs
`(a, N)` with `N` in unary, and the exponent `ν` is computable in unary in polynomial time, then
`a ↦ f (a, 2 ^ ν a)` is computable within charged workspace `O((|encIn a| + 1) ^ E * 2 ^ (E * ν a))`
for some natural exponent `E`. -/
theorem exists_inSpace_pad {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α × ℕ → β} {ν : α → ℕ}
    (hf : ComputableInPolySpace f (encProd encIn encUnary) encOut)
    (hν : ComputableInPolyTime ν encIn encUnary) :
    ∃ E : ℕ, ComputableInSpaceWithOutput (fun a => f (a, 2 ^ ν a)) encIn encOut
      (fun a => ((encIn a).length + 1) ^ E * 2 ^ (E * ν a)) := by
  obtain ⟨S, hS, hfS⟩ := hf.exists_inSpace
  obtain ⟨cS, dS, hcS⟩ := hS.exists_le
  obtain ⟨C, D, hpadO⟩ :=
    ComputableInPolyTime.exists_computableInO_pad (f := id)
      (ComputableInPolyTime.id' (encIn := encProd encIn encUnary)) hν
  refine ⟨max D dS, (hfS.comp (ComputableInSpaceWithOutput.of_inO hpadO)).weaken
    ⟨C + cS * 4 ^ dS, fun a => ?_⟩⟩
  set n := (encIn a).length
  set E := max D dS
  have hpos_n : 1 ≤ n + 1 := Nat.succ_pos n
  have hD : 2 ^ (D * ν a) * (n + 1) ^ D ≤ (n + 1) ^ E * 2 ^ (E * ν a) := by
    rw [Nat.mul_comm (2 ^ (D * ν a))]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hpos_n (le_max_left D dS))
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left D dS)))
  have hlen : (encProd encIn encUnary (a, 2 ^ ν a)).length + 1 ≤ 4 * ((n + 1) * 2 ^ ν a) := by
    have h1 : n + 1 ≤ (n + 1) * 2 ^ ν a := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    have h2 : 2 ^ ν a ≤ (n + 1) * 2 ^ ν a := Nat.le_mul_of_pos_left _ hpos_n
    enc_len
  have hS_le : S (a, 2 ^ ν a) ≤ cS * 4 ^ dS * ((n + 1) ^ E * 2 ^ (E * ν a)) := by
    calc S (a, 2 ^ ν a)
        ≤ cS * (4 * ((n + 1) * 2 ^ ν a)) ^ dS :=
          (hcS _).trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hlen dS))
      _ = cS * 4 ^ dS * ((n + 1) ^ dS * 2 ^ (dS * ν a)) := by
          rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (ν a) dS, Nat.mul_assoc]
      _ ≤ cS * 4 ^ dS * ((n + 1) ^ E * 2 ^ (E * ν a)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hpos_n (le_max_right D dS))
            (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_right D dS))))
  calc C * 2 ^ (D * ν a) * (n + 1) ^ D + S (a, 2 ^ ν a)
      ≤ C * ((n + 1) ^ E * 2 ^ (E * ν a)) + cS * 4 ^ dS * ((n + 1) ^ E * 2 ^ (E * ν a)) :=
        Nat.add_le_add ((Nat.mul_assoc C _ _).symm ▸ Nat.mul_le_mul_left C hD) hS_le
    _ ≤ (C + cS * 4 ^ dS) * (((n + 1) ^ E * 2 ^ (E * ν a)) + 1) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)

end Turing.MultiTapeTM.ComputableInPolySpace
