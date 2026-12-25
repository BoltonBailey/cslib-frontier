/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
import CslibFrontier.Tactic.PolyTime

/-!
# Padding by positive numbers

To pad an instance of a graph, number or set problem it is convenient to record one positive number
`n` in it: as a vertex label, a weight or an element. `Cslib.Complexity.Paddable.of_nat` turns such
a construction into paddability by bit strings, by recording `y : List Bool` as the number whose
little-endian binary digits are `y ++ [true]`. The final `true` makes the number positive and keeps
the trailing zeros of `y`.

## Main results

* `Cslib.Complexity.Paddable.of_nat`: padding by positive numbers gives paddability.

## References

* [L. Berman, J. Hartmanis, *On isomorphisms and density of NP and other complete
  sets*][BermanHartmanis1975], Cornell TR75-260 (1975), Lemmas 3 and 5
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- A language is paddable when positive numbers can be recorded in its instances: `pad a n` is a
member exactly when `a` is, and `unpad` reads `n` back. The bit string `y` is recorded as the number
with binary digits `y ++ [true]`. -/
theorem Paddable.of_nat {α : Type} {encA : α ↪ List Bool} {A : Set α} {pad : α → ℕ → α}
    {unpad : α → ℕ}
    (hpad : ComputableInPolyTime (fun p : α × ℕ => pad p.1 p.2) (encProd encA encNat) encA)
    (hunpad : ComputableInPolyTime unpad encA encNat)
    (hdec : ∀ a n, 0 < n → unpad (pad a n) = n)
    (hmem : ∀ a n, 0 < n → (pad a n ∈ A ↔ a ∈ A)) : Paddable encA A := by
  have hbits (y : List Bool) : (ofBits (y ++ [true])).bits = y ++ [true] := by
    rw [bits_ofBits, List.rdropWhile_concat_neg _ _ _ (by decide)]
  have hpos (y : List Bool) : 0 < ofBits (y ++ [true]) := by
    refine Nat.pos_of_ne_zero fun h => ?_
    simpa [h] using hbits y
  refine ⟨fun a y => pad a (ofBits (y ++ [true])), fun a => (unpad a).bits.dropLast, ?_, ?_,
    fun a y => ?_, fun a y => hmem a _ (hpos y)⟩
  · polytime
  · have hlen : ComputableInPolyTime (fun a => (unpad a).bits) encA encBits :=
      hunpad.of_enc_eq fun _ => rfl
    refine (ComputableInPolyTime.bitsTakeWithInput hlen
      (count := fun a => (unpad a).bits.length - 1) (by fun_prop)).of_enc_eq fun a => ?_
    simp only [encBits_apply, List.dropLast_eq_take]
  · simp only [hdec _ _ (hpos y), hbits, List.dropLast_concat]

end Cslib.Complexity
