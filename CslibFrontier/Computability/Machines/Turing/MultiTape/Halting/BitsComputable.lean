/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable.Defs
public import Mathlib.Computability.Partrec

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.TM2.Computable
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import CslibFrontier.Foundations.Data.Nat.Primrec

/-!
# Encoding-Level `Computable → IsComputable` Bridge

Shows that any function `f : α → β` whose action on arbitrary bitstring encodings `encA, encB`
is realized by a Mathlib-`Computable` function `g : List Bool → List Bool` is multi-tape
Turing-machine `IsComputable`.

## Main results

* `Turing.MultiTapeTM.isComputable_of_computable_enc`: lifts `Computable g` on
  `List Bool → List Bool` with `g (encA a) = encB (f a)` to `IsComputable f encA encB`.
-/

public section

namespace Turing.MultiTapeTM

private def bitsToNat (w : List Bool) : ℕ :=
  ofBits (w ++ [true])

private def natToBits (n : ℕ) : List Bool :=
  n.bits.dropLast

private lemma natToBits_bitsToNat (w : List Bool) : natToBits (bitsToNat w) = w := by
  simp [natToBits, bitsToNat]

private lemma primrec_bitsToNat : Primrec bitsToNat :=
  Primrec.list_foldr_nat_bit.comp (Primrec.list_append.comp Primrec.id (Primrec.const [true]))

private lemma primrec_natToBits : Primrec natToBits :=
  ((Primrec.list_reverse.comp (Primrec.list_tail.comp Primrec.list_reverse)).comp
    Turing.PartrecToTM2.primrec_bits).of_eq fun n ↦ by
    simp [natToBits, List.tail_reverse]

private lemma poly_bitsToNat : ComputableInPolyTime bitsToNat encBits encNat := by
  have h1 : ComputableInPolyTime (fun w : List Bool ↦ w ++ [true]) encBits encBits :=
    ComputableInPolyTime.bitsAppend ComputableInPolyTime.id'
      (ComputableInPolyTime.const [true])
  exact ComputableInPolyTime.bitsToNat.comp h1

private lemma poly_natToBits : ComputableInPolyTime natToBits encNat encBits := by
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.bitsReverse.comp
    (ComputableInPolyTime.bitsTail.comp
      (ComputableInPolyTime.bitsReverse.comp hbits))).of_enc_eq fun n ↦ by
    simp [natToBits, List.tail_reverse]

/-- Any function `f : α → β` whose encoded bitstring action is implemented by a Mathlib-`Computable`
function `g : List Bool → List Bool` is multi-tape Turing-machine `IsComputable`. -/
theorem isComputable_of_computable_enc {α β : Type} {f : α → β}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (g : List Bool → List Bool) (hg : Computable g) (hfg : ∀ a, g (encA a) = encB (f a)) :
    IsComputable f encA encB := by
  let h : ℕ → ℕ := fun n ↦ bitsToNat (g (natToBits n))
  have hh : Computable h := (primrec_bitsToNat.to_comp.comp hg).comp primrec_natToBits.to_comp
  have hEncNat : ((Encodable.encode' ℕ).trans encNat) = encNat := by ext n; rfl
  have hh_tm : IsComputable h encNat encNat := by
    simpa [hEncNat] using hh.isComputable
  obtain ⟨k, State, hfin, tm, htm⟩ :=
    isComputable_iff.mp (poly_natToBits.isComputable.comp (hh_tm.comp poly_bitsToNat.isComputable))
  exact isComputable_iff.mpr ⟨k, State, hfin, tm, fun a ↦ by
    simpa [Function.comp_def, h, natToBits_bitsToNat, encBits_apply, hfg a] using htm (encA a)⟩

end Turing.MultiTapeTM
