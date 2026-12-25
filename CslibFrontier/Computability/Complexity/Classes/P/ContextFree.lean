/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Foundations.Computability.ContextFreeGrammar
public import Mathlib.Computability.RE
import CslibFrontier.Algorithms.Lean.CYK.PolyTime
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec

/-!
# Context-free languages are in `P`

Every context-free language is decidable in polynomial time on a deterministic multi-tape Turing
machine [Sipser, Theorem 7.16][Sipser2013]. The grammar is fixed, so its conversion to Chomsky
normal form (`Language.isContextFree_iff_exists_chomskyNormalFormGrammar`) costs nothing at run
time, and the machine runs the CYK algorithm (`Cslib.Algorithms.Lean.CYK.computableInPolyTime_cyk`).

Sipser's alphabets are finite. Here words over any type `T` of letters with an encoding
`encT : T ↪ List Bool` are encoded letter by letter with `encList encT`; only finitely many letters
occur in the rules, so `T` itself may be infinite. Words over `Bool` may also be given as raw bit
strings (`encBits`).

Polynomial-time decidability also gives decidability in the sense of Mathlib's `ComputablePred`
[Sipser, Theorem 4.9][Sipser2013], for letters of any `Primcodable` type. An executable decision
procedure for a given grammar is the instance
`Cslib.Algorithms.Lean.CYK.decidableMemLanguageOfContextFree`.

## Main results

* `Cslib.Complexity.mem_P_of_isContextFree`: every context-free language is in `P`.
* `Cslib.Complexity.mem_P_encBits_of_isContextFree`: every context-free language of bit strings is
  in `P encBits`.
* `Cslib.Language.IsContextFree.computablePred`: membership in a context-free language is a
  computable predicate.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **Every context-free language is in `P`** [Sipser, Theorem 7.16][Sipser2013], for words encoded
letter by letter under any encoding `encT` of the letters. -/
theorem mem_P_of_isContextFree {T : Type} {L : Language T} (hL : L.IsContextFree)
    (encT : T ↪ List Bool) : (L : Set (List T)) ∈ P (encList encT) := by
  classical
  obtain ⟨G, rfl, -⟩ := Language.isContextFree_iff_exists_chomskyNormalFormGrammar.mp hL
  exact ⟨Algorithms.Lean.CYK.cyk G, Algorithms.Lean.CYK.computableInPolyTime_cyk G encT,
    fun _ => Algorithms.Lean.CYK.cyk_eq_true_iff.symm⟩

/-- **Every context-free language of bit strings is in `P`**, with the bit string itself as input
[Sipser, Theorem 7.16][Sipser2013]. -/
theorem mem_P_encBits_of_isContextFree {L : Language Bool} (hL : L.IsContextFree) :
    (L : Set (List Bool)) ∈ P encBits :=
  let ⟨f, hf, hL⟩ := mem_P_of_isContextFree hL encBool
  ⟨f, hf.comp ComputableInPolyTime.bitsToList, hL⟩

end Cslib.Complexity

namespace Cslib.Language.IsContextFree

open Turing.MultiTapeTM Complexity

/-- **Every context-free language is decidable** [Sipser, Theorem 4.9][Sipser2013], as a computable
predicate on words over any `Primcodable` type of letters. -/
theorem computablePred {T : Type*} [Primcodable T] {L : _root_.Language T}
    (hL : L.IsContextFree) : ComputablePred (· ∈ L) := by
  -- replace the letters by their numbers, encoded in unary
  have henc : Computable (encList encUnary) :=
    (Primrec.list_flatMap .id (Primrec.list_append.comp (Primrec.list_flatMap
      (primrec_encUnary.comp .snd) (Primrec.list_cons.comp (.const true)
        (Primrec.list_cons.comp .snd (.const []))).to₂) (.const [false])).to₂).to_comp
  have hnum := (isDecidable_of_mem_P
    (mem_P_of_isContextFree (map Encodable.encode hL) encUnary)).computablePred henc
  refine (hnum.comp (Primrec.list_map .id (Primrec.encode.comp .snd).to₂).to_comp).of_eq
    fun w => ?_
  exact (List.map_injective_iff.mpr Encodable.encode_injective).mem_set_image

end Cslib.Language.IsContextFree
