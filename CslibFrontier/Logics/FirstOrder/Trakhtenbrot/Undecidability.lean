/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Evaln
public import CslibFrontier.Logics.FirstOrder.Raw.FinSat
public import Mathlib.Computability.Halting
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Halting reduction to raw-formula finite satisfiability

Intermediate `Cslib.Logic.FO.RawFormula` reduction step toward Trakhtenbrot's theorem
(after [Trakhtenbrot1950] and [Libkin2004], Theorem 9.2 and Corollary 9.3), not the faithful
first-order language endpoint: the formulas here are library-local `RawFormula`s over the union of
all finite relational vocabularies (using unboundedly many relation symbols of arity at most
three), rather than Mathlib's `FirstOrder.Language.Sentence` over a fixed relational language.
`CslibFrontier/Logics/FirstOrder/Trakhtenbrot/Binary.lean` compresses these raw formulas into a
single relation symbol of arity `l ≥ 2` (`Cslib.Logic.FO.RawFormula.singleRel`), and
`CslibFrontier/Logics/FirstOrder/Trakhtenbrot/Sentence.lean` decodes that reduction to prove
Trakhtenbrot's theorem and the monadic decidability dichotomy for Mathlib's `L.Sentence`
(`FirstOrder.Language.Sentence.not_computablePred_finSat`,
`FirstOrder.Language.Sentence.not_rePred_finValid`,
`FirstOrder.Language.Sentence.computablePred_finSat_iff`).

The reduction is from the halting problem for Mathlib's partial recursive codes
(`ComputablePred.halting_problem`). For a code `c`, `Trakhtenbrot.haltSentence c` is the
conjunction of the arithmetic axioms
(`CslibFrontier/Logics/FirstOrder/Trakhtenbrot/Arithmetic.lean`),
the axioms for the graphs of `evaln · d` for all codes `d` with `encode d ≤ encode c`
(`CslibFrontier/Logics/FirstOrder/Trakhtenbrot/Evaln.lean`), and the goal "the graph of `c` contains
a tuple `(k, 0, x)`". Then `c` halts on input `0` iff `haltSentence c` has a finite model
(`Trakhtenbrot.eval_dom_iff_finSat`):

* if `evaln K c 0 = some x`, the true arithmetic and the true graphs of `evaln k d` for `k ≤ K`
  on a large enough initial segment `Fin N` form a model;
* in a finite model the arithmetic is standard (`arithModel_faithful`), so a tuple `(k, 0, x)` in
  the graph of `c` is a true fact `evaln k c 0 = some x` (`evaln_of_model`).

The map `c ↦ haltSentence c` is primitive recursive (`Trakhtenbrot.primrec_haltSentence`), yielding
the unbounded-vocabulary `RawFormula` undecidability and non-r.e. steps consumed by `Binary.lean`
and `Sentence.lean`.

## Main definitions

* `Cslib.Logic.FO.Trakhtenbrot.haltSentence`: the raw sentence encoding whether a code halts on `0`.

## Main results

* `Cslib.Logic.FO.Trakhtenbrot.eval_dom_iff_finSat`: the halting-to-`RawFormula` reduction step.
* `Cslib.Logic.FO.Trakhtenbrot.primrec_haltSentence`: `haltSentence` is primitive recursive.
* `Cslib.Logic.FO.RawFormula.not_computablePred_finSat`: intermediate `RawFormula` undecidability
  step over the union of all finite relational vocabularies.
* `Cslib.Logic.FO.RawFormula.not_rePred_finValid`,
  `Cslib.Logic.FO.RawFormula.not_rePred_not_finSat`: intermediate `RawFormula` non-r.e. steps for
  `FinValid` and `¬FinSat`.

## References

* [B. A. Trakhtenbrot, *Impossibility of an algorithm for the decision problem in finite
  classes*][Trakhtenbrot1950]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004]
-/

public section

namespace Cslib.Logic.FO

open RawFormula
open Nat.Partrec (Code)
open Encodable (encode)

namespace Trakhtenbrot

variable {M : Type*}

/-! ### The reduction -/

/-- "The graph of code number `m` contains a tuple `(k, 0, x)`." -/
private def goalF (m : ℕ) : RawFormula :=
  ex 0 (ex 1 (ex 2 (conj (rel 1 [1]) (rel (m + 4) [0, 1, 2]))))

/-- The raw sentence of a code `c`: the arithmetic axioms, the goal "`c` halts on input `0`", and
the `evaln` axioms for all codes up to `c`. -/
def haltSentence (c : Code) : RawFormula :=
  bigConj (arithAxioms ++ goalF (encode c) ::
    (List.range (encode c + 1)).map fun m => evAx (Denumerable.ofNat Code m))

private theorem realize_goalF {I : ℕ → List M → Prop} {v : ℕ → M} (m : ℕ) :
    (goalF m).Realize I v ↔ ∃ k z x, I 1 [z] ∧ I (m + 4) [k, z, x] := by
  simp [goalF]

theorem realize_haltSentence {I : ℕ → List M → Prop} {v : ℕ → M} (c : Code) :
    (haltSentence c).Realize I v ↔ ArithModel I ∧
      (∃ k z x, I 1 [z] ∧ I (encode c + 4) [k, z, x]) ∧
        ∀ d : Code, encode d ≤ encode c → (evAx d).Realize I v := by
  simp only [haltSentence, realize_bigConj, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_range]
  refine ⟨fun h => ⟨realize_arithAxioms.1 fun φ hφ => h φ (Or.inl hφ),
    (realize_goalF _).1 (h _ (Or.inr (Or.inl rfl))), fun d hd =>
      h _ (Or.inr (Or.inr ⟨encode d, by omega, congrArg evAx (Denumerable.ofNat_encode d)⟩))⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ φ (hφ | rfl | ⟨m, hm, rfl⟩)
  · exact realize_arithAxioms.2 h1 φ hφ
  · exact (realize_goalF _).2 h2
  · exact h3 _ (by rw [Denumerable.encode_ofNat]; omega)

/-- Halting-to-`RawFormula` reduction step: a `Nat.Partrec.Code` halts on input `0` iff
`haltSentence c` has a finite nonempty model (`RawFormula.FinSat`). -/
theorem eval_dom_iff_finSat (c : Code) : (Code.eval c 0).Dom ↔ FinSat (haltSentence c) := by
  constructor
  · intro h
    obtain ⟨K, hK : Code.evaln K c 0 = some ((Code.eval c 0).get h)⟩ :=
      Code.evaln_complete.1 (Part.get_mem h)
    let N := K + outBound K (encode c) + 1
    refine ⟨Fin N, inferInstance, ⟨⟨0, by omega⟩⟩, stdInterp N K, fun _ => ⟨0, by omega⟩, ?_⟩
    rw [realize_haltSentence]
    refine ⟨arithModel_stdInterp, ⟨⟨K, by omega⟩, ⟨0, by omega⟩,
      ⟨(Code.eval c 0).get h, by have := le_outBound le_rfl le_rfl hK; omega⟩,
      (stdInterp_zero _).2 rfl, ?_⟩,
      fun d hd => (realize_evAx _).2 (stdInterp_caseSem (by omega) d hd)⟩
    exact (stdInterp_ev ..).2 ⟨le_rfl, hK⟩
  · rintro ⟨M, _, _, I, v, h⟩
    obtain ⟨hA, ⟨k, z, x, hz, hI⟩, hE⟩ := (realize_haltSentence c).1 h
    obtain ⟨N, e, hlt, hz', hs, hp⟩ := arithModel_faithful hA
    have H : Code.evaln (e k) c (e z) = some (e x) :=
      evaln_of_model (fun a => (e a : ℕ)) hlt hz' hs hp
        (fun d hd => (realize_evAx d).1 (hE d hd)) c le_rfl k z x hI
    exact Part.dom_iff_mem.2 ⟨_, Code.evaln_sound ((hz' z).1 hz ▸ H)⟩

/-! ### Computability of the reduction -/

section Primrec

open Primrec

private theorem primrec_goalF : Primrec goalF :=
  primrec_ex (const 0) (primrec_ex (const 1) (primrec_ex (const 2)
    (primrec_conj (const (rel 1 [1]))
      (primrec_rel (nat_add.comp Primrec.id (const 4)) (const [0, 1, 2])))))

/-- The reduction `c ↦ haltSentence c` is primitive recursive. -/
theorem primrec_haltSentence : Primrec haltSentence :=
  primrec_bigConj.comp (list_append.comp (const arithAxioms)
    (list_cons.comp (primrec_goalF.comp Primrec.encode)
      (list_map (list_range.comp (succ.comp Primrec.encode))
        (primrec_evAx.comp ((Primrec.ofNat Code).comp snd)).to₂)))

end Primrec

end Trakhtenbrot

namespace RawFormula

open Trakhtenbrot

/-! ### Unbounded-vocabulary `RawFormula` undecidability steps -/

/-- Intermediate `RawFormula` undecidability step (a step toward [Trakhtenbrot1950] and
[Libkin2004], Theorem 9.2, not the fixed-language `FirstOrder.Language.Sentence` theorem):
`RawFormula.FinSat` is undecidable over the union of all finite relational vocabularies, using
unboundedly many relation symbols of arity at most three. Consumed by
`Cslib.Logic.FO.RawFormula.not_exists_computable_finSat_of_mem` in
`CslibFrontier/Logics/FirstOrder/Trakhtenbrot/Binary.lean` and by the faithful `L.Sentence`
theorem `FirstOrder.Language.Sentence.not_computablePred_finSat` in
`CslibFrontier/Logics/FirstOrder/Trakhtenbrot/Sentence.lean`. -/
theorem not_computablePred_finSat : ¬ComputablePred FinSat := fun h =>
  ComputablePred.halting_problem 0 <|
    (h.comp primrec_haltSentence.to_comp).of_eq fun c => (eval_dom_iff_finSat c).symm

/-- Intermediate `RawFormula` non-r.e. step (a step toward [Libkin2004], Corollary 9.3, not the
fixed-language `FirstOrder.Language.Sentence` theorem): `RawFormula.FinValid` is not recursively
enumerable over the union of all finite relational vocabularies. Consumed by
`RawFormula.not_rePred_not_finSat` (for `FirstOrder.Language.Sentence.not_rePred_not_finSat` and
`FirstOrder.Language.Sentence.not_rePred_finValid`) and by
`Cslib.Logic.FO.RawFormula.not_exists_rePred_finValid_of_mem`. -/
theorem not_rePred_finValid : ¬REPred FinValid := fun h =>
  ComputablePred.halting_problem_not_re 0 <|
    (h.comp (primrec_neg primrec_haltSentence).to_comp).of_eq fun c => by
      rw [finValid_neg_iff, ← eval_dom_iff_finSat]

/-- Intermediate `RawFormula` non-r.e. step for finite unsatisfiability over the union of all
finite relational vocabularies, consumed by
`FirstOrder.Language.Sentence.not_rePred_not_finSat`. -/
theorem not_rePred_not_finSat : ¬REPred fun φ => ¬FinSat φ := fun h =>
  not_rePred_finValid <| (h.comp (primrec_neg Primrec.id).to_comp).of_eq fun φ =>
    (finValid_iff_not_finSat_neg φ).symm

end RawFormula

end Cslib.Logic.FO
