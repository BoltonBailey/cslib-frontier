/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Horn
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Logics.SecondOrder.Horn.Ordered
import CslibFrontier.Computability.Complexity.Classes.P.FirstOrder
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.P.Closure

/-!
# Polynomial-Time Evaluation of SO∃-Horn Sentences

Every existential second-order Horn (`ESO.Horn.Sentence`) sentence over a finite relational
vocabulary defines a query in polynomial time (`Cslib.Complexity.P encStructure`) over all finite
structures, including domains of cardinality `0` and `1`.

The input vocabulary and sentence are fixed (data complexity): polynomial degrees may depend on the
sentence and vocabulary, and no combined-complexity claim is made when the sentence itself is part
of the input.

The proof combines the ordered-structure translation from `ESO.Horn.Sentence` to `FO(LFP)` and its
polynomial-time evaluation on structures of cardinality at least `2` with the finiteness of the set
of well-formed encodings of structures of cardinality `< 2`.

## Main results

* `Cslib.Logic.ESO.Horn.hornSentence_queryLanguage_mem_P`: the query language of any
  `ESO.Horn.Sentence L` over a finite relational vocabulary `v` belongs to `P encStructure`.

## References

* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], Theorem 3.2.17
  (pp. 147–148), for the polynomial-time upper bound of SO∃-Horn queries.
* [N. Immerman, *Relational queries computable in polynomial time*][Immerman1986], Section 2, for
  polynomial-time evaluation of ordered FO(LFP).
-/

public section

open FirstOrder Language CategoryTheory
open Cslib.Logic Cslib.Complexity

namespace Cslib.Logic.ESO.Horn

/-- For a fixed finite relational vocabulary `v : Vocabulary L` and a fixed sentence
`Ψ : ESO.Horn.Sentence L` (data complexity), the query language of `Ψ` over all finite structures
(including universe sizes `0` and `1`) belongs to the native Turing-machine complexity class
`Cslib.Complexity.P encStructure`. -/
theorem hornSentence_queryLanguage_mem_P {L : Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (Ψ : ESO.Horn.Sentence L) :
    v.queryLanguage {M : Bundled.{0} L.Structure | Ψ.Realize M} ∈ P encStructure := by
  let K : FO.Ordered.Query L := {M : FO.Ordered.Structure L | Ψ.Realize M}
  let Ψord : ESO.Horn.Sentence (FO.Ordered.language L) :=
    Ψ.mapGuards (LHom.sumInl : L →ᴸ FO.Ordered.language L).onFormula
  have hLFP : FO.Ordered.LFPDefinable K :=
    FO.Ordered.LFPDefinable.of_horn Ψord fun M =>
      (Ψ.realize_mapGuards _ (fun φ env => FO.Ordered.realize_inputFormula φ env)).symm
  have hLarge : K.encodedLanguage v ∈ P encStructure := hLFP.encodedLanguage_mem_P v
  let Ssmall : Set EncodedStructure :=
    {a | v.WellFormed a ∧ a.1 < 2 ∧ Ψ.Realize (v.decoded a)}
  have hSsmall_fin : Ssmall.Finite := by
    let encodeSmall (a : EncodedStructure) : Fin 2 × (Fin v.count → Option Bool) :=
      (if h : a.1 < 2 then ⟨a.1, h⟩ else 0, fun i => (a.2.getD i.val []).head?)
    refine Set.Finite.of_finite_image (f := encodeSmall) (Set.toFinite _) ?_
    intro a ha b hb hab
    have ha1 : a.1 < 2 := ha.2.1
    have hb1 : b.1 < 2 := hb.2.1
    have hfst : a.1 = b.1 := by
      have h := congrArg Prod.fst hab
      simp only [encodeSmall, ha1, hb1, ↓reduceDIte, Fin.mk.injEq] at h
      exact h
    have hsnd : ∀ i : Fin v.count, (a.2.getD i.val []).head? = (b.2.getD i.val []).head? := fun i =>
      congrFun (congrArg Prod.snd hab) i
    refine Prod.ext hfst (List.ext_getElem (ha.1.1.trans hb.1.1.symm) fun idx hia hib => ?_)
    have hi : idx < v.count := ha.1.1 ▸ hia
    have hlen : ∀ (c : EncodedStructure) (hc : c ∈ Ssmall) (hic : idx < c.2.length),
        c.2[idx].length ≤ 1 := fun c hc hic => by
      have h := hc.1.2 ⟨idx, hi⟩
      rw [List.getD_eq_getElem _ _ hic] at h
      rw [h]
      have hc1 : c.1 ≤ 1 := Nat.lt_succ_iff.mp hc.2.1
      exact (Nat.pow_le_pow_left hc1 _).trans (by simp)
    have hhead : a.2[idx].head? = b.2[idx].head? := by
      have h := hsnd ⟨idx, hi⟩
      rwa [List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ hib] at h
    have htoList : ∀ l : List Bool, l.length ≤ 1 → l = l.head?.toList := fun l hl => by
      cases l with
      | nil => rfl
      | cons x xs =>
        cases xs with
        | nil => rfl
        | cons _ _ => simp at hl
    rw [htoList a.2[idx] (hlen a ha hia), htoList b.2[idx] (hlen b hb hib), hhead]
  have hSmall : Ssmall ∈ P encStructure := hSsmall_fin.mem_P
  have hEq : v.queryLanguage {M : Bundled.{0} L.Structure | Ψ.Realize M} =
      Ssmall ∪ K.encodedLanguage v := by
    ext a
    simp only [Vocabulary.mem_queryLanguage, Set.mem_union, Set.mem_ofPred_eq,
      FO.Ordered.Query.encodedLanguage, Ssmall, K]
    constructor
    · rintro ⟨hwf, hreal⟩
      rcases lt_or_ge a.1 2 with hlt | hge
      · exact Or.inl ⟨hwf, hlt, hreal⟩
      · exact Or.inr ⟨hwf, hge, hreal⟩
    · rintro (⟨hwf, _, hreal⟩ | ⟨hwf, _, hreal⟩) <;> exact ⟨hwf, hreal⟩
  rw [hEq]
  exact union_mem_P hSmall hLarge

end Cslib.Logic.ESO.Horn
