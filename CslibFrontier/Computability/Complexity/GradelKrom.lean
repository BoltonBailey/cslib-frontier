/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Krom.Ordered
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure
public import CslibFrontier.Computability.Complexity.Fagin.Ordered
public import CslibFrontier.Computability.Complexity.Gradel
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reachability
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure.Converse
import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime

/-!
# Grädel's characterization of nondeterministic logarithmic space

Grädel's theorem ([Gradel1992]; [Gradel2007, §3.2.4, Theorem 3.2.24]) states that existential
second-order Krom logic (`SO∃-Krom`, i.e., `Σ¹₁-KROM`) captures nondeterministic logarithmic space
(`NL`) on ordered finite structures. On the library's canonically ordered finite structures
(`Fin n` with `2 ≤ n`), this module proves the BIT-proviso form of [Gradel2007, §3.2.4,
Theorem 3.2.24]: the equivalence between `KromDefinable` and native `NL` over the source-only
binary structure encoding `encStructure`.

**Guard-syntax and vocabulary scope:** In `KromDefinable`, clause guards are arbitrary first-order
formulas over `language L`: the input relations, `=`, `≤`, `BIT`, and the numeric constants `0`,
`1`, and `max` (Immerman's Provisos 1.14–1.15, [Immerman1999]). The clause *shape* matches
[Gradel2007, §3.2.4, Definition 3.2.21], whereas the guard *vocabulary* is richer than Grädel's
ordered structures (`FO[<]`), because `BIT` is not first-order definable from `<`. By contrast,
`HornDefinable` in `CslibFrontier/Logics/SecondOrder/Horn/Ordered.lean` uses quantifier-free
guards over `language (succLanguage L)` (which also includes `BIT`), while [Gradel1992] is
understood (from its abstract and secondary accounts; full text not consulted) to treat
quantifier-free guards over successor structures without `BIT`. Neither the BIT-free form (guards
over `≤` only) nor the quantifier-free successor form of [Gradel1992] is proved here.

* **Upper bound (`SO∃-Krom ⊆ NL`):** every `KromDefinable` query translates into FO(TC)
  (`KromDefinable.tcDefinable`, via Aspvall–Plass–Tarjan's implication-graph characterization and
  one-hot literal tagging) and is decided in nondeterministic logarithmic space by the library's
  native FO(TC) model checker (`TCDefinable.encodedLanguage_mem_NL`).
* **Converse (`NL ⊆ SO∃-Krom`):** given `K.encodedLanguage v ∈ NL encStructure`, closure of FO(TC)
  under negation (equivalently `NL = coNL`) places `Kᶜ.encodedLanguage v` in `NL encStructure`.
  By Immerman's ordered first-order `NL`-completeness of `Reach`
  (`exists_fullTupleInterpretation_Reach_of_encodedLanguage_mem_NL`), a single positive-dimensional
  full-tuple interpretation `I : FullTupleInterpretation L Language.graph d` reduces `Kᶜ` to
  `Reach`, hence reduces `K` to `Reachᶜ`. Pulling back the three-clause unary SO∃-Krom witness
  `reachComplSentence` along `I.onKromSentence` yields a single-relation SO∃-Krom sentence
  (of arity `d`) defining `K`. Note that the witness constructed here uses relation arity `d`
  matching configuration-tuple dimension, whereas unary (`arity = 1`) SO∃-Krom suffices for graph
  queries such as `Reachᶜ` and `STReachᶜ` whose vertices fit directly in `Fin M.size`; whether unary
  SO∃-Krom suffices for general `NL` queries is not addressed here.

Together with `FO(TC) = NL`, `SO∃-Horn = P`, and `SO∃ = NP`, this completes the descriptive
inclusions `SO∃-Krom = FO(TC) = FO(positive TC) = NL ⊆ SO∃-Horn = P ⊆ SO∃ = NP` on canonically
ordered structures.

## Main results

* `Cslib.Logic.FO.Ordered.KromDefinable.encodedLanguage_mem_NL`: SO∃-Krom definable ordered
  queries are in native `NL`.
* `Cslib.Logic.FO.Ordered.KromDefinable.of_encodedLanguage_mem_NL`: every ordered query in native
  `NL` is `KromDefinable`.
* `Cslib.Logic.FO.Ordered.kromDefinable_iff_encodedLanguage_mem_NL`: **Grädel's theorem
  (BIT-proviso form, `SO∃-Krom = NL`)** on canonically ordered finite structures with `BIT`.
* `Cslib.Logic.FO.Ordered.kromDefinable_iff_tcDefinable`,
  `Cslib.Logic.FO.Ordered.kromDefinable_iff_posTCDefinable`: `SO∃-Krom` coincides with `FO(TC)`
  and `FO(positive TC)`.
* `Cslib.Logic.FO.Ordered.KromDefinable.compl`: `SO∃-Krom` definability is closed under complement.
* `Cslib.Logic.FO.Ordered.ESODefinable.of_krom`,
  `Cslib.Logic.FO.Ordered.KromDefinable.esoDefinable`: `SO∃-Krom` definability implies ordered
  `ESO` definability.
* `Cslib.Logic.FO.Ordered.KromDefinable.hornDefinable`: `SO∃-Krom` definability implies
  `SO∃-Horn` definability (`NL ⊆ P` in descriptive logic).

## References

* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], §3.2.4,
  Definition 3.2.21, Proposition 3.2.23, and Theorem 3.2.24 (Springer 2007 page numbers
  unverified), for SO-KROM, its existential fragment Σ¹₁-KROM (with arbitrary first-order guards
  over ordered structures), and the capture of `NL`.
* [E. Grädel, *Capturing complexity classes by fragments of second-order logic*][Gradel1992],
  the original source of the SO∃-Krom characterization of `NL` over successor structures
  (consulted through its abstract only; quantifier-free guard details and section/theorem locators
  are unverified).
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988],
  Corollary 3, for `NL = coNL` and `FO(TC) = FO(positive TC) = NL`.
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Theorem 3.16, for first-order
  `NL`-completeness of `REACH`.
-/

public section

open FirstOrder Language

namespace Cslib.Logic.FO.Ordered

open Cslib.Complexity

variable {L : Language}

/-- **SO∃-Krom definable queries are in native `NL`.** This is the upper bound of Grädel's
characterization of `NL`, going through `FO(TC)` and the library's native `FO(TC)` model checker. -/
theorem KromDefinable.encodedLanguage_mem_NL [L.IsRelational] {K : Query L}
    (hK : KromDefinable K) (v : Vocabulary L) :
    K.encodedLanguage v ∈ NL encStructure :=
  hK.tcDefinable.encodedLanguage_mem_NL v

/-- **Every native `NL` ordered query is SO∃-Krom definable.** Via `NL = coNL` (FO(TC) negation)
and ordered first-order `NL`-completeness of `Reach`, `K` reduces to `Reachᶜ` by a single
full-tuple interpretation, pulling back the three-clause unary cut sentence `reachComplSentence`. -/
theorem KromDefinable.of_encodedLanguage_mem_NL [L.IsRelational]
    (v : Vocabulary L) {K : Query L} (hK : K.encodedLanguage v ∈ NL encStructure) :
    KromDefinable K := by
  have htcCompl : TCDefinable Kᶜ := ((tcDefinable_iff_encodedLanguage_mem_NL v K).mpr hK).compl
  have hComplNL : Kᶜ.encodedLanguage v ∈ NL encStructure :=
    htcCompl.encodedLanguage_mem_NL v
  obtain ⟨d, hd, I, hI⟩ :=
    exists_fullTupleInterpretation_Reach_of_encodedLanguage_mem_NL v hComplNL
  refine KromDefinable.of_fullTupleInterpretation hd I kromDefinable_compl_Reach fun M => ?_
  have hM := not_congr (hI M)
  simpa only [Set.mem_compl_iff, not_not] using hM

/-- **Grädel's theorem (`SO∃-Krom = NL`, BIT-proviso form of [Gradel2007, §3.2.4,
Theorem 3.2.24]):** an ordered query over a finite relational vocabulary is `KromDefinable` if
and only if its source-only encoded language is decidable in native nondeterministic logarithmic
space. Clause guards in `KromDefinable` are arbitrary first-order formulas over `language L`
(input relations, `=`, `≤`, `BIT`, and the constants `0`, `1`, `max`; Immerman's Provisos
1.14–1.15); only the clause *shape* matches [Gradel2007, §3.2.4, Definition 3.2.21], as `BIT` is
not first-order definable from `<`. Neither the BIT-free form (guards over `≤` only) nor the
quantifier-free successor form attributed to [Gradel1992] is proved here. -/
theorem kromDefinable_iff_encodedLanguage_mem_NL [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    KromDefinable K ↔ K.encodedLanguage v ∈ NL encStructure :=
  ⟨fun h => h.encodedLanguage_mem_NL v, KromDefinable.of_encodedLanguage_mem_NL v⟩

/-- **Descriptive equivalence `SO∃-Krom = FO(TC)`** on canonically ordered finite structures over
a finite relational vocabulary (with `BIT` in `language L`). -/
theorem kromDefinable_iff_tcDefinable [L.IsRelational] (v : Vocabulary L) (K : Query L) :
    KromDefinable K ↔ TCDefinable K :=
  (kromDefinable_iff_encodedLanguage_mem_NL v K).trans
    (tcDefinable_iff_encodedLanguage_mem_NL v K).symm

/-- **Descriptive equivalence `SO∃-Krom = FO(positive TC)`** on canonically ordered finite
structures over a finite relational vocabulary (with `BIT` in `language L`). -/
theorem kromDefinable_iff_posTCDefinable [L.IsRelational] (v : Vocabulary L) (K : Query L) :
    KromDefinable K ↔ PosTCDefinable K :=
  (kromDefinable_iff_encodedLanguage_mem_NL v K).trans
    (posTCDefinable_iff_encodedLanguage_mem_NL v K).symm

/-- **SO∃-Krom definability is closed under complement** on canonically ordered structures over a
finite relational vocabulary, via `SO∃-Krom = FO(TC)` and complement closure of `FO(TC)`. -/
theorem KromDefinable.compl [L.IsRelational] (v : Vocabulary L) {K : Query L}
    (hK : KromDefinable K) : KromDefinable Kᶜ :=
  (kromDefinable_iff_tcDefinable v Kᶜ).mpr hK.tcDefinable.compl

/-- A query defined by an SO∃-Krom sentence over the ordered vocabulary is ESO definable. -/
theorem ESODefinable.of_krom {K : Query L} (Φ : ESO.Krom.Sentence (language L))
    (hΦ : ∀ M : Structure L, M ∈ K ↔ Φ.Realize M) : ESODefinable K :=
  ⟨Φ.toESO, fun M => (hΦ M).trans (ESO.Krom.Sentence.realize_toESO Φ).symm⟩

/-- **SO∃-Krom definability is a special case of ESO definability.** -/
theorem KromDefinable.esoDefinable {K : Query L} (hK : KromDefinable K) : ESODefinable K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact ESODefinable.of_krom Φ hΦ

/-- **Every SO∃-Krom definable ordered query over a finite relational vocabulary is SO∃-Horn
definable** (`NL ⊆ P` in descriptive logic). -/
theorem KromDefinable.hornDefinable [L.IsRelational] (v : Vocabulary L) {K : Query L}
    (hK : KromDefinable K) : HornDefinable K :=
  HornDefinable.of_encodedLanguage_mem_P v (NL_subset_P (hK.encodedLanguage_mem_NL v))

end Cslib.Logic.FO.Ordered
