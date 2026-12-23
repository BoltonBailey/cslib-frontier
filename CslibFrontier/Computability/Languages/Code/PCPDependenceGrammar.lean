/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.PCPDependence
public import CslibFrontier.Computability.Languages.LinearGrammar
public import CslibFrontier.Computability.Languages.RightLinearGrammar
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Undecidability of independence for regular languages given by right-linear grammars

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 9.1, p. 577] (attributed to
their reference [114]) show that there is an `n`-dependence system `D` such that membership in `D`
is decidable for every set with fewer than `n` elements, while it is undecidable whether a given
regular language is `D`-independent. `CslibFrontier.Computability.Languages.Code.PCPDependence`
defines the `4`-dependence system `pcpDependence` of the proof, proves part (a), and proves that
no computable predicate on PCP instances decides `pcpDependence`-independence of the regular
languages `L_{U,V}` (`pcpLanguage`). This file proves part (b) as stated, with the regular
language as input.

**Input presentation.** A regular language is given by a right-linear grammar
(`Cslib.ForMathlib.ContextFreeGrammar.IsRightLinear`) presented as a
`Cslib.Language.ListGrammar` (nonterminals `ℕ`, a list of rules), which has a `Primcodable`
instance. Every right-linear grammar generates a regular language, over any alphabet
(`Cslib.ForMathlib.ContextFreeGrammar.IsRightLinear.isRegular`), and over a finite alphabet every
regular language has a right-linear grammar
(`Cslib.ForMathlib.Language.isRegular_iff_exists_rightLinear`). As in
`CslibFrontier.Computability.Languages.Code.PCPGrammar`, the theorem states that no computable
predicate `p` on grammars satisfies `p G ↔ L(G) ∉ D` for every right-linear `G`, so `p` may
behave arbitrarily on other grammars.

**Construction (deviation from the proof).** The proof reduces from PCP through the language
`L_{U,V} = ({0,1}*$)*{0,1}* ∪ @({0,1}*$)*{0,1}* ∪ {u₀¢v₀$⋯$u_{n-1}¢v_{n-1}}` itself. Here the
grammar `pcpDependenceGrammar P` has the rules `0 → 1`, `0 → @ 1`, `0 → u₀¢v₀$⋯$u_{n-1}¢v_{n-1}`,
`1 → ε`, and `1 → x 1` for `x = $` and the letters `x` occurring in the dominoes of `P`. It
generates the sub-language of `L_{U,V}` in which the letters of `α` are restricted to those of
`P` (`language_pcpDependenceGrammar_subset`). This sub-language still contains the three words
of the generating set of every solution, so it is `pcpDependence`-dependent iff `P` has a
solution (`language_pcpDependenceGrammar_mem_pcpDependence_iff`). Unlike `L_{U,V}`, it has a
grammar with finitely many rules for every PCP alphabet `α`, finite or not, and the grammar is
computed primitive recursively from `P`.

**Alphabet.** The PCP alphabet `{0, 1}` of the proof is a `Primcodable` type `α` with two
distinct letters, and `X = α ⊕ {¢, $, @}`; for `α = Bool` this is the alphabet
`X = {0, 1, ¢, $, @}` of the proof.

## Main definitions

* `Cslib.Language.PCPDependence.pcpDependenceGrammar`: a right-linear grammar whose language is
  `pcpDependence`-dependent iff the PCP instance has a solution.

## Main results

* `Cslib.Language.PCPDependence.isRightLinear_pcpDependenceGrammar`,
  `Cslib.Language.PCPDependence.language_pcpDependenceGrammar_subset`,
  `Cslib.Language.PCPDependence.language_pcpDependenceGrammar_mem_pcpDependence_iff`,
  `Cslib.Language.PCPDependence.primrec_pcpDependenceGrammar`: the grammar is right-linear,
  generates a sub-language of `L_{U,V}` that is dependent iff the instance is solvable, and is
  computed primitive recursively from the instance.
* `Cslib.Language.PCPDependence.not_exists_computablePred_notMem_pcpDependence_language`: no
  computable predicate on right-linear grammars decides `pcpDependence`-independence of the
  generated language, Theorem 9.1(b).
* `Cslib.Language.PCPDependence.exists_isNDependenceSystem_not_exists_computablePred_rightLinear`:
  Theorem 9.1 with `n = 4`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language.PCPDependence

open Cslib.PostCorrespondence Cslib.ForMathlib
open _root_.ContextFreeGrammar (derives_map_terminal_iff mem_language_iff)

variable {α : Type*}

/-- The letters `$` and the letters occurring in the dominoes of `P`. -/
private def starLetters (P : List (Domino α)) : List (α ⊕ Mark) :=
  .inr .dollar :: (P.flatMap fun d => d.top ++ d.bottom).map .inl

/-- The rules `1 → ε` and `1 → x 1` for the letters `x` of `S`. -/
private def starRules (S : List (α ⊕ Mark)) : List (ContextFreeRule (α ⊕ Mark) ℕ) :=
  ⟨1, []⟩ :: S.map fun x => ⟨1, [.terminal x, .nonterminal 1]⟩

/-- The rules `0 → 1`, `0 → @ 1`, and `0 → u₀¢v₀$⋯$u_{n-1}¢v_{n-1}`. -/
private def startRules (P : List (Domino α)) : List (ContextFreeRule (α ⊕ Mark) ℕ) :=
  [⟨0, [.nonterminal 1]⟩, ⟨0, [.terminal (.inr .atSign), .nonterminal 1]⟩,
    ⟨0, (instanceWord P).map .terminal⟩]

/-- A right-linear grammar for the PCP instance `P`: initial nonterminal `0`, rules `0 → 1`,
`0 → @ 1`, `0 → u₀¢v₀$⋯$u_{n-1}¢v_{n-1}`, `1 → ε`, and `1 → x 1` for `x = $` and the letters
`x` occurring in the dominoes of `P`. Its language is the part of `L_{U,V}` (`pcpLanguage P`)
whose letters of `α` occur in `P`. -/
def pcpDependenceGrammar (P : List (Domino α)) : ListGrammar (α ⊕ Mark) :=
  ⟨0, startRules P ++ starRules (starLetters P)⟩

/-- The grammar `pcpDependenceGrammar P` is right-linear. -/
theorem isRightLinear_pcpDependenceGrammar (P : List (Domino α)) :
    ContextFreeGrammar.IsRightLinear (pcpDependenceGrammar P).toGrammar := by
  classical
  intro r hr
  simp only [ListGrammar.toGrammar, pcpDependenceGrammar, startRules, starRules,
    List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | rfl | rfl) | rfl | ⟨x, -, rfl⟩
  · exact Or.inr ⟨[], 1, rfl⟩
  · exact Or.inr ⟨[.inr .atSign], 1, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨[], rfl⟩
  · exact Or.inr ⟨[x], 1, rfl⟩

section Language

variable {P : List (Domino α)}

private theorem mem_rules_iff {r : ContextFreeRule (α ⊕ Mark) ℕ} :
    r ∈ (pcpDependenceGrammar P).rules ↔ (r ∈ startRules P ∨ r = ⟨1, []⟩) ∨
      ∃ x ∈ starLetters P, r = ⟨1, [.terminal x, .nonterminal 1]⟩ := by
  simp only [pcpDependenceGrammar, starRules, List.mem_append, List.mem_cons, List.mem_map]
  constructor
  · rintro (h | h | ⟨x, hx, rfl⟩)
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr ⟨x, hx, rfl⟩]
  · rintro ((h | h) | ⟨x, hx, rfl⟩)
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨x, hx, rfl⟩)]

/-- Nonterminal `1` derives exactly the words over `starLetters P`. -/
private theorem derives_one_iff (w : List (α ⊕ Mark)) :
    (pcpDependenceGrammar P).toGrammar.Derives [.nonterminal 1] (w.map .terminal) ↔
      ∀ x ∈ w, x ∈ starLetters P := by
  induction w with
  | nil =>
    simp only [List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    exact ListGrammar.derives_nonterminal_map_terminal_iff.mpr
      ⟨⟨1, []⟩, mem_rules_iff.mpr (Or.inl (Or.inr rfl)), rfl, .refl _⟩
  | cons c w ih =>
    rw [List.forall_mem_cons, ← ih, ListGrammar.derives_nonterminal_map_terminal_iff]
    constructor
    · rintro ⟨r, hr, h1, hd⟩
      rcases mem_rules_iff.mp hr with (hr | rfl) | ⟨x, hx, rfl⟩
      · simp only [startRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp at h1
      · simpa using (derives_map_terminal_iff (w := [])).mp hd
      · obtain ⟨y, hy, hd⟩ :=
          (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff (u := [x]) (v := [])).mp
            hd
        obtain ⟨rfl, rfl⟩ : c = x ∧ w = y := by simpa using hy
        exact ⟨hx, hd⟩
    · rintro ⟨hc, hw⟩
      exact ⟨_, mem_rules_iff.mpr (Or.inr ⟨c, hc, rfl⟩), rfl,
        (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff (u := [c]) (v := [])).mpr
          ⟨w, by simp, hw⟩⟩

/-- The words of `pcpDependenceGrammar P`. -/
private theorem mem_language_pcpDependenceGrammar_iff {w : List (α ⊕ Mark)} :
    w ∈ (pcpDependenceGrammar P).toGrammar.language ↔
      ((∀ x ∈ w, x ∈ starLetters P) ∨
        ∃ w', w = .inr .atSign :: w' ∧ ∀ x ∈ w', x ∈ starLetters P) ∨ w = instanceWord P := by
  rw [mem_language_iff, ListGrammar.derives_nonterminal_map_terminal_iff]
  have hstart : ∀ r ∈ startRules P, r ∈ (pcpDependenceGrammar P).rules :=
    fun r hr => mem_rules_iff.mpr (Or.inl (Or.inl hr))
  constructor
  · rintro ⟨r, hr, h0, hd⟩
    rcases mem_rules_iff.mp hr with (hr | rfl) | ⟨x, -, rfl⟩
    · simp only [startRules, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · obtain ⟨y, hy, hd⟩ :=
          (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff (u := []) (v := [])).mp
            hd
        obtain rfl : w = y := by simpa using hy
        exact Or.inl (Or.inl ((derives_one_iff w).mp hd))
      · obtain ⟨y, hy, hd⟩ := (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff
          (u := [Sum.inr Mark.atSign]) (v := [])).mp hd
        exact Or.inl (Or.inr ⟨y, by simpa using hy, (derives_one_iff y).mp hd⟩)
      · exact Or.inr (List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj)
          (derives_map_terminal_iff.mp hd))
    · simp [pcpDependenceGrammar] at h0
    · simp [pcpDependenceGrammar] at h0
  · rintro ((h | ⟨w', rfl, h⟩) | rfl)
    · exact ⟨⟨0, [.nonterminal 1]⟩, hstart _ (by simp [startRules]), rfl,
        (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff (u := []) (v := [])).mpr
          ⟨w, by simp, (derives_one_iff w).mpr h⟩⟩
    · exact ⟨⟨0, [.terminal (.inr .atSign), .nonterminal 1]⟩, hstart _ (by simp [startRules]),
        rfl, (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff
          (u := [Sum.inr Mark.atSign]) (v := [])).mpr ⟨w', by simp, (derives_one_iff w').mpr h⟩⟩
    · exact ⟨⟨0, (instanceWord P).map .terminal⟩, hstart _ (by simp [startRules]), rfl,
        .refl _⟩

private theorem isLeft_or_eq_of_mem_starLetters {x : α ⊕ Mark} (hx : x ∈ starLetters P) :
    x.isLeft ∨ x = .inr .dollar := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inr rfl
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact Or.inl rfl

private theorem mem_starLetters_of_mem_dollarWord {ws : List (List α)}
    (hws : ∀ u ∈ ws, ∀ a ∈ u, ∃ d ∈ P, a ∈ d.top ++ d.bottom) {x : α ⊕ Mark}
    (hx : x ∈ dollarWord ws) : x ∈ starLetters P := by
  rcases Cslib.ForMathlib.List.mem_intercalate_singleton hx with rfl | ⟨l, hl, hx⟩
  · exact List.mem_cons_self
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_flatMap.mpr (hws u hu a ha)))

/-- The language of `pcpDependenceGrammar P` is contained in `L_{U,V}` (`pcpLanguage P`). -/
theorem language_pcpDependenceGrammar_subset (P : List (Domino α)) :
    (pcpDependenceGrammar P).toGrammar.language ≤ (pcpLanguage P : Language (α ⊕ Mark)) := by
  intro w hw
  rcases mem_language_pcpDependenceGrammar_iff.mp hw with (h | ⟨w', rfl, h⟩) | rfl
  · exact Or.inl (Or.inl fun x hx => isLeft_or_eq_of_mem_starLetters (h x hx))
  · exact Or.inl (Or.inr ⟨w', rfl, fun x hx => isLeft_or_eq_of_mem_starLetters (h x hx)⟩)
  · exact Or.inr rfl

/-- The language of `pcpDependenceGrammar P` is `pcpDependence`-dependent iff the instance has a
solution, as `L_{U,V}` is in the proof of [JurgensenKonstantinidis1997, Theorem 9.1]. -/
theorem language_pcpDependenceGrammar_mem_pcpDependence_iff (P : List (Domino α)) :
    ((pcpDependenceGrammar P).toGrammar.language : Set (List (α ⊕ Mark))) ∈ pcpDependence ↔
      Solvable P := by
  refine ⟨fun ⟨G, hG, hGL⟩ => (pcpLanguage_mem_pcpDependence_iff P).mp
    ⟨G, hG, fun _ hw => language_pcpDependenceGrammar_subset P (hGL hw)⟩, ?_⟩
  rintro ⟨ds, hne, hP, heq⟩
  have hws : ∀ s : Domino α → List α, (∀ d, s d = d.top ∨ s d = d.bottom) →
      ∀ u ∈ ds.map s, ∀ a ∈ u, ∃ d ∈ P, a ∈ d.top ++ d.bottom := by
    intro s hs u hu a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
    exact ⟨d, hP d hd, by rcases hs d with h | h <;> rw [h] at ha <;> simp [ha]⟩
  refine ⟨_, ⟨P, ds, hne, hP, heq, rfl⟩, ?_⟩
  rintro w (rfl | rfl | rfl) <;> refine mem_language_pcpDependenceGrammar_iff.mpr ?_
  · exact Or.inl (Or.inl fun x hx =>
      mem_starLetters_of_mem_dollarWord (hws _ fun _ => Or.inl rfl) hx)
  · exact Or.inl (Or.inr ⟨_, rfl, fun x hx =>
      mem_starLetters_of_mem_dollarWord (hws _ fun _ => Or.inr rfl) hx⟩)
  · exact Or.inr rfl

end Language

/-- The grammar `pcpDependenceGrammar P` is computed primitive recursively from `P`. -/
theorem primrec_pcpDependenceGrammar [Primcodable α] :
    Primrec (pcpDependenceGrammar (α := α)) := by
  have hrule : Primrec fun x : α ⊕ Mark =>
      (⟨1, [.terminal x, .nonterminal 1]⟩ : ContextFreeRule (α ⊕ Mark) ℕ) :=
    ContextFreeRule.primrec₂_mk.comp (Primrec.const 1)
      (Primrec.list_cons.comp Symbol.primrec_terminal (Primrec.const _))
  have hletters : Primrec (starLetters (α := α)) :=
    Primrec.list_cons.comp (Primrec.const _) (Primrec.list_map
      (Primrec.list_flatMap Primrec.id (Primrec.list_append.comp
        (Domino.primrec_top.comp Primrec.snd) (Domino.primrec_bottom.comp Primrec.snd)).to₂)
      (Primrec.sumInl.comp Primrec.snd).to₂)
  exact ListGrammar.primrec₂_mk.comp (Primrec.const 0) (Primrec.list_append.comp
    (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_cons.comp (ContextFreeRule.primrec₂_mk.comp (Primrec.const 0)
        (Primrec.list_map primrec_instanceWord (Symbol.primrec_terminal.comp Primrec.snd).to₂))
        (Primrec.const []))))
    (Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_map hletters (hrule.comp Primrec.snd).to₂)))

/-- **[JurgensenKonstantinidis1997, Theorem 9.1(b)]** It is undecidable whether a given regular
language is `pcpDependence`-independent: over the alphabet `α ⊕ Mark` (an alphabet `α` with two
distinct letters and the marker letters `¢`, `$`, `@`), no computable predicate on grammars
agrees with `pcpDependence`-independence of the generated language for every right-linear
grammar. -/
theorem not_exists_computablePred_notMem_pcpDependence_language [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬∃ p : ListGrammar (α ⊕ Mark) → Prop, ComputablePred p ∧
      ∀ G : ListGrammar (α ⊕ Mark), ContextFreeGrammar.IsRightLinear G.toGrammar →
        (p G ↔ (G.toGrammar.language : Set (List (α ⊕ Mark))) ∉ pcpDependence) := by
  rintro ⟨p, hp, hpD⟩
  refine not_computablePred_solvable hab
    ((ComputablePred.comp hp primrec_pcpDependenceGrammar.to_comp).not.of_eq fun P => ?_)
  rw [hpD _ (isRightLinear_pcpDependenceGrammar P), not_not,
    language_pcpDependenceGrammar_mem_pcpDependence_iff]

/-- **[JurgensenKonstantinidis1997, Theorem 9.1]** There is a `4`-dependence system `D` on the
words over `α ⊕ Mark` (an alphabet `α` with two distinct letters and three marker letters) such
that (a) membership in `D` of every finite set of words, given as a list, is decidable, and
(b) no computable predicate on grammars decides `D`-independence of the generated language for
every right-linear grammar. -/
theorem exists_isNDependenceSystem_not_exists_computablePred_rightLinear [Primcodable α]
    {a b : α} (hab : a ≠ b) :
    ∃ D : Set (Set (List (α ⊕ Mark))), IsNDependenceSystem 4 D ∧
      ComputablePred (fun l : List (List (α ⊕ Mark)) => {w | w ∈ l} ∈ D) ∧
      ¬∃ p : ListGrammar (α ⊕ Mark) → Prop, ComputablePred p ∧
        ∀ G : ListGrammar (α ⊕ Mark), ContextFreeGrammar.IsRightLinear G.toGrammar →
          (p G ↔ (G.toGrammar.language : Set (List (α ⊕ Mark))) ∉ D) :=
  ⟨pcpDependence, isLeast_pcpDependence.1.1, computablePred_mem_pcpDependence,
    not_exists_computablePred_notMem_pcpDependence_language hab⟩

/-! ### Witnesses -/

/-- A solvable instance makes the generated language dependent. -/
private example : ((pcpDependenceGrammar [⟨[true], [true]⟩]).toGrammar.language :
    Set (List (Bool ⊕ Mark))) ∈ pcpDependence :=
  (language_pcpDependenceGrammar_mem_pcpDependence_iff _).mpr
    ⟨[⟨[true], [true]⟩], by simp, by simp, rfl⟩

/-- An unsolvable instance leaves the generated language independent. -/
private example : ((pcpDependenceGrammar [⟨[true], []⟩]).toGrammar.language :
    Set (List (Bool ⊕ Mark))) ∉ pcpDependence := fun h =>
  not_solvable_of_length_lt (by simp) ((language_pcpDependenceGrammar_mem_pcpDependence_iff _).mp h)

end Cslib.Language.PCPDependence
