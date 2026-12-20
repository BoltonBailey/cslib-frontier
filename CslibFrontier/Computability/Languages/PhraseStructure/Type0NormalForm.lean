/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.PhraseStructure.Basic
public import Cslib.Computability.Languages.LanguageHom
import CslibFrontier.Computability.Languages.ContextSensitive.NormalForm
import CslibFrontier.Computability.Languages.PhraseStructure.NormalForm

/-!
# Normal form and homomorphic representation of type-0 languages

Formalizes two fundamental connections between phrase-structure (type-0) and context-sensitive
(type-1) grammars [MateescuSalomaa1997]:

* **Homomorphic representation**
  (`Cslib.ForMathlib.Language.IsType0.exists_contextSensitive_image_reduceOption`):
  every type-0 language `L` over `T` is the image of a context-sensitive language `L'` over
  `Option T` under the weak identity `Language.Hom.reduceOption` (erasing the single padding symbol
  `none`).
* **Single-eraser normal form**
  (`Cslib.Language.PhraseStructureGrammar.exists_contextSensitive_plus_single_erase`): every
  phrase-structure grammar is equivalent to a grammar whose rules are all context-sensitive except
  for a single erasing rule `E → []`.

The homomorphic representation is proved by padding shrinking rules with a mobile nonterminal `E`
that bubbles rightward to the end of sentential forms and converts to `none`, then applying
`Cslib.Language.isNoncontracting_iff_isContextSensitive`. The single-eraser normal form then wraps
the resulting pure context-sensitive grammar with a single left-to-right context-sensitive cursor
sweep that emits `E` only to its left (among finished terminals), ensuring that `E → []` can never
bring active nonterminals into spurious adjacency.

## Main results

* `Cslib.ForMathlib.Language.IsType0.exists_contextSensitive_image_reduceOption`: every type-0
  language is the `Language.Hom.reduceOption` image of a context-sensitive language over `Option T`.
* `Cslib.Language.PhraseStructureGrammar.exists_contextSensitive_plus_single_erase`: every
  phrase-structure grammar has an equivalent grammar of context-sensitive rules plus a single
  erasing rule `E → []`.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*, Handbook of Formal
  Languages, Vol. 1, Chapter 4, pp. 175–251][MateescuSalomaa1997]
-/

public section

namespace Cslib.Language.PhraseStructureGrammar

open Cslib.PostCorrespondence Relation

variable {T : Type*}

/-! ### Every type-0 language is a weak-identity image of a context-sensitive language -/

private def liftPadSym {NT : Type*} : Symbol T NT → Symbol (Option T) (Option NT)
  | .terminal a => .terminal (some a)
  | .nonterminal n => .nonterminal (some n)

private def projectPadSym {NT : Type*} : Symbol (Option T) (Option NT) → List (Symbol T NT)
  | .terminal (some a) => [.terminal a]
  | .terminal none => []
  | .nonterminal (some n) => [.nonterminal n]
  | .nonterminal none => []

open Classical in
/-- Length-nondecreasing padded grammar over `Option T` simulating `G` by padding shrinking rules
with a rightward-bubbling nonterminal `none` that turns into the terminal `none`. -/
private noncomputable abbrev paddedGrammar (G : PhraseStructureGrammar T) :
    PhraseStructureGrammar (Option T) where
  NT := Option G.NT
  initial := some G.initial
  rules :=
    (G.rules.image fun d =>
      ⟨d.top.map liftPadSym,
        d.bottom.map liftPadSym ++
          List.replicate (d.top.length - d.bottom.length) (Symbol.nonterminal none)⟩) ∪
    (G.usedNonterminals.image fun n =>
      ⟨[Symbol.nonterminal none, Symbol.nonterminal (some n)],
        [Symbol.nonterminal (some n), Symbol.nonterminal none]⟩) ∪
    (G.usedTerminals.image fun a =>
      ⟨[Symbol.nonterminal none, Symbol.terminal (some a)],
        [Symbol.terminal (some a), Symbol.nonterminal none]⟩) ∪
    {⟨[Symbol.nonterminal none], [Symbol.terminal none]⟩}
  hasNonterminal := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hd
    rcases hd with ((⟨e, he, rfl⟩ | ⟨n, -, rfl⟩) | ⟨a, -, rfl⟩) | rfl
    · obtain ⟨n, hn⟩ := G.hasNonterminal e he
      exact ⟨some n, List.mem_map_of_mem hn⟩
    · exact ⟨none, List.mem_cons_self⟩
    · exact ⟨none, List.mem_cons_self⟩
    · exact ⟨none, List.mem_cons_self⟩

private theorem paddedGrammar_length_le (G : PhraseStructureGrammar T) :
    ∀ d ∈ (paddedGrammar G).rules, d.top.length ≤ d.bottom.length := by
  classical
  intro d hd
  simp only [paddedGrammar, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hd
  rcases hd with ((⟨e, -, rfl⟩ | ⟨n, -, rfl⟩) | ⟨a, -, rfl⟩) | rfl
  · simp only [List.length_map, List.length_append, List.length_replicate]
    omega
  · simp
  · simp
  · simp

private theorem paddedGrammar_bubble_one (G : PhraseStructureGrammar T) {s : List (Symbol T G.NT)}
    (hsT : ∀ a, Symbol.terminal a ∈ s → a ∈ open Classical in G.usedTerminals)
    (hsN : ∀ n, Symbol.nonterminal n ∈ s → n ∈ open Classical in G.usedNonterminals) :
    (paddedGrammar G).Derives
      (Symbol.nonterminal none :: s.map liftPadSym)
      (s.map liftPadSym ++ [Symbol.nonterminal none]) := by
  classical
  induction s with
  | nil => exact .refl
  | cons x s ih =>
    have hstep : (paddedGrammar G).Produces
        ([Symbol.nonterminal none, liftPadSym x] ++ s.map liftPadSym)
        ([liftPadSym x, Symbol.nonterminal none] ++ s.map liftPadSym) := by
      refine ⟨[], ⟨[Symbol.nonterminal none, liftPadSym x],
          [liftPadSym x, Symbol.nonterminal none]⟩, s.map liftPadSym, ?_, rfl, rfl⟩
      cases x with
      | nonterminal n =>
        simp only [paddedGrammar, liftPadSym, Finset.mem_union, Finset.mem_image]
        exact .inl (.inl (.inr ⟨n, hsN n List.mem_cons_self, rfl⟩))
      | terminal a =>
        simp only [paddedGrammar, liftPadSym, Finset.mem_union, Finset.mem_image]
        exact .inl (.inr ⟨a, hsT a List.mem_cons_self, rfl⟩)
    refine ReflTransGen.head hstep ?_
    simpa only [Derives, List.cons_append, List.nil_append, List.map_cons] using
      (paddedGrammar G).derives_append_left
        (ih (fun a ha => hsT a (List.mem_cons_of_mem _ ha))
          (fun n hn => hsN n (List.mem_cons_of_mem _ hn))) [liftPadSym x]

private theorem paddedGrammar_bubble_rep (G : PhraseStructureGrammar T) {s : List (Symbol T G.NT)}
    (hsT : ∀ a, Symbol.terminal a ∈ s → a ∈ open Classical in G.usedTerminals)
    (hsN : ∀ n, Symbol.nonterminal n ∈ s → n ∈ open Classical in G.usedNonterminals) (k : ℕ) :
    (paddedGrammar G).Derives
      (List.replicate k (Symbol.nonterminal none) ++ s.map liftPadSym)
      (s.map liftPadSym ++ List.replicate k (Symbol.nonterminal none)) := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.append_nil]
    exact .refl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    refine ((paddedGrammar G).derives_append_left ih [Symbol.nonterminal none]).trans ?_
    simpa only [Derives, List.replicate_succ, List.append_assoc, List.cons_append,
      List.nil_append] using
      (paddedGrammar G).derives_append_right (paddedGrammar_bubble_one G hsT hsN)
        (List.replicate k (Symbol.nonterminal none))

private theorem paddedGrammar_erases_to_none (G : PhraseStructureGrammar T) (k : ℕ) :
    (paddedGrammar G).Derives
      (List.replicate k (Symbol.nonterminal none))
      (List.replicate k (Symbol.terminal none)) := by
  classical
  induction k with
  | zero => exact .refl
  | succ k ih =>
    have h1 : (paddedGrammar G).Produces
        (Symbol.nonterminal none :: List.replicate k (Symbol.nonterminal none))
        (Symbol.terminal none :: List.replicate k (Symbol.nonterminal none)) :=
      ⟨[], ⟨[Symbol.nonterminal none], [Symbol.terminal none]⟩,
        List.replicate k (Symbol.nonterminal none), by simp [paddedGrammar], rfl, rfl⟩
    exact ReflTransGen.head h1 ((paddedGrammar G).derives_append_left ih [Symbol.terminal none])

private theorem paddedGrammar_image_reduceOption (G : PhraseStructureGrammar T) :
    (paddedGrammar G).language.image Language.Hom.reduceOption = G.language := by
  classical
  ext w
  constructor
  · rintro ⟨w', hw', rfl⟩
    have hproj : ∀ u, (paddedGrammar G).Derives [Symbol.nonterminal (some G.initial)] u →
        G.Derives [Symbol.nonterminal G.initial] (u.flatMap projectPadSym) := by
      intro u hu
      induction hu with
      | refl => exact .refl
      | tail _ hstep ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        simp only [paddedGrammar, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hd
        have hlift (l : List (Symbol T G.NT)) : (l.map liftPadSym).flatMap projectPadSym = l := by
          induction l with
          | nil => rfl
          | cons x l ihl => cases x <;> simp [liftPadSym, projectPadSym, ihl]
        have hrep (k : ℕ) :
            (List.replicate k (Symbol.nonterminal none : Symbol (Option T) (Option G.NT))).flatMap
              projectPadSym = [] :=
          List.flatMap_eq_nil_iff.mpr fun _ hx => by
            simp [List.eq_of_mem_replicate hx, projectPadSym]
        rcases hd with ((⟨e, he, rfl⟩ | ⟨n, -, rfl⟩) | ⟨a, -, rfl⟩) | rfl
        · exact ih.tail ⟨p.flatMap projectPadSym, e, s.flatMap projectPadSym, he,
            by simp [List.flatMap_append, hlift], by simp [List.flatMap_append, hlift, hrep]⟩
        · simpa [List.flatMap_append, projectPadSym] using ih
        · simpa [List.flatMap_append, projectPadSym] using ih
        · simpa [List.flatMap_append, projectPadSym] using ih
    have hred : ((w'.map Symbol.terminal : List (Symbol (Option T) (Option G.NT))).flatMap
        projectPadSym) = w'.reduceOption.map Symbol.terminal := by
      clear hw'
      induction w' with
      | nil => rfl
      | cons o w' ih => cases o <;> simp [projectPadSym, ih]
    change G.Derives [Symbol.nonterminal G.initial] (w'.reduceOption.map Symbol.terminal)
    simpa [hred] using hproj _ hw'
  · intro hw
    have hsim : ∀ u, G.Derives [Symbol.nonterminal G.initial] u →
        ∃ m : ℕ, (paddedGrammar G).Derives [Symbol.nonterminal (some G.initial)]
          (u.map liftPadSym ++ List.replicate m (Symbol.nonterminal none)) := by
      intro u hu
      induction hu with
      | refl => exact ⟨0, by simpa [liftPadSym] using ReflTransGen.refl⟩
      | @tail u v hprev hstep ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        have hsT : ∀ a, Symbol.terminal a ∈ s → a ∈ open Classical in G.usedTerminals := fun a ha =>
          open Classical in G.derives_usedTerminals hprev a (by simp [ha])
        have hsN : ∀ n, Symbol.nonterminal n ∈ s → n ∈ open Classical in G.usedNonterminals :=
          fun n hn => open Classical in G.derives_usedNonterminals hprev n (by simp [hn])
        let pad := d.top.length - d.bottom.length
        have h1 : (paddedGrammar G).Produces
            (p.map liftPadSym ++ d.top.map liftPadSym ++
              (s.map liftPadSym ++ List.replicate m (Symbol.nonterminal none)))
            (p.map liftPadSym ++
              (d.bottom.map liftPadSym ++ List.replicate pad (Symbol.nonterminal none)) ++
              (s.map liftPadSym ++ List.replicate m (Symbol.nonterminal none))) :=
          ⟨p.map liftPadSym, _, s.map liftPadSym ++ List.replicate m (Symbol.nonterminal none),
            by
              simp only [paddedGrammar, Finset.mem_union, Finset.mem_image]
              exact .inl (.inl (.inl ⟨d, hd, rfl⟩)),
            rfl, rfl⟩
        have h2 := (paddedGrammar G).derives_append_right
          ((paddedGrammar G).derives_append_left (paddedGrammar_bubble_rep G hsT hsN pad)
            ((p ++ d.bottom).map liftPadSym))
          (List.replicate m (Symbol.nonterminal none))
        have h1' : (paddedGrammar G).Derives
            ((p ++ d.top ++ s).map liftPadSym ++ List.replicate m (Symbol.nonterminal none))
            (((p ++ d.bottom).map liftPadSym ++ List.replicate pad (Symbol.nonterminal none)) ++
              s.map liftPadSym ++ List.replicate m (Symbol.nonterminal none)) := by
          simpa only [Derives, List.map_append, List.append_assoc] using ReflTransGen.single h1
        refine ⟨pad + m, hm.trans (h1'.trans (by
            simpa only [Derives, List.map_append, List.replicate_add, List.append_assoc] using h2))⟩
    obtain ⟨m, hm⟩ := hsim (w.map Symbol.terminal) hw
    refine ⟨w.map some ++ List.replicate m none, ?_, ?_⟩
    · have hfin := hm.trans ((paddedGrammar G).derives_append_left
        (paddedGrammar_erases_to_none G m) ((w.map Symbol.terminal).map liftPadSym))
      have hterm : (w.map (Symbol.terminal (N := G.NT))).map liftPadSym ++
          List.replicate m (Symbol.terminal (N := Option G.NT) none) =
          (w.map some ++ List.replicate m none).map (Symbol.terminal (N := Option G.NT)) := by
        simp [List.map_append, List.map_map, Function.comp_def, liftPadSym, List.map_replicate]
      change (paddedGrammar G).Derives [Symbol.nonterminal (some G.initial)] _
      rw [← hterm]
      exact hfin
    · change (w.map some ++ List.replicate m none).reduceOption = w
      have hms : (w.map some).reduceOption = w := by
        simp [List.reduceOption, List.filterMap_map]
      rw [List.reduceOption_append, hms, List.reduceOption_replicate_none, List.append_nil]

end Cslib.Language.PhraseStructureGrammar

namespace Cslib.ForMathlib.Language

open Cslib.Language

variable {T : Type*}

/-- **Homomorphic representation of type-0 languages** [MateescuSalomaa1997]: every type-0 language
`L` over `T` is the image of a context-sensitive language `L'` over `Option T` under the weak
identity `Language.Hom.reduceOption`. -/
theorem IsType0.exists_contextSensitive_image_reduceOption {L : Language T} (h : IsType0 L) :
    ∃ L' : Language (Option T), Cslib.Language.IsContextSensitive L' ∧
      L'.image _root_.Language.Hom.reduceOption = L := by
  obtain ⟨G, rfl⟩ := h
  refine ⟨G.paddedGrammar.language, ?_, G.paddedGrammar_image_reduceOption⟩
  rw [← Cslib.Language.isNoncontracting_iff_isContextSensitive]
  exact ⟨G.paddedGrammar,
    ⟨fun d hd => .inl (G.paddedGrammar_length_le d hd), fun ⟨d, hd, htop, hbot⟩ => by
      have := G.paddedGrammar_length_le d hd
      simp [htop, hbot] at this⟩, rfl⟩

end Cslib.ForMathlib.Language

/-! ### Context-sensitive rules plus a single erasing rule `E → []` -/

namespace Cslib.Language.PhraseStructureGrammar

open Cslib.PostCorrespondence Relation

variable {T : Type*}

open Classical in
private abbrev UsedIdx (H : PhraseStructureGrammar (Option T)) : Type :=
  Fin H.usedTerminals.card

open Classical in
private noncomputable def idxVal {H : PhraseStructureGrammar (Option T)} (i : UsedIdx H) :
    Option T :=
  (H.usedTerminals.equivFin.symm i).val

/-- Nonterminals of the single-eraser normal-form grammar constructed from a pure
context-sensitive grammar `H` over `Option T`. -/
private inductive SweepNT (H : PhraseStructureGrammar (Option T)) : Type
  | start
  | inner (n : H.NT)
  | term (i : UsedIdx H)
  | leftMark
  | rightMark
  | cursor
  | erase
  | swap1 (x : Option (UsedIdx H))
  | swap2 (x : Option (UsedIdx H))

private noncomputable def swapRhs {H : PhraseStructureGrammar (Option T)} :
    Option (UsedIdx H) → Symbol T (SweepNT H)
  | some i => .nonterminal (.term i)
  | none => .nonterminal .rightMark

private noncomputable def swapOut {H : PhraseStructureGrammar (Option T)} :
    Option (UsedIdx H) → Symbol T (SweepNT H)
  | some i => match idxVal i with | some a => .terminal a | none => .nonterminal .erase
  | none => .nonterminal .erase

private def swapFinal {H : PhraseStructureGrammar (Option T)} :
    Option (UsedIdx H) → Symbol T (SweepNT H)
  | some _ => .nonterminal .cursor
  | none => .nonterminal .erase

open Classical in
private noncomputable def liftInnerSym (H : PhraseStructureGrammar (Option T)) :
    Symbol (Option T) H.NT → Symbol T (SweepNT H)
  | .nonterminal n => .nonterminal (.inner n)
  | .terminal o =>
    if h : o ∈ H.usedTerminals then .nonterminal (.term (H.usedTerminals.equivFin ⟨o, h⟩))
    else .nonterminal .erase

open Classical in
private noncomputable def sweepFourRules (H : PhraseStructureGrammar (Option T))
    (x : Option (UsedIdx H)) : Finset (Domino (Symbol T (SweepNT H))) :=
  { ⟨[.nonterminal .cursor, swapRhs x], [.nonterminal (.swap1 x), swapRhs x]⟩,
    ⟨[.nonterminal (.swap1 x), swapRhs x], [.nonterminal (.swap1 x), .nonterminal (.swap2 x)]⟩,
    ⟨[.nonterminal (.swap1 x), .nonterminal (.swap2 x)], [swapOut x, .nonterminal (.swap2 x)]⟩,
    ⟨[swapOut x, .nonterminal (.swap2 x)], [swapOut x, swapFinal x]⟩ }

private theorem sweepFourRules_isCS (H : PhraseStructureGrammar (Option T))
    (x : Option (UsedIdx H)) :
    ∀ d ∈ sweepFourRules H x, IsContextSensitiveRule d := by
  classical
  intro d hd
  simp only [sweepFourRules, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨[], .cursor, [swapRhs x], [.nonterminal (.swap1 x)], by simp, rfl, rfl⟩
  · cases x with
    | some i => exact ⟨[.nonterminal (.swap1 (some i))], .term i, [],
        [.nonterminal (.swap2 (some i))], by simp, rfl, rfl⟩
    | none => exact ⟨[.nonterminal (.swap1 none)], .rightMark, [],
        [.nonterminal (.swap2 none)], by simp, rfl, rfl⟩
  · exact ⟨[], .swap1 x, [.nonterminal (.swap2 x)], [swapOut x], by simp, rfl, rfl⟩
  · exact ⟨[swapOut x], .swap2 x, [], [swapFinal x], by simp, rfl, rfl⟩

open Classical in
/-- Single-eraser grammar constructed from a pure context-sensitive grammar `H` over `Option T`. -/
private noncomputable abbrev sweepGrammar (H : PhraseStructureGrammar (Option T)) :
    PhraseStructureGrammar T where
  NT := SweepNT H
  initial := .start
  rules :=
    { ⟨[.nonterminal .start],
        [.nonterminal .leftMark, .nonterminal (.inner H.initial), .nonterminal .rightMark]⟩,
      ⟨[.nonterminal .leftMark], [.nonterminal .erase, .nonterminal .cursor]⟩,
      ⟨[.nonterminal .erase], []⟩ } ∪
    H.rules.image (Domino.map (liftInnerSym H)) ∪
    (Finset.univ : Finset (Option (UsedIdx H))).biUnion (sweepFourRules H)
  hasNonterminal := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and, sweepFourRules] at hd
    rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨x, rfl | rfl | rfl | rfl⟩
    · exact ⟨.start, List.mem_cons_self⟩
    · exact ⟨.leftMark, List.mem_cons_self⟩
    · exact ⟨.erase, List.mem_cons_self⟩
    · obtain ⟨n, hn⟩ := H.hasNonterminal e he
      exact ⟨.inner n, List.mem_map_of_mem hn⟩
    · exact ⟨.cursor, List.mem_cons_self⟩
    · exact ⟨.swap1 x, List.mem_cons_self⟩
    · exact ⟨.swap1 x, List.mem_cons_self⟩
    · exact ⟨.swap2 x, by simp⟩

private theorem sweepGrammar_rules_cs (H : PhraseStructureGrammar (Option T))
    (hcs : ∀ d ∈ H.rules, IsContextSensitiveRule d) :
    ∀ d ∈ (sweepGrammar H).rules,
      IsContextSensitiveRule d ∨ d = ⟨[Symbol.nonterminal (SweepNT.erase : SweepNT H)], []⟩ := by
  classical
  intro d hd
  simp only [sweepGrammar, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hd
  rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨x, hx⟩
  · exact .inl ⟨[], .start, [], [.nonterminal .leftMark, .nonterminal (.inner H.initial),
      .nonterminal .rightMark], by simp, rfl, rfl⟩
  · exact .inl ⟨[], .leftMark, [], [.nonterminal .erase, .nonterminal .cursor], by simp, rfl, rfl⟩
  · exact .inr rfl
  · obtain ⟨u, X, v, w, hw, htop, hbot⟩ := hcs e he
    exact .inl ⟨u.map (liftInnerSym H), .inner X, v.map (liftInnerSym H), w.map (liftInnerSym H),
      by simp [hw], by simp [Domino.map, htop, liftInnerSym], by simp [Domino.map, hbot]⟩
  · exact .inl (sweepFourRules_isCS H x d hx)

private def erasePrefix {H : PhraseStructureGrammar (Option T)} :
    List (Symbol T (SweepNT H)) → List T
  | [] => []
  | .terminal a :: rest => a :: erasePrefix rest
  | .nonterminal _ :: rest => erasePrefix rest

private theorem erasePrefix_append {H : PhraseStructureGrammar (Option T)}
    (u v : List (Symbol T (SweepNT H))) :
    erasePrefix (u ++ v) = erasePrefix u ++ erasePrefix v := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x <;> simp [erasePrefix, ih]

private theorem erasePrefix_map_terminal {H : PhraseStructureGrammar (Option T)} (w : List T) :
    erasePrefix (H := H) (w.map Symbol.terminal) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [erasePrefix, ih]

private def IsFinishedWord {H : PhraseStructureGrammar (Option T)}
    (u : List (Symbol T (SweepNT H))) : Prop :=
  ∀ s ∈ u, (∃ a, s = .terminal a) ∨ s = .nonterminal .erase

private def IsInnerWord {H : PhraseStructureGrammar (Option T)}
    (β : List (Symbol T (SweepNT H))) : Prop :=
  ∀ s ∈ β, (∃ n, s = .nonterminal (.inner n)) ∨ (∃ i, s = .nonterminal (.term i))

private noncomputable def decodeInner {H : PhraseStructureGrammar (Option T)} :
    List (Symbol T (SweepNT H)) → List (Symbol (Option T) H.NT)
  | [] => []
  | .nonterminal (.inner n) :: rest => .nonterminal n :: decodeInner rest
  | .nonterminal (.term i) :: rest => .terminal (idxVal i) :: decodeInner rest
  | _ :: rest => decodeInner rest

private theorem decodeInner_append {H : PhraseStructureGrammar (Option T)}
    (u v : List (Symbol T (SweepNT H))) :
    decodeInner (u ++ v) = decodeInner u ++ decodeInner v := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    cases x with
    | terminal _ => exact ih
    | nonterminal s => cases s <;> simp [decodeInner, ih]

private theorem decodeInner_map_lift {H : PhraseStructureGrammar (Option T)}
    {l : List (Symbol (Option T) H.NT)}
    (hl : ∀ o, .terminal o ∈ l → o ∈ open Classical in H.usedTerminals) :
    decodeInner (l.map (liftInnerSym H)) = l := by
  classical
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | nonterminal n =>
      simp [liftInnerSym, decodeInner, ih fun o ho => hl o (List.mem_cons_of_mem _ ho)]
    | terminal o =>
      have ho := hl o List.mem_cons_self
      simp [liftInnerSym, ho, decodeInner, idxVal,
        ih fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')]

private def IsCursorSym {H : PhraseStructureGrammar (Option T)} :
    Symbol T (SweepNT H) → Prop
  | .nonterminal .leftMark => True
  | .nonterminal .cursor => True
  | .nonterminal (.swap1 _) => True
  | .nonterminal (.swap2 _) => True
  | _ => False

private theorem not_isCursorSym_of_finished {H : PhraseStructureGrammar (Option T)}
    {u : List (Symbol T (SweepNT H))} (hu : IsFinishedWord u) :
    ∀ s ∈ u, ¬IsCursorSym s := fun s hs => by
  rcases hu s hs with ⟨_, rfl⟩ | rfl <;> exact id

private theorem not_isCursorSym_of_inner {H : PhraseStructureGrammar (Option T)}
    {β : List (Symbol T (SweepNT H))} (hβ : IsInnerWord β) :
    ∀ s ∈ β, ¬IsCursorSym s := fun s hs => by
  rcases hβ s hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact id

private theorem sweep_rule_inner_bot (H : PhraseStructureGrammar (Option T))
    {e : Domino (Symbol (Option T) H.NT)} (he : e ∈ H.rules) :
    IsInnerWord (e.bottom.map (liftInnerSym H)) := by
  classical
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  cases y with
  | nonterminal n => exact .inl ⟨n, rfl⟩
  | terminal o =>
    have ho := H.mem_usedTerminals_of_rule_bottom he hy
    exact .inr ⟨H.usedTerminals.equivFin ⟨o, ho⟩, by simp [liftInnerSym, ho]⟩

private theorem sweep_inner_rule_in_beta (H : PhraseStructureGrammar (Option T))
    (hnoTermLHS : ∀ e ∈ H.rules, ∀ o, Symbol.terminal o ∉ e.top)
    {pre β p s : List (Symbol T (SweepNT H))}
    {e : Domino (Symbol (Option T) H.NT)} (he : e ∈ H.rules)
    (hnotpre : ∀ x ∈ pre, ∀ n, x ≠ .nonterminal (.inner n))
    (hEq : pre ++ β ++ [.nonterminal .rightMark] = p ++ e.top.map (liftInnerSym H) ++ s) :
    ∃ p' s', p = pre ++ p' ∧ s = s' ++ [.nonterminal .rightMark] ∧
      β = p' ++ e.top.map (liftInnerSym H) ++ s' := by
  have htop_inner : ∀ x ∈ e.top.map (liftInnerSym H), ∃ n, x = .nonterminal (.inner n) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases y with
    | nonterminal n => exact ⟨n, rfl⟩
    | terminal o => exact absurd hy (hnoTermLHS e he o)
  obtain ⟨n₀, hn₀⟩ := H.hasNonterminal e he
  have htop_pos : 0 < (e.top.map (liftInnerSym H)).length :=
    List.length_pos_iff.mpr (by simp [List.ne_nil_of_mem hn₀])
  have hp_ge : pre.length ≤ p.length := by
    by_contra hlt
    have hlt' : p.length < pre.length := by omega
    obtain ⟨n, hn⟩ := htop_inner _ (List.getElem_mem htop_pos)
    have hget := congrArg (fun l => l[p.length]?) hEq
    rw [List.append_assoc, List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt',
      List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_append_left htop_pos, List.getElem?_eq_getElem htop_pos, hn,
      Option.some.injEq] at hget
    exact hnotpre _ (List.getElem_mem hlt') n hget
  have hps_le : p.length + e.top.length ≤ pre.length + β.length := by
    by_contra hgt
    have hlen_eq := congrArg List.length hEq
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at hlen_eq
    have htop_pos' : 0 < e.top.length := by simpa using htop_pos
    have hlast_idx : pre.length + β.length - p.length < (e.top.map (liftInnerSym H)).length := by
      simp only [List.length_map]
      omega
    have hget := congrArg (fun l => l[pre.length + β.length]?) hEq
    rw [List.getElem?_append_right (by simp), show pre.length + β.length - (pre ++ β).length = 0
      by simp, List.getElem?_cons_zero, List.append_assoc,
      List.getElem?_append_right (by omega), List.getElem?_append_left hlast_idx,
      List.getElem?_eq_getElem hlast_idx, Option.some.injEq] at hget
    obtain ⟨_, h⟩ := htop_inner _ (List.getElem_mem hlast_idx)
    rw [← hget] at h
    cases h
  let p' := p.drop pre.length
  let s' := s.take (pre.length + β.length - (p.length + e.top.length))
  have hsub : β.length - (p' ++ e.top.map (liftInnerSym H)).length =
      pre.length + β.length - (p.length + e.top.length) := by
    simp only [p', List.length_append, List.length_drop, List.length_map]
    omega
  have hp_eq : p = pre ++ p' := by
    have h1 := congrArg (List.take pre.length) hEq
    rw [List.append_assoc, List.take_left, List.append_assoc,
      List.take_append_of_le_length hp_ge] at h1
    simpa [p'] using (List.take_append_drop pre.length p).symm.trans (by rw [← h1])
  have hrest : β ++ [.nonterminal .rightMark] = p' ++ e.top.map (liftInnerSym H) ++ s := by
    have h1 := congrArg (List.drop pre.length) hEq
    rw [List.append_assoc, List.drop_left, List.append_assoc,
      List.drop_append_of_le_length hp_ge, ← List.append_assoc] at h1
    exact h1
  refine ⟨p', s', hp_eq, ?_, ?_⟩
  · have h1 := congrArg (List.drop β.length) hrest
    rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (by simp [p']; omega),
      List.nil_append, hsub] at h1
    exact (List.take_append_drop _ s).symm.trans (by rw [← h1])
  · have h1 := congrArg (List.take β.length) hrest
    rw [List.take_left, List.take_append, List.take_of_length_le (by simp [p']; omega), hsub] at h1
    simpa [s', List.append_assoc] using h1

private theorem sweep_erase_in_finished {H : PhraseStructureGrammar (Option T)}
    {u_left rest p s : List (Symbol T (SweepNT H))}
    (hu_fin : IsFinishedWord u_left) (hnot : Symbol.nonterminal .erase ∉ rest)
    (hEq : u_left ++ rest = p ++ [.nonterminal .erase] ++ s) :
    ∃ u_left', IsFinishedWord u_left' ∧ erasePrefix u_left' = erasePrefix u_left ∧
      p ++ [] ++ s = u_left' ++ rest := by
  have hlt : p.length < u_left.length := by
    by_contra hge
    have h1 := congrArg (List.drop u_left.length) hEq
    rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length (by omega)] at h1
    exact hnot (by rw [h1]; simp)
  let s' := u_left.drop (p.length + 1)
  have hu_eq : u_left = p ++ [.nonterminal .erase] ++ s' := by
    have h2 := congrArg (List.take (p.length + 1)) hEq
    rw [List.take_append_of_le_length (by omega), List.take_left' (by simp)] at h2
    simp [s', ← h2]
  have hs_eq : s = s' ++ rest := by
    have h1 := congrArg (List.drop (p.length + 1)) hEq
    rw [List.drop_append_of_le_length (by omega), List.drop_left' (by simp)] at h1
    exact h1.symm
  refine ⟨p ++ s', fun x hx => hu_fin x (by rw [hu_eq]; simp only [List.mem_append] at hx ⊢; tauto),
    ?_, by simp [hs_eq, List.append_assoc]⟩
  rw [hu_eq, erasePrefix_append, erasePrefix_append, erasePrefix_append]
  simp [erasePrefix]

private theorem sweep_step_decodeInner (H : PhraseStructureGrammar (Option T))
    (hnoTermLHS : ∀ e ∈ H.rules, ∀ o, Symbol.terminal o ∉ e.top)
    {e : Domino (Symbol (Option T) H.NT)} (he : e ∈ H.rules)
    {β p' s' : List (Symbol T (SweepNT H))} {w_pre : List (Symbol (Option T) H.NT)}
    (hβ : IsInnerWord β) (hβeq : β = p' ++ e.top.map (liftInnerSym H) ++ s')
    (hder : H.Derives [.nonterminal H.initial] (w_pre ++ decodeInner β)) :
    IsInnerWord (p' ++ e.bottom.map (liftInnerSym H) ++ s') ∧
      H.Derives [.nonterminal H.initial]
        (w_pre ++ decodeInner (p' ++ e.bottom.map (liftInnerSym H) ++ s')) := by
  classical
  have hused_top : ∀ o, .terminal o ∈ e.top → o ∈ H.usedTerminals := fun o ho =>
    absurd ho (hnoTermLHS e he o)
  have hused_bot : ∀ o, .terminal o ∈ e.bottom → o ∈ H.usedTerminals := fun o ho =>
    H.mem_usedTerminals_of_rule_bottom he ho
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hβ x (by rw [hβeq]; simp [hx])
    · exact sweep_rule_inner_bot H he x hx
    · exact hβ x (by rw [hβeq]; simp [hx])
  · rw [hβeq, decodeInner_append, decodeInner_append, decodeInner_map_lift hused_top] at hder
    rw [decodeInner_append, decodeInner_append, decodeInner_map_lift hused_bot]
    exact hder.tail ⟨w_pre ++ decodeInner p', e, decodeInner s', he,
      by simp [List.append_assoc], by simp [List.append_assoc]⟩

private theorem sweep_two_cursor_split {H : PhraseStructureGrammar (Option T)}
    {u_fin v_rest : List (Symbol T (SweepNT H))} {c₁ c₂ y : Symbol T (SweepNT H)}
    (hno_u : ∀ z ∈ u_fin, ¬IsCursorSym z) (hno_v : ∀ z ∈ v_rest, ¬IsCursorSym z)
    (hy : IsCursorSym y) {p' s' : List (Symbol T (SweepNT H))}
    (hEq : p' ++ y :: s' = u_fin ++ c₁ :: c₂ :: v_rest) :
    (p' = u_fin ∧ y = c₁ ∧ s' = c₂ :: v_rest) ∨
      (p' = u_fin ++ [c₁] ∧ y = c₂ ∧ s' = v_rest) := by
  by_cases hlen : p'.length ≤ u_fin.length
  · left
    have hpeq : p'.length = u_fin.length := by
      by_contra hlt
      have h1 := congrArg (fun l => l[p'.length]?) hEq
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at h1
      exact hno_u _ (List.getElem_mem (by omega)) (h1 ▸ hy)
    have h1 := congrArg (List.take u_fin.length) hEq
    rw [← hpeq, List.take_left, hpeq, List.take_left] at h1
    have h2 := congrArg (List.drop u_fin.length) hEq
    rw [← hpeq, List.drop_left, hpeq, List.drop_left] at h2
    exact ⟨h1, List.cons.inj h2⟩
  · right
    have hEq' : p' ++ y :: s' = (u_fin ++ [c₁]) ++ c₂ :: v_rest := by
      simpa [List.append_assoc] using hEq
    have hpeq : p'.length = u_fin.length + 1 := by
      by_contra hne
      have h1 := congrArg (fun l => l[p'.length]?) hEq'
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_right (by simp; omega)] at h1
      simp only [List.length_append, List.length_singleton,
        show p'.length - (u_fin.length + 1) = (p'.length - (u_fin.length + 2)) + 1 by omega,
        List.getElem?_cons_succ] at h1
      obtain ⟨hlt_r, hval⟩ := List.getElem?_eq_some_iff.mp h1.symm
      exact hno_v _ (List.getElem_mem hlt_r) (hval ▸ hy)
    have h1 := congrArg (List.take (u_fin.length + 1)) hEq'
    rw [← hpeq, List.take_left, hpeq, List.take_left' (by simp)] at h1
    have h2 := congrArg (List.drop (u_fin.length + 1)) hEq'
    rw [← hpeq, List.drop_left, hpeq, List.drop_left' (by simp)] at h2
    exact ⟨h1, List.cons.inj h2⟩

private theorem sweepFourRules_has_cursor {H : PhraseStructureGrammar (Option T)}
    {x : Option (UsedIdx H)} {d : Domino (Symbol T (SweepNT H))} (hd : d ∈ sweepFourRules H x) :
    ∃ c ∈ d.top, IsCursorSym c ∧
      (c = .nonterminal .cursor ∨ c = .nonterminal (.swap1 x) ∨ c = .nonterminal (.swap2 x)) := by
  classical
  simp only [sweepFourRules, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨.nonterminal .cursor, by simp, trivial, .inl rfl⟩
  · exact ⟨.nonterminal (.swap1 x), by simp, trivial, .inr (.inl rfl)⟩
  · exact ⟨.nonterminal (.swap1 x), by simp, trivial, .inr (.inl rfl)⟩
  · exact ⟨.nonterminal (.swap2 x), by simp, trivial, .inr (.inr rfl)⟩

/-- Unified cursor state covering both scanning (`hasRight = true`) and finishing at `rightMark`
(`hasRight = false`). -/
private inductive CursorMid (H : PhraseStructureGrammar (Option T)) :
    List (Symbol T (SweepNT H)) → List (Option T) → List (Symbol (Option T) H.NT) → Bool → Prop
  | cursor (w_opt) : CursorMid H [.nonterminal .cursor] w_opt (w_opt.map .terminal) true
  | swap1 (x w_opt) :
      CursorMid H [.nonterminal (.swap1 x), swapRhs x] w_opt
        (w_opt.map .terminal ++ match x with | some i => [.terminal (idxVal i)] | none => [])
        x.isSome
  | swap12 (x w_opt) :
      CursorMid H [.nonterminal (.swap1 x), .nonterminal (.swap2 x)] w_opt
        (w_opt.map .terminal ++ match x with | some i => [.terminal (idxVal i)] | none => [])
        x.isSome
  | swap2 (x w_opt) :
      CursorMid H [.nonterminal (.swap2 x)] w_opt (w_opt.map .terminal) x.isSome

private def sweepTail {H : PhraseStructureGrammar (Option T)}
    (hasRight : Bool) (β : List (Symbol T (SweepNT H))) : List (Symbol T (SweepNT H)) :=
  if hasRight then β ++ [.nonterminal .rightMark] else []

/-- Four-constructor reachability invariant for `sweepGrammar H`. -/
private inductive SweepInv (H : PhraseStructureGrammar (Option T)) :
    List (Symbol T (SweepNT H)) → Prop
  | start : SweepInv H [.nonterminal .start]
  | inner (β) (hβ : IsInnerWord β) (hder : H.Derives [.nonterminal H.initial] (decodeInner β)) :
      SweepInv H (.nonterminal .leftMark :: β ++ [.nonterminal .rightMark])
  | sweep (u β mid w_opt w_pre hasRight) (hu : IsFinishedWord u) (hβ : IsInnerWord β)
      (hβ0 : hasRight = false → β = []) (her : erasePrefix u = w_opt.reduceOption)
      (hder : H.Derives [.nonterminal H.initial] (w_pre ++ decodeInner β))
      (hmid : CursorMid H mid w_opt w_pre hasRight) :
      SweepInv H (u ++ mid ++ sweepTail hasRight β)
  | done (u w_opt) (hu : IsFinishedWord u) (her : erasePrefix u = w_opt.reduceOption)
      (hlang : w_opt ∈ H.language) : SweepInv H u

private theorem cursorMid_disjoint {H : PhraseStructureGrammar (Option T)}
    {mid : List (Symbol T (SweepNT H))} {w_opt : List (Option T)}
    {w_pre : List (Symbol (Option T) H.NT)} {hasRight : Bool}
    (h : CursorMid H mid w_opt w_pre hasRight) :
    ∀ s ∈ mid, s ≠ .nonterminal .start ∧ s ≠ .nonterminal .leftMark ∧
      s ≠ .nonterminal .erase ∧ ∀ n, s ≠ .nonterminal (.inner n) := by
  cases h with
  | cursor _ =>
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    simp
  | swap1 x _ =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · simp
    · obtain rfl := List.mem_singleton.mp hs
      cases x <;> simp [swapRhs]
  | swap12 x _ =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · simp
    · obtain rfl := List.mem_singleton.mp hs
      simp
  | swap2 x _ =>
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    simp

private theorem sweep_fourRules_step {H : PhraseStructureGrammar (Option T)}
    {u β mid p s : List (Symbol T (SweepNT H))} {w_opt : List (Option T)}
    {w_pre : List (Symbol (Option T) H.NT)} {hasRight : Bool}
    {x : Option (UsedIdx H)} {d : Domino (Symbol T (SweepNT H))}
    (hu : IsFinishedWord u) (hβ : IsInnerWord β) (hβ0 : hasRight = false → β = [])
    (her : erasePrefix u = w_opt.reduceOption)
    (hder : H.Derives [.nonterminal H.initial] (w_pre ++ decodeInner β))
    (hmid : CursorMid H mid w_opt w_pre hasRight) (hd : d ∈ sweepFourRules H x)
    (heq : u ++ mid ++ sweepTail hasRight β = p ++ d.top ++ s) :
    SweepInv H (p ++ d.bottom ++ s) := by
  classical
  have hno_u := not_isCursorSym_of_finished hu
  have hno_tail : ∀ z ∈ sweepTail hasRight β, ¬IsCursorSym z := fun z hz => by
    cases hasRight
    · simp [sweepTail] at hz
    · exact (by simpa [sweepTail] using hz : z ∈ β ∨ z = .nonterminal .rightMark).elim
        (not_isCursorSym_of_inner hβ z) (fun h => h ▸ id)
  have hbad (c : Symbol T (SweepNT H)) (hc : c ∈ d.top) (hcur : IsCursorSym c) (hnm : c ∉ mid) :
      SweepInv H (p ++ d.bottom ++ s) := False.elim <| by
    have hmem : c ∈ u ++ mid ++ sweepTail hasRight β := heq ▸ by simp [hc]
    simp only [List.mem_append] at hmem
    exact hmem.elim (fun h => h.elim (fun h => hno_u c h hcur) hnm) (fun h => hno_tail c h hcur)
  have hcur1 {c : Symbol T (SweepNT H)} {v_rest : List (Symbol T (SweepNT H))}
      (hv : ∀ z ∈ v_rest, ¬IsCursorSym z) (hEq : u ++ c :: v_rest = p ++ d.top ++ s)
      (y : Symbol T (SweepNT H)) (hy : IsCursorSym y) (p' s' : List (Symbol T (SweepNT H)))
      (hps : p ++ d.top ++ s = p' ++ y :: s') : p' = u ∧ y = c ∧ s' = v_rest :=
    eq_of_append_cons_of_forall_not hy hno_u hv (hps.symm.trans hEq.symm)
  simp only [sweepFourRules, Finset.mem_insert, Finset.mem_singleton] at hd
  cases hmid with
  | cursor _ =>
    rcases hd with rfl | rfl | rfl | rfl
    · obtain ⟨hp_eq, -, hs⟩ := hcur1 hno_tail (by simpa [List.append_assoc] using heq)
        (.nonterminal .cursor) trivial p (swapRhs x :: s) (by simp [List.append_assoc])
      subst p
      cases x with
      | some i =>
        cases β with
        | nil => simp [sweepTail, swapRhs] at hs
        | cons b β' =>
          obtain ⟨hb, rfl⟩ := List.cons.inj (by simpa [sweepTail, swapRhs] using hs)
          exact SweepInv.sweep u β' _ w_opt _ true hu (fun z hz => hβ z (List.mem_cons_of_mem _ hz))
            (by simp) her (by simpa [← hb, decodeInner, List.append_assoc] using hder)
            (.swap1 (some i) w_opt)
      | none =>
        cases β with
        | nil =>
          obtain rfl : s = [] := by simpa [sweepTail, swapRhs] using hs
          exact SweepInv.sweep u [] _ w_opt _ false hu (fun _ h => absurd h List.not_mem_nil)
            (fun _ => rfl) her (by simpa [decodeInner] using hder) (.swap1 none w_opt)
        | cons b _ =>
          have hb_eq := (List.cons.inj (by simpa [sweepTail, swapRhs] using hs)).1.symm
          exact (hβ b List.mem_cons_self).elim (fun ⟨_, h⟩ => by cases hb_eq.symm.trans h)
            fun ⟨_, h⟩ => by cases hb_eq.symm.trans h
    · exact hbad (.nonterminal (.swap1 x)) (by simp) trivial (by simp)
    · exact hbad (.nonterminal (.swap1 x)) (by simp) trivial (by simp)
    · exact hbad (.nonterminal (.swap2 x)) (by simp) trivial (by simp)
  | swap1 x₀ _ =>
    have hno_r : ∀ z ∈ swapRhs x₀ :: sweepTail x₀.isSome β, ¬IsCursorSym z := fun z hz =>
      (List.mem_cons.mp hz).elim (fun h => h ▸ by cases x₀ <;> exact id) (hno_tail z)
    rcases hd with rfl | rfl | rfl | rfl
    · exact hbad (.nonterminal .cursor) (by simp) trivial (by cases x₀ <;> simp [swapRhs])
    · obtain ⟨hp_eq, h2, hs⟩ := hcur1 hno_r (by simpa [List.append_assoc] using heq)
        (.nonterminal (.swap1 x)) trivial p (swapRhs x :: s) (by simp [List.append_assoc])
      subst p
      obtain rfl : x = x₀ := SweepNT.swap1.inj (Symbol.nonterminal.inj h2)
      obtain ⟨-, rfl⟩ := List.cons.inj hs
      exact SweepInv.sweep u β _ w_opt _ x.isSome hu hβ hβ0 her hder (.swap12 x w_opt)
    · obtain ⟨-, -, hs⟩ := hcur1 hno_r (by simpa [List.append_assoc] using heq)
        (.nonterminal (.swap1 x)) trivial p (.nonterminal (.swap2 x) :: s)
        (by simp [List.append_assoc])
      cases x₀ <;> cases (List.cons.inj hs).1
    · exact hbad (.nonterminal (.swap2 x)) (by simp) trivial (by cases x₀ <;> simp [swapRhs])
  | swap12 x₀ _ =>
    have hcur2 (y : Symbol T (SweepNT H)) (hy : IsCursorSym y) p' s'
        (hps : p ++ d.top ++ s = p' ++ y :: s') :=
      sweep_two_cursor_split hno_u hno_tail hy
        (by simpa [List.append_assoc] using hps.symm.trans heq.symm)
    rcases hd with rfl | rfl | rfl | rfl
    · exact hbad (.nonterminal .cursor) (by simp) trivial (by simp)
    · rcases hcur2 (.nonterminal (.swap1 x)) trivial p (swapRhs x :: s)
        (by simp [List.append_assoc]) with ⟨_, _, hs⟩ | ⟨_, h, _⟩
      · cases x <;> cases (List.cons.inj hs).1
      · cases h
    · rcases hcur2 (.nonterminal (.swap1 x)) trivial p (.nonterminal (.swap2 x) :: s)
        (by simp [List.append_assoc]) with ⟨hp_eq, h2, hs⟩ | ⟨_, h, _⟩
      · subst p
        obtain rfl : x = x₀ := SweepNT.swap1.inj (Symbol.nonterminal.inj h2)
        obtain ⟨-, rfl⟩ := List.cons.inj hs
        let w_opt' := match x with | some i => w_opt ++ [idxVal i] | none => w_opt
        have hu' : IsFinishedWord (u ++ [swapOut x]) := fun z hz =>
          (List.mem_append.mp hz).elim (hu z) fun h => (List.mem_singleton.mp h) ▸ match x with
            | none => .inr rfl
            | some i => by cases hsw : idxVal i with
                | some a => exact .inl ⟨a, by simp [swapOut, hsw]⟩
                | none => exact .inr (by simp [swapOut, hsw])
        have her' : erasePrefix (u ++ [swapOut x]) = w_opt'.reduceOption := by
          rw [erasePrefix_append, her]
          cases x with
          | none => simp [w_opt', swapOut, erasePrefix]
          | some i => cases hsw : idxVal i <;>
              simp [w_opt', List.reduceOption_append, swapOut, hsw, erasePrefix]
        exact (by simp [List.append_assoc] :
          u ++ [swapOut x, .nonterminal (.swap2 x)] ++ sweepTail x.isSome β =
          (u ++ [swapOut x]) ++ [.nonterminal (.swap2 x)] ++ sweepTail x.isSome β) ▸
          SweepInv.sweep (u ++ [swapOut x]) β _ w_opt' _ x.isSome hu' hβ hβ0 her'
            (by cases x <;> simpa [w_opt', List.map_append, List.append_assoc] using hder)
            (.swap2 x w_opt')
      · cases h
    · rcases hcur2 (.nonterminal (.swap2 x)) trivial (p ++ [swapOut x]) s
        (by simp [List.append_assoc]) with ⟨_, h, _⟩ | ⟨hp', _, _⟩
      · cases h
      · have hlast := congrArg List.getLast? hp'
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton] at hlast
        cases x with
        | none => simp [swapOut] at hlast
        | some i => cases hsw : idxVal i <;> simp [swapOut, hsw] at hlast
  | swap2 x₀ _ =>
    rcases hd with rfl | rfl | rfl | rfl
    · exact hbad (.nonterminal .cursor) (by simp) trivial (by simp)
    · exact hbad (.nonterminal (.swap1 x)) (by simp) trivial (by simp)
    · exact hbad (.nonterminal (.swap1 x)) (by simp) trivial (by simp)
    · obtain ⟨hp', h2, rfl⟩ := hcur1 hno_tail (by simpa [List.append_assoc] using heq)
        (.nonterminal (.swap2 x)) trivial (p ++ [swapOut x]) s (by simp [List.append_assoc])
      obtain rfl : x = x₀ := SweepNT.swap2.inj (Symbol.nonterminal.inj h2)
      cases x with
      | some i =>
        exact (by simp [← hp', List.append_assoc] :
          p ++ [swapOut (some i), .nonterminal .cursor] ++ sweepTail true β =
          u ++ [.nonterminal .cursor] ++ sweepTail true β) ▸
          SweepInv.sweep u β _ w_opt _ true hu hβ (by simp) her hder (.cursor w_opt)
      | none =>
        obtain rfl := hβ0 rfl
        exact (by simp [← hp', List.append_assoc] :
          p ++ [swapOut none, .nonterminal .erase] ++ [] = u ++ [.nonterminal .erase]) ▸
          SweepInv.done (u ++ [.nonterminal .erase]) w_opt
            (fun z hz => (List.mem_append.mp hz).elim (hu z)
              fun h => .inr (List.mem_singleton.mp h))
            (by rw [erasePrefix_append, her]; simp [erasePrefix])
            (by simpa [decodeInner] using hder)

private theorem sweepInv_preserved (H : PhraseStructureGrammar (Option T))
    (hnoTermLHS : ∀ e ∈ H.rules, ∀ o, Symbol.terminal o ∉ e.top)
    {u v : List (Symbol T (SweepNT H))} (hu : SweepInv H u)
    (hstep : (sweepGrammar H).Produces u v) : SweepInv H v := by
  classical
  obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
  simp only [sweepGrammar, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hd
  cases hu with
  | start =>
    have honly (x : Symbol T (SweepNT H)) (hx : x ∈ d.top) : x = .nonterminal .start :=
      List.mem_singleton.mp (heq ▸ by simp [hx])
    rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨x, h4⟩
    · rw [show p ++ _ ++ s = [.nonterminal .leftMark, .nonterminal (.inner H.initial),
          .nonterminal .rightMark] from Domino.rewrites_singleton_self ⟨p, s, heq, rfl⟩]
      exact SweepInv.inner [.nonterminal (.inner H.initial)]
        (fun _ hx => .inl ⟨H.initial, List.mem_singleton.mp hx⟩) .refl
    · cases honly (.nonterminal .leftMark) (by simp)
    · cases honly (.nonterminal .erase) (by simp)
    · obtain ⟨n, hn⟩ := H.hasNonterminal e he
      cases honly (.nonterminal (.inner n)) (List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩)
    · obtain ⟨c, hc, -, hck⟩ := sweepFourRules_has_cursor h4
      rw [honly c hc] at hck
      rcases hck with h | h | h <;> cases h
  | inner β hβ hder =>
    have hbad (x : Symbol T (SweepNT H)) (hx : x ∈ d.top)
        (hkind : x = .nonterminal .start ∨ x = .nonterminal .erase ∨ IsCursorSym x)
        (hne : x ≠ .nonterminal .leftMark) : SweepInv H (p ++ d.bottom ++ s) := False.elim <| by
      have hmem : x ∈ .nonterminal .leftMark :: β ++ [.nonterminal .rightMark] :=
        heq ▸ by simp [hx]
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | hmem | rfl
      · exact hne rfl
      · rcases hβ x hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hkind with h | h | h <;> cases h
      · rcases hkind with h | h | h <;> cases h
    rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨x, h4⟩
    · exact hbad (.nonterminal .start) (by simp) (.inl rfl) (by simp)
    · obtain ⟨rfl, -, hs⟩ := eq_of_append_cons_of_forall_not (P := IsCursorSym) (u := [])
        (x := .nonterminal .leftMark) (y := .nonterminal .leftMark)
        (v := β ++ [.nonterminal .rightMark]) trivial (fun _ h => absurd h List.not_mem_nil)
        (fun z hz => (List.mem_append.mp hz).elim (not_isCursorSym_of_inner hβ z)
          fun h => (List.mem_singleton.mp h) ▸ id)
        (by simpa [List.append_assoc] using heq.symm)
      exact (by simp [hs, sweepTail] :
        [] ++ [.nonterminal .erase, .nonterminal .cursor] ++ s =
        [.nonterminal .erase] ++ [.nonterminal .cursor] ++ sweepTail true β) ▸
        SweepInv.sweep [.nonterminal .erase] β _ [] [] true
          (fun _ hx => .inr (List.mem_singleton.mp hx)) hβ (by simp) rfl
          (by simpa using hder) (.cursor [])
    · exact hbad (.nonterminal .erase) (by simp) (.inr (.inl rfl)) (by simp)
    · obtain ⟨p', s', rfl, rfl, hβeq⟩ := sweep_inner_rule_in_beta H hnoTermLHS
        (pre := [.nonterminal .leftMark]) he (fun _ hx _ => (List.mem_singleton.mp hx) ▸ by simp)
        (by simpa [List.singleton_append] using heq)
      obtain ⟨hβ', hder'⟩ := sweep_step_decodeInner H hnoTermLHS he (w_pre := [])
        hβ hβeq (by simpa using hder)
      exact (by simp [List.append_assoc] :
        ([.nonterminal .leftMark] ++ p') ++ e.bottom.map (liftInnerSym H) ++
          (s' ++ [.nonterminal .rightMark]) =
        .nonterminal .leftMark :: (p' ++ e.bottom.map (liftInnerSym H) ++ s') ++
          [.nonterminal .rightMark]) ▸ SweepInv.inner _ hβ' (by simpa using hder')
    · obtain ⟨c, hc, hcur, hck⟩ := sweepFourRules_has_cursor h4
      exact hbad c hc (.inr (.inr hcur)) fun h => by
        rw [h] at hck
        rcases hck with h | h | h <;> cases h
  | sweep u_fin β mid w_opt w_pre hasRight hu_fin hβ hβ0 herase hder hmid =>
    have hnot_u (x : Symbol T (SweepNT H)) (hx : x ∈ u_fin) (n : H.NT) :
        x ≠ .nonterminal (.inner n) :=
      (hu_fin x hx).elim (fun ⟨_, h⟩ => h ▸ by simp) fun h => h ▸ by simp
    have hno_tail (x : Symbol T (SweepNT H)) (hx : x ∈ sweepTail hasRight β) :
        x ≠ .nonterminal .start ∧ x ≠ .nonterminal .leftMark ∧ x ≠ .nonterminal .erase := by
      cases hasRight
      · simp [sweepTail] at hx
      · exact (by simpa [sweepTail] using hx : x ∈ β ∨ x = .nonterminal .rightMark).elim
          (fun h => (hβ x h).elim (fun ⟨_, h'⟩ => h' ▸ by simp) fun ⟨_, h'⟩ => h' ▸ by simp)
          fun h => h ▸ by simp
    have hbad_s (y : Symbol T (SweepNT H)) (hy : y ∈ d.top)
        (hu' : y ∉ u_fin) (hm' : y ∉ mid) (ht' : y ∉ sweepTail hasRight β) :
        SweepInv H (p ++ d.bottom ++ s) := False.elim <| by
      have hmem : y ∈ u_fin ++ mid ++ sweepTail hasRight β := heq ▸ by simp [hy]
      simp only [List.mem_append] at hmem
      exact hmem.elim (fun h => h.elim hu' hm') ht'
    rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨x, h4⟩
    · exact hbad_s (.nonterminal .start) (by simp)
        (fun h => (hu_fin _ h).elim (fun ⟨_, h'⟩ => by cases h') fun h' => by cases h')
        (fun h => (cursorMid_disjoint hmid _ h).1 rfl) (fun h => (hno_tail _ h).1 rfl)
    · exact hbad_s (.nonterminal .leftMark) (by simp)
        (fun h => (hu_fin _ h).elim (fun ⟨_, h'⟩ => by cases h') fun h' => by cases h')
        (fun h => (cursorMid_disjoint hmid _ h).2.1 rfl) (fun h => (hno_tail _ h).2.1 rfl)
    · obtain ⟨u', hu', her', hres⟩ := sweep_erase_in_finished hu_fin
        (rest := mid ++ sweepTail hasRight β)
        (fun h => (List.mem_append.mp h).elim
          (fun h => (cursorMid_disjoint hmid _ h).2.2.1 rfl) (fun h => (hno_tail _ h).2.2 rfl))
        (by simpa [List.append_assoc] using heq)
      exact (by simpa [List.append_assoc] using hres :
        p ++ [] ++ s = u' ++ mid ++ sweepTail hasRight β) ▸
        SweepInv.sweep u' β mid w_opt w_pre hasRight hu' hβ hβ0 (her'.trans herase) hder hmid
    · cases hasRight with
      | false =>
        obtain ⟨n, hn⟩ := H.hasNonterminal e he
        exact hbad_s (.nonterminal (.inner n)) (List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩)
          (fun h => hnot_u _ h n rfl) (fun h => (cursorMid_disjoint hmid _ h).2.2.2 n rfl)
          (by simp [sweepTail])
      | true =>
        obtain ⟨p', s', rfl, rfl, hβeq⟩ := sweep_inner_rule_in_beta H hnoTermLHS
          (pre := u_fin ++ mid) he
          (fun x hx n => (List.mem_append.mp hx).elim (fun h => hnot_u x h n)
            (fun h => (cursorMid_disjoint hmid x h).2.2.2 n))
          (by simpa [sweepTail, List.append_assoc] using heq)
        obtain ⟨hβ', hder'⟩ := sweep_step_decodeInner H hnoTermLHS he hβ hβeq hder
        exact (by simp [sweepTail, List.append_assoc] :
          (u_fin ++ mid ++ p') ++ e.bottom.map (liftInnerSym H) ++
            (s' ++ [.nonterminal .rightMark]) =
          u_fin ++ mid ++ sweepTail true (p' ++ e.bottom.map (liftInnerSym H) ++ s')) ▸
          SweepInv.sweep u_fin _ mid w_opt w_pre true hu_fin hβ' (by simp) herase hder' hmid
    · exact sweep_fourRules_step hu_fin hβ hβ0 herase hder hmid h4 heq
  | done u_fin w_opt hu_fin herase hlang =>
    have hbad_d (y : Symbol T (SweepNT H)) (hy : y ∈ d.top)
        (hnt : ∀ a, y ≠ .terminal a) (hne : y ≠ .nonterminal .erase) :
        SweepInv H (p ++ d.bottom ++ s) :=
      (hu_fin y (heq ▸ by simp [hy])).elim (fun ⟨a, h⟩ => absurd h (hnt a)) fun h => absurd h hne
    rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨x, h4⟩
    · exact hbad_d (.nonterminal .start) (by simp) (by simp) (by simp)
    · exact hbad_d (.nonterminal .leftMark) (by simp) (by simp) (by simp)
    · obtain ⟨u', hu', her', hres⟩ := sweep_erase_in_finished (rest := []) hu_fin
        List.not_mem_nil (by simpa using heq)
      exact (by simpa using hres : p ++ [] ++ s = u') ▸
        SweepInv.done u' w_opt hu' (her'.trans herase) hlang
    · obtain ⟨n, hn⟩ := H.hasNonterminal e he
      exact hbad_d (.nonterminal (.inner n)) (List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩)
        (by simp) (by simp)
    · obtain ⟨c, hc, hcur, -⟩ := sweepFourRules_has_cursor h4
      exact hbad_d c hc (fun _ h => (h ▸ hcur).elim) (fun h => (h ▸ hcur).elim)

private theorem sweepGrammar_language (H : PhraseStructureGrammar (Option T))
    (hnoTermLHS : ∀ e ∈ H.rules, ∀ o, Symbol.terminal o ∉ e.top) :
    (sweepGrammar H).language = H.language.image Language.Hom.reduceOption := by
  classical
  ext w
  constructor
  · intro hw
    have hinv : SweepInv H (w.map Symbol.terminal) := by
      suffices ∀ u, (sweepGrammar H).Derives [.nonterminal .start] u → SweepInv H u from this _ hw
      intro u hu
      induction hu with
      | refl => exact .start
      | tail _ hstep ih => exact sweepInv_preserved H hnoTermLHS ih hstep
    have hno_nt (n : SweepNT H) : Symbol.nonterminal n ∉ w.map Symbol.terminal := fun h =>
      by rcases List.mem_map.mp h with ⟨_, _, h'⟩; cases h'
    generalize hu_eq : w.map (Symbol.terminal (N := SweepNT H)) = u_term at hinv
    cases hinv with
    | start => exact absurd (hu_eq ▸ by simp) (hno_nt .start)
    | inner _ _ _ => exact absurd (hu_eq ▸ by simp) (hno_nt .leftMark)
    | sweep _ _ _ _ _ _ _ _ _ _ _ hmid =>
      cases hmid with
      | cursor _ => exact absurd (hu_eq ▸ by simp) (hno_nt .cursor)
      | swap1 x _ => exact absurd (hu_eq ▸ by simp) (hno_nt (.swap1 x))
      | swap12 x _ => exact absurd (hu_eq ▸ by simp) (hno_nt (.swap1 x))
      | swap2 x _ => exact absurd (hu_eq ▸ by simp) (hno_nt (.swap2 x))
    | done _ w_opt _ herase hlang =>
      rw [← hu_eq, erasePrefix_map_terminal] at herase
      exact ⟨w_opt, hlang, herase.symm⟩
  · rintro ⟨w_opt, hw_opt, rfl⟩
    have h1rule (a b : List (Symbol T (SweepNT H))) (hr : ⟨a, b⟩ ∈ (sweepGrammar H).rules) :
        (sweepGrammar H).Produces a b := ⟨[], ⟨a, b⟩, [], hr, by simp, by simp⟩
    have hfour (x : Option (UsedIdx H)) :
        (sweepGrammar H).Derives [.nonterminal .cursor, swapRhs x] [swapOut x, swapFinal x] := by
      have hmem {d} (hd : d ∈ sweepFourRules H x) : d ∈ (sweepGrammar H).rules :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hd⟩)
      exact (((ReflTransGen.single (h1rule _ [.nonterminal (.swap1 x), swapRhs x]
          (hmem (by simp [sweepFourRules])))).tail
        (h1rule _ [.nonterminal (.swap1 x), .nonterminal (.swap2 x)]
          (hmem (by simp [sweepFourRules])))).tail
        (h1rule _ [swapOut x, .nonterminal (.swap2 x)]
          (hmem (by simp [sweepFourRules])))).tail
        (h1rule _ _ (hmem (by simp [sweepFourRules])))
    have herase : (sweepGrammar H).Derives [.nonterminal .erase] [] :=
      .single (h1rule _ _ (by simp [sweepGrammar]))
    have hstep1 : (sweepGrammar H).Derives [.nonterminal .start]
        ([.nonterminal .leftMark] ++ (w_opt.map .terminal).map (liftInnerSym H) ++
          [.nonterminal .rightMark]) :=
      ReflTransGen.head (h1rule _ _ (by simp [sweepGrammar, liftInnerSym])) <|
        (sweepGrammar H).derives_append_right ((sweepGrammar H).derives_append_left
          (reflTransGen_rewrites_map (liftInnerSym H) (fun d hd => Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩))) hw_opt)
          [.nonterminal .leftMark]) [.nonterminal .rightMark]
    have hstep2 : (sweepGrammar H).Derives [.nonterminal .leftMark] [.nonterminal .cursor] :=
      ReflTransGen.head (h1rule _ [.nonterminal .erase, .nonterminal .cursor]
        (by simp [sweepGrammar])) (by
        simpa only [Derives, List.nil_append, List.singleton_append] using
          (sweepGrammar H).derives_append_right herase [.nonterminal .cursor])
    have hstep3 (l : List (Option T)) (hl : ∀ o ∈ l, o ∈ H.usedTerminals) :
        (sweepGrammar H).Derives
          (.nonterminal .cursor :: (l.map .terminal).map (liftInnerSym H))
          (l.reduceOption.map .terminal ++ [.nonterminal .cursor]) := by
      induction l with
      | nil => exact .refl
      | cons o l ih =>
        have ho := hl o List.mem_cons_self
        let i : UsedIdx H := H.usedTerminals.equivFin ⟨o, ho⟩
        have hhead' : (sweepGrammar H).Derives
            (.nonterminal .cursor :: swapRhs (some i) :: (l.map .terminal).map (liftInnerSym H))
            (swapOut (some i) :: .nonterminal .cursor ::
              (l.map .terminal).map (liftInnerSym H)) := by
          simpa only [Derives, swapFinal, List.append_assoc, List.cons_append,
            List.nil_append] using (sweepGrammar H).derives_append_right (hfour (some i))
              ((l.map .terminal).map (liftInnerSym H))
        have hcomb : (sweepGrammar H).Derives
            (.nonterminal .cursor :: (liftInnerSym H (.terminal o) ::
              (l.map .terminal).map (liftInnerSym H)))
            ([swapOut (some i)] ++ l.reduceOption.map .terminal ++ [.nonterminal .cursor]) := by
          rw [show liftInnerSym H (.terminal o) = swapRhs (some i) by
            simp [liftInnerSym, ho, swapRhs, i]]
          exact hhead'.trans (by
            simpa only [Derives, List.append_assoc, List.cons_append, List.nil_append] using
              (sweepGrammar H).derives_append_left
                (ih fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) [swapOut (some i)])
        cases o with
        | none =>
          rw [show swapOut (some i) = .nonterminal .erase by simp [swapOut, idxVal, i]] at hcomb
          exact (show (sweepGrammar H).Derives _ _ by simpa only [List.map_cons] using hcomb).trans
            (by
              simpa only [Derives, List.reduceOption, List.filterMap_cons_none, id_eq,
                List.nil_append, List.append_assoc] using
                (sweepGrammar H).derives_append_right herase
                  (l.reduceOption.map .terminal ++ [.nonterminal .cursor]))
        | some a =>
          rw [show swapOut (some i) = .terminal a by simp [swapOut, idxVal, i]] at hcomb
          simpa only [List.map_cons, List.reduceOption_cons_of_some, List.cons_append,
            List.nil_append] using hcomb
    have hstep4 : (sweepGrammar H).Derives [.nonterminal .cursor, .nonterminal .rightMark] [] :=
      ((hfour none).trans (by
        simpa only [Derives, swapOut, swapFinal, List.nil_append, List.singleton_append] using
          (sweepGrammar H).derives_append_right herase [.nonterminal .erase])).trans herase
    change (sweepGrammar H).Derives [.nonterminal .start] (w_opt.reduceOption.map .terminal)
    exact ((hstep1.trans (by
      simpa only [Derives, List.append_assoc, List.cons_append, List.nil_append] using
        (sweepGrammar H).derives_append_right hstep2
          ((w_opt.map .terminal).map (liftInnerSym H) ++ [.nonterminal .rightMark]))).trans (by
      simpa only [Derives, List.append_assoc, List.cons_append, List.nil_append] using
        (sweepGrammar H).derives_append_right
          (hstep3 w_opt fun o ho => H.derives_usedTerminals hw_opt o (List.mem_map_of_mem ho))
          [.nonterminal .rightMark])).trans (by
      simpa only [Derives, List.append_nil] using
        (sweepGrammar H).derives_append_left hstep4 (w_opt.reduceOption.map .terminal))

/-- **Single-eraser normal form for phrase-structure grammars** [MateescuSalomaa1997]: every
phrase-structure grammar is equivalent to a phrase-structure grammar whose rules are all
context-sensitive except for a single erasing rule `E → []`. -/
theorem exists_contextSensitive_plus_single_erase (G : PhraseStructureGrammar T) :
    ∃ (G' : PhraseStructureGrammar T) (E : G'.NT),
      (∀ d ∈ G'.rules, IsContextSensitiveRule d ∨ d = ⟨[Symbol.nonterminal E], []⟩) ∧
      G'.language = G.language := by
  classical
  obtain ⟨G_K, hK, hlang_K⟩ := G.paddedGrammar.exists_kurodaNormalForm G.paddedGrammar_length_le
  obtain ⟨H, hcs, hnoTermLHS, hlang_H⟩ := G_K.exists_pureContextSensitive_of_kuroda hK
  refine ⟨sweepGrammar H, .erase, sweepGrammar_rules_cs H hcs, ?_⟩
  rw [sweepGrammar_language H hnoTermLHS, hlang_H, hlang_K, G.paddedGrammar_image_reduceOption]

end Cslib.Language.PhraseStructureGrammar
