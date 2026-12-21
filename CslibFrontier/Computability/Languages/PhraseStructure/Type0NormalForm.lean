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

private def projectPadSym {NT : Type*} : Symbol (Option T) (Option NT) → Option (Symbol T NT)
  | .terminal (some a) => some (.terminal a)
  | .terminal none => none
  | .nonterminal (some n) => some (.nonterminal n)
  | .nonterminal none => none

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
    rcases hd with ((⟨e, he, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | rfl
    · obtain ⟨n, hn⟩ := G.hasNonterminal e he
      exact ⟨some n, List.mem_map_of_mem hn⟩
    all_goals exact ⟨none, List.mem_cons_self⟩

private theorem paddedGrammar_length_le (G : PhraseStructureGrammar T) :
    ∀ d ∈ (paddedGrammar G).rules, d.top.length ≤ d.bottom.length := by
  classical
  intro d hd
  simp only [paddedGrammar, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hd
  rcases hd with ((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | rfl
  · simp only [List.length_map, List.length_append, List.length_replicate]
    omega
  all_goals simp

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
    refine ReflTransGen.head ⟨[], ⟨[Symbol.nonterminal none, liftPadSym x],
        [liftPadSym x, Symbol.nonterminal none]⟩, s.map liftPadSym, ?_, rfl, rfl⟩ ?_
    · cases x with
      | nonterminal n =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hsN n List.mem_cons_self))))
      | terminal a =>
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hsT a List.mem_cons_self)))
    · simpa only [Derives, List.cons_append, List.nil_append, List.map_cons] using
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
    exact ReflTransGen.head ⟨[], ⟨[Symbol.nonterminal none], [Symbol.terminal none]⟩,
        List.replicate k (Symbol.nonterminal none), by simp [paddedGrammar], rfl, rfl⟩
      ((paddedGrammar G).derives_append_left ih [Symbol.terminal none])

private theorem paddedGrammar_image_reduceOption (G : PhraseStructureGrammar T) :
    (paddedGrammar G).language.image Language.Hom.reduceOption = G.language := by
  classical
  ext w
  constructor
  · rintro ⟨w', hw', rfl⟩
    have hlift (l : List (Symbol T G.NT)) : (l.map liftPadSym).filterMap projectPadSym = l := by
      have h : ∀ x : Symbol T G.NT, projectPadSym (liftPadSym x) = some x :=
        fun x => by cases x <;> rfl
      simp [List.filterMap_map, h]
    have hproj : G.Derives [Symbol.nonterminal G.initial]
        ((w'.map Symbol.terminal : List (Symbol (Option T) (Option G.NT))).filterMap
          projectPadSym) :=
      ReflTransGen.recOn (motive := fun u _ =>
          G.Derives [Symbol.nonterminal G.initial] (u.filterMap projectPadSym))
        hw' .refl fun _ hstep ih => by
          obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
          simp only [paddedGrammar, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hd
          rcases hd with ((⟨e, he, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | rfl
          · have hrep (k : ℕ) : (List.replicate k (Symbol.nonterminal none :
                Symbol (Option T) (Option G.NT))).filterMap projectPadSym = [] :=
              List.filterMap_eq_nil_iff.mpr fun _ hx => by
                simp [List.eq_of_mem_replicate hx, projectPadSym]
            exact ih.tail ⟨p.filterMap projectPadSym, e, s.filterMap projectPadSym, he,
              by simp [List.filterMap_append, hlift], by simp [List.filterMap_append, hlift, hrep]⟩
          all_goals simpa [List.filterMap_append, List.filterMap_cons, projectPadSym] using ih
    have hred : ((w'.map Symbol.terminal : List (Symbol (Option T) (Option G.NT))).filterMap
        projectPadSym) = w'.reduceOption.map Symbol.terminal := by
      clear hw' hproj
      induction w' with
      | nil => rfl
      | cons o _ ih => cases o <;> simp [List.filterMap_cons, projectPadSym, ih]
    change G.Derives [Symbol.nonterminal G.initial] (w'.reduceOption.map Symbol.terminal)
    simpa only [hred] using hproj
  · intro hw
    have hsim : ∃ m : ℕ, (paddedGrammar G).Derives [Symbol.nonterminal (some G.initial)]
        ((w.map Symbol.terminal).map liftPadSym ++ List.replicate m (Symbol.nonterminal none)) :=
      ReflTransGen.recOn (motive := fun u _ =>
          ∃ m : ℕ, (paddedGrammar G).Derives [Symbol.nonterminal (some G.initial)]
            (u.map liftPadSym ++ List.replicate m (Symbol.nonterminal none)))
        hw ⟨0, by simpa [liftPadSym] using ReflTransGen.refl⟩ fun hprev hstep ⟨m, hm⟩ => by
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        refine ⟨d.top.length - d.bottom.length + m, hm.trans (.head
          ⟨p.map liftPadSym, _, s.map liftPadSym ++ List.replicate m (Symbol.nonterminal none),
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ hd))),
            by simp only [List.map_append, List.append_assoc], rfl⟩ ?_)⟩
        simpa only [Derives, List.map_append, List.replicate_add, List.append_assoc] using
          (paddedGrammar G).derives_append_right
            ((paddedGrammar G).derives_append_left
              (paddedGrammar_bubble_rep G
                (fun a ha => G.derives_usedTerminals hprev a (by simp [ha]))
                (fun n hn => G.derives_usedNonterminals hprev n (by simp [hn])) _)
              ((p ++ d.bottom).map liftPadSym))
            (List.replicate m (Symbol.nonterminal none))
    obtain ⟨m, hm⟩ := hsim
    refine ⟨w.map some ++ List.replicate m none, ?_,
      by simp [List.reduceOption, List.filterMap_map]⟩
    change (paddedGrammar G).Derives [Symbol.nonterminal (some G.initial)] _
    simpa only [Derives, List.map_append, List.map_map, Function.comp_def, liftPadSym,
      List.map_replicate] using
      hm.trans ((paddedGrammar G).derives_append_left (paddedGrammar_erases_to_none G m) _)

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
  | leftMark
  | erase
  | inner (n : H.NT)
  | term (i : UsedIdx H)

private noncomputable def termOut {H : PhraseStructureGrammar (Option T)} (i : UsedIdx H) :
    Symbol T (SweepNT H) :=
  match idxVal i with
  | some a => .terminal a
  | none => .nonterminal .erase

open Classical in
private noncomputable def liftInnerSym (H : PhraseStructureGrammar (Option T)) :
    Symbol (Option T) H.NT → Symbol T (SweepNT H)
  | .nonterminal n => .nonterminal (.inner n)
  | .terminal o =>
    if h : o ∈ H.usedTerminals then .nonterminal (.term (H.usedTerminals.equivFin ⟨o, h⟩))
    else .nonterminal .erase

open Classical in
private noncomputable def sweepCtx (H : PhraseStructureGrammar (Option T)) :
    Finset (Symbol T (SweepNT H)) :=
  insert (.nonterminal .leftMark) ((Finset.univ : Finset (UsedIdx H)).image termOut)

open Classical in
/-- Single-eraser grammar constructed from a pure context-sensitive grammar `H` over `Option T`. -/
private noncomputable abbrev sweepGrammar (H : PhraseStructureGrammar (Option T)) :
    PhraseStructureGrammar T where
  NT := SweepNT H
  initial := .start
  rules :=
    { ⟨[.nonterminal .start], [.nonterminal .leftMark, .nonterminal (.inner H.initial)]⟩,
      ⟨[.nonterminal .leftMark], [.nonterminal .erase]⟩,
      ⟨[.nonterminal .erase], []⟩ } ∪
    H.rules.image (Domino.map (liftInnerSym H)) ∪
    (sweepCtx H ×ˢ (Finset.univ : Finset (UsedIdx H))).image fun p =>
      ⟨[p.1, .nonterminal (.term p.2)], [p.1, termOut p.2]⟩
  hasNonterminal := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, and_true] at hd
    rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨⟨_, i⟩, -, rfl⟩
    · exact ⟨.start, List.mem_cons_self⟩
    · exact ⟨.leftMark, List.mem_cons_self⟩
    · exact ⟨.erase, List.mem_cons_self⟩
    · obtain ⟨n, hn⟩ := H.hasNonterminal e he
      exact ⟨.inner n, List.mem_map_of_mem hn⟩
    · exact ⟨.term i, by simp⟩

private theorem sweepGrammar_rules_cs (H : PhraseStructureGrammar (Option T))
    (hcs : ∀ d ∈ H.rules, IsContextSensitiveRule d) :
    ∀ d ∈ (sweepGrammar H).rules,
      IsContextSensitiveRule d ∨ d = ⟨[Symbol.nonterminal (SweepNT.erase : SweepNT H)], []⟩ := by
  classical
  intro d hd
  simp only [sweepGrammar, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hd
  rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨⟨x, i⟩, -, rfl⟩
  · exact .inl ⟨[], .start, [], [.nonterminal .leftMark, .nonterminal (.inner H.initial)],
      by simp, rfl, rfl⟩
  · exact .inl ⟨[], .leftMark, [], [.nonterminal .erase], by simp, rfl, rfl⟩
  · exact .inr rfl
  · obtain ⟨u, X, v, w, hw, htop, hbot⟩ := hcs e he
    exact .inl ⟨u.map (liftInnerSym H), .inner X, v.map (liftInnerSym H), w.map (liftInnerSym H),
      by simp [hw], by simp [Domino.map, htop, liftInnerSym], by simp [Domino.map, hbot]⟩
  · exact .inl ⟨[x], .term i, [], [termOut i], by simp, rfl, rfl⟩

private def erasePrefix {H : PhraseStructureGrammar (Option T)}
    (u : List (Symbol T (SweepNT H))) : List T :=
  u.filterMap fun
    | .terminal a => some a
    | .nonterminal _ => none

private noncomputable def decodeInner {H : PhraseStructureGrammar (Option T)}
    (β : List (Symbol T (SweepNT H))) : List (Symbol (Option T) H.NT) :=
  β.filterMap fun
    | .nonterminal (.inner n) => some (.nonterminal n)
    | .nonterminal (.term i) => some (.terminal (idxVal i))
    | _ => none

@[local simp] private theorem erasePrefix_append {H : PhraseStructureGrammar (Option T)}
    (u v : List (Symbol T (SweepNT H))) :
    erasePrefix (u ++ v) = erasePrefix u ++ erasePrefix v := List.filterMap_append

@[local simp] private theorem decodeInner_append {H : PhraseStructureGrammar (Option T)}
    (u v : List (Symbol T (SweepNT H))) :
    decodeInner (u ++ v) = decodeInner u ++ decodeInner v := List.filterMap_append

private def isRightSym {H : PhraseStructureGrammar (Option T)} : Symbol T (SweepNT H) → Prop
  | .nonterminal (.inner _) | .nonterminal (.term _) => True
  | _ => False

private theorem decodeInner_map_lift {H : PhraseStructureGrammar (Option T)}
    {l : List (Symbol (Option T) H.NT)}
    (hl : ∀ o, .terminal o ∈ l → o ∈ open Classical in H.usedTerminals) :
    decodeInner (l.map (liftInnerSym H)) = l := by
  classical
  induction l with
  | nil => rfl
  | cons x l ih =>
    have htl := ih fun o ho => hl o (List.mem_cons_of_mem _ ho)
    cases x with
    | nonterminal n => simpa [decodeInner, liftInnerSym] using htl
    | terminal o =>
      have ho := hl o List.mem_cons_self
      simpa [decodeInner, liftInnerSym, ho, idxVal] using htl

/-- Reachability invariant for `sweepGrammar H`: either at `start`, or `start`-free with all
finished/marker symbols preceding all active inner/term symbols. -/
private def SweepInv (H : PhraseStructureGrammar (Option T))
    (v : List (Symbol T (SweepNT H))) : Prop :=
  v = [.nonterminal .start] ∨
    ∃ w_opt : List (Option T),
      .nonterminal .start ∉ v ∧
      v.Pairwise (fun a b => isRightSym a → isRightSym b) ∧
      erasePrefix v = w_opt.reduceOption ∧
      H.Derives [.nonterminal H.initial] (w_opt.map .terminal ++ decodeInner v)

private theorem sweepInv_preserved (H : PhraseStructureGrammar (Option T))
    (hnoTermLHS : ∀ e ∈ H.rules, ∀ o, Symbol.terminal o ∉ e.top)
    {u v : List (Symbol T (SweepNT H))} (hu : SweepInv H u)
    (hstep : (sweepGrammar H).Produces u v) : SweepInv H v := by
  classical
  obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
  simp only [sweepGrammar, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hd
  rcases hu with rfl | ⟨w_opt, hns, hpw, her, hder⟩
  · have honly (x : Symbol T (SweepNT H)) (hx : x ∈ d.top) : x = .nonterminal .start :=
      List.mem_singleton.mp (heq ▸ by simp [hx])
    rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨⟨_, i⟩, -, rfl⟩
    · rw [Domino.rewrites_singleton_self ⟨p, s, heq, rfl⟩]
      exact .inr ⟨[], by simp, by simp [isRightSym], rfl,
        by simpa [decodeInner] using ReflTransGen.refl⟩
    · cases honly _ List.mem_cons_self
    · cases honly _ List.mem_cons_self
    · obtain ⟨n, hn⟩ := H.hasNonterminal e he
      cases honly _ (List.mem_map_of_mem hn)
    · cases honly (.nonterminal (.term i)) (by simp)
  · subst heq
    let R : Symbol T (SweepNT H) → Symbol T (SweepNT H) → Prop :=
      fun a b => isRightSym a → isRightSym b
    simp only [List.append_assoc, List.pairwise_append, List.mem_append] at hpw
    obtain ⟨hpw_p, ⟨_, hpw_s, hts⟩, hpt⟩ := hpw
    have mkPw (hb : d.bottom.Pairwise R) (hpb : ∀ a ∈ p, ∀ b ∈ d.bottom, R a b)
        (hbs : ∀ a ∈ d.bottom, ∀ b ∈ s, R a b) : (p ++ d.bottom ++ s).Pairwise R := by
      rw [List.append_assoc, List.pairwise_append, List.pairwise_append]
      exact ⟨hpw_p, ⟨hb, hpw_s, hbs⟩, fun a ha b h =>
        (List.mem_append.mp h).elim (hpb a ha b) (fun hb' => hpt a ha b (.inr hb'))⟩
    have her_R {l : List (Symbol T (SweepNT H))} (hl : ∀ z ∈ l, isRightSym z) :
        erasePrefix l = [] := List.filterMap_eq_nil_iff.mpr fun z hz => by
      have hzr := hl z hz
      rcases z with _ | (_ | _ | _ | _ | _) <;> simp [isRightSym] at hzr ⊢
    rcases hd with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | ⟨⟨x, i⟩, hx, rfl⟩
    · exact absurd (by simp) hns
    · have hpL : ∀ a ∈ p, ¬ isRightSym a := fun a ha h => hpt a ha _ (.inl List.mem_cons_self) h
      exact .inr ⟨w_opt, by simp_all,
        mkPw (by simp) (fun a ha _ _ h => (hpL a ha h).elim) (by simp [R, isRightSym]),
        by simpa [erasePrefix] using her, by simpa [decodeInner] using hder⟩
    · exact .inr ⟨w_opt, by simp_all, mkPw .nil (by simp) (by simp),
        by simpa [erasePrefix] using her, by simpa [decodeInner] using hder⟩
    · have htopR : ∀ z ∈ e.top.map (liftInnerSym H), isRightSym z := fun z hz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        cases y with
        | nonterminal _ => trivial
        | terminal o => exact absurd hy (hnoTermLHS e he o)
      have hbotR : ∀ z ∈ e.bottom.map (liftInnerSym H), isRightSym z ∧ z ≠ .nonterminal .start :=
        fun z hz => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          cases y with
          | nonterminal _ => exact ⟨trivial, by simp [liftInnerSym]⟩
          | terminal o => simp [liftInnerSym, H.mem_usedTerminals_of_rule_bottom he hy, isRightSym]
      obtain ⟨n₀, hn₀⟩ := H.hasNonterminal e he
      have hsR : ∀ b ∈ s, isRightSym b := fun b hb => hts _ (List.mem_map_of_mem hn₀) b hb trivial
      refine .inr ⟨w_opt, ?_,
        mkPw (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ _ => (hbotR _ (List.getElem_mem _)).1)
          (fun _ _ b hb _ => (hbotR b hb).1) (fun _ _ b hb _ => hsR b hb),
        by simpa only [erasePrefix_append, Domino.map_top, Domino.map_bottom,
          her_R htopR, her_R fun z hz => (hbotR z hz).1] using her, ?_⟩
      · simp only [List.mem_append, not_or] at hns ⊢
        exact ⟨⟨hns.1.1, fun h => (hbotR _ h).2 rfl⟩, hns.2⟩
      · simp only [decodeInner_append, Domino.map_top, Domino.map_bottom,
          decodeInner_map_lift fun o ho => absurd ho (hnoTermLHS e he o),
          decodeInner_map_lift fun o ho => H.mem_usedTerminals_of_rule_bottom he ho] at hder ⊢
        exact hder.tail ⟨w_opt.map .terminal ++ decodeInner p, e, decodeInner s, he,
          by simp only [List.append_assoc], by simp only [List.append_assoc]⟩
    · have hout (j : UsedIdx H) : ¬ isRightSym (termOut j) ∧ termOut j ≠ .nonterminal .start := by
        cases hval : idxVal j <;> simp [termOut, hval, isRightSym]
      have hxL : ¬ isRightSym x := by
        simp only [sweepCtx, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
        exact hx.elim (fun h => h ▸ id) fun ⟨j, h⟩ => h ▸ (hout j).1
      have hpL : ∀ a ∈ p, ¬ isRightSym a :=
        fun a ha h => hxL (hpt a ha x (.inl List.mem_cons_self) h)
      have hsR : ∀ b ∈ s, isRightSym b :=
        fun b hb => hts (.nonterminal (.term i)) (by simp) b hb trivial
      have hdec_L {l : List (Symbol T (SweepNT H))} (hl : ∀ z ∈ l, ¬ isRightSym z) :
          decodeInner l = [] := List.filterMap_eq_nil_iff.mpr fun z hz => by
        have hzl := hl z hz
        rcases z with _ | (_ | _ | _ | _ | _) <;> simp [isRightSym] at hzl ⊢
      refine .inr ⟨w_opt ++ [idxVal i], by simp_all [Ne.symm (hout i).2],
        mkPw (by simp [R, hxL]) (fun a ha _ _ h => (hpL a ha h).elim)
          (fun _ _ b hb _ => hsR b hb), ?_, ?_⟩
      · simp only [erasePrefix_append, her_R hsR, List.append_nil] at her ⊢
        rw [List.reduceOption_append, ← her]
        cases x <;> cases hval : idxVal i <;> simp [termOut, hval, erasePrefix]
      · rw [show [x, .nonterminal (.term i)] = [x] ++ [.nonterminal (.term i)] from rfl] at hder
        simp only [decodeInner_append, hdec_L hpL, hdec_L (l := [x]) (by simp [hxL]),
          hdec_L (l := [x, termOut i]) (by simp [hxL, (hout i).1]), List.nil_append] at hder ⊢
        simpa only [decodeInner, List.filterMap_cons, List.filterMap_nil, List.map_append,
          List.map_singleton, List.append_assoc, List.singleton_append] using hder

private theorem sweepGrammar_language (H : PhraseStructureGrammar (Option T))
    (hnoTermLHS : ∀ e ∈ H.rules, ∀ o, Symbol.terminal o ∉ e.top) :
    (sweepGrammar H).language = H.language.image Language.Hom.reduceOption := by
  classical
  ext w
  constructor
  · intro hw
    have hinv : SweepInv H (w.map Symbol.terminal) :=
      ReflTransGen.recOn (motive := fun u _ => SweepInv H u) hw (.inl rfl)
        fun _ hstep ih => sweepInv_preserved H hnoTermLHS ih hstep
    rcases hinv with hstart | ⟨w_opt, -, -, her, hder⟩
    · cases w <;> simp at hstart
    · rw [erasePrefix, List.filterMap_map] at her
      simp only [Function.comp_def, List.filterMap_some] at her
      have hdec : decodeInner (H := H) (w.map Symbol.terminal) = [] := by
        simp [decodeInner, List.filterMap_map]
      exact ⟨w_opt,
        show H.Derives [.nonterminal H.initial] (w_opt.map .terminal) by simpa [hdec] using hder,
        her.symm⟩
  · rintro ⟨w_opt, hw_opt, rfl⟩
    have h1 (a b : List (Symbol T (SweepNT H))) (hr : ⟨a, b⟩ ∈ (sweepGrammar H).rules) :
        (sweepGrammar H).Produces a b := ⟨[], ⟨a, b⟩, [], hr, by simp, by simp⟩
    have hinner : (sweepGrammar H).Derives [.nonterminal .start]
        (.nonterminal .leftMark :: (w_opt.map .terminal).map (liftInnerSym H)) :=
      ReflTransGen.head (h1 _ _ (by simp [sweepGrammar, liftInnerSym])) <|
        (sweepGrammar H).derives_append_left
          (reflTransGen_rewrites_map (liftInnerSym H) (fun d hd => Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd))) hw_opt)
          [.nonterminal .leftMark]
    have hsweep (l : List (Option T)) (hl : ∀ o ∈ l, o ∈ H.usedTerminals)
        (x : Symbol T (SweepNT H)) (hx : x ∈ sweepCtx H) :
        (sweepGrammar H).Derives (x :: (l.map .terminal).map (liftInnerSym H))
          (x :: l.reduceOption.map .terminal) := by
      induction l generalizing x with
      | nil => exact .refl
      | cons o l ih =>
        have ho := hl o List.mem_cons_self
        let i : UsedIdx H := H.usedTerminals.equivFin ⟨o, ho⟩
        have hstep1 : (sweepGrammar H).Produces
            (x :: liftInnerSym H (.terminal o) :: (l.map .terminal).map (liftInnerSym H))
            (x :: termOut i :: (l.map .terminal).map (liftInnerSym H)) :=
          ⟨[], _, (l.map .terminal).map (liftInnerSym H),
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, i),
              Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩),
            by simp [liftInnerSym, ho, i], rfl⟩
        have htl := fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')
        cases o with
        | some a =>
          have hout : termOut i = .terminal a := by simp [termOut, idxVal, i]
          refine .head hstep1 ?_
          simpa only [Derives, hout, List.reduceOption_cons_of_some, List.map_cons,
            List.cons_append, List.nil_append] using
            (sweepGrammar H).derives_append_left (ih htl (termOut i)
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) [x]
        | none =>
          have hout : termOut i = .nonterminal .erase := by simp [termOut, idxVal, i]
          refine .head hstep1 (.head ⟨[x], ⟨[.nonterminal .erase], []⟩,
              (l.map .terminal).map (liftInnerSym H), by simp [sweepGrammar],
              by simp [hout], rfl⟩ ?_)
          simpa only [Derives, List.reduceOption, List.filterMap_cons_none, id_eq,
            List.singleton_append] using ih htl x hx
    change (sweepGrammar H).Derives [.nonterminal .start] (w_opt.reduceOption.map .terminal)
    exact (hinner.trans (hsweep w_opt
        (fun o ho => H.derives_usedTerminals hw_opt o (List.mem_map_of_mem ho))
        (.nonterminal .leftMark) (Finset.mem_insert_self _ _))).trans
      (by
        simpa only [Derives, List.cons_append, List.nil_append] using
          (sweepGrammar H).derives_append_right
            (ReflTransGen.head
              (h1 [.nonterminal .leftMark] [.nonterminal .erase] (by simp [sweepGrammar]))
              (.single (h1 [.nonterminal .erase] [] (by simp [sweepGrammar]))))
            (w_opt.reduceOption.map .terminal))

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
