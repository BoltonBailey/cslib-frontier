/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Cslib, `Cslib/Computability/Languages/ContextFreeLanguage.lean`)

public import Mathlib.Computability.ContextFreeGrammar
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.LanguageHom
import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Closure properties of context-free languages

Context-free languages are closed under images by word homomorphisms (`Language.Hom`) and under
intersection with regular languages (the Bar-Hillel–Perles–Shamir triple construction), over an
arbitrary alphabet and without requiring normal forms or eliminating `ε`-productions.

These two closure properties establish the converse ("if") direction of the
Chomsky–Schützenberger representation theorem [Autebert, Berstel and Boasson, Section 4.2,
Theorem 4.2][AutebertBerstelBoasson1997].

## Main results

* `Cslib.Language.IsContextFree.image`: the image of a context-free language under a
  `Language.Hom` (including erasing and lengthening homomorphisms) is context-free.
* `Cslib.Language.IsContextFree.inf_isRegular`: the intersection of a context-free language with a
  regular language is context-free.
* `Cslib.Language.IsContextFree.top`: the universal language over a finite alphabet is context-free.
* `Cslib.Language.IsRegular.isContextFree`: every regular language over a finite alphabet is
  context-free.
* `Cslib.Language.IsContextFree.add`, `Cslib.Language.IsContextFree.mul`,
  `Cslib.Language.IsContextFree.kstar`, `Cslib.Language.IsContextFree.map`: closure of
  context-free languages under union, concatenation, Kleene star, and letter maps
  [MateescuSalomaa1997Intro, §3.2].

## References

* [J.-M. Autebert, J. Berstel and L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
* [A. Mateescu and A. Salomaa, *Formal Languages: an Introduction and a
  Synopsis*][MateescuSalomaa1997Intro]
-/

public section

namespace Cslib.Language

open Automata Acceptor

/-! ### Closure under language homomorphisms -/

section HomImage

variable {α β N : Type*}

private def substSym (φ : _root_.Language.Hom α β) : Symbol α N → List (Symbol β N)
  | .terminal a => (φ [a]).map .terminal
  | .nonterminal A => [.nonterminal A]

private theorem flatMap_substSym_eq_append_nonterminal {φ : _root_.Language.Hom α β}
    {v : List (Symbol α N)} {p' q' : List (Symbol β N)} {A : N}
    (h : v.flatMap (substSym φ) = p' ++ [.nonterminal A] ++ q') :
    ∃ p q, v = p ++ [.nonterminal A] ++ q ∧
      p.flatMap (substSym φ) = p' ∧ q.flatMap (substSym φ) = q' := by
  induction v generalizing p' with
  | nil => simp at h
  | cons s rest ih =>
    cases s with
    | terminal a =>
      have ⟨c, hp', hc⟩ : ∃ c, p' = (φ [a]).map .terminal ++ c ∧
          rest.flatMap (substSym φ) = c ++ [.nonterminal A] ++ q' := by
        rw [List.flatMap_cons, substSym, List.append_assoc, List.singleton_append] at h
        rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨_ | ⟨_, _⟩, hpc, hc⟩
        · exact ⟨c, rfl, by simpa using hc⟩
        · exact ⟨[], by simpa using hpc.symm, by simpa using hc.symm⟩
        · have : Symbol.nonterminal A ∈ (φ [a]).map Symbol.terminal := by grind
          simp at this
      obtain ⟨p₁, q, rfl, hp₁, hq⟩ := ih hc
      exact ⟨.terminal a :: p₁, q, rfl, by simp [substSym, hp', hp₁], hq⟩
    | nonterminal B =>
      rcases p' with _ | ⟨x, p''⟩
      · simp only [List.flatMap_cons, substSym, List.singleton_append, List.nil_append,
          List.cons.injEq, Symbol.nonterminal.injEq] at h
        exact ⟨[], rest, by simp [h.1], rfl, h.2⟩
      · simp only [List.flatMap_cons, substSym, List.cons_append, List.cons.injEq] at h
        obtain ⟨p₁, q, rfl, hp₁, hq⟩ := ih h.2
        exact ⟨.nonterminal B :: p₁, q, rfl, by simp [substSym, h.1, hp₁], hq⟩

private theorem exists_map_terminal_of_flatMap_eq {φ : _root_.Language.Hom α β}
    {v : List (Symbol α N)} {w : List β} (h : v.flatMap (substSym φ) = w.map .terminal) :
    ∃ u : List α, v = u.map .terminal ∧ φ u = w := by
  induction v generalizing w with
  | nil => exact ⟨[], rfl, by simp [List.map_eq_nil_iff.mp h.symm]⟩
  | cons s rest ih =>
    rcases s with a | B
    · obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h.symm
      obtain ⟨u₂, rfl, hu₂⟩ := ih hw₂.symm
      have h1 : w₁ = φ [a] := List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hw₁
      exact ⟨a :: u₂, rfl, by rw [_root_.Language.Hom.map_cons, ← h1, hu₂]⟩
    · have hmem : Symbol.nonterminal B ∈ w.map Symbol.terminal := h ▸ by simp [substSym]
      simp at hmem

open Classical in
private noncomputable abbrev mapHomGrammar (φ : _root_.Language.Hom α β)
    (g : ContextFreeGrammar α) : ContextFreeGrammar β where
  NT := g.NT
  initial := g.initial
  rules := g.rules.image fun r => ⟨r.input, r.output.flatMap (substSym φ)⟩

private theorem derives_mapHomGrammar {φ : _root_.Language.Hom α β} {g : ContextFreeGrammar α}
    {u v : List (Symbol α g.NT)} (h : g.Derives u v) :
    (mapHomGrammar φ g).Derives (u.flatMap (substSym φ)) (v.flatMap (substSym φ)) := by
  classical
  refine Relation.ReflTransGen.lift (List.flatMap (substSym φ)) (fun _ _ ⟨r, hr, hrw⟩ => ?_) _ _ h
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  exact ⟨⟨r.input, r.output.flatMap (substSym φ)⟩, Finset.mem_image_of_mem _ hr, by
    simpa [substSym] using ContextFreeRule.rewrites_of_exists_parts
      ⟨r.input, r.output.flatMap (substSym φ)⟩ (p.flatMap (substSym φ)) (q.flatMap (substSym φ))⟩

private theorem exists_derives_of_mapHomGrammar {φ : _root_.Language.Hom α β}
    {g : ContextFreeGrammar α} {u : List (Symbol α g.NT)} {w' : List (Symbol β g.NT)}
    (h : (mapHomGrammar φ g).Derives (u.flatMap (substSym φ)) w') :
    ∃ v : List (Symbol α g.NT), g.Derives u v ∧ v.flatMap (substSym φ) = w' := by
  classical
  generalize hsrc : u.flatMap (substSym φ) = s at h
  induction h with
  | refl => exact ⟨u, .refl _, hsrc⟩
  | tail _ hp ih =>
    obtain ⟨v₁, hv₁, rfl⟩ := ih
    obtain ⟨r', hr', hrw⟩ := hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    obtain ⟨p', q', hpq, rfl⟩ := hrw.exists_parts
    obtain ⟨p, q, rfl, rfl, rfl⟩ := flatMap_substSym_eq_append_nonterminal hpq
    exact ⟨p ++ r.output ++ q,
      hv₁.trans_produces ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p q⟩, by simp⟩

/-- The image of a context-free language under a language homomorphism is context-free.
This holds for arbitrary homomorphisms, including erasing (`φ [a] = []`) and lengthening ones. -/
theorem IsContextFree.image {α β : Type*} {L : _root_.Language α}
    (hL : L.IsContextFree) (φ : _root_.Language.Hom α β) :
    (L.image φ).IsContextFree := by
  obtain ⟨g, rfl⟩ := hL
  refine ⟨mapHomGrammar φ g, _root_.Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, _root_.Language.mem_image]
  constructor
  · intro h
    obtain ⟨v, hv, hvw⟩ := exists_derives_of_mapHomGrammar (u := [.nonterminal g.initial]) h
    obtain ⟨u, rfl, rfl⟩ := exists_map_terminal_of_flatMap_eq hvw
    exact ⟨u, hv, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rw [φ.apply_eq_flatMap, List.map_flatMap]
    simpa [List.flatMap_map, substSym, Function.comp_def] using derives_mapHomGrammar (φ := φ) hu

end HomImage

/-! ### Closure under intersection with a regular language -/

section InterRegular

variable {α Q : Type*}

private def forgetSym (g : ContextFreeGrammar α) :
    Symbol α (Option (Q × g.NT × Q)) → Symbol α g.NT
  | .terminal a => .terminal a
  | .nonterminal (some (_, A, _)) => .nonterminal A
  | .nonterminal none => .nonterminal g.initial

private def ValidChain (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α} :
    Q → Q → List (Symbol α (Option (Q × g.NT × Q))) → Prop
  | p, q, [] => p = q
  | p, q, .terminal a :: rest => ValidChain dfa (dfa.tr p a) q rest
  | p, q, .nonterminal (some (p', _, q')) :: rest => p = p' ∧ ValidChain dfa q' q rest
  | _, _, .nonterminal none :: _ => False

private theorem validChain_map_terminal (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α} :
    ∀ (p q : Q) (w : List α),
      ValidChain dfa (g := g) p q (w.map .terminal) ↔ dfa.mtr p w = q
  | _, _, [] => Iff.rfl
  | p, q, a :: w => validChain_map_terminal dfa (dfa.tr p a) q w

private theorem validChain_append (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    {p q : Q} {x y : List (Symbol α (Option (Q × g.NT × Q)))} :
    ValidChain dfa p q (x ++ y) ↔ ∃ r, ValidChain dfa p r x ∧ ValidChain dfa r q y := by
  induction x generalizing p with
  | nil => simp [ValidChain]
  | cons s rest ih =>
    rcases s with a | _ | ⟨p', A, q'⟩
    · exact ih
    · simp [ValidChain]
    · simp only [List.cons_append, ValidChain, ih, exists_and_left, and_assoc]

open Classical in
private noncomputable def liftRHSs [Fintype Q] (dfa : DA.FinAcc Q α)
    {g : ContextFreeGrammar α} :
    Q → List (Symbol α g.NT) → Finset (Q × List (Symbol α (Option (Q × g.NT × Q))))
  | p, [] => {(p, [])}
  | p, .terminal a :: rest =>
      (liftRHSs dfa (dfa.tr p a) rest).image fun ⟨q, u'⟩ => (q, .terminal a :: u')
  | p, .nonterminal B :: rest =>
      Finset.univ.biUnion fun q' : Q =>
        (liftRHSs dfa q' rest).image fun ⟨q, u'⟩ =>
          (q, .nonterminal (some (p, B, q')) :: u')

private theorem mem_liftRHSs [Fintype Q] (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    {p q : Q} {rhs : List (Symbol α g.NT)} {u' : List (Symbol α (Option (Q × g.NT × Q)))} :
    (q, u') ∈ liftRHSs dfa p rhs ↔ ValidChain dfa p q u' ∧ u'.map (forgetSym g) = rhs := by
  classical
  induction rhs generalizing p q u' with
  | nil =>
    cases u' with
    | nil =>
      simp only [liftRHSs, Finset.mem_singleton, Prod.mk.injEq, ValidChain, List.map_nil, and_true]
      exact eq_comm
    | cons _ _ => simp [liftRHSs]
  | cons s rest ih =>
    rcases s with a | B <;>
      rw [liftRHSs] <;>
      rcases u' with _ | ⟨b | _ | ⟨p', C, q'⟩, t⟩ <;>
      simp [ValidChain, forgetSym, ih] <;>
      grind

open Classical in
private noncomputable abbrev prodGrammar {Q : Type} [Fintype Q] (dfa : DA.FinAcc Q α)
    (g : ContextFreeGrammar α) : ContextFreeGrammar α where
  NT := Option (Q × g.NT × Q)
  initial := none
  rules :=
    ((Finset.univ.filter fun q : Q => q ∈ dfa.accept).image fun q =>
      ⟨none, [.nonterminal (some (dfa.start, g.initial, q))]⟩) ∪
    (g.rules.biUnion fun r => Finset.univ.biUnion fun p : Q =>
      (liftRHSs dfa p r.output).image fun ⟨q, u'⟩ => ⟨some (p, r.input, q), u'⟩)

private theorem mem_prodGrammar_rules {Q : Type} [Fintype Q] {dfa : DA.FinAcc Q α}
    {g : ContextFreeGrammar α} {r' : ContextFreeRule α (Option (Q × g.NT × Q))} :
    r' ∈ (prodGrammar dfa g).rules ↔
      (∃ q ∈ dfa.accept, r' = ⟨none, [.nonterminal (some (dfa.start, g.initial, q))]⟩) ∨
      (∃ r ∈ g.rules, ∃ p q u', ValidChain dfa p q u' ∧ u'.map (forgetSym g) = r.output ∧
        r' = ⟨some (p, r.input, q), u'⟩) := by
  classical
  simp only [prodGrammar, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion, Prod.exists, mem_liftRHSs, and_assoc, eq_comm]

private theorem validChain_and_derives_of_prodGrammar {Q : Type} [Fintype Q]
    {dfa : DA.FinAcc Q α} {g : ContextFreeGrammar α} {p q : Q}
    {u v : List (Symbol α (Option (Q × g.NT × Q)))}
    (h : (prodGrammar dfa g).Derives u v) (hu : ValidChain dfa p q u) :
    ValidChain dfa p q v ∧ g.Derives (u.map (forgetSym g)) (v.map (forgetSym g)) := by
  induction h with
  | refl => exact ⟨hu, .refl _⟩
  | tail _ hp ih =>
    obtain ⟨hv, hder⟩ := ih
    obtain ⟨r', hr', hrw⟩ := hp
    obtain ⟨x, y, hxy, rfl⟩ := hrw.exists_parts
    rw [hxy, List.append_assoc] at hv
    obtain ⟨r₁, hx, hmid⟩ := (validChain_append dfa).mp hv
    rcases mem_prodGrammar_rules.mp hr' with ⟨_, _, rfl⟩ | ⟨r, hr, p₁, q₁, u', hvc, hmap, rfl⟩
    · simp [ValidChain] at hmid
    · obtain ⟨rfl, hy⟩ := hmid
      refine ⟨by
          simp only [List.append_assoc, validChain_append]
          exact ⟨r₁, hx, q₁, hvc, hy⟩,
        hder.trans_produces ⟨r, hr, ?_⟩⟩
      simpa [hxy, forgetSym, hmap] using
        ContextFreeRule.rewrites_of_exists_parts r (x.map (forgetSym g)) (y.map (forgetSym g))

private theorem exists_lift_of_derives {Q : Type} [Fintype Q] {dfa : DA.FinAcc Q α}
    {g : ContextFreeGrammar α} {p q : Q} {u : List (Symbol α g.NT)} {w : List α}
    (h : g.Derives u (w.map .terminal)) (hmtr : dfa.mtr p w = q) :
    ∃ u' : List (Symbol α (Option (Q × g.NT × Q))),
      ValidChain dfa p q u' ∧ u'.map (forgetSym g) = u ∧
      (prodGrammar dfa g).Derives u' (w.map .terminal) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨w.map .terminal, (validChain_map_terminal dfa p q w).mpr hmtr, by simp [forgetSym],
      .refl _⟩
  | head hp _ ih =>
    obtain ⟨u₁', hv₁, hmap₁, hder₁⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨x, y, rfl, hmid⟩ := hrw.exists_parts
    obtain ⟨x', rest', rfl, hx', hrest'⟩ :=
      List.map_eq_append_iff.mp (hmap₁.trans (by simpa [List.append_assoc] using hmid))
    obtain ⟨mid', y', rfl, hmid', hy'⟩ := List.map_eq_append_iff.mp hrest'
    simp only [validChain_append] at hv₁
    obtain ⟨p₁, hx, q₁, hmid_vc, hy⟩ := hv₁
    refine ⟨x' ++ [.nonterminal (some (p₁, r.input, q₁))] ++ y',
      by simp [validChain_append, ValidChain, hx, hy], by simp [forgetSym, hx', hy'],
      ContextFreeGrammar.Produces.trans_derives
        ⟨⟨some (p₁, r.input, q₁), mid'⟩,
          mem_prodGrammar_rules.mpr (.inr ⟨r, hr, p₁, q₁, mid', hmid_vc, hmid', rfl⟩),
          by simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts _ x' y'⟩
        (by simpa [List.append_assoc] using hder₁)⟩

/-- The intersection of a context-free language and a regular language is context-free
(Bar-Hillel–Perles–Shamir triple construction). Works over any alphabet without requiring
normal forms or eliminating `ε`-productions. -/
theorem IsContextFree.inf_isRegular {α : Type*} {L R : _root_.Language α}
    (hL : L.IsContextFree) (hR : R.IsRegular) :
    (L ⊓ R).IsContextFree := by
  obtain ⟨g, rfl⟩ := hL
  obtain ⟨Q, _, dfa, rfl⟩ := IsRegular.iff_dfa.mp hR
  have : Fintype Q := Fintype.ofFinite Q
  refine ⟨prodGrammar dfa g, _root_.Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
  change (_ ∨ _) ↔ w ∈ g.language ∧ dfa.mtr dfa.start w ∈ dfa.accept
  constructor
  · rintro (heq | ⟨r, hr, hinput, hder⟩)
    · cases w <;> simp at heq
    · rcases mem_prodGrammar_rules.mp hr with ⟨qf, hqf, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
      · have ⟨hvc, hgd⟩ :=
          validChain_and_derives_of_prodGrammar hder (p := dfa.start) (q := qf) ⟨rfl, rfl⟩
        exact ⟨by simpa [forgetSym, Function.comp_def] using hgd,
          (validChain_map_terminal dfa _ _ w).mp hvc ▸ hqf⟩
      · simp at hinput
  · rintro ⟨hg, hacc⟩
    obtain ⟨u', hvc, hmap, hder⟩ := exists_lift_of_derives (dfa := dfa) (p := dfa.start) hg rfl
    rcases u' with _ | ⟨_ | _ | ⟨p', A, q'⟩, _ | _⟩ <;>
      simp only [ValidChain, List.map_nil, List.map_cons, forgetSym, List.cons.injEq,
        Symbol.nonterminal.injEq, reduceCtorEq, and_true, and_false] at hvc hmap
    obtain ⟨rfl, rfl⟩ := hvc
    subst hmap
    exact .inr ⟨_, mem_prodGrammar_rules.mpr (.inl ⟨_, hacc, rfl⟩), rfl, hder⟩

end InterRegular

/-! ### Closure under union, concatenation, Kleene star, and letter maps -/

section ClosureOps

open _root_.Language (map_eq_image_lift)
open scoped Computability

variable {T T' : Type*}

open Classical in
private noncomputable abbrev combineCFG (g₁ g₂ : ContextFreeGrammar T)
    (initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)))) :
    ContextFreeGrammar T where
  NT := Option (g₁.NT ⊕ g₂.NT)
  initial := none
  rules := initRules ∪ (g₁.rules.image (ContextFreeRule.map id fun a => some (.inl a)) ∪
    g₂.rules.image (ContextFreeRule.map id fun b => some (.inr b)))

open Classical in
private theorem mem_combineCFG_rules {g₁ g₂ : ContextFreeGrammar T}
    {initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)))}
    {r : ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT))} :
    r ∈ (combineCFG g₁ g₂ initRules).rules ↔
      r ∈ initRules ∨
      (∃ r₁ ∈ g₁.rules, r₁.map id (fun a => some (.inl a)) = r) ∨
      (∃ r₂ ∈ g₂.rules, r₂.map id (fun b => some (.inr b)) = r) := by
  simp only [combineCFG, Finset.mem_union, Finset.mem_image]

private theorem mem_combineCFG_language {g₁ g₂ : ContextFreeGrammar T}
    {initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)))}
    (hinit : ∀ r ∈ initRules, r.input = none) {w : List T} :
    w ∈ (combineCFG g₁ g₂ initRules).language ↔
      ∃ r ∈ initRules, (combineCFG g₁ g₂ initRules).Derives r.output (w.map .terminal) := by
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
  constructor
  · rintro (h | ⟨r, hr, hnone, hder⟩)
    · cases w <;> simp at h
    rcases mem_combineCFG_rules.mp hr with hr | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      first | exact ⟨r, hr, hder⟩ | cases hnone
  · rintro ⟨r, hr, hder⟩
    exact .inr ⟨r, mem_combineCFG_rules.mpr (.inl hr), hinit r hr, hder⟩

private theorem combineCFG_derives_left {g₁ g₂ : ContextFreeGrammar T}
    {initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)))}
    (hinit : ∀ r ∈ initRules, r.input = none) (w : List T) :
    (combineCFG g₁ g₂ initRules).Derives [.nonterminal (some (.inl g₁.initial))]
        (w.map .terminal) ↔ w ∈ g₁.language :=
  ContextFreeGrammar.derives_map_terminal_iff_of_closed (g₁ := g₁) (u := [.nonterminal g₁.initial])
    (fun _ _ h => Sum.inl.inj (Option.some.inj h))
    (fun r hr => mem_combineCFG_rules.mpr (.inr (.inl ⟨r, hr, rfl⟩))) fun r hr _ hA => by
      rcases mem_combineCFG_rules.mp hr with hr | ⟨r₁, hr₁, rfl⟩ | ⟨_, _, rfl⟩ <;>
        first | exact ⟨r₁, hr₁, rfl⟩ | cases hA | exact absurd (hinit r hr ▸ hA) (by simp)

private theorem combineCFG_derives_right {g₁ g₂ : ContextFreeGrammar T}
    {initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)))}
    (hinit : ∀ r ∈ initRules, r.input = none) (w : List T) :
    (combineCFG g₁ g₂ initRules).Derives [.nonterminal (some (.inr g₂.initial))]
        (w.map .terminal) ↔ w ∈ g₂.language :=
  ContextFreeGrammar.derives_map_terminal_iff_of_closed (g₁ := g₂) (u := [.nonterminal g₂.initial])
    (fun _ _ h => Sum.inr.inj (Option.some.inj h))
    (fun r hr => mem_combineCFG_rules.mpr (.inr (.inr ⟨r, hr, rfl⟩))) fun r hr _ hB => by
      rcases mem_combineCFG_rules.mp hr with hr | ⟨_, _, rfl⟩ | ⟨r₂, hr₂, rfl⟩ <;>
        first | exact ⟨r₂, hr₂, rfl⟩ | cases hB | exact absurd (hinit r hr ▸ hB) (by simp)

open Classical in
/-- Context-free languages are closed under union [MateescuSalomaa1997Intro, §3.2]. -/
theorem IsContextFree.add {L₁ L₂ : _root_.Language T} (h₁ : L₁.IsContextFree)
    (h₂ : L₂.IsContextFree) : (L₁ + L₂).IsContextFree := by
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  let initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT))) :=
    {⟨none, [.nonterminal (some (.inl g₁.initial))]⟩,
      ⟨none, [.nonterminal (some (.inr g₂.initial))]⟩}
  have hinit : ∀ r ∈ initRules, r.input = none := by simp [initRules]
  refine ⟨combineCFG g₁ g₂ initRules, _root_.Language.ext fun w => ?_⟩
  simp only [mem_combineCFG_language hinit, initRules, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, combineCFG_derives_left hinit,
    combineCFG_derives_right hinit, _root_.Language.mem_add]

open Classical in
/-- Context-free languages are closed under concatenation [MateescuSalomaa1997Intro, §3.2]. -/
theorem IsContextFree.mul {L₁ L₂ : _root_.Language T} (h₁ : L₁.IsContextFree)
    (h₂ : L₂.IsContextFree) : (L₁ * L₂).IsContextFree := by
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  let initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT))) :=
    {⟨none, [.nonterminal (some (.inl g₁.initial)), .nonterminal (some (.inr g₂.initial))]⟩}
  have hinit : ∀ r ∈ initRules, r.input = none := by simp [initRules]
  refine ⟨combineCFG g₁ g₂ initRules, _root_.Language.ext fun w => ?_⟩
  rw [mem_combineCFG_language hinit, _root_.Language.mem_mul]
  simp only [initRules, Finset.mem_singleton, exists_eq_left]
  rw [← List.singleton_append, Cslib.ForMathlib.ContextFreeGrammar.derives_append_iff]
  constructor
  · rintro ⟨_, _, hx, hy, hxy⟩
    obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
    exact ⟨w₁, (combineCFG_derives_left hinit w₁).mp hx,
      w₂, (combineCFG_derives_right hinit w₂).mp hy, rfl⟩
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    exact ⟨_, _, (combineCFG_derives_left hinit w₁).mpr hw₁,
      (combineCFG_derives_right hinit w₂).mpr hw₂, List.map_append⟩

open Classical in
private noncomputable abbrev starCFG (g₀ : ContextFreeGrammar T) : ContextFreeGrammar T where
  NT := Option g₀.NT
  initial := none
  rules := {⟨none, []⟩, ⟨none, [.nonterminal (some g₀.initial), .nonterminal none]⟩} ∪
    g₀.rules.image (ContextFreeRule.map id some)

open Classical in
private theorem mem_starCFG_rules {g₀ : ContextFreeGrammar T}
    {r : ContextFreeRule T (Option g₀.NT)} :
    r ∈ (starCFG g₀).rules ↔
      r = ⟨none, []⟩ ∨
      r = ⟨none, [.nonterminal (some g₀.initial), .nonterminal none]⟩ ∨
      ∃ r₀ ∈ g₀.rules, r₀.map id some = r := by
  simp only [starCFG, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    or_assoc]

/-- Context-free languages are closed under Kleene star [MateescuSalomaa1997Intro, §3.2]. -/
theorem IsContextFree.kstar {L : _root_.Language T} (h : L.IsContextFree) : L∗.IsContextFree := by
  obtain ⟨g₀, rfl⟩ := h
  have hcomp (w : List T) :
      (starCFG g₀).Derives [.nonterminal (some g₀.initial)] (w.map .terminal) ↔
        w ∈ g₀.language :=
    ContextFreeGrammar.derives_map_terminal_iff_of_closed (g₁ := g₀)
      (u := [.nonterminal g₀.initial]) (fun _ _ => Option.some.inj)
      (fun r hr => mem_starCFG_rules.mpr (.inr (.inr ⟨r, hr, rfl⟩))) fun r hr _ hA => by
        rcases mem_starCFG_rules.mp hr with rfl | rfl | ⟨r₀, hr₀, rfl⟩ <;>
          first | exact ⟨r₀, hr₀, rfl⟩ | cases hA
  refine ⟨starCFG g₀, _root_.Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, _root_.Language.mem_kstar]
  constructor
  · intro hder
    obtain ⟨k, hk⟩ := hder.relatesInSteps
    clear hder
    induction k using Nat.strong_induction_on generalizing w with
    | _ k ih =>
      rcases k with _ | k'
      · cases w <;> simpa [starCFG] using hk.zero
      obtain ⟨_, hstep, hrest⟩ := hk.succ'
      obtain ⟨r, hr, hinit, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hstep
      rcases mem_starCFG_rules.mp hr with rfl | rfl | ⟨_, _, rfl⟩
      · exact ⟨[], List.map_eq_nil_iff.mp
          (ContextFreeGrammar.derives_map_terminal_iff (w := []).mp hrest.reflTransGen), by simp⟩
      · obtain ⟨_, _, n₁, n₂, ht₁, ht₂, hsum, heq⟩ :=
          ContextFreeGrammar.relatesInSteps_append_split (g := starCFG g₀)
            (u := [.nonterminal (some g₀.initial)]) (v := [.nonterminal none]) hrest
        obtain ⟨u₁, u₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp heq
        obtain ⟨S, rfl, hS⟩ := ih n₂ (by omega) u₂ ht₂
        exact ⟨u₁ :: S, rfl, List.forall_mem_cons.mpr ⟨(hcomp u₁).mp ht₁.reflTransGen, hS⟩⟩
      · cases hinit
  · rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => exact .single ⟨_, mem_starCFG_rules.mpr (.inl rfl), .input_output⟩
    | cons u S ih =>
      simpa [List.flatten_cons, List.map_append] using
        ContextFreeGrammar.Produces.trans_derives (g := starCFG g₀)
          ⟨_, mem_starCFG_rules.mpr (.inr (.inl rfl)), .input_output⟩
          (((hcomp u).mpr (hS u List.mem_cons_self)).append (ih fun y hy => hS y (.tail _ hy)))

/-- Context-free languages are closed under letter maps [MateescuSalomaa1997Intro, §3.2]. -/
theorem IsContextFree.map (f : T → T') {L : _root_.Language T} (h : L.IsContextFree) :
    (L.map f).IsContextFree :=
  map_eq_image_lift f L ▸ IsContextFree.image h (_root_.Language.Hom.lift fun a => [f a])

end ClosureOps

/-! ### Universal language and inclusion of regular languages -/

section TopAndRegular

open scoped Computability

/-- The universal language over a finite alphabet is context-free. -/
theorem IsContextFree.top {α : Type*} [Finite α] : (⊤ : _root_.Language α).IsContextFree := by
  let S : _root_.Language α := Set.range fun a => [a]
  have htop : (⊤ : _root_.Language α) = S∗ := by
    ext w
    refine ⟨?_, fun _ => trivial⟩
    rintro -
    exact _root_.Language.mem_kstar.mpr ⟨w.map fun a => [a],
      by induction w with | nil => rfl | cons _ _ ih =>
        rw [List.map_cons, List.flatten_cons, List.singleton_append, ← ih],
      fun _ hy => (List.mem_map.mp hy).imp fun _ h => h.2⟩
  exact htop ▸ IsContextFree.kstar (_root_.Language.IsContextFree.of_finite (Set.finite_range _))

/-- Every regular language over a finite alphabet is context-free. -/
theorem IsRegular.isContextFree {α : Type*} [Finite α] {L : _root_.Language α}
    (h : L.IsRegular) : L.IsContextFree := by
  simpa only [top_inf_eq] using IsContextFree.inf_isRegular IsContextFree.top h

end TopAndRegular

end Cslib.Language
