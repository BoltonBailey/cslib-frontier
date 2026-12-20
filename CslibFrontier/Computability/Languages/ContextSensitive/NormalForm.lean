/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.Grammar

/-!
# Equivalence of noncontracting and context-sensitive grammars

Every noncontracting (length-increasing) grammar under the `S → ε` convention generates the same
language as a context-sensitive grammar (`u A v → u w v` with `w ≠ []`, plus optional `S → ε`
with `S` absent from all right-hand sides) [Mateescu and Salomaa][MateescuSalomaa1997].

The translation proceeds in four elementary stages, each preserving the generated language:

1. **Start-symbol isolation (`freshInitial`)**: introduce a fresh start nonterminal `none` that
   never appears on any right-hand side and appears on a left-hand side only in `[none] → [some S]`
   and (when `[] ∈ G.language`) `[none] → []`.
2. **Terminal isolation (`isolateTerminals`)**: replace every terminal appearing in any rule by a
   fresh wrapper nonterminal `wrap a` with rule `wrap a → a`, so all left-hand sides of length at
   least `2` consist solely of nonterminals.
3. **Left-hand-side length reduction (`splitOneGrammar` / `exists_lhs_le_two`)**: repeatedly split
   a rule `X₁ X₂ rest → Y₁ Y₂ rhsRest` (`rest ≠ []`) into three rules using fresh nonterminals
   `A, B, C` (`X₁ X₂ → A B`, `B rest → C rhsRest`, `A C → Y₁ Y₂`), reducing every left-hand side to
   length at most `2`.
4. **Context-sensitive compilation (`twoSymbolToCS`)**: compile each binary rule
   `A B → y₀ yRest` (`yRest ≠ []`) into five context-sensitive rules using three fresh nonterminals
   `P₁, P₂, Q₁` (`A B → P₁ B`, `P₁ B → P₁ P₂`, `P₁ P₂ → Q₁ P₂`, `Q₁ P₂ → Q₁ yRest`, `Q₁ → y₀`).

## Main results

* `Cslib.Language.PhraseStructureGrammar.IsNoncontracting.exists_contextSensitive`: every
  noncontracting grammar has an equivalent context-sensitive grammar.
* `Cslib.Language.isNoncontracting_iff_isContextSensitive`: a language is noncontracting if and
  only if it is context-sensitive.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Handbook of Formal Languages, Vol. 1, Ch. 4][MateescuSalomaa1997]
-/

public section

namespace Cslib.Language

open Cslib.PostCorrespondence Relation Cslib.ForMathlib.Symbol

namespace PhraseStructureGrammar

variable {T : Type*}

private theorem notMem_map_mapNT_some {N : Type*} (u : List (Symbol T N)) :
    Symbol.nonterminal (none : Option N) ∉ u.map (mapNT Option.some) := by
  intro hmem
  obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
  exact nonterminal_notMem_range_mapNT (by simp) ⟨x, hx⟩

/-! ### Stage 1: Isolate the start symbol -/

/-- A noncontracting grammar in start-isolated form: `initial` never appears on any right-hand side
and never appears in any rule of left-hand-side length at least `2`, and every non-`ε` rule has
`|top| ≤ |bottom|`. -/
private structure StartIsolated (G : PhraseStructureGrammar T) : Prop where
  nc : G.IsNoncontracting
  noInitRhs : ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom
  noInitLong : ∀ d ∈ G.rules, 2 ≤ d.top.length → Symbol.nonterminal G.initial ∉ d.top

open Classical in
@[reducible] private noncomputable def freshInitial (G : PhraseStructureGrammar T) :
    PhraseStructureGrammar T :=
  let kept := (G.rules.filter fun d => d.top.length ≤ d.bottom.length).image
    (Domino.map (mapNT Option.some))
  let startRule : Domino (Symbol T (Option G.NT)) :=
    ⟨[.nonterminal none], [.nonterminal (some G.initial)]⟩
  let epsRules : Finset (Domino (Symbol T (Option G.NT))) :=
    if ⟨[.nonterminal G.initial], []⟩ ∈ G.rules then {⟨[.nonterminal none], []⟩} else ∅
  { NT := Option G.NT
    initial := none
    rules := epsRules ∪ insert startRule kept
    hasNonterminal := by
      intro d hd
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        epsRules, startRule, kept] at hd
      rcases hd with heps | rfl | ⟨d₀, ⟨hd₀, _⟩, rfl⟩
      · split_ifs at heps with h
        · rw [Finset.mem_singleton.mp heps]
          exact ⟨none, by simp⟩
        · simp at heps
      · exact ⟨none, by simp⟩
      · obtain ⟨n, hn⟩ := G.hasNonterminal d₀ hd₀
        exact ⟨some n, List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩⟩ }

private theorem mem_freshInitial_rules {G : PhraseStructureGrammar T}
    {d : Domino (Symbol T (Option G.NT))} :
    d ∈ (freshInitial G).rules ↔
      (d = ⟨[.nonterminal none], []⟩ ∧ ⟨[.nonterminal G.initial], []⟩ ∈ G.rules) ∨
      d = ⟨[.nonterminal none], [.nonterminal (some G.initial)]⟩ ∨
      ∃ d₀ ∈ G.rules, d₀.top.length ≤ d₀.bottom.length ∧
        d₀.map (mapNT Option.some) = d := by
  unfold freshInitial
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (heps | rfl | ⟨d₀, ⟨hd₀, hlen⟩, rfl⟩)
    · split_ifs at heps with h
      · exact Or.inl ⟨Finset.mem_singleton.mp heps, h⟩
      · simp at heps
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨d₀, hd₀, hlen, rfl⟩)
  · rintro (⟨rfl, h⟩ | rfl | ⟨d₀, hd₀, hlen, rfl⟩)
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨d₀, ⟨hd₀, hlen⟩, rfl⟩)

private theorem freshInitial_startIsolated (G : PhraseStructureGrammar T) :
    StartIsolated (freshInitial G) := by
  have hnoRhs : ∀ d ∈ (freshInitial G).rules,
      Symbol.nonterminal (freshInitial G).initial ∉ d.bottom := by
    intro d hd
    rcases mem_freshInitial_rules.mp hd with ⟨rfl, _⟩ | rfl | ⟨d₀, -, -, rfl⟩
    · simp
    · simp [freshInitial]
    · exact notMem_map_mapNT_some d₀.bottom
  refine ⟨⟨?_, fun _ => hnoRhs⟩, hnoRhs, ?_⟩
  · intro d hd
    rcases mem_freshInitial_rules.mp hd with ⟨rfl, _⟩ | rfl | ⟨d₀, -, hlen, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl le_rfl
    · exact Or.inl (by simpa [Domino.map] using hlen)
  · intro d hd hlen
    rcases mem_freshInitial_rules.mp hd with ⟨rfl, _⟩ | rfl | ⟨d₀, -, -, rfl⟩
    · simp at hlen
    · simp at hlen
    · exact notMem_map_mapNT_some d₀.top

private theorem freshInitial_language {G : PhraseStructureGrammar T} (hG : G.IsNoncontracting) :
    (freshInitial G).language = G.language := by
  have hSI := freshInitial_startIsolated G
  ext w
  cases w with
  | nil =>
    rw [hSI.nc.mem_language_nil_iff, hG.mem_language_nil_iff]
    constructor
    · intro hd
      rcases mem_freshInitial_rules.mp hd with ⟨_, h⟩ | hstart | ⟨d₀, -, -, hd₀⟩
      · exact h
      · cases hstart
      · have htop : d₀.top.map (mapNT Option.some) = [.nonterminal none] :=
          congrArg Domino.top hd₀
        exact absurd (by rw [htop]; simp) (notMem_map_mapNT_some d₀.top)
    · intro h
      exact mem_freshInitial_rules.mpr (Or.inl ⟨rfl, h⟩)
  | cons a rest =>
    set w := a :: rest
    have hinj := mapNT_injective (T := T) (Option.some_injective G.NT)
    constructor
    · intro hder
      have hnc := hSI.nc.derives_noncontracting_of_ne_nil (by simp [w]) hder
      rcases ReflTransGen.cases_head hnc with hnil | ⟨u, hstep, hrest⟩
      · have : Symbol.nonterminal (freshInitial G).initial ∈ w.map Symbol.terminal := by
          rw [← hnil]; simp
        obtain ⟨_, -, hb⟩ := List.mem_map.mp this
        cases hb
      · obtain ⟨p, d, s, ⟨hd, hlen⟩, heq, rfl⟩ := hstep
        obtain ⟨_, hn⟩ := (freshInitial G).hasNonterminal d hd
        have hpos := List.length_pos_of_mem hn
        have hle := congrArg List.length heq
        simp only [List.length_singleton, List.length_append] at hle
        have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
        have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
        subst hp hs
        simp only [List.nil_append, List.append_nil] at heq hrest
        have hdbot : d.bottom = [.nonterminal (some G.initial)] := by
          rcases mem_freshInitial_rules.mp hd with ⟨rfl, _⟩ | rfl | ⟨d₀, -, -, rfl⟩
          · simp at hlen
          · rfl
          · have htop : d₀.top.map (mapNT Option.some) = [.nonterminal none] := heq.symm
            exact absurd (by rw [htop]; simp) (notMem_map_mapNT_some d₀.top)
        rw [hdbot] at hrest
        have hlift : ∀ u v, ReflTransGen (freshInitial G).ProducesNoncontracting
            (u.map (mapNT Option.some)) v →
            ∃ v₀, v = v₀.map (mapNT Option.some) ∧ G.Derives u v₀ := by
          intro u v h
          induction h with
          | refl => exact ⟨u, rfl, .refl⟩
          | @tail b c _ hs' ih =>
            obtain ⟨u₀, rfl, hder₀⟩ := ih
            obtain ⟨d', ⟨hd', _⟩, hrew⟩ := rewrites_iff_exists_domino.mp hs'
            rcases mem_freshInitial_rules.mp hd' with ⟨rfl, _⟩ | rfl | ⟨d₀, hd₀, _, rfl⟩
            · obtain ⟨p', s', htop', -⟩ := hrew
              exact absurd (by rw [htop']; simp) (notMem_map_mapNT_some u₀)
            · obtain ⟨p', s', htop', -⟩ := hrew
              exact absurd (by rw [htop']; simp) (notMem_map_mapNT_some u₀)
            · obtain ⟨v₀, hv₀, rfl⟩ := (Domino.rewrites_map_iff hinj).mp hrew
              exact ⟨v₀, rfl, hder₀.tail (rewrites_iff_exists_domino.mpr ⟨d₀, hd₀, hv₀⟩)⟩
        obtain ⟨v₀, hv₀, hder₀⟩ := hlift [.nonterminal G.initial] (w.map Symbol.terminal) hrest
        rw [← map_mapNT_terminal Option.some] at hv₀
        have hv : v₀ = w.map Symbol.terminal := (List.map_injective_iff.mpr hinj hv₀).symm
        change G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)
        rwa [← hv]
    · intro hder
      have hnc := hG.derives_noncontracting_of_ne_nil (by simp [w]) hder
      have hstart : (freshInitial G).Produces [.nonterminal none] [.nonterminal (some G.initial)] :=
        ⟨[], ⟨[.nonterminal none], [.nonterminal (some G.initial)]⟩, [],
          mem_freshInitial_rules.mpr (Or.inr (Or.inl rfl)), rfl, rfl⟩
      have hbody : (freshInitial G).Derives [.nonterminal (some G.initial)]
          ((w.map Symbol.terminal).map (mapNT Option.some)) := by
        refine ReflTransGen.lift (List.map (mapNT Option.some)) (fun _ _ h => ?_) _ _ hnc
        obtain ⟨d, ⟨hd, hlen⟩, hrew⟩ := rewrites_iff_exists_domino.mp h
        exact rewrites_iff_exists_domino.mpr ⟨d.map (mapNT Option.some),
          mem_freshInitial_rules.mpr (Or.inr (Or.inr ⟨d, hd, hlen, rfl⟩)),
          hrew.map (mapNT Option.some)⟩
      have hfull := ReflTransGen.head hstart hbody
      rw [map_mapNT_terminal Option.some] at hfull
      exact hfull

/-! ### Stage 2: Isolate terminals from left-hand sides of length `≥ 2` -/

private def symTerminals {N : Type*} : Symbol T N → List T
  | .terminal a => [a]
  | .nonterminal _ => []

private noncomputable def usedTerminals (G : PhraseStructureGrammar T) : List T :=
  G.rules.toList.flatMap fun d => d.top.flatMap symTerminals ++ d.bottom.flatMap symTerminals

private theorem mem_usedTerminals_of_top {G : PhraseStructureGrammar T}
    {d : Domino (Symbol T G.NT)} (hd : d ∈ G.rules) {a : T}
    (ha : Symbol.terminal a ∈ d.top) : a ∈ usedTerminals G :=
  List.mem_flatMap.mpr ⟨d, Finset.mem_toList.mpr hd, List.mem_append_left _
    (List.mem_flatMap.mpr ⟨.terminal a, ha, by simp [symTerminals]⟩)⟩

private theorem mem_usedTerminals_of_bottom {G : PhraseStructureGrammar T}
    {d : Domino (Symbol T G.NT)} (hd : d ∈ G.rules) {a : T}
    (ha : Symbol.terminal a ∈ d.bottom) : a ∈ usedTerminals G :=
  List.mem_flatMap.mpr ⟨d, Finset.mem_toList.mpr hd, List.mem_append_right _
    (List.mem_flatMap.mpr ⟨.terminal a, ha, by simp [symTerminals]⟩)⟩

private noncomputable def termIdx (G : PhraseStructureGrammar T) (a : T)
    (ha : a ∈ usedTerminals G) : Fin (usedTerminals G).length :=
  Classical.choose (List.mem_iff_get.mp ha)

private theorem get_termIdx (G : PhraseStructureGrammar T) {a : T}
    (ha : a ∈ usedTerminals G) : (usedTerminals G)[(termIdx G a ha).val] = a :=
  Classical.choose_spec (List.mem_iff_get.mp ha)

private noncomputable def wrapSym (G : PhraseStructureGrammar T) :
    (s : Symbol T G.NT) → (∀ a, s = .terminal a → a ∈ usedTerminals G) →
      Symbol T (G.NT ⊕ Fin (usedTerminals G).length)
  | .terminal a, h => .nonterminal (.inr (termIdx G a (h a rfl)))
  | .nonterminal n, _ => .nonterminal (.inl n)

private noncomputable def wrapList (G : PhraseStructureGrammar T) (xs : List (Symbol T G.NT))
    (h : ∀ a, Symbol.terminal a ∈ xs → a ∈ usedTerminals G) :
    List (Symbol T (G.NT ⊕ Fin (usedTerminals G).length)) :=
  xs.attach.map fun ⟨s, hs⟩ => wrapSym G s fun a ha => h a (ha ▸ hs)

private theorem length_wrapList (G : PhraseStructureGrammar T) (xs : List (Symbol T G.NT))
    (h : ∀ a, Symbol.terminal a ∈ xs → a ∈ usedTerminals G) :
    (wrapList G xs h).length = xs.length := by
  simp [wrapList]

private noncomputable def eraseWrap (G : PhraseStructureGrammar T) :
    Symbol T (G.NT ⊕ Fin (usedTerminals G).length) → Symbol T G.NT
  | .terminal a => .terminal a
  | .nonterminal (.inl n) => .nonterminal n
  | .nonterminal (.inr i) => .terminal (usedTerminals G)[i]

private theorem map_eraseWrap_wrapList (G : PhraseStructureGrammar T) (xs : List (Symbol T G.NT))
    (h : ∀ a, Symbol.terminal a ∈ xs → a ∈ usedTerminals G) :
    (wrapList G xs h).map (eraseWrap G) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [wrapList, List.attach_cons, List.map_cons, List.map_map]
    congr 1
    · cases x with
      | terminal a => simp [wrapSym, eraseWrap, get_termIdx]
      | nonterminal n => rfl
    · exact by
        simpa only [wrapList, List.map_map, Function.comp_def] using
          ih fun a ha => h a (List.mem_cons_of_mem _ ha)

private theorem wrapList_cons (G : PhraseStructureGrammar T) (x : Symbol T G.NT)
    (xs : List (Symbol T G.NT)) (h : ∀ a, Symbol.terminal a ∈ x :: xs → a ∈ usedTerminals G) :
    wrapList G (x :: xs) h =
      wrapSym G x (fun a ha => h a (by simp [ha])) ::
      wrapList G xs (fun a ha => h a (List.mem_cons_of_mem _ ha)) := by
  simp only [wrapList, List.attach_cons, List.map_cons, List.map_map]
  rfl

private theorem wrapList_append (G : PhraseStructureGrammar T) (xs ys : List (Symbol T G.NT))
    (hx : ∀ a, Symbol.terminal a ∈ xs → a ∈ usedTerminals G)
    (hy : ∀ a, Symbol.terminal a ∈ ys → a ∈ usedTerminals G)
    (hxy : ∀ a, Symbol.terminal a ∈ xs ++ ys → a ∈ usedTerminals G) :
    wrapList G (xs ++ ys) hxy = wrapList G xs hx ++ wrapList G ys hy := by
  induction xs with
  | nil => rfl
  | cons x xs ihxs =>
    simp only [wrapList, List.cons_append, List.attach_cons, List.map_cons, List.map_map]
    congr 1
    exact ihxs (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      (fun a ha => hxy a (List.mem_cons_of_mem _ ha))

open Classical in
@[reducible] private noncomputable def isolateTerminals (G : PhraseStructureGrammar T) :
    PhraseStructureGrammar T :=
  { NT := G.NT ⊕ Fin (usedTerminals G).length
    initial := .inl G.initial
    rules :=
      (G.rules.attach.image fun ⟨d, hd⟩ =>
        ⟨wrapList G d.top fun _ ha => mem_usedTerminals_of_top hd ha,
         wrapList G d.bottom fun _ ha => mem_usedTerminals_of_bottom hd ha⟩) ∪
      (Finset.univ.image fun i : Fin (usedTerminals G).length =>
        Domino.mk [.nonterminal (.inr i)] [.terminal (usedTerminals G)[i]])
    hasNonterminal := by
      intro d hd
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, Finset.mem_univ,
        true_and, Subtype.exists] at hd
      rcases hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
      · obtain ⟨n, hn⟩ := G.hasNonterminal d₀ hd₀
        refine ⟨.inl n, ?_⟩
        simp only [wrapList, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨.nonterminal n, hn, rfl⟩
      · exact ⟨.inr i, List.mem_singleton_self _⟩ }

private theorem mem_isolateTerminals_rules {G : PhraseStructureGrammar T}
    {d : Domino (Symbol T (G.NT ⊕ Fin (usedTerminals G).length))} :
    d ∈ (isolateTerminals G).rules ↔
      (∃ (d₀ : Domino (Symbol T G.NT)) (hd₀ : d₀ ∈ G.rules),
        ⟨wrapList G d₀.top fun _ ha => mem_usedTerminals_of_top hd₀ ha,
         wrapList G d₀.bottom fun _ ha => mem_usedTerminals_of_bottom hd₀ ha⟩ = d) ∨
      ∃ i : Fin (usedTerminals G).length,
        ⟨[.nonterminal (.inr i)], [.terminal (usedTerminals G)[i]]⟩ = d := by
  unfold isolateTerminals
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, Finset.mem_univ,
    true_and, Subtype.exists]

/-- A start-isolated grammar whose length-`≥ 2` left-hand sides contain only nonterminals. -/
private structure TermIsolated (G : PhraseStructureGrammar T) : Prop extends StartIsolated G where
  ntOnlyLong : ∀ d ∈ G.rules, 2 ≤ d.top.length → ∀ x ∈ d.top, ∃ n, x = Symbol.nonterminal n

private theorem isolateTerminals_termIsolated {G : PhraseStructureGrammar T}
    (hG : StartIsolated G) : TermIsolated (isolateTerminals G) := by
  have hnoRhs : ∀ d ∈ (isolateTerminals G).rules,
      Symbol.nonterminal (.inl G.initial) ∉ d.bottom := by
    intro d hd
    rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · intro hmem
      simp only [wrapList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨s, hs, hsEq⟩ := hmem
      cases s with
      | terminal _ => cases hsEq
      | nonterminal n =>
        simp only [wrapSym, Symbol.nonterminal.injEq, Sum.inl.injEq] at hsEq
        exact hG.noInitRhs d₀ hd₀ (hsEq ▸ hs)
    · simp
  refine ⟨⟨⟨?_, fun _ => hnoRhs⟩, hnoRhs, ?_⟩, ?_⟩
  · intro d hd
    rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · rcases hG.nc.1 d₀ hd₀ with hlen | ⟨htop, hbot⟩
      · exact Or.inl (by simpa [length_wrapList] using hlen)
      · right
        cases d₀ with
        | mk t b =>
          dsimp only at htop hbot
          subst htop hbot
          exact ⟨rfl, rfl⟩
    · exact Or.inl le_rfl
  · intro d hd hlen hmem
    rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · rw [length_wrapList] at hlen
      simp only [wrapList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨s, hs, hsEq⟩ := hmem
      cases s with
      | terminal _ => cases hsEq
      | nonterminal n =>
        simp only [wrapSym, Symbol.nonterminal.injEq, Sum.inl.injEq] at hsEq
        exact hG.noInitLong d₀ hd₀ hlen (hsEq ▸ hs)
    · simp at hlen
  · intro d hd hlen x hx
    rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · simp only [wrapList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
      obtain ⟨s, -, rfl⟩ := hx
      cases s with
      | terminal a => exact ⟨.inr _, rfl⟩
      | nonterminal n => exact ⟨.inl n, rfl⟩
    · simp at hlen

private theorem isolateTerminals_language (G : PhraseStructureGrammar T) :
    (isolateTerminals G).language = G.language := by
  ext w
  constructor
  · intro hder
    have hmap : ∀ u v, (isolateTerminals G).Derives u v →
        G.Derives (u.map (eraseWrap G)) (v.map (eraseWrap G)) := by
      intro u v h
      induction h with
      | refl => exact .refl
      | @tail _ _ _ hstep ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
        · exact ih.tail ⟨p.map (eraseWrap G), d₀, s.map (eraseWrap G), hd₀,
            by simp [map_eraseWrap_wrapList], by simp [map_eraseWrap_wrapList]⟩
        · simpa [eraseWrap] using ih
    have hw : (w.map Symbol.terminal).map (eraseWrap G) = w.map Symbol.terminal := by
      simp [eraseWrap]
    change G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)
    simpa [isolateTerminals, eraseWrap, hw] using hmap _ _ hder
  · intro hder
    have hterms : ∀ u, G.Derives [.nonterminal G.initial] u →
        ∀ a, Symbol.terminal a ∈ u → a ∈ usedTerminals G := by
      intro u hu
      induction hu with
      | refl => intro _ ha; simp at ha
      | @tail _ _ _ hstep ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (hp | hbot) | hs
        · exact ih a (by simp [hp])
        · exact mem_usedTerminals_of_bottom hd hbot
        · exact ih a (by simp [hs])
    have hlift : ∀ u (hu : ∀ a, Symbol.terminal a ∈ u → a ∈ usedTerminals G),
        G.Derives [.nonterminal G.initial] u →
        (isolateTerminals G).Derives [.nonterminal (.inl G.initial)] (wrapList G u hu) := by
      intro u hu h
      induction h with
      | refl => exact .refl
      | @tail _ _ hprev hstep ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        have hb := hterms _ hprev
        have hp : ∀ a, Symbol.terminal a ∈ p → a ∈ usedTerminals G :=
          fun a ha => hb a (by simp [ha])
        have hs : ∀ a, Symbol.terminal a ∈ s → a ∈ usedTerminals G :=
          fun a ha => hb a (by simp [ha])
        have hpt : ∀ a, Symbol.terminal a ∈ p ++ d.top → a ∈ usedTerminals G :=
          fun a ha => hb a (List.mem_append_left _ ha)
        have hpb : ∀ a, Symbol.terminal a ∈ p ++ d.bottom → a ∈ usedTerminals G :=
          fun a ha => hu a (List.mem_append_left _ ha)
        refine (ih hb).tail ⟨wrapList G p hp,
          ⟨wrapList G d.top fun _ ha => mem_usedTerminals_of_top hd ha,
           wrapList G d.bottom fun _ ha => mem_usedTerminals_of_bottom hd ha⟩,
          wrapList G s hs, mem_isolateTerminals_rules.mpr (Or.inl ⟨d, hd, rfl⟩), ?_, ?_⟩
        · rw [wrapList_append G (p ++ d.top) s hpt hs hb,
            wrapList_append G p d.top hp (fun _ ha => mem_usedTerminals_of_top hd ha) hpt]
        · rw [wrapList_append G (p ++ d.bottom) s hpb hs hu,
            wrapList_append G p d.bottom hp (fun _ ha => mem_usedTerminals_of_bottom hd ha) hpb]
    have hwTerms := hterms _ hder
    refine (hlift _ hwTerms hder).trans ?_
    have hunwrap : ∀ (v : List T) (hv : ∀ a, Symbol.terminal a ∈ v.map Symbol.terminal →
        a ∈ usedTerminals G),
        (isolateTerminals G).Derives (wrapList G (v.map Symbol.terminal) hv)
          (v.map Symbol.terminal) := by
      intro v hv
      induction v with
      | nil => exact .refl
      | cons a v ih =>
        have ha : a ∈ usedTerminals G := hv a (by simp)
        have hv' : ∀ b, Symbol.terminal b ∈ v.map Symbol.terminal → b ∈ usedTerminals G :=
          fun b hb => hv b (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hb)
        have hv1 : ∀ b, Symbol.terminal b ∈ .terminal a :: v.map Symbol.terminal →
            b ∈ usedTerminals G := fun b hb => by
          simpa only [List.map_cons] using hv b (by simpa only [List.map_cons] using hb)
        have hcons : wrapList G ((a :: v).map Symbol.terminal) hv =
            .nonterminal (.inr (termIdx G a ha)) :: wrapList G (v.map Symbol.terminal) hv' := by
          change wrapList G (.terminal a :: v.map Symbol.terminal) hv1 = _
          rw [wrapList_cons]; rfl
        rw [hcons, List.map_cons]
        have h1 : (isolateTerminals G).Produces
            (.nonterminal (.inr (termIdx G a ha)) :: wrapList G (v.map Symbol.terminal) hv')
            (.terminal a :: wrapList G (v.map Symbol.terminal) hv') :=
          ⟨[], ⟨[.nonterminal (.inr (termIdx G a ha))], [.terminal a]⟩,
            wrapList G (v.map Symbol.terminal) hv',
            mem_isolateTerminals_rules.mpr (Or.inr ⟨termIdx G a ha, by simp [get_termIdx]⟩),
            rfl, rfl⟩
        exact ReflTransGen.head h1 (reflTransGen_rewrites_append_left (ih hv') [.terminal a])
    exact hunwrap w hwTerms

/-! ### Stage 3: Reduce left-hand-side lengths to at most `2` -/

private def lhsExcess (G : PhraseStructureGrammar T) : ℕ :=
  G.rules.sum fun d => d.top.length - 2

private inductive SplitBlock (T N : Type*) where
  | orig (s : Symbol T N)
  | pairAB
  | pairAC

private def decodeSplitBlock {N : Type*} : SplitBlock T N → List (Symbol T (N ⊕ Fin 3))
  | .orig s => [mapNT Sum.inl s]
  | .pairAB => [.nonterminal (.inr 0), .nonterminal (.inr 1)]
  | .pairAC => [.nonterminal (.inr 0), .nonterminal (.inr 2)]

private def evalSplitBlock {N : Type*} (x₁ x₂ y₁ y₂ : Symbol T N) :
    SplitBlock T N → List (Symbol T N)
  | .orig s => [s]
  | .pairAB => [x₁, x₂]
  | .pairAC => [y₁, y₂]

private theorem flatMap_decodeSplitBlock_map_orig {N : Type*} (u : List (Symbol T N)) :
    (u.map SplitBlock.orig).flatMap decodeSplitBlock = u.map (mapNT Sum.inl) := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [decodeSplitBlock, ih]

private theorem flatMap_evalSplitBlock_map_orig {N : Type*} (x₁ x₂ y₁ y₂ : Symbol T N)
    (u : List (Symbol T N)) :
    (u.map SplitBlock.orig).flatMap (evalSplitBlock x₁ x₂ y₁ y₂) = u := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [evalSplitBlock, ih]

private theorem splitBlocks_eq_append {N : Type*}
    {bs : List (SplitBlock T N)} {p rest : List (Symbol T (N ⊕ Fin 3))}
    (heq : bs.flatMap decodeSplitBlock = p ++ rest) :
    (∃ b₁ b₂, bs = b₁ ++ b₂ ∧ p = b₁.flatMap decodeSplitBlock ∧
      rest = b₂.flatMap decodeSplitBlock) ∨
    (∃ b₁ b₂, bs = b₁ ++ .pairAB :: b₂ ∧
      p = b₁.flatMap decodeSplitBlock ++ [.nonterminal (.inr 0)] ∧
      rest = .nonterminal (.inr 1) :: b₂.flatMap decodeSplitBlock) ∨
    (∃ b₁ b₂, bs = b₁ ++ .pairAC :: b₂ ∧
      p = b₁.flatMap decodeSplitBlock ++ [.nonterminal (.inr 0)] ∧
      rest = .nonterminal (.inr 2) :: b₂.flatMap decodeSplitBlock) := by
  induction bs generalizing p with
  | nil =>
    simp only [List.flatMap_nil] at heq
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp heq.symm
    exact Or.inl ⟨[], [], rfl, rfl, rfl⟩
  | cons b bs ih =>
    cases p with
    | nil => exact Or.inl ⟨[], b :: bs, rfl, rfl, heq.symm⟩
    | cons p₀ ps =>
      cases b with
      | orig x =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
          List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        rcases ih hrest with ⟨b₁, b₂, rfl, rfl, rfl⟩ | ⟨b₁, b₂, rfl, rfl, rfl⟩ |
            ⟨b₁, b₂, rfl, rfl, rfl⟩
        · exact Or.inl ⟨.orig x :: b₁, b₂, rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨.orig x :: b₁, b₂, rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨.orig x :: b₁, b₂, rfl, rfl, rfl⟩)
      | pairAB =>
        cases ps with
        | nil =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          exact Or.inr (Or.inl ⟨[], bs, rfl, by simp [heq.1], heq.2.symm⟩)
        | cons p₁ ps' =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          obtain ⟨rfl, rfl, hrest⟩ := heq
          rcases ih hrest with ⟨b₁, b₂, rfl, rfl, rfl⟩ | ⟨b₁, b₂, rfl, rfl, rfl⟩ |
              ⟨b₁, b₂, rfl, rfl, rfl⟩
          · exact Or.inl ⟨.pairAB :: b₁, b₂, rfl, rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨.pairAB :: b₁, b₂, rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨.pairAB :: b₁, b₂, rfl, rfl, rfl⟩)
      | pairAC =>
        cases ps with
        | nil =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          exact Or.inr (Or.inr ⟨[], bs, rfl, by simp [heq.1], heq.2.symm⟩)
        | cons p₁ ps' =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          obtain ⟨rfl, rfl, hrest⟩ := heq
          rcases ih hrest with ⟨b₁, b₂, rfl, rfl, rfl⟩ | ⟨b₁, b₂, rfl, rfl, rfl⟩ |
              ⟨b₁, b₂, rfl, rfl, rfl⟩
          · exact Or.inl ⟨.pairAC :: b₁, b₂, rfl, rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨.pairAC :: b₁, b₂, rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨.pairAC :: b₁, b₂, rfl, rfl, rfl⟩)

private theorem splitBlocks_of_eq_map_append {N : Type*}
    {bs : List (SplitBlock T N)} {u : List (Symbol T N)} {s : List (Symbol T (N ⊕ Fin 3))}
    (heq : bs.flatMap decodeSplitBlock = u.map (mapNT Sum.inl) ++ s) :
    ∃ b₂, bs = u.map SplitBlock.orig ++ b₂ ∧ s = b₂.flatMap decodeSplitBlock := by
  induction u generalizing bs with
  | nil => exact ⟨bs, rfl, heq.symm⟩
  | cons u₀ us ih =>
    cases bs with
    | nil => simp at heq
    | cons b bs =>
      cases b with
      | orig x =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
          List.map_cons, List.cons.injEq] at heq
        obtain ⟨hx, hrest⟩ := heq
        obtain ⟨b₂, rfl, hs⟩ := ih hrest
        exact ⟨b₂, by rw [mapNT_injective Sum.inl_injective hx]; rfl, hs⟩
      | pairAB | pairAC =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.map_cons,
          List.cons.injEq] at heq
        cases u₀ <;> simp [mapNT] at heq

private theorem splitBlocks_of_eq_append_map {N : Type*}
    {bs : List (SplitBlock T N)} {p s : List (Symbol T (N ⊕ Fin 3))} {u : List (Symbol T N)}
    (hu : u ≠ [])
    (heq : bs.flatMap decodeSplitBlock = p ++ u.map (mapNT Sum.inl) ++ s) :
    ∃ b₁ b₂, bs = b₁ ++ u.map SplitBlock.orig ++ b₂ ∧
      p = b₁.flatMap decodeSplitBlock ∧ s = b₂.flatMap decodeSplitBlock := by
  rw [List.append_assoc] at heq
  rcases splitBlocks_eq_append heq with ⟨b₁, b₂, rfl, rfl, hrest⟩ |
      ⟨b₁, b₂, -, -, hrest⟩ | ⟨b₁, b₂, -, -, hrest⟩
  · obtain ⟨b₂', rfl, rfl⟩ := splitBlocks_of_eq_map_append hrest.symm
    exact ⟨b₁, b₂', by simp [List.append_assoc], rfl, rfl⟩
  all_goals
    rcases u with _ | ⟨u₀, _⟩
    · exact absurd rfl hu
    · cases u₀ <;> simp [mapNT] at hrest

private theorem splitBlocks_of_eq_append_B {N : Type*}
    {bs : List (SplitBlock T N)} {p s : List (Symbol T (N ⊕ Fin 3))} {u : List (Symbol T N)}
    (heq : bs.flatMap decodeSplitBlock =
      p ++ (.nonterminal (.inr 1) :: u.map (mapNT Sum.inl)) ++ s) :
    ∃ b₁ b₂, bs = b₁ ++ .pairAB :: u.map SplitBlock.orig ++ b₂ ∧
      p = b₁.flatMap decodeSplitBlock ++ [.nonterminal (.inr 0)] ∧
      s = b₂.flatMap decodeSplitBlock := by
  rw [List.append_assoc] at heq
  rcases splitBlocks_eq_append heq with ⟨b₁, b₂, -, -, hrest⟩ |
      ⟨b₁, b₂, rfl, rfl, hrest⟩ | ⟨b₁, b₂, -, -, hrest⟩
  · cases b₂ with
    | nil => simp at hrest
    | cons b _ =>
      cases b with
      | orig x => cases x <;> simp [decodeSplitBlock, mapNT] at hrest
      | pairAB | pairAC => simp [decodeSplitBlock] at hrest
  · simp only [List.cons_append, List.cons.injEq, true_and] at hrest
    obtain ⟨b₂', rfl, rfl⟩ := splitBlocks_of_eq_map_append hrest.symm
    exact ⟨b₁, b₂', by simp [List.append_assoc], rfl, rfl⟩
  · simp at hrest

private theorem splitBlocks_of_eq_append_AC {N : Type*}
    {bs : List (SplitBlock T N)} {p s : List (Symbol T (N ⊕ Fin 3))}
    (heq : bs.flatMap decodeSplitBlock =
      p ++ [.nonterminal (.inr 0), .nonterminal (.inr 2)] ++ s) :
    ∃ b₁ b₂, bs = b₁ ++ [.pairAC] ++ b₂ ∧
      p = b₁.flatMap decodeSplitBlock ∧ s = b₂.flatMap decodeSplitBlock := by
  rw [List.append_assoc] at heq
  rcases splitBlocks_eq_append heq with ⟨b₁, b₂, rfl, rfl, hrest⟩ |
      ⟨b₁, b₂, -, -, hrest⟩ | ⟨b₁, b₂, -, -, hrest⟩
  · cases b₂ with
    | nil => simp at hrest
    | cons b bs' =>
      cases b with
      | orig x => cases x <;> simp [decodeSplitBlock, mapNT] at hrest
      | pairAB => simp [decodeSplitBlock] at hrest
      | pairAC =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
          List.cons.injEq] at hrest
        exact ⟨b₁, bs', by simp, rfl, hrest.2.2⟩
  · simp at hrest
  · simp at hrest

open Classical in
@[reducible] private noncomputable def splitOneGrammar (G : PhraseStructureGrammar T)
    (x₁ x₂ y₁ y₂ : Symbol T G.NT) (rest rhsRest : List (Symbol T G.NT))
    (hnt : ∃ n, x₁ = .nonterminal n) : PhraseStructureGrammar T :=
  let d₀ : Domino (Symbol T G.NT) := ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩
  let r₁ : Domino (Symbol T (G.NT ⊕ Fin 3)) :=
    ⟨[mapNT Sum.inl x₁, mapNT Sum.inl x₂],
     [.nonterminal (.inr 0), .nonterminal (.inr 1)]⟩
  let r₂ : Domino (Symbol T (G.NT ⊕ Fin 3)) :=
    ⟨.nonterminal (.inr 1) :: rest.map (mapNT Sum.inl),
     .nonterminal (.inr 2) :: rhsRest.map (mapNT Sum.inl)⟩
  let r₃ : Domino (Symbol T (G.NT ⊕ Fin 3)) :=
    ⟨[.nonterminal (.inr 0), .nonterminal (.inr 2)],
     [mapNT Sum.inl y₁, mapNT Sum.inl y₂]⟩
  { NT := G.NT ⊕ Fin 3
    initial := .inl G.initial
    rules := (G.rules.erase d₀).image (Domino.map (mapNT Sum.inl)) ∪ {r₁, r₂, r₃}
    hasNonterminal := by
      intro d hd
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, d₀, r₁, r₂, r₃] at hd
      rcases hd with ⟨d', ⟨_, hd'⟩, rfl⟩ | rfl | rfl | rfl
      · obtain ⟨n, hn⟩ := G.hasNonterminal d' hd'
        exact ⟨.inl n, List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩⟩
      · obtain ⟨n, rfl⟩ := hnt
        exact ⟨.inl n, by simp⟩
      · exact ⟨.inr 1, by simp⟩
      · exact ⟨.inr 0, by simp⟩ }

private theorem mem_splitOneGrammar_rules {G : PhraseStructureGrammar T}
    {x₁ x₂ y₁ y₂ : Symbol T G.NT} {rest rhsRest : List (Symbol T G.NT)}
    {hnt : ∃ n, x₁ = .nonterminal n} {d : Domino (Symbol T (G.NT ⊕ Fin 3))} :
    d ∈ (splitOneGrammar G x₁ x₂ y₁ y₂ rest rhsRest hnt).rules ↔
      (∃ d' ∈ G.rules, d' ≠ ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ ∧
        d'.map (mapNT Sum.inl) = d) ∨
      d = ⟨[mapNT Sum.inl x₁, mapNT Sum.inl x₂],
           [.nonterminal (.inr 0), .nonterminal (.inr 1)]⟩ ∨
      d = ⟨.nonterminal (.inr 1) :: rest.map (mapNT Sum.inl),
           .nonterminal (.inr 2) :: rhsRest.map (mapNT Sum.inl)⟩ ∨
      d = ⟨[.nonterminal (.inr 0), .nonterminal (.inr 2)],
           [mapNT Sum.inl y₁, mapNT Sum.inl y₂]⟩ := by
  unfold splitOneGrammar
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (⟨d', ⟨hne, hd'⟩, rfl⟩ | h | h | h)
    · exact Or.inl ⟨d', hd', hne, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨d', hd', hne, rfl⟩ | h | h | h)
    · exact Or.inl ⟨d', ⟨hne, hd'⟩, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

private theorem splitOneGrammar_termIsolated {G : PhraseStructureGrammar T}
    (hG : TermIsolated G) {x₁ x₂ y₁ y₂ : Symbol T G.NT} {rest rhsRest : List (Symbol T G.NT)}
    (hd₀ : ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ ∈ G.rules)
    (hlen : rest.length ≤ rhsRest.length) (hnt : ∃ n, x₁ = .nonterminal n) :
    TermIsolated (splitOneGrammar G x₁ x₂ y₁ y₂ rest rhsRest hnt) := by
  have htop_len : 2 ≤ (x₁ :: x₂ :: rest).length := by simp
  have hnoRhs : ∀ d ∈ (splitOneGrammar G x₁ x₂ y₁ y₂ rest rhsRest hnt).rules,
      Symbol.nonterminal (.inl G.initial) ∉ d.bottom := by
    intro d hd
    rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', -, rfl⟩ | rfl | rfl | rfl
    · intro hmem
      obtain ⟨x, hx, hxEq⟩ := List.mem_map.mp hmem
      have : x = .nonterminal G.initial := mapNT_injective Sum.inl_injective hxEq
      exact hG.noInitRhs d' hd' (this ▸ hx)
    · simp
    · intro hmem
      simp only [List.mem_cons, List.mem_map] at hmem
      rcases hmem with h0 | ⟨x, hx, hxEq⟩
      · cases h0
      · have : x = .nonterminal G.initial := mapNT_injective Sum.inl_injective hxEq
        exact hG.noInitRhs _ hd₀ (by simp [this ▸ hx])
    · intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · have : y₁ = .nonterminal G.initial := mapNT_injective Sum.inl_injective h1.symm
        exact hG.noInitRhs _ hd₀ (by simp [this])
      · have : y₂ = .nonterminal G.initial := mapNT_injective Sum.inl_injective h2.symm
        exact hG.noInitRhs _ hd₀ (by simp [this])
  refine ⟨⟨⟨?_, fun _ => hnoRhs⟩, hnoRhs, ?_⟩, ?_⟩
  · intro d hd
    rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', -, rfl⟩ | rfl | rfl | rfl
    · rcases hG.nc.1 d' hd' with h | ⟨ht, hb⟩
      · exact Or.inl (by simpa [Domino.map] using h)
      · exact Or.inr ⟨by simp [Domino.map, ht, splitOneGrammar], by simp [Domino.map, hb]⟩
    · exact Or.inl le_rfl
    · exact Or.inl (by simp; omega)
    · exact Or.inl le_rfl
  · intro d hd hl hmem
    rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', -, rfl⟩ | rfl | rfl | rfl
    · obtain ⟨x, hx, hxEq⟩ := List.mem_map.mp hmem
      have : x = .nonterminal G.initial := mapNT_injective Sum.inl_injective hxEq
      exact hG.noInitLong d' hd' (by simpa [Domino.map] using hl) (this ▸ hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · have : x₁ = .nonterminal G.initial := mapNT_injective Sum.inl_injective h1.symm
        exact hG.noInitLong _ hd₀ htop_len (by simp [this])
      · have : x₂ = .nonterminal G.initial := mapNT_injective Sum.inl_injective h2.symm
        exact hG.noInitLong _ hd₀ htop_len (by simp [this])
    · simp only [List.mem_cons, List.mem_map] at hmem
      rcases hmem with h0 | ⟨x, hx, hxEq⟩
      · cases h0
      · have : x = .nonterminal G.initial := mapNT_injective Sum.inl_injective hxEq
        exact hG.noInitLong _ hd₀ htop_len (by simp [this ▸ hx])
    · simp [splitOneGrammar] at hmem
  · intro d hd hl x hx
    rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', -, rfl⟩ | rfl | rfl | rfl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨n, rfl⟩ := hG.ntOnlyLong d' hd' (by simpa [Domino.map] using hl) y hy
      exact ⟨.inl n, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · obtain ⟨n, rfl⟩ := hG.ntOnlyLong _ hd₀ htop_len x₁ (by simp)
        exact ⟨.inl n, rfl⟩
      · obtain ⟨n, rfl⟩ := hG.ntOnlyLong _ hd₀ htop_len x₂ (by simp)
        exact ⟨.inl n, rfl⟩
    · simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · obtain ⟨n, rfl⟩ := hG.ntOnlyLong _ hd₀ htop_len y (by simp [hy])
        exact ⟨.inl n, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 2, rfl⟩

private theorem splitOneGrammar_lhsExcess_lt {G : PhraseStructureGrammar T}
    {x₁ x₂ y₁ y₂ : Symbol T G.NT} {rest rhsRest : List (Symbol T G.NT)}
    (hd₀ : ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ ∈ G.rules)
    (hrest : rest ≠ []) (hnt : ∃ n, x₁ = .nonterminal n) :
    lhsExcess (splitOneGrammar G x₁ x₂ y₁ y₂ rest rhsRest hnt) < lhsExcess G := by
  classical
  have hpos : 0 < rest.length := List.length_pos_of_ne_nil hrest
  let d₀ : Domino (Symbol T G.NT) := ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩
  let r₁ : Domino (Symbol T (G.NT ⊕ Fin 3)) :=
    ⟨[mapNT Sum.inl x₁, mapNT Sum.inl x₂],
     [.nonterminal (.inr 0), .nonterminal (.inr 1)]⟩
  let r₂ : Domino (Symbol T (G.NT ⊕ Fin 3)) :=
    ⟨.nonterminal (.inr 1) :: rest.map (mapNT Sum.inl),
     .nonterminal (.inr 2) :: rhsRest.map (mapNT Sum.inl)⟩
  let r₃ : Domino (Symbol T (G.NT ⊕ Fin 3)) :=
    ⟨[.nonterminal (.inr 0), .nonterminal (.inr 2)],
     [mapNT Sum.inl y₁, mapNT Sum.inl y₂]⟩
  have h1 := Finset.sum_union_inter
    (s₁ := (G.rules.erase d₀).image (Domino.map (mapNT (T := T) (Sum.inl (β := Fin 3)))))
    (s₂ := ({r₁, r₂, r₃} : Finset (Domino (Symbol T (G.NT ⊕ Fin 3)))))
    (f := fun d => d.top.length - 2)
  have h2 : ((G.rules.erase d₀).image
        (Domino.map (mapNT (T := T) (Sum.inl (β := Fin 3))))).sum
      (fun d => d.top.length - 2) = (G.rules.erase d₀).sum (fun d => d.top.length - 2) := by
    rw [Finset.sum_image fun a _ b _ h => by
      cases a
      cases b
      simp only [Domino.map, Domino.mk.injEq] at h
      exact congrArg₂ Domino.mk
        (List.map_injective_iff.mpr (mapNT_injective Sum.inl_injective) h.1)
        (List.map_injective_iff.mpr (mapNT_injective Sum.inl_injective) h.2)]
    simp [Domino.map]
  have h3 : ({r₁, r₂, r₃} : Finset (Domino (Symbol T (G.NT ⊕ Fin 3)))).sum
      (fun d => d.top.length - 2) ≤ rest.length - 1 := by
    have h3' : ({r₂, r₃} : Finset (Domino (Symbol T (G.NT ⊕ Fin 3)))).sum
        (fun d => d.top.length - 2) ≤ rest.length - 1 := by
      by_cases hr23 : r₂ = r₃
      · rw [hr23]
        simp [r₃]
      · rw [Finset.sum_pair hr23]
        simp [r₂, r₃]
    by_cases hr1 : r₁ ∈ ({r₂, r₃} : Finset _)
    · rwa [Finset.insert_eq_of_mem hr1]
    · rw [Finset.sum_insert hr1]
      simp only [r₁, List.length_cons, List.length_nil]
      omega
  have h4 : (G.rules.erase d₀).sum (fun d => d.top.length - 2) + (d₀.top.length - 2) =
      lhsExcess G := Finset.sum_erase_add _ _ hd₀
  have hd₀Len : d₀.top.length - 2 = rest.length := by simp [d₀]
  change (((G.rules.erase d₀).image
      (Domino.map (mapNT (T := T) (Sum.inl (β := Fin 3)))) ∪
    ({r₁, r₂, r₃} : Finset _)).sum (fun d => d.top.length - 2)) < lhsExcess G
  omega

private theorem splitOneGrammar_language {G : PhraseStructureGrammar T}
    {x₁ x₂ y₁ y₂ : Symbol T G.NT} {rest rhsRest : List (Symbol T G.NT)}
    (hd₀ : ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ ∈ G.rules)
    (hnt : ∃ n, x₁ = .nonterminal n) :
    (splitOneGrammar G x₁ x₂ y₁ y₂ rest rhsRest hnt).language = G.language := by
  let G' := splitOneGrammar G x₁ x₂ y₁ y₂ rest rhsRest hnt
  let f : Symbol T G.NT → Symbol T (G.NT ⊕ Fin 3) := mapNT Sum.inl
  let a : Symbol T (G.NT ⊕ Fin 3) := .nonterminal (.inr 0)
  let b : Symbol T (G.NT ⊕ Fin 3) := .nonterminal (.inr 1)
  let c : Symbol T (G.NT ⊕ Fin 3) := .nonterminal (.inr 2)
  ext w
  constructor
  · intro hder
    have hinv : ∀ v, G'.Derives [.nonterminal (.inl G.initial)] v →
        ∃ bs : List (SplitBlock T G.NT), v = bs.flatMap decodeSplitBlock ∧
          G.Derives [.nonterminal G.initial] (bs.flatMap (evalSplitBlock x₁ x₂ y₁ y₂)) := by
      intro v hv
      induction hv with
      | refl => exact ⟨[.orig (.nonterminal G.initial)], rfl, .refl⟩
      | @tail _ _ _ hstep ih =>
        obtain ⟨bs, rfl, hder₀⟩ := ih
        obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
        rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', -, rfl⟩ | rfl | rfl | rfl
        · obtain ⟨_, hn⟩ := G.hasNonterminal d' hd'
          obtain ⟨b₁, b₂, rfl, rfl, rfl⟩ :=
            splitBlocks_of_eq_append_map (List.ne_nil_of_mem hn) heq
          refine ⟨b₁ ++ d'.bottom.map SplitBlock.orig ++ b₂,
            by simp [flatMap_decodeSplitBlock_map_orig, Domino.map], ?_⟩
          simp only [List.flatMap_append, flatMap_evalSplitBlock_map_orig] at hder₀ ⊢
          exact hder₀.tail ⟨b₁.flatMap (evalSplitBlock x₁ x₂ y₁ y₂), d',
            b₂.flatMap (evalSplitBlock x₁ x₂ y₁ y₂), hd', rfl, rfl⟩
        · have hmap : ([f x₁, f x₂] : List _) = ([x₁, x₂] : List _).map f := rfl
          obtain ⟨b₁, b₂, rfl, rfl, rfl⟩ :=
            splitBlocks_of_eq_append_map (List.cons_ne_nil _ _) (hmap ▸ heq)
          exact ⟨b₁ ++ [.pairAB] ++ b₂, by simp [decodeSplitBlock],
            by simpa [evalSplitBlock] using hder₀⟩
        · obtain ⟨b₁, b₂, rfl, rfl, rfl⟩ := splitBlocks_of_eq_append_B heq
          refine ⟨b₁ ++ .pairAC :: rhsRest.map SplitBlock.orig ++ b₂,
            by simp [decodeSplitBlock, flatMap_decodeSplitBlock_map_orig, List.append_assoc], ?_⟩
          simp only [List.flatMap_append, List.flatMap_cons, evalSplitBlock,
            flatMap_evalSplitBlock_map_orig] at hder₀ ⊢
          exact hder₀.tail ⟨b₁.flatMap (evalSplitBlock x₁ x₂ y₁ y₂),
            ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩, b₂.flatMap (evalSplitBlock x₁ x₂ y₁ y₂),
            hd₀, by simp [List.append_assoc], by simp [List.append_assoc]⟩
        · obtain ⟨b₁, b₂, rfl, rfl, rfl⟩ := splitBlocks_of_eq_append_AC heq
          exact ⟨b₁ ++ [.orig y₁, .orig y₂] ++ b₂, by simp [decodeSplitBlock],
            by simpa [evalSplitBlock] using hder₀⟩
    obtain ⟨bs, hbs, hder₀⟩ := hinv _ hder
    have huniq : bs = (w.map Symbol.terminal).map SplitBlock.orig := by
      have heq0 : bs.flatMap decodeSplitBlock = (w.map Symbol.terminal).map f ++ [] := by
        rw [List.append_nil, ← hbs]
        exact (map_mapNT_terminal (N₁ := G.NT) Sum.inl w).symm
      obtain ⟨b₂, rfl, hb₂⟩ := splitBlocks_of_eq_map_append heq0
      cases b₂ with
      | nil => simp
      | cons blk _ => cases blk <;> simp [decodeSplitBlock] at hb₂
    rwa [huniq, flatMap_evalSplitBlock_map_orig] at hder₀
  · intro hder
    have hlift : ∀ v, G.Derives [.nonterminal G.initial] v →
        G'.Derives ([Symbol.nonterminal G.initial].map f) (v.map f) := by
      intro v hv
      induction hv with
      | refl => exact .refl
      | @tail _ _ _ hstep ih =>
        obtain ⟨d, hd, hrew⟩ := rewrites_iff_exists_domino.mp hstep
        by_cases hdeq : d = ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩
        · subst hdeq
          obtain ⟨p, s, rfl, rfl⟩ := hrew
          let p' := p.map f
          let s' := s.map f
          have h1 : G'.Produces ((p ++ (x₁ :: x₂ :: rest) ++ s).map f)
              (p' ++ [a, b] ++ rest.map f ++ s') :=
            ⟨p', ⟨[f x₁, f x₂], [a, b]⟩, rest.map f ++ s',
              mem_splitOneGrammar_rules.mpr (Or.inr (Or.inl rfl)),
              by simp [p', s', List.append_assoc], by simp [List.append_assoc]⟩
          have h2 : G'.Produces (p' ++ [a, b] ++ rest.map f ++ s')
              (p' ++ [a, c] ++ rhsRest.map f ++ s') :=
            ⟨p' ++ [a], ⟨b :: rest.map f, c :: rhsRest.map f⟩, s',
              mem_splitOneGrammar_rules.mpr (Or.inr (Or.inr (Or.inl rfl))),
              by simp [List.append_assoc], by simp [List.append_assoc]⟩
          have h3 : G'.Produces (p' ++ [a, c] ++ rhsRest.map f ++ s')
              ((p ++ (y₁ :: y₂ :: rhsRest) ++ s).map f) :=
            ⟨p', ⟨[a, c], [f y₁, f y₂]⟩, rhsRest.map f ++ s',
              mem_splitOneGrammar_rules.mpr (Or.inr (Or.inr (Or.inr rfl))),
              by simp [List.append_assoc], by simp [p', s', List.append_assoc]⟩
          exact ((ih.tail h1).tail h2).tail h3
        · exact ih.tail (rewrites_iff_exists_domino.mpr
            ⟨d.map f, mem_splitOneGrammar_rules.mpr (Or.inl ⟨d, hd, hdeq, rfl⟩), hrew.map f⟩)
    have h := hlift (w.map Symbol.terminal) hder
    rw [map_mapNT_terminal (N₁ := G.NT) Sum.inl w] at h
    exact h

private theorem exists_lhs_le_two {G : PhraseStructureGrammar T} (hG : TermIsolated G) :
    ∃ G' : PhraseStructureGrammar T, TermIsolated G' ∧
      (∀ d ∈ G'.rules, d.top.length ≤ 2) ∧ G'.language = G.language := by
  suffices ∀ n (G : PhraseStructureGrammar T), TermIsolated G → lhsExcess G = n →
      ∃ G' : PhraseStructureGrammar T, TermIsolated G' ∧
        (∀ d ∈ G'.rules, d.top.length ≤ 2) ∧ G'.language = G.language by
    exact this (lhsExcess G) G hG rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hG hn
    by_cases hall : ∀ d ∈ G.rules, d.top.length ≤ 2
    · exact ⟨G, hG, hall, rfl⟩
    · push Not at hall
      obtain ⟨d, hd, hgt⟩ := hall
      rcases d with ⟨top, bot⟩
      rcases top with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
      · simp at hgt
      · simp at hgt
      · have hrest : rest ≠ [] := by intro hnil; subst hnil; simp at hgt
        have hlen_le : (x₁ :: x₂ :: rest).length ≤ bot.length := by
          rcases hG.nc.1 _ hd with h | ⟨ht, _⟩
          · exact h
          · simp at ht
        rcases bot with _ | ⟨y₁, _ | ⟨y₂, rhsRest⟩⟩
        · simp at hlen_le
        · simp at hlen_le
        · have hrest_le : rest.length ≤ rhsRest.length := by simp at hlen_le; omega
          have hnt : ∃ m, x₁ = .nonterminal m :=
            hG.ntOnlyLong _ hd (by simp) x₁ (by simp)
          have hTI' := splitOneGrammar_termIsolated hG hd hrest_le hnt
          have hlt := splitOneGrammar_lhsExcess_lt hd hrest hnt
          have hlang := splitOneGrammar_language hd hnt
          obtain ⟨G'', hTI'', hle'', hlang''⟩ := ih (lhsExcess _) (hn ▸ hlt) _ hTI' rfl
          exact ⟨G'', hTI'', hle'', hlang''.trans hlang⟩

/-! ### Stage 4: Compile binary noncontracting rules to context-sensitive rules -/

private inductive CSStage where
  | p1 | p2 | q1
  deriving DecidableEq

open Classical in
private noncomputable def csRulesOf (G : PhraseStructureGrammar T) (r : Fin G.rules.card) :
    Finset (Domino (Symbol T (G.NT ⊕ (Fin G.rules.card × CSStage)))) :=
  match (ruleOf G r).top, (ruleOf G r).bottom with
  | [.nonterminal A, .nonterminal B], y₀ :: y₁ :: ys =>
    { ⟨[.nonterminal (.inl A), .nonterminal (.inl B)],
        [.nonterminal (.inr (r, .p1)), .nonterminal (.inl B)]⟩,
      ⟨[.nonterminal (.inr (r, .p1)), .nonterminal (.inl B)],
        [.nonterminal (.inr (r, .p1)), .nonterminal (.inr (r, .p2))]⟩,
      ⟨[.nonterminal (.inr (r, .p1)), .nonterminal (.inr (r, .p2))],
        [.nonterminal (.inr (r, .q1)), .nonterminal (.inr (r, .p2))]⟩,
      ⟨[.nonterminal (.inr (r, .q1)), .nonterminal (.inr (r, .p2))],
        .nonterminal (.inr (r, .q1)) :: (y₁ :: ys).map (mapNT Sum.inl)⟩,
      ⟨[.nonterminal (.inr (r, .q1))], [mapNT Sum.inl y₀]⟩ }
  | _, _ => {(ruleOf G r).map (mapNT Sum.inl)}

open Classical in
@[reducible] private noncomputable def twoSymbolToCS (G : PhraseStructureGrammar T) :
    PhraseStructureGrammar T :=
  { NT := G.NT ⊕ (Fin G.rules.card × CSStage)
    initial := .inl G.initial
    rules := Finset.univ.biUnion (csRulesOf G)
    hasNonterminal := by
      intro d hd
      obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp hd
      unfold csRulesOf at hr
      split at hr
      · rename_i A B y₀ y₁ ys _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact ⟨.inl A, by simp⟩
        · exact ⟨.inr (r, .p1), by simp⟩
        · exact ⟨.inr (r, .p1), by simp⟩
        · exact ⟨.inr (r, .q1), by simp⟩
        · exact ⟨.inr (r, .q1), by simp⟩
      · rw [Finset.mem_singleton.mp hr]
        obtain ⟨n, hn⟩ := G.hasNonterminal (ruleOf G r) (ruleOf_mem G r)
        exact ⟨.inl n, List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩⟩ }

private theorem twoSymbolToCS_isContextSensitive {G : PhraseStructureGrammar T}
    (hG : TermIsolated G) (hle : ∀ d ∈ G.rules, d.top.length ≤ 2) :
    (twoSymbolToCS G).IsContextSensitive := by
  classical
  have hnoRhs : ∀ d ∈ (twoSymbolToCS G).rules,
      Symbol.nonterminal (.inl G.initial) ∉ d.bottom := by
    intro d hd
    obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp hd
    have hrmem := ruleOf_mem G r
    unfold csRulesOf at hr
    split at hr
    · rename_i A B y₀ y₁ ys htop hbot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · intro hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1
        · cases h0
        · simp only [Symbol.nonterminal.injEq, Sum.inl.injEq] at h1
          exact hG.noInitLong _ hrmem (by simp [htop]) (by simp [htop, h1])
      · simp
      · simp
      · intro hmem
        simp only [List.mem_cons, List.mem_map] at hmem
        rcases hmem with h0 | ⟨x, hx, hxEq⟩
        · cases h0
        · have : x = .nonterminal G.initial := mapNT_injective Sum.inl_injective hxEq
          exact hG.noInitRhs _ hrmem (by simp [hbot, this ▸ hx])
      · intro hmem
        simp only [List.mem_singleton] at hmem
        have : y₀ = .nonterminal G.initial := mapNT_injective Sum.inl_injective hmem.symm
        exact hG.noInitRhs _ hrmem (by simp [hbot, this])
    · rw [Finset.mem_singleton.mp hr]
      intro hmem
      obtain ⟨x, hx, hxEq⟩ := List.mem_map.mp hmem
      have : x = .nonterminal G.initial := mapNT_injective Sum.inl_injective hxEq
      exact hG.noInitRhs _ hrmem (this ▸ hx)
  refine ⟨?_, fun _ => hnoRhs⟩
  intro d hd
  obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp hd
  have hrmem := ruleOf_mem G r
  unfold csRulesOf at hr
  split at hr
  · rename_i A B y₀ y₁ ys htop hbot
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨[], .inl A, [.nonterminal (.inl B)], [.nonterminal (.inr (r, .p1))],
        by simp, rfl, rfl⟩
    · exact Or.inl ⟨[.nonterminal (.inr (r, .p1))], .inl B, [], [.nonterminal (.inr (r, .p2))],
        by simp, rfl, rfl⟩
    · exact Or.inl ⟨[], .inr (r, .p1), [.nonterminal (.inr (r, .p2))],
        [.nonterminal (.inr (r, .q1))], by simp, rfl, rfl⟩
    · exact Or.inl ⟨[.nonterminal (.inr (r, .q1))], .inr (r, .p2), [],
        (y₁ :: ys).map (mapNT Sum.inl), by simp, rfl, by simp⟩
    · exact Or.inl ⟨[], .inr (r, .q1), [], [mapNT Sum.inl y₀], by simp, rfl, rfl⟩
  · rename_i hnot
    rw [Finset.mem_singleton.mp hr]
    have htopLe := hle (ruleOf G r) hrmem
    rcases hG.nc.1 (ruleOf G r) hrmem with hlen | ⟨htop, hbot⟩
    · rcases htop : (ruleOf G r).top with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
      · obtain ⟨_, hn⟩ := G.hasNonterminal (ruleOf G r) hrmem
        rw [htop] at hn; cases hn
      · obtain ⟨n, hn⟩ := G.hasNonterminal (ruleOf G r) hrmem
        rw [htop] at hn
        have hx₁ : x₁ = .nonterminal n := (List.mem_singleton.mp hn).symm
        subst hx₁
        have hbotNe : (ruleOf G r).bottom ≠ [] := by
          rw [htop] at hlen
          exact List.ne_nil_of_length_pos (by simp at hlen; omega)
        exact Or.inl ⟨[], .inl n, [], (ruleOf G r).bottom.map (mapNT Sum.inl),
          by simp [hbotNe], by simp [Domino.map, htop], by simp [Domino.map]⟩
      · have hrest : rest = [] := by rw [htop] at htopLe; simpa using htopLe
        subst hrest
        obtain ⟨A, rfl⟩ := hG.ntOnlyLong _ hrmem (by simp [htop]) x₁ (by simp [htop])
        obtain ⟨B, rfl⟩ := hG.ntOnlyLong _ hrmem (by simp [htop]) x₂ (by simp [htop])
        rcases hbot : (ruleOf G r).bottom with _ | ⟨y₀, _ | ⟨y₁, ys⟩⟩
        · rw [htop, hbot] at hlen; simp at hlen
        · rw [htop, hbot] at hlen; simp at hlen
        · exact False.elim (hnot A B y₀ y₁ ys htop hbot)
    · exact Or.inr ⟨by simp [Domino.map, htop, twoSymbolToCS], by simp [Domino.map, hbot]⟩

/-- Pair-aware decoding from `twoSymbolToCS G` back to `G`: only a `P₂` token combines with an
immediately preceding `P₁` or `Q₁` of the same rule. -/
private noncomputable def decodeCS (G : PhraseStructureGrammar T) :
    List (Symbol T (G.NT ⊕ (Fin G.rules.card × CSStage))) → List (Symbol T G.NT)
  | [] => []
  | .nonterminal (.inr (r, .p1)) :: .nonterminal (.inr (r', .p2)) :: xs =>
      if r = r' then (ruleOf G r).top ++ decodeCS G xs
      else (ruleOf G r).top.take 1 ++ decodeCS G (.nonterminal (.inr (r', .p2)) :: xs)
  | .nonterminal (.inr (r, .q1)) :: .nonterminal (.inr (r', .p2)) :: xs =>
      if r = r' then (ruleOf G r).bottom ++ decodeCS G xs
      else (ruleOf G r).bottom.take 1 ++ decodeCS G (.nonterminal (.inr (r', .p2)) :: xs)
  | .nonterminal (.inr (r, .p1)) :: xs => (ruleOf G r).top.take 1 ++ decodeCS G xs
  | .nonterminal (.inr (r, .p2)) :: xs => (ruleOf G r).bottom.drop 1 ++ decodeCS G xs
  | .nonterminal (.inr (r, .q1)) :: xs => (ruleOf G r).bottom.take 1 ++ decodeCS G xs
  | .nonterminal (.inl n) :: xs => .nonterminal n :: decodeCS G xs
  | .terminal a :: xs => .terminal a :: decodeCS G xs

private def notStartsWithP2 {G : PhraseStructureGrammar T} :
    List (Symbol T (G.NT ⊕ (Fin G.rules.card × CSStage))) → Prop
  | .nonterminal (.inr (_, .p2)) :: _ => False
  | _ => True

private theorem decodeCS_append {G : PhraseStructureGrammar T} :
    ∀ (p w : List (Symbol T (G.NT ⊕ (Fin G.rules.card × CSStage)))),
      notStartsWithP2 (G := G) w →
      decodeCS G (p ++ w) = decodeCS G p ++ decodeCS G w
  | [], _, _ => rfl
  | [x], w, hw => by
    cases x with
    | terminal _ => simp [decodeCS]
    | nonterminal n =>
      rcases n with _ | ⟨r, k⟩
      · simp [decodeCS]
      · cases k with
        | p2 => simp [decodeCS]
        | p1 | q1 =>
          cases w with
          | nil => simp [decodeCS]
          | cons y ys =>
            cases y with
            | terminal _ => simp [decodeCS]
            | nonterminal m =>
              rcases m with _ | ⟨r', k'⟩
              · simp [decodeCS]
              · cases k' with
                | p1 | q1 => simp [decodeCS]
                | p2 => exact absurd hw id
  | x :: y :: ys, w, hw => by
    have ih1 := decodeCS_append (y :: ys) w hw
    have ih2 := decodeCS_append ys w hw
    rw [List.cons_append] at ih1
    cases x with
    | terminal _ =>
      simp only [List.cons_append, decodeCS]
      rw [ih1]
    | nonterminal n =>
      rcases n with _ | ⟨r, k⟩
      · simp only [List.cons_append, decodeCS]
        rw [ih1]
      · cases k with
        | p2 =>
          simp only [List.cons_append, decodeCS, List.append_assoc]
          rw [ih1]
        | p1 | q1 =>
          cases y with
          | terminal _ =>
            simp only [List.cons_append, decodeCS, List.append_assoc] at ih1 ⊢
            rw [ih1]
          | nonterminal m =>
            rcases m with _ | ⟨r', k'⟩
            · simp only [List.cons_append, decodeCS, List.append_assoc] at ih1 ⊢
              rw [ih1]
            · cases k' with
              | p1 | q1 =>
                simp only [List.cons_append, decodeCS, List.append_assoc]
                rw [ih1]
              | p2 =>
                by_cases hrr : r = r'
                · subst hrr
                  simp only [List.cons_append, decodeCS, ↓reduceIte, List.append_assoc]
                  rw [ih2]
                · simp only [List.cons_append, decodeCS, hrr, ↓reduceIte, List.append_assoc]
                  rw [ih2]

private theorem decodeCS_map_inl (G : PhraseStructureGrammar T) (u : List (Symbol T G.NT))
    (s : List (Symbol T (G.NT ⊕ (Fin G.rules.card × CSStage)))) :
    decodeCS G (u.map (mapNT Sum.inl) ++ s) = u ++ decodeCS G s := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [mapNT, decodeCS, ih]

private theorem twoSymbolToCS_producesNoncontracting_decode {G : PhraseStructureGrammar T}
    {u v : List (Symbol T (G.NT ⊕ (Fin G.rules.card × CSStage)))}
    (h : (twoSymbolToCS G).ProducesNoncontracting u v) :
    decodeCS G u = decodeCS G v ∨ G.Produces (decodeCS G u) (decodeCS G v) := by
  classical
  obtain ⟨p, d, s, ⟨hd, hlen⟩, rfl, rfl⟩ := h
  obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp hd
  have hrmem := ruleOf_mem G r
  unfold csRulesOf at hr
  split at hr
  · rename_i A B y₀ y₁ ys htop hbot
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · left
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · simp [decodeCS, htop]
      · trivial
      · trivial
    · left
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · simp [decodeCS, htop]
      · trivial
      · trivial
    · right
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · refine ⟨decodeCS G p, ruleOf G r, decodeCS G s, hrmem, ?_, ?_⟩
        · simp [decodeCS, List.append_assoc]
        · simp [decodeCS, List.append_assoc]
      · trivial
      · trivial
    · left
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · cases y₁ <;> simp [decodeCS, hbot, decodeCS_map_inl, mapNT]
      · trivial
      · trivial
    · left
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · cases s with
        | nil => cases y₀ <;> simp [decodeCS, hbot, mapNT]
        | cons z zs =>
          cases z with
          | terminal _ => cases y₀ <;> simp [decodeCS, hbot, mapNT]
          | nonterminal m =>
            rcases m with m | ⟨r', k'⟩
            · cases y₀ <;> simp [decodeCS, hbot, mapNT]
            · cases k' with
              | p1 | q1 => cases y₀ <;> simp [decodeCS, hbot, mapNT]
              | p2 =>
                by_cases hrr : r = r'
                · subst hrr; cases y₀ <;> simp [decodeCS, hbot, mapNT]
                · cases y₀ <;> simp [decodeCS, hbot, mapNT, hrr]
      · cases y₀ <;> trivial
      · trivial
  · rw [Finset.mem_singleton.mp hr] at hlen ⊢
    right
    obtain ⟨_, hn⟩ := G.hasNonterminal (ruleOf G r) hrmem
    have htopPos : 0 < (ruleOf G r).top.length := List.length_pos_of_mem hn
    have hbotPos : 0 < (ruleOf G r).bottom.length := by
      simp only [Domino.map_top, Domino.map_bottom, List.length_map] at hlen
      omega
    have hnot1 : notStartsWithP2 (G := G) (((ruleOf G r).map (mapNT Sum.inl)).top ++ s) := by
      cases h : (ruleOf G r).top with
      | nil => rw [h] at htopPos; simp at htopPos
      | cons x _ => rw [Domino.map_top, h]; cases x <;> simp [mapNT, notStartsWithP2]
    have hnot2 :
        notStartsWithP2 (G := G) (((ruleOf G r).map (mapNT Sum.inl)).bottom ++ s) := by
      cases h : (ruleOf G r).bottom with
      | nil => rw [h] at hbotPos; simp at hbotPos
      | cons x _ => rw [Domino.map_bottom, h]; cases x <;> simp [mapNT, notStartsWithP2]
    change G.Produces (decodeCS G (p ++ ((ruleOf G r).map (mapNT Sum.inl)).top ++ s))
      (decodeCS G (p ++ ((ruleOf G r).map (mapNT Sum.inl)).bottom ++ s))
    rw [List.append_assoc, List.append_assoc, decodeCS_append p _ hnot1, decodeCS_append p _ hnot2]
    simp only [Domino.map_top, Domino.map_bottom, decodeCS_map_inl]
    exact ⟨decodeCS G p, ruleOf G r, decodeCS G s, hrmem,
      by simp [List.append_assoc], by simp [List.append_assoc]⟩

private theorem twoSymbolToCS_sim_binary {G : PhraseStructureGrammar T} (r : Fin G.rules.card)
    {A B : G.NT} {y₀ y₁ : Symbol T G.NT} {ys : List (Symbol T G.NT)}
    (htop : (ruleOf G r).top = [.nonterminal A, .nonterminal B])
    (hbot : (ruleOf G r).bottom = y₀ :: y₁ :: ys) (p s : List (Symbol T G.NT)) :
    let f : Symbol T G.NT → Symbol T (G.NT ⊕ Fin G.rules.card × CSStage) := mapNT Sum.inl
    (twoSymbolToCS G).Derives ((p ++ (ruleOf G r).top ++ s).map f)
      ((p ++ (ruleOf G r).bottom ++ s).map f) := by
  classical
  intro f
  have hrMem : ∀ d' ∈ csRulesOf G r, d' ∈ (twoSymbolToCS G).rules :=
    fun d' hd' => Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hd'⟩
  simp only [csRulesOf, htop, hbot, Finset.mem_insert, Finset.mem_singleton] at hrMem
  let p' := p.map f
  let s' := s.map f
  let p1 : Symbol T (G.NT ⊕ Fin G.rules.card × CSStage) := .nonterminal (.inr (r, .p1))
  let p2 : Symbol T (G.NT ⊕ Fin G.rules.card × CSStage) := .nonterminal (.inr (r, .p2))
  let q1 : Symbol T (G.NT ⊕ Fin G.rules.card × CSStage) := .nonterminal (.inr (r, .q1))
  have h1 : (twoSymbolToCS G).Produces ((p ++ (ruleOf G r).top ++ s).map f)
      (p' ++ [p1, .nonterminal (.inl B)] ++ s') :=
    ⟨p', ⟨[.nonterminal (.inl A), .nonterminal (.inl B)], [p1, .nonterminal (.inl B)]⟩, s',
      hrMem _ (by simp [p1]), by simp [p', s', f, htop], rfl⟩
  have h2 : (twoSymbolToCS G).Produces (p' ++ [p1, .nonterminal (.inl B)] ++ s')
      (p' ++ [p1, p2] ++ s') :=
    ⟨p', ⟨[p1, .nonterminal (.inl B)], [p1, p2]⟩, s', hrMem _ (by simp [p1, p2]), rfl, rfl⟩
  have h3 : (twoSymbolToCS G).Produces (p' ++ [p1, p2] ++ s') (p' ++ [q1, p2] ++ s') :=
    ⟨p', ⟨[p1, p2], [q1, p2]⟩, s', hrMem _ (by simp [p1, p2, q1]), rfl, rfl⟩
  have h4 : (twoSymbolToCS G).Produces (p' ++ [q1, p2] ++ s')
      (p' ++ (q1 :: (y₁ :: ys).map f) ++ s') :=
    ⟨p', ⟨[q1, p2], q1 :: (y₁ :: ys).map f⟩, s', hrMem _ (by simp [p2, q1, f]), rfl, rfl⟩
  have h5 : (twoSymbolToCS G).Produces (p' ++ (q1 :: (y₁ :: ys).map f) ++ s')
      ((p ++ (ruleOf G r).bottom ++ s).map f) :=
    ⟨p', ⟨[q1], [f y₀]⟩, (y₁ :: ys).map f ++ s', hrMem _ (by simp [q1, f]),
      by simp [List.append_assoc], by simp [p', s', f, hbot, List.append_assoc]⟩
  exact (((ReflTransGen.single h1 |>.tail h2).tail h3).tail h4).tail h5

private theorem twoSymbolToCS_language {G : PhraseStructureGrammar T}
    (hG : TermIsolated G) (hle : ∀ d ∈ G.rules, d.top.length ≤ 2) :
    (twoSymbolToCS G).language = G.language := by
  classical
  have hCS := twoSymbolToCS_isContextSensitive hG hle
  let f : Symbol T G.NT → Symbol T (G.NT ⊕ Fin G.rules.card × CSStage) := mapNT Sum.inl
  ext w
  cases w with
  | nil =>
    rw [hCS.isNoncontracting.mem_language_nil_iff, hG.nc.mem_language_nil_iff]
    constructor
    · intro hmem
      obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp hmem
      have hrmem := ruleOf_mem G r
      unfold csRulesOf at hr
      split at hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with h | h | h | h | h <;> cases congrArg Domino.bottom h
      · have hEq := (Finset.mem_singleton.mp hr).symm
        have htop : (ruleOf G r).top = [.nonterminal G.initial] :=
          List.map_injective_iff.mpr (mapNT_injective Sum.inl_injective)
            (by simpa [Domino.map, twoSymbolToCS] using congrArg Domino.top hEq)
        have hbot : (ruleOf G r).bottom = [] := by
          simpa [Domino.map] using congrArg Domino.bottom hEq
        cases hrEq : ruleOf G r with
        | mk t b =>
          rw [hrEq] at htop hbot hrmem
          simp only at htop hbot
          subst htop hbot
          exact hrmem
    · intro hmem
      let r : Fin G.rules.card := G.rules.equivFin ⟨⟨[.nonterminal G.initial], []⟩, hmem⟩
      have hrEq : ruleOf G r = ⟨[.nonterminal G.initial], []⟩ := by simp [ruleOf, r]
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩
      unfold csRulesOf
      split
      · rename_i A B y₀ y₁ ys htop hbot
        simp [hrEq] at hbot
      · exact Finset.mem_singleton.mpr (by simp [hrEq, Domino.map, twoSymbolToCS])
  | cons a rest =>
    set w := a :: rest
    constructor
    · intro hder
      have hnc := hCS.isNoncontracting.derives_noncontracting_of_ne_nil (by simp [w]) hder
      have hdec : ∀ u v, ReflTransGen (twoSymbolToCS G).ProducesNoncontracting u v →
          G.Derives (decodeCS G u) (decodeCS G v) := by
        intro u v h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases twoSymbolToCS_producesNoncontracting_decode hstep with heq | hprod
          · rwa [← heq]
          · exact ih.tail hprod
      have hterm : decodeCS G (w.map (Symbol.terminal (N := G.NT ⊕ _))) =
          w.map Symbol.terminal := by
        rw [← map_mapNT_terminal (N₁ := G.NT) Sum.inl w]
        simpa [decodeCS] using decodeCS_map_inl G (w.map Symbol.terminal) []
      change G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)
      simpa [twoSymbolToCS, decodeCS, hterm] using hdec _ _ hnc
    · intro hder
      have hlift : ∀ v, G.Derives [.nonterminal G.initial] v →
          (twoSymbolToCS G).Derives ([Symbol.nonterminal G.initial].map f) (v.map f) := by
        intro v hv
        induction hv with
        | refl => exact .refl
        | @tail _ _ _ hstep ih =>
          obtain ⟨d, hd, hrew⟩ := rewrites_iff_exists_domino.mp hstep
          let r : Fin G.rules.card := G.rules.equivFin ⟨d, hd⟩
          have hrEq : ruleOf G r = d := by simp [ruleOf, r]
          have hrMem : ∀ d' ∈ csRulesOf G r, d' ∈ (twoSymbolToCS G).rules := fun d' hd' =>
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hd'⟩
          unfold csRulesOf at hrMem
          split at hrMem
          · rename_i A B y₀ y₁ ys htop hbot
            obtain ⟨p, s, rfl, rfl⟩ := hrew
            exact ih.trans (hrEq ▸ twoSymbolToCS_sim_binary r htop hbot p s)
          · exact ih.tail (rewrites_iff_exists_domino.mpr
              ⟨d.map f, hrEq ▸ hrMem _ (by simp [f]), hrew.map f⟩)
      have h := hlift (w.map Symbol.terminal) hder
      rw [map_mapNT_terminal (N₁ := G.NT) Sum.inl w] at h
      exact h

/-- **Equivalence of noncontracting and context-sensitive grammars**
[Mateescu and Salomaa][MateescuSalomaa1997]: every noncontracting grammar under the `S → ε`
convention has an equivalent context-sensitive grammar generating the same language. -/
theorem IsNoncontracting.exists_contextSensitive {G : PhraseStructureGrammar T}
    (hG : G.IsNoncontracting) :
    ∃ G' : PhraseStructureGrammar T, G'.IsContextSensitive ∧ G'.language = G.language := by
  have hSI := freshInitial_startIsolated G
  have hLang1 := freshInitial_language hG
  have hTI := isolateTerminals_termIsolated hSI
  have hLang2 := isolateTerminals_language (freshInitial G)
  obtain ⟨G₂, hTI₂, hle₂, hLang3⟩ := exists_lhs_le_two hTI
  exact ⟨twoSymbolToCS G₂, twoSymbolToCS_isContextSensitive hTI₂ hle₂,
    (twoSymbolToCS_language hTI₂ hle₂).trans (hLang3.trans (hLang2.trans hLang1))⟩

end PhraseStructureGrammar

/-- A language is generated by a noncontracting grammar if and only if it is generated by a
context-sensitive grammar [Mateescu and Salomaa][MateescuSalomaa1997]. -/
theorem isNoncontracting_iff_isContextSensitive {T : Type*} {L : _root_.Language T} :
    IsNoncontracting L ↔ IsContextSensitive L := by
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact hG.exists_contextSensitive
  · exact IsContextSensitive.isNoncontracting

end Cslib.Language
