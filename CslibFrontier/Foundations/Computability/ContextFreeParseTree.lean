/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Parse trees for context-free grammars

Derivation trees (`ContextFreeGrammar.ParseTree`) and ordered forests
(`ContextFreeGrammar.ParseForest`) over Mathlib's `ContextFreeGrammar`, sharing the exact
derivation semantics of `ContextFreeGrammar.Derives` and `ContextFreeGrammar.language`.

Because every parse tree is a finite inductive term, structural induction on `ParseTree` and
`ParseForest` handles arbitrary context-free grammars—including nullable (`ε`) rules and left
recursion—without step-count bookkeeping or grammar normalization.

## Main definitions

* `ContextFreeGrammar.ParseTree`: a derivation tree rooted at a symbol `s : Symbol T g.NT` whose
  terminal yield is `w : List T`.
* `ContextFreeGrammar.ParseForest`: a left-to-right forest of derivation trees for a sentential
  form `α : List (Symbol T g.NT)` yielding `w : List T`.
* `Cslib.ForMathlib.ContextFreeGrammar.IsAmbiguous`: a grammar is ambiguous when some terminal
  word has two distinct parse trees rooted at its initial nonterminal.

## Main results

* `ContextFreeGrammar.nonempty_parseForest_iff_derives`: a sentential form `α` derives the terminal
  word `w` iff there exists a parse forest `ParseForest g α w`.
* `ContextFreeGrammar.nonempty_parseTree_iff_derives`: a symbol `s` derives the terminal word `w`
  iff there exists a parse tree `ParseTree g s w`.
* `ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language`: `w ∈ g.language` iff there
  exists a parse tree rooted at `g.initial` yielding `w`.
* `Cslib.ForMathlib.ContextFreeGrammar.not_isAmbiguous_iff`: a grammar is unambiguous iff every
  word has at most one parse tree.
* `Cslib.ForMathlib.ContextFreeGrammar.subsingleton_parseTree`,
  `Cslib.ForMathlib.ContextFreeGrammar.subsingleton_parseForest_cons`,
  `Cslib.ForMathlib.ContextFreeGrammar.subsingleton_parseForest_map_terminal`,
  `Cslib.ForMathlib.ContextFreeGrammar.subsingleton_parseForest_linear`: uniqueness criteria for
  parse trees and parse forests.
-/

public section

namespace ContextFreeGrammar

universe u

variable {T : Type u}

mutual
  /-- A derivation tree of `g` rooted at `s` with terminal yield `w`. -/
  inductive ParseTree (g : ContextFreeGrammar T) : Symbol T g.NT → List T → Type u
    /-- A terminal leaf `a`, yielding `[a]`. -/
    | leaf (a : T) : ParseTree g (.terminal a) [a]
    /-- An internal node expanding `A` by rule `⟨A, rhs⟩ ∈ g.rules` with child forest `children`. -/
    | node {A : g.NT} {rhs : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) {w : List T}
        (children : ParseForest g rhs w) : ParseTree g (.nonterminal A) w

  /-- An ordered forest of derivation trees of `g` for a sentential form `α` yielding `w`. -/
  inductive ParseForest (g : ContextFreeGrammar T) : List (Symbol T g.NT) → List T → Type u
    /-- The empty forest for the empty sentential form, yielding `[]`. -/
    | nil : ParseForest g [] []
    /-- Prepending a tree for `s` yielding `u` to a forest for `α` yielding `v`. -/
    | cons {s : Symbol T g.NT} {α : List (Symbol T g.NT)} {u v : List T}
        (head : ParseTree g s u) (tail : ParseForest g α v) :
        ParseForest g (s :: α) (u ++ v)
end

variable {g : ContextFreeGrammar T}

/-- Concatenate two parse forests. -/
@[expose] def ParseForest.append {α β : List (Symbol T g.NT)} {u v : List T} :
    ParseForest g α u → ParseForest g β v → ParseForest g (α ++ β) (u ++ v)
  | .nil, fb => fb
  | .cons h t, fb => List.append_assoc _ _ _ ▸ .cons h (t.append fb)

/-- A parse forest for a concatenation `α ++ β` splits into forests for `α` and `β`. -/
theorem ParseForest.exists_split {α β : List (Symbol T g.NT)} {w : List T}
    (f : ParseForest g (α ++ β) w) :
    ∃ u v, w = u ++ v ∧ Nonempty (ParseForest g α u) ∧ Nonempty (ParseForest g β v) := by
  induction α generalizing w with
  | nil => exact ⟨[], w, rfl, ⟨.nil⟩, ⟨f⟩⟩
  | cons s α ih =>
    cases f with
    | cons h t =>
      obtain ⟨u, v, rfl, ⟨fa⟩, ⟨fb⟩⟩ := ih t
      exact ⟨_ ++ u, v, (List.append_assoc _ _ _).symm, ⟨.cons h fa⟩, ⟨fb⟩⟩

mutual
  /-- Every parse tree witnesses a derivation of its terminal yield. -/
  theorem ParseTree.derives {s : Symbol T g.NT} {w : List T} :
      ParseTree g s w → g.Derives [s] (w.map .terminal)
    | .leaf a => .refl [.terminal a]
    | .node hr children =>
      (ContextFreeGrammar.Produces.single ⟨_, hr, .input_output⟩).trans children.derives

  /-- Every parse forest witnesses a derivation of its terminal yield. -/
  theorem ParseForest.derives {α : List (Symbol T g.NT)} {w : List T} :
      ParseForest g α w → g.Derives α (w.map .terminal)
    | .nil => .refl []
    | .cons head tail => by
      rw [List.map_append]
      exact (show g.Derives ([_] ++ _) _ from head.derives.append tail.derives)
end

/-- The forest of terminal leaves yielding `w`. -/
private def parseForestOfTerminals (g : ContextFreeGrammar T) :
    (w : List T) → ParseForest g (w.map .terminal) w
  | [] => .nil
  | a :: w => .cons (.leaf a) (parseForestOfTerminals g w)

/-- A sentential form `α` derives the terminal word `w` iff there is a parse forest for `α`
yielding `w`. -/
theorem nonempty_parseForest_iff_derives {α : List (Symbol T g.NT)} {w : List T} :
    Nonempty (ParseForest g α w) ↔ g.Derives α (w.map .terminal) := by
  refine ⟨fun ⟨f⟩ => f.derives, fun h => ?_⟩
  generalize hwt : w.map Symbol.terminal = wt at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    subst hwt
    exact ⟨parseForestOfTerminals g w⟩
  | head hp _ ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨upm, uq, rfl, ⟨fpm⟩, ⟨fq⟩⟩ := f.exists_split
    obtain ⟨up, um, rfl, ⟨fp⟩, ⟨fm⟩⟩ := fpm.exists_split
    exact ⟨(fp.append (.cons (.node hr fm) .nil)).append fq |>
      fun t => by simpa [List.append_assoc] using t⟩

/-- A single symbol `s` derives the terminal word `w` iff there is a parse tree rooted at `s`
yielding `w`. -/
theorem nonempty_parseTree_iff_derives {s : Symbol T g.NT} {w : List T} :
    Nonempty (ParseTree g s w) ↔ g.Derives [s] (w.map .terminal) := by
  constructor
  · rintro ⟨t⟩
    exact t.derives
  · intro h
    obtain ⟨f⟩ := nonempty_parseForest_iff_derives.mpr h
    cases f with
    | cons head tail =>
      cases tail
      exact ⟨by simpa using head⟩

/-- A word belongs to `g.language` iff there is a parse tree rooted at `g.initial` yielding it. -/
theorem nonempty_parseTree_initial_iff_mem_language {w : List T} :
    Nonempty (ParseTree g (.nonterminal g.initial) w) ↔ w ∈ g.language :=
  nonempty_parseTree_iff_derives

end ContextFreeGrammar

/-! ### Ambiguous grammars -/

namespace Cslib.ForMathlib.ContextFreeGrammar

open _root_.ContextFreeGrammar

universe u

variable {T : Type u} {g : ContextFreeGrammar T}

/-- A context-free grammar is ambiguous when some terminal word has two distinct parse trees rooted
at the initial nonterminal. -/
@[expose] def IsAmbiguous (g : ContextFreeGrammar T) : Prop :=
  ∃ (w : List T) (t t' : ParseTree g (.nonterminal g.initial) w), t ≠ t'

/-- A grammar is unambiguous iff every word has at most one parse tree. -/
theorem not_isAmbiguous_iff :
    ¬IsAmbiguous g ↔ ∀ w, Subsingleton (ParseTree g (.nonterminal g.initial) w) := by
  simp only [IsAmbiguous, not_exists, not_not, subsingleton_iff, ne_eq]

/-- A nonterminal has at most one parse tree for `w` if at most one of its right-hand sides has a
parse forest for `w` and that forest is unique. -/
theorem subsingleton_parseTree {A : g.NT} {w : List T}
    (hrule : ∀ rhs rhs', ⟨A, rhs⟩ ∈ g.rules → ⟨A, rhs'⟩ ∈ g.rules →
      Nonempty (ParseForest g rhs w) → Nonempty (ParseForest g rhs' w) → rhs = rhs')
    (hforest : ∀ rhs, ⟨A, rhs⟩ ∈ g.rules → Subsingleton (ParseForest g rhs w)) :
    Subsingleton (ParseTree g (.nonterminal A) w) := by
  refine ⟨fun t t' => ?_⟩
  cases t with
  | node hr c =>
  cases t' with
  | node hr' c' =>
  obtain rfl := hrule _ _ hr hr' ⟨c⟩ ⟨c'⟩
  have := hforest _ hr
  rw [Subsingleton.elim c c']

/-- A parse forest for `s :: α` consists of a parse tree for `s` and a parse forest for `α`. -/
theorem parseForest_exists_eq_cons {s : Symbol T g.NT} {α : List (Symbol T g.NT)} {w : List T}
    (f : ParseForest g (s :: α) w) :
    ∃ (u v : List T) (h : u ++ v = w) (t : ParseTree g s u) (f' : ParseForest g α v),
      f = h ▸ .cons t f' := by
  cases f with
  | cons t f' => exact ⟨_, _, rfl, t, f', rfl⟩

/-- Parse forests for `s :: α` are unique if the word splits uniquely and both parts have unique
parses. -/
theorem subsingleton_parseForest_cons {s : Symbol T g.NT} {α : List (Symbol T g.NT)} {w : List T}
    (hsplit : ∀ u v u' v', u ++ v = w → u' ++ v' = w → Nonempty (ParseTree g s u) →
      Nonempty (ParseTree g s u') → Nonempty (ParseForest g α v) →
      Nonempty (ParseForest g α v') → u = u')
    (hs : ∀ u v, u ++ v = w → Nonempty (ParseForest g α v) → Subsingleton (ParseTree g s u))
    (hα : ∀ u v, u ++ v = w → Nonempty (ParseTree g s u) → Subsingleton (ParseForest g α v)) :
    Subsingleton (ParseForest g (s :: α) w) := by
  refine ⟨fun f f' => ?_⟩
  obtain ⟨u, v, h, t, c, rfl⟩ := parseForest_exists_eq_cons f
  obtain ⟨u', v', h', t', c', rfl⟩ := parseForest_exists_eq_cons f'
  obtain rfl := hsplit u v u' v' h h' ⟨t⟩ ⟨t'⟩ ⟨c⟩ ⟨c'⟩
  obtain rfl := List.append_cancel_left (h.trans h'.symm)
  have := hs u v h ⟨c⟩
  have := hα u v h ⟨t⟩
  rw [Subsingleton.elim t t', Subsingleton.elim c c']

/-- The only word of a parse tree for the terminal `a` is `[a]`. -/
theorem eq_singleton_of_parseTree {a : T} {w : List T} (t : ParseTree g (.terminal a) w) :
    w = [a] := by
  cases t
  rfl

instance subsingleton_parseTree_terminal (a : T) (w : List T) :
    Subsingleton (ParseTree g (.terminal a) w) := by
  refine ⟨fun t t' => ?_⟩
  cases t
  cases t'
  rfl

/-- The only word of a parse forest for the terminals `v` is `v`. -/
theorem eq_of_parseForest_map_terminal {v w : List T}
    (f : ParseForest g (v.map .terminal) w) : w = v :=
  List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj)
    (derives_map_terminal_iff.mp f.derives)

/-- A parse forest for a word of terminals is unique. -/
theorem subsingleton_parseForest_map_terminal (v w : List T) :
    Subsingleton (ParseForest g (v.map .terminal) w) := by
  induction v generalizing w with
  | nil =>
    refine ⟨fun f f' => ?_⟩
    cases f
    cases f'
    rfl
  | cons a v ih =>
    exact subsingleton_parseForest_cons
      (fun _ _ _ _ _ _ ⟨t⟩ ⟨t'⟩ _ _ => (eq_singleton_of_parseTree t).trans
        (eq_singleton_of_parseTree t').symm)
      (fun _ _ _ _ => inferInstance) fun _ v' _ _ => ih v'

/-- Parse forests for `u B v` with terminal words `u`, `v` are unique if the parse trees for `B`
are. -/
theorem subsingleton_parseForest_linear {B : g.NT} {u v w : List T}
    (hB : ∀ x, w = u ++ x ++ v → Subsingleton (ParseTree g (.nonterminal B) x)) :
    Subsingleton (ParseForest g (u.map .terminal ++ .nonterminal B :: v.map .terminal) w) := by
  induction u generalizing w with
  | nil =>
    refine subsingleton_parseForest_cons ?_ ?_ fun _ v' _ _ =>
      subsingleton_parseForest_map_terminal v v'
    · rintro x y x' y' h h' - - ⟨f⟩ ⟨f'⟩
      rw [eq_of_parseForest_map_terminal f] at h
      rw [eq_of_parseForest_map_terminal f'] at h'
      exact List.append_cancel_right (h.trans h'.symm)
    · rintro x y h ⟨f⟩
      exact hB x (by rw [← h, eq_of_parseForest_map_terminal f]; rfl)
  | cons a u ih =>
    refine subsingleton_parseForest_cons
      (fun _ _ _ _ _ _ ⟨t⟩ ⟨t'⟩ _ _ => (eq_singleton_of_parseTree t).trans
        (eq_singleton_of_parseTree t').symm)
      (fun _ _ _ _ => inferInstance) ?_
    rintro x y h ⟨t⟩
    refine ih fun z hz => hB z ?_
    rw [← h, hz, eq_singleton_of_parseTree t]
    rfl

end Cslib.ForMathlib.ContextFreeGrammar
