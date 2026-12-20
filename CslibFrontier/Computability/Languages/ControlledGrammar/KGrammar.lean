/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.ControlledGrammar.Parallel
import CslibFrontier.Computability.Languages.ContextFreePumping

/-!
# `k`-grammars

A `k`-grammar [Dassow, Păun, and Salomaa, Definition 2.10][DassowPaunSalomaa1997] is a
context-free grammar used in a partially parallel mode: apart from the first step, which rewrites
the axiom as usual, every derivation step rewrites exactly `k` occurrences of nonterminals in
parallel, each by some production (not necessarily the same one).

## Main definitions

* `Cslib.Language.KRewrites`: rewriting exactly `n` nonterminal occurrences in parallel.
* `Cslib.Language.KProduces`, `Cslib.Language.kLanguage`: the derivation step and the
  language `L_k(G)` of a `k`-grammar.
* `Cslib.Language.g12`: the grammar `G₁₂` of Example 2.12.

## Main results

* `Cslib.Language.kLanguage_one`: a `1`-grammar generates its context-free language.
* `Cslib.Language.kLanguage_g12_three`: as a `3`-grammar, `G₁₂` generates
  `{aⁿbⁿcⁿ | n ≥ 1}` (Example 2.12).
* `Cslib.Language.not_isContextFree_kLanguage_g12_three`:
  `{aⁿbⁿcⁿ | n ≥ 1}` is not context-free, so neither is `L₃(G₁₂)`.
-/

public section

namespace Cslib.Language

variable {T : Type*}

section KGrammar

variable (g : ContextFreeGrammar T)

/-- `KRewrites g n u v`: `v` arises from `u` by rewriting exactly `n` occurrences of nonterminals
in parallel, each by some production of `g`. -/
inductive KRewrites : ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | nil : KRewrites 0 [] []
  | cons {n : ℕ} (s : Symbol T g.NT) {u v : List (Symbol T g.NT)} :
      KRewrites n u v → KRewrites n (s :: u) (s :: v)
  | rule {n : ℕ} {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {u v : List (Symbol T g.NT)} :
      KRewrites n u v → KRewrites (n + 1) (.nonterminal r.input :: u) (r.output ++ v)

/-- One derivation step of `g` as a `k`-grammar (Definition 2.10): the axiom is rewritten by a
single production, and otherwise exactly `k` nonterminal occurrences are rewritten in parallel. -/
@[expose] def KProduces (k : ℕ) (u v : List (Symbol T g.NT)) : Prop :=
  (u = [.nonterminal g.initial] ∧ ∃ r ∈ g.rules, r.input = g.initial ∧ v = r.output) ∨
    KRewrites g k u v

/-- The language `L_k(G)` of `g` as a `k`-grammar. -/
@[expose] def kLanguage (k : ℕ) : Language T :=
  {w | Relation.ReflTransGen (KProduces g k) [.nonterminal g.initial] (w.map .terminal)}

variable {g}

namespace KRewrites

/-- Rewriting zero positions leaves the sentential form intact. -/
theorem refl : ∀ u : List (Symbol T g.NT), KRewrites g 0 u u
  | [] => .nil
  | s :: u => .cons s (refl u)

/-- Any parallel rewrite at zero positions leaves the sentential form intact. -/
theorem eq_of_eq_zero {n : ℕ} {u v : List (Symbol T g.NT)} (h : KRewrites g n u v)
    (hn : n = 0) : u = v := by
  induction h with
  | nil => rfl
  | cons s _ ih => rw [ih hn]
  | rule _ _ _ => omega

/-- A parallel rewrite can change at most the number of nonterminal occurrences. -/
theorem le_nonterminalCount {n : ℕ} {u v : List (Symbol T g.NT)} (h : KRewrites g n u v) :
    n ≤ nonterminalCount u := by
  induction h with
  | nil => exact le_rfl
  | cons s _ ih =>
    cases s with
    | terminal a => rw [nonterminalCount_cons_terminal]; exact ih
    | nonterminal A => rw [nonterminalCount_cons_nonterminal]; omega
  | rule _ _ ih => rw [nonterminalCount_cons_nonterminal]; omega

/-- An untouched prefix can be prepended to a parallel rewrite. -/
theorem append_left {n : ℕ} {u v : List (Symbol T g.NT)} (h : KRewrites g n u v) :
    ∀ t : List (Symbol T g.NT), KRewrites g n (t ++ u) (t ++ v)
  | [] => h
  | s :: t => .cons s (append_left h t)

private theorem of_replicate_terminal {n : ℕ} {a : T} {u v : List (Symbol T g.NT)} (m : ℕ)
    (h : KRewrites g n (List.replicate m (.terminal a) ++ u) v) :
    ∃ v', v = List.replicate m (.terminal a) ++ v' ∧ KRewrites g n u v' := by
  induction m generalizing v with
  | zero => exact ⟨v, rfl, h⟩
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append] at h
    cases h with
    | cons _ h =>
      obtain ⟨v', rfl, h'⟩ := ih h
      exact ⟨v', rfl, h'⟩

private theorem of_nonterminal_cons {n : ℕ} {A : g.NT} {u v : List (Symbol T g.NT)}
    (h : KRewrites g n (.nonterminal A :: u) v) :
    (∃ v', v = .nonterminal A :: v' ∧ KRewrites g n u v') ∨
      ∃ r ∈ g.rules, ∃ m v', r.input = A ∧ n = m + 1 ∧ v = r.output ++ v' ∧
        KRewrites g m u v' := by
  cases h with
  | cons _ h => exact .inl ⟨_, rfl, h⟩
  | rule hr h => exact .inr ⟨_, hr, _, _, rfl, rfl, rfl, h⟩

end KRewrites

private theorem produces_of_kRewrites {n : ℕ} {u v : List (Symbol T g.NT)}
    (h : KRewrites g n u v) : n = 1 → g.Produces u v := by
    induction h with
    | nil => intro hn; omega
    | cons s _ ih =>
      intro hn
      obtain ⟨r, hr, hrw⟩ := ih hn
      exact ⟨r, hr, hrw.cons s⟩
    | rule hr h _ =>
      intro hn
      rw [h.eq_of_eq_zero (by omega)]
      exact ⟨_, hr, .head _⟩

/-- With `k = 1`, rewriting one nonterminal occurrence is an ordinary context-free step. -/
theorem kRewrites_one_iff {u v : List (Symbol T g.NT)} :
    KRewrites g 1 u v ↔ g.Produces u v := by
  constructor
  · exact fun h => produces_of_kRewrites h rfl
  · rintro ⟨r, hr, hrw⟩
    induction hrw with
    | head s => exact .rule hr (KRewrites.refl s)
    | cons x _ ih => exact .cons x ih

/-- A step of a 1-grammar is an ordinary context-free step. -/
theorem kProduces_one_iff {u v : List (Symbol T g.NT)} :
    KProduces g 1 u v ↔ g.Produces u v := by
  rw [KProduces, kRewrites_one_iff]
  constructor
  · rintro (⟨rfl, r, hr, hin, rfl⟩ | h)
    · refine ⟨r, hr, ?_⟩
      have h := ContextFreeRule.Rewrites.head (r := r) []
      rwa [List.append_nil, hin] at h
    · exact h
  · exact .inr

/-- A `1`-grammar generates exactly its context-free language. -/
theorem kLanguage_one : kLanguage g 1 = g.language := by
  ext w
  have hrel : KProduces g 1 = g.Produces :=
    funext fun _ => funext fun _ => propext kProduces_one_iff
  change Relation.ReflTransGen (KProduces g 1) _ _ ↔ Relation.ReflTransGen g.Produces _ _
  rw [hrel]

end KGrammar

/-! ### Example 2.12 -/

/-- The nonterminals `S, A, B, C` of the grammar `G₁₂`. -/
inductive G12NT
  | S
  | A
  | B
  | C
  deriving DecidableEq

section Example

variable [DecidableEq T] (a b c : T)

/-- The grammar `G₁₂` of Example 2.12: `S → ABC`, `A → aA | a`, `B → bB | b`, `C → cC | c`. -/
abbrev g12 : ContextFreeGrammar T where
  NT := G12NT
  initial := .S
  rules := {⟨.S, [.nonterminal .A, .nonterminal .B, .nonterminal .C]⟩,
    ⟨.A, [.terminal a, .nonterminal .A]⟩, ⟨.A, [.terminal a]⟩,
    ⟨.B, [.terminal b, .nonterminal .B]⟩, ⟨.B, [.terminal b]⟩,
    ⟨.C, [.terminal c, .nonterminal .C]⟩, ⟨.C, [.terminal c]⟩}

variable {a b c}

private theorem g12_rules :
    (g12 a b c).rules = ({⟨.S, [.nonterminal .A, .nonterminal .B, .nonterminal .C]⟩,
    ⟨.A, [.terminal a, .nonterminal .A]⟩, ⟨.A, [.terminal a]⟩,
    ⟨.B, [.terminal b, .nonterminal .B]⟩, ⟨.B, [.terminal b]⟩,
    ⟨.C, [.terminal c, .nonterminal .C]⟩, ⟨.C, [.terminal c]⟩} :
      Finset (ContextFreeRule T G12NT)) := rfl

private theorem g12_rule_A {r : ContextFreeRule T (g12 a b c).NT} (hr : r ∈ (g12 a b c).rules)
    (hin : r.input = G12NT.A) :
    r.output = [.terminal a, .nonterminal .A] ∨ r.output = [.terminal a] := by
  rw [g12_rules] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem g12_rule_B {r : ContextFreeRule T (g12 a b c).NT} (hr : r ∈ (g12 a b c).rules)
    (hin : r.input = G12NT.B) :
    r.output = [.terminal b, .nonterminal .B] ∨ r.output = [.terminal b] := by
  rw [g12_rules] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem g12_rule_C {r : ContextFreeRule T (g12 a b c).NT} (hr : r ∈ (g12 a b c).rules)
    (hin : r.input = G12NT.C) :
    r.output = [.terminal c, .nonterminal .C] ∨ r.output = [.terminal c] := by
  rw [g12_rules] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem g12_rule_S {r : ContextFreeRule T (g12 a b c).NT} (hr : r ∈ (g12 a b c).rules)
    (hin : r.input = G12NT.S) :
    r.output = [.nonterminal .A, .nonterminal .B, .nonterminal .C] := by
  rw [g12_rules] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- The sentential form `aⁿAbⁿBcⁿC`. -/
private def form (a b c : T) (n : ℕ) : List (Symbol T (g12 a b c).NT) :=
  List.replicate n (.terminal a) ++ .nonterminal G12NT.A ::
    (List.replicate n (.terminal b) ++ .nonterminal G12NT.B ::
      (List.replicate n (.terminal c) ++ [.nonterminal G12NT.C]))

/-- The forms reachable in `G₁₂` as a `3`-grammar: the axiom, `aⁿAbⁿBcⁿC`, the words
`aⁿ⁺¹bⁿ⁺¹cⁿ⁺¹`, and blocked forms (one or two nonterminals, none of them `S`). -/
private def Reach (a b c : T) (w : List (Symbol T (g12 a b c).NT)) : Prop :=
  w = [.nonterminal G12NT.S] ∨ (∃ n, w = form a b c n) ∨
    (∃ n, w = (List.replicate (n + 1) a ++ List.replicate (n + 1) b ++
      List.replicate (n + 1) c).map .terminal) ∨
    (0 < nonterminalCount w ∧ nonterminalCount w < 3 ∧ .nonterminal G12NT.S ∉ w)

private theorem reach_step {u v : List (Symbol T (g12 a b c).NT)} (hu : Reach a b c u)
    (h : KProduces (g12 a b c) 3 u v) : Reach a b c v := by
  rcases h with ⟨rfl, r, hr, hin, rfl⟩ | h
  · exact .inr (.inl ⟨0, by rw [g12_rule_S hr hin]; rfl⟩)
  rcases hu with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨-, hlt, -⟩
  · have := h.le_nonterminalCount
    simp at this
  · obtain ⟨v₁, rfl, h₁⟩ := KRewrites.of_replicate_terminal n h
    rcases KRewrites.of_nonterminal_cons h₁ with ⟨v₂, rfl, h₂⟩ |
        ⟨rA, hrA, m, v₂, hinA, hm, rfl, h₂⟩
    · have := h₂.le_nonterminalCount
      simp at this
    obtain rfl : m = 2 := by omega
    obtain ⟨v₃, rfl, h₃⟩ := KRewrites.of_replicate_terminal n h₂
    rcases KRewrites.of_nonterminal_cons h₃ with ⟨v₄, rfl, h₄⟩ |
        ⟨rB, hrB, m, v₄, hinB, hm, rfl, h₄⟩
    · have := h₄.le_nonterminalCount
      simp at this
    obtain rfl : m = 1 := by omega
    obtain ⟨v₅, rfl, h₅⟩ := KRewrites.of_replicate_terminal n h₄
    rcases KRewrites.of_nonterminal_cons h₅ with ⟨v₆, rfl, h₆⟩ |
        ⟨rC, hrC, m, v₆, hinC, hm, rfl, h₆⟩
    · have := h₆.le_nonterminalCount
      simp at this
    obtain rfl : m = 0 := by omega
    obtain rfl := (h₆.eq_of_eq_zero rfl).symm
    rcases g12_rule_A hrA hinA with hA | hA <;> rcases g12_rule_B hrB hinB with hB | hB <;>
      rcases g12_rule_C hrC hinC with hC | hC <;> rw [hA, hB, hC]
    · exact .inr (.inl ⟨n + 1, by simp [form, List.replicate_succ']⟩)
    all_goals first
      | (refine .inr (.inr (.inl ⟨n, ?_⟩)); simp [List.replicate_succ']; done)
      | (refine .inr (.inr (.inr ⟨?_, ?_, ?_⟩)) <;> simp)
  · have := h.le_nonterminalCount
    simp at this
  · have := h.le_nonterminalCount
    omega

private theorem reach_of_derives {w : List (Symbol T (g12 a b c).NT)}
    (h : Relation.ReflTransGen (KProduces (g12 a b c) 3) [.nonterminal G12NT.S] w) :
    Reach a b c w := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hstep ih => exact reach_step ih hstep

private theorem derives_form (n : ℕ) :
    Relation.ReflTransGen (KProduces (g12 a b c) 3) [.nonterminal G12NT.S] (form a b c n) := by
  induction n with
  | zero => exact .single (.inl ⟨rfl, ⟨.S, [.nonterminal .A, .nonterminal .B, .nonterminal .C]⟩,
      by rw [g12_rules]; simp, rfl, rfl⟩)
  | succ n ih =>
    refine ih.tail (.inr ?_)
    have hA : (⟨.A, [.terminal a, .nonterminal .A]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
        (g12 a b c).rules := by rw [g12_rules]; simp
    have hB : (⟨.B, [.terminal b, .nonterminal .B]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
        (g12 a b c).rules := by rw [g12_rules]; simp
    have hC : (⟨.C, [.terminal c, .nonterminal .C]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
        (g12 a b c).rules := by rw [g12_rules]; simp
    have h := (KRewrites.rule hA ((KRewrites.rule hB ((KRewrites.rule hC
      KRewrites.nil).append_left (List.replicate n (.terminal c)))).append_left
        (List.replicate n (.terminal b)))).append_left (List.replicate n (.terminal a))
    convert h using 1 <;> simp [form, List.replicate_succ']

private theorem derives_word (n : ℕ) :
    Relation.ReflTransGen (KProduces (g12 a b c) 3) [.nonterminal G12NT.S]
      ((List.replicate (n + 1) a ++ List.replicate (n + 1) b ++
        List.replicate (n + 1) c).map .terminal) := by
  refine (derives_form n).tail (.inr ?_)
  have hA : (⟨.A, [.terminal a]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
      (g12 a b c).rules := by rw [g12_rules]; simp
  have hB : (⟨.B, [.terminal b]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
      (g12 a b c).rules := by rw [g12_rules]; simp
  have hC : (⟨.C, [.terminal c]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
      (g12 a b c).rules := by rw [g12_rules]; simp
  have h := (KRewrites.rule hA ((KRewrites.rule hB ((KRewrites.rule hC
    KRewrites.nil).append_left (List.replicate n (.terminal c)))).append_left
      (List.replicate n (.terminal b)))).append_left (List.replicate n (.terminal a))
  convert h using 1 <;> simp [form, List.replicate_succ']

/-- **Example 2.12** [DassowPaunSalomaa1997]: as a `3`-grammar, `G₁₂` generates
`{aⁿbⁿcⁿ | n ≥ 1}`. -/
theorem kLanguage_g12_three :
    kLanguage (g12 a b c) 3 = {w | ∃ n, w = List.replicate (n + 1) a ++
      List.replicate (n + 1) b ++ List.replicate (n + 1) c} := by
  ext w
  constructor
  · intro hw
    rcases reach_of_derives hw with h | ⟨n, h⟩ | ⟨n, h⟩ | ⟨hpos, -, -⟩
    · have := congrArg nonterminalCount h
      simp at this
    · have := congrArg nonterminalCount h
      simp [form] at this
    · exact ⟨n, (List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) h)⟩
    · simp at hpos
  · rintro ⟨n, rfl⟩
    exact derives_word n

end Example

/-- **Example 2.12** [DassowPaunSalomaa1997]: if the middle letter differs from both outer
letters, the language of `G₁₂` as a `3`-grammar is not context-free. -/
theorem not_isContextFree_kLanguage_g12_three [DecidableEq T] {a b c : T} (hab : a ≠ b)
    (hbc : b ≠ c) : ¬ (kLanguage (g12 a b c) 3).IsContextFree := by
  rw [kLanguage_g12_three]
  exact not_isContextFree_anbncn hab hbc

end Cslib.Language
