/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Tactic.IntervalCases
import CslibFrontier.Computability.Languages.ContextFreePumping

/-!
# Parallel rules: Indian parallel and Russian parallel grammars

This module formalizes parallel rewriting regimes—kept separate from rule-sequence control
(`RegularControl`) and context conditions (`RandomContext`)—following
[Dassow, Păun, and Salomaa][DassowPaunSalomaa1997] (see also
[Dassow and Păun][DassowPaun1989]):

* **Indian parallel rewriting** (`ContextFreeRule.IndianParallelStep`): applying a context-free
  rule `A → w` replaces *every* occurrence of `A` in the sentential form simultaneously
  (requiring at least one occurrence of `A`).
* **Russian parallel grammars** (`Cslib.Language.RussianParallelGrammar`): productions are
  split into sequential rules (rewriting one occurrence) and parallel rules (rewriting all
  occurrences of the left-hand side simultaneously).

## Main definitions

* `Cslib.Language.ReplaceAll`: simultaneous replacement of every occurrence of a symbol in a list
  by a word (defined without decidable equality).
* `ContextFreeRule.IndianParallelStep`, `ContextFreeGrammar.indianParallelLanguage`,
  `Cslib.Language.IsIndianParallel`: Indian parallel derivation semantics and language family for
  Mathlib `ContextFreeGrammar`s.
* `ContextFreeGrammar.IsLinear`: context-free grammars whose rule right-hand sides contain at
  most one nonterminal.
* `Cslib.Language.RussianParallelGrammar`, `Cslib.Language.RussianParallelGrammar.language`,
  `Cslib.Language.IsRussianParallel`: Russian parallel grammars combining sequential and Indian
  parallel rules, and their language family.

## Main results

* `Cslib.Language.RussianParallelGrammar.language_of_parallelRules_empty`,
  `Cslib.Language.RussianParallelGrammar.language_of_sequentialRules_empty`: specializing a
  Russian parallel grammar to empty parallel or sequential rule sets recovers ordinary context-free
  or Indian parallel languages.
* `Cslib.Language.IsIndianParallel.isRussianParallel`,
  `Cslib.Language.isRussianParallel_of_isContextFree`: every Indian parallel language and every
  context-free language is a Russian parallel language (`L(IP, CF) ⊆ L(RP, CF)` and
  `L(CF) ⊆ L(RP, CF)`).
* `ContextFreeRule.indianParallelStep_iff_rewrites_of_count_le_one`: when `r.input` occurs at
  most once, Indian parallel rewriting coincides with ordinary context-free rewriting.
* `ContextFreeGrammar.indianParallelLanguage_eq_language_of_isLinear`: on every linear
  context-free grammar, Indian parallel derivation generates the exact same language as
  unconstrained context-free derivation.
* `Cslib.Language.powerOfTwoGrammar_indianParallelLanguage`,
  `Cslib.Language.powerOfTwoGrammar_language`, `Cslib.Language.isIndianParallel_powerOfTwo`:
  the two-rule grammar `S → S S`, `S → a` generates `{a^(2^n) | n : ℕ}` under Indian parallel
  semantics (witnessing `IsIndianParallel`, hence `IsRussianParallel`) versus `{a^k | k ≥ 1}`
  under unconstrained context-free semantics.
* `Cslib.Language.copyGrammar_indianParallelLanguage`, `Cslib.Language.isIndianParallel_copy`:
  Example 2.11 of [DassowPaunSalomaa1997], the copy language `{ww | w ∈ Γ⁺}` (the Handbook's
  `w ∈ {a, b}*` should read `w ∈ {a, b}⁺`).
* `Cslib.Language.exists_isIndianParallel_not_isContextFree`: some Indian parallel language is
  not context-free (one half of Theorem 2.9 ii) in [DassowPaunSalomaa1997]).

## References

* [J. Dassow and G. Păun, *Regulated Rewriting in Formal Language Theory*][DassowPaun1989]
* [J. Dassow, G. Păun, and A. Salomaa, *Grammars with Controlled Derivations*, Handbook of Formal
  Languages, Vol. 2, Ch. 3, pp. 101–154][DassowPaunSalomaa1997]
-/

public section

variable {α T N : Type*}

namespace Cslib.Language

/-! ### Simultaneous replacement of all occurrences of a symbol -/

/-- `ReplaceAll a w u v` holds when `v` is obtained from `u` by simultaneously replacing every
occurrence of `a` with `w`. -/
inductive ReplaceAll (a : α) (w : List α) : List α → List α → Prop
  /-- Replacing in the empty word yields the empty word. -/
  | nil : ReplaceAll a w [] []
  /-- Every occurrence of `a` is replaced by `w`. -/
  | cons_eq {u v : List α} : ReplaceAll a w u v → ReplaceAll a w (a :: u) (w ++ v)
  /-- Every symbol distinct from `a` is kept unchanged. -/
  | cons_ne {x : α} {u v : List α} : x ≠ a → ReplaceAll a w u v → ReplaceAll a w (x :: u) (x :: v)

namespace ReplaceAll

/-- Simultaneous replacement is deterministic. -/
theorem unique {a : α} {w u v₁ v₂ : List α} (h₁ : ReplaceAll a w u v₁)
    (h₂ : ReplaceAll a w u v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | nil => cases h₂; rfl
  | cons_eq _ ih =>
    cases h₂ with
    | cons_eq h₂' => rw [ih h₂']
    | cons_ne hne _ => exact (hne rfl).elim
  | cons_ne hne _ ih =>
    cases h₂ with
    | cons_eq _ => exact (hne rfl).elim
    | cons_ne _ h₂' => rw [ih h₂']

/-- If `a` does not occur in `u`, simultaneous replacement leaves `u` unchanged. -/
theorem of_notMem {a : α} {w u : List α} (h : a ∉ u) : ReplaceAll a w u u := by
  induction u with
  | nil => exact .nil
  | cons x u ih =>
    have hx : x ≠ a := fun heq => h (heq ▸ List.mem_cons_self)
    have hu : a ∉ u := fun hm => h (List.mem_cons_of_mem _ hm)
    exact .cons_ne hx (ih hu)

/-- Simultaneous replacement distributes over list concatenation. -/
theorem append {a : α} {w u₁ v₁ u₂ v₂ : List α} (h₁ : ReplaceAll a w u₁ v₁)
    (h₂ : ReplaceAll a w u₂ v₂) : ReplaceAll a w (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons_eq _ ih => simpa [List.append_assoc] using ReplaceAll.cons_eq ih
  | cons_ne hne _ ih => exact .cons_ne hne ih

/-- Simultaneous replacement on `List.replicate k a` yields `(List.replicate k w).flatten`. -/
theorem replicate_self (a : α) (w : List α) (k : ℕ) :
    ReplaceAll a w (List.replicate k a) (List.replicate k w).flatten := by
  induction k with
  | zero => exact .nil
  | succ k ih => simpa [List.replicate_succ] using ReplaceAll.cons_eq ih

/-- With decidable equality, `ReplaceAll a w u v` agrees with `List.flatMap`. -/
theorem iff_eq_flatMap [DecidableEq α] {a : α} {w u v : List α} :
    ReplaceAll a w u v ↔ v = u.flatMap (fun x => if x = a then w else [x]) := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons_eq _ ih => simp [ih]
    | cons_ne hne _ ih => simp [hne, ih]
  · rintro rfl
    induction u with
    | nil => exact .nil
    | cons x u ih =>
      by_cases hx : x = a
      · subst hx; simpa using ReplaceAll.cons_eq ih
      · simpa [hx] using ReplaceAll.cons_ne hx ih

end ReplaceAll

/-- Number of nonterminal occurrences in a sentential form. -/
@[expose] def nonterminalCount (u : List (Symbol T N)) : ℕ :=
  u.countP fun | .nonterminal _ => true | .terminal _ => false

@[simp] theorem nonterminalCount_nil : nonterminalCount ([] : List (Symbol T N)) = 0 := rfl

@[simp] theorem nonterminalCount_append (u v : List (Symbol T N)) :
    nonterminalCount (u ++ v) = nonterminalCount u + nonterminalCount v :=
  List.countP_append

@[simp] theorem nonterminalCount_terminal (a : T) :
    nonterminalCount ([Symbol.terminal a] : List (Symbol T N)) = 0 := rfl

@[simp] theorem nonterminalCount_nonterminal (A : N) :
    nonterminalCount ([Symbol.nonterminal A] : List (Symbol T N)) = 1 := rfl

@[simp] theorem nonterminalCount_cons_terminal (a : T) (u : List (Symbol T N)) :
    nonterminalCount (.terminal a :: u) = nonterminalCount u := by
  simp [nonterminalCount]

@[simp] theorem nonterminalCount_cons_nonterminal (A : N) (u : List (Symbol T N)) :
    nonterminalCount (.nonterminal A :: u) = nonterminalCount u + 1 := by
  simp [nonterminalCount]

@[simp] theorem nonterminalCount_replicate_terminal (n : ℕ) (a : T) :
    nonterminalCount (List.replicate n (Symbol.terminal a : Symbol T N)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, nonterminalCount_cons_terminal, ih]

@[simp] theorem nonterminalCount_map_terminal (w : List T) :
    nonterminalCount (w.map (Symbol.terminal : T → Symbol T N)) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, nonterminalCount_cons_terminal, ih]

end Cslib.Language

/-! ### Indian parallel derivations -/

open Cslib.Language

/-- One Indian parallel step by context-free rule `r`: `r.input` occurs at least once in `u` and
every occurrence of `r.input` in `u` is replaced simultaneously by `r.output`
[Dassow, Păun, and Salomaa][DassowPaunSalomaa1997]. -/
@[expose] def ContextFreeRule.IndianParallelStep (r : ContextFreeRule T N)
    (u v : List (Symbol T N)) : Prop :=
  Symbol.nonterminal r.input ∈ u ∧ ReplaceAll (.nonterminal r.input) r.output u v

/-- When `r.input` occurs at most once in `u`, Indian parallel rewriting coincides with ordinary
context-free rewriting. -/
theorem ContextFreeRule.indianParallelStep_iff_rewrites_of_count_le_one [DecidableEq T]
    [DecidableEq N] (r : ContextFreeRule T N) {u v : List (Symbol T N)}
    (hcnt : u.count (Symbol.nonterminal r.input) ≤ 1) :
    r.IndianParallelStep u v ↔ r.Rewrites u v := by
  have hrep_parts (p q : List (Symbol T N)) (hu : u = p ++ [.nonterminal r.input] ++ q) :
      ReplaceAll (.nonterminal r.input) r.output u (p ++ r.output ++ q) := by
    subst hu
    have hcount_pq : p.count (Symbol.nonterminal r.input) +
        q.count (Symbol.nonterminal r.input) = 0 := by
      simp only [List.count_append, List.count_singleton_self] at hcnt
      omega
    have hp : Symbol.nonterminal r.input ∉ p :=
      List.count_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hcount_pq)
    have hq : Symbol.nonterminal r.input ∉ q :=
      List.count_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hcount_pq)
    simpa [List.append_assoc] using
      (ReplaceAll.of_notMem hp).append (.cons_eq (ReplaceAll.of_notMem hq))
  constructor
  · rintro ⟨hmem, hrep⟩
    obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hmem
    have hv : v = p ++ r.output ++ q :=
      hrep.unique (hrep_parts p q (by simp [List.append_assoc]))
    rw [hv]
    simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r p q
  · intro hrew
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    exact ⟨by simp, hrep_parts p q rfl⟩

/-- One Indian parallel step of a Mathlib `ContextFreeGrammar`. -/
@[expose] def ContextFreeGrammar.IndianParallelProduces (g : ContextFreeGrammar T)
    (u v : List (Symbol T g.NT)) : Prop :=
  ∃ r ∈ g.rules, r.IndianParallelStep u v

/-- Multi-step Indian parallel derivation of a Mathlib `ContextFreeGrammar`. -/
abbrev ContextFreeGrammar.IndianParallelDerives (g : ContextFreeGrammar T) :
    List (Symbol T g.NT) → List (Symbol T g.NT) → Prop :=
  Relation.ReflTransGen g.IndianParallelProduces

/-- The language generated by a `ContextFreeGrammar` under Indian parallel derivations. -/
@[expose] def ContextFreeGrammar.indianParallelLanguage (g : ContextFreeGrammar T) :
    _root_.Language T :=
  {w | g.IndianParallelDerives [.nonterminal g.initial] (w.map Symbol.terminal)}

/-- A context-free grammar is linear when every rule right-hand side has at most one nonterminal. -/
@[expose] def ContextFreeGrammar.IsLinear (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, nonterminalCount r.output ≤ 1

private lemma count_nonterminal_le_nonterminalCount [DecidableEq T] [DecidableEq N]
    (u : List (Symbol T N)) (A : N) :
    u.count (Symbol.nonterminal A) ≤ nonterminalCount u := by
  rw [List.count_eq_countP, nonterminalCount]
  refine List.countP_mono_left fun s _ h => ?_
  cases s <;> simp [beq_iff_eq] at h ⊢

private lemma nonterminalCount_le_one_of_rewrites {r : ContextFreeRule T N}
    {u v : List (Symbol T N)} (hr : nonterminalCount r.output ≤ 1)
    (hu : nonterminalCount u ≤ 1) (hrew : r.Rewrites u v) : nonterminalCount v ≤ 1 := by
  obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
  simp only [nonterminalCount_append, nonterminalCount_nonterminal] at hu ⊢
  omega

private lemma nonterminalCount_le_one_of_derives {g : ContextFreeGrammar T} (hlin : g.IsLinear)
    {u v : List (Symbol T g.NT)} (hu : nonterminalCount u ≤ 1) (hder : g.Derives u v) :
    nonterminalCount v ≤ 1 := by
  induction hder with
  | refl => exact hu
  | tail _ hp ih =>
    obtain ⟨r, hr, hrew⟩ := hp
    exact nonterminalCount_le_one_of_rewrites (hlin r hr) ih hrew

/-- On a linear context-free grammar, Indian parallel derivations and ordinary context-free
derivations generate the exact same language. -/
theorem ContextFreeGrammar.indianParallelLanguage_eq_language_of_isLinear
    (g : ContextFreeGrammar T) (hlin : g.IsLinear) :
    g.indianParallelLanguage = g.language := by
  classical
  have hstep (u v : List (Symbol T g.NT)) (hu : nonterminalCount u ≤ 1) :
      g.IndianParallelProduces u v ↔ g.Produces u v := by
    refine exists_congr fun r => and_congr_right fun _ => ?_
    exact r.indianParallelStep_iff_rewrites_of_count_le_one
      ((count_nonterminal_le_nonterminalCount u r.input).trans hu)
  have hder (u v : List (Symbol T g.NT)) (hu : nonterminalCount u ≤ 1) :
      g.IndianParallelDerives u v ↔ g.Derives u v := by
    constructor
    · intro h
      induction h with
      | refl => exact .refl _
      | @tail b c _ hlast ih =>
        exact ih.trans_produces
          ((hstep b c (nonterminalCount_le_one_of_derives hlin hu ih)).mp hlast)
    · intro h
      induction h with
      | refl => exact .refl
      | @tail b c hprev hlast ih =>
        exact ih.tail
          ((hstep b c (nonterminalCount_le_one_of_derives hlin hu hprev)).mpr hlast)
  ext w
  exact hder [.nonterminal g.initial] (w.map Symbol.terminal) le_rfl

namespace Cslib.Language

/-- Languages generated by Indian parallel context-free grammars (`L(IP, CF)`). -/
@[expose] def IsIndianParallel (L : _root_.Language T) : Prop :=
  ∃ g : ContextFreeGrammar T, g.indianParallelLanguage = L

/-! ### Russian parallel grammars -/

/-- A Russian parallel grammar over terminal alphabet `T`
[Dassow, Păun, and Salomaa][DassowPaunSalomaa1997]: context-free productions are
split into sequential rules (rewriting one occurrence) and parallel rules (Indian parallel
rewriting of all occurrences). -/
structure RussianParallelGrammar (T : Type*) where
  /-- The nonterminal alphabet. -/
  NT : Type
  /-- The start nonterminal. -/
  initial : NT
  /-- Rules applied sequentially (ordinary context-free rewriting). -/
  sequentialRules : Finset (ContextFreeRule T NT)
  /-- Rules applied in Indian parallel mode (all occurrences simultaneously). -/
  parallelRules : Finset (ContextFreeRule T NT)

namespace RussianParallelGrammar

variable (G : RussianParallelGrammar T)

/-- One step of a Russian parallel grammar: either a sequential rule or a parallel rule. -/
@[expose] def Produces (u v : List (Symbol T G.NT)) : Prop :=
  (∃ r ∈ G.sequentialRules, r.Rewrites u v) ∨ (∃ r ∈ G.parallelRules, r.IndianParallelStep u v)

/-- Multi-step derivation in a Russian parallel grammar. -/
abbrev Derives : List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
  Relation.ReflTransGen G.Produces

/-- The language generated by a Russian parallel grammar. -/
@[expose] def language : _root_.Language T :=
  {w | G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)}

/-- Without parallel rules (`parallelRules = ∅`), a Russian parallel grammar reduces to the
ordinary Mathlib `ContextFreeGrammar` on `sequentialRules`. -/
theorem language_of_parallelRules_empty (hpar : G.parallelRules = ∅) :
    G.language = ({ NT := G.NT, initial := G.initial, rules := G.sequentialRules } :
      ContextFreeGrammar T).language := by
  have h : G.Produces = ({ NT := G.NT, initial := G.initial, rules := G.sequentialRules } :
      ContextFreeGrammar T).Produces := by
    funext u v
    simp [Produces, ContextFreeGrammar.Produces, hpar]
  ext w
  change G.Derives _ _ ↔ _
  simp only [Derives, ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.Derives, h]

/-- Without sequential rules (`sequentialRules = ∅`), a Russian parallel grammar reduces to the
Indian parallel language of `parallelRules`. -/
theorem language_of_sequentialRules_empty (hseq : G.sequentialRules = ∅) :
    G.language = ({ NT := G.NT, initial := G.initial, rules := G.parallelRules } :
      ContextFreeGrammar T).indianParallelLanguage := by
  have h : G.Produces = ({ NT := G.NT, initial := G.initial, rules := G.parallelRules } :
      ContextFreeGrammar T).IndianParallelProduces := by
    funext u v
    simp [Produces, ContextFreeGrammar.IndianParallelProduces, hseq]
  ext w
  change G.Derives _ _ ↔ _
  simp only [Derives, ContextFreeGrammar.indianParallelLanguage,
    ContextFreeGrammar.IndianParallelDerives, h]
  rfl

end RussianParallelGrammar

/-- Languages generated by Russian parallel grammars (`L(RP, CF)`). -/
@[expose] def IsRussianParallel (L : _root_.Language T) : Prop :=
  ∃ G : RussianParallelGrammar T, G.language = L

/-- Every Indian parallel language is a Russian parallel language (`L(IP, CF) ⊆ L(RP, CF)`). -/
theorem IsIndianParallel.isRussianParallel {L : _root_.Language T} (h : IsIndianParallel L) :
    IsRussianParallel L := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨⟨g.NT, g.initial, ∅, g.rules⟩,
    RussianParallelGrammar.language_of_sequentialRules_empty _ rfl⟩

/-- Every context-free language is a Russian parallel language (`L(CF) ⊆ L(RP, CF)`). -/
theorem isRussianParallel_of_isContextFree {L : _root_.Language T} (h : L.IsContextFree) :
    IsRussianParallel L := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨⟨g.NT, g.initial, g.rules, ∅⟩,
    RussianParallelGrammar.language_of_parallelRules_empty _ rfl⟩

/-! ### Classical Indian parallel witness: `{a^(2^n)}` vs unconstrained `{a^k | k ≥ 1}` -/

open Classical in
/-- The classical two-rule grammar `S → S S`, `S → a` over terminal `a : T`
[Dassow, Păun, and Salomaa][DassowPaunSalomaa1997]. Under Indian parallel semantics it
generates `{a^(2^n) | n : ℕ}`; under unconstrained context-free semantics it generates all
nonempty powers `{a^k | 0 < k}`. -/
noncomputable abbrev powerOfTwoGrammar (a : T) : ContextFreeGrammar T where
  NT := Unit
  initial := ()
  rules := {⟨(), [.nonterminal (), .nonterminal ()]⟩, ⟨(), [.terminal a]⟩}

private lemma powerOfTwoGrammar_indianParallel_inv (a : T) {x : List (Symbol T Unit)}
    (hder : (powerOfTwoGrammar a).IndianParallelDerives [.nonterminal ()] x) :
    (∃ n : ℕ, x = List.replicate (2 ^ n) (Symbol.nonterminal (T := T) ())) ∨
      (∃ n : ℕ, x = (List.replicate (2 ^ n) a).map (Symbol.terminal (N := Unit))) := by
  classical
  induction hder with
  | refl => exact Or.inl ⟨0, rfl⟩
  | @tail u v _ hstep ih =>
    obtain ⟨r, hr, hmem, hrep⟩ := hstep
    have hr' : r = ⟨(), [.nonterminal (), .nonterminal ()]⟩ ∨ r = ⟨(), [.terminal a]⟩ := by
      simpa [powerOfTwoGrammar] using hr
    rcases ih with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rcases hr' with rfl | rfl
      · have hy := hrep.unique (ReplaceAll.replicate_self _ (List.replicate 2 _) (2 ^ n))
        rw [List.flatten_replicate_replicate] at hy
        exact Or.inl ⟨n + 1, by simpa [Nat.pow_succ] using hy⟩
      · have hy := hrep.unique (ReplaceAll.replicate_self _ _ (2 ^ n))
        exact Or.inr ⟨n, by simpa [List.map_replicate] using hy⟩
    · simp at hmem

/-- Under Indian parallel derivations, `powerOfTwoGrammar a` generates `{a^(2^n) | n : ℕ}`. -/
theorem powerOfTwoGrammar_indianParallelLanguage (a : T) :
    (powerOfTwoGrammar a).indianParallelLanguage =
      {w | ∃ n : ℕ, w = List.replicate (2 ^ n) a} := by
  classical
  ext w
  change (powerOfTwoGrammar a).IndianParallelDerives _ _ ↔ _
  constructor
  · intro hder
    rcases powerOfTwoGrammar_indianParallel_inv a hder with ⟨n, hnt⟩ | ⟨n, ht⟩
    · have hmem : Symbol.nonterminal (T := T) () ∈ w.map Symbol.terminal := by
        rw [hnt]
        exact List.mem_replicate.mpr ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos n), rfl⟩
      simp at hmem
    · exact ⟨n, List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) ht⟩
  · rintro ⟨n, rfl⟩
    have hpow : ∀ k : ℕ, (powerOfTwoGrammar a).IndianParallelDerives
        [.nonterminal ()] (List.replicate (2 ^ k) (.nonterminal ())) := by
      intro k
      induction k with
      | zero => exact .refl
      | succ k ih =>
        refine ih.tail ⟨⟨(), [.nonterminal (), .nonterminal ()]⟩,
          Finset.mem_insert_self _ _,
          List.mem_replicate.mpr ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k), rfl⟩, ?_⟩
        have hrep := ReplaceAll.replicate_self (Symbol.nonterminal (T := T) ())
          (List.replicate 2 (.nonterminal ())) (2 ^ k)
        rw [List.flatten_replicate_replicate] at hrep
        simpa [Nat.pow_succ] using hrep
    refine (hpow n).tail ⟨⟨(), [.terminal a]⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      List.mem_replicate.mpr ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos n), rfl⟩, ?_⟩
    simpa [List.map_replicate] using
      ReplaceAll.replicate_self (Symbol.nonterminal (T := T) ()) [.terminal a] (2 ^ n)

/-- The language `{a^(2^n) | n : ℕ}` is Indian parallel (and hence Russian parallel). -/
theorem isIndianParallel_powerOfTwo (a : T) :
    IsIndianParallel {w : List T | ∃ n : ℕ, w = List.replicate (2 ^ n) a} :=
  ⟨powerOfTwoGrammar a, powerOfTwoGrammar_indianParallelLanguage a⟩

/-- Under ordinary unconstrained context-free derivations, `powerOfTwoGrammar a` generates all
nonempty powers `{a^k | 0 < k}`. -/
theorem powerOfTwoGrammar_language (a : T) :
    (powerOfTwoGrammar a).language = {w | ∃ k : ℕ, 0 < k ∧ w = List.replicate k a} := by
  classical
  ext w
  change (powerOfTwoGrammar a).Derives _ _ ↔ _
  constructor
  · intro hder
    have hinv : ∀ x, (powerOfTwoGrammar a).Derives [.nonterminal ()] x →
        0 < x.length ∧ ∀ s ∈ x, s = .nonterminal () ∨ s = .terminal a := by
      intro x hx
      induction hx with
      | refl => exact ⟨by simp, by simp⟩
      | tail _ hstep ih =>
        obtain ⟨r, hr, hrew⟩ := hstep
        obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
        have hr' : r = ⟨(), [.nonterminal (), .nonterminal ()]⟩ ∨ r = ⟨(), [.terminal a]⟩ := by
          simpa [powerOfTwoGrammar] using hr
        refine ⟨?_, ?_⟩
        · rcases hr' with rfl | rfl <;> simp
        · intro s hs
          simp only [List.mem_append] at hs
          rcases hs with (hp | ho) | hq
          · exact ih.2 s (by rw [hpq]; simp [hp])
          · rcases hr' with rfl | rfl <;> simp at ho <;> simp [ho]
          · exact ih.2 s (by rw [hpq]; simp [hq])
    have ⟨hlen, hmem⟩ := hinv (w.map Symbol.terminal) hder
    refine ⟨w.length, by simpa using hlen, List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩⟩
    rcases hmem (.terminal x) (List.mem_map_of_mem hx) with hnt | ht
    · cases hnt
    · exact Symbol.terminal.inj ht
  · rintro ⟨k, hk, rfl⟩
    have hnt : ∀ m : ℕ, (powerOfTwoGrammar a).Derives [.nonterminal ()]
        (List.replicate (m + 1) (.nonterminal ())) := by
      intro m
      induction m with
      | zero => exact .refl _
      | succ m ih =>
        refine ih.trans_produces ⟨⟨(), [.nonterminal (), .nonterminal ()]⟩,
          Finset.mem_insert_self _ _, ?_⟩
        simpa [List.replicate_succ] using
          ContextFreeRule.Rewrites.head (r := ⟨(), [.nonterminal (), .nonterminal ()]⟩)
            (List.replicate m (.nonterminal ()))
    have hterm : ∀ m : ℕ, (powerOfTwoGrammar a).Derives
        (List.replicate m (.nonterminal ())) (List.replicate m (.terminal a)) := by
      intro m
      induction m with
      | zero => exact .refl _
      | succ m ih =>
        have hstep : (powerOfTwoGrammar a).Produces
            (List.replicate (m + 1) (.nonterminal ()))
            ([.terminal a] ++ List.replicate m (.nonterminal ())) :=
          ⟨⟨(), [.terminal a]⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            by simpa [List.replicate_succ] using
              ContextFreeRule.Rewrites.head (r := ⟨(), [.terminal a]⟩)
                (List.replicate m (.nonterminal ()))⟩
        exact hstep.trans_derives
          (by simpa [List.replicate_succ] using ih.append_left [.terminal a])
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simpa [List.map_replicate] using (hnt m).trans (hterm (m + 1))

private example : [true, true, true] ∈ (powerOfTwoGrammar true).language ∧
    [true, true, true] ∉ (powerOfTwoGrammar true).indianParallelLanguage := by
  rw [powerOfTwoGrammar_language, powerOfTwoGrammar_indianParallelLanguage]
  refine ⟨⟨3, by omega, rfl⟩, ?_⟩
  rintro ⟨n, h⟩
  have hlen := congrArg List.length h
  simp only [List.length_cons, List.length_nil, List.length_replicate] at hlen
  have h1 : n ≤ 2 := by
    by_contra hgt
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  interval_cases n <;> simp at hlen

/-- **Indian parallel languages need not be context-free** ([Dassow, Păun, and Salomaa,
Theorem 2.9 ii)][DassowPaunSalomaa1997], one half of the incomparability): over any alphabet,
`{a^(2^n) | n : ℕ}` is Indian parallel but not context-free. -/
theorem exists_isIndianParallel_not_isContextFree (a : T) :
    ∃ L : _root_.Language T, IsIndianParallel L ∧ ¬ L.IsContextFree :=
  ⟨_, isIndianParallel_powerOfTwo a, not_isContextFree_pow2 a⟩

/-! ### The copy language `{ww}` (Example 2.11 of Dassow, Păun, and Salomaa) -/

open Classical in
/-- The Indian parallel grammar of [Dassow, Păun, and Salomaa, Example 2.11][DassowPaunSalomaa1997]
over a finite set `Γ` of letters: nonterminals `S = false` and `A = true`, and rules `S → AA`,
`A → cA`, and `A → c` for each `c ∈ Γ`. -/
noncomputable abbrev copyGrammar (Γ : Finset T) : ContextFreeGrammar T where
  NT := Bool
  initial := false
  rules := insert ⟨false, [.nonterminal true, .nonterminal true]⟩
    (Γ.image (fun c => ⟨true, [.terminal c, .nonterminal true]⟩) ∪
      Γ.image (fun c => ⟨true, [.terminal c]⟩))

private lemma mem_copyGrammar_rules {Γ : Finset T} {r : ContextFreeRule T Bool} :
    r ∈ (copyGrammar Γ).rules ↔ r = ⟨false, [.nonterminal true, .nonterminal true]⟩ ∨
      (∃ c ∈ Γ, r = ⟨true, [.terminal c, .nonterminal true]⟩) ∨
      ∃ c ∈ Γ, r = ⟨true, [.terminal c]⟩ := by
  simp only [copyGrammar, Finset.mem_insert, Finset.mem_union, Finset.mem_image, eq_comm]

private lemma flatMap_map_terminal [DecidableEq (Symbol T Bool)] (u : List T) (n : Bool)
    (w : List (Symbol T Bool)) :
    (u.map Symbol.terminal).flatMap (fun x => if x = .nonterminal n then w else [x]) =
      u.map Symbol.terminal := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [ih]

private lemma copyGrammar_inv {Γ : Finset T} {x : List (Symbol T Bool)}
    (hder : (copyGrammar Γ).IndianParallelDerives [.nonterminal false] x) :
    x = [.nonterminal false] ∨
      (∃ u : List T, (∀ c ∈ u, c ∈ Γ) ∧
        x = u.map .terminal ++ .nonterminal true :: (u.map .terminal ++ [.nonterminal true])) ∨
      ∃ u : List T, u ≠ [] ∧ (∀ c ∈ u, c ∈ Γ) ∧ x = u.map .terminal ++ u.map .terminal := by
  classical
  induction hder with
  | refl => exact Or.inl rfl
  | @tail y z _ hstep ih =>
    obtain ⟨r, hr, hmem, hrep⟩ := hstep
    rw [ReplaceAll.iff_eq_flatMap] at hrep
    subst hrep
    rcases mem_copyGrammar_rules.mp hr with rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;>
      rcases ih with rfl | ⟨u, hu, rfl⟩ | ⟨u, hne, hu, rfl⟩ <;>
      simp only [List.mem_append, List.mem_cons, List.mem_map, reduceCtorEq, and_false,
        exists_false, false_or, or_false, Symbol.nonterminal.injEq, Bool.false_eq_true,
        Bool.true_eq_false, List.not_mem_nil, or_self] at hmem
    · exact Or.inr (Or.inl ⟨[], by simp, by simp⟩)
    · refine Or.inr (Or.inl ⟨u ++ [c], ?_, ?_⟩)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        exacts [hu x hx, by simpa [List.mem_singleton.mp hx] using hc]
      · simp [List.flatMap_append, flatMap_map_terminal]
    · refine Or.inr (Or.inr ⟨u ++ [c], by simp, ?_, ?_⟩)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        exacts [hu x hx, by simpa [List.mem_singleton.mp hx] using hc]
      · simp [List.flatMap_append, flatMap_map_terminal]

/-- **The copy language is Indian parallel** ([Dassow, Păun, and Salomaa,
Example 2.11][DassowPaunSalomaa1997]): `copyGrammar Γ` generates `{ww | w ∈ Γ⁺}` under Indian
parallel derivations. The Handbook writes `{ww | w ∈ {a, b}*}`, but the empty word is not
generated, because the nonterminal `A` has no erasing rule. -/
theorem copyGrammar_indianParallelLanguage (Γ : Finset T) :
    (copyGrammar Γ).indianParallelLanguage =
      {w | ∃ u : List T, u ≠ [] ∧ (∀ c ∈ u, c ∈ Γ) ∧ w = u ++ u} := by
  classical
  ext w
  change (copyGrammar Γ).IndianParallelDerives _ _ ↔ _
  constructor
  · intro hder
    rcases copyGrammar_inv hder with h | ⟨u, _, h⟩ | ⟨u, hne, hu, h⟩
    · rcases w with _ | ⟨c, w⟩ <;> simp at h
    · have hA : Symbol.nonterminal (T := T) true ∈ w.map Symbol.terminal := by
        rw [h]; simp
      simp at hA
    · refine ⟨u, hne, hu, List.map_injective_iff.mpr
        (fun _ _ h => Symbol.terminal.inj (N := Bool) h) ?_⟩
      simpa using h
  · rintro ⟨u, hne, hu, rfl⟩
    have hpre : ∀ v : List T, (∀ c ∈ v, c ∈ Γ) → (copyGrammar Γ).IndianParallelDerives
        [.nonterminal false]
        (v.map .terminal ++ .nonterminal true :: (v.map .terminal ++ [.nonterminal true])) := by
      intro v
      induction v using List.reverseRecOn with
      | nil =>
        intro _
        refine Relation.ReflTransGen.single ⟨⟨false, [.nonterminal true, .nonterminal true]⟩,
          mem_copyGrammar_rules.mpr (Or.inl rfl), by simp, ?_⟩
        rw [ReplaceAll.iff_eq_flatMap]
        simp
      | append_singleton v c ih =>
        intro hv
        refine (ih fun x hx => hv x (by simp [hx])).tail
          ⟨⟨true, [.terminal c, .nonterminal true]⟩,
            mem_copyGrammar_rules.mpr (Or.inr (Or.inl ⟨c, hv c (by simp), rfl⟩)), by simp, ?_⟩
        rw [ReplaceAll.iff_eq_flatMap]
        simp [List.flatMap_append, flatMap_map_terminal]
    obtain ⟨v, c, rfl⟩ : ∃ v c, u = v ++ [c] :=
      ⟨u.dropLast, u.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    refine (hpre v fun x hx => hu x (by simp [hx])).tail
      ⟨⟨true, [.terminal c]⟩,
        mem_copyGrammar_rules.mpr (Or.inr (Or.inr ⟨c, hu c (by simp), rfl⟩)), by simp, ?_⟩
    rw [ReplaceAll.iff_eq_flatMap]
    simp [List.flatMap_append, flatMap_map_terminal]

/-- The copy language `{ww | w ∈ Γ⁺}` is Indian parallel. -/
theorem isIndianParallel_copy (Γ : Finset T) :
    IsIndianParallel {w : List T | ∃ u : List T, u ≠ [] ∧ (∀ c ∈ u, c ∈ Γ) ∧ w = u ++ u} :=
  ⟨copyGrammar Γ, copyGrammar_indianParallelLanguage Γ⟩

end Cslib.Language
