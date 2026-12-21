/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.ContextFreePumping
public import CslibFrontier.Computability.Languages.ET0L
public import CslibFrontier.Computability.Languages.GrammarSystems.Basic
import Cslib.Foundations.Relation.Termination
import CslibFrontier.Foundations.Computability.ContextFreeParseTree

/-!
# Terminal-mode generative capacity of cooperating distributed grammar systems

This module proves the Csuhaj-Varjú–Dassow characterization [CsuhajVarjuDassow1990] reported in
[DassowPaunRozenberg1997, §3.3]: for cooperating distributed (`CD`) grammar systems operating in
terminal (`t`) mode,

$$\mathrm{CF} = \mathrm{CD}_1(t) = \mathrm{CD}_2(t) \subsetneq \mathrm{CD}_3(t) =
  \mathrm{CD}_n(t) = \mathrm{CD}_\infty(t) = \mathrm{ET0L} \qquad (n \ge 3),$$

where the strict inclusion holds over every nonempty terminal alphabet `T` (witnessed by
`Cslib.Language.pow2 a = {a^{2^n} | n ∈ ℕ}`).

## Main results

* `Cslib.cdLanguageClass_one_terminal`: `CD_1(t) = CF`.
* `Cslib.cdLanguageClass_two_terminal`: `CD_2(t) = CF` (two-component collapse).
* `Cslib.CDGrammarSystem.isET0L_language_terminal`: every `t`-mode `CD` language is `ET0L`
  (`CD_∞(t) ⊆ ET0L`).
* `Cslib.Language.IsET0L.mem_cdLanguageClass_three_terminal`: every `ET0L` language is generated
  by a 3-component `t`-mode `CD` grammar system (`ET0L ⊆ CD_3(t)`).
* `Cslib.cdLanguageClass_terminal_eq_isET0L`: `CD_n(t) = ET0L` for all `n ≥ 3`.
* `Cslib.cdLanguageClassInf_terminal_eq_isET0L`: `CD_∞(t) = ET0L`.
* `Cslib.pow2_mem_cdLanguageClass_three_terminal`: `{a^{2^n} | n ∈ ℕ} ∈ CD_3(t)`.
* `Cslib.cdLanguageClass_two_terminal_ssubset_three`: `CD_2(t) ⊂ CD_3(t)` over any nonempty
  alphabet `T`.
* `Cslib.contextFree_ssubset_isET0L`: `CF ⊂ ET0L` over any nonempty alphabet `T`.

## References

* [E. Csuhaj-Varjú and J. Dassow, *On Cooperating/Distributed Grammar
  Systems*][CsuhajVarjuDassow1990]
* [J. Dassow, G. Păun, and G. Rozenberg, *Grammar Systems*, Handbook of Formal Languages,
  Vol. 2, Ch. 4][DassowPaunRozenberg1997]
* [G. Rozenberg, *Extension of Tabled 0L-Systems and Languages*][Rozenberg1973]
-/

public section

namespace Cslib

variable {T : Type*}

/-! ### Shared helpers: active alphabets and bipartite `t`-mode phases -/

section SharedHelpers

open Classical in
/-- Finite set of nonterminals occurring in `Γ.initial` or in the right-hand side of any rule. -/
private noncomputable def activeNT (Γ : CDGrammarSystem T) : Finset Γ.NT :=
  insert Γ.initial (Γ.unionCFG.rules.biUnion fun r =>
    (r.output.filterMap fun | .nonterminal B => some B | .terminal _ => none).toFinset)

private theorem mem_activeNT_of_derives {Γ : CDGrammarSystem T} {mode : DerivationMode}
    {u : List (Symbol T Γ.NT)} (h : Γ.Derives mode [.nonterminal Γ.initial] u) :
    ∀ A : Γ.NT, Symbol.nonterminal A ∈ u → A ∈ activeNT Γ := by
  classical
  have h' := Γ.unionCFG_derives_of_derives h
  clear h
  induction h' with
  | refl => exact fun A hA => (by simpa using hA : A = Γ.initial) ▸ Finset.mem_insert_self _ _
  | tail _ hprod ih =>
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨_, _, rfl, rfl⟩ := hrw.exists_parts
    intro A hA
    simp only [List.mem_append] at hA
    rcases hA with (hp | hrout) | hq
    · exact ih A (by simp [hp])
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨r, hr, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.nonterminal A, hrout, rfl⟩)⟩)
    · exact ih A (by simp [hq])

open Classical in
/-- Finite set of terminals occurring in the right-hand side of any rule of `Γ`. -/
private noncomputable def activeTerm (Γ : CDGrammarSystem T) : Finset T :=
  Γ.unionCFG.rules.biUnion fun r =>
    (r.output.filterMap fun | .terminal a => some a | .nonterminal _ => none).toFinset

open Classical in
private noncomputable def domComp (Γ : CDGrammarSystem T) (i : Fin Γ.degree) : Finset Γ.NT :=
  (Γ.components i).image (·.input)

private theorem normal_iff_notMem_domComp (Γ : CDGrammarSystem T) (i : Fin Γ.degree)
    (v : List (Symbol T Γ.NT)) :
    Relation.Normal (Γ.component i).Produces v ↔
      ∀ A : Γ.NT, Symbol.nonterminal A ∈ v → A ∉ domComp Γ i := by
  classical
  simp only [Γ.normal_component_produces_iff, domComp, Finset.mem_image, not_exists, not_and]
  exact ⟨fun h A hA r hr hri => h r hr (hri ▸ hA), fun h r hr hmem => h r.input hmem r hr rfl⟩

/-- Parallel one-shot characterization of a `t`-mode phase for a bipartite CFG (where no rule's
left-hand side appears in any rule's right-hand side). -/
private inductive BipartiteStep (g : ContextFreeGrammar T) :
    List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | nil : BipartiteStep g [] []
  | terminal (a : T) {u v : List (Symbol T g.NT)} (h : BipartiteStep g u v) :
      BipartiteStep g (.terminal a :: u) (.terminal a :: v)
  | rewrite {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {u v : List (Symbol T g.NT)}
      (h : BipartiteStep g u v) :
      BipartiteStep g (.nonterminal r.input :: u) (r.output ++ v)
  | keep {A : g.NT} (hno : ∀ r ∈ g.rules, r.input ≠ A) {u v : List (Symbol T g.NT)}
      (h : BipartiteStep g u v) :
      BipartiteStep g (.nonterminal A :: u) (.nonterminal A :: v)

private theorem bipartiteStep_nil_iff {g : ContextFreeGrammar T} {v : List (Symbol T g.NT)} :
    BipartiteStep g [] v ↔ v = [] :=
  ⟨fun | .nil => rfl, by
    rintro rfl
    exact .nil⟩

private theorem bipartiteStep_iff_derives_normal {g : ContextFreeGrammar T}
    (hbip : ∀ r ∈ g.rules, ∀ r' ∈ g.rules, Symbol.nonterminal r'.input ∉ r.output)
    (u v : List (Symbol T g.NT)) :
    BipartiteStep g u v ↔ (g.Derives u v ∧ Relation.Normal g.Produces v) := by
  rw [ContextFreeGrammar.normal_produces_iff]
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.refl _, fun _ _ => by simp⟩
    | terminal _ _ ih => exact ⟨ih.1.append_left [_], fun r hr hm => by simp_all⟩
    | rewrite hr _ ih =>
      exact ⟨ContextFreeGrammar.Derives.append (u := [_])
        (ContextFreeGrammar.Produces.single ⟨_, hr, .input_output⟩) ih.1,
        fun r' hr' hm => (List.mem_append.mp hm).elim (hbip _ hr r' hr') (ih.2 r' hr')⟩
    | keep hno _ ih =>
      exact ⟨ih.1.append_left [_], fun r hr hm => (List.mem_cons.mp hm).elim
        (fun h => hno r hr (Symbol.nonterminal.inj h)) (ih.2 r hr)⟩
  · rintro ⟨hder, hnorm⟩
    induction u generalizing v with
    | nil => exact (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hder ▸ .nil
    | cons s rest ih =>
      obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ := (show g.Derives ([s] ++ rest) v from hder).append_split
      have hrest := ih v₂ hv₂ fun r hr hm => hnorm r hr (List.mem_append_right _ hm)
      cases s with
      | terminal a =>
        exact (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hv₁ ▸ .terminal a hrest
      | nonterminal A =>
        rcases ContextFreeGrammar.derives_nonterminal_iff.mp hv₁ with rfl | ⟨r, hr, rfl, hro⟩
        · exact .keep (fun r hr hri => hnorm r hr (by simp [hri])) hrest
        · exact Relation.Normal.reflTransGen_eq
            ((ContextFreeGrammar.normal_produces_iff _).mpr fun r' hr' => hbip r hr r' hr') hro ▸
            .rewrite hr hrest

private theorem bipartiteStep_nonterminal_cons_iff {g : ContextFreeGrammar T} {A : g.NT}
    {u v : List (Symbol T g.NT)} :
    BipartiteStep g (.nonterminal A :: u) v ↔
      (∃ r ∈ g.rules, r.input = A ∧ ∃ v', BipartiteStep g u v' ∧ v = r.output ++ v') ∨
      ((∀ r ∈ g.rules, r.input ≠ A) ∧ ∃ v', BipartiteStep g u v' ∧ v = .nonterminal A :: v') :=
  ⟨fun
    | .rewrite hr ht => Or.inl ⟨_, hr, rfl, _, ht, rfl⟩
    | .keep hno ht => Or.inr ⟨hno, _, ht, rfl⟩,
   fun
    | Or.inl ⟨_, hr, h, _, hv', h'⟩ => h ▸ h' ▸ .rewrite hr hv'
    | Or.inr ⟨hno, _, hv', h'⟩ => h' ▸ .keep hno hv'⟩

/-- When component `i` of `Γ` is bipartite and every symbol `f x` (`x ∈ l`) has a unique rule
`f x → rhs x`, a `t`-mode phase on `l.map (.nonterminal ∘ f)` produces `l.flatMap rhs`. -/
private theorem bipartite_phaseStep_map_unique {Γ : CDGrammarSystem T} {i : Fin Γ.degree}
    {α : Type*}
    (hbip : ∀ r ∈ Γ.components i, ∀ r' ∈ Γ.components i, Symbol.nonterminal r'.input ∉ r.output)
    (f : α → Γ.NT) (rhs : α → List (Symbol T Γ.NT)) {l : List α}
    (hmem : ∀ x ∈ l, ⟨f x, rhs x⟩ ∈ Γ.components i)
    (huniq : ∀ x ∈ l, ∀ r ∈ Γ.components i, r.input = f x → r.output = rhs x)
    {v : List (Symbol T Γ.NT)} :
    Γ.PhaseStep .terminal i (l.map (Symbol.nonterminal ∘ f)) v ↔ v = l.flatMap rhs := by
  change (Γ.component i).Derives _ _ ∧ _ ↔ _
  rw [← bipartiteStep_iff_derives_normal hbip]
  induction l generalizing v with
  | nil => exact bipartiteStep_nil_iff
  | cons x l ih =>
    simp only [List.map_cons, Function.comp_apply, List.flatMap_cons]
    have hrest {v'} := ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
      (fun y hy => huniq y (List.mem_cons_of_mem _ hy)) (v := v')
    rw [bipartiteStep_nonterminal_cons_iff]
    constructor
    · rintro (⟨r, hr, hri, v', htail, rfl⟩ | ⟨hno, -⟩)
      · rw [huniq x List.mem_cons_self r hr hri, hrest.mp htail]
      · exact absurd rfl (hno _ (hmem x List.mem_cons_self))
    · rintro rfl
      exact Or.inl ⟨_, hmem x List.mem_cons_self, rfl, _, hrest.mpr rfl, rfl⟩

end SharedHelpers

/-! ### One- and two-component `t`-mode collapse to `CF` -/

section TwoComponentCollapse

/-- **Degree-1 `t`-mode equals `CF`** [DassowPaunRozenberg1997, §3.3]. -/
theorem cdLanguageClass_one_terminal :
    CDLanguageClass T 1 .terminal = { L : _root_.Language T | L.IsContextFree } := by
  ext L
  refine ⟨fun ⟨Γ, hdeg, hL⟩ => hL ▸ ?_, fun ⟨g, hg⟩ => hg ▸
    ⟨CDGrammarSystem.ofCFG g, rfl, CDGrammarSystem.ofCFG_language_terminal g⟩⟩
  let i0 : Fin Γ.degree := ⟨0, by omega⟩
  have hcomp : Γ.unionCFG = Γ.component i0 := by
    classical
    refine congrArg (ContextFreeGrammar.mk Γ.NT Γ.initial) (Finset.ext fun r => ?_)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => (Fin.ext (Nat.lt_one_iff.mp (hdeg ▸ j.isLt)) : j = i0) ▸ hj,
      fun h => ⟨i0, h⟩⟩
  exact ⟨Γ.unionCFG, le_antisymm
    (fun w hw => .single ⟨i0, by rwa [hcomp] at hw, Γ.normal_component_produces_map_terminal i0 w⟩)
    (Γ.language_le_unionCFG .terminal)⟩

private def compIdx {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2) (b : Bool) : Fin Γ.degree :=
  ⟨if b then 1 else 0, by cases b <;> simp <;> omega⟩

private theorem exists_compIdx {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
    (i : Fin Γ.degree) : ∃ b : Bool, compIdx hdeg b = i := by
  refine ⟨decide (i.val = 1), Fin.ext ?_⟩
  have := i.isLt
  simp only [compIdx]
  split_ifs <;> grind

private def tagWord2 {N : Type} (b : Bool) (u : List (Symbol T N)) :
    List (Symbol T (Option (N × Bool))) :=
  u.map (Symbol.map id fun A => some (A, b))

@[local simp]
private theorem tagWord2_map_terminal {N : Type} (b : Bool) (w : List T) :
    tagWord2 b (w.map (Symbol.terminal : T → Symbol T N)) = w.map Symbol.terminal := by
  simp [tagWord2, Symbol.map, Function.comp_def]

open Classical in
private noncomputable abbrev twoCompCFG (Γ : CDGrammarSystem T) (hdeg : Γ.degree = 2) :
    ContextFreeGrammar T where
  NT := Option (Γ.NT × Bool)
  initial := none
  rules :=
    ((Finset.univ : Finset Bool).image fun b => ⟨none, [.nonterminal (some (Γ.initial, b))]⟩) ∪
    ((Finset.univ : Finset Bool).biUnion fun b =>
      (Γ.components (compIdx hdeg b)).image (ContextFreeRule.map id fun A => some (A, b))) ∪
    ((Finset.univ : Finset Bool).biUnion fun b =>
      ((activeNT Γ).filter fun A => A ∉ domComp Γ (compIdx hdeg b)).image fun A =>
        ⟨some (A, b), [.nonterminal (some (A, !b))]⟩)

private theorem mem_twoCompCFG_rules_iff {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
    (r : ContextFreeRule T (Option (Γ.NT × Bool))) :
    r ∈ (twoCompCFG Γ hdeg).rules ↔
      (∃ b : Bool, ⟨none, [.nonterminal (some (Γ.initial, b))]⟩ = r) ∨
      (∃ (b : Bool) (r₀ : ContextFreeRule T Γ.NT), r₀ ∈ Γ.components (compIdx hdeg b) ∧
        (r₀.map id fun A => some (A, b)) = r) ∨
      (∃ (b : Bool) (A : Γ.NT), A ∈ activeNT Γ ∧ A ∉ domComp Γ (compIdx hdeg b) ∧
        ⟨some (A, b), [.nonterminal (some (A, !b))]⟩ = r) := by
  classical
  simp only [twoCompCFG, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, or_assoc, and_assoc]

private theorem twoCompCFG_derives_of_component {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
    (b : Bool) {u v : List (Symbol T Γ.NT)} (h : (Γ.component (compIdx hdeg b)).Derives u v) :
    (twoCompCFG Γ hdeg).Derives (tagWord2 b u) (tagWord2 b v) := by
  refine Relation.ReflTransGen.lift (tagWord2 b) (fun _ _ ⟨r, hr, hrw⟩ => ?_) _ _ h
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  refine ⟨r.map id fun A => some (A, b),
    (mem_twoCompCFG_rules_iff hdeg _).mpr (Or.inr (Or.inl ⟨b, r, hr, rfl⟩)), ?_⟩
  simpa [tagWord2, ContextFreeRule.map, Symbol.map, List.map_append] using
    ContextFreeRule.rewrites_of_exists_parts (r.map id fun A => some (A, b))
      (tagWord2 b p) (tagWord2 b q)

private theorem twoCompCFG_switch_of_normal {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
    (b : Bool) {v : List (Symbol T Γ.NT)}
    (hnorm : Relation.Normal (Γ.component (compIdx hdeg b)).Produces v)
    (hact : ∀ A : Γ.NT, Symbol.nonterminal A ∈ v → A ∈ activeNT Γ) :
    (twoCompCFG Γ hdeg).Derives (tagWord2 b v) (tagWord2 (!b) v) := by
  rw [normal_iff_notMem_domComp] at hnorm
  induction v with
  | nil => exact .refl _
  | cons s rest ih =>
    have hrest := ih (fun A hA => hnorm A (List.mem_cons_of_mem _ hA))
      (fun A hA => hact A (List.mem_cons_of_mem _ hA))
    cases s with
    | terminal a => exact hrest.append_left [.terminal a]
    | nonterminal A =>
      exact ContextFreeGrammar.Derives.append (u := [_])
        (ContextFreeGrammar.Produces.single ⟨_, (mem_twoCompCFG_rules_iff hdeg _).mpr
          (Or.inr (Or.inr ⟨b, A, hact A List.mem_cons_self, hnorm A List.mem_cons_self, rfl⟩)),
          .input_output⟩) hrest

/-- Alternating `t`-mode phases of exact depth `d` starting with component `b`. -/
private def AltDerives (Γ : CDGrammarSystem T) (hdeg : Γ.degree = 2) :
    ℕ → Bool → List (Symbol T Γ.NT) → List (Symbol T Γ.NT) → Prop
  | 0, _, u, v => u = v
  | d + 1, b, u, v =>
    ∃ m, Γ.PhaseStep .terminal (compIdx hdeg b) u m ∧ AltDerives Γ hdeg d (!b) m v

private theorem AltDerives.derives {Γ : CDGrammarSystem T} {hdeg : Γ.degree = 2}
    {d : ℕ} {b : Bool} {u v : List (Symbol T Γ.NT)} (h : AltDerives Γ hdeg d b u v) :
    Γ.Derives .terminal u v := by
  induction d generalizing b u with
  | zero => exact h ▸ .refl
  | succ d ih =>
    obtain ⟨m, hm, hrest⟩ := h
    exact .head ⟨compIdx hdeg b, hm⟩ (ih hrest)

private theorem AltDerives.pad_terminal {Γ : CDGrammarSystem T} {hdeg : Γ.degree = 2}
    {d d' : ℕ} {b : Bool} {u : List (Symbol T Γ.NT)} {w : List T}
    (h : AltDerives Γ hdeg d b u (w.map Symbol.terminal)) (hle : d ≤ d') :
    AltDerives Γ hdeg d' b u (w.map Symbol.terminal) := by
  induction d generalizing d' b u with
  | zero =>
    subst h
    induction d' generalizing b with
    | zero => rfl
    | succ _ ih =>
      exact ⟨w.map Symbol.terminal, ⟨.refl _, Γ.normal_component_produces_map_terminal _ w⟩,
        ih (Nat.zero_le _)⟩
  | succ d ih =>
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d' ≠ 0)
    obtain ⟨m, hm, hrest⟩ := h
    exact ⟨m, hm, ih hrest (Nat.le_of_succ_le_succ hle)⟩

private theorem AltDerives.append {Γ : CDGrammarSystem T} {hdeg : Γ.degree = 2}
    {d : ℕ} {b : Bool} {u₁ u₂ v₁ v₂ : List (Symbol T Γ.NT)}
    (h₁ : AltDerives Γ hdeg d b u₁ v₁) (h₂ : AltDerives Γ hdeg d b u₂ v₂) :
    AltDerives Γ hdeg d b (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction d generalizing b u₁ u₂ with
  | zero => exact congrArg₂ (· ++ ·) h₁ h₂
  | succ d ih =>
    obtain ⟨m₁, ⟨hd₁, hn₁⟩, hr₁⟩ := h₁
    obtain ⟨m₂, ⟨hd₂, hn₂⟩, hr₂⟩ := h₂
    refine ⟨m₁ ++ m₂, ⟨hd₁.append hd₂, ?_⟩, ih hr₁ hr₂⟩
    rw [CDGrammarSystem.normal_component_produces_iff] at hn₁ hn₂ ⊢
    simp_all

mutual
  private theorem twoCompCFG_sound_tree {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
      {s' : Symbol T (Option (Γ.NT × Bool))} {w : List T} :
      ContextFreeGrammar.ParseTree (twoCompCFG Γ hdeg) s' w →
      ∀ (b : Bool) (s : Symbol T Γ.NT), s' = Symbol.map id (fun A => some (A, b)) s →
      ∃ d : ℕ, AltDerives Γ hdeg d b [s] (w.map Symbol.terminal)
    | .leaf a, b, s, hs => by
      cases s with
      | terminal a' => exact ⟨0, by simpa [AltDerives, Symbol.map] using hs.symm⟩
      | nonterminal _ => simp [Symbol.map] at hs
    | .node hr children, b, s, hs => by
      cases s with
      | terminal _ => simp [Symbol.map] at hs
      | nonterminal A =>
        obtain rfl : _ = some (A, b) := by simpa [Symbol.map] using hs
        rcases (mem_twoCompCFG_rules_iff hdeg _).mp hr with
          ⟨_, hEq⟩ | ⟨b', r₀, hr₀, hEq⟩ | ⟨b', A', _, hnot, hEq⟩
        · cases congrArg ContextFreeRule.input hEq
        · obtain ⟨h1, h2⟩ := ContextFreeRule.mk.inj hEq
          obtain ⟨hA, hb⟩ : r₀.input = A ∧ b' = b := by simpa [ContextFreeRule.map] using h1
          subst b'
          obtain ⟨d₀, hd₀⟩ := twoCompCFG_sound_forest hdeg children b r₀.output h2.symm
          obtain ⟨m', ⟨hd', hn'⟩, hrest'⟩ := hd₀.pad_terminal (Nat.le_succ d₀)
          have hprod : (Γ.component (compIdx hdeg b)).Produces [.nonterminal A] r₀.output :=
            hA ▸ ⟨r₀, hr₀, .input_output⟩
          exact ⟨d₀ + 1, m', ⟨hprod.trans_derives hd', hn'⟩, hrest'⟩
        · obtain ⟨h1, h2⟩ := ContextFreeRule.mk.inj hEq
          obtain ⟨hA, hb⟩ : A' = A ∧ b' = b := by simpa using h1
          subst A' b'
          obtain ⟨d₀, hd₀⟩ := twoCompCFG_sound_forest hdeg children (!b) [.nonterminal A] h2.symm
          exact ⟨d₀ + 1, [.nonterminal A],
            ⟨.refl _, (normal_iff_notMem_domComp ..).mpr (by simpa using hnot)⟩, hd₀⟩

  private theorem twoCompCFG_sound_forest {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
      {α' : List (Symbol T (Option (Γ.NT × Bool)))} {w : List T} :
      ContextFreeGrammar.ParseForest (twoCompCFG Γ hdeg) α' w →
      ∀ (b : Bool) (u : List (Symbol T Γ.NT)), α' = tagWord2 b u →
      ∃ d : ℕ, AltDerives Γ hdeg d b u (w.map Symbol.terminal)
    | .nil, _, u, hu => ⟨0, List.map_eq_nil_iff.mp hu.symm⟩
    | .cons head tail, b, u, hu => by
      cases u with
      | nil => simp [tagWord2] at hu
      | cons s rest =>
        obtain ⟨h1, h2⟩ := List.cons.inj hu
        obtain ⟨d₁, hd₁⟩ := twoCompCFG_sound_tree hdeg head b s h1
        obtain ⟨d₂, hd₂⟩ := twoCompCFG_sound_forest hdeg tail b rest h2
        exact ⟨max d₁ d₂, by simpa [List.map_append] using
          (hd₁.pad_terminal (le_max_left d₁ d₂)).append (hd₂.pad_terminal (le_max_right d₁ d₂))⟩
end

private theorem twoCompCFG_language_eq {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2) :
    (twoCompCFG Γ hdeg).language = Γ.language .terminal := by
  ext w
  constructor
  · intro hw
    obtain ⟨t⟩ := ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mpr hw
    cases t with
    | node hr children =>
      rcases (mem_twoCompCFG_rules_iff hdeg _).mp hr with
        ⟨b, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩
      · exact (twoCompCFG_sound_forest hdeg children b [.nonterminal Γ.initial]
          (ContextFreeRule.mk.inj hEq).2.symm).choose_spec.derives
      all_goals cases congrArg ContextFreeRule.input hEq
  · intro hw
    have hinv {u} (hu : Γ.Derives .terminal [.nonterminal Γ.initial] u) :
        u = [.nonterminal Γ.initial] ∨
        ∃ b : Bool, (twoCompCFG Γ hdeg).Derives [.nonterminal none] (tagWord2 b u) ∧
          Relation.Normal (Γ.component (compIdx hdeg (!b))).Produces u := by
      induction hu with
      | refl => exact Or.inl rfl
      | @tail u₁ u₂ hprev hstep ih =>
        obtain ⟨i, hphase⟩ := hstep
        obtain ⟨b', rfl⟩ := exists_compIdx hdeg i
        have hlift := (twoCompCFG_derives_of_component hdeg b' hphase.1).trans
          (twoCompCFG_switch_of_normal hdeg b' hphase.2
            (mem_activeNT_of_derives (hprev.tail ⟨compIdx hdeg b', hphase⟩)))
        rcases ih with rfl | ⟨b, hder, hnorm⟩
        · exact Or.inr ⟨!b', (ContextFreeGrammar.Produces.single
            ⟨_, (mem_twoCompCFG_rules_iff hdeg _).mpr (Or.inl ⟨b', rfl⟩), .input_output⟩).trans
            hlift, (Bool.not_not b').symm ▸ hphase.2⟩
        · rcases (show b' = b ∨ b' = !b by cases b <;> cases b' <;> simp) with rfl | rfl
          · exact Or.inr ⟨!b', hder.trans hlift, (Bool.not_not b').symm ▸ hphase.2⟩
          · exact Or.inr ⟨b, Relation.Normal.reflTransGen_eq hnorm hphase.1 ▸ hder,
              Relation.Normal.reflTransGen_eq hnorm hphase.1 ▸ hnorm⟩
    rcases hinv hw with heq | ⟨_, hder, -⟩
    · cases w <;> simp at heq
    · simpa [ContextFreeGrammar.mem_language_iff] using hder

/-- **Two-component `t`-mode collapse** [CsuhajVarjuDassow1990; DassowPaunRozenberg1997, §3.3]:
cooperating distributed grammar systems with two components in `t`-mode generate exactly the
context-free languages (`CD_2(t) = CF`). -/
theorem cdLanguageClass_two_terminal :
    CDLanguageClass T 2 .terminal = { L : _root_.Language T | L.IsContextFree } := by
  apply Set.Subset.antisymm
  · rintro L ⟨Γ, hdeg, rfl⟩
    exact ⟨twoCompCFG Γ hdeg, twoCompCFG_language_eq hdeg⟩
  · rw [← cdLanguageClass_one_terminal]
    exact cdLanguageClass_mono (by decide) .terminal

end TwoComponentCollapse

/-! ### Arbitrary-degree `t`-mode is contained in `ET0L` (`CD_∞(t) ⊆ ET0L`) -/

section CDToET0L

/-- Nonterminals of the `ET0L` simulation of `Γ`: `none` is a trap symbol, `some (A, none)` is a
neutral nonterminal between phases, and `some (A, some i)` is active in component `i`. -/
private abbrev SimET0LNT (Γ : CDGrammarSystem T) : Type :=
  Option (Γ.NT × Option (Fin Γ.degree))

private def tagWordET (Γ : CDGrammarSystem T) (st : Option (Fin Γ.degree))
    (u : List (Symbol T Γ.NT)) : List (Symbol T (SimET0LNT Γ)) :=
  u.map (Symbol.map id fun A => some (A, st))

@[local simp]
private theorem tagWordET_map_terminal (Γ : CDGrammarSystem T) (st : Option (Fin Γ.degree))
    (w : List T) :
    tagWordET Γ st (w.map Symbol.terminal) = w.map Symbol.terminal := by
  simp [tagWordET, Symbol.map, Function.comp_def]

open Classical in
private noncomputable def cdET0LAlphabet (Γ : CDGrammarSystem T) :
    Finset (Symbol T (SimET0LNT Γ)) :=
  insert (.nonterminal none)
    (((activeNT Γ ×ˢ (Finset.univ : Finset (Option (Fin Γ.degree)))).image fun p =>
      Symbol.nonterminal (some p)) ∪
    (activeTerm Γ).image Symbol.terminal)

private theorem mem_cdET0LAlphabet_iff (Γ : CDGrammarSystem T)
    (x : Symbol T (SimET0LNT Γ)) :
    x ∈ cdET0LAlphabet Γ ↔
      x = .nonterminal none ∨
      (∃ A ∈ activeNT Γ, ∃ st : Option (Fin Γ.degree), .nonterminal (some (A, st)) = x) ∨
      (∃ a ∈ activeTerm Γ, .terminal a = x) := by
  classical
  simp only [cdET0LAlphabet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  grind

open Classical in
private noncomputable def mapTableET (Γ : CDGrammarSystem T)
    (f : Symbol T (SimET0LNT Γ) → Symbol T (SimET0LNT Γ)) :
    Finset (ET0LRule T (SimET0LNT Γ)) :=
  (cdET0LAlphabet Γ).image fun s => ⟨s, [f s]⟩

private inductive ETTableKind (Γ : CDGrammarSystem T) : Type
  | id
  | enter (i : Fin Γ.degree)
  | work (i : Fin Γ.degree)
  | exit (i : Fin Γ.degree)

private def tableKind (Γ : CDGrammarSystem T) (k : Fin (3 * Γ.degree + 1)) : ETTableKind Γ :=
  if hk : k.val = 0 then .id
  else
    let i : Fin Γ.degree := ⟨(k.val - 1) / 3, by omega⟩
    match (k.val - 1) % 3 with
    | 0 => .enter i
    | 1 => .work i
    | _ => .exit i

open Classical in
private noncomputable def baseFn (Γ : CDGrammarSystem T) :
    ETTableKind Γ → Symbol T (SimET0LNT Γ) → Symbol T (SimET0LNT Γ)
  | .id => id
  | .enter i => fun
      | .terminal a => .terminal a
      | .nonterminal (some (A, none)) => .nonterminal (some (A, some i))
      | _ => .nonterminal none
  | .work i => fun
      | .terminal a => .terminal a
      | .nonterminal (some (A, st)) =>
        if st = some i then .nonterminal (some (A, st)) else .nonterminal none
      | .nonterminal none => .nonterminal none
  | .exit i => fun
      | .terminal a => .terminal a
      | .nonterminal (some (A, st)) =>
        if st = some i ∧ A ∉ domComp Γ i then .nonterminal (some (A, none)) else .nonterminal none
      | .nonterminal none => .nonterminal none

open Classical in
private noncomputable def extraRules (Γ : CDGrammarSystem T) :
    ETTableKind Γ → Finset (ET0LRule T (SimET0LNT Γ))
  | .work i =>
    ((Γ.components i).filter fun r => r.input ∈ activeNT Γ).image fun r =>
      ⟨.nonterminal (some (r.input, some i)), tagWordET Γ (some i) r.output⟩
  | _ => ∅

open Classical in
private noncomputable def cdET0LTables (Γ : CDGrammarSystem T) (k : Fin (3 * Γ.degree + 1)) :
    Finset (ET0LRule T (SimET0LNT Γ)) :=
  mapTableET Γ (baseFn Γ (tableKind Γ k)) ∪ extraRules Γ (tableKind Γ k)

private theorem tableKind_phase (Γ : CDGrammarSystem T) (i : Fin Γ.degree) (r : ℕ) (hr : r < 3) :
    tableKind Γ ⟨1 + r + 3 * i.val, by omega⟩ =
      if r = 0 then .enter i else if r = 1 then .work i else .exit i := by
  have hne : 1 + r + 3 * i.val ≠ 0 := by omega
  have hdiv : (⟨(1 + r + 3 * i.val - 1) / 3, by omega⟩ : Fin Γ.degree) = i :=
    Fin.ext (by
      dsimp only
      omega)
  simp only [tableKind, hne, ↓reduceDIte, show (1 + r + 3 * i.val - 1) % 3 = r by omega, hdiv]
  rcases r with _ | _ | _ | _ <;> rfl

private theorem tagWordET_mem_alphabet {Γ : CDGrammarSystem T} {i : Fin Γ.degree}
    {r : ContextFreeRule T Γ.NT} (hr : r ∈ Γ.components i) (st : Option (Fin Γ.degree)) :
    ∀ x ∈ tagWordET Γ st r.output, x ∈ cdET0LAlphabet Γ := by
  classical
  rintro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  have hrun := (Γ.mem_unionCFG_rules_iff r).mpr ⟨i, hr⟩
  cases s with
  | terminal a =>
    exact (mem_cdET0LAlphabet_iff Γ _).mpr (Or.inr (Or.inr ⟨a, Finset.mem_biUnion.mpr
      ⟨r, hrun, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.terminal a, hs, rfl⟩)⟩, rfl⟩))
  | nonterminal A =>
    exact (mem_cdET0LAlphabet_iff Γ _).mpr (Or.inr (Or.inl ⟨A, Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr
        ⟨r, hrun, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.nonterminal A, hs, rfl⟩)⟩),
      st, rfl⟩))

private noncomputable abbrev toET0L (Γ : CDGrammarSystem T) : ET0LSystem T where
  NT := SimET0LNT Γ
  alphabet := cdET0LAlphabet Γ
  initial := [.nonterminal (some (Γ.initial, none))]
  numTables := 3 * Γ.degree + 1
  numTables_pos := Nat.succ_pos _
  tables := cdET0LTables Γ
  initial_mem s hs := by
    classical
    exact (by simpa using hs : s = .nonterminal (some (Γ.initial, none))) ▸
      (mem_cdET0LAlphabet_iff Γ _).mpr
        (Or.inr (Or.inl ⟨Γ.initial, Finset.mem_insert_self _ _, none, rfl⟩))
  rules_mem k r hr := by
    classical
    rcases Finset.mem_union.mp hr with hbase | hextra
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hbase
      refine ⟨hs, fun x hx => ?_⟩
      obtain rfl := List.mem_singleton.mp hx
      rcases (mem_cdET0LAlphabet_iff Γ s).mp hs with rfl | ⟨A, hA, st, rfl⟩ | ⟨a, ha, rfl⟩
      · cases tableKind Γ k <;> simp [baseFn, mem_cdET0LAlphabet_iff]
      · cases tableKind Γ k with
        | id => exact (mem_cdET0LAlphabet_iff Γ _).mpr (Or.inr (Or.inl ⟨A, hA, st, rfl⟩))
        | enter i => cases st <;> simp [baseFn, mem_cdET0LAlphabet_iff, hA]
        | work i | exit i =>
          simp only [baseFn]
          split_ifs <;> simp [mem_cdET0LAlphabet_iff, hA]
      · cases tableKind Γ k <;> simp [baseFn, mem_cdET0LAlphabet_iff, ha]
    · cases hkind : tableKind Γ k with
      | id | enter _ | exit _ => simp [extraRules, hkind] at hextra
      | work i =>
        rw [hkind] at hextra
        obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hextra
        obtain ⟨hr₀mem, hr₀act⟩ := Finset.mem_filter.mp hr₀
        exact ⟨(mem_cdET0LAlphabet_iff Γ _).mpr (Or.inr (Or.inl ⟨r₀.input, hr₀act, some i, rfl⟩)),
          tagWordET_mem_alphabet hr₀mem (some i)⟩
  complete k s hs := by
    classical
    exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs), rfl⟩

private theorem tableStep_mapTableET {Γ : CDGrammarSystem T}
    {f : Symbol T (SimET0LNT Γ) → Symbol T (SimET0LNT Γ)}
    {u v : List (Symbol T (SimET0LNT Γ))} (h : ET0LRule.TableStep (mapTableET Γ f) u v) :
    v = u.map f := by
  classical
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hr
    simpa using ih

private theorem tableStep_mapTableET_mk {Γ : CDGrammarSystem T}
    {f : Symbol T (SimET0LNT Γ) → Symbol T (SimET0LNT Γ)}
    {R : Finset (ET0LRule T (SimET0LNT Γ))} (hsub : mapTableET Γ f ⊆ R)
    {u : List (Symbol T (SimET0LNT Γ))} (hu : ∀ s ∈ u, s ∈ cdET0LAlphabet Γ) :
    ET0LRule.TableStep R u (u.map f) := by
  classical
  induction u with
  | nil => exact .nil
  | cons s u ih =>
    exact .cons (hsub (Finset.mem_image_of_mem _ (hu s List.mem_cons_self)))
      (ih fun x hx => hu x (List.mem_cons_of_mem _ hx))

private theorem tableStep_trap_cdET0L {Γ : CDGrammarSystem T} {k : Fin (3 * Γ.degree + 1)}
    {u v : List (Symbol T (SimET0LNT Γ))}
    (h : ET0LRule.TableStep (cdET0LTables Γ k) u v)
    (htrap : Symbol.nonterminal none ∈ u) : Symbol.nonterminal none ∈ v := by
  classical
  induction h with
  | nil => cases htrap
  | cons hr _ ih =>
    rcases List.mem_cons.mp htrap with hri | hmem
    · rcases Finset.mem_union.mp hr with hbase | hextra
      · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hbase
        cases hri
        cases tableKind Γ k <;> simp [baseFn]
      · cases hkind : tableKind Γ k <;> simp only [extraRules, hkind, Finset.notMem_empty] at hextra
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hextra
        cases hri
    · exact List.mem_append_right _ (ih hmem)

open Classical in
/-- Mapping a deterministic symbol function `f` over `tagWordET Γ st u` either retags to `st'`
(when every nonterminal of `u` satisfies `P`) or emits the trap symbol `.nonterminal none`. -/
private theorem map_tagWordET_eq_or_trap {Γ : CDGrammarSystem T}
    (f : Symbol T (SimET0LNT Γ) → Symbol T (SimET0LNT Γ)) {st st' : Option (Fin Γ.degree)}
    (P : Γ.NT → Prop) (hterm : ∀ a, f (.terminal a) = .terminal a)
    (hnt : ∀ A, if P A then f (.nonterminal (some (A, st))) = .nonterminal (some (A, st'))
      else f (.nonterminal (some (A, st))) = .nonterminal none)
    (u : List (Symbol T Γ.NT)) :
    ((∀ A, Symbol.nonterminal A ∈ u → P A) ∧ (tagWordET Γ st u).map f = tagWordET Γ st' u) ∨
    Symbol.nonterminal none ∈ (tagWordET Γ st u).map f := by
  classical
  by_cases hP : ∀ A, Symbol.nonterminal A ∈ u → P A
  · refine Or.inl ⟨hP, ?_⟩
    simp only [tagWordET, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    cases s with
    | terminal a => exact hterm a
    | nonterminal A => simpa [Symbol.map, hP A hs] using hnt A
  · push Not at hP
    obtain ⟨A, hAu, hnotP⟩ := hP
    exact Or.inr (List.mem_map.mpr ⟨.nonterminal (some (A, st)),
      List.mem_map.mpr ⟨.nonterminal A, hAu, rfl⟩, by simpa [hnotP] using hnt A⟩)

open Classical in
private theorem tableStep_workTableET {Γ : CDGrammarSystem T} (i : Fin Γ.degree)
    (st : Option (Fin Γ.degree)) {u : List (Symbol T Γ.NT)}
    {v : List (Symbol T (SimET0LNT Γ))}
    (h : ET0LRule.TableStep (mapTableET Γ (baseFn Γ (.work i)) ∪ extraRules Γ (.work i))
      (tagWordET Γ st u) v) :
    (st = some i ∧ ∃ u', (Γ.component i).Derives u u' ∧ v = tagWordET Γ (some i) u') ∨
    (st ≠ some i ∧ v = (tagWordET Γ st u).map (baseFn Γ (.work i))) := by
  by_cases hst : st = some i
  · subst hst
    refine Or.inl ⟨rfl, ?_⟩
    induction u generalizing v with
    | nil => exact ⟨[], .refl _, by simpa [tagWordET] using h⟩
    | cons s u ih =>
      obtain ⟨r, hr, hri, v', hv', rfl⟩ := ET0LRule.tableStep_cons_iff.mp h
      obtain ⟨u', hu', rfl⟩ := ih hv'
      rcases Finset.mem_union.mp hr with hbase | hstep
      · obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hbase
        obtain rfl : s' = Symbol.map id (fun A => some (A, some i)) s := hri
        exact ⟨s :: u', hu'.append_left [_], by cases s <;> simp [tagWordET, Symbol.map, baseFn]⟩
      · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hstep
        cases s with
        | terminal _ => cases hri
        | nonterminal A =>
          obtain ⟨rfl, -⟩ : r₀.input = A ∧ True := by simpa [Symbol.map] using hri
          exact ⟨r₀.output ++ u', ContextFreeGrammar.Derives.append (u := [_])
            (ContextFreeGrammar.Produces.single ⟨r₀, (Finset.mem_filter.mp hr₀).1, .input_output⟩)
            hu', by simp [tagWordET]⟩
  · refine Or.inr ⟨hst, ?_⟩
    induction u generalizing v with
    | nil => simpa [tagWordET] using h
    | cons s u ih =>
      obtain ⟨r, hr, hri, v', hv', rfl⟩ := ET0LRule.tableStep_cons_iff.mp h
      rcases Finset.mem_union.mp hr with hbase | hstep
      · obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hbase
        obtain rfl : s' = Symbol.map id (fun A => some (A, st)) s := hri
        simpa [tagWordET] using ih hv'
      · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hstep
        cases s <;> simp_all [Symbol.map]

open Classical in
private theorem tableStep_work_produces_mk {Γ : CDGrammarSystem T} (i : Fin Γ.degree)
    {u v : List (Symbol T Γ.NT)} (hprod : (Γ.component i).Produces u v)
    (hu : ∀ s ∈ tagWordET Γ (some i) u, s ∈ cdET0LAlphabet Γ) :
    ET0LRule.TableStep (mapTableET Γ (baseFn Γ (.work i)) ∪ extraRules Γ (.work i))
      (tagWordET Γ (some i) u) (tagWordET Γ (some i) v) := by
  have hid {w} (hw : ∀ s ∈ tagWordET Γ (some i) w, s ∈ cdET0LAlphabet Γ) :=
    (show (tagWordET Γ (some i) w).map (baseFn Γ (.work i)) = tagWordET Γ (some i) w by
      simp only [tagWordET, List.map_map]
      exact List.map_congr_left fun s _ => by cases s <;> simp [Symbol.map, baseFn]) ▸
    tableStep_mapTableET_mk (R := mapTableET Γ (baseFn Γ (.work i)) ∪ extraRules Γ (.work i))
      Finset.subset_union_left hw
  obtain ⟨r, hr, hrw⟩ := hprod
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  simp only [tagWordET, List.map_append, List.map_cons, List.map_nil] at hu ⊢
  have hract : r.input ∈ activeNT Γ := by
    rcases (mem_cdET0LAlphabet_iff Γ _).mp
      (hu _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))) with
      _ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> simp_all [Symbol.map]
  have hmid : ET0LRule.TableStep (mapTableET Γ (baseFn Γ (.work i)) ∪ extraRules Γ (.work i))
      [.nonterminal (some (r.input, some i))] (tagWordET Γ (some i) r.output) := by
    simpa [extraRules] using ET0LRule.TableStep.cons (Finset.mem_union_right
      (mapTableET Γ (baseFn Γ (.work i)))
      (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hract⟩, rfl⟩)) .nil
  exact ((hid fun s hs => hu s (List.mem_append_left _ (List.mem_append_left _ hs))).append
    hmid).append (hid fun s hs => hu s (List.mem_append_right _ hs))

private def ETReach (Γ : CDGrammarSystem T) :
    Option (Fin Γ.degree) → List (Symbol T Γ.NT) → Prop
  | none, u => Γ.Derives .terminal [.nonterminal Γ.initial] u
  | some i, u => ∃ u₀, Γ.Derives .terminal [.nonterminal Γ.initial] u₀ ∧
      (Γ.component i).Derives u₀ u

private theorem toET0L_derives_inv (Γ : CDGrammarSystem T)
    {v : List (Symbol T (toET0L Γ).NT)} (hv : (toET0L Γ).Derives (toET0L Γ).initial v) :
    (∃ st u, v = tagWordET Γ st u ∧ ETReach Γ st u) ∨ Symbol.nonterminal none ∈ v := by
  classical
  induction hv with
  | refl => exact Or.inl ⟨none, [.nonterminal Γ.initial], rfl, .refl⟩
  | @tail _ v' _ hstep ih =>
    obtain ⟨k, hk⟩ := hstep
    rcases ih with ⟨st, u, rfl, hreach⟩ | htr
    · have hmap {f : Symbol T (SimET0LNT Γ) → Symbol T (SimET0LNT Γ)} (st' : Option (Fin Γ.degree))
          (P : Γ.NT → Prop) (ht : ∀ a, f (.terminal a) = .terminal a)
          (hn : ∀ A, if P A then f (.nonterminal (some (A, st))) = .nonterminal (some (A, st'))
            else f (.nonterminal (some (A, st))) = .nonterminal none)
          (hR : (∀ A, Symbol.nonterminal A ∈ u → P A) → ETReach Γ st' u) :
          (∃ st'' u', (tagWordET Γ st u).map f = tagWordET Γ st'' u' ∧ ETReach Γ st'' u') ∨
            Symbol.nonterminal none ∈ (tagWordET Γ st u).map f :=
        (map_tagWordET_eq_or_trap f P ht hn u).imp (fun ⟨hP, hEq⟩ => ⟨st', u, hEq, hR hP⟩) id
      have hno (h : extraRules Γ (tableKind Γ k) = ∅) :
          v' = (tagWordET Γ st u).map (baseFn Γ (tableKind Γ k)) := by
        change ET0LRule.TableStep (cdET0LTables Γ k) _ _ at hk
        rw [cdET0LTables, h, Finset.union_empty] at hk
        exact tableStep_mapTableET hk
      cases hkind : tableKind Γ k with
      | id =>
        exact Or.inl ⟨st, u, by rw [hno (by simp [hkind, extraRules]), hkind, baseFn, List.map_id],
          hreach⟩
      | enter j =>
        rw [hno (by simp [hkind, extraRules]), hkind]
        cases st with
        | none =>
          exact hmap (some j) (fun _ => True) (fun _ => rfl) (fun _ => by simp [baseFn])
            fun _ => ⟨u, hreach, .refl _⟩
        | some i =>
          exact hmap (some i) (fun _ => False) (fun _ => rfl) (fun _ => by simp [baseFn])
            fun _ => hreach
      | work j =>
        change ET0LRule.TableStep (cdET0LTables Γ k) _ _ at hk
        rw [cdET0LTables, hkind] at hk
        rcases tableStep_workTableET j st hk with ⟨rfl, u', hu', hv'⟩ | ⟨hne, hEq⟩
        · obtain ⟨u₀, hu₀, hiu⟩ := hreach
          exact Or.inl ⟨some j, u', hv', u₀, hu₀, hiu.trans hu'⟩
        · exact hEq ▸ hmap st (fun _ => False) (fun _ => rfl)
            (fun _ => by simp [baseFn, hne]) fun _ => hreach
      | exit j =>
        rw [hno (by simp [hkind, extraRules]), hkind]
        by_cases hst : st = some j
        · subst hst
          exact hmap none (· ∉ domComp Γ j) (fun _ => rfl) (fun _ => by simp [baseFn]) fun hP =>
            let ⟨u₀, hu₀, hiu⟩ := hreach
            hu₀.tail ⟨j, hiu, (normal_iff_notMem_domComp ..).mpr hP⟩
        · exact hmap st (fun _ => False) (fun _ => rfl)
            (fun _ => by simp [baseFn, hst]) fun _ => hreach
    · exact Or.inr (tableStep_trap_cdET0L hk htr)

private theorem toET0L_language_eq (Γ : CDGrammarSystem T) :
    (toET0L Γ).language = Γ.language .terminal := by
  classical
  ext w
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rcases toET0L_derives_inv Γ hw with ⟨st, u, hu, hreach⟩ | htr
    · obtain rfl : u = w.map Symbol.terminal := List.map_injective_iff.mpr
        (by rintro (_ | _) (_ | _) h <;> simp_all [Symbol.map])
        (hu.symm.trans (tagWordET_map_terminal Γ st w).symm)
      cases st with
      | none => exact hreach
      | some i =>
        obtain ⟨u₀, hu₀, hiu⟩ := hreach
        exact hu₀.tail ⟨i, hiu, Γ.normal_component_produces_map_terminal i w⟩
    · simp at htr
  · have hsim {u} (hu : Γ.Derives .terminal [.nonterminal Γ.initial] u) :
        (toET0L Γ).Derives (toET0L Γ).initial (tagWordET Γ none u) := by
      induction hu with
      | refl => exact .refl
      | @tail u₁ u₂ _ hstep ih =>
        obtain ⟨i, hcomp, hnorm⟩ := hstep
        have hphase (r : ℕ) (hr : r < 3) {v₁ v₂}
            (hd : (toET0L Γ).Derives (toET0L Γ).initial v₁)
            (hm : v₁.map (baseFn Γ
              (if r = 0 then .enter i else if r = 1 then .work i else .exit i)) = v₂) :
            (toET0L Γ).Derives (toET0L Γ).initial v₂ :=
          hd.tail ⟨⟨1 + r + 3 * i.val, show 1 + r + 3 * i.val < 3 * Γ.degree + 1 by omega⟩, by
            change ET0LRule.TableStep (cdET0LTables Γ _) _ _
            rw [cdET0LTables, tableKind_phase Γ i r hr]
            exact hm ▸ tableStep_mapTableET_mk Finset.subset_union_left
              ((toET0L Γ).mem_alphabet_of_derives hd)⟩
        have h1 := hphase 0 (by decide) ih (v₂ := tagWordET Γ (some i) u₁) (by
          simp only [tagWordET, List.map_map]
          exact List.map_congr_left fun s _ => by cases s <;> rfl)
        have h2 : (toET0L Γ).Derives (toET0L Γ).initial (tagWordET Γ (some i) u₂) := by
          clear hnorm
          induction hcomp with
          | refl => exact h1
          | tail _ hprod ihc =>
            exact ihc.tail ⟨⟨1 + 1 + 3 * i.val,
              show 1 + 1 + 3 * i.val < 3 * Γ.degree + 1 by omega⟩, by
              change ET0LRule.TableStep (cdET0LTables Γ _) _ _
              rw [cdET0LTables, tableKind_phase Γ i 1 (by decide)]
              exact tableStep_work_produces_mk i hprod ((toET0L Γ).mem_alphabet_of_derives ihc)⟩
        exact hphase 2 (by decide) h2 (by
          simp only [tagWordET, List.map_map]
          exact List.map_congr_left fun s hs => by
            cases s with
            | terminal _ => rfl
            | nonterminal A =>
              simp [Symbol.map, baseFn, (normal_iff_notMem_domComp ..).mp hnorm A hs])
    simpa [ET0LSystem.mem_language_iff] using hsim hw

/-- **Every `t`-mode `CD` grammar system generates an `ET0L` language**
(`CD_∞(t) ⊆ ET0L`, [CsuhajVarjuDassow1990; DassowPaunRozenberg1997, §3.3]). -/
theorem CDGrammarSystem.isET0L_language_terminal (Γ : CDGrammarSystem T) :
    Language.IsET0L (Γ.language .terminal) :=
  ⟨toET0L Γ, toET0L_language_eq Γ⟩

end CDToET0L

/-! ### Every `ET0L` language is in `CD_3(t)` (`ET0L ⊆ CD_3(t)`) -/

section ET0LToCD3

/-- Nonterminals of the 3-component `CD` grammar system simulating an `ET0L` system `H`,
indexed by `Fin H.alphabet.card` so the type lies in `Type 0` for arbitrary `T`. -/
private inductive FromET0LNT (H : ET0LSystem T) : Type
  | start
  | trap
  | sym (c : Fin H.alphabet.card) (k : Fin (H.numTables + 1)) (primed : Bool)

private noncomputable def encWord (H : ET0LSystem T) (k : Fin (H.numTables + 1)) (primed : Bool)
    (u : List (Symbol T H.NT)) : List (Symbol T (FromET0LNT H)) :=
  (H.encodeWord u).map fun c => Symbol.nonterminal (.sym c k primed)

@[local simp]
private theorem encWord_cons {H : ET0LSystem T} (k : Fin (H.numTables + 1)) (primed : Bool)
    {s : Symbol T H.NT} (hs : s ∈ H.alphabet) (u : List (Symbol T H.NT)) :
    encWord H k primed (s :: u) =
      .nonterminal (.sym (H.encodeSym s hs) k primed) :: encWord H k primed u := by
  simp [encWord, hs]

private theorem encWord_append (H : ET0LSystem T) (k : Fin (H.numTables + 1)) (primed : Bool)
    (u₁ u₂ : List (Symbol T H.NT)) :
    encWord H k primed (u₁ ++ u₂) = encWord H k primed u₁ ++ encWord H k primed u₂ := by
  simp [encWord, ET0LSystem.encodeWord_append]

open Classical in
private noncomputable def comp0Rules (H : ET0LSystem T) :
    Finset (ContextFreeRule T (FromET0LNT H)) :=
  insert ⟨.start, encWord H 0 true H.initial⟩
    (((Finset.univ : Finset (Fin H.alphabet.card)) ×ˢ
        (Finset.univ : Finset (Fin (H.numTables + 1)))).image fun p =>
      ⟨.sym p.1 p.2 false, [.nonterminal (.sym p.1 (p.2 + 1) true)]⟩)

private noncomputable def termSym (H : ET0LSystem T) (c : Fin H.alphabet.card) :
    Symbol T (FromET0LNT H) :=
  Symbol.map id (fun _ => .trap) (H.decodeSym c)

private theorem map_termSym_encodeWord {H : ET0LSystem T} {u : List (Symbol T H.NT)}
    (hu : ∀ s ∈ u, s ∈ H.alphabet) :
    (H.encodeWord u).map (termSym H) = u.map (Symbol.map id fun _ => FromET0LNT.trap) := by
  conv_rhs => rw [← H.map_decodeSym_encodeWord hu]
  rw [List.map_map]
  rfl

open Classical in
private noncomputable def comp1Rules (H : ET0LSystem T) :
    Finset (ContextFreeRule T (FromET0LNT H)) :=
  ((Finset.univ : Finset (Fin H.numTables)).biUnion fun j =>
    (H.tables j).attach.image fun ⟨r, hr⟩ =>
      ⟨.sym (H.encodeSym r.input (H.rules_mem j r hr).1) j.castSucc false,
        encWord H 0 true r.output⟩) ∪
  ((Finset.univ : Finset (Fin H.alphabet.card)).image fun c =>
    ⟨.sym c (Fin.last H.numTables) false, [termSym H c]⟩)

open Classical in
private noncomputable def comp2Rules (H : ET0LSystem T) :
    Finset (ContextFreeRule T (FromET0LNT H)) :=
  ((Finset.univ : Finset (Fin H.alphabet.card)) ×ˢ
      (Finset.univ : Finset (Fin (H.numTables + 1)))).image fun p =>
    ⟨.sym p.1 p.2 true, [.nonterminal (.sym p.1 p.2 false)]⟩

/-- A 3-component `CD` grammar system simulating an arbitrary `ET0L` system `H` in `t`-mode. -/
private noncomputable abbrev fromET0L (H : ET0LSystem T) : CDGrammarSystem T where
  NT := FromET0LNT H
  initial := .start
  degree := 3
  components i :=
    match i.val with
    | 0 => comp0Rules H
    | 1 => comp1Rules H
    | _ => comp2Rules H

private theorem mem_comp0Rules_iff (H : ET0LSystem T) (r : ContextFreeRule T (FromET0LNT H)) :
    r ∈ comp0Rules H ↔
      r = ⟨.start, encWord H 0 true H.initial⟩ ∨
      (∃ (c : Fin H.alphabet.card) (k : Fin (H.numTables + 1)),
        ⟨.sym c k false, [.nonterminal (.sym c (k + 1) true)]⟩ = r) := by
  classical
  simp only [comp0Rules, Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_self, true_and, Prod.exists]

private theorem mem_comp1Rules_iff (H : ET0LSystem T) (r : ContextFreeRule T (FromET0LNT H)) :
    r ∈ comp1Rules H ↔
      (∃ (j : Fin H.numTables) (r₀ : ET0LRule T H.NT) (hr₀ : r₀ ∈ H.tables j),
        ⟨.sym (H.encodeSym r₀.input (H.rules_mem j r₀ hr₀).1) j.castSucc false,
          encWord H 0 true r₀.output⟩ = r) ∨
      (∃ c : Fin H.alphabet.card,
        ⟨.sym c (Fin.last H.numTables) false, [termSym H c]⟩ = r) := by
  classical
  simp only [comp1Rules, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_attach, Subtype.exists]

private theorem mem_comp2Rules_iff (H : ET0LSystem T) (r : ContextFreeRule T (FromET0LNT H)) :
    r ∈ comp2Rules H ↔
      ∃ (c : Fin H.alphabet.card) (k : Fin (H.numTables + 1)),
        ⟨.sym c k true, [.nonterminal (.sym c k false)]⟩ = r := by
  classical
  simp only [comp2Rules, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_self, true_and,
    Prod.exists]

private theorem comp0_bipartite (H : ET0LSystem T) :
    ∀ r ∈ comp0Rules H, ∀ r' ∈ comp0Rules H, Symbol.nonterminal r'.input ∉ r.output := by
  intro r hr r' hr' hm
  rcases (mem_comp0Rules_iff H r).mp hr with rfl | ⟨_, _, rfl⟩ <;>
    rcases (mem_comp0Rules_iff H r').mp hr' with rfl | ⟨_, _, rfl⟩ <;>
    simp [encWord] at hm

private theorem comp1_bipartite (H : ET0LSystem T) :
    ∀ r ∈ comp1Rules H, ∀ r' ∈ comp1Rules H, Symbol.nonterminal r'.input ∉ r.output := by
  intro r hr r' hr' hm
  have hnotF {c k} : Symbol.nonterminal (.sym c k false) ∉ r.output := by
    rcases (mem_comp1Rules_iff H r).mp hr with ⟨_, _, _, rfl⟩ | ⟨c₀, rfl⟩
    · simp [encWord]
    · cases h : H.decodeSym c₀ <;> simp [termSym, Symbol.map, h]
  rcases (mem_comp1Rules_iff H r').mp hr' with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
  · exact hnotF hm
  · exact hnotF hm

private theorem comp2_bipartite (H : ET0LSystem T) :
    ∀ r ∈ comp2Rules H, ∀ r' ∈ comp2Rules H, Symbol.nonterminal r'.input ∉ r.output := by
  intro r hr r' hr' hm
  obtain ⟨_, _, rfl⟩ := (mem_comp2Rules_iff H r).mp hr
  obtain ⟨_, _, rfl⟩ := (mem_comp2Rules_iff H r').mp hr'
  simp at hm

private theorem phaseStep_comp0_start (H : ET0LSystem T) {v : List (Symbol T (FromET0LNT H))} :
    (fromET0L H).PhaseStep .terminal (0 : Fin 3) [.nonterminal .start] v ↔
      v = encWord H 0 true H.initial := by
  simpa using bipartite_phaseStep_map_unique (Γ := fromET0L H) (i := 0) (comp0_bipartite H)
    (fun _ : Unit => .start) (fun _ => encWord H 0 true H.initial) (l := [()])
    (fun _ _ => (mem_comp0Rules_iff H _).mpr (Or.inl rfl))
    (fun _ _ r hr hri => by
      rcases (mem_comp0Rules_iff H r).mp hr with rfl | ⟨_, _, rfl⟩ <;> simp_all) (v := v)

private theorem phaseStep_comp0_unprimed (H : ET0LSystem T) (k : Fin (H.numTables + 1))
    (u : List (Symbol T H.NT)) {v : List (Symbol T (FromET0LNT H))} :
    (fromET0L H).PhaseStep .terminal (0 : Fin 3) (encWord H k false u) v ↔
      v = encWord H (k + 1) true u := by
  have h := bipartite_phaseStep_map_unique (Γ := fromET0L H) (i := 0) (comp0_bipartite H)
    (fun c => .sym c k false) (fun c => [.nonterminal (.sym c (k + 1) true)])
    (l := H.encodeWord u)
    (fun c _ => (mem_comp0Rules_iff H _).mpr (Or.inr ⟨c, k, rfl⟩))
    (fun c _ r hr hri => by
      rcases (mem_comp0Rules_iff H r).mp hr with rfl | ⟨_, _, rfl⟩ <;> simp_all) (v := v)
  conv_rhs => rw [encWord, ← List.flatMap_singleton' (l := List.map _ _), List.flatMap_map]
  simpa [encWord, Function.comp_def] using h

private theorem phaseStep_comp2_primed (H : ET0LSystem T) (k : Fin (H.numTables + 1))
    (u : List (Symbol T H.NT)) {v : List (Symbol T (FromET0LNT H))} :
    (fromET0L H).PhaseStep .terminal (2 : Fin 3) (encWord H k true u) v ↔
      v = encWord H k false u := by
  have h := bipartite_phaseStep_map_unique (Γ := fromET0L H) (i := 2) (comp2_bipartite H)
    (fun c => .sym c k true) (fun c => [.nonterminal (.sym c k false)])
    (l := H.encodeWord u)
    (fun c _ => (mem_comp2Rules_iff H _).mpr ⟨c, k, rfl⟩)
    (fun c _ r hr hri => by
      obtain ⟨_, _, rfl⟩ := (mem_comp2Rules_iff H r).mp hr
      simp_all) (v := v)
  conv_rhs => rw [encWord, ← List.flatMap_singleton' (l := List.map _ _), List.flatMap_map]
  simpa [encWord, Function.comp_def] using h

private theorem phaseStep_comp1_lt (H : ET0LSystem T) (j : Fin H.numTables)
    {u : List (Symbol T H.NT)} (hu : ∀ s ∈ u, s ∈ H.alphabet)
    {v : List (Symbol T (FromET0LNT H))} :
    (fromET0L H).PhaseStep .terminal (1 : Fin 3) (encWord H j.castSucc false u) v ↔
      ∃ u', ET0LRule.TableStep (H.tables j) u u' ∧ v = encWord H 0 true u' := by
  change ((fromET0L H).component (1 : Fin 3)).Derives _ _ ∧ _ ↔ _
  rw [← bipartiteStep_iff_derives_normal (comp1_bipartite H)]
  induction u generalizing v with
  | nil =>
    simp only [encWord, ET0LSystem.encodeWord_nil, List.map_nil, ET0LRule.tableStep_nil_iff,
      exists_eq_left]
    exact bipartiteStep_nil_iff
  | cons s u ih =>
    have hs := hu s List.mem_cons_self
    have hrest {v'} := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx)) (v := v')
    rw [encWord_cons _ false hs, bipartiteStep_nonterminal_cons_iff]
    refine ⟨fun h => ?_, fun ⟨u', hu', h⟩ => ?_⟩
    · rcases h with ⟨r, hr, hri, v', htail, rfl⟩ | ⟨hno, -⟩
      · rcases (mem_comp1Rules_iff H r).mp hr with ⟨j', r₀, hr₀, rfl⟩ | ⟨_, rfl⟩
        · obtain ⟨hc, rfl⟩ : _ ∧ j' = j := by simpa [Fin.castSucc_inj] using hri
          obtain rfl : r₀.input = s := by simpa using congrArg H.decodeSym hc
          obtain ⟨u', hu', rfl⟩ := hrest.mp htail
          exact ⟨r₀.output ++ u', .cons hr₀ hu', (encWord_append H 0 true r₀.output u').symm⟩
        · exact absurd (by simpa using hri : _ ∧ Fin.last H.numTables = j.castSucc).2.symm
            (Fin.castSucc_ne_last j)
      · obtain ⟨r₀, hr₀, rfl⟩ := H.complete j s hs
        exact absurd rfl (hno _ ((mem_comp1Rules_iff H _).mpr (Or.inl ⟨j, r₀, hr₀, rfl⟩)))
    · obtain ⟨r₀, hr₀, rfl, u'', hu'', rfl⟩ := ET0LRule.tableStep_cons_iff.mp hu'
      exact Or.inl ⟨_, (mem_comp1Rules_iff H _).mpr (Or.inl ⟨j, r₀, hr₀, rfl⟩), rfl, _,
        hrest.mpr ⟨u'', hu'', rfl⟩, h.trans (encWord_append H 0 true r₀.output u'')⟩

private theorem phaseStep_comp1_last_iff (H : ET0LSystem T) (u : List (Symbol T H.NT))
    {v : List (Symbol T (FromET0LNT H))} :
    (fromET0L H).PhaseStep .terminal (1 : Fin 3) (encWord H (Fin.last H.numTables) false u) v ↔
      v = (H.encodeWord u).map (termSym H) := by
  have h := bipartite_phaseStep_map_unique (Γ := fromET0L H) (i := 1) (comp1_bipartite H)
    (fun c => .sym c (Fin.last H.numTables) false) (fun c => [termSym H c])
    (l := H.encodeWord u)
    (fun c _ => (mem_comp1Rules_iff H _).mpr (Or.inr ⟨c, rfl⟩))
    (fun c _ r hr hri => by
      rcases (mem_comp1Rules_iff H r).mp hr with ⟨j, _, _, rfl⟩ | ⟨_, rfl⟩
      · simp [Fin.castSucc_ne_last] at hri
      · simp_all) (v := v)
  rw [← List.flatMap_singleton' (l := (H.encodeWord u).map (termSym H)), List.flatMap_map]
  simpa [encWord, Function.comp_def] using h

private theorem fromET0L_comp_input_shape (H : ET0LSystem T) {i : Fin 3}
    {r : ContextFreeRule T (FromET0LNT H)} (hr : r ∈ (fromET0L H).components i) :
    (i.val = 0 ∧ r.input = .start) ∨ ∃ c k, r.input = .sym c k (decide (i.val = 2)) := by
  match i with
  | ⟨0, _⟩ => rcases (mem_comp0Rules_iff H r).mp hr with rfl | ⟨_, _, rfl⟩ <;> simp
  | ⟨1, _⟩ => rcases (mem_comp1Rules_iff H r).mp hr with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp
  | ⟨2, _⟩ =>
    obtain ⟨c, k, rfl⟩ := (mem_comp2Rules_iff H r).mp hr
    exact Or.inr ⟨c, k, rfl⟩

private theorem fromET0L_derives_rot (H : ET0LSystem T) (u : List (Symbol T H.NT))
    (k : Fin (H.numTables + 1)) :
    (fromET0L H).Derives .terminal (encWord H 0 true u) (encWord H k true u) :=
  Fin.induction .refl (fun i ih =>
    (ih.tail ⟨2, (phaseStep_comp2_primed H i.castSucc u).mpr rfl⟩).tail
      ⟨0, (Fin.ext (by simp) : i.castSucc + 1 = i.succ) ▸
        (phaseStep_comp0_unprimed H i.castSucc u).mpr rfl⟩) k

private theorem fromET0L_derives_inv (H : ET0LSystem T)
    {v : List (Symbol T (FromET0LNT H))}
    (hv : (fromET0L H).Derives .terminal [.nonterminal .start] v) :
    v = [.nonterminal .start] ∨
    (∃ u, v = u.map (Symbol.map id fun _ => FromET0LNT.trap) ∧ H.Derives H.initial u) ∨
    (∃ (u : List (Symbol T H.NT)) (k : Fin (H.numTables + 1)) (primed : Bool),
      v = encWord H k primed u ∧ H.Derives H.initial u) := by
  induction hv with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    obtain ⟨i, hphase⟩ := hstep
    rcases ih with rfl | ⟨u, rfl, hu⟩ | ⟨u, k, primed, rfl, hu⟩
    · match i with
      | ⟨0, _⟩ =>
        exact Or.inr (Or.inr ⟨H.initial, 0, true, (phaseStep_comp0_start H).mp hphase, .refl⟩)
      | ⟨1, _⟩ | ⟨2, _⟩ =>
        exact Or.inl ((fromET0L H).phaseStep_terminal_eq_of_forall_notMem (fun r hr hm => by
          rcases fromET0L_comp_input_shape H hr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> simp_all) hphase).symm
    · refine Or.inr (Or.inl ⟨u, ((fromET0L H).phaseStep_terminal_eq_of_forall_notMem
        (fun r hr hm => ?_) hphase).symm, hu⟩)
      obtain ⟨s, -, hs⟩ := List.mem_map.mp hm
      cases s <;> rcases fromET0L_comp_input_shape H hr with ⟨_, _⟩ | ⟨_, _, _⟩ <;>
        simp_all [Symbol.map]
    · match primed, i with
      | true, ⟨2, _⟩ =>
        exact Or.inr (Or.inr ⟨u, k, false, (phaseStep_comp2_primed H k u).mp hphase, hu⟩)
      | false, ⟨0, _⟩ =>
        exact Or.inr (Or.inr ⟨u, k + 1, true, (phaseStep_comp0_unprimed H k u).mp hphase, hu⟩)
      | false, ⟨1, _⟩ =>
        have hu_alph := H.mem_alphabet_of_derives hu
        refine k.lastCases (motive := fun k =>
            (fromET0L H).PhaseStep .terminal (1 : Fin 3) (encWord H k false u) _ → _)
          (fun hlast => Or.inr (Or.inl ⟨u,
            ((phaseStep_comp1_last_iff H u).mp hlast).trans (map_termSym_encodeWord hu_alph), hu⟩))
          (fun j hj =>
            let ⟨u', hu', hEq⟩ := (phaseStep_comp1_lt H j hu_alph).mp hj
            Or.inr (Or.inr ⟨u', 0, true, hEq, hu.tail ⟨j, hu'⟩⟩)) hphase
      | true, ⟨0, _⟩ | true, ⟨1, _⟩ | false, ⟨2, _⟩ =>
        exact Or.inr (Or.inr ⟨u, k, _, ((fromET0L H).phaseStep_terminal_eq_of_forall_notMem
          (fun r hr hm => by
            rcases fromET0L_comp_input_shape H hr with ⟨_, _⟩ | ⟨_, _, _⟩ <;>
              simp_all [encWord]) hphase).symm, hu⟩)

private theorem fromET0L_language_eq (H : ET0LSystem T) :
    (fromET0L H).language .terminal = H.language := by
  ext w
  constructor
  · intro hw
    rcases fromET0L_derives_inv H hw with hst | ⟨u, hu, h⟩ | ⟨u, _, _, hu, h⟩
    · cases w <;> cases hst
    · have hu' : u = w.map Symbol.terminal := List.ext_getElem
        (by simpa using (congrArg List.length hu).symm) fun n h1 h2 => by
          have hget := congrArg (fun l => l[n]?) hu
          simp only [List.getElem?_map, List.getElem?_eq_getElem h1,
            List.getElem?_eq_getElem (List.length_map _ ▸ h2), Option.map_some,
            Option.some.injEq] at hget
          cases hu_n : u[n] <;> simp_all [Symbol.map]
      rwa [hu'] at h
    · obtain ⟨rfl, rfl⟩ :=
        H.eq_nil_of_map_terminal_eq_map_encodeWord (H.mem_alphabet_of_derives h) hu
      exact h
  · intro hw
    have hsim {u} (hu : H.Derives H.initial u) :
        (fromET0L H).Derives .terminal [.nonterminal .start] (encWord H 0 true u) := by
      induction hu with
      | refl => exact .single ⟨0, (phaseStep_comp0_start H).mpr rfl⟩
      | @tail u₁ _ hprev hstep ih =>
        obtain ⟨j, hj⟩ := hstep
        exact ((ih.trans (fromET0L_derives_rot H u₁ j.castSucc)).tail
          ⟨2, (phaseStep_comp2_primed H j.castSucc u₁).mpr rfl⟩).tail
          ⟨1, (phaseStep_comp1_lt H j (H.mem_alphabet_of_derives hprev)).mpr ⟨_, hj, rfl⟩⟩
    exact (((hsim hw).trans (fromET0L_derives_rot H _ (Fin.last _))).tail
      ⟨2, (phaseStep_comp2_primed H (Fin.last _) _).mpr rfl⟩).tail
      ⟨1, (phaseStep_comp1_last_iff H _).mpr (by
        rw [map_termSym_encodeWord (H.mem_alphabet_of_derives hw)]
        simp [Symbol.map, Function.comp_def])⟩

/-- **Every `ET0L` language is generated by a 3-component `t`-mode `CD` grammar system**
(`ET0L ⊆ CD_3(t)`, [CsuhajVarjuDassow1990; DassowPaunRozenberg1997, §3.3]). -/
theorem Language.IsET0L.mem_cdLanguageClass_three_terminal {L : _root_.Language T}
    (hL : Language.IsET0L L) : L ∈ CDLanguageClass T 3 .terminal := by
  obtain ⟨H, rfl⟩ := hL
  exact ⟨fromET0L H, rfl, fromET0L_language_eq H⟩

/-- **Terminal-mode characterization for `n ≥ 3`** [CsuhajVarjuDassow1990;
DassowPaunRozenberg1997, §3.3]: every degree `n ≥ 3` in `t`-mode characterizes the `ET0L`
languages (`CD_n(t) = ET0L`). -/
theorem cdLanguageClass_terminal_eq_isET0L {n : ℕ} (hn : 3 ≤ n) :
    CDLanguageClass T n .terminal = { L : _root_.Language T | Language.IsET0L L } := by
  apply Set.Subset.antisymm
  · rintro L ⟨Γ, -, rfl⟩
    exact Γ.isET0L_language_terminal
  · intro L hL
    exact cdLanguageClass_mono hn .terminal hL.mem_cdLanguageClass_three_terminal

/-- **Unbounded-degree `t`-mode characterization** (`CD_∞(t) = ET0L`,
[CsuhajVarjuDassow1990; DassowPaunRozenberg1997, §3.3]). -/
theorem cdLanguageClassInf_terminal_eq_isET0L :
    CDLanguageClassInf T .terminal = { L : _root_.Language T | Language.IsET0L L } := by
  apply Set.Subset.antisymm
  · rintro L ⟨Γ, rfl⟩
    exact Γ.isET0L_language_terminal
  · intro L hL
    exact cdLanguageClass_subset_inf 3 .terminal hL.mem_cdLanguageClass_three_terminal

end ET0LToCD3

/-! ### Strict separation `CF = CD_2(t) ⊂ CD_3(t) = ET0L` via `{a^{2^n}}` -/

section StrictSeparation

/-- 3-component `CD` grammar system generating `{a^{2^n} | n ∈ ℕ}` in `t`-mode:
`P₀ = {S → A A}`, `P₁ = {A → S}`, `P₂ = {S → a}` (`false` = `S`, `true` = `A`). -/
private abbrev pow2CD (a : T) : CDGrammarSystem T where
  NT := Bool
  initial := false
  degree := 3
  components i :=
    match i.val with
    | 0 => {⟨false, [.nonterminal true, .nonterminal true]⟩}
    | 1 => {⟨true, [.nonterminal false]⟩}
    | _ => {⟨false, [.terminal a]⟩}

private theorem pow2CD_phase_replicate {a : T} {i : Fin 3} {A : Bool} {k : ℕ}
    {s : Symbol T Bool} (hrules : (pow2CD a).components i = {⟨A, List.replicate k s⟩})
    (hnot : Symbol.nonterminal A ≠ s) (m : ℕ) {v : List (Symbol T Bool)} :
    (pow2CD a).PhaseStep .terminal i (List.replicate m (.nonterminal A)) v ↔
      v = List.replicate (k * m) s := by
  have h := bipartite_phaseStep_map_unique (Γ := pow2CD a) (i := i)
    (fun r hr r' hr' => by
      rw [hrules] at hr hr'
      simp_all)
    (fun _ : Unit => A) (fun _ => List.replicate k s) (l := List.replicate m ())
    (fun _ _ => by
      rw [hrules]
      exact Finset.mem_singleton_self _)
    (fun _ _ r hr _ => by
      rw [hrules] at hr
      simp_all) (v := v)
  simpa [Function.comp_def, List.map_replicate, List.flatMap_replicate,
    List.flatten_replicate_replicate, Nat.mul_comm] using h

private theorem pow2CD_language (a : T) : (pow2CD a).language .terminal = Language.pow2 a := by
  have hp0 {m v} := pow2CD_phase_replicate (a := a) (i := 0) (k := 2) rfl (by simp) m (v := v)
  have hp1 {m v} := pow2CD_phase_replicate (a := a) (i := 1) (k := 1) rfl (by simp) m (v := v)
  have hp2 {m v} := pow2CD_phase_replicate (a := a) (i := 2) (k := 1) rfl (by simp) m (v := v)
  ext w
  constructor
  · intro hw
    have hinv {v} (hv : (pow2CD a).Derives .terminal [.nonterminal false] v) :
        ∃ n : ℕ,
          v = List.replicate (2 ^ n) (.nonterminal false) ∨
          v = List.replicate (2 ^ (n + 1)) (.nonterminal true) ∨
          v = List.replicate (2 ^ n) (.terminal a) := by
      induction hv with
      | refl => exact ⟨0, Or.inl rfl⟩
      | tail _ hstep ih =>
        obtain ⟨i, hphase⟩ := hstep
        have hstay {u' v'} (hno : ∀ r ∈ (pow2CD a).components i, Symbol.nonterminal r.input ∉ u')
            (hp : (pow2CD a).PhaseStep .terminal i u' v') : v' = u' :=
          ((pow2CD a).phaseStep_terminal_eq_of_forall_notMem hno hp).symm
        obtain ⟨n, rfl | rfl | rfl⟩ := ih
        · match i with
          | ⟨0, _⟩ => exact ⟨n, Or.inr (Or.inl (pow_succ' 2 n ▸ hp0.mp hphase))⟩
          | ⟨1, _⟩ => exact ⟨n, Or.inl (hstay (by simp [pow2CD]) hphase)⟩
          | ⟨2, _⟩ => exact ⟨n, Or.inr (Or.inr (by simpa using hp2.mp hphase))⟩
        · match i with
          | ⟨0, _⟩ | ⟨2, _⟩ => exact ⟨n, Or.inr (Or.inl (hstay (by simp [pow2CD]) hphase))⟩
          | ⟨1, _⟩ => exact ⟨n + 1, Or.inl (by simpa using hp1.mp hphase)⟩
        · exact ⟨n, Or.inr (Or.inr (hstay (by simp [pow2CD]) hphase))⟩
    obtain ⟨n, h1 | h2 | h3⟩ := hinv hw
    · exact absurd (h1 ▸ List.mem_replicate.mpr ⟨(Nat.two_pow_pos n).ne', rfl⟩) (by simp)
    · exact absurd (h2 ▸ List.mem_replicate.mpr ⟨(Nat.two_pow_pos (n + 1)).ne', rfl⟩) (by simp)
    · exact ⟨n, List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj)
        (by rwa [← List.map_replicate] at h3)⟩
  · rintro ⟨n, rfl⟩
    have hpow (k : ℕ) : (pow2CD a).Derives .terminal [.nonterminal false]
        (List.replicate (2 ^ k) (.nonterminal false)) :=
      Nat.rec .refl (fun k ih => pow_succ' 2 k ▸
        (ih.tail ⟨0, hp0.mpr rfl⟩).tail ⟨1, hp1.mpr (by simp)⟩) k
    rw [CDGrammarSystem.mem_language_iff, List.map_replicate]
    exact (hpow n).tail ⟨2, hp2.mpr (by simp)⟩

/-- `{a^{2^n} | n ∈ ℕ}` is generated by a 3-component `CD` grammar system. -/
theorem pow2_mem_cdLanguageClass_three_terminal (a : T) :
    Language.pow2 a ∈ CDLanguageClass T 3 .terminal :=
  ⟨pow2CD a, rfl, pow2CD_language a⟩

/-- **Strict hierarchy at degree 3 in `t`-mode** [CsuhajVarjuDassow1990;
DassowPaunRozenberg1997, §3.3]: over any nonempty terminal alphabet `T`, `CD_2(t) ⊂ CD_3(t)`.
(The hypothesis `Nonempty T` is sharp: over an empty alphabet every language is finite and
therefore context-free.) -/
theorem cdLanguageClass_two_terminal_ssubset_three [Nonempty T] :
    CDLanguageClass T 2 .terminal ⊂ CDLanguageClass T 3 .terminal := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨cdLanguageClass_mono (by decide) .terminal, fun heq => ?_⟩
  obtain ⟨a⟩ := ‹Nonempty T›
  have hmem : Language.pow2 a ∈ CDLanguageClass T 2 .terminal :=
    heq ▸ pow2_mem_cdLanguageClass_three_terminal a
  rw [cdLanguageClass_two_terminal] at hmem
  exact Language.not_isContextFree_pow2 a hmem

/-- Over any nonempty terminal alphabet `T`, the context-free languages form a strict subset of
the `ET0L` languages (`CF ⊂ ET0L`). -/
theorem contextFree_ssubset_isET0L [Nonempty T] :
    { L : _root_.Language T | L.IsContextFree } ⊂
      { L : _root_.Language T | Language.IsET0L L } := by
  rw [← cdLanguageClass_two_terminal, ← cdLanguageClass_terminal_eq_isET0L le_rfl]
  exact cdLanguageClass_two_terminal_ssubset_three

end StrictSeparation

end Cslib
