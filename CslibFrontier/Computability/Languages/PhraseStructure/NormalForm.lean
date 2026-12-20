/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.PhraseStructure.Basic
import CslibFrontier.Computability.Languages.ContextSensitive.NormalForm
import CslibFrontier.Foundations.Data.List.Forall2

/-!
# Kuroda normal form and context-sensitive witness `{aⁿ bⁿ cⁿ | n ≥ 1}`

Formalizes Kuroda normal form for noncontracting grammars and the classical non-context-free
context-sensitive language witness [MateescuSalomaa1997; Kuroda1964], building on
`Cslib.Language.IsNoncontracting`, `Cslib.Language.IsContextSensitive`, and
`Cslib.Language.isNoncontracting_iff_isContextSensitive` from
`CslibFrontier.Computability.Languages.ContextSensitive`:

* **Kuroda normal form** (`Cslib.Language.PhraseStructureGrammar.exists_kurodaNormalForm`): every
  length-nondecreasing grammar—and hence every `ε`-free noncontracting or context-sensitive
  grammar—has an equivalent grammar whose rules all have the shape `A → a`, `A → B C`, or
  `A B → C D`.
* **Pure context-sensitive compilation from Kuroda normal form**
  (`Cslib.Language.PhraseStructureGrammar.exists_pureContextSensitive_of_kuroda`): every Kuroda
  normal-form grammar compiles to pure context-sensitive rules with no terminals on any left-hand
  side (used in the single-eraser type-0 normal form).
* **Classical non-context-free witness** (`Cslib.Language.anbncn_isContextSensitive`):
  `{aⁿ bⁿ cⁿ | n ≥ 1}` is context-sensitive for any symbols `a, b, c : T`.

## Main results

* `Cslib.Language.PhraseStructureGrammar.exists_kurodaNormalForm`: Kuroda normal form
  ([Kuroda1964; MateescuSalomaa1997]).
* `Cslib.Language.PhraseStructureGrammar.exists_pureContextSensitive_of_kuroda`: compiling Kuroda
  normal form into pure context-sensitive rules with no terminals on any left-hand side.
* `Cslib.Language.anbncn_isContextSensitive`: `{aⁿ bⁿ cⁿ | n ≥ 1}` is context-sensitive
  ([MateescuSalomaa1997]).

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*, Handbook of Formal
  Languages, Vol. 1, Chapter 4, pp. 175–251][MateescuSalomaa1997]
* [S.-Y. Kuroda, *Classes of languages and linear-bounded automata*, Information and Control 7(2),
  pp. 207–223, 1964][Kuroda1964]
-/

public section

namespace Cslib.Language.PhraseStructureGrammar

open Cslib.PostCorrespondence Relation Cslib.ForMathlib.Symbol

variable {T : Type*}

/-! ### Step 1: Eliminating unit rules `A → B` -/

private def IsUnitRule {NT : Type*} (d : Domino (Symbol T NT)) : Prop :=
  ∃ A B : NT, d = ⟨[Symbol.nonterminal A], [Symbol.nonterminal B]⟩

private def UnitStep (G : PhraseStructureGrammar T) (A B : G.NT) : Prop :=
  ⟨[Symbol.nonterminal A], [Symbol.nonterminal B]⟩ ∈ G.rules

private abbrev UnitReaches (G : PhraseStructureGrammar T) : G.NT → G.NT → Prop :=
  ReflTransGen (UnitStep G)

private theorem unitReaches_mem_insert_usedNonterminals {G : PhraseStructureGrammar T}
    [DecidableEq G.NT] {A' A : G.NT} (h : UnitReaches G A' A) :
    A' ∈ insert A G.usedNonterminals := by
  rcases ReflTransGen.cases_head h with rfl | ⟨B, hstep, _⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (G.mem_usedNonterminals_of_rule_top hstep List.mem_cons_self)

private def SymUnitReaches (G : PhraseStructureGrammar T) :
    Symbol T G.NT → Symbol T G.NT → Prop
  | .terminal a, .terminal b => a = b
  | .nonterminal A, .nonterminal B => UnitReaches G A B
  | _, _ => False

private instance instReflSymUnitReaches (G : PhraseStructureGrammar T) :
    Std.Refl (SymUnitReaches G) where
  refl x := by
    cases x with
    | terminal _ => exact rfl
    | nonterminal _ => exact .refl

private instance instTransSymUnitReaches (G : PhraseStructureGrammar T) :
    Trans (SymUnitReaches G) (SymUnitReaches G) (SymUnitReaches G) where
  trans {x y z} hxy hyz := by
    cases x <;> cases y <;> cases z <;>
      first | exact hxy.trans hyz | exact False.elim hxy | exact False.elim hyz

private abbrev WordUnitReaches (G : PhraseStructureGrammar T) :
    List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
  List.Forall₂ (SymUnitReaches G)

private theorem wordUnitReaches_of_unitStep {G : PhraseStructureGrammar T}
    {p s : List (Symbol T G.NT)} {A B : G.NT} (h : UnitStep G A B) :
    WordUnitReaches G (p ++ [Symbol.nonterminal A] ++ s) (p ++ [Symbol.nonterminal B] ++ s) :=
  List.rel_append (List.rel_append (List.forall₂_refl p) (.cons (.single h) .nil))
    (List.forall₂_refl s)

private theorem eq_of_wordUnitReaches_map_terminal {G : PhraseStructureGrammar T}
    {u : List (Symbol T G.NT)} {w : List T} (h : WordUnitReaches G u (w.map Symbol.terminal)) :
    u = w.map Symbol.terminal := by
  induction w generalizing u with
  | nil =>
    cases h
    rfl
  | cons a w ih =>
    cases h with
    | @cons x _ u' _ hx hrest =>
      cases x with
      | terminal b =>
        simp only [SymUnitReaches] at hx
        subst hx
        exact congrArg (Symbol.terminal b :: ·) (ih hrest)
      | nonterminal _ => exact False.elim hx

private theorem derives_of_forall₂_unitReaches {G : PhraseStructureGrammar T}
    {u' u : List G.NT} (h : List.Forall₂ (UnitReaches G) u' u) :
    G.Derives (u'.map Symbol.nonterminal) (u.map Symbol.nonterminal) := by
  induction h with
  | nil => exact .refl
  | @cons A' A t' t hA _ ih =>
    have h1 : G.Derives [Symbol.nonterminal A'] [Symbol.nonterminal A] := by
      induction hA with
      | refl => exact .refl
      | tail _ hstep ihA => exact ihA.tail ⟨[], _, [], hstep, rfl, rfl⟩
    rw [List.map_cons, List.map_cons, ← List.singleton_append, ← List.singleton_append]
    exact (G.derives_append_right h1 (t'.map Symbol.nonterminal)).trans
      (G.derives_append_left ih [Symbol.nonterminal A])

private theorem wordUnitReaches_map_nonterminal {G : PhraseStructureGrammar T}
    {u' : List (Symbol T G.NT)} {u : List G.NT}
    (h : WordUnitReaches G u' (u.map Symbol.nonterminal)) :
    ∃ ns : List G.NT, u' = ns.map Symbol.nonterminal ∧ List.Forall₂ (UnitReaches G) ns u := by
  induction u generalizing u' with
  | nil =>
    cases h
    exact ⟨[], rfl, .nil⟩
  | cons A u ih =>
    cases h with
    | @cons x _ u'' _ hx hrest =>
      cases x with
      | terminal _ => exact False.elim hx
      | nonterminal A' =>
        obtain ⟨ns, rfl, hns⟩ := ih hrest
        exact ⟨A' :: ns, rfl, .cons hx hns⟩

private theorem exists_map_nonterminal {NT : Type*} {l : List (Symbol T NT)}
    (hl : ∀ s ∈ l, ∃ n : NT, s = Symbol.nonterminal n) :
    ∃ u : List NT, l = u.map Symbol.nonterminal :=
  let ⟨u, hu⟩ := (Set.ext_iff.mp (Set.range_list_map Symbol.nonterminal) l).mpr
    fun s hs => let ⟨n, hn⟩ := hl s hs; ⟨n, hn.symm⟩
  ⟨u, hu.symm⟩

private def extractNonterminals {NT : Type*} : List (Symbol T NT) → Option (List NT)
  | [] => some []
  | .terminal _ :: _ => none
  | .nonterminal A :: rest => (extractNonterminals rest).map (A :: ·)

private theorem extractNonterminals_map {NT : Type*} (u : List NT) :
    extractNonterminals (T := T) (u.map Symbol.nonterminal) = some u := by
  induction u with
  | nil => rfl
  | cons A u ih => simp [extractNonterminals, ih]

private theorem extractNonterminals_eq_some {NT : Type*} {w : List (Symbol T NT)} {u : List NT}
    (h : extractNonterminals w = some u) : w = u.map Symbol.nonterminal := by
  induction w generalizing u with
  | nil =>
    cases h
    rfl
  | cons s w ih =>
    cases s with
    | terminal _ => simp [extractNonterminals] at h
    | nonterminal A =>
      simp only [extractNonterminals, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      rw [ih hv]
      rfl

open scoped Classical in
private noncomputable def unitPreimages (G : PhraseStructureGrammar T) :
    List G.NT → Finset (List G.NT)
  | [] => {[]}
  | A :: rest =>
      ((insert A G.usedNonterminals).filter (UnitReaches G · A)).biUnion fun A' =>
        (unitPreimages G rest).image (A' :: ·)

private theorem mem_unitPreimages (G : PhraseStructureGrammar T) {u u' : List G.NT} :
    u' ∈ unitPreimages G u ↔ List.Forall₂ (UnitReaches G) u' u := by
  classical
  induction u generalizing u' with
  | nil =>
    simp only [unitPreimages, Finset.mem_singleton]
    exact ⟨fun h => by subst h; exact .nil, fun h => by cases h; rfl⟩
  | cons A rest ih =>
    simp only [unitPreimages, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨A', ⟨-, hA'⟩, t', ht', rfl⟩
      exact .cons hA' (ih.mp ht')
    · intro h
      cases h with
      | @cons A' _ t' _ hA' hrest =>
        exact ⟨A', ⟨unitReaches_mem_insert_usedNonterminals hA', hA'⟩, t', ih.mpr hrest, rfl⟩

/-- A grammar satisfies `IsPreKuroda` when every rule is either `A → a` or purely nonterminal
`u → v` with `1 ≤ |u| ≤ |v|` and `2 ≤ |v|`. -/
private def IsPreKuroda (G : PhraseStructureGrammar T) : Prop :=
  ∀ d ∈ G.rules,
    (∃ A a, d = ⟨[Symbol.nonterminal A], [Symbol.terminal a]⟩) ∨
    (∃ u v : List G.NT, d = ⟨u.map Symbol.nonterminal, v.map Symbol.nonterminal⟩ ∧
      1 ≤ u.length ∧ u.length ≤ v.length ∧ 2 ≤ v.length)

private theorem exists_preKuroda_of_length_le (G : PhraseStructureGrammar T)
    (hlen : ∀ d ∈ G.rules, d.top.length ≤ d.bottom.length) :
    ∃ G' : PhraseStructureGrammar T, IsPreKuroda G' ∧ G'.language = G.language := by
  classical
  let G₁ := G.terminalSeparated
  have hlen₁ := G.terminalSeparated_length_le hlen
  let rules₂ : Finset (Domino (Symbol T G₁.NT)) :=
    (G₁.rules.filter (¬IsUnitRule ·)).biUnion fun d =>
      match extractNonterminals d.top with
      | some u => (unitPreimages G₁ u).image fun u' => ⟨u'.map Symbol.nonterminal, d.bottom⟩
      | none => ∅
  have hmem₂ {e} : e ∈ rules₂ ↔
      ∃ d ∈ G₁.rules, ¬IsUnitRule d ∧ ∃ u u', extractNonterminals d.top = some u ∧
        List.Forall₂ (UnitReaches G₁) u' u ∧ e = ⟨u'.map Symbol.nonterminal, d.bottom⟩ := by
    simp only [rules₂, Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun ⟨d, ⟨hd, hnu⟩, he⟩ => ?_, fun ⟨d, hd, hnu, u, u', hex, hfor, he⟩ =>
      ⟨d, ⟨hd, hnu⟩, by
        rw [hex]
        exact Finset.mem_image.mpr ⟨u', (mem_unitPreimages G₁).mpr hfor, he.symm⟩⟩⟩
    cases hex : extractNonterminals d.top with
    | none => simp [hex] at he
    | some u =>
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (by simpa [hex] using he)
      exact ⟨d, hd, hnu, u, u', hex, (mem_unitPreimages G₁).mp hu', rfl⟩
  let G₂ : PhraseStructureGrammar T :=
    { NT := G₁.NT
      initial := G₁.initial
      rules := rules₂
      hasNonterminal := fun e he => by
        obtain ⟨d, hd, -, u, u', hex, hfor, rfl⟩ := hmem₂.mp he
        obtain ⟨_, hn⟩ := G₁.hasNonterminal d hd
        have hpos : 0 < u'.length := by
          rw [hfor.length_eq, ← List.length_map (f := Symbol.nonterminal),
            ← extractNonterminals_eq_some hex]
          exact List.length_pos_of_mem hn
        obtain ⟨A, _, hA⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hpos)
        exact ⟨A, hA ▸ List.mem_cons_self⟩ }
  have hpre : IsPreKuroda G₂ := fun e he => by
    obtain ⟨d, hd, hnotunit, u, u', hex, hfor, rfl⟩ := hmem₂.mp he
    have htop_eq := extractNonterminals_eq_some hex
    rcases G.terminalSeparated_rules_pure hd with ⟨A, a, rfl⟩ | ⟨-, hb⟩
    · obtain rfl : u = [A] :=
        (List.map_injective_iff.mpr fun _ _ h => Symbol.nonterminal.inj h) htop_eq.symm
      cases hfor with
      | @cons A' _ _ _ _ hnil =>
        cases hnil
        exact .inl ⟨A', a, rfl⟩
    · obtain ⟨v, hv⟩ := exists_map_nonterminal hb
      obtain ⟨_, hn⟩ := G₁.hasNonterminal d hd
      have hpos : 0 < u.length := by simpa [htop_eq] using List.length_pos_of_mem hn
      have hl : u.length ≤ v.length := by simpa [htop_eq, hv] using hlen₁ d hd
      have hlen_eq := hfor.length_eq
      refine .inr ⟨u', v, by simp [hv], by omega, by omega, ?_⟩
      by_contra hvlt
      rcases List.length_eq_one_iff.mp (show u.length = 1 by omega) with ⟨A, rfl⟩
      rcases List.length_eq_one_iff.mp (show v.length = 1 by omega) with ⟨B, rfl⟩
      exact hnotunit ⟨A, B, by
        cases d
        simp_all⟩
  refine ⟨G₂, hpre, ?_⟩
  rw [← G.language_terminalSeparated]
  ext w
  constructor
  · intro h
    suffices ∀ a b, G₂.Derives a b → G₁.Derives a b from this _ _ h
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨p, e, s, he, rfl, rfl⟩ := hstep
      obtain ⟨d, hd, -, u, u', hex, hfor, rfl⟩ := hmem₂.mp he
      have h1 : G₁.Derives (u'.map Symbol.nonterminal) d.top :=
        (extractNonterminals_eq_some hex).symm ▸ derives_of_forall₂_unitReaches hfor
      exact ih.trans (by
        simpa only [List.append_assoc] using G₁.derives_append_left
          (G₁.derives_append_right (h1.trans (.single ⟨[], d, [], hd, by simp, by simp⟩)) s) p)
  · intro h
    suffices ∀ β, G₁.Derives β (w.map Symbol.terminal) →
        ∀ α, WordUnitReaches G₁ α β → G₂.Derives α (w.map Symbol.terminal) from
      this _ h _ (List.forall₂_refl _)
    intro β hβ
    induction hβ using ReflTransGen.head_induction_on with
    | refl => exact fun α hα => (eq_of_wordUnitReaches_map_terminal hα) ▸ .refl
    | head hstep _ ih =>
      intro α hα
      obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
      by_cases hunit : IsUnitRule d
      · obtain ⟨A, B, rfl⟩ := hunit
        exact ih α (List.Forall₂.trans hα (wordUnitReaches_of_unitStep hd))
      · obtain ⟨u, hu⟩ : ∃ u : List G₁.NT, d.top = u.map Symbol.nonterminal :=
          (G.terminalSeparated_rules_pure hd).elim (fun ⟨A, _, h⟩ => ⟨[A], h ▸ rfl⟩)
            (fun ⟨ht, _⟩ => exists_map_nonterminal ht)
        rw [hu] at hα
        obtain ⟨α₁, s', rfl, -, hα₁, hs'⟩ := hα.split_right
        obtain ⟨p', u'', rfl, -, hp', hu''⟩ := hα₁.split_right
        obtain ⟨u', rfl, hfor⟩ := wordUnitReaches_map_nonterminal hu''
        exact ReflTransGen.head ⟨p', _, s',
          hmem₂.mpr ⟨d, hd, hunit, u, u', hu ▸ extractNonterminals_map u, hfor, rfl⟩, rfl, rfl⟩
          (ih (p' ++ d.bottom ++ s') (List.rel_append
            (List.rel_append hp' (List.forall₂_refl d.bottom)) hs'))

/-! ### Step 2: Splitting long rules into Kuroda normal form -/

private def kurodaDefect (G : PhraseStructureGrammar T) : ℕ :=
  ∑ d ∈ G.rules, (d.bottom.length - 2)

private theorem kurodaNormalForm_of_defect_zero {G : PhraseStructureGrammar T}
    (hpre : IsPreKuroda G) (hzero : kurodaDefect G = 0) : G.IsKurodaNormalForm := by
  intro d hd
  have hle2 : d.bottom.length ≤ 2 := by
    have h0 := (Finset.sum_eq_zero_iff.mp hzero) d hd
    omega
  rcases hpre d hd with ⟨A, a, rfl⟩ | ⟨u, v, rfl, hu1, huv, hv2⟩
  · exact .inl ⟨A, a, rfl⟩
  · simp only [List.length_map] at hle2
    have hv : v.length = 2 := by omega
    rcases v with _ | ⟨C, _ | ⟨D, _ | _⟩⟩ <;> simp at hv
    rcases (show u.length = 1 ∨ u.length = 2 by omega) with hu | hu
    · rcases List.length_eq_one_iff.mp hu with ⟨A, rfl⟩
      exact .inr (.inl ⟨A, C, D, rfl⟩)
    · rcases u with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp at hu
      exact .inr (.inr ⟨A, B, C, D, rfl⟩)

private theorem mem_image_erase_or_eq {α β : Type*} [DecidableEq α] {s : Finset α} {f : α → β}
    {a₀ : α} (ha₀ : a₀ ∈ s) :
    (fun e => ∃ a, a ∈ s ∧ e = f a) = (fun e => (∃ a ∈ s.erase a₀, f a = e) ∨ e = f a₀) := by
  funext e
  apply propext
  simp only [Finset.mem_erase]
  refine ⟨fun ⟨a, ha, he⟩ => if h : a = a₀ then .inr (he.trans (congrArg f h))
      else .inl ⟨a, ⟨h, ha⟩, he.symm⟩,
    fun h => h.elim (fun ⟨a, ⟨_, ha⟩, he⟩ => ⟨a, ha, he.symm⟩) fun he => ⟨a₀, ha₀, he⟩⟩

private theorem split_one_long_rule {G : PhraseStructureGrammar T} (hpre : IsPreKuroda G)
    (hpos : 0 < kurodaDefect G) :
    ∃ G' : PhraseStructureGrammar T,
      IsPreKuroda G' ∧ kurodaDefect G' < kurodaDefect G ∧ G'.language = G.language := by
  classical
  obtain ⟨d₀, hd₀, hlen₀⟩ : ∃ d ∈ G.rules, 3 ≤ d.bottom.length := by
    by_contra hall
    push Not at hall
    have h0 : kurodaDefect G = 0 := Finset.sum_eq_zero fun d hd => Nat.sub_eq_zero_of_le (by
      have := hall d hd
      omega)
    omega
  rcases hpre d₀ hd₀ with ⟨_, _, rfl⟩ | ⟨u, v, hd₀_eq, hu1, huv, hv2⟩
  · simp at hlen₀
  have hv3 : 3 ≤ v.length := by simpa [hd₀_eq] using hlen₀
  let lift : Symbol T G.NT → Symbol T (Option G.NT) := mapNT some
  let d₁ : Domino (Symbol T (Option G.NT)) :=
    ⟨((u.take 2).map some).map Symbol.nonterminal,
      (((v.take 1).map some) ++ [none]).map Symbol.nonterminal⟩
  let d₂ : Domino (Symbol T (Option G.NT)) :=
    ⟨(none :: (u.drop 2).map some).map Symbol.nonterminal,
      ((v.drop 1).map some).map Symbol.nonterminal⟩
  let G' : PhraseStructureGrammar T :=
    { NT := Option G.NT
      initial := some G.initial
      rules := insert d₁ (insert d₂ ((G.rules.erase d₀).image (Domino.map lift)))
      hasNonterminal := fun e he => by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at he
        rcases he with rfl | rfl | ⟨d, ⟨_, hd⟩, rfl⟩
        · obtain ⟨A, _, hA⟩ := List.exists_cons_of_ne_nil
            (List.length_pos_iff.mp (by rw [List.length_take]; omega : 0 < (u.take 2).length))
          exact ⟨some A, by simp [d₁, hA]⟩
        · exact ⟨none, List.mem_cons_self⟩
        · obtain ⟨n, hn⟩ := G.hasNonterminal d hd
          exact ⟨some n, List.mem_map_of_mem hn⟩ }
  have hpre' : IsPreKuroda G' := fun e he => by
    simp only [G', Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at he
    rcases he with rfl | rfl | ⟨d, ⟨_, hd⟩, rfl⟩
    · exact .inr ⟨(u.take 2).map some, (v.take 1).map some ++ [none], rfl,
        by rw [List.length_map, List.length_take]; omega,
        by rw [List.length_map, List.length_take, List.length_append, List.length_map,
          List.length_take, List.length_singleton]; omega,
        by rw [List.length_append, List.length_map, List.length_take, List.length_singleton]; omega⟩
    · exact .inr ⟨none :: (u.drop 2).map some, (v.drop 1).map some, rfl,
        Nat.succ_pos _,
        by rw [List.length_cons, List.length_map, List.length_drop, List.length_map,
          List.length_drop]; omega,
        by rw [List.length_map, List.length_drop]; omega⟩
    · rcases hpre d hd with ⟨A, a, rfl⟩ | ⟨a, b, rfl, ha1, hab, hb2⟩
      · exact .inl ⟨some A, a, rfl⟩
      · exact .inr ⟨a.map some, b.map some,
          by simp [Domino.map, lift, List.map_map, Function.comp_def],
          by simpa using ha1, by simpa using hab, by simpa using hb2⟩
  have hdef : kurodaDefect G' < kurodaDefect G := by
    have hsum_ins (x : Domino (Symbol T (Option G.NT)))
        (s : Finset (Domino (Symbol T (Option G.NT)))) :
        ∑ e ∈ insert x s, (e.bottom.length - 2) ≤
          (x.bottom.length - 2) + ∑ e ∈ s, (e.bottom.length - 2) := by
      by_cases hx : x ∈ s
      · exact (Finset.insert_eq_of_mem hx).symm ▸ Nat.le_add_left _ _
      · exact (Finset.sum_insert hx).le
    have himg : ∑ e ∈ (G.rules.erase d₀).image (Domino.map lift), (e.bottom.length - 2) =
        ∑ d ∈ G.rules.erase d₀, (d.bottom.length - 2) := by
      refine (Finset.sum_image fun ⟨t₁, b₁⟩ _ ⟨t₂, b₂⟩ _ h => ?_).trans (by simp [Domino.map])
      simp only [Domino.map, Domino.mk.injEq] at h
      have hinj :=
        List.map_injective_iff.mpr (mapNT_injective (T := T) (Option.some_injective G.NT))
      exact congrArg₂ Domino.mk (hinj h.1) (hinj h.2)
    have ha := hsum_ins d₁ (insert d₂ ((G.rules.erase d₀).image (Domino.map lift)))
    have hb := hsum_ins d₂ ((G.rules.erase d₀).image (Domino.map lift))
    have hsum := Finset.add_sum_erase G.rules (fun d => d.bottom.length - 2) hd₀
    have hd1 : d₁.bottom.length - 2 = 0 := by simp [d₁]
    have hd2 : d₂.bottom.length - 2 = v.length - 3 := by
      simp only [d₂, List.length_map, List.length_drop]
      omega
    have hd0 : d₀.bottom.length - 2 = v.length - 2 := by simp [hd₀_eq]
    simp only [kurodaDefect, G'] at ha hb hsum ⊢
    omega
  refine ⟨G', hpre', hdef, ?_⟩
  ext w
  let Rrest : Domino (Symbol T (Option G.NT)) → Prop := fun e =>
    ∃ d ∈ G.rules.erase d₀, d.map lift = e
  have hrulesG' : (fun e => e ∈ G'.rules) = (fun e => Rrest e ∨ e = d₁ ∨ e = d₂) := by
    funext e
    simp only [G', Rrest, Finset.mem_insert, Finset.mem_image, eq_iff_iff]
    rw [← or_assoc, or_comm]
  have hz_notMem (l : List (Symbol T G.NT)) : Symbol.nonterminal none ∉ l.map lift := fun h =>
    nonterminal_notMem_range_mapNT (f := some) (by simp)
      (match List.mem_map.mp h with | ⟨s, _, hs⟩ => ⟨s, hs⟩)
  have hnone (l : List G.NT) : Symbol.nonterminal (T := T) none ∉
      (l.map some).map Symbol.nonterminal := by simp
  have hd0_map : d₀.map lift =
      ⟨((u.take 2).map some).map Symbol.nonterminal ++ ((u.drop 2).map some).map Symbol.nonterminal,
        ((v.take 1).map some).map Symbol.nonterminal ++
          ((v.drop 1).map some).map Symbol.nonterminal⟩ := by
    rw [hd₀_eq]
    simp only [Domino.map, lift, ← List.map_append, List.take_append_drop,
      List.map_map, Function.comp_def, mapNT_nonterminal]
  have hbar := reflTransGen_rewrites_barrier_iff (R := Rrest) (z := Symbol.nonterminal none)
    (u₁ := ((u.take 2).map some).map Symbol.nonterminal)
    (v₁ := ((v.take 1).map some).map Symbol.nonterminal)
    (u₂ := ((u.drop 2).map some).map Symbol.nonterminal)
    (v₂ := ((v.drop 1).map some).map Symbol.nonterminal)
    (w₁ := [Symbol.nonterminal (some G.initial)]) (w₂ := w.map Symbol.terminal)
    (fun e ⟨d, _, heq⟩ => heq ▸ ⟨hz_notMem d.top, hz_notMem d.bottom⟩)
    (hnone _) (hnone _) (hnone _) (hnone _) (by simp) (by simp)
  change ReflTransGen (Rewrites (· ∈ G'.rules)) _ _ ↔ ReflTransGen (Rewrites (· ∈ G.rules)) _ _
  rw [hrulesG', show d₁ = ⟨((u.take 2).map some).map Symbol.nonterminal,
      ((v.take 1).map some).map Symbol.nonterminal ++ [Symbol.nonterminal none]⟩ by simp [d₁],
    show d₂ = ⟨Symbol.nonterminal none :: ((u.drop 2).map some).map Symbol.nonterminal,
      ((v.drop 1).map some).map Symbol.nonterminal⟩ by simp [d₂],
    hbar, ← hd0_map, ← mem_image_erase_or_eq (f := Domino.map lift) hd₀,
    ← map_mapNT_terminal some w]
  exact reflTransGen_rewrites_map_iff (mapNT_injective (Option.some_injective _))
    (u := [Symbol.nonterminal G.initial])

/-- **Kuroda normal form** [Kuroda1964; MateescuSalomaa1997]: every length-nondecreasing grammar
(in particular, every `ε`-free noncontracting or context-sensitive grammar) has an equivalent
grammar in Kuroda normal form (`A → a`, `A → B C`, `A B → C D`). -/
theorem exists_kurodaNormalForm (G : PhraseStructureGrammar T)
    (hlen : ∀ d ∈ G.rules, d.top.length ≤ d.bottom.length) :
    ∃ G' : PhraseStructureGrammar T, G'.IsKurodaNormalForm ∧ G'.language = G.language := by
  obtain ⟨G₁, hpre₁, hlang₁⟩ := exists_preKuroda_of_length_le G hlen
  suffices ∀ n (H : PhraseStructureGrammar T), IsPreKuroda H → kurodaDefect H = n →
      ∃ G' : PhraseStructureGrammar T, G'.IsKurodaNormalForm ∧ G'.language = H.language by
    obtain ⟨G', hK, hL⟩ := this (kurodaDefect G₁) G₁ hpre₁ rfl
    exact ⟨G', hK, hL.trans hlang₁⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hpre hn
  cases n with
  | zero => exact ⟨H, kurodaNormalForm_of_defect_zero hpre hn, rfl⟩
  | succ m =>
    obtain ⟨H', hpre', hlt, hlang'⟩ := split_one_long_rule hpre (by omega)
    obtain ⟨G', hK, hL⟩ := ih (kurodaDefect H') (by omega) H' hpre' rfl
    exact ⟨G', hK, hL.trans hlang'⟩

/-! ### Step 3: Converting Kuroda normal form to context-sensitive rules -/

private def IsPartialCS (G : PhraseStructureGrammar T) : Prop :=
  (∀ d ∈ G.rules, ∀ a, Symbol.terminal a ∉ d.top) ∧
  ∀ d ∈ G.rules, IsContextSensitiveRule d ∨
    ∃ A B C D : G.NT,
      d = ⟨[Symbol.nonterminal A, Symbol.nonterminal B],
        [Symbol.nonterminal C, Symbol.nonterminal D]⟩

open scoped Classical in
private noncomputable def nonCSCount (G : PhraseStructureGrammar T) : ℕ :=
  (G.rules.filter fun d => ¬IsContextSensitiveRule d).card

private theorem expand_one_pairSwap {G : PhraseStructureGrammar T} (hpcs : IsPartialCS G)
    (hpos : 0 < nonCSCount G) :
    ∃ G' : PhraseStructureGrammar T,
      IsPartialCS G' ∧ nonCSCount G' < nonCSCount G ∧ G'.language = G.language := by
  classical
  obtain ⟨d₀, hd₀_filt⟩ := Finset.card_pos.mp hpos
  obtain ⟨hd₀, hnotcs⟩ := Finset.mem_filter.mp hd₀_filt
  obtain ⟨A, B, C, D, hd₀_eq⟩ := (hpcs.2 d₀ hd₀).resolve_left hnotcs
  let lift : Symbol T G.NT → Symbol T (G.NT ⊕ Bool) := mapNT Sum.inl
  let sA : Symbol T (G.NT ⊕ Bool) := .nonterminal (.inl A)
  let sB : Symbol T (G.NT ⊕ Bool) := .nonterminal (.inl B)
  let sC : Symbol T (G.NT ⊕ Bool) := .nonterminal (.inl C)
  let sD : Symbol T (G.NT ⊕ Bool) := .nonterminal (.inl D)
  let sZ₁ : Symbol T (G.NT ⊕ Bool) := .nonterminal (.inr false)
  let sZ₂ : Symbol T (G.NT ⊕ Bool) := .nonterminal (.inr true)
  let e₁ : Domino (Symbol T (G.NT ⊕ Bool)) := ⟨[sA, sB], [sZ₁, sB]⟩
  let e₂ : Domino (Symbol T (G.NT ⊕ Bool)) := ⟨[sZ₁, sB], [sZ₁, sZ₂]⟩
  let e₃ : Domino (Symbol T (G.NT ⊕ Bool)) := ⟨[sZ₁, sZ₂], [sC, sZ₂]⟩
  let e₄ : Domino (Symbol T (G.NT ⊕ Bool)) := ⟨[sC, sZ₂], [sC, sD]⟩
  have hcs₁ : IsContextSensitiveRule e₁ := ⟨[], .inl A, [sB], [sZ₁], by simp, rfl, rfl⟩
  have hcs₂ : IsContextSensitiveRule e₂ := ⟨[sZ₁], .inl B, [], [sZ₂], by simp, rfl, rfl⟩
  have hcs₃ : IsContextSensitiveRule e₃ := ⟨[], .inr false, [sZ₂], [sC], by simp, rfl, rfl⟩
  have hcs₄ : IsContextSensitiveRule e₄ := ⟨[sC], .inr true, [], [sD], by simp, rfl, rfl⟩
  let G' : PhraseStructureGrammar T :=
    { NT := G.NT ⊕ Bool
      initial := .inl G.initial
      rules := insert e₁ (insert e₂ (insert e₃ (insert e₄
        ((G.rules.erase d₀).image (Domino.map lift)))))
      hasNonterminal := fun e he => by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at he
        rcases he with rfl | rfl | rfl | rfl | ⟨d, ⟨_, hd⟩, rfl⟩
        · exact ⟨.inl A, List.mem_cons_self⟩
        · exact ⟨.inr false, List.mem_cons_self⟩
        · exact ⟨.inr false, List.mem_cons_self⟩
        · exact ⟨.inl C, List.mem_cons_self⟩
        · exact match G.hasNonterminal d hd with | ⟨n, hn⟩ => ⟨.inl n, List.mem_map_of_mem hn⟩ }
  have hpcs' : IsPartialCS G' := by
    refine ⟨fun e he a ha => ?_, fun e he => ?_⟩
    · simp only [G', Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at he
      rcases he with rfl | rfl | rfl | rfl | ⟨d, ⟨_, hd⟩, rfl⟩
      · simp [e₁, sA, sB] at ha
      · simp [e₂, sZ₁, sB] at ha
      · simp [e₃, sZ₁, sZ₂] at ha
      · simp [e₄, sC, sZ₂] at ha
      · obtain ⟨x, hx, hx'⟩ := List.mem_map.mp ha
        cases x with
        | nonterminal _ => simp [lift] at hx'
        | terminal b => exact hpcs.1 d hd b hx
    · simp only [G', Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at he
      rcases he with rfl | rfl | rfl | rfl | ⟨d, ⟨_, hd⟩, rfl⟩
      · exact .inl hcs₁
      · exact .inl hcs₂
      · exact .inl hcs₃
      · exact .inl hcs₄
      · exact (hpcs.2 d hd).elim (fun hcs => .inl (hcs.mapNT Sum.inl))
          (fun ⟨X, Y, U, V, h⟩ => .inr ⟨.inl X, .inl Y, .inl U, .inl V, h ▸ rfl⟩)
  have hcount : nonCSCount G' < nonCSCount G := by
    have hsub : G'.rules.filter (¬IsContextSensitiveRule ·) ⊆
        ((G.rules.filter (¬IsContextSensitiveRule ·)).erase d₀).image (Domino.map lift) := by
      intro e he
      obtain ⟨heG', hnot⟩ := Finset.mem_filter.mp he
      simp only [G', Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at heG'
      rcases heG' with rfl | rfl | rfl | rfl | ⟨d, ⟨hne, hd⟩, rfl⟩
      · exact absurd hcs₁ hnot
      · exact absurd hcs₂ hnot
      · exact absurd hcs₃ hnot
      · exact absurd hcs₄ hnot
      · exact Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr
          ⟨hne, Finset.mem_filter.mpr ⟨hd, fun hcs => hnot (hcs.mapNT Sum.inl)⟩⟩, rfl⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt
      (Finset.card_erase_lt_of_mem hd₀_filt)
  refine ⟨G', hpcs', hcount, ?_⟩
  ext w
  let Rrest : Domino (Symbol T (G.NT ⊕ Bool)) → Prop := fun e =>
    ∃ d ∈ G.rules.erase d₀, d.map lift = e
  have hrulesG' : (fun e => e ∈ G'.rules) =
      (fun e => Rrest e ∨ e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = e₄) := by
    funext e
    simp only [G', Rrest, Finset.mem_insert, Finset.mem_image, eq_iff_iff]
    rw [← or_assoc, ← or_assoc, ← or_assoc, or_comm, or_assoc, or_assoc]
  have hnoZ (b : Bool) (l : List (Symbol T G.NT)) : Symbol.nonterminal (.inr b) ∉ l.map lift :=
    fun h => nonterminal_notMem_range_mapNT (f := Sum.inl) (by simp)
      (match List.mem_map.mp h with | ⟨x, _, hx⟩ => ⟨x, hx⟩)
  have hRcond : ∀ e, Rrest e → e.top ≠ [] ∧ e.bottom ≠ [] ∧
      sZ₁ ∉ e.top ∧ sZ₂ ∉ e.top ∧ sZ₁ ∉ e.bottom ∧ sZ₂ ∉ e.bottom := by
    rintro e ⟨d, hd, rfl⟩
    have hdG := Finset.mem_of_mem_erase hd
    have ht : d.top ≠ [] := List.ne_nil_of_mem (G.hasNonterminal d hdG).choose_spec
    have hb : d.bottom ≠ [] := (hpcs.2 d hdG).elim (fun hcs =>
      List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr ht) hcs.length_le))
      (fun ⟨_, _, _, _, h⟩ => by simp [h])
    exact ⟨by simp [ht], by simp [hb], hnoZ _ _, hnoZ _ _, hnoZ _ _, hnoZ _ _⟩
  have hswap := reflTransGen_rewrites_pairSwap_iff (R := Rrest)
    (A := sA) (B := sB) (C := sC) (D := sD) (Z₁ := sZ₁) (Z₂ := sZ₂)
    (w₁ := [Symbol.nonterminal (.inl G.initial)]) (w₂ := w.map Symbol.terminal)
    (by simp [sZ₁, sZ₂])
    ⟨by simp [sZ₁, sA], by simp [sZ₁, sB], by simp [sZ₁, sC], by simp [sZ₁, sD],
      by simp [sZ₂, sA], by simp [sZ₂, sB], by simp [sZ₂, sC], by simp [sZ₂, sD]⟩
    hRcond ⟨by simp [sZ₁], by simp [sZ₂]⟩ ⟨by simp [sZ₁], by simp [sZ₂]⟩
  change ReflTransGen (Rewrites (· ∈ G'.rules)) _ _ ↔ ReflTransGen (Rewrites (· ∈ G.rules)) _ _
  rw [hrulesG', hswap, show (⟨[sA, sB], [sC, sD]⟩ : Domino _) = d₀.map lift from hd₀_eq ▸ rfl,
    ← mem_image_erase_or_eq (f := Domino.map lift) hd₀, ← map_mapNT_terminal Sum.inl w]
  exact reflTransGen_rewrites_map_iff (mapNT_injective Sum.inl_injective)
    (u := [Symbol.nonterminal G.initial])

/-- Every grammar in Kuroda normal form has an equivalent context-sensitive grammar with no erasing
rules and no terminals on any left-hand side. -/
theorem exists_pureContextSensitive_of_kuroda (G : PhraseStructureGrammar T)
    (hK : G.IsKurodaNormalForm) :
    ∃ G' : PhraseStructureGrammar T,
      (∀ d ∈ G'.rules, IsContextSensitiveRule d) ∧
      (∀ d ∈ G'.rules, ∀ a, Symbol.terminal a ∉ d.top) ∧
      G'.language = G.language := by
  have hpcs : IsPartialCS G := by
    refine ⟨fun d hd a ha => ?_, fun d hd => ?_⟩
    · rcases hK d hd with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at ha
    · rcases hK d hd with ⟨A, a, rfl⟩ | ⟨A, B, C, rfl⟩ | ⟨A, B, C, D, rfl⟩
      · exact .inl ⟨[], A, [], [Symbol.terminal a], by simp, rfl, rfl⟩
      · exact .inl ⟨[], A, [], [Symbol.nonterminal B, Symbol.nonterminal C], by simp, rfl, rfl⟩
      · exact .inr ⟨A, B, C, D, rfl⟩
  suffices ∀ n (H : PhraseStructureGrammar T), IsPartialCS H → nonCSCount H = n →
      ∃ G' : PhraseStructureGrammar T,
        (∀ d ∈ G'.rules, IsContextSensitiveRule d) ∧
        (∀ d ∈ G'.rules, ∀ a, Symbol.terminal a ∉ d.top) ∧
        G'.language = H.language from
    this (nonCSCount G) G hpcs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hpcs hn
  cases n with
  | zero =>
    classical
    refine ⟨H, fun d hd => ?_, hpcs.1, rfl⟩
    by_contra hnot
    have hmem : d ∈ H.rules.filter (¬IsContextSensitiveRule ·) := Finset.mem_filter.mpr ⟨hd, hnot⟩
    have hpos := Finset.card_pos.mpr ⟨d, hmem⟩
    simp only [nonCSCount] at hn
    omega
  | succ m =>
    obtain ⟨H', hpcs', hlt, hlang'⟩ := expand_one_pairSwap hpcs (by omega)
    obtain ⟨G', hcs, hnoT, hL⟩ := ih (nonCSCount H') (by omega) H' hpcs' rfl
    exact ⟨G', hcs, hnoT, hL.trans hlang'⟩

end Cslib.Language.PhraseStructureGrammar

/-! ### Classical non-context-free witness `{aⁿ bⁿ cⁿ | n ≥ 1}` -/

namespace Cslib.Language

open Cslib.PostCorrespondence Relation

private noncomputable abbrev anb2nGrammar {T : Type*} (a b : T) : PhraseStructureGrammar T where
  NT := Unit
  initial := ()
  rules := open scoped Classical in {
    ⟨[.nonterminal ()], [.terminal a, .nonterminal (), .terminal b, .terminal b]⟩,
    ⟨[.nonterminal ()], [.terminal a, .terminal b, .terminal b]⟩}
  hasNonterminal := by
    classical
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨(), List.mem_cons_self⟩
    · obtain rfl := Finset.mem_singleton.mp hd
      exact ⟨(), List.mem_cons_self⟩

private theorem anb2n_isContextSensitive {T : Type*} (a b : T) :
    IsContextSensitive
      ({w : List T | ∃ n ≥ 1, w = List.replicate n a ++ List.replicate n b ++ List.replicate n b} :
        _root_.Language T) := by
  classical
  let G := anb2nGrammar a b
  refine isNoncontracting_iff_isContextSensitive.mp ⟨G, ⟨fun d hd => by
    simp only [G, anb2nGrammar, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact .inl (by simp),
    fun ⟨d, hd, _, hbot⟩ => by
      simp only [G, anb2nGrammar, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp at hbot⟩, ?_⟩
  have hstep_eq (k : ℕ) (mid : List (Symbol T Unit)) :
      List.replicate k (.terminal a) ++ (.terminal a :: mid ++ [.terminal b, .terminal b]) ++
        List.replicate (2 * k) (.terminal b) =
      List.replicate (k + 1) (.terminal a) ++ mid ++
        List.replicate (2 * (k + 1)) (.terminal b) := by
    rw [List.replicate_succ', show 2 * (k + 1) = 2 + 2 * k by omega, List.replicate_add]
    simp [List.append_assoc]
  ext w
  constructor
  · intro hw
    have hinv : ∀ u, G.Derives [.nonterminal ()] u →
        (∃ k, u = List.replicate k (.terminal a) ++ [.nonterminal ()] ++
            List.replicate (2 * k) (.terminal b)) ∨
        (∃ n ≥ 1, u = List.replicate n (.terminal a) ++ List.replicate (2 * n) (.terminal b)) := by
      intro u hu
      induction hu with
      | refl => exact .inl ⟨0, rfl⟩
      | tail _ hstep ih =>
        obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
        simp only [G, anb2nGrammar, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases ih with ⟨k, hk⟩ | ⟨n, _, hn⟩
        · have hne (m : ℕ) (x : T) : ∀ z ∈ List.replicate m (Symbol.terminal (N := Unit) x),
              z ≠ Symbol.nonterminal () := fun _ hz h => by
            cases (List.mem_replicate.mp hz).2.symm.trans h
          have htop : d.top = [.nonterminal ()] := hd.elim (· ▸ rfl) (· ▸ rfl)
          obtain ⟨rfl, -, rfl⟩ := eq_of_append_cons_of_forall_not
            (P := (· = Symbol.nonterminal ())) rfl (hne k a) (hne (2 * k) b)
            (by simpa [htop, List.append_assoc] using heq.symm.trans hk)
          rcases hd with rfl | rfl
          · exact .inl ⟨k + 1, by simpa using hstep_eq k [.nonterminal ()]⟩
          · exact .inr ⟨k + 1, by omega, by simpa using hstep_eq k []⟩
        · have hmem : Symbol.nonterminal () ∈
              List.replicate n (.terminal a) ++ List.replicate (2 * n) (.terminal b) := by
            rw [← hn, heq]
            rcases hd with rfl | rfl <;> simp
          simp at hmem
    rcases hinv _ hw with ⟨k, hk⟩ | ⟨n, hn, hu⟩
    · exact absurd (hk ▸ by simp : Symbol.nonterminal () ∈ w.map (Symbol.terminal (N := Unit)))
        (by simp)
    · rw [two_mul, List.replicate_add] at hu
      exact ⟨n, hn, (List.map_injective_iff.mpr fun _ _ h => Symbol.terminal.inj h)
        (by simpa [List.map_append, List.map_replicate, List.append_assoc] using hu)⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hgen (m : ℕ) : G.Derives [.nonterminal ()]
        (List.replicate m (.terminal a) ++ [.nonterminal ()] ++
          List.replicate (2 * m) (.terminal b)) := by
      induction m with
      | zero => exact .refl
      | succ m ih => exact ih.trans (.single ⟨List.replicate m (.terminal a), _,
          List.replicate (2 * m) (.terminal b), Finset.mem_insert_self _ _, rfl,
          (hstep_eq m [.nonterminal ()]).symm⟩)
    change G.Derives [.nonterminal ()] _
    have hmap : (List.replicate (1 + k) a ++ List.replicate (1 + k) b ++
        List.replicate (1 + k) b).map (Symbol.terminal (N := Unit)) =
        List.replicate (k + 1) (.terminal a) ++ [] ++
          List.replicate (2 * (k + 1)) (.terminal b) := by
      rw [Nat.add_comm 1 k, List.map_append, List.map_append, List.map_replicate,
        List.map_replicate, List.append_assoc, ← List.replicate_add, ← two_mul, List.append_nil]
    rw [hmap, ← hstep_eq k []]
    exact (hgen k).tail ⟨List.replicate k (.terminal a), _, List.replicate (2 * k) (.terminal b),
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl, by simp⟩

private noncomputable abbrev anbncnGrammar {T : Type*} (a b c : T) : PhraseStructureGrammar T where
  NT := Bool -- false = S, true = B
  initial := false
  rules := open scoped Classical in {
    ⟨[.nonterminal false], [.terminal a, .nonterminal false, .nonterminal true, .terminal c]⟩,
    ⟨[.nonterminal false], [.terminal a, .terminal b, .terminal c]⟩,
    ⟨[.terminal c, .nonterminal true], [.nonterminal true, .terminal c]⟩,
    ⟨[.terminal b, .nonterminal true], [.terminal b, .terminal b]⟩}
  hasNonterminal := by
    classical
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨false, List.mem_cons_self⟩
    · exact ⟨false, List.mem_cons_self⟩
    · exact ⟨true, by simp⟩
    · exact ⟨true, by simp⟩

/-- When `y ∉ pref` and `[x, y]` occurs in `pref ++ rest`, the occurrence starts at index
`≥ pref.length - 1`, and strictly inside `rest` if `pref.getLast? ≠ some x`. -/
private theorem pair_in_suffix_of_notMem {α : Type*} {pref rest p s : List α} {x y : α}
    (hy : y ∉ pref) (heq : p ++ [x, y] ++ s = pref ++ rest) :
    pref.length ≤ p.length + 1 ∧
      (pref.getLast? ≠ some x → ∃ p', p = pref ++ p' ∧ rest = p' ++ [x, y] ++ s) := by
  have hge1 : pref.length ≤ p.length + 1 := by
    by_contra hlt
    have hget := congrArg (fun l => l[p.length + 1]?) heq
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      show p.length + 1 - p.length = 1 by omega, List.cons_append, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at hget
    exact hy (hget ▸ List.getElem_mem (by omega))
  refine ⟨hge1, fun hlast => ?_⟩
  have hge : pref.length ≤ p.length := by
    by_contra hlt
    have hget := congrArg (fun l => l[p.length]?) heq
    rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.cons_append, List.getElem?_cons_zero, List.getElem?_append_left (by omega)] at hget
    exact hlast ((by rw [List.getLast?_eq_getElem?, show pref.length - 1 = p.length by omega] :
      pref.getLast? = pref[p.length]?).trans hget.symm)
  refine ⟨p.drop pref.length, ?_, ?_⟩
  · have h1 := congrArg (List.take pref.length) heq
    rw [List.append_assoc, List.take_append_of_le_length hge, List.take_left] at h1
    exact (List.take_append_drop pref.length p).symm.trans (by rw [h1])
  · have h1 := congrArg (List.drop pref.length) heq
    rw [List.append_assoc, List.drop_append_of_le_length hge, List.drop_left,
      ← List.append_assoc] at h1
    exact h1.symm

/-- If `x ∉ rest` and `y ∉ pref`, then an occurrence of `[x, y]` in `pref ++ rest` must straddle
the exact boundary between `pref` and `rest`. -/
private theorem pair_boundary_of_notMem {α : Type*} {pref rest p s : List α} {x y : α}
    (hx : x ∉ rest) (hy : y ∉ pref) (heq : p ++ [x, y] ++ s = pref ++ rest) :
    p ++ [x] = pref ∧ y :: s = rest := by
  have hge1 := (pair_in_suffix_of_notMem hy heq).1
  have hpeq : p.length + 1 = pref.length := by
    by_contra hne
    have h1 := congrArg (List.drop pref.length) heq
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_left] at h1
    exact hx (by rw [← h1]; simp)
  have hrew : p ++ [x, y] ++ s = (p ++ [x]) ++ (y :: s) := by simp [List.append_assoc]
  rw [hrew] at heq
  have hlen : (p ++ [x]).length = pref.length := by simp [hpeq]
  exact ⟨by have h1 := congrArg (List.take pref.length) heq
            rw [List.take_left' hlen, List.take_left] at h1
            exact h1,
         by have h1 := congrArg (List.drop pref.length) heq
            rw [List.drop_left' hlen, List.drop_left] at h1
            exact h1⟩

private inductive AnbncnInv {T : Type*} [DecidableEq (Symbol T Bool)] (a b c : T) :
    List (Symbol T Bool) → Prop
  | phase1 (k : ℕ) (rest : List (Symbol T Bool))
      (hmem : ∀ s ∈ rest, s = .nonterminal true ∨ s = .terminal c)
      (hB : rest.count (.nonterminal true) = k) (hC : rest.count (.terminal c) = k) :
      AnbncnInv a b c ((List.replicate k (.terminal a) ++ [.nonterminal false]) ++ rest)
  | phase2 (n i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) (rest : List (Symbol T Bool))
      (hmem : ∀ s ∈ rest, s = .nonterminal true ∨ s = .terminal c)
      (hB : rest.count (.nonterminal true) = n - i) (hC : rest.count (.terminal c) = n) :
      AnbncnInv a b c ((List.replicate n (.terminal a) ++ List.replicate i (.terminal b)) ++ rest)

private theorem anbncnGrammar_sound {T : Type*} {a b c : T} (hbc : b ≠ c) {w : List T}
    (hw : w ∈ (anbncnGrammar a b c).language) :
    ∃ n ≥ 1, w = List.replicate n a ++ List.replicate n b ++ List.replicate n c := by
  classical
  let G := anbncnGrammar a b c
  have hswap {pref rest p s : List (Symbol T Bool)} {nB nC : ℕ}
      (hnoB : Symbol.nonterminal true ∉ pref) (hlast : pref.getLast? ≠ some (.terminal c))
      (heq : p ++ [.terminal c, .nonterminal true] ++ s = pref ++ rest)
      (hmem : ∀ x ∈ rest, x = .nonterminal true ∨ x = .terminal c)
      (hB : rest.count (.nonterminal true) = nB) (hC : rest.count (.terminal c) = nC) :
      ∃ rest', p ++ [.nonterminal true, .terminal c] ++ s = pref ++ rest' ∧
        (∀ x ∈ rest', x = .nonterminal true ∨ x = .terminal c) ∧
        rest'.count (.nonterminal true) = nB ∧ rest'.count (.terminal c) = nC := by
    obtain ⟨p', rfl, rfl⟩ := (pair_in_suffix_of_notMem hnoB heq).2 hlast
    refine ⟨p' ++ [.nonterminal true, .terminal c] ++ s, by simp [List.append_assoc],
      fun x hx => ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (hx | (rfl | rfl)) | hx
      · exact hmem x (by simp [hx])
      · exact .inl rfl
      · exact .inr rfl
      · exact hmem x (by simp [hx])
    · simp only [List.count_append, List.count_cons, List.count_nil] at hB ⊢
      omega
    · simp only [List.count_append, List.count_cons, List.count_nil] at hC ⊢
      omega
  have hP : ∀ u, G.Derives [.nonterminal false] u → AnbncnInv a b c u := by
    intro u hu
    induction hu with
    | refl => exact .phase1 0 [] (fun _ h => absurd h List.not_mem_nil) rfl rfl
    | tail _ hstep ih =>
      obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
      simp only [G, anbncnGrammar, Finset.mem_insert, Finset.mem_singleton] at hd
      cases ih with
      | phase1 k rest hmem hcntB hcntC =>
        have hS_split : d.top = [.nonterminal false] →
            p = List.replicate k (.terminal a) ∧ s = rest := by
          intro ht
          obtain ⟨hp, _, hs⟩ := eq_of_append_cons_of_forall_not
            (P := (· = Symbol.nonterminal false)) (u := List.replicate k (.terminal a))
            (x := Symbol.nonterminal false) (y := Symbol.nonterminal false) rfl
            (fun _ hz h => by cases (List.mem_replicate.mp hz).2.symm.trans h)
            (fun z hz h => (hmem z hz).elim (fun h' => by cases h.symm.trans h')
              fun h' => by cases h.symm.trans h')
            (by simpa [ht, List.append_assoc] using heq.symm)
          exact ⟨hp, hs⟩
        have hnoB_pref : Symbol.nonterminal true ∉
            List.replicate k (.terminal a) ++ [.nonterminal false] := by simp
        rcases hd with rfl | rfl | rfl | rfl
        · obtain ⟨rfl, rfl⟩ := hS_split rfl
          exact (by
            rw [List.replicate_succ' (a := Symbol.terminal a)]
            simp only [List.append_assoc, List.cons_append, List.nil_append] :
            List.replicate k (.terminal a) ++
              [.terminal a, .nonterminal false, .nonterminal true, .terminal c] ++ s =
            (List.replicate (k + 1) (.terminal a) ++ [.nonterminal false]) ++
              (.nonterminal true :: .terminal c :: s)) ▸
            .phase1 (k + 1) (.nonterminal true :: .terminal c :: s)
              (fun x hx => (List.mem_cons.mp hx).elim .inl fun hx =>
                (List.mem_cons.mp hx).elim .inr (hmem x))
              (by simp [hcntB]) (by simp [hcntC])
        · obtain ⟨rfl, rfl⟩ := hS_split rfl
          exact (by
            rw [List.replicate_succ' (a := Symbol.terminal a), List.replicate_one]
            simp only [List.append_assoc, List.cons_append, List.nil_append] :
            List.replicate k (.terminal a) ++ [.terminal a, .terminal b, .terminal c] ++ s =
            (List.replicate (k + 1) (.terminal a) ++ List.replicate 1 (.terminal b)) ++
              (.terminal c :: s)) ▸
            .phase2 (k + 1) 1 (le_refl 1) (by omega) (.terminal c :: s)
              (fun x hx => (List.mem_cons.mp hx).elim .inr (hmem x))
              (by simp [hcntB]) (by simp [hcntC])
        · obtain ⟨rest', heq', hmem', hB', hC'⟩ :=
            hswap hnoB_pref (by simp) heq.symm hmem hcntB hcntC
          exact heq' ▸ .phase1 k rest' hmem' hB' hC'
        · obtain ⟨_, -, hrest_eq⟩ := (pair_in_suffix_of_notMem hnoB_pref heq.symm).2 (by simp)
          exact (hmem (.terminal b) (hrest_eq ▸ by simp)).elim (fun h => by cases h)
            fun h => absurd (Symbol.terminal.inj h) hbc
      | phase2 n i hi1 hin rest hmem hcntB hcntC =>
        have hnoS : Symbol.nonterminal false ∉
            (List.replicate n (.terminal a) ++ List.replicate i (.terminal b)) ++ rest := by
          simp only [List.mem_append, List.mem_replicate]
          rintro ((⟨_, h⟩ | ⟨_, h⟩) | h)
          · cases h
          · cases h
          · exact (hmem _ h).elim (fun h' => by cases h') fun h' => by cases h'
        have hnoB_pref : Symbol.nonterminal true ∉
            List.replicate n (.terminal a) ++ List.replicate i (.terminal b) := by simp
        rcases hd with rfl | rfl | rfl | rfl
        · exact absurd (heq ▸ by simp) hnoS
        · exact absurd (heq ▸ by simp) hnoS
        · have hlast_b : (List.replicate n (Symbol.terminal (N := Bool) a) ++
              List.replicate i (Symbol.terminal (N := Bool) b)).getLast? ≠ some (.terminal c) := by
            obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
            rw [List.replicate_succ', ← List.append_assoc,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
            exact fun h => hbc (Symbol.terminal.inj (Option.some.inj h))
          obtain ⟨rest', heq', hmem', hB', hC'⟩ :=
            hswap hnoB_pref hlast_b heq.symm hmem hcntB hcntC
          exact heq' ▸ .phase2 n i hi1 hin rest' hmem' hB' hC'
        · obtain ⟨hp_eq, hrest_eq⟩ := pair_boundary_of_notMem (fun h => (hmem _ h).elim
            (fun h' => by cases h') fun h' => hbc (Symbol.terminal.inj h')) hnoB_pref heq.symm
          rw [← hrest_eq, List.count_cons_self] at hcntB
          rw [← hrest_eq, List.count_cons_of_ne (by simp)] at hcntC
          exact (by
            rw [show p ++ [.terminal b, .terminal b] ++ s =
                (p ++ [.terminal b]) ++ [.terminal b] ++ s
              by simp [List.append_assoc], hp_eq, List.replicate_succ']
            simp only [List.append_assoc, List.cons_append, List.nil_append] :
            p ++ [.terminal b, .terminal b] ++ s =
            (List.replicate n (.terminal a) ++ List.replicate (i + 1) (.terminal b)) ++ s) ▸
            .phase2 n (i + 1) (by omega) (by omega) s
              (fun x hx => hmem x (hrest_eq ▸ List.mem_cons_of_mem _ hx)) (by omega) hcntC
  change G.Derives [.nonterminal false] (w.map Symbol.terminal) at hw
  generalize hu_eq : w.map (Symbol.terminal (N := Bool)) = u at hw
  cases hP u hw with
  | phase1 _ _ =>
    exact absurd (hu_eq ▸ by simp : Symbol.nonterminal false ∈ w.map Symbol.terminal) (by simp)
  | phase2 n i hi1 hin rest hmem hcntB hcntC =>
    have hnoB : ∀ x ∈ rest, x = .terminal c := fun x hx => (hmem x hx).elim (fun hxB =>
      absurd (hu_eq ▸ by simp [hxB ▸ hx] : Symbol.nonterminal true ∈ w.map Symbol.terminal)
        (by simp)) id
    have hB0 : rest.count (.nonterminal true) = 0 :=
      List.count_eq_zero.mpr fun hB => by cases hnoB _ hB
    have hi_eq : i = n := by omega
    subst i
    have hrest_c : rest = List.replicate n (.terminal c) := List.eq_replicate_iff.mpr
      ⟨by rw [← hcntC, List.count_eq_length.mpr fun x hx => (hnoB x hx).symm], hnoB⟩
    rw [hrest_c] at hu_eq
    exact ⟨n, hi1, List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h)
      (by simpa [List.map_append, List.map_replicate] using hu_eq)⟩

private theorem anbncnGrammar_complete {T : Type*} {a b c : T} {n : ℕ} (hn : 1 ≤ n) :
    List.replicate n a ++ List.replicate n b ++ List.replicate n c ∈
      (anbncnGrammar a b c).language := by
  classical
  let G := anbncnGrammar a b c
  have hr₁ : ⟨[.nonterminal false],
      [.terminal a, .nonterminal false, .nonterminal true, .terminal c]⟩ ∈ G.rules :=
    Finset.mem_insert_self _ _
  have hr₂ : ⟨[.nonterminal false], [.terminal a, .terminal b, .terminal c]⟩ ∈ G.rules :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hr₃ : ⟨[.terminal c, .nonterminal true], [.nonterminal true, .terminal c]⟩ ∈ G.rules :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hr₄ : ⟨[.terminal b, .nonterminal true], [.terminal b, .terminal b]⟩ ∈ G.rules :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hswap_c : ∀ m, G.Derives (List.replicate m (.terminal c) ++ [.nonterminal true])
      (.nonterminal true :: List.replicate m (.terminal c)) := fun m => by
    induction m with
    | zero => exact .refl
    | succ m ih =>
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      exact (G.derives_append_left (ReflTransGen.single ⟨[], _, [], hr₃, rfl, rfl⟩) _).trans
        (by simpa only [PhraseStructureGrammar.Derives, List.append_assoc, List.cons_append,
          List.nil_append] using G.derives_append_right ih [.terminal c])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hphase1 : ∀ m, G.Derives [.nonterminal false]
      (List.replicate m (.terminal a) ++ [.nonterminal false] ++
        (List.replicate m [.nonterminal true, .terminal c]).flatten) := fun m => by
    induction m with
    | zero => exact .refl
    | succ m ih =>
      refine ih.trans ?_
      rw [List.replicate_succ' (a := Symbol.terminal a), List.replicate_succ, List.flatten_cons]
      simpa only [PhraseStructureGrammar.Derives, List.append_assoc, List.cons_append,
        List.nil_append] using
        ReflTransGen.single (r := G.Produces) ⟨List.replicate m (.terminal a), _,
          (List.replicate m [.nonterminal true, .terminal c]).flatten, hr₁, rfl, rfl⟩
  have hphase2 : G.Derives [.nonterminal false]
      (List.replicate (1 + k) (.terminal a) ++ [.terminal b, .terminal c] ++
        (List.replicate k [.nonterminal true, .terminal c]).flatten) :=
    (hphase1 k).trans (by
      simpa only [PhraseStructureGrammar.Derives, Nat.add_comm 1 k, List.replicate_succ',
        List.append_assoc, List.cons_append, List.nil_append] using
        ReflTransGen.single (r := G.Produces) ⟨List.replicate k (.terminal a), _,
          (List.replicate k [.nonterminal true, .terminal c]).flatten, hr₂, rfl, rfl⟩)
  have hphase3 : ∀ m r, G.Derives
      (List.replicate (r + 1) (.terminal b) ++ List.replicate (r + 1) (.terminal c) ++
        (List.replicate m [.nonterminal true, .terminal c]).flatten)
      (List.replicate (r + 1 + m) (.terminal b) ++ List.replicate (r + 1 + m) (.terminal c)) := by
    intro m
    induction m with
    | zero =>
      intro r
      simpa only [PhraseStructureGrammar.Derives, List.replicate_zero, List.flatten_nil,
        List.append_nil, Nat.add_zero] using ReflTransGen.refl
    | succ m ih =>
      intro r
      rw [List.replicate_succ (n := m), List.flatten_cons]
      let tail : List (Symbol T Bool) :=
        Symbol.terminal c ::
          (List.replicate m [Symbol.nonterminal true, Symbol.terminal c]).flatten
      have hs1 := G.derives_append_right (G.derives_append_left (hswap_c (r + 1))
        (List.replicate (r + 1) (.terminal b))) tail
      have hs2 : G.Produces
          (List.replicate r (.terminal b) ++ [.terminal b, .nonterminal true] ++
            (List.replicate (r + 1) (.terminal c) ++ tail))
          (List.replicate r (.terminal b) ++ [.terminal b, .terminal b] ++
            (List.replicate (r + 1) (.terminal c) ++ tail)) :=
        ⟨_, _, _, hr₄, rfl, rfl⟩
      have hs1' : G.Derives
          (List.replicate (r + 1) (.terminal b) ++ List.replicate (r + 1) (.terminal c) ++
            ([.nonterminal true, .terminal c] ++
              (List.replicate m [.nonterminal true, .terminal c]).flatten))
          (List.replicate r (.terminal b) ++ [.terminal b, .nonterminal true] ++
            (List.replicate (r + 1) (.terminal c) ++ tail)) := by
        simpa only [PhraseStructureGrammar.Derives, tail,
          List.replicate_succ' (a := Symbol.terminal b),
          List.append_assoc, List.cons_append, List.nil_append] using hs1
      have hjoin : G.Derives
          (List.replicate (r + 1) (.terminal b) ++ List.replicate (r + 1) (.terminal c) ++
            ([.nonterminal true, .terminal c] ++
              (List.replicate m [.nonterminal true, .terminal c]).flatten))
          (List.replicate (r + 1 + 1) (.terminal b) ++
            List.replicate (r + 1 + 1) (.terminal c) ++
            (List.replicate m [.nonterminal true, .terminal c]).flatten) :=
        hs1'.trans (by
          simpa only [PhraseStructureGrammar.Derives, tail,
            List.replicate_succ' (a := Symbol.terminal b),
            List.replicate_succ' (a := Symbol.terminal c), List.append_assoc,
            List.cons_append, List.nil_append] using ReflTransGen.single hs2)
      exact hjoin.trans (by
        simpa only [show r + 1 + 1 + m = r + 1 + (m + 1) by omega] using ih (r + 1))
  have h3 := G.derives_append_left (hphase3 k 0) (List.replicate (1 + k) (.terminal a))
  have hfin := hphase2.trans (by
    simpa only [PhraseStructureGrammar.Derives, Nat.zero_add, Nat.add_comm 1 k, List.replicate_one,
      List.append_assoc, List.cons_append, List.nil_append] using h3)
  change G.Derives [.nonterminal false] _
  simpa only [Nat.add_comm 1 k, List.map_append, List.map_replicate, List.append_assoc] using hfin

/-- The canonical non-context-free language `{aⁿ bⁿ cⁿ | n ≥ 1}` is context-sensitive for any
symbols `a, b, c : T` [MateescuSalomaa1997]. -/
theorem anbncn_isContextSensitive {T : Type*} {a b c : T} :
    IsContextSensitive
      ({w : List T | ∃ n ≥ 1, w = List.replicate n a ++ List.replicate n b ++ List.replicate n c} :
        _root_.Language T) := by
  by_cases hbc : b = c
  · subst hbc
    exact anb2n_isContextSensitive a b
  · classical
    refine isNoncontracting_iff_isContextSensitive.mp ⟨anbncnGrammar a b c, ?_, ?_⟩
    · refine ⟨fun d hd => ?_, fun ⟨d, hd, _, hbot⟩ => ?_⟩
      · simp only [anbncnGrammar, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> exact .inl (by simp)
      · simp only [anbncnGrammar, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> simp at hbot
    · ext w
      exact ⟨anbncnGrammar_sound hbc, fun ⟨_, hn, hw⟩ => hw ▸ anbncnGrammar_complete hn⟩

end Cslib.Language
