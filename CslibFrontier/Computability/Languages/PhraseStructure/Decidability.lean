/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.PhraseStructure.Basic
public import Mathlib.Computability.RE
import CslibFrontier.Foundations.Data.List.ListsUpTo
import CslibFrontier.Foundations.Data.List.Primrec

/-!
# Workspace and decidability of context-sensitive membership

Formalizes workspace-bounded derivations and the decidability of the membership problem for
noncontracting and context-sensitive grammars [MateescuSalomaa1997]:

* Workspace-bounded derivations (`DerivesWithinWorkspace`), where every intermediate sentential
  form along a derivation has length at most `b`.
* Computable decidability of membership for noncontracting and context-sensitive grammars
  (`IsNoncontracting.decidableMemLanguage`).
* Primitive recursiveness and computability of every noncontracting and context-sensitive language
  over a `Primcodable` alphabet (`Cslib.Language.IsNoncontracting.primrecPred`,
  `Cslib.Language.IsContextSensitive.computablePred`).

For a noncontracting grammar `G` and nonempty word `w`, every derivation of `w` stays inside the
finite set of sentential forms of length at most `w.length` over `G.usedNonterminals` and
`G.usedTerminals`. Thus shortest derivations are loop-free and bounded in length by the cardinality
of that finite space, giving both an explicit computable decision procedure (`DecidablePred`) and a
primitive-recursive membership predicate (`PrimrecPred`, hence `ComputablePred`).

## Main definitions

* `Cslib.Language.PhraseStructureGrammar.DerivesWithinWorkspace`: derivability keeping all
  intermediate sentential forms within length bound `b`.

## Main results

* `Cslib.Language.PhraseStructureGrammar.derives_iff_derivesWithinWorkspace_of_length_le`: in a
  length-nondecreasing grammar, every derivation of `v` uses workspace at most `v.length`.
* `Cslib.Language.PhraseStructureGrammar.IsNoncontracting.decidableMemLanguage`: computable
  decidability of membership for noncontracting and context-sensitive grammars.
* `Cslib.Language.IsNoncontracting.primrecPred`, `Cslib.Language.IsContextSensitive.computablePred`:
  every noncontracting / context-sensitive language is primitive recursive and hence recursive.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*, Handbook of Formal
  Languages, Vol. 1, Chapter 4, pp. 175–251][MateescuSalomaa1997]
-/

public section

namespace Cslib.Language.PhraseStructureGrammar

open Cslib.PostCorrespondence Relation
open Cslib.ForMathlib.List (listsUpTo mem_listsUpTo length_listsUpTo_le)

variable {T : Type*}

/-! ### Workspace-bounded derivations -/

/-- A derivation `u ⇒* v` whose intermediate sentential forms all have length at most `b`
[MateescuSalomaa1997]. -/
inductive DerivesWithinWorkspace (G : PhraseStructureGrammar T) (b : ℕ) :
    List (Symbol T G.NT) → List (Symbol T G.NT) → Prop
  | refl {u : List (Symbol T G.NT)} (hu : u.length ≤ b) : DerivesWithinWorkspace G b u u
  | tail {u v w : List (Symbol T G.NT)} (h : DerivesWithinWorkspace G b u v)
      (hstep : G.Produces v w) (hw : w.length ≤ b) : DerivesWithinWorkspace G b u w

theorem DerivesWithinWorkspace.derives {G : PhraseStructureGrammar T} {b : ℕ}
    {u v : List (Symbol T G.NT)} (h : G.DerivesWithinWorkspace b u v) : G.Derives u v := by
  induction h with
  | refl _ => exact .refl
  | tail _ hstep _ ih => exact ih.tail hstep

theorem DerivesWithinWorkspace.length_right {G : PhraseStructureGrammar T} {b : ℕ}
    {u v : List (Symbol T G.NT)} (h : G.DerivesWithinWorkspace b u v) : v.length ≤ b := by
  cases h with
  | refl hu => exact hu
  | tail _ _ hw => exact hw

/-- In a length-nondecreasing grammar, every derivation `u ⇒* v` has workspace at most
`v.length`. -/
theorem derives_iff_derivesWithinWorkspace_of_length_le {G : PhraseStructureGrammar T}
    (hlen : ∀ d ∈ G.rules, d.top.length ≤ d.bottom.length) {u v : List (Symbol T G.NT)} :
    G.Derives u v ↔ G.DerivesWithinWorkspace v.length u v := by
  refine ⟨fun h => ?_, DerivesWithinWorkspace.derives⟩
  have hstep_le : ∀ {x y}, G.Produces x y → x.length ≤ y.length := by
    rintro x y ⟨p, d, s, hd, rfl, rfl⟩
    have := hlen d hd
    simp only [List.length_append]
    omega
  suffices ∀ {x y}, G.Derives x y → ∀ b, y.length ≤ b → G.DerivesWithinWorkspace b x y from
    this h v.length (le_refl _)
  intro x y hxy
  induction hxy with
  | refl =>
    intro b hb
    exact .refl hb
  | tail _ hstep ih =>
    intro b hb
    exact (ih b ((hstep_le hstep).trans hb)).tail hstep hb

/-! ### Loop-free step bound and computable membership -/

/-- Finite set of symbols that can occur in derivations of `G`. -/
private def activeSymbolsFinset [DecidableEq T] (G : PhraseStructureGrammar T) [DecidableEq G.NT] :
    Finset (Symbol T G.NT) :=
  G.usedNonterminals.image Symbol.nonterminal ∪ G.usedTerminals.image Symbol.terminal

private theorem card_activeSymbolsFinset_le [DecidableEq T] (G : PhraseStructureGrammar T)
    [DecidableEq G.NT] :
    (activeSymbolsFinset G).card ≤ G.usedNonterminals.card + G.usedTerminals.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem mem_activeSymbolsFinset_of_derives [DecidableEq T] (G : PhraseStructureGrammar T)
    [DecidableEq G.NT] {u : List (Symbol T G.NT)}
    (h : G.Derives [Symbol.nonterminal G.initial] u) :
    ∀ s ∈ u, s ∈ activeSymbolsFinset G := by
  intro s hs
  cases s with
  | nonterminal n =>
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (G.derives_usedNonterminals h n hs))
  | terminal a =>
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (G.derives_usedTerminals h a hs))

/-- Computable one-step length-bounded successor set for a finite rule set. -/
private def boundedSteps {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (u : List α) : Finset (List α) :=
  (Finset.range (u.length + 1)).biUnion fun i =>
    rules.biUnion fun d =>
      let v := u.take i ++ d.bottom ++ (u.drop i).drop d.top.length
      if d.top <+: u.drop i ∧ v.length ≤ bound then {v} else ∅

private theorem mem_boundedSteps {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (u v : List α) :
    v ∈ boundedSteps rules bound u ↔ Rewrites (· ∈ rules) u v ∧ v.length ≤ bound := by
  simp only [boundedSteps, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, -, d, hd, hv⟩
    split_ifs at hv with hcond
    · obtain rfl := Finset.mem_singleton.mp hv
      refine ⟨⟨u.take i, d, (u.drop i).drop d.top.length, hd, ?_, rfl⟩, hcond.2⟩
      obtain ⟨s', hs'⟩ := hcond.1
      have hdrop : (u.drop i).drop d.top.length = s' := by rw [← hs', List.drop_left]
      rw [hdrop, List.append_assoc, hs', List.take_append_drop]
    · cases Finset.notMem_empty _ hv
  · rintro ⟨⟨p, d, s, hd, rfl, rfl⟩, hlen⟩
    refine ⟨p.length, by simp, d, hd, ?_⟩
    have htake : (p ++ d.top ++ s).take p.length = p := by rw [List.append_assoc, List.take_left]
    have hdrop : (p ++ d.top ++ s).drop p.length = d.top ++ s := by
      rw [List.append_assoc, List.drop_left]
    have hpref : d.top <+: (p ++ d.top ++ s).drop p.length := by
      rw [hdrop]
      exact ⟨s, rfl⟩
    have hrest : ((p ++ d.top ++ s).drop p.length).drop d.top.length = s := by
      rw [hdrop, List.drop_left]
    simp only [hpref, htake, hrest, hlen, and_self, ↓reduceIte, Finset.mem_singleton]

/-- Iterate bounded successor expansion `k` times. -/
private def reachableLayer {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (start : List α) : ℕ → Finset (List α)
  | 0 => {start}
  | k + 1 =>
    let prev := reachableLayer rules bound start k
    prev ∪ prev.biUnion (boundedSteps rules bound)

private theorem mem_reachableLayer_iff {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (start : List α) (k : ℕ) (v : List α) :
    v ∈ reachableLayer rules bound start k ↔
      ∃ m ≤ k,
        RelatesInSteps (fun x y => Rewrites (· ∈ rules) x y ∧ y.length ≤ bound) start v m := by
  induction k generalizing v with
  | zero =>
    simp only [reachableLayer, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, le_refl 0, .refl _⟩
    · rintro ⟨m, hm, hrel⟩
      obtain rfl := Nat.eq_zero_of_le_zero hm
      cases hrel
      rfl
  | succ k ih =>
    simp only [reachableLayer, Finset.mem_union, Finset.mem_biUnion, ih, mem_boundedSteps]
    constructor
    · rintro (⟨m, hm, hrel⟩ | ⟨u, ⟨m, hm, hrel⟩, hstep, hlen⟩)
      · exact ⟨m, Nat.le_succ_of_le hm, hrel⟩
      · exact ⟨m + 1, Nat.succ_le_succ hm, hrel.tail _ _ _ _ ⟨hstep, hlen⟩⟩
    · rintro ⟨m, hm, hrel⟩
      cases m with
      | zero =>
        cases hrel
        exact .inl ⟨0, Nat.zero_le k, .refl _⟩
      | succ m' =>
        obtain ⟨u, hprev, hstep⟩ := hrel.succ
        exact .inr ⟨u, ⟨m', Nat.le_of_succ_le_succ hm, hprev⟩, hstep⟩

/-- Non-erasing rule set of a noncontracting grammar (computable when equality is decidable). -/
private def nonErasingRules [DecidableEq T] (G : PhraseStructureGrammar T) [DecidableEq G.NT] :
    Finset (Domino (Symbol T G.NT)) :=
  G.rules.erase ⟨[Symbol.nonterminal G.initial], []⟩

private theorem mem_language_iff_mem_reachableLayer [DecidableEq T]
    {G : PhraseStructureGrammar T} [DecidableEq G.NT]
    (hnc : G.IsNoncontracting) {w : List T} (hw : w ≠ []) :
    w ∈ G.language ↔
      w.map Symbol.terminal ∈
        reachableLayer (nonErasingRules G) w.length [Symbol.nonterminal G.initial]
          ((G.usedNonterminals.card + G.usedTerminals.card + 1) ^ w.length) := by
  have hwithout : G.withoutNil.rules = nonErasingRules G := by
    ext d
    simp [nonErasingRules, and_comm]
  have hlang_eq : w ∈ G.language ↔ G.withoutNil.Derives [Symbol.nonterminal G.initial]
      (w.map Symbol.terminal) := by
    have h : w ∈ G.withoutNil.language ↔ w ∈ G.language ∧ w ≠ [] :=
      Set.ext_iff.mp (language_withoutNil hnc) w
    exact ⟨fun hm => h.mpr ⟨hm, hw⟩, fun hm => (h.mp hm).1⟩
  rw [hlang_eq, mem_reachableLayer_iff]
  let r' : List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
    fun x y => Rewrites (· ∈ nonErasingRules G) x y ∧ y.length ≤ w.length
  constructor
  · intro hder
    have hws := (derives_iff_derivesWithinWorkspace_of_length_le
      (withoutNil_length_le hnc)).mp hder
    rw [List.length_map] at hws
    have hreach : ∀ {v}, G.withoutNil.DerivesWithinWorkspace w.length
        [Symbol.nonterminal G.initial] v → ReflTransGen r' [Symbol.nonterminal G.initial] v := by
      intro v hv
      induction hv with
      | refl _ => exact .refl
      | tail _ hstep hy ih =>
        exact ih.tail ⟨by change Rewrites (· ∈ G.withoutNil.rules) _ _ at hstep; rwa [← hwithout],
          hy⟩
    let S := (listsUpTo (activeSymbolsFinset G).toList w.length).toFinset
    have hsub : {x | ReflTransGen r' [Symbol.nonterminal G.initial] x} ⊆ (S : Set _) := by
      intro x hx
      have hderx : G.Derives [Symbol.nonterminal G.initial] x :=
        ReflTransGen.lift id
          (fun _ _ h => h.1.mono fun _ hd => Finset.mem_of_mem_erase hd) _ _ hx
      refine Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_listsUpTo.mpr ⟨?_, fun s hs =>
        Finset.mem_toList.mpr (mem_activeSymbolsFinset_of_derives G hderx s hs)⟩))
      cases hx with
      | refl => exact Nat.succ_le_of_lt (List.length_pos_of_ne_nil hw)
      | tail _ hstep => exact hstep.2
    obtain ⟨m, hrel, hm_lt⟩ := (hreach hws).relatesInSteps_lt_encard
    have hm_lt_card : (m : ℕ∞) < S.card :=
      hm_lt.trans_le ((Set.encard_le_encard hsub).trans_eq (Set.encard_coe_eq_coe_finsetCard S))
    have hcard_le : S.card ≤ (G.usedNonterminals.card + G.usedTerminals.card + 1) ^ w.length :=
      (List.toFinset_card_le _).trans <|
        (length_listsUpTo_le _ _).trans <| by
          rw [Finset.length_toList]
          exact Nat.pow_le_pow_left (Nat.add_le_add_right (card_activeSymbolsFinset_le G) 1) _
    exact ⟨m, (Nat.le_of_lt (by exact_mod_cast hm_lt_card)).trans hcard_le, hrel⟩
  · rintro ⟨m, _, hrel⟩
    change ReflTransGen (Rewrites (· ∈ G.withoutNil.rules)) _ _
    rw [hwithout]
    exact (hrel.map id fun _ _ h => h.1).reflTransGen

/-- **Decidability of context-sensitive membership** [MateescuSalomaa1997]: given any
noncontracting (in particular, context-sensitive) grammar `G` with decidable symbol equality,
membership `w ∈ G.language` is computably decidable. -/
@[instance_reducible]
def IsNoncontracting.decidableMemLanguage [DecidableEq T] {G : PhraseStructureGrammar T}
    [DecidableEq G.NT] (hnc : G.IsNoncontracting) :
    DecidablePred (· ∈ G.language) := fun w =>
  if hw : w = [] then
    decidable_of_iff (⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules) (by
      subst hw
      exact hnc.mem_language_nil_iff.symm)
  else
    decidable_of_iff
      (w.map Symbol.terminal ∈
        reachableLayer (nonErasingRules G) w.length [Symbol.nonterminal G.initial]
          ((G.usedNonterminals.card + G.usedTerminals.card + 1) ^ w.length))
      (mem_language_iff_mem_reachableLayer hnc hw).symm

/-! ### Every context-sensitive language is primitive recursive and computable -/

/-- List-based one-step length-bounded successor list, used to witness primitive recursiveness. -/
private def boundedStepsList {α : Type*} [DecidableEq α]
    (rules : List (Domino α)) (bound : ℕ) (u : List α) : List (List α) :=
  (List.range (u.length + 1)).flatMap fun i =>
    rules.filterMap fun d =>
      let rest := u.drop i
      if d.top <+: rest then
        let v := u.take i ++ d.bottom ++ rest.drop d.top.length
        if v.length ≤ bound then some v else none
      else none

private theorem mem_boundedStepsList {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (u v : List α) :
    v ∈ boundedStepsList rules.toList bound u ↔ v ∈ boundedSteps rules bound u := by
  simp only [boundedStepsList, boundedSteps, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Finset.mem_toList, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, d, hd, hsome⟩
    split_ifs at hsome with h1 h2
    · obtain rfl := Option.some.inj hsome
      exact ⟨i, hi, d, hd, by simp only [h1, h2, and_self, ↓reduceIte, Finset.mem_singleton]⟩
  · rintro ⟨i, hi, d, hd, hv⟩
    split_ifs at hv with hcond
    · obtain rfl := Finset.mem_singleton.mp hv
      exact ⟨i, hi, d, hd, by simp only [hcond.1, hcond.2, ↓reduceIte]⟩
    · cases Finset.notMem_empty _ hv

private def reachableRaw {α : Type*} [DecidableEq α]
    (rules : List (Domino α)) (bound : ℕ) (start : List α) : ℕ → List (List α)
  | 0 => [start]
  | k + 1 =>
    let prev := reachableRaw rules bound start k
    prev ++ prev.flatMap (boundedStepsList rules bound)

private theorem mem_reachableRaw_iff {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (start : List α) (k : ℕ) (v : List α) :
    v ∈ reachableRaw rules.toList bound start k ↔ v ∈ reachableLayer rules bound start k := by
  induction k generalizing v with
  | zero => simp [reachableRaw, reachableLayer]
  | succ k ih =>
    simp only [reachableRaw, reachableLayer, List.mem_append, List.mem_flatMap, Finset.mem_union,
      Finset.mem_biUnion, ih, mem_boundedStepsList]

private theorem primrec_boundedStepsList {α : Type*} [Primcodable α] [DecidableEq α]
    (rules : List (Domino α)) : Primrec₂ (boundedStepsList rules) := by
  have hrule : ∀ d : Domino α,
      Primrec fun p : (ℕ × List α) × ℕ =>
        let rest := p.1.2.drop p.2
        if d.top <+: rest then
          let v := p.1.2.take p.2 ++ d.bottom ++ rest.drop d.top.length
          if v.length ≤ p.1.1 then some v else none
        else none := by
    intro d
    let restF : ((ℕ × List α) × ℕ) → List α := fun p => p.1.2.drop p.2
    have hrestF : Primrec restF :=
      Primrec.list_drop.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
    let vF : ((ℕ × List α) × ℕ) → List α :=
      fun p => p.1.2.take p.2 ++ d.bottom ++ (restF p).drop d.top.length
    have hvF : Primrec vF :=
      Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
          (Primrec.const d.bottom))
        (Primrec.list_drop.comp (Primrec.const d.top.length) hrestF)
    exact (Primrec.ite
      (Primrec.list_isPrefix.comp (Primrec.const d.top) hrestF)
      (Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp hvF)
          (Primrec.fst.comp Primrec.fst))
        (Primrec.option_some.comp hvF) (Primrec.const none))
      (Primrec.const none)).of_eq fun p => by simp [restF, vF]
  have hinner : Primrec fun p : (ℕ × List α) × ℕ =>
      rules.filterMap fun d =>
        let rest := p.1.2.drop p.2
        if d.top <+: rest then
          let v := p.1.2.take p.2 ++ d.bottom ++ rest.drop d.top.length
          if v.length ≤ p.1.1 then some v else none
        else none := by
    induction rules with
    | nil => exact Primrec.const []
    | cons d rs ih =>
      refine (Primrec.option_casesOn (hrule d) ih
        (Primrec.list_cons.comp Primrec.snd (ih.comp Primrec.fst)).to₂).of_eq fun p => ?_
      rw [List.filterMap_cons]
      cases (if d.top <+: p.1.2.drop p.2 then
        let v := p.1.2.take p.2 ++ d.bottom ++ (p.1.2.drop p.2).drop d.top.length
        if v.length ≤ p.1.1 then some v else none else none) <;> rfl
  exact (Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))
    hinner.to₂).to₂.of_eq fun _ _ => rfl

end Cslib.Language.PhraseStructureGrammar

namespace Cslib.Language

variable {T : Type*}

/-- Every noncontracting language over a `Primcodable` alphabet is primitive recursive (hence
recursive) [MateescuSalomaa1997]. -/
theorem IsNoncontracting.primrecPred [Primcodable T] {L : _root_.Language T}
    (h : IsNoncontracting L) : PrimrecPred (· ∈ L) := by
  classical
  obtain ⟨G₀, hnc₀, rfl⟩ := h
  obtain ⟨G, hfin, hlang, hncG⟩ := G₀.exists_finiteNT_equiv
  have hnc : G.IsNoncontracting := hncG hnc₀
  rw [← hlang]
  let _ : Fintype G.NT := Fintype.ofFinite G.NT
  let _ : Primcodable G.NT := Primcodable.ofEquiv _ (Fintype.equivFin G.NT)
  let _ : Primcodable (Symbol T G.NT) := Primcodable.ofEquiv _ Cslib.ForMathlib.Symbol.equivSum
  let rules := (PhraseStructureGrammar.nonErasingRules G).toList
  let start : List (Symbol T G.NT) := [Symbol.nonterminal G.initial]
  let base : ℕ := G.usedNonterminals.card + G.usedTerminals.card + 1
  have hstep : Primrec₂ (PhraseStructureGrammar.boundedStepsList rules) :=
    PhraseStructureGrammar.primrec_boundedStepsList rules
  have hreach : Primrec₂ fun (b k : ℕ) =>
      PhraseStructureGrammar.reachableRaw rules b start k := by
    have hrec := Primrec.nat_rec (Primrec.const (α := ℕ) [start])
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
          (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂
    exact hrec.of_eq fun b k => by
      induction k with
      | zero => rfl
      | succ k ih => simp [PhraseStructureGrammar.reachableRaw, ih]
  have hterm : Primrec (List.map (Symbol.terminal : T → Symbol T G.NT)) :=
    Primrec.list_map Primrec.id
      ((Primrec.of_equiv_symm.comp (Primrec.sumInl.comp Primrec.snd)).of_eq fun _ => rfl)
  have hpow : Primrec fun n : ℕ => base ^ n :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const base) Primrec.id
  have hmem_bool : Primrec fun w : List T =>
      (PhraseStructureGrammar.reachableRaw rules w.length start (base ^ w.length)).any
        (fun x => decide (x = w.map Symbol.terminal)) :=
    Primrec.list_any
      (hreach.comp Primrec.list_length (hpow.comp Primrec.list_length))
      (Primrec.eq.comp Primrec.snd (hterm.comp Primrec.fst)).decide.to₂
  have hfull_bool : Primrec fun w : List T =>
      if w = [] then decide (⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules)
      else (PhraseStructureGrammar.reachableRaw rules w.length start (base ^ w.length)).any
        (fun x => decide (x = w.map Symbol.terminal)) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
      (Primrec.const (decide (⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules)))
      hmem_bool
  exact (Primrec.eq.comp hfull_bool (Primrec.const true)).of_eq fun w => by
    by_cases hw : w = []
    · subst hw
      simp [hnc.mem_language_nil_iff]
    · simp only [hw, ↓reduceIte, List.any_eq_true, decide_eq_true_eq, exists_eq_right]
      rw [PhraseStructureGrammar.mem_reachableRaw_iff]
      exact (PhraseStructureGrammar.mem_language_iff_mem_reachableLayer hnc hw).symm

/-- Every context-sensitive language over a `Primcodable` alphabet is recursive
(`ComputablePred`) [MateescuSalomaa1997]. -/
theorem IsContextSensitive.computablePred [Primcodable T] {L : _root_.Language T}
    (h : IsContextSensitive L) : ComputablePred (· ∈ L) :=
  h.isNoncontracting.primrecPred.computablePred

end Cslib.Language
