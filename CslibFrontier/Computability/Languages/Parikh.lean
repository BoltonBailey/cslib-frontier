/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Foundations.Computability.ContextFreeParseTree
import Mathlib.Data.Finsupp.Multiset

/-!
# Parikh's theorem and semilinear images of formal languages

The Parikh vector `Cslib.Language.parikh` maps a word `w : List α` to the letter-count vector
`fun a => w.count a : α → ℕ`.

For regular expressions, union, concatenation and Kleene star correspond to union, pointwise
addition and additive submonoid closure on Parikh images, so every regular expression has a
semilinear Parikh image (`isSemilinearSet_parikh_matches`). Over a finite alphabet, Kleene's
theorem gives the same conclusion for every regular language (`IsRegular.isSemilinearSet_parikh`),
and conversely every semilinear set of count vectors is the Parikh image of a regular language
(`exists_regular_parikh_eq`).

**Parikh's theorem** [Parikh1966], [AutebertBerstelBoasson1997, Section 2.4, Theorem 2.6] extends
this to all context-free languages (`IsContextFree.isSemilinearSet_parikh` and
`IsContextFree.exists_isRegular_parikh_eq`). Because a Mathlib `ContextFreeGrammar` has finitely
many rules, the context-free results hold over an arbitrary alphabet without assuming `Finite α`.

## Main definitions

* `Cslib.Language.parikh`: letter multiplicity vector of a word in `α → ℕ`.

## Main results

* `Cslib.Language.isSemilinearSet_parikh_matches`: every regular expression has a semilinear
  Parikh image.
* `Cslib.Language.IsRegular.isSemilinearSet_parikh`: over a finite alphabet, every regular
  language has a semilinear Parikh image.
* `Cslib.Language.exists_regular_parikh_eq`: over a finite alphabet, every semilinear set of
  count vectors is the Parikh image of a regular language.
* `Cslib.Language.IsContextFree.isSemilinearSet_parikh`: **Parikh's theorem** [Parikh1966],
  [AutebertBerstelBoasson1997, Section 2.4, Theorem 2.6]: every context-free language has a
  semilinear Parikh image.
* `Cslib.Language.IsContextFree.exists_isRegular_parikh_eq`: every context-free language has the
  same Parikh image as some regular language.

## Proof outline for Parikh's theorem

Instead of normalizing the grammar or formalizing commutative algebraic equation elimination
[AutebertBerstelBoasson1997, Section 2.4], we use a direct derivation-tree decomposition over
the shared `ContextFreeGrammar.ParseTree` and `ContextFreeGrammar.ParseForest` API. Complete
derivation trees are grouped by their finite set `U` of occurring nonterminals (subsets of the
finite set of rule inputs). Any tree of height exceeding `|U|²` contains a minimal subtree of
height `|U|² + 1`; along a longest root-to-leaf path of `|U|² + 1` internal nodes, the pigeonhole
principle yields two nodes with the same nonterminal label and identical subtree nonterminal sets.
Excising the pump between them strictly shrinks the tree while preserving the exact nonterminal
set `U` and keeping the pump height bounded by `|U|² + 1`. Conversely, any such pump rooted at
`A ∈ U` using only nonterminals in `U` can be inserted into any tree whose nonterminal set is `U`.
Hence each `U`-stratum is a finite union of cosets of a finitely generated additive submonoid.

## References

* [J.-M. Autebert, J. Berstel, and L. Boasson, *Context-Free Languages and Pushdown
  Automata*][AutebertBerstelBoasson1997]
* [R. J. Parikh, *On Context-Free Languages*][Parikh1966]
-/

public section

namespace Cslib.Language

open scoped Computability Pointwise

section Regular

variable {α : Type*} [DecidableEq α]

/-- The Parikh vector of a word has one coordinate for the count of each letter. -/
def parikh (w : List α) : α → ℕ := fun a => w.count a

@[simp]
theorem parikh_apply (w : List α) (a : α) : parikh w a = w.count a := by
  unfold parikh
  rfl

@[simp]
theorem parikh_nil : parikh ([] : List α) = 0 :=
  funext fun _ => rfl

@[simp]
theorem parikh_append (u v : List α) : parikh (u ++ v) = parikh u + parikh v :=
  funext fun _ => List.count_append

private theorem parikh_image_mul (L K : Language α) :
    parikh '' (L * K : Language α) = parikh '' L + parikh '' K :=
  Set.image_image2_distrib parikh_append

private theorem parikh_image_kstar (L : Language α) :
    parikh '' (L∗ : Language α) = AddSubmonoid.closure (parikh '' L) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ws, rfl, hws⟩ := _root_.Language.mem_kstar.mp hw
    clear hw
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.flatten_cons, parikh_append]
      exact add_mem (AddSubmonoid.subset_closure ⟨w, hws w (by simp), rfl⟩)
        (ih fun u hu => hws u (by simp [hu]))
  · intro hv
    induction hv using AddSubmonoid.closure_induction with
    | mem _ h => exact h.elim fun w ⟨hw, heq⟩ => ⟨w, le_kstar (a := L) hw, heq⟩
    | zero => exact ⟨[], _root_.Language.nil_mem_kstar L, parikh_nil⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨u ++ v, (kstar_mul_kstar L).le ⟨u, hu, v, hv, rfl⟩, parikh_append u v⟩

/-- The language of a regular expression has a semilinear Parikh image. -/
theorem isSemilinearSet_parikh_matches (r : RegularExpression α) :
    IsSemilinearSet (parikh '' r.matches') := by
  induction r with
  | zero => simp [_root_.Language.zero_def]
  | epsilon => simp [_root_.Language.one_def]
  | char a =>
    exact (Set.image_singleton (f := parikh) (a := [a])).symm ▸ IsSemilinearSet.singleton _
  | plus r s hr hs =>
    exact (Set.image_union parikh (r.matches' : Set _) (s.matches' : Set _)).symm ▸ hr.union hs
  | comp r s hr hs => simpa [RegularExpression.comp_def, parikh_image_mul] using hr.add hs
  | star r hr => simpa [parikh_image_kstar] using hr.closure

/-- The Parikh image of a regular language over a finite alphabet is semilinear. -/
theorem IsRegular.isSemilinearSet_parikh [Finite α] {L : Language α} (h : L.IsRegular) :
    IsSemilinearSet (parikh '' L) := by
  obtain ⟨r, rfl⟩ := IsRegular.iff_regex.mp h
  exact isSemilinearSet_parikh_matches r

private theorem exists_parikh_eq_of_finite_support {v : α → ℕ} (hv : v.support.Finite) :
    ∃ w : List α, parikh w = v :=
  ⟨(Finsupp.ofSupportFinite v hv).toMultiset.toList, funext fun _ => by
    simp [← Multiset.coe_count]⟩

private theorem exists_regular_parikh_eq_of_isLinearSet {s : Set (α → ℕ)}
    (hs : IsLinearSet s) (hrange : s ⊆ Set.range (parikh (α := α))) :
    ∃ L : Language α, L.IsRegular ∧ parikh '' L = s := by
  obtain ⟨base, periods, hfinite, rfl⟩ := hs
  obtain ⟨w, hw⟩ := hrange ⟨0, zero_mem _, add_zero base⟩
  have hperiod : ∀ p : periods, ∃ u : List α, parikh u = p := fun p => by
    obtain ⟨u, hu⟩ := hrange ⟨p.val, AddSubmonoid.subset_closure p.property, rfl⟩
    refine exists_parikh_eq_of_finite_support (u.toFinset.finite_toSet.subset fun a ha => ?_)
    have hcount : u.count a = base a + p.val a := congrFun hu a
    have : p.val a ≠ 0 := ha
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
  have : Finite periods := hfinite.to_subtype
  choose f hf using hperiod
  let P : Language α := Set.range f
  refine ⟨({w} : Language α) * P∗,
    IsRegular.mul (IsRegular.singleton w)
      (IsRegular.kstar (IsRegular.of_finite (Set.finite_range f))), ?_⟩
  rw [parikh_image_mul, parikh_image_kstar, show parikh '' P = periods from by
    rw [← Set.range_comp, show parikh ∘ f = Subtype.val from funext hf, Subtype.range_coe]]
  change parikh '' ({w} : Set (List α)) + _ = _
  rw [Set.image_singleton, hw]
  exact Set.singleton_add

private theorem exists_regular_parikh_eq_of_isSemilinearSet {s : Set (α → ℕ)}
    (hs : IsSemilinearSet s) (hrange : s ⊆ Set.range (parikh (α := α))) :
    ∃ L : Language α, L.IsRegular ∧ parikh '' L = s := by
  obtain ⟨S, hfinite, hlinear, rfl⟩ := hs
  induction S, hfinite using Set.Finite.induction_on with
  | empty => exact ⟨0, IsRegular.zero, by simp [_root_.Language.zero_def]⟩
  | @insert s S _ _ ih =>
    obtain ⟨L, hL, heqL⟩ := exists_regular_parikh_eq_of_isLinearSet
      (hlinear s (Set.mem_insert _ _))
      ((Set.subset_sUnion_of_mem (Set.mem_insert _ _)).trans hrange)
    obtain ⟨K, hK, heqK⟩ := ih (fun t ht => hlinear t (Set.mem_insert_of_mem _ ht))
      ((Set.sUnion_mono (Set.subset_insert _ _)).trans hrange)
    exact ⟨L + K, hL.add hK, (Set.image_union parikh (L : Set _) (K : Set _)).trans
      (by rw [heqL, heqK, Set.sUnion_insert])⟩

/-- Over a finite alphabet, every semilinear set of vectors is the Parikh image of a regular
language. -/
theorem exists_regular_parikh_eq [Finite α] {s : Set (α → ℕ)} (hs : IsSemilinearSet s) :
    ∃ L : Language α, L.IsRegular ∧ parikh '' L = s :=
  exists_regular_parikh_eq_of_isSemilinearSet hs fun _ _ =>
    exists_parikh_eq_of_finite_support (Set.toFinite _)

end Regular

section ContextFree

open Set
open ContextFreeGrammar (ParseTree ParseForest)

variable {α : Type*}

section ParseTreePumping

variable {g : ContextFreeGrammar α}

private theorem forest_cast_eq {R : Type*}
    (F : {ss : List (Symbol α g.NT)} → {w : List α} → ParseForest g ss w → R)
    {ss : List (Symbol α g.NT)} {w₁ w₂ : List α} (h : w₁ = w₂) (f : ParseForest g ss w₁) :
    F (h ▸ f) = F f := by
  subst h
  rfl

mutual

private def treeNonterminals [DecidableEq g.NT] :
    {s : Symbol α g.NT} → {w : List α} → ParseTree g s w → Finset g.NT
  | _, _, .leaf _ => ∅
  | _, _, .node (A := A) _ cs => insert A (forestNonterminals cs)

private def forestNonterminals [DecidableEq g.NT] :
    {ss : List (Symbol α g.NT)} → {w : List α} → ParseForest g ss w → Finset g.NT
  | _, _, .nil => ∅
  | _, _, .cons t ts => treeNonterminals t ∪ forestNonterminals ts

end

mutual

private def treeHeight : {s : Symbol α g.NT} → {w : List α} → ParseTree g s w → ℕ
  | _, _, .leaf _ => 0
  | _, _, .node _ cs => forestHeight cs + 1

private def forestHeight : {ss : List (Symbol α g.NT)} → {w : List α} → ParseForest g ss w → ℕ
  | _, _, .nil => 0
  | _, _, .cons t ts => max (treeHeight t) (forestHeight ts)

end

mutual

private def treeSize : {s : Symbol α g.NT} → {w : List α} → ParseTree g s w → ℕ
  | _, _, .leaf _ => 0
  | _, _, .node _ cs => forestSize cs + 1

private def forestSize : {ss : List (Symbol α g.NT)} → {w : List α} → ParseForest g ss w → ℕ
  | _, _, .nil => 0
  | _, _, .cons t ts => treeSize t + forestSize ts

end

private theorem forestNonterminals_append [DecidableEq g.NT] :
    ∀ {u v : List (Symbol α g.NT)} {wu wv : List α}
      (fu : ParseForest g u wu) (fv : ParseForest g v wv),
      forestNonterminals (fu.append fv) = forestNonterminals fu ∪ forestNonterminals fv
  | _, _, _, _, .nil, _ => by simp [ParseForest.append, forestNonterminals]
  | _, _, _, _, .cons t ts, fv => by
    rw [ParseForest.append, forest_cast_eq forestNonterminals]
    simp [forestNonterminals, forestNonterminals_append ts fv, Finset.union_assoc]

private theorem forestSize_append :
    ∀ {u v : List (Symbol α g.NT)} {wu wv : List α}
      (fu : ParseForest g u wu) (fv : ParseForest g v wv),
      forestSize (fu.append fv) = forestSize fu + forestSize fv
  | _, _, _, _, .nil, _ => by simp [ParseForest.append, forestSize]
  | _, _, _, _, .cons t ts, fv => by
    rw [ParseForest.append, forest_cast_eq forestSize]
    simp only [forestSize, forestSize_append ts fv]
    omega

private theorem root_mem_treeNonterminals [DecidableEq g.NT] {A : g.NT} {w : List α} :
    (t : ParseTree g (.nonterminal A) w) → A ∈ treeNonterminals t
  | .node _ cs => Finset.mem_insert_self A (forestNonterminals cs)

mutual

private theorem treeNonterminals_subset_inputs [DecidableEq g.NT] :
    {s : Symbol α g.NT} → {w : List α} → (t : ParseTree g s w) →
      treeNonterminals t ⊆ g.rules.image ContextFreeRule.input
  | _, _, .leaf _ => Finset.empty_subset _
  | _, _, .node hr cs =>
    Finset.insert_subset (Finset.mem_image_of_mem ContextFreeRule.input hr)
      (forestNonterminals_subset_inputs cs)

private theorem forestNonterminals_subset_inputs [DecidableEq g.NT] :
    {ss : List (Symbol α g.NT)} → {w : List α} → (fs : ParseForest g ss w) →
      forestNonterminals fs ⊆ g.rules.image ContextFreeRule.input
  | _, _, .nil => Finset.empty_subset _
  | _, _, .cons t ts =>
    Finset.union_subset (treeNonterminals_subset_inputs t) (forestNonterminals_subset_inputs ts)

end

/-- A derivation tree context rooted at `A` with one unexpanded nonterminal leaf `B`. -/
private inductive Pump (g : ContextFreeGrammar α) (B : g.NT) : g.NT → Type _
  | hole : Pump g B B
  | node (A : g.NT) (pre : List (Symbol α g.NT)) (C : g.NT) (post : List (Symbol α g.NT))
      (hr : ⟨A, pre ++ .nonterminal C :: post⟩ ∈ g.rules)
      {wPre wPost : List α}
      (before : ParseForest g pre wPre) (mid : Pump g B C) (after : ParseForest g post wPost) :
      Pump g B A

private def Pump.plugYield {A B : g.NT} : Pump g B A → List α → List α
  | .hole, w => w
  | .node _ _ _ _ _ (wPre := wPre) (wPost := wPost) _ mid _, w =>
    wPre ++ (mid.plugYield w ++ wPost)

private def Pump.plug {A B : g.NT} :
    (p : Pump g B A) → {w : List α} → ParseTree g (.nonterminal B) w →
      ParseTree g (.nonterminal A) (p.plugYield w)
  | .hole, _, t => t
  | .node _ _ _ _ hr before mid after, _, t =>
    .node hr (before.append (.cons (mid.plug t) after))

private def Pump.parikh [DecidableEq α] {A B : g.NT} : Pump g B A → (α → ℕ)
  | .hole => 0
  | .node _ _ _ _ _ (wPre := wPre) (wPost := wPost) _ mid _ =>
    Cslib.Language.parikh wPre + mid.parikh + Cslib.Language.parikh wPost

private def Pump.nonterminals [DecidableEq g.NT] {A B : g.NT} : Pump g B A → Finset g.NT
  | .hole => {B}
  | .node A _ _ _ _ before mid after =>
    insert A (forestNonterminals before ∪ mid.nonterminals ∪ forestNonterminals after)

private def Pump.height {A B : g.NT} : Pump g B A → ℕ
  | .hole => 0
  | .node _ _ _ _ _ before mid after =>
    max (forestHeight before) (max mid.height (forestHeight after)) + 1

private theorem Pump.parikh_plugYield [DecidableEq α] {A B : g.NT}
    (p : Pump g B A) (w : List α) :
    Cslib.Language.parikh (p.plugYield w) = p.parikh + Cslib.Language.parikh w := by
  induction p with
  | hole => simp [plugYield, parikh]
  | node _ _ _ _ _ _ _ _ ih =>
    simp only [plugYield, parikh_append, ih, parikh]
    abel

private theorem Pump.nonterminals_plug [DecidableEq g.NT] {A B : g.NT}
    (p : Pump g B A) {w : List α} (t : ParseTree g (.nonterminal B) w) :
    treeNonterminals (p.plug t) = p.nonterminals ∪ treeNonterminals t := by
  induction p with
  | hole =>
    simpa [plug, plugYield, nonterminals] using
      (Finset.insert_eq_of_mem (root_mem_treeNonterminals t)).symm
  | node _ _ _ _ _ _ _ _ ih =>
    simp only [plug, plugYield, treeNonterminals, forestNonterminals_append, forestNonterminals,
      ih, nonterminals, Finset.insert_union]
    ac_rfl

private theorem Pump.root_mem_nonterminals [DecidableEq g.NT] {A B : g.NT} :
    (p : Pump g B A) → A ∈ p.nonterminals
  | .hole => Finset.mem_singleton_self B
  | .node A _ _ _ _ _ _ _ => Finset.mem_insert_self A _

mutual

/-- Inserting a self-pump `p : Pump g B B` into any tree containing nonterminal `B`. -/
private theorem insert_pump_tree [DecidableEq α] [DecidableEq g.NT] {B : g.NT}
    (p : Pump g B B) :
    {s : Symbol α g.NT} → {w : List α} → (t : ParseTree g s w) → B ∈ treeNonterminals t →
      ∃ (w' : List α) (t' : ParseTree g s w'),
        parikh w' = parikh w + p.parikh ∧
        treeNonterminals t' = treeNonterminals t ∪ p.nonterminals
  | _, _, .leaf _, h => by simp [treeNonterminals] at h
  | _, _, .node hr cs, h => by
    rcases Finset.mem_insert.mp h with rfl | hcs
    · exact ⟨p.plugYield _, p.plug (.node hr cs),
        by rw [p.parikh_plugYield, add_comm],
        by rw [p.nonterminals_plug, Finset.union_comm]⟩
    · obtain ⟨w', cs', hy, hnt⟩ := insert_pump_forest p cs hcs
      exact ⟨w', .node hr cs', hy, by simp [treeNonterminals, hnt, Finset.insert_union]⟩

private theorem insert_pump_forest [DecidableEq α] [DecidableEq g.NT] {B : g.NT}
    (p : Pump g B B) :
    {ss : List (Symbol α g.NT)} → {w : List α} → (fs : ParseForest g ss w) →
      B ∈ forestNonterminals fs →
      ∃ (w' : List α) (fs' : ParseForest g ss w'),
        parikh w' = parikh w + p.parikh ∧
        forestNonterminals fs' = forestNonterminals fs ∪ p.nonterminals
  | _, _, .nil, h => by simp [forestNonterminals] at h
  | _, _, .cons t ts, h => by
    rcases Finset.mem_union.mp h with ht | hts
    · obtain ⟨_, t', hy, hnt⟩ := insert_pump_tree p t ht
      exact ⟨_, .cons t' ts, by simp only [parikh_append, hy]; abel,
        by simp only [forestNonterminals, hnt]; ac_rfl⟩
    · obtain ⟨_, ts', hy, hnt⟩ := insert_pump_forest p ts hts
      exact ⟨_, .cons t ts', by simp only [parikh_append, hy]; abel,
        by simp [forestNonterminals, hnt, Finset.union_assoc]⟩

end

private theorem exists_split_of_height_pos [DecidableEq α] [DecidableEq g.NT] :
    ∀ {ss : List (Symbol α g.NT)} {w : List α} (fs : ParseForest g ss w),
      0 < forestHeight fs →
      ∃ (pre : List (Symbol α g.NT)) (B : g.NT) (post : List (Symbol α g.NT))
        (_ : ss = pre ++ .nonterminal B :: post)
        (wPre wU wPost : List α)
        (before : ParseForest g pre wPre) (u : ParseTree g (.nonterminal B) wU)
        (after : ParseForest g post wPost),
        treeHeight u = forestHeight fs ∧
        forestHeight before ≤ forestHeight fs ∧
        forestHeight after ≤ forestHeight fs ∧
        parikh w = parikh wPre + parikh wU + parikh wPost ∧
        forestNonterminals fs =
          forestNonterminals before ∪ treeNonterminals u ∪ forestNonterminals after ∧
        forestSize fs = forestSize before + treeSize u + forestSize after
  | _, _, .nil, h => by simp [forestHeight] at h
  | _, _, .cons hd tl, h => by
    simp only [forestHeight] at h ⊢
    rcases max_choice (treeHeight hd) (forestHeight tl) with hmax | hmax
    · cases hd with
      | leaf _ =>
        simp only [treeHeight] at h hmax
        omega
      | node hr cs =>
        refine ⟨[], _, _, rfl, [], _, _, .nil, .node hr cs, tl,
          by omega, by simp [forestHeight], by omega, by simp,
          by simp [forestNonterminals], by simp [forestSize]⟩
    · obtain ⟨pre, B, post, rfl, wPre, wU, wPost, before, u, after,
          hu, hbef, haft, hpar, hnt, hsz⟩ :=
        exists_split_of_height_pos tl (by omega)
      refine ⟨_ :: pre, B, post, rfl, _ ++ wPre, wU, wPost, .cons hd before, u, after,
        by omega, by simp only [forestHeight]; omega, by omega,
        by simp only [parikh_append, hpar]; abel,
        by simp [forestNonterminals, hnt, Finset.union_assoc],
        by simp only [forestSize, hsz]; omega⟩

private def HasPump [DecidableEq α] [DecidableEq g.NT] (K : ℕ) {A : g.NT} {w : List α}
    (t : ParseTree g (.nonterminal A) w) : Prop :=
  ∃ (B : g.NT) (p : Pump g B B) (w' : List α) (t' : ParseTree g (.nonterminal A) w'),
    parikh w = parikh w' + p.parikh ∧
    treeNonterminals t' = treeNonterminals t ∧
    p.nonterminals ⊆ treeNonterminals t ∧
    p.height ≤ K * K + 1 ∧
    treeSize t' < treeSize t

private def HasDescendant [DecidableEq α] [DecidableEq g.NT] {A : g.NT} {w : List α}
    (t : ParseTree g (.nonterminal A) w) (c : ℕ) (B : g.NT) : Prop :=
  ∃ (q : Pump g B A) (w' : List α) (u : ParseTree g (.nonterminal B) w'),
    parikh w = q.parikh + parikh w' ∧
    treeNonterminals t = q.nonterminals ∪ treeNonterminals u ∧
    (treeNonterminals u).card = c ∧
    q.height ≤ treeHeight t ∧
    treeSize u ≤ treeSize t

private theorem card_le_sq_of_hasDescendant [DecidableEq α] [DecidableEq g.NT] {K : ℕ}
    {A : g.NT} {w : List α} {t : ParseTree g (.nonterminal A) w}
    (hK : (treeNonterminals t).card ≤ K) {S : Finset (ℕ × g.NT)}
    (hS : ∀ p ∈ S, HasDescendant t p.1 p.2) : S.card ≤ K * K := by
  calc S.card ≤ (Finset.Icc 1 K ×ˢ treeNonterminals t).card :=
        Finset.card_le_card fun ⟨_, B⟩ hp => by
          obtain ⟨_, _, u', _, hqnt, hc, _, _⟩ := hS _ hp
          have hsub := hqnt ▸ Finset.subset_union_right
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
            ⟨hc ▸ Finset.card_pos.mpr ⟨B, root_mem_treeNonterminals u'⟩,
              hc ▸ (Finset.card_le_card hsub).trans hK⟩,
            hsub (root_mem_treeNonterminals u')⟩
    _ ≤ K * K := by simpa [Finset.card_product] using Nat.mul_le_mul_left K hK

/-- Every parse tree with at most `K` nonterminals either admits a bounded-height self-pump whose
excision strictly shrinks the tree while preserving its exact nonterminal set, or has height
bounded by a set of distinct `(subtree-nonterminal-count, root)` pairs along a longest path. -/
private theorem extract_pump_or_descendants [DecidableEq α] [DecidableEq g.NT] {K : ℕ}
    {A : g.NT} {w : List α} (t : ParseTree g (.nonterminal A) w)
    (hK : (treeNonterminals t).card ≤ K) :
    HasPump K t ∨
      ∃ S : Finset (ℕ × g.NT), treeHeight t ≤ S.card ∧
        ∀ p ∈ S, HasDescendant t p.1 p.2 := by
  induction hh : treeHeight t using Nat.strong_induction_on generalizing A w t with
  | _ h ih =>
    rw [← hh]
    cases t with
    | node hr cs =>
      have hA : A ∈ treeNonterminals (ParseTree.node hr cs) := Finset.mem_insert_self A _
      have hself : HasDescendant (ParseTree.node hr cs)
          (treeNonterminals (ParseTree.node hr cs)).card A :=
        ⟨.hole, w, .node hr cs, by simp [Pump.parikh],
          by simp [Pump.nonterminals, Finset.insert_eq_of_mem hA], rfl, Nat.zero_le _, le_rfl⟩
      by_cases h0 : forestHeight cs = 0
      · exact Or.inr ⟨{((treeNonterminals (ParseTree.node hr cs)).card, A)},
          by simp [treeHeight, h0], fun _ hp => Finset.mem_singleton.mp hp ▸ hself⟩
      · obtain ⟨pre, C, post, hss, wPre, wU, wPost, before, u, after,
            hu, hbef, haft, hpar, hnt, hsz⟩ :=
          exists_split_of_height_pos cs (Nat.pos_of_ne_zero h0)
        subst hss
        have hu_sub : treeNonterminals u ⊆ treeNonterminals (ParseTree.node hr cs) :=
          fun _ hx => Finset.mem_insert_of_mem (by simp [hnt, hx])
        have huK : (treeNonterminals u).card ≤ K := (Finset.card_le_card hu_sub).trans hK
        rcases ih (treeHeight u) (by simp only [treeHeight] at hh; omega) u huK rfl with
          ⟨B, p, wU', u', hy, hnt', hsub, hph, hsz'⟩ | ⟨S, hScard, hS⟩
        · exact Or.inl ⟨B, p, _, .node hr (before.append (.cons u' after)),
            by simp only [parikh_append, hpar, hy]; abel,
            by simp [treeNonterminals, forestNonterminals_append, forestNonterminals, hnt, hnt',
              Finset.union_assoc],
            hsub.trans hu_sub, hph,
            by simp only [treeSize, forestSize_append, forestSize, hsz]; omega⟩
        · by_cases hmem : ((treeNonterminals (ParseTree.node hr cs)).card, A) ∈ S
          · have huH : treeHeight u ≤ K * K := hScard.trans (card_le_sq_of_hasDescendant huK hS)
            obtain ⟨q, w', u', hy, hqnt, hucard, hqh, husz⟩ := hS _ hmem
            refine Or.inl ⟨A, .node A pre C post hr before q after, w', u',
              by simp only [Pump.parikh, hpar, hy]; abel,
              Finset.eq_of_subset_of_card_le ((hqnt ▸ Finset.subset_union_right).trans hu_sub)
                hucard.ge,
              ?_, by simp only [Pump.height]; omega, by simp only [treeSize, hsz]; omega⟩
            simp only [Pump.nonterminals, treeNonterminals, hnt]
            exact Finset.insert_subset_insert A (Finset.union_subset_union_left
              (Finset.union_subset_union_right (hqnt ▸ Finset.subset_union_left)))
          · refine Or.inr ⟨insert ((treeNonterminals (ParseTree.node hr cs)).card, A) S,
              by simp only [Finset.card_insert_of_notMem hmem, treeHeight]; omega,
              fun ⟨c, B⟩ hp => ?_⟩
            rcases Finset.mem_insert.mp hp with heq | hp
            · exact heq ▸ hself
            · obtain ⟨q, w', u', hy, hqnt, hucard, hqh, husz⟩ := hS _ hp
              exact ⟨.node A pre C post hr before q after, w', u',
                by simp only [Pump.parikh, hpar, hy]; abel,
                by simp only [treeNonterminals, hnt, hqnt, Pump.nonterminals,
                  Finset.insert_union]; ac_rfl,
                hucard, by simp only [Pump.height, treeHeight]; omega,
                by simp only [treeSize, hsz]; omega⟩

/-! ### Finiteness of Parikh vectors of bounded-height trees and pumps -/

private def treeParikhs [DecidableEq α] (g : ContextFreeGrammar α)
    (s : Symbol α g.NT) (H : ℕ) : Set (α → ℕ) :=
  {v | ∃ (w : List α) (t : ParseTree g s w), treeHeight t ≤ H ∧ parikh w = v}

private def forestParikhs [DecidableEq α] (g : ContextFreeGrammar α)
    (ss : List (Symbol α g.NT)) (H : ℕ) : Set (α → ℕ) :=
  {v | ∃ (w : List α) (fs : ParseForest g ss w), forestHeight fs ≤ H ∧ parikh w = v}

private theorem finite_forestParikhs_of_tree [DecidableEq α] {H : ℕ}
    (ht : ∀ s : Symbol α g.NT, (treeParikhs g s H).Finite) :
    ∀ ss : List (Symbol α g.NT), (forestParikhs g ss H).Finite
  | [] => (finite_singleton 0).subset fun _ ⟨_, fs, _, hv⟩ => by
      cases fs
      exact hv.symm.trans parikh_nil
  | s :: ss => ((ht s).add (finite_forestParikhs_of_tree ht ss)).subset fun _ ⟨_, fs, hh, hv⟩ => by
      cases fs with
      | cons t ts =>
        simp only [forestHeight, max_le_iff] at hh
        rw [← hv, parikh_append]
        exact Set.add_mem_add ⟨_, t, hh.1, rfl⟩ ⟨_, ts, hh.2, rfl⟩

private theorem finite_treeParikhs [DecidableEq α] :
    ∀ (H : ℕ) (s : Symbol α g.NT), (treeParikhs g s H).Finite
  | _, .terminal a => (finite_singleton (parikh [a])).subset fun _ ⟨_, t, _, hv⟩ => by
      cases t
      exact hv.symm
  | 0, .nonterminal _ => finite_empty.subset fun _ ⟨_, t, hh, _⟩ => by
      cases t
      exact Nat.not_succ_le_zero _ hh
  | H + 1, .nonterminal _ =>
    (g.rules.finite_toSet.biUnion fun r _ =>
      finite_forestParikhs_of_tree (finite_treeParikhs H) r.output).subset fun _ ⟨_, t, hh, hv⟩ =>
      by
      cases t with
      | node hr cs => exact mem_biUnion hr ⟨_, cs, Nat.le_of_succ_le_succ hh, hv⟩

private def pumpParikhs [DecidableEq α] (g : ContextFreeGrammar α)
    (B A : g.NT) (H : ℕ) : Set (α → ℕ) :=
  {v | ∃ p : Pump g B A, p.height ≤ H ∧ p.parikh = v}

private theorem finite_pumpParikhs [DecidableEq α] (B : g.NT) :
    ∀ (H : ℕ) (A : g.NT), (pumpParikhs g B A H).Finite
  | 0, _ => (finite_singleton 0).subset fun _ ⟨p, hh, hv⟩ => by
      cases p with
      | hole => exact hv.symm
      | node => exact absurd hh (Nat.not_succ_le_zero _)
  | H + 1, _ => by
    refine ((g.rules.finite_toSet.biUnion fun r _ => finite_iUnion fun i : Fin r.output.length =>
      show (match r.output[i] with
        | .terminal _ => ∅
        | .nonterminal C =>
          forestParikhs g (r.output.take i) H + pumpParikhs g B C H +
            forestParikhs g (r.output.drop (i + 1)) H).Finite by
        cases r.output[i] with
        | terminal _ => exact finite_empty
        | nonterminal C =>
          exact ((finite_forestParikhs_of_tree (finite_treeParikhs H) _).add
            (finite_pumpParikhs B H C)).add
            (finite_forestParikhs_of_tree (finite_treeParikhs H) _)).insert 0).subset ?_
    rintro _ ⟨p, hh, rfl⟩
    cases p with
    | hole => exact mem_insert 0 _
    | node A pre C post hr before mid after =>
      refine mem_insert_of_mem _ (mem_biUnion hr (mem_iUnion.mpr ⟨⟨pre.length, by simp⟩, ?_⟩))
      simp only [Pump.height] at hh
      have hdrop : (pre ++ .nonterminal C :: post).drop (pre.length + 1) = post := by simp
      simp only [Fin.getElem_fin, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero, List.take_left', hdrop, Pump.parikh]
      exact Set.add_mem_add (Set.add_mem_add ⟨_, before, by omega, rfl⟩ ⟨mid, by omega, rfl⟩)
        ⟨_, after, by omega, rfl⟩

/-! ### Stratum decomposition for a fixed nonterminal set `U` -/

private theorem isSemilinearSet_stratum [DecidableEq α] [DecidableEq g.NT]
    (U : Finset g.NT) :
    IsSemilinearSet
      {v : α → ℕ | ∃ (w : List α) (t : ParseTree g (.nonterminal g.initial) w),
        treeNonterminals t = U ∧ parikh w = v} := by
  let K := U.card
  let H := K * K
  let base : Set (α → ℕ) :=
    {v | ∃ (w : List α) (t : ParseTree g (.nonterminal g.initial) w),
      treeNonterminals t = U ∧ treeHeight t ≤ H ∧ parikh w = v}
  let periods : Set (α → ℕ) :=
    {v | ∃ A ∈ U, ∃ p : Pump g A A,
      p.nonterminals ⊆ U ∧ p.height ≤ H + 1 ∧ p.parikh = v}
  have hbase_fin : base.Finite :=
    (finite_treeParikhs H (.nonterminal g.initial)).subset fun _ ⟨w, t, _, hh, hv⟩ => ⟨w, t, hh, hv⟩
  have hper_fin : periods.Finite :=
    (U.finite_toSet.biUnion fun A _ => finite_pumpParikhs A (H + 1) A).subset
      fun _ ⟨A, hA, p, _, hh, hp⟩ => mem_biUnion hA ⟨p, hh, hp⟩
  convert IsSemilinearSet.biUnion hbase_fin fun b _ =>
    IsLinearSet.isSemilinearSet ⟨b, periods, hper_fin, rfl⟩ using 1
  ext v
  simp only [mem_ofPred_eq, mem_iUnion, mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
  constructor
  · rintro ⟨w, t, hU, rfl⟩
    induction hn : treeSize t using Nat.strong_induction_on generalizing w t with
    | _ n ih =>
      by_cases hh : treeHeight t ≤ H
      · exact ⟨parikh w, ⟨w, t, hU, hh, rfl⟩, 0, zero_mem _, add_zero _⟩
      · have hK : (treeNonterminals t).card ≤ K := by simp [K, hU]
        obtain ⟨B, p, w', t', hy, hnt, hsub, hph, hsz⟩ :=
          (extract_pump_or_descendants t hK).resolve_right fun ⟨_, hScard, hS⟩ =>
            hh (hScard.trans (card_le_sq_of_hasDescendant hK hS))
        obtain ⟨b, hb, q, hq, hbq⟩ := ih (treeSize t') (hn ▸ hsz) w' t' (hnt.trans hU) rfl
        exact ⟨b, hb, q + p.parikh, add_mem hq (AddSubmonoid.subset_closure
          ⟨B, hU ▸ hsub p.root_mem_nonterminals, p, hU ▸ hsub, hph, rfl⟩),
          by rw [hy, ← hbq, add_assoc]⟩
  · rintro ⟨_, ⟨w₀, t₀, ht₀U, -, rfl⟩, q, hq, rfl⟩
    revert w₀ t₀
    induction hq using AddSubmonoid.closure_induction with
    | mem _ hw =>
      rintro w t ht
      obtain ⟨A, hA, p, hpU, -, rfl⟩ := hw
      obtain ⟨w', t', hy, hnt⟩ := insert_pump_tree p t (ht.symm ▸ hA)
      exact ⟨w', t', by rw [hnt, ht, Finset.union_eq_left.mpr hpU], hy⟩
    | zero => exact fun w t ht => ⟨w, t, ht, by simp⟩
    | add _ _ _ _ ihx ihy =>
      rintro w t ht
      obtain ⟨w₁, t₁, ht₁, hy₁⟩ := ihx w t ht
      obtain ⟨w₂, t₂, ht₂, hy₂⟩ := ihy w₁ t₁ ht₁
      exact ⟨w₂, t₂, ht₂, by rw [hy₂, hy₁, add_assoc]⟩

end ParseTreePumping

/-- **Parikh's theorem** [Parikh1966], [AutebertBerstelBoasson1997, Section 2.4, Theorem 2.6]:
the Parikh image of every context-free language is a semilinear set.

Because a Mathlib `ContextFreeGrammar` has finitely many rules, every word in its language uses
only letters occurring in those rules, so the conclusion holds over an arbitrary alphabet `α`
without assuming `Finite α`. -/
theorem IsContextFree.isSemilinearSet_parikh [DecidableEq α] {L : Language α}
    (h : L.IsContextFree) : IsSemilinearSet (parikh '' L) := by
  classical
  obtain ⟨g, rfl⟩ := h
  convert IsSemilinearSet.biUnion_finset
    fun U (_ : U ∈ (g.rules.image ContextFreeRule.input).powerset) =>
      isSemilinearSet_stratum U using 1
  ext v
  simp only [mem_iUnion, Finset.mem_powerset, mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, hv⟩ =>
    let ⟨t⟩ := ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mpr hw
    ⟨treeNonterminals t, treeNonterminals_subset_inputs t, w, t, rfl, hv⟩,
    fun ⟨_, _, w, t, _, hv⟩ =>
    ⟨w, ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mp ⟨t⟩, hv⟩⟩

/-- **Parikh's theorem (letter-equivalence form)** [Parikh1966],
[AutebertBerstelBoasson1997, Section 2.4, Theorem 2.6]: every context-free language has the same
Parikh image as some regular language. -/
theorem IsContextFree.exists_isRegular_parikh_eq [DecidableEq α] {L : Language α}
    (h : L.IsContextFree) :
    ∃ R : Language α, R.IsRegular ∧ parikh '' R = parikh '' L :=
  exists_regular_parikh_eq_of_isSemilinearSet (IsContextFree.isSemilinearSet_parikh h)
    (Set.image_subset_range _ _)

end ContextFree

/-! ### Boundary and non-vacuity checks -/

section Examples

-- Non-vacuity and infinite-alphabet witness: the non-regular context-free language `{0^n 1^n}`
-- over `ℕ` generated by `S → 0 S 1 | ε` has a semilinear Parikh image matched by a regular
-- language, confirming `Finite α` is not required for context-free Parikh theorems.
private example :
    let g : ContextFreeGrammar ℕ :=
      { NT := Unit
        initial := ()
        rules := {⟨(), [.terminal 0, .nonterminal (), .terminal 1]⟩, ⟨(), []⟩} }
    IsSemilinearSet (parikh '' g.language) ∧
    (∃ R : Language ℕ, R.IsRegular ∧ parikh '' R = parikh '' g.language) ∧
    [0, 1] ∈ g.language ∧ [] ∈ g.language := by
  intro g
  have htNil : ContextFreeGrammar.ParseTree g (.nonterminal ()) [] :=
    .node (by simp [g]) .nil
  have ht01 : ContextFreeGrammar.ParseTree g (.nonterminal ()) [0, 1] :=
    .node (by simp [g]) (.cons (.leaf 0) (.cons htNil (.cons (.leaf 1) .nil)))
  exact ⟨IsContextFree.isSemilinearSet_parikh ⟨g, rfl⟩,
    IsContextFree.exists_isRegular_parikh_eq ⟨g, rfl⟩,
    ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mp ⟨ht01⟩,
    ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mp ⟨htNil⟩⟩

end Examples

end Cslib.Language
