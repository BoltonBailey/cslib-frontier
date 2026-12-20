/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.TreeKEval.Engine

/-!
# Soundness of `TreeKEval` for `DMFrege` and canonical Hilbert `Frege`

Parametric refutation-size lower bounds driven by `TreeKEval` constructions for unbounded-fan-in
De Morgan `AC⁰`-Frege (`DMFrege`) and canonical bounded-alternation-depth Hilbert `Frege` via
`Formula.toDM` and `IsAxiom.exists_schema`.

## Main results

* `Cslib.Logic.PL.Frege.two_pow_le_dmProofSize_of_treeKEval`: parametric `DMFrege` symbol-size
  lower bound from a `TreeKEval` builder.
* `Cslib.Logic.PL.Frege.two_pow_le_fregeProofSize_of_treeKEval`: parametric Hilbert `Frege`
  symbol-size lower bound from a `TreeKEval` builder.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
-/

public section

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL.PHP
open scoped Cslib.Logic.PL.PHP.DMFormula

/-! ### Private negation- and child-closed subformula closures -/

private theorem mem_disjuncts_mkOr_pair {V : Type*} {x y g : DMFormula V}
    (hx : x.IsNormal) (hy : y.IsNormal) :
    (g ∈ (DMFormula.mkOr [x, y]).disjuncts → g ∈ x.disjuncts ∨ g ∈ y.disjuncts) ∧
    (g ∈ (DMFormula.mkOr [x, y]).neg.disjuncts →
      g = (DMFormula.mkOr [x, y]).neg ∨ g ∈ x.neg.disjuncts ∨ g ∈ y.neg.disjuncts) := by
  refine ⟨fun hg => by
      simpa [DMFormula.disjuncts_mkOr_of_isNormal (fs := [x, y]) (by grind),
        DMFormula.flattenOr] using hg, ?_⟩
  unfold DMFormula.mkOr
  split
  · rename_i z hfl
    rcases DMFormula.IsNormal.eq_of_flattenOr_pair_eq_singleton hx hy hfl with rfl | rfl <;> grind
  · exact fun hg => Or.inl (by simpa [DMFormula.disjuncts] using hg)

section Closure

variable {V : Type*} [DecidableEq (DMFormula V)]

private def insertPair (f : DMFormula V) (S : Finset (DMFormula V)) : Finset (DMFormula V) :=
  insert f (insert f.neg S)

@[local simp] private theorem mem_insertPair {f x : DMFormula V} {S : Finset (DMFormula V)} :
    x ∈ insertPair f S ↔ x = f ∨ x = f.neg ∨ x ∈ S := by
  simp [insertPair]

private theorem card_filter_insertPair_le (f : DMFormula V) (S : Finset (DMFormula V)) :
    ((insertPair f S).filter DMFormula.IsNonemptyOr).card ≤
      1 + (S.filter DMFormula.IsNonemptyOr).card := by
  have hnotBoth : ¬ (f.IsNonemptyOr ∧ f.neg.IsNonemptyOr) := by
    cases f with
    | or fs => cases fs <;> simp [DMFormula.IsNonemptyOr]
    | lit _ _ | and _ => simp [DMFormula.IsNonemptyOr]
  simp only [insertPair, Finset.filter_insert]
  split_ifs <;> grind [Finset.card_insert_le]

private theorem card_filter_biUnion_toFinset_le {α : Type*} [DecidableEq α]
    (cl : α → Finset (DMFormula V)) (sz : α → ℕ) {L : List α}
    (hcl : ∀ a ∈ L, ((cl a).filter DMFormula.IsNonemptyOr).card ≤ sz a) :
    ((L.toFinset.biUnion cl).filter DMFormula.IsNonemptyOr).card ≤ (L.map sz).sum := by
  rw [Finset.filter_biUnion]
  refine Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun a ha => hcl a (List.mem_toFinset.mp ha)).trans ?_
  rw [← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup L)]
  exact ((List.dedup_sublist L).map sz).sum_le_sum fun _ _ => Nat.zero_le _

private def dmChildren : DMFormula V → List (DMFormula V)
  | .lit _ _ => []
  | .or fs | .and fs => fs

private def dmClosureSet : DMFormula V → Finset (DMFormula V)
  | .lit v pos => insertPair (.lit v pos) ∅
  | .or fs => insertPair (.or fs) (fs.attach.toFinset.biUnion fun ⟨g, _⟩ => dmClosureSet g)
  | .and fs => insertPair (.and fs) (fs.attach.toFinset.biUnion fun ⟨g, _⟩ => dmClosureSet g)

private theorem dmClosureSet_eq (f : DMFormula V) :
    dmClosureSet f = insertPair f ((dmChildren f).toFinset.biUnion dmClosureSet) := by
  cases f <;> ext x <;> simp [dmClosureSet, dmChildren]

private theorem self_mem_dmClosureSet (f : DMFormula V) : f ∈ dmClosureSet f := by
  rw [dmClosureSet_eq]
  simp

private theorem neg_mem_dmClosureSet {f x : DMFormula V} (hx : x ∈ dmClosureSet f) :
    x.neg ∈ dmClosureSet f := by
  induction f using DMFormula.ind <;> rw [dmClosureSet_eq] at hx ⊢ <;>
    simp only [dmChildren, mem_insertPair, Finset.mem_biUnion, List.mem_toFinset,
      List.not_mem_nil] at hx ⊢ <;>
    grind [DMFormula.neg_neg]

private theorem child_mem_dmClosureSet {f g : DMFormula V} {fs : List (DMFormula V)}
    (hf : DMFormula.or fs ∈ dmClosureSet f) (hg : g ∈ fs) : g ∈ dmClosureSet f := by
  induction f using DMFormula.ind <;> rw [dmClosureSet_eq] at hf ⊢ <;>
    simp only [dmChildren, mem_insertPair, Finset.mem_biUnion, List.mem_toFinset,
      List.not_mem_nil, DMFormula.neg_lit, DMFormula.neg_or, DMFormula.neg_and] at hf ⊢ <;>
    grind [self_mem_dmClosureSet, neg_mem_dmClosureSet]

private theorem depth_le_of_mem_dmClosureSet {f x : DMFormula V} (hx : x ∈ dmClosureSet f) :
    x.depth ≤ f.depth := by
  have hand {g : DMFormula V} {fs : List (DMFormula V)} (hg : g ∈ fs) :
      g.depth < (DMFormula.and fs).depth := by
    simpa [← DMFormula.neg_and] using
      DMFormula.depth_lt_of_mem_or (List.mem_map_of_mem (f := DMFormula.neg) hg)
  induction f using DMFormula.ind <;> rw [dmClosureSet_eq] at hx <;>
    simp only [dmChildren, mem_insertPair, Finset.mem_biUnion, List.mem_toFinset,
      List.not_mem_nil] at hx <;>
    grind

private theorem card_filter_isNonemptyOr_dmClosureSet_le (f : DMFormula V) :
    ((dmClosureSet f).filter DMFormula.IsNonemptyOr).card ≤ f.subSize := by
  induction f using DMFormula.ind with
  | lit v pos => simpa [dmClosureSet] using card_filter_insertPair_le (.lit v pos) ∅
  | or _ ih | and _ ih =>
    rw [dmClosureSet_eq]
    exact (card_filter_insertPair_le _ _).trans <| by
      simpa [dmChildren] using Nat.add_le_add_left
        (card_filter_biUnion_toFinset_le dmClosureSet DMFormula.subSize ih) 1

private def formClosure : Formula V → Finset (DMFormula V)
  | .atom v => insertPair (Formula.toDM (.atom v)) ∅
  | .falsum => insertPair (Formula.toDM .falsum) ∅
  | .and a b => insertPair (Formula.toDM (.and a b)) (formClosure a ∪ formClosure b)
  | .or a b => insertPair (Formula.toDM (.or a b)) (formClosure a ∪ formClosure b)
  | .imp a b => insertPair (Formula.toDM (.imp a b)) (formClosure a ∪ formClosure b)

private theorem toDM_mem_formClosure (φ : Formula V) : Formula.toDM φ ∈ formClosure φ := by
  cases φ <;> simp [formClosure]

private theorem neg_mem_formClosure {φ : Formula V} {x : DMFormula V} (hx : x ∈ formClosure φ) :
    x.neg ∈ formClosure φ := by
  induction φ <;>
    simp only [formClosure, mem_insertPair, Finset.mem_union, Finset.notMem_empty] at hx ⊢ <;>
    grind [DMFormula.neg_neg]

private theorem mem_formClosure_of_mem_disjuncts {φ : Formula V} {g : DMFormula V}
    (h : g ∈ (Formula.toDM φ).disjuncts ∨ g ∈ (Formula.toDM φ).neg.disjuncts) :
    g ∈ formClosure φ := by
  induction φ with
  | atom _ | falsum =>
    simp only [formClosure, Formula.toDM, DMFormula.neg_lit, DMFormula.neg_or, List.map_nil,
      DMFormula.disjuncts, List.mem_singleton, List.not_mem_nil, false_or, mem_insertPair] at h ⊢
    grind
  | or a b iha ihb | imp a b iha ihb | and a b iha ihb =>
    have ha := Formula.isNormal_toDM a
    have hb := Formula.isNormal_toDM b
    have h1 := mem_disjuncts_mkOr_pair (g := g) ha hb
    have h2 := mem_disjuncts_mkOr_pair (g := g) ha.neg hb
    have h3 := mem_disjuncts_mkOr_pair (g := g) ha.neg hb.neg
    simp only [formClosure, Formula.toDM, DMFormula.mkImp, DMFormula.mkAnd, List.map_cons,
      List.map_nil, DMFormula.neg_neg, mem_insertPair, Finset.mem_union] at h h1 h2 h3 ⊢
    grind

private theorem child_mem_formClosure {φ : Formula V} {fs : List (DMFormula V)} {g : DMFormula V}
    (hfs : DMFormula.or fs ∈ formClosure φ) (hg : g ∈ fs) : g ∈ formClosure φ := by
  induction φ with
  | atom _ | falsum =>
    simp only [formClosure, mem_insertPair, Finset.notMem_empty, or_false] at hfs
    exact mem_formClosure_of_mem_disjuncts (by grind [DMFormula.disjuncts])
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [formClosure, mem_insertPair, Finset.mem_union] at hfs
    rcases hfs with h | h | h
    · exact mem_formClosure_of_mem_disjuncts (Or.inl (h ▸ hg))
    · exact mem_formClosure_of_mem_disjuncts (Or.inr (h ▸ hg))
    · simp [formClosure, h.imp iha ihb]

private theorem depth_le_altDepth_of_mem_formClosure {φ : Formula V} {x : DMFormula V}
    (hx : x ∈ formClosure φ) : x.depth ≤ Formula.altDepth φ := by
  induction φ with
  | atom _ | falsum =>
    simp only [formClosure, Formula.altDepth, mem_insertPair, Finset.notMem_empty, or_false] at hx ⊢
    grind
  | or a b iha ihb | imp a b iha ihb | and a b iha ihb =>
    have hpair {u v : DMFormula V} (hu : u.IsNormal) (hv : v.IsNormal) :
        u.depth ≤ (DMFormula.mkOr [u, v]).depth ∧ v.depth ≤ (DMFormula.mkOr [u, v]).depth :=
      ⟨DMFormula.depth_le_mkOr hu List.mem_cons_self,
        DMFormula.depth_le_mkOr hv (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have ha := Formula.isNormal_toDM a
    have hb := Formula.isNormal_toDM b
    have h1 := hpair ha hb
    have h2 := hpair ha.neg hb
    have h3 := hpair ha.neg hb.neg
    simp only [formClosure, Formula.altDepth, Formula.toDM, DMFormula.mkImp, DMFormula.mkAnd,
      List.map_cons, List.map_nil, DMFormula.depth_neg, mem_insertPair, Finset.mem_union]
      at hx h1 h2 h3 iha ihb ⊢
    rcases hx with rfl | rfl | h | h
    · simp
    · simp
    · exact (iha h).trans (by omega)
    · exact (ihb h).trans (by omega)

private theorem card_filter_isNonemptyOr_formClosure_le (φ : Formula V) :
    ((formClosure φ).filter DMFormula.IsNonemptyOr).card ≤ φ.size := by
  induction φ with
  | atom _ | falsum =>
    simpa [formClosure, Proposition.size] using card_filter_insertPair_le _ ∅
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    refine (card_filter_insertPair_le _ _).trans ?_
    have := Finset.card_union_le ((formClosure a).filter DMFormula.IsNonemptyOr)
      ((formClosure b).filter DMFormula.IsNonemptyOr)
    simp only [Finset.filter_union, Proposition.size]
    omega

private theorem closure_biUnion_spec {α : Type*} [DecidableEq α]
    (cl : α → Finset (DMFormula V)) (sz dep : α → ℕ) {d s : ℕ} {L : List α}
    (hneg : ∀ {a x}, x ∈ cl a → x.neg ∈ cl a)
    (hchild : ∀ {a fs x}, DMFormula.or fs ∈ cl a → x ∈ fs → x ∈ cl a)
    (hdep : ∀ {a x}, x ∈ cl a → x.depth ≤ dep a)
    (hcl : ∀ a, ((cl a).filter DMFormula.IsNonemptyOr).card ≤ sz a)
    (hdepth : ∀ a ∈ L, dep a ≤ d) (hlt : (L.map sz).sum < 2 ^ s) :
    let 𝒮 := L.toFinset.biUnion cl
    (∀ f ∈ 𝒮, f.neg ∈ 𝒮) ∧
    (∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮) ∧
    (∀ f ∈ 𝒮, f.depth ≤ d) ∧
    (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s :=
  ⟨by grind, by grind, by grind [List.mem_toFinset],
    (card_filter_biUnion_toFinset_le cl sz fun a _ => hcl a).trans_lt hlt⟩

end Closure

/-! ### Leaf extension and local validity helpers for `TreeKEval` -/

private structure ClosedEval {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) : Prop where
  free : 32 * s ≤ S.freeCount E.ρ
  neg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮
  child : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮
  dep : ∀ f ∈ 𝒮, f.depth ≤ d

section EvalHelpers

variable {V R T : Type*} {S : TreeSystem R T} {s d : ℕ} {𝒮 : Finset (DMFormula V)}
  {E : TreeKEval S s 𝒮 d}

private theorem ClosedEval.evalOrIff (hE : ClosedEval E) {fs : List (DMFormula V)}
    (hS : .or fs ∈ 𝒮) {τ : R} (hτρ : S.extendsRel τ E.ρ) {b : Bool}
    (hleaf : S.leaves τ (E.tree (.or fs)) = [(τ, b)]) :
    b = true ↔ ∃ x ∈ fs, S.leaves τ (E.tree x) = [(τ, true)] :=
  E.evalOrIff _ hS (hE.dep _ hS) fs rfl τ hτρ b hleaf

private theorem extendByTree {π : R} {t : T} (hht : S.height t ≤ S.freeCount π) :
    ∃ τ b, S.extendsRel τ π ∧ S.freeCount π - S.height t ≤ S.freeCount τ ∧
      S.leaves τ t = [(τ, b)] := by
  obtain ⟨τ, b, hmem⟩ := S.exists_mem_leaves_of_height_le hht
  obtain ⟨hExt, hfree⟩ := S.extends_and_free_sub_le hmem
  exact ⟨τ, b, hExt, hfree, S.leaves_of_extends_mem_leaves hmem (S.extends_refl τ)⟩

private theorem extendByList (E : TreeKEval S s 𝒮 d) {π : R} {fs : List (DMFormula V)}
    (hfs : ∀ f ∈ fs, f ∈ 𝒮 ∧ f.depth ≤ d) (hfree : fs.length * (2 * s) ≤ S.freeCount π) :
    ∃ τ, S.extendsRel τ π ∧ S.freeCount π - fs.length * (2 * s) ≤ S.freeCount τ ∧
      ∀ f ∈ fs, ∃ b, S.leaves τ (E.tree f) = [(τ, b)] := by
  induction fs generalizing π with
  | nil => exact ⟨π, S.extends_refl π, by simp, by simp⟩
  | cons a l ih =>
    have := E.heightLt a (hfs a List.mem_cons_self).1 (hfs a List.mem_cons_self).2
    simp only [List.length_cons, Nat.add_mul, one_mul] at hfree ⊢
    obtain ⟨π₁, ba, hExt₁, hfree₁, hleaf₁⟩ :=
      extendByTree (S := S) (π := π) (t := E.tree a) (by omega)
    obtain ⟨τ, hExt₂, hfree₂, hdec⟩ := ih (π := π₁) (by grind) (by omega)
    exact ⟨τ, S.extends_trans hExt₂ hExt₁, by omega, fun f hf =>
      (List.mem_cons.mp hf).elim
        (fun h => h ▸ ⟨ba, S.leaves_of_extends_mem_leaves (hleaf₁ ▸ List.mem_cons_self) hExt₂⟩)
        (hdec f)⟩

private theorem extendFromLeaf (hE : ClosedEval E) {f : DMFormula V} (hfS : f ∈ 𝒮)
    {π : R} {b : Bool} (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f))
    (fs : List (DMFormula V)) (hlen : fs.length ≤ 14) (hfs : ∀ g ∈ fs, g ∈ 𝒮) :
    ∃ τ : R, S.extendsRel τ π ∧ S.extendsRel τ E.ρ ∧
      (15 - fs.length) * (2 * s) ≤ S.freeCount τ ∧
      S.leaves τ (E.tree f) = [(τ, b)] ∧
      ∀ g ∈ fs, ∃ bg, S.leaves τ (E.tree g) = [(τ, bg)] := by
  obtain ⟨hπExt, hπfree⟩ := S.extends_and_free_sub_le hleaf
  have hht := E.heightLt f hfS (hE.dep _ hfS)
  have hfree := hE.free
  obtain ⟨τ, hτρ, hτfree, hdec⟩ := extendByList E (π := π)
    (fun g hg => ⟨hfs g hg, hE.dep _ (hfs g hg)⟩)
    ((Nat.mul_le_mul_right (2 * s) (by omega)).trans (by omega))
  exact ⟨τ, hτρ, S.extends_trans hτρ hπExt, by
      rw [Nat.sub_mul]
      omega,
    S.leaves_of_extends_mem_leaves hleaf hτρ, hdec⟩

private theorem extendFromLeaf1 (hE : ClosedEval E) {f g : DMFormula V} (hfS : f ∈ 𝒮) (hgS : g ∈ 𝒮)
    {π : R} {b : Bool} (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) :
    ∃ τ bg, S.extendsRel τ π ∧ S.extendsRel τ E.ρ ∧ 28 * s ≤ S.freeCount τ ∧
      S.leaves τ (E.tree f) = [(τ, b)] ∧ S.leaves τ (E.tree g) = [(τ, bg)] := by
  obtain ⟨τ, hτπ, hτρ, hτf, hdet, hdec⟩ := extendFromLeaf hE hfS hleaf [g] (by simp) (by grind)
  obtain ⟨bg, hbg⟩ := hdec g List.mem_cons_self
  exact ⟨τ, bg, hτπ, hτρ, by grind, hdet, hbg⟩

private theorem extendFromLeaf2 (hE : ClosedEval E) {f g₁ g₂ : DMFormula V}
    (hfS : f ∈ 𝒮) (hg₁S : g₁ ∈ 𝒮) (hg₂S : g₂ ∈ 𝒮) {π : R} {b : Bool}
    (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) :
    ∃ τ b₁ b₂, S.extendsRel τ E.ρ ∧ S.leaves τ (E.tree f) = [(τ, b)] ∧
      S.leaves τ (E.tree g₁) = [(τ, b₁)] ∧ S.leaves τ (E.tree g₂) = [(τ, b₂)] := by
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ := extendFromLeaf hE hfS hleaf [g₁, g₂] (by simp) (by grind)
  obtain ⟨b₁, hb₁⟩ := hdec g₁ (by simp)
  obtain ⟨b₂, hb₂⟩ := hdec g₂ (by simp)
  exact ⟨τ, b₁, b₂, hτρ, hdet, hb₁, hb₂⟩

private theorem eval_eq_true_of_isValid {f : DMFormula V} (hval : S.IsValid E.ρ (E.tree f))
    {τ : R} (hτρ : S.extendsRel τ E.ρ) {b : Bool} (hleaf : S.leaves τ (E.tree f) = [(τ, b)]) :
    b = true :=
  (hval.mono hτρ) τ b (hleaf ▸ List.mem_cons_self)

private theorem exists_true_child_of_isValid (hE : ClosedEval E) {fs : List (DMFormula V)}
    (hS : .or fs ∈ 𝒮) (hval : S.IsValid E.ρ (E.tree (.or fs))) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {b : Bool} (hleaf : S.leaves τ (E.tree (.or fs)) = [(τ, b)]) :
    ∃ x ∈ fs, S.leaves τ (E.tree x) = [(τ, true)] :=
  (hE.evalOrIff hS hτρ hleaf).mp (eval_eq_true_of_isValid hval hτρ hleaf)

private theorem eval_neg_iff {τ : R} {f : DMFormula V} {b : Bool}
    (h : S.leaves τ (E.tree f) = [(τ, b)]) : S.leaves τ (E.tree f.neg) = [(τ, !b)] := by
  simp [E.treeNeg, S.leaves_neg, h]

private theorem eval_mkOr_two (hE : ClosedEval E) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮)
    (hZS : DMFormula.mkOr [X, Y] ∈ 𝒮) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {bX bY bZ : Bool} (hX : S.leaves τ (E.tree X) = [(τ, bX)])
    (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkOr [X, Y])) = [(τ, bZ)]) :
    bZ = (bX || bY) := by
  have hdisj : (DMFormula.mkOr [X, Y]).disjuncts = X.disjuncts ++ Y.disjuncts := by
    simp [DMFormula.disjuncts_mkOr_of_isNormal (fs := [X, Y]) (by grind), DMFormula.flattenOr]
  rw [Bool.eq_iff_iff, Bool.or_eq_true, E.eval_disjuncts_iff hZS (hE.dep _ hZS) hτρ hZ, hdisj,
    E.eval_disjuncts_iff hXS (hE.dep _ hXS) hτρ hX, E.eval_disjuncts_iff hYS (hE.dep _ hYS) hτρ hY]
  grind

private theorem eval_mkImp (hE : ClosedEval E) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮)
    (hZS : DMFormula.mkImp X Y ∈ 𝒮) {τ : R} (hτρ : S.extendsRel τ E.ρ) {bX bY bZ : Bool}
    (hX : S.leaves τ (E.tree X) = [(τ, bX)]) (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkImp X Y)) = [(τ, bZ)]) :
    bZ = (!bX || bY) :=
  eval_mkOr_two hE hXn.neg hYn (hE.neg X hXS) hYS hZS hτρ (eval_neg_iff hX) hY hZ

private theorem eval_mkAnd_two (hE : ClosedEval E) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮)
    (hZS : DMFormula.mkAnd [X, Y] ∈ 𝒮) {τ : R} (hτρ : S.extendsRel τ E.ρ) {bX bY bZ : Bool}
    (hX : S.leaves τ (E.tree X) = [(τ, bX)]) (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkAnd [X, Y])) = [(τ, bZ)]) :
    bZ = (bX && bY) := by
  have := eval_mkOr_two hE hXn.neg hYn.neg (hE.neg X hXS) (hE.neg Y hYS)
    (by simpa [DMFormula.mkAnd] using hE.neg _ hZS) hτρ (eval_neg_iff hX) (eval_neg_iff hY)
    (by simpa [DMFormula.mkAnd] using eval_neg_iff hZ)
  grind

private theorem isValid_orMerge (hE : ClosedEval E) {fs₁ fs₂ fs₃ : List (DMFormula V)}
    (hconclS : DMFormula.or (fs₁ ++ fs₂ ++ fs₃) ∈ 𝒮)
    (hpremS : DMFormula.or (fs₁ ++ [.or fs₂] ++ fs₃) ∈ 𝒮)
    (hpremVal : S.IsValid E.ρ (E.tree (.or (fs₁ ++ [.or fs₂] ++ fs₃)))) :
    S.IsValid E.ρ (E.tree (.or (fs₁ ++ fs₂ ++ fs₃))) := by
  intro π b hleaf
  obtain ⟨τ, bp, -, hτρ, -, hdet, hbp⟩ := extendFromLeaf1 hE hconclS hpremS hleaf
  obtain ⟨x, hx, hxleaf⟩ := exists_true_child_of_isValid hE hpremS hpremVal hτρ hbp
  refine (hE.evalOrIff hconclS hτρ hdet).mpr ?_
  by_cases hx2 : x = .or fs₂
  · obtain ⟨y, hy, hyleaf⟩ :=
      (hE.evalOrIff (hE.child _ hpremS _ (by simp)) hτρ (hx2 ▸ hxleaf)).mp rfl
    exact ⟨y, by grind, hyleaf⟩
  · exact ⟨x, by grind, hxleaf⟩

private theorem isValid_orUnmerge (hE : ClosedEval E) {fs₁ fs₂ fs₃ : List (DMFormula V)}
    (hconclS : DMFormula.or (fs₁ ++ [.or fs₂] ++ fs₃) ∈ 𝒮)
    (hpremS : DMFormula.or (fs₁ ++ fs₂ ++ fs₃) ∈ 𝒮)
    (hpremVal : S.IsValid E.ρ (E.tree (.or (fs₁ ++ fs₂ ++ fs₃)))) :
    S.IsValid E.ρ (E.tree (.or (fs₁ ++ [.or fs₂] ++ fs₃))) := by
  intro π b hleaf
  have hfs₂S := hE.child _ hconclS (.or fs₂) (by simp)
  obtain ⟨τ, bp, b2, hτρ, hdet, hbp, hb2⟩ := extendFromLeaf2 hE hconclS hpremS hfs₂S hleaf
  obtain ⟨x, hx, hxleaf⟩ := exists_true_child_of_isValid hE hpremS hpremVal hτρ hbp
  refine (hE.evalOrIff hconclS hτρ hdet).mpr ?_
  by_cases h2 : x ∈ fs₂
  · exact ⟨.or fs₂, by simp, (hE.evalOrIff hfs₂S hτρ hb2).mpr ⟨x, h2, hxleaf⟩ ▸ hb2⟩
  · exact ⟨x, by grind, hxleaf⟩

private theorem isValid_andIntro (hE : ClosedEval E) {fs gs : List (DMFormula V)}
    (hconclS : DMFormula.or (.and gs :: fs) ∈ 𝒮)
    (hpremS : ∀ g ∈ gs, DMFormula.or (g :: fs) ∈ 𝒮)
    (hpremVal : ∀ g ∈ gs, S.IsValid E.ρ (E.tree (.or (g :: fs)))) :
    S.IsValid E.ρ (E.tree (.or (.and gs :: fs))) := by
  intro π b hleaf
  have handS := hE.child _ hconclS (.and gs) List.mem_cons_self
  obtain ⟨τ, ba, hτπ, hτρ, hτfree, hdet, hba⟩ := extendFromLeaf1 hE hconclS handS hleaf
  cases ba with
  | true => exact (hE.evalOrIff hconclS hτρ hdet).mpr ⟨.and gs, List.mem_cons_self, hba⟩
  | false =>
    obtain ⟨_, hgn, hgnleaf⟩ := (hE.evalOrIff (DMFormula.neg_and gs ▸ hE.neg _ handS) hτρ
      (DMFormula.neg_and gs ▸ eval_neg_iff hba)).mp rfl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgn
    have := E.heightLt _ (hpremS g hg) (hE.dep _ (hpremS g hg))
    obtain ⟨τ', bp, hτ'τ, -, hbp⟩ :=
      extendByTree (S := S) (π := τ) (t := E.tree (.or (g :: fs))) (by omega)
    obtain ⟨x, hx, hxleaf⟩ :=
      exists_true_child_of_isValid hE (hpremS g hg) (hpremVal g hg) (S.extends_trans hτ'τ hτρ) hbp
    rcases List.mem_cons.mp hx with rfl | hxfs
    · exact absurd (hxleaf.symm.trans (S.leaves_of_extends_mem_leaves
        ((DMFormula.neg_neg x ▸ eval_neg_iff hgnleaf) ▸ List.mem_cons_self) hτ'τ)) (by simp)
    · exact (hE.evalOrIff hconclS (S.extends_trans hτ'τ hτρ)
        (S.leaves_of_extends_mem_leaves hleaf (S.extends_trans hτ'τ hτπ))).mpr
        ⟨x, List.mem_cons_of_mem _ hxfs, hxleaf⟩

private theorem isValid_cut (hE : ClosedEval E) {fs gs : List (DMFormula V)} {a : DMFormula V}
    (hconclS : DMFormula.or (fs ++ gs) ∈ 𝒮)
    (h1S : DMFormula.or (a :: fs) ∈ 𝒮) (h2S : DMFormula.or (a.neg :: gs) ∈ 𝒮)
    (hval1 : S.IsValid E.ρ (E.tree (.or (a :: fs))))
    (hval2 : S.IsValid E.ρ (E.tree (.or (a.neg :: gs)))) :
    S.IsValid E.ρ (E.tree (.or (fs ++ gs))) := by
  intro π b hleaf
  have := hE.child _ h1S a List.mem_cons_self
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ :=
    extendFromLeaf hE hconclS hleaf [a, .or (a :: fs), .or (a.neg :: gs)] (by simp) (by grind)
  obtain ⟨ba, hba⟩ := hdec a (by simp)
  refine (hE.evalOrIff hconclS hτρ hdet).mpr ?_
  cases ba with
  | false =>
    obtain ⟨_, hb1⟩ := hdec (.or (a :: fs)) (by simp)
    obtain ⟨x, hx, hxleaf⟩ := exists_true_child_of_isValid hE h1S hval1 hτρ hb1
    exact ⟨x, by grind, hxleaf⟩
  | true =>
    obtain ⟨_, hb2⟩ := hdec (.or (a.neg :: gs)) (by simp)
    obtain ⟨x, hx, hxleaf⟩ := exists_true_child_of_isValid hE h2S hval2 hτρ hb2
    have := eval_neg_iff hba
    exact ⟨x, by grind, hxleaf⟩

/-! ### Soundness for `DMFrege` and canonical Hilbert `Frege` -/

private theorem stepCons_forall {α : Type*} {P Q : α → Prop} {a : α} {L₀ : List α}
    (ih : (∀ x ∈ L₀, P x) → ∀ x ∈ L₀, Q x)
    (ha : (∀ x ∈ L₀, P x) → (∀ x ∈ L₀, Q x) → P a → Q a)
    (hsub : ∀ x ∈ a :: L₀, P x) : ∀ x ∈ a :: L₀, Q x :=
  let hsub₀ := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
  List.forall_mem_cons.mpr ⟨ha hsub₀ (ih hsub₀) (hsub a List.mem_cons_self), ih hsub₀⟩

private theorem not_refutable_of_treeKEval_dm (hE : ClosedEval E) {Γ L : List (DMFormula V)}
    (hmemS : ∀ f ∈ L, f ∈ 𝒮) (hproof : DMFrege.IsProof Γ L) (href : .or [] ∈ L)
    (hhyp : ∀ γ ∈ Γ, γ ∈ 𝒮 → S.IsValid E.ρ (E.tree γ)) : False := by
  suffices (∀ f ∈ L, f ∈ 𝒮) → ∀ f ∈ L, S.IsValid E.ρ (E.tree f) from
    S.not_isValid_leaf_false E.ρ (E.treeOrNil ▸ this hmemS (.or []) href)
  clear hmemS href
  induction hproof with
  | nil => simp
  | hyp _ hγ ih => exact stepCons_forall ih fun _ _ haS => hhyp _ hγ haS
  | excludedMiddle g _ ih =>
    refine stepCons_forall ih fun _ _ horS π b hleaf => ?_
    obtain ⟨τ, bg, -, hτρ, -, hdet, hbg⟩ :=
      extendFromLeaf1 hE horS (hE.child _ horS g List.mem_cons_self) hleaf
    exact (hE.evalOrIff horS hτρ hdet).mpr <| match bg, hbg with
      | true, hbg => ⟨g, List.mem_cons_self, hbg⟩
      | false, hbg => ⟨g.neg, List.mem_cons_of_mem _ List.mem_cons_self, eval_neg_iff hbg⟩
  | weaken _ hmem hsublist ih =>
    refine stepCons_forall ih fun hsub₀ ih₀ hgsS π b hleaf => ?_
    obtain ⟨τ, bf, -, hτρ, -, hdet, hbf⟩ := extendFromLeaf1 hE hgsS (hsub₀ _ hmem) hleaf
    obtain ⟨x, hx, hxleaf⟩ := exists_true_child_of_isValid hE (hsub₀ _ hmem) (ih₀ _ hmem) hτρ hbf
    exact (hE.evalOrIff hgsS hτρ hdet).mpr ⟨x, hsublist x hx, hxleaf⟩
  | orMerge _ hmem ih =>
    exact stepCons_forall ih fun hs hi hc => isValid_orMerge hE hc (hs _ hmem) (hi _ hmem)
  | orUnmerge _ hmem ih =>
    exact stepCons_forall ih fun hs hi hc => isValid_orUnmerge hE hc (hs _ hmem) (hi _ hmem)
  | andIntro _ hprem ih =>
    exact stepCons_forall ih fun hs hi hc =>
      isValid_andIntro hE hc (fun g hg => hs _ (hprem g hg)) (fun g hg => hi _ (hprem g hg))
  | cut _ h1 h2 ih =>
    exact stepCons_forall ih fun hs hi hc =>
      isValid_cut hE hc (hs _ h1) (hs _ h2) (hi _ h1) (hi _ h2)

private theorem isValid_toDM_mp_tree (hE : ClosedEval E) {A B : Formula V}
    (hAS : Formula.toDM A ∈ 𝒮) (hBS : Formula.toDM B ∈ 𝒮) (hABS : Formula.toDM (.imp A B) ∈ 𝒮)
    (hvalA : S.IsValid E.ρ (E.tree (Formula.toDM A)))
    (hvalAB : S.IsValid E.ρ (E.tree (Formula.toDM (.imp A B)))) :
    S.IsValid E.ρ (E.tree (Formula.toDM B)) := by
  intro π b hleaf
  obtain ⟨τ, bA, bAB, hτρ, hdet, hbA, hbAB⟩ := extendFromLeaf2 hE hBS hAS hABS hleaf
  have := eval_eq_true_of_isValid hvalA hτρ hbA
  have := eval_eq_true_of_isValid hvalAB hτρ hbAB
  have := eval_mkImp hE (Formula.isNormal_toDM A) (Formula.isNormal_toDM B) hAS hBS hABS
    hτρ hbA hdet hbAB
  grind

end EvalHelpers

/-- **Parametric `DMFrege` size lower bound from a `TreeKEval` builder:** if every negation- and
child-closed finite set `𝒮` of depth-`≤ d` De Morgan formulas containing `< 2 ^ s` non-empty
disjunctions admits a `TreeKEval S s 𝒮 d` leaving `≥ 32 * s` free coordinates on which every
hypothesis `γ ∈ Γ ∩ 𝒮` is `S.IsValid`, then every depth-`≤ d` `DMFrege` refutation `L` of `Γ` has
`2 ^ s ≤ DMFrege.proofSize L`. -/
theorem two_pow_le_dmProofSize_of_treeKEval {V R T : Type*}
    {S : TreeSystem R T} {s d : ℕ} {Γ L : List (DMFormula V)}
    (hproof : DMFrege.IsProof Γ L) (href : .or [] ∈ L) (hdepth : ∀ f ∈ L, f.depth ≤ d)
    (hbuild : ∀ 𝒮 : Finset (DMFormula V),
      (∀ f ∈ 𝒮, f.neg ∈ 𝒮) →
      (∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮) →
      (∀ f ∈ 𝒮, f.depth ≤ d) →
      (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s →
      ∃ E : TreeKEval S s 𝒮 d,
        32 * s ≤ S.freeCount E.ρ ∧
        ∀ γ ∈ Γ, γ ∈ 𝒮 → S.IsValid E.ρ (E.tree γ)) :
    2 ^ s ≤ DMFrege.proofSize L := by
  classical
  by_contra hlt
  obtain ⟨hnegS, hchildS, hdepS, hcardS⟩ := closure_biUnion_spec dmClosureSet DMFormula.subSize
    DMFormula.depth neg_mem_dmClosureSet child_mem_dmClosureSet depth_le_of_mem_dmClosureSet
    card_filter_isNonemptyOr_dmClosureSet_le hdepth (lt_of_not_ge hlt)
  obtain ⟨E, hEfree, hhyp⟩ := hbuild _ hnegS hchildS hdepS hcardS
  exact not_refutable_of_treeKEval_dm ⟨hEfree, hnegS, hchildS, hdepS⟩
    (fun f hf => Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, self_mem_dmClosureSet f⟩)
    hproof href hhyp

section FregeSoundness

variable {V R T : Type*} [DecidableEq (DMFormula V)] {S : TreeSystem R T} {s d : ℕ}
  {𝒮 : Finset (DMFormula V)} {E : TreeKEval S s 𝒮 d}

private def subList {α : Type*} : Proposition α → List (Proposition α)
  | .atom x => [.atom x]
  | .falsum => [.falsum]
  | .and x y => .and x y :: (subList x ++ subList y)
  | .or x y => .or x y :: (subList x ++ subList y)
  | .imp x y => .imp x y :: (subList x ++ subList y)

private theorem length_subList {α : Type*} (P : Proposition α) : (subList P).length = P.size := by
  induction P <;> simp [subList, Proposition.size, *]

private theorem formClosure_subst_subset_of_mem_subList {α : Type*}
    {σ : α → Formula V} {S T : Proposition α} (hT : T ∈ subList S) :
    formClosure (T.subst σ) ⊆ formClosure (S.subst σ) := by
  induction S with
  | atom _ | falsum => exact List.mem_singleton.mp hT ▸ le_rfl
  | and _ _ ihx ihy | or _ _ ihx ihy | imp _ _ ihx ihy =>
    rcases List.mem_cons.mp hT with rfl | h
    · exact le_rfl
    · intro u hu
      have : u ∈ formClosure _ ∨ u ∈ formClosure _ :=
        (List.mem_append.mp h).imp (ihx · hu) (ihy · hu)
      simp [subst_and, subst_or, subst_imp, formClosure, insertPair, this]

private theorem eval_toDM_subst_tree {α : Type*} (hE : ClosedEval E)
    {σ : α → Formula V} {τ : R} (hτρ : S.extendsRel τ E.ρ) {val : α → Bool}
    (hval : ∀ i, (∃ v, S.leaves τ (E.tree (Formula.toDM (σ i))) = [(τ, v)]) →
      S.leaves τ (E.tree (Formula.toDM (σ i))) = [(τ, val i)])
    {P : Proposition α} (hsub : formClosure (P.subst σ) ⊆ 𝒮)
    (hdec : ∀ U ∈ subList P, ∃ v, S.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) :
    S.leaves τ (E.tree (Formula.toDM (P.subst σ))) = [(τ, P.eval val)] := by
  induction P with
  | atom i => exact hval i (hdec (.atom i) List.mem_cons_self)
  | falsum => simp [Proposition.subst, Formula.toDM, E.treeOrNil, S.leaves_leaf]
  | and x y ihx ihy | or x y ihx ihy | imp x y ihx ihy =>
    have hsubX :=
      (formClosure_subst_subset_of_mem_subList (T := x) (by cases x <;> simp [subList])).trans hsub
    have hsubY :=
      (formClosure_subst_subset_of_mem_subList (T := y) (by cases y <;> simp [subList])).trans hsub
    have hx := ihx hsubX fun U hU => hdec U (by simp [subList, hU])
    have hy := ihy hsubY fun U hU => hdec U (by simp [subList, hU])
    obtain ⟨vZ, hvZ⟩ := hdec _ List.mem_cons_self
    have hX := hsubX (toDM_mem_formClosure _)
    have hY := hsubY (toDM_mem_formClosure _)
    have hZ := hsub (toDM_mem_formClosure _)
    have nX := Formula.isNormal_toDM (x.subst σ)
    have nY := Formula.isNormal_toDM (y.subst σ)
    rw [hvZ]
    congr 2
    simp only [Proposition.eval_and_bool, Proposition.eval_or_bool, Proposition.eval_imp_bool]
    first
    | exact eval_mkAnd_two hE nX nY hX hY hZ hτρ hx hy hvZ
    | exact eval_mkOr_two hE nX nY hX hY hZ hτρ hx hy hvZ
    | exact eval_mkImp hE nX nY hX hY hZ hτρ hx hy hvZ

private theorem isValid_toDM_of_isAxiom_tree (hE : ClosedEval E) {φ : Formula V}
    (hax : IsAxiom φ) (hsub : formClosure φ ⊆ 𝒮) : S.IsValid E.ρ (E.tree (Formula.toDM φ)) := by
  obtain ⟨P, σ, rfl, hsz, htaut, -⟩ := hax.exists_schema
  intro π b hleaf
  obtain ⟨τ, -, hτρ, -, htop, hdec⟩ := extendFromLeaf hE (hsub (toDM_mem_formClosure _)) hleaf
    ((subList P).map fun U => Formula.toDM (U.subst σ))
    (by simpa [length_subList] using hsz) fun _ hx =>
      (List.mem_map.mp hx).elim fun _ ⟨hU, hEq⟩ =>
        hEq ▸ hsub (formClosure_subst_subset_of_mem_subList hU (toDM_mem_formClosure _))
  let val (i : Fin 3) : Bool :=
    ((S.leaves τ (E.tree (Formula.toDM (σ i)))).head?.map Prod.snd).getD false
  simpa [htaut val, htop] using eval_toDM_subst_tree hE hτρ (val := val)
    (fun i ⟨v, hv⟩ => by simp [val, hv]) hsub fun U hU => hdec _ (List.mem_map_of_mem hU)

private theorem not_refutable_of_treeKEval_frege (hE : ClosedEval E) {Γ L : List (Formula V)}
    (hsubS : ∀ φ ∈ L, formClosure φ ⊆ 𝒮) (hproof : IsProof Γ L) (href : (⊥ : Formula V) ∈ L)
    (hhyp : ∀ γ ∈ Γ, Formula.toDM γ ∈ 𝒮 → S.IsValid E.ρ (E.tree (Formula.toDM γ))) : False := by
  suffices (∀ φ ∈ L, formClosure φ ⊆ 𝒮) → ∀ φ ∈ L, S.IsValid E.ρ (E.tree (Formula.toDM φ)) from
    S.not_isValid_leaf_false E.ρ (E.treeOrNil ▸ this hsubS ⊥ href)
  clear hsubS href
  induction hproof with
  | nil => simp
  | hyp _ hγ ih => exact stepCons_forall ih fun _ _ ha => hhyp _ hγ (ha (toDM_mem_formClosure _))
  | ax _ hax ih => exact stepCons_forall ih fun _ _ ha => isValid_toDM_of_isAxiom_tree hE hax ha
  | @mp _ A B _ hA hAB ih =>
    exact stepCons_forall ih fun hsub₀ ih₀ hB => isValid_toDM_mp_tree hE
      (hsub₀ A hA (toDM_mem_formClosure A)) (hB (toDM_mem_formClosure B))
      (hsub₀ (.imp A B) hAB (toDM_mem_formClosure _)) (ih₀ A hA) (ih₀ (.imp A B) hAB)

end FregeSoundness

/-- **Parametric Hilbert `Frege` symbol-size lower bound from a `TreeKEval` builder:** if every
negation- and child-closed finite set `𝒮` of depth-`≤ d` De Morgan formulas containing `< 2 ^ s`
non-empty disjunctions admits a `TreeKEval S s 𝒮 d` leaving `≥ 32 * s` free coordinates on which
every translated hypothesis `Formula.toDM γ ∈ 𝒮` is `S.IsValid`, then every alternation-depth-`≤ d`
Hilbert `Frege` refutation `L` of `Γ` has `2 ^ s ≤ Frege.proofSize L`. -/
theorem two_pow_le_fregeProofSize_of_treeKEval {V R T : Type*}
    {S : TreeSystem R T} {s d : ℕ} {Γ L : List (Formula V)}
    (hproof : IsProof Γ L) (href : (⊥ : Formula V) ∈ L)
    (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d)
    (hbuild : ∀ 𝒮 : Finset (DMFormula V),
      (∀ f ∈ 𝒮, f.neg ∈ 𝒮) →
      (∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮) →
      (∀ f ∈ 𝒮, f.depth ≤ d) →
      (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s →
      ∃ E : TreeKEval S s 𝒮 d,
        32 * s ≤ S.freeCount E.ρ ∧
        ∀ γ ∈ Γ, Formula.toDM γ ∈ 𝒮 → S.IsValid E.ρ (E.tree (Formula.toDM γ))) :
    2 ^ s ≤ proofSize L := by
  classical
  by_contra hlt
  obtain ⟨hnegS, hchildS, hdepS, hcardS⟩ := closure_biUnion_spec formClosure Proposition.size
    Formula.altDepth neg_mem_formClosure child_mem_formClosure
    depth_le_altDepth_of_mem_formClosure card_filter_isNonemptyOr_formClosure_le hdepth
    (lt_of_not_ge hlt)
  obtain ⟨E, hEfree, hhyp⟩ := hbuild _ hnegS hchildS hdepS hcardS
  exact not_refutable_of_treeKEval_frege ⟨hEfree, hnegS, hchildS, hdepS⟩
    (fun φ hφ _ hx => Finset.mem_biUnion.mpr ⟨φ, List.mem_toFinset.mpr hφ, hx⟩)
    hproof href hhyp

end Cslib.Logic.PL.Frege
