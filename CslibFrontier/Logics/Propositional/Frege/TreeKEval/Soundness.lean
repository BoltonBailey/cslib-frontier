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
  refine ⟨fun hg => ?_, ?_⟩
  · rw [DMFormula.disjuncts_mkOr_of_isNormal (by grind)] at hg
    simpa [DMFormula.flattenOr] using hg
  · unfold DMFormula.mkOr
    split
    · rename_i z hfl
      intro hg
      rcases DMFormula.IsNormal.eq_of_flattenOr_pair_eq_singleton hx hy hfl with rfl | rfl
      · exact Or.inr (Or.inl hg)
      · exact Or.inr (Or.inr hg)
    · intro hg
      simp only [DMFormula.neg_or, DMFormula.disjuncts, List.mem_singleton] at hg
      exact Or.inl (by simpa using hg)

section Closure

variable {V : Type*} [DecidableEq (DMFormula V)]

private def insertPair (f : DMFormula V) (S : Finset (DMFormula V)) : Finset (DMFormula V) :=
  insert f (insert f.neg S)

@[local simp] private theorem mem_insertPair {f x : DMFormula V} {S : Finset (DMFormula V)} :
    x ∈ insertPair f S ↔ x = f ∨ x = f.neg ∨ x ∈ S := by
  simp [insertPair]

private theorem mem_insertPair_neg {f x : DMFormula V} {S : Finset (DMFormula V)}
    (hS : x ∈ S → x.neg ∈ S) (hx : x ∈ insertPair f S) : x.neg ∈ insertPair f S := by
  simp only [mem_insertPair] at hx ⊢
  grind [DMFormula.neg_neg]

private theorem card_filter_insertPair_le (f : DMFormula V) (S : Finset (DMFormula V)) :
    ((insertPair f S).filter DMFormula.IsNonemptyOr).card ≤
      1 + (S.filter DMFormula.IsNonemptyOr).card := by
  have hnotBoth : ¬ (f.IsNonemptyOr ∧ f.neg.IsNonemptyOr) := by
    rintro ⟨h1, h2⟩
    cases f with
    | lit _ _ | and _ => exact h1
    | or fs =>
      rw [DMFormula.neg_or] at h2
      exact h2
  simp only [insertPair, Finset.filter_insert]
  split_ifs with h1 h2
  · exact absurd ⟨h1, h2⟩ hnotBoth
  · have := Finset.card_insert_le f (S.filter DMFormula.IsNonemptyOr)
    omega
  · have := Finset.card_insert_le f.neg (S.filter DMFormula.IsNonemptyOr)
    omega
  · omega

private theorem card_filter_biUnion_toFinset_le {α : Type*} [DecidableEq α]
    (cl : α → Finset (DMFormula V)) (sz : α → ℕ) {L : List α}
    (hcl : ∀ a ∈ L, ((cl a).filter DMFormula.IsNonemptyOr).card ≤ sz a) :
    ((L.toFinset.biUnion cl).filter DMFormula.IsNonemptyOr).card ≤ (L.map sz).sum := by
  have hsub : (L.toFinset.biUnion cl).filter DMFormula.IsNonemptyOr ⊆
      L.toFinset.biUnion fun a => (cl a).filter DMFormula.IsNonemptyOr := fun _ hx => by
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    obtain ⟨⟨a, ha, hxa⟩, hxo⟩ := hx
    exact ⟨a, ha, hxa, hxo⟩
  have hsum : ∑ a ∈ L.toFinset, sz a ≤ (L.map sz).sum := by
    rw [← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup L)]
    exact ((List.dedup_sublist L).map sz).sum_le_sum fun _ _ => Nat.zero_le _
  exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun a ha => hcl a (List.mem_toFinset.mp ha)).trans hsum

private def dmChildren : DMFormula V → List (DMFormula V)
  | .lit _ _ => []
  | .or fs | .and fs => fs

private def dmClosureSet : DMFormula V → Finset (DMFormula V)
  | .lit v pos => insertPair (.lit v pos) ∅
  | .or fs => insertPair (.or fs) (fs.attach.toFinset.biUnion fun ⟨g, _⟩ => dmClosureSet g)
  | .and fs => insertPair (.and fs) (fs.attach.toFinset.biUnion fun ⟨g, _⟩ => dmClosureSet g)

private theorem dmClosureSet_eq (f : DMFormula V) :
    dmClosureSet f = insertPair f ((dmChildren f).toFinset.biUnion dmClosureSet) := by
  cases f with
  | lit _ _ => simp [dmClosureSet, dmChildren]
  | or fs | and fs =>
    ext x
    simp [dmClosureSet, dmChildren]

private theorem self_mem_dmClosureSet (f : DMFormula V) : f ∈ dmClosureSet f := by
  rw [dmClosureSet_eq]
  simp

private theorem neg_mem_dmClosureSet {f x : DMFormula V} (hx : x ∈ dmClosureSet f) :
    x.neg ∈ dmClosureSet f := by
  induction f using DMFormula.ind with
  | lit _ _ =>
    rw [dmClosureSet] at hx ⊢
    exact mem_insertPair_neg (fun h => by cases h) hx
  | or fs ih | and fs ih =>
    rw [dmClosureSet_eq] at hx ⊢
    refine mem_insertPair_neg (fun hy => ?_) hx
    obtain ⟨g, hg, hyg⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_biUnion.mpr ⟨g, hg, ih g (List.mem_toFinset.mp hg) hyg⟩

private theorem child_mem_dmClosureSet {f g : DMFormula V} {fs : List (DMFormula V)}
    (hf : DMFormula.or fs ∈ dmClosureSet f) (hg : g ∈ fs) : g ∈ dmClosureSet f := by
  induction f using DMFormula.ind with
  | lit _ _ =>
    simp only [dmClosureSet, mem_insertPair, DMFormula.neg_lit, Finset.notMem_empty, or_false] at hf
    rcases hf with h | h <;> cases h
  | or gs ih | and gs ih =>
    rw [dmClosureSet_eq] at hf ⊢
    simp only [dmChildren, mem_insertPair, Finset.mem_biUnion, List.mem_toFinset, DMFormula.neg_or,
      DMFormula.neg_and] at hf ⊢
    grind [self_mem_dmClosureSet, neg_mem_dmClosureSet]

private theorem depth_le_of_mem_dmClosureSet {f x : DMFormula V} (hx : x ∈ dmClosureSet f) :
    x.depth ≤ f.depth := by
  have hand {g : DMFormula V} {fs : List (DMFormula V)} (hg : g ∈ fs) :
      g.depth < (DMFormula.and fs).depth := by
    have h := DMFormula.depth_lt_of_mem_or (List.mem_map_of_mem (f := DMFormula.neg) hg)
    rw [← DMFormula.neg_and, DMFormula.depth_neg, DMFormula.depth_neg] at h
    exact h
  induction f using DMFormula.ind with
  | lit _ _ =>
    simp only [dmClosureSet, mem_insertPair, Finset.notMem_empty, or_false] at hx
    grind
  | or fs ih | and fs ih =>
    rw [dmClosureSet_eq] at hx
    simp only [dmChildren, mem_insertPair, Finset.mem_biUnion, List.mem_toFinset] at hx
    grind

private theorem card_filter_isNonemptyOr_dmClosureSet_le (f : DMFormula V) :
    ((dmClosureSet f).filter DMFormula.IsNonemptyOr).card ≤ f.subSize := by
  induction f using DMFormula.ind with
  | lit v pos => simpa [dmClosureSet] using card_filter_insertPair_le (.lit v pos) ∅
  | or fs ih | and fs ih =>
    rw [dmClosureSet_eq]
    have hbi := card_filter_biUnion_toFinset_le dmClosureSet DMFormula.subSize ih
    first | rw [DMFormula.subSize_or] | rw [DMFormula.subSize_and]
    exact (card_filter_insertPair_le _ _).trans (Nat.add_le_add_left hbi 1)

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
  induction φ with
  | atom _ | falsum => exact mem_insertPair_neg (fun h => by cases h) hx
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    exact mem_insertPair_neg (fun hy => Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp iha ihb))
      hx

private theorem mem_formClosure_of_mem_disjuncts {φ : Formula V} {g : DMFormula V}
    (h : g ∈ (Formula.toDM φ).disjuncts ∨ g ∈ (Formula.toDM φ).neg.disjuncts) :
    g ∈ formClosure φ := by
  induction φ with
  | atom _ | falsum =>
    simp only [formClosure, Formula.toDM, DMFormula.neg_lit, DMFormula.neg_or, List.map_nil,
      DMFormula.disjuncts, List.mem_singleton, List.not_mem_nil, false_or, mem_insertPair] at h ⊢
    grind
  | or a b iha ihb =>
    have hm := mem_disjuncts_mkOr_pair (g := g) (Formula.isNormal_toDM a) (Formula.isNormal_toDM b)
    simp only [formClosure, Formula.toDM, mem_insertPair, Finset.mem_union] at h ⊢
    grind
  | imp a b iha ihb =>
    have hm := mem_disjuncts_mkOr_pair (g := g) (Formula.isNormal_toDM a).neg
      (Formula.isNormal_toDM b)
    simp only [formClosure, Formula.toDM, DMFormula.mkImp, DMFormula.neg_neg, mem_insertPair,
      Finset.mem_union] at h hm ⊢
    grind
  | and a b iha ihb =>
    have hm := mem_disjuncts_mkOr_pair (g := g) (Formula.isNormal_toDM a).neg
      (Formula.isNormal_toDM b).neg
    simp only [formClosure, Formula.toDM, DMFormula.mkAnd, List.map_cons, List.map_nil,
      DMFormula.neg_neg, mem_insertPair, Finset.mem_union] at h hm ⊢
    grind

private theorem child_mem_formClosure {φ : Formula V} {fs : List (DMFormula V)} {g : DMFormula V}
    (hfs : DMFormula.or fs ∈ formClosure φ) (hg : g ∈ fs) : g ∈ formClosure φ := by
  have hgd : g ∈ (DMFormula.or fs).disjuncts := hg
  induction φ with
  | atom _ | falsum =>
    simp only [formClosure, mem_insertPair, Finset.notMem_empty, or_false] at hfs
    exact hfs.elim (fun h => mem_formClosure_of_mem_disjuncts (Or.inl (h ▸ hgd)))
      (fun h => mem_formClosure_of_mem_disjuncts (Or.inr (h ▸ hgd)))
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [formClosure, mem_insertPair, Finset.mem_union] at hfs
    rcases hfs with hEq | hNeg | ha | hb
    · exact mem_formClosure_of_mem_disjuncts (Or.inl (hEq ▸ hgd))
    · exact mem_formClosure_of_mem_disjuncts (Or.inr (hNeg ▸ hgd))
    · exact mem_insertPair.mpr (Or.inr (Or.inr (Finset.mem_union_left _ (iha ha))))
    · exact mem_insertPair.mpr (Or.inr (Or.inr (Finset.mem_union_right _ (ihb hb))))

private theorem depth_le_altDepth_of_mem_formClosure {φ : Formula V} {x : DMFormula V}
    (hx : x ∈ formClosure φ) : x.depth ≤ Formula.altDepth φ := by
  have hmk {ga gb : DMFormula V} {a b : Formula V} (hga : ga.IsNormal) (hgb : gb.IsNormal)
      (h1 : ga.depth = Formula.altDepth a) (h2 : gb.depth = Formula.altDepth b)
      (iha : x ∈ formClosure a → x.depth ≤ Formula.altDepth a)
      (ihb : x ∈ formClosure b → x.depth ≤ Formula.altDepth b)
      (hm : x ∈ insertPair (DMFormula.mkOr [ga, gb]) (formClosure a ∪ formClosure b)) :
      x.depth ≤ (DMFormula.mkOr [ga, gb]).depth := by
    have := DMFormula.depth_le_mkOr hga (fs := [ga, gb]) List.mem_cons_self
    have := DMFormula.depth_le_mkOr hgb (fs := [ga, gb]) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [mem_insertPair, Finset.mem_union] at hm
    grind
  induction φ with
  | atom _ | falsum =>
    simp only [formClosure, Formula.altDepth, mem_insertPair, Finset.notMem_empty, or_false] at hx ⊢
    grind
  | or a b iha ihb =>
    exact hmk (Formula.isNormal_toDM a) (Formula.isNormal_toDM b) rfl rfl iha ihb hx
  | imp a b iha ihb =>
    exact hmk (Formula.isNormal_toDM a).neg (Formula.isNormal_toDM b) (DMFormula.depth_neg _) rfl
      iha ihb hx
  | and a b iha ihb =>
    simp only [formClosure, Formula.altDepth, Formula.toDM, DMFormula.mkAnd, List.map_cons,
      List.map_nil, DMFormula.depth_neg, mem_insertPair, DMFormula.neg_neg] at hx ⊢
    exact hmk (Formula.isNormal_toDM a).neg (Formula.isNormal_toDM b).neg (DMFormula.depth_neg _)
      (DMFormula.depth_neg _) iha ihb (by grind [mem_insertPair])

private theorem card_filter_isNonemptyOr_formClosure_le (φ : Formula V) :
    ((formClosure φ).filter DMFormula.IsNonemptyOr).card ≤ φ.size := by
  induction φ with
  | atom _ | falsum =>
    simpa [formClosure, Proposition.size] using card_filter_insertPair_le _ ∅
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    refine (card_filter_insertPair_le _ _).trans ?_
    rw [Finset.filter_union]
    have := Finset.card_union_le ((formClosure a).filter DMFormula.IsNonemptyOr)
      ((formClosure b).filter DMFormula.IsNonemptyOr)
    simp only [Proposition.size]
    omega

private theorem closure_biUnion_spec {α : Type*} [DecidableEq α]
    (cl : α → Finset (DMFormula V)) (sz dep : α → ℕ) {d s : ℕ} {L : List α}
    (hneg : ∀ a x, x ∈ cl a → x.neg ∈ cl a)
    (hchild : ∀ a fs, DMFormula.or fs ∈ cl a → ∀ x ∈ fs, x ∈ cl a)
    (hdep : ∀ a x, x ∈ cl a → x.depth ≤ dep a)
    (hcl : ∀ a, ((cl a).filter DMFormula.IsNonemptyOr).card ≤ sz a)
    (hdepth : ∀ a ∈ L, dep a ≤ d) (hlt : (L.map sz).sum < 2 ^ s) :
    let 𝒮 := L.toFinset.biUnion cl
    (∀ f ∈ 𝒮, f.neg ∈ 𝒮) ∧
    (∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮) ∧
    (∀ f ∈ 𝒮, f.depth ≤ d) ∧
    (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s :=
  ⟨fun _ hf => let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
      Finset.mem_biUnion.mpr ⟨a, ha, hneg a _ hfa⟩,
    fun _ hfs _ hx => let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hfs
      Finset.mem_biUnion.mpr ⟨a, ha, hchild a _ hfa _ hx⟩,
    fun _ hf => let ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
      (hdep a _ hfa).trans (hdepth a (List.mem_toFinset.mp ha)),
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
  | nil => exact ⟨π, S.extends_refl π, by simp, fun _ h => by cases h⟩
  | cons a l ih =>
    have ha := hfs a List.mem_cons_self
    have hht := E.heightLt a ha.1 ha.2
    simp only [List.length_cons, Nat.add_mul, one_mul] at hfree ⊢
    obtain ⟨π₁, ba, hExt₁, hfree₁, hleaf₁⟩ :=
      extendByTree (S := S) (π := π) (t := E.tree a) (by omega)
    obtain ⟨τ, hExt₂, hfree₂, hdec⟩ := ih (π := π₁)
      (fun f hf => hfs f (List.mem_cons_of_mem _ hf)) (by omega)
    refine ⟨τ, S.extends_trans hExt₂ hExt₁, by omega, fun f hf => ?_⟩
    exact (List.mem_cons.mp hf).elim
      (fun h => h ▸ ⟨ba, S.leaves_of_extends_mem_leaves (hleaf₁ ▸ List.mem_cons_self) hExt₂⟩)
      (hdec f)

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
  obtain ⟨τ, hτπ, hτρ, hτf, hdet, hdec⟩ :=
    extendFromLeaf hE hfS hleaf [g] (by simp) (by grind)
  obtain ⟨bg, hbg⟩ := hdec g List.mem_cons_self
  exact ⟨τ, bg, hτπ, hτρ, by grind, hdet, hbg⟩

private theorem extendFromLeaf2 (hE : ClosedEval E) {f g₁ g₂ : DMFormula V}
    (hfS : f ∈ 𝒮) (hg₁S : g₁ ∈ 𝒮) (hg₂S : g₂ ∈ 𝒮) {π : R} {b : Bool}
    (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) :
    ∃ τ b₁ b₂, S.extendsRel τ E.ρ ∧ S.leaves τ (E.tree f) = [(τ, b)] ∧
      S.leaves τ (E.tree g₁) = [(τ, b₁)] ∧ S.leaves τ (E.tree g₂) = [(τ, b₂)] := by
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ := extendFromLeaf hE hfS hleaf [g₁, g₂] (by simp) (by grind)
  obtain ⟨b₁, hb₁⟩ := hdec g₁ List.mem_cons_self
  obtain ⟨b₂, hb₂⟩ := hdec g₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨τ, b₁, b₂, hτρ, hdet, hb₁, hb₂⟩

private theorem eval_eq_true_of_isValid {f : DMFormula V} (hval : S.IsValid E.ρ (E.tree f))
    {τ : R} (hτρ : S.extendsRel τ E.ρ) {b : Bool} (hleaf : S.leaves τ (E.tree f) = [(τ, b)]) :
    b = true :=
  (hval.mono hτρ) τ b (hleaf ▸ List.mem_cons_self)

private theorem exists_true_child_of_isValid (hE : ClosedEval E) {fs : List (DMFormula V)}
    (hS : .or fs ∈ 𝒮) (hval : S.IsValid E.ρ (E.tree (.or fs))) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {b : Bool} (hleaf : S.leaves τ (E.tree (.or fs)) = [(τ, b)]) :
    ∃ x ∈ fs, S.leaves τ (E.tree x) = [(τ, true)] := by
  have hb := eval_eq_true_of_isValid hval hτρ hleaf
  subst hb
  exact (hE.evalOrIff hS hτρ hleaf).mp rfl

private theorem eval_neg_iff {τ : R} {f : DMFormula V} {b : Bool}
    (h : S.leaves τ (E.tree f) = [(τ, b)]) : S.leaves τ (E.tree f.neg) = [(τ, !b)] := by
  rw [E.treeNeg, S.leaves_neg, h]
  rfl

private theorem eval_mkOr_two (hE : ClosedEval E) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮)
    (hZS : DMFormula.mkOr [X, Y] ∈ 𝒮) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {bX bY bZ : Bool} (hX : S.leaves τ (E.tree X) = [(τ, bX)])
    (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkOr [X, Y])) = [(τ, bZ)]) :
    bZ = (bX || bY) := by
  have hdisj : (DMFormula.mkOr [X, Y]).disjuncts = X.disjuncts ++ Y.disjuncts := by
    rw [DMFormula.disjuncts_mkOr_of_isNormal (by grind)]
    simp [DMFormula.flattenOr]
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
  have hor := eval_mkOr_two hE hXn.neg hYn.neg (hE.neg X hXS) (hE.neg Y hYS)
    (by simpa [DMFormula.mkAnd] using hE.neg _ hZS) hτρ (eval_neg_iff hX) (eval_neg_iff hY)
    (by simpa [DMFormula.mkAnd] using eval_neg_iff hZ)
  cases bX <;> cases bY <;> cases bZ <;> simp at hor ⊢

private theorem isValid_orMerge (hE : ClosedEval E) {fs₁ fs₂ fs₃ : List (DMFormula V)}
    (hconclS : DMFormula.or (fs₁ ++ fs₂ ++ fs₃) ∈ 𝒮)
    (hpremS : DMFormula.or (fs₁ ++ [.or fs₂] ++ fs₃) ∈ 𝒮)
    (hpremVal : S.IsValid E.ρ (E.tree (.or (fs₁ ++ [.or fs₂] ++ fs₃)))) :
    S.IsValid E.ρ (E.tree (.or (fs₁ ++ fs₂ ++ fs₃))) := by
  intro π b hleaf
  have hfs₂S := hE.child _ hpremS (.or fs₂) (by simp)
  obtain ⟨τ, bp, -, hτρ, -, hdet, hbp⟩ := extendFromLeaf1 hE hconclS hpremS hleaf
  obtain ⟨x, hx, hxleaf⟩ := exists_true_child_of_isValid hE hpremS hpremVal hτρ hbp
  refine (hE.evalOrIff hconclS hτρ hdet).mpr ?_
  by_cases hx2 : x = .or fs₂
  · obtain ⟨y, hy, hyleaf⟩ := (hE.evalOrIff hfs₂S hτρ (hx2 ▸ hxleaf)).mp rfl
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
  · have hb2T := (hE.evalOrIff hfs₂S hτρ hb2).mpr ⟨x, h2, hxleaf⟩
    exact ⟨.or fs₂, by simp, hb2T ▸ hb2⟩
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
    have horNegS : DMFormula.or (gs.map DMFormula.neg) ∈ 𝒮 :=
      DMFormula.neg_and gs ▸ hE.neg _ handS
    obtain ⟨gn, hgn, hgnleaf⟩ :=
      (hE.evalOrIff horNegS hτρ (DMFormula.neg_and gs ▸ eval_neg_iff hba)).mp rfl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgn
    have hgFalse : S.leaves τ (E.tree g) = [(τ, false)] :=
      DMFormula.neg_neg g ▸ eval_neg_iff hgnleaf
    have hht := E.heightLt _ (hpremS g hg) (hE.dep _ (hpremS g hg))
    obtain ⟨τ', bp, hτ'τ, -, hbp⟩ :=
      extendByTree (S := S) (π := τ) (t := E.tree (.or (g :: fs))) (by omega)
    obtain ⟨x, hx, hxleaf⟩ :=
      exists_true_child_of_isValid hE (hpremS g hg) (hpremVal g hg) (S.extends_trans hτ'τ hτρ) hbp
    rcases List.mem_cons.mp hx with rfl | hxfs
    · have hdetg := S.leaves_of_extends_mem_leaves (hgFalse ▸ List.mem_cons_self) hτ'τ
      rw [hxleaf] at hdetg
      simp at hdetg
    · have hdet' := S.leaves_of_extends_mem_leaves hleaf (S.extends_trans hτ'τ hτπ)
      exact (hE.evalOrIff hconclS (S.extends_trans hτ'τ hτρ) hdet').mpr
        ⟨x, List.mem_cons_of_mem _ hxfs, hxleaf⟩

private theorem isValid_cut (hE : ClosedEval E) {fs gs : List (DMFormula V)} {a : DMFormula V}
    (hconclS : DMFormula.or (fs ++ gs) ∈ 𝒮)
    (h1S : DMFormula.or (a :: fs) ∈ 𝒮) (h2S : DMFormula.or (a.neg :: gs) ∈ 𝒮)
    (hval1 : S.IsValid E.ρ (E.tree (.or (a :: fs))))
    (hval2 : S.IsValid E.ρ (E.tree (.or (a.neg :: gs)))) :
    S.IsValid E.ρ (E.tree (.or (fs ++ gs))) := by
  intro π b hleaf
  have haS := hE.child _ h1S a List.mem_cons_self
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ :=
    extendFromLeaf hE hconclS hleaf [a, .or (a :: fs), .or (a.neg :: gs)] (by simp) (by grind)
  obtain ⟨ba, hba⟩ := hdec a (by grind)
  obtain ⟨b1, hb1⟩ := hdec (.or (a :: fs)) (by grind)
  obtain ⟨b2, hb2⟩ := hdec (.or (a.neg :: gs)) (by grind)
  refine (hE.evalOrIff hconclS hτρ hdet).mpr ?_
  have cutSide {g : DMFormula V} {xs : List (DMFormula V)} {bx : Bool}
      (hgS : DMFormula.or (g :: xs) ∈ 𝒮) (hval : S.IsValid E.ρ (E.tree (.or (g :: xs))))
      (hbx : S.leaves τ (E.tree (.or (g :: xs))) = [(τ, bx)])
      (hgfalse : S.leaves τ (E.tree g) = [(τ, false)]) (hsub : ∀ x ∈ xs, x ∈ fs ++ gs) :
      ∃ x ∈ fs ++ gs, S.leaves τ (E.tree x) = [(τ, true)] := by
    obtain ⟨x, hx, hxleaf⟩ := exists_true_child_of_isValid hE hgS hval hτρ hbx
    exact (List.mem_cons.mp hx).elim (fun h => by simp [h, hgfalse] at hxleaf)
      fun hxxs => ⟨x, hsub x hxxs, hxleaf⟩
  cases ba with
  | false => exact cutSide h1S hval1 hb1 hba fun _ h => List.mem_append_left _ h
  | true => exact cutSide h2S hval2 hb2 (eval_neg_iff hba) fun _ h => List.mem_append_right _ h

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
  | nil => exact fun _ _ hm => by cases hm
  | hyp _ hγ ih => exact stepCons_forall ih fun _ _ haS => hhyp _ hγ haS
  | excludedMiddle g _ ih =>
    refine stepCons_forall ih fun _ _ horS π b hleaf => ?_
    obtain ⟨τ, bg, -, hτρ, -, hdet, hbg⟩ :=
      extendFromLeaf1 hE horS (hE.child _ horS g List.mem_cons_self) hleaf
    refine (hE.evalOrIff horS hτρ hdet).mpr ?_
    cases bg with
    | true => exact ⟨g, List.mem_cons_self, hbg⟩
    | false => exact ⟨g.neg, List.mem_cons_of_mem _ List.mem_cons_self, eval_neg_iff hbg⟩
  | weaken _ hmem hsublist ih =>
    refine stepCons_forall ih fun hsub₀ ih₀ hgsS π b hleaf => ?_
    have hfsS := hsub₀ _ hmem
    obtain ⟨τ, bf, -, hτρ, -, hdet, hbf⟩ := extendFromLeaf1 hE hgsS hfsS hleaf
    obtain ⟨x, hx, hxleaf⟩ := exists_true_child_of_isValid hE hfsS (ih₀ _ hmem) hτρ hbf
    exact (hE.evalOrIff hgsS hτρ hdet).mpr ⟨x, hsublist x hx, hxleaf⟩
  | orMerge _ hmem ih =>
    exact stepCons_forall ih fun hsub₀ ih₀ hconclS =>
      isValid_orMerge hE hconclS (hsub₀ _ hmem) (ih₀ _ hmem)
  | orUnmerge _ hmem ih =>
    exact stepCons_forall ih fun hsub₀ ih₀ hconclS =>
      isValid_orUnmerge hE hconclS (hsub₀ _ hmem) (ih₀ _ hmem)
  | andIntro _ hprem ih =>
    exact stepCons_forall ih fun hsub₀ ih₀ hconclS =>
      isValid_andIntro hE hconclS (fun g hg => hsub₀ _ (hprem g hg))
        (fun g hg => ih₀ _ (hprem g hg))
  | cut _ h1 h2 ih =>
    exact stepCons_forall ih fun hsub₀ ih₀ hconclS =>
      isValid_cut hE hconclS (hsub₀ _ h1) (hsub₀ _ h2) (ih₀ _ h1) (ih₀ _ h2)

private theorem isValid_toDM_mp_tree (hE : ClosedEval E) {A B : Formula V}
    (hAS : Formula.toDM A ∈ 𝒮) (hBS : Formula.toDM B ∈ 𝒮) (hABS : Formula.toDM (.imp A B) ∈ 𝒮)
    (hvalA : S.IsValid E.ρ (E.tree (Formula.toDM A)))
    (hvalAB : S.IsValid E.ρ (E.tree (Formula.toDM (.imp A B)))) :
    S.IsValid E.ρ (E.tree (Formula.toDM B)) := by
  intro π b hleaf
  obtain ⟨τ, bA, bAB, hτρ, hdet, hbA, hbAB⟩ := extendFromLeaf2 hE hBS hAS hABS hleaf
  have hbATrue := eval_eq_true_of_isValid hvalA hτρ hbA
  have hbABTrue := eval_eq_true_of_isValid hvalAB hτρ hbAB
  subst hbATrue
  subst hbABTrue
  simpa using (eval_mkImp hE (Formula.isNormal_toDM A) (Formula.isNormal_toDM B) hAS hBS hABS
    hτρ hbA hdet hbAB).symm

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
  push Not at hlt
  obtain ⟨hnegS, hchildS, hdepS, hcardS⟩ := closure_biUnion_spec dmClosureSet DMFormula.subSize
    DMFormula.depth (fun _ _ => neg_mem_dmClosureSet) (fun _ _ h _ => child_mem_dmClosureSet h)
    (fun _ _ => depth_le_of_mem_dmClosureSet) card_filter_isNonemptyOr_dmClosureSet_le hdepth hlt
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

private theorem length_subList {α : Type*} : ∀ P : Proposition α, (subList P).length = P.size
  | .atom _ | .falsum => rfl
  | .and x y | .or x y | .imp x y => by
    simp only [subList, List.length_cons, List.length_append, Proposition.size,
      length_subList x, length_subList y]

private theorem formClosure_subst_subset_of_mem_subList {α : Type*}
    {σ : α → Formula V} {S T : Proposition α} (hT : T ∈ subList S) :
    formClosure (T.subst σ) ⊆ formClosure (S.subst σ) := by
  induction S with
  | atom _ | falsum => exact List.mem_singleton.mp hT ▸ le_rfl
  | and _ _ ihx ihy | or _ _ ihx ihy | imp _ _ ihx ihy =>
    simp only [subList, List.mem_cons, List.mem_append] at hT
    rcases hT with rfl | hx | hy
    · exact le_rfl
    · exact (ihx hx).trans fun _ h => by
        simp [subst_and, subst_or, subst_imp, formClosure, mem_insertPair, h]
    · exact (ihy hy).trans fun _ h => by
        simp [subst_and, subst_or, subst_imp, formClosure, mem_insertPair, h]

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
    have hsubX : formClosure (x.subst σ) ⊆ 𝒮 := fun _ h =>
      hsub (by simp [subst_and, subst_or, subst_imp, formClosure, mem_insertPair, h])
    have hsubY : formClosure (y.subst σ) ⊆ 𝒮 := fun _ h =>
      hsub (by simp [subst_and, subst_or, subst_imp, formClosure, mem_insertPair, h])
    have hx := ihx hsubX fun U hU => hdec U (by simp [subList, hU])
    have hy := ihy hsubY fun U hU => hdec U (by simp [subList, hU])
    obtain ⟨vZ, hvZ⟩ := hdec _ List.mem_cons_self
    have hX := hsubX (toDM_mem_formClosure _)
    have hY := hsubY (toDM_mem_formClosure _)
    have hZ := hsub (toDM_mem_formClosure _)
    rw [hvZ, List.singleton_inj, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    simp only [Proposition.eval_and_bool, Proposition.eval_or_bool, Proposition.eval_imp_bool]
    first
    | exact eval_mkAnd_two hE (Formula.isNormal_toDM _) (Formula.isNormal_toDM _) hX hY hZ hτρ hx hy
        hvZ
    | exact eval_mkOr_two hE (Formula.isNormal_toDM _) (Formula.isNormal_toDM _) hX hY hZ hτρ hx hy
        hvZ
    | exact eval_mkImp hE (Formula.isNormal_toDM _) (Formula.isNormal_toDM _) hX hY hZ hτρ hx hy
        hvZ

private theorem isValid_toDM_of_isAxiom_tree (hE : ClosedEval E) {φ : Formula V}
    (hax : IsAxiom φ) (hsub : formClosure φ ⊆ 𝒮) : S.IsValid E.ρ (E.tree (Formula.toDM φ)) := by
  obtain ⟨P, σ, rfl, hsz, htaut, -⟩ := hax.exists_schema
  intro π b hleaf
  have hlist : ∀ x ∈ (subList P).map fun U => Formula.toDM (U.subst σ), x ∈ 𝒮 := fun _ hx => by
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hx
    exact hsub (formClosure_subst_subset_of_mem_subList hU (toDM_mem_formClosure _))
  obtain ⟨τ, -, hτρ, -, htop, hdec⟩ := extendFromLeaf hE (hsub (toDM_mem_formClosure _)) hleaf
    _ ((List.length_map _).trans_le (length_subList P ▸ hsz)) hlist
  let val (i : Fin 3) : Bool :=
    ((S.leaves τ (E.tree (Formula.toDM (σ i)))).head?.map Prod.snd).getD false
  have hev := eval_toDM_subst_tree hE hτρ (val := val)
    (fun i ⟨v, hv⟩ => by simp [val, hv])
    hsub (fun U hU => hdec _ (List.mem_map.mpr ⟨U, hU, rfl⟩))
  rw [htaut val, htop] at hev
  exact (Prod.mk.inj (List.cons.inj hev).1).2

private theorem not_refutable_of_treeKEval_frege (hE : ClosedEval E) {Γ L : List (Formula V)}
    (hsubS : ∀ φ ∈ L, formClosure φ ⊆ 𝒮) (hproof : IsProof Γ L) (href : (⊥ : Formula V) ∈ L)
    (hhyp : ∀ γ ∈ Γ, Formula.toDM γ ∈ 𝒮 → S.IsValid E.ρ (E.tree (Formula.toDM γ))) : False := by
  suffices (∀ φ ∈ L, formClosure φ ⊆ 𝒮) → ∀ φ ∈ L, S.IsValid E.ρ (E.tree (Formula.toDM φ)) from
    S.not_isValid_leaf_false E.ρ (E.treeOrNil ▸ this hsubS ⊥ href)
  clear hsubS href
  induction hproof with
  | nil => exact fun _ _ hm => by cases hm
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
  push Not at hlt
  obtain ⟨hnegS, hchildS, hdepS, hcardS⟩ := closure_biUnion_spec formClosure Proposition.size
    Formula.altDepth (fun _ _ => neg_mem_formClosure) (fun _ _ h _ => child_mem_formClosure h)
    (fun _ _ => depth_le_altDepth_of_mem_formClosure) card_filter_isNonemptyOr_formClosure_le
    hdepth hlt
  obtain ⟨E, hEfree, hhyp⟩ := hbuild _ hnegS hchildS hdepS hcardS
  exact not_refutable_of_treeKEval_frege ⟨hEfree, hnegS, hchildS, hdepS⟩
    (fun φ hφ _ hx => Finset.mem_biUnion.mpr ⟨φ, List.mem_toFinset.mpr hφ, hx⟩)
    hproof href hhyp

end Cslib.Logic.PL.Frege
