/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Krom
public import CslibFrontier.Logics.FirstOrder.Operator.TransitiveClosure.Definability
public import CslibFrontier.Logics.FirstOrder.Operator.Definability.Finite
import CslibFrontier.Foundations.Relation.Transport
import CslibFrontier.Tactic.FOOperator
import Mathlib.Data.Fintype.Order

/-!
# Existential second-order Krom sentences as transitive closure

Every SO∃-Krom sentence is equivalent to one FO(TC) sentence over the same base vocabulary,
uniformly over all finite structures in which two closed terms `c₀` and `c₁` denote distinct
elements (`Sentence.exists_tc_realize_iff`).

By `Sentence.realize_iff_implicationGraph` (Aspvall, Plass and Tarjan), truth of an SO∃-Krom
sentence `Φ` on a finite structure `M` holds iff no empty clause has a satisfied guard and no
ground atom `(i, x)` has both a path from `+(i, x)` to `-(i, x)` and a path back in the
implication graph `Φ.Implies M`. Mirroring the one-hot tagging of
`ESO.Horn.Sentence.exists_lfp_realize_iff`, each ground literal `(i, pol, x)` is encoded as a tuple
of width `t + 1 + a` (`t` one-hot coordinates for the relation variable `i`, `1` polarity
coordinate, and `a` argument coordinates padded with `c₀`). Distinctness of `c₀` and `c₁` makes
this encoding injective, so reflexive transitive closure of the first-order tagged implication-edge
relation coincides with `Relation.ReflTransGen (Φ.Implies M)` via
`Cslib.ForMathlib.Relation.reflTransGen_onFun_iff`.

## Main results

* `Cslib.Logic.ESO.Krom.Sentence.exists_tc_realize_iff`: every SO∃-Krom sentence has an equivalent
  FO(TC) sentence on all finite structures where `c₀` and `c₁` are distinct.

## References

* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], §3.2.4,
  Proposition 3.2.23 (Springer 2007 page numbers unverified), for the upper bound of the SO∃-Krom
  characterization of NL. Rather than grounding explicitly to a logspace 2-SAT transducer, this
  module translates directly into FO(TC) and reuses the library's native FO(TC) model checker.
* [E. Grädel, *Capturing complexity classes by fragments of second-order logic*][Gradel1992],
  for SO∃-Krom = NL. Section and theorem locators are unverified.
* [B. Aspvall, M. F. Plass, R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified boolean formulas*][AspvallPlassTarjan1979]
-/

public section

universe u v w t'

open FirstOrder Language

namespace Cslib.Logic.ESO.Krom.Sentence

open Cslib.Logic.FO
open Cslib.ForMathlib.Relation (reflTransGen_onFun_iff)

variable {L : Language.{u, v}} {Φ : Sentence L}

/-! ### Packing ground literals into tagged tuples -/

section Tagging

variable {M : Type w} {t a : ℕ}

/-- The tagged tuple of width `t + 1 + a` representing the ground literal `(i, pol, x)`: a one-hot
tag for `e i`, followed by a polarity coordinate (`c₁` for `true`, `c₀` for `false`), followed by
`x` padded with `c₀`. -/
private def tagLitTuple (e : Φ.Var → Fin t) (c₀ c₁ : M) (i : Φ.Var) (pol : Bool)
    (x : Fin (Φ.arity i) → M) : Fin (t + 1 + a) → M :=
  Fin.append
    (Fin.append (fun j => if j = e i then c₁ else c₀) (fun _ : Fin 1 => if pol then c₁ else c₀))
    fun p => if h : p.val < Φ.arity i then x ⟨p.val, h⟩ else c₀

/-- Encoding a ground literal `ℓ : GroundLit Φ M` as a tagged tuple. -/
private def tagGroundLit (e : Φ.Var → Fin t) (c₀ c₁ : M) (ℓ : GroundLit Φ M) :
    Fin (t + 1 + a) → M :=
  tagLitTuple e c₀ c₁ ℓ.1.1 ℓ.2 ℓ.1.2

/-- Literal tagging is injective when `e` is injective, the arities fit, and `c₀ ≠ c₁`. -/
private theorem tagGroundLit_injective {e : Φ.Var → Fin t} (he : Function.Injective e)
    {c₀ c₁ : M} (hc : c₀ ≠ c₁) (ha : ∀ i, Φ.arity i ≤ a) :
    Function.Injective (tagGroundLit (Φ := Φ) (a := a) e c₀ c₁) := by
  rintro ⟨⟨i, x⟩, p⟩ ⟨⟨i', x'⟩, p'⟩ h
  obtain rfl : i = i' := by
    by_contra hne
    have htag := congrFun h (Fin.castAdd a (Fin.castAdd 1 (e i)))
    simp only [tagGroundLit, tagLitTuple, Fin.append_left, ↓reduceIte, he.ne hne] at htag
    exact hc htag.symm
  obtain rfl : p = p' := by
    have hpol := congrFun h (Fin.castAdd a (Fin.natAdd t (0 : Fin 1)))
    simp only [tagGroundLit, tagLitTuple, Fin.append_left, Fin.append_right] at hpol
    cases p <;> cases p'
    · rfl
    · exact absurd hpol hc
    · exact absurd hpol.symm hc
    · rfl
  have hx : x = x' := funext fun q => by
    simpa only [tagGroundLit, tagLitTuple, Fin.append_right, Fin.val_mk, q.isLt, ↓reduceDIte,
      Fin.eta] using congrFun h (Fin.natAdd (t + 1) ⟨q.val, q.isLt.trans_le (ha i)⟩)
  subst hx
  rfl

/-- The tagged implication-graph step relation on `(Fin (t + 1 + a) → M)`. -/
private def tagImpStep [L.Structure M] (e : Φ.Var → Fin t) (c₀ c₁ : M)
    (u v : Fin (t + 1 + a) → M) : Prop :=
  ∃ ℓ ℓ' : GroundLit Φ M, Φ.Implies M ℓ ℓ' ∧
    tagGroundLit e c₀ c₁ ℓ = u ∧ tagGroundLit e c₀ c₁ ℓ' = v

/-- Reachability in the tagged implication graph coincides with reachability in `Φ.Implies M`. -/
private theorem reflTransGen_tagImpStep_iff [L.Structure M] {e : Φ.Var → Fin t}
    (he : Function.Injective e) {c₀ c₁ : M} (hc : c₀ ≠ c₁) (ha : ∀ i, Φ.arity i ≤ a)
    (ℓ ℓ' : GroundLit Φ M) :
    Relation.ReflTransGen (tagImpStep (Φ := Φ) (a := a) e c₀ c₁)
        (tagGroundLit e c₀ c₁ ℓ) (tagGroundLit e c₀ c₁ ℓ') ↔
      Relation.ReflTransGen (Φ.Implies M) ℓ ℓ' := by
  have hinj := tagGroundLit_injective (Φ := Φ) (a := a) he hc ha
  have hrange : ∀ y, Relation.ReflTransGen (tagImpStep (Φ := Φ) (a := a) e c₀ c₁)
      (tagGroundLit e c₀ c₁ ℓ) y → ∃ m, tagGroundLit (a := a) e c₀ c₁ m = y := by
    intro y hy
    rcases hy with _ | ⟨_, ⟨_, m, _, _, rfl⟩⟩
    exacts [⟨ℓ, rfl⟩, ⟨m, rfl⟩]
  have hpull : (fun x y => tagImpStep (Φ := Φ) (a := a) e c₀ c₁
      (tagGroundLit e c₀ c₁ x) (tagGroundLit e c₀ c₁ y)) = Φ.Implies M := by
    funext x y
    exact propext ⟨fun ⟨a, b, hab, ha', hb'⟩ => by
      cases hinj ha'
      cases hinj hb'
      exact hab, fun h => ⟨x, y, h, rfl, rfl⟩⟩
  rw [← hpull]
  exact (reflTransGen_onFun_iff hinj hrange).symm

/-- Unfolded clause-level characterization of `tagImpStep`, directly expressible in FO. -/
private theorem tagImpStep_iff [L.Structure M] (e : Φ.Var → Fin t) (c₀ c₁ : M)
    (u v : Fin (t + 1 + a) → M) :
    tagImpStep (Φ := Φ) (a := a) e c₀ c₁ u v ↔
      ∃ C ∈ Φ.clauses, ∃ w : Fin C.width → M, C.guard.Realize w ∧
        match C.lit₁?, C.lit₂? with
        | none, none => False
        | some l₁, none =>
            tagLitTuple e c₀ c₁ l₁.atom.rel (!l₁.pol) (w ∘ l₁.atom.args) = u ∧
            tagLitTuple e c₀ c₁ l₁.atom.rel l₁.pol (w ∘ l₁.atom.args) = v
        | none, some l₂ =>
            tagLitTuple e c₀ c₁ l₂.atom.rel (!l₂.pol) (w ∘ l₂.atom.args) = u ∧
            tagLitTuple e c₀ c₁ l₂.atom.rel l₂.pol (w ∘ l₂.atom.args) = v
        | some l₁, some l₂ =>
            (tagLitTuple e c₀ c₁ l₁.atom.rel (!l₁.pol) (w ∘ l₁.atom.args) = u ∧
             tagLitTuple e c₀ c₁ l₂.atom.rel l₂.pol (w ∘ l₂.atom.args) = v) ∨
            (tagLitTuple e c₀ c₁ l₂.atom.rel (!l₂.pol) (w ∘ l₂.atom.args) = u ∧
             tagLitTuple e c₀ c₁ l₁.atom.rel l₁.pol (w ∘ l₁.atom.args) = v) := by
  constructor
  · rintro ⟨ℓ, ℓ', ⟨C, hC, w, hg, hcase⟩, rfl, rfl⟩
    refine ⟨C, hC, w, hg, ?_⟩
    cases h₁ : C.lit₁? <;> cases h₂ : C.lit₂? <;> rw [h₁, h₂] at hcase
    · exact hcase
    · rcases hcase with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rcases hcase with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · rintro ⟨C, hC, w, hg, hcase⟩
    cases h₁ : C.lit₁? <;> cases h₂ : C.lit₂? <;> rw [h₁, h₂] at hcase
    · exact False.elim hcase
    · rename_i l₁
      refine ⟨(l₁.ground w).negate, l₁.ground w, ⟨C, hC, w, hg, ?_⟩, hcase.1, hcase.2⟩
      rw [h₁, h₂]
      exact ⟨rfl, rfl⟩
    · rename_i l₂
      refine ⟨(l₂.ground w).negate, l₂.ground w, ⟨C, hC, w, hg, ?_⟩, hcase.1, hcase.2⟩
      rw [h₁, h₂]
      exact ⟨rfl, rfl⟩
    · rename_i l₁ l₂
      rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨(l₁.ground w).negate, l₂.ground w, ⟨C, hC, w, hg, ?_⟩, hu, hv⟩
        rw [h₁, h₂]
        exact Or.inl ⟨rfl, rfl⟩
      · refine ⟨(l₂.ground w).negate, l₁.ground w, ⟨C, hC, w, hg, ?_⟩, hu, hv⟩
        rw [h₁, h₂]
        exact Or.inr ⟨rfl, rfl⟩

end Tagging

/-! ### Definability of the tagged implication graph in FO(TC) -/

section Definability

open Operator

/-- The term tuple denoting `tagLitTuple e c₀ c₁ i pol (v ∘ args)`. -/
private def tagLitTerms {t a : ℕ} {β : Type*} (e : Φ.Var → Fin t) (c₀ c₁ : L.Term Empty)
    (i : Φ.Var) (pol : Bool) (args : Fin (Φ.arity i) → β) : Fin (t + 1 + a) → L.Term β :=
  Fin.append
    (Fin.append
      (fun j => if j = e i then c₁.relabel Empty.elim else c₀.relabel Empty.elim)
      (fun _ : Fin 1 => if pol then c₁.relabel Empty.elim else c₀.relabel Empty.elim))
    fun p => if h : p.val < Φ.arity i then .var (args ⟨p.val, h⟩) else c₀.relabel Empty.elim

private theorem realize_tagLitTerms {t a : ℕ} {β : Type*} {N : Type*} [L.Structure N]
    (e : Φ.Var → Fin t) (c₀ c₁ : L.Term Empty) (i : Φ.Var) (pol : Bool)
    (args : Fin (Φ.arity i) → β) (v : β → N) :
    (fun p => (tagLitTerms (a := a) e c₀ c₁ i pol args p).realize v) =
      tagLitTuple e (c₀.realize Empty.elim) (c₁.realize Empty.elim) i pol (v ∘ args) := by
  have hconst (c : L.Term Empty) :
      (c.relabel Empty.elim).realize v = c.realize (Empty.elim : Empty → N) := by
    rw [Term.realize_relabel]
    exact congrArg c.realize (Subsingleton.elim _ _)
  funext p
  refine Fin.addCases (fun q => ?_) (fun q => ?_) p
  · refine Fin.addCases (fun r => ?_) (fun r => ?_) q <;>
      simp only [tagLitTerms, tagLitTuple, Fin.append_left, Fin.append_right]
    · split_ifs <;> exact hconst _
    · split_ifs <;> exact hconst _
  · simp only [tagLitTerms, tagLitTuple, Fin.append_right]
    split_ifs
    exacts [rfl, hconst _]

variable {ι : Type t'} {M : ι → Type w} [∀ m, L.Structure (M m)]

private theorem definable_exists_mem {α β : Type*} (l : List β)
    {P : β → ∀ m, (α → M m) → Prop}
    (hP : ∀ b ∈ l, Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
      (fun _ => ScopedEnv.empty) (P b)) :
    Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
      (fun _ => ScopedEnv.empty) (fun m v => ∃ b ∈ l, P b m v) := by
  refine ((Operator.Definable.forall_mem l fun b hb => (hP b hb).neg).neg).congr fun _ _ => ?_
  simp only [not_forall, not_not, exists_prop]

private theorem definable_iAll {α β : Type*} [Finite β]
    {P : β → ∀ m, (α → M m) → Prop}
    (hP : ∀ b, Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
      (fun _ => ScopedEnv.empty) (P b)) :
    Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
      (fun _ => ScopedEnv.empty) (fun m v => ∀ b, P b m v) := by
  classical
  let _ := Fintype.ofFinite β
  refine (Operator.Definable.forall_mem (Finset.univ : Finset β).toList fun b _ => hP b).congr
    fun _ _ => ?_
  simp only [Finset.mem_toList, Finset.mem_univ, true_implies]

/-- Helper: equality of a tagged literal term tuple with a free tuple of variables is definable. -/
private theorem eq_tagLitTuple_definable {t a : ℕ} {α : Type*} (e : Φ.Var → Fin t)
    (c₀ c₁ : L.Term Empty) (i : Φ.Var) (pol : Bool) (args : Fin (Φ.arity i) → α)
    (tgt : Fin (t + 1 + a) → α) :
    Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
      (fun _ => ScopedEnv.empty)
      (fun m (v : α → M m) =>
        tagLitTuple (a := a) e (c₀.realize Empty.elim) (c₁.realize Empty.elim) i pol (v ∘ args) =
          fun p => v (tgt p)) := by
  refine (definable_iAll (M := M) fun p =>
    Operator.Definable.equal (tagLitTerms (a := a) e c₀ c₁ i pol args p) (.var (tgt p))).congr
    fun m v => ?_
  rw [← funext_iff]
  exact Iff.of_eq (congrArg (· = fun p => v (tgt p)) (realize_tagLitTerms e c₀ c₁ i pol args v))

/-- The tagged implication step relation is uniformly FO(TC)-definable (in fact, FO-definable). -/
private theorem tagImpStep_definable {t a : ℕ} {α : Type*} (e : Φ.Var → Fin t)
    (c₀ c₁ : L.Term Empty) :
    Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
      (fun _ => ScopedEnv.empty)
      (fun m (v : α ⊕ Fin (2 * (t + 1 + a)) → M m) =>
        tagImpStep (Φ := Φ) (a := a) e (c₀.realize Empty.elim) (c₁.realize Empty.elim)
          (TC.left (v ∘ Sum.inr)) (TC.right (v ∘ Sum.inr))) := by
  simp only [tagImpStep_iff]
  apply definable_exists_mem
  intro C _
  apply Operator.Definable.exs
  have hguard : Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
      (fun _ => ScopedEnv.empty)
      (fun m (v : (α ⊕ Fin (2 * (t + 1 + a))) ⊕ Fin C.width → M m) =>
        C.guard.Realize (v ∘ Sum.inr)) :=
    (Operator.Definable.ofFO (C.guard.relabel Sum.inr)).congr fun _ _ => Formula.realize_relabel
  let leftIdx (p : Fin (t + 1 + a)) : (α ⊕ Fin (2 * (t + 1 + a))) ⊕ Fin C.width :=
    .inl (.inr (Fin.cast (Nat.two_mul _).symm (Fin.castAdd _ p)))
  let rightIdx (p : Fin (t + 1 + a)) : (α ⊕ Fin (2 * (t + 1 + a))) ⊕ Fin C.width :=
    .inl (.inr (Fin.cast (Nat.two_mul _).symm (Fin.natAdd _ p)))
  have heqL (l : Lit Φ.arity (Fin C.width)) (pol : Bool) :=
    eq_tagLitTuple_definable (M := M) (a := a) e c₀ c₁ l.atom.rel pol (Sum.inr ∘ l.atom.args)
      leftIdx
  have heqR (l : Lit Φ.arity (Fin C.width)) (pol : Bool) :=
    eq_tagLitTuple_definable (M := M) (a := a) e c₀ c₁ l.atom.rel pol (Sum.inr ∘ l.atom.args)
      rightIdx
  cases h₁ : C.lit₁? <;> cases h₂ : C.lit₂?
  · exact (hguard.conj Operator.Definable.falsity).congr fun _ _ => Iff.rfl
  · rename_i l₂
    exact (hguard.conj ((heqL l₂ (!l₂.pol)).conj (heqR l₂ l₂.pol))).congr fun _ _ => Iff.rfl
  · rename_i l₁
    exact (hguard.conj ((heqL l₁ (!l₁.pol)).conj (heqR l₁ l₁.pol))).congr fun _ _ => Iff.rfl
  · rename_i l₁ l₂
    exact (hguard.conj (((heqL l₁ (!l₁.pol)).conj (heqR l₂ l₂.pol)).disj
      ((heqL l₂ (!l₂.pol)).conj (heqR l₁ l₁.pol)))).congr fun _ _ => Iff.rfl

/-- Absence of satisfied empty clauses is uniformly FO(TC)-definable (in fact, FO-definable). -/
private theorem not_hasEmptyClause_definable (Φ : Sentence L) :
    Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
      (fun _ => ScopedEnv.empty)
      (fun m (_ : Empty → M m) => ¬ Φ.HasEmptyClause (M m)) := by
  have hrewrite (m : ι) :
      ¬ Φ.HasEmptyClause (M m) ↔
        ∀ C ∈ Φ.clauses, C.lit₁? = none ∧ C.lit₂? = none →
          ¬ ∃ v : Fin C.width → M m, C.guard.Realize v := by
    simp only [HasEmptyClause, not_exists, not_and]
    exact ⟨fun h C hC ⟨h1, h2⟩ v hv => h C hC h1 h2 v hv,
      fun h C hC h1 h2 v hv => h C hC ⟨h1, h2⟩ v hv⟩
  refine (Operator.Definable.forall_mem Φ.clauses fun C _ => ?_).congr fun m _ =>
    (hrewrite m).symm
  cases h₁ : C.lit₁? <;> cases h₂ : C.lit₂?
  · have hg : Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
        (fun _ => ScopedEnv.empty)
        (fun m (v : Empty ⊕ Fin C.width → M m) => C.guard.Realize (v ∘ Sum.inr)) :=
      (Operator.Definable.ofFO (C.guard.relabel Sum.inr)).congr fun _ _ => Formula.realize_relabel
    refine (Operator.Definable.exs (P := fun m (_ : Empty → M m) xs => C.guard.Realize xs)
      hg).neg.congr fun _ _ => ?_
    simp only [true_and, true_implies]
  · exact Operator.Definable.truth.congr fun _ _ => by simp only [reduceCtorEq, and_false,
      false_implies]
  · exact Operator.Definable.truth.congr fun _ _ => by simp only [reduceCtorEq, false_and,
      false_implies]
  · exact Operator.Definable.truth.congr fun _ _ => by simp only [reduceCtorEq, and_self,
      false_implies]

end Definability

/-! ### The equivalent FO(TC) sentence -/

variable {ι : Type t'} {M : ι → Type w} [∀ m, Finite (M m)] [∀ m, L.Structure (M m)]

/-- **SO∃-Krom sentences are FO(TC) sentences on finite structures.** For closed terms `c₀` and
`c₁` of the base vocabulary, one FO(TC) sentence is equivalent to `Φ` on every finite structure in
which `c₀` and `c₁` denote distinct elements. -/
theorem exists_tc_realize_iff (Φ : Sentence L) (c₀ c₁ : L.Term Empty)
    (hc : ∀ m, c₀.realize (M := M m) Empty.elim ≠ c₁.realize Empty.elim) :
    ∃ φ : Operator.Formula L TC.shape [] Empty, ∀ m,
      φ.Realize (M := M m) TC.interpretation ScopedEnv.empty Empty.elim ↔
        Φ.Realize (M m) := by
  classical
  let _ := Fintype.ofFinite Φ.Var
  obtain ⟨t, ⟨e⟩⟩ := Finite.exists_equiv_fin Φ.Var
  obtain ⟨a, ha⟩ := Finite.exists_le Φ.arity
  have hNoCycle : Operator.Definable (L := L) TC.policy M (fun _ => TC.interpretation)
      (fun _ => ScopedEnv.empty)
      (fun m (_ : Empty → M m) =>
        ∀ i : Φ.Var, ¬ ∃ x : Fin (Φ.arity i) → M m,
          Relation.ReflTransGen (Φ.Implies (M m)) (⟨i, x⟩, true) (⟨i, x⟩, false) ∧
          Relation.ReflTransGen (Φ.Implies (M m)) (⟨i, x⟩, false) (⟨i, x⟩, true)) := by
    apply definable_iAll
    intro i
    have hStep := tagImpStep_definable (Φ := Φ) (M := M) (a := a)
      (α := Empty ⊕ Fin (Φ.arity i)) e c₀ c₁
    have hReach (p₁ p₂ : Bool) : Operator.Definable (L := L) TC.policy M
        (fun _ => TC.interpretation) (fun _ => ScopedEnv.empty)
        (fun m (v : Empty ⊕ Fin (Φ.arity i) → M m) =>
          Relation.ReflTransGen (Φ.Implies (M m)) (⟨i, v ∘ Sum.inr⟩, p₁)
            (⟨i, v ∘ Sum.inr⟩, p₂)) :=
      (TC.definable_tc_relation
        (tagLitTerms (a := a) e c₀ c₁ i p₁ Sum.inr)
        (tagLitTerms (a := a) e c₀ c₁ i p₂ Sum.inr) hStep).congr fun m v => by
          rw [realize_tagLitTerms, realize_tagLitTerms]
          exact reflTransGen_tagImpStep_iff e.injective (hc m) ha (⟨i, v ∘ Sum.inr⟩, p₁)
            (⟨i, v ∘ Sum.inr⟩, p₂)
    exact (Operator.Definable.exs
      (P := fun m (_ : Empty → M m) x =>
        Relation.ReflTransGen (Φ.Implies (M m)) (⟨i, x⟩, true) (⟨i, x⟩, false) ∧
        Relation.ReflTransGen (Φ.Implies (M m)) (⟨i, x⟩, false) (⟨i, x⟩, true))
      ((hReach true false).conj (hReach false true))).neg
  obtain ⟨φ, -, hreal⟩ := (not_hasEmptyClause_definable (M := M) Φ).conj hNoCycle
  refine ⟨φ, fun m => (hreal m Empty.elim).trans ?_⟩
  rw [Φ.realize_iff_implicationGraph]
  simp only [Sigma.forall, not_exists]

end Cslib.Logic.ESO.Krom.Sentence
