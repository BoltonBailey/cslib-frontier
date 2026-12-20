/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Basic
public import CslibFrontier.Logics.SecondOrder.Projection
public import CslibFrontier.Logics.SecondOrder.Reduction
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Second-order quantifier alternation hierarchy and prenex normalization

A prenex alternating second-order sentence (`Cslib.Logic.SO.PrefixSentence L q k`) consists of `k`
alternating finite blocks of second-order relation quantifiers, starting with existential
quantification when `q = true` and universal quantification when `q = false`, followed by a
first-order sentence matrix [Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999].
Classes of finite structures defined by `PrefixSentence L true k` form the level
`Σ_k^1` (`Cslib.Logic.SO.SigmaOneDefinable k`), and those defined by `PrefixSentence L false k`
form `Π_k^1` (`Cslib.Logic.SO.PiOneDefinable k`).

Every full second-order sentence (`Cslib.Logic.SO.Sentence L`) admits an equivalent prenex
alternating sentence (`Cslib.Logic.SO.Sentence.exists_prefixSentence`), on arbitrary (finite or
infinite, empty or nonempty) structures. To pull a first-order universal quantifier `∀ x` outside a
second-order quantifier prefix without requiring nonemptiness or relational signatures, we
universally quantify a unary relation `X` constrained to be a singleton (`∃! x, X(x)`) and guard
the inner first-order matrix by `∀ x, X(x) → …`. This gives exact prenex normalization for both
unordered (`Cslib.Logic.SO.definable_iff_exists_sigmaOneDefinable`) and canonically ordered
(`Cslib.Logic.SO.Ordered.soDefinable_iff_exists_sigmaOneDefinable`) second-order definability.

## Main definitions

* `Cslib.Logic.SO.PrefixSentence`, `Cslib.Logic.SO.PrefixSentence.Realize`: prenex alternating
  second-order sentences with `k` alternating relation blocks and their semantics.
* `Cslib.Logic.SO.PrefixSentence.toSentence`, `.neg`, `.onLHom`, `.project`, `.withLinearOrder`:
  embedding into full `SO`, quantifier duality, language pushforward, block absorption, and
  linear-order quantification preserving exact alternation depth for `k ≥ 1`.
* `Cslib.Logic.FO.Interpretation.onPrefixSentence`: exact-level pullback of a `PrefixSentence`
  along a first-order interpretation.
* `Cslib.Logic.SO.SigmaOneDefinable`, `Cslib.Logic.SO.PiOneDefinable`: the `Σ_k^1` and `Π_k^1`
  definability hierarchies on unordered finite structures.
* `Cslib.Logic.SO.Ordered.SigmaOneDefinable`, `Cslib.Logic.SO.Ordered.PiOneDefinable`,
  `Cslib.Logic.SO.Ordered.SODefinable`: the corresponding hierarchies on canonically ordered
  structures.

## Main results

* `Cslib.Logic.SO.PrefixSentence.realize_toSentence`, `.realize_neg`, `.realize_iff_of_equiv`:
  semantic preservation, duality, and isomorphism invariance.
* `Cslib.Logic.FO.Interpretation.realize_onPrefixSentence`: first-order interpretation pullback
  preserves exact alternation depth `k` and polarity `q`.
* `Cslib.Logic.SO.Sentence.exists_prefixSentence`: second-order prenex normalization for every
  `SO.Sentence L`.
* `Cslib.Logic.SO.definable_iff_exists_sigmaOneDefinable`,
  `Cslib.Logic.SO.Ordered.soDefinable_iff_exists_sigmaOneDefinable`: `SO = ⋃ k, Σ_k^1` on both
  unordered and ordered finite structures.
* `Cslib.Logic.SO.Ordered.SODefinable.compl`: ordered second-order definability is closed under
  complement.

## References

* [L. Stockmeyer, *The polynomial-time hierarchy*][Stockmeyer1976]
* [N. Immerman, *Descriptive Complexity*, Chapter 7][Immerman1999]
-/

public section

universe u v u' v' w w'

namespace Cslib.Logic.SO

open FirstOrder Language Structure CategoryTheory

/-! ### Prenex alternating second-order sentences -/

/-- A prenex alternating second-order sentence with `k` alternating finite blocks of relation
quantifiers over a first-order matrix: the outermost block is existential when `q = true` and
universal when `q = false`. -/
inductive PrefixSentence : Language.{u, v} → Bool → ℕ → Type (max (u + 1) (v + 1)) where
  /-- A first-order sentence (`0` second-order quantifier blocks). -/
  | nil {L : Language.{u, v}} {q : Bool} (φ : L.Sentence) : PrefixSentence L q 0
  /-- One second-order relation-quantifier block of polarity `q` followed by `k` alternating
  blocks. -/
  | cons {L : Language.{u, v}} {q : Bool} {k : ℕ} {ι : Type} (_ : Finite ι) (arity : ι → ℕ)
      (ψ : PrefixSentence (L.sum (ESO.varLanguage arity)) (!q) k) : PrefixSentence L q (k + 1)

namespace PrefixSentence

/-- Satisfaction of a prenex alternating second-order sentence in an `L`-structure `M`. -/
@[expose] def Realize : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    PrefixSentence L q k → (M : Type w) → [L.Structure M] → Prop
  | _, _, _, .nil φ, M, _ => M ⊨ φ
  | _, true, _, .cons _ arity ψ, M, _ =>
    ∃ R : ∀ i, Set (Fin (arity i) → M),
      letI := ESO.varLanguage.structure R
      ψ.Realize M
  | _, false, _, .cons _ arity ψ, M, _ =>
    ∀ R : ∀ i, Set (Fin (arity i) → M),
      letI := ESO.varLanguage.structure R
      ψ.Realize M

/-- Embed a prenex alternating sentence into full second-order logic (`SO.Sentence`). -/
@[expose]
def toSentence : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    PrefixSentence L q k → Sentence L
  | _, _, _, .nil φ => .ofFirstOrder φ
  | _, true, _, .cons hfin arity ψ =>
    letI := hfin
    BoundedFormula.exRel arity ψ.toSentence
  | _, false, _, .cons hfin arity ψ => BoundedFormula.allRel hfin arity ψ.toSentence

/-- Embedding a prenex sentence into full `SO` preserves satisfaction. -/
@[simp]
theorem realize_toSentence : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (Φ : PrefixSentence L q k) → (M : Type w) → [L.Structure M] →
    (Φ.toSentence.Realize M ↔ Φ.Realize M)
  | _, _, _, .nil φ, M, _ => by
    simp only [toSentence, Sentence.Realize, BoundedFormula.Realize, Realize,
      FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  | _, false, _, .cons hfin arity ψ, M, _ => by
    simp only [toSentence, Sentence.Realize, BoundedFormula.Realize, Realize]
    exact forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_toSentence ψ M
  | _, true, _, .cons hfin arity ψ, M, _ => by
    have := hfin
    simp only [toSentence, Sentence.Realize, BoundedFormula.realize_exRel, Realize]
    exact exists_congr fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_toSentence ψ M

/-- Embed an `ESO.Sentence` as a `Σ_1^1` (`q = true, k = 1`) prenex sentence. -/
@[expose]
def ofESO {L : Language.{u, v}} (Φ : ESO.Sentence L) : PrefixSentence L true 1 :=
  .cons inferInstance Φ.arity (.nil Φ.matrix)

@[simp]
theorem realize_ofESO {L : Language.{u, v}} (Φ : ESO.Sentence L)
    (M : Type w) [L.Structure M] :
    (ofESO Φ).Realize M ↔ Φ.Realize M :=
  Iff.rfl

/-- Negate a prenex alternating sentence by flipping every quantifier block and negating the
first-order matrix. -/
@[expose]
def neg : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    PrefixSentence L q k → PrefixSentence L (!q) k
  | _, _, _, .nil φ => .nil (∼φ)
  | _, _, _, .cons hfin arity ψ => .cons hfin arity ψ.neg

/-- **Quantifier duality for prenex sentences**: `Φ.neg` holds iff `Φ` does not. -/
@[simp]
theorem realize_neg : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (Φ : PrefixSentence L q k) → (M : Type w) → [L.Structure M] →
    (Φ.neg.Realize M ↔ ¬ Φ.Realize M)
  | _, _, _, .nil φ, M, _ => Sentence.realize_not M
  | _, false, _, .cons hfin arity ψ, M, _ => by
    classical
    simp only [neg, Realize, not_forall]
    exact exists_congr fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_neg ψ M
  | _, true, _, .cons hfin arity ψ, M, _ => by
    classical
    simp only [neg, Realize, not_exists]
    exact forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_neg ψ M

/-- Push a prenex sentence forward along a language homomorphism `f : L →ᴸ L'`. -/
@[expose]
def onLHom : {L L' : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (L →ᴸ L') → PrefixSentence L q k → PrefixSentence L' q k
  | _, _, _, _, f, .nil φ => .nil (f.onSentence φ)
  | _, _, _, _, f, .cons hfin arity ψ => .cons hfin arity (ψ.onLHom (LHom.sumMap f (LHom.id _)))

/-- Pushing forward along an expansion preserves satisfaction. -/
theorem realize_onLHom : {L L' : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (f : L →ᴸ L') → (Φ : PrefixSentence L q k) → (M : Type w) →
    [L.Structure M] → [L'.Structure M] → [f.IsExpansionOn M] →
    ((Φ.onLHom f).Realize M ↔ Φ.Realize M)
  | _, _, _, _, f, .nil φ, M, _, _, _ => LHom.realize_onSentence M f φ
  | _, _, false, _, f, .cons hfin arity ψ, M, _, _, _ =>
    forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_onLHom (LHom.sumMap f (LHom.id _)) ψ M
  | _, _, true, _, f, .cons hfin arity ψ, M, _, _, _ =>
    exists_congr fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_onLHom (LHom.sumMap f (LHom.id _)) ψ M

/-- Prepend a vacuous empty relation block, flipping the outer polarity and incrementing `k`. -/
@[expose]
def padStart {L : Language.{u, v}} {q : Bool} {k : ℕ}
    (Φ : PrefixSentence L q k) : PrefixSentence L (!q) (k + 1) :=
  .cons (ι := Empty) inferInstance Empty.elim (by
    rw [Bool.not_not]
    exact Φ.onLHom LHom.sumInl)

@[simp]
theorem realize_padStart {L : Language.{u, v}} {q : Bool} {k : ℕ}
    (Φ : PrefixSentence L q k) (M : Type w) [L.Structure M] :
    Φ.padStart.Realize M ↔ Φ.Realize M := by
  cases q
  · change (∃ R : ∀ i : Empty, Set (Fin (Empty.elim i) → M),
      letI := ESO.varLanguage.structure R
      (Φ.onLHom LHom.sumInl).Realize M) ↔ Φ.Realize M
    refine ⟨fun ⟨R, hR⟩ => ?_, fun h => ?_⟩
    · let _ := ESO.varLanguage.structure R
      exact (Φ.realize_onLHom LHom.sumInl M).1 hR
    · refine ⟨fun i => i.elim, ?_⟩
      let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) fun i => i.elim
      exact (Φ.realize_onLHom LHom.sumInl M).2 h
  · change (∀ R : ∀ i : Empty, Set (Fin (Empty.elim i) → M),
      letI := ESO.varLanguage.structure R
      (Φ.onLHom LHom.sumInl).Realize M) ↔ Φ.Realize M
    refine ⟨fun h => ?_, fun h R => ?_⟩
    · let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) fun i => i.elim
      exact (Φ.realize_onLHom LHom.sumInl M).1 (h fun i => i.elim)
    · let _ := ESO.varLanguage.structure R
      exact (Φ.realize_onLHom LHom.sumInl M).2 h

/-- Append a vacuous empty relation block at the end of the prefix, preserving polarity and
incrementing `k`. -/
@[expose]
def padEnd : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    PrefixSentence L q k → PrefixSentence L q (k + 1)
  | _, _, _, .nil φ => .cons (ι := Empty) inferInstance Empty.elim (.nil (LHom.sumInl.onSentence φ))
  | _, _, _, .cons hfin arity ψ => .cons hfin arity ψ.padEnd

private theorem realize_padEnd : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (Φ : PrefixSentence L q k) → (M : Type w) → [L.Structure M] →
    (Φ.padEnd.Realize M ↔ Φ.Realize M)
  | _, false, _, .nil φ, M, _ => by
    simp only [padEnd, Realize]
    refine ⟨fun h => ?_, fun h R => ?_⟩
    · let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) fun i => i.elim
      exact (LHom.realize_onSentence M LHom.sumInl φ).1 (h fun i => i.elim)
    · let _ := ESO.varLanguage.structure R
      exact (LHom.realize_onSentence M LHom.sumInl φ).2 h
  | _, true, _, .nil φ, M, _ => by
    simp only [padEnd, Realize]
    refine ⟨fun ⟨R, hR⟩ => ?_, fun h => ?_⟩
    · let _ := ESO.varLanguage.structure R
      exact (LHom.realize_onSentence M LHom.sumInl φ).1 hR
    · refine ⟨fun i => i.elim, ?_⟩
      let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) fun i => i.elim
      exact (LHom.realize_onSentence M LHom.sumInl φ).2 h
  | _, false, _, .cons hfin arity ψ, M, _ =>
    forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_padEnd ψ M
  | _, true, _, .cons hfin arity ψ, M, _ =>
    exists_congr fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_padEnd ψ M

/-- Append `d` vacuous empty relation blocks at the end of the prefix. -/
@[expose]
def padBy {L : Language.{u, v}} {q : Bool} {k : ℕ} :
    (d : ℕ) → PrefixSentence L q k → PrefixSentence L q (k + d)
  | 0, Φ => Φ
  | d + 1, Φ => (Φ.padBy d).padEnd

private theorem realize_padBy {L : Language.{u, v}} {q : Bool} {k : ℕ} (d : ℕ)
    (Φ : PrefixSentence L q k) (M : Type w) [L.Structure M] :
    (Φ.padBy d).Realize M ↔ Φ.Realize M := by
  induction d with
  | zero => rfl
  | succ d ih => rw [padBy, realize_padEnd, ih]

private theorem realize_cast_k {L : Language.{u, v}} {q : Bool} {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (Φ : PrefixSentence L q k₁) (M : Type w) [L.Structure M] :
    (h ▸ Φ).Realize M ↔ Φ.Realize M := by
  subst h; rfl

/-- Pad a prenex sentence with trailing empty blocks up to `k' ≥ k`, preserving polarity `q`. -/
@[expose]
def padTo {L : Language.{u, v}} {q : Bool} {k k' : ℕ} (h : k ≤ k')
    (Φ : PrefixSentence L q k) : PrefixSentence L q k' :=
  Nat.add_sub_of_le h ▸ Φ.padBy (k' - k)

@[simp]
theorem realize_padTo {L : Language.{u, v}} {q : Bool} {k k' : ℕ} (h : k ≤ k')
    (Φ : PrefixSentence L q k) (M : Type w) [L.Structure M] :
    (Φ.padTo h).Realize M ↔ Φ.Realize M :=
  (realize_cast_k (Nat.add_sub_of_le h) (Φ.padBy (k' - k)) M).trans (realize_padBy (k' - k) Φ M)

/-! ### Pushing base first-order guards into the matrix -/

/-- Conjoin a base-language first-order sentence `θ` into the inner first-order matrix, preserving
exact `(q, k)`. Because every relation-block type is inhabited by empty relations, `θ` commutes
past both `∃ R` and `∀ R` even on empty structures. -/
@[expose]
def andFO : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    L.Sentence → PrefixSentence L q k → PrefixSentence L q k
  | _, _, _, θ, .nil φ => .nil (θ ⊓ φ)
  | _, _, _, θ, .cons hfin arity ψ => .cons hfin arity (ψ.andFO (LHom.sumInl.onSentence θ))

@[simp]
theorem realize_andFO : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (θ : L.Sentence) → (Φ : PrefixSentence L q k) → (M : Type w) → [L.Structure M] →
    ((Φ.andFO θ).Realize M ↔ (M ⊨ θ) ∧ Φ.Realize M)
  | _, _, _, θ, .nil φ, M, _ => Sentence.realize_inf M
  | _, false, _, θ, .cons hfin arity ψ, M, _ => by
    simp only [andFO, Realize]
    have hsub (R : ∀ i, Set (Fin (arity i) → M)) :
        (letI := ESO.varLanguage.structure R;
          (ψ.andFO (LHom.sumInl.onSentence θ)).Realize M) ↔
          (M ⊨ θ) ∧ (letI := ESO.varLanguage.structure R; ψ.Realize M) := by
      let _ := ESO.varLanguage.structure R
      rw [realize_andFO, LHom.realize_onSentence]
    simp_rw [hsub]
    exact ⟨fun h => ⟨(h fun _ => ∅).1, fun R => (h R).2⟩, fun ⟨hθ, hψ⟩ R => ⟨hθ, hψ R⟩⟩
  | _, true, _, θ, .cons hfin arity ψ, M, _ => by
    simp only [andFO, Realize]
    have hsub (R : ∀ i, Set (Fin (arity i) → M)) :
        (letI := ESO.varLanguage.structure R;
          (ψ.andFO (LHom.sumInl.onSentence θ)).Realize M) ↔
          (M ⊨ θ) ∧ (letI := ESO.varLanguage.structure R; ψ.Realize M) := by
      let _ := ESO.varLanguage.structure R
      rw [realize_andFO, LHom.realize_onSentence]
    simp_rw [hsub]
    exact ⟨fun ⟨R, hθ, hψ⟩ => ⟨hθ, R, hψ⟩, fun ⟨hθ, R, hψ⟩ => ⟨R, hθ, hψ⟩⟩

/-- Disjoin a base-language first-order sentence `θ` into the inner first-order matrix, preserving
exact `(q, k)`. -/
@[expose]
def orFO : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    L.Sentence → PrefixSentence L q k → PrefixSentence L q k
  | _, _, _, θ, .nil φ => .nil (θ ⊔ φ)
  | _, _, _, θ, .cons hfin arity ψ => .cons hfin arity (ψ.orFO (LHom.sumInl.onSentence θ))

@[simp]
theorem realize_orFO : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (θ : L.Sentence) → (Φ : PrefixSentence L q k) → (M : Type w) → [L.Structure M] →
    ((Φ.orFO θ).Realize M ↔ (M ⊨ θ) ∨ Φ.Realize M)
  | _, _, _, θ, .nil φ, M, _ => Sentence.realize_sup M
  | _, false, _, θ, .cons hfin arity ψ, M, _ => by
    classical
    simp only [orFO, Realize]
    have hsub (R : ∀ i, Set (Fin (arity i) → M)) :
        (letI := ESO.varLanguage.structure R;
          (ψ.orFO (LHom.sumInl.onSentence θ)).Realize M) ↔
          (M ⊨ θ) ∨ (letI := ESO.varLanguage.structure R; ψ.Realize M) := by
      let _ := ESO.varLanguage.structure R
      rw [realize_orFO, LHom.realize_onSentence]
    simp_rw [hsub]
    exact ⟨fun h => by
      by_cases hθ : M ⊨ θ
      · exact Or.inl hθ
      · exact Or.inr fun R => (h R).resolve_left hθ,
      fun h R => h.imp_right fun hψ => hψ R⟩
  | _, true, _, θ, .cons hfin arity ψ, M, _ => by
    simp only [orFO, Realize]
    have hsub (R : ∀ i, Set (Fin (arity i) → M)) :
        (letI := ESO.varLanguage.structure R;
          (ψ.orFO (LHom.sumInl.onSentence θ)).Realize M) ↔
          (M ⊨ θ) ∨ (letI := ESO.varLanguage.structure R; ψ.Realize M) := by
      let _ := ESO.varLanguage.structure R
      rw [realize_orFO, LHom.realize_onSentence]
    simp_rw [hsub]
    exact ⟨fun ⟨R, h⟩ => h.imp_right fun hψ => ⟨R, hψ⟩,
      fun h => h.elim (fun hθ => ⟨fun _ => ∅, Or.inl hθ⟩) fun ⟨R, hψ⟩ => ⟨R, Or.inr hψ⟩⟩

/-- Guard a prenex sentence by a base-language first-order hypothesis `θ`, preserving exact
`(q, k)`. -/
@[expose]
def impFO : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    L.Sentence → PrefixSentence L q k → PrefixSentence L q k
  | _, _, _, θ, .nil φ => .nil (θ ⟹ φ)
  | _, _, _, θ, .cons hfin arity ψ => .cons hfin arity (ψ.impFO (LHom.sumInl.onSentence θ))

@[simp]
theorem realize_impFO : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (θ : L.Sentence) → (Φ : PrefixSentence L q k) → (M : Type w) → [L.Structure M] →
    ((Φ.impFO θ).Realize M ↔ ((M ⊨ θ) → Φ.Realize M))
  | _, _, _, θ, .nil φ, M, _ => Sentence.realize_imp M
  | _, false, _, θ, .cons hfin arity ψ, M, _ => by
    simp only [impFO, Realize]
    have hsub (R : ∀ i, Set (Fin (arity i) → M)) :
        (letI := ESO.varLanguage.structure R;
          (ψ.impFO (LHom.sumInl.onSentence θ)).Realize M) ↔
          ((M ⊨ θ) → (letI := ESO.varLanguage.structure R; ψ.Realize M)) := by
      let _ := ESO.varLanguage.structure R
      rw [realize_impFO, LHom.realize_onSentence]
    simp_rw [hsub]
    exact ⟨fun h hθ R => h R hθ, fun h R hθ => h hθ R⟩
  | _, true, _, θ, .cons hfin arity ψ, M, _ => by
    classical
    simp only [impFO, Realize]
    have hsub (R : ∀ i, Set (Fin (arity i) → M)) :
        (letI := ESO.varLanguage.structure R;
          (ψ.impFO (LHom.sumInl.onSentence θ)).Realize M) ↔
          ((M ⊨ θ) → (letI := ESO.varLanguage.structure R; ψ.Realize M)) := by
      let _ := ESO.varLanguage.structure R
      rw [realize_impFO, LHom.realize_onSentence]
    simp_rw [hsub]
    exact ⟨fun ⟨R, h⟩ hθ => ⟨R, h hθ⟩, fun h => by
      by_cases hθ : M ⊨ θ
      · obtain ⟨R, hψ⟩ := h hθ
        exact ⟨R, fun _ => hψ⟩
      · exact ⟨fun _ => ∅, fun h' => absurd h' hθ⟩⟩

/-! ### Absorbing a relation block and quantifying a strict linear order -/

/-- Absorb an outer relation-variable block `ar₀` into the first quantifier block of a nonempty
prenex sentence (`k + 1` blocks), preserving exact alternation depth and polarity `q`. -/
@[expose]
def project {L : Language.{u, v}} {q : Bool} {k : ℕ}
    {ι₀ : Type} [Finite ι₀] {ar₀ : ι₀ → ℕ} :
    PrefixSentence (L.sum (ESO.varLanguage ar₀)) q (k + 1) → PrefixSentence L q (k + 1)
  | .cons hfin ar₁ ψ =>
    letI := hfin
    .cons inferInstance (Sum.elim ar₀ ar₁) (ψ.onLHom ESO.varLanguage.sumAssoc)

private theorem realize_project_aux {L : Language.{u, v}} {q : Bool} {k : ℕ}
    {ι₀ ι₁ : Type} {ar₀ : ι₀ → ℕ} {ar₁ : ι₁ → ℕ}
    (ψ : PrefixSentence ((L.sum (ESO.varLanguage ar₀)).sum (ESO.varLanguage ar₁)) q k)
    (M : Type w) [L.Structure M]
    (R₀ : ∀ i, Set (Fin (ar₀ i) → M)) (R₁ : ∀ j, Set (Fin (ar₁ j) → M)) :
    (letI := ESO.varLanguage.structure (arity := Sum.elim ar₀ ar₁) (Sum.rec R₀ R₁);
      (ψ.onLHom ESO.varLanguage.sumAssoc).Realize M) ↔
      (letI := ESO.varLanguage.structure R₀;
        letI := ESO.varLanguage.structure R₁;
        ψ.Realize M) := by
  let _ := ESO.varLanguage.structure R₀
  let _ := ESO.varLanguage.structure R₁
  let _ := ESO.varLanguage.structure (arity := Sum.elim ar₀ ar₁) (Sum.rec R₀ R₁)
  exact @realize_onLHom _ _ _ _ ESO.varLanguage.sumAssoc ψ M _ _
    (ESO.varLanguage.sumAssoc_isExpansionOn (L := L) R₀ R₁)

/-- Existential projection on `q = true` (`Σ_{k+1}^1`): absorbs `∃ R₀` into the first existential
block without increasing alternation depth. -/
theorem realize_project_true {L : Language.{u, v}} {k : ℕ}
    {ι₀ : Type} [Finite ι₀] {ar₀ : ι₀ → ℕ}
    (Φ : PrefixSentence (L.sum (ESO.varLanguage ar₀)) true (k + 1))
    (M : Type w) [L.Structure M] :
    Φ.project.Realize M ↔
      ∃ R₀ : ∀ i, Set (Fin (ar₀ i) → M),
        letI := ESO.varLanguage.structure R₀
        Φ.Realize M := by
  cases Φ with
  | cons hfin ar₁ ψ =>
    simp only [project, Realize]
    constructor
    · rintro ⟨R, hR⟩
      let R₀ : ∀ i, Set (Fin (ar₀ i) → M) := fun i => R (.inl i)
      let R₁ : ∀ j, Set (Fin (ar₁ j) → M) := fun j => R (.inr j)
      have hEq : R = Sum.rec R₀ R₁ := funext fun | .inl _ | .inr _ => rfl
      rw [hEq] at hR
      exact ⟨R₀, R₁, (realize_project_aux ψ M R₀ R₁).1 hR⟩
    · rintro ⟨R₀, R₁, hR⟩
      exact ⟨Sum.rec R₀ R₁, (realize_project_aux ψ M R₀ R₁).2 hR⟩

/-- Universal projection on `q = false` (`Π_{k+1}^1`): absorbs `∀ R₀` into the first universal
block without increasing alternation depth. -/
theorem realize_project_false {L : Language.{u, v}} {k : ℕ}
    {ι₀ : Type} [Finite ι₀] {ar₀ : ι₀ → ℕ}
    (Φ : PrefixSentence (L.sum (ESO.varLanguage ar₀)) false (k + 1))
    (M : Type w) [L.Structure M] :
    Φ.project.Realize M ↔
      ∀ R₀ : ∀ i, Set (Fin (ar₀ i) → M),
        letI := ESO.varLanguage.structure R₀
        Φ.Realize M := by
  cases Φ with
  | cons hfin ar₁ ψ =>
    simp only [project, Realize]
    constructor
    · intro h R₀ R₁
      exact (realize_project_aux ψ M R₀ R₁).1 (h (Sum.rec R₀ R₁))
    · intro h R
      let R₀ : ∀ i, Set (Fin (ar₀ i) → M) := fun i => R (.inl i)
      let R₁ : ∀ j, Set (Fin (ar₁ j) → M) := fun j => R (.inr j)
      have hEq : R = Sum.rec R₀ R₁ := funext fun | .inl _ | .inr _ => rfl
      rw [hEq]
      exact (realize_project_aux ψ M R₀ R₁).2 (h R₀ R₁)

/-- Quantify a strict linear order inside the first relation block of a prenex sentence of depth
`k + 1`: existentially when `q = true` (`∃ <, IsStrictLinearOrder(<) ∧ Φ`) and universally when
`q = false` (`∀ <, IsStrictLinearOrder(<) → Φ`). -/
@[expose]
def withLinearOrder {L : Language.{u, v}} {q : Bool} {k : ℕ}
    (Φ : PrefixSentence (L.sum ESO.orderLanguage) q (k + 1)) : PrefixSentence L q (k + 1) :=
  match q, Φ with
  | true, Φ => (Φ.andFO (LHom.sumInr.onSentence ESO.isStrictLinearOrderSentence)).project
  | false, Φ => (Φ.impFO (LHom.sumInr.onSentence ESO.isStrictLinearOrderSentence)).project

/-- On any structure `M` (finite or infinite), `Φ.withLinearOrder` (with `q = true`) holds iff
`Φ` holds under some binary relation `R` satisfying `ESO.isStrictLinearOrderSentence`. -/
theorem realize_withLinearOrder_true' {L : Language.{u, v}} {k : ℕ}
    (Φ : PrefixSentence (L.sum ESO.orderLanguage) true (k + 1))
    (M : Type w) [L.Structure M] :
    Φ.withLinearOrder.Realize M ↔
      ∃ R : ∀ _ : Unit, Set (Fin 2 → M),
        letI := ESO.varLanguage.structure (arity := fun _ : Unit => 2) R
        (M ⊨ ESO.isStrictLinearOrderSentence) ∧ Φ.Realize M := by
  rw [withLinearOrder, realize_project_true]
  refine exists_congr fun R => ?_
  let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 2) R
  rw [realize_andFO, LHom.realize_onSentence]

/-- On a finite structure `M`, `Φ.withLinearOrder` (with `q = true`) holds iff `Φ` holds under some
numbering `e : M ≃ Fin (Nat.card M)`. -/
theorem realize_withLinearOrder_true {L : Language.{u, v}} {k : ℕ}
    (Φ : PrefixSentence (L.sum ESO.orderLanguage) true (k + 1))
    (M : Type w) [L.Structure M] [Finite M] :
    Φ.withLinearOrder.Realize M ↔
      ∃ e : M ≃ Fin (Nat.card M),
        letI := ESO.varLanguage.structure (arity := fun _ : Unit => 2) (ESO.orderRelOfEquiv e)
        Φ.Realize M := by
  rw [realize_withLinearOrder_true']
  constructor
  · rintro ⟨R, hlin, hΦ⟩
    obtain ⟨e, rfl⟩ := (ESO.realize_isStrictLinearOrderSentence R).1 hlin
    exact ⟨e, hΦ⟩
  · rintro ⟨e, hΦ⟩
    exact ⟨ESO.orderRelOfEquiv e, ESO.realize_isStrictLinearOrderSentence_orderRelOfEquiv e, hΦ⟩

/-- On any structure `M` (finite or infinite), `Φ.withLinearOrder` (with `q = false`) holds iff
`Φ` holds under every binary relation `R` satisfying `ESO.isStrictLinearOrderSentence`. -/
theorem realize_withLinearOrder_false' {L : Language.{u, v}} {k : ℕ}
    (Φ : PrefixSentence (L.sum ESO.orderLanguage) false (k + 1))
    (M : Type w) [L.Structure M] :
    Φ.withLinearOrder.Realize M ↔
      ∀ R : ∀ _ : Unit, Set (Fin 2 → M),
        letI := ESO.varLanguage.structure (arity := fun _ : Unit => 2) R
        (M ⊨ ESO.isStrictLinearOrderSentence) → Φ.Realize M := by
  rw [withLinearOrder, realize_project_false]
  refine forall_congr' fun R => ?_
  let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 2) R
  rw [realize_impFO, LHom.realize_onSentence]

/-- On a finite structure `M`, `Φ.withLinearOrder` (with `q = false`) holds iff `Φ` holds under
every numbering `e : M ≃ Fin (Nat.card M)`. -/
theorem realize_withLinearOrder_false {L : Language.{u, v}} {k : ℕ}
    (Φ : PrefixSentence (L.sum ESO.orderLanguage) false (k + 1))
    (M : Type w) [L.Structure M] [Finite M] :
    Φ.withLinearOrder.Realize M ↔
      ∀ e : M ≃ Fin (Nat.card M),
        letI := ESO.varLanguage.structure (arity := fun _ : Unit => 2) (ESO.orderRelOfEquiv e)
        Φ.Realize M := by
  rw [realize_withLinearOrder_false']
  constructor
  · intro h e
    exact h (ESO.orderRelOfEquiv e) (ESO.realize_isStrictLinearOrderSentence_orderRelOfEquiv e)
  · intro h R hlin
    obtain ⟨e, rfl⟩ := (ESO.realize_isStrictLinearOrderSentence R).1 hlin
    exact h e

/-! ### Isomorphism invariance -/

private def varExpansionEquiv {L : Language.{u, v}} {ι : Type} {arity : ι → ℕ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (R : ∀ i, Set (Fin (arity i) → M)) :
    letI := ESO.varLanguage.structure R
    letI := ESO.varLanguage.structure fun i => {x | e.symm ∘ x ∈ R i}
    M ≃[L.sum (ESO.varLanguage arity)] N :=
  letI := ESO.varLanguage.structure R
  letI := ESO.varLanguage.structure fun i => {x | e.symm ∘ x ∈ R i}
  { e.toEquiv with
    map_fun' := fun f x => match f with
      | .inl f => e.map_fun f x
      | .inr f => isEmptyElim f
    map_rel' := fun r x => match r with
      | .inl r => e.map_rel r x
      | .inr r => by
        change e.symm ∘ (e ∘ x) ∘ Fin.cast r.property ∈ R r.val ↔ x ∘ Fin.cast r.property ∈ R r.val
        simp [Function.comp_def] }

private theorem realize_of_equiv : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (Φ : PrefixSentence L q k) → {M : Type w} → {N : Type w'} →
    [L.Structure M] → [L.Structure N] → (e : M ≃[L] N) →
    Φ.Realize M → Φ.Realize N
  | _, _, _, .nil φ, _, _, _, _, e, h => (StrongHomClass.realize_sentence e φ).1 h
  | _, false, _, .cons _ arity ψ, _, _, _, _, e, h => fun R => by
    let R' : ∀ i, Set (Fin (arity i) → _) := fun i => {x | e ∘ x ∈ R i}
    have hEq : (fun i => {x | e.symm ∘ x ∈ R' i}) = R := by
      funext i; ext x; simp [R', Function.comp_def]
    let _ := ESO.varLanguage.structure R'
    let _ := ESO.varLanguage.structure (arity := arity) fun i => {x | e.symm ∘ x ∈ R' i}
    have hstep := realize_of_equiv ψ (varExpansionEquiv e R') (h R')
    rw [hEq] at hstep
    exact hstep
  | _, true, _, .cons _ arity ψ, _, _, _, _, e, h => by
    rcases h with ⟨R, hR⟩
    let _ := ESO.varLanguage.structure R
    let _ := ESO.varLanguage.structure fun i => {x | e.symm ∘ x ∈ R i}
    exact ⟨_, realize_of_equiv ψ (varExpansionEquiv e R) hR⟩

/-- **Prenex second-order sentences are invariant under isomorphism.** -/
theorem realize_iff_of_equiv {L : Language.{u, v}} {q : Bool} {k : ℕ}
    (Φ : PrefixSentence L q k) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    Φ.Realize M ↔ Φ.Realize N :=
  ⟨realize_of_equiv Φ e, realize_of_equiv Φ e.symm⟩

end PrefixSentence

end Cslib.Logic.SO

/-! ### Pullback along first-order interpretations -/

namespace Cslib.Logic.FO.Interpretation

open FirstOrder Language Structure ESO SO

/-- Pull back a prenex alternating second-order sentence along a first-order interpretation `I`,
multiplying every relation variable's arity by `Nat.card κ` while preserving exact `(q, k)`. -/
@[expose]
noncomputable def onPrefixSentence :
    {L : Language.{u, v}} → {L' : Language.{u', v'}} → [L'.IsRelational] →
    {κ : Type} → [Finite κ] → Interpretation L L' κ →
    {q : Bool} → {k : ℕ} → PrefixSentence L' q k → PrefixSentence L q k
  | _, _, _, _, _, I, _, _, .nil φ => .nil (I.onSentence φ)
  | _, _, _, _, _, I, _, _, .cons hfin arity ψ =>
    .cons hfin (fun i => arity i * Nat.card _) ((I.sumVar arity).onPrefixSentence ψ)

/-- **Pullback of a prenex second-order sentence along a first-order interpretation** preserves
satisfaction across arbitrary quantifier alternations. -/
theorem realize_onPrefixSentence :
    {L : Language.{u, v}} → {L' : Language.{u', v'}} → [L'.IsRelational] →
    {κ : Type} → [Finite κ] → (I : Interpretation L L' κ) → {M : Type w} → [L.Structure M] →
    {q : Bool} → {k : ℕ} → (Φ : PrefixSentence L' q k) →
    ((I.onPrefixSentence Φ).Realize M ↔ Φ.Realize (I.Model M))
  | _, _, _, _, _, I, M, _, _, _, .nil φ => I.realize_onSentence M φ
  | _, _, _, κ, _, I, M, _, q, _, .cons hfin arity ψ => by
    have hstep (R : ∀ i, Set (Fin (arity i * Nat.card κ) → M)) :
        (letI := varLanguage.structure (arity := fun i => arity i * Nat.card κ) R;
          ((I.sumVar arity).onPrefixSentence ψ).Realize M) ↔
          (letI := varLanguage.structure (modelRel (I := I) (arity := arity) R);
            ψ.Realize (I.Model M)) := by
      let _ := varLanguage.structure (arity := fun i => arity i * Nat.card κ) R
      let _ := varLanguage.structure (modelRel (I := I) (arity := arity) R)
      exact (realize_onPrefixSentence (I.sumVar arity) ψ).trans
        (ψ.realize_iff_of_equiv (sumVarEquiv (I := I) R))
    cases q
    · simp only [onPrefixSentence, PrefixSentence.Realize]
      constructor
      · intro h R'
        obtain ⟨R, rfl⟩ := modelRel_surjective (I := I) R'
        exact (hstep R).1 (h R)
      · intro h R
        exact (hstep R).2 (h (modelRel (I := I) R))
    · simp only [onPrefixSentence, PrefixSentence.Realize]
      constructor
      · rintro ⟨R, hR⟩
        exact ⟨modelRel (I := I) R, (hstep R).1 hR⟩
      · rintro ⟨R', hR'⟩
        obtain ⟨R, rfl⟩ := modelRel_surjective (I := I) R'
        exact ⟨R, (hstep R).2 hR'⟩

end Cslib.Logic.FO.Interpretation

/-! ### Second-order prenex normalization -/

namespace Cslib.Logic.SO

open FirstOrder Language Structure CategoryTheory BoundedFormula

section Prenex

/-- Open prenex alternating second-order formulas with free variables `α` and `n` bound
first-order variables, used to normalize arbitrary `SO.Formula` into `PrefixSentence`. -/
private inductive PrefixFormula (α : Type w) :
    Language.{u, v} → Bool → ℕ → ℕ → Type (max (u + 1) (v + 1) w) where
  | nil {L : Language.{u, v}} {q : Bool} {n : ℕ} (φ : L.BoundedFormula α n) :
      PrefixFormula α L q 0 n
  | cons {L : Language.{u, v}} {q : Bool} {k n : ℕ} {ι : Type} (_ : Finite ι) (arity : ι → ℕ)
      (ψ : PrefixFormula α (L.sum (ESO.varLanguage arity)) (!q) k n) :
      PrefixFormula α L q (k + 1) n

namespace PrefixFormula

private def Realize {α : Type w} {M : Type w'} :
    {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} →
    PrefixFormula α L q k n → [L.Structure M] → (α → M) → (Fin n → M) → Prop
  | _, _, _, _, .nil φ, _, free, bound => φ.Realize free bound
  | _, true, _, _, .cons _ arity ψ, _, free, bound =>
    ∃ R : ∀ i, Set (Fin (arity i) → M),
      letI := ESO.varLanguage.structure R
      ψ.Realize free bound
  | _, false, _, _, .cons _ arity ψ, _, free, bound =>
    ∀ R : ∀ i, Set (Fin (arity i) → M),
      letI := ESO.varLanguage.structure R
      ψ.Realize free bound

private def toPrefixSentence : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    PrefixFormula Empty L q k 0 → PrefixSentence L q k
  | _, _, _, .nil φ => .nil φ
  | _, _, _, .cons hfin arity ψ => .cons hfin arity ψ.toPrefixSentence

private theorem realize_toPrefixSentence : {L : Language.{u, v}} → {q : Bool} → {k : ℕ} →
    (Φ : PrefixFormula Empty L q k 0) → (M : Type w') → [L.Structure M] →
    (Φ.toPrefixSentence.Realize M ↔ Φ.Realize (M := M) default default)
  | _, _, _, .nil _, _, _ => Iff.rfl
  | _, false, _, .cons _ arity ψ, M, _ =>
    forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_toPrefixSentence ψ M
  | _, true, _, .cons _ arity ψ, M, _ =>
    exists_congr fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_toPrefixSentence ψ M

private def neg {α : Type w} : {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} →
    PrefixFormula α L q k n → PrefixFormula α L (!q) k n
  | _, _, _, _, .nil φ => .nil (∼φ)
  | _, _, _, _, .cons hfin arity ψ => .cons hfin arity ψ.neg

private theorem realize_neg {α : Type w} {M : Type w'} :
    {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} → [L.Structure M] →
    (Φ : PrefixFormula α L q k n) → (free : α → M) → (bound : Fin n → M) →
    (Φ.neg.Realize free bound ↔ ¬ Φ.Realize free bound)
  | _, _, _, _, _, .nil φ, free, bound => BoundedFormula.realize_not
  | _, false, _, _, _, .cons _ arity ψ, free, bound => by
    classical
    simp only [neg, Realize, not_forall]
    exact exists_congr fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_neg ψ free bound
  | _, true, _, _, _, .cons _ arity ψ, free, bound => by
    classical
    simp only [neg, Realize, not_exists]
    exact forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_neg ψ free bound

private def onLHom {α : Type w} : {L L' : Language.{u, v}} → {q : Bool} → {k n : ℕ} →
    (L →ᴸ L') → PrefixFormula α L q k n → PrefixFormula α L' q k n
  | _, _, _, _, _, f, .nil φ => .nil (f.onBoundedFormula φ)
  | _, _, _, _, _, f, .cons hfin arity ψ => .cons hfin arity (ψ.onLHom (LHom.sumMap f (LHom.id _)))

private theorem realize_onLHom {α : Type w} {M : Type w'} :
    {L L' : Language.{u, v}} → {q : Bool} → {k n : ℕ} →
    (f : L →ᴸ L') → (Φ : PrefixFormula α L q k n) →
    [L.Structure M] → [L'.Structure M] → [f.IsExpansionOn M] →
    (free : α → M) → (bound : Fin n → M) →
    ((Φ.onLHom f).Realize free bound ↔ Φ.Realize free bound)
  | _, _, _, _, _, f, .nil φ, _, _, _, free, bound => LHom.realize_onBoundedFormula f φ
  | _, _, false, _, _, f, .cons _ arity ψ, _, _, _, free, bound =>
    forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_onLHom (LHom.sumMap f (LHom.id _)) ψ free bound
  | _, _, true, _, _, f, .cons _ arity ψ, _, _, _, free, bound =>
    exists_congr fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_onLHom (LHom.sumMap f (LHom.id _)) ψ free bound

private def padStart {α : Type w} {L : Language.{u, v}} {q : Bool} {k n : ℕ}
    (Φ : PrefixFormula α L q k n) : PrefixFormula α L (!q) (k + 1) n :=
  .cons (ι := Empty) inferInstance Empty.elim (by
    rw [Bool.not_not]
    exact Φ.onLHom LHom.sumInl)

private theorem realize_padStart {α : Type w} {M : Type w'} {L : Language.{u, v}}
    {q : Bool} {k n : ℕ} [L.Structure M] (Φ : PrefixFormula α L q k n)
    (free : α → M) (bound : Fin n → M) :
    Φ.padStart.Realize free bound ↔ Φ.Realize free bound := by
  cases q
  · change (∃ R : ∀ i : Empty, Set (Fin (Empty.elim i) → M),
      letI := ESO.varLanguage.structure R
      (Φ.onLHom LHom.sumInl).Realize free bound) ↔ Φ.Realize free bound
    refine ⟨fun ⟨R, hR⟩ => ?_, fun h => ?_⟩
    · let _ := ESO.varLanguage.structure R
      exact (Φ.realize_onLHom LHom.sumInl free bound).1 hR
    · refine ⟨fun i => i.elim, ?_⟩
      let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) fun i => i.elim
      exact (Φ.realize_onLHom LHom.sumInl free bound).2 h
  · change (∀ R : ∀ i : Empty, Set (Fin (Empty.elim i) → M),
      letI := ESO.varLanguage.structure R
      (Φ.onLHom LHom.sumInl).Realize free bound) ↔ Φ.Realize free bound
    refine ⟨fun h => ?_, fun h R => ?_⟩
    · let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) fun i => i.elim
      exact (Φ.realize_onLHom LHom.sumInl free bound).1 (h fun i => i.elim)
    · let _ := ESO.varLanguage.structure R
      exact (Φ.realize_onLHom LHom.sumInl free bound).2 h

private def padEnd {α : Type w} : {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} →
    PrefixFormula α L q k n → PrefixFormula α L q (k + 1) n
  | _, _, _, _, .nil φ =>
    .cons (ι := Empty) inferInstance Empty.elim (.nil (LHom.sumInl.onBoundedFormula φ))
  | _, _, _, _, .cons hfin arity ψ => .cons hfin arity ψ.padEnd

private theorem realize_padEnd {α : Type w} {M : Type w'} :
    {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} → [L.Structure M] →
    (Φ : PrefixFormula α L q k n) → (free : α → M) → (bound : Fin n → M) →
    (Φ.padEnd.Realize free bound ↔ Φ.Realize free bound)
  | _, false, _, _, _, .nil φ, free, bound => by
    simp only [padEnd, Realize]
    refine ⟨fun h => ?_, fun h R => ?_⟩
    · let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) fun i => i.elim
      exact (LHom.realize_onBoundedFormula LHom.sumInl φ).1 (h fun i => i.elim)
    · let _ := ESO.varLanguage.structure R
      exact (LHom.realize_onBoundedFormula LHom.sumInl φ).2 h
  | _, true, _, _, _, .nil φ, free, bound => by
    simp only [padEnd, Realize]
    refine ⟨fun ⟨R, hR⟩ => ?_, fun h => ?_⟩
    · let _ := ESO.varLanguage.structure R
      exact (LHom.realize_onBoundedFormula LHom.sumInl φ).1 hR
    · refine ⟨fun i => i.elim, ?_⟩
      let _ := ESO.varLanguage.structure (M := M) (arity := Empty.elim) fun i => i.elim
      exact (LHom.realize_onBoundedFormula LHom.sumInl φ).2 h
  | _, false, _, _, _, .cons _ arity ψ, free, bound =>
    forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_padEnd ψ free bound
  | _, true, _, _, _, .cons _ arity ψ, free, bound =>
    exists_congr fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_padEnd ψ free bound

private def padBy {α : Type w} {L : Language.{u, v}} {q : Bool} {k n : ℕ} :
    (d : ℕ) → PrefixFormula α L q k n → PrefixFormula α L q (k + d) n
  | 0, Φ => Φ
  | d + 1, Φ => (Φ.padBy d).padEnd

private theorem realize_padBy {α : Type w} {M : Type w'} {L : Language.{u, v}}
    {q : Bool} {k n : ℕ} [L.Structure M] (d : ℕ)
    (Φ : PrefixFormula α L q k n) (free : α → M) (bound : Fin n → M) :
    (Φ.padBy d).Realize free bound ↔ Φ.Realize free bound := by
  induction d with
  | zero => rfl
  | succ d ih => rw [padBy, realize_padEnd, ih]

private theorem realize_cast_k {α : Type w} {M : Type w'} {L : Language.{u, v}}
    {q : Bool} {k₁ k₂ n : ℕ} [L.Structure M] (h : k₁ = k₂)
    (Φ : PrefixFormula α L q k₁ n) (free : α → M) (bound : Fin n → M) :
    (h ▸ Φ).Realize free bound ↔ Φ.Realize free bound := by
  subst h; rfl

private def padTo {α : Type w} {L : Language.{u, v}} {q : Bool} {k k' n : ℕ} (h : k ≤ k')
    (Φ : PrefixFormula α L q k n) : PrefixFormula α L q k' n :=
  Nat.add_sub_of_le h ▸ Φ.padBy (k' - k)

private theorem realize_padTo {α : Type w} {M : Type w'} {L : Language.{u, v}}
    {q : Bool} {k k' n : ℕ} [L.Structure M] (h : k ≤ k')
    (Φ : PrefixFormula α L q k n) (free : α → M) (bound : Fin n → M) :
    (Φ.padTo h).Realize free bound ↔ Φ.Realize free bound :=
  (realize_cast_k (Nat.add_sub_of_le h) (Φ.padBy (k' - k)) free bound).trans
    (realize_padBy (k' - k) Φ free bound)

/-- Disjunction of two prenex formulas with matching `(q, k)`, combining their relation blocks via
`Sum.elim`. -/
private def or {α : Type w} : {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} →
    PrefixFormula α L q k n → PrefixFormula α L q k n → PrefixFormula α L q k n
  | _, _, _, _, .nil φ, .nil ψ => .nil (φ ⊔ ψ)
  | _, _, _, _, .cons h₁ ar₁ Φ, .cons h₂ ar₂ Ψ =>
    letI := h₁
    letI := h₂
    .cons inferInstance (Sum.elim ar₁ ar₂)
      (or (Φ.onLHom (LHom.sumMap (LHom.id _) ESO.varLanguage.sumInl))
          (Ψ.onLHom (LHom.sumMap (LHom.id _) ESO.varLanguage.sumInr)))

private theorem realize_or {α : Type w} {M : Type w'} :
    {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} → [L.Structure M] →
    (Φ Ψ : PrefixFormula α L q k n) → (free : α → M) → (bound : Fin n → M) →
    ((Φ.or Ψ).Realize free bound ↔ Φ.Realize free bound ∨ Ψ.Realize free bound)
  | _, _, _, _, _, .nil φ, .nil ψ, free, bound => BoundedFormula.realize_sup
  | L, q, k + 1, n, _, .cons h₁ ar₁ Φ, .cons h₂ ar₂ Ψ, free, bound => by
    classical
    have hmap {ι : Type} {ar : ι → ℕ} (P : PrefixFormula α (L.sum (ESO.varLanguage ar)) (!q) k n)
        (g : ESO.varLanguage ar →ᴸ ESO.varLanguage (Sum.elim ar₁ ar₂))
        (R : ∀ i, Set (Fin (Sum.elim ar₁ ar₂ i) → M)) (R' : ∀ i, Set (Fin (ar i) → M))
        (hexp : @LHom.IsExpansionOn _ _ g M (ESO.varLanguage.structure R')
          (ESO.varLanguage.structure R)) :
        (letI := ESO.varLanguage.structure R;
          (P.onLHom (LHom.sumMap (LHom.id L) g)).Realize free bound) ↔
          (letI := ESO.varLanguage.structure R'; P.Realize free bound) := by
      let _ := ESO.varLanguage.structure R'
      let _ := ESO.varLanguage.structure R
      exact @realize_onLHom _ _ _ _ _ _ _ _ _ _ _
        (@LHom.sumMap_isExpansionOn _ _ (LHom.id L) _ _ g M _ _
          (ESO.varLanguage.structure R') (ESO.varLanguage.structure R)
          (LHom.id_isExpansionOn M) hexp) free bound
    have hbody (R : ∀ i, Set (Fin (Sum.elim ar₁ ar₂ i) → M)) :
        (letI := ESO.varLanguage.structure R;
          ((Φ.onLHom (LHom.sumMap (LHom.id L) ESO.varLanguage.sumInl)).or
            (Ψ.onLHom (LHom.sumMap (LHom.id L) ESO.varLanguage.sumInr))).Realize free bound) ↔
          (letI := ESO.varLanguage.structure (arity := ar₁) fun i => R (.inl i);
            Φ.Realize free bound) ∨
          (letI := ESO.varLanguage.structure (arity := ar₂) fun i => R (.inr i);
            Ψ.Realize free bound) := by
      let _ := ESO.varLanguage.structure R
      rw [realize_or,
        hmap Φ ESO.varLanguage.sumInl R _ (ESO.varLanguage.sumInl_isExpansionOn R),
        hmap Ψ ESO.varLanguage.sumInr R _ (ESO.varLanguage.sumInr_isExpansionOn R)]
    cases q
    · simp only [or, Realize]
      simp_rw [hbody]
      constructor
      · intro h
        by_cases h₁' : ∀ R₁,
            letI : (L.sum (ESO.varLanguage ar₁)).Structure M :=
              @sumStructure L (ESO.varLanguage ar₁) M _ (ESO.varLanguage.structure R₁)
            Φ.Realize free bound
        · exact Or.inl h₁'
        · rw [not_forall] at h₁'
          obtain ⟨R₁, hR₁⟩ := h₁'
          refine Or.inr fun R₂ => ?_
          exact (h (Sum.rec R₁ R₂)).resolve_left hR₁
      · intro h R
        exact h.imp (fun h₁' => h₁' _) (fun h₂' => h₂' _)
    · simp only [or, Realize]
      simp_rw [hbody]
      constructor
      · rintro ⟨R, h | h⟩
        · exact Or.inl ⟨_, h⟩
        · exact Or.inr ⟨_, h⟩
      · rintro (⟨R₁, h₁'⟩ | ⟨R₂, h₂'⟩)
        · exact ⟨Sum.rec R₁ fun _ => ∅, Or.inl h₁'⟩
        · exact ⟨Sum.rec (fun _ => ∅) R₂, Or.inr h₂'⟩

private def liftSentence {α : Type w} {L : Language.{u, v}} (n : ℕ) (θ : L.Sentence) :
    L.BoundedFormula α n :=
  FirstOrder.Language.BoundedFormula.relabel (Empty.elim : Empty → α ⊕ Fin n) θ

private theorem realize_liftSentence {α : Type w} {M : Type w'} {L : Language.{u, v}}
    [L.Structure M] (n : ℕ) (θ : L.Sentence) (free : α → M) (bound : Fin n → M) :
    (liftSentence (α := α) n θ).Realize free bound ↔ M ⊨ θ := by
  simp only [liftSentence, FirstOrder.Language.BoundedFormula.realize_relabel]
  have he : Sum.elim free (bound ∘ Fin.castAdd 0) ∘ Empty.elim = default := Subsingleton.elim _ _
  have h0 : (fun i : Fin 0 => bound (Fin.natAdd n i)) = default := Subsingleton.elim _ _
  rw [he]
  change FirstOrder.Language.BoundedFormula.Realize θ default
    (fun i : Fin 0 => bound (Fin.natAdd n i)) ↔ M ⊨ θ
  rw [h0]
  rfl

private def impFO {α : Type w} : {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} →
    L.Sentence → PrefixFormula α L q k n → PrefixFormula α L q k n
  | _, _, _, n, θ, .nil φ => .nil (liftSentence n θ ⟹ φ)
  | _, _, _, _, θ, .cons hfin arity ψ => .cons hfin arity (ψ.impFO (LHom.sumInl.onSentence θ))

private theorem realize_impFO {α : Type w} {M : Type w'} :
    {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} → [L.Structure M] →
    (θ : L.Sentence) → (Φ : PrefixFormula α L q k n) →
    (free : α → M) → (bound : Fin n → M) →
    ((Φ.impFO θ).Realize free bound ↔ ((M ⊨ θ) → Φ.Realize free bound))
  | _, _, _, _, _, θ, .nil φ, free, bound => by
    simp only [impFO, Realize, BoundedFormula.realize_imp, realize_liftSentence]
  | _, false, _, _, _, θ, .cons _ arity ψ, free, bound => by
    have hsub (R : ∀ i, Set (Fin (arity i) → M)) :
        (letI := ESO.varLanguage.structure R;
          (ψ.impFO (LHom.sumInl.onSentence θ)).Realize free bound) ↔
          ((M ⊨ θ) → (letI := ESO.varLanguage.structure R; ψ.Realize free bound)) := by
      let _ := ESO.varLanguage.structure R
      rw [realize_impFO, LHom.realize_onSentence]
    simp only [impFO, Realize]
    simp_rw [hsub]
    exact ⟨fun h hθ R => h R hθ, fun h R hθ => h hθ R⟩
  | _, true, _, _, _, θ, .cons _ arity ψ, free, bound => by
    classical
    have hsub (R : ∀ i, Set (Fin (arity i) → M)) :
        (letI := ESO.varLanguage.structure R;
          (ψ.impFO (LHom.sumInl.onSentence θ)).Realize free bound) ↔
          ((M ⊨ θ) → (letI := ESO.varLanguage.structure R; ψ.Realize free bound)) := by
      let _ := ESO.varLanguage.structure R
      rw [realize_impFO, LHom.realize_onSentence]
    simp only [impFO, Realize]
    simp_rw [hsub]
    exact ⟨fun ⟨R, h⟩ hθ => ⟨R, h hθ⟩, fun h => by
      by_cases hθ : M ⊨ θ
      · obtain ⟨R, hψ⟩ := h hθ
        exact ⟨R, fun _ => hψ⟩
      · exact ⟨fun _ => ∅, fun h' => absurd h' hθ⟩⟩

/-- Guard the last bound first-order variable of `Φ` by a unary relation symbol `r`, binding it
universally inside the first-order matrix. When `r` holds solely of `{x₀}`, this evaluates `Φ` at
`Fin.snoc bound x₀` across arbitrary second-order quantifier alternations. -/
private def guardSingleton {α : Type w} : {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} →
    L.Relations 1 → PrefixFormula α L q k (n + 1) → PrefixFormula α L q k n
  | _, _, _, n, r, .nil φ =>
    .nil (∀' (Relations.boundedFormula₁ r (Term.var (.inr (Fin.last n))) ⟹ φ))
  | _, _, _, _, r, .cons hfin arity ψ => .cons hfin arity (ψ.guardSingleton (Sum.inl r))

private theorem realize_guardSingleton {α : Type w} {M : Type w'} :
    {L : Language.{u, v}} → {q : Bool} → {k n : ℕ} → [L.Structure M] →
    (r : L.Relations 1) → (x₀ : M) → (∀ a : M, RelMap r ![a] ↔ a = x₀) →
    (Φ : PrefixFormula α L q k (n + 1)) → (free : α → M) → (bound : Fin n → M) →
    ((Φ.guardSingleton r).Realize free bound ↔ Φ.Realize free (Fin.snoc bound x₀))
  | _, _, _, _, _, r, x₀, hr, .nil φ, free, bound => by
    simp only [guardSingleton, Realize, FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_rel₁,
      FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last]
    exact ⟨fun h => h x₀ ((hr x₀).2 rfl), fun h a ha => (hr a).1 ha ▸ h⟩
  | _, false, _, _, _, r, x₀, hr, .cons _ arity ψ, free, bound =>
    forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_guardSingleton (Sum.inl r) x₀ hr ψ free bound
  | _, true, _, _, _, r, x₀, hr, .cons _ arity ψ, free, bound =>
    exists_congr fun R => by
      let _ := ESO.varLanguage.structure R
      exact realize_guardSingleton (Sum.inl r) x₀ hr ψ free bound

private def singletonSym : (ESO.varLanguage (fun _ : Unit => 1)).Relations 1 :=
  ⟨(), rfl⟩

/-- First-order sentence asserting that `singletonSym` holds of a unique element. -/
private def isSingletonSentence : (ESO.varLanguage (fun _ : Unit => 1)).Sentence :=
  ∃' (Relations.boundedFormula₁ singletonSym &0 ⊓
    ∀' (Relations.boundedFormula₁ singletonSym &1 ⟹ (&1 =' &0)))

private theorem realize_isSingletonSentence {M : Type w'}
    (R : ∀ _ : Unit, Set (Fin 1 → M)) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Unit => 1) R;
      M ⊨ isSingletonSentence) ↔
      ∃ x₀ : M, ∀ a : M, ![a] ∈ R () ↔ a = x₀ := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 1) R
  simp only [isSingletonSentence, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_rel₁,
    FirstOrder.Language.BoundedFormula.realize_bdEqual]
  have hrel (a : M) : RelMap singletonSym ![a] ↔ ![a] ∈ R () := Iff.rfl
  constructor
  · rintro ⟨x₀, hx₀, huniq⟩
    refine ⟨x₀, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · exact huniq a ((hrel a).2 ha)
    · exact ha ▸ (hrel x₀).1 hx₀
  · rintro ⟨x₀, h⟩
    exact ⟨x₀, (hrel x₀).2 ((h x₀).2 rfl), fun a ha => (h a).1 ((hrel a).1 ha)⟩

/-- Normalize any `SO.Formula α L n` into an equivalent `PrefixFormula α L true k n`. -/
private theorem exists_of_formula {α : Type w} :
    ∀ {L : Language.{u, v}} {n : ℕ} (φ : Formula α L n),
      ∃ (k : ℕ) (Φ : PrefixFormula α L true k n),
        ∀ (M : Type w') [L.Structure M] (free : α → M) (bound : Fin n → M),
          φ.Realize free bound ↔ Φ.Realize free bound
  | _, _, .ofFirstOrder ψ =>
    ⟨0, .nil ψ, fun _ _ _ _ => Iff.rfl⟩
  | L, n, .imp φ ψ => by
    obtain ⟨k₁, Φ₁, h₁⟩ := exists_of_formula φ
    obtain ⟨k₂, Φ₂, h₂⟩ := exists_of_formula ψ
    let k := max (k₁ + 1) k₂
    let Φ₁' : PrefixFormula α L true k n := Φ₁.neg.padStart.padTo (le_max_left _ _)
    let Φ₂' : PrefixFormula α L true k n := Φ₂.padTo (le_max_right _ _)
    refine ⟨k, Φ₁'.or Φ₂', fun M _ free bound => ?_⟩
    rw [BoundedFormula.Realize, imp_iff_not_or, h₁ M free bound, h₂ M free bound,
      realize_or, realize_padTo, realize_padStart, realize_neg, realize_padTo]
  | L, n, .all φ => by
    obtain ⟨k, Φ, hΦ⟩ := exists_of_formula φ
    let rSym : (L.sum (ESO.varLanguage (fun _ : Unit => 1))).Relations 1 := Sum.inr singletonSym
    let Ψ : PrefixFormula α (L.sum (ESO.varLanguage (fun _ : Unit => 1))) true k n :=
      ((Φ.onLHom LHom.sumInl).guardSingleton rSym).impFO
        (LHom.sumInr.onSentence isSingletonSentence)
    let Ξ : PrefixFormula α L false (k + 1) n := .cons inferInstance (fun _ : Unit => 1) Ψ
    refine ⟨k + 2, Ξ.padStart, fun M _ free bound => ?_⟩
    rw [realize_padStart]
    simp only [Ξ, Realize, BoundedFormula.Realize]
    constructor
    · intro h R
      let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 1) R
      refine (realize_impFO _ _ free bound).2 fun hsing => ?_
      rw [LHom.realize_onSentence] at hsing
      obtain ⟨x₀, hx₀⟩ := (realize_isSingletonSentence R).1 hsing
      have hx₀' : ∀ a : M, RelMap rSym ![a] ↔ a = x₀ := hx₀
      rw [realize_guardSingleton rSym x₀ hx₀']
      exact (Φ.realize_onLHom LHom.sumInl free (Fin.snoc bound x₀)).2
        ((hΦ M free (Fin.snoc bound x₀)).1 (h x₀))
    · intro h x₀
      let R : ∀ _ : Unit, Set (Fin 1 → M) := fun _ => {y | y 0 = x₀}
      let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 1) R
      have hx₀ : ∀ a : M, RelMap rSym ![a] ↔ a = x₀ := fun _ => Iff.rfl
      have hsing : M ⊨ (LHom.sumInr (L := L)).onSentence isSingletonSentence := by
        rw [LHom.realize_onSentence]
        exact (realize_isSingletonSentence R).2 ⟨x₀, fun _ => Iff.rfl⟩
      have h' := (realize_impFO _ _ free bound).1 (h R) hsing
      rw [realize_guardSingleton rSym x₀ hx₀,
        Φ.realize_onLHom LHom.sumInl free (Fin.snoc bound x₀)] at h'
      exact (hΦ M free (Fin.snoc bound x₀)).2 h'
  | L, n, .allRel hfin arity ψ => by
    obtain ⟨k, Ψ, hΨ⟩ := exists_of_formula ψ
    let Ξ : PrefixFormula α L false (k + 1) n := .cons hfin arity Ψ
    refine ⟨k + 2, Ξ.padStart, fun M _ free bound => ?_⟩
    rw [realize_padStart]
    simp only [Ξ, Realize, BoundedFormula.Realize]
    exact forall_congr' fun R => by
      let _ := ESO.varLanguage.structure R
      exact hΨ M free bound
  | _, _, .tc h _ _ _ _ _ _ _ => nomatch h

end PrefixFormula

end Prenex

/-- **Second-order prenex normalization**: every `SO.Sentence L` is equivalent (over all
`L`-structures, finite or infinite, empty or nonempty) to a prenex alternating `Σ_k^1` sentence for
some `k : ℕ`. -/
theorem Sentence.exists_prefixSentence {L : Language.{u, v}} (φ : Sentence L) :
    ∃ (k : ℕ) (Φ : PrefixSentence L true k),
      ∀ (M : Type w) [L.Structure M], φ.Realize M ↔ Φ.Realize M := by
  obtain ⟨k, Φ, hΦ⟩ := PrefixFormula.exists_of_formula.{u, v, 0, w} φ
  exact ⟨k, Φ.toPrefixSentence, fun M _ =>
    (hΦ M default default).trans (Φ.realize_toPrefixSentence M).symm⟩

/-! ### The `Σ_k^1` and `Π_k^1` definability hierarchies -/

variable {L : Language.{u, v}}

/-- A class of structures is **`Σ_k^1`-definable** when a prenex alternating second-order sentence
with `k` blocks beginning with `∃` defines its finite members [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
@[expose] def SigmaOneDefinable (k : ℕ) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ Φ : PrefixSentence L true k, ∀ (M : Bundled.{w} L.Structure) [Finite M], M ∈ K ↔ Φ.Realize M

/-- A class of structures is **`Π_k^1`-definable** when a prenex alternating second-order sentence
with `k` blocks beginning with `∀` defines its finite members [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
@[expose] def PiOneDefinable (k : ℕ) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ Φ : PrefixSentence L false k, ∀ (M : Bundled.{w} L.Structure) [Finite M], M ∈ K ↔ Φ.Realize M

variable {k k' : ℕ} {K : Set (Bundled.{w} L.Structure)}

theorem SigmaOneDefinable.toDefinable (h : SigmaOneDefinable k K) : Definable K := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ.toSentence, fun M _ => (hΦ M).trans (Φ.realize_toSentence M).symm⟩

theorem PiOneDefinable.toDefinable (h : PiOneDefinable k K) : Definable K := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ.toSentence, fun M _ => (hΦ M).trans (Φ.realize_toSentence M).symm⟩

theorem SigmaOneDefinable.isoClosed (h : SigmaOneDefinable k K) : IsoClosed K := by
  intro M N _ e
  obtain ⟨Φ, hΦ⟩ := h
  have : Finite N := Finite.of_equiv _ e.toEquiv
  rw [hΦ M, hΦ N]
  exact Φ.realize_iff_of_equiv e

theorem PiOneDefinable.isoClosed (h : PiOneDefinable k K) : IsoClosed K := by
  intro M N _ e
  obtain ⟨Φ, hΦ⟩ := h
  have : Finite N := Finite.of_equiv _ e.toEquiv
  rw [hΦ M, hΦ N]
  exact Φ.realize_iff_of_equiv e

theorem SigmaOneDefinable.of_fo (h : FO.Definable K) : SigmaOneDefinable 0 K := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.nil φ, fun M _ => hφ M⟩

theorem PiOneDefinable.of_fo (h : FO.Definable K) : PiOneDefinable 0 K := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.nil φ, fun M _ => hφ M⟩

theorem SigmaOneDefinable.of_eso (h : ESO.Definable K) : SigmaOneDefinable 1 K := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨.ofESO Φ, fun M _ => hΦ M⟩

/-- `Σ_1^1` coincides with existential second-order logic `ESO`. -/
theorem sigmaOneDefinable_one_iff_eso : SigmaOneDefinable 1 K ↔ ESO.Definable K := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    cases Φ with
    | cons hfin arity ψ =>
      cases ψ with
      | nil φ => exact ⟨⟨_, arity, φ⟩, hΦ⟩
  · exact SigmaOneDefinable.of_eso

/-- **Quantifier duality**: a class is `Π_k^1`-definable iff its complement is `Σ_k^1`-definable. -/
theorem compl_sigmaOneDefinable_iff_piOneDefinable :
    SigmaOneDefinable k Kᶜ ↔ PiOneDefinable k K := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Φ.neg, fun M _ => ?_⟩
    rw [Φ.realize_neg M, ← hΦ M, Set.mem_compl_iff, not_not]
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Φ.neg, fun M _ => ?_⟩
    rw [Φ.realize_neg M, ← hΦ M, Set.mem_compl_iff]

/-- **Quantifier duality**: a class is `Σ_k^1`-definable iff its complement is `Π_k^1`-definable. -/
theorem compl_piOneDefinable_iff_sigmaOneDefinable :
    PiOneDefinable k Kᶜ ↔ SigmaOneDefinable k K := by
  rw [← compl_sigmaOneDefinable_iff_piOneDefinable, compl_compl]

theorem SigmaOneDefinable.mono (h : k ≤ k') (hK : SigmaOneDefinable k K) :
    SigmaOneDefinable k' K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact ⟨Φ.padTo h, fun M _ => (hΦ M).trans (Φ.realize_padTo h M).symm⟩

theorem PiOneDefinable.mono (h : k ≤ k') (hK : PiOneDefinable k K) :
    PiOneDefinable k' K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact ⟨Φ.padTo h, fun M _ => (hΦ M).trans (Φ.realize_padTo h M).symm⟩

theorem SigmaOneDefinable.to_piOneDefinable_succ (hK : SigmaOneDefinable k K) :
    PiOneDefinable (k + 1) K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact ⟨Φ.padStart, fun M _ => (hΦ M).trans (Φ.realize_padStart M).symm⟩

theorem PiOneDefinable.to_sigmaOneDefinable_succ (hK : PiOneDefinable k K) :
    SigmaOneDefinable (k + 1) K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact ⟨Φ.padStart, fun M _ => (hΦ M).trans (Φ.realize_padStart M).symm⟩

/-- `Σ_k^1`-definability is closed under first-order reductions. -/
theorem SigmaOneDefinable.of_reduces {L' : Language.{u', v'}} [L'.IsRelational]
    {K' : Set (Bundled.{w} L'.Structure)} (hK' : SigmaOneDefinable k K') (h : FO.Reduces K K') :
    SigmaOneDefinable k K := by
  obtain ⟨κ, _, I, hI⟩ := h
  obtain ⟨Φ, hΦ⟩ := hK'
  refine ⟨I.onPrefixSentence Φ, fun M _ => ?_⟩
  rw [hI M, hΦ (Bundled.of (I.Model M)), I.realize_onPrefixSentence]
  rfl

/-- `Π_k^1`-definability is closed under first-order reductions. -/
theorem PiOneDefinable.of_reduces {L' : Language.{u', v'}} [L'.IsRelational]
    {K' : Set (Bundled.{w} L'.Structure)} (hK' : PiOneDefinable k K') (h : FO.Reduces K K') :
    PiOneDefinable k K := by
  obtain ⟨κ, _, I, hI⟩ := h
  obtain ⟨Φ, hΦ⟩ := hK'
  refine ⟨I.onPrefixSentence Φ, fun M _ => ?_⟩
  rw [hI M, hΦ (Bundled.of (I.Model M)), I.realize_onPrefixSentence]
  rfl

/-- **Second-Order Prenex Normalization**: a class of finite structures is `SO`-definable if and
only if it is `Σ_k^1`-definable for some `k : ℕ`. -/
theorem definable_iff_exists_sigmaOneDefinable (K : Set (Bundled.{w} L.Structure)) :
    Definable K ↔ ∃ k, SigmaOneDefinable k K := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨k, Φ, hΦ⟩ := Sentence.exists_prefixSentence.{u, v, w} φ
    exact ⟨k, Φ, fun M _ => (hφ M).trans (hΦ M)⟩
  · rintro ⟨k, hK⟩
    exact hK.toDefinable

/-- `SO`-definability is equally the union of the `Π_k^1` levels. -/
theorem definable_iff_exists_piOneDefinable (K : Set (Bundled.{w} L.Structure)) :
    Definable K ↔ ∃ k, PiOneDefinable k K := by
  rw [definable_iff_exists_sigmaOneDefinable]
  exact ⟨fun ⟨k, h⟩ => ⟨k + 1, h.to_piOneDefinable_succ⟩,
    fun ⟨k, h⟩ => ⟨k + 1, h.to_sigmaOneDefinable_succ⟩⟩

/-- Every second-order definable class of finite structures is closed under isomorphism. -/
theorem Definable.isoClosed (hK : Definable K) : IsoClosed K := by
  obtain ⟨_, h⟩ := (definable_iff_exists_sigmaOneDefinable K).1 hK
  exact h.isoClosed

/-! ### Ordered second-order hierarchies -/

namespace Ordered

open FO.Ordered (language)

/-- An ordered query is **`Σ_k^1`-definable** when one prenex `Σ_k^1` sentence in the canonical
ordered language defines it on all ordered structures (`size ≥ 2`). -/
@[expose] def SigmaOneDefinable {L : Language.{u, v}} (k : ℕ) (K : FO.Ordered.Query L) : Prop :=
  ∃ Φ : PrefixSentence (language L) true k, ∀ M : FO.Ordered.Structure L, M ∈ K ↔ Φ.Realize M

/-- An ordered query is **`Π_k^1`-definable** when one prenex `Π_k^1` sentence in the canonical
ordered language defines it on all ordered structures (`size ≥ 2`). -/
@[expose] def PiOneDefinable {L : Language.{u, v}} (k : ℕ) (K : FO.Ordered.Query L) : Prop :=
  ∃ Φ : PrefixSentence (language L) false k, ∀ M : FO.Ordered.Structure L, M ∈ K ↔ Φ.Realize M

/-- An ordered query is **second-order definable** when one `SO.Sentence` in the canonical ordered
language defines it on all ordered structures (`size ≥ 2`). -/
@[expose] def SODefinable {L : Language.{u, v}} (K : FO.Ordered.Query L) : Prop :=
  ∃ φ : Sentence (language L), ∀ M : FO.Ordered.Structure L, M ∈ K ↔ φ.Realize M

variable {L : Language.{u, v}} {k k' : ℕ} {K : FO.Ordered.Query L}

theorem SigmaOneDefinable.toSODefinable (h : SigmaOneDefinable k K) : SODefinable K := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ.toSentence, fun M => (hΦ M).trans (Φ.realize_toSentence M).symm⟩

theorem PiOneDefinable.toSODefinable (h : PiOneDefinable k K) : SODefinable K := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ.toSentence, fun M => (hΦ M).trans (Φ.realize_toSentence M).symm⟩

theorem compl_sigmaOneDefinable_iff_piOneDefinable :
    SigmaOneDefinable k Kᶜ ↔ PiOneDefinable k K := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Φ.neg, fun M => ?_⟩
    rw [Φ.realize_neg M, ← hΦ M, Set.mem_compl_iff, not_not]
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Φ.neg, fun M => ?_⟩
    rw [Φ.realize_neg M, ← hΦ M, Set.mem_compl_iff]

theorem compl_piOneDefinable_iff_sigmaOneDefinable :
    PiOneDefinable k Kᶜ ↔ SigmaOneDefinable k K := by
  rw [← compl_sigmaOneDefinable_iff_piOneDefinable, compl_compl]

theorem SigmaOneDefinable.mono (h : k ≤ k') (hK : SigmaOneDefinable k K) :
    SigmaOneDefinable k' K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact ⟨Φ.padTo h, fun M => (hΦ M).trans (Φ.realize_padTo h M).symm⟩

theorem PiOneDefinable.mono (h : k ≤ k') (hK : PiOneDefinable k K) :
    PiOneDefinable k' K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact ⟨Φ.padTo h, fun M => (hΦ M).trans (Φ.realize_padTo h M).symm⟩

theorem SigmaOneDefinable.to_piOneDefinable_succ (hK : SigmaOneDefinable k K) :
    PiOneDefinable (k + 1) K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact ⟨Φ.padStart, fun M => (hΦ M).trans (Φ.realize_padStart M).symm⟩

theorem PiOneDefinable.to_sigmaOneDefinable_succ (hK : PiOneDefinable k K) :
    SigmaOneDefinable (k + 1) K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact ⟨Φ.padStart, fun M => (hΦ M).trans (Φ.realize_padStart M).symm⟩

/-- **Ordered second-order prenex normalization**: an ordered query is `SO`-definable iff it is
`Σ_k^1`-definable for some `k : ℕ`. -/
theorem soDefinable_iff_exists_sigmaOneDefinable (K : FO.Ordered.Query L) :
    SODefinable K ↔ ∃ k, SigmaOneDefinable k K := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨k, Φ, hΦ⟩ := Sentence.exists_prefixSentence.{u, v, 0} φ
    exact ⟨k, Φ, fun M => (hφ M).trans (hΦ M)⟩
  · rintro ⟨k, hK⟩
    exact hK.toSODefinable

/-- Ordered `SO`-definability is equally the union of the ordered `Π_k^1` levels. -/
theorem soDefinable_iff_exists_piOneDefinable (K : FO.Ordered.Query L) :
    SODefinable K ↔ ∃ k, PiOneDefinable k K := by
  rw [soDefinable_iff_exists_sigmaOneDefinable]
  exact ⟨fun ⟨k, h⟩ => ⟨k + 1, h.to_piOneDefinable_succ⟩,
    fun ⟨k, h⟩ => ⟨k + 1, h.to_sigmaOneDefinable_succ⟩⟩

/-- Ordered second-order definability is closed under complement. -/
theorem SODefinable.compl (hK : SODefinable K) : SODefinable Kᶜ := by
  obtain ⟨k, hk⟩ := (soDefinable_iff_exists_sigmaOneDefinable K).mp hK
  exact (compl_piOneDefinable_iff_sigmaOneDefinable.mpr hk).toSODefinable

end Ordered

end Cslib.Logic.SO
