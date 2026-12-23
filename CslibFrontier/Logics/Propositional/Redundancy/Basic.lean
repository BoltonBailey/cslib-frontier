/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import CslibFrontier.Logics.Propositional.ClauseSet.Satisfiable
public import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.TakeDrop

/-!
# Redundancy-Based Propositional Proof Systems

Core definitions for propositional clause sets with partial assignments, clause and formula
restrictions, projection onto a literal, resolution, unit propagation, extended resolution (`ER`),
blocked clauses (`BC`), resolution asymmetric tautologies (`RAT`), set-blocked clauses (`SBC`),
generalized extended resolution (`GER`), the no-new-variable fragment `SBC⁻`, and minimum proof
sizes `sizeRes` and `sizeSBCNoNew`.

All definitions build directly on `Cslib.Logic.PL.Literal` (`V × Bool`) and
`Cslib.Logic.PL.ClauseSet` (`Finset (Finset (Literal V))`) over an arbitrary variable type `V`.

## Relationship to list-based `CNF` modules

Existing propositional proof modules on `Cslib.Logic.PL.CNF`—including
`Cslib.Logic.PL.CNF.IsProof` (`CslibFrontier/Logics/Propositional/Resolution/Proof.lean`),
`Cslib.Logic.PL.CNF.restrictBy` (`CslibFrontier/Logics/Propositional/Resolution/Restrict.lean`),
and the executable hint-checked `LRAT`/`RAT` verifier `Cslib.Logic.PL.CNF.checkLRATRat`
(`CslibFrontier/Logics/Propositional/CNF/LRATRat.lean`)—represent clauses and formulas as lists
and formalize resolution without weakening. This hierarchy works over set-based `ClauseSet V`
instead so that clause insertion, set differences, and projections onto a literal are canonical
without list-order or deduplication bookkeeping, resolution includes explicit nontautological
weakening and nontautological resolvents, and the redundancy systems `BC`, `RAT`, `SBC`, `ER`,
`GER`, and `SBC⁻` match the set-based proof-complexity presentation in [Kullmann1999],
[KieslSeidlTompitsBiere2018], [BussThapen2021], and [Yolcu2024].

## Main definitions

* `IsTautology`, `IsNontaut`, `IsNontautFormula`: tautological and nontautological clauses and
  formulas.
* `varsClause`, `varsFormula`, `negLitSet`, `proj`: syntactic operations on clauses and formulas,
  including projection onto a literal.
* `PartialAssign`, `SatisfiesLit`, `SatisfiesClause`, `SatisfiesFormula`, `restrictClause`,
  `restrictFormula`, `assignOfLitSet`, `negAssign`, `sbcAssign`: partial assignments,
  satisfaction, and restrictions.
* `Equisatisfiable`: equisatisfiability of two clause sets via `ClauseSet.Satisfiable`.
* `IsResolvent`, `IsWeakening`, `IsResStep`, `IsUnitResStep`, `IsClauseProof`, `IsResProof`,
  `sizeRes`, `IsUnitPropProof`, `UnitPropDerives`: resolution proofs, proof size, and unit
  propagation.
* `traceOfClauses`, `IsClauseDerivation`: cumulative formula traces and clause-level derivations
  corresponding to `IsClauseProof`.
* `ExtensionStep`, `extensionClauses`, `IsExtensionSeq`, `IsExtension`, `IsERProof`: extended
  resolution.
* `IsBC`, `IsBlockedClause`, `IsRAT`, `IsRATClause`, `IsSBC`, `IsSBCClause`: blocked clauses,
  resolution asymmetric tautologies, and set-blocked clauses.
* `ProofNoNewVars`, `IsBCProof`, `IsRATProof`, `IsSBCProof`, `IsSBCNoNewVarProof`,
  `sizeSBCNoNew`, `IsBlockedExtension`, `IsGERProof`: redundancy proof systems and `SBC⁻` size.

## References

* [G. S. Tseitin, *On the Complexity of Derivation in Propositional Calculus*][Tseitin1983]
* [O. Kullmann, *On a Generalization of Extended Resolution*][Kullmann1999]
* [M. Järvisalo, M. J. H. Heule, A. Biere, *Inprocessing Rules*][JarvisaloHeuleBiere2012]
* [B. Kiesl, M. Seidl, H. Tompits, A. Biere, *Local Redundancy in SAT: Generalizations of Blocked
  Clauses*][KieslSeidlTompitsBiere2018]
* [S. Buss, N. Thapen, *DRAT and Propagation Redundancy Proofs Without New
  Variables*][BussThapen2021]
* [E. Yolcu, *Lower Bounds for Set-Blocked Clauses Proofs*][Yolcu2024]
-/

public section

namespace Cslib.Logic.PL.Redundancy

open Finset

section BasicLogic

variable {V : Type*}

/-- A finite set of literals is tautological if it contains a literal and its negation. -/
def IsTautology (C : Finset (Literal V)) : Prop :=
  ∃ l ∈ C, l.negate ∈ C

/-- A finite set of literals is nontautological (contains no complementary literals). -/
def IsNontaut (C : Finset (Literal V)) : Prop :=
  ¬ IsTautology C

/-- A clause set is a nontautological formula if every clause in it is nontautological. -/
def IsNontautFormula (Γ : ClauseSet V) : Prop :=
  ∀ C ∈ Γ, IsNontaut C

/-- A partial assignment `α : V ⇀ Bool`. -/
abbrev PartialAssign (V : Type*) : Type _ := V → Option Bool

/-- A partial assignment `α` satisfies literal `l = (v, b)` if `α v = some b`. -/
def SatisfiesLit (α : PartialAssign V) (l : Literal V) : Prop :=
  α l.1 = some l.2

/-- Decidability of `SatisfiesLit`. -/
instance instDecidableSatisfiesLit (α : PartialAssign V) (l : Literal V) :
    Decidable (SatisfiesLit α l) :=
  inferInstanceAs (Decidable (α l.1 = some l.2))

/-- A partial assignment `α` satisfies a clause `C` if it satisfies some literal of `C`. -/
def SatisfiesClause (α : PartialAssign V) (C : Finset (Literal V)) : Prop :=
  ∃ l ∈ C, SatisfiesLit α l

/-- Decidability of `SatisfiesClause`. -/
instance instDecidableSatisfiesClause (α : PartialAssign V) (C : Finset (Literal V)) :
    Decidable (SatisfiesClause α C) :=
  inferInstanceAs (Decidable (∃ l ∈ C, SatisfiesLit α l))

/-- A partial assignment `α` satisfies a formula `Γ` if it satisfies every clause in `Γ`. -/
def SatisfiesFormula (α : PartialAssign V) (Γ : ClauseSet V) : Prop :=
  ∀ C ∈ Γ, SatisfiesClause α C

/-- Decidability of `SatisfiesFormula`. -/
instance instDecidableSatisfiesFormula (α : PartialAssign V) (Γ : ClauseSet V) :
    Decidable (SatisfiesFormula α Γ) :=
  inferInstanceAs (Decidable (∀ C ∈ Γ, SatisfiesClause α C))

/-- The restriction `C|_α` of a clause under a partial assignment, dropping
literals falsified by `α`. -/
def restrictClause (α : PartialAssign V) (C : Finset (Literal V)) : Finset (Literal V) :=
  C.filter fun l => α l.1 ≠ some (!l.2)

/-- Two formulas are equisatisfiable. -/
def Equisatisfiable (Γ Δ : ClauseSet V) : Prop :=
  ClauseSet.Satisfiable Γ ↔ ClauseSet.Satisfiable Δ

lemma isTautology_iff {C : Finset (Literal V)} :
    IsTautology C ↔ ∃ l ∈ C, l.negate ∈ C := Iff.rfl

lemma isNontaut_iff {C : Finset (Literal V)} :
    IsNontaut C ↔ ∀ l ∈ C, l.negate ∉ C := by
  simp [IsNontaut, IsTautology]

lemma isNontaut_empty : IsNontaut (∅ : Finset (Literal V)) := by
  simp [IsNontaut, IsTautology]

lemma IsNontaut.subset {C D : Finset (Literal V)} (hD : IsNontaut D) (hCD : C ⊆ D) :
    IsNontaut C :=
  fun ⟨l, hl, hln⟩ => hD ⟨l, hCD hl, hCD hln⟩

lemma mem_restrictClause {α : PartialAssign V} {C : Finset (Literal V)} {l : Literal V} :
    l ∈ restrictClause α C ↔ l ∈ C ∧ α l.1 ≠ some (!l.2) := by
  simp [restrictClause]

lemma restrictClause_subset (α : PartialAssign V) (C : Finset (Literal V)) :
    restrictClause α C ⊆ C :=
  filter_subset _ _

lemma formulaSat_iff_exists_partialAssign {Γ : ClauseSet V} :
    ClauseSet.Satisfiable Γ ↔ ∃ α : PartialAssign V, SatisfiesFormula α Γ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v => some (σ v), fun C hC => ?_⟩
    obtain ⟨l, hl, hsat⟩ := hσ C hC
    exact ⟨l, hl, congrArg some hsat⟩
  · rintro ⟨α, hα⟩
    refine ⟨fun v => (α v).getD false, fun C hC => ?_⟩
    obtain ⟨l, hl, hsat⟩ := hα C hC
    exact ⟨l, hl, by simp only [SatisfiesLit] at hsat; simp [hsat]⟩

end BasicLogic

section PropositionalLogic

variable {V : Type*} [DecidableEq V]

/-- Decidability of `IsTautology`. -/
instance instDecidableIsTautology (C : Finset (Literal V)) : Decidable (IsTautology C) :=
  inferInstanceAs (Decidable (∃ l ∈ C, l.negate ∈ C))

/-- Decidability of `IsNontaut`. -/
instance instDecidableIsNontaut (C : Finset (Literal V)) : Decidable (IsNontaut C) :=
  inferInstanceAs (Decidable (¬ IsTautology C))

/-- The set of variables occurring in a clause (set of literals). -/
def varsClause (C : Finset (Literal V)) : Finset V :=
  C.image Prod.fst

/-- The set of variables occurring in a formula. -/
def varsFormula (Γ : ClauseSet V) : Finset V :=
  Γ.biUnion varsClause

/-- Pointwise negation of a set of literals. -/
def negLitSet (L : Finset (Literal V)) : Finset (Literal V) :=
  L.image Std.Internal.Sat.Literal.negate

/-- The projection of a formula `Γ` onto a literal `p`. -/
def proj (p : Literal V) (Γ : ClauseSet V) : ClauseSet V :=
  (Γ.filter fun C => p ∈ C).image fun C => C.erase p

/-- The restriction `Γ|_α` of a formula under a partial assignment. -/
def restrictFormula (α : PartialAssign V) (Γ : ClauseSet V) : ClauseSet V :=
  (Γ.filter fun C => ¬ SatisfiesClause α C).image (restrictClause α)

/-- The partial assignment corresponding to a set of literals `L`: sets `v ↦ true` if
`(v, true) ∈ L` and `v ↦ false` if `(v, false) ∈ L` (well-defined when `L` is nontautological). -/
def assignOfLitSet (L : Finset (Literal V)) : PartialAssign V :=
  fun v =>
    if (v, true) ∈ L then some true
    else if (v, false) ∈ L then some false
    else none

/-- The smallest partial assignment falsifying all literals in `C`. -/
def negAssign (C : Finset (Literal V)) : PartialAssign V :=
  assignOfLitSet (negLitSet C)

/-- The partial assignment `L ∪ ¬C'` associated with a clause partition `L ⊔ C'`. -/
def sbcAssign (L C' : Finset (Literal V)) : PartialAssign V :=
  assignOfLitSet (L ∪ negLitSet C')

lemma isNontaut_union_iff {C D : Finset (Literal V)} (hC : IsNontaut C) (hD : IsNontaut D) :
    IsNontaut (C ∪ D) ↔ ∀ l ∈ C, l.negate ∉ D := by
  constructor
  · intro h l hl hln
    exact h ⟨l, mem_union_left D hl, mem_union_right C hln⟩
  · intro h ⟨l, hl, hln⟩
    rcases mem_union.mp hl with hlC | hlD <;> rcases mem_union.mp hln with hlnC | hlnD
    · exact hC ⟨l, hlC, hlnC⟩
    · exact h l hlC hlnD
    · exact h l.negate hlnC (by simpa [negate_negate] using hlD)
    · exact hD ⟨l, hlD, hlnD⟩

lemma isTautology_union_iff {C D : Finset (Literal V)} (hC : IsNontaut C) (hD : IsNontaut D) :
    IsTautology (C ∪ D) ↔ ∃ l ∈ C, l.negate ∈ D := by
  rw [← not_iff_not]
  simpa [IsNontaut] using isNontaut_union_iff hC hD

@[simp] lemma mem_varsClause {C : Finset (Literal V)} {v : V} :
    v ∈ varsClause C ↔ ∃ b : Bool, (v, b) ∈ C := by
  simp [varsClause]

@[simp] lemma mem_varsFormula {Γ : ClauseSet V} {v : V} :
    v ∈ varsFormula Γ ↔ ∃ C ∈ Γ, v ∈ varsClause C := by
  simp [varsFormula]

lemma varsFormula_mono {Γ Δ : ClauseSet V} (h : Γ ⊆ Δ) :
    varsFormula Γ ⊆ varsFormula Δ :=
  biUnion_subset_biUnion_of_subset_left varsClause h

@[simp] lemma varsClause_empty : varsClause (∅ : Finset (Literal V)) = ∅ := by
  simp [varsClause]

@[simp] lemma varsClause_union (C D : Finset (Literal V)) :
    varsClause (C ∪ D) = varsClause C ∪ varsClause D :=
  Finset.image_union _ _

@[simp] lemma varsFormula_insert (C : Finset (Literal V)) (Γ : ClauseSet V) :
    varsFormula (insert C Γ) = varsClause C ∪ varsFormula Γ :=
  biUnion_insert

@[simp] lemma varsFormula_union (Γ Δ : ClauseSet V) :
    varsFormula (Γ ∪ Δ) = varsFormula Γ ∪ varsFormula Δ :=
  Finset.union_biUnion

@[simp] lemma mem_negLitSet {L : Finset (Literal V)} {l : Literal V} :
    l ∈ negLitSet L ↔ l.negate ∈ L := by
  simp only [negLitSet, mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    simpa [negate_negate] using hm
  · intro h
    exact ⟨l.negate, h, negate_negate l⟩

private lemma isNontaut_negLitSet {L : Finset (Literal V)} (hL : IsNontaut L) :
    IsNontaut (negLitSet L) := by
  intro ⟨l, hl, hln⟩
  rw [mem_negLitSet] at hl hln
  exact hL ⟨l.negate, hl, by simpa [negate_negate] using hln⟩

lemma mem_proj {p : Literal V} {Γ : ClauseSet V} {D' : Finset (Literal V)} :
    D' ∈ proj p Γ ↔ ∃ D ∈ Γ, p ∈ D ∧ D.erase p = D' := by
  simp [proj, and_assoc]

lemma mem_restrictFormula {α : PartialAssign V} {Γ : ClauseSet V} {D : Finset (Literal V)} :
    D ∈ restrictFormula α Γ ↔ ∃ C ∈ Γ, ¬ SatisfiesClause α C ∧ restrictClause α C = D := by
  simp [restrictFormula, and_assoc]

private lemma restrictClause_eq_self {α : PartialAssign V} {C : Finset (Literal V)}
    (h : ∀ v ∈ varsClause C, α v = none) : restrictClause α C = C := by
  ext l
  simp only [mem_restrictClause, and_iff_left_iff_imp]
  intro hl
  have hnone := h l.1 (mem_varsClause.mpr ⟨l.2, hl⟩)
  simp [hnone]

private lemma not_satisfiesClause_of_none {α : PartialAssign V} {C : Finset (Literal V)}
    (h : ∀ v ∈ varsClause C, α v = none) : ¬ SatisfiesClause α C := by
  rintro ⟨l, hl, hsat⟩
  have hnone := h l.1 (mem_varsClause.mpr ⟨l.2, hl⟩)
  simp [SatisfiesLit, hnone] at hsat

lemma restrictFormula_eq_self {α : PartialAssign V} {Γ : ClauseSet V}
    (h : ∀ v ∈ varsFormula Γ, α v = none) : restrictFormula α Γ = Γ := by
  ext D
  rw [mem_restrictFormula]
  constructor
  · rintro ⟨C, hC, -, rfl⟩
    have hCnone : ∀ v ∈ varsClause C, α v = none :=
      fun v hv => h v (mem_varsFormula.mpr ⟨C, hC, hv⟩)
    simpa [restrictClause_eq_self hCnone] using hC
  · intro hD
    have hDnone : ∀ v ∈ varsClause D, α v = none :=
      fun v hv => h v (mem_varsFormula.mpr ⟨D, hD, hv⟩)
    exact ⟨D, hD, not_satisfiesClause_of_none hDnone, restrictClause_eq_self hDnone⟩

lemma satisfiesLit_assignOfLitSet_iff {L : Finset (Literal V)} (hL : IsNontaut L)
    {l : Literal V} : SatisfiesLit (assignOfLitSet L) l ↔ l ∈ L := by
  rcases l with ⟨v, b⟩
  cases b
  · simp only [SatisfiesLit, assignOfLitSet]
    by_cases ht : (v, true) ∈ L
    · simp only [ht, ↓reduceIte, Option.some.injEq, Bool.true_eq_false, false_iff]
      intro hf
      exact hL ⟨(v, true), ht, hf⟩
    · simp [ht]
  · simp only [SatisfiesLit, assignOfLitSet]
    by_cases ht : (v, true) ∈ L
    · simp [ht]
    · by_cases hf : (v, false) ∈ L
      · simp [ht, hf]
      · simp [ht, hf]

lemma satisfiesLit_negAssign_iff {C : Finset (Literal V)} (hC : IsNontaut C) {l : Literal V} :
    SatisfiesLit (negAssign C) l ↔ l.negate ∈ C := by
  rw [negAssign, satisfiesLit_assignOfLitSet_iff (isNontaut_negLitSet hC), mem_negLitSet]

private lemma isNontaut_union_negLitSet_sdiff {C L : Finset (Literal V)} (hC : IsNontaut C)
    (hLC : L ⊆ C) : IsNontaut (L ∪ negLitSet (C \ L)) := by
  rw [isNontaut_union_iff (hC.subset hLC) (isNontaut_negLitSet (hC.subset sdiff_subset))]
  intro l hl hln
  rw [mem_negLitSet, negate_negate] at hln
  exact (mem_sdiff.mp hln).2 hl

lemma satisfiesLit_sbcAssign_iff {C L : Finset (Literal V)} (hC : IsNontaut C) (hLC : L ⊆ C)
    {l : Literal V} :
    SatisfiesLit (sbcAssign L (C \ L)) l ↔ l ∈ L ∨ l.negate ∈ C \ L := by
  rw [sbcAssign, satisfiesLit_assignOfLitSet_iff (isNontaut_union_negLitSet_sdiff hC hLC),
    mem_union, mem_negLitSet]

end PropositionalLogic

/-! ### Proof systems: Resolution, Unit Propagation, ER, BC, RAT, SBC, GER -/

section ProofSystems

variable {V : Type*} [DecidableEq V]

/-- `R` is the resolvent of clauses `C` and `D` on variable `x`. -/
def IsResolvent (C D R : Finset (Literal V)) (x : V) : Prop :=
  (x, true) ∈ C ∧ (x, false) ∈ D ∧
    IsNontaut (C.erase (x, true) ∪ D.erase (x, false)) ∧
    R = C.erase (x, true) ∪ D.erase (x, false)

/-- `D` is a (nontautological) weakening of `C`. -/
def IsWeakening (C D : Finset (Literal V)) : Prop :=
  C ⊆ D ∧ IsNontaut D

/-- A single resolution or weakening step from formula `Φ` adding clause `C`. -/
def IsResStep (Φ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  (∃ D₁ ∈ Φ, ∃ D₂ ∈ Φ, ∃ x, IsResolvent D₁ D₂ C x) ∨
    (∃ D ∈ Φ, IsWeakening D C)

/-- A single unit-propagation resolution or weakening step. -/
def IsUnitResStep (Φ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  (∃ D₁ ∈ Φ, ∃ D₂ ∈ Φ, ∃ x, (D₁.card = 1 ∨ D₂.card = 1) ∧ IsResolvent D₁ D₂ C x) ∨
    (∃ D ∈ Φ, IsWeakening D C)

/-- Generic sequence-of-formulas proof predicate. -/
def IsClauseProof (step : ClauseSet V → Finset (Literal V) → Prop)
    (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  ∃ hne : pf ≠ [],
    pf.head hne = Γ ∧
    (∅ : Finset (Literal V)) ∈ pf.getLast hne ∧
    ∀ (i : ℕ) (hi : i + 1 < pf.length),
      ∃ C, pf[i + 1] = insert C pf[i] ∧ step pf[i] C

/-- A resolution proof of `Γ`. -/
def IsResProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsClauseProof IsResStep Γ pf

/-- Minimum size of a resolution proof of `Γ`, or `⊤` (`∞`) if none exists. -/
noncomputable def sizeRes (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ pf, IsResProof Γ pf ∧ (pf.length : ℕ∞) = n }

/-- A unit propagation proof of `Γ`. -/
def IsUnitPropProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsClauseProof IsUnitResStep Γ pf

/-- `Γ ⊢₁ L`: there exists a unit propagation proof of `Γ ∧ ¬p₁ ∧ ... ∧ ¬p_k`. -/
def UnitPropDerives (Γ : ClauseSet V) (L : Finset (Literal V)) : Prop :=
  ∃ pf, IsUnitPropProof (Γ ∪ L.image fun l => {l.negate}) pf

/-- A single Tseitin extension step introducing fresh variable `var` for `lit₁ ∧ lit₂`. -/
structure ExtensionStep (V : Type*) where
  /-- The fresh extension variable introduced by this step. -/
  var : V
  /-- The first operand literal. -/
  lit₁ : Literal V
  /-- The second operand literal. -/
  lit₂ : Literal V

/-- The three extension clauses `{¬x ∨ p, ¬x ∨ q, x ∨ ¬p ∨ ¬q}` for fresh variable `x` and
literals `p, q`. -/
def extensionClauses (x : V) (p q : Literal V) : ClauseSet V :=
  {{(x, false), p}, {(x, false), q}, {(x, true), p.negate, q.negate}}

/-- `Λ` is built by an ordered sequence of extension-clause introductions over `Γ`. -/
inductive IsExtensionSeq : ClauseSet V → List (ExtensionStep V) → ClauseSet V → Prop
  | nil (Γ : ClauseSet V) : IsExtensionSeq Γ [] ∅
  | cons {Γ Λ : ClauseSet V} {steps : List (ExtensionStep V)}
      {step : ExtensionStep V} :
      IsExtensionSeq Γ steps Λ →
      step.var ∉ varsFormula (Γ ∪ Λ) →
      step.var ≠ step.lit₁.1 →
      step.var ≠ step.lit₂.1 →
      step.lit₁ ≠ step.lit₂.negate →
      IsExtensionSeq Γ (step :: steps) (Λ ∪ extensionClauses step.var step.lit₁ step.lit₂)

/-- `Λ` is an extension for `Γ`. -/
def IsExtension (Γ Λ : ClauseSet V) : Prop :=
  ∃ steps, IsExtensionSeq Γ steps Λ

/-- An extended resolution (`ER`) proof of `Γ` is a pair `(Λ, pf)`. -/
def IsERProof (Γ Λ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsExtension Γ Λ ∧ IsResProof (Γ ∪ Λ) pf

/-! ### Redundancy criteria -/

/-- `C` is a blocked clause (BC) for literal `p ∈ C` with respect to `Γ`. -/
def IsBC (C : Finset (Literal V)) (p : Literal V) (Γ : ClauseSet V) : Prop :=
  IsNontaut C ∧ p ∈ C ∧
    ∀ D ∈ Γ, p.negate ∈ D → IsTautology (C.erase p ∪ D.erase p.negate)

/-- `C` is a blocked clause with respect to `Γ` (for some literal `p ∈ C`). -/
def IsBlockedClause (C : Finset (Literal V)) (Γ : ClauseSet V) : Prop :=
  ∃ p, IsBC C p Γ

/-- `C` is a resolution asymmetric tautology (RAT) for literal `p ∈ C` with respect to `Γ`. -/
def IsRAT (C : Finset (Literal V)) (p : Literal V) (Γ : ClauseSet V) : Prop :=
  IsNontaut C ∧ p ∈ C ∧
    ∀ D ∈ Γ, p.negate ∈ D → UnitPropDerives Γ (C.erase p ∪ D.erase p.negate)

/-- `C` is a RAT with respect to `Γ`. -/
def IsRATClause (C : Finset (Literal V)) (Γ : ClauseSet V) : Prop :=
  ∃ p, IsRAT C p Γ

/-- `C` is a set-blocked clause (SBC) for nonempty `L ⊆ C` with respect to `Γ`. -/
def IsSBC (C L : Finset (Literal V)) (Γ : ClauseSet V) : Prop :=
  IsNontaut C ∧ L.Nonempty ∧ L ⊆ C ∧
    ∀ D ∈ Γ, (D ∩ negLitSet L).Nonempty → Disjoint D L →
      IsTautology ((C \ L) ∪ (D \ negLitSet L))

/-- Every blocked clause for literal `p` is set-blocked for the singleton `{p}`. -/
lemma IsBC.isSBC {C : Finset (Literal V)} {p : Literal V} {Γ : ClauseSet V}
    (hBC : IsBC C p Γ) : IsSBC C {p} Γ := by
  obtain ⟨hCnt, hpC, hblock⟩ := hBC
  refine ⟨hCnt, Finset.singleton_nonempty p, Finset.singleton_subset_iff.mpr hpC,
    fun D hDΓ hne _ => ?_⟩
  obtain ⟨l, hl⟩ := hne
  rcases Finset.mem_inter.mp hl with ⟨hlD, hlN⟩
  have hlp : l = p.negate := by
    simpa [negLitSet, Finset.mem_image] using hlN
  subst hlp
  have hneg_eq : negLitSet ({p} : Finset (Literal V)) = {p.negate} := by
    simp [negLitSet]
  rw [hneg_eq, Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase]
  exact hblock D hDΓ hlD

/-- `C` is a set-blocked clause with respect to `Γ`. -/
def IsSBCClause (C : Finset (Literal V)) (Γ : ClauseSet V) : Prop :=
  ∃ L, IsSBC C L Γ

/-- A single `BC` proof step. -/
def IsBCStep (Φ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  IsResStep Φ C ∨ IsBlockedClause C Φ

/-- A single `RAT` proof step. -/
def IsRATStep (Φ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  IsResStep Φ C ∨ IsRATClause C Φ

/-- A single `SBC` proof step. -/
def IsSBCStep (Φ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  IsResStep Φ C ∨ IsSBCClause C Φ

/-- A sequence-of-formulas proof uses no new variables relative to `Γ`. -/
def ProofNoNewVars (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  ∀ Φ ∈ pf, varsFormula Φ ⊆ varsFormula Γ

/-- Blocked clauses (`BC`) proof. -/
def IsBCProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsClauseProof IsBCStep Γ pf

/-- Resolution asymmetric tautologies (`RAT`) proof. -/
def IsRATProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsClauseProof IsRATStep Γ pf

/-- Set-blocked clauses (`SBC`) proof. -/
def IsSBCProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsClauseProof IsSBCStep Γ pf

/-- `SBC⁻` proof (without new variables). -/
def IsSBCNoNewVarProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsSBCProof Γ pf ∧ ProofNoNewVars Γ pf

/-- `Λ` is a blocked extension for `Γ`. -/
def IsBlockedExtension (Γ Λ : ClauseSet V) : Prop :=
  ∃ Γ' : ClauseSet V, Γ' ⊆ Γ ∧
    ∃ cs : List (Finset (Literal V)),
      cs.Nodup ∧
      cs.toFinset = Λ ∪ (Γ \ Γ') ∧
      ∀ (i : ℕ) (hi : i < cs.length),
        IsBlockedClause cs[i] (Γ' ∪ (cs.take i).toFinset)

/-- Generalized extended resolution (`GER`) proof. -/
def IsGERProof (Γ Λ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsBlockedExtension Γ Λ ∧ IsResProof (Γ ∪ Λ) pf

/-- Minimum proof size in `SBC⁻`. -/
noncomputable def sizeSBCNoNew (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ pf, IsSBCNoNewVarProof Γ pf ∧ (pf.length : ℕ∞) = n }

/-! ### Basic monotonicity & proof-structure helpers -/

lemma IsSBC.anti {C L : Finset (Literal V)} {Γ Δ : ClauseSet V}
    (h : IsSBC C L Δ) (hΓΔ : Γ ⊆ Δ) : IsSBC C L Γ :=
  let ⟨hnt, hne, hLC, hblock⟩ := h
  ⟨hnt, hne, hLC, fun D hD hneD hdisj => hblock D (hΓΔ hD) hneD hdisj⟩

lemma IsSBCClause.anti {C : Finset (Literal V)} {Γ Δ : ClauseSet V}
    (h : IsSBCClause C Δ) (hΓΔ : Γ ⊆ Δ) : IsSBCClause C Γ :=
  let ⟨L, hL⟩ := h
  ⟨L, hL.anti hΓΔ⟩

lemma IsResStep.mono {Φ Ψ : ClauseSet V} {C : Finset (Literal V)}
    (h : IsResStep Φ C) (hsub : Φ ⊆ Ψ) : IsResStep Ψ C := by
  rcases h with ⟨D₁, hD₁, D₂, hD₂, x, hR⟩ | ⟨D, hD, hW⟩
  · exact Or.inl ⟨D₁, hsub hD₁, D₂, hsub hD₂, x, hR⟩
  · exact Or.inr ⟨D, hsub hD, hW⟩

lemma IsClauseProof.mono_step {s₁ s₂ : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {pf : List (ClauseSet V)} (h : IsClauseProof s₁ Γ pf)
    (hs : ∀ Φ C, s₁ Φ C → s₂ Φ C) : IsClauseProof s₂ Γ pf := by
  obtain ⟨hne, hhead, hbot, hstep⟩ := h
  refine ⟨hne, hhead, hbot, fun i hi => ?_⟩
  obtain ⟨C, hCeq, hC⟩ := hstep i hi
  exact ⟨C, hCeq, hs _ _ hC⟩

lemma isResProof_singleton_of_empty_mem {Γ : ClauseSet V} (h : (∅ : Finset (Literal V)) ∈ Γ) :
    IsResProof Γ [Γ] :=
  ⟨by simp, rfl, by simpa using h, fun i hi => by simp at hi⟩

/-! ### Semantic characterization APIs (encapsulation-preserving) -/

omit [DecidableEq V] in
lemma isNontautFormula_iff {Γ : ClauseSet V} :
    IsNontautFormula Γ ↔ ∀ C ∈ Γ, IsNontaut C := Iff.rfl

omit [DecidableEq V] in
lemma satisfiesLit_iff {α : PartialAssign V} {l : Literal V} :
    SatisfiesLit α l ↔ α l.1 = some l.2 := Iff.rfl

omit [DecidableEq V] in
lemma satisfiesClause_iff {α : PartialAssign V} {C : Finset (Literal V)} :
    SatisfiesClause α C ↔ ∃ l ∈ C, SatisfiesLit α l := Iff.rfl

omit [DecidableEq V] in
lemma satisfiesFormula_iff {α : PartialAssign V} {Γ : ClauseSet V} :
    SatisfiesFormula α Γ ↔ ∀ C ∈ Γ, SatisfiesClause α C := Iff.rfl

omit [DecidableEq V] in
lemma equisatisfiable_iff {Γ Δ : ClauseSet V} :
    Equisatisfiable Γ Δ ↔ (ClauseSet.Satisfiable Γ ↔ ClauseSet.Satisfiable Δ) := Iff.rfl

omit [DecidableEq V] in
lemma equisatisfiable_refl (Γ : ClauseSet V) : Equisatisfiable Γ Γ := Iff.rfl

lemma assignOfLitSet_eq_none {L : Finset (Literal V)} {v : V} (hv : v ∉ varsClause L) :
    assignOfLitSet L v = none := by
  have ht : (v, true) ∉ L := fun h => hv (mem_varsClause.mpr ⟨true, h⟩)
  have hf : (v, false) ∉ L := fun h => hv (mem_varsClause.mpr ⟨false, h⟩)
  simp [assignOfLitSet, ht, hf]

lemma isResolvent_iff {C D R : Finset (Literal V)} {x : V} :
    IsResolvent C D R x ↔
      (x, true) ∈ C ∧ (x, false) ∈ D ∧
      IsNontaut (C.erase (x, true) ∪ D.erase (x, false)) ∧
      R = C.erase (x, true) ∪ D.erase (x, false) := Iff.rfl

omit [DecidableEq V] in
lemma isWeakening_iff {C D : Finset (Literal V)} :
    IsWeakening C D ↔ C ⊆ D ∧ IsNontaut D := Iff.rfl

lemma isResStep_iff {Φ : ClauseSet V} {C : Finset (Literal V)} :
    IsResStep Φ C ↔
      (∃ D₁ ∈ Φ, ∃ D₂ ∈ Φ, ∃ x, IsResolvent D₁ D₂ C x) ∨
        (∃ D ∈ Φ, IsWeakening D C) := Iff.rfl

lemma isUnitResStep_iff {Φ : ClauseSet V} {C : Finset (Literal V)} :
    IsUnitResStep Φ C ↔
      (∃ D₁ ∈ Φ, ∃ D₂ ∈ Φ, ∃ x, (D₁.card = 1 ∨ D₂.card = 1) ∧ IsResolvent D₁ D₂ C x) ∨
        (∃ D ∈ Φ, IsWeakening D C) := Iff.rfl

lemma isClauseProof_iff {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsClauseProof step Γ pf ↔
      ∃ hne : pf ≠ [],
        pf.head hne = Γ ∧
        (∅ : Finset (Literal V)) ∈ pf.getLast hne ∧
        ∀ (i : ℕ) (hi : i + 1 < pf.length),
          ∃ C, pf[i + 1] = insert C pf[i] ∧ step pf[i] C := Iff.rfl

lemma IsClauseProof.ne_nil {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {pf : List (ClauseSet V)} (h : IsClauseProof step Γ pf) :
    pf ≠ [] := h.1

lemma isResProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsResProof Γ pf ↔ IsClauseProof IsResStep Γ pf := Iff.rfl

lemma isUnitPropProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsUnitPropProof Γ pf ↔ IsClauseProof IsUnitResStep Γ pf := Iff.rfl

lemma unitPropDerives_iff {Γ : ClauseSet V} {L : Finset (Literal V)} :
    UnitPropDerives Γ L ↔ ∃ pf, IsUnitPropProof (Γ ∪ L.image fun l => {l.negate}) pf := Iff.rfl

lemma mem_extensionClauses {x : V} {p q : Literal V} {C : Finset (Literal V)} :
    C ∈ extensionClauses x p q ↔
      C = {(x, false), p} ∨ C = {(x, false), q} ∨ C = {(x, true), p.negate, q.negate} := by
  simp [extensionClauses]

lemma isExtension_iff {Γ Λ : ClauseSet V} :
    IsExtension Γ Λ ↔ ∃ steps, IsExtensionSeq Γ steps Λ := Iff.rfl

lemma isERProof_iff {Γ Λ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsERProof Γ Λ pf ↔ IsExtension Γ Λ ∧ IsResProof (Γ ∪ Λ) pf := Iff.rfl

lemma isBC_iff {C : Finset (Literal V)} {p : Literal V} {Γ : ClauseSet V} :
    IsBC C p Γ ↔
      IsNontaut C ∧ p ∈ C ∧
      ∀ D ∈ Γ, p.negate ∈ D → IsTautology (C.erase p ∪ D.erase p.negate) := Iff.rfl

lemma isBlockedClause_iff {C : Finset (Literal V)} {Γ : ClauseSet V} :
    IsBlockedClause C Γ ↔ ∃ p, IsBC C p Γ := Iff.rfl

lemma isRAT_iff {C : Finset (Literal V)} {p : Literal V} {Γ : ClauseSet V} :
    IsRAT C p Γ ↔
      IsNontaut C ∧ p ∈ C ∧
      ∀ D ∈ Γ, p.negate ∈ D → UnitPropDerives Γ (C.erase p ∪ D.erase p.negate) := Iff.rfl

lemma isRATClause_iff {C : Finset (Literal V)} {Γ : ClauseSet V} :
    IsRATClause C Γ ↔ ∃ p, IsRAT C p Γ := Iff.rfl

lemma isSBC_iff {C L : Finset (Literal V)} {Γ : ClauseSet V} :
    IsSBC C L Γ ↔
      IsNontaut C ∧ L.Nonempty ∧ L ⊆ C ∧
      ∀ D ∈ Γ, (D ∩ negLitSet L).Nonempty → Disjoint D L →
        IsTautology ((C \ L) ∪ (D \ negLitSet L)) := Iff.rfl

lemma isSBCClause_iff {C : Finset (Literal V)} {Γ : ClauseSet V} :
    IsSBCClause C Γ ↔ ∃ L, IsSBC C L Γ := Iff.rfl

lemma isBCStep_iff {Φ : ClauseSet V} {C : Finset (Literal V)} :
    IsBCStep Φ C ↔ IsResStep Φ C ∨ IsBlockedClause C Φ := Iff.rfl

lemma isRATStep_iff {Φ : ClauseSet V} {C : Finset (Literal V)} :
    IsRATStep Φ C ↔ IsResStep Φ C ∨ IsRATClause C Φ := Iff.rfl

lemma isSBCStep_iff {Φ : ClauseSet V} {C : Finset (Literal V)} :
    IsSBCStep Φ C ↔ IsResStep Φ C ∨ IsSBCClause C Φ := Iff.rfl

lemma proofNoNewVars_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    ProofNoNewVars Γ pf ↔ ∀ Φ ∈ pf, varsFormula Φ ⊆ varsFormula Γ := Iff.rfl

lemma isBCProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsBCProof Γ pf ↔ IsClauseProof IsBCStep Γ pf := Iff.rfl

lemma isRATProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsRATProof Γ pf ↔ IsClauseProof IsRATStep Γ pf := Iff.rfl

lemma isSBCProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsSBCProof Γ pf ↔ IsClauseProof IsSBCStep Γ pf := Iff.rfl

lemma isSBCNoNewVarProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsSBCNoNewVarProof Γ pf ↔ IsSBCProof Γ pf ∧ ProofNoNewVars Γ pf := Iff.rfl

lemma isBlockedExtension_iff {Γ Λ : ClauseSet V} :
    IsBlockedExtension Γ Λ ↔
      ∃ Γ' : ClauseSet V, Γ' ⊆ Γ ∧
        ∃ cs : List (Finset (Literal V)),
          cs.Nodup ∧
          cs.toFinset = Λ ∪ (Γ \ Γ') ∧
          ∀ (i : ℕ) (hi : i < cs.length),
            IsBlockedClause cs[i] (Γ' ∪ (cs.take i).toFinset) := Iff.rfl

lemma isGERProof_iff {Γ Λ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsGERProof Γ Λ pf ↔ IsBlockedExtension Γ Λ ∧ IsResProof (Γ ∪ Λ) pf := Iff.rfl

/-! ### Proof-size `sInf` API -/

lemma sizeRes_le_of_proof {Γ : ClauseSet V} {pf : List (ClauseSet V)} (h : IsResProof Γ pf) :
    sizeRes Γ ≤ (pf.length : ℕ∞) :=
  sInf_le ⟨pf, h, rfl⟩

lemma le_sizeRes_of_forall {Γ : ClauseSet V} {m : ℕ∞}
    (h : ∀ pf, IsResProof Γ pf → m ≤ (pf.length : ℕ∞)) : m ≤ sizeRes Γ := by
  refine le_sInf ?_
  rintro _ ⟨pf, hpf, rfl⟩
  exact h pf hpf

lemma sizeSBCNoNew_le_of_proof {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsSBCNoNewVarProof Γ pf) : sizeSBCNoNew Γ ≤ (pf.length : ℕ∞) :=
  sInf_le ⟨pf, h, rfl⟩

end ProofSystems

/-! ### Clause-level derivations and cumulative traces -/

section ClauseTraces

variable {V : Type*} [DecidableEq V]

/-- Cumulative sequence of formulas `[Γ, insert c₁ Γ, ..., Γ ∪ cs.toFinset]`. -/
def traceOfClauses (Γ : ClauseSet V) : List (Finset (Literal V)) → List (ClauseSet V)
  | [] => [Γ]
  | c :: cs => Γ :: traceOfClauses (insert c Γ) cs

/-- A list of derived clauses `cs` is a valid `step`-derivation from `Γ`. -/
def IsClauseDerivation (step : ClauseSet V → Finset (Literal V) → Prop)
    (Γ : ClauseSet V) (cs : List (Finset (Literal V))) : Prop :=
  ∀ (i : ℕ) (hi : i < cs.length), step (Γ ∪ (cs.take i).toFinset) cs[i]

lemma isClauseDerivation_iff {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {cs : List (Finset (Literal V))} :
    IsClauseDerivation step Γ cs ↔
      ∀ (i : ℕ) (hi : i < cs.length), step (Γ ∪ (cs.take i).toFinset) cs[i] := Iff.rfl

@[simp] lemma traceOfClauses_length (Γ : ClauseSet V) (cs : List (Finset (Literal V))) :
    (traceOfClauses Γ cs).length = cs.length + 1 := by
  induction cs generalizing Γ with
  | nil => rfl
  | cons c cs ih => simp [traceOfClauses, ih]

private lemma traceOfClauses_ne_nil (Γ : ClauseSet V) (cs : List (Finset (Literal V))) :
    traceOfClauses Γ cs ≠ [] := by
  cases cs <;> simp [traceOfClauses]

private lemma traceOfClauses_head (Γ : ClauseSet V) (cs : List (Finset (Literal V))) :
    (traceOfClauses Γ cs).head (traceOfClauses_ne_nil Γ cs) = Γ := by
  cases cs <;> rfl

lemma traceOfClauses_getLast (Γ : ClauseSet V) (cs : List (Finset (Literal V)))
    {hne : traceOfClauses Γ cs ≠ []} :
    (traceOfClauses Γ cs).getLast hne = Γ ∪ cs.toFinset := by
  induction cs generalizing Γ with
  | nil => simp [traceOfClauses]
  | cons c cs ih =>
    simp [traceOfClauses, List.getLast_cons (traceOfClauses_ne_nil (insert c Γ) cs),
      ih (insert c Γ) (hne := traceOfClauses_ne_nil (insert c Γ) cs), insert_union, union_insert]

private lemma traceOfClauses_getElem (Γ : ClauseSet V) (cs : List (Finset (Literal V)))
    {i : ℕ} (hi : i < (traceOfClauses Γ cs).length) :
    (traceOfClauses Γ cs)[i] = Γ ∪ (cs.take i).toFinset := by
  induction cs generalizing Γ i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [traceOfClauses]
  | cons c cs ih =>
    cases i with
    | zero => simp [traceOfClauses]
    | succ j =>
      have hj : j < (traceOfClauses (insert c Γ) cs).length := by
        simpa [traceOfClauses] using hi
      simp [traceOfClauses, ih (insert c Γ) hj, List.take_succ_cons, insert_union, union_insert]

lemma union_toFinset_take_succ (Γ : ClauseSet V) (cs : List (Finset (Literal V)))
    {i : ℕ} (hi : i < cs.length) :
    Γ ∪ (cs.take (i + 1)).toFinset = insert cs[i] (Γ ∪ (cs.take i).toFinset) := by
  rw [List.take_succ_eq_append_getElem hi, List.toFinset_append, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.union_singleton, union_insert]

lemma mem_traceOfClauses_iff {Γ : ClauseSet V} {cs : List (Finset (Literal V))} {Φ : ClauseSet V} :
    Φ ∈ traceOfClauses Γ cs ↔ ∃ i ≤ cs.length, Φ = Γ ∪ (cs.take i).toFinset := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, ?_, traceOfClauses_getElem Γ cs hi⟩
    rw [traceOfClauses_length] at hi
    omega
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < (traceOfClauses Γ cs).length := by rw [traceOfClauses_length]; omega
    exact ⟨i, hi', traceOfClauses_getElem Γ cs hi'⟩

lemma isClauseProof_traceOfClauses {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {cs : List (Finset (Literal V))}
    (hderiv : IsClauseDerivation step Γ cs)
    (hbot : (∅ : Finset (Literal V)) ∈ Γ ∪ cs.toFinset) :
    IsClauseProof step Γ (traceOfClauses Γ cs) := by
  rw [isClauseProof_iff]
  refine ⟨traceOfClauses_ne_nil Γ cs, traceOfClauses_head Γ cs,
    by rw [traceOfClauses_getLast]; exact hbot, fun i hi => ?_⟩
  have hi' : i < cs.length := by rw [traceOfClauses_length] at hi; omega
  refine ⟨cs[i], ?_, ?_⟩
  · rw [traceOfClauses_getElem Γ cs hi,
      traceOfClauses_getElem Γ cs (Nat.lt_of_succ_lt hi),
      union_toFinset_take_succ Γ cs hi']
  · rw [traceOfClauses_getElem Γ cs (Nat.lt_of_succ_lt hi)]
    exact hderiv i hi'

lemma IsClauseProof.exists_trace {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {pf : List (ClauseSet V)} (h : IsClauseProof step Γ pf) :
    ∃ cs : List (Finset (Literal V)),
      pf = traceOfClauses Γ cs ∧
      cs.length + 1 = pf.length ∧
      IsClauseDerivation step Γ cs ∧
      (∅ : Finset (Literal V)) ∈ Γ ∪ cs.toFinset := by
  induction pf generalizing Γ with
  | nil => exact absurd rfl h.ne_nil
  | cons Φ rest ih =>
    obtain ⟨hne, hhead, hbot, hstep⟩ := isClauseProof_iff.mp h
    simp only [List.head_cons] at hhead
    subst hhead
    cases rest with
    | nil =>
      exact ⟨[], rfl, rfl, fun _ hi => by simp at hi, by simpa using hbot⟩
    | cons Ψ tail =>
      obtain ⟨C, hΨ, hCstep⟩ := hstep 0 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hΨ hCstep
      have htail : IsClauseProof step (insert C Φ) (Ψ :: tail) := by
        refine isClauseProof_iff.mpr ⟨List.cons_ne_nil _ _, by simpa using hΨ,
          by simpa [List.getLast_cons (List.cons_ne_nil Ψ tail)] using hbot, fun i hi => ?_⟩
        have hi' : i + 1 + 1 < (Φ :: Ψ :: tail).length := by simpa using hi
        simpa using hstep (i + 1) hi'
      obtain ⟨cs, htrace, hlen, hderiv, hbot'⟩ := ih htail
      refine ⟨C :: cs, by simp [traceOfClauses, htrace], by simp [hlen], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using hCstep
        | succ j =>
          have hj : j < cs.length := by simpa using hi
          simpa [List.take_succ_cons, List.toFinset_cons, union_insert, insert_union] using
            hderiv j hj
      · simpa [List.toFinset_cons, union_insert, insert_union] using hbot'

lemma IsClauseDerivation.nil (step : ClauseSet V → Finset (Literal V) → Prop) (Γ : ClauseSet V) :
    IsClauseDerivation step Γ [] :=
  fun _ hi => by simp at hi

lemma IsClauseDerivation.append {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {cs₁ cs₂ : List (Finset (Literal V))}
    (h₁ : IsClauseDerivation step Γ cs₁)
    (h₂ : IsClauseDerivation step (Γ ∪ cs₁.toFinset) cs₂) :
    IsClauseDerivation step Γ (cs₁ ++ cs₂) := by
  intro i hi
  by_cases hlt : i < cs₁.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.getElem_append_left hlt]
    exact h₁ i hlt
  · have hge : cs₁.length ≤ i := Nat.le_of_not_lt hlt
    have hi₂ : i - cs₁.length < cs₂.length := by simp at hi; omega
    rw [List.getElem_append_right hge, List.take_append,
      List.take_of_length_le hge, List.toFinset_append, ← union_assoc]
    exact h₂ (i - cs₁.length) hi₂

lemma IsClauseDerivation.mono_axioms {step : ClauseSet V → Finset (Literal V) → Prop}
    (hmono : ∀ {Φ Ψ C}, Φ ⊆ Ψ → step Φ C → step Ψ C)
    {Γ Δ : ClauseSet V} (hsub : Γ ⊆ Δ) {cs : List (Finset (Literal V))}
    (h : IsClauseDerivation step Γ cs) : IsClauseDerivation step Δ cs :=
  fun i hi => hmono (union_subset_union_left hsub) (h i hi)

lemma IsClauseDerivation.singleton {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {C : Finset (Literal V)} (h : step Γ C) :
    IsClauseDerivation step Γ [C] := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  simpa using h

end ClauseTraces

end Cslib.Logic.PL.Redundancy
