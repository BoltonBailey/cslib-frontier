/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PSPACE.FirstOrder
public import CslibFrontier.Logics.FirstOrder.Ordered.TransitiveClosure
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure
import CslibFrontier.Computability.Complexity.ImmermanVardi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import CslibFrontier.Logics.FirstOrder.Encoding.LogSpace
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Logics.FirstOrder.Encoding.PowerBound
public import CslibFrontier.Logics.FirstOrder.Operator.Relabel
import CslibFrontier.Tactic.PolyTime

/-!
# Ordered `FO(PFP) = PSPACE` and the Ordered `FO(LFP) = FO(PFP) ↔ P = PSPACE` Equivalence

On canonically ordered finite structures, a query is definable by one FO(PFP) sentence if and only
if its source-only encoded language lies in native `PSPACE` [Vardi1982],
[Immerman1999, Chapter 10, Section 10.2].

The forward direction (`FO(PFP) ⊆ PSPACE`) is proved in
`CslibFrontier.Computability.Complexity.Classes.PSPACE.FirstOrder`. Here we prove the converse
(`PSPACE ⊆ FO(PFP)`) by encoding a single machine configuration in a binary relation over the
canonical power universe `Fin (n ^ k)` and iterating a non-monotone first-order update:
* from `∅`, emit the initial configuration (`ImmermanVardi.Tableau.initial`);
* while active, apply one native deterministic step (`ImmermanVardi.Tableau.rowStep`);
* upon halting with output `[true]`, freeze the relation so `PFP` stabilizes at the accepting
  configuration;
* upon halting with any other output, toggle an auxiliary sentinel bit so `PFP` oscillates forever
  and evaluates to `∅`.

Combining ordered `FO(PFP) = PSPACE` with the Immerman–Vardi theorem (`FO(LFP) = P` on canonically
ordered structures), we deduce the ordered collapse equivalence: `FO(LFP) = FO(PFP)` on all
canonically ordered relational structures if and only if `P = PSPACE`. This is the ordered
prerequisite step toward the unordered Abiteboul–Vianu (1995) theorem [AbiteboulVianu1995] (which
removes the built-in linear order via canonical `k`-pebble quotienting).

## Main results

* `Cslib.Logic.FO.PFP.exists_finite_sublanguage`: every `FO(PFP)` sentence over a relational
  language factors through a finite relational sublanguage with an explicit vocabulary.
* `Cslib.Logic.FO.Ordered.PFPDefinable.of_encodedLanguage_mem_PSPACE`: every native
  polynomial-space ordered query is definable by one FO(PFP) sentence.
* `Cslib.Logic.FO.Ordered.pfpDefinable_iff_encodedLanguage_mem_PSPACE`: **`FO(PFP) = PSPACE`**
  on canonically ordered finite structures [Vardi1982], [Immerman1999, Chapter 10, Section 10.2].
* `Cslib.Logic.FO.Ordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE`: ordered collapse
  equivalence **`FO(LFP) = FO(PFP) ↔ P = PSPACE`** on canonically ordered relational structures
  (corollary of Immerman–Vardi and ordered `FO(PFP) = PSPACE`, prerequisite to the unordered
  Abiteboul–Vianu theorem [AbiteboulVianu1995]).
* `Cslib.Logic.FO.Ordered.exists_pfpDefinable_not_tcDefinable`: unconditional separation
  **`FO(PFP) ⊄ FO(TC)`** on canonically ordered finite structures over a finite relational
  vocabulary, transferring `NL ⊂ PSPACE` (`Cslib.Complexity.NL_ssubset_PSPACE`).

## References

* [M. Y. Vardi, *The Complexity of Relational Query Languages*][Vardi1982].
* [S. Abiteboul and V. Vianu, *Computing with First-Order Logic*][AbiteboulVianu1995].
* [N. Immerman, *Descriptive Complexity*, Chapter 10, Section 10.2][Immerman1999].
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃ w z t

open FirstOrder Language Turing Turing.MultiTapeTM

namespace Cslib.Logic.FO.PFP

/-- A body definability certificate synthesizes a PFP formula defining the partial fixed point of
an arbitrary (possibly non-monotone) family of relation transformers. -/
private theorem definable_pfp {L : Language.{u₁, v₁}} {ι : Type t} {N : ι → Type z}
    [∀ i, L.Structure (N i)] {Γ : List ℕ} {ρ : ∀ i, Operator.RelEnv Γ (N i)} {α : Type w} {k : ℕ}
    (F : ∀ i, (α → N i) → Set (Fin k → N i) → Set (Fin k → N i))
    (args : Fin k → L.Term α)
    (hF : Operator.Definable (L := L) policy
      (fun j : (i : ι) × Set (Fin k → N i) => N j.1)
      (fun _ => interpretation) (fun j => ScopedEnv.cons j.2 (ρ j.1))
      (fun j v => (v ∘ Sum.inr) ∈ F j.1 (v ∘ Sum.inl) j.2)) :
    Operator.Definable (L := L) policy N (fun _ => interpretation) ρ
      (fun i v => (fun j => (args j).realize v) ∈ pfpVal (F i v)) := by
  obtain ⟨body, -, hbody⟩ := hF
  refine ⟨pfp body args, wellFormed_eq_true _, fun i v => ?_⟩
  have hstep : step body (ρ i) v = F i v :=
    funext fun R => Set.ext fun xs => hbody ⟨i, R⟩ (Sum.elim v xs)
  rw [realize_pfp body args (ρ i) v, hstep]

end Cslib.Logic.FO.PFP

namespace Cslib.Logic.FO

/-! ### Shared finite relational sublanguage lifting -/

/-- Finite relational language indexed by a list of `(arity, relation)` symbols from `L`. -/
private def SubLang {L : Language.{u₁, v₁}} (syms : List (Σ n, L.Relations n)) :
    Language.{0, 0} where
  Functions _ := PEmpty
  Relations r := {i : Fin syms.length // syms[i].1 = r}

/-- `SubLang syms` has no function symbols. -/
private instance {L : Language.{u₁, v₁}} (syms : List (Σ n, L.Relations n)) :
    (SubLang syms).IsRelational := fun _ => ⟨PEmpty.elim⟩

/-- Canonical language homomorphism injecting `SubLang syms` back into `L`. -/
private def subLangHom {L : Language.{u₁, v₁}} (syms : List (Σ n, L.Relations n)) :
    SubLang syms →ᴸ L where
  onFunction {_} f := PEmpty.elim f
  onRelation {_} i := i.property ▸ syms[i.val].2

/-- Finite enumeration of the relation symbols of `SubLang syms`. -/
private def subLangVocab {L : Language.{u₁, v₁}} (syms : List (Σ n, L.Relations n)) :
    Vocabulary (SubLang syms) where
  count := syms.length
  symbol :=
    { toFun := fun i => ⟨syms[i].1, ⟨i, rfl⟩⟩
      invFun := fun s => s.2.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, hi⟩⟩ => by subst hi; rfl }

private theorem exists_fin_getElem {α : Type*} {l : List α} {x : α} (h : x ∈ l) :
    ∃ i : Fin l.length, l[i] = x := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i, hi⟩, hget⟩

private noncomputable def subLangLookup {L : Language.{u₁, v₁}}
    {syms : List (Σ n, L.Relations n)} {r : ℕ} (R : L.Relations r)
    (h : (⟨r, R⟩ : Σ k, L.Relations k) ∈ syms) : (SubLang syms).Relations r :=
  ⟨Classical.choose (exists_fin_getElem h),
   congrArg Sigma.fst (Classical.choose_spec (exists_fin_getElem h))⟩

private theorem onRelation_subLangLookup {L : Language.{u₁, v₁}}
    {syms : List (Σ n, L.Relations n)} {r : ℕ} (R : L.Relations r)
    (h : (⟨r, R⟩ : Σ k, L.Relations k) ∈ syms) :
    (subLangHom syms).onRelation (subLangLookup R h) = R := by
  simp only [subLangHom, subLangLookup]
  have hget : syms[Classical.choose (exists_fin_getElem h)] = ⟨r, R⟩ :=
    Classical.choose_spec (exists_fin_getElem h)
  exact eq_of_heq ((eqRec_heq _ _).trans (by rw [hget]))

/-- Collect `(arity, relation)` symbols of `L` occurring in a `BoundedFormula` over `L₂`. -/
private def bFormRels {L : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (relOf : ∀ {r}, L₂.Relations r → Option (L.Relations r)) {α : Type} :
    {n : ℕ} → L₂.BoundedFormula α n → List (Σ r, L.Relations r)
  | _, .falsum => []
  | _, .equal _ _ => []
  | _, .rel R _ => match relOf R with | some r => [⟨_, r⟩] | none => []
  | _, .imp φ ψ => bFormRels relOf φ ++ bFormRels relOf ψ
  | _, .all φ => bFormRels relOf φ

/-- Collect `(arity, relation)` symbols of `L` occurring in a `PFP.Formula` over `L₂`. -/
private def pfpFormRels {L : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (relOf : ∀ {r}, L₂.Relations r → Option (L.Relations r)) :
    {Γ : List ℕ} → {α : Type} → PFP.Formula L₂ Γ α → List (Σ r, L.Relations r)
  | _, _, .ofFO φ => bFormRels relOf φ
  | _, _, .rel _ _ => []
  | _, _, .neg φ => pfpFormRels relOf φ
  | _, _, .conj φ ψ => pfpFormRels relOf φ ++ pfpFormRels relOf ψ
  | _, _, .ex φ => pfpFormRels relOf φ
  | _, _, .op _ body _ => pfpFormRels relOf (body 0)

private def liftTerm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (invF : ∀ {n}, L₂.Functions n → L₁.Functions n) {α : Type} : L₂.Term α → L₁.Term α
  | .var x => .var x
  | .func f ts => .func (invF f) fun i => liftTerm invF (ts i)

private theorem onTerm_liftTerm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} (g : L₁ →ᴸ L₂)
    (invF : ∀ {n}, L₂.Functions n → L₁.Functions n)
    (hF : ∀ {n} (f : L₂.Functions n), g.onFunction (invF f) = f) {α : Type} (t : L₂.Term α) :
    g.onTerm (liftTerm invF t) = t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [liftTerm, LHom.onTerm, hF]
    congr 1; funext i; exact ih i

private noncomputable def liftBForm {L : Language.{u₁, v₁}} {L₁ : Language.{u₂, v₂}}
    {L₂ : Language.{u₃, v₃}} {syms : List (Σ r, L.Relations r)}
    (invF : ∀ {n}, L₂.Functions n → L₁.Functions n)
    (relOf : ∀ {r}, L₂.Relations r → Option (L.Relations r))
    (relSplit : ∀ {r}, L₂.Relations r → L.Relations r ⊕ L₁.Relations r)
    (hSplit : ∀ {r} (R : L₂.Relations r) (r₀ : L.Relations r),
      relSplit R = .inl r₀ → relOf R = some r₀)
    (injR : ∀ {r}, (SubLang syms).Relations r → L₁.Relations r) {α : Type} :
    {n : ℕ} → (φ : L₂.BoundedFormula α n) →
      (∀ s ∈ bFormRels relOf φ, s ∈ syms) → L₁.BoundedFormula α n
  | _, .falsum, _ => .falsum
  | _, .equal s t, _ => .equal (liftTerm invF s) (liftTerm invF t)
  | _, .rel R ts, h =>
    let ts' := fun i => liftTerm invF (ts i)
    match hsp : relSplit R with
    | .inl r =>
      have hmem : (⟨_, r⟩ : Σ k, L.Relations k) ∈ syms :=
        h _ (by simp only [bFormRels, hSplit R r hsp, List.mem_singleton])
      .rel (injR (subLangLookup r hmem)) ts'
    | .inr r₁ => .rel r₁ ts'
  | _, .imp φ ψ, h =>
    .imp (liftBForm invF relOf relSplit hSplit injR φ fun s hs => h s (List.mem_append_left _ hs))
         (liftBForm invF relOf relSplit hSplit injR ψ fun s hs => h s (List.mem_append_right _ hs))
  | _, .all φ, h => .all (liftBForm invF relOf relSplit hSplit injR φ h)

private theorem onBoundedFormula_liftBForm {L : Language.{u₁, v₁}} {L₁ : Language.{u₂, v₂}}
    {L₂ : Language.{u₃, v₃}} {syms : List (Σ r, L.Relations r)} (g : L₁ →ᴸ L₂)
    (invF : ∀ {n}, L₂.Functions n → L₁.Functions n)
    (relOf : ∀ {r}, L₂.Relations r → Option (L.Relations r))
    (relSplit : ∀ {r}, L₂.Relations r → L.Relations r ⊕ L₁.Relations r)
    (hSplit : ∀ {r} (R : L₂.Relations r) (r₀ : L.Relations r),
      relSplit R = .inl r₀ → relOf R = some r₀)
    (injR : ∀ {r}, (SubLang syms).Relations r → L₁.Relations r)
    (hF : ∀ {n} (f : L₂.Functions n), g.onFunction (invF f) = f)
    (hInl : ∀ {r} (R : L₂.Relations r) (r₀ : L.Relations r) (i : (SubLang syms).Relations r),
      relSplit R = .inl r₀ → (subLangHom syms).onRelation i = r₀ → g.onRelation (injR i) = R)
    (hInr : ∀ {r} (R : L₂.Relations r) (r₁ : L₁.Relations r),
      relSplit R = .inr r₁ → g.onRelation r₁ = R) {α : Type} :
    ∀ {n : ℕ} (φ : L₂.BoundedFormula α n) (h : ∀ s ∈ bFormRels relOf φ, s ∈ syms),
      g.onBoundedFormula (liftBForm invF relOf relSplit hSplit injR φ h) = φ
  | _, .falsum, _ => rfl
  | _, .equal _ _, _ => by
    simp only [liftBForm, LHom.onBoundedFormula, Term.bdEqual, onTerm_liftTerm g invF hF]
  | _, .rel R ts, _ => by
    dsimp only [liftBForm]
    split
    · next r hsp =>
      simp only [LHom.onBoundedFormula, Relations.boundedFormula]
      congr 1
      · exact hInl R r _ hsp (onRelation_subLangLookup r _)
      · funext i; exact onTerm_liftTerm g invF hF (ts i)
    · next r₁ hsp =>
      simp only [LHom.onBoundedFormula, Relations.boundedFormula, hInr R r₁ hsp]
      congr 1; funext i; exact onTerm_liftTerm g invF hF (ts i)
  | _, .imp _ _, _ => by
    simp only [liftBForm, LHom.onBoundedFormula,
      onBoundedFormula_liftBForm g invF relOf relSplit hSplit injR hF hInl hInr]
  | _, .all φ, h =>
    congrArg BoundedFormula.all
      (onBoundedFormula_liftBForm g invF relOf relSplit hSplit injR hF hInl hInr φ h)

/-- Lift a `PFP.Formula L₂ Γ α` into `L₁` when all `L`-relations extracted by `relOf` belong
to `syms`. -/
private noncomputable def liftPFP {L : Language.{u₁, v₁}} {L₁ : Language.{u₂, v₂}}
    {L₂ : Language.{u₃, v₃}} {syms : List (Σ r, L.Relations r)}
    (invF : ∀ {n}, L₂.Functions n → L₁.Functions n)
    (relOf : ∀ {r}, L₂.Relations r → Option (L.Relations r))
    (relSplit : ∀ {r}, L₂.Relations r → L.Relations r ⊕ L₁.Relations r)
    (hSplit : ∀ {r} (R : L₂.Relations r) (r₀ : L.Relations r),
      relSplit R = .inl r₀ → relOf R = some r₀)
    (injR : ∀ {r}, (SubLang syms).Relations r → L₁.Relations r) :
    {Γ : List ℕ} → {α : Type} → (φ : PFP.Formula L₂ Γ α) →
      (∀ s ∈ pfpFormRels relOf φ, s ∈ syms) → PFP.Formula L₁ Γ α
  | _, _, .ofFO φ, h => .ofFO (liftBForm invF relOf relSplit hSplit injR φ h)
  | _, _, .rel r ts, _ => .rel r fun i => liftTerm invF (ts i)
  | _, _, .neg φ, h => .neg (liftPFP invF relOf relSplit hSplit injR φ h)
  | _, _, .conj φ ψ, h =>
    .conj (liftPFP invF relOf relSplit hSplit injR φ fun s hs => h s (List.mem_append_left _ hs))
          (liftPFP invF relOf relSplit hSplit injR ψ fun s hs => h s (List.mem_append_right _ hs))
  | _, _, .ex φ, h => .ex (liftPFP invF relOf relSplit hSplit injR φ h)
  | _, _, .op k body ts, h =>
    .op k (fun i =>
      liftPFP invF relOf relSplit hSplit injR (body i) (by rw [Subsingleton.elim i 0]; exact h))
      fun i => liftTerm invF (ts i)

/-- `Operator.Formula.mapLHom g` inverts `liftPFP` whenever `g` inverts `invF`, extends
`subLangHom syms` along `injR`, and fixes the right branch of `relSplit`. -/
private theorem mapLHom_liftPFP {L : Language.{u₁, v₁}} {L₁ : Language.{u₂, v₂}}
    {L₂ : Language.{u₃, v₃}} {syms : List (Σ r, L.Relations r)}
    (g : L₁ →ᴸ L₂)
    (invF : ∀ {n}, L₂.Functions n → L₁.Functions n)
    (relOf : ∀ {r}, L₂.Relations r → Option (L.Relations r))
    (relSplit : ∀ {r}, L₂.Relations r → L.Relations r ⊕ L₁.Relations r)
    (hSplit : ∀ {r} (R : L₂.Relations r) (r₀ : L.Relations r),
      relSplit R = .inl r₀ → relOf R = some r₀)
    (injR : ∀ {r}, (SubLang syms).Relations r → L₁.Relations r)
    (hF : ∀ {n} (f : L₂.Functions n), g.onFunction (invF f) = f)
    (hInl : ∀ {r} (R : L₂.Relations r) (r₀ : L.Relations r) (i : (SubLang syms).Relations r),
      relSplit R = .inl r₀ → (subLangHom syms).onRelation i = r₀ → g.onRelation (injR i) = R)
    (hInr : ∀ {r} (R : L₂.Relations r) (r₁ : L₁.Relations r),
      relSplit R = .inr r₁ → g.onRelation r₁ = R) :
    ∀ {Γ : List ℕ} {α : Type} (φ : PFP.Formula L₂ Γ α)
      (h : ∀ s ∈ pfpFormRels relOf φ, s ∈ syms),
      (liftPFP invF relOf relSplit hSplit injR φ h).mapLHom g = φ
  | _, _, .ofFO φ, h =>
    congrArg Operator.Formula.ofFO
      (onBoundedFormula_liftBForm g invF relOf relSplit hSplit injR hF hInl hInr φ h)
  | _, _, .rel _ ts, _ => by
    simp only [liftPFP, Operator.Formula.mapLHom]
    congr 1; funext i; exact onTerm_liftTerm g invF hF (ts i)
  | _, _, .neg φ, h =>
    congrArg Operator.Formula.neg
      (mapLHom_liftPFP g invF relOf relSplit hSplit injR hF hInl hInr φ h)
  | _, _, .conj _ _, _ => by
    simp only [liftPFP, Operator.Formula.mapLHom,
      mapLHom_liftPFP g invF relOf relSplit hSplit injR hF hInl hInr]
  | _, _, .ex φ, h =>
    congrArg Operator.Formula.ex
      (mapLHom_liftPFP g invF relOf relSplit hSplit injR hF hInl hInr φ h)
  | _, _, .op _ body ts, _ => by
    simp only [liftPFP, Operator.Formula.mapLHom]
    congr 1
    · funext i; exact mapLHom_liftPFP g invF relOf relSplit hSplit injR hF hInl hInr (body i) _
    · funext i; exact onTerm_liftTerm g invF hF (ts i)

/-- Every `FO(PFP)` sentence over a relational language `L` factors through a finite relational
sublanguage `L₀ : Language.{0, 0}` equipped with an explicit vocabulary `v : Vocabulary L₀` and a
language homomorphism `g : L₀ →ᴸ L`. -/
theorem PFP.exists_finite_sublanguage {L : Language.{u₁, v₁}} [L.IsRelational]
    (φ : PFP.Formula L [] Empty) :
    ∃ (L₀ : Language.{0, 0}) (_ : L₀.IsRelational) (_ : Vocabulary L₀)
      (g : L₀ →ᴸ L) (φ₀ : PFP.Formula L₀ [] Empty),
      φ₀.mapLHom g = φ := by
  let syms := pfpFormRels (fun {_} R => some R) φ
  let φ₀ : PFP.Formula (SubLang syms) [] Empty :=
    liftPFP (fun {_} f => isEmptyElim f) (fun {_} R => some R) (fun {_} R => .inl R)
      (fun _ _ h => by cases h; rfl) (fun {_} R => R) φ fun _ hs => hs
  refine ⟨SubLang syms, inferInstance, subLangVocab syms, subLangHom syms, φ₀, ?_⟩
  exact mapLHom_liftPFP (subLangHom syms) (fun {_} f => isEmptyElim f)
    (fun {_} R => some R) (fun {_} R => .inl R) (fun _ _ h => by cases h; rfl) (fun {_} R => R)
    (fun {_} f => isEmptyElim f) (fun _ _ _ h1 h2 => by cases h1; exact h2)
    (fun _ _ h => by cases h) φ fun _ hs => hs

end Cslib.Logic.FO

namespace Cslib.Logic.FO.Ordered

open Cslib.Complexity Cslib.Complexity.ImmermanVardi.Tableau Cslib.Logic.FO.Operator

/-! ### Part 1: Extracting a space-bounded machine on a power universe `Fin (n ^ k)` -/

private theorem abs_workTapePos_lt_of_runsInSpace {m : ℕ} {State : Type}
    (tm : MultiTapeTM m Bool State) {w : List Bool} {s : ℕ}
    (hs : tm.RunsInSpace w s) (j : ℕ) (i : Fin m) :
    |(tm.runFrom (tm.initCfg w) j).workTapePos i| < s := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm w j
  have hsp : p.space ≤ s := hs p
  have hle : MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i ≤ s :=
    (Finset.single_le_sum (f := fun i' => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsp
  have hhead : p.toRunPath.head = tm.initCfg w := rfl
  have hlast : p.toRunPath.last = tm.runFrom (tm.initCfg w) j := rfl
  have hnat := (MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p.toRunPath i
    (fun z => by rw [hhead]; rfl) (by rw [hhead]; rfl)).1
  rw [hlast] at hnat
  have hlt : ((tm.runFrom (tm.initCfg w) j).workTapePos i).natAbs < s := hnat.trans_le hle
  rw [← Int.natCast_natAbs]
  exact_mod_cast hlt

private structure SpaceBoundedRun {m : ℕ} {State : Type} (tm : MultiTapeTM m Bool State)
    (w : List Bool) (B tags : ℕ) : Prop where
  len_lt : w.length + 1 < B
  tags_le : tags ≤ B
  pos_lt : ∀ j (i : Fin m), |(tm.runFrom (tm.initCfg w) j).workTapePos i| + 1 < (B : ℕ)
  halts : ∃ T : ℕ, (tm.runFrom (tm.initCfg w) T).Halted

private theorem exists_tm_of_encodedLanguage_mem_PSPACE {L : Language} [L.IsRelational]
    (v : Vocabulary L) {K : Query L} (hK : K.encodedLanguage v ∈ PSPACE encStructure) :
    ∃ (m : ℕ) (State : Type) (_ : Fintype State) (tm : MultiTapeTM m Bool State),
      ∀ tags : ℕ, ∃ k : ℕ, 1 ≤ k ∧ (∀ i : Fin v.count, v.arity i ≤ k) ∧
        (∀ a : EncodedStructure, v.WellFormed a → 2 ≤ a.card →
          SpaceBoundedRun tm (encStructure a) (a.card ^ k) tags) ∧
        ∀ M : Structure L, ∀ T : ℕ,
          (tm.runFrom (tm.initCfg (encStructure (encode v M))) T).Halted →
          (M ∈ K ↔ (tm.runFrom (tm.initCfg (encStructure (encode v M))) T).output = [true]) := by
  obtain ⟨f, ⟨_, s, _, ⟨m, State, _, tm, htm⟩, -⟩, hdec⟩ := hK
  refine ⟨m, State, Fintype.ofFinite State, tm, fun tags => ?_⟩
  obtain ⟨k, hk, har, hpow⟩ := v.exists_pow_bound (fun n => n + 1 + s n + tags + 2) (by fun_prop)
  refine ⟨k, hk, har, fun a ha h2 => ?_, fun M T hT => ?_⟩
  · let w := encStructure a
    have hb : w.length + 1 + s w.length + tags + 2 < a.card ^ k := hpow a ha h2
    obtain ⟨⟨u, hu, -⟩, -, hsp⟩ := htm a
    refine ⟨by dsimp only [w] at hb; omega, by omega, fun j i => ?_, ⟨u, hu⟩⟩
    have hpos : |(tm.runFrom (tm.initCfg w) j).workTapePos i| < (s w.length : ℤ) :=
      abs_workTapePos_lt_of_runsInSpace tm hsp j i
    change |(tm.runFrom (tm.initCfg w) j).workTapePos i| + 1 < (a.card ^ k : ℕ)
    omega
  · let a := encode v M
    obtain ⟨⟨u, hu, hout⟩, -⟩ := htm a
    have hEq : tm.runFrom (tm.initCfg (encStructure a)) T =
        tm.runFrom (tm.initCfg (encStructure a)) u := by
      rcases le_total T u with hle | hle
      · exact (tm.runFrom_eq_of_halt _ hle hT).symm
      · exact tm.runFrom_eq_of_halt _ hle hu
    rw [hEq, ← mem_encodedLanguage_encode v K M, hdec a, hout, encBool_apply, List.singleton_inj]

/-! ### Part 2: Non-monotone single-configuration PFP simulation of `MultiTapeTM` -/

section SingleConfigPFP

variable {m B : ℕ} {State : Type} [Fintype State]

/-- Auxiliary sentinel tag index strictly above all `Tag m State` indices (`toggleIdx < B`). -/
private def toggleIdx (m : ℕ) (State : Type) [Fintype State] : ℕ :=
  Fintype.card (Tag m State)

/-- Project a binary relation `R : Set (Fin 2 → Fin B)` to a `Row m State B`. -/
private def cfgRow (R : Set (Fin 2 → Fin B)) : Row m State B :=
  fun q a => ∃ z : Fin B, z.val = tagIndex q ∧ ![z, a] ∈ R

private def isEmptyRel (R : Set (Fin 2 → Fin B)) : Prop :=
  ¬ ∃ x y : Fin B, ![x, y] ∈ R

private def hasToggle (R : Set (Fin 2 → Fin B)) : Prop :=
  ∃ z a : Fin B, z.val = toggleIdx m State ∧ a.val = 0 ∧ ![z, a] ∈ R

private def isHaltedRel (R : Set (Fin 2 → Fin B)) : Prop :=
  ∃ a : Fin B, a.val = 0 ∧ cfgRow (m := m) (State := State) R (.state none) a

private def isAcceptingRel (R : Set (Fin 2 → Fin B)) : Prop :=
  ∃ a : Fin B, a.val = 0 ∧ cfgRow (m := m) (State := State) R (.out (.one true)) a

/-- Non-monotone single-configuration update operator:
1. From `∅`, emit the initial configuration `initial tm`.
2. While running (`¬ isHaltedRel R`), compute the next row via `rowStep`.
3. Once halted accepting, freeze `R` unchanged (fixed point).
4. Once halted rejecting, toggle `(toggleIdx, 0)` forever (no fixed point, so `pfpVal = ∅`). -/
private noncomputable def pfpCfgStep (tm : MultiTapeTM m Bool State) (input : List Bool)
    (R : Set (Fin 2 → Fin B)) : Set (Fin 2 → Fin B) :=
  {x |
    (isEmptyRel R ∧ ∃ q : Tag m State, (x 0).val = tagIndex q ∧ initial tm q (x 1)) ∨
    (¬ isEmptyRel R ∧ isHaltedRel (m := m) (State := State) R ∧
      isAcceptingRel (m := m) (State := State) R ∧ x ∈ R) ∨
    (¬ isEmptyRel R ∧ isHaltedRel (m := m) (State := State) R ∧
      ¬ isAcceptingRel (m := m) (State := State) R ∧
      ((∃ q : Tag m State, (x 0).val = tagIndex q ∧ x ∈ R) ∨
       ((x 0).val = toggleIdx m State ∧ (x 1).val = 0 ∧ ¬ hasToggle (m := m) (State := State) R))) ∨
    (¬ isEmptyRel R ∧ ¬ isHaltedRel (m := m) (State := State) R ∧
      ∃ q : Tag m State, (x 0).val = tagIndex q ∧ rowStep tm input (cfgRow R) q (x 1))}

private def cfgRel {input : List Bool} (tog : Bool) (cfg : Cfg m Bool State input) :
    Set (Fin 2 → Fin B) :=
  {x | (∃ q : Tag m State, (x 0).val = tagIndex q ∧ row cfg q (x 1)) ∨
       (tog = true ∧ (x 0).val = toggleIdx m State ∧ (x 1).val = 0)}

private theorem tagIndex_lt_toggleIdx (q : Tag m State) :
    tagIndex q < toggleIdx m State :=
  (Fintype.equivFin (Tag m State) q).isLt

private theorem cfgRow_cfgRel {input : List Bool} (tog : Bool) (cfg : Cfg m Bool State input)
    (hB : Fintype.card (Tag m State) + 1 ≤ B) :
    cfgRow (B := B) (cfgRel tog cfg) = row cfg := by
  funext q a; apply propext
  constructor
  · rintro ⟨z, hz, ⟨q', hq', hr⟩ | ⟨-, htog, -⟩⟩
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero,
        tagIndex_injective (hq'.symm.trans hz)] using hr
    · have := tagIndex_lt_toggleIdx q
      simp only [Matrix.cons_val_zero] at htog
      omega
  · intro hr
    exact ⟨⟨tagIndex q, tagIndex_lt (by omega) q⟩, rfl, Or.inl ⟨q, rfl, hr⟩⟩

private theorem not_isEmptyRel_cfgRel {input : List Bool} (tog : Bool)
    (cfg : Cfg m Bool State input) (hB : Fintype.card (Tag m State) + 1 ≤ B) :
    ¬ isEmptyRel (cfgRel (B := B) tog cfg) := fun he =>
  he ⟨⟨tagIndex (.state cfg.state), tagIndex_lt (by omega) _⟩, ⟨0, by omega⟩,
    Or.inl ⟨.state cfg.state, rfl, by simp only [row, Tag.feature, Feature.Holds]⟩⟩

private theorem hasToggle_cfgRel_iff {input : List Bool} (tog : Bool)
    (cfg : Cfg m Bool State input) (hB : Fintype.card (Tag m State) + 1 ≤ B) :
    hasToggle (m := m) (State := State) (cfgRel (B := B) tog cfg) ↔ tog = true := by
  constructor
  · rintro ⟨z, _, hz, -, ⟨q, hq, -⟩ | ⟨ht, -⟩⟩
    · have := tagIndex_lt_toggleIdx q
      simp only [Matrix.cons_val_zero] at hq
      omega
    · exact ht
  · intro ht
    exact ⟨⟨toggleIdx m State, by dsimp only [toggleIdx]; omega⟩, ⟨0, by omega⟩,
      rfl, rfl, Or.inr ⟨ht, rfl, rfl⟩⟩

private theorem isHaltedRel_cfgRel_iff {input : List Bool} (tog : Bool)
    (cfg : Cfg m Bool State input) (hB : Fintype.card (Tag m State) + 1 ≤ B) :
    isHaltedRel (m := m) (State := State) (cfgRel (B := B) tog cfg) ↔ cfg.Halted := by
  simp only [isHaltedRel, cfgRow_cfgRel tog cfg hB, row, Tag.feature, Feature.Holds, Cfg.Halted]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨⟨0, by omega⟩, rfl, h⟩⟩

private theorem isAcceptingRel_cfgRel_iff {input : List Bool} (tog : Bool)
    (cfg : Cfg m Bool State input) (hB : Fintype.card (Tag m State) + 1 ≤ B) :
    isAcceptingRel (m := m) (State := State) (cfgRel (B := B) tog cfg) ↔ cfg.output = [true] := by
  simp only [isAcceptingRel, cfgRow_cfgRel tog cfg hB, row, Tag.feature, Feature.Holds,
    OutView.ofList_eq_one_iff]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨⟨0, by omega⟩, rfl, h⟩⟩

private theorem pfpCfgStep_empty (tm : MultiTapeTM m Bool State) (input : List Bool) :
    pfpCfgStep (B := B) tm input ∅ = cfgRel false (tm.initCfg input) := by
  have hempty : isEmptyRel (∅ : Set (Fin 2 → Fin B)) := fun ⟨_, _, h⟩ => h
  ext x
  simp only [pfpCfgStep, cfgRel, Set.mem_ofPred_eq, hempty, Bool.false_eq_true, not_true_eq_false,
    false_and, or_false, true_and]
  exact exists_congr fun q => and_congr_right fun _ => initial_iff tm input q (x 1)

private theorem pfpCfgStep_running (tm : MultiTapeTM m Bool State) {input : List Bool}
    {cfg : Cfg m Bool State input} (hn : input.length + 1 < B)
    (hB : Fintype.card (Tag m State) + 1 ≤ B)
    (hb : ∀ i, |cfg.workTapePos i| + 1 < B) (hnotH : ¬ cfg.Halted) :
    pfpCfgStep (B := B) tm input (cfgRel false cfg) = cfgRel false (tm.step cfg) := by
  have hne := not_isEmptyRel_cfgRel (B := B) false cfg hB
  have hnh : ¬ isHaltedRel (m := m) (State := State) (cfgRel (B := B) false cfg) :=
    fun h => hnotH ((isHaltedRel_cfgRel_iff false cfg hB).mp h)
  ext x
  simp only [pfpCfgStep, Set.mem_ofPred_eq, hne, hnh, false_and, true_and, false_or,
    not_false_eq_true, cfgRow_cfgRel false cfg hB]
  simp only [cfgRel, Set.mem_ofPred_eq, Bool.false_eq_true, false_and, or_false]
  exact exists_congr fun q => and_congr_right fun _ => rowStep_row tm hn hb q (x 1)

private theorem pfpCfgStep_halted_accept (tm : MultiTapeTM m Bool State) {input : List Bool}
    {cfg : Cfg m Bool State input} (hB : Fintype.card (Tag m State) + 1 ≤ B)
    (hhalt : cfg.Halted) (hacc : cfg.output = [true]) :
    pfpCfgStep (B := B) tm input (cfgRel false cfg) = cfgRel false cfg := by
  have hne := not_isEmptyRel_cfgRel (B := B) false cfg hB
  have hh := (isHaltedRel_cfgRel_iff (B := B) false cfg hB).mpr hhalt
  have ha := (isAcceptingRel_cfgRel_iff (B := B) false cfg hB).mpr hacc
  ext x
  simp only [pfpCfgStep, Set.mem_ofPred_eq, hne, hh, ha, not_true_eq_false, false_and, true_and,
    or_false, false_or, not_false_eq_true]

private theorem pfpCfgStep_halted_reject (tm : MultiTapeTM m Bool State) {input : List Bool}
    (tog : Bool) {cfg : Cfg m Bool State input} (hB : Fintype.card (Tag m State) + 1 ≤ B)
    (hhalt : cfg.Halted) (hrej : cfg.output ≠ [true]) :
    pfpCfgStep (B := B) tm input (cfgRel tog cfg) = cfgRel (!tog) cfg := by
  have hne := not_isEmptyRel_cfgRel (B := B) tog cfg hB
  have hh := (isHaltedRel_cfgRel_iff (B := B) tog cfg hB).mpr hhalt
  have hna : ¬ isAcceptingRel (m := m) (State := State) (cfgRel (B := B) tog cfg) :=
    fun h => hrej ((isAcceptingRel_cfgRel_iff tog cfg hB).mp h)
  ext x
  simp only [pfpCfgStep, Set.mem_ofPred_eq, hne, hh, hna, hasToggle_cfgRel_iff tog cfg hB,
    not_true_eq_false, false_and, true_and, or_false, false_or, not_false_eq_true]
  simp only [cfgRel, Set.mem_ofPred_eq, Bool.not_eq_true']
  refine or_congr (exists_congr fun q => ?_)
    ⟨fun ⟨h0, h1, ht⟩ => ⟨Bool.eq_false_iff.mpr ht, h0, h1⟩,
     fun ⟨ht, h0, h1⟩ => ⟨h0, h1, Bool.eq_false_iff.mp ht⟩⟩
  constructor
  · rintro ⟨hq, ⟨q', hq', hr⟩ | ⟨-, htog, -⟩⟩
    · exact ⟨hq, by simpa only [tagIndex_injective (hq'.symm.trans hq)] using hr⟩
    · have := tagIndex_lt_toggleIdx q; omega
  · rintro ⟨hq, hr⟩
    exact ⟨hq, Or.inl ⟨q, hq, hr⟩⟩

/-- **Exact acceptance equivalence for `pfpCfgStep`**: for any halting space-bounded native run,
`pfpVal (pfpCfgStep tm input)` contains `(tagIndex (.out (.one true)), 0)` if and only if the
machine halts with output `[true]`. -/
private theorem pfpVal_pfpCfgStep_accept_iff (tm : MultiTapeTM m Bool State) {input : List Bool}
    (hn : input.length + 1 < B) (hB : Fintype.card (Tag m State) + 1 ≤ B)
    (hb : ∀ j i, |(tm.runFrom (tm.initCfg input) j).workTapePos i| + 1 < B)
    {T : ℕ} (hT : (tm.runFrom (tm.initCfg input) T).Halted) :
    ![⟨tagIndex (m := m) (State := State) (.out (.one true)),
        tagIndex_lt (m := m) (State := State) (by omega) _⟩, ⟨0, by omega⟩] ∈
      PFP.pfpVal (pfpCfgStep (B := B) tm input) ↔
      (tm.runFrom (tm.initCfg input) T).output = [true] := by
  classical
  have hex : ∃ u, (tm.runFrom (tm.initCfg input) u).Halted := ⟨T, hT⟩
  let T₀ := Nat.find hex
  have hT₀ : (tm.runFrom (tm.initCfg input) T₀).Halted := Nat.find_spec hex
  rw [tm.runFrom_eq_of_halt (tm.initCfg input) (Nat.find_min' hex hT) hT₀]
  have hiter_pre : ∀ t ≤ T₀,
      (pfpCfgStep (B := B) tm input)^[t + 1] ∅ =
        cfgRel false (tm.runFrom (tm.initCfg input) t) := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_one, runFrom, Function.iterate_zero_apply]
      exact pfpCfgStep_empty tm input
    | succ t ih =>
      have hnotH : ¬ (tm.runFrom (tm.initCfg input) t).Halted :=
        Nat.find_min hex (by omega : t < T₀)
      rw [Function.iterate_succ_apply', ih (by omega),
        pfpCfgStep_running tm hn hB (hb t) hnotH, runFrom_succ]
  set cfgT := tm.runFrom (tm.initCfg input) T₀
  have hR_T : (pfpCfgStep (B := B) tm input)^[T₀ + 1] ∅ = cfgRel false cfgT := hiter_pre T₀ le_rfl
  by_cases hacc : cfgT.output = [true]
  · have hfix : (pfpCfgStep (B := B) tm input)^[T₀ + 1 + 1] ∅ =
        (pfpCfgStep (B := B) tm input)^[T₀ + 1] ∅ := by
      rw [Function.iterate_succ_apply', hR_T, pfpCfgStep_halted_accept tm hB hT₀ hacc]
    rw [PFP.pfpVal_eq_of_fix hfix, hR_T]
    simp only [hacc, iff_true, cfgRel, Bool.false_eq_true, false_and, or_false, Set.mem_ofPred_eq]
    exact ⟨.out (.one true), rfl,
      by simp only [row, Tag.feature, Feature.Holds, OutView.ofList_eq_one_iff, hacc]⟩
  · have hosc : ∀ d : ℕ, (pfpCfgStep (B := B) tm input)^[T₀ + 1 + d] ∅ =
        cfgRel (decide (d % 2 = 1)) cfgT := by
      intro d
      induction d with
      | zero => exact hR_T
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
          pfpCfgStep_halted_reject tm _ hB hT₀ hacc]
        exact congrArg (cfgRel · cfgT) (Bool.eq_iff_iff.mpr (by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega))
    have hne : ∀ u : ℕ, (pfpCfgStep (B := B) tm input)^[u + 1] ∅ ≠
        (pfpCfgStep (B := B) tm input)^[u] ∅ := by
      intro u hu
      set M := Max.max u (T₀ + 1)
      have h1 : ∀ k ≥ u, (pfpCfgStep (B := B) tm input)^[k] ∅ =
          (pfpCfgStep (B := B) tm input)^[u] ∅ := by
        intro k hk
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply', ihr (by omega),
            ← Function.iterate_succ_apply' (pfpCfgStep tm input), hu]
      have hfixM : (pfpCfgStep (B := B) tm input)^[M + 1] ∅ =
          (pfpCfgStep (B := B) tm input)^[M] ∅ := by
        rw [h1 (M + 1) (by omega), h1 M (le_max_left _ _)]
      set d := M - (T₀ + 1)
      have hM_eq : T₀ + 1 + d = M := by omega
      have hM1_eq : T₀ + 1 + (d + 1) = M + 1 := by omega
      rw [← hM1_eq, ← hM_eq, hosc (d + 1), hosc d] at hfixM
      have htog : decide ((d + 1) % 2 = 1) = true ↔ decide (d % 2 = 1) = true := by
        rw [← hasToggle_cfgRel_iff _ cfgT hB, ← hasToggle_cfgRel_iff _ cfgT hB, hfixM]
      simp only [decide_eq_true_eq] at htog
      omega
    rw [PFP.pfpVal_eq_empty_of_forall_ne hne]
    simp only [Set.mem_empty_iff_false, hacc]

/-! ### Uniform FO(PFP) definability of `pfpCfgStep` and machine acceptance -/

section PFPSynthesis

variable {L : Language} {ι : Type} (size : ι → ℕ)
  [∀ i, L.Structure (Fin (size i))] [∀ i, Fact (2 ≤ size i)]

private abbrev CfgCand := (i : ι) × Set (Fin 2 → Fin (size i))

private abbrev CfgPolDef {α : Type} (sign : Bool)
    (P : ∀ j : CfgCand size, (α → Fin (size j.1)) → Prop) : Prop :=
  PolarityDefinable (L := Ordered.language L) PFP.policy (fun _ => false) sign
    (fun j : CfgCand size => Fin (size j.1)) (fun _ => PFP.interpretation)
    (fun j => ScopedEnv.cons j.2 ScopedEnv.empty) P

variable {size}

private theorem pfp_atom_def {α : Type} (sign : Bool) (a b : α) :
    CfgPolDef (L := L) size sign (fun j v => ![v a, v b] ∈ j.2) :=
  (PolarityDefinable.rel_vars_unmarked (mark := fun _ => false) .here rfl ![a, b]).congr
    fun _ v => by
      rw [show v ∘ ![a, b] = ![v a, v b] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
      rfl

private theorem pfp_cfgRow_def {α : Type} (sign : Bool) (q : Tag m State) (a : α) :
    CfgPolDef (L := L) size sign (fun j v => cfgRow j.2 q (v a)) :=
  PolarityDefinable.ex <|
    (numeral_definable sign (tagIndex q) none).conj (pfp_atom_def sign none (some a))

private theorem pfpCfgStep_definable (tm : MultiTapeTM m Bool State) (input : ι → List Bool)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (hinput : ∀ i s (a : Fin (size i)),
      (inputFormula s).Realize ![a] ↔ inputAt (input i) a.val = s) :
    Operator.Definable (L := Ordered.language L) PFP.policy
      (fun j : CfgCand size => Fin (size j.1)) (fun _ => PFP.interpretation)
      (fun j => ScopedEnv.cons j.2 ScopedEnv.empty)
      (fun j (v : Empty ⊕ Fin 2 → Fin (size j.1)) =>
        (v ∘ Sum.inr) ∈ pfpCfgStep tm (input j.1) j.2) := by
  have hempty (s : Bool) : CfgPolDef (L := L) size s
      (fun j (_ : Empty ⊕ Fin 2 → Fin (size j.1)) => isEmptyRel j.2) :=
    (PolarityDefinable.ex <| PolarityDefinable.ex <| pfp_atom_def (!s) (some none) none).neg
  have hhalted (s : Bool) : CfgPolDef (L := L) size s
      (fun j (_ : Empty ⊕ Fin 2 → Fin (size j.1)) => isHaltedRel (m := m) (State := State) j.2) :=
    PolarityDefinable.ex <| (numeral_definable s 0 none).conj (pfp_cfgRow_def s (.state none) none)
  have hacc (s : Bool) : CfgPolDef (L := L) size s
      (fun j (_ : Empty ⊕ Fin 2 → Fin (size j.1)) =>
        isAcceptingRel (m := m) (State := State) j.2) :=
    PolarityDefinable.ex <|
      (numeral_definable s 0 none).conj (pfp_cfgRow_def s (.out (.one true)) none)
  have htog : CfgPolDef (L := L) size false
      (fun j (_ : Empty ⊕ Fin 2 → Fin (size j.1)) => hasToggle (m := m) (State := State) j.2) :=
    PolarityDefinable.ex <| PolarityDefinable.ex <|
      (numeral_definable false (toggleIdx m State) (some none)).conj <|
        (numeral_definable false 0 none).conj (pfp_atom_def false (some none) none)
  have hmem : CfgPolDef (L := L) size true
      (fun j (v : Empty ⊕ Fin 2 → Fin (size j.1)) => (v ∘ Sum.inr) ∈ j.2) :=
    PolarityDefinable.head_vars (fun _ => false) (fun j : CfgCand size => j.2) Sum.inr
  have hb1 := (hempty true).conj <| PolarityDefinable.iEx fun q : Tag m State =>
    (numeral_definable true (tagIndex q) (Sum.inr 0)).conj (initial_definable tm true q (Sum.inr 1))
  have hb2 := (hempty false).neg.conj ((hhalted true).conj ((hacc true).conj hmem))
  have hb3 := (hempty false).neg.conj ((hhalted true).conj ((hacc false).neg.conj
    ((PolarityDefinable.iEx fun q : Tag m State =>
        (numeral_definable true (tagIndex q) (Sum.inr 0)).conj hmem).disj
      ((numeral_definable true (toggleIdx m State) (Sum.inr 0)).conj
        ((numeral_definable true 0 (Sum.inr 1)).conj htog.neg)))))
  have hb4 := (hempty false).neg.conj ((hhalted false).neg.conj <|
    PolarityDefinable.iEx fun q : Tag m State =>
      (numeral_definable true (tagIndex q) (Sum.inr 0)).conj
        (rowStep_definable (size := fun j : CfgCand size => size j.1) tm (fun j => input j.1)
          inputFormula (fun j => hinput j.1) (fun j _ => cfgRow j.2)
          (fun _ q b => pfp_cfgRow_def true q b) q (Sum.inr 1)))
  exact (hb1.disj (hb2.disj (hb3.disj hb4))).toDefinable.congr fun _ _ => Iff.rfl

/-- A single FO(PFP) sentence expresses acceptance of a space-bounded native deterministic machine
on `Fin (size i)` whenever the input tape is FO-interpreted and `size i` bounds both the input and
all visited work-tape positions. -/
private theorem exists_pfp_acceptance_sentence (tm : MultiTapeTM m Bool State)
    (input : ι → List Bool)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (hinput : ∀ i s (a : Fin (size i)),
      (inputFormula s).Realize ![a] ↔ inputAt (input i) a.val = s)
    (hn : ∀ i, (input i).length + 1 < size i)
    (hB : ∀ i, Fintype.card (Tag m State) + 1 ≤ size i)
    (hb : ∀ i j (w : Fin m), |(tm.runFrom (tm.initCfg (input i)) j).workTapePos w| + 1 < size i)
    (hT : ∀ i, ∃ T, (tm.runFrom (tm.initCfg (input i)) T).Halted) :
    ∃ φ : PFP.Formula (Ordered.language L) [] Empty, ∀ i,
      φ.Realize (M := Fin (size i)) PFP.interpretation ScopedEnv.empty Empty.elim ↔
        (tm.runFrom (tm.initCfg (input i)) (Classical.choose (hT i))).output = [true] := by
  let zeroFin (i : ι) : Fin (size i) := ⟨0, lt_of_lt_of_le Nat.zero_lt_two (Fact.out : 2 ≤ size i)⟩
  let accTag (i : ι) : Fin (size i) :=
    ⟨tagIndex (m := m) (State := State) (.out (.one true)),
      tagIndex_lt (m := m) (State := State) (Nat.le_of_succ_le (hB i)) _⟩
  have hdef : Operator.Definable (L := Ordered.language L) PFP.policy
      (fun i => Fin (size i)) (fun _ => PFP.interpretation) (fun _ => ScopedEnv.empty)
      (fun i (_ : Empty → Fin (size i)) =>
        ∃ z : Fin (size i), z.val = tagIndex (.out (.one true) : Tag m State) ∧
          ![z, zeroFin i] ∈ PFP.pfpVal (pfpCfgStep (B := size i) tm (input i))) := by
    apply Operator.Definable.ex
    refine (numeral_definable (policy := PFP.policy) (mark := fun _ => false)
      true _ none).toDefinable.conj ?_
    refine (PFP.definable_pfp (L := Ordered.language L) (N := fun i => Fin (size i))
      (ρ := fun _ => ScopedEnv.empty) (α := Option Empty)
      (fun i _ => pfpCfgStep (B := size i) tm (input i))
      ![.var none, Ordered.zero L]
      ((pfpCfgStep_definable (size := size) tm input inputFormula hinput).relabel
        (Sum.map (fun x => x.elim) id))).congr fun i v => ?_
    have hargs : (fun j : Fin 2 =>
        ((![Term.var none, Ordered.zero L] : Fin 2 → (Ordered.language L).Term (Option Empty))
          j).realize v) = ![v none, zeroFin i] :=
      funext (Fin.forall_fin_two.2 ⟨rfl, Fin.ext (Ordered.realize_zero_val (L := L) v)⟩)
    rw [hargs]
  obtain ⟨φ, -, hφ⟩ := hdef
  refine ⟨φ, fun i => (hφ i Empty.elim).trans ?_⟩
  have huniq : (∃ z : Fin (size i), z.val = tagIndex (.out (.one true) : Tag m State) ∧
      ![z, zeroFin i] ∈ PFP.pfpVal (pfpCfgStep (B := size i) tm (input i))) ↔
      ![accTag i, zeroFin i] ∈ PFP.pfpVal (pfpCfgStep (B := size i) tm (input i)) := by
    constructor
    · rintro ⟨z, hz, hm⟩
      have hzeq : z = accTag i := Fin.ext hz
      rwa [← hzeq]
    · intro hm
      exact ⟨accTag i, rfl, hm⟩
  dsimp only
  rw [huniq]
  exact pfpVal_pfpCfgStep_accept_iff tm (hn i) (hB i) (hb i) (Classical.choose_spec (hT i))

end PFPSynthesis

end SingleConfigPFP

/-- **Vardi–Abiteboul–Vianu (`PSPACE ⊆ FO(PFP)`)**: every ordered query whose source-only
encoded language lies in native `PSPACE` is definable by one FO(PFP) sentence. -/
theorem PFPDefinable.of_encodedLanguage_mem_PSPACE {L : Language} [L.IsRelational]
    (v : Vocabulary L) {K : Query L} (hK : K.encodedLanguage v ∈ PSPACE encStructure) :
    PFPDefinable K := by
  classical
  obtain ⟨m, State, _, tm, htm⟩ := exists_tm_of_encodedLanguage_mem_PSPACE v hK
  obtain ⟨k, hk, har, hb, hdec⟩ := htm (Fintype.card (Tag m State) + 1)
  let A := {a : EncodedStructure // v.WellFormed a ∧ 2 ≤ a.card}
  let size (a : A) := a.val.card ^ k
  let inst (a : A) : v.powerLanguage.Structure (Fin (size a)) :=
    v.powerStructure a.val (size a)
  let _ (a : A) : v.powerLanguage.Structure (Fin (size a)) := inst a
  let _ (a : A) : Fact (2 ≤ size a) :=
    ⟨(Nat.le_self_pow (Nat.ne_of_gt hk) 2).trans (Nat.pow_le_pow_left a.property.2 k)⟩
  have hbA (a : A) := hb a.val a.property.1 a.property.2
  obtain ⟨ψ, hψ⟩ := exists_pfp_acceptance_sentence (L := v.powerLanguage) (size := size) tm
    (fun a => encStructure a.val) v.inputSymbol
    (fun a s p =>
      v.realize_inputSymbol a.property.1 ((Nat.lt_succ_self _).trans (hbA a).len_lt) s p)
    (fun a => (hbA a).len_lt) (fun a => (hbA a).tags_le)
    (fun a => (hbA a).pos_lt) (fun a => (hbA a).halts)
  let I := v.orderedPowerInterpretation k har
  refine ⟨I.onPFPSentence ψ, fun M => ?_⟩
  let a : A := ⟨encode v M, v.wellFormed_encode M (Equiv.refl M), M.size_ge_two⟩
  rw [I.realize_onPFPSentence hk ψ]
  have he := v.inputStructure_orderedPowerInterpretation k har hk M
  change I.inputStructure (n := M.size) = inst a at he
  rw [he]
  exact (hdec M _ (Classical.choose_spec (hbA a).halts)).trans (hψ a).symm

/-- **Ordered `FO(PFP) = PSPACE`** [Vardi1982], [Immerman1999, Chapter 10, Section 10.2]: on
canonically ordered finite structures, a query is FO(PFP)-definable if and only if its source-only
encoded language lies in native `PSPACE`. -/
theorem pfpDefinable_iff_encodedLanguage_mem_PSPACE {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    PFPDefinable K ↔ K.encodedLanguage v ∈ PSPACE encStructure :=
  ⟨fun h => h.encodedLanguage_mem_PSPACE v, PFPDefinable.of_encodedLanguage_mem_PSPACE v⟩

/-! ### Part 3: Ordered Collapse Equivalence (`FO(LFP) = FO(PFP) ↔ P = PSPACE`) -/

section AbiteboulVianuEquiv

/-- If `P = PSPACE` on bit strings, then `P = PSPACE` on `encStructure` via its total
polynomial-time decoder `Decoder.pair Decoder.unary (Decoder.list Decoder.bits)`. -/
private theorem P_eq_PSPACE_encStructure_of_bits (hEq : P encBits = PSPACE encBits) :
    P encStructure = PSPACE encStructure := by
  refine Set.Subset.antisymm P_subset_PSPACE fun A hA => ?_
  obtain ⟨f, hf, hAf⟩ := hA
  let D : Decoder encStructure :=
    (Decoder.pair Decoder.unary (Decoder.list Decoder.bits)).map
      (fun p => ⟨p.1, p.2⟩) (fun a => (a.card, a.tables)) (fun _ => rfl) (fun _ => rfl)
  have hg_ps : ComputableInPolySpace (fun w : List Bool => f (D.decode w)) encBits encBool :=
    hf.comp (ComputableInPolySpace.of_polyTime D.computableInPolyTime)
  have hmem_ps : {w : List Bool | f (D.decode w) = true} ∈ PSPACE encBits :=
    ⟨fun w => f (D.decode w), hg_ps, fun _ => Iff.rfl⟩
  rw [← hEq] at hmem_ps
  obtain ⟨g, hg, hAg⟩ := hmem_ps
  refine ⟨fun a => g (encStructure a),
    hg.comp (ComputableInPolyTime.of_eq (f := encStructure) (encOut := encBits) fun _ => rfl),
    fun a => ?_⟩
  have h := hAg (encStructure a)
  simp only [Set.mem_ofPred_eq, D.decode_enc] at h
  exact (hAf a).trans h

/-! #### Finite sublanguage factoring for arbitrary relational `L : Language.{0, 0}` -/

private def orderedLHom {L₁ L₂ : Language.{0, 0}} (h : L₁ →ᴸ L₂) :
    Ordered.language L₁ →ᴸ Ordered.language L₂ :=
  LHom.sumMap h (LHom.id numericLanguage)

private def reductStructure {L₁ L₂ : Language.{0, 0}} (h : L₁ →ᴸ L₂)
    (M : Ordered.Structure L₂) : Ordered.Structure L₁ where
  size := M.size
  size_ge_two := M.size_ge_two
  input := h.reduct M

private theorem reduct_orderedLHom {L₁ L₂ : Language.{0, 0}} (h : L₁ →ᴸ L₂)
    (M : Ordered.Structure L₂) :
    (orderedLHom h).reduct (M := M) =
      @Language.sumStructure _ _ _ (reductStructure h M).input
        (numericStructure M.size_ge_two) := by
  ext n f x
  · rcases f with f | c <;> rfl
  · rcases f with r | r <;> rfl

/-! #### Single unary-relation language encoding bit strings for the converse direction -/

private def bitLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Unit
    | _ => PEmpty

private instance : bitLang.IsRelational := fun _ => ⟨PEmpty.elim⟩

private noncomputable def bitVocab : Vocabulary bitLang where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨1, ()⟩
      invFun := fun _ => 0
      left_inv := fun i => Fin.ext (by omega)
      right_inv := fun ⟨r, rel⟩ => by
        cases r with
        | zero => exact PEmpty.elim rel
        | succ r =>
          cases r with
          | zero => cases rel; rfl
          | succ r => exact PEmpty.elim rel }

private theorem bitVocab_wellFormed_iff (a : EncodedStructure) :
    bitVocab.WellFormed a ↔ a.tables.length = 1 ∧ (a.tables.getD 0 []).length = a.card := by
  have har0 : bitVocab.arity ⟨0, Nat.zero_lt_one⟩ = 1 := rfl
  constructor
  · rintro ⟨hlen, h0⟩
    have h0' := h0 ⟨0, Nat.zero_lt_one⟩
    rw [har0, pow_one] at h0'
    exact ⟨hlen, h0'⟩
  · rintro ⟨hlen, h0⟩
    refine ⟨hlen, fun i => ?_⟩
    have hlt : i.val < 1 := i.isLt
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp hlt)
    rw [hi, har0, pow_one]
    exact h0

private noncomputable def bitQuery (A : Set (List Bool)) : Query bitLang :=
  {M | List.ofFn (fun i : Fin M.size =>
      @decide (Structure.RelMap (L := bitLang) (M := M) (n := 1) (() : bitLang.Relations 1) ![i])
        (Classical.propDecidable _))
    ∈ A}

private theorem bitQuery_word_eq {a : EncodedStructure} (hwf : bitVocab.WellFormed a)
    (hn : 2 ≤ a.card) :
    List.ofFn (fun i : Fin (decoded bitVocab a hn).size =>
        @decide (Structure.RelMap (L := bitLang) (M := decoded bitVocab a hn) (n := 1)
          (() : bitLang.Relations 1) ![i]) (Classical.propDecidable _)) =
      a.tables.getD 0 [] := by
  have hlen0 : (a.tables.getD 0 []).length = a.card := ((bitVocab_wellFormed_iff a).mp hwf).2
  refine List.ext_getElem (by rw [List.length_ofFn]; exact hlen0.symm) fun j hj₁ hj₂ => ?_
  rw [List.getElem_ofFn]
  have hj : j < a.card := by rw [List.length_ofFn] at hj₁; exact hj₁
  have hrel : Structure.RelMap (L := bitLang) (M := decoded bitVocab a hn) (n := 1)
      (() : bitLang.Relations 1) ![⟨j, hj⟩] ↔ (a.tables.getD 0 [])[j] = true := by
    change (bitVocab.table a ⟨1, ()⟩).getD (tupleIndex (![⟨j, hj⟩] : Fin 1 → Fin a.card)) false =
      true ↔ _
    have ht : bitVocab.table a ⟨1, ()⟩ = a.tables.getD 0 [] := rfl
    have hi : tupleIndex (![⟨j, hj⟩] : Fin 1 → Fin a.card) = j := by
      simp [tupleIndex]
    rw [ht, hi, List.getD_eq_getElem _ _ hj₂]
  cases h : (a.tables.getD 0 [])[j] <;>
    simp only [hrel, h, decide_true, decide_false, Bool.false_eq_true]

private theorem mem_encodedLanguage_bitQuery (A : Set (List Bool)) (a : EncodedStructure) :
    a ∈ (bitQuery A).encodedLanguage bitVocab ↔
      bitVocab.WellFormed a ∧ 2 ≤ a.card ∧ a.tables.getD 0 [] ∈ A := by
  simp only [Query.encodedLanguage, Set.mem_ofPred_eq, bitQuery]
  refine and_congr_right fun hwf => ?_
  constructor
  · rintro ⟨hn, hmem⟩
    exact ⟨hn, bitQuery_word_eq hwf hn ▸ hmem⟩
  · rintro ⟨hn, hmem⟩
    exact ⟨hn, (bitQuery_word_eq hwf hn).symm ▸ hmem⟩

private theorem encodedLanguage_bitQuery_mem_PSPACE {A : Set (List Bool)}
    (hA : A ∈ PSPACE encBits) :
    (bitQuery A).encodedLanguage bitVocab ∈ PSPACE encStructure := by
  obtain ⟨f, hf, hAf⟩ := hA
  have htab : ComputableInPolyTime (fun a : EncodedStructure => a.tables.getD 0 [])
      encStructure encBits := by polytime
  have _ := bitVocab.computableInPolyTime_checkShape
  have hguard : ComputableInPolySpace
      (fun a : EncodedStructure => bitVocab.checkShape a && decide (2 ≤ a.card))
      encStructure encBool :=
    ComputableInPolySpace.of_polyTime (by polytime)
  have hf' : ComputableInPolySpace (fun a : EncodedStructure => f (a.tables.getD 0 []))
      encStructure encBool :=
    hf.comp (ComputableInPolySpace.of_polyTime htab)
  refine ⟨fun a => (bitVocab.checkShape a && decide (2 ≤ a.card)) && f (a.tables.getD 0 []),
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.bool_and).comp (hguard.prod hf'),
    fun a => ?_⟩
  rw [mem_encodedLanguage_bitQuery]
  simp only [Bool.and_eq_true, Vocabulary.checkShape_eq_true_iff, decide_eq_true_eq, hAf, and_assoc]

private theorem mem_P_of_encodedLanguage_bitQuery_mem_P {A : Set (List Bool)}
    (hK : (bitQuery A).encodedLanguage bitVocab ∈ P encStructure) :
    A ∈ P encBits := by
  obtain ⟨g, hg, hAg⟩ := hK
  classical
  let c0 : Bool := decide ([] ∈ A)
  let c1 : Bool := decide ([false] ∈ A)
  let c2 : Bool := decide ([true] ∈ A)
  let dec (w : List Bool) : Bool :=
    if w == [] then c0
    else if w == [false] then c1
    else if w == [true] then c2
    else g ⟨w.length, [w]⟩
  have hdec_pt : ComputableInPolyTime dec encBits encBool := by polytime [dec]
  refine ⟨dec, hdec_pt, fun w => ?_⟩
  match w with
  | [] => simp [dec, c0]
  | [false] => simp [dec, c1]
  | [true] => simp [dec, c2]
  | a :: b :: t =>
    have hdec_eq : dec (a :: b :: t) = g ⟨(a :: b :: t).length, [a :: b :: t]⟩ := by
      simp [dec]
    rw [hdec_eq, ← hAg ⟨(a :: b :: t).length, [a :: b :: t]⟩, mem_encodedLanguage_bitQuery,
      bitVocab_wellFormed_iff]
    simp

/-- **Ordered collapse equivalence (`FO(LFP) = FO(PFP) ↔ P = PSPACE` on ordered structures)**:
on canonically ordered relational structures, `FO(LFP)` and `FO(PFP)` define the exact same class
of queries if and only if `P = PSPACE` — an immediate corollary of Immerman–Vardi (`FO(LFP) = P`)
and ordered `FO(PFP) = PSPACE` [Vardi1982], and a prerequisite step toward the unordered
Abiteboul–Vianu (1995) theorem [AbiteboulVianu1995]. -/
theorem forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE :
    (∀ (L : Language.{0, 0}) [L.IsRelational] (K : Query L),
      LFPDefinable K ↔ PFPDefinable K) ↔
    P encBits = PSPACE encBits := by
  constructor
  · intro hLogic
    refine Set.Subset.antisymm P_subset_PSPACE fun A hA => ?_
    have hPFP : PFPDefinable (bitQuery A) :=
      PFPDefinable.of_encodedLanguage_mem_PSPACE bitVocab (encodedLanguage_bitQuery_mem_PSPACE hA)
    have hLFP : LFPDefinable (bitQuery A) := (hLogic bitLang (bitQuery A)).mpr hPFP
    exact mem_P_of_encodedLanguage_bitQuery_mem_P (hLFP.encodedLanguage_mem_P bitVocab)
  · intro hEq L _ K
    refine ⟨LFPDefinable.pfpDefinable, fun hPFP => ?_⟩
    obtain ⟨φ, hφ⟩ := hPFP
    let relOf : ∀ {r}, (Ordered.language L).Relations r → Option (L.Relations r) :=
      fun | .inl r => some r | .inr _ => none
    let syms := pfpFormRels relOf φ
    let relSplit : ∀ {r}, (Ordered.language L).Relations r →
        L.Relations r ⊕ (Ordered.language (SubLang syms)).Relations r :=
      fun {_} => Sum.map id Sum.inr
    have hSplit : ∀ {r} (R : (Ordered.language L).Relations r) (r₀ : L.Relations r),
        relSplit R = .inl r₀ → relOf R = some r₀ := fun | .inl _, _, rfl => rfl
    let φ₀ : PFP.Formula (Ordered.language (SubLang syms)) [] Empty :=
      liftPFP (fun {_} => Sum.elim isEmptyElim Sum.inr) relOf relSplit hSplit Sum.inl φ
        fun _ hs => hs
    let K₀ : Query (SubLang syms) :=
      {M | φ₀.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim}
    have hPFP₀ : PFPDefinable K₀ := ⟨φ₀, fun _ => Iff.rfl⟩
    have hPS₀ : K₀.encodedLanguage (subLangVocab syms) ∈ PSPACE encStructure :=
      hPFP₀.encodedLanguage_mem_PSPACE (subLangVocab syms)
    have hP₀ : K₀.encodedLanguage (subLangVocab syms) ∈ P encStructure := by
      rwa [← P_eq_PSPACE_encStructure_of_bits hEq] at hPS₀
    obtain ⟨ψ₀, hψ₀⟩ := LFPDefinable.of_encodedLanguage_mem_P (subLangVocab syms) hP₀
    let ψ : LFP.Formula (Ordered.language L) [] Empty :=
      ⟨ψ₀.val.mapLHom (orderedLHom (subLangHom syms)), by
        rw [Operator.Formula.wellFormed_mapLHom]
        exact ψ₀.property⟩
    refine ⟨ψ, fun M => ?_⟩
    have hinv : φ₀.mapLHom (orderedLHom (subLangHom syms)) = φ :=
      mapLHom_liftPFP (orderedLHom (subLangHom syms)) _ relOf relSplit hSplit Sum.inl
        (fun | .inl f => isEmptyElim f | .inr _ => rfl)
        (fun | .inl _, _, _, rfl, h2 => congrArg Sum.inl h2)
        (fun | .inr _, _, rfl => rfl) φ _
    rw [hφ M, ← hinv]
    have hrealPFP := Operator.Formula.realize_mapLHom_reduct PFP.interpretation φ₀
      (orderedLHom (subLangHom syms)) ScopedEnv.empty Empty.elim (M := M)
    have hrealLFP := Operator.Formula.realize_mapLHom_reduct LFP.interpretation ψ₀.val
      (orderedLHom (subLangHom syms)) ScopedEnv.empty Empty.elim (M := M)
    change _ ↔ (ψ₀.val.mapLHom (orderedLHom (subLangHom syms))).Realize
      LFP.interpretation ScopedEnv.empty Empty.elim
    rw [hrealPFP, hrealLFP]
    have hred := reduct_orderedLHom (subLangHom syms) M
    have hM₀ := hψ₀ (reductStructure (subLangHom syms) M)
    dsimp only [K₀, Set.mem_ofPred_eq, LFP.Formula.Realize] at hM₀
    generalize hs : (orderedLHom (subLangHom syms)).reduct (M := M) = s at hred ⊢
    subst hred
    exact hM₀

private theorem mem_NL_of_encodedLanguage_bitQuery_mem_NL {A : Set (List Bool)}
    (hK : (bitQuery A).encodedLanguage bitVocab ∈ NL encStructure) :
    A ∈ NL encBits := by
  classical
  have hlong_red : LogSpaceReducible encBits encStructure
      (A ∩ {w : List Bool | 2 ≤ w.length}) ((bitQuery A).encodedLanguage bitVocab) := by
    refine ⟨fun w => ⟨w.length, [w]⟩, by fun_prop, fun w => ?_⟩
    rw [mem_encodedLanguage_bitQuery, bitVocab_wellFormed_iff]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.length_singleton, List.getD_cons_zero,
      true_and]
    tauto
  have hlong_NL : A ∩ {w : List Bool | 2 ≤ w.length} ∈ NL encBits :=
    hlong_red.mem_NL hK
  let c0 : Bool := decide ([] ∈ A)
  let c1 : Bool := decide ([false] ∈ A)
  let c2 : Bool := decide ([true] ∈ A)
  have hEmpty : ComputableInLogSpace (fun w : List Bool => w.isEmpty) encBits encBool :=
    ComputableInLogSpace.of_isEmpty fun _ => rfl
  have hTailEmpty : ComputableInLogSpace (fun w : List Bool => w.tail.isEmpty) encBits encBool :=
    hEmpty.comp (ComputableInLogSpace.of_tail fun _ => rfl)
  have hHead : ComputableInLogSpace (fun w : List Bool => w.headD false) encBits encBool :=
    ComputableInLogSpace.bitsHeadD false
  let shortDec (w : List Bool) : Bool :=
    if w.isEmpty then c0
    else if w.tail.isEmpty then (if w.headD false then c2 else c1)
    else false
  have hshort_L : A ∩ {w : List Bool | w.length < 2} ∈ Complexity.L encBits := by
    refine ⟨shortDec, ComputableInLogSpace.ite hEmpty (.const c0)
      (ComputableInLogSpace.ite hTailEmpty
        (ComputableInLogSpace.ite hHead (.const c2) (.const c1))
        (.const false)), fun w => ?_⟩
    match w with
    | [] => simp [shortDec, c0]
    | [false] => simp [shortDec, c1]
    | [true] => simp [shortDec, c2]
    | a :: b :: t => simp [shortDec]
  have hunion :
      A = (A ∩ {w : List Bool | 2 ≤ w.length}) ∪ (A ∩ {w : List Bool | w.length < 2}) := by
    ext w
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases h : 2 ≤ w.length
    · have hlt : ¬ w.length < 2 := by omega
      tauto
    · have hlt : w.length < 2 := by omega
      tauto
  rw [hunion]
  exact union_mem_NL hlong_NL (L_subset_NL hshort_L)

/-- **Unconditional ordered `FO(PFP) ⊄ FO(TC)` separation**: there exist a finite relational
language `L` (equipped with an explicit vocabulary `Vocabulary L`) and an ordered query `K` that
is definable in `FO(PFP)` yet not definable in `FO(TC)`. This transfers `NL ⊂ PSPACE`
(`Cslib.Complexity.NL_ssubset_PSPACE`) via `FO(PFP) = PSPACE` and `FO(TC) = NL`
[Vardi1982], [Immerman1999]. -/
theorem exists_pfpDefinable_not_tcDefinable :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (_ : Vocabulary L) (K : Query L),
      PFPDefinable K ∧ ¬ TCDefinable K := by
  obtain ⟨A, hA_PSPACE, hA_notNL⟩ := Set.exists_of_ssubset NL_ssubset_PSPACE
  refine ⟨bitLang, inferInstance, bitVocab, bitQuery A,
    PFPDefinable.of_encodedLanguage_mem_PSPACE bitVocab
      (encodedLanguage_bitQuery_mem_PSPACE hA_PSPACE), fun hTC => ?_⟩
  exact hA_notNL (mem_NL_of_encodedLanguage_bitQuery_mem_NL (hTC.encodedLanguage_mem_NL bitVocab))

end AbiteboulVianuEquiv

end Cslib.Logic.FO.Ordered
