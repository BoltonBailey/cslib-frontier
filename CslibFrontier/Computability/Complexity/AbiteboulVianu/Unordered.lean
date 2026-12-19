/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
public import CslibFrontier.Logics.FirstOrder.Reduction
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Ordered
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Quotient

/-!
# Unordered Abiteboul–Vianu Theorem (`FO(LFP) = FO(PFP) ↔ P = PSPACE`)

This module establishes the full unordered Abiteboul–Vianu (1995) theorem [AbiteboulVianu1995],
[Libkin2004, Theorem 11.26]: over arbitrary finite relational structures (with no built-in linear
order and no cardinality restriction, including universes of cardinality `0` and `1`), least
fixed-point logic `FO(LFP)` and partial fixed-point logic `FO(PFP)` define the exact same classes
of finite structures if and only if `P = PSPACE`.

* **Unconditional inclusion (`LFPDefinable.pfpDefinable`):** every checked `FO(LFP)` sentence has
  identical semantics under `PFP.interpretation` on every finite structure.
* **Complexity collapse from logical collapse (`→`):** given any ordered `FO(PFP)` sentence over a
  relational language `L'`, the quotient-tuple pullback engine (`Unordered.Pullback`) at width
  `k = 1` defines `BIT`, `0`, `1`, `max` from a plain binary relation `≤` via checked `FO(LFP)`.
  Applying unordered `FO(LFP) = FO(PFP)` to this relational expansion and mapping `≤` back into
  `Ordered.language L'` via `Operator.Formula.mapLHom` collapses ordered `FO(LFP) = FO(PFP)`,
  yielding `P = PSPACE` by `Ordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE`.
* **Logical collapse from complexity collapse (`←`):** assuming `P = PSPACE`, any unordered
  `FO(PFP)` sentence `φ` over an arbitrary relational language `L` first factors through a finite
  relational sublanguage `(L₀, v)` (`PFP.exists_finite_sublanguage`).
  - For universes of size `|M| = 0` (distinguishing nullary relation assignments) and `|M| = 1`,
    there are finitely many isomorphism types over `v`, each characterized by a pure first-order
    sentence, so finite disjunctions capture `φ` exactly on `|M| ≤ 1`.
  - For universes of size `|M| ≥ 2`, `Unordered.Quotient.translatePFPSentence` translates `φ` to
    an ordered `FO(PFP)` sentence over the canonical `k`-pebble quotient `I_k(M)` (`2 ≤ q`),
    ordered `FO(LFP) = FO(PFP)` yields an equivalent ordered `FO(LFP)` sentence, and
    `Unordered.Pullback.onLFPSentence` pulls it back along the `FO(LFP)`-definable canonical
    preorder `ltInf` (`Unordered.Quotient.exists_lfp_ltInf`).
  - Combining the three cardinality guards produces a single checked `FO(LFP)` sentence agreeing
    with `φ` on all finite `L`-structures of arbitrary cardinality and universe level.

## Main definitions

* `Cslib.Logic.FO.Unordered.LFPDefinable`: classes of finite `L`-structures definable by one
  checked unordered `FO(LFP)` sentence.
* `Cslib.Logic.FO.Unordered.PFPDefinable`: classes of finite `L`-structures definable by one
  unordered `FO(PFP)` sentence.

## Main results

* `Cslib.Logic.FO.Unordered.LFPDefinable.pfpDefinable`: `FO(LFP) ⊆ FO(PFP)` on finite structures.
* `Cslib.Logic.FO.Unordered.PFPDefinable.isoClosed`,
  `Cslib.Logic.FO.Unordered.LFPDefinable.isoClosed`: isomorphism invariance of unordered
  `FO(PFP)`- and `FO(LFP)`-definable classes.
* `Cslib.Logic.FO.Unordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE`: **Unordered
  Abiteboul–Vianu theorem**, `FO(LFP) = FO(PFP) ↔ P = PSPACE` on arbitrary finite relational
  structures [AbiteboulVianu1995], [Libkin2004, Theorem 11.26].

## References

* [S. Abiteboul and V. Vianu, *Computing with First-Order Logic*][AbiteboulVianu1995].
* [L. Libkin, *Elements of Finite Model Theory*, Theorem 11.26][Libkin2004].
-/

public section

universe u v w z t

open FirstOrder Language CategoryTheory Cslib.Complexity Turing.MultiTapeTM

namespace Cslib.Logic.FO.Unordered

/-! ### Unordered `FO(LFP)` and `FO(PFP)` definability -/

/-- A class of finite `L`-structures is **unordered `FO(LFP)`-definable** when one checked
`FO(LFP)` sentence over `L` (with no built-in linear order) holds in exactly its finite members. -/
@[expose] def LFPDefinable {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ φ : LFP.Formula L [] Empty,
    ∀ (M : Bundled.{w} L.Structure) [Finite M],
      M ∈ K ↔ φ.Realize (M := M) ScopedEnv.empty Empty.elim

/-- A class of finite `L`-structures is **unordered `FO(PFP)`-definable** when one `FO(PFP)`
sentence over `L` (with no built-in linear order) holds in exactly its finite members. -/
@[expose] def PFPDefinable {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ φ : PFP.Formula L [] Empty,
    ∀ (M : Bundled.{w} L.Structure) [Finite M],
      M ∈ K ↔ φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim

/-- Every unordered `FO(LFP)`-definable class is `FO(PFP)`-definable on finite structures. -/
theorem LFPDefinable.pfpDefinable {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    (hK : LFPDefinable K) : PFPDefinable K := by
  obtain ⟨φ, hφ⟩ := hK
  exact ⟨φ.val, fun M _ =>
    (hφ M).trans (PFP.realize_lfp_eq_pfp φ.val φ.property ScopedEnv.empty Empty.elim)⟩

/-! ### Isomorphism invariance across carrier universes -/

/-- `FO(PFP)` realization is invariant under first-order structure isomorphisms across arbitrary
carrier universes. -/
private theorem realize_equiv_pfp {L : Language.{u, v}} {M : Type z} {N : Type t}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {Γ : List ℕ} {α : Type w}
    (φ : PFP.Formula L Γ α) :
    ∀ (ρM : Operator.RelEnv Γ M) (ρN : Operator.RelEnv Γ N),
      (∀ {r} (b : Operator.RelVar Γ r) xs, xs ∈ ρM b ↔ (e ∘ xs) ∈ ρN b) →
      ∀ v : α → M,
        φ.Realize PFP.interpretation ρM v ↔ φ.Realize PFP.interpretation ρN (e ∘ v) := by
  induction φ with
  | ofFO ψ =>
    intro _ _ _ v
    exact (StrongHomClass.realize_formula e ψ).symm
  | rel b ts =>
    intro ρM ρN hρ v
    simp only [Operator.Formula.realize_rel, hρ b]
    exact iff_of_eq (congrArg (· ∈ ρN b) (funext fun i => (HomClass.realize_term e).symm))
  | neg _ ih =>
    intro ρM ρN hρ v; exact not_congr (ih ρM ρN hρ v)
  | conj _ _ ih₁ ih₂ =>
    intro ρM ρN hρ v; exact and_congr (ih₁ ρM ρN hρ v) (ih₂ ρM ρN hρ v)
  | ex _ ih =>
    intro ρM ρN hρ v
    simp only [Operator.Formula.realize_ex]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e a, ?_⟩
      have heq : (e ∘ fun x => Option.elim x a v) = fun x => Option.elim x (e a) (e ∘ v) :=
        funext fun | none => rfl | some _ => rfl
      rw [← heq]
      exact (ih ρM ρN hρ _).mp ha
    · rintro ⟨b, hb⟩
      refine ⟨e.symm b, (ih ρM ρN hρ _).mpr ?_⟩
      have heq : (e ∘ fun x => Option.elim x (e.symm b) v) = fun x => Option.elim x b (e ∘ v) :=
        funext fun | none => e.apply_symm_apply b | some _ => rfl
      rwa [heq]
  | @op Γ' α' k body ts ih =>
    intro ρM ρN hρ v
    have hhop : Operator.Formula.op k body ts = PFP.pfp (body 0) ts :=
      congrArg (Operator.Formula.op k · ts) (funext fun i => by cases Subsingleton.elim i 0; rfl)
    rw [hhop, PFP.realize_pfp, PFP.realize_pfp]
    let ek : (Fin k → M) ≃ (Fin k → N) := Equiv.arrowCongr (Equiv.refl (Fin k)) e.toEquiv
    have heq := PFP.pfpVal_equiv ek (PFP.step (body 0) ρM v) (PFP.step (body 0) ρN (e ∘ v))
      fun R => Set.ext fun xs => by
        simp only [PFP.step, Set.mem_preimage, Set.mem_ofPred_eq]
        rw [ih 0 (ScopedEnv.cons (ek ⁻¹' R) ρM) (ScopedEnv.cons R ρN)
          fun {_} c zs => by cases c with | here => rfl | there c => exact hρ c zs]
        exact iff_of_eq (congrArg _ (funext fun | .inl _ => rfl | .inr _ => rfl))
    rw [heq, Set.mem_preimage]
    exact iff_of_eq (congrArg (· ∈ PFP.pfpVal _) (funext fun i => (HomClass.realize_term e).symm))

private theorem realize_equiv_pfp_sentence {L : Language.{u, v}} {M : Type z} {N : Type t}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (φ : PFP.Formula L [] Empty) :
    φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim ↔
      φ.Realize (M := N) PFP.interpretation ScopedEnv.empty Empty.elim := by
  have h := realize_equiv_pfp e φ ScopedEnv.empty ScopedEnv.empty (fun {_} r => nomatch r)
    Empty.elim
  have heq : (e ∘ (Empty.elim : Empty → M)) = Empty.elim := funext fun x => x.elim
  rwa [heq] at h

private theorem realize_equiv_lfp_sentence {L : Language.{u, v}} {M : Type z} {N : Type t}
    [L.Structure M] [L.Structure N] [Finite M] (e : M ≃[L] N) (φ : LFP.Formula L [] Empty) :
    φ.Realize (M := M) ScopedEnv.empty Empty.elim ↔
      φ.Realize (M := N) ScopedEnv.empty Empty.elim := by
  have : Finite N := Finite.of_equiv M e.toEquiv
  rw [LFP.Formula.Realize, LFP.Formula.Realize,
    PFP.realize_lfp_eq_pfp φ.val φ.property, PFP.realize_lfp_eq_pfp φ.val φ.property]
  exact realize_equiv_pfp_sentence e φ.val

/-- Every unordered `FO(PFP)`-definable class is closed under isomorphism. -/
theorem PFPDefinable.isoClosed {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    (hK : PFPDefinable K) : IsoClosed K := by
  intro M N _ e
  obtain ⟨φ, hφ⟩ := hK
  have : Finite N := Finite.of_equiv _ e.toEquiv
  rw [hφ M, hφ N]
  exact realize_equiv_pfp_sentence e φ

/-- Every unordered `FO(LFP)`-definable class is closed under isomorphism. -/
theorem LFPDefinable.isoClosed {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    (hK : LFPDefinable K) : IsoClosed K :=
  hK.pfpDefinable.isoClosed

/-! ### Part 1: Pure first-order definability on small universes (`|M| = 0` and `|M| = 1`) -/

section SmallStructures

private def listConj {L : Language.{0, 0}} {α : Type} {n : ℕ} :
    List (L.BoundedFormula α n) → L.BoundedFormula α n
  | [] => ⊤
  | φ :: l => φ ⊓ listConj l

private theorem realize_listConj {L : Language.{0, 0}} {α M : Type} [L.Structure M] {n : ℕ}
    (l : List (L.BoundedFormula α n)) (v : α → M) (xs : Fin n → M) :
    (listConj l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [listConj]
  | cons φ l ih => simp [listConj, ih]

private def listDisj {L : Language.{0, 0}} {α : Type} : List (L.Formula α) → L.Formula α
  | [] => ⊥
  | φ :: l => φ ⊔ listDisj l

private theorem realize_listDisj {L : Language.{0, 0}} {α M : Type} [L.Structure M]
    (l : List (L.Formula α)) (v : α → M) :
    (listDisj l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [listDisj]
  | cons φ l ih => simp [listDisj, ih]

private theorem relMap_cast_iff {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {r₁ r₂ : ℕ} {R₁ : L.Relations r₁} {R₂ : L.Relations r₂}
    (h : (⟨r₁, R₁⟩ : Σ n, L.Relations n) = ⟨r₂, R₂⟩)
    (xs : Fin r₁ → M) (ys : Fin r₂ → M)
    (hxy : ∀ j : Fin r₁, xs j = ys (Fin.cast (congrArg Sigma.fst h) j)) :
    Structure.RelMap R₁ xs ↔ Structure.RelMap R₂ ys := by
  cases h
  exact iff_of_eq (congrArg (Structure.RelMap R₁) (funext hxy))

/-- If every `L`-structure satisfying `P` is isomorphic to one of finitely many canonical models
`model b` (`b : ι`) and each type is characterized by an `L`-sentence `char b`, then every
`FO(PFP)` sentence is equivalent on `P` to a finite first-order disjunction. -/
private theorem exists_fo_of_finite_types {L : Language.{0, 0}} {ι : Type} [Finite ι]
    (model : ι → Bundled.{0} L.Structure) (char : ι → L.Sentence)
    (P : ∀ (M : Type), L.Structure M → Prop)
    (hiso : ∀ (M : Type) (s : L.Structure M), P M s → ∀ b, @Sentence.Realize L M s (char b) →
      @Language.Equiv L M (model b) s (model b).str)
    (hwit : ∀ (M : Type) (s : L.Structure M), P M s → ∃ b, @Sentence.Realize L M s (char b))
    (φ : PFP.Formula L [] Empty) :
    ∃ ψ : L.Sentence, ∀ (M : Type) [s : L.Structure M], P M s →
      (M ⊨ ψ ↔ φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim) := by
  classical
  let _ := Fintype.ofFinite ι
  let good : List ι :=
    (Finset.univ.filter fun b =>
      φ.Realize (M := model b) PFP.interpretation ScopedEnv.empty Empty.elim).toList
  refine ⟨listDisj (good.map char), ?_⟩
  intro M s hP
  change Formula.Realize (listDisj (good.map char)) (default : Empty → M) ↔ _
  simp only [realize_listDisj, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hsat⟩
    have hφb : φ.Realize (M := model b) PFP.interpretation ScopedEnv.empty Empty.elim := by
      simpa only [good, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] using hb
    exact (realize_equiv_pfp_sentence (hiso M s hP b hsat) φ).mpr hφb
  · intro hφM
    obtain ⟨b, hb⟩ := hwit M s hP
    have hφb : φ.Realize (M := model b) PFP.interpretation ScopedEnv.empty Empty.elim :=
      (realize_equiv_pfp_sentence (hiso M s hP b hb) φ).mp hφM
    have hmem : b ∈ good := by
      simp only [good, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hφb
    exact ⟨char b, ⟨b, hmem, rfl⟩, hb⟩

/-! #### Empty structures (`|M| = 0`, parameterized by nullary relation truth values) -/

@[instance_reducible]
private def emptyStruct {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (b : Fin v.count → Bool) : L.Structure Empty where
  funMap f _ := isEmptyElim f
  RelMap {r} R xs := match r with
    | 0 => b (v.symbol.symm ⟨0, R⟩) = true
    | _ + 1 => Empty.elim (xs 0)

private noncomputable def emptySig {L : Language.{0, 0}} (v : Vocabulary L)
    (M : Type) [L.Structure M] : Fin v.count → Bool := fun s =>
  if h : v.arity s = 0 then
    @decide (Structure.RelMap (M := M) (v.symbol s).2 (fun j => (Fin.cast h j).elim0))
      (Classical.propDecidable _)
  else false

private def emptyAtomSentence {L : Language.{0, 0}} (v : Vocabulary L)
    (b : Fin v.count → Bool) (s : Fin v.count) : L.Sentence :=
  if h : v.arity s = 0 then
    let atom : L.Sentence := (v.symbol s).2.formula fun j => (Fin.cast h j).elim0
    if b s then atom else ∼atom
  else ⊤

private def emptyTypeSentence {L : Language.{0, 0}} (v : Vocabulary L)
    (b : Fin v.count → Bool) : L.Sentence :=
  listConj ((List.finRange v.count).map (emptyAtomSentence v b))

private theorem realize_emptyTypeSentence {L : Language.{0, 0}} (v : Vocabulary L)
    (b : Fin v.count → Bool) (M : Type) [L.Structure M] :
    M ⊨ emptyTypeSentence v b ↔ ∀ s : Fin v.count, v.arity s = 0 → b s = emptySig v M s := by
  classical
  change BoundedFormula.Realize (emptyTypeSentence v b) (default : Empty → M) default ↔ _
  simp only [emptyTypeSentence, realize_listConj, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun s => ?_
  dsimp only [emptyAtomSentence, emptySig]
  split_ifs with h hb
  · simp only [hb, h, true_implies, Relations.formula, Relations.boundedFormula,
      BoundedFormula.Realize, eq_comm (a := true), decide_eq_true_eq]
    exact iff_of_eq (congrArg (Structure.RelMap (v.symbol s).2)
      (funext fun j => (Fin.cast h j).elim0))
  · simp only [hb, h, true_implies, Relations.formula,
      Relations.boundedFormula, BoundedFormula.Realize, Bool.false_eq, decide_eq_false_iff_not]
    exact not_congr (iff_of_eq (congrArg (Structure.RelMap (v.symbol s).2)
      (funext fun j => (Fin.cast h j).elim0)))
  · simp [h]

private def emptyEquiv {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {b : Fin v.count → Bool} {M : Type} [L.Structure M] [IsEmpty M]
    (hb : ∀ s : Fin v.count, v.arity s = 0 → b s = emptySig v M s) :
    @Language.Equiv L M Empty _ (emptyStruct v b) :=
  letI := emptyStruct v b
  { toEquiv := Equiv.equivOfIsEmpty M Empty
    map_fun' := fun f _ => isEmptyElim f
    map_rel' := fun {r} R xs => by
      cases r with
      | zero =>
        let s : Fin v.count := v.symbol.symm ⟨0, R⟩
        have hs : v.symbol s = ⟨0, R⟩ := v.symbol.apply_symm_apply ⟨0, R⟩
        have har : v.arity s = 0 := congrArg Sigma.fst hs
        change b s = true ↔ Structure.RelMap R xs
        rw [hb s har]
        simp only [emptySig, har, ↓reduceDIte, decide_eq_true_eq]
        exact relMap_cast_iff hs _ xs fun j => (Fin.cast har j).elim0
      | succ _ => exact (IsEmpty.false (xs 0)).elim }

private theorem exists_fo_equiv_pfp_isEmpty {L : Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (φ : PFP.Formula L [] Empty) :
    ∃ ψ : L.Sentence, ∀ (M : Type) [L.Structure M] [IsEmpty M],
      M ⊨ ψ ↔ φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim := by
  obtain ⟨ψ, hψ⟩ := exists_fo_of_finite_types (fun b => ⟨Empty, emptyStruct v b⟩)
    (emptyTypeSentence v) (fun M _ => IsEmpty M)
    (fun M _ hE b hsat =>
      @emptyEquiv L _ v b M _ hE ((realize_emptyTypeSentence v b M).mp hsat))
    (fun M _ _ => ⟨emptySig v M, (realize_emptyTypeSentence v (emptySig v M) M).mpr fun _ _ => rfl⟩)
    φ
  exact ⟨ψ, fun M _ hE => hψ M hE⟩

/-! #### Singleton structures (`|M| = 1`, parameterized by diagonal relation truth values) -/

@[instance_reducible]
private def oneStruct {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (b : Fin v.count → Bool) : L.Structure Unit where
  funMap f _ := isEmptyElim f
  RelMap R _ := b (v.symbol.symm ⟨_, R⟩) = true

private noncomputable def oneSig {L : Language.{0, 0}} (v : Vocabulary L)
    (M : Type) [L.Structure M] [Nonempty M] : Fin v.count → Bool := fun s =>
  @decide (Structure.RelMap (M := M) (v.symbol s).2 (fun _ => Classical.arbitrary M))
    (Classical.propDecidable _)

private def oneAtomFormula {L : Language.{0, 0}} (v : Vocabulary L)
    (b : Fin v.count → Bool) (s : Fin v.count) : L.BoundedFormula Empty 1 :=
  let atom : L.BoundedFormula Empty 1 :=
    (v.symbol s).2.boundedFormula fun _ => .var (Sum.inr 0)
  if b s then atom else ∼atom

private def oneTypeSentence {L : Language.{0, 0}} (v : Vocabulary L)
    (b : Fin v.count → Bool) : L.Sentence :=
  ∃' (listConj ((List.finRange v.count).map (oneAtomFormula v b)))

private theorem realize_oneTypeSentence {L : Language.{0, 0}} (v : Vocabulary L)
    (b : Fin v.count → Bool) (M : Type) [L.Structure M] [Nonempty M] [Subsingleton M] :
    M ⊨ oneTypeSentence v b ↔ b = oneSig v M := by
  classical
  change BoundedFormula.Realize (oneTypeSentence v b) (default : Empty → M) default ↔ _
  simp only [oneTypeSentence, BoundedFormula.realize_ex]
  have hpoint (x : M) :
      (listConj ((List.finRange v.count).map (oneAtomFormula v b))).Realize
        (default : Empty → M) (Fin.snoc default x) ↔ b = oneSig v M := by
    simp only [realize_listConj, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, funext_iff]
    refine forall_congr' fun s => ?_
    dsimp only [oneAtomFormula, oneSig]
    split_ifs with hb
    · simp only [hb, Relations.boundedFormula, BoundedFormula.Realize, Term.realize_var,
        eq_comm (a := true), decide_eq_true_eq]
      exact iff_of_eq (congrArg (Structure.RelMap (v.symbol s).2)
        (funext fun _ => Subsingleton.elim _ _))
    · simp only [hb, Relations.boundedFormula, BoundedFormula.Realize, Term.realize_var,
        Bool.false_eq, decide_eq_false_iff_not]
      exact not_congr (iff_of_eq (congrArg (Structure.RelMap (v.symbol s).2)
        (funext fun _ => Subsingleton.elim _ _)))
  constructor
  · rintro ⟨x, hx⟩; exact (hpoint x).mp hx
  · intro hb; exact ⟨Classical.arbitrary M, (hpoint _).mpr hb⟩

private noncomputable def oneEquiv {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (M : Type) [L.Structure M] [Nonempty M] [Subsingleton M] :
    @Language.Equiv L M Unit _ (oneStruct v (oneSig v M)) :=
  letI := oneStruct v (oneSig v M)
  { toEquiv := { toFun := fun _ => (), invFun := fun _ => Classical.arbitrary M,
                 left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => rfl }
    map_fun' := fun f _ => isEmptyElim f
    map_rel' := fun {r} R xs => by
      let s : Fin v.count := v.symbol.symm ⟨r, R⟩
      have hs : v.symbol s = ⟨r, R⟩ := v.symbol.apply_symm_apply ⟨r, R⟩
      change oneSig v M s = true ↔ Structure.RelMap R xs
      simp only [oneSig, decide_eq_true_eq]
      exact relMap_cast_iff hs _ xs fun _ => Subsingleton.elim _ _ }

private theorem exists_fo_equiv_pfp_card_one {L : Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (φ : PFP.Formula L [] Empty) :
    ∃ ψ : L.Sentence, ∀ (M : Type) [L.Structure M] [Nonempty M] [Subsingleton M],
      M ⊨ ψ ↔ φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim := by
  obtain ⟨ψ, hψ⟩ := exists_fo_of_finite_types (fun b => ⟨Unit, oneStruct v b⟩) (oneTypeSentence v)
    (fun M _ => Nonempty M ∧ Subsingleton M)
    (fun M _ ⟨hN, hS⟩ b hsat => by
      have hsig : b = oneSig v M := (@realize_oneTypeSentence L v b M _ hN hS).mp hsat
      subst hsig
      exact @oneEquiv L _ v M _ hN hS)
    (fun M _ ⟨hN, hS⟩ =>
      ⟨oneSig v M, (@realize_oneTypeSentence L v (oneSig v M) M _ hN hS).mpr rfl⟩)
    φ
  exact ⟨ψ, fun M _ _ _ => hψ M ⟨inferInstance, inferInstance⟩⟩

end SmallStructures

/-! ### Part 2: `P = PSPACE → FO(LFP) = FO(PFP)` on arbitrary unordered finite structures -/

section ReverseDirection

private def hasZeroSentence (L : Language.{0, 0}) : L.Sentence :=
  ∼(∃' (⊤ : L.BoundedFormula Empty 1))

private def hasTwoSentence (L : Language.{0, 0}) : L.Sentence :=
  ∃' ∃' ∼((Term.var (Sum.inr (0 : Fin 2))).bdEqual (Term.var (Sum.inr 1)))

private def hasOneSentence (L : Language.{0, 0}) : L.Sentence :=
  (∼(hasZeroSentence L)) ⊓ (∼(hasTwoSentence L))

private theorem realize_hasZeroSentence (L : Language.{0, 0}) (M : Type) [L.Structure M] :
    M ⊨ hasZeroSentence L ↔ IsEmpty M := by
  simp only [hasZeroSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_top]
  exact ⟨fun h => ⟨fun x => h ⟨x, trivial⟩⟩, fun h ⟨x, _⟩ => h.false x⟩

private theorem realize_hasTwoSentence (L : Language.{0, 0}) (M : Type) [L.Structure M] :
    M ⊨ hasTwoSentence L ↔ ∃ a b : M, a ≠ b := by
  simp only [hasTwoSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
  exact exists_congr fun a => exists_congr fun b => Iff.rfl

private theorem realize_hasOneSentence (L : Language.{0, 0}) (M : Type) [L.Structure M] :
    M ⊨ hasOneSentence L ↔ Nonempty M ∧ Subsingleton M := by
  simp only [hasOneSentence, Sentence.realize_inf, Sentence.realize_not,
    realize_hasZeroSentence, realize_hasTwoSentence, not_isEmpty_iff, not_exists, not_not,
    subsingleton_iff]

private def lfpConj {L : Language.{0, 0}} (φ ψ : LFP.Formula L [] Empty) :
    LFP.Formula L [] Empty :=
  ⟨.conj φ.val ψ.val, by simp only [Operator.Formula.wellFormed, φ.property, ψ.property,
    Bool.and_self]⟩

private def lfpDisj {L : Language.{0, 0}} (φ ψ : LFP.Formula L [] Empty) :
    LFP.Formula L [] Empty :=
  ⟨φ.val.disj ψ.val, by simp only [Operator.Formula.disj, Operator.Formula.wellFormed,
    φ.property, ψ.property, Bool.and_self]⟩

/-- Given ordered `FO(LFP) = FO(PFP)`, every unordered `FO(PFP)` sentence over a finite relational
vocabulary `(L, v)` has an equivalent checked unordered `FO(LFP)` sentence on all finite
`L`-structures `M : Type` (including `|M| = 0` and `|M| = 1`). -/
private theorem exists_lfp_equiv_pfp_of_vocab
    (hOrd : ∀ (L' : Language.{0, 0}) [L'.IsRelational] (K' : Ordered.Query L'),
      Ordered.LFPDefinable K' ↔ Ordered.PFPDefinable K')
    {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L) (φ : PFP.Formula L [] Empty) :
    ∃ ψ : LFP.Formula L [] Empty, ∀ (M : Type) [L.Structure M] [Finite M],
      ψ.Realize (M := M) ScopedEnv.empty Empty.elim ↔
        φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_fo_equiv_pfp_isEmpty v φ
  obtain ⟨ψ₁, hψ₁⟩ := exists_fo_equiv_pfp_card_one v φ
  let k : ℕ := max 2 (Quotient.pfpDepth φ)
  have hk2 : 2 ≤ k := Nat.le_max_left 2 _
  have hkd : Quotient.pfpDepth φ ≤ k := Nat.le_max_right 2 _
  let φQ : PFP.Formula (Ordered.language (Quotient.quotLang v k)) [] Empty :=
    Quotient.translatePFPSentence v φ hkd
  let KQ : Ordered.Query (Quotient.quotLang v k) :=
    {Q | φQ.Realize (M := Q) PFP.interpretation ScopedEnv.empty Empty.elim}
  obtain ⟨ψQ, hψQ⟩ := (hOrd (Quotient.quotLang v k) KQ).mpr ⟨φQ, fun _ => Iff.rfl⟩
  obtain ⟨ltF, hltF⟩ := Quotient.exists_lfp_ltInf v k
  let ψ₂ : LFP.Formula L [] Empty := Pullback.onLFPSentence ltF (Quotient.quotRelF v ltF) ψQ
  let ψSmall : L.Sentence := (hasZeroSentence L ⊓ ψ₀) ⊔ (hasOneSentence L ⊓ ψ₁)
  refine ⟨lfpDisj ⟨.ofFO ψSmall, rfl⟩ (lfpConj ⟨.ofFO (hasTwoSentence L), rfl⟩ ψ₂), fun M _ _ => ?_⟩
  simp only [lfpDisj, lfpConj, LFP.Formula.Realize, Operator.Formula.realize_disj,
    Operator.Formula.realize_conj, Operator.Formula.realize_ofFO]
  have hsent (s : L.Sentence) : Formula.Realize s (Empty.elim : Empty → M) ↔ M ⊨ s := by
    rw [show (Empty.elim : Empty → M) = default from Subsingleton.elim _ _]; rfl
  rw [hsent ψSmall, hsent (hasTwoSentence L)]
  simp only [ψSmall, Sentence.realize_sup, Sentence.realize_inf, realize_hasZeroSentence,
    realize_hasOneSentence, realize_hasTwoSentence]
  rcases isEmpty_or_nonempty M with hE | hN
  · have hno : ¬ ∃ a b : M, a ≠ b := fun ⟨a, _⟩ => IsEmpty.false a
    simp only [hE, not_nonempty_iff.mpr hE, false_and, or_false, true_and, hno]
    exact hψ₀ M
  · rcases subsingleton_or_nontrivial M with hS | hT
    · have hno : ¬ ∃ a b : M, a ≠ b := fun ⟨a, b, hab⟩ => hab (Subsingleton.elim a b)
      simp only [not_isEmpty_of_nonempty, hN, hS, and_self, true_and, false_and, false_or, hno,
        or_false]
      exact hψ₁ M
    · obtain ⟨a, b, hab⟩ := exists_pair_ne M
      have hnotS : ¬ Subsingleton M := fun h => hab (Subsingleton.elim a b)
      have hex : ∃ a b : M, a ≠ b := ⟨a, b, hab⟩
      simp only [not_isEmpty_of_nonempty, hnotS, and_false, false_and, false_or, hex, true_and]
      obtain ⟨q, rank, hsurj, hlt, heqv⟩ := Quotient.exists_quotRank v k (M := M)
      have hq : 2 ≤ q := Quotient.two_le_quotSize hk2 hab heqv
      have hr : Pullback.RankSpec ltF rank := ⟨hsurj, fun x y => (hltF x y).trans (hlt x y)⟩
      let _ : (Quotient.quotLang v k).Structure (Fin q) := Quotient.quotStructure v rank
      let Q : Ordered.Structure (Quotient.quotLang v k) := ⟨q, hq, Quotient.quotStructure v rank⟩
      have hpull := Pullback.realize_onLFPSentence ltF (Quotient.quotRelF v ltF) hq hr
        (Quotient.realize_quotRelF hr heqv) ψQ
      have hordQ := (hψQ Q).symm
      have htr := Quotient.realize_translatePFPSentence hq hsurj heqv φ hkd
      exact hpull.trans (hordQ.trans htr)

private theorem pfpDefinable_imp_lfpDefinable_of_P_eq_PSPACE
    (hEq : P encBits = PSPACE encBits) {L : Language.{u, v}} [L.IsRelational]
    {K : Set (Bundled.{w} L.Structure)} (hPFP : PFPDefinable K) : LFPDefinable K := by
  have hOrd := Ordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE.mpr hEq
  obtain ⟨φ, hφ⟩ := hPFP
  obtain ⟨L₀, _, v, g, φ₀, hinv⟩ := PFP.exists_finite_sublanguage φ
  obtain ⟨ψ₀, hψ₀⟩ := exists_lfp_equiv_pfp_of_vocab hOrd v φ₀
  let ψ : LFP.Formula L [] Empty :=
    ⟨ψ₀.val.mapLHom g, by rw [Operator.Formula.wellFormed_mapLHom]; exact ψ₀.property⟩
  refine ⟨ψ, fun M _ => ?_⟩
  rw [hφ M, ← hinv]
  change _ ↔ (ψ₀.val.mapLHom g).Realize (M := M) LFP.interpretation ScopedEnv.empty Empty.elim
  rw [Operator.Formula.realize_mapLHom_reduct PFP.interpretation φ₀ g,
    Operator.Formula.realize_mapLHom_reduct LFP.interpretation ψ₀.val g]
  let _ := g.reduct (M := M)
  let _ := Fintype.ofFinite M
  let e0 : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let _ := e0.inducedStructure (L := L₀)
  let e : M ≃[L₀] Fin (Fintype.card M) := e0.inducedStructureEquiv
  rw [realize_equiv_pfp_sentence e φ₀]
  exact (hψ₀ (Fin (Fintype.card M))).symm.trans (realize_equiv_lfp_sentence e ψ₀).symm

end ReverseDirection

/-! ### Part 3: `FO(LFP) = FO(PFP) → P = PSPACE` via order-relation pullback -/

section ForwardDirection

/-- Pure binary relation language used to supply `≤` without built-in order. -/
private abbrev leLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 2 => Unit
    | _ => PEmpty

private instance : leLang.IsRelational := fun _ => ⟨PEmpty.elim⟩

/-- Map `L'.sum leLang` into `Ordered.language L'`, sending the binary symbol to `≤`. -/
private noncomputable def toOrdHom (L' : Language.{0, 0}) [L'.IsRelational] :
    L'.sum leLang →ᴸ Ordered.language L' where
  onFunction {_} f := Sum.elim isEmptyElim PEmpty.elim f
  onRelation {r} R := match R with
    | .inl R' => .inl R'
    | .inr r' => match r, r' with
      | 2, () => .inr .le

/-- Universe-lifted copy of a `Language.{0, 0}` relational language in `Language.{u, v}`. -/
private abbrev liftLang (L₀ : Language.{0, 0}) : Language.{u, v} where
  Functions _ := PEmpty.{u + 1}
  Relations r := ULift.{v} (L₀.Relations r)

private instance (L₀ : Language.{0, 0}) : (liftLang.{u, v} L₀).IsRelational :=
  fun _ => ⟨PEmpty.elim⟩

private def liftHom {L₀ : Language.{0, 0}} [L₀.IsRelational] :
    L₀ →ᴸ liftLang.{u, v} L₀ where
  onFunction {_} f := isEmptyElim f
  onRelation {_} R := ULift.up R

private def unliftHom {L₀ : Language.{0, 0}} :
    liftLang.{u, v} L₀ →ᴸ L₀ where
  onFunction {_} f := PEmpty.elim f
  onRelation {_} R := R.down

/-- Strict-order formula `x ≤ y ∧ ¬ (y ≤ x)` over `L'.sum leLang` at tuple width `1`. -/
private noncomputable def leToLtF (L' : Language.{0, 0}) :
    LFP.Formula (L'.sum leLang) [] (Fin 1 ⊕ Fin 1) :=
  ⟨.conj
      (.ofFO (Relations.formula₂ (L := L'.sum leLang) (.inr ()) (.var (.inl 0)) (.var (.inr 0))))
      (.neg (.ofFO
        (Relations.formula₂ (L := L'.sum leLang) (.inr ()) (.var (.inr 0)) (.var (.inl 0))))),
    rfl⟩

/-- Atomic input-relation pullback formulas over `L'.sum leLang` at tuple width `1`. -/
private noncomputable def leRelF (L' : Language.{0, 0}) {r : ℕ} (R : L'.Relations r) :
    LFP.Formula (L'.sum leLang) [] (Fin r × Fin 1) :=
  ⟨.ofFO (Relations.formula (L := L'.sum leLang) (.inl R) fun i => .var (i, 0)), rfl⟩

private theorem P_eq_PSPACE_of_forall_unordered
    (hUnord : ∀ (L : Language.{u, v}) [L.IsRelational] (K : Set (Bundled.{w} L.Structure)),
      LFPDefinable K ↔ PFPDefinable K) :
    P encBits = PSPACE encBits := by
  refine Ordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE.mp fun L' _ K => ?_
  refine ⟨Ordered.LFPDefinable.pfpDefinable, fun hPFP => ?_⟩
  obtain ⟨φ, hφ⟩ := hPFP
  let L₀ := L'.sum leLang
  let φ₀ : PFP.Formula L₀ [] Empty := Pullback.onPFPSentence (leToLtF L') (leRelF L') φ
  let φu : PFP.Formula (liftLang.{u, v} L₀) [] Empty := φ₀.mapLHom liftHom
  let Ku : Set (Bundled.{w} (liftLang.{u, v} L₀).Structure) :=
    {M | φu.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim}
  obtain ⟨ψu, hψu⟩ := (hUnord (liftLang.{u, v} L₀) Ku).mpr ⟨φu, fun _ => Iff.rfl⟩
  let g : liftLang.{u, v} L₀ →ᴸ Ordered.language L' := (toOrdHom L').comp unliftHom
  let ψ : LFP.Formula (Ordered.language L') [] Empty :=
    ⟨ψu.val.mapLHom g, (Operator.Formula.wellFormed_mapLHom LFP.policy ψu.val g).trans ψu.property⟩
  refine ⟨ψ, fun M => ?_⟩
  let rank : (Fin 1 → Fin M.size) → Fin M.size := fun u => u 0
  let _ : L₀.Structure (Fin M.size) := (toOrdHom L').reduct (M := M)
  have hrank : Pullback.RankSpec (leToLtF L') rank :=
    { surj := fun y => ⟨fun _ => y, rfl⟩
      realize_lt := fun x y => by
        simp only [leToLtF, LFP.Formula.Realize, Operator.Formula.realize_conj,
          Operator.Formula.realize_neg, Operator.Formula.realize_ofFO, Relations.formula₂,
          Relations.formula, Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize,
          Term.realize_relabel, Sum.elim_comp_inl]
        change (x 0 ≤ y 0 ∧ ¬ y 0 ≤ x 0) ↔ x 0 < y 0
        exact ⟨fun ⟨h1, h2⟩ => lt_of_le_not_ge h1 h2, fun h => ⟨le_of_lt h, not_le_of_gt h⟩⟩ }
  have hrel : ∀ {r} (R : L'.Relations r) (env : Fin r × Fin 1 → Fin M.size),
      (leRelF L' R).Realize (M := Fin M.size) ScopedEnv.empty env ↔
        Structure.RelMap (L := L') R (fun i => rank (fun j => env (i, j))) := fun R env => by
    simp only [leRelF, LFP.Formula.Realize, Operator.Formula.realize_ofFO, Relations.formula,
      Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize, Term.realize_relabel,
      Sum.elim_comp_inl, Term.realize_var, rank]
    rfl
  have hpull := Pullback.realize_onPFPSentence (M := Fin M.size) (leToLtF L') (leRelF L')
    M.size_ge_two hrank hrel φ
  have hredL : (ψu.val.mapLHom g).Realize (M := M) LFP.interpretation ScopedEnv.empty Empty.elim ↔
      letI := g.reduct (M := M)
      ψu.Realize (M := Fin M.size) ScopedEnv.empty Empty.elim :=
    Operator.Formula.realize_mapLHom_reduct LFP.interpretation ψu.val g ScopedEnv.empty Empty.elim
  let _ : (liftLang.{u, v} L₀).Structure (Fin M.size) := g.reduct (M := M)
  have hcomp : liftHom.reduct (M := Fin M.size) = (toOrdHom L').reduct (M := M) := by
    ext n f x
    · exact isEmptyElim f
    · rfl
  have hredP : φu.Realize (M := Fin M.size) PFP.interpretation ScopedEnv.empty Empty.elim ↔
      letI := (toOrdHom L').reduct (M := M)
      φ₀.Realize (M := Fin M.size) PFP.interpretation ScopedEnv.empty Empty.elim := by
    rw [Operator.Formula.realize_mapLHom_reduct PFP.interpretation φ₀ liftHom, hcomp]
  let e0 : Fin M.size ≃ ULift.{w} (Fin M.size) := Equiv.ulift.symm
  let _ : (liftLang.{u, v} L₀).Structure (ULift.{w} (Fin M.size)) := e0.inducedStructure
  let e : Fin M.size ≃[liftLang.{u, v} L₀] ULift.{w} (Fin M.size) := e0.inducedStructureEquiv
  have hfin : Finite (Bundled.of (c := (liftLang.{u, v} L₀).Structure) (ULift.{w} (Fin M.size))) :=
    inferInstanceAs (Finite (ULift.{w} (Fin M.size)))
  have hKu := @hψu (Bundled.of (ULift.{w} (Fin M.size))) hfin
  dsimp only [Ku, Set.mem_ofPred_eq] at hKu
  rw [hφ M, ← hpull, ← hredP, realize_equiv_pfp_sentence e φu, hKu,
    ← realize_equiv_lfp_sentence e ψu]
  exact hredL.symm

end ForwardDirection

/-! ### Main theorem: Unordered Abiteboul–Vianu (`FO(LFP) = FO(PFP) ↔ P = PSPACE`) -/

/-- **Unordered Abiteboul–Vianu theorem (`FO(LFP) = FO(PFP) ↔ P = PSPACE`)** [AbiteboulVianu1995],
[Libkin2004, Theorem 11.26]: over arbitrary unordered finite relational structures (with no built-in
linear order and no cardinality restriction, including `|M| = 0` and `|M| = 1`), `FO(LFP)` and
`FO(PFP)` define the exact same classes of finite structures if and only if `P = PSPACE`. -/
theorem forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE :
    (∀ (L : Language.{u, v}) [L.IsRelational] (K : Set (Bundled.{w} L.Structure)),
      LFPDefinable K ↔ PFPDefinable K) ↔
    P encBits = PSPACE encBits :=
  ⟨P_eq_PSPACE_of_forall_unordered, fun hEq _ _ _ =>
    ⟨LFPDefinable.pfpDefinable, pfpDefinable_imp_lfpDefinable_of_P_eq_PSPACE hEq⟩⟩

end Cslib.Logic.FO.Unordered
