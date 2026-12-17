/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Multilinearized PCR Algebra (`K_ml[X, X̄]`)

This module formalizes the multilinearized twin-variable quotient algebra
`K_ml[X, X̄] := K[X, X̄] / ⟨x² - x, x̄² - x̄, x x̄ : x ∈ X⟩` over an explicit `K`-basis of
non-contradictory squarefree literal monomials (`MLMono V`), as used in multilinearized
Polynomial Calculus with Resolution (`PCR`) [ImpagliazzoPudlakSgall1999]
[AlekhnovichBenSassonRazborovWigderson2002, §4.1]:

1. **Structural algebra & `1`-variable isomorphism:** the canonical homomorphism
   `toMLPoly : MvPolynomial (Literal V) K →ₐ[K] MLPoly V K` kills the Boolean and contradiction
   axioms `x² - x`, `x̄² - x̄`, `x x̄` (without quotienting out `x + x̄ - 1`), maps every monomial
   either to `0` or to a single `MLMono V` basis element, and induces on one variable (`V = Unit`)
   the explicit `K`-algebra isomorphism `evalThreePointEquiv : MLPoly Unit K ≃ₐ[K] (Fin 3 → K)`
   evaluating at `(0, 0), (1, 0), (0, 1)`.
2. **Variable renaming & Boolean restriction maps:** `mapVarsHom`, `restrictMono`, and `restrict`,
   together with exact literal-multiplication coefficients (`coeff_lit_mul`), degree monotonicity
   (`degree_toMLPoly_le`, `degree_mapVarsHom`, `degree_restrict_le`), and preimage existence
   (`exists_mem_support_of_mem_toMLPoly`, `exists_preimage_restrict`) supporting disjoint
   conjunction degree preservation and distinct-monomial `PCR` size–degree bounds.

## Main definitions

* `Cslib.Logic.PL.PCRML.MLMono`: non-contradictory squarefree literal monomials (`ofLit`, `erase`,
  `insertLit`, `Compat`, `mulOpt`, `mapVars`, `splitLeft`, `splitRight`, `join`).
* `Cslib.Logic.PL.PCRML.MLPoly`: multilinearized twin-variable quotient algebra `K_ml[X, X̄]`
  equipped with `CommRing`, `Module K`, `Algebra K`, and `degree`.
* `Cslib.Logic.PL.PCRML.MLPoly.toMLPoly`: canonical projection
  `MvPolynomial (Literal V) K →ₐ[K] MLPoly V K`.
* `Cslib.Logic.PL.PCRML.MLPoly.evalThreePointEquiv`: explicit `1`-variable isomorphism
  `MLPoly Unit K ≃ₐ[K] (Fin 3 → K)`.
* `Cslib.Logic.PL.PCRML.MLPoly.mapVarsHom`, `Cslib.Logic.PL.PCRML.MLPoly.restrict`: injective
  variable renaming and Boolean literal restriction `K`-algebra homomorphisms.

## Main results

* `Cslib.Logic.PL.PCRML.MLPoly.coeff_lit_mul`: exact coefficient formula for multiplying by a
  literal in `K_ml[X, X̄]`.
* `Cslib.Logic.PL.PCRML.MLPoly.toMLPoly_boolAxiom`,
  `Cslib.Logic.PL.PCRML.MLPoly.toMLPoly_contradiction`,
  `Cslib.Logic.PL.PCRML.MLPoly.toMLPoly_monomial`,
  `Cslib.Logic.PL.PCRML.MLPoly.degree_toMLPoly_le`: quotient relations, monomial action, and
  degree bound for `toMLPoly`.
* `Cslib.Logic.PL.PCRML.MLPoly.degree_mapVarsHom`: injective variable renaming preserves degree.
* `Cslib.Logic.PL.PCRML.MLPoly.restrict_lit_self`,
  `Cslib.Logic.PL.PCRML.MLPoly.restrict_lit_negate`,
  `Cslib.Logic.PL.PCRML.MLPoly.restrict_lit_of_fst_ne`,
  `Cslib.Logic.PL.PCRML.MLPoly.degree_restrict_le`: literal action and degree monotonicity of
  Boolean restriction.

## References

* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*, Comput. Complexity 8(2):127–144, 1999][ImpagliazzoPudlakSgall1999]
* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space Complexity in Propositional
  Calculus*, §4.1][AlekhnovichBenSassonRazborovWigderson2002]
-/

public section

namespace Cslib.Logic.PL.PCRML

open MvPolynomial Finset

/-! ### Non-contradictory squarefree literal monomials -/

/-- A non-contradictory squarefree literal monomial on variable set `V`: a finite set of distinct
literals containing at most one polarity `(v, true)` or `(v, false)` per variable `v : V`. -/
@[ext]
structure MLMono (V : Type*) where
  /-- Distinct literals appearing in the monomial. -/
  lits : Finset (Literal V)
  /-- Non-contradiction: no variable occurs with both polarities. -/
  consistent : ∀ v : V, ¬ ((v, true) ∈ lits ∧ (v, false) ∈ lits)

namespace MLMono

variable {V : Type*}

instance : One (MLMono V) := ⟨⟨∅, fun _ h => by simp at h⟩⟩

@[simp] theorem lits_one : (1 : MLMono V).lits = ∅ := rfl

/-- Literal degree of `m`. -/
@[expose] def deg (m : MLMono V) : ℕ := m.lits.card

@[simp] theorem deg_one : (1 : MLMono V).deg = 0 := rfl

/-- Single-literal monomial `l`. -/
@[expose] def ofLit (l : Literal V) : MLMono V :=
  ⟨{l}, fun v ⟨ht, hf⟩ => by
    have ht' : (v, true) = l := Finset.mem_singleton.mp ht
    have hf' : (v, false) = l := Finset.mem_singleton.mp hf
    have heq : true = false := congrArg Prod.snd (ht'.trans hf'.symm)
    cases heq⟩

@[simp] theorem lits_ofLit (l : Literal V) : (ofLit l).lits = {l} := rfl

@[simp] theorem deg_ofLit (l : Literal V) : (ofLit l).deg = 1 := by simp [deg, ofLit]

theorem not_mem_negate {m : MLMono V} {l : Literal V} (hl : l ∈ m.lits) : l.negate ∉ m.lits := by
  intro hneg
  rcases l with ⟨v, b⟩
  cases b with
  | true => exact m.consistent v ⟨hl, hneg⟩
  | false => exact m.consistent v ⟨hneg, hl⟩

/-- Remove a literal `l` from a monomial `m`. -/
@[expose] noncomputable def erase (m : MLMono V) (l : Literal V) : MLMono V :=
  open Classical in
  ⟨m.lits.erase l, fun v ⟨ht, hf⟩ =>
    m.consistent v ⟨Finset.mem_of_mem_erase ht, Finset.mem_of_mem_erase hf⟩⟩

/-- Insert `l` into `m` when `l.negate ∉ m.lits`. -/
@[expose] noncomputable def insertLit (l : Literal V) (m : MLMono V)
    (hneg : l.negate ∉ m.lits) : MLMono V :=
  open Classical in
  ⟨insert l m.lits, fun v ⟨ht, hf⟩ => by
    classical
    rcases Finset.mem_insert.mp ht with ht' | htm <;>
    rcases Finset.mem_insert.mp hf with hf' | hfm
    · cases (congrArg Prod.snd (ht'.trans hf'.symm))
    · have : l = (v, true) := ht'.symm
      subst this
      exact hneg hfm
    · have : l = (v, false) := hf'.symm
      subst this
      exact hneg htm
    · exact m.consistent v ⟨htm, hfm⟩⟩

/-- Union predicate ensuring two monomials contain no contradictory literal pair. -/
@[expose] def Compat (m₁ m₂ : MLMono V) : Prop :=
  ∀ l ∈ m₁.lits, l.negate ∉ m₂.lits

theorem compat_iff_consistent (m₁ m₂ : MLMono V) [DecidableEq V] :
    Compat m₁ m₂ ↔
      ∀ v : V, ¬ ((v, true) ∈ m₁.lits ∪ m₂.lits ∧ (v, false) ∈ m₁.lits ∪ m₂.lits) := by
  constructor
  · intro h v ⟨ht, hf⟩
    rcases Finset.mem_union.mp ht with ht' | ht' <;>
    rcases Finset.mem_union.mp hf with hf' | hf'
    · exact m₁.consistent v ⟨ht', hf'⟩
    · exact h (v, true) ht' hf'
    · exact h (v, false) hf' ht'
    · exact m₂.consistent v ⟨ht', hf'⟩
  · intro h ⟨v, b⟩ hl hneg
    cases b with
    | true => exact h v ⟨Finset.mem_union_left _ hl, Finset.mem_union_right _ hneg⟩
    | false => exact h v ⟨Finset.mem_union_right _ hneg, Finset.mem_union_left _ hl⟩

theorem compat_comm {m₁ m₂ : MLMono V} (h : Compat m₁ m₂) : Compat m₂ m₁ := by
  intro ⟨v, b⟩ hl hneg
  cases b with
  | true => exact h (v, false) hneg hl
  | false => exact h (v, true) hneg hl

/-- Optional product of two `MLMono`s: `none` on conflict (`x · x̄ = 0`), else `some (m₁ ∪ m₂)`. -/
@[expose] noncomputable def mulOpt (m₁ m₂ : MLMono V) : Option (MLMono V) :=
  open Classical in
  if h : Compat m₁ m₂ then
    some ⟨m₁.lits ∪ m₂.lits, (compat_iff_consistent m₁ m₂).mp h⟩
  else
    none

theorem mulOpt_eq_some_iff (m₁ m₂ m : MLMono V) :
    mulOpt m₁ m₂ = some m ↔ Compat m₁ m₂ ∧ ∀ l, l ∈ m.lits ↔ l ∈ m₁.lits ∨ l ∈ m₂.lits := by
  classical
  unfold mulOpt
  split_ifs with h
  · constructor
    · intro heq
      have hm := Option.some.inj heq
      subst hm
      exact ⟨h, fun l => Finset.mem_union⟩
    · rintro ⟨_, hl⟩
      congr 1
      ext l
      simp [hl]
  · constructor
    · intro heq
      cases heq
    · rintro ⟨hc, _⟩
      exact absurd hc h

theorem mulOpt_eq_none_iff (m₁ m₂ : MLMono V) : mulOpt m₁ m₂ = none ↔ ¬ Compat m₁ m₂ := by
  classical
  unfold mulOpt
  split_ifs with h <;> simp [h]

theorem mulOpt_comm (m₁ m₂ : MLMono V) : mulOpt m₁ m₂ = mulOpt m₂ m₁ := by
  cases h : mulOpt m₁ m₂ with
  | none =>
    rw [eq_comm, mulOpt_eq_none_iff]
    exact fun hc => (mulOpt_eq_none_iff m₁ m₂).mp h (compat_comm hc)
  | some m =>
    rw [eq_comm, mulOpt_eq_some_iff]
    obtain ⟨hc, hm⟩ := (mulOpt_eq_some_iff m₁ m₂ m).mp h
    exact ⟨compat_comm hc, fun l => (hm l).trans or_comm⟩

@[simp] theorem one_mulOpt (m : MLMono V) : mulOpt 1 m = some m :=
  (mulOpt_eq_some_iff 1 m m).mpr ⟨fun _ hl => by simp at hl, fun _ => by simp⟩

@[simp] theorem mulOpt_one (m : MLMono V) : mulOpt m 1 = some m := by
  rw [mulOpt_comm, one_mulOpt]

@[simp] theorem mulOpt_self (m : MLMono V) : mulOpt m m = some m :=
  (mulOpt_eq_some_iff m m m).mpr ⟨fun _ hl => not_mem_negate hl, fun _ => by simp⟩

theorem mulOpt_ofLit_negate {l : Literal V} {m : MLMono V} (h : l.negate ∈ m.lits) :
    mulOpt (ofLit l) m = none :=
  (mulOpt_eq_none_iff _ _).mpr fun hc => hc l (Finset.mem_singleton_self l) h

theorem mulOpt_ofLit_eq_some {l : Literal V} {m : MLMono V} (h : l.negate ∉ m.lits) :
    mulOpt (ofLit l) m = some (insertLit l m h) := by
  classical
  refine (mulOpt_eq_some_iff _ _ _).mpr ⟨fun x hx => ?_, fun x => ?_⟩
  · rw [lits_ofLit, Finset.mem_singleton] at hx
    subst hx
    exact h
  · simp [insertLit, ofLit]

theorem mulOpt_ofLit_of_mem {l : Literal V} {m : MLMono V} (hl : l ∈ m.lits) :
    mulOpt (ofLit l) m = some m :=
  (mulOpt_eq_some_iff _ _ _).mpr
    ⟨fun x hx => by
      rw [lits_ofLit, Finset.mem_singleton] at hx
      subst hx
      exact not_mem_negate hl,
     fun x => by
       simp only [lits_ofLit, Finset.mem_singleton]
       exact ⟨Or.inr, fun h => h.elim (· ▸ hl) id⟩⟩

theorem mulOpt_assoc (a b c : MLMono V) :
    Option.bind (mulOpt a b) (fun ab => mulOpt ab c) =
      Option.bind (mulOpt b c) (fun bc => mulOpt a bc) := by
  cases hab : mulOpt a b with
  | none =>
    have hnab := (mulOpt_eq_none_iff a b).mp hab
    cases hbc : mulOpt b c with
    | none => rfl
    | some bc =>
      simp only [Option.bind_none, Option.bind_some]
      rw [eq_comm, mulOpt_eq_none_iff]
      obtain ⟨_, hmem⟩ := (mulOpt_eq_some_iff b c bc).mp hbc
      exact fun hc => hnab fun l hl hneg => hc l hl ((hmem _).mpr (Or.inl hneg))
  | some ab =>
    obtain ⟨habc, habm⟩ := (mulOpt_eq_some_iff a b ab).mp hab
    cases hbc : mulOpt b c with
    | none =>
      have hnbc := (mulOpt_eq_none_iff b c).mp hbc
      simp only [Option.bind_none, Option.bind_some]
      exact (mulOpt_eq_none_iff ab c).mpr fun hc =>
        hnbc fun l hl hneg => hc l ((habm l).mpr (Or.inr hl)) hneg
    | some bc =>
      obtain ⟨hbcc, hbcm⟩ := (mulOpt_eq_some_iff b c bc).mp hbc
      simp only [Option.bind_some]
      by_cases hac : Compat a c
      · have h1 : Compat ab c := fun l hl => ((habm l).mp hl).elim (hac l) (hbcc l)
        have h2 : Compat a bc := fun l hl hneg =>
          ((hbcm _).mp hneg).elim (habc l hl) (hac l hl)
        classical
        have hm : ∀ (x : MLMono V), mulOpt ab c = some x → mulOpt a bc = some x := fun x hx =>
          (mulOpt_eq_some_iff a bc x).mpr
            ⟨h2, fun l => by
              rw [((mulOpt_eq_some_iff ab c x).mp hx).2 l, habm l, hbcm l, or_assoc]⟩
        cases hx : mulOpt ab c with
        | none => exact absurd h1 ((mulOpt_eq_none_iff ab c).mp hx)
        | some x => exact (hm x hx).symm
      · have h1 : mulOpt ab c = none := (mulOpt_eq_none_iff ab c).mpr fun h =>
          hac fun l hl => h l ((habm l).mpr (Or.inl hl))
        have h2 : mulOpt a bc = none := (mulOpt_eq_none_iff a bc).mpr fun h =>
          hac fun l hl hneg => h l hl ((hbcm _).mpr (Or.inr hneg))
        rw [h1, h2]

theorem card_lits_le_card {V : Type*} (s : Finset V) {m : MLMono V}
    (hm : ∀ l ∈ m.lits, l.1 ∈ s) : m.deg ≤ s.card := by
  classical
  have hinj : Set.InjOn Prod.fst (m.lits : Set (Literal V)) := by
    intro ⟨v₁, b₁⟩ h₁ ⟨v₂, b₂⟩ h₂ heq
    simp only at heq
    subst heq
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd ⟨h₂, h₁⟩ (m.consistent v₁)
    · exact absurd ⟨h₁, h₂⟩ (m.consistent v₁)
    · rfl
  have hsub : m.lits.image Prod.fst ⊆ s := fun v hv => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
    exact hm l hl
  rw [deg, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- Rename variables of a multilinear monomial along an injective map `f`. -/
@[expose] noncomputable def mapVars {W : Type*} (f : V → W) (hf : Function.Injective f)
    (m : MLMono V) : MLMono W :=
  open Classical in
  ⟨m.lits.image (fun l => (f l.1, l.2)), fun w ⟨ht, hf'⟩ => by
    classical
    obtain ⟨⟨v₁, b₁⟩, h₁, he₁⟩ := Finset.mem_image.mp ht
    obtain ⟨⟨v₂, b₂⟩, h₂, he₂⟩ := Finset.mem_image.mp hf'
    simp only [Prod.mk.injEq] at he₁ he₂
    rcases he₁ with ⟨he1, rfl⟩
    rcases he₂ with ⟨he2, rfl⟩
    have hv : v₁ = v₂ := hf (he1.trans he2.symm)
    subst hv
    exact m.consistent v₁ ⟨h₁, h₂⟩⟩

@[simp] theorem mem_lits_mapVars {W : Type*} {f : V → W} (hf : Function.Injective f)
    {m : MLMono V} {w : W} {b : Bool} :
    (w, b) ∈ (mapVars f hf m).lits ↔ ∃ v, f v = w ∧ (v, b) ∈ m.lits := by
  classical
  simp only [mapVars, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v, b'⟩, hv, h1, rfl⟩
    exact ⟨v, h1, hv⟩
  · rintro ⟨v, h1, hv⟩
    exact ⟨(v, b), hv, h1, rfl⟩

@[simp] theorem deg_mapVars {W : Type*} {f : V → W} (hf : Function.Injective f) (m : MLMono V) :
    (mapVars f hf m).deg = m.deg := by
  classical
  refine Finset.card_image_of_injective m.lits fun ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h => ?_
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (hf h.1) h.2

private theorem mem_biUnion_option_mp {W : Type*} (p : V → Option W) (f : W → V)
    (hpf : ∀ x w, p x = some w → x = f w) (m : MLMono V) (w : W) (b : Bool)
    (hm : (w, b) ∈ (open Classical in
      m.lits.biUnion fun l => match p l.1 with | some w => {(w, l.2)} | none => ∅)) :
    (f w, b) ∈ m.lits := by
  classical
  obtain ⟨⟨x, b'⟩, h, hm'⟩ := Finset.mem_biUnion.mp hm
  cases hp : p x with
  | none =>
    rw [hp] at hm'
    exact absurd hm' (Finset.notMem_empty _)
  | some w' =>
    rw [hp] at hm'
    rcases (Prod.mk.injEq ..).mp (Finset.mem_singleton.mp hm') with ⟨rfl, rfl⟩
    rwa [hpf x w hp] at h

private theorem consistent_biUnion_option {W : Type*} (p : V → Option W) (f : W → V)
    (hpf : ∀ x w, p x = some w → x = f w) (m : MLMono V) (w : W)
    (h : (w, true) ∈ (open Classical in
        m.lits.biUnion fun l => match p l.1 with | some w => {(w, l.2)} | none => ∅) ∧
      (w, false) ∈ (open Classical in
        m.lits.biUnion fun l => match p l.1 with | some w => {(w, l.2)} | none => ∅)) : False :=
  m.consistent (f w)
    ⟨mem_biUnion_option_mp p f hpf m w true h.1, mem_biUnion_option_mp p f hpf m w false h.2⟩

private theorem mem_biUnion_option {W : Type*} (p : V → Option W) (f : W → V)
    (hpf : ∀ x w, p x = some w → x = f w) (hfp : ∀ w, p (f w) = some w)
    (m : MLMono V) (w : W) (b : Bool) :
    (w, b) ∈ (open Classical in
      m.lits.biUnion fun l => match p l.1 with | some w => {(w, l.2)} | none => ∅) ↔
      (f w, b) ∈ m.lits := by
  classical
  refine ⟨mem_biUnion_option_mp p f hpf m w b, fun h => Finset.mem_biUnion.mpr ⟨(f w, b), h, ?_⟩⟩
  rw [hfp w]
  exact Finset.mem_singleton_self _

/-- Left projection of `MLMono (V₁ ⊕ V₂)`. -/
@[expose] noncomputable def splitLeft {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) : MLMono V₁ :=
  open Classical in
  ⟨m.lits.biUnion fun l => match Sum.getLeft? l.1 with | some w => {(w, l.2)} | none => ∅,
    by
      exact consistent_biUnion_option Sum.getLeft? Sum.inl (fun x _ h => by cases x <;> simp_all)
        m⟩

/-- Right projection of `MLMono (V₁ ⊕ V₂)`. -/
@[expose] noncomputable def splitRight {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) : MLMono V₂ :=
  open Classical in
  ⟨m.lits.biUnion fun l => match Sum.getRight? l.1 with | some w => {(w, l.2)} | none => ∅,
    by
      exact consistent_biUnion_option Sum.getRight? Sum.inr (fun x _ h => by cases x <;> simp_all)
        m⟩

/-- Join disjoint `MLMono V₁` and `MLMono V₂` into `MLMono (V₁ ⊕ V₂)`. -/
@[expose] noncomputable def join {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) :
    MLMono (V₁ ⊕ V₂) :=
  open Classical in
  ⟨(mapVars Sum.inl Sum.inl_injective m₁).lits ∪ (mapVars Sum.inr Sum.inr_injective m₂).lits,
    fun x ⟨ht, hf⟩ => by
      classical
      simp only [Finset.mem_union, mem_lits_mapVars] at ht hf
      cases x with
      | inl v =>
        rcases ht with ⟨v₁, h₁, hm₁⟩ | ⟨_, h, _⟩
        · rcases hf with ⟨v₂, h₂, hm₂⟩ | ⟨_, h, _⟩
          · cases h₁
            cases h₂
            exact m₁.consistent v ⟨hm₁, hm₂⟩
          · cases h
        · cases h
      | inr w =>
        rcases ht with ⟨_, h, _⟩ | ⟨w₁, h₁, hm₁⟩
        · cases h
        · rcases hf with ⟨_, h, _⟩ | ⟨w₂, h₂, hm₂⟩
          · cases h
          · cases h₁
            cases h₂
            exact m₂.consistent w ⟨hm₁, hm₂⟩⟩

@[simp] theorem mem_splitLeft {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) (v : V₁) (b : Bool) :
    (v, b) ∈ (splitLeft m).lits ↔ (Sum.inl v, b) ∈ m.lits :=
  mem_biUnion_option Sum.getLeft? Sum.inl (fun x _ h => by cases x <;> simp_all) (fun _ => rfl)
    m v b

@[simp] theorem mem_splitRight {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) (w : V₂) (b : Bool) :
    (w, b) ∈ (splitRight m).lits ↔ (Sum.inr w, b) ∈ m.lits :=
  mem_biUnion_option Sum.getRight? Sum.inr (fun x _ h => by cases x <;> simp_all) (fun _ => rfl)
    m w b

@[simp] theorem mem_join_inl {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) (v : V₁) (b : Bool) :
    (Sum.inl v, b) ∈ (join m₁ m₂).lits ↔ (v, b) ∈ m₁.lits := by
  classical
  simp only [join, Finset.mem_union, mem_lits_mapVars]
  constructor
  · rintro (⟨v', hv, hm⟩ | ⟨w, hw, _⟩)
    · cases hv
      exact hm
    · cases hw
  · intro h
    exact Or.inl ⟨v, rfl, h⟩

@[simp] theorem mem_join_inr {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) (w : V₂) (b : Bool) :
    (Sum.inr w, b) ∈ (join m₁ m₂).lits ↔ (w, b) ∈ m₂.lits := by
  classical
  simp only [join, Finset.mem_union, mem_lits_mapVars]
  constructor
  · rintro (⟨v, hv, _⟩ | ⟨w', hw, hm⟩)
    · cases hv
    · cases hw
      exact hm
  · intro h
    exact Or.inr ⟨w, rfl, h⟩

@[simp] theorem splitLeft_join {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) :
    splitLeft (join m₁ m₂) = m₁ := by
  ext ⟨v, b⟩
  simp

@[simp] theorem splitRight_join {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) :
    splitRight (join m₁ m₂) = m₂ := by
  ext ⟨w, b⟩
  simp

@[simp] theorem join_split {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) :
    join (splitLeft m) (splitRight m) = m := by
  ext ⟨x, b⟩
  cases x <;> simp

@[simp] theorem splitLeft_one {V₁ V₂ : Type*} : splitLeft (1 : MLMono (V₁ ⊕ V₂)) = 1 := by
  ext ⟨v, b⟩
  simp

@[simp] theorem splitRight_one {V₁ V₂ : Type*} : splitRight (1 : MLMono (V₁ ⊕ V₂)) = 1 := by
  ext ⟨w, b⟩
  simp

@[simp] theorem splitLeft_mapVars_inl {V₁ V₂ : Type*} (m : MLMono V₁) :
    splitLeft (mapVars (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective m) = m := by
  ext ⟨v, b⟩
  simp

@[simp] theorem splitRight_mapVars_inl {V₁ V₂ : Type*} (m : MLMono V₁) :
    splitRight (mapVars (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective m) = 1 := by
  ext ⟨w, b⟩
  simp

@[simp] theorem splitLeft_mapVars_inr {V₁ V₂ : Type*} (m : MLMono V₂) :
    splitLeft (mapVars (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective m) = 1 := by
  ext ⟨v, b⟩
  simp

@[simp] theorem splitRight_mapVars_inr {V₁ V₂ : Type*} (m : MLMono V₂) :
    splitRight (mapVars (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective m) = m := by
  ext ⟨w, b⟩
  simp

theorem deg_join {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) :
    (join m₁ m₂).deg = m₁.deg + m₂.deg := by
  classical
  have hdisj : Disjoint (mapVars (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective m₁).lits
      (mapVars Sum.inr Sum.inr_injective m₂).lits := by
    rw [Finset.disjoint_left]
    intro ⟨x, b⟩ h₁ h₂
    rw [mem_lits_mapVars] at h₁ h₂
    obtain ⟨v, hv, _⟩ := h₁
    obtain ⟨w, hw, _⟩ := h₂
    cases hv.trans hw.symm
  change ((mapVars Sum.inl Sum.inl_injective m₁).lits ∪
    (mapVars Sum.inr Sum.inr_injective m₂).lits).card = m₁.deg + m₂.deg
  rw [Finset.card_union_of_disjoint hdisj]
  change (mapVars Sum.inl Sum.inl_injective m₁).deg + (mapVars Sum.inr Sum.inr_injective m₂).deg = _
  rw [deg_mapVars, deg_mapVars]

theorem deg_eq_splitLeft_add_splitRight {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) :
    m.deg = (splitLeft m).deg + (splitRight m).deg := by
  conv_lhs => rw [← join_split m]
  exact deg_join _ _

end MLMono

/-! ### The algebra `MLPoly V K` (`K_ml[X, X̄]`) -/

/-- The multilinearized twin-variable quotient algebra `K_ml[X, X̄]`, packaged as a distinct
type over `MLMono V →₀ K` so its commutative ring instance has zero diamond conflicts. -/
@[ext]
structure MLPoly (V K : Type*) [Semiring K] where
  /-- Coordinate representation in the squarefree non-contradictory basis `MLMono V`. -/
  toFinsupp : MLMono V →₀ K

namespace MLPoly

section SemiringOps

variable {V K : Type*} [CommRing K]

/-- Coefficient of monomial `m` in the multilinear polynomial `p`. -/
@[expose] noncomputable def coeff (p : MLPoly V K) (m : MLMono V) : K := p.toFinsupp m

/-- Support (set of monomials with nonzero coefficient) of `p`. -/
@[expose] noncomputable def support (p : MLPoly V K) : Finset (MLMono V) := p.toFinsupp.support

/-- Single-term multilinear polynomial `c • m`. -/
@[expose] noncomputable def mono (m : MLMono V) (c : K) : MLPoly V K := ⟨Finsupp.single m c⟩

/-- Single literal polynomial `lit l` with coefficient `1`. -/
@[expose] noncomputable def lit (l : Literal V) : MLPoly V K := mono (MLMono.ofLit l) 1

/-- Scaled multilinear product of two monomials `m₁, m₂` (`0` if incompatible). -/
@[expose] noncomputable def mulMono (m₁ m₂ : MLMono V) (c : K) : MLPoly V K :=
  match MLMono.mulOpt m₁ m₂ with
  | some m => mono m c
  | none => ⟨0⟩

private noncomputable def mulVal (p q : MLPoly V K) : MLPoly V K :=
  ⟨p.toFinsupp.sum fun m₁ a => q.toFinsupp.sum fun m₂ b => (mulMono m₁ m₂ (a * b)).toFinsupp⟩

noncomputable instance : AddCommGroup (MLPoly V K) where
  add p q := ⟨p.toFinsupp + q.toFinsupp⟩
  zero := ⟨0⟩
  neg p := ⟨-p.toFinsupp⟩
  sub p q := ⟨p.toFinsupp - q.toFinsupp⟩
  nsmul n p := ⟨n • p.toFinsupp⟩
  zsmul z p := ⟨z • p.toFinsupp⟩
  add_assoc _ _ _ := MLPoly.ext (add_assoc _ _ _)
  zero_add _ := MLPoly.ext (zero_add _)
  add_zero _ := MLPoly.ext (add_zero _)
  neg_add_cancel _ := MLPoly.ext (neg_add_cancel _)
  add_comm _ _ := MLPoly.ext (add_comm _ _)
  sub_eq_add_neg _ _ := MLPoly.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := MLPoly.ext (zero_nsmul _)
  nsmul_succ _ _ := MLPoly.ext (succ_nsmul _ _)
  zsmul_zero' a := MLPoly.ext (SubNegMonoid.zsmul_zero' a.toFinsupp)
  zsmul_succ' n a := MLPoly.ext (SubNegMonoid.zsmul_succ' n a.toFinsupp)
  zsmul_neg' n a := MLPoly.ext (SubNegMonoid.zsmul_neg' n a.toFinsupp)

@[simp] theorem toFinsupp_zero : (0 : MLPoly V K).toFinsupp = 0 := rfl
@[simp] theorem toFinsupp_add (p q : MLPoly V K) :
    (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := rfl
@[simp] theorem toFinsupp_neg (p : MLPoly V K) : (-p).toFinsupp = -p.toFinsupp := rfl
@[simp] theorem toFinsupp_sub (p q : MLPoly V K) :
    (p - q).toFinsupp = p.toFinsupp - q.toFinsupp := rfl
@[simp] theorem toFinsupp_mono (m : MLMono V) (c : K) :
    (mono m c).toFinsupp = Finsupp.single m c := rfl
@[simp] theorem mono_zero (m : MLMono V) : mono m (0 : K) = 0 := MLPoly.ext (by simp)
@[simp] theorem mono_add (m : MLMono V) (a b : K) :
    mono m (a + b) = mono m a + mono m b := MLPoly.ext (Finsupp.single_add _ _ _)

private theorem mulMono_zero (m₁ m₂ : MLMono V) : (mulMono m₁ m₂ (0 : K)).toFinsupp = 0 := by
  unfold mulMono
  cases MLMono.mulOpt m₁ m₂ <;> simp

private theorem mulMono_add (m₁ m₂ : MLMono V) (a b : K) :
    (mulMono m₁ m₂ (a + b)).toFinsupp =
      (mulMono m₁ m₂ a).toFinsupp + (mulMono m₁ m₂ b).toFinsupp := by
  unfold mulMono
  cases MLMono.mulOpt m₁ m₂
  · simp
  · exact Finsupp.single_add _ a b

private theorem toFinsupp_mulVal_mono (m₁ m₂ : MLMono V) (a b : K) :
    mulVal (mono m₁ a) (mono m₂ b) = mulMono m₁ m₂ (a * b) := by
  apply MLPoly.ext
  classical
  simp [mulVal, Finsupp.sum_single_index, mulMono_zero]

private theorem mulVal_zero_left (q : MLPoly V K) : mulVal 0 q = 0 :=
  MLPoly.ext (by simp [mulVal])

private theorem mulVal_zero_right (p : MLPoly V K) : mulVal p 0 = 0 :=
  MLPoly.ext (by simp [mulVal])

private theorem mulVal_add_right (p q₁ q₂ : MLPoly V K) :
    mulVal p (q₁ + q₂) = mulVal p q₁ + mulVal p q₂ := by
  apply MLPoly.ext
  classical
  change p.toFinsupp.sum
    (fun m₁ a => (q₁.toFinsupp + q₂.toFinsupp).sum fun m₂ b => (mulMono m₁ m₂ (a * b)).toFinsupp) =
    p.toFinsupp.sum _ + p.toFinsupp.sum _
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₁ _ => Finsupp.sum_add_index'
    (fun m₂ => by rw [mul_zero, mulMono_zero]) fun m₂ b₁ b₂ => by rw [mul_add, mulMono_add]

private theorem mulVal_comm (p q : MLPoly V K) : mulVal p q = mulVal q p := by
  apply MLPoly.ext
  classical
  change (p.toFinsupp.sum fun m₁ a =>
    q.toFinsupp.sum fun m₂ b => (mulMono m₁ m₂ (a * b)).toFinsupp) =
    (q.toFinsupp.sum fun m₂ b =>
      p.toFinsupp.sum fun m₁ a => (mulMono m₂ m₁ (b * a)).toFinsupp)
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun m₁ _ => Finsupp.sum_congr fun m₂ _ => ?_
  unfold mulMono
  rw [MLMono.mulOpt_comm m₁ m₂, mul_comm]

private theorem mulVal_add_left (p₁ p₂ q : MLPoly V K) :
    mulVal (p₁ + p₂) q = mulVal p₁ q + mulVal p₂ q := by
  rw [mulVal_comm (p₁ + p₂) q, mulVal_add_right, mulVal_comm q p₁, mulVal_comm q p₂]

theorem induction_linear {P : MLPoly V K → Prop} (zero : P 0)
    (add : ∀ p q, P p → P q → P (p + q))
    (single : ∀ m c, P (mono m c)) (p : MLPoly V K) : P p := by
  rcases p with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add f g hf hg => exact add ⟨f⟩ ⟨g⟩ hf hg
  | single m c => exact single m c

private theorem mulVal_one_left (p : MLPoly V K) : mulVal (mono 1 1) p = p := by
  induction p using induction_linear with
  | zero => exact mulVal_zero_right _
  | add p₁ p₂ ih₁ ih₂ => rw [mulVal_add_right, ih₁, ih₂]
  | single m c =>
    rw [toFinsupp_mulVal_mono, one_mul, mulMono, MLMono.one_mulOpt]

private theorem mulVal_assoc (p q r : MLPoly V K) :
    mulVal (mulVal p q) r = mulVal p (mulVal q r) := by
  induction p using induction_linear with
  | zero => simp [mulVal_zero_left]
  | add p₁ p₂ ih₁ ih₂ => simp [mulVal_add_left, ih₁, ih₂]
  | single m₁ a =>
    induction q using induction_linear with
    | zero => simp [mulVal_zero_left, mulVal_zero_right]
    | add q₁ q₂ ih₁ ih₂ => simp [mulVal_add_left, mulVal_add_right, ih₁, ih₂]
    | single m₂ b =>
      induction r using induction_linear with
      | zero => simp [mulVal_zero_right]
      | add r₁ r₂ ih₁ ih₂ => simp [mulVal_add_right, ih₁, ih₂]
      | single m₃ c =>
        rw [toFinsupp_mulVal_mono, toFinsupp_mulVal_mono]
        have hass := MLMono.mulOpt_assoc m₁ m₂ m₃
        unfold mulMono
        cases h12 : MLMono.mulOpt m₁ m₂ <;> cases h23 : MLMono.mulOpt m₂ m₃
        · exact (mulVal_zero_left _).trans (mulVal_zero_right _).symm
        · simp only [h12, h23, Option.bind_none, Option.bind_some] at hass
          rw [show (⟨0⟩ : MLPoly V K) = 0 from rfl, mulVal_zero_left, toFinsupp_mulVal_mono,
            mulMono, ← hass]
          rfl
        · simp only [h12, h23, Option.bind_none, Option.bind_some] at hass
          rw [show (⟨0⟩ : MLPoly V K) = 0 from rfl, mulVal_zero_right, toFinsupp_mulVal_mono,
            mulMono, hass]
          rfl
        · simp only [h12, h23, Option.bind_some] at hass
          rw [toFinsupp_mulVal_mono, toFinsupp_mulVal_mono, mulMono, mulMono, hass, mul_assoc]

noncomputable instance : CommRing (MLPoly V K) where
  mul p q :=
    ⟨p.toFinsupp.sum fun m₁ a => q.toFinsupp.sum fun m₂ b => (mulMono m₁ m₂ (a * b)).toFinsupp⟩
  one := mono 1 1
  left_distrib := by exact mulVal_add_right
  right_distrib := by exact mulVal_add_left
  zero_mul := by exact mulVal_zero_left
  mul_zero := by exact mulVal_zero_right
  mul_assoc := by exact mulVal_assoc
  one_mul := by exact mulVal_one_left
  mul_one p := by exact (mulVal_comm p (mono 1 1)).trans (mulVal_one_left p)
  mul_comm := by exact mulVal_comm
  natCast n := mono 1 (n : K)
  natCast_zero := by simp
  natCast_succ n := MLPoly.ext (by
    change Finsupp.single (1 : MLMono V) (((n + 1 : ℕ) : K)) =
      Finsupp.single 1 (n : K) + Finsupp.single 1 1
    rw [Nat.cast_succ, Finsupp.single_add])
  intCast z := mono 1 (z : K)
  intCast_ofNat n := MLPoly.ext (by
    change Finsupp.single (1 : MLMono V) ((Int.ofNat n : ℤ) : K) = Finsupp.single 1 (n : K)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast])
  intCast_negSucc n := MLPoly.ext (by
    change Finsupp.single (1 : MLMono V) ((Int.negSucc n : ℤ) : K) =
      -(Finsupp.single 1 ((n + 1 : ℕ) : K))
    rw [Int.cast_negSucc, Finsupp.single_neg])

noncomputable instance : Module K (MLPoly V K) where
  smul c p := ⟨c • p.toFinsupp⟩
  one_smul _ := MLPoly.ext (one_smul _ _)
  mul_smul a b p := MLPoly.ext (mul_smul a b p.toFinsupp)
  smul_zero a := MLPoly.ext (smul_zero a)
  smul_add a p q := MLPoly.ext (smul_add a p.toFinsupp q.toFinsupp)
  add_smul a b p := MLPoly.ext (add_smul a b p.toFinsupp)
  zero_smul p := MLPoly.ext (zero_smul K p.toFinsupp)

@[simp] theorem toFinsupp_smul (c : K) (p : MLPoly V K) :
    (c • p).toFinsupp = c • p.toFinsupp := rfl

@[simp] theorem smul_mono (c : K) (m : MLMono V) (a : K) :
    c • mono m a = mono m (c * a) := MLPoly.ext (Finsupp.smul_single c m a)

@[simp] theorem mono_mul_mono (m₁ m₂ : MLMono V) (a b : K) :
    mono m₁ a * mono m₂ b = mulMono m₁ m₂ (a * b) :=
  toFinsupp_mulVal_mono m₁ m₂ a b

private theorem smul_mul_assoc_aux (c : K) (p q : MLPoly V K) : c • (p * q) = (c • p) * q := by
  induction p using induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => rw [add_mul, smul_add, ih₁, ih₂, smul_add, add_mul]
  | single m₁ a =>
    induction q using induction_linear with
    | zero => simp
    | add q₁ q₂ ih₁ ih₂ => rw [mul_add, smul_add, ih₁, ih₂, mul_add]
    | single m₂ b =>
      rw [smul_mono, mono_mul_mono, mono_mul_mono]
      unfold mulMono
      cases MLMono.mulOpt m₁ m₂ with
      | none => exact MLPoly.ext (by simp)
      | some _ => simp [mul_assoc]

noncomputable instance : Algebra K (MLPoly V K) :=
  Algebra.ofModule
    (fun c p q => by exact (smul_mul_assoc_aux c p q).symm)
    (fun c p q => by rw [mul_comm p (c • q), ← smul_mul_assoc_aux, mul_comm])

instance [Nontrivial K] : Nontrivial (MLPoly V K) :=
  ⟨⟨1, 0, fun h => one_ne_zero (by
    have h1 := congrArg (fun p : MLPoly V K => p.toFinsupp 1) h
    have hL : (1 : MLPoly V K).toFinsupp 1 = (1 : K) := by
      change Finsupp.single (1 : MLMono V) (1 : K) 1 = 1
      simp
    have hR : (0 : MLPoly V K).toFinsupp 1 = (0 : K) := rfl
    exact hL.symm.trans (h1.trans hR))⟩⟩

theorem one_eq_mono : (1 : MLPoly V K) = mono 1 1 := rfl
@[simp] theorem algebraMap_eq (c : K) : algebraMap K (MLPoly V K) c = mono 1 c := by
  have : algebraMap K (MLPoly V K) c = c • (1 : MLPoly V K) := Algebra.algebraMap_eq_smul_one c
  rw [this, one_eq_mono, smul_mono, mul_one]

@[simp] theorem coeff_zero (m : MLMono V) : coeff (0 : MLPoly V K) m = 0 := rfl
@[simp] theorem coeff_add (p q : MLPoly V K) (m : MLMono V) :
    coeff (p + q) m = coeff p m + coeff q m := rfl
@[simp] theorem coeff_neg (p : MLPoly V K) (m : MLMono V) : coeff (-p) m = -coeff p m := rfl
@[simp] theorem coeff_sub (p q : MLPoly V K) (m : MLMono V) :
    coeff (p - q) m = coeff p m - coeff q m := rfl
@[simp] theorem coeff_smul (c : K) (p : MLPoly V K) (m : MLMono V) :
    coeff (c • p) m = c * coeff p m := rfl
@[simp] theorem coeff_mono (m m' : MLMono V) (c : K) :
    coeff (mono m c) m' = open Classical in if m = m' then c else 0 := by
  classical
  change Finsupp.single m c m' = _
  simp [Finsupp.single_apply, eq_comm]

@[simp] theorem coeff_one (m : MLMono V) :
    coeff (1 : MLPoly V K) m = open Classical in if (1 : MLMono V) = m then 1 else 0 :=
  coeff_mono 1 m 1

theorem mem_support_iff {p : MLPoly V K} {m : MLMono V} :
    m ∈ p.support ↔ p.coeff m ≠ 0 := Finsupp.mem_support_iff

private theorem toFinsupp_finset_sum {ι : Type*} (s : Finset ι) (g : ι → MLPoly V K) :
    (∑ i ∈ s, g i).toFinsupp = ∑ i ∈ s, (g i).toFinsupp := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem eq_sum_mono (p : MLPoly V K) : p = ∑ m ∈ p.support, mono m (p.coeff m) := by
  apply MLPoly.ext
  rw [toFinsupp_finset_sum]
  exact (Finsupp.sum_single p.toFinsupp).symm

@[simp] theorem lit_mul_self (l : Literal V) : (lit l : MLPoly V K) * lit l = lit l := by
  simp [lit, mulMono, MLMono.mulOpt_self]

@[simp] theorem lit_sq (l : Literal V) : (lit l : MLPoly V K) ^ 2 = lit l := by
  rw [pow_two, lit_mul_self]

@[simp] theorem lit_mul_negate (l : Literal V) : (lit l : MLPoly V K) * lit l.negate = 0 := by
  have h : l.negate ∈ (MLMono.ofLit l.negate).lits := Finset.mem_singleton_self _
  rw [lit, lit, mono_mul_mono, one_mul, mulMono, MLMono.mulOpt_ofLit_negate h]
  rfl

private theorem coeff_lit_mul_mono (l : Literal V) (m₀ m : MLMono V) (c : K) :
    (lit l * mono m₀ c).coeff m =
      open Classical in
      if l ∈ m.lits then (mono m₀ c).coeff m + (mono m₀ c).coeff (m.erase l) else 0 := by
  classical
  rw [lit, mono_mul_mono, one_mul, mulMono]
  by_cases hneg : l.negate ∈ m₀.lits
  · rw [MLMono.mulOpt_ofLit_negate hneg]
    simp only [coeff]
    split_ifs with hlm
    · have hne1 : m₀ ≠ m := fun h => MLMono.not_mem_negate hlm (h ▸ hneg)
      have hne2 : m₀ ≠ m.erase l := fun h => by
        rw [h] at hneg
        exact MLMono.not_mem_negate hlm (Finset.mem_of_mem_erase hneg)
      simp [hne1, hne2]
    · rfl
  · rw [MLMono.mulOpt_ofLit_eq_some hneg]
    by_cases hl : l ∈ m₀.lits
    · have hins : MLMono.insertLit l m₀ hneg = m₀ := by
        ext x
        simp [MLMono.insertLit, Finset.insert_eq_of_mem hl]
      rw [hins]
      by_cases hm : l ∈ m.lits
      · have hne : m₀ ≠ m.erase l := fun h => by
          rw [h] at hl
          exact Finset.notMem_erase l m.lits hl
        simp [coeff_mono, hm, hne]
      · have hne : m₀ ≠ m := fun h => hm (h ▸ hl)
        simp [coeff_mono, hm, hne]
    · by_cases hm : l ∈ m.lits
      · have hne : m₀ ≠ m := fun h => hl (h ▸ hm)
        have hiff : MLMono.insertLit l m₀ hneg = m ↔ m₀ = m.erase l := by
          constructor
          · intro h
            ext x
            simp only [MLMono.erase, Finset.mem_erase]
            have hx := congrArg (fun u => x ∈ u.lits) h
            simp only [MLMono.insertLit, Finset.mem_insert] at hx
            exact ⟨fun hx0 => ⟨fun he => hl (he ▸ hx0), hx.mp (Or.inr hx0)⟩,
              fun ⟨hne', hxm⟩ => (hx.mpr hxm).resolve_left hne'⟩
          · intro h
            subst h
            ext x
            simp [MLMono.insertLit, MLMono.erase, Finset.insert_erase hm]
        simp [coeff_mono, hm, hne, hiff]
      · have hne : MLMono.insertLit l m₀ hneg ≠ m := fun h =>
          hm (h ▸ Finset.mem_insert_self l m₀.lits)
        simp [coeff_mono, hm, hne]

/-- Exact coefficient formula for `lit l * p` at `m`. -/
theorem coeff_lit_mul (l : Literal V) (p : MLPoly V K) (m : MLMono V) :
    (lit l * p).coeff m =
      open Classical in
      if l ∈ m.lits then p.coeff m + p.coeff (m.erase l) else 0 := by
  classical
  induction p using induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ =>
    rw [mul_add, coeff_add, ih₁, ih₂]
    split_ifs <;> simp [add_add_add_comm]
  | single m₀ c => exact coeff_lit_mul_mono l m₀ m c

/-- Total literal degree of `p : MLPoly V K` (`0` for constants / `0`). -/
@[expose] noncomputable def degree (p : MLPoly V K) : ℕ :=
  p.support.sup MLMono.deg

@[simp] theorem degree_zero : degree (0 : MLPoly V K) = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => absurd hm (by simp [support]))

theorem degree_one : degree (1 : MLPoly V K) = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have h1 : m ∈ (Finsupp.single (1 : MLMono V) (1 : K)).support := hm
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
  exact le_rfl

theorem le_degree {p : MLPoly V K} {m : MLMono V} (hm : m ∈ p.support) :
    m.deg ≤ p.degree := Finset.le_sup hm

theorem degree_mono_le (m : MLMono V) (c : K) : degree (mono m c) ≤ m.deg := by
  classical
  refine Finset.sup_le fun m' hm' => ?_
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hm')]

theorem degree_add_le (p q : MLPoly V K) : degree (p + q) ≤ max (degree p) (degree q) := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with hp | hq
  · exact (le_degree hp).trans (le_max_left _ _)
  · exact (le_degree hq).trans (le_max_right _ _)

theorem degree_neg_eq (p : MLPoly V K) : degree (-p) = degree p := by
  simp [degree, support]

theorem degree_sub_le (p q : MLPoly V K) : degree (p - q) ≤ max (degree p) (degree q) := by
  rw [sub_eq_add_neg]
  simpa [degree_neg_eq] using degree_add_le p (-q)

theorem degree_smul_le (c : K) (p : MLPoly V K) : degree (c • p) ≤ degree p :=
  Finset.sup_le fun m hm => le_degree (mem_support_iff.mpr fun h0 =>
    (mem_support_iff.mp hm) (by rw [coeff_smul, h0, mul_zero]))

theorem degree_lit_mul_le (l : Literal V) (p : MLPoly V K) :
    degree (lit l * p) ≤ degree p + 1 := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_lit_mul] at hne
  by_cases hl : l ∈ m.lits
  · simp only [hl, ↓reduceIte] at hne
    by_cases h1 : p.coeff m = 0
    · rw [h1, zero_add] at hne
      have hdeg := le_degree (mem_support_iff.mpr hne)
      change m.lits.card ≤ degree p + 1
      have hc : (m.erase l).lits.card + 1 = m.lits.card := Finset.card_erase_add_one hl
      have : (m.erase l).lits.card ≤ degree p := hdeg
      omega
    · exact (le_degree (mem_support_iff.mpr h1)).trans (Nat.le_succ _)
  · simp [hl] at hne

theorem degree_le_card {p : MLPoly V K} (s : Finset V)
    (hs : ∀ m ∈ p.support, ∀ l ∈ m.lits, l.1 ∈ s) : p.degree ≤ s.card :=
  Finset.sup_le fun m hm => MLMono.card_lits_le_card s (hs m hm)

/-! ### Canonical projection `K[X, X̄] →ₐ[K] K_ml[X, X̄]` -/

/-- Canonical `K`-algebra projection `K[X, X̄] →ₐ[K] K_ml[X, X̄]`. -/
@[expose] noncomputable def toMLPoly : MvPolynomial (Literal V) K →ₐ[K] MLPoly V K :=
  MvPolynomial.aeval lit

@[simp] theorem toMLPoly_X (l : Literal V) :
    toMLPoly (X l : MvPolynomial (Literal V) K) = lit l := MvPolynomial.aeval_X lit l

@[simp] theorem toMLPoly_boolAxiom (l : Literal V) :
    toMLPoly (Algebraic.boolAxiom l : MvPolynomial (Literal V) K) = 0 := by
  simp [Algebraic.boolAxiom, lit_sq]

@[simp] theorem toMLPoly_contradiction (v : V) :
    toMLPoly (X (v, true) * X (v, false) : MvPolynomial (Literal V) K) = 0 := by
  rw [map_mul, toMLPoly_X, toMLPoly_X]
  exact lit_mul_negate (v, true)

/-- Collapse an exponent vector `m : Literal V →₀ ℕ` to its squarefree image `Option (MLMono V)`. -/
@[expose] noncomputable def mlMonoOfFinsupp (m : Literal V →₀ ℕ) : Option (MLMono V) :=
  open Classical in
  if h : ∀ v : V, ¬ ((v, true) ∈ m.support ∧ (v, false) ∈ m.support) then
    some ⟨m.support, h⟩
  else
    none

theorem prod_lit_eq_mlMono (s : Finset (Literal V)) :
    (∏ l ∈ s, (lit l : MLPoly V K)) =
      open Classical in
      if h : ∀ v : V, ¬ ((v, true) ∈ s ∧ (v, false) ∈ s) then
        mono ⟨s, h⟩ 1
      else 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, and_self, not_false_eq_true,
      implies_true, ↓reduceDIte]
    rfl
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, ih]
    split_ifs with hs hinc hinc
    · rw [lit, mono_mul_mono, one_mul, mulMono]
      have hneg : l.negate ∉ s := fun hn => by
        rcases l with ⟨v, b⟩
        cases b with
        | true => exact hinc v ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hn⟩
        | false => exact hinc v ⟨Finset.mem_insert_of_mem hn, Finset.mem_insert_self _ _⟩
      rw [MLMono.mulOpt_ofLit_eq_some (m := ⟨s, hs⟩) hneg]
      rfl
    · rw [lit, mono_mul_mono, one_mul, mulMono]
      have hneg : l.negate ∈ s := by
        by_contra hn
        apply hinc
        intro v ⟨ht, hf⟩
        rcases Finset.mem_insert.mp ht with ht' | htm <;>
        rcases Finset.mem_insert.mp hf with hf' | hfm
        · cases (congrArg Prod.snd (ht'.trans hf'.symm))
        · exact hn (by
            have : l = (v, true) := ht'.symm
            subst this
            exact hfm)
        · exact hn (by
            have : l = (v, false) := hf'.symm
            subst this
            exact htm)
        · exact hs v ⟨htm, hfm⟩
      rw [MLMono.mulOpt_ofLit_negate (m := ⟨s, hs⟩) hneg]
      rfl
    · exfalso
      apply hs
      intro v ⟨ht, hf⟩
      exact hinc v ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_of_mem hf⟩
    · simp

theorem toMLPoly_monomial (m : Literal V →₀ ℕ) (c : K) :
    toMLPoly (MvPolynomial.monomial m c) =
      match mlMonoOfFinsupp m with | some m' => mono m' c | none => 0 := by
  classical
  have hprod : toMLPoly (MvPolynomial.monomial m (1 : K)) =
      match mlMonoOfFinsupp m with | some m' => mono m' (1 : K) | none => 0 := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul, Finsupp.prod,
      map_prod]
    have hpow : ∀ l ∈ m.support, (toMLPoly (X l ^ m l : MvPolynomial (Literal V) K)) = lit l := by
      intro l hl
      rw [map_pow, toMLPoly_X]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hl)
      rw [hk]
      clear hk
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, lit_mul_self]
    rw [Finset.prod_congr rfl hpow, prod_lit_eq_mlMono]
    unfold mlMonoOfFinsupp
    split_ifs <;> rfl
  have hsmul : MvPolynomial.monomial m c = c • MvPolynomial.monomial m (1 : K) := by
    simp [smul_monomial]
  rw [hsmul, map_smul, hprod]
  cases mlMonoOfFinsupp m with
  | none => simp
  | some m' => simp [smul_mono]

theorem exists_mem_support_of_mem_toMLPoly {p : MvPolynomial (Literal V) K} {m' : MLMono V}
    (hm' : m' ∈ (toMLPoly p).support) :
    ∃ m ∈ p.support, mlMonoOfFinsupp m = some m' := by
  classical
  have hsum : (toMLPoly p).toFinsupp =
      ∑ m ∈ p.support, (toMLPoly (MvPolynomial.monomial m (p.coeff m))).toFinsupp := by
    rw [← toFinsupp_finset_sum]
    congr 1
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  have hne : (toMLPoly p).toFinsupp m' ≠ 0 := Finsupp.mem_support_iff.mp hm'
  rw [hsum, sum_apply] at hne
  obtain ⟨m, hm, hmn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [toMLPoly_monomial] at hmn
  cases hopt : mlMonoOfFinsupp m with
  | none => simp [hopt] at hmn
  | some m₀ =>
    rw [hopt] at hmn
    have heq : m₀ = m' := by
      by_contra hne'
      exact hmn (by simp [hne'])
    exact ⟨m, hm, heq ▸ hopt⟩

/-- Degree of `toMLPoly p` is bounded by `p.totalDegree`. -/
theorem degree_toMLPoly_le (p : MvPolynomial (Literal V) K) :
    degree (toMLPoly p) ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, hopt⟩ := exists_mem_support_of_mem_toMLPoly hm'
  unfold mlMonoOfFinsupp at hopt
  split_ifs at hopt with hc
  have hm'eq : m'.lits = m.support := congrArg MLMono.lits (Option.some.inj hopt).symm
  have hcard : m.support.card ≤ m.sum (fun _ e => e) := by
    rw [Finsupp.sum]
    calc m.support.card = ∑ _l ∈ m.support, 1 := by simp
      _ ≤ ∑ l ∈ m.support, m l :=
        Finset.sum_le_sum fun l hl => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)
  exact (show m'.deg = m.support.card from congrArg Finset.card hm'eq) ▸
    hcard.trans (MvPolynomial.le_totalDegree hm)

/-! ### Variable renaming homomorphism `mapVarsHom` -/

private theorem mapVars_one {W : Type*} (f : V → W) (hf : Function.Injective f) :
    MLMono.mapVars f hf 1 = 1 := by
  ext ⟨w, b⟩
  simp [MLMono.mapVars]

private theorem mapVars_mul_mono {W : Type*} (f : V → W) (hf : Function.Injective f)
    (m₁ m₂ : MLMono V) (a b : K) :
    (⟨(mono m₁ a * mono m₂ b).toFinsupp.mapDomain (MLMono.mapVars f hf)⟩ : MLPoly W K) =
      mono (MLMono.mapVars f hf m₁) a * mono (MLMono.mapVars f hf m₂) b := by
  classical
  apply MLPoly.ext
  rw [mono_mul_mono, mono_mul_mono]
  by_cases hc : MLMono.Compat m₁ m₂
  · have hc' : MLMono.Compat (MLMono.mapVars f hf m₁) (MLMono.mapVars f hf m₂) := by
      intro ⟨w, b'⟩ h1 h2
      rw [MLMono.mem_lits_mapVars] at h1
      obtain ⟨v₁, rfl, hm₁⟩ := h1
      have : (f v₁, !b') ∈ (MLMono.mapVars f hf m₂).lits := h2
      rw [MLMono.mem_lits_mapVars] at this
      obtain ⟨v₂, heq, hm₂⟩ := this
      exact hc (v₁, b') hm₁ (hf heq ▸ hm₂)
    cases hm : MLMono.mulOpt m₁ m₂ with
    | none => exact absurd hc ((MLMono.mulOpt_eq_none_iff m₁ m₂).mp hm)
    | some m =>
      have hmw : MLMono.mulOpt (MLMono.mapVars f hf m₁) (MLMono.mapVars f hf m₂) =
          some (MLMono.mapVars f hf m) :=
        (MLMono.mulOpt_eq_some_iff _ _ _).mpr ⟨hc', fun ⟨w, b'⟩ => by
          simp only [MLMono.mem_lits_mapVars]
          have hsub := ((MLMono.mulOpt_eq_some_iff m₁ m₂ m).mp hm).2
          constructor
          · rintro ⟨v, rfl, hv⟩
            exact ((hsub (v, b')).mp hv).imp (fun h => ⟨v, rfl, h⟩) (fun h => ⟨v, rfl, h⟩)
          · rintro (⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩)
            · exact ⟨v, rfl, (hsub _).mpr (Or.inl hv)⟩
            · exact ⟨v, rfl, (hsub _).mpr (Or.inr hv)⟩⟩
      simp [mulMono, hm, hmw, Finsupp.mapDomain_single]
  · have hnc' : ¬ MLMono.Compat (MLMono.mapVars f hf m₁) (MLMono.mapVars f hf m₂) := fun hc' =>
      hc fun ⟨v, b'⟩ h₁ h₂ =>
        hc' (f v, b') ((MLMono.mem_lits_mapVars hf).mpr ⟨v, rfl, h₁⟩)
          ((MLMono.mem_lits_mapVars hf).mpr ⟨v, rfl, h₂⟩)
    rw [mulMono, (MLMono.mulOpt_eq_none_iff m₁ m₂).mpr hc,
      mulMono, (MLMono.mulOpt_eq_none_iff _ _).mpr hnc']
    simp

private theorem map_mul_of_linear {W : Type*} (g : MLPoly V K → MLPoly W K)
    (hg0 : g 0 = 0) (hgadd : ∀ r₁ r₂, g (r₁ + r₂) = g r₁ + g r₂)
    (hgmono : ∀ m₁ m₂ a b, g (mono m₁ a * mono m₂ b) = g (mono m₁ a) * g (mono m₂ b))
    (p q : MLPoly V K) : g (p * q) = g p * g q := by
  induction p using induction_linear with
  | zero => rw [zero_mul, hg0, zero_mul]
  | add p₁ p₂ ih₁ ih₂ => rw [add_mul, hgadd, hgadd, add_mul, ih₁, ih₂]
  | single m₁ a =>
    induction q using induction_linear with
    | zero => rw [mul_zero, hg0, mul_zero]
    | add q₁ q₂ ih₁ ih₂ => rw [mul_add, hgadd, hgadd, mul_add, ih₁, ih₂]
    | single m₂ b => exact hgmono m₁ m₂ a b

private theorem mapVars_mul {W : Type*} (f : V → W) (hf : Function.Injective f)
    (p q : MLPoly V K) :
    (⟨(p * q).toFinsupp.mapDomain (MLMono.mapVars f hf)⟩ : MLPoly W K) =
      ⟨p.toFinsupp.mapDomain (MLMono.mapVars f hf)⟩ *
        ⟨q.toFinsupp.mapDomain (MLMono.mapVars f hf)⟩ :=
  map_mul_of_linear (fun r => ⟨r.toFinsupp.mapDomain (MLMono.mapVars f hf)⟩)
    (MLPoly.ext (by simp))
    (fun _ _ => MLPoly.ext Finsupp.mapDomain_add)
    (fun m₁ m₂ a b => by
      rw [show (⟨(mono m₁ a).toFinsupp.mapDomain (MLMono.mapVars f hf)⟩ : MLPoly W K) =
          mono (MLMono.mapVars f hf m₁) a from MLPoly.ext Finsupp.mapDomain_single,
        show (⟨(mono m₂ b).toFinsupp.mapDomain (MLMono.mapVars f hf)⟩ : MLPoly W K) =
          mono (MLMono.mapVars f hf m₂) b from MLPoly.ext Finsupp.mapDomain_single]
      exact mapVars_mul_mono f hf m₁ m₂ a b)
    p q

/-- Rename `MLPoly V K` along an injective variable map `f : V → W`. -/
@[expose] noncomputable def mapVarsHom {W : Type*} (f : V → W) (hf : Function.Injective f) :
    MLPoly V K →ₐ[K] MLPoly W K where
  toFun p := ⟨p.toFinsupp.mapDomain (MLMono.mapVars f hf)⟩
  map_one' := MLPoly.ext <| by
    change Finsupp.mapDomain (MLMono.mapVars f hf) (Finsupp.single 1 (1 : K)) = Finsupp.single 1 1
    rw [Finsupp.mapDomain_single, mapVars_one]
  map_mul' := by exact mapVars_mul f hf
  map_zero' := MLPoly.ext (by simp)
  map_add' _ _ := MLPoly.ext Finsupp.mapDomain_add
  commutes' c := MLPoly.ext <| by
    change Finsupp.mapDomain (MLMono.mapVars f hf) (algebraMap K (MLPoly V K) c).toFinsupp =
      (algebraMap K (MLPoly W K) c).toFinsupp
    rw [algebraMap_eq, algebraMap_eq, toFinsupp_mono, toFinsupp_mono,
      Finsupp.mapDomain_single, mapVars_one]

@[simp] theorem mapVarsHom_mono {W : Type*} (f : V → W) (hf : Function.Injective f)
    (m : MLMono V) (c : K) :
    mapVarsHom f hf (mono m c) = mono (MLMono.mapVars f hf m) c :=
  MLPoly.ext Finsupp.mapDomain_single

@[simp] theorem mapVarsHom_lit {W : Type*} (f : V → W) (hf : Function.Injective f)
    (l : Literal V) :
    (mapVarsHom f hf (lit l) : MLPoly W K) = lit (f l.1, l.2) := by
  rw [lit, mapVarsHom_mono, lit]
  refine congrArg (fun u => mono u 1) ?_
  rcases l with ⟨v₀, b₀⟩
  ext ⟨w, b⟩
  simp only [MLMono.mem_lits_mapVars, MLMono.lits_ofLit, Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨v, hv, h1, h2⟩ => ⟨by rw [← hv, h1], h2⟩, fun ⟨hw, hb⟩ => ⟨v₀, hw.symm, rfl, hb⟩⟩

theorem degree_mapVarsHom {W : Type*} (f : V → W) (hf : Function.Injective f)
    (p : MLPoly V K) : degree (mapVarsHom f hf p) = degree p := by
  classical
  have hinj : Function.Injective (MLMono.mapVars f hf) := fun m₁ m₂ heq => by
    ext ⟨v, b⟩
    have h := congrArg (fun u => (f v, b) ∈ u.lits) heq
    simp only [MLMono.mem_lits_mapVars] at h
    exact ⟨fun hm => by
        obtain ⟨v', hv', hm'⟩ := h.mp ⟨v, rfl, hm⟩
        exact hf hv' ▸ hm',
      fun hm => by
        obtain ⟨v', hv', hm'⟩ := h.mpr ⟨v, rfl, hm⟩
        exact hf hv' ▸ hm'⟩
  have hmem : ∀ u, u ∈ (mapVarsHom f hf p).support ↔
      ∃ m ∈ p.support, MLMono.mapVars f hf m = u := fun u => by
    constructor
    · intro hu
      exact Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    · rintro ⟨m, hm, rfl⟩
      exact Finsupp.mem_support_iff.mpr <| by
        change (p.toFinsupp.mapDomain (MLMono.mapVars f hf)) (MLMono.mapVars f hf m) ≠ 0
        rw [Finsupp.mapDomain, Finsupp.sum, sum_apply]
        have heq : ∑ a ∈ p.toFinsupp.support,
            (Finsupp.single (MLMono.mapVars f hf a) (p.toFinsupp a)) (MLMono.mapVars f hf m) =
            (Finsupp.single (MLMono.mapVars f hf m) (p.toFinsupp m)) (MLMono.mapVars f hf m) :=
          Finset.sum_eq_single_of_mem m hm fun a _ ha =>
            Finsupp.single_eq_of_ne (fun h => ha (hinj h.symm))
        rw [heq, Finsupp.single_eq_same]
        exact Finsupp.mem_support_iff.mp hm
  refine le_antisymm (Finset.sup_le fun u hu => ?_) (Finset.sup_le fun m hm => ?_)
  · obtain ⟨m, hm, rfl⟩ := (hmem u).mp hu
    rw [MLMono.deg_mapVars]
    exact le_degree hm
  · rw [← MLMono.deg_mapVars hf m]
    exact le_degree ((hmem _).mpr ⟨m, hm, rfl⟩)

/-! ### Explicit `1`-variable isomorphism `K_ml[x, x̄] ≃ₐ[K] K³` -/

private theorem unitMono_ne :
    MLMono.ofLit ((), true) ≠ (1 : MLMono Unit) ∧
      MLMono.ofLit ((), false) ≠ (1 : MLMono Unit) ∧
      MLMono.ofLit ((), true) ≠ MLMono.ofLit ((), false) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun u => ((), true) ∈ u.lits) h
    simp at this
  · have := congrArg (fun u => ((), false) ∈ u.lits) h
    simp at this
  · have := congrArg (fun u => ((), true) ∈ u.lits) h
    simp at this

private theorem unitMono_cases (m : MLMono Unit) :
    m = 1 ∨ m = MLMono.ofLit ((), true) ∨ m = MLMono.ofLit ((), false) := by
  by_cases ht : ((), true) ∈ m.lits <;> by_cases hf : ((), false) ∈ m.lits
  · exact absurd ⟨ht, hf⟩ (m.consistent ())
  · refine Or.inr (Or.inl ?_)
    ext ⟨⟨⟩, b⟩
    cases b <;> simp [ht, hf]
  · refine Or.inr (Or.inr ?_)
    ext ⟨⟨⟩, b⟩
    cases b <;> simp [ht, hf]
  · refine Or.inl ?_
    ext ⟨⟨⟩, b⟩
    cases b <;> simp [ht, hf]

private theorem unitPoly_decomp (r : MLPoly Unit K) :
    r = mono 1 (r.coeff 1) + mono (MLMono.ofLit ((), true)) (r.coeff (MLMono.ofLit ((), true))) +
      mono (MLMono.ofLit ((), false)) (r.coeff (MLMono.ofLit ((), false))) := by
  obtain ⟨hT1, hF1, hTF⟩ := unitMono_ne
  apply MLPoly.ext
  ext m
  change r.coeff m = _
  rcases unitMono_cases m with rfl | rfl | rfl <;>
    simp [hT1, hF1, hTF, hT1.symm, hF1.symm, hTF.symm]

private theorem unitPoly_mul (a₀ a₁ a₂ b₀ b₁ b₂ : K) :
    let mT : MLMono Unit := MLMono.ofLit ((), true)
    let mF : MLMono Unit := MLMono.ofLit ((), false)
    (mono 1 a₀ + mono mT a₁ + mono mF a₂) * (mono 1 b₀ + mono mT b₁ + mono mF b₂) =
      mono 1 (a₀ * b₀) + mono mT (a₀ * b₁ + a₁ * b₀ + a₁ * b₁) +
        mono mF (a₀ * b₂ + a₂ * b₀ + a₂ * b₂) := by
  intro mT mF
  have hmulTF : MLMono.mulOpt mT mF = none :=
    MLMono.mulOpt_ofLit_negate (l := ((), true)) (m := mF) (Finset.mem_singleton_self ((), false))
  have hmulFT : MLMono.mulOpt mF mT = none := (MLMono.mulOpt_comm mF mT).trans hmulTF
  have hmTF : mono mT a₁ * mono mF b₂ = 0 := by
    rw [mono_mul_mono]
    apply MLPoly.ext
    rw [mulMono, hmulTF]
    rfl
  have hmFT : mono mF a₂ * mono mT b₁ = 0 := by
    rw [mono_mul_mono]
    apply MLPoly.ext
    rw [mulMono, hmulFT]
    rfl
  rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, hmTF, hmFT]
  simp only [mono_mul_mono, mulMono, MLMono.one_mulOpt, MLMono.mulOpt_one, MLMono.mulOpt_self,
    mono_add, add_zero]
  abel

private theorem evalThreePoint_map_mul (p q : MLPoly Unit K) :
    (fun i : Fin 3 => match i with
      | 0 => (p * q).coeff 1
      | 1 => (p * q).coeff 1 + (p * q).coeff (MLMono.ofLit ((), true))
      | 2 => (p * q).coeff 1 + (p * q).coeff (MLMono.ofLit ((), false))) =
    (fun i : Fin 3 => match i with
      | 0 => p.coeff 1
      | 1 => p.coeff 1 + p.coeff (MLMono.ofLit ((), true))
      | 2 => p.coeff 1 + p.coeff (MLMono.ofLit ((), false))) *
    (fun i : Fin 3 => match i with
      | 0 => q.coeff 1
      | 1 => q.coeff 1 + q.coeff (MLMono.ofLit ((), true))
      | 2 => q.coeff 1 + q.coeff (MLMono.ofLit ((), false))) := by
  obtain ⟨hT1, hF1, hTF⟩ := unitMono_ne
  have heq : p * q = mono 1 (p.coeff 1 * q.coeff 1) +
      mono (MLMono.ofLit ((), true))
        (p.coeff 1 * q.coeff (MLMono.ofLit ((), true)) +
          p.coeff (MLMono.ofLit ((), true)) * q.coeff 1 +
          p.coeff (MLMono.ofLit ((), true)) * q.coeff (MLMono.ofLit ((), true))) +
      mono (MLMono.ofLit ((), false))
        (p.coeff 1 * q.coeff (MLMono.ofLit ((), false)) +
          p.coeff (MLMono.ofLit ((), false)) * q.coeff 1 +
          p.coeff (MLMono.ofLit ((), false)) * q.coeff (MLMono.ofLit ((), false))) := by
    conv_lhs => rw [unitPoly_decomp p, unitPoly_decomp q]
    exact unitPoly_mul _ _ _ _ _ _
  rw [heq]
  ext i
  fin_cases i <;>
    simp [coeff_mono, hT1, hF1, hTF, hT1.symm, hF1.symm, hTF.symm] <;> ring

private theorem evalThreePoint_left_inv (p : MLPoly Unit K) :
    mono 1 (p.coeff 1) +
      mono (MLMono.ofLit ((), true)) (p.coeff 1 + p.coeff (MLMono.ofLit ((), true)) - p.coeff 1) +
      mono (MLMono.ofLit ((), false))
        (p.coeff 1 + p.coeff (MLMono.ofLit ((), false)) - p.coeff 1) = p := by
  obtain ⟨hT1, hF1, hTF⟩ := unitMono_ne
  apply MLPoly.ext
  ext m
  change (mono 1 (p.coeff 1) +
    mono (MLMono.ofLit ((), true)) (p.coeff 1 + p.coeff (MLMono.ofLit ((), true)) - p.coeff 1) +
    mono (MLMono.ofLit ((), false))
      (p.coeff 1 + p.coeff (MLMono.ofLit ((), false)) - p.coeff 1)).coeff m = p.coeff m
  rcases unitMono_cases m with rfl | rfl | rfl <;>
    simp [hT1, hF1, hTF, hT1.symm, hF1.symm, hTF.symm]

private theorem evalThreePoint_right_inv (v : Fin 3 → K) :
    let q : MLPoly Unit K :=
      mono 1 (v 0) + mono (MLMono.ofLit ((), true)) (v 1 - v 0) +
        mono (MLMono.ofLit ((), false)) (v 2 - v 0)
    (fun i : Fin 3 => match i with
      | 0 => q.coeff 1
      | 1 => q.coeff 1 + q.coeff (MLMono.ofLit ((), true))
      | 2 => q.coeff 1 + q.coeff (MLMono.ofLit ((), false))) = v := by
  obtain ⟨hT1, hF1, hTF⟩ := unitMono_ne
  ext i
  fin_cases i <;> simp [coeff_mono, hT1, hF1, hTF, hT1.symm, hF1.symm, hTF.symm]

/-- Explicit 1-variable `K`-algebra isomorphism `K_ml[x, x̄] ≃ₐ[K] K³` given by evaluation at
`(0, 0), (1, 0), (0, 1)`. -/
@[expose] noncomputable def evalThreePointEquiv : MLPoly Unit K ≃ₐ[K] (Fin 3 → K) where
  toFun p i := match i with
    | 0 => p.coeff 1
    | 1 => p.coeff 1 + p.coeff (MLMono.ofLit ((), true))
    | 2 => p.coeff 1 + p.coeff (MLMono.ofLit ((), false))
  invFun v := mono 1 (v 0) + mono (MLMono.ofLit ((), true)) (v 1 - v 0) +
    mono (MLMono.ofLit ((), false)) (v 2 - v 0)
  left_inv := by exact evalThreePoint_left_inv
  right_inv := by exact evalThreePoint_right_inv
  map_mul' := by exact evalThreePoint_map_mul
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp] theorem evalThreePointEquiv_apply_zero (p : MLPoly Unit K) :
    evalThreePointEquiv p 0 = p.coeff 1 := rfl

@[simp] theorem evalThreePointEquiv_apply_one (p : MLPoly Unit K) :
    evalThreePointEquiv p 1 = p.coeff 1 + p.coeff (MLMono.ofLit ((), true)) := rfl

@[simp] theorem evalThreePointEquiv_apply_two (p : MLPoly Unit K) :
    evalThreePointEquiv p 2 = p.coeff 1 + p.coeff (MLMono.ofLit ((), false)) := rfl

/-! ### Boolean literal restriction `restrict` -/

/-- Drop literal `alive` and annihilate monomials containing `dead = alive.negate`. -/
@[expose] noncomputable def restrictMono (l : Literal V) (val : Bool) (m : MLMono V) :
    Option (MLMono V) :=
  open Classical in
  let alive := if val then l else l.negate
  let dead := alive.negate
  if dead ∈ m.lits then none else some (m.erase alive)

private theorem compat_erase_iff (alive : Literal V) {m₁ m₂ : MLMono V}
    (h1 : alive.negate ∉ m₁.lits) (h2 : alive.negate ∉ m₂.lits) :
    MLMono.Compat m₁ m₂ ↔ MLMono.Compat (m₁.erase alive) (m₂.erase alive) := by
  classical
  have hneg_inj : ∀ a b : Literal V, a.negate = b.negate → a = b := by
    rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
    cases b₁ <;> cases b₂ <;> simp only [Std.Sat.Literal.negate, Prod.mk.injEq, Bool.not_false,
      Bool.not_true, Bool.true_eq_false, Bool.false_eq_true] at h
    · exact Prod.ext h.1 rfl
    · exact h.2.elim
    · exact h.2.elim
    · exact Prod.ext h.1 rfl
  constructor
  · intro hc x hx1 hx2
    exact hc x (Finset.mem_of_mem_erase hx1) (Finset.mem_of_mem_erase hx2)
  · intro hc x hx1 hx2
    by_cases hxa : x = alive
    · subst hxa
      exact h2 hx2
    · by_cases hxd : x = alive.negate
      · subst hxd
        exact h1 hx1
      · refine hc x (Finset.mem_erase.mpr ⟨hxa, hx1⟩) (Finset.mem_erase.mpr ⟨fun he => hxd ?_, hx2⟩)
        exact hneg_inj x alive.negate (he.trans (by simp))

private theorem restrictMono_mulOpt (l : Literal V) (val : Bool) (m₁ m₂ : MLMono V) :
    Option.bind (MLMono.mulOpt m₁ m₂) (restrictMono l val) =
      match restrictMono l val m₁, restrictMono l val m₂ with
      | some a, some b => MLMono.mulOpt a b
      | _, _ => none := by
  classical
  set alive := if val then l else l.negate
  set dead := alive.negate
  by_cases h1 : dead ∈ m₁.lits
  · cases hm : MLMono.mulOpt m₁ m₂ with
    | none => simp [restrictMono, alive, dead, h1]
    | some m =>
      have hdm : dead ∈ m.lits := ((MLMono.mulOpt_eq_some_iff _ _ _).mp hm).2 _ |>.mpr (Or.inl h1)
      simp [restrictMono, alive, dead, h1, hdm]
  · by_cases h2 : dead ∈ m₂.lits
    · cases hm : MLMono.mulOpt m₁ m₂ with
      | none => simp [restrictMono, alive, dead, h1, h2]
      | some m =>
        have hdm : dead ∈ m.lits := ((MLMono.mulOpt_eq_some_iff _ _ _).mp hm).2 _ |>.mpr (Or.inr h2)
        simp [restrictMono, alive, dead, h1, h2, hdm]
    · simp only [restrictMono, alive, dead, h1, h2, ↓reduceIte]
      have hiff := compat_erase_iff alive h1 h2
      cases hm : MLMono.mulOpt m₁ m₂ with
      | none =>
        have hnc : ¬ MLMono.Compat (m₁.erase alive) (m₂.erase alive) :=
          fun hc => (MLMono.mulOpt_eq_none_iff _ _).mp hm (hiff.mpr hc)
        exact ((MLMono.mulOpt_eq_none_iff _ _).mpr hnc).symm
      | some m =>
        obtain ⟨hc, hmem⟩ := (MLMono.mulOpt_eq_some_iff _ _ _).mp hm
        have hdm : dead ∉ m.lits := fun hd => ((hmem _).mp hd).elim h1 h2
        simp only [Option.bind_some]
        have heq : MLMono.mulOpt (m₁.erase alive) (m₂.erase alive) = some (m.erase alive) :=
          (MLMono.mulOpt_eq_some_iff (m₁.erase alive) (m₂.erase alive) (m.erase alive)).mpr
            ⟨hiff.mp hc, fun x => by
              simp only [MLMono.erase, Finset.mem_erase, hmem x]
              exact ⟨fun ⟨hne, h⟩ => h.elim (fun h1 => Or.inl ⟨hne, h1⟩)
                  (fun h2 => Or.inr ⟨hne, h2⟩),
                fun h => h.elim (fun ⟨hne, h1⟩ => ⟨hne, Or.inl h1⟩)
                  (fun ⟨hne, h2⟩ => ⟨hne, Or.inr h2⟩)⟩⟩
        rw [restrictMono]
        simp only [alive, dead, hdm, ↓reduceIte]
        exact heq.symm

private noncomputable def restrictFinsupp (l : Literal V) (val : Bool) (p : MLPoly V K) :
    MLMono V →₀ K :=
  open Classical in
  p.toFinsupp.sum fun m c => match restrictMono l val m with
    | some m' => Finsupp.single m' c
    | none => 0

theorem restrictMono_one (l : Literal V) (val : Bool) :
    restrictMono l val (1 : MLMono V) = some 1 := by
  classical
  simp only [restrictMono, MLMono.lits_one, Finset.notMem_empty, ↓reduceIte]
  refine congrArg some ?_
  ext x
  simp [MLMono.erase]

private theorem restrictFinsupp_mono (l : Literal V) (val : Bool) (m : MLMono V) (c : K) :
    (⟨restrictFinsupp l val (mono m c)⟩ : MLPoly V K) =
      match restrictMono l val m with | some m' => mono m' c | none => 0 := by
  classical
  apply MLPoly.ext
  change (Finsupp.single m c).sum (fun u k => match restrictMono l val u with
    | some m' => Finsupp.single m' k | none => 0) = _
  rw [Finsupp.sum_single_index (by cases restrictMono l val m <;> simp)]
  cases restrictMono l val m <;> rfl

private theorem restrictFinsupp_add (l : Literal V) (val : Bool) (p q : MLPoly V K) :
    restrictFinsupp l val (p + q) = restrictFinsupp l val p + restrictFinsupp l val q := by
  classical
  exact Finsupp.sum_add_index' (fun m => by cases restrictMono l val m <;> simp)
    fun m a b => by cases restrictMono l val m <;> simp [Finsupp.single_add]

private theorem restrictFinsupp_zero (l : Literal V) (val : Bool) :
    (⟨restrictFinsupp l val (0 : MLPoly V K)⟩ : MLPoly V K) = 0 :=
  MLPoly.ext <| by
    change (0 : MLMono V →₀ K).sum (fun m c => match restrictMono l val m with
      | some m' => Finsupp.single m' c | none => 0) = 0
    exact Finsupp.sum_zero_index

private theorem restrict_mul_mono (l : Literal V) (val : Bool) (m₁ m₂ : MLMono V) (a b : K) :
    (⟨restrictFinsupp l val (mono m₁ a * mono m₂ b)⟩ : MLPoly V K) =
      ⟨restrictFinsupp l val (mono m₁ a)⟩ * ⟨restrictFinsupp l val (mono m₂ b)⟩ := by
  let toPoly : Option (MLMono V) → MLPoly V K := fun o =>
    match o with | some m => mono m (a * b) | none => 0
  have hL : (⟨restrictFinsupp l val (mono m₁ a * mono m₂ b)⟩ : MLPoly V K) =
      toPoly ((MLMono.mulOpt m₁ m₂).bind (restrictMono l val)) := by
    rw [mono_mul_mono]
    unfold mulMono
    cases hm : MLMono.mulOpt m₁ m₂ with
    | none => exact restrictFinsupp_zero l val
    | some m => exact restrictFinsupp_mono l val m (a * b)
  have hR : (⟨restrictFinsupp l val (mono m₁ a)⟩ : MLPoly V K) *
      ⟨restrictFinsupp l val (mono m₂ b)⟩ =
      toPoly (match restrictMono l val m₁, restrictMono l val m₂ with
        | some a', some b' => MLMono.mulOpt a' b'
        | _, _ => none) := by
    rw [restrictFinsupp_mono, restrictFinsupp_mono]
    cases restrictMono l val m₁ with
    | none => exact zero_mul _
    | some a' =>
      cases restrictMono l val m₂ with
      | none => exact mul_zero _
      | some b' => exact mono_mul_mono a' b' a b
  exact hL.trans ((congrArg toPoly (restrictMono_mulOpt l val m₁ m₂)).trans hR.symm)

private theorem restrict_mul (l : Literal V) (val : Bool) (p q : MLPoly V K) :
    (⟨restrictFinsupp l val (p * q)⟩ : MLPoly V K) =
      ⟨restrictFinsupp l val p⟩ * ⟨restrictFinsupp l val q⟩ :=
  map_mul_of_linear (fun r => ⟨restrictFinsupp l val r⟩)
    (restrictFinsupp_zero l val)
    (fun r₁ r₂ => MLPoly.ext (restrictFinsupp_add l val r₁ r₂))
    (restrict_mul_mono l val)
    p q

/-- Restrict `MLPoly V K` by assigning literal `l` to `val` (`true ↦ 1`, `false ↦ 0`),
and `l.negate` to `!val`. -/
@[expose] noncomputable def restrict (l : Literal V) (val : Bool) :
    MLPoly V K →ₐ[K] MLPoly V K where
  toFun p :=
    open Classical in
    ⟨p.toFinsupp.sum fun m c => match restrictMono l val m with
      | some m' => Finsupp.single m' c
      | none => 0⟩
  map_one' := by
    change (⟨restrictFinsupp l val (mono 1 1)⟩ : MLPoly V K) = mono 1 1
    rw [restrictFinsupp_mono, restrictMono_one]
  map_mul' := by exact restrict_mul l val
  map_zero' := by exact restrictFinsupp_zero l val
  map_add' p q := by exact MLPoly.ext (restrictFinsupp_add l val p q)
  commutes' c := by
    change (⟨restrictFinsupp l val (algebraMap K (MLPoly V K) c)⟩ : MLPoly V K) =
      algebraMap K (MLPoly V K) c
    rw [algebraMap_eq, restrictFinsupp_mono, restrictMono_one]

@[simp] theorem restrict_mono (l : Literal V) (val : Bool) (m : MLMono V) (c : K) :
    restrict l val (mono m c) =
      match restrictMono l val m with | some m' => mono m' c | none => 0 := by
  exact restrictFinsupp_mono l val m c

@[simp] theorem restrict_lit_self (l : Literal V) (val : Bool) :
    (restrict l val (lit l) : MLPoly V K) = if val then 1 else 0 := by
  classical
  rw [lit, restrict_mono]
  cases val
  · have hm : restrictMono l false (MLMono.ofLit l) = none := by
      simp [restrictMono, MLMono.ofLit]
    rw [hm]
    rfl
  · have hm : restrictMono l true (MLMono.ofLit l) = some 1 := by
      have hne : l.negate ≠ l := by
        rcases l with ⟨v, b⟩
        cases b <;> simp [Std.Sat.Literal.negate]
      simp only [restrictMono, ↓reduceIte, MLMono.lits_ofLit, Finset.mem_singleton, hne]
      refine congrArg some ?_
      ext x
      simp [MLMono.erase]
    rw [hm]
    rfl

@[simp] theorem restrict_lit_negate (l : Literal V) (val : Bool) :
    (restrict l val (lit l.negate) : MLPoly V K) = if val then 0 else 1 := by
  classical
  rw [lit, restrict_mono]
  cases val
  · have hm : restrictMono l false (MLMono.ofLit l.negate) = some 1 := by
      have hnn : l.negate.negate = l := by
        rcases l with ⟨v, b⟩
        cases b <;> rfl
      have hne : l ≠ l.negate := by
        rcases l with ⟨v, b⟩
        cases b <;> simp [Std.Sat.Literal.negate]
      simp only [restrictMono, Bool.false_eq_true, ↓reduceIte, hnn,
        MLMono.lits_ofLit, Finset.mem_singleton, hne]
      refine congrArg some ?_
      ext x
      simp [MLMono.erase]
    rw [hm]
    rfl
  · have hm : restrictMono l true (MLMono.ofLit l.negate) = none := by
      have hm0 : l.negate ∈ (MLMono.ofLit l.negate).lits := Finset.mem_singleton_self _
      change (if l.negate ∈ (MLMono.ofLit l.negate).lits then none else _) = none
      simp only [hm0, ↓reduceIte]
    rw [hm]
    rfl

theorem restrict_lit_of_fst_ne (l l' : Literal V) (h : l'.1 ≠ l.1) (val : Bool) :
    (restrict l val (lit l') : MLPoly V K) = lit l' := by
  classical
  rw [lit, restrict_mono]
  have h1 : (if val then l else l.negate).negate ∉ (MLMono.ofLit l').lits := by
    intro hm
    have heq := congrArg Prod.fst (Finset.mem_singleton.mp hm)
    cases val <;> exact h (by simpa [Std.Sat.Literal.negate] using heq.symm)
  have h2 : (MLMono.ofLit l').erase (if val then l else l.negate) = MLMono.ofLit l' := by
    ext x
    simp only [MLMono.erase, MLMono.lits_ofLit, Finset.mem_erase, Finset.mem_singleton]
    refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
    subst hx
    intro heq
    have hfst := congrArg Prod.fst heq
    cases val <;> exact h (by simpa [Std.Sat.Literal.negate] using hfst)
  have hrm : restrictMono l val (MLMono.ofLit l') = some (MLMono.ofLit l') := by
    change (if (if val then l else l.negate).negate ∈ (MLMono.ofLit l').lits then none
      else some ((MLMono.ofLit l').erase (if val then l else l.negate))) = some (MLMono.ofLit l')
    simp only [h1, ↓reduceIte, h2]
  rw [hrm]

theorem exists_preimage_restrict (l : Literal V) (val : Bool) (p : MLPoly V K)
    {m' : MLMono V} (hm' : m' ∈ (restrict l val p).support) :
    ∃ m ∈ p.support, restrictMono l val m = some m' := by
  classical
  have hne : (restrict l val p).toFinsupp m' ≠ 0 := Finsupp.mem_support_iff.mp hm'
  change (p.toFinsupp.sum fun m c => match restrictMono l val m with
    | some m' => Finsupp.single m' c | none => 0) m' ≠ 0 at hne
  rw [Finsupp.sum, sum_apply] at hne
  obtain ⟨m, hm, hmn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  cases hr : restrictMono l val m with
  | none => simp [hr] at hmn
  | some m₀ =>
    rw [hr] at hmn
    have hmeq : m₀ = m' := by
      by_contra hn
      exact hmn (by simp [hn])
    exact ⟨m, hm, hmeq ▸ hr⟩

theorem degree_restrict_le (l : Literal V) (val : Bool) (p : MLPoly V K) :
    degree (restrict l val p) ≤ degree p := by
  classical
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, hr⟩ := exists_preimage_restrict l val p hm'
  have hm0 : m.erase (if val then l else l.negate) = m' := by
    unfold restrictMono at hr
    by_cases hd : (if val then l else l.negate).negate ∈ m.lits
    · simp [hd] at hr
    · simp only [hd, ↓reduceIte, Option.some.injEq] at hr
      exact hr
  rw [← hm0]
  exact Finset.card_erase_le.trans (le_degree hm)

end SemiringOps

end MLPoly

end Cslib.Logic.PL.PCRML
