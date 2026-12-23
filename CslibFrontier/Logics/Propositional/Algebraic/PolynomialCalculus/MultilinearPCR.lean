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

private theorem lit_negate_negate {V : Type*} (l : Std.Internal.Sat.Literal V) :
    l.negate.negate = l :=
  Prod.ext rfl (Bool.not_not l.2)

@[local simp] private theorem lit_negate_ne {V : Type*} (l : Std.Internal.Sat.Literal V) :
    l.negate ≠ l :=
  fun h => Bool.not_ne_self l.2 (congrArg Prod.snd h)

private theorem consistent_iff_negate {V : Type*} {s : Finset (Literal V)} :
    (∀ v : V, ¬ ((v, true) ∈ s ∧ (v, false) ∈ s)) ↔ ∀ l ∈ s, l.negate ∉ s :=
  ⟨fun h ⟨v, b⟩ => Bool.casesOn b (fun hl hn => h v ⟨hn, hl⟩) (fun hl hn => h v ⟨hl, hn⟩),
   fun h v ⟨ht, hf⟩ => h (v, true) ht hf⟩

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
  ⟨{l}, by
    exact consistent_iff_negate.mpr fun x hx hn => by
      simp only [Finset.mem_singleton] at hx hn
      exact lit_negate_ne l (hx ▸ hn)⟩

@[simp] theorem lits_ofLit (l : Literal V) : (ofLit l).lits = {l} := rfl

@[simp] theorem deg_ofLit (l : Literal V) : (ofLit l).deg = 1 := by simp [deg, ofLit]

theorem not_mem_negate {m : MLMono V} {l : Literal V} (hl : l ∈ m.lits) : l.negate ∉ m.lits :=
  consistent_iff_negate.mp m.consistent l hl

/-- Remove a literal `l` from a monomial `m`. -/
@[expose] noncomputable def erase (m : MLMono V) (l : Literal V) : MLMono V :=
  open Classical in
  ⟨m.lits.erase l, fun v ⟨ht, hf⟩ =>
    m.consistent v ⟨Finset.mem_of_mem_erase ht, Finset.mem_of_mem_erase hf⟩⟩

/-- Insert `l` into `m` when `l.negate ∉ m.lits`. -/
@[expose] noncomputable def insertLit (l : Literal V) (m : MLMono V)
    (hneg : l.negate ∉ m.lits) : MLMono V :=
  open Classical in
  ⟨insert l m.lits, by
    exact consistent_iff_negate.mpr fun x hx hn => by
      classical
      rcases Finset.mem_insert.mp hx with rfl | hxm <;>
        rcases Finset.mem_insert.mp hn with hne | hnm
      · exact lit_negate_ne x hne
      · exact hneg hnm
      · exact hneg
          ((lit_negate_negate x).symm.trans (congrArg Std.Internal.Sat.Literal.negate hne) ▸ hxm)
      · exact not_mem_negate hxm hnm⟩

/-- Union predicate ensuring two monomials contain no contradictory literal pair. -/
@[expose] def Compat (m₁ m₂ : MLMono V) : Prop :=
  ∀ l ∈ m₁.lits, l.negate ∉ m₂.lits

theorem compat_comm {m₁ m₂ : MLMono V} (h : Compat m₁ m₂) : Compat m₂ m₁ := fun l hl hn =>
  h l.negate hn (by simpa using hl)

theorem compat_iff_consistent (m₁ m₂ : MLMono V) [DecidableEq V] :
    Compat m₁ m₂ ↔
      ∀ v : V, ¬ ((v, true) ∈ m₁.lits ∪ m₂.lits ∧ (v, false) ∈ m₁.lits ∪ m₂.lits) :=
  Iff.trans
    ⟨fun h l hl hn => by
      rcases Finset.mem_union.mp hl with hl | hl <;> rcases Finset.mem_union.mp hn with hn | hn <;>
        first | exact not_mem_negate hl hn | exact h l hl hn | exact compat_comm h l hl hn,
     fun h l hl hn => h l (Finset.mem_union_left _ hl) (Finset.mem_union_right _ hn)⟩
    consistent_iff_negate.symm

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
  by_cases h : Compat m₁ m₂ <;> simp [mulOpt, h, MLMono.ext_iff, Finset.ext_iff, eq_comm]

theorem mulOpt_eq_none_iff (m₁ m₂ : MLMono V) : mulOpt m₁ m₂ = none ↔ ¬ Compat m₁ m₂ := by
  classical
  simp [mulOpt]

theorem mulOpt_comm (m₁ m₂ : MLMono V) : mulOpt m₁ m₂ = mulOpt m₂ m₁ :=
  Option.ext fun _ => by
    simp only [mulOpt_eq_some_iff, or_comm,
      show Compat m₁ m₂ ↔ Compat m₂ m₁ from ⟨compat_comm, compat_comm⟩]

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
  exact (mulOpt_eq_some_iff _ _ _).mpr
    ⟨fun x hx => (Finset.mem_singleton.mp hx).symm ▸ h, fun x => by
      simp only [lits_ofLit, Finset.mem_singleton]
      simp [insertLit]⟩

theorem mulOpt_ofLit_of_mem {l : Literal V} {m : MLMono V} (hl : l ∈ m.lits) :
    mulOpt (ofLit l) m = some m :=
  (mulOpt_eq_some_iff _ _ _).mpr ⟨fun _ hx => (Finset.mem_singleton.mp hx).symm ▸ not_mem_negate hl,
    fun _ => by grind [ofLit]⟩

private theorem mulOpt_eq_some_lits [DecidableEq V] (m₁ m₂ m : MLMono V) :
    mulOpt m₁ m₂ = some m ↔ m₁.lits ∪ m₂.lits = m.lits :=
  (mulOpt_eq_some_iff m₁ m₂ m).trans
    ⟨fun ⟨_, h⟩ => Finset.ext fun l => Finset.mem_union.trans (h l).symm,
     fun h => ⟨(compat_iff_consistent m₁ m₂).mpr (h ▸ m.consistent), fun _ => h ▸ Finset.mem_union⟩⟩

theorem mulOpt_assoc (a b c : MLMono V) :
    Option.bind (mulOpt a b) (fun ab => mulOpt ab c) =
      Option.bind (mulOpt b c) (fun bc => mulOpt a bc) := by
  classical
  refine Option.ext fun m => ?_
  simp only [Option.bind_eq_some_iff, mulOpt_eq_some_lits]
  have sub {s} (hs : s ⊆ m.lits) : ∃ u : MLMono V, u.lits = s :=
    ⟨⟨s, fun v ⟨h1, h2⟩ => m.consistent v ⟨hs h1, hs h2⟩⟩, rfl⟩
  exact ⟨fun ⟨_, hab, h⟩ =>
      let ⟨bc, hbc⟩ := sub (h ▸ union_subset_union (hab ▸ subset_union_right) subset_rfl)
      ⟨bc, hbc.symm, by rw [hbc, ← Finset.union_assoc, hab, h]⟩,
    fun ⟨_, hbc, h⟩ =>
      let ⟨ab, hab⟩ := sub (h ▸ union_subset_union subset_rfl (hbc ▸ subset_union_left))
      ⟨ab, hab.symm, by rw [hab, Finset.union_assoc, hbc, h]⟩⟩

theorem card_lits_le_card {V : Type*} (s : Finset V) {m : MLMono V}
    (hm : ∀ l ∈ m.lits, l.1 ∈ s) : m.deg ≤ s.card := by
  classical
  refine (Finset.card_image_of_injOn (f := Prod.fst) fun ⟨_, b₁⟩ h₁ ⟨_, b₂⟩ h₂ heq => by
    cases heq
    cases b₁ <;> cases b₂ <;> grind [m.consistent]).symm.trans_le
    (Finset.card_le_card (Finset.image_subset_iff.mpr hm))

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
    exact m.consistent v₁ ⟨h₁, hf (he1.trans he2.symm) ▸ h₂⟩⟩

@[simp] theorem mem_lits_mapVars {W : Type*} {f : V → W} (hf : Function.Injective f)
    {m : MLMono V} {w : W} {b : Bool} :
    (w, b) ∈ (mapVars f hf m).lits ↔ ∃ v, f v = w ∧ (v, b) ∈ m.lits := by
  classical
  simp [mapVars, Prod.exists, -Bool.exists_bool, and_comm]

@[simp] theorem deg_mapVars {W : Type*} {f : V → W} (hf : Function.Injective f) (m : MLMono V) :
    (mapVars f hf m).deg = m.deg :=
  open Classical in
  Finset.card_image_of_injective m.lits fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Prod.ext (hf (Prod.mk.inj h).1) (Prod.mk.inj h).2

private theorem mapVars_injective {W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (mapVars f hf) := fun _ _ heq =>
  MLMono.ext <| Finset.ext fun ⟨v, b⟩ => by
    simpa only [mem_lits_mapVars, hf.eq_iff, exists_eq_left] using
      iff_of_eq (congrArg (fun u => (f v, b) ∈ u.lits) heq)

private theorem mem_biUnion_option_mp {W : Type*} (p : V → Option W) (f : W → V)
    (hpf : ∀ x w, p x = some w → x = f w) (m : MLMono V) (w : W) (b : Bool)
    (hm : (w, b) ∈ (open Classical in
      m.lits.biUnion fun l => match p l.1 with | some w => {(w, l.2)} | none => ∅)) :
    (f w, b) ∈ m.lits := by
  classical
  obtain ⟨⟨x, _⟩, h, hm'⟩ := Finset.mem_biUnion.mp hm
  cases hp : p x with
  | none => simp only [hp, Finset.notMem_empty] at hm'
  | some w' =>
    simp only [hp, Finset.mem_singleton, Prod.mk.injEq] at hm'
    rcases hm' with ⟨rfl, rfl⟩
    exact hpf x w hp ▸ h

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
  exact ⟨mem_biUnion_option_mp p f hpf m w b,
    fun h => Finset.mem_biUnion.mpr ⟨(f w, b), h, by simp [hfp w]⟩⟩

/-- Left projection of `MLMono (V₁ ⊕ V₂)`. -/
@[expose] noncomputable def splitLeft {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) : MLMono V₁ :=
  open Classical in
  ⟨m.lits.biUnion fun l => match Sum.getLeft? l.1 with | some w => {(w, l.2)} | none => ∅,
    by
      exact consistent_biUnion_option Sum.getLeft? Sum.inl
        (fun x _ h => by cases x <;> simp_all) m⟩

/-- Right projection of `MLMono (V₁ ⊕ V₂)`. -/
@[expose] noncomputable def splitRight {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) : MLMono V₂ :=
  open Classical in
  ⟨m.lits.biUnion fun l => match Sum.getRight? l.1 with | some w => {(w, l.2)} | none => ∅,
    by
      exact consistent_biUnion_option Sum.getRight? Sum.inr
        (fun x _ h => by cases x <;> simp_all) m⟩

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
        rcases ht with ⟨_, h₁, hm₁⟩ | ⟨_, h, _⟩
        · rcases hf with ⟨_, h₂, hm₂⟩ | ⟨_, h, _⟩
          · exact m₁.consistent v ⟨Sum.inl.inj h₁ ▸ hm₁, Sum.inl.inj h₂ ▸ hm₂⟩
          · cases h
        · cases h
      | inr w =>
        rcases ht with ⟨_, h, _⟩ | ⟨_, h₁, hm₁⟩
        · cases h
        · rcases hf with ⟨_, h, _⟩ | ⟨_, h₂, hm₂⟩
          · cases h
          · exact m₂.consistent w ⟨Sum.inr.inj h₁ ▸ hm₁, Sum.inr.inj h₂ ▸ hm₂⟩⟩

@[simp] theorem mem_splitLeft {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) (v : V₁) (b : Bool) :
    (v, b) ∈ (splitLeft m).lits ↔ (Sum.inl v, b) ∈ m.lits :=
  mem_biUnion_option Sum.getLeft? Sum.inl (fun x _ h => by cases x <;> simp_all)
    (fun _ => rfl) m v b

@[simp] theorem mem_splitRight {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) (w : V₂) (b : Bool) :
    (w, b) ∈ (splitRight m).lits ↔ (Sum.inr w, b) ∈ m.lits :=
  mem_biUnion_option Sum.getRight? Sum.inr (fun x _ h => by cases x <;> simp_all)
    (fun _ => rfl) m w b

@[simp] theorem mem_join_inl {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) (v : V₁) (b : Bool) :
    (Sum.inl v, b) ∈ (join m₁ m₂).lits ↔ (v, b) ∈ m₁.lits := by
  classical
  simp [join]

@[simp] theorem mem_join_inr {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) (w : V₂) (b : Bool) :
    (Sum.inr w, b) ∈ (join m₁ m₂).lits ↔ (w, b) ∈ m₂.lits := by
  classical
  simp [join]

@[simp] theorem splitLeft_join {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) :
    splitLeft (join m₁ m₂) = m₁ :=
  MLMono.ext (Finset.ext fun ⟨_, _⟩ => by simp)

@[simp] theorem splitRight_join {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) :
    splitRight (join m₁ m₂) = m₂ :=
  MLMono.ext (Finset.ext fun ⟨_, _⟩ => by simp)

@[simp] theorem join_split {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) :
    join (splitLeft m) (splitRight m) = m :=
  MLMono.ext (Finset.ext fun ⟨x, _⟩ => by cases x <;> simp)

@[simp] theorem splitLeft_one {V₁ V₂ : Type*} : splitLeft (1 : MLMono (V₁ ⊕ V₂)) = 1 :=
  MLMono.ext (Finset.ext fun ⟨_, _⟩ => by simp)

@[simp] theorem splitRight_one {V₁ V₂ : Type*} : splitRight (1 : MLMono (V₁ ⊕ V₂)) = 1 :=
  MLMono.ext (Finset.ext fun ⟨_, _⟩ => by simp)

@[simp] theorem splitLeft_mapVars_inl {V₁ V₂ : Type*} (m : MLMono V₁) :
    splitLeft (mapVars (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective m) = m :=
  MLMono.ext (Finset.ext fun ⟨_, _⟩ => by simp)

@[simp] theorem splitRight_mapVars_inl {V₁ V₂ : Type*} (m : MLMono V₁) :
    splitRight (mapVars (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective m) = 1 :=
  MLMono.ext (Finset.ext fun ⟨_, _⟩ => by simp)

@[simp] theorem splitLeft_mapVars_inr {V₁ V₂ : Type*} (m : MLMono V₂) :
    splitLeft (mapVars (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective m) = 1 :=
  MLMono.ext (Finset.ext fun ⟨_, _⟩ => by simp)

@[simp] theorem splitRight_mapVars_inr {V₁ V₂ : Type*} (m : MLMono V₂) :
    splitRight (mapVars (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective m) = m :=
  MLMono.ext (Finset.ext fun ⟨_, _⟩ => by simp)

theorem deg_join {V₁ V₂ : Type*} (m₁ : MLMono V₁) (m₂ : MLMono V₂) :
    (join m₁ m₂).deg = m₁.deg + m₂.deg := by
  classical
  rw [← deg_mapVars Sum.inl_injective m₁, ← deg_mapVars Sum.inr_injective m₂]
  exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ => by
    grind [mem_lits_mapVars])

theorem deg_eq_splitLeft_add_splitRight {V₁ V₂ : Type*} (m : MLMono (V₁ ⊕ V₂)) :
    m.deg = (splitLeft m).deg + (splitRight m).deg :=
  (congrArg deg (join_split m)).symm.trans (deg_join _ _)

end MLMono

@[local simp] private theorem mem_lits_erase {V : Type*} {m : MLMono V} {l x : Literal V} :
    x ∈ (m.erase l).lits ↔ x ≠ l ∧ x ∈ m.lits := by
  classical
  exact Finset.mem_erase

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

private noncomputable def optMono {W : Type*} (o : Option (MLMono W)) (c : K) : MLPoly W K :=
  match o with | some m => mono m c | none => 0

@[local simp] private theorem optMono_none {W : Type*} (c : K) :
    optMono (W := W) none c = 0 := rfl
@[local simp] private theorem optMono_some {W : Type*} (m : MLMono W) (c : K) :
    optMono (some m) c = mono m c := rfl
@[local simp] private theorem optMono_zero {W : Type*} (o : Option (MLMono W)) :
    optMono o (0 : K) = 0 := by cases o <;> simp
@[local simp] private theorem optMono_add {W : Type*} (o : Option (MLMono W)) (a b : K) :
    optMono o (a + b) = optMono o a + optMono o b := by cases o <;> simp

private theorem mlMono_mk_empty
    (h : ∀ v : V, ¬ ((v, true) ∈ (∅ : Finset (Literal V)) ∧ (v, false) ∈ ∅)) :
    (⟨∅, h⟩ : MLMono V) = 1 := rfl

private theorem mulMono_eq_optMono (m₁ m₂ : MLMono V) (c : K) :
    mulMono m₁ m₂ c = optMono (MLMono.mulOpt m₁ m₂) c := by
  unfold mulMono optMono
  cases MLMono.mulOpt m₁ m₂ <;> rfl

private theorem toFinsupp_mulVal_mono (m₁ m₂ : MLMono V) (a b : K) :
    mulVal (mono m₁ a) (mono m₂ b) = mulMono m₁ m₂ (a * b) :=
  MLPoly.ext (by simp [mulVal, mulMono_eq_optMono, Finsupp.sum_single_index])

private theorem mulVal_zero_left (q : MLPoly V K) : mulVal 0 q = 0 :=
  MLPoly.ext (by simp [mulVal])

private theorem mulVal_zero_right (p : MLPoly V K) : mulVal p 0 = 0 :=
  MLPoly.ext (by simp [mulVal])

private theorem mulVal_add_right (p q₁ q₂ : MLPoly V K) :
    mulVal p (q₁ + q₂) = mulVal p q₁ + mulVal p q₂ :=
  MLPoly.ext <| by
    dsimp only [mulVal, toFinsupp_add]
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ => Finsupp.sum_add_index'
      (fun _ => by simp [mulMono_eq_optMono]) fun _ _ _ => by simp [mul_add, mulMono_eq_optMono]

private theorem mulVal_comm (p q : MLPoly V K) : mulVal p q = mulVal q p :=
  MLPoly.ext <| by
    dsimp only [mulVal]
    rw [Finsupp.sum_comm]
    exact Finsupp.sum_congr fun m₁ _ => Finsupp.sum_congr fun m₂ _ => by
      rw [mulMono_eq_optMono, mulMono_eq_optMono, MLMono.mulOpt_comm m₁ m₂, mul_comm]

private theorem mulVal_add_left (p₁ p₂ q : MLPoly V K) :
    mulVal (p₁ + p₂) q = mulVal p₁ q + mulVal p₂ q := by
  rw [mulVal_comm (p₁ + p₂) q, mulVal_add_right, mulVal_comm q p₁, mulVal_comm q p₂]

theorem induction_linear {P : MLPoly V K → Prop} (zero : P 0)
    (add : ∀ p q, P p → P q → P (p + q))
    (single : ∀ m c, P (mono m c)) (p : MLPoly V K) : P p :=
  Finsupp.induction_linear (motive := fun f => P ⟨f⟩) p.toFinsupp zero (fun _ _ => add _ _) single

private theorem induction_linear₂ {P : MLPoly V K → MLPoly V K → Prop}
    (zero_left : ∀ q, P 0 q) (add_left : ∀ p₁ p₂ q, P p₁ q → P p₂ q → P (p₁ + p₂) q)
    (zero_right : ∀ m a, P (mono m a) 0)
    (add_right : ∀ m a q₁ q₂, P (mono m a) q₁ → P (mono m a) q₂ → P (mono m a) (q₁ + q₂))
    (single : ∀ m₁ m₂ a b, P (mono m₁ a) (mono m₂ b)) (p q : MLPoly V K) : P p q :=
  induction_linear (P := (P · q)) (zero_left q) (fun _ _ => add_left _ _ q)
    (fun m₁ a => induction_linear (P := P (mono m₁ a))
      (zero_right m₁ a) (add_right m₁ a) (single m₁ · a ·) q) p

private theorem mulVal_one_left (p : MLPoly V K) : mulVal (mono 1 1) p = p :=
  induction_linear (P := fun p => mulVal (mono 1 1) p = p) (mulVal_zero_right _)
    (fun _ _ ih₁ ih₂ => by rw [mulVal_add_right, ih₁, ih₂])
    (fun _ _ => by rw [toFinsupp_mulVal_mono, one_mul, mulMono, MLMono.one_mulOpt]) p

private theorem mulVal_optMono (o₁ o₂ : Option (MLMono V)) (a b : K) :
    mulVal (optMono o₁ a) (optMono o₂ b) =
      optMono (o₁.bind fun m₁ => o₂.bind fun m₂ => MLMono.mulOpt m₁ m₂) (a * b) := by
  cases o₁ <;> cases o₂ <;> simp [mulVal_zero_left, mulVal_zero_right, toFinsupp_mulVal_mono,
    mulMono_eq_optMono]

private theorem mulVal_assoc (p q r : MLPoly V K) :
    mulVal (mulVal p q) r = mulVal p (mulVal q r) :=
  induction_linear₂ (P := fun p q => mulVal (mulVal p q) r = mulVal p (mulVal q r))
    (fun _ => by simp [mulVal_zero_left]) (fun _ _ _ ih₁ ih₂ => by simp [mulVal_add_left, ih₁, ih₂])
    (fun _ _ => by simp [mulVal_zero_left, mulVal_zero_right])
    (fun _ _ _ _ ih₁ ih₂ => by simp [mulVal_add_left, mulVal_add_right, ih₁, ih₂])
    (fun m₁ m₂ a b => induction_linear (P := fun r => mulVal (mulVal (mono m₁ a) (mono m₂ b)) r =
        mulVal (mono m₁ a) (mulVal (mono m₂ b) r)) (by simp [mulVal_zero_right])
      (fun _ _ ih₁ ih₂ => by simp [mulVal_add_right, ih₁, ih₂]) (fun m₃ c => by
        rw [toFinsupp_mulVal_mono, toFinsupp_mulVal_mono, mulMono_eq_optMono, mulMono_eq_optMono,
          ← optMono_some m₃, ← optMono_some m₁, mulVal_optMono, mulVal_optMono]
        exact congrArg₂ optMono (MLMono.mulOpt_assoc m₁ m₂ m₃) (mul_assoc a b c)) r) p q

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

private theorem map_mul_of_linear {A : Type*} [Ring A] (g : MLPoly V K → A)
    (hg0 : g 0 = 0) (hgadd : ∀ r₁ r₂, g (r₁ + r₂) = g r₁ + g r₂)
    (hgmono : ∀ m₁ m₂ a b, g (mono m₁ a * mono m₂ b) = g (mono m₁ a) * g (mono m₂ b))
    (p q : MLPoly V K) : g (p * q) = g p * g q :=
  induction_linear₂ (P := fun p q => g (p * q) = g p * g q) (fun _ => by simp [hg0])
    (fun _ _ _ ih₁ ih₂ => by simp [add_mul, hgadd, ih₁, ih₂]) (fun _ _ => by simp [hg0])
    (fun _ _ _ _ ih₁ ih₂ => by simp [mul_add, hgadd, ih₁, ih₂]) hgmono p q

private theorem smul_mul_assoc_aux (c : K) (p q : MLPoly V K) : c • (p * q) = (c • p) * q :=
  induction_linear₂ (P := fun p q => c • (p * q) = (c • p) * q)
    (fun _ => by simp) (fun _ _ _ ih₁ ih₂ => by simp [add_mul, ih₁, ih₂])
    (fun _ _ => by simp) (fun _ _ _ _ ih₁ ih₂ => by simp [mul_add, ih₁, ih₂])
    (fun m₁ m₂ _ _ => by
      cases h : MLMono.mulOpt m₁ m₂ <;> simp [mulMono_eq_optMono, h, mul_assoc]) p q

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
    exact hL.symm.trans h1)⟩⟩

theorem one_eq_mono : (1 : MLPoly V K) = mono 1 1 := rfl
@[simp] theorem algebraMap_eq (c : K) : algebraMap K (MLPoly V K) c = mono 1 c := by
  rw [Algebra.algebraMap_eq_smul_one, one_eq_mono, smul_mono, mul_one]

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
  simpa [coeff, mono, eq_comm] using Finsupp.single_apply (a := m) (b := c) (a' := m')

@[simp] theorem coeff_one (m : MLMono V) :
    coeff (1 : MLPoly V K) m = open Classical in if (1 : MLMono V) = m then 1 else 0 :=
  coeff_mono 1 m 1

theorem mem_support_iff {p : MLPoly V K} {m : MLMono V} :
    m ∈ p.support ↔ p.coeff m ≠ 0 := Finsupp.mem_support_iff

private theorem toFinsupp_finset_sum {ι : Type*} (s : Finset ι) (g : ι → MLPoly V K) :
    (∑ i ∈ s, g i).toFinsupp = ∑ i ∈ s, (g i).toFinsupp :=
  map_sum (⟨⟨toFinsupp, rfl⟩, fun _ _ => rfl⟩ : MLPoly V K →+ (MLMono V →₀ K)) g s

theorem eq_sum_mono (p : MLPoly V K) : p = ∑ m ∈ p.support, mono m (p.coeff m) :=
  MLPoly.ext ((Finsupp.sum_single p.toFinsupp).symm.trans (toFinsupp_finset_sum _ _).symm)

@[simp] theorem lit_mul_self (l : Literal V) : (lit l : MLPoly V K) * lit l = lit l := by
  simp [lit, mulMono, MLMono.mulOpt_self]

@[simp] theorem lit_sq (l : Literal V) : (lit l : MLPoly V K) ^ 2 = lit l := by
  rw [pow_two, lit_mul_self]

@[simp] theorem lit_mul_negate (l : Literal V) : (lit l : MLPoly V K) * lit l.negate = 0 := by
  simp [lit, mulMono_eq_optMono,
    MLMono.mulOpt_ofLit_negate (l := l) (m := MLMono.ofLit l.negate) (Finset.mem_singleton_self _)]

/-- Exact coefficient formula for `lit l * p` at `m`. -/
theorem coeff_lit_mul (l : Literal V) (p : MLPoly V K) (m : MLMono V) :
    (lit l * p).coeff m =
      open Classical in
      if l ∈ m.lits then p.coeff m + p.coeff (m.erase l) else 0 := by
  classical
  refine induction_linear
    (P := fun p => (lit l * p).coeff m = if l ∈ m.lits then p.coeff m + p.coeff (m.erase l) else 0)
    (by simp)
    (fun _ _ ih₁ ih₂ => by
      rw [mul_add, coeff_add, ih₁, ih₂]
      split_ifs <;> simp [add_add_add_comm])
    (fun m₀ c => ?_) p
  have hcoeff (o : Option (MLMono V)) : (optMono o c).coeff m = if o = some m then c else 0 := by
    cases o <;> simp [coeff_mono]
  have hiff : insert l m₀.lits = m.lits ↔ l ∈ m.lits ∧ (m₀ = m ∨ m₀ = m.erase l) :=
    ⟨fun h => ⟨h ▸ Finset.mem_insert_self l m₀.lits, (em (l ∈ m₀.lits)).imp
        (fun hl => MLMono.ext ((Finset.insert_eq_of_mem hl).symm.trans h))
        fun hl => MLMono.ext ((Finset.erase_insert hl).symm.trans (congrArg (·.erase l) h))⟩,
     fun ⟨hm, h⟩ => h.elim (·.symm ▸ Finset.insert_eq_of_mem hm) (·.symm ▸ Finset.insert_erase hm)⟩
  simp only [lit, mono_mul_mono, one_mul, mulMono_eq_optMono, hcoeff, coeff_mono,
    MLMono.mulOpt_eq_some_lits, MLMono.lits_ofLit, Finset.singleton_union, hiff]
  by_cases hlm : l ∈ m.lits
  · by_cases h1 : m₀ = m <;>
      simp [hlm, h1, show m ≠ m.erase l from fun h => (mem_lits_erase.mp (h ▸ hlm)).1 rfl]
  · simp [hlm]

/-- Total literal degree of `p : MLPoly V K` (`0` for constants / `0`). -/
@[expose] noncomputable def degree (p : MLPoly V K) : ℕ :=
  p.support.sup MLMono.deg

@[simp] theorem degree_zero : degree (0 : MLPoly V K) = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun _ hm => absurd hm (by simp [support]))

theorem degree_one : degree (1 : MLPoly V K) = 0 :=
  Nat.eq_zero_of_le_zero <| Finset.sup_le fun _ hm =>
    Finset.mem_singleton.mp (Finsupp.support_single_subset hm) ▸ le_rfl

theorem le_degree {p : MLPoly V K} {m : MLMono V} (hm : m ∈ p.support) :
    m.deg ≤ p.degree := Finset.le_sup hm

theorem degree_mono_le (m : MLMono V) (c : K) : degree (mono m c) ≤ m.deg :=
  Finset.sup_le fun _ hm' => (Finset.mem_singleton.mp (Finsupp.support_single_subset hm')) ▸ le_rfl

theorem degree_add_le (p q : MLPoly V K) : degree (p + q) ≤ max (degree p) (degree q) := by
  classical
  exact Finset.sup_le fun _ hm => (Finset.mem_union.mp (Finsupp.support_add hm)).elim
    (fun hp => (le_degree hp).trans (le_max_left _ _))
    fun hq => (le_degree hq).trans (le_max_right _ _)

theorem degree_neg_eq (p : MLPoly V K) : degree (-p) = degree p := by simp [degree, support]

theorem degree_sub_le (p q : MLPoly V K) : degree (p - q) ≤ max (degree p) (degree q) := by
  simpa [sub_eq_add_neg, degree_neg_eq] using degree_add_le p (-q)

theorem degree_smul_le (c : K) (p : MLPoly V K) : degree (c • p) ≤ degree p :=
  Finset.sup_le fun _ hm => le_degree (mem_support_iff.mpr fun h0 =>
    mem_support_iff.mp hm (by simp [h0]))

theorem degree_lit_mul_le (l : Literal V) (p : MLPoly V K) :
    degree (lit l * p) ≤ degree p + 1 := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hne := coeff_lit_mul l p m ▸ mem_support_iff.mp hm
  split_ifs at hne with hl
  · exact (eq_or_ne (p.coeff m) 0).elim
      (fun h1 => (Finset.card_erase_add_one hl).symm.trans_le <|
        Nat.add_le_add_right
          (le_degree (m := m.erase l) (mem_support_iff.mpr (by simpa [h1] using hne))) 1)
      fun h1 => (le_degree (mem_support_iff.mpr h1)).trans (Nat.le_succ _)
  · exact absurd rfl hne

theorem degree_le_card {p : MLPoly V K} (s : Finset V)
    (hs : ∀ m ∈ p.support, ∀ l ∈ m.lits, l.1 ∈ s) : p.degree ≤ s.card :=
  Finset.sup_le fun m hm => MLMono.card_lits_le_card s (hs m hm)

private theorem exists_preimage_finsetSum_opt {α W : Type*} (s : Finset α)
    (f : α → Option (MLMono W)) (c : α → K) {m' : MLMono W}
    (h : (∑ a ∈ s, match f a with | some m => Finsupp.single m (c a) | none => 0) m' ≠ 0) :
    ∃ a ∈ s, f a = some m' := by
  classical
  rw [sum_apply] at h
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  cases hopt : f a with
  | none => simp [hopt] at hne
  | some m₀ => exact ⟨a, ha, (by_contra fun h' => hne (by simp [hopt, h']) : m₀ = m') ▸ hopt⟩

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
  | empty => simp [one_eq_mono, mlMono_mk_empty]
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, ih]
    split_ifs with h1 h2 h2
    · rw [lit, mono_mul_mono, one_mul, mulMono,
        (MLMono.mulOpt_eq_some_lits _ _ ⟨insert l s, h2⟩).mpr (by simp)]
    · rw [lit, mono_mul_mono, one_mul, mulMono_eq_optMono,
        (MLMono.mulOpt_eq_none_iff _ _).mpr fun hc =>
          h2 (by simpa [singleton_union] using
            (MLMono.compat_iff_consistent (MLMono.ofLit l) ⟨s, h1⟩).mp hc), optMono_none]
    · exact absurd (fun v ⟨ht, hf⟩ => h2 v ⟨mem_insert_of_mem ht, mem_insert_of_mem hf⟩) h1
    · exact mul_zero _

theorem toMLPoly_monomial (m : Literal V →₀ ℕ) (c : K) :
    toMLPoly (MvPolynomial.monomial m c) =
      match mlMonoOfFinsupp m with | some m' => mono m' c | none => 0 := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, toMLPoly, MvPolynomial.aeval_C, algebraMap_eq,
    Finsupp.prod, map_prod, Finset.prod_congr rfl fun l hl => by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hl)
      simpa [hk] using
        (show IsIdempotentElem (lit l : MLPoly V K) from lit_mul_self l).pow_succ_eq k,
    prod_lit_eq_mlMono]
  unfold mlMonoOfFinsupp
  split_ifs <;> simp [mulMono_eq_optMono]

theorem exists_mem_support_of_mem_toMLPoly {p : MvPolynomial (Literal V) K} {m' : MLMono V}
    (hm' : m' ∈ (toMLPoly p).support) :
    ∃ m ∈ p.support, mlMonoOfFinsupp m = some m' := by
  classical
  refine exists_preimage_finsetSum_opt p.support mlMonoOfFinsupp p.coeff <|
    (show (toMLPoly p).toFinsupp = ∑ m ∈ p.support,
        match mlMonoOfFinsupp m with | some m₀ => Finsupp.single m₀ (p.coeff m) | none => 0 by
      conv_lhs => rw [MvPolynomial.as_sum p, map_sum, toFinsupp_finset_sum]
      exact Finset.sum_congr rfl fun m _ => by
        rw [toMLPoly_monomial]
        cases mlMonoOfFinsupp m <;> rfl) ▸ Finsupp.mem_support_iff.mp hm'

/-- Degree of `toMLPoly p` is bounded by `p.totalDegree`. -/
theorem degree_toMLPoly_le (p : MvPolynomial (Literal V) K) :
    degree (toMLPoly p) ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun _ hm' => ?_
  obtain ⟨m, hm, hopt⟩ := exists_mem_support_of_mem_toMLPoly hm'
  simp only [mlMonoOfFinsupp] at hopt
  split_ifs at hopt with hc
  exact Option.some.inj hopt ▸ (Finset.card_eq_sum_ones m.support ▸ Finset.sum_le_sum fun _ hl =>
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)).trans (le_totalDegree hm)

/-! ### Variable renaming homomorphism `mapVarsHom` -/

private theorem mapVars_one {W : Type*} (f : V → W) (hf : Function.Injective f) :
    MLMono.mapVars f hf 1 = 1 :=
  MLMono.ext (Finset.ext fun ⟨_, _⟩ => by simp)

private theorem mapVars_mulOpt {W : Type*} (f : V → W) (hf : Function.Injective f)
    (m₁ m₂ : MLMono V) :
    (MLMono.mulOpt m₁ m₂).map (MLMono.mapVars f hf) =
      MLMono.mulOpt (MLMono.mapVars f hf m₁) (MLMono.mapVars f hf m₂) := by
  classical
  refine Option.ext fun mw => by
    simp only [Option.map_eq_some_iff, MLMono.mulOpt_eq_some_lits, MLMono.ext_iff, MLMono.mapVars,
      ← Finset.image_union]
    exact ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨⟨m₁.lits ∪ m₂.lits, fun v ⟨ht, hf'⟩ =>
      mw.consistent (f v) ⟨h ▸ mem_image_of_mem _ ht, h ▸ mem_image_of_mem _ hf'⟩⟩, rfl, h⟩⟩

private theorem mapVars_mul {W : Type*} (f : V → W) (hf : Function.Injective f)
    (p q : MLPoly V K) :
    (⟨(p * q).toFinsupp.mapDomain (MLMono.mapVars f hf)⟩ : MLPoly W K) =
      ⟨p.toFinsupp.mapDomain (MLMono.mapVars f hf)⟩ *
        ⟨q.toFinsupp.mapDomain (MLMono.mapVars f hf)⟩ :=
  map_mul_of_linear (fun r => ⟨r.toFinsupp.mapDomain (MLMono.mapVars f hf)⟩)
    (MLPoly.ext (by simp)) (fun _ _ => MLPoly.ext Finsupp.mapDomain_add) (fun m₁ m₂ a b => by
      simp only [toFinsupp_mono, Finsupp.mapDomain_single]
      change ⟨(mono m₁ a * mono m₂ b).toFinsupp.mapDomain _⟩ = mono _ a * mono _ b
      rw [mono_mul_mono, mono_mul_mono, mulMono_eq_optMono, mulMono_eq_optMono, ← mapVars_mulOpt]
      cases MLMono.mulOpt m₁ m₂ <;> apply MLPoly.ext <;> simp [Finsupp.mapDomain_single]) p q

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
    (mapVarsHom f hf (lit l) : MLPoly W K) = lit (f l.1, l.2) :=
  (mapVarsHom_mono f hf (MLMono.ofLit l) 1).trans <| congrArg (mono · 1) <|
    MLMono.ext <| Finset.ext fun ⟨_, _⟩ => by simp [MLMono.mem_lits_mapVars, Prod.ext_iff, eq_comm]

theorem degree_mapVarsHom {W : Type*} (f : V → W) (hf : Function.Injective f)
    (p : MLPoly V K) : degree (mapVarsHom f hf p) = degree p := by
  classical
  exact le_antisymm
    (Finset.sup_le fun _ hu => let ⟨m, hm, h⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
      h ▸ MLMono.deg_mapVars hf m ▸ le_degree hm)
    (Finset.sup_le fun m hm => MLMono.deg_mapVars hf m ▸ le_degree (Finsupp.mem_support_iff.mpr <|
      (Finsupp.mapDomain_apply_of_injective (MLMono.mapVars_injective hf) p.toFinsupp m).symm ▸
        Finsupp.mem_support_iff.mp hm))

/-! ### Explicit `1`-variable isomorphism `K_ml[x, x̄] ≃ₐ[K] K³` -/

private theorem unitMono_ne :
    MLMono.ofLit ((), true) ≠ (1 : MLMono Unit) ∧
      MLMono.ofLit ((), false) ≠ (1 : MLMono Unit) ∧
      MLMono.ofLit ((), true) ≠ MLMono.ofLit ((), false) :=
  ⟨fun h => absurd (congrArg (fun u => ((), true) ∈ u.lits) h) (by simp),
   fun h => absurd (congrArg (fun u => ((), false) ∈ u.lits) h) (by simp),
   fun h => absurd (congrArg (fun u => ((), true) ∈ u.lits) h) (by simp)⟩

private theorem unitMono_cases (m : MLMono Unit) :
    m = 1 ∨ m = MLMono.ofLit ((), true) ∨ m = MLMono.ofLit ((), false) := by
  by_cases ht : ((), true) ∈ m.lits <;> by_cases hf : ((), false) ∈ m.lits
  · exact absurd ⟨ht, hf⟩ (m.consistent ())
  · exact .inr (.inl (MLMono.ext (Finset.ext fun ⟨⟨⟩, b⟩ => by cases b <;> simp [ht, hf])))
  · exact .inr (.inr (MLMono.ext (Finset.ext fun ⟨⟨⟩, b⟩ => by cases b <;> simp [ht, hf])))
  · exact .inl (MLMono.ext (Finset.ext fun ⟨⟨⟩, b⟩ => by cases b <;> simp [ht, hf]))

private noncomputable def evalThreePointFun (p : MLPoly Unit K) : Fin 3 → K
  | 0 => p.coeff 1
  | 1 => p.coeff 1 + p.coeff (MLMono.ofLit ((), true))
  | 2 => p.coeff 1 + p.coeff (MLMono.ofLit ((), false))

private theorem evalThreePoint_map_mul (p q : MLPoly Unit K) :
    evalThreePointFun (p * q) = evalThreePointFun p * evalThreePointFun q := by
  obtain ⟨hT1, hF1, hTF⟩ := unitMono_ne
  have hnone : MLMono.mulOpt (MLMono.ofLit ((), true)) (MLMono.ofLit ((), false)) = none :=
    MLMono.mulOpt_ofLit_negate (Finset.mem_singleton_self _)
  exact map_mul_of_linear evalThreePointFun
    (funext fun i => by fin_cases i <;> simp [evalThreePointFun])
    (fun _ _ => funext fun i => by fin_cases i <;> simp [evalThreePointFun] <;> ring)
    (fun m₁ m₂ _ _ => funext fun i => by
      rcases unitMono_cases m₁ with rfl | rfl | rfl <;>
        rcases unitMono_cases m₂ with rfl | rfl | rfl <;> fin_cases i <;>
        simp [evalThreePointFun, mulMono_eq_optMono, hnone,
          (MLMono.mulOpt_comm (MLMono.ofLit ((), false)) _).trans hnone,
          hT1, hF1, hTF, hT1.symm, hF1.symm, hTF.symm]) p q

/-- Explicit 1-variable `K`-algebra isomorphism `K_ml[x, x̄] ≃ₐ[K] K³` given by evaluation at
`(0, 0), (1, 0), (0, 1)`. -/
@[expose] noncomputable def evalThreePointEquiv : MLPoly Unit K ≃ₐ[K] (Fin 3 → K) where
  toFun p i := match i with
    | 0 => p.coeff 1
    | 1 => p.coeff 1 + p.coeff (MLMono.ofLit ((), true))
    | 2 => p.coeff 1 + p.coeff (MLMono.ofLit ((), false))
  invFun v := mono 1 (v 0) + mono (MLMono.ofLit ((), true)) (v 1 - v 0) +
    mono (MLMono.ofLit ((), false)) (v 2 - v 0)
  left_inv p := by
    obtain ⟨hT1, hF1, hTF⟩ := unitMono_ne
    apply MLPoly.ext
    ext m
    change (_ : MLPoly Unit K).coeff m = p.coeff m
    rcases unitMono_cases m with rfl | rfl | rfl <;>
      simp [hT1, hF1, hTF, hT1.symm, hF1.symm, hTF.symm]
  right_inv v := by
    obtain ⟨hT1, hF1, hTF⟩ := unitMono_ne
    ext i
    fin_cases i <;> simp [hT1, hF1, hTF, hT1.symm, hF1.symm, hTF.symm]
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

private theorem restrictMono_eq_some_iff (l : Literal V) (val : Bool) (m m' : MLMono V) :
    restrictMono l val m = some m' ↔
      (if val then l else l.negate).negate ∉ m.lits ∧
        m.erase (if val then l else l.negate) = m' := by
  classical
  cases val <;> simp [restrictMono]

private theorem restrictMono_mulOpt (l : Literal V) (val : Bool) (m₁ m₂ : MLMono V) :
    Option.bind (MLMono.mulOpt m₁ m₂) (restrictMono l val) =
      Option.bind (restrictMono l val m₁) fun a =>
        Option.bind (restrictMono l val m₂) fun b => MLMono.mulOpt a b := by
  classical
  set alive := if val then l else l.negate with halive
  refine Option.ext fun m' => by
    simp only [Option.bind_eq_some_iff, MLMono.mulOpt_eq_some_lits, restrictMono_eq_some_iff,
      ← halive]
    have he := Finset.erase_union_distrib (s := m₁.lits) (t := m₂.lits) (a := alive)
    exact ⟨fun ⟨_, hu, hd, h⟩ => ⟨m₁.erase alive, ⟨fun h1 => hd (hu ▸ mem_union_left _ h1), rfl⟩,
        m₂.erase alive, ⟨fun h2 => hd (hu ▸ mem_union_right _ h2), rfl⟩,
        he.symm.trans (hu.symm ▸ congrArg MLMono.lits h)⟩,
      fun ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h⟩ =>
        have hd : alive.negate ∉ m₁.lits ∪ m₂.lits := fun hm => (Finset.mem_union.mp hm).elim h1 h2
        ⟨⟨m₁.lits ∪ m₂.lits, fun v ⟨ht, hf⟩ => m'.consistent v
          ⟨h ▸ he ▸ mem_erase.mpr ⟨fun e => hd (e ▸ hf), ht⟩,
           h ▸ he ▸ mem_erase.mpr ⟨fun e => hd (e ▸ ht), hf⟩⟩⟩, rfl, hd, MLMono.ext (he.trans h)⟩⟩

private noncomputable def restrictFinsupp (l : Literal V) (val : Bool) (p : MLPoly V K) :
    MLMono V →₀ K :=
  p.toFinsupp.sum fun m c => match restrictMono l val m with
    | some m' => Finsupp.single m' c
    | none => 0

theorem restrictMono_one (l : Literal V) (val : Bool) :
    restrictMono l val (1 : MLMono V) = some 1 :=
  (restrictMono_eq_some_iff l val 1 1).mpr ⟨by simp, MLMono.ext (Finset.ext fun _ => by simp)⟩

private theorem restrictFinsupp_mono (l : Literal V) (val : Bool) (m : MLMono V) (c : K) :
    (⟨restrictFinsupp l val (mono m c)⟩ : MLPoly V K) = optMono (restrictMono l val m) c :=
  MLPoly.ext <| by
    rw [restrictFinsupp, toFinsupp_mono,
      Finsupp.sum_single_index (by cases restrictMono l val m <;> simp)]
    cases restrictMono l val m <;> rfl

private theorem restrictFinsupp_add (l : Literal V) (val : Bool) (p q : MLPoly V K) :
    restrictFinsupp l val (p + q) = restrictFinsupp l val p + restrictFinsupp l val q :=
  Finsupp.sum_add_index' (fun m => by cases restrictMono l val m <;> simp)
    fun m _ _ => by cases restrictMono l val m <;> simp [Finsupp.single_add]

private theorem restrictFinsupp_optMono (l : Literal V) (val : Bool) (o : Option (MLMono V))
    (c : K) :
    (⟨restrictFinsupp l val (optMono o c)⟩ : MLPoly V K) =
      optMono (o.bind (restrictMono l val)) c :=
  o.rec (MLPoly.ext (by simp [restrictFinsupp])) (restrictFinsupp_mono l val · c)

private theorem restrict_mul (l : Literal V) (val : Bool) (p q : MLPoly V K) :
    (⟨restrictFinsupp l val (p * q)⟩ : MLPoly V K) =
      ⟨restrictFinsupp l val p⟩ * ⟨restrictFinsupp l val q⟩ :=
  map_mul_of_linear (fun r => ⟨restrictFinsupp l val r⟩) (MLPoly.ext (by simp [restrictFinsupp]))
    (fun _ _ => MLPoly.ext (restrictFinsupp_add l val _ _))
    (fun _ _ _ _ => by
      rw [mono_mul_mono, mulMono_eq_optMono, restrictFinsupp_optMono, restrictFinsupp_mono,
        restrictFinsupp_mono, show optMono _ _ * optMono _ _ = _ from mulVal_optMono ..,
        restrictMono_mulOpt]) p q

/-- Restrict `MLPoly V K` by assigning literal `l` to `val` (`true ↦ 1`, `false ↦ 0`),
and `l.negate` to `!val`. -/
@[expose] noncomputable def restrict (l : Literal V) (val : Bool) :
    MLPoly V K →ₐ[K] MLPoly V K where
  toFun p :=
    ⟨p.toFinsupp.sum fun m c => match restrictMono l val m with
      | some m' => Finsupp.single m' c
      | none => 0⟩
  map_one' := by
    change (⟨restrictFinsupp l val (mono 1 1)⟩ : MLPoly V K) = mono 1 1
    rw [restrictFinsupp_mono, restrictMono_one, optMono_some]
  map_mul' := by exact restrict_mul l val
  map_zero' := MLPoly.ext (by simp)
  map_add' p q := by exact MLPoly.ext (restrictFinsupp_add l val p q)
  commutes' c := by
    change (⟨restrictFinsupp l val (algebraMap K (MLPoly V K) c)⟩ : MLPoly V K) =
      algebraMap K (MLPoly V K) c
    rw [algebraMap_eq, restrictFinsupp_mono, restrictMono_one, optMono_some]

@[simp] theorem restrict_mono (l : Literal V) (val : Bool) (m : MLMono V) (c : K) :
    restrict l val (mono m c) =
      match restrictMono l val m with | some m' => mono m' c | none => 0 :=
  restrictFinsupp_mono l val m c

@[simp] theorem restrict_lit_self (l : Literal V) (val : Bool) :
    (restrict l val (lit l) : MLPoly V K) = if val then 1 else 0 := by
  classical
  cases val <;> simp [lit, restrictMono, MLMono.erase, one_eq_mono, mlMono_mk_empty]

@[simp] theorem restrict_lit_negate (l : Literal V) (val : Bool) :
    (restrict l val (lit l.negate) : MLPoly V K) = if val then 0 else 1 := by
  classical
  cases val <;> simp [lit, restrictMono, MLMono.erase, one_eq_mono, mlMono_mk_empty,
    Ne.symm (lit_negate_ne l)]

theorem restrict_lit_of_fst_ne (l l' : Literal V) (h : l'.1 ≠ l.1) (val : Bool) :
    (restrict l val (lit l') : MLPoly V K) = lit l' := by
  classical
  have hne (b : Bool) : (l.1, b) ≠ l' := fun heq => h (congrArg Prod.fst heq).symm
  cases val <;>
    simp [lit, restrictMono, MLMono.erase, MLMono.ofLit, Std.Internal.Sat.Literal.negate, hne]

theorem exists_preimage_restrict (l : Literal V) (val : Bool) (p : MLPoly V K)
    {m' : MLMono V} (hm' : m' ∈ (restrict l val p).support) :
    ∃ m ∈ p.support, restrictMono l val m = some m' :=
  exists_preimage_finsetSum_opt p.support (restrictMono l val) p.toFinsupp
    (Finsupp.mem_support_iff.mp hm')

theorem degree_restrict_le (l : Literal V) (val : Bool) (p : MLPoly V K) :
    degree (restrict l val p) ≤ degree p :=
  open Classical in
  Finset.sup_le fun _ hm' => let ⟨m, hm, hr⟩ := exists_preimage_restrict l val p hm'
    ((restrictMono_eq_some_iff l val m _).mp hr).2 ▸ Finset.card_erase_le.trans (le_degree hm)

end SemiringOps

end MLPoly

end Cslib.Logic.PL.PCRML
