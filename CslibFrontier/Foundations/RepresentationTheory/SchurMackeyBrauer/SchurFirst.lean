/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RepresentationTheory.Character

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Schur's First Orthogonality, Maschke Splitting, and Complete Irrep Systems

Strictly zero-`Real` and zero-`Complex` character theory and semisimple representation theory of
finite groups over arbitrary algebraically closed fields `K` with `(|G| : K) ≠ 0`, built directly
on Mathlib's `Representation`, `Representation.character`, `Representation.IntertwiningMap`,
`Representation.Equiv`, `Representation.IsIrreducible`, and `Representation.invariants`.

## Main definitions

* `Cslib.RepresentationTheory.CharactersAndMackey.charInner`: finite-group character inner product
  `⟨α, β⟩_G = |G|⁻¹ ∑ g, α g * β g⁻¹`.
* `Cslib.RepresentationTheory.CharactersAndMackey.piGroupRep`: indexed product representation on
  `∀ i : ι, V i`.
* `Cslib.RepresentationTheory.CharactersAndMackey.RepModBundle`,
  `Cslib.RepresentationTheory.CharactersAndMackey.repTensorPowBundle`,
  `Cslib.RepresentationTheory.CharactersAndMackey.repTensorPowSpace`,
  `Cslib.RepresentationTheory.CharactersAndMackey.tensorPowRep`: universe-uniform iterated tensor
  powers `ρ^{\otimes k}` of a representation.
* `Cslib.RepresentationTheory.CharactersAndMackey.CompleteIrrepSystem`: finite complete system of
  pairwise non-isomorphic irreducible representations of `G` on coordinate spaces `Fin (d i) → K`.
* `Cslib.RepresentationTheory.CharactersAndMackey.intertwinerCongrEquiv`,
  `Cslib.RepresentationTheory.CharactersAndMackey.equivProdOfIsCompl`: linear equivalence on
  intertwiner spaces induced by representation equivalences, and product decomposition from
  complementary invariant subrepresentations.

## Main results

* `Cslib.RepresentationTheory.CharactersAndMackey.isIrreducible_iff`,
  `Cslib.RepresentationTheory.CharactersAndMackey.isIrreducible_of_equiv`: submodule
  characterization and equivalence invariance of irreducibility.
* `Cslib.RepresentationTheory.CharactersAndMackey.character_prod`,
  `Cslib.RepresentationTheory.CharactersAndMackey.character_pi`,
  `Cslib.RepresentationTheory.CharactersAndMackey.tensorPowRep_zero_succ_and_character`: character
  identities for product, indexed product, and iterated tensor-power representations.
* `Cslib.RepresentationTheory.CharactersAndMackey.maschke_exists_invariant_compl`,
  `Cslib.RepresentationTheory.CharactersAndMackey.exists_fin_irred_decomposition`: Maschke's
  invariant complement and complete reducibility into coordinate irreducibles whenever
  `(|G| : K) ≠ 0`.
* `Cslib.RepresentationTheory.CharactersAndMackey.schur_matrix_coeff_and_first_orthogonality`:
  Schur's (1905) matrix-coefficient and first character orthogonality relations, including
  `(finrank K V₁ : K) ≠ 0`.
* `Cslib.RepresentationTheory.CharactersAndMackey.exists_completeIrrepSystem`: existence of a finite
  `CompleteIrrepSystem` via Maschke decomposition of the regular representation.

## Implementation notes

* All constructions stay strictly `Real`- and `Complex`-free (`assert_not_exists Real`,
  `assert_not_exists Complex`) so the character theory applies uniformly in characteristic `0` and
  every coprime positive characteristic `p ∤ |G|`.
* `CompleteIrrepSystem` stores each irreducible on `Fin (d i) → K` to keep all representations in a
  uniform universe `u` without extra `ULift` plumbing; `exists_fin_irred_decomposition` establishes
  this coordinate normal form by strong induction on `Module.finrank K V`.
* Shared semisimple infrastructure (`maschke_exists_invariant_compl`, `intertwinerPiEquiv`,
  `intertwinerPiLeftEquiv`, `intertwinerRegEquiv`, `finrank_intertwiningMap_eq_charInner`) is kept
  public for the sibling modules in `SchurMackeyBrauer/`.

## References

* I. Schur, *Neue Begründung der Theorie der Gruppencharaktere*, Sitzungsber. Preuss. Akad.
  Wiss. Berlin (1905)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RepresentationTheory.CharactersAndMackey

open scoped BigOperators

universe u v w

/-! ### Core definitions: character inner product, product representations, and tensor powers -/

/-- The finite-group character inner product `⟨α, β⟩_G = |G|⁻¹ ∑_{g : G} α(g) β(g⁻¹)`. -/
@[expose] noncomputable def charInner {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (α β : G → K) : K :=
  (Fintype.card G : K)⁻¹ * ∑ g : G, α g * β g⁻¹

/-- The indexed product of a family of representations on `∀ i : ι, V i`. -/
@[expose] def piGroupRep {K : Type u} {G : Type v} {ι : Type*} {V : ι → Type*} [Field K]
    [Group G] [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
    (ρ : ∀ i : ι, Representation K G (V i)) : Representation K G (∀ i : ι, V i) where
  toFun g :=
    { toFun := fun f i => ρ i g (f i)
      map_add' := fun f₁ f₂ => funext fun i => map_add (ρ i g) (f₁ i) (f₂ i)
      map_smul' := fun c f => funext fun i => map_smul (ρ i g) c (f i) }
  map_one' := by
    ext f i
    change ρ i 1 (f i) = f i
    rw [map_one]
    rfl
  map_mul' g h := by
    ext f i
    change ρ i (g * h) (f i) = ρ i g (ρ i h (f i))
    rw [map_mul]
    rfl

/-- Bundled `K`-vector space used to define iterated tensor powers uniformly in universe `u`. -/
structure RepModBundle (K : Type u) [Field K] where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- Additive commutative group structure on `carrier`. -/
  addCommGroup : AddCommGroup carrier
  /-- `K`-module structure on `carrier`. -/
  module : Module K carrier

/-- Iterated tensor-power module bundle `V^{\otimes k}` with `V^{\otimes 0} = K`. -/
@[expose] noncomputable def repTensorPowBundle (K : Type u) (V : Type u) [Field K]
    [AddCommGroup V] [Module K V] : ℕ → RepModBundle K
  | 0 => ⟨K, inferInstance, inferInstance⟩
  | k + 1 =>
    let b := repTensorPowBundle K V k
    letI : AddCommGroup b.carrier := b.addCommGroup
    letI : Module K b.carrier := b.module
    ⟨TensorProduct K V b.carrier, inferInstance, inferInstance⟩

/-- Carrier of the `k`-th tensor power `V^{\otimes k}`. -/
@[expose] noncomputable def repTensorPowSpace (K : Type u) (V : Type u) [Field K]
    [AddCommGroup V] [Module K V] (k : ℕ) : Type u :=
  (repTensorPowBundle K V k).carrier

/-- Additive group structure on the `k`-th tensor power `repTensorPowSpace K V k`. -/
noncomputable instance instAddCommGroupRepTensorPowSpace {K : Type u} {V : Type u}
    [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :
    AddCommGroup (repTensorPowSpace K V k) :=
  (repTensorPowBundle K V k).addCommGroup

/-- `K`-module structure on the `k`-th tensor power `repTensorPowSpace K V k`. -/
noncomputable instance instModuleRepTensorPowSpace {K : Type u} {V : Type u}
    [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :
    Module K (repTensorPowSpace K V k) :=
  (repTensorPowBundle K V k).module

instance instFiniteDimensionalRepTensorPowSpace {K : Type u} {V : Type u} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ∀ k : ℕ, FiniteDimensional K (repTensorPowSpace K V k)
  | 0 => inferInstanceAs (FiniteDimensional K K)
  | k + 1 => by
    have : FiniteDimensional K (repTensorPowSpace K V k) :=
      instFiniteDimensionalRepTensorPowSpace k
    exact inferInstanceAs (FiniteDimensional K (TensorProduct K V (repTensorPowSpace K V k)))

/-- The `k`-th tensor-power representation `ρ^{\otimes k}` on `repTensorPowSpace K V k`. -/
noncomputable def tensorPowRep {K : Type u} {G : Type v} {V : Type u} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) :
    ∀ k : ℕ, Representation K G (repTensorPowSpace K V k)
  | 0 => Representation.trivial K G K
  | k + 1 =>
    letI : AddCommGroup (repTensorPowBundle K V k).carrier :=
      (repTensorPowBundle K V k).addCommGroup
    letI : Module K (repTensorPowBundle K V k).carrier :=
      (repTensorPowBundle K V k).module
    Representation.tprod ρ (tensorPowRep ρ k)

/-- A representation `ρ` is irreducible iff `V` is nontrivial and has no proper nonzero
`G`-invariant `K`-submodules. -/
theorem isIrreducible_iff {K : Type u} {G : Type v} {V : Type*} [Field K] [Monoid G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) :
    ρ.IsIrreducible ↔
      Nontrivial V ∧ ∀ W : Submodule K V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := h.bot_ne_top
    have hnt : Nontrivial V := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      apply hbot_ne_top
      ext v
      exact ⟨fun _ => trivial, fun _ => Subsingleton.elim v 0 ▸ Submodule.zero_mem _⟩
    refine ⟨hnt, fun W hW => ?_⟩
    let S : Subrepresentation ρ := ⟨W, fun g _ hw => hW g _ hw⟩
    rcases h.eq_bot_or_eq_top S with hbot | htop
    · left
      exact congrArg Subrepresentation.toSubmodule hbot
    · right
      exact congrArg Subrepresentation.toSubmodule htop
  · rintro ⟨hnt, hsub⟩
    have : Nontrivial (Subrepresentation ρ) :=
      ⟨⟨⊥, ⊤, fun hbot_top => by
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have hmem : v ∈ (⊥ : Subrepresentation ρ) :=
          hbot_top.symm ▸ (trivial : v ∈ (⊤ : Subrepresentation ρ))
        exact hv ((Submodule.mem_bot K).mp hmem)⟩⟩
    exact ⟨fun S => by
      rcases hsub S.toSubmodule (fun g w hw => S.apply_mem_toSubmodule g hw) with hbot | htop
      · left
        exact Subrepresentation.toSubmodule_injective hbot
      · right
        exact Subrepresentation.toSubmodule_injective htop⟩

/-- Irreducibility is preserved along an equivalence of representations. -/
theorem isIrreducible_of_equiv {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Monoid G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (e : ρ₁.Equiv ρ₂) (h₁ : ρ₁.IsIrreducible) : ρ₂.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at h₁ ⊢
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ₁ ρ₂ e.toIntertwiningMap)
    e.toLinearEquiv.bijective).mp h₁

/-- Linear equivalence on intertwining spaces induced by equivalences on domain and codomain. -/
@[expose] def intertwinerCongrEquiv {K : Type u} {G : Type v} {V₁ V₂ W₁ W₂ : Type*}
    [CommSemiring K] [Monoid G]
    [AddCommMonoid V₁] [Module K V₁] [AddCommMonoid V₂] [Module K V₂]
    [AddCommMonoid W₁] [Module K W₁] [AddCommMonoid W₂] [Module K W₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    {σ₁ : Representation K G W₁} {σ₂ : Representation K G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    (ρ₁.IntertwiningMap ρ₂) ≃ₗ[K] (σ₁.IntertwiningMap σ₂) where
  toFun T := (e₂.toIntertwiningMap.comp T).comp e₁.symm.toIntertwiningMap
  invFun S := (e₂.symm.toIntertwiningMap.comp S).comp e₁.toIntertwiningMap
  map_add' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun v => map_add e₂ _ _)
  map_smul' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun v => map_smul e₂ _ _)
  left_inv T := Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    change e₂.symm (e₂ (T (e₁.symm (e₁ v)))) = T v
    rw [e₁.symm_apply_apply, e₂.symm_apply_apply])
  right_inv S := Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    change e₂ (e₂.symm (S (e₁ (e₁.symm v)))) = S v
    rw [e₁.apply_symm_apply, e₂.apply_symm_apply])

/-- Equivalence between a representation and the product of two complementary invariant
subrepresentations. -/
@[expose] noncomputable def equivProdOfIsCompl {K : Type u} {G : Type v} {V : Type*}
    [Ring K] [Monoid G] [AddCommGroup V] [Module K V] (ρ : Representation K G V)
    {W₁ W₂ : Submodule K V} (hW₁ : ∀ g w, w ∈ W₁ → ρ g w ∈ W₁)
    (hW₂ : ∀ g w, w ∈ W₂ → ρ g w ∈ W₂) (hcompl : IsCompl W₁ W₂) :
    ρ.Equiv ((ρ.subrepresentation W₁ hW₁).prod (ρ.subrepresentation W₂ hW₂)) :=
  Representation.Equiv.mk (Submodule.prodEquivOfIsCompl W₁ W₂ hcompl).symm fun g =>
    LinearMap.ext fun v => (Submodule.prodEquivOfIsCompl W₁ W₂ hcompl).injective (by
      have hl := (Submodule.prodEquivOfIsCompl W₁ W₂ hcompl).apply_symm_apply (ρ g v)
      have hp := (Submodule.prodEquivOfIsCompl W₁ W₂ hcompl).apply_symm_apply v
      change (Submodule.prodEquivOfIsCompl W₁ W₂ hcompl)
          ((Submodule.prodEquivOfIsCompl W₁ W₂ hcompl).symm (ρ g v)) =
        ρ g ((Submodule.prodEquivOfIsCompl W₁ W₂ hcompl).symm v).fst.val +
          ρ g ((Submodule.prodEquivOfIsCompl W₁ W₂ hcompl).symm v).snd.val
      rw [hl, ← map_add]
      exact congrArg (ρ g) hp.symm)

/-! ### Representation equivalences, intertwiners, and Maschke decomposition -/

section RepBasics

variable {K : Type u} {G : Type v} {V V₁ V₂ W W₁ W₂ : Type*}
  [Field K] [Group G]
  [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup W] [Module K W]
  [AddCommGroup W₁] [Module K W₁]
  [AddCommGroup W₂] [Module K W₂]

/-- Applying an intertwining map commutes with the group action. -/
theorem intertwiner_map_act {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (T : ρ₁.IntertwiningMap ρ₂) (g : G) (v : V₁) :
    T.toLinearMap (ρ₁ g v) = ρ₂ g (T.toLinearMap v) :=
  LinearMap.congr_fun (T.isIntertwining' g) v

/-- Existence of a representation equivalence is equivalent to an equivariant linear equivalence. -/
theorem nonempty_equiv_iff {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂} :
    Nonempty (ρ₁.Equiv ρ₂) ↔ ∃ e : V₁ ≃ₗ[K] V₂, ∀ (g : G) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v) :=
  ⟨fun ⟨φ⟩ => ⟨φ.toLinearEquiv, fun g v => LinearMap.congr_fun (φ.isIntertwining' g) v⟩,
   fun ⟨e, he⟩ => ⟨Representation.Equiv.mk e fun g => LinearMap.ext (he g)⟩⟩

/-- Isomorphic representations have equal characters. -/
theorem character_eq_of_equiv
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h : Nonempty (ρ₁.Equiv ρ₂)) (g : G) : ρ₁.character g = ρ₂.character g :=
  h.elim fun e => congrFun (Representation.char_iso e) g

/-- The left regular representation of `G` on the function space `G → K`. -/
@[expose] def regRepFun (K : Type u) (G : Type v) [Field K] [Group G] :
    Representation K G (G → K) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    change f (1⁻¹ * x) = f x
    rw [inv_one, one_mul]
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

/-- The subrepresentation of `ρ` on a `G`-invariant submodule `U`. -/
@[expose] def subRep (ρ : Representation K G V)
    (U : Submodule K V) (hU : ∀ g : G, ∀ u ∈ U, ρ g u ∈ U) :
    Representation K G U :=
  ρ.subrepresentation U fun g u hu => hU g u hu

@[implicit_reducible]
private noncomputable def invertible_natCard_of_fintype_ne [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) :
    Invertible (Nat.card G : K) :=
  invertibleOfNonzero (by rwa [Nat.card_eq_fintype_card])

/-- The dimension of the invariant subspace `σ.invariants` equals the average of `σ.character`. -/
theorem finrank_invariants_eq_avg [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [FiniteDimensional K W] (σ : Representation K G W) :
    (Module.finrank K σ.invariants : K) =
      (Fintype.card G : K)⁻¹ * ∑ g : G, σ.character g := by
  let : Invertible (Nat.card G : K) := invertible_natCard_of_fintype_ne hcard
  have h := Representation.card_inv_mul_sum_char_eq_finrank σ
  rw [Nat.card_eq_fintype_card] at h
  exact h.symm

/-- The dimension of `ρ₁.IntertwiningMap ρ₂` equals `charInner ρ₁.character ρ₂.character`. -/
theorem finrank_intertwiningMap_eq_charInner [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) :
    (Module.finrank K (ρ₁.IntertwiningMap ρ₂) : K) =
      charInner ρ₁.character ρ₂.character := by
  let : Invertible (Nat.card G : K) := invertible_natCard_of_fintype_ne hcard
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ₁ ρ₂
  rw [Nat.card_eq_fintype_card] at h
  rw [← h]
  dsimp only [charInner]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  simp only [Equiv.inv_apply, inv_inv, mul_comm]

/-- Intertwining maps between finite-dimensional representations form a finite-dimensional space. -/
theorem finiteDimensional_intertwiningMap [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) :
    FiniteDimensional K (ρ₁.IntertwiningMap ρ₂) :=
  (Representation.invariantsEquivIntertwiningMap ρ₁ ρ₂).finiteDimensional

/-- Schur's lemma: any intertwiner between irreducible representations is zero or bijective. -/
theorem schur_intertwiner_zero_or_bijective
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h₁ : ρ₁.IsIrreducible) (h₂ : ρ₂.IsIrreducible) (T : ρ₁.IntertwiningMap ρ₂) :
    T = 0 ∨ Function.Bijective T.toLinearMap := by
  have := h₁
  have := h₂
  exact (Representation.IsIrreducible.bijective_or_eq_zero T).symm

/-- Over an algebraically closed field, every endomorphism of an irreducible representation
is a scalar multiple of the identity. -/
theorem schur_end_eq_smul_id [IsAlgClosed K] [FiniteDimensional K V]
    {ρ : Representation K G V} (hρ : ρ.IsIrreducible) (T : ρ.IntertwiningMap ρ) :
    ∃ c : K, T.toLinearMap = c • LinearMap.id := by
  have := hρ
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 T
  refine ⟨c, ?_⟩
  rw [← hc]
  rfl

/-- Over an algebraically closed field, `End_G(V)` has dimension `1` for irreducible `V`. -/
theorem finrank_intertwiner_irred_self [IsAlgClosed K] [FiniteDimensional K V]
    {ρ : Representation K G V} (hρ : ρ.IsIrreducible) :
    Module.finrank K (ρ.IntertwiningMap ρ) = 1 := by
  have := hρ
  exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ

/-- **Maschke's complement theorem:** every `G`-invariant submodule admits a `G`-invariant
complement whenever `(|G| : K) ≠ 0`. -/
theorem maschke_exists_invariant_compl [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    (ρ : Representation K G V) (U : Submodule K V) (hU : ∀ g : G, ∀ u ∈ U, ρ g u ∈ U) :
    ∃ U' : Submodule K V, (∀ g : G, ∀ u ∈ U', ρ g u ∈ U') ∧ IsCompl U U' := by
  -- Start from an arbitrary linear projection `π` onto `U` and average its `G`-conjugates.
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  let π : V →ₗ[K] V := U.subtype.comp (Submodule.projectionOnto U C hC)
  have hπ_mem : ∀ v : V, π v ∈ U := fun v => (Submodule.projectionOnto U C hC v).property
  have hπ_fix : ∀ u ∈ U, π u = u := fun u hu => by
    change (Submodule.projectionOnto U C hC u).val = u
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨u, hu⟩)
  let P : V →ₗ[K] V :=
    (Fintype.card G : K)⁻¹ • ∑ g : G, (ρ g).comp (π.comp (ρ g⁻¹))
  have hP_act : ∀ (h : G) (v : V), P (ρ h v) = ρ h (P v) := by
    intro h v
    dsimp only [P]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    change ρ g (π (ρ g⁻¹ (ρ h v))) = ρ h (ρ (h⁻¹ * g) (π (ρ (h⁻¹ * g)⁻¹ v)))
    rw [← mul_apply_eq_comp (ρ h), ← map_mul, mul_inv_cancel_left,
      mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
  have hP_mem : ∀ v : V, P v ∈ U := by
    intro v
    dsimp only [P]
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    exact U.smul_mem _ (U.sum_mem fun g _ => hU g _ (hπ_mem _))
  have hP_fix : ∀ u ∈ U, P u = u := by
    intro u hu
    dsimp only [P]
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ g : G, ((ρ g).comp (π.comp (ρ g⁻¹))) u = u := by
      intro g
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hπ_fix _ (hU g⁻¹ u hu),
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  -- `ker P` is `G`-invariant and complements `U`.
  refine ⟨LinearMap.ker P, fun g v hv => ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [hP_act, hv, map_zero]
  · rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro v hv
      have hvU : v ∈ U := hv.left
      have hvK : v ∈ LinearMap.ker P := hv.right
      rw [LinearMap.mem_ker, hP_fix v hvU] at hvK
      exact hvK
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      have hdecomp : v = P v + (v - P v) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup (hP_mem v) ?_
      rw [LinearMap.mem_ker, map_sub, hP_fix _ (hP_mem v), sub_self]

/-- Linear equivalence transporting `Fin n → K` to `Fin m → K` along `h : n = m`. -/
@[expose] def finCastLinearEquiv (K : Type u) [Field K] {n m : ℕ} (h : n = m) :
    (Fin n → K) ≃ₗ[K] (Fin m → K) where
  toFun f k := f (k.cast h.symm)
  invFun f k := f (k.cast h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun _ => rfl
  right_inv _ := funext fun _ => rfl

private def finCastGroupRep {n m : ℕ} (h : n = m)
    (ρ : Representation K G (Fin n → K)) : Representation K G (Fin m → K) where
  toFun g :=
    ((finCastLinearEquiv K h).toLinearMap).comp
      ((ρ g).comp (finCastLinearEquiv K h).symm.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro f
    funext k
    change ρ 1 (fun i => f (i.cast h)) (k.cast h.symm) = f k
    rw [map_one]
    rfl
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro f
    funext k
    change ρ (g₁ * g₂) (fun i => f (i.cast h)) (k.cast h.symm) =
      ρ g₁ (fun i => ρ g₂ (fun j => f (j.cast h)) (i.cast h |>.cast h.symm)) (k.cast h.symm)
    rw [map_mul]
    rfl

private theorem isIso_finCastGroupRep {n m : ℕ} (h : n = m)
    (ρ : Representation K G (Fin n → K)) :
    Nonempty (ρ.Equiv (finCastGroupRep h ρ)) :=
  ⟨Representation.Equiv.mk (finCastLinearEquiv K h) fun _ => LinearMap.ext fun _ => rfl⟩

/-- Every finite-dimensional representation over a field with `(|G| : K) ≠ 0` decomposes as a
finite indexed product of irreducible representations on coordinate spaces `Fin (d j) → K`. -/
theorem exists_fin_irred_decomposition [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) :
    ∀ (n : ℕ) {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (ρ : Representation K G U), Module.finrank K U = n →
      ∃ (m : ℕ) (d : Fin m → ℕ) (σ : ∀ j : Fin m, Representation K G (Fin (d j) → K)),
        (∀ j : Fin m, Representation.IsIrreducible (σ j)) ∧
        Nonempty (ρ.Equiv (piGroupRep σ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ _ ρ hdim
    -- Base case `dim U = 0`: empty product.
    by_cases h0 : n = 0
    · subst h0
      have hsub : Subsingleton U := Module.finrank_zero_iff.mp hdim
      refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
      let e0 : U ≃ₗ[K] (∀ j : Fin 0, Fin (Fin.elim0 j) → K) :=
        { toFun := fun _ j => Fin.elim0 j
          invFun := fun _ => 0
          map_add' := fun _ _ => funext fun j => Fin.elim0 j
          map_smul' := fun _ _ => funext fun j => Fin.elim0 j
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => funext fun j => Fin.elim0 j }
      exact nonempty_equiv_iff.mpr ⟨e0, fun _ _ => funext fun j => Fin.elim0 j⟩
    -- Positive dimension: either `ρ` is already irreducible, or Maschke splits off a smaller piece.
    · have hpos : 0 < Module.finrank K U := by omega
      have hnt : Nontrivial U := Module.nontrivial_of_finrank_pos hpos
      by_cases hirr : Representation.IsIrreducible ρ
      · let b : Module.Basis (Fin n) K U := Module.finBasisOfFinrankEq K U hdim
        let σ0 : Representation K G (Fin n → K) :=
          { toFun := fun g =>
              (b.equivFun.toLinearMap).comp ((ρ g).comp b.equivFun.symm.toLinearMap)
            map_one' := LinearMap.ext fun f => funext fun i => by simp [Finsupp.single_apply]
            map_mul' := fun g h => LinearMap.ext fun f => funext fun i => by simp }
        have hiso0 : Nonempty (ρ.Equiv σ0) :=
          nonempty_equiv_iff.mpr ⟨b.equivFun, fun g v => by simp [σ0]⟩
        have hirr0 : Representation.IsIrreducible σ0 :=
          hiso0.elim (isIrreducible_of_equiv · hirr)
        refine ⟨1, fun _ => n, fun _ => σ0, fun _ => hirr0, ?_⟩
        let e1 : (Fin n → K) ≃ₗ[K] (Fin 1 → (Fin n → K)) :=
          { toFun := fun v _ => v
            invFun := fun f => f 0
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun f => funext fun i => by
              fin_cases i
              rfl }
        exact hiso0.elim fun φ => ⟨φ.trans (Representation.Equiv.mk e1 fun _ =>
          LinearMap.ext fun _ => rfl)⟩
      -- Reducible case: split `U = U₁ ⊕ U₂` via Maschke and concatenate both decompositions.
      · have hexU : ∃ U₁ : Submodule K U,
            (∀ g : G, ∀ u ∈ U₁, ρ g u ∈ U₁) ∧ U₁ ≠ ⊥ ∧ U₁ ≠ ⊤ := by
          rw [isIrreducible_iff] at hirr
          push Not at hirr
          obtain ⟨U₁, hU₁, hne⟩ := hirr hnt
          exact ⟨U₁, hU₁, hne.left, hne.right⟩
        obtain ⟨U₁, hU₁, hbot, htop⟩ := hexU
        obtain ⟨U₂, hU₂, hcompl⟩ := maschke_exists_invariant_compl hcard ρ U₁ hU₁
        have hsum_dim : Module.finrank K U₁ + Module.finrank K U₂ = n := by
          rw [← hdim]
          exact Submodule.finrank_add_eq_of_isCompl hcompl
        have hd₁_pos : 0 < Module.finrank K U₁ :=
          Nat.pos_of_ne_zero fun h0' => hbot (Submodule.finrank_eq_zero.mp h0')
        have hd₂_pos : 0 < Module.finrank K U₂ :=
          Nat.pos_of_ne_zero fun h0' => htop <| by
            rw [← sup_bot_eq U₁, ← Submodule.finrank_eq_zero.mp h0', hcompl.sup_eq_top]
        obtain ⟨m₁, d₁, σ₁, hσ₁, hiso₁⟩ :=
          ih (Module.finrank K U₁) (by omega) (subRep ρ U₁ hU₁) rfl
        obtain ⟨m₂, d₂, σ₂, hσ₂, hiso₂⟩ :=
          ih (Module.finrank K U₂) (by omega) (subRep ρ U₂ hU₂) rfl
        let d : Fin (m₁ + m₂) → ℕ := Fin.append d₁ d₂
        let σ : ∀ j : Fin (m₁ + m₂), Representation K G (Fin (d j) → K) :=
          Fin.addCases (motive := fun j => Representation K G (Fin (d j) → K))
            (fun j => finCastGroupRep (Fin.append_left d₁ d₂ j).symm (σ₁ j))
            (fun j => finCastGroupRep (Fin.append_right d₁ d₂ j).symm (σ₂ j))
        have hσ_irred : ∀ j : Fin (m₁ + m₂), Representation.IsIrreducible (σ j) :=
          Fin.addCases
            (fun j => by
              dsimp only [σ]
              rw [Fin.addCases_left]
              exact (isIso_finCastGroupRep _ _).elim (isIrreducible_of_equiv · (hσ₁ j)))
            (fun j => by
              dsimp only [σ]
              rw [Fin.addCases_right]
              exact (isIso_finCastGroupRep _ _).elim (isIrreducible_of_equiv · (hσ₂ j)))
        let eProd : ((∀ j : Fin m₁, Fin (d₁ j) → K) × (∀ j : Fin m₂, Fin (d₂ j) → K)) ≃ₗ[K]
            (∀ j : Fin (m₁ + m₂), Fin (d j) → K) :=
          { toFun := fun p => Fin.addCases (motive := fun j => Fin (d j) → K)
              (fun j => finCastLinearEquiv K (Fin.append_left d₁ d₂ j).symm (p.fst j))
              (fun j => finCastLinearEquiv K (Fin.append_right d₁ d₂ j).symm (p.snd j))
            invFun := fun f =>
              (fun j => finCastLinearEquiv K (Fin.append_left d₁ d₂ j) (f (Fin.castAdd m₂ j)),
               fun j => finCastLinearEquiv K (Fin.append_right d₁ d₂ j) (f (Fin.natAdd m₁ j)))
            map_add' := fun p₁ p₂ => funext <| Fin.addCases
              (fun _ => by simp [Fin.addCases_left]) (fun _ => by simp [Fin.addCases_right])
            map_smul' := fun c p => funext <| Fin.addCases
              (fun _ => by simp [Fin.addCases_left]) (fun _ => by simp [Fin.addCases_right])
            left_inv := fun ⟨f₁, f₂⟩ => Prod.ext
              (funext fun j => funext fun k => by simp [Fin.addCases_left, finCastLinearEquiv])
              (funext fun j => funext fun k => by simp [Fin.addCases_right, finCastLinearEquiv])
            right_inv := fun f => funext <| Fin.addCases
              (fun _ => funext fun _ => by simp [Fin.addCases_left, finCastLinearEquiv])
              (fun _ => funext fun _ => by simp [Fin.addCases_right, finCastLinearEquiv]) }
        have hiso_prod : Nonempty ((Representation.prod (piGroupRep σ₁) (piGroupRep σ₂)).Equiv
            (piGroupRep σ)) :=
          nonempty_equiv_iff.mpr ⟨eProd, fun g p => funext <| Fin.addCases
            (fun _ => funext fun _ => by
              simp [eProd, piGroupRep, Representation.prod, σ, Fin.addCases_left,
                finCastGroupRep, finCastLinearEquiv])
            (fun _ => funext fun _ => by
              simp [eProd, piGroupRep, Representation.prod, σ, Fin.addCases_right,
                finCastGroupRep, finCastLinearEquiv])⟩
        obtain ⟨e₁, he₁⟩ := nonempty_equiv_iff.mp hiso₁
        obtain ⟨e₂, he₂⟩ := nonempty_equiv_iff.mp hiso₂
        let φ₁ := equivProdOfIsCompl ρ hU₁ hU₂ hcompl
        obtain ⟨φ₂⟩ : Nonempty ((Representation.prod (subRep ρ U₁ hU₁) (subRep ρ U₂ hU₂)).Equiv
            (Representation.prod (piGroupRep σ₁) (piGroupRep σ₂))) :=
          nonempty_equiv_iff.mpr ⟨e₁.prodCongr e₂, fun g v => Prod.ext (he₁ g v.fst) (he₂ g v.snd)⟩
        obtain ⟨φ₃⟩ := hiso_prod
        exact ⟨m₁ + m₂, d, σ, hσ_irred, ⟨(φ₁.trans φ₂).trans φ₃⟩⟩

/-- Intertwiners into a product representation split componentwise. -/
def intertwinerPiEquiv {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
    (ρ : ∀ i : ι, Representation K G (F i)) (σ : Representation K G W) :
    Representation.IntertwiningMap σ (piGroupRep ρ) ≃ₗ[K]
      (∀ i : ι, Representation.IntertwiningMap σ (ρ i)) where
  toFun T i :=
    ((LinearMap.proj i).comp T.toLinearMap).intertwiningMap_of_isIntertwiningMap σ (ρ i)
      (fun g w => congrFun (intertwiner_map_act T g w) i)
  invFun f :=
    (LinearMap.pi fun i => (f i).toLinearMap).intertwiningMap_of_isIntertwiningMap σ
      (piGroupRep ρ) (fun g w => funext fun i => intertwiner_map_act (f i) g w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
  right_inv _ := funext fun _ => Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)

private theorem piGroupRep_single {ι : Type*} [DecidableEq ι] {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
    (ρ : ∀ i : ι, Representation K G (F i)) (g : G) (i : ι) (v : F i) :
    (piGroupRep ρ) g (LinearMap.single K F i v) = LinearMap.single K F i ((ρ i) g v) := by
  funext j
  by_cases hij : j = i
  · subst hij
    simp [piGroupRep]
  · simp [piGroupRep, hij]

/-- Intertwiners out of a finite product representation split componentwise. -/
noncomputable def intertwinerPiLeftEquiv {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
    (ρ : ∀ i : ι, Representation K G (F i)) (σ : Representation K G W) :
    Representation.IntertwiningMap (piGroupRep ρ) σ ≃ₗ[K]
      (∀ i : ι, Representation.IntertwiningMap (ρ i) σ) :=
  letI := Classical.decEq ι
  { toFun := fun T i =>
      { toLinearMap := T.toLinearMap.comp (LinearMap.single K F i)
        isIntertwining' := fun g => LinearMap.ext fun v => by
          change T.toLinearMap (LinearMap.single K F i ((ρ i) g v)) =
            σ g (T.toLinearMap (LinearMap.single K F i v))
          rw [← piGroupRep_single, intertwiner_map_act T] }
    invFun := fun f =>
      { toLinearMap := ∑ i : ι, (f i).toLinearMap.comp (LinearMap.proj i)
        isIntertwining' := fun g => LinearMap.ext fun v => by
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
          exact Finset.sum_congr rfl fun i _ => intertwiner_map_act (f i) g (v i) }
    map_add' := fun _ _ => funext fun _ =>
      Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
    map_smul' := fun _ _ => funext fun _ =>
      Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
    left_inv := fun T => Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
      have hv : v = ∑ i : ι, LinearMap.single K F i (v i) :=
        funext fun j => by simp [Finset.sum_apply]
      conv_rhs => rw [hv]
      simp [map_sum]
    right_inv := fun f => funext fun i => Representation.IntertwiningMap.ext <|
      LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
          LinearMap.single_apply]
        rw [Finset.sum_eq_single i (fun _ _ hji => by simp [Pi.single_eq_of_ne hji])
          (fun hnot => absurd (Finset.mem_univ i) hnot)]
        simp }

private theorem regRepFun_dirac_decomp [Fintype G] [DecidableEq G] (f : G → K) :
    f = ∑ g : G, f g • (regRepFun K G) g (Pi.single 1 1) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change f x = ∑ g : G, f g * (Pi.single (1 : G) (1 : K) : G → K) (g⁻¹ * x)
  rw [Finset.sum_eq_single x]
  · simp
  · intro g _ hgx
    have hne : g⁻¹ * x ≠ 1 := fun h => hgx (inv_mul_eq_one.mp h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ x) hnot

/-- Evaluation at the identity Dirac mass gives `Hom_G(regRepFun K G, ρ) ≃ₗ[K] V`. -/
noncomputable def intertwinerRegEquiv [Fintype G] (ρ : Representation K G V) :
    Representation.IntertwiningMap (regRepFun K G) ρ ≃ₗ[K] V :=
  letI := Classical.decEq G
  { toFun := fun T => T.toLinearMap (Pi.single 1 1)
    invFun := fun v =>
      { toLinearMap :=
          { toFun := fun f => ∑ g : G, f g • ρ g v
            map_add' := fun f₁ f₂ => by
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun c f => by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
                RingHom.id_apply] }
        isIntertwining' := fun h => LinearMap.ext fun f => by
          change (∑ g : G, f (h⁻¹ * g) • ρ g v) = ρ h (∑ g : G, f g • ρ g v)
          rw [map_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
          change f (h⁻¹ * g) • ρ g v = ρ h (f (h⁻¹ * g) • ρ (h⁻¹ * g) v)
          rw [map_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] }
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun T => Representation.IntertwiningMap.ext <| LinearMap.ext fun f => by
      conv_rhs => rw [regRepFun_dirac_decomp f]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun g _ => by rw [intertwiner_map_act T]
    right_inv := fun v => by
      change (∑ g : G, (Pi.single 1 (1 : K) : G → K) g • ρ g v) = v
      rw [Finset.sum_eq_single 1 (fun _ _ hg1 => by simp [Pi.single_eq_of_ne hg1])
        (fun hnot => absurd (Finset.mem_univ 1) hnot)]
      simp [map_one] }

private def avgGroupIntertwiner [Fintype G]
    (σ₁ : Representation K G W₁) (σ₂ : Representation K G W₂) (f : W₂ →ₗ[K] W₁) :
    Representation.IntertwiningMap σ₂ σ₁ :=
  (∑ g : G, (σ₁ g).comp (f.comp (σ₂ g⁻¹))).intertwiningMap_of_isIntertwiningMap σ₂ σ₁ fun h v => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    change σ₁ g (f (σ₂ g⁻¹ (σ₂ h v))) = σ₁ h (σ₁ (h⁻¹ * g) (f (σ₂ (h⁻¹ * g)⁻¹ v)))
    rw [← mul_apply_eq_comp (σ₁ h), ← map_mul, mul_inv_cancel_left,
      mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]

private theorem avgGroupIntertwiner_entry {η₁ η₂ : Type*} [Fintype G]
    [Fintype η₁] [DecidableEq η₁] [Fintype η₂] [DecidableEq η₂]
    (σ₁ : Representation K G W₁) (σ₂ : Representation K G W₂)
    (e₁ : Module.Basis η₁ K W₁) (e₂ : Module.Basis η₂ K W₂)
    (i₁ j₁ : η₁) (i₂ j₂ : η₂) :
    e₁.repr ((avgGroupIntertwiner σ₁ σ₂ ((e₂.coord i₂).smulRight (e₁ j₁))).toLinearMap (e₂ j₂)) i₁ =
      ∑ g : G, LinearMap.toMatrix e₁ e₁ (σ₁ g) i₁ j₁ *
        LinearMap.toMatrix e₂ e₂ (σ₂ g⁻¹) i₂ j₂ := by
  dsimp only [avgGroupIntertwiner, LinearMap.intertwiningMap_of_isIntertwiningMap]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
    Module.Basis.coord_apply, map_sum, map_smul]
  rw [← FunLike.evalAddMonoidHom_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (e₂.repr ((σ₂ g⁻¹) (e₂ j₂)) i₂ • e₁.repr ((σ₁ g) (e₁ j₁))) i₁ = _
  rw [smul_apply, smul_eq_mul, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    mul_comm]

end RepBasics

/-! ### Character identities and Schur's first orthogonality relations -/

section CharactersAndSchurFirst

variable {K : Type u} {G : Type v} [Field K] [Group G]

/-- The character of a product representation is the sum of the characters. -/
theorem character_prod {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) (g : G) :
    (ρ₁.prod ρ₂).character g = ρ₁.character g + ρ₂.character g := by
  dsimp only [Representation.character]
  have h : (ρ₁.prod ρ₂) g = LinearMap.prodMap (ρ₁ g) (ρ₂ g) := rfl
  rw [h, LinearMap.trace_prodMap']

/-- The character of a finite indexed product representation is the sum of the characters. -/
theorem character_pi {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (ρ : ∀ i : ι, Representation K G (V i)) (g : G) :
    (piGroupRep ρ).character g = ∑ i : ι, (ρ i).character g := by
  let instDec := Classical.decEq ι
  have hgen : ∀ (s : Finset ι),
      Representation.character (piGroupRep (fun i : s => ρ i.val)) g =
        ∑ i ∈ s, Representation.character (ρ i) g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hsub : Subsingleton (∀ i : (∅ : Finset ι), V i.val) :=
        ⟨fun _ _ => funext fun ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _)⟩
      have htr0 : Representation.character (piGroupRep (fun i : (∅ : Finset ι) => ρ i.val)) g =
          0 := by
        dsimp only [Representation.character]
        have hzero : (piGroupRep (fun i : (∅ : Finset ι) => ρ i.val)) g = 0 :=
          LinearMap.ext fun _ => Subsingleton.elim _ _
        rw [hzero, map_zero]
      rw [htr0, Finset.sum_empty]
    | insert a s ha ih =>
      let e : (∀ i : (insert a s : Finset ι), V i.val) ≃ₗ[K] V a × (∀ i : s, V i.val) :=
        { toFun := fun f =>
            (f ⟨a, Finset.mem_insert_self a s⟩,
              fun i => f ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
          invFun := fun p i =>
            if h : i.val = a then Eq.rec (motive := fun x _ => V x) p.fst h.symm
            else p.snd ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun f => by
            funext ⟨x, hx⟩
            dsimp only
            by_cases hxa : x = a
            · subst hxa
              simp
            · simp [hxa]
          right_inv := fun ⟨va, fs⟩ => by
            apply Prod.ext
            · simp
            · funext i
              have hne : i.val ≠ a := fun h => ha (h ▸ i.property)
              simp [hne] }
      have hiso : Nonempty ((piGroupRep (fun i : (insert a s : Finset ι) => ρ i.val)).Equiv
          (Representation.prod (ρ a) (piGroupRep (fun i : s => ρ i.val)))) :=
        nonempty_equiv_iff.mpr ⟨e, fun _ _ => rfl⟩
      rw [character_eq_of_equiv hiso g, character_prod, ih, Finset.sum_insert ha]
  let eUniv : (∀ i : ι, V i) ≃ₗ[K] (∀ i : (Finset.univ : Finset ι), V i.val) :=
    { toFun := fun f i => f i.val
      invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hiso : Nonempty ((piGroupRep ρ).Equiv
      (piGroupRep (fun i : (Finset.univ : Finset ι) => ρ i.val))) :=
    nonempty_equiv_iff.mpr ⟨eUniv, fun _ _ => rfl⟩
  rw [character_eq_of_equiv hiso g, hgen Finset.univ]

/-- Defining equations and power character law for iterated tensor powers `tensorPowRep`. -/
theorem tensorPowRep_zero_succ_and_character {V : Type u}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (g : G) (k : ℕ) :
    tensorPowRep ρ 0 = Representation.trivial K G K ∧
    tensorPowRep ρ (k + 1) = Representation.tprod ρ (tensorPowRep ρ k) ∧
    (tensorPowRep ρ k).character g = (ρ.character g) ^ k := by
  refine ⟨rfl, rfl, ?_⟩
  induction k with
  | zero =>
    change LinearMap.trace K K LinearMap.id = (ρ.character g) ^ 0
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one, pow_zero]
  | succ k ih =>
    change (Representation.tprod ρ (tensorPowRep ρ k)).character g = (ρ.character g) ^ (k + 1)
    rw [Representation.char_tensor, Pi.mul_apply, ih, pow_succ']

/-- **Schur's (1905) Matrix-Coefficient and First Character Orthogonality Relations** across every
algebraically closed field `K` with `(|G| : K) ≠ 0`, including `(finrank K V₁ : K) ≠ 0`. -/
theorem schur_matrix_coeff_and_first_orthogonality {V₁ V₂ ι₁ ι₂ : Type*}
    [IsAlgClosed K] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (h₁ : Representation.IsIrreducible ρ₁) (h₂ : Representation.IsIrreducible ρ₂)
    (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂) :
    (Module.finrank K V₁ : K) ≠ 0 ∧
    (∀ i₁ j₁ i₂ j₂ : ι₁,
      (Fintype.card ι₁ : K) *
        (∑ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) i₁ j₁ *
          LinearMap.toMatrix b₁ b₁ (ρ₁ g⁻¹) i₂ j₂) =
        if j₁ = i₂ ∧ i₁ = j₂ then (Fintype.card G : K) else 0) ∧
    (¬ Nonempty (ρ₁.Equiv ρ₂) → ∀ (i₁ j₁ : ι₁) (i₂ j₂ : ι₂),
      ∑ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) i₁ j₁ *
        LinearMap.toMatrix b₂ b₂ (ρ₂ g⁻¹) i₂ j₂ = 0) ∧
    (Nonempty (ρ₁.Equiv ρ₂) → charInner ρ₁.character ρ₂.character = 1) ∧
    (¬ Nonempty (ρ₁.Equiv ρ₂) → charInner ρ₁.character ρ₂.character = 0) := by
  -- Matrix-coefficient self-orthogonality via Schur's lemma on the averaged rank-one intertwiner.
  have hself : ∀ i₁ j₁ i₂ j₂ : ι₁,
      (Fintype.card ι₁ : K) *
        (∑ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) i₁ j₁ *
          LinearMap.toMatrix b₁ b₁ (ρ₁ g⁻¹) i₂ j₂) =
        if j₁ = i₂ ∧ i₁ = j₂ then (Fintype.card G : K) else 0 := by
    intro i₁ j₁ i₂ j₂
    let f : V₁ →ₗ[K] V₁ := (b₁.coord i₂).smulRight (b₁ j₁)
    let T := avgGroupIntertwiner ρ₁ ρ₁ f
    obtain ⟨c, hc⟩ := schur_end_eq_smul_id h₁ T
    have htr : (Fintype.card ι₁ : K) * c = if j₁ = i₂ then (Fintype.card G : K) else 0 := by
      have h1 := congrArg (LinearMap.trace K V₁) hc
      change LinearMap.trace K V₁ (∑ g : G, (ρ₁ g).comp (f.comp (ρ₁ g⁻¹))) = _ at h1
      rw [map_sum, map_smul, LinearMap.trace_id, Module.finrank_eq_card_basis b₁,
        smul_eq_mul, mul_comm] at h1
      have hterm : ∀ g : G, LinearMap.trace K V₁ ((ρ₁ g).comp (f.comp (ρ₁ g⁻¹))) =
          LinearMap.trace K V₁ f := fun g => by
        rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc,
          ← Module.End.mul_eq_comp (ρ₁ g⁻¹) (ρ₁ g), ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_eq_id, LinearMap.comp_id]
      simp_rw [hterm] at h1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      have hf_tr : LinearMap.trace K V₁ f = if j₁ = i₂ then 1 else 0 := by
        dsimp only [f]
        rw [LinearMap.trace_smulRight, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        exact if_congr eq_comm rfl rfl
      rw [hf_tr] at h1
      rw [← h1]
      split_ifs <;> ring
    have hmat : (∑ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) i₁ j₁ *
          LinearMap.toMatrix b₁ b₁ (ρ₁ g⁻¹) i₂ j₂) =
        if i₁ = j₂ then c else 0 := by
      rw [← avgGroupIntertwiner_entry ρ₁ ρ₁ b₁ b₁ i₁ j₁ i₂ j₂]
      change b₁.repr (T.toLinearMap (b₁ j₂)) i₁ = _
      rw [hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      by_cases h : i₁ = j₂
      · subst h
        simp
      · simp [h]
    rw [hmat]
    by_cases h12 : i₁ = j₂
    · simp only [h12, ↓reduceIte, and_true, htr]
    · simp only [h12, ↓reduceIte, and_false, mul_zero]
  have hdim_ne : (Module.finrank K V₁ : K) ≠ 0 := by
    have hnt : Nontrivial V₁ := ((isIrreducible_iff _).mp h₁).left
    have hne : Nonempty ι₁ := by
      by_contra h
      have : IsEmpty ι₁ := not_nonempty_iff.mp h
      have h0 : Module.finrank K V₁ = 0 := by
        rw [Module.finrank_eq_card_basis b₁, Fintype.card_eq_zero]
      exact not_subsingleton V₁ (Module.finrank_zero_iff.mp h0)
    obtain ⟨i₀⟩ := hne
    have h0 := hself i₀ i₀ i₀ i₀
    simp only [and_self, ↓reduceIte] at h0
    rw [Module.finrank_eq_card_basis b₁]
    intro hzero
    rw [hzero, zero_mul] at h0
    exact hcard h0.symm
  refine ⟨hdim_ne, hself, ?_, ?_, ?_⟩
  · -- Non-isomorphic matrix coefficients are orthogonal by Schur's lemma.
    intro hnoniso i₁ j₁ i₂ j₂
    let f : V₂ →ₗ[K] V₁ := (b₂.coord i₂).smulRight (b₁ j₁)
    let T := avgGroupIntertwiner ρ₁ ρ₂ f
    have hT0 : T = 0 := by
      rcases schur_intertwiner_zero_or_bijective h₂ h₁ T with h0 | hbij
      · exact h0
      · exfalso
        have hiso : Nonempty (ρ₂.Equiv ρ₁) :=
          nonempty_equiv_iff.mpr ⟨LinearEquiv.ofBijective T.toLinearMap hbij,
            intertwiner_map_act T⟩
        exact hnoniso (hiso.map Representation.Equiv.symm)
    rw [← avgGroupIntertwiner_entry ρ₁ ρ₂ b₁ b₂ i₁ j₁ i₂ j₂]
    change b₁.repr (T.toLinearMap (b₂ j₂)) i₁ = 0
    rw [hT0]
    change b₁.repr ((0 : V₂ →ₗ[K] V₁) (b₂ j₂)) i₁ = 0
    simp
  · intro hiso
    let : Invertible (Nat.card G : K) := invertible_natCard_of_fintype_ne hcard
    have := h₁
    have := h₂
    have horth := Representation.char_orthonormal ρ₁ ρ₂
    rw [Nat.card_eq_fintype_card, ite_eq_left (hiso.map Representation.Equiv.symm)] at horth
    exact horth
  · intro hnoniso
    let : Invertible (Nat.card G : K) := invertible_natCard_of_fintype_ne hcard
    have := h₁
    have := h₂
    have horth := Representation.char_orthonormal ρ₁ ρ₂
    rw [Nat.card_eq_fintype_card,
      ite_eq_right (fun h => hnoniso (h.map Representation.Equiv.symm))] at horth
    exact horth

end CharactersAndSchurFirst

/-! ### Complete systems of irreducible representations -/

/-- A complete system of pairwise non-isomorphic irreducible representations of `G` over `K`. -/
structure CompleteIrrepSystem (K : Type u) (G : Type v) [Field K] [Group G]
    (r : ℕ) (d : Fin r → ℕ) where
  /-- The `i`-th irreducible representation on `Fin (d i) → K`. -/
  rep : ∀ i : Fin r, Representation K G (Fin (d i) → K)
  /-- Every member of the system is irreducible. -/
  irred : ∀ i : Fin r, Representation.IsIrreducible (rep i)
  /-- Distinct members of the system are non-isomorphic. -/
  pairwise_noniso : ∀ i j : Fin r, i ≠ j → ¬ Nonempty ((rep i).Equiv (rep j))
  /-- Every finite-dimensional irreducible representation in universe `u` is isomorphic to some
  member of the system. -/
  complete : ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V), ρ.IsIrreducible → ∃ i : Fin r, Nonempty (ρ.Equiv (rep i))

/-- Every finite group admits a finite complete system of irreducible representations over any
field `K` with `(|G| : K) ≠ 0`. -/
theorem exists_completeIrrepSystem (K : Type u) (G : Type v) [Field K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) :
    ∃ (r : ℕ) (d : Fin r → ℕ), Nonempty (CompleteIrrepSystem K G r d) := by
  let instDecEqG := Classical.decEq G
  -- Decompose the regular representation into irreducibles on coordinate spaces.
  obtain ⟨m, d', σ, hσ_irred, hiso_reg⟩ :=
    exists_fin_irred_decomposition hcard (Fintype.card G) (regRepFun K G)
      (by rw [Module.finrank_pi, Fintype.card_eq_sum_ones])
  -- Deduplicate isomorphism classes by keeping the smallest index in each class.
  let instDecIso : DecidableRel (fun j₁ j₂ : Fin m => Nonempty ((σ j₁).Equiv (σ j₂))) :=
    fun _ _ => Classical.propDecidable _
  let keepFinset : Finset (Fin m) :=
    Finset.univ.filter fun j =>
      ∀ j' : Fin m, j'.val < j.val → ¬ Nonempty ((σ j').Equiv (σ j))
  let r : ℕ := keepFinset.card
  let eKeep : Fin r ≃ keepFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe keepFinset)).symm
  let d : Fin r → ℕ := fun i => d' (eKeep i).val
  let rep : ∀ i : Fin r, Representation K G (Fin (d i) → K) := fun i => σ (eKeep i).val
  have hrep_irred : ∀ i : Fin r, Representation.IsIrreducible (rep i) :=
    fun i => hσ_irred (eKeep i).val
  have hrep_noniso : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → ¬ Nonempty ((rep i₁).Equiv (rep i₂)) := by
    intro i₁ i₂ hne hiso
    have hval_ne : (eKeep i₁).val ≠ (eKeep i₂).val := fun hv =>
      hne (eKeep.injective (Subtype.ext hv))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hval_ne) with hlt | hgt
    · exact (Finset.mem_filter.mp (eKeep i₂).property).right (eKeep i₁).val hlt hiso
    · exact (Finset.mem_filter.mp (eKeep i₁).property).right (eKeep i₂).val hgt
        (hiso.map Representation.Equiv.symm)
  have hcover_m : ∀ j : Fin m, ∃ i : Fin r, Nonempty ((σ j).Equiv (rep i)) := by
    intro j
    have hex : ∃ n : ℕ, ∃ j' : Fin m, j'.val = n ∧ Nonempty ((σ j').Equiv (σ j)) :=
      ⟨j.val, j, rfl, ⟨Representation.Equiv.refl _⟩⟩
    let instDecEx := Classical.decPred fun n : ℕ =>
      ∃ j' : Fin m, j'.val = n ∧ Nonempty ((σ j').Equiv (σ j))
    obtain ⟨j₀, hj₀_val, hj₀_iso⟩ := Nat.find_spec hex
    have hj₀_mem : j₀ ∈ keepFinset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, fun j' hlt hiso' =>
        Nat.find_min hex (hj₀_val ▸ hlt)
          ⟨j', rfl, hiso'.elim fun φ₁ => hj₀_iso.elim fun φ₂ => ⟨φ₁.trans φ₂⟩⟩⟩
    let i₀ : Fin r := eKeep.symm ⟨j₀, hj₀_mem⟩
    have heq_j : (eKeep i₀).val = j₀ := congrArg Subtype.val (eKeep.apply_symm_apply ⟨j₀, hj₀_mem⟩)
    have hiso_eq : ∀ (j₁ j₂ : Fin m), j₁ = j₂ → Nonempty ((σ j₁).Equiv (σ j₂)) := by
      rintro j₁ _ rfl
      exact ⟨Representation.Equiv.refl _⟩
    exact ⟨i₀, hj₀_iso.elim fun φ₁ => (hiso_eq j₀ (eKeep i₀).val heq_j.symm).elim fun φ₂ =>
      ⟨φ₁.symm.trans φ₂⟩⟩
  refine ⟨r, d, ⟨⟨rep, hrep_irred, hrep_noniso, fun {V} _ _ _ ρ hρ => ?_⟩⟩⟩
  -- Embed any irreducible `ρ` into `regRepFun K G ≃ piGroupRep σ` and project to a nonzero factor.
  have : Nontrivial V := ((isIrreducible_iff _).mp hρ).left
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let bV := Module.finBasis K V
  have hcoord_ne : ∃ a : Fin (Module.finrank K V), bV.repr v₀ a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv₀
    rw [← bV.sum_repr v₀]
    exact Finset.sum_eq_zero fun a _ => by rw [hall a, zero_smul]
  obtain ⟨a₀, ha₀⟩ := hcoord_ne
  let φ : Module.Dual K V := bV.coord a₀
  let T_reg : Representation.IntertwiningMap ρ (regRepFun K G) :=
    { toLinearMap :=
        { toFun := fun v g => φ (ρ g⁻¹ v)
          map_add' := fun _ _ => funext fun _ => by simp [map_add]
          map_smul' := fun _ _ => funext fun _ => by simp [map_smul] }
      isIntertwining' := fun h => LinearMap.ext fun v => funext fun g => by
        change φ (ρ g⁻¹ (ρ h v)) = φ (ρ (h⁻¹ * g)⁻¹ v)
        rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp] }
  have hT_reg_ne : T_reg ≠ 0 := fun h0 => by
    have hval : T_reg.toLinearMap v₀ = 0 := congrArg (·.toLinearMap v₀) h0
    have h1 : φ (ρ 1⁻¹ v₀) = 0 := congrFun hval 1
    rw [inv_one, map_one] at h1
    exact ha₀ h1
  obtain ⟨eReg, heReg⟩ := nonempty_equiv_iff.mp hiso_reg
  let T_pi : Representation.IntertwiningMap ρ (piGroupRep σ) :=
    { toLinearMap := eReg.toLinearMap.comp T_reg.toLinearMap
      isIntertwining' := fun g => LinearMap.ext fun v => by
        change eReg (T_reg.toLinearMap (ρ g v)) = (piGroupRep σ) g (eReg (T_reg.toLinearMap v))
        rw [intertwiner_map_act T_reg, heReg] }
  have hT_pi_ne : T_pi ≠ 0 := fun h0 => hT_reg_ne <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun v => eReg.injective <|
      (congrArg (·.toLinearMap v) h0).trans (map_zero eReg).symm
  have hex_j : ∃ j : Fin m, intertwinerPiEquiv σ ρ T_pi j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT_pi_ne ((intertwinerPiEquiv σ ρ).injective (funext hall))
  obtain ⟨j, hj⟩ := hex_j
  rcases schur_intertwiner_zero_or_bijective hρ (hσ_irred j) (intertwinerPiEquiv σ ρ T_pi j) with
    h0 | hbij
  · exact absurd h0 hj
  · obtain ⟨i, hi⟩ := hcover_m j
    have hiso_j : Nonempty (ρ.Equiv (σ j)) :=
      nonempty_equiv_iff.mpr ⟨LinearEquiv.ofBijective (intertwinerPiEquiv σ ρ T_pi j).toLinearMap
        hbij, intertwiner_map_act (intertwinerPiEquiv σ ρ T_pi j)⟩
    exact ⟨i, hiso_j.elim fun φ₁ => hi.elim fun φ₂ => ⟨φ₁.trans φ₂⟩⟩

end Cslib.RepresentationTheory.CharactersAndMackey
