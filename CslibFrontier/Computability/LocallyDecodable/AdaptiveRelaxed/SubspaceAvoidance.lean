/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.AdaptiveRelaxed.AbelianDuality
public import CslibFrontier.Computability.LocallyDecodable.AdaptiveRelaxed.QueryTree
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dual.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith

/-!
# Codeword subspace-avoidance for adaptive affine-homomorphic relaxed decoders

This module proves the **original** leaf-dependent shift codeword subspace-avoidance bounds over
bounded-depth adaptive query trees (`QueryTree`), allowing `⊥` (`none`) aborts, repeated
queries, and affine shifts `v₀ ≠ 0`:

* `Cslib.Code.subspaceAvoidance_abelian`: for an affine group homomorphism `C(x) = φ(x) + v₀`
  between finite abelian groups `A^k → B^n` and any kernel `K ⊆ P` with `|K| ≤ δ |P|`, every
  character `χ₀` on `W_i = V_K + E_i` nontrivial on `E_i` satisfies
  `Pr_{T, X}[V_{Q(T, C(X)) \ K} ∩ W_i ≤ ker χ₀] ≤ s + ε_c`.
* `Cslib.Code.subspaceAvoidance_fieldLinear`: sharpened `F`-linear subspace-avoidance for affine
  `F`-linear maps `C(x) = φ(x) + v₀` from `(κ → F)` to `(P → B)` and linear functionals `f₀` on
  `W_j = Ṽ_K + F ⋅ e_j*` with `f₀(e_j*) = 1`.

Both bounds share a single path-counting kernel `avoidance_prob_le_of_path_shifts` indexed by
consistent leaf paths `T.path (C x)`.

## Main definitions

* `Cslib.Code.dualPosMap`, `Cslib.Code.abelianDualSubgroup`.
* `Cslib.Code.linearDualPosMap`, `Cslib.Code.linearDualSubmodule`.

## Main results

* `Cslib.Code.card_abelianDualSubgroup_le`, `Cslib.Code.card_linearDualSubmodule_le`,
  `Cslib.Code.card_pow_le_card_linearDualSubmodule`,
  `Cslib.Code.exists_linear_ker_ge_and_proj_eq_one`,
  `Cslib.Code.card_extensions_linear_proj_eq_one`.
* `Cslib.Code.subspaceAvoidance_abelian`, `Cslib.Code.subspaceAvoidance_fieldLinear`.
-/

public section

namespace Cslib.Code

open Finset
open Cslib.Probability.PMF

/-! ### Dual subgroups, dual submodules, and cardinality bounds -/

/-- Dual character homomorphism induced by position `u` of `φ : (ι → A) →+ (P → B)`. -/
@[expose] def dualPosMap {ι P A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : (ι → A) →+ (P → B)) (u : P) : AddChar B ℂ →+ AddChar (ι → A) ℂ :=
  compAddMonoidHomHom ((Pi.evalAddMonoidHom (fun _ => B) u).comp φ)

@[simp] theorem dualPosMap_apply {ι P A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : (ι → A) →+ (P → B)) (u : P) (ψ : AddChar B ℂ) (x : ι → A) :
    dualPosMap φ u ψ x = ψ (φ x u) := rfl

/-- Subgroup `V_S = ∑_{u ∈ S} φ_u*(B^)` of `AddChar (ι → A) ℂ`. -/
@[expose] def abelianDualSubgroup {ι P A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : (ι → A) →+ (P → B)) (S : Finset P) : AddSubgroup (AddChar (ι → A) ℂ) :=
  ⨆ u ∈ S, (dualPosMap φ u).range

theorem card_abelianDualSubgroup_le {ι P A B : Type*} [AddCommGroup A] [Finite ι] [Finite A]
    [AddCommGroup B] [Fintype B] (φ : (ι → A) →+ (P → B)) (S : Finset P) :
    Nat.card (abelianDualSubgroup φ S) ≤ Fintype.card B ^ S.card := by
  refine card_iSup_addSubgroup_le_pow S (fun u => (dualPosMap φ u).range) fun u _ => ?_
  have h1 : Nat.card (dualPosMap φ u).range ≤ Nat.card (AddChar B ℂ) :=
    Nat.card_le_card_of_surjective _ (dualPosMap φ u).rangeRestrict_surjective
  rw [Nat.card_eq_fintype_card (α := AddChar B ℂ), AddChar.card_eq] at h1
  exact h1

/-- Dual linear map induced by position `u` of an `F`-linear map `φ : (κ → F) →ₗ[F] (P → B)`. -/
@[expose] noncomputable def linearDualPosMap {κ P F B : Type*} [CommSemiring F] [AddCommMonoid B]
    [Module F B] (φ : (κ → F) →ₗ[F] (P → B)) (u : P) :
    Module.Dual F B →ₗ[F] Module.Dual F (κ → F) :=
  ((LinearMap.proj (R := F) (φ := fun _ : P => B) u).comp φ).dualMap

@[simp] theorem linearDualPosMap_apply {κ P F B : Type*} [CommSemiring F] [AddCommMonoid B]
    [Module F B] (φ : (κ → F) →ₗ[F] (P → B)) (u : P) (ψ : Module.Dual F B) (x : κ → F) :
    linearDualPosMap φ u ψ x = ψ (φ x u) := rfl

/-- Submodule `Ṽ_S = ∑_{u ∈ S} range(φ_u*)` inside `Module.Dual F (κ → F)`. -/
@[expose] noncomputable def linearDualSubmodule {κ P F B : Type*} [CommSemiring F]
    [AddCommMonoid B] [Module F B] (φ : (κ → F) →ₗ[F] (P → B)) (S : Finset P) :
    Submodule F (Module.Dual F (κ → F)) :=
  ⨆ u ∈ S, LinearMap.range (linearDualPosMap φ u)

private theorem toAddSubgroup_biSup {ι F E : Type*} [Ring F] [AddCommGroup E]
    [Module F E] (S : Finset ι) (H : ι → Submodule F E) :
    (⨆ u ∈ S, H u : Submodule F E).toAddSubgroup = ⨆ u ∈ S, (H u).toAddSubgroup := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    rw [Finset.iSup_insert, Finset.iSup_insert, Submodule.sup_toAddSubgroup, ih]

theorem card_linearDualSubmodule_le {κ P F B : Type*} [Field F] [Finite F] [Finite κ]
    [AddCommGroup B] [Module F B] [Fintype B] (φ : (κ → F) →ₗ[F] (P → B)) (S : Finset P) :
    Nat.card (linearDualSubmodule φ S) ≤ Fintype.card B ^ S.card := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite κ
  have : Finite (Module.Dual F B) :=
    Finite.of_injective (DFunLike.coe : Module.Dual F B → (B → F)) DFunLike.coe_injective
  have : Finite (Module.Dual F (κ → F)) :=
    Finite.of_injective (DFunLike.coe : Module.Dual F (κ → F) → ((κ → F) → F))
      DFunLike.coe_injective
  let := Fintype.ofFinite (Module.Dual F B)
  let := Fintype.ofFinite (Module.Dual F (κ → F))
  rw [linearDualSubmodule]
  change Nat.card (⨆ u ∈ S, LinearMap.range (linearDualPosMap φ u) :
      Submodule F (Module.Dual F (κ → F))).toAddSubgroup ≤ _
  rw [toAddSubgroup_biSup]
  refine card_iSup_addSubgroup_le_pow S
    (fun u => (LinearMap.range (linearDualPosMap φ u)).toAddSubgroup) fun u _ => ?_
  have h1 : Nat.card (LinearMap.range (linearDualPosMap φ u)).toAddSubgroup ≤
      Nat.card (Module.Dual F B) :=
    Nat.card_le_card_of_surjective _ (linearDualPosMap φ u).toAddMonoidHom.rangeRestrict_surjective
  have hcardB : Nat.card (Module.Dual F B) = Fintype.card B := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := Module.Dual F B),
      Subspace.dual_finrank_eq, Module.card_eq_pow_finrank (K := F) (V := B)]
  exact h1.trans_eq hcardB

theorem card_pow_le_card_linearDualSubmodule {κ P F B : Type*} [Field F] [Fintype F]
    [Finite κ] [AddCommGroup B] [Module F B]
    (φ : (κ → F) →ₗ[F] (P → B)) (S : Finset P) (I : Finset κ)
    (hI : ∀ j ∈ I, LinearMap.proj (R := F) (φ := fun _ : κ => F) j ∈ linearDualSubmodule φ S) :
    Fintype.card F ^ I.card ≤ Nat.card (linearDualSubmodule φ S) := by
  classical
  let := Fintype.ofFinite κ
  have : Finite (Module.Dual F (κ → F)) :=
    Finite.of_injective (DFunLike.coe : Module.Dual F (κ → F) → ((κ → F) → F))
      DFunLike.coe_injective
  let V := linearDualSubmodule φ S
  let Φ : (I → F) →+ V :=
    { toFun := fun c => ⟨∑ j : I, c j • LinearMap.proj (R := F) j.val,
        V.sum_mem fun j _ => V.smul_mem (c j) (hI j.val j.property)⟩
      map_zero' := by ext1; simp
      map_add' := fun c₁ c₂ => by
        ext1
        change (∑ j : I, (c₁ j + c₂ j) • LinearMap.proj (R := F) (φ := fun _ : κ => F) j.val) =
          (∑ j : I, c₁ j • LinearMap.proj (R := F) j.val) +
            ∑ j : I, c₂ j • LinearMap.proj (R := F) j.val
        simp only [add_smul, Finset.sum_add_distrib] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext j
    have hev := congrArg (fun x : V => x.val (Pi.single j.val (1 : F))) hc
    simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, ZeroMemClass.coe_zero,
      LinearMap.zero_apply] at hev
    rw [Finset.sum_eq_single j] at hev
    · simp only [Pi.single_eq_same, mul_one] at hev
      exact hev
    · intro k _ hk
      have hk' : k.val ≠ j.val := fun h => hk (Subtype.ext h)
      simp only [Pi.single_eq_of_ne hk', mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hle := Nat.card_le_card_of_injective Φ hinj
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe] using hle

theorem exists_linear_ker_ge_and_proj_eq_one {κ P F B : Type*} [Field F]
    [AddCommGroup B] [Module F B] (φ : (κ → F) →ₗ[F] (P → B))
    (j : κ) (K : Finset P) {V : Submodule F (Module.Dual F (κ → F))}
    (hnot : LinearMap.proj (R := F) (φ := fun _ : κ => F) j ∉ V) :
    ∃ f₀ : Module.Dual F ↥(linearDualSubmodule φ K ⊔
        Submodule.span F {LinearMap.proj (R := F) (φ := fun _ : κ => F) j}),
      (∀ x ∈ V, ∀ hx : x ∈ linearDualSubmodule φ K ⊔
          Submodule.span F {LinearMap.proj (R := F) (φ := fun _ : κ => F) j},
        f₀ ⟨x, hx⟩ = 0) ∧
      f₀ ⟨LinearMap.proj (R := F) (φ := fun _ : κ => F) j,
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩ = 1 := by
  have hmain (E : Type _) [AddCommGroup E] [Module F E] (W V : Submodule F E) (e : W)
      (he : e.val ∉ V) :
      ∃ f₀ : Module.Dual F ↥W, (∀ x ∈ V, ∀ hx : x ∈ W, f₀ ⟨x, hx⟩ = 0) ∧ f₀ e = 1 := by
    let p : Submodule F W := (V ⊓ W).comap W.subtype
    have he_not : e ∉ p := fun hmem => he (Submodule.mem_inf.mp hmem).1
    obtain ⟨f₀, hf_ker, hf_one⟩ :=
      LinearMap.exists_extend_of_notMem (0 : p →ₗ[F] F) he_not (1 : F)
    refine ⟨f₀, fun x hxV hxW => ?_, hf_one⟩
    exact congrArg (fun f : p →ₗ[F] F => f ⟨⟨x, hxW⟩, Submodule.mem_inf.mpr ⟨hxV, hxW⟩⟩) hf_ker
  exact hmain (Module.Dual F (κ → F)) _ V
    ⟨_, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩ hnot

theorem card_extensions_linear_proj_eq_one {κ P F B : Type*} [Field F] [Finite F]
    [Finite κ] [AddCommGroup B] [Module F B] [Fintype B] (φ : (κ → F) →ₗ[F] (P → B))
    (j : κ) (K : Finset P) :
    Nat.card {f₀ : Module.Dual F ↥(linearDualSubmodule φ K ⊔
        Submodule.span F {LinearMap.proj (R := F) (φ := fun _ : κ => F) j}) //
      f₀ ⟨LinearMap.proj (R := F) (φ := fun _ : κ => F) j,
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩ = 1} ≤
      Fintype.card B ^ K.card := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite κ
  let W := linearDualSubmodule φ K ⊔
    Submodule.span F {LinearMap.proj (R := F) (φ := fun _ : κ => F) j}
  let e : W := ⟨LinearMap.proj (R := F) (φ := fun _ : κ => F) j,
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
  have hmem_K : ∀ u ∈ K, ∀ ψ : Module.Dual F B, linearDualPosMap φ u ψ ∈ W := fun u hu ψ =>
    Submodule.mem_sup_left (Submodule.mem_iSup_of_mem u
      (Submodule.mem_iSup_of_mem hu ⟨ψ, rfl⟩))
  let f (f₀ : {f₀ : Module.Dual F W // f₀ e = 1}) (u : K) : B :=
    (Module.evalEquiv F B).symm
      { toFun := fun ψ => f₀.val ⟨linearDualPosMap φ u.val ψ, hmem_K u.val u.property ψ⟩
        map_add' := fun ψ₁ ψ₂ => by
          rw [← map_add f₀.val]
          rfl
        map_smul' := fun c ψ => by
          simp only [RingHom.id_apply]
          rw [← map_smul f₀.val c]
          rfl }
  have hinj : Function.Injective f := fun f₁ f₂ hEq => by
    apply Subtype.ext
    ext ⟨w, hw⟩
    let Ksub : Submodule F (Module.Dual F (κ → F)) :=
      (LinearMap.ker (f₁.val - f₂.val)).map W.subtype
    have hV_le : linearDualSubmodule φ K ≤ Ksub := by
      refine iSup₂_le fun u hu => ?_
      rintro _ ⟨ψ, rfl⟩
      refine ⟨⟨linearDualPosMap φ u ψ, hmem_K u hu ψ⟩, ?_, rfl⟩
      have huEq := congrArg (fun g => g ⟨u, hu⟩) hEq
      have heval := congrArg (fun b => (Module.evalEquiv F B b) ψ) huEq
      dsimp only [f] at heval
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at heval
      change (f₁.val - f₂.val) ⟨linearDualPosMap φ u ψ, hmem_K u hu ψ⟩ = 0
      rw [LinearMap.sub_apply, sub_eq_zero]
      exact heval
    have he_mem : e.val ∈ Ksub := by
      refine ⟨e, ?_, rfl⟩
      change (f₁.val - f₂.val) e = 0
      rw [LinearMap.sub_apply, sub_eq_zero]
      exact f₁.property.trans f₂.property.symm
    have hW_le : W ≤ Ksub :=
      sup_le hV_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_mem))
    obtain ⟨w', hw'ker, hw'eq⟩ := hW_le hw
    have hww' : (⟨w, hw⟩ : W) = w' := Subtype.ext hw'eq.symm
    have h0 : (f₁.val - f₂.val) ⟨w, hw⟩ = 0 := hww' ▸ LinearMap.mem_ker.mp hw'ker
    simpa only [LinearMap.sub_apply, sub_eq_zero] using h0
  have hle := Nat.card_le_card_of_injective f hinj
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe] using hle

/-! ### Shared leaf-path shift avoidance bound -/

private theorem hammingDist_add_ite_le {P B : Type} [Fintype P] [AddCommGroup B] [DecidableEq B]
    (y : P → B) (K : Finset P) (η : P → B) (hK_off : ∀ u ∉ K, η u = 0) :
    hammingDist (fun u => y u + η u) y ≤ K.card := by
  refine Finset.card_le_card fun u hu => ?_
  by_contra huK
  exact (Finset.mem_filter.mp hu).2 (by simp [hK_off u huK])

private theorem tree_avoidance_slice_le {ι P B A : Type}
    [Fintype ι] [DecidableEq ι] [DecidableEq P] [AddCommGroup A] [Fintype A] [DecidableEq A]
    (C : (ι → A) → P → B) {q : ℕ} (T : QueryTree P B (Option A) q)
    (i : ι) (wCorrupt : (ι → A) → P → B) (badQ : Finset P → Prop) [DecidablePred badQ]
    (hshift : ∀ Q : Finset P, badQ Q →
      ∃ z : ι → A, z i ≠ 0 ∧ ∀ x : ι → A, ∀ u ∈ Q, wCorrupt x u = C (x + z) u) :
    (Finset.univ.filter fun x : ι → A => badQ (T.queries (C x))).card ≤
      (Finset.univ.filter fun x : ι → A =>
        T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none).card +
      (Finset.univ.filter fun y : ι → A => T.eval (C y) ≠ some (y i)).card := by
  classical
  let goodPaths : Finset (List B) :=
    (Finset.univ.image fun x : ι → A => T.path (C x)).filter fun p => badQ (T.pathQueries p)
  have hcover : Finset.univ.filter (fun x : ι → A => badQ (T.queries (C x))) =
      goodPaths.biUnion (fun p => Finset.univ.filter fun x : ι → A => T.path (C x) = p) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, goodPaths]
    constructor
    · intro hbad
      refine ⟨T.path (C x), ⟨⟨x, rfl⟩, ?_⟩, rfl⟩
      rwa [T.pathQueries_path]
    · rintro ⟨p, ⟨_, hbad⟩, rfl⟩
      rwa [← T.pathQueries_path]
  have hdisj_c : Set.PairwiseDisjoint (goodPaths : Set (List B))
      (fun p => Finset.univ.filter fun x : ι → A => T.path (C x) = p) := fun p₁ _ p₂ _ hne =>
    Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      hne (((Finset.mem_filter.mp hx₁).2).symm.trans (Finset.mem_filter.mp hx₂).2)
  have hdisj_w : Set.PairwiseDisjoint (goodPaths : Set (List B))
      (fun p => Finset.univ.filter fun x : ι → A =>
        T.path (wCorrupt x) = p ∧ T.eval (wCorrupt x) ≠ some (x i) ∧
          T.eval (wCorrupt x) ≠ none) := fun p₁ _ p₂ _ hne =>
    Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      hne (((Finset.mem_filter.mp hx₁).2.1).symm.trans (Finset.mem_filter.mp hx₂).2.1)
  have hdisj_err : Set.PairwiseDisjoint (goodPaths : Set (List B))
      (fun p => Finset.univ.filter fun y : ι → A =>
        T.path (C y) = p ∧ T.eval (C y) ≠ some (y i)) := fun p₁ _ p₂ _ hne =>
    Finset.disjoint_left.mpr fun y hy₁ hy₂ =>
      hne (((Finset.mem_filter.mp hy₁).2.1).symm.trans (Finset.mem_filter.mp hy₂).2.1)
  have hpath_le : ∀ p ∈ goodPaths,
      (Finset.univ.filter fun y : ι → A => T.path (C y) = p).card ≤
        (Finset.univ.filter fun x : ι → A =>
          T.path (wCorrupt x) = p ∧ T.eval (wCorrupt x) ≠ some (x i) ∧
            T.eval (wCorrupt x) ≠ none).card +
        (Finset.univ.filter fun y : ι → A =>
          T.path (C y) = p ∧ T.eval (C y) ≠ some (y i)).card := fun p hp => by
    obtain ⟨z, hzi, hz_eq⟩ := hshift (T.pathQueries p) (Finset.mem_filter.mp hp).2
    have hsplit : (Finset.univ.filter fun y : ι → A => T.path (C y) = p).card =
        (Finset.univ.filter fun y : ι → A =>
          T.path (C y) = p ∧ T.eval (C y) = some (y i)).card +
        (Finset.univ.filter fun y : ι → A =>
          T.path (C y) = p ∧ T.eval (C y) ≠ some (y i)).card := by
      have h1 := ((Finset.univ.filter fun y : ι → A =>
        T.path (C y) = p).card_filter_add_card_filter_not (fun y => T.eval (C y) = some (y i)))
      simpa only [Finset.filter_filter] using h1.symm
    have hinj : (Finset.univ.filter fun y : ι → A =>
          T.path (C y) = p ∧ T.eval (C y) = some (y i)).card ≤
        (Finset.univ.filter fun x : ι → A =>
          T.path (wCorrupt x) = p ∧ T.eval (wCorrupt x) ≠ some (x i) ∧
            T.eval (wCorrupt x) ≠ none).card := by
      refine Finset.card_le_card_of_injOn (fun y => y - z) (fun y hy => ?_)
        (fun a _ b _ h => by simpa only using sub_left_inj.mp h)
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      have hq : T.queries (C y) = T.pathQueries p := by rw [← hy.2.1, T.pathQueries_path]
      have hagree : ∀ u ∈ T.queries (C y), wCorrupt (y - z) u = C y u := fun u hu => by
        simpa only [sub_add_cancel] using hz_eq (y - z) u (hq ▸ hu)
      refine ⟨Finset.mem_univ _, (T.path_eq_of_forall_mem_queries hagree).trans hy.2.1, ?_, ?_⟩
      · rw [T.eval_eq_of_forall_mem_queries hagree, hy.2.2]
        intro hEq
        exact hzi (sub_eq_self.mp (Option.some.inj hEq).symm)
      · rw [T.eval_eq_of_forall_mem_queries hagree, hy.2.2]; simp
    omega
  have hw_sub : goodPaths.biUnion (fun p => Finset.univ.filter fun x : ι → A =>
        T.path (wCorrupt x) = p ∧ T.eval (wCorrupt x) ≠ some (x i) ∧
          T.eval (wCorrupt x) ≠ none) ⊆
      Finset.univ.filter fun x : ι → A =>
        T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none := fun x hx => by
    obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.2⟩
  have hc_sub : goodPaths.biUnion (fun p => Finset.univ.filter fun y : ι → A =>
        T.path (C y) = p ∧ T.eval (C y) ≠ some (y i)) ⊆
      Finset.univ.filter fun y : ι → A => T.eval (C y) ≠ some (y i) := fun y hy => by
    obtain ⟨_, _, hy'⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy').2.2⟩
  calc (Finset.univ.filter fun x : ι → A => badQ (T.queries (C x))).card
      = ∑ p ∈ goodPaths, (Finset.univ.filter fun x : ι → A => T.path (C x) = p).card := by
        rw [hcover, Finset.card_biUnion hdisj_c]
    _ ≤ ∑ p ∈ goodPaths,
          ((Finset.univ.filter fun x : ι → A =>
              T.path (wCorrupt x) = p ∧ T.eval (wCorrupt x) ≠ some (x i) ∧
                T.eval (wCorrupt x) ≠ none).card +
           (Finset.univ.filter fun y : ι → A =>
              T.path (C y) = p ∧ T.eval (C y) ≠ some (y i)).card) := Finset.sum_le_sum hpath_le
    _ = (goodPaths.biUnion (fun p => Finset.univ.filter fun x : ι → A =>
            T.path (wCorrupt x) = p ∧ T.eval (wCorrupt x) ≠ some (x i) ∧
              T.eval (wCorrupt x) ≠ none)).card +
        (goodPaths.biUnion (fun p => Finset.univ.filter fun y : ι → A =>
            T.path (C y) = p ∧ T.eval (C y) ≠ some (y i))).card := by
        rw [Finset.sum_add_distrib, Finset.card_biUnion hdisj_w, Finset.card_biUnion hdisj_err]
    _ ≤ (Finset.univ.filter fun x : ι → A =>
          T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none).card +
        (Finset.univ.filter fun y : ι → A => T.eval (C y) ≠ some (y i)).card :=
      Nat.add_le_add (Finset.card_le_card hw_sub) (Finset.card_le_card hc_sub)

theorem toReal_treeMessageJoint {T_type X : Type} [Fintype T_type] [Fintype X] [Nonempty X]
    (μ : PMF T_type) (E : Set (T_type × X)) [DecidablePred (· ∈ E)] :
    ((μ.bind fun T => (uniformOfFintype X).map fun x => (T, x)).toOuterMeasure E).toReal =
      ∑ T, (μ T).toReal * ∑ x : X, if (T, x) ∈ E then (Fintype.card X : ℝ)⁻¹ else 0 := by
  classical
  let N : ℝ := Fintype.card X
  have hmass (T : T_type) (x : X) :
      ((μ.bind fun T' => (uniformOfFintype X).map fun x' => (T', x')) (T, x)).toReal =
        (μ T).toReal * N⁻¹ := by
    rw [bind_apply_toReal, Finset.sum_eq_single T]
    · simp only [PMF.map_apply, Prod.mk.injEq, true_and, N]
      have htsum : (∑' x', if x = x' then (uniformOfFintype X) x' else 0) =
          (uniformOfFintype X) x := by
        rw [tsum_eq_single x fun x' hx' => ite_eq_right (Ne.symm hx'), ite_eq_left rfl]
      rw [htsum, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · intro T' _ hT'
      have h0 : ((uniformOfFintype X).map fun x' => (T', x')) (T, x) = 0 := by
        rw [PMF.map_apply]
        simpa only [Prod.mk.injEq, Ne.symm hT', false_and, ↓reduceIte] using tsum_zero
      simp [h0]
    · intro hT; exact absurd (Finset.mem_univ T) hT
  rw [toOuterMeasure_toReal_eq_sum_ite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [mul_one, hmass T x]
  · simp only [mul_zero]

private theorem avoidance_prob_le_of_path_shifts {ι P B A : Type}
    [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P]
    [Finite B] [DecidableEq B] [AddCommGroup A] [Fintype A] [DecidableEq A]
    {C : (ι → A) → P → B} {q : ℕ} {δ ε_c s : ℝ}
    {μ : ι → PMF (QueryTree P B (Option A) q)}
    (hμ : IsAdaptiveTreeTargetDecoder C (fun x i => x i) δ ε_c s μ)
    (i : ι) (wCorrupt : (ι → A) → P → B)
    (hw_dist : ∀ x, (hammingDist (wCorrupt x) (C x) : ℝ) ≤ δ * Fintype.card P)
    (badQ : Finset P → Prop)
    (hshift : ∀ Q : Finset P, badQ Q →
      ∃ z : ι → A, z i ≠ 0 ∧ ∀ x : ι → A, ∀ u ∈ Q, wCorrupt x u = C (x + z) u) :
    (((μ i).bind fun T => (uniformOfFintype (ι → A)).map fun x => (T, x)).toOuterMeasure
        {p | badQ (p.1.queries (C p.2))}).toReal ≤ s + ε_c := by
  classical
  let := Fintype.ofFinite B
  let := Fintype.ofFinite (QueryTree P B (Option A) q)
  let N : ℝ := Fintype.card (ι → A)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [toReal_treeMessageJoint (μ i)]
  have hslice_sum (T : QueryTree P B (Option A) q) :
      (∑ x : ι → A, if badQ (T.queries (C x)) then N⁻¹ else 0) ≤
        (∑ x : ι → A,
          if T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none then N⁻¹ else 0) +
        (∑ y : ι → A, if T.eval (C y) ≠ some (y i) then N⁻¹ else 0) := by
    have hsum_card (Qpred : (ι → A) → Prop) [DecidablePred Qpred] :
        (∑ x : ι → A, if Qpred x then N⁻¹ else 0) =
          ((Finset.univ.filter Qpred).card : ℝ) * N⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_card, hsum_card, hsum_card, ← add_mul]
    have hnat : ((Finset.univ.filter fun x : ι → A => badQ (T.queries (C x))).card : ℝ) ≤
        ((Finset.univ.filter fun x : ι → A =>
          T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none).card : ℝ) +
        ((Finset.univ.filter fun y : ι → A => T.eval (C y) ≠ some (y i)).card : ℝ) := by
      exact_mod_cast tree_avoidance_slice_le C T i wCorrupt badQ hshift
    exact mul_le_mul_of_nonneg_right hnat (inv_nonneg.mpr hN_pos.le)
  have hT_le :
      (∑ T, (μ i T).toReal * ∑ x : ι → A, if badQ (T.queries (C x)) then N⁻¹ else 0) ≤
        (∑ x : ι → A, N⁻¹ * ∑ T, (μ i T).toReal *
          (if T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none then 1 else 0)) +
        (∑ y : ι → A, N⁻¹ * ∑ T, (μ i T).toReal *
          (if T.eval (C y) ≠ some (y i) then 1 else 0)) := by
    calc (∑ T, (μ i T).toReal * ∑ x : ι → A, if badQ (T.queries (C x)) then N⁻¹ else 0)
        ≤ ∑ T, (μ i T).toReal *
            ((∑ x : ι → A,
              if T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none then N⁻¹ else 0) +
             ∑ y : ι → A, if T.eval (C y) ≠ some (y i) then N⁻¹ else 0) :=
          Finset.sum_le_sum fun T _ =>
            mul_le_mul_of_nonneg_left (hslice_sum T) ENNReal.toReal_nonneg
      _ = (∑ x : ι → A, N⁻¹ * ∑ T, (μ i T).toReal *
            (if T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none then 1 else 0)) +
          (∑ y : ι → A, N⁻¹ * ∑ T, (μ i T).toReal *
            (if T.eval (C y) ≠ some (y i) then 1 else 0)) := by
          have hrearr (P : QueryTree P B (Option A) q → (ι → A) → Prop) [∀ T x, Decidable (P T x)] :
              (∑ T, (μ i T).toReal * ∑ x : ι → A, if P T x then N⁻¹ else 0) =
                ∑ x : ι → A, N⁻¹ * ∑ T, (μ i T).toReal * if P T x then 1 else 0 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun T _ => by
              split_ifs <;> simp [mul_comm]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, hrearr, hrearr]
  have hsnd_x (x : ι → A) :
      (∑ T, (μ i T).toReal *
        (if T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none then 1 else 0)) ≤ s := by
    have heq : (∑ T, (μ i T).toReal *
          (if T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none then 1 else 0)) =
        (((μ i).map (·.eval (wCorrupt x))).toOuterMeasure
          {o : Option A | o ≠ some (x i) ∧ o ≠ none}).toReal := by
      rw [PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases h : T.eval (wCorrupt x) ≠ some (x i) ∧ T.eval (wCorrupt x) ≠ none <;> simp [h]
    rw [heq]
    exact hμ.soundness x i (wCorrupt x) (hw_dist x)
  have hcomp_y (y : ι → A) :
      (∑ T, (μ i T).toReal * (if T.eval (C y) ≠ some (y i) then 1 else 0)) ≤ ε_c := by
    have heq : (∑ T, (μ i T).toReal * (if T.eval (C y) ≠ some (y i) then 1 else 0)) =
        (((μ i).map (·.eval (C y))).toOuterMeasure {o : Option A | o ≠ some (y i)}).toReal := by
      rw [PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases h : T.eval (C y) ≠ some (y i) <;> simp [h]
    rw [heq]
    have hcomp_sum := toOuterMeasure_toReal_add_compl ((μ i).map (·.eval (C y))) {some (y i)}
    have hsing : (((μ i).map (·.eval (C y))).toOuterMeasure {some (y i)}).toReal =
        (((μ i).map (·.eval (C y))) (some (y i))).toReal := by
      rw [PMF.toOuterMeasure_apply_singleton]
    have hcompl : ({some (y i)} : Set (Option A))ᶜ = {o : Option A | o ≠ some (y i)} := rfl
    rw [hsing, hcompl] at hcomp_sum
    linarith [hμ.completeness y i]
  have havg_bound (f : (ι → A) → ℝ) (B0 : ℝ) (hf : ∀ x, f x ≤ B0) :
      (∑ x : ι → A, N⁻¹ * f x) ≤ B0 :=
    (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hf x) (inv_nonneg.mpr hN_pos.le)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hN_pos.ne', one_mul])
  have hS_bound := havg_bound _ s hsnd_x
  have hC_bound := havg_bound _ ε_c hcomp_y
  have hlhs : (∑ T, (μ i T).toReal * ∑ x : ι → A,
        if (T, x) ∈ {p : QueryTree P B (Option A) q × (ι → A) |
          badQ (p.1.queries (C p.2))} then N⁻¹ else 0) =
      ∑ T, (μ i T).toReal * ∑ x : ι → A, if badQ (T.queries (C x)) then N⁻¹ else 0 := rfl
  rw [hlhs]
  linarith

/-! ### Finite abelian group and `𝔽_r`-linear subspace-avoidance lemmas -/

private theorem exists_extend_addChar_vanishing {G : Type*} [AddCommGroup G] [Finite G]
    (V W : AddSubgroup G) (f : AddChar W ℂ) (hker : ∀ x ∈ V, ∀ hx : x ∈ W, f ⟨x, hx⟩ = 1) :
    ∃ Λ : AddChar G ℂ,
      (∀ w ∈ W, ∀ hw : w ∈ W, Λ w = f ⟨w, hw⟩) ∧ (∀ v ∈ V, Λ v = 1) := by
  classical
  have hwell : ∀ w₁ w₂ : G, ∀ hw₁ : w₁ ∈ W, ∀ hw₂ : w₂ ∈ W, w₁ - w₂ ∈ V →
      f ⟨w₁, hw₁⟩ = f ⟨w₂, hw₂⟩ := fun w₁ w₂ hw₁ hw₂ hsub => by
    have h1 := hker (w₁ - w₂) hsub (W.sub_mem hw₁ hw₂)
    have h2 : (⟨w₁ - w₂, W.sub_mem hw₁ hw₂⟩ : W) + ⟨w₂, hw₂⟩ = ⟨w₁, hw₁⟩ := by
      ext1; simp
    have hm := congrArg f h2
    rw [f.map_add_eq_mul, h1, one_mul] at hm
    exact hm.symm
  let Λ₀ : AddChar ↥(W ⊔ V : AddSubgroup G) ℂ :=
    { toFun := fun x =>
        let hx := AddSubgroup.mem_sup.mp x.property
        f ⟨hx.choose, hx.choose_spec.1⟩
      map_zero_eq_one' := by
        have hx := AddSubgroup.mem_sup.mp (W ⊔ V).zero_mem
        obtain ⟨hxW, v, hv, heq⟩ := hx.choose_spec
        have h0 : hx.choose - 0 ∈ V := by
          rw [sub_zero, eq_neg_of_add_eq_zero_left heq]
          exact V.neg_mem hv
        rw [hwell hx.choose 0 hxW W.zero_mem h0]
        exact f.map_zero_eq_one
      map_add_eq_mul' := fun x y => by
        have hx := AddSubgroup.mem_sup.mp x.property
        have hy := AddSubgroup.mem_sup.mp y.property
        have hxy := AddSubgroup.mem_sup.mp ((W ⊔ V).add_mem x.property y.property)
        obtain ⟨hxW, vx, hvx, heqx⟩ := hx.choose_spec
        obtain ⟨hyW, vy, hvy, heqy⟩ := hy.choose_spec
        obtain ⟨hxyW, vxy, hvxy, heqxy⟩ := hxy.choose_spec
        have hsub : hxy.choose - (hx.choose + hy.choose) ∈ V := by
          have hadd : (x : G) + (y : G) = (hx.choose + hy.choose) + (vx + vy) :=
            (congrArg₂ (· + ·) heqx.symm heqy.symm).trans (add_add_add_comm _ _ _ _)
          have heq : hxy.choose - (hx.choose + hy.choose) = vx + vy - vxy := by
            rw [eq_sub_of_add_eq heqxy, hadd, sub_right_comm, add_sub_cancel_left]
          rw [heq]
          exact V.sub_mem (V.add_mem hvx hvy) hvxy
        change f ⟨hxy.choose, hxyW⟩ = f ⟨hx.choose, hxW⟩ * f ⟨hy.choose, hyW⟩
        rw [hwell hxy.choose (hx.choose + hy.choose) hxyW (W.add_mem hxW hyW) hsub]
        exact f.map_add_eq_mul ⟨hx.choose, hxW⟩ ⟨hy.choose, hyW⟩ }
  obtain ⟨Λ, hΛ⟩ := exists_extend_addChar (W ⊔ V) Λ₀
  refine ⟨Λ, fun w hw _ => ?_, fun v hv => ?_⟩
  · have hwsup : w ∈ W ⊔ V := AddSubgroup.mem_sup_left hw
    have hΛw : Λ w = Λ₀ ⟨w, hwsup⟩ :=
      congrArg (fun g : AddChar ↥(W ⊔ V) ℂ => g ⟨w, hwsup⟩) hΛ
    rw [hΛw]
    have hx := AddSubgroup.mem_sup.mp hwsup
    obtain ⟨hxW, v, hv, heq⟩ := hx.choose_spec
    have hsub : hx.choose - w ∈ V :=
      ((neg_sub w hx.choose).symm.trans (congrArg (-·) (eq_sub_of_add_eq' heq).symm)).symm ▸
        V.neg_mem hv
    exact hwell hx.choose w hxW hw hsub
  · have hvsup : v ∈ W ⊔ V := AddSubgroup.mem_sup_right hv
    have hΛv : Λ v = Λ₀ ⟨v, hvsup⟩ :=
      congrArg (fun g : AddChar ↥(W ⊔ V) ℂ => g ⟨v, hvsup⟩) hΛ
    rw [hΛv]
    have hx := AddSubgroup.mem_sup.mp hvsup
    obtain ⟨hxW, v', hv', heq⟩ := hx.choose_spec
    have hsub : hx.choose - 0 ∈ V := by
      rw [sub_zero, eq_sub_of_add_eq heq]
      exact V.sub_mem hv hv'
    rw [show Λ₀ ⟨v, hvsup⟩ = f ⟨hx.choose, hxW⟩ from rfl,
      hwell hx.choose 0 hxW W.zero_mem hsub]
    exact f.map_zero_eq_one

/-- **Abelian-group codeword subspace-avoidance bound**: for an affine group homomorphism
`C(x) = φ(x) + v₀` (`(ι → A) → (P → B)`), kernel `K ⊆ P` with `|K| ≤ δ |P|`, and character
`χ₀ ∈ W_i^` nontrivial on `E_i`, `Pr_{T, X}[V_{Q(T, C(X)) \ K} ⊓ W_i ≤ ker χ₀] ≤ s + ε_c`. -/
theorem subspaceAvoidance_abelian {ι P A B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P] [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Finite B] [DecidableEq B]
    {q : ℕ} (φ : (ι → A) →+ (P → B)) (v₀ : P → B)
    {δ ε_c s : ℝ} {μ : ι → PMF (QueryTree P B (Option A) q)}
    (hμ : IsAdaptiveTreeTargetDecoder (fun x u => φ x u + v₀ u) (fun x i => x i) δ ε_c s μ)
    (i : ι) (K : Finset P) (hK : (K.card : ℝ) ≤ δ * Fintype.card P)
    (χ₀ : AddChar ↥(abelianDualSubgroup φ K ⊔ coordCharSubgroup ι A i) ℂ)
    (hχ₀ : ∃ χ ∈ coordCharSubgroup ι A i,
      ∃ hχ : χ ∈ abelianDualSubgroup φ K ⊔ coordCharSubgroup ι A i, χ₀ ⟨χ, hχ⟩ ≠ 1) :
    (((μ i).bind fun T => (uniformOfFintype (ι → A)).map fun x => (T, x)).toOuterMeasure
      {p | ∀ χ ∈ abelianDualSubgroup φ (p.1.queries (fun u => φ p.2 u + v₀ u) \ K),
        ∀ hχ : χ ∈ abelianDualSubgroup φ K ⊔ coordCharSubgroup ι A i, χ₀ ⟨χ, hχ⟩ = 1}).toReal ≤
      s + ε_c := by
  classical
  let W := abelianDualSubgroup φ K ⊔ coordCharSubgroup ι A i
  have hmem_K : ∀ u ∈ K, ∀ ψ : AddChar B ℂ, dualPosMap φ u ψ ∈ W := fun u hu ψ =>
    AddSubgroup.mem_sup_left (AddSubgroup.mem_iSup_of_mem u
      (AddSubgroup.mem_iSup_of_mem hu ⟨ψ, rfl⟩))
  let evalAt (u : P) (hu : u ∈ K) : AddChar (AddChar B ℂ) ℂ :=
    { toFun := fun ψ => χ₀ ⟨dualPosMap φ u ψ, hmem_K u hu ψ⟩
      map_zero_eq_one' := by
        have hz : (⟨dualPosMap φ u 0, hmem_K u hu 0⟩ : W) = 0 := by ext1; simp
        rw [hz]
        exact χ₀.map_zero_eq_one
      map_add_eq_mul' := fun ψ₁ ψ₂ => by
        rw [← χ₀.map_add_eq_mul]
        rfl }
  let η : P → B := fun u => if hu : u ∈ K then AddChar.doubleDualEquiv.symm (evalAt u hu) else 0
  have hη (u : P) (hu : u ∈ K) (ψ : AddChar B ℂ) :
      ψ (η u) = χ₀ ⟨dualPosMap φ u ψ, hmem_K u hu ψ⟩ := by
    have h1 := congrArg (fun f : AddChar (AddChar B ℂ) ℂ => f ψ)
      (AddChar.doubleDualEmb_doubleDualEquiv_symm_apply (evalAt u hu))
    simpa only [η, hu, ↓reduceDIte, AddChar.doubleDualEmb_apply, evalAt, AddChar.coe_mk] using h1
  let wCorrupt (x : ι → A) (u : P) : B := (φ x u + v₀ u) + η u
  have hw_dist (x : ι → A) : (hammingDist (wCorrupt x) (fun u => φ x u + v₀ u) : ℝ) ≤
      δ * Fintype.card P :=
    (Nat.cast_le.mpr (hammingDist_add_ite_le (fun u => φ x u + v₀ u) K η
      fun u hu => by simp [η, hu])).trans hK
  refine avoidance_prob_le_of_path_shifts hμ i wCorrupt hw_dist
    (fun Q => ∀ χ ∈ abelianDualSubgroup φ (Q \ K), ∀ hχ : χ ∈ W, χ₀ ⟨χ, hχ⟩ = 1)
    fun Q hQ => ?_
  obtain ⟨χ₁, hχ₁E, hχ₁W, hχ₁ne⟩ := hχ₀
  obtain ⟨ψ₁, hψ₁⟩ := (mem_coordCharSubgroup_iff i χ₁).mp hχ₁E
  obtain ⟨Λ, hΛ_W, hΛ_out⟩ :=
    exists_extend_addChar_vanishing (abelianDualSubgroup φ (Q \ K)) W χ₀ hQ
  let z : ι → A := AddChar.doubleDualEquiv.symm Λ
  have hz_eval (χ : AddChar (ι → A) ℂ) : χ z = Λ χ := by
    simpa only [z, AddChar.doubleDualEmb_apply] using
      congrArg (fun f : AddChar (AddChar (ι → A) ℂ) ℂ => f χ)
        (AddChar.doubleDualEmb_doubleDualEquiv_symm_apply Λ)
  refine ⟨z, ?_, fun x u huQ => ?_⟩
  · intro hzi0
    apply hχ₁ne
    rw [← hΛ_W χ₁ hχ₁W hχ₁W, ← hz_eval χ₁, ← hψ₁]
    simp [hzi0]
  · simp only [wCorrupt, map_add, Pi.add_apply]
    have hphi_eq : φ z u = η u := by
      refine AddChar.doubleDualEmb_injective (by
        ext ψ
        simp only [AddChar.doubleDualEmb_apply]
        by_cases huK : u ∈ K
        · calc ψ (φ z u) = dualPosMap φ u ψ z := rfl
            _ = Λ (dualPosMap φ u ψ) := hz_eval _
            _ = χ₀ ⟨dualPosMap φ u ψ, hmem_K u huK ψ⟩ :=
                hΛ_W _ (hmem_K u huK ψ) (hmem_K u huK ψ)
            _ = ψ (η u) := (hη u huK ψ).symm
        · have h0 : η u = 0 := by simp [η, huK]
          rw [h0, AddChar.map_zero_eq_one]
          calc ψ (φ z u) = dualPosMap φ u ψ z := rfl
            _ = Λ (dualPosMap φ u ψ) := hz_eval _
            _ = 1 := hΛ_out _ (AddSubgroup.mem_iSup_of_mem u
                (AddSubgroup.mem_iSup_of_mem (Finset.mem_sdiff.mpr ⟨huQ, huK⟩) ⟨ψ, rfl⟩)))
    rw [hphi_eq, add_right_comm]

private theorem exists_extend_linear_vanishing {E F : Type*} [Field F] [AddCommGroup E]
    [Module F E] (V W : Submodule F E) (f₀ : Module.Dual F W)
    (hker : ∀ x ∈ V, ∀ hx : x ∈ W, f₀ ⟨x, hx⟩ = 0) :
    ∃ Λ : Module.Dual F E,
      (∀ w ∈ W, ∀ hw : w ∈ W, Λ w = f₀ ⟨w, hw⟩) ∧ (∀ v ∈ V, Λ v = 0) := by
  let hsub : W →ₗ[F] (E ⧸ V) := V.mkQ.comp W.subtype
  have hle : LinearMap.ker hsub ≤ LinearMap.ker f₀ := fun w hw => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hw
    exact hker w.val hw w.property
  let g₀ : LinearMap.range hsub →ₗ[F] F :=
    ((LinearMap.ker hsub).liftQ f₀ hle).comp hsub.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := g₀.exists_extend
  refine ⟨g.comp V.mkQ, fun w hw _ => ?_, fun v hv => ?_⟩
  · have hmem : hsub ⟨w, hw⟩ ∈ LinearMap.range hsub := ⟨⟨w, hw⟩, rfl⟩
    have hmk : g (hsub ⟨w, hw⟩) = g₀ ⟨hsub ⟨w, hw⟩, hmem⟩ :=
      congrArg (fun k : LinearMap.range hsub →ₗ[F] F => k ⟨hsub ⟨w, hw⟩, hmem⟩) hg
    change g (hsub ⟨w, hw⟩) = f₀ ⟨w, hw⟩
    rw [hmk]
    dsimp only [g₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hv,
      map_zero]

/-- **Sharpened `F`-linear codeword subspace-avoidance bound**: for an affine `F`-linear map
`C(x) = φ(x) + v₀` (`(κ → F) → (P → B)`), kernel `K ⊆ P` with `|K| ≤ δ |P|`, and linear
functional `f₀ : W_j →ₗ[F] F` with `f₀(e_j*) = 1`,
`Pr_{T, X}[Ṽ_{Q(T, C(X)) \ K} ⊓ W_j ≤ ker f₀] ≤ s + ε_c`. -/
theorem subspaceAvoidance_fieldLinear {κ P F B : Type} [Fintype κ] [DecidableEq κ]
    [Fintype P] [DecidableEq P] [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup B] [Module F B] [Finite B] [DecidableEq B]
    {q : ℕ} (φ : (κ → F) →ₗ[F] (P → B)) (v₀ : P → B)
    {δ ε_c s : ℝ} {μ : κ → PMF (QueryTree P B (Option F) q)}
    (hμ : IsAdaptiveTreeTargetDecoder (fun x u => φ x u + v₀ u) (fun x j => x j) δ ε_c s μ)
    (j : κ) (K : Finset P) (hK : (K.card : ℝ) ≤ δ * Fintype.card P)
    (f₀ : Module.Dual F ↥(linearDualSubmodule φ K ⊔
      Submodule.span F {LinearMap.proj (R := F) (φ := fun _ : κ => F) j}))
    (hf₀ : f₀ ⟨LinearMap.proj (R := F) (φ := fun _ : κ => F) j,
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩ = 1) :
    (((μ j).bind fun T => (uniformOfFintype (κ → F)).map fun x => (T, x)).toOuterMeasure
      {p | ∀ f ∈ linearDualSubmodule φ (p.1.queries (fun u => φ p.2 u + v₀ u) \ K),
        ∀ hf : f ∈ linearDualSubmodule φ K ⊔
          Submodule.span F {LinearMap.proj (R := F) (φ := fun _ : κ => F) j},
          f₀ ⟨f, hf⟩ = 0}).toReal ≤ s + ε_c := by
  classical
  let W := linearDualSubmodule φ K ⊔
    Submodule.span F {LinearMap.proj (R := F) (φ := fun _ : κ => F) j}
  have hmem_K : ∀ u ∈ K, ∀ ψ : Module.Dual F B, linearDualPosMap φ u ψ ∈ W := fun u hu ψ =>
    Submodule.mem_sup_left (Submodule.mem_iSup_of_mem u
      (Submodule.mem_iSup_of_mem hu ⟨ψ, rfl⟩))
  let evalAt (u : P) (hu : u ∈ K) : Module.Dual F (Module.Dual F B) :=
    { toFun := fun ψ => f₀ ⟨linearDualPosMap φ u ψ, hmem_K u hu ψ⟩
      map_add' := fun ψ₁ ψ₂ => by
        rw [← map_add f₀]
        rfl
      map_smul' := fun c ψ => by
        simp only [RingHom.id_apply]
        rw [← map_smul f₀ c]
        rfl }
  let η : P → B := fun u => if hu : u ∈ K then (Module.evalEquiv F B).symm (evalAt u hu) else 0
  have hη (u : P) (hu : u ∈ K) (ψ : Module.Dual F B) :
      ψ (η u) = f₀ ⟨linearDualPosMap φ u ψ, hmem_K u hu ψ⟩ := by
    have h1 := congrArg (fun g : Module.Dual F (Module.Dual F B) => g ψ)
      ((Module.evalEquiv F B).apply_symm_apply (evalAt u hu))
    simpa only [η, hu, ↓reduceDIte, Module.evalEquiv_apply, Module.Dual.eval_apply,
      evalAt, LinearMap.coe_mk, AddHom.coe_mk] using h1
  let wCorrupt (x : κ → F) (u : P) : B := (φ x u + v₀ u) + η u
  have hw_dist (x : κ → F) : (hammingDist (wCorrupt x) (fun u => φ x u + v₀ u) : ℝ) ≤
      δ * Fintype.card P :=
    (Nat.cast_le.mpr (hammingDist_add_ite_le (fun u => φ x u + v₀ u) K η
      fun u hu => by simp [η, hu])).trans hK
  refine avoidance_prob_le_of_path_shifts hμ j wCorrupt hw_dist
    (fun Q => ∀ f ∈ linearDualSubmodule φ (Q \ K), ∀ hf : f ∈ W, f₀ ⟨f, hf⟩ = 0)
    fun Q hQ => ?_
  obtain ⟨Λ, hΛ_W, hΛ_out⟩ := exists_extend_linear_vanishing (linearDualSubmodule φ (Q \ K)) W f₀ hQ
  let z : κ → F := (Module.evalEquiv F (κ → F)).symm Λ
  have hz_eval (f : Module.Dual F (κ → F)) : f z = Λ f := by
    simpa only [z, Module.evalEquiv_apply, Module.Dual.eval_apply] using
      congrArg (fun g : Module.Dual F (Module.Dual F (κ → F)) => g f)
        ((Module.evalEquiv F (κ → F)).apply_symm_apply Λ)
  refine ⟨z, ?_, fun x u huQ => ?_⟩
  · have hej : LinearMap.proj (R := F) (φ := fun _ : κ => F) j ∈ W :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    have hzj : z j = 1 := by
      calc z j = LinearMap.proj (R := F) (φ := fun _ : κ => F) j z := rfl
        _ = Λ (LinearMap.proj (R := F) (φ := fun _ : κ => F) j) := hz_eval _
        _ = f₀ ⟨_, hej⟩ := hΛ_W _ hej hej
        _ = 1 := hf₀
    rw [hzj]
    exact one_ne_zero
  · simp only [wCorrupt, map_add, Pi.add_apply]
    have hphi_eq : φ z u = η u := by
      refine (Module.bijective_dual_eval F B).1 (LinearMap.ext fun ψ => ?_)
      simp only [Module.Dual.eval_apply]
      by_cases huK : u ∈ K
      · calc ψ (φ z u) = linearDualPosMap φ u ψ z := rfl
          _ = Λ (linearDualPosMap φ u ψ) := hz_eval _
          _ = f₀ ⟨linearDualPosMap φ u ψ, hmem_K u huK ψ⟩ :=
              hΛ_W _ (hmem_K u huK ψ) (hmem_K u huK ψ)
          _ = ψ (η u) := (hη u huK ψ).symm
      · have h0 : η u = 0 := by simp [η, huK]
        rw [h0, map_zero]
        calc ψ (φ z u) = linearDualPosMap φ u ψ z := rfl
          _ = Λ (linearDualPosMap φ u ψ) := hz_eval _
          _ = 0 := hΛ_out _ (Submodule.mem_iSup_of_mem u
              (Submodule.mem_iSup_of_mem (Finset.mem_sdiff.mpr ⟨huQ, huK⟩) ⟨ψ, rfl⟩))
    rw [hphi_eq, add_right_comm]

end Cslib.Code
