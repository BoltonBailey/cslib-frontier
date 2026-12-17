/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurFirst

import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurSecond
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Frobenius–Schur Indicator and Involution Count

Develops the Frobenius–Schur indicator `ν(ρ) = |G|⁻¹ ∑ g, χ_ρ(g ^ 2)` and `G`-invariant bilinear
forms over arbitrary algebraically closed fields `K` with `(|G| : K) ≠ 0`, strictly without `Real`
or `Complex`.

## Main definitions

* `Cslib.RepresentationTheory.CharactersAndMackey.frobeniusSchurInd`: the Frobenius–Schur indicator
  `ν(ρ) = |G|⁻¹ ∑ g, ρ.character (g ^ 2)`.
* `Cslib.RepresentationTheory.CharactersAndMackey.IsGInvBilin`: `G`-invariance of a bilinear form
  `B : V →ₗ[K] V →ₗ[K] K`.

## Main results

* `Cslib.RepresentationTheory.CharactersAndMackey.frobenius_schur_indicator_and_involution_count`:
  in coprime characteristic `≠ 2`, `ν(ρ) ∈ {-1, 0, 1}` classifies nonzero `G`-invariant symmetric
  vs. alternating bilinear forms (with `ν = -1 → Even (finrank K V)` and `ν = 0 ↔ ¬ ρ ≃ ρ^*`);
  and in every coprime characteristic (including `char K = 2` for odd `|G|`),
  `∑ ν(S.rep i) * d i = #{g : G | g ^ 2 = 1}`.

## Implementation notes

* Bilinear forms on `V` are transported via `Module.finBasis K V` to `Matrix (Fin d) (Fin d) K`
  carrying the congruence representation `A ↦ (M g⁻¹)ᵀ * A * M g⁻¹`, which splits into symmetric
  and skew-symmetric subrepresentations when `(2 : K) ≠ 0`.
* Computing `trace (transpose ∘ ρM g) = χ_ρ((g⁻¹)^2)` yields `ν(ρ) = dim(Sym^G) - dim(Alt^G)`,
  while Schur's lemma bounds `dim(Sym^G) + dim(Alt^G) = dim Hom_G(ρ, ρ^*) ≤ 1`.
* Evenness of `Module.finrank K V` for `ν = -1` follows by hyperbolic-plane induction on a
  nondegenerate alternating bilinear form (`even_finrank_of_nondeg_alt`).

## References

* G. Frobenius, I. Schur, *Über die reellen Darstellungen der endlichen Gruppen*, Sitzungsber.
  Preuss. Akad. Wiss. Berlin (1906)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RepresentationTheory.CharactersAndMackey

open scoped BigOperators

universe u v w

/-! ### Core definitions -/

/-- The Frobenius–Schur indicator `ν(ρ) = |G|⁻¹ ∑_{g : G} χ_ρ(g ^ 2)`. -/
@[expose] noncomputable def frobeniusSchurInd {K : Type u} {G : Type v} {V : Type w}
    [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) : K :=
  (Fintype.card G : K)⁻¹ * ∑ g : G, Representation.character ρ (g ^ 2)

/-- `G`-invariance of a bilinear form `B : V →ₗ[K] V →ₗ[K] K`. -/
@[expose] def IsGInvBilin {K : Type u} {G : Type v} {V : Type w} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) (B : V →ₗ[K] V →ₗ[K] K) : Prop :=
  ∀ (g : G) (u v : V), B (ρ g u) (ρ g v) = B u v

/-! ### Dual irreducibility, alternating dimension parity, and bilinear matrix congruence -/

/-- The dual of a finite-dimensional irreducible representation is irreducible. -/
private theorem isIrred_dualGroupRep {K : Type u} {G : Type v} {V : Type w}
    [Field K] [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ρ : Representation K G V} (hρ : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (Representation.dual ρ) := by
  have hntV : Nontrivial V := ((isIrreducible_iff _).mp hρ).left
  have hdim_dual : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
    Subspace.dual_finrank_eq
  have hntD : Nontrivial (Module.Dual K V) :=
    Module.nontrivial_of_finrank_pos (hdim_dual.symm ▸ Module.finrank_pos)
  rw [isIrreducible_iff]
  refine ⟨hntD, fun W hW => ?_⟩
  let W_ann : Submodule K V :=
    { carrier := {v : V | ∀ φ ∈ W, φ v = 0}
      zero_mem' := fun φ _ => map_zero φ
      add_mem' := fun ha hb φ hφ => by rw [map_add, ha φ hφ, hb φ hφ, add_zero]
      smul_mem' := fun c _ hv φ hφ => by rw [map_smul, hv φ hφ, smul_zero] }
  have hW_ann_inv : ∀ g : G, ∀ v ∈ W_ann, ρ g v ∈ W_ann := by
    intro g v hv φ hφ
    have hact : (Representation.dual ρ) g⁻¹ φ ∈ W := hW g⁻¹ φ hφ
    have h0 := hv ((Representation.dual ρ) g⁻¹ φ) hact
    change φ (ρ (g⁻¹)⁻¹ v) = 0 at h0
    rwa [inv_inv] at h0
  rcases ((isIrreducible_iff ρ).mp hρ).right W_ann hW_ann_inv with hbot | htop
  · right
    -- `W_ann = ⊥` makes evaluation `V →ₗ Dual K W` injective, forcing `dim W = dim V`.
    let ev : V →ₗ[K] Module.Dual K W :=
      { toFun := fun v =>
          { toFun := fun φ => φ.val v
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_add' := fun v₁ v₂ => LinearMap.ext fun φ => map_add φ.val v₁ v₂
        map_smul' := fun c v => LinearMap.ext fun φ => map_smul φ.val c v }
    have hev_inj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hv_ann : v ∈ W_ann := fun φ hφ =>
        LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨φ, hφ⟩
      rwa [hbot, Submodule.mem_bot] at hv_ann
    have hle : Module.finrank K V ≤ Module.finrank K W := by
      have h1 : Module.finrank K (LinearMap.range ev) = Module.finrank K V :=
        LinearMap.finrank_range_of_inj hev_inj
      have h2 : Module.finrank K (LinearMap.range ev) ≤ Module.finrank K (W →ₗ[K] K) :=
        Submodule.finrank_le _
      have h3 : Module.finrank K (W →ₗ[K] K) = Module.finrank K W :=
        Subspace.dual_finrank_eq (K := K) (V := W)
      omega
    have hfin_eq : Module.finrank K W = Module.finrank K (Module.Dual K V) :=
      le_antisymm (Submodule.finrank_le W) (hdim_dual.symm ▸ hle)
    exact Submodule.eq_top_of_finrank_eq hfin_eq
  · left
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    ext v
    exact (htop ▸ Submodule.mem_top : v ∈ W_ann) φ hφ

/-- A finite-dimensional space carrying a nondegenerate alternating bilinear form has even
dimension, proved by peeling off symplectic hyperbolic planes. -/
private theorem even_finrank_of_nondeg_alt {K : Type u} [Field K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = n →
      ∀ (B : V →ₗ[K] V →ₗ[K] K), LinearMap.IsAlt B →
        (∀ u : V, (∀ v : V, B u v = 0) → u = 0) → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim B halt hnd
    by_cases h0 : n = 0
    · subst h0
      exact ⟨0, rfl⟩
    · have hpos : 0 < Module.finrank K V := by omega
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨e₁, he₁⟩ := exists_ne (0 : V)
      have hex₂ : ∃ e₂ : V, B e₁ e₂ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact he₁ (hnd e₁ hall)
      obtain ⟨e₂, he₂⟩ := hex₂
      let f₂ := (B e₁ e₂)⁻¹ • e₂
      have hf12 : B e₁ f₂ = 1 := by
        dsimp only [f₂]
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ he₂]
      have hskew : ∀ u v : V, B u v = -B v u := fun u v => by
        have h := halt (u + v)
        rw [map_add (B (u + v)), map_add B u v, LinearMap.add_apply, LinearMap.add_apply,
          halt u, halt v, zero_add, add_zero] at h
        exact eq_neg_of_add_eq_zero_right h
      have hf21 : B f₂ e₁ = -1 := by rw [hskew, hf12]
      let W : Submodule K V :=
        { carrier := {w : V | B e₁ w = 0 ∧ B f₂ w = 0}
          zero_mem' := ⟨map_zero _, map_zero _⟩
          add_mem' := fun ha hb => ⟨by rw [map_add, ha.left, hb.left, add_zero],
            by rw [map_add, ha.right, hb.right, add_zero]⟩
          smul_mem' := fun a _ hw => ⟨by rw [map_smul, hw.left, smul_zero],
            by rw [map_smul, hw.right, smul_zero]⟩ }
      let eSplit : V ≃ₗ[K] (K × K) × W :=
        { toFun := fun v =>
            ((-B f₂ v, B e₁ v),
              ⟨v - (-B f₂ v) • e₁ - (B e₁ v) • f₂,
                ⟨by
                  simp only [map_sub, map_smul, smul_eq_mul, halt e₁, hf12]
                  ring,
                 by
                  simp only [map_sub, map_smul, smul_eq_mul, halt f₂, hf21]
                  ring⟩⟩)
          invFun := fun ⟨⟨a, b⟩, w⟩ => a • e₁ + b • f₂ + w.val
          map_add' := fun v₁ v₂ => Prod.ext
            (Prod.ext (by
              change -(B f₂ (v₁ + v₂)) = -(B f₂ v₁) + -(B f₂ v₂)
              rw [map_add]
              ring) (map_add (B e₁) v₁ v₂))
            (Subtype.ext <| by
              change (v₁ + v₂) - (-B f₂ (v₁ + v₂)) • e₁ - (B e₁ (v₁ + v₂)) • f₂ =
                (v₁ - (-B f₂ v₁) • e₁ - (B e₁ v₁) • f₂) +
                  (v₂ - (-B f₂ v₂) • e₁ - (B e₁ v₂) • f₂)
              simp only [map_add, add_smul, neg_add, sub_eq_add_neg]
              abel)
          map_smul' := fun a v => Prod.ext
            (Prod.ext (by simp [map_smul]) (by simp [map_smul]))
            (Subtype.ext <| by simp [map_smul, smul_sub, smul_smul])
          left_inv := fun v => by
            simp only [sub_eq_add_neg]
            abel
          right_inv := fun ⟨⟨a, b⟩, ⟨w, hw1, hw2⟩⟩ => by
            have h1 : B f₂ (a • e₁ + b • f₂ + w) = -a := by
              simp only [map_add, map_smul, smul_eq_mul, halt f₂, hf21, hw2]
              ring
            have h2 : B e₁ (a • e₁ + b • f₂ + w) = b := by
              simp only [map_add, map_smul, smul_eq_mul, halt e₁, hf12, hw1]
              ring
            refine Prod.ext (Prod.ext (by simp [h1]) (by simp [h2])) (Subtype.ext ?_)
            change (a • e₁ + b • f₂ + w) - (-B f₂ (a • e₁ + b • f₂ + w)) • e₁ -
              (B e₁ (a • e₁ + b • f₂ + w)) • f₂ = w
            rw [h1, h2, neg_neg]
            abel }
      have hdim_W : Module.finrank K W + 2 = n := by
        have h := eSplit.finrank_eq
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim] at h
        omega
      let BW : W →ₗ[K] W →ₗ[K] K :=
        { toFun := fun w₁ => (B w₁.val).comp W.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [map_add]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [map_smul] }
      have hBW_nd : ∀ u : W, (∀ w : W, BW u w = 0) → u = 0 := by
        intro u hu
        apply Subtype.ext
        apply hnd u.val
        intro v
        have hv : v = (-B f₂ v) • e₁ + (B e₁ v) • f₂ + (eSplit v).snd.val :=
          (eSplit.left_inv v).symm
        have h1 : B u.val ((-B f₂ v) • e₁) = 0 := by
          rw [map_smul, hskew u.val e₁, u.property.left, neg_zero, smul_zero]
        have h2 : B u.val ((B e₁ v) • f₂) = 0 := by
          rw [map_smul, hskew u.val f₂, u.property.right, neg_zero, smul_zero]
        rw [hv, map_add, map_add, h1, h2, zero_add, zero_add]
        exact hu (eSplit v).snd
      obtain ⟨k, hk⟩ := ih (Module.finrank K W) (by omega) rfl BW (fun w => halt w.val) hBW_nd
      exact ⟨k + 1, by omega⟩

/-! ### Bilinear-form matrix congruence and symmetric/alternating decomposition -/

section BilinearMatrixCongruence

variable {K : Type u} {G : Type v} {V : Type w}
  [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- Submodule of symmetric `d × d` matrices over `K`. -/
private def symMatrixSubmodule (K : Type u) [Field K] (d : ℕ) :
    Submodule K (Matrix (Fin d) (Fin d) K) where
  carrier := {A | A.transpose = A}
  zero_mem' := Matrix.transpose_zero
  add_mem' {A₁ A₂} h₁ h₂ := by
    change (A₁ + A₂).transpose = _
    rw [Matrix.transpose_add, h₁, h₂]
  smul_mem' c {A} hA := by
    change (c • A).transpose = _
    rw [Matrix.transpose_smul, hA]

/-- Submodule of skew-symmetric `d × d` matrices over `K`. -/
private def altMatrixSubmodule (K : Type u) [Field K] (d : ℕ) :
    Submodule K (Matrix (Fin d) (Fin d) K) where
  carrier := {A | A.transpose = -A}
  zero_mem' := by
    change (0 : Matrix (Fin d) (Fin d) K).transpose = -0
    rw [Matrix.transpose_zero, neg_zero]
  add_mem' {A₁ A₂} h₁ h₂ := by
    change (A₁ + A₂).transpose = -(A₁ + A₂)
    rw [Matrix.transpose_add, h₁, h₂, neg_add]
  smul_mem' c {A} hA := by
    change (c • A).transpose = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

private theorem matrixSymAltEquiv_right_inv {d : ℕ} (h2 : (2 : K) ≠ 0)
    (A₁ : symMatrixSubmodule K d) (A₂ : altMatrixSubmodule K d) :
    ((2 : K)⁻¹ • ((A₁.val + A₂.val) + (A₁.val + A₂.val).transpose) = A₁.val) ∧
    ((2 : K)⁻¹ • ((A₁.val + A₂.val) - (A₁.val + A₂.val).transpose) = A₂.val) := by
  have h1 : A₁.val.transpose = A₁.val := A₁.property
  have h2' : A₂.val.transpose = -A₂.val := A₂.property
  constructor
  · ext i j
    rw [Matrix.transpose_add, h1, h2']
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    field_simp [h2]
    ring
  · ext i j
    rw [Matrix.transpose_add, h1, h2']
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    field_simp [h2]
    ring

/-- When `(2 : K) ≠ 0`, `Matrix (Fin d) (Fin d) K` splits into symmetric and skew-symmetric parts.
-/
private noncomputable def matrixSymAltEquiv (d : ℕ) (h2 : (2 : K) ≠ 0) :
    Matrix (Fin d) (Fin d) K ≃ₗ[K] symMatrixSubmodule K d × altMatrixSubmodule K d where
  toFun A :=
    (⟨(2 : K)⁻¹ • (A + A.transpose), by
        change ((2 : K)⁻¹ • (A + A.transpose)).transpose = _
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩,
     ⟨(2 : K)⁻¹ • (A - A.transpose), by
        change ((2 : K)⁻¹ • (A - A.transpose)).transpose = -((2 : K)⁻¹ • (A - A.transpose))
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
          ← smul_neg, neg_sub]⟩)
  invFun p := p.fst.val + p.snd.val
  map_add' A₁ A₂ := Prod.ext
    (Subtype.ext <| Matrix.ext fun i j => by
      change (2 : K)⁻¹ * ((A₁ i j + A₂ i j) + (A₁ j i + A₂ j i)) =
        (2 : K)⁻¹ * (A₁ i j + A₁ j i) + (2 : K)⁻¹ * (A₂ i j + A₂ j i)
      ring)
    (Subtype.ext <| Matrix.ext fun i j => by
      change (2 : K)⁻¹ * ((A₁ i j + A₂ i j) - (A₁ j i + A₂ j i)) =
        (2 : K)⁻¹ * (A₁ i j - A₁ j i) + (2 : K)⁻¹ * (A₂ i j - A₂ j i)
      ring)
  map_smul' c A := Prod.ext
    (Subtype.ext <| Matrix.ext fun i j => by
      change (2 : K)⁻¹ * (c * A i j + c * A j i) = c * ((2 : K)⁻¹ * (A i j + A j i))
      ring)
    (Subtype.ext <| Matrix.ext fun i j => by
      change (2 : K)⁻¹ * (c * A i j - c * A j i) = c * ((2 : K)⁻¹ * (A i j - A j i))
      ring)
  left_inv A := Matrix.ext fun i j => by
    change (2 : K)⁻¹ * (A i j + A j i) + (2 : K)⁻¹ * (A i j - A j i) = A i j
    field_simp [h2]
    ring
  right_inv := fun ⟨A₁, A₂⟩ => Prod.ext
    (Subtype.ext (matrixSymAltEquiv_right_inv h2 A₁ A₂).left)
    (Subtype.ext (matrixSymAltEquiv_right_inv h2 A₁ A₂).right)

/-- Transport of bilinear forms on `V` to `d × d` matrices via `Module.finBasis K V`. -/
private noncomputable def bilinMatrixEquiv [FiniteDimensional K V] :
    (V →ₗ[K] V →ₗ[K] K) ≃ₗ[K] Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K :=
  let b := Module.finBasis K V
  { toFun := fun B i j => B (b i) (b j)
    invFun := fun A =>
      { toFun := fun u =>
          { toFun := fun v => ∑ i, ∑ j, b.repr u i * A i j * b.repr v j
            map_add' := fun v₁ v₂ => by
              simp only [map_add, add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              sum_ring [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply] }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
            add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u => LinearMap.ext fun v => by
          sum_ring [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            smul_apply, smul_eq_mul, RingHom.id_apply] }
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun B => by
      apply b.ext
      intro i
      apply b.ext
      intro j
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.repr_self, Finsupp.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          simp [hj']
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => by simp [hi']
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    right_inv := fun A => by
      ext i j
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.repr_self, Finsupp.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          simp [hj']
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => by simp [hi']
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot }

/-- Matrix congruence representation `A ↦ (M g⁻¹)ᵀ * A * M g⁻¹` induced by `ρ` in `finBasis`. -/
private noncomputable def bilinMatrixRep [FiniteDimensional K V] (ρ : Representation K G V) :
    Representation K G (Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K) :=
  let b := Module.finBasis K V
  let M_act (g : G) := LinearMap.toMatrix b b (ρ g)
  { toFun := fun g =>
      { toFun := fun A => (M_act g⁻¹).transpose * A * M_act g⁻¹
        map_add' := fun A₁ A₂ => by rw [mul_add, add_mul]
        map_smul' := fun c A => by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          rfl }
    map_one' := by
      apply LinearMap.ext
      intro A
      have h1 : M_act 1 = 1 := by
        dsimp only [M_act]
        rw [map_one, Module.End.one_eq_id, LinearMap.toMatrix_id]
      change (M_act 1⁻¹).transpose * A * M_act 1⁻¹ = A
      rw [inv_one, h1, Matrix.transpose_one, one_mul, mul_one]
    map_mul' := fun g₁ g₂ => by
      apply LinearMap.ext
      intro A
      have hmul : M_act (g₁ * g₂)⁻¹ = M_act g₂⁻¹ * M_act g₁⁻¹ := by
        dsimp only [M_act]
        rw [mul_inv_rev, ρ.map_mul, LinearMap.toMatrix_mul]
      change (M_act (g₁ * g₂)⁻¹).transpose * A * M_act (g₁ * g₂)⁻¹ =
        (M_act g₁⁻¹).transpose * ((M_act g₂⁻¹).transpose * A * M_act g₂⁻¹) * M_act g₁⁻¹
      rw [hmul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc] }

private theorem bilinMatrixEquiv_act [FiniteDimensional K V] (ρ : Representation K G V)
    (g : G) (B : V →ₗ[K] V →ₗ[K] K) :
    bilinMatrixEquiv ((Representation.linHom ρ (Representation.dual ρ)) g B) =
      bilinMatrixRep ρ g (bilinMatrixEquiv B) := by
  let b := Module.finBasis K V
  ext i j
  change B (ρ g⁻¹ (b i)) (ρ g⁻¹ (b j)) =
    ((LinearMap.toMatrix b b (ρ g⁻¹)).transpose * bilinMatrixEquiv B *
      LinearMap.toMatrix b b (ρ g⁻¹)) i j
  conv_lhs => rw [← b.sum_repr (ρ g⁻¹ (b i)), ← b.sum_repr (ρ g⁻¹ (b j))]
  have heMat (k l) : bilinMatrixEquiv B k l = B (b k) (b l) := rfl
  sum_ring [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, heMat, LinearMap.toMatrix_apply]

private theorem symMatrixSubmodule_inv [FiniteDimensional K V] (ρ : Representation K G V)
    (g : G) (A : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K)
    (hA : A ∈ symMatrixSubmodule K (Module.finrank K V)) :
    bilinMatrixRep ρ g A ∈ symMatrixSubmodule K (Module.finrank K V) := by
  let b := Module.finBasis K V
  change ((LinearMap.toMatrix b b (ρ g⁻¹)).transpose * A *
      LinearMap.toMatrix b b (ρ g⁻¹)).transpose =
    (LinearMap.toMatrix b b (ρ g⁻¹)).transpose * A * LinearMap.toMatrix b b (ρ g⁻¹)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]

private theorem altMatrixSubmodule_inv [FiniteDimensional K V] (ρ : Representation K G V)
    (g : G) (A : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K)
    (hA : A ∈ altMatrixSubmodule K (Module.finrank K V)) :
    bilinMatrixRep ρ g A ∈ altMatrixSubmodule K (Module.finrank K V) := by
  let b := Module.finBasis K V
  change ((LinearMap.toMatrix b b (ρ g⁻¹)).transpose * A *
      LinearMap.toMatrix b b (ρ g⁻¹)).transpose =
    -((LinearMap.toMatrix b b (ρ g⁻¹)).transpose * A * LinearMap.toMatrix b b (ρ g⁻¹))
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Difference of characters on symmetric and alternating matrix subrepresentations equals
`ρ.character ((g⁻¹) ^ 2)`. -/
private theorem character_sym_sub_alt_eq_sq [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    (ρ : Representation K G V) (g : G) :
    (subRep (bilinMatrixRep ρ) (symMatrixSubmodule K (Module.finrank K V))
        (symMatrixSubmodule_inv ρ)).character g -
      (subRep (bilinMatrixRep ρ) (altMatrixSubmodule K (Module.finrank K V))
        (altMatrixSubmodule_inv ρ)).character g =
      ρ.character ((g⁻¹) ^ 2) := by
  let d := Module.finrank K V
  let b := Module.finBasis K V
  let M_act (x : G) := LinearMap.toMatrix b b (ρ x)
  let eSplitM := matrixSymAltEquiv (K := K) d h2
  let transLin : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
  -- Step 1: Identify `χ_Sym(g) - χ_Alt(g)` with `trace (transpose ∘ bilinMatrixRep ρ g)`.
  have hconj : eSplitM.conj (transLin.comp (bilinMatrixRep ρ g)) =
      LinearMap.prodMap
        ((subRep (bilinMatrixRep ρ) (symMatrixSubmodule K d) (symMatrixSubmodule_inv ρ)) g)
        (-((subRep (bilinMatrixRep ρ) (altMatrixSubmodule K d) (altMatrixSubmodule_inv ρ)) g)) := by
    apply LinearMap.ext
    rintro ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩⟩
    have h1 : ((M_act g⁻¹).transpose * A₁ * M_act g⁻¹).transpose =
        (M_act g⁻¹).transpose * A₁ * M_act g⁻¹ := symMatrixSubmodule_inv ρ g A₁ hA₁
    have h2' : ((M_act g⁻¹).transpose * A₂ * M_act g⁻¹).transpose =
        -((M_act g⁻¹).transpose * A₂ * M_act g⁻¹) := altMatrixSubmodule_inv ρ g A₂ hA₂
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      change ((2 : K)⁻¹ • (((M_act g⁻¹).transpose * (A₁ + A₂) * M_act g⁻¹).transpose +
          ((M_act g⁻¹).transpose * (A₁ + A₂) * M_act g⁻¹))) i j =
        ((M_act g⁻¹).transpose * A₁ * M_act g⁻¹) i j
      rw [mul_add, add_mul, Matrix.transpose_add, h1, h2']
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
      field_simp [h2]
      ring
    · apply Subtype.ext
      ext i j
      change ((2 : K)⁻¹ • (((M_act g⁻¹).transpose * (A₁ + A₂) * M_act g⁻¹).transpose -
          ((M_act g⁻¹).transpose * (A₁ + A₂) * M_act g⁻¹))) i j =
        -(((M_act g⁻¹).transpose * A₂ * M_act g⁻¹) i j)
      rw [mul_add, add_mul, Matrix.transpose_add, h1, h2']
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
        smul_eq_mul]
      field_simp [h2]
      ring
  have h1 : (subRep (bilinMatrixRep ρ) (symMatrixSubmodule K d)
        (symMatrixSubmodule_inv ρ)).character g -
      (subRep (bilinMatrixRep ρ) (altMatrixSubmodule K d)
        (altMatrixSubmodule_inv ρ)).character g =
      LinearMap.trace K (Matrix (Fin d) (Fin d) K) (transLin.comp (bilinMatrixRep ρ g)) := by
    rw [← LinearMap.trace_conj' (transLin.comp (bilinMatrixRep ρ g)) eSplitM, hconj,
      LinearMap.trace_prodMap',
      ← neg_one_smul K ((subRep (bilinMatrixRep ρ) (altMatrixSubmodule K d)
        (altMatrixSubmodule_inv ρ)) g),
      map_smul, neg_one_smul, ← sub_eq_add_neg]
    rfl
  rw [h1]
  -- Step 2: Evaluate `trace (transpose ∘ bilinMatrixRep ρ g)` in the standard matrix basis.
  let eFlat : Matrix (Fin d) (Fin d) K ≃ₗ[K] (Fin d × Fin d → K) :=
    { toFun := fun A p => A p.fst p.snd
      invFun := fun f i j => f (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let bM := (Pi.basisFun K (Fin d × Fin d)).map eFlat.symm
  rw [LinearMap.trace_eq_matrix_trace K bM, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_prod_type]
  dsimp only [Representation.character]
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, sq, ρ.map_mul, LinearMap.toMatrix_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrepr : ∀ (A : Matrix (Fin d) (Fin d) K), bM.repr A (i, j) = A i j := fun A => by
    dsimp only [bM]
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr]
    rfl
  rw [hrepr]
  change (((M_act g⁻¹).transpose * bM (i, j) * M_act g⁻¹).transpose) i j =
    M_act g⁻¹ i j * M_act g⁻¹ j i
  rw [Matrix.transpose_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  have hstd : ∀ p q : Fin d, bM (i, j) p q = if p = i ∧ q = j then 1 else 0 := fun p q => by
    dsimp only [bM]
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change (Pi.single (i, j) (1 : K) : Fin d × Fin d → K) (p, q) = _
    simp [Pi.single_apply, Prod.mk.injEq, eq_comm]
  simp_rw [hstd]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro p _ hp
      simp [hp]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  · intro q _ hq
    rw [Finset.sum_eq_zero (fun p _ => by simp [hq]), zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

/-- The sum of dimensions of `G`-invariant symmetric and alternating matrices equals
`Module.finrank K (ρ.IntertwiningMap ρ.dual)`. -/
private theorem finrank_sym_add_alt_invariants [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    (ρ : Representation K G V) :
    Module.finrank K (subRep (bilinMatrixRep ρ) (symMatrixSubmodule K (Module.finrank K V))
        (symMatrixSubmodule_inv ρ)).invariants +
      Module.finrank K (subRep (bilinMatrixRep ρ) (altMatrixSubmodule K (Module.finrank K V))
        (altMatrixSubmodule_inv ρ)).invariants =
      Module.finrank K (Representation.IntertwiningMap ρ (Representation.dual ρ)) := by
  let d := Module.finrank K V
  let b := Module.finBasis K V
  let M_act (x : G) := LinearMap.toMatrix b b (ρ x)
  let SymM := symMatrixSubmodule K d
  let AltM := altMatrixSubmodule K d
  let eSplitM := matrixSymAltEquiv (K := K) d h2
  let hfixed_iso : Representation.invariants (Representation.linHom ρ (Representation.dual ρ)) ≃ₗ[K]
      Representation.invariants (bilinMatrixRep ρ) :=
    { toFun := fun B => ⟨bilinMatrixEquiv B.val, fun g => by
        rw [← bilinMatrixEquiv_act, B.property g]⟩
      invFun := fun A => ⟨bilinMatrixEquiv.symm A.val, fun g => by
        apply bilinMatrixEquiv.injective
        rw [bilinMatrixEquiv_act, bilinMatrixEquiv.apply_symm_apply, A.property g]⟩
      map_add' := fun _ _ => Subtype.ext ((bilinMatrixEquiv (K := K) (V := V)).map_add _ _)
      map_smul' := fun _ _ => Subtype.ext ((bilinMatrixEquiv (K := K) (V := V)).map_smul _ _)
      left_inv := fun _ => Subtype.ext (bilinMatrixEquiv.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (bilinMatrixEquiv.apply_symm_apply _) }
  let FS : Submodule K (Matrix (Fin d) (Fin d) K) :=
    Representation.invariants (bilinMatrixRep ρ) ⊓ SymM
  let FA : Submodule K (Matrix (Fin d) (Fin d) K) :=
    Representation.invariants (bilinMatrixRep ρ) ⊓ AltM
  let eFS : FS ≃ₗ[K] Representation.invariants (subRep (bilinMatrixRep ρ) SymM
      (symMatrixSubmodule_inv ρ)) :=
    { toFun := fun A => ⟨⟨A.val, A.property.right⟩, fun g => Subtype.ext (A.property.left g)⟩
      invFun := fun A => ⟨A.val.val, ⟨fun g => congrArg Subtype.val (A.property g),
        A.val.property⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eFA : FA ≃ₗ[K] Representation.invariants (subRep (bilinMatrixRep ρ) AltM
      (altMatrixSubmodule_inv ρ)) :=
    { toFun := fun A => ⟨⟨A.val, A.property.right⟩, fun g => Subtype.ext (A.property.left g)⟩
      invFun := fun A => ⟨A.val.val, ⟨fun g => congrArg Subtype.val (A.property g),
        A.val.property⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsup : FS ⊔ FA = Representation.invariants (bilinMatrixRep ρ) := by
    apply le_antisymm
    · exact sup_le inf_le_left inf_le_left
    · intro A hA
      have hg : ∀ g : G, (M_act g⁻¹).transpose * A * M_act g⁻¹ = A := fun g => hA g
      have hgt : ∀ g : G, (M_act g⁻¹).transpose * A.transpose * M_act g⁻¹ = A.transpose := by
        intro g
        have h := congrArg Matrix.transpose (hg g)
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          ← Matrix.mul_assoc] at h
        exact h
      have h1 : (eSplitM A).fst.val ∈ FS :=
        ⟨fun g => by
            change (M_act g⁻¹).transpose * ((2 : K)⁻¹ • (A + A.transpose)) * M_act g⁻¹ =
              (2 : K)⁻¹ • (A + A.transpose)
            rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hg g, hgt g],
          (eSplitM A).fst.property⟩
      have h2' : (eSplitM A).snd.val ∈ FA :=
        ⟨fun g => by
            change (M_act g⁻¹).transpose * ((2 : K)⁻¹ • (A - A.transpose)) * M_act g⁻¹ =
              (2 : K)⁻¹ • (A - A.transpose)
            rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hg g, hgt g],
          (eSplitM A).snd.property⟩
      have heq : (eSplitM A).fst.val + (eSplitM A).snd.val = A := eSplitM.left_inv A
      rw [← heq]
      exact Submodule.add_mem_sup h1 h2'
  have hinf : FS ⊓ FA = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro A hA
    obtain ⟨⟨_, h1⟩, ⟨_, h2'⟩⟩ := hA
    ext i j
    have hij : A i j = -A i j := by
      have := congrFun (congrFun (h1.symm.trans h2') i) j
      simpa using this
    have h2A : (2 : K) * A i j = 0 := by linear_combination hij
    exact (mul_eq_zero.mp h2A).resolve_left h2
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq FS FA
  rw [hsup, hinf, finrank_bot, add_zero] at hadd
  rw [(Representation.invariantsEquivIntertwiningMap ρ (Representation.dual ρ)).symm.finrank_eq,
    hfixed_iso.finrank_eq, hadd, eFS.finrank_eq, eFA.finrank_eq]

/-- Trichotomy and bilinear-form classification of `frobeniusSchurInd ρ` for an irreducible
representation in coprime characteristic `≠ 2`. -/
private theorem frobeniusSchurInd_trichotomy [IsAlgClosed K] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) (h2 : (2 : K) ≠ 0)
    [FiniteDimensional K V] (ρ : Representation K G V) (hirr : Representation.IsIrreducible ρ) :
    (frobeniusSchurInd ρ = 1 ∨ frobeniusSchurInd ρ = 0 ∨ frobeniusSchurInd ρ = -1) ∧
    (frobeniusSchurInd ρ = 1 ↔
      ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ LinearMap.IsSymm B) ∧
    (frobeniusSchurInd ρ = -1 ↔
      ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ LinearMap.IsAlt B) ∧
    (frobeniusSchurInd ρ = -1 → Even (Module.finrank K V)) ∧
    (frobeniusSchurInd ρ = 0 ↔ ¬ Nonempty (ρ.Equiv ρ.dual)) := by
  let d := Module.finrank K V
  let b := Module.finBasis K V
  let SymM := symMatrixSubmodule K d
  let AltM := altMatrixSubmodule K d
  let nS := Module.finrank K
    (subRep (bilinMatrixRep ρ) SymM (symMatrixSubmodule_inv ρ)).invariants
  let nA := Module.finrank K
    (subRep (bilinMatrixRep ρ) AltM (altMatrixSubmodule_inv ρ)).invariants
  -- Step 1: Express `ν(ρ) = nS - nA` and bound `nS + nA ≤ 1`.
  have hnu_eq : frobeniusSchurInd ρ = (nS : K) - (nA : K) := by
    have hS := finrank_invariants_eq_avg hcard
      (subRep (bilinMatrixRep ρ) SymM (symMatrixSubmodule_inv ρ))
    have hA := finrank_invariants_eq_avg hcard
      (subRep (bilinMatrixRep ρ) AltM (altMatrixSubmodule_inv ρ))
    rw [hS, hA, ← mul_sub, ← Finset.sum_sub_distrib]
    dsimp only [SymM, AltM, d]
    simp_rw [character_sym_sub_alt_eq_sq h2 ρ]
    dsimp only [frobeniusSchurInd]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    simp only [Equiv.inv_apply, inv_inv]
  have hsum_nSnA : nS + nA =
      Module.finrank K (Representation.IntertwiningMap ρ (Representation.dual ρ)) :=
    finrank_sym_add_alt_invariants h2 ρ
  have hdual_irred : Representation.IsIrreducible (Representation.dual ρ) :=
    isIrred_dualGroupRep hirr
  have htot_le1 : nS + nA ≤ 1 := by
    rw [hsum_nSnA]
    by_cases hiso : Nonempty (ρ.Equiv (Representation.dual ρ))
    · rw [finrank_intertwiner_irred_iso hirr hiso]
    · rw [finrank_intertwiner_irred_noniso hirr hdual_irred hiso]
      omega
  -- Step 2: Match matrix-space predicates with `IsGInvBilin`, `IsSymm`, and `IsAlt`.
  have hGinv_iff : ∀ B : V →ₗ[K] V →ₗ[K] K,
      bilinMatrixEquiv B ∈ Representation.invariants (bilinMatrixRep ρ) ↔ IsGInvBilin ρ B := by
    intro B
    have h1 : B ∈ Representation.invariants (Representation.linHom ρ (Representation.dual ρ)) ↔
        IsGInvBilin ρ B := by
      constructor
      · intro hB g u v
        have h := LinearMap.congr_fun (LinearMap.congr_fun (hB g⁻¹) u) v
        change B (ρ (g⁻¹)⁻¹ u) (ρ (g⁻¹)⁻¹ v) = B u v at h
        rwa [inv_inv] at h
      · intro hB g
        ext u v
        change B (ρ g⁻¹ u) (ρ g⁻¹ v) = B u v
        exact hB g⁻¹ u v
    rw [← h1]
    constructor
    · intro hA g
      apply bilinMatrixEquiv.injective
      rw [bilinMatrixEquiv_act ρ g B, hA g]
    · intro hB g
      rw [← bilinMatrixEquiv_act ρ g B, hB g]
  have hSymM_iff : ∀ B : V →ₗ[K] V →ₗ[K] K, bilinMatrixEquiv B ∈ SymM ↔ LinearMap.IsSymm B := by
    intro B
    rw [LinearMap.isSymm_def]
    simp only [RingHom.id_apply]
    constructor
    · intro hA u v
      rw [← b.sum_repr u, ← b.sum_repr v]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : B (b j) (b i) = B (b i) (b j) := congrFun (congrFun hA i) j
      rw [hij]
      ring
    · intro hB
      ext i j
      exact hB (b j) (b i)
  have hAltM_iff : ∀ B : V →ₗ[K] V →ₗ[K] K, bilinMatrixEquiv B ∈ AltM ↔ LinearMap.IsAlt B := by
    intro B
    constructor
    · intro hA v
      have hskew_ij : ∀ i j : Fin d, B (b j) (b i) = -B (b i) (b j) := fun i j =>
        congrFun (congrFun hA i) j
      rw [← b.sum_repr v]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      have hsum_neg : (∑ i : Fin d, ∑ j : Fin d, b.repr v i * (b.repr v j * B (b j) (b i))) =
          -(∑ i : Fin d, ∑ j : Fin d, b.repr v i * (b.repr v j * B (b j) (b i))) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hskew_ij j i]
        ring
      have h2s : (2 : K) * (∑ i : Fin d, ∑ j : Fin d,
          b.repr v i * (b.repr v j * B (b j) (b i))) = 0 := by
        linear_combination hsum_neg
      exact (mul_eq_zero.mp h2s).resolve_left h2
    · intro hB
      ext i j
      have h := hB (b i + b j)
      rw [map_add (B (b i + b j)), map_add B (b i) (b j), LinearMap.add_apply,
        LinearMap.add_apply, hB (b i), hB (b j), zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
  have hsub_ne_iff : ∀ (M_sub : Submodule K (Matrix (Fin d) (Fin d) K))
      (hM_inv : ∀ g : G, ∀ A ∈ M_sub, bilinMatrixRep ρ g A ∈ M_sub)
      (P : (V →ₗ[K] V →ₗ[K] K) → Prop)
      (hPM : ∀ B : V →ₗ[K] V →ₗ[K] K, bilinMatrixEquiv B ∈ M_sub ↔ P B),
      (1 ≤ Module.finrank K (subRep (bilinMatrixRep ρ) M_sub hM_inv).invariants) ↔
        ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ P B := by
    intro M_sub hM_inv P hPM
    constructor
    · intro hpos
      have : Nontrivial (subRep (bilinMatrixRep ρ) M_sub hM_inv).invariants :=
        Module.nontrivial_of_finrank_pos hpos
      obtain ⟨x, hne⟩ := exists_ne (0 : (subRep (bilinMatrixRep ρ) M_sub hM_inv).invariants)
      refine ⟨bilinMatrixEquiv.symm x.val.val, fun h0 => hne (Subtype.ext (Subtype.ext (by
        rw [← bilinMatrixEquiv.apply_symm_apply x.val.val, h0, map_zero]
        rfl))), ?_, ?_⟩
      · rw [← hGinv_iff, bilinMatrixEquiv.apply_symm_apply]
        intro g
        exact congrArg Subtype.val (x.property g)
      · rw [← hPM, bilinMatrixEquiv.apply_symm_apply]
        exact x.val.property
    · rintro ⟨B, hBne, hBinv, hBP⟩
      have hAM : bilinMatrixEquiv B ∈ M_sub := (hPM B).mpr hBP
      have hmem : (⟨bilinMatrixEquiv B, hAM⟩ : M_sub) ∈
          (subRep (bilinMatrixRep ρ) M_sub hM_inv).invariants :=
        fun g => Subtype.ext ((hGinv_iff B).mpr hBinv g)
      have : Nontrivial (subRep (bilinMatrixRep ρ) M_sub hM_inv).invariants :=
        ⟨⟨⟨⟨bilinMatrixEquiv B, hAM⟩, hmem⟩, 0, fun h0 =>
          hBne ((map_eq_zero_iff bilinMatrixEquiv bilinMatrixEquiv.injective).mp
            (congrArg (fun z => z.val.val) h0))⟩⟩
      exact Nat.succ_le_of_lt
        (Module.finrank_pos (R := K) (M := (subRep (bilinMatrixRep ρ) M_sub hM_inv).invariants))
  -- Step 3: Resolve the three cases `(nS, nA) ∈ {(1,0), (0,1), (0,0)}`.
  have hneg1_ne_1 : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have h1_ne_0 : (1 : K) ≠ 0 := one_ne_zero
  have hneg1_ne_0 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hcases : (nS = 1 ∧ nA = 0) ∨ (nS = 0 ∧ nA = 1) ∨ (nS = 0 ∧ nA = 0) := by omega
  have htri : frobeniusSchurInd ρ = 1 ∨ frobeniusSchurInd ρ = 0 ∨ frobeniusSchurInd ρ = -1 := by
    rcases hcases with ⟨hS, hA⟩ | ⟨hS, hA⟩ | ⟨hS, hA⟩ <;> simp [hnu_eq, hS, hA]
  have hnu1_iff : frobeniusSchurInd ρ = 1 ↔ 1 ≤ nS := by
    rcases hcases with ⟨hS, hA⟩ | ⟨hS, hA⟩ | ⟨hS, hA⟩ <;>
      simp [hnu_eq, hS, hA, hneg1_ne_1, h1_ne_0.symm]
  have hnum1_iff : frobeniusSchurInd ρ = -1 ↔ 1 ≤ nA := by
    rcases hcases with ⟨hS, hA⟩ | ⟨hS, hA⟩ | ⟨hS, hA⟩ <;>
      simp [hnu_eq, hS, hA, hneg1_ne_1.symm, hneg1_ne_0.symm]
  have hnu0_iff : frobeniusSchurInd ρ = 0 ↔ nS + nA = 0 := by
    rcases hcases with ⟨hS, hA⟩ | ⟨hS, hA⟩ | ⟨hS, hA⟩ <;>
      simp [hnu_eq, hS, hA, h1_ne_0, hneg1_ne_0]
  have hiso_iff : nS + nA = 0 ↔ ¬ Nonempty (ρ.Equiv (Representation.dual ρ)) := by
    rw [hsum_nSnA]
    by_cases hiso : Nonempty (ρ.Equiv (Representation.dual ρ))
    · rw [finrank_intertwiner_irred_iso hirr hiso]
      simp [hiso]
    · rw [finrank_intertwiner_irred_noniso hirr hdual_irred hiso]
      simp [hiso]
  have hSym_ne_iff := hsub_ne_iff SymM (symMatrixSubmodule_inv ρ) LinearMap.IsSymm hSymM_iff
  have hAlt_ne_iff := hsub_ne_iff AltM (altMatrixSubmodule_inv ρ) LinearMap.IsAlt hAltM_iff
  refine ⟨htri, hnu1_iff.trans hSym_ne_iff, hnum1_iff.trans hAlt_ne_iff, fun hm1 => ?_,
    hnu0_iff.trans hiso_iff⟩
  -- Step 4: When `ν(ρ) = -1`, irreducibility makes the invariant alternating form nondegenerate.
  obtain ⟨B, hBne, hBinv, hBa⟩ := (hnum1_iff.trans hAlt_ne_iff).mp hm1
  have hnd : ∀ u : V, (∀ v : V, B u v = 0) → u = 0 := by
    let rad : Submodule K V :=
      { carrier := {u : V | ∀ v : V, B u v = 0}
        zero_mem' := fun v => by simp
        add_mem' := fun ha hb v => by rw [map_add, LinearMap.add_apply, ha v, hb v, add_zero]
        smul_mem' := fun c _ hu v => by rw [map_smul, LinearMap.smul_apply, hu v, smul_zero] }
    have hrad_inv : ∀ g : G, ∀ u ∈ rad, ρ g u ∈ rad := by
      intro g u hu v
      have h := hBinv g u (ρ g⁻¹ v)
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h
      change B (ρ g u) v = B u (ρ g⁻¹ v) at h
      rw [h, hu (ρ g⁻¹ v)]
    rcases ((isIrreducible_iff _).mp hirr).right rad hrad_inv with hbot | htop
    · intro u hu
      have hm : u ∈ rad := hu
      rwa [hbot, Submodule.mem_bot] at hm
    · exfalso
      apply hBne
      ext u v
      exact (htop ▸ Submodule.mem_top : u ∈ rad) v
  exact even_finrank_of_nondeg_alt (Module.finrank K V) rfl B hBa hnd

end BilinearMatrixCongruence

/-! ### Involution count and main Frobenius–Schur theorem -/

/-- **Frobenius–Schur (1906) Indicator Theorem and Involution Count:** in coprime characteristic
`≠ 2`, `ν(ρ) ∈ {-1, 0, 1}` classifies invariant symmetric vs. alternating bilinear forms (with
`ν = -1 → Even (finrank K V)` and `ν = 0 ↔ ¬ ρ ≃ ρ^*`); and in ALL coprime characteristics
(including `char K = 2` for odd `|G|`), `∑ ν(S.rep i) * d i = #{g : G | g ^ 2 = 1}`. -/
theorem frobenius_schur_indicator_and_involution_count {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [Group G] [Fintype G] [DecidableEq G]
    (hcard : (Fintype.card G : K) ≠ 0) :
    ((2 : K) ≠ 0 → ∀ {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Representation K G V), Representation.IsIrreducible ρ →
      (frobeniusSchurInd ρ = 1 ∨ frobeniusSchurInd ρ = 0 ∨ frobeniusSchurInd ρ = -1) ∧
      (frobeniusSchurInd ρ = 1 ↔
        ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ LinearMap.IsSymm B) ∧
      (frobeniusSchurInd ρ = -1 ↔
        ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ LinearMap.IsAlt B) ∧
      (frobeniusSchurInd ρ = -1 → Even (Module.finrank K V)) ∧
      (frobeniusSchurInd ρ = 0 ↔ ¬ Nonempty (ρ.Equiv ρ.dual))) ∧
    ∀ {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d),
      ∑ i : Fin r, frobeniusSchurInd (S.rep i) * (d i : K) =
        ((Finset.univ.filter fun g : G => g ^ 2 = 1).card : K) := by
  refine ⟨fun h2 {_V} _ _ _ ρ hirr => frobeniusSchurInd_trichotomy hcard h2 ρ hirr,
    fun {r} {d} S => ?_⟩
  -- Compute the regular character `χ_reg(x) = |G|` if `x = 1` else `0` and expand in `S`.
  have hchar_reg_val : ∀ x : G,
      (regRepFun K G).character x = if x = 1 then (Fintype.card G : K) else 0 := fun x => by
    dsimp only [Representation.character]
    let bG := Pi.basisFun K G
    rw [LinearMap.trace_eq_matrix_trace K bG, Matrix.trace]
    have hdiag : ∀ y : G,
        (LinearMap.toMatrix bG bG ((regRepFun K G) x)) y y = if x = 1 then 1 else 0 := fun y => by
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
      change (Pi.single y (1 : K) : G → K) (x⁻¹ * y) = if x = 1 then 1 else 0
      by_cases hx : x = 1
      · subst hx
        simp
      · simp [hx]
    simp_rw [Matrix.diag_apply, hdiag]
    split_ifs <;> simp
  obtain ⟨mult_reg, hmult_reg, _, _, hchar_reg⟩ :=
    exists_mult_decomp_in_system hcard S (regRepFun K G)
  have hmult_eq_d : ∀ i : Fin r, mult_reg i = d i := fun i => by
    rw [hmult_reg i, (intertwinerRegEquiv (S.rep i)).finrank_eq, Module.finrank_pi,
      Fintype.card_fin]
  calc ∑ i : Fin r, frobeniusSchurInd (S.rep i) * (d i : K)
      = (Fintype.card G : K)⁻¹ * ∑ g : G,
          ∑ i : Fin r, (d i : K) * (S.rep i).character (g ^ 2) := by
        sum_ring [frobeniusSchurInd]
    _ = (Fintype.card G : K)⁻¹ * ∑ g : G, (regRepFun K G).character (g ^ 2) := by
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hchar_reg (g ^ 2)]
        exact Finset.sum_congr rfl fun i _ => by rw [hmult_eq_d i]
    _ = ((Finset.univ.filter fun g : G => g ^ 2 = 1).card : K) := by
        simp_rw [hchar_reg_val]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm _ (Fintype.card G : K), ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

end Cslib.RepresentationTheory.CharactersAndMackey
