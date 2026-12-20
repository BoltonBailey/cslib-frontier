/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: degenerations and border rank)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Expand
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import CslibFrontier.Tactic.SumRing

/-!
# Degenerations of tensors and Bini's conversion

A *degeneration of order `h`* of `S` to `T` (`Cslib.Tensor.IsDegen`) is a restriction of `S`
over the polynomial ring `K[ε]` whose result is `ε ^ h • T + ε ^ (h + 1) • E` for some error
tensor `E`. It is the "packing modulo `ε`" of [Pass][Pass2026], Definition 2.2, with the
denominators `ε ^ h` of its maps cleared, and the approximate bilinear algorithms of
[Bini][Bini1980]. The *shared-left* form `Cslib.Tensor.IsSLDegen f h T S` fixes the left
encoder to the inclusion of an injection `f`, as in the same-left packings of [Pass][Pass2026].

Degenerations compose (`IsDegen.trans`): the inner witness is taken at `ε ^ (h + 1)`, as in the
proof of [Pass][Pass2026], Lemma 2.9 (Appendix A.2), so that its error survives the outer
decoder, and the composite has order `(h + 1) (k + 1) - 1`. (The orders do not add: the outer
decoder may divide the inner error by `ε ^ h`.) Degenerations are closed under the tensor
product, finite tensor products, direct sums, leg exchanges and reindexing, like restrictions.
Shared-left degenerations are closed under the operations that keep the left leg: the exchange of
the right input and the output, tensor products and deletion of summands.

**Bini's conversion** (`IsDegen.exists_rank_tpow`, [Bini][Bini1980]; [Pass][Pass2026],
Lemma 2.4): a degeneration of `unit r` to `T` gives, for every `m`, a rank bound
`(D m + 1) r ^ m` on the tensor power `tpow m T`, where `D` bounds the degree in `ε` of the
witness. The coefficient of `ε ^ h` of a polynomial of degree at most `D` is a fixed linear
combination of its values at `D + 1` distinct points, so the `D + 1` evaluations of the witness,
each a restriction of `unit r`, combine into a restriction of `unit ((D + 1) r)`.

## Main definitions

* `Cslib.Tensor.IsDegen`, `Cslib.Tensor.IsSLDegen`: degenerations of order `h`.

## Main results

* `Cslib.Tensor.IsDegen.of_isRestriction`, `Cslib.Tensor.IsDegen.trans`,
  `Cslib.Tensor.IsDegen.mono`: restrictions are degenerations of order `0`; composition.
* `Cslib.Tensor.IsDegen.tprod`, `Cslib.Tensor.IsDegen.tprodPi`, `Cslib.Tensor.IsDegen.dsum`,
  `Cslib.Tensor.IsDegen.swap12`, `Cslib.Tensor.IsDegen.swap23`, `Cslib.Tensor.IsDegen.swap13`,
  `Cslib.Tensor.IsDegen.reindex_target`, `Cslib.Tensor.IsDegen.reindex_source`,
  `Cslib.Tensor.IsDegen.of_reindex_target`, `Cslib.Tensor.IsDegen.of_reindex_source`: closure.
* `Cslib.Tensor.IsSLDegen.trans`, `Cslib.Tensor.IsSLDegen.swap23`,
  `Cslib.Tensor.IsSLDegen.tprod`, `Cslib.Tensor.IsSLDegen.tprodPi`,
  `Cslib.Tensor.IsSLDegen.slSum_comp`, `Cslib.Tensor.IsSLDegen.slSum_source_comp`,
  `Cslib.Tensor.IsSLDegen.toIsDegen`.
* `Cslib.Tensor.IsDegen.exists_rank_tpow`: Bini's conversion.

## References

* [D. Bini, *Relations between exact and approximate bilinear algorithms*][Bini1980]
* [R. Pass, *Matrix Multiplication from Polynomial Packings*][Pass2026], Definition 2.2,
  Lemma 2.4 and Appendix A
-/

@[expose] public section

namespace Cslib.Tensor

open Matrix Finset Polynomial

variable {K : Type*} {X Y Z X' Y' Z' X'' Y'' Z'' : Type*}

/-! ### Mapping entries by ring homomorphisms -/

/-- Restriction commutes with mapping all entries by a ring homomorphism. -/
theorem map_restrict {R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    [Fintype X'] [Fintype Y'] [Fintype Z'] (α : Matrix X' X R) (β : Matrix Y' Y R)
    (γ : Matrix Z Z' R) (S : Tensor R X' Y' Z') :
    (restrict α β γ S).map f = restrict (α.map f) (β.map f) (γ.map f) (S.map f) := by
  funext x y z
  simp only [Tensor.map_apply, restrict, Matrix.map_apply, map_sum, map_mul]

@[simp] theorem map_incl {R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    [DecidableEq X'] (g : X → X') : (incl g : Matrix X' X R).map f = incl g := by
  ext x' x
  simp only [Matrix.map_apply, incl_apply, apply_ite f, map_one, map_zero]

/-- Mapping entries commutes with finite tensor products. -/
private theorem tprodPi_map {R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    {ι : Type*} [Fintype ι] (T : ι → Tensor R X Y Z) :
    (tprodPi T).map f = tprodPi fun i => (T i).map f :=
  funext fun _ => funext fun _ => funext fun _ => map_prod f _ _

/-! ### Degenerations -/

section Degenerations

variable [CommRing K]

/-- **Degeneration of order `h`**: over `K[ε]`, a restriction of `S` equals
`ε ^ h • T + ε ^ (h + 1) • E` for some error tensor `E`. -/
def IsDegen [Fintype X'] [Fintype Y'] [Fintype Z'] (h : ℕ) (T : Tensor K X Y Z)
    (S : Tensor K X' Y' Z') : Prop :=
  ∃ (α : Matrix X' X K[X]) (β : Matrix Y' Y K[X]) (γ : Matrix Z Z' K[X])
    (E : Tensor K[X] X Y Z),
    restrict α β γ (S.map C) =
      (Polynomial.X ^ h : K[X]) • T.map C + (Polynomial.X ^ (h + 1) : K[X]) • E

/-- **Shared-left degeneration of order `h`** along `f`: a degeneration whose left encoder is
the inclusion matrix of `f`, so that every source receives the common left input. -/
def IsSLDegen [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] (f : X → X') (h : ℕ)
    (T : Tensor K X Y Z) (S : Tensor K X' Y' Z') : Prop :=
  ∃ (β : Matrix Y' Y K[X]) (γ : Matrix Z Z' K[X]) (E : Tensor K[X] X Y Z),
    restrict (incl f) β γ (S.map C) =
      (Polynomial.X ^ h : K[X]) • T.map C + (Polynomial.X ^ (h + 1) : K[X]) • E

theorem IsSLDegen.toIsDegen [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] {f : X → X'}
    {h : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (hT : IsSLDegen f h T S) :
    IsDegen h T S :=
  hT.elim fun β h => ⟨_, β, h⟩

/-- A restriction is a degeneration of order `0`. -/
theorem IsDegen.of_isRestriction [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor K X Y Z}
    {S : Tensor K X' Y' Z'} (h : IsRestriction T S) : IsDegen 0 T S := by
  obtain ⟨α, β, γ, rfl⟩ := h
  exact ⟨α.map C, β.map C, γ.map C, 0, by simp [← map_restrict]⟩

/-- A shared-left restriction is a shared-left degeneration of order `0`. -/
theorem IsSLDegen.of_restrict_incl [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X']
    {f : X → X'} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (β : Matrix Y' Y K)
    (γ : Matrix Z Z' K) (h : restrict (incl f) β γ S = T) : IsSLDegen f 0 T S :=
  ⟨β.map C, γ.map C, 0, by simp [← h, map_restrict]⟩

/-- Multiplying the decoder of a degeneration witness by `ε ^ d` shifts its order by `d`. -/
private theorem restrict_smul_X_pow [Fintype X'] [Fintype Y'] [Fintype Z'] {h : ℕ}
    {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} {α : Matrix X' X K[X]} {β : Matrix Y' Y K[X]}
    {γ : Matrix Z Z' K[X]} {E : Tensor K[X] X Y Z}
    (hE : restrict α β γ (S.map C) =
      (Polynomial.X ^ h : K[X]) • T.map C + (Polynomial.X ^ (h + 1) : K[X]) • E) (d : ℕ) :
    restrict α β ((Polynomial.X ^ d : K[X]) • γ) (S.map C) =
      (Polynomial.X ^ (h + d) : K[X]) • T.map C + (Polynomial.X ^ (h + d + 1) : K[X]) • E := by
  trans (Polynomial.X ^ d : K[X]) • restrict α β γ (S.map C)
  · funext x y z
    sum_ring [restrict, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [hE, smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, ← Nat.add_assoc,
      Nat.add_comm d h]

/-- Raising the order of a degeneration: multiply the decoder by `ε`. -/
theorem IsDegen.mono [Fintype X'] [Fintype Y'] [Fintype Z'] {h h' : ℕ} {T : Tensor K X Y Z}
    {S : Tensor K X' Y' Z'} (hT : IsDegen h T S) (hh : h ≤ h') : IsDegen h' T S := by
  rcases Nat.exists_eq_add_of_le hh, hT with ⟨⟨d, rfl⟩, α, β, γ, E, hE⟩
  exact ⟨α, β, _, E, restrict_smul_X_pow hE d⟩

theorem IsSLDegen.mono [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] {f : X → X'}
    {h h' : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (hT : IsSLDegen f h T S)
    (hh : h ≤ h') : IsSLDegen f h' T S := by
  rcases Nat.exists_eq_add_of_le hh, hT with ⟨⟨d, rfl⟩, β, γ, E, hE⟩
  exact ⟨β, _, E, restrict_smul_X_pow hE d⟩

/-- Composing two degeneration witnesses by evaluating the inner witness at `ε ^ (h + 1)`. -/
private theorem restrict_trans_degen [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X'']
    [Fintype Y''] [Fintype Z''] {h k : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'}
    {U : Tensor K X'' Y'' Z''} {α : Matrix X' X K[X]} {β : Matrix Y' Y K[X]} {γ : Matrix Z Z' K[X]}
    {E : Tensor K[X] X Y Z} {α' : Matrix X'' X' K[X]} {β' : Matrix Y'' Y' K[X]}
    {γ' : Matrix Z' Z'' K[X]} {E' : Tensor K[X] X' Y' Z'}
    (hE : restrict α β γ (S.map C) =
      (Polynomial.X ^ h : K[X]) • T.map C + (Polynomial.X ^ (h + 1) : K[X]) • E)
    (hE' : restrict α' β' γ' (U.map C) =
      (Polynomial.X ^ k : K[X]) • S.map C + (Polynomial.X ^ (k + 1) : K[X]) • E') :
    restrict (α'.map (Polynomial.expand K (h + 1)).toRingHom * α)
        (β'.map (Polynomial.expand K (h + 1)).toRingHom * β)
        (γ * γ'.map (Polynomial.expand K (h + 1)).toRingHom) (U.map C) =
      (Polynomial.X ^ (h * k + h + k) : K[X]) • T.map C +
        (Polynomial.X ^ (h * k + h + k + 1) : K[X]) •
          (E + restrict α β γ (E'.map (Polynomial.expand K (h + 1)).toRingHom)) := by
  let φ := (Polynomial.expand K (h + 1)).toRingHom
  have hU : (U.map C).map φ = U.map C :=
    funext fun _ => funext fun _ => funext fun _ => Polynomial.expand_C _ _
  have hexp : ((Polynomial.X ^ k : K[X]) • S.map C + (Polynomial.X ^ (k + 1) : K[X]) • E').map φ =
      ((Polynomial.X ^ (h + 1)) ^ k : K[X]) • S.map C +
        ((Polynomial.X ^ (h + 1)) ^ (k + 1) : K[X]) • E'.map φ :=
    funext fun _ => funext fun _ => funext fun _ => by
      simp only [Tensor.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, φ,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow,
        Polynomial.expand_X, Polynomial.expand_C]
  rw [← restrict_restrict, ← hU, ← map_restrict, hE', hexp, restrict_add, restrict_smul,
    restrict_smul, hE]
  funext x y z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Composition of degenerations** ([Pass][Pass2026], Lemma 2.9): the inner witness is taken
at `ε ^ (h + 1)`, so that the outer decoder, which divides by at most `ε ^ h`, leaves its error
divisible by `ε`; the composite has order `h k + h + k = (h + 1) (k + 1) - 1`. -/
theorem IsDegen.trans [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y'']
    [Fintype Z''] {h k : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} {U : Tensor K X'' Y'' Z''}
    (hT : IsDegen h T S) (hS : IsDegen k S U) : IsDegen (h * k + h + k) T U := by
  rcases hT, hS with ⟨⟨α, β, γ, E, hE⟩, ⟨α', β', γ', E', hE'⟩⟩
  exact ⟨_, _, _, _, restrict_trans_degen hE hE'⟩

/-- The inclusion matrix of a composite is the product of the inclusion matrices. -/
theorem incl_comp {R : Type*} [CommSemiring R] [Fintype X'] [DecidableEq X'] [DecidableEq X'']
    (f : X → X') (g : X' → X'') : (incl (g ∘ f) : Matrix X'' X R) = incl g * incl f := by
  ext x'' x
  simp only [incl_apply, Matrix.mul_apply, Function.comp_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Composition of shared-left degenerations, the injections composing; the inner witness is
taken at `ε ^ (h + 1)` as in `IsDegen.trans`. -/
theorem IsSLDegen.trans [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y'']
    [Fintype Z''] [DecidableEq X'] [DecidableEq X''] {f : X → X'} {g : X' → X''} {h k : ℕ}
    {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} {U : Tensor K X'' Y'' Z''}
    (hT : IsSLDegen f h T S) (hS : IsSLDegen g k S U) :
    IsSLDegen (g ∘ f) (h * k + h + k) T U := by
  rcases hT, hS with ⟨⟨β, γ, E, hE⟩, ⟨β', γ', E', hE'⟩⟩
  exact ⟨_, _, _, by simpa only [incl_comp, map_incl] using restrict_trans_degen hE hE'⟩

/-- Composing a degeneration with a restriction of its target. -/
theorem IsRestriction.trans_isDegen [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X'']
    [Fintype Y''] [Fintype Z''] {h : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'}
    {U : Tensor K X'' Y'' Z''} (hT : IsRestriction T S) (hS : IsDegen h S U) : IsDegen h T U := by
  rcases hT, hS with ⟨⟨α, β, γ, rfl⟩, ⟨α', β', γ', E', hE'⟩⟩
  exact ⟨α' * α.map C, β' * β.map C, γ.map C * γ', restrict (α.map C) (β.map C) (γ.map C) E', by
    rw [← restrict_restrict, hE', restrict_add, restrict_smul, restrict_smul, map_restrict]⟩

/-- Composing a degeneration with a restriction of its source. -/
theorem IsDegen.trans_isRestriction [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X'']
    [Fintype Y''] [Fintype Z''] {h : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'}
    {U : Tensor K X'' Y'' Z''} (hT : IsDegen h T S) (hS : IsRestriction S U) : IsDegen h T U := by
  rcases hT, hS with ⟨⟨α, β, γ, E, hE⟩, ⟨α', β', γ', rfl⟩⟩
  exact ⟨α'.map C * α, β'.map C * β, γ * γ'.map C, E, by
    rw [← restrict_restrict, ← map_restrict, hE]⟩

/-! ### Leg exchanges and reindexing -/

theorem IsDegen.swap12 [Fintype X'] [Fintype Y'] [Fintype Z'] {h : ℕ} {T : Tensor K X Y Z}
    {S : Tensor K X' Y' Z'} (hT : IsDegen h T S) : IsDegen h (swap12 T) (swap12 S) := by
  obtain ⟨α, β, γ, E, hE⟩ := hT
  exact ⟨β, α, γ, Tensor.swap12 E, (swap12_restrict α β γ (S.map C)).symm.trans (congrArg _ hE)⟩

theorem IsDegen.swap23 [Fintype X'] [Fintype Y'] [Fintype Z'] {h : ℕ} {T : Tensor K X Y Z}
    {S : Tensor K X' Y' Z'} (hT : IsDegen h T S) : IsDegen h (swap23 T) (swap23 S) := by
  obtain ⟨α, β, γ, E, hE⟩ := hT
  exact ⟨α, γᵀ, βᵀ, Tensor.swap23 E, (swap23_restrict α β γ (S.map C)).symm.trans (congrArg _ hE)⟩

theorem IsDegen.swap13 [Fintype X'] [Fintype Y'] [Fintype Z'] {h : ℕ} {T : Tensor K X Y Z}
    {S : Tensor K X' Y' Z'} (hT : IsDegen h T S) : IsDegen h (swap13 T) (swap13 S) := by
  obtain ⟨α, β, γ, E, hE⟩ := hT
  exact ⟨γᵀ, β, αᵀ, Tensor.swap13 E, (swap13_restrict α β γ (S.map C)).symm.trans (congrArg _ hE)⟩

/-- The exchange of the right input and the output keeps the left leg, so it preserves
shared-left degenerations. -/
theorem IsSLDegen.swap23 [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] {f : X → X'}
    {h : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (hT : IsSLDegen f h T S) :
    IsSLDegen f h (swap23 T) (swap23 S) := by
  obtain ⟨β, γ, E, hE⟩ := hT
  exact ⟨γᵀ, βᵀ, Tensor.swap23 E, (swap23_restrict _ β γ (S.map C)).symm.trans (congrArg _ hE)⟩

theorem IsDegen.reindex_target [Fintype X'] [Fintype Y'] [Fintype Z'] {h : ℕ}
    {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (e₁ : X ≃ X'') (e₂ : Y ≃ Y'') (e₃ : Z ≃ Z'')
    (hT : IsDegen h T S) :
    IsDegen h (reindex e₁ e₂ e₃ T) S := by
  obtain ⟨α, β, γ, E, hE⟩ := hT
  exact ⟨α.submatrix id e₁.symm, β.submatrix id e₂.symm, γ.submatrix e₃.symm id,
    reindex e₁ e₂ e₃ E, (reindex_restrict α β γ (S.map C) e₁ e₂ e₃).symm.trans (congrArg _ hE)⟩

theorem IsDegen.reindex_source [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y'']
    [Fintype Z''] {h : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (e₁ : X' ≃ X'')
    (e₂ : Y' ≃ Y'') (e₃ : Z' ≃ Z'')
    (hT : IsDegen h T S) : IsDegen h T (reindex e₁ e₂ e₃ S) :=
  hT.trans_isRestriction (isRestriction_of_reindex e₁ e₂ e₃ S)

/-- Removing a reindexing of the target of a degeneration. -/
theorem IsDegen.of_reindex_target [Fintype X'] [Fintype Y'] [Fintype Z'] {h : ℕ}
    {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} {e₁ : X ≃ X''} {e₂ : Y ≃ Y''} {e₃ : Z ≃ Z''}
    (hT : IsDegen h (reindex e₁ e₂ e₃ T) S) : IsDegen h T S := by
  simpa [reindex_symm_reindex] using hT.reindex_target e₁.symm e₂.symm e₃.symm

/-- Removing a reindexing of the source of a degeneration. -/
theorem IsDegen.of_reindex_source [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X'']
    [Fintype Y''] [Fintype Z''] {h : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'}
    {e₁ : X' ≃ X''} {e₂ : Y' ≃ Y''} {e₃ : Z' ≃ Z''} (hT : IsDegen h T (reindex e₁ e₂ e₃ S)) :
    IsDegen h T S := by
  simpa [reindex_symm_reindex] using hT.reindex_source e₁.symm e₂.symm e₃.symm

/-- Reindexing the target of a shared-left degeneration composes the injection with the left
equivalence. -/
theorem IsSLDegen.reindex_target [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X']
    {f : X → X'} {h : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (e₁ : X ≃ X'')
    (e₂ : Y ≃ Y'') (e₃ : Z ≃ Z'') (hT : IsSLDegen f h T S) :
    IsSLDegen (f ∘ e₁.symm) h (reindex e₁ e₂ e₃ T) S := by
  obtain ⟨β, γ, E, hE⟩ := hT
  exact ⟨β.submatrix id e₂.symm, γ.submatrix e₃.symm id, reindex e₁ e₂ e₃ E,
    (reindex_restrict (incl f) β γ (S.map C) e₁ e₂ e₃).symm.trans (congrArg _ hE)⟩

/-- Reindexing the source of a shared-left degeneration composes the left equivalence with the
injection. -/
theorem IsSLDegen.reindex_source [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X']
    [Fintype X''] [Fintype Y''] [Fintype Z''] [DecidableEq X''] {f : X → X'} {h : ℕ}
    {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (e₁ : X' ≃ X'') (e₂ : Y' ≃ Y'') (e₃ : Z' ≃ Z'')
    (hT : IsSLDegen f h T S) : IsSLDegen (e₁ ∘ f) h T (reindex e₁ e₂ e₃ S) := by
  classical
  obtain ⟨β, γ, E, hE⟩ := hT
  refine ⟨incl e₂ * β, γ * (incl e₃)ᵀ, E, ?_⟩
  rw [incl_comp, ← restrict_restrict, restrict_incl]
  simp only [Tensor.map_apply, reindex_apply, Equiv.symm_apply_apply]
  exact hE

/-- Removing a reindexing of the target of a shared-left degeneration. -/
theorem IsSLDegen.of_reindex_target [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X']
    {f : X'' → X'} {h : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} {e₁ : X ≃ X''}
    {e₂ : Y ≃ Y''} {e₃ : Z ≃ Z''} (hT : IsSLDegen f h (reindex e₁ e₂ e₃ T) S) :
    IsSLDegen (f ∘ e₁) h T S := by
  simpa [reindex_symm_reindex] using hT.reindex_target e₁.symm e₂.symm e₃.symm

/-- Removing a reindexing of the source of a shared-left degeneration. -/
theorem IsSLDegen.of_reindex_source [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X']
    [Fintype X''] [Fintype Y''] [Fintype Z''] [DecidableEq X''] {f : X → X''} {h : ℕ}
    {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} {e₁ : X' ≃ X''} {e₂ : Y' ≃ Y''} {e₃ : Z' ≃ Z''}
    (hT : IsSLDegen f h T (reindex e₁ e₂ e₃ S)) : IsSLDegen (e₁.symm ∘ f) h T S := by
  simpa [reindex_symm_reindex] using hT.reindex_source e₁.symm e₂.symm e₃.symm

/-! ### Tensor products and sums -/

open scoped Kronecker in
/-- The tensor product of two degeneration witnesses is a witness of the summed order. -/
private theorem restrict_tprod_degen [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X'']
    [Fintype Y''] [Fintype Z''] {X₂ Y₂ Z₂ : Type*} {h h' : ℕ} {T : Tensor K X Y Z}
    {S : Tensor K X' Y' Z'} {T' : Tensor K X₂ Y₂ Z₂} {S' : Tensor K X'' Y'' Z''}
    {α : Matrix X' X K[X]} {β : Matrix Y' Y K[X]} {γ : Matrix Z Z' K[X]} {E : Tensor K[X] X Y Z}
    {α' : Matrix X'' X₂ K[X]} {β' : Matrix Y'' Y₂ K[X]} {γ' : Matrix Z₂ Z'' K[X]}
    {E' : Tensor K[X] X₂ Y₂ Z₂}
    (hE : restrict α β γ (S.map C) =
      (Polynomial.X ^ h : K[X]) • T.map C + (Polynomial.X ^ (h + 1) : K[X]) • E)
    (hE' : restrict α' β' γ' (S'.map C) =
      (Polynomial.X ^ h' : K[X]) • T'.map C + (Polynomial.X ^ (h' + 1) : K[X]) • E') :
    restrict (α ⊗ₖ α') (β ⊗ₖ β') (γ ⊗ₖ γ') ((tprod S S').map C) =
      (Polynomial.X ^ (h + h') : K[X]) • (tprod T T').map C +
        (Polynomial.X ^ (h + h' + 1) : K[X]) •
          (Tensor.tprod (T.map C) E' + Tensor.tprod E (T'.map C) +
            (Polynomial.X : K[X]) • Tensor.tprod E E') := by
  rw [show (tprod S S').map C = tprod (S.map C) (S'.map C) from
    funext fun _ => funext fun _ => funext fun _ => map_mul C _ _, ← restrict_tprod, hE, hE']
  funext x y z
  simp only [tprod_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tensor.map_apply, map_mul]
  ring

open scoped Kronecker in
theorem IsDegen.tprod [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y'']
    [Fintype Z''] {X₂ Y₂ Z₂ : Type*} {h h' : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'}
    {T' : Tensor K X₂ Y₂ Z₂} {S' : Tensor K X'' Y'' Z''} (hT : IsDegen h T S)
    (hT' : IsDegen h' T' S') : IsDegen (h + h') (tprod T T') (tprod S S') := by
  rcases hT, hT' with ⟨⟨α, β, γ, E, hE⟩, ⟨α', β', γ', E', hE'⟩⟩
  exact ⟨_, _, _, _, restrict_tprod_degen hE hE'⟩

/-- The finite tensor product of degeneration witnesses is a witness of the summed order. -/
private theorem exists_tprodPi_eq {ι : Type*} [Fintype ι] (h : ι → ℕ) (T : ι → Tensor K X Y Z)
    (E : ι → Tensor K[X] X Y Z) :
    ∃ R : Tensor K[X] (ι → X) (ι → Y) (ι → Z),
      tprodPi (fun i => (Polynomial.X ^ h i : K[X]) • (T i).map C +
          (Polynomial.X ^ (h i + 1) : K[X]) • E i) =
        (Polynomial.X ^ (∑ i, h i) : K[X]) • (tprodPi T).map C +
          (Polynomial.X ^ (∑ i, h i + 1) : K[X]) • R := by
  refine ⟨fun x y z => Polynomial.divX (∏ i, (C (T i (x i) (y i) (z i)) +
    Polynomial.X * E i (x i) (y i) (z i)) - ∏ i, C (T i (x i) (y i) (z i))), ?_⟩
  funext x y z
  simp only [tprodPi_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tensor.map_apply, map_prod,
    pow_succ, mul_assoc, ← mul_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← sub_eq_iff_eq_add']
  nth_rw 1 [← Polynomial.X_mul_divX_add (∏ i, (C (T i (x i) (y i) (z i)) +
    Polynomial.X * E i (x i) (y i) (z i)) - ∏ i, C (T i (x i) (y i) (z i)))]
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]

theorem IsDegen.tprodPi {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype X'] [Fintype Y']
    [Fintype Z'] {h : ι → ℕ} {T : ι → Tensor K X Y Z} {S : ι → Tensor K X' Y' Z'}
    (hT : ∀ i, IsDegen (h i) (T i) (S i)) : IsDegen (∑ i, h i) (tprodPi T) (tprodPi S) := by
  choose α β γ E hE using hT
  obtain ⟨R, hR⟩ := exists_tprodPi_eq h T E
  exact ⟨piKronecker α, piKronecker β, piKronecker γ, R, by
    rw [tprodPi_map, ← restrict_tprodPi, funext hE, hR]⟩

theorem IsDegen.tpow [Fintype X'] [Fintype Y'] [Fintype Z'] {h : ℕ} {T : Tensor K X Y Z}
    {S : Tensor K X' Y' Z'} (hT : IsDegen h T S) (d : ℕ) :
    IsDegen (d * h) (tpow d T) (tpow d S) := by
  simpa [Tensor.tpow, smul_eq_mul] using IsDegen.tprodPi (h := fun _ : Fin d => h) fun _ => hT

theorem IsDegen.dsum {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype X'] [Fintype Y']
    [Fintype Z'] {h : ℕ} {T : ι → Tensor K X Y Z} {S : ι → Tensor K X' Y' Z'}
    (hT : ∀ i, IsDegen h (T i) (S i)) : IsDegen h (dsum T) (dsum S) := by
  choose α β γ E hE using hT
  refine ⟨blockDiag α, blockDiag β, blockDiag γ, Tensor.dsum E, ?_⟩
  rw [show (Tensor.dsum S).map C = Tensor.dsum fun i => (S i).map C from
    funext fun _ => funext fun _ => funext fun _ => by simp [apply_ite C], ← restrict_dsum,
    funext hE]
  funext ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
  simp only [dsum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tensor.map_apply]
  split_ifs <;> simp

/-- Shared-left degenerations tensor, the injections multiplying. -/
theorem IsSLDegen.tprod [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y'']
    [Fintype Z''] [DecidableEq X'] [DecidableEq X''] {X₂ Y₂ Z₂ : Type*} {f : X → X'}
    {f' : X₂ → X''} {h h' : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} {T' : Tensor K X₂ Y₂ Z₂}
    {S' : Tensor K X'' Y'' Z''} (hT : IsSLDegen f h T S) (hT' : IsSLDegen f' h' T' S') :
    IsSLDegen (Prod.map f f') (h + h') (tprod T T') (tprod S S') := by
  rcases hT, hT' with ⟨⟨β, γ, E, hE⟩, ⟨β', γ', E', hE'⟩⟩
  have hkr : (incl (Prod.map f f') : Matrix _ _ K[X]) =
      Matrix.kroneckerMap (· * ·) (incl f) (incl f') := by
    refine Matrix.ext fun ⟨a, b⟩ ⟨c, d⟩ => ?_
    simp only [incl_apply, Matrix.kroneckerMap_apply, Prod.map_apply, Prod.mk.injEq, ite_and,
      ite_mul, one_mul, zero_mul]
  exact ⟨_, _, _, hkr ▸ restrict_tprod_degen hE hE'⟩

theorem IsSLDegen.tprodPi {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype X'] [Fintype Y']
    [Fintype Z'] [DecidableEq X'] {f : X → X'} {h : ι → ℕ} {T : ι → Tensor K X Y Z}
    {S : ι → Tensor K X' Y' Z'} (hT : ∀ i, IsSLDegen f (h i) (T i) (S i)) :
    IsSLDegen (fun x i => f (x i)) (∑ i, h i) (tprodPi T) (tprodPi S) := by
  choose β γ E hE using hT
  obtain ⟨R, hR⟩ := exists_tprodPi_eq h T E
  refine ⟨piKronecker β, piKronecker γ, R, ?_⟩
  rw [show (incl fun x i => f (x i)) = piKronecker (fun _ : ι => (incl f : Matrix X' X K[X])) by
    ext x' x
    simp [Fintype.prod_ite_zero, funext_iff], tprodPi_map, ← restrict_tprodPi, funext hE, hR]

theorem IsSLDegen.tpow [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] {f : X → X'}
    {h : ℕ} {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (hT : IsSLDegen f h T S) (d : ℕ) :
    IsSLDegen (fun x i => f (x i)) (d * h) (tpow d T) (tpow d S) := by
  simpa [Tensor.tpow, smul_eq_mul] using IsSLDegen.tprodPi (h := fun _ : Fin d => h) fun _ => hT

private theorem restrict_incl_slSum_map {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {G : ι → Tensor K X Y Z} {e : κ → ι} (he : Function.Injective e) :
    restrict 1 (incl (Prod.map e id)) (incl (Prod.map e id))ᵀ ((slSum G).map (C : K →+* K[X])) =
      (slSum (G ∘ e)).map C := by
  rw [← slSum_comp_eq_restrict G e he, map_restrict, Matrix.map_one _ (map_zero C) (map_one C),
    map_incl, Matrix.transpose_map, map_incl]

/-- Deleting and reordering the summands of the target of a shared-left degeneration. -/
theorem IsSLDegen.slSum_comp {ι κ : Type*} [Finite ι] [DecidableEq ι] [DecidableEq κ]
    [Finite X] [Finite Y] [Finite Z]
    [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] {f : X → X'} {h : ℕ}
    {G : ι → Tensor K X Y Z} {S : Tensor K X' Y' Z'} (hT : IsSLDegen f h (Tensor.slSum G) S)
    (e : κ → ι) (he : Function.Injective e) : IsSLDegen f h (Tensor.slSum (G ∘ e)) S := by
  rcases nonempty_fintype ι, nonempty_fintype X, nonempty_fintype Y, nonempty_fintype Z with
    ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩⟩
  classical
  obtain ⟨β, γ, E, hE⟩ := hT
  exact ⟨β * incl (Prod.map e id), (incl (Prod.map e id))ᵀ * γ,
    restrict 1 (incl (Prod.map e id)) (incl (Prod.map e id))ᵀ E, by
      rw [← restrict_incl_slSum_map he, ← restrict_smul, ← restrict_smul, ← restrict_add, ← hE,
        restrict_restrict, Matrix.mul_one]⟩

/-- Adding unused sources ([Pass][Pass2026], Observation 2.5): a shared-left degeneration from
a shared-left sum of some of the summands of `slSum G` is one from `slSum G`. -/
theorem IsSLDegen.slSum_source_comp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] {f : X → X'} {h : ℕ}
    {T : Tensor K X Y Z} {G : ι → Tensor K X' Y' Z'} (e : κ → ι) (he : Function.Injective e)
    (hT : IsSLDegen f h T (Tensor.slSum (G ∘ e))) : IsSLDegen f h T (Tensor.slSum G) := by
  classical
  obtain ⟨β, γ, E, hE⟩ := hT
  refine ⟨incl (Prod.map e id) * β, γ * (incl (Prod.map e id))ᵀ, E, ?_⟩
  rw [← hE, ← restrict_incl_slSum_map he, restrict_restrict, Matrix.one_mul]

/-- Deleting and reordering the summands of the target of a degeneration. -/
theorem IsDegen.dsum_comp {ι κ : Type*} [Finite ι] [DecidableEq ι] [DecidableEq κ] [Finite X]
    [Finite Y] [Finite Z] [Fintype X']
    [Fintype Y'] [Fintype Z'] {h : ℕ} {G : ι → Tensor K X Y Z} {S : Tensor K X' Y' Z'}
    (hT : IsDegen h (Tensor.dsum G) S) (e : κ → ι) (he : Function.Injective e) :
    IsDegen h (Tensor.dsum (G ∘ e)) S := by
  rcases nonempty_fintype ι, nonempty_fintype X, nonempty_fintype Y, nonempty_fintype Z with
    ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩⟩
  exact (isRestriction_dsum_comp G e he).trans_isDegen hT

end Degenerations

/-! ### Bini's conversion -/

section Bini

variable [Field K] [Infinite K]

/-- A degeneration of `unit r` whose witness has degree at most `D` gives rank `(D + 1) r`. -/
theorem IsDegen.rank_of_natDegree_le [Finite X] [Finite Y] [Finite Z] {h D r : ℕ}
    {T : Tensor K X Y Z} (α : Matrix (Fin r) X K[X]) (β : Matrix (Fin r) Y K[X])
    (γ : Matrix Z (Fin r) K[X]) (E : Tensor K[X] X Y Z)
    (hw : restrict α β γ ((unit r).map C) =
      (Polynomial.X ^ h : K[X]) • T.map C + (Polynomial.X ^ (h + 1) : K[X]) • E)
    (hD : ∀ x y z, (restrict α β γ ((unit r).map C) x y z).natDegree ≤ D) :
    Rank ((D + 1) * r) T := by
  rcases nonempty_fintype X, nonempty_fintype Y, nonempty_fintype Z with ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩
  let v : Fin (D + 1) ↪ K := Fin.valEmbedding.trans (Infinite.natEmbedding K)
  let c (k : Fin (D + 1)) := (Lagrange.basis univ v k).coeff h
  let e := finProdFinEquiv (m := D + 1) (n := r)
  refine ⟨Matrix.of fun p x => (α (e.symm p).2 x).eval (v (e.symm p).1),
    Matrix.of fun p y => (β (e.symm p).2 y).eval (v (e.symm p).1),
    Matrix.of fun z p => c (e.symm p).1 * (γ z (e.symm p).2).eval (v (e.symm p).1), ?_⟩
  have hunit : (unit r : Tensor K _ _ _).map (C : K →+* K[X]) = unit r :=
    funext fun _ => funext fun _ => funext fun _ => by simp [apply_ite C]
  funext x y z
  have hcoeff : (restrict α β γ ((unit r).map C) x y z).coeff h = T x y z := by
    rw [hw]
    simp [Polynomial.coeff_X_pow_mul']
  rw [← hcoeff, Lagrange.coeff_eq_sum_coeff_basis_smul_eval (s := univ) v.injective.injOn
    (by simpa using Nat.lt_succ_of_le (hD x y z)) h, restrict_unit, ← e.sum_comp,
    Fintype.sum_prod_type, hunit]
  refine Finset.sum_congr rfl fun k _ => ?_
  sum_ring [c, Matrix.of_apply, Equiv.symm_apply_apply, restrict_unit, smul_eq_mul,
    ← Polynomial.coe_evalRingHom, map_sum, map_mul, Algebra.algebraMap_self, RingHom.id_apply]

/-- **Bini's conversion** ([Bini][Bini1980]; [Pass][Pass2026], Lemma 2.4): a degeneration of
`unit r` to `T` gives rank bounds `(D m + 1) r ^ m` on the tensor powers of `T`, for a degree
bound `D` depending only on the degeneration. -/
theorem IsDegen.exists_rank_tpow [Finite X] [Finite Y] [Finite Z] {h r : ℕ}
    {T : Tensor K X Y Z} (hT : IsDegen h T (unit r)) :
    ∃ D : ℕ, ∀ m : ℕ, Rank ((D * m + 1) * r ^ m) (Tensor.tpow m T) := by
  rcases nonempty_fintype X, nonempty_fintype Y, nonempty_fintype Z with ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩
  classical
  obtain ⟨α, β, γ, E, hw⟩ := hT
  let f : X × Y × Z → ℕ := fun ⟨x, y, z⟩ => (restrict α β γ ((unit r).map C) x y z).natDegree
  refine ⟨univ.sup f, fun m => ?_⟩
  obtain ⟨R, hR⟩ := exists_tprodPi_eq (fun _ : Fin m => h) (fun _ => T) fun _ => E
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hR
  obtain ⟨α₁, β₁, γ₁, h₁⟩ := Rank.tpow (IsRestriction.refl (unit r : Tensor K _ _ _)) m
  have h₂ := (restrict_restrict (piKronecker fun _ : Fin m => α) (piKronecker fun _ => β)
    (piKronecker fun _ => γ) (α₁.map C) (β₁.map C) (γ₁.map C) ((unit (r ^ m)).map C)).symm
  rw [← map_restrict, h₁, Tensor.tpow, tprodPi_map, ← restrict_tprodPi] at h₂
  refine IsDegen.rank_of_natDegree_le (h := m * h) (D := univ.sup f * m) _ _ _ R
    (h₂.trans (hw ▸ hR)) fun x y z => ?_
  rw [h₂, tprodPi_apply]
  exact (Polynomial.natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (univ.sup f) fun i _ =>
      Finset.le_sup (f := f) (Finset.mem_univ (x i, y i, z i))).trans_eq (by simp [mul_comm])

end Bini

end Cslib.Tensor
