/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Cartan

import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring

/-!
# `sl_2(K)` Representations, Standard Irreducibles, Ladders, and the Casimir Operator

This module defines the Chevalley-triple presentation `Sl2Rep K V` of representations of
`LieAlgebra.SpecialLinear.sl (Fin 2) K`, bridges it equivalently to Mathlib's Lie algebra
homomorphisms and `LieModule`s, constructs the standard `(m + 1)`-dimensional irreducible
representations `sl2StdRep K m`, and establishes the weight-ladder, highest-weight existence, and
Casimir operator machinery over every characteristic-zero field.

## Main results

* `Cslib.Algebra.LieAndSl2.Sl2Rep`, `Cslib.Algebra.LieAndSl2.Sl2Rep.weightSpace`,
  `Cslib.Algebra.LieAndSl2.Sl2Rep.IsSubrep`,
  `Cslib.Algebra.LieAndSl2.finrank_weightSpace_of_diag_H`: core representation, weight-space
  (including diagonal-`H` dimension counting), and subrepresentation API.
* `Cslib.Algebra.LieAndSl2.Sl2Rep.equivLieHom`, `Cslib.Algebra.LieAndSl2.Sl2Rep.ofLieModule`,
  `Cslib.Algebra.LieAndSl2.Sl2Rep.isSubrep_ofLieModule_iff`: canonical equivalence with
  `LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V` and `LieModule` invariance.
* `Cslib.Algebra.LieAndSl2.sl2StdRep`, `Cslib.Algebra.LieAndSl2.sl2StdRep_irred_and_weights`:
  the standard `(m + 1)`-dimensional irreducible representation `V(m)` with exact weight spaces.
* `Cslib.Algebra.LieAndSl2.sl2_exists_highest_weight_subrep`, `Cslib.Algebra.LieAndSl2.sl2Casimir`,
  `Cslib.Algebra.LieAndSl2.sl2Casimir_eq_smul_of_stdRep_equiv`: existence of cyclic highest-weight
  subrepresentations over any `[CharZero K]` field (via descent from `AlgebraicClosure K`) and the
  central Casimir operator `2(EF + FE) + H²` acting as `m(m + 2)` on copies of `V(m)`.

## Implementation notes

* `Sl2Rep.IsSubrep` is defined as a `Prop`-valued `structure` with named fields `map_E`, `map_F`,
  `map_H` for direct field projection without nested conjunction destructuring.
* The Casimir operator `sl2Casimir` (with `sl2Casimir_comm_{E,F,H}` and
  `sl2Casimir_eq_smul_of_stdRep_equiv`), weight-raising map `Sl2Rep.weightShiftE`, diagonal
  weight-space dimension helper `finrank_weightSpace_of_diag_H`, standard basis actions
  `sl2StdRep_{E,H}_single` / `sl2StdRep_weightSpace_eq_span`, ladder commutation lemmas, and
  highest-weight subrepresentation constructors are exposed for downstream Weyl complete
  reducibility, Clebsch–Gordan, and `q`-binomial unimodality modules.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-! ### `Sl2Rep` definition and equivalence with Mathlib `LieModule`s -/

/-- Chevalley-triple presentation of a representation of `LieAlgebra.SpecialLinear.sl (Fin 2) K` on
a `K`-vector space `V`, canonically equivalent to
`LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V` via `Sl2Rep.equivLieHom` (including
trivial `H = 0` representations). -/
structure Sl2Rep (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  /-- Raising operator `E`. -/
  E : Module.End K V
  /-- Lowering operator `F`. -/
  F : Module.End K V
  /-- Cartan operator `H`. -/
  H : Module.End K V
  /-- Commutation relation `[H, E] = 2 E`. -/
  comm_H_E : H.comp E - E.comp H = (2 : K) • E
  /-- Commutation relation `[H, F] = -2 F`. -/
  comm_H_F : H.comp F - F.comp H = (-2 : K) • F
  /-- Commutation relation `[E, F] = H`. -/
  comm_E_F : E.comp F - F.comp E = H

section BasicAPI

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Integer weight space `V_w = ker(H - w · id)` of an `sl_2`-representation `ρ`. -/
@[expose] def Sl2Rep.weightSpace (ρ : Sl2Rep K V) (w : ℤ) : Submodule K V :=
  LinearMap.ker (ρ.H - (w : K) • LinearMap.id)

/-- Characterization of membership in `ρ.weightSpace w`. -/
@[simp] lemma Sl2Rep.mem_weightSpace_iff (ρ : Sl2Rep K V) (w : ℤ) (v : V) :
    v ∈ ρ.weightSpace w ↔ ρ.H v = (w : K) • v := by
  rw [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- Subrepresentation predicate for a `K`-submodule `W` under `ρ`. -/
structure Sl2Rep.IsSubrep (ρ : Sl2Rep K V) (W : Submodule K V) : Prop where
  /-- `W` is invariant under the raising operator `E`. -/
  map_E : ∀ v ∈ W, ρ.E v ∈ W
  /-- `W` is invariant under the lowering operator `F`. -/
  map_F : ∀ v ∈ W, ρ.F v ∈ W
  /-- `W` is invariant under the Cartan operator `H`. -/
  map_H : ∀ v ∈ W, ρ.H v ∈ W

private lemma Sl2Rep.toLieHom_map_lie (ρ : Sl2Rep K V)
    (x y : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    ⁅x, y⁆.val 0 1 • ρ.E + ⁅x, y⁆.val 1 0 • ρ.F + ⁅x, y⁆.val 0 0 • ρ.H =
      ⁅x.val 0 1 • ρ.E + x.val 1 0 • ρ.F + x.val 0 0 • ρ.H,
        y.val 0 1 • ρ.E + y.val 1 0 • ρ.F + y.val 0 0 • ρ.H⁆ := by
  have htr : ∀ z : LieAlgebra.SpecialLinear.sl (Fin 2) K, z.val 1 1 = -z.val 0 0 := fun z => by
    have hz : z.val.trace = 0 := z.property
    exact eq_neg_of_add_eq_zero_right
      (by simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hz)
  have hx11 : x.val 1 1 = -x.val 0 0 := htr x
  have hy11 : y.val 1 1 = -y.val 0 0 := htr y
  have h01 : ⁅x, y⁆.val 0 1 = 2 * (x.val 0 0 * y.val 0 1 - x.val 0 1 * y.val 0 0) := by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx11, hy11]
    ring
  have h10 : ⁅x, y⁆.val 1 0 = 2 * (x.val 1 0 * y.val 0 0 - x.val 0 0 * y.val 1 0) := by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx11, hy11]
    ring
  have h00 : ⁅x, y⁆.val 0 0 = x.val 0 1 * y.val 1 0 - x.val 1 0 * y.val 0 1 := by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hHE : ⁅ρ.H, ρ.E⁆ = (2 : K) • ρ.E := ρ.comm_H_E
  have hHF : ⁅ρ.H, ρ.F⁆ = (-2 : K) • ρ.F := ρ.comm_H_F
  have hEF : ⁅ρ.E, ρ.F⁆ = ρ.H := ρ.comm_E_F
  have hEH : ⁅ρ.E, ρ.H⁆ = (-2 : K) • ρ.E := by rw [← lie_skew, hHE, ← neg_smul]
  have hFH : ⁅ρ.F, ρ.H⁆ = (2 : K) • ρ.F := by rw [← lie_skew, hHF, ← neg_smul, neg_neg]
  have hFE : ⁅ρ.F, ρ.E⁆ = -ρ.H := by rw [← lie_skew, hEF]
  rw [h01, h10, h00]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hHE, hHF, hEF, hEH, hFH, hFE]
  module

/-- Lie-algebra homomorphism `LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V`
determined by an `Sl2Rep K V`. -/
@[expose] def Sl2Rep.toLieHom (ρ : Sl2Rep K V) :
    LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V where
  toFun x := x.val 0 1 • ρ.E + x.val 1 0 • ρ.F + x.val 0 0 • ρ.H
  map_add' x y := by
    have h : (x.val + y.val) 0 1 • ρ.E + (x.val + y.val) 1 0 • ρ.F + (x.val + y.val) 0 0 • ρ.H =
        (x.val 0 1 • ρ.E + x.val 1 0 • ρ.F + x.val 0 0 • ρ.H) +
          (y.val 0 1 • ρ.E + y.val 1 0 • ρ.F + y.val 0 0 • ρ.H) := by
      simp only [Matrix.add_apply, add_smul]
      abel
    exact h
  map_smul' c x := by
    have h : (c • x.val) 0 1 • ρ.E + (c • x.val) 1 0 • ρ.F + (c • x.val) 0 0 • ρ.H =
        c • (x.val 0 1 • ρ.E + x.val 1 0 • ρ.F + x.val 0 0 • ρ.H) := by
      simp only [Matrix.smul_apply, smul_eq_mul, smul_add, mul_smul]
    exact h
  map_lie' {x y} := by exact Sl2Rep.toLieHom_map_lie ρ x y

/-- Extract an `Sl2Rep K V` from any Lie-algebra homomorphism
`LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V`. -/
@[expose] def Sl2Rep.ofLieHom
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) : Sl2Rep K V where
  E := φ (sl2BasisE K)
  F := φ (sl2BasisF K)
  H := φ (sl2BasisH K)
  comm_H_E := (φ.map_lie (sl2BasisH K) (sl2BasisE K)).symm.trans (by
    rw [(sl2_brackets K).left, map_smul])
  comm_H_F := (φ.map_lie (sl2BasisH K) (sl2BasisF K)).symm.trans (by
    rw [(sl2_brackets K).right.left, map_smul])
  comm_E_F := (φ.map_lie (sl2BasisE K) (sl2BasisF K)).symm.trans
    (congrArg φ (sl2_brackets K).right.right)

/-- Canonical equivalence between `Sl2Rep K V` and Mathlib Lie-algebra homomorphisms
`LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V`. -/
@[expose] def Sl2Rep.equivLieHom (K : Type u) (V : Type v) [Field K]
    [AddCommGroup V] [Module K V] :
    Sl2Rep K V ≃ (LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) where
  toFun := Sl2Rep.toLieHom
  invFun := Sl2Rep.ofLieHom
  left_inv ρ := by
    cases ρ
    simp [Sl2Rep.ofLieHom, Sl2Rep.toLieHom, sl2BasisE, sl2BasisF, sl2BasisH]
  right_inv φ := by
    ext x v
    conv_rhs => rw [sl2_decomp x]
    simp only [Sl2Rep.toLieHom, Sl2Rep.ofLieHom, LieHom.coe_mk, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply]

/-- Extract an `Sl2Rep K V` from any Mathlib
`LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V`. -/
@[expose] def Sl2Rep.ofLieModule (K : Type u) (V : Type v) [Field K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V] : Sl2Rep K V :=
  Sl2Rep.ofLieHom (LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V)

/-- A submodule `W` is an `Sl2Rep.IsSubrep` for `Sl2Rep.ofLieModule K V` iff it is invariant under
the full Mathlib `LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V` action. -/
theorem Sl2Rep.isSubrep_ofLieModule_iff
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V] (W : Submodule K V) :
    (Sl2Rep.ofLieModule K V).IsSubrep W ↔
      ∀ (x : LieAlgebra.SpecialLinear.sl (Fin 2) K), ∀ v ∈ W, ⁅x, v⁆ ∈ W := by
  refine ⟨fun ⟨hE, hF, hH⟩ x v hv => ?_, fun h => ⟨fun v hv => h (sl2BasisE K) v hv,
    fun v hv => h (sl2BasisF K) v hv, fun v hv => h (sl2BasisH K) v hv⟩⟩
  rw [sl2_decomp x, add_lie, add_lie, smul_lie, smul_lie, smul_lie]
  exact add_mem (add_mem (W.smul_mem _ (hE v hv)) (W.smul_mem _ (hF v hv)))
    (W.smul_mem _ (hH v hv))

end BasicAPI

/-- Weight-space dimension of any `Sl2Rep K (ι → K)` on which `H` acts diagonally with integer
weights `wt : ι → ℤ`. -/
lemma finrank_weightSpace_of_diag_H {K : Type u} {ι : Type*} [Field K] [CharZero K]
    [Fintype ι] (ρ : Sl2Rep K (ι → K)) (wt : ι → ℤ)
    (hH : ∀ (f : ι → K) (i : ι), ρ.H f i = (wt i : K) * f i) (w : ℤ) :
    Module.finrank K (ρ.weightSpace w) =
      ((Finset.univ : Finset ι).filter fun i => wt i = w).card := by
  classical
  set P := (Finset.univ : Finset ι).filter fun i => wt i = w
  have hmem : ∀ f : ι → K, f ∈ ρ.weightSpace w ↔ ∀ i, i ∉ P → f i = 0 := by
    intro f
    rw [Sl2Rep.mem_weightSpace_iff, funext_iff]
    constructor
    · intro hf i hi
      have hne_wt : wt i ≠ w := by simpa [P] using hi
      have hfi := hf i
      rw [hH, Pi.smul_apply, smul_eq_mul] at hfi
      have hsub : ((wt i - w : ℤ) : K) * f i = 0 := by
        rw [Int.cast_sub, sub_mul, hfi, sub_self]
      have hne : ((wt i - w : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne_wt)
      exact (mul_eq_zero.mp hsub).resolve_left hne
    · intro hf i
      rw [hH, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ P
      · rw [(Finset.mem_filter.mp hi).right]
      · rw [hf i hi, mul_zero, mul_zero]
  let e : ρ.weightSpace w ≃ₗ[K] (P → K) :=
    { toFun := fun f q => f.val q.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun i => if h : i ∈ P then g ⟨i, h⟩ else 0,
        (hmem _).mpr fun i hi => dite_eq_right hi⟩
      left_inv := fun f => Subtype.ext (funext fun i => by
        dsimp only
        by_cases hi : i ∈ P
        · exact dite_eq_left hi
        · rw [dite_eq_right hi, ((hmem f.val).mp f.property) i hi])
      right_inv := fun g => funext fun q => dite_eq_left q.property }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-! ### Standard `(m + 1)`-dimensional irreducible representation `sl2StdRep K m` -/

section StdRep

variable (K : Type u) [Field K]

private def sl2StdE (m : ℕ) : Module.End K (Fin (m + 1) → K) where
  toFun x j :=
    if h : j.val + 1 < m + 1 then (((j.val + 1) * (m - j.val) : ℕ) : K) * x ⟨j.val + 1, h⟩ else 0
  map_add' x y := by
    ext j
    by_cases hj : j.val + 1 < m + 1 <;>
      simp only [hj, ↓reduceDIte, Pi.add_apply, mul_add, add_zero]
  map_smul' c x := by
    ext j
    by_cases hj : j.val + 1 < m + 1 <;>
      simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
        mul_zero]

private def sl2StdF (m : ℕ) : Module.End K (Fin (m + 1) → K) where
  toFun x j := if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0
  map_add' x y := by
    ext j
    by_cases hj : 0 < j.val <;> simp only [hj, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' c x := by
    ext j
    by_cases hj : 0 < j.val <;>
      simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero]

private def sl2StdH (m : ℕ) : Module.End K (Fin (m + 1) → K) where
  toFun x j := (((m : ℤ) - 2 * (j.val : ℤ) : ℤ) : K) * x j
  map_add' x y := by
    ext j
    simp [mul_add]
  map_smul' c x := by
    ext j
    simp [mul_left_comm]

private lemma sl2Std_comm_H_E (m : ℕ) :
    (sl2StdH K m).comp (sl2StdE K m) - (sl2StdE K m).comp (sl2StdH K m) =
      (2 : K) • sl2StdE K m := by
  ext x j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sl2StdH, sl2StdE, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : j.val + 1 < m + 1
  · simp only [hj, ↓reduceDIte]
    push_cast
    ring
  · simp only [hj, ↓reduceDIte]
    ring

private lemma sl2Std_comm_H_F (m : ℕ) :
    (sl2StdH K m).comp (sl2StdF K m) - (sl2StdF K m).comp (sl2StdH K m) =
      (-2 : K) • sl2StdF K m := by
  ext x j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sl2StdH, sl2StdF, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : 0 < j.val
  · have hsub : ((j.val - 1 : ℕ) : K) = (j.val : K) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp only [hj, ↓reduceDIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hsub]
    ring
  · simp only [hj, ↓reduceDIte]
    ring

private lemma sl2StdF_sl2StdE_apply (m : ℕ)
    (x : Fin (m + 1) → K) (j : Fin (m + 1)) :
    sl2StdF K m (sl2StdE K m x) j =
      (j.val : K) * ((m : K) + 1 - (j.val : K)) * x j := by
  simp only [sl2StdF, sl2StdE, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : 0 < j.val
  · have hlt : j.val - 1 + 1 < m + 1 := by omega
    have hidx : (⟨j.val - 1 + 1, hlt⟩ : Fin (m + 1)) = j := Fin.ext (Nat.sub_add_cancel hj)
    have hsub : ((m - (j.val - 1) : ℕ) : K) = (m : K) + 1 - (j.val : K) := by
      have h1' : m - (j.val - 1) = m + 1 - j.val := by omega
      rw [h1', Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hj1 : j.val - 1 + 1 = j.val := by omega
    rw [dite_eq_left hj, dite_eq_left hlt, hidx, Nat.cast_mul, hj1, hsub]
  · have hj0 : j.val = 0 := by omega
    rw [dite_eq_right hj, hj0, Nat.cast_zero, zero_mul, zero_mul]

private lemma sl2Std_comm_E_F (m : ℕ) :
    (sl2StdE K m).comp (sl2StdF K m) - (sl2StdF K m).comp (sl2StdE K m) = sl2StdH K m := by
  apply LinearMap.ext
  intro x
  ext j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
  rw [sl2StdF_sl2StdE_apply]
  simp only [sl2StdE, sl2StdF, sl2StdH, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (if h : j.val + 1 < m + 1 then
      (((j.val + 1) * (m - j.val) : ℕ) : K) *
        (if h' : 0 < j.val + 1 then x ⟨j.val + 1 - 1, by omega⟩ else 0) else 0) =
      (((j.val + 1 : K) * ((m : K) - (j.val : K))) * x j) := by
    by_cases hj : j.val + 1 < m + 1
    · have hpos : 0 < j.val + 1 := Nat.succ_pos _
      have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (Nat.add_sub_cancel _ 1)
      rw [dite_eq_left hj, dite_eq_left hpos, hidx, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : j.val ≤ m)]
    · have hjm : j.val = m := by omega
      rw [dite_eq_right hj, hjm, sub_self, mul_zero, zero_mul]
  rw [h1]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  ring

/-- Standard `(m + 1)`-dimensional irreducible `sl_2(K)`-representation `V(m)` in the integral
Chevalley basis (`H e_j = (m - 2j) e_j`, `F e_j = e_{j + 1}`, `E e_j = j(m + 1 - j) e_{j - 1}`). -/
def sl2StdRep (m : ℕ) : Sl2Rep K (Fin (m + 1) → K) where
  E := sl2StdE K m
  F := sl2StdF K m
  H := sl2StdH K m
  comm_H_E := sl2Std_comm_H_E K m
  comm_H_F := sl2Std_comm_H_F K m
  comm_E_F := sl2Std_comm_E_F K m

/-- Coordinate action of the raising operator `E` on `sl2StdRep K m`. -/
@[simp] theorem sl2StdRep_E_apply (m : ℕ)
    (x : Fin (m + 1) → K) (j : Fin (m + 1)) :
    (sl2StdRep K m).E x j =
      if h : j.val + 1 < m + 1 then
        (((j.val + 1) * (m - j.val) : ℕ) : K) * x ⟨j.val + 1, h⟩
      else 0 := by
  dsimp only [sl2StdRep, sl2StdE]
  rfl

/-- Coordinate action of the lowering operator `F` on `sl2StdRep K m`. -/
@[simp] theorem sl2StdRep_F_apply (m : ℕ)
    (x : Fin (m + 1) → K) (j : Fin (m + 1)) :
    (sl2StdRep K m).F x j = if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0 := by
  dsimp only [sl2StdRep, sl2StdF]
  rfl

/-- Coordinate action of the Cartan operator `H` on `sl2StdRep K m`. -/
@[simp] theorem sl2StdRep_H_apply (m : ℕ)
    (x : Fin (m + 1) → K) (j : Fin (m + 1)) :
    (sl2StdRep K m).H x j = (((m : ℤ) - 2 * (j.val : ℤ) : ℤ) : K) * x j := by
  dsimp only [sl2StdRep, sl2StdH]
  rfl

/-- Action of `E` on a standard basis vector `e_j` (`j > 0`) of `sl2StdRep K m`. -/
lemma sl2StdRep_E_single (m : ℕ) (j : Fin (m + 1)) (hj : 0 < j.val) :
    (sl2StdRep K m).E (Pi.single j (1 : K)) =
      (((j.val * (m + 1 - j.val) : ℕ) : K)) • Pi.single ⟨j.val - 1, by omega⟩ (1 : K) := by
  ext r
  simp only [sl2StdRep_E_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hr : r = ⟨j.val - 1, by omega⟩
  · subst hr
    have hlt : j.val - 1 + 1 < m + 1 := by omega
    rw [dite_eq_left hlt, show (⟨j.val - 1 + 1, hlt⟩ : Fin (m + 1)) = j from
      Fin.ext (Nat.sub_add_cancel hj), show j.val - 1 + 1 = j.val by omega,
      show m - (j.val - 1) = m + 1 - j.val by omega]
    simp
  · rw [ite_eq_right hr, mul_zero]
    by_cases hlt : r.val + 1 < m + 1
    · have hne : (⟨r.val + 1, hlt⟩ : Fin (m + 1)) ≠ j :=
        fun h => hr (Fin.ext (Nat.eq_sub_of_add_eq (congrArg Fin.val h)))
      rw [dite_eq_left hlt, ite_eq_right hne, mul_zero]
    · rw [dite_eq_right hlt]

private lemma sl2StdRep_E_single_zero (m : ℕ) :
    (sl2StdRep K m).E (Pi.single (0 : Fin (m + 1)) (1 : K)) = 0 := by
  ext r
  rw [sl2StdRep_E_apply]
  split_ifs with hlt
  · simp
  · rfl

private lemma sl2StdRep_F_single (m : ℕ) (j : Fin (m + 1)) (hj : j.val + 1 < m + 1) :
    (sl2StdRep K m).F (Pi.single j (1 : K)) = Pi.single ⟨j.val + 1, hj⟩ (1 : K) := by
  ext r
  rw [sl2StdRep_F_apply]
  by_cases hr : 0 < r.val
  · simp only [hr, ↓reduceDIte, Pi.single_apply]
    by_cases heq : r = ⟨j.val + 1, hj⟩
    · subst heq
      simp
    · have hne : (⟨r.val - 1, by omega⟩ : Fin (m + 1)) ≠ j :=
        fun h => heq (Fin.ext (Nat.eq_add_of_sub_eq hr (congrArg Fin.val h)))
      simp [heq, hne]
  · have hne : r ≠ ⟨j.val + 1, hj⟩ := fun h =>
      Nat.succ_ne_zero j.val ((congrArg Fin.val h).symm.trans (Nat.eq_zero_of_not_pos hr))
    simp [hr, hne]

private lemma sl2StdRep_F_single_last (m : ℕ) :
    (sl2StdRep K m).F (Pi.single (Fin.last m) (1 : K)) = 0 := by
  ext r
  rw [sl2StdRep_F_apply]
  split_ifs with hr
  · have hne : (⟨r.val - 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m :=
      fun h => (show r.val - 1 ≠ m by omega) (congrArg Fin.val h)
    simp [hne]
  · rfl

/-- Action of `H` on a standard basis vector `e_j` of `sl2StdRep K m`. -/
lemma sl2StdRep_H_single (m : ℕ) (j : Fin (m + 1)) :
    (sl2StdRep K m).H (Pi.single j (1 : K)) =
      (((m : ℤ) - 2 * (j.val : ℤ) : ℤ) : K) • Pi.single j (1 : K) := by
  ext r
  rw [sl2StdRep_H_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hr : r = j
  · subst hr
    simp
  · simp [hr]

private lemma sl2StdRep_mem_weightSpace_iff (m : ℕ)
    (w : ℤ) (x : Fin (m + 1) → K) :
    x ∈ (sl2StdRep K m).weightSpace w ↔
      ∀ j : Fin (m + 1), (((m : ℤ) - 2 * (j.val : ℤ) - w : ℤ) : K) * x j = 0 := by
  rw [Sl2Rep.mem_weightSpace_iff, funext_iff]
  refine forall_congr' fun j => ?_
  rw [sl2StdRep_H_apply, Pi.smul_apply, smul_eq_mul, ← sub_eq_zero, ← sub_mul, ← Int.cast_sub]

/-- The `(m - 2j)`-weight space of `sl2StdRep K m` is spanned by the `j`-th standard basis
vector. -/
lemma sl2StdRep_weightSpace_eq_span [CharZero K] (m : ℕ) (j : Fin (m + 1)) :
    (sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ)) = K ∙ Pi.single j (1 : K) := by
  ext x
  rw [sl2StdRep_mem_weightSpace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨x j, ?_⟩
    ext r
    by_cases hr : r = j
    · subst hr
      simp
    · have hne : (((m : ℤ) - 2 * (r.val : ℤ) - ((m : ℤ) - 2 * (j.val : ℤ)) : ℤ) : K) ≠ 0 := by
        rw [Int.cast_ne_zero]
        have : r.val ≠ j.val := fun h => hr (Fin.ext h)
        omega
      have hxr : x r = 0 := (mul_eq_zero.mp (hx r)).resolve_left hne
      simp [hr, hxr]
  · rintro ⟨c, rfl⟩ r
    by_cases hr : r = j
    · subst hr
      simp
    · simp [hr]

private lemma sl2StdRep_irred [CharZero K] (m : ℕ)
    (W : Submodule K (Fin (m + 1) → K)) (hW : (sl2StdRep K m).IsSubrep W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hWbot (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr (hnone x hx))
    -- Induct downward on the maximum nonzero coordinate `k` to reach `e₀ ∈ W`.
    have hreach0 : ∀ k : ℕ, (hk : k < m + 1) →
        ∀ u ∈ W, u ⟨k, hk⟩ ≠ 0 → (∀ j : Fin (m + 1), k < j.val → u j = 0) →
        Pi.single (0 : Fin (m + 1)) (1 : K) ∈ W := by
      intro k
      induction k with
      | zero =>
        intro _ u huW hu0 htop
        have hu_eq : u = u 0 • Pi.single (0 : Fin (m + 1)) (1 : K) := by
          ext j
          cases j using Fin.cases with
          | zero => simp
          | succ j' => simp [htop j'.succ (Nat.succ_pos _)]
        have hu0' : u 0 ≠ 0 := hu0
        have := W.smul_mem (u 0)⁻¹ (hu_eq ▸ huW)
        rwa [smul_smul, inv_mul_cancel₀ hu0', one_smul] at this
      | succ k ih =>
        intro hk u huW huk htop
        have hEuk : (sl2StdRep K m).E u ⟨k, by omega⟩ ≠ 0 := by
          rw [sl2StdRep_E_apply, dite_eq_left hk]
          have hpos : 0 < (k + 1) * (m - k) := Nat.mul_pos (Nat.succ_pos k) (by omega)
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)) huk
        have hEtop : ∀ j : Fin (m + 1), k < j.val → (sl2StdRep K m).E u j = 0 := fun j hj => by
          rw [sl2StdRep_E_apply]
          split_ifs with hlt
          · rw [htop ⟨j.val + 1, hlt⟩ (Nat.succ_lt_succ hj), mul_zero]
          · rfl
        exact ih (by omega) _ (hW.map_E u huW) hEuk hEtop
    classical
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j => v j ≠ 0
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv0
    have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
    let kmax := S.max' hSne
    have hkmax_top : ∀ j : Fin (m + 1), kmax.val < j.val → v j = 0 := fun j hj =>
      by_contra fun hvj =>
        (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩)).not_gt hj
    have he0 : Pi.single (0 : Fin (m + 1)) (1 : K) ∈ W :=
      hreach0 kmax.val kmax.isLt v hvW (Finset.mem_filter.mp (Finset.max'_mem S hSne)).right
        hkmax_top
    -- Apply `F` repeatedly to generate every standard basis vector `e_j ∈ W`.
    have hall : ∀ j : ℕ, (hj : j < m + 1) → Pi.single (⟨j, hj⟩ : Fin (m + 1)) (1 : K) ∈ W := by
      intro j
      induction j with
      | zero => exact fun _ => he0
      | succ j ih => exact fun hj =>
          sl2StdRep_F_single K m ⟨j, by omega⟩ hj ▸ hW.map_F _ (ih (by omega))
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : x = ∑ j : Fin (m + 1), x j • Pi.single j (1 : K) := by
      ext r
      simp [Pi.single_apply]
    exact hx ▸ Submodule.sum_mem W fun j _ => W.smul_mem _ (hall j.val j.isLt)

/-- Irreducibility and exact weight-space decomposition of `sl2StdRep K m` over every
characteristic-zero field `K`. -/
theorem sl2StdRep_irred_and_weights [CharZero K] (m : ℕ) :
    (∀ W : Submodule K (Fin (m + 1) → K), (sl2StdRep K m).IsSubrep W → W = ⊥ ∨ W = ⊤) ∧
    (∀ j : Fin (m + 1),
      Module.finrank K ((sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ))) = 1) ∧
    ∀ w : ℤ, (¬ ∃ j : Fin (m + 1), w = (m : ℤ) - 2 * (j.val : ℤ)) →
      (sl2StdRep K m).weightSpace w = ⊥ := by
  refine ⟨sl2StdRep_irred K m, fun j => ?_, fun w hnot => ?_⟩
  · rw [sl2StdRep_weightSpace_eq_span K m j]
    exact finrank_span_singleton (fun (h : (Pi.single j (1 : K) : Fin (m + 1) → K) = 0) =>
      (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h j))
  · rw [eq_bot_iff]
    intro x hx
    rw [sl2StdRep_mem_weightSpace_iff] at hx
    rw [Submodule.mem_bot]
    ext j
    have hne : (((m : ℤ) - 2 * (j.val : ℤ) - w : ℤ) : K) ≠ 0 := by
      rw [Int.cast_ne_zero]
      intro h0
      exact hnot ⟨j, by omega⟩
    exact (mul_eq_zero.mp (hx j)).resolve_left hne

end StdRep

/-! ### Weight ladders, highest-weight existence, and the Casimir operator -/

section LaddersAndCasimir

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Pointwise form of `[H, E] = 2 E`. -/
private lemma sl2_H_E_apply (ρ : Sl2Rep K V) (v : V) :
    ρ.H (ρ.E v) = ρ.E (ρ.H v) + (2 : K) • ρ.E v := by
  have h := LinearMap.congr_fun ρ.comm_H_E v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
  exact eq_add_of_sub_eq' h

/-- The raising operator `E` shifts integer weight spaces by `+2`. -/
lemma Sl2Rep.E_mem_weightSpace (ρ : Sl2Rep K V) {k : ℤ} {v : V}
    (hv : v ∈ ρ.weightSpace k) : ρ.E v ∈ ρ.weightSpace (k + 2) := by
  rw [Sl2Rep.mem_weightSpace_iff] at hv ⊢
  rw [sl2_H_E_apply, hv, map_smul, ← add_smul]
  push_cast
  rfl

/-- The raising operator `E` restricted as a linear map `V_k →ₗ[K] V_{k + 2}`. -/
@[expose] def Sl2Rep.weightShiftE (ρ : Sl2Rep K V) (k : ℤ) :
    ρ.weightSpace k →ₗ[K] ρ.weightSpace (k + 2) where
  toFun v := ⟨ρ.E v.val, ρ.E_mem_weightSpace v.property⟩
  map_add' a b := Subtype.ext (map_add ρ.E a.val b.val)
  map_smul' c a := Subtype.ext (map_smul ρ.E c a.val)

/-- Underlying vector value of `ρ.weightShiftE k v`. -/
@[simp] lemma Sl2Rep.weightShiftE_apply (ρ : Sl2Rep K V) (k : ℤ) (v : ρ.weightSpace k) :
    (ρ.weightShiftE k v).val = ρ.E v.val := rfl

/-- Pointwise form of `[H, F] = -2 F`. -/
private lemma sl2_H_F_apply (ρ : Sl2Rep K V) (v : V) :
    ρ.H (ρ.F v) = ρ.F (ρ.H v) - (2 : K) • ρ.F v := by
  have h := LinearMap.congr_fun ρ.comm_H_F v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [eq_add_of_sub_eq' h]
  module

/-- Pointwise form of `[E, F] = H`. -/
private lemma sl2_E_F_apply (ρ : Sl2Rep K V) (v : V) :
    ρ.E (ρ.F v) = ρ.F (ρ.E v) + ρ.H v := by
  have h := LinearMap.congr_fun ρ.comm_E_F v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
  exact eq_add_of_sub_eq' h

private lemma pow_eigenvector_of_bracket {H T : Module.End K V} {δ : K}
    (hcomm : ∀ u, H (T u) = T (H u) + δ • T u) {v : V} {μ : K} (hv : H v = μ • v) (k : ℕ) :
    H ((T ^ k) v) = (μ + δ * (k : K)) • (T ^ k) v := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, hcomm, ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- Iterated raising raises the `H`-eigenvalue by `2 k`. -/
lemma sl2_H_pow_E (ρ : Sl2Rep K V) {v : V} {μ : K} (hv : ρ.H v = μ • v) (k : ℕ) :
    ρ.H ((ρ.E ^ k) v) = (μ + 2 * (k : K)) • (ρ.E ^ k) v :=
  pow_eigenvector_of_bracket (sl2_H_E_apply ρ) hv k

/-- Iterated lowering lowers the `H`-eigenvalue by `2 k`. -/
private lemma sl2_H_pow_F (ρ : Sl2Rep K V) {v : V} {μ : K} (hv : ρ.H v = μ • v) (k : ℕ) :
    ρ.H ((ρ.F ^ k) v) = (μ - 2 * (k : K)) • (ρ.F ^ k) v := by
  have h := pow_eigenvector_of_bracket (δ := (-2 : K))
    (fun u => by rw [sl2_H_F_apply, neg_smul, sub_eq_add_neg]) hv k
  rw [h]
  congr 1
  ring

private lemma sl2_E_pow_F_succ (ρ : Sl2Rep K V) {v : V} {μ : K}
    (hvH : ρ.H v = μ • v) (hvE : ρ.E v = 0) (k : ℕ) :
    ρ.E ((ρ.F ^ (k + 1)) v) = (((k : K) + 1) * (μ - (k : K))) • (ρ.F ^ k) v := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, sub_zero, one_mul, sl2_E_F_apply,
      hvE, map_zero, hvH]
    rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, sl2_E_F_apply, ih, map_smul,
      sl2_H_pow_F ρ hvH (k + 1)]
    have hpow : ρ.F ((ρ.F ^ k) v) = (ρ.F ^ (k + 1)) v := by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hpow, ← add_smul]
    congr 1
    push_cast
    ring

private lemma linearIndependent_pow_of_eigenvector_step [CharZero K]
    {H T : Module.End K V} {v : V} {μ δ : K} (hδ : δ ≠ 0)
    (hstep : ∀ k : ℕ, H ((T ^ k) v) = (μ + δ * (k : K)) • (T ^ k) v)
    {N : ℕ} (hne : ∀ i : Fin N, (T ^ i.val) v ≠ 0) :
    LinearIndependent K (fun i : Fin N => (T ^ i.val) v) := by
  have hinj : Function.Injective (fun i : Fin N => μ + δ * (i.val : K)) := by
    intro i j h
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hδ (add_left_cancel h)))
  exact ((Module.End.eigenspaces_iSupIndep H).comp hinj).linearIndependent _
    (fun i => Module.End.mem_eigenspace_iff.mpr (hstep i.val)) hne

private lemma exists_pow_ne_zero_and_succ_eq_zero [CharZero K] [FiniteDimensional K V]
    {H T : Module.End K V} {v : V} {μ δ : K} (hv : v ≠ 0) (hδ : δ ≠ 0)
    (hstep : ∀ k : ℕ, H ((T ^ k) v) = (μ + δ * (k : K)) • (T ^ k) v) :
    ∃ r : ℕ, (T ^ r) v ≠ 0 ∧ (T ^ (r + 1)) v = 0 := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ k : ℕ, (T ^ k) v ≠ 0 := fun k => by
    induction k with
    | zero => simpa using hv
    | succ k ih => exact hnone k ih
  have hli := linearIndependent_pow_of_eigenvector_step hδ hstep
    (N := Module.finrank K V + 1) (fun i => hall i.val)
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

private lemma sl2_highest_weight_ladder_length [CharZero K] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) {v₀ : V} {μ : K} (hv₀_ne : v₀ ≠ 0) (hv₀_H : ρ.H v₀ = μ • v₀)
    (hv₀_E : ρ.E v₀ = 0) :
    ∃ m : ℕ, (ρ.F ^ m) v₀ ≠ 0 ∧ (ρ.F ^ (m + 1)) v₀ = 0 ∧ μ = (m : K) := by
  obtain ⟨m, hm_ne, hm_zero⟩ :=
    exists_pow_ne_zero_and_succ_eq_zero hv₀_ne (by norm_num : (-2 : K) ≠ 0)
      (fun k => by
        rw [sl2_H_pow_F ρ hv₀_H k]
        congr 1
        ring)
  have hE0 := sl2_E_pow_F_succ ρ hv₀_H hv₀_E m
  rw [hm_zero, map_zero] at hE0
  have hcoef := (smul_eq_zero.mp hE0.symm).resolve_right hm_ne
  have hm1 : (m : K) + 1 ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  exact ⟨m, hm_ne, hm_zero, sub_eq_zero.mp ((mul_eq_zero.mp hcoef).resolve_left hm1)⟩

private lemma sl2_exists_int_eigenvalue_over_algClosed [CharZero K] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) {v : V} {μ : K} (hv : v ≠ 0) (hvH : ρ.H v = μ • v) :
    ∃ w : ℤ, μ = (w : K) := by
  -- Step 1: raise `v` until `(ρ.E ^ r) v` is a nonzero highest-weight vector.
  obtain ⟨r, hr_ne, hr_zero⟩ :=
    exists_pow_ne_zero_and_succ_eq_zero hv (by norm_num : (2 : K) ≠ 0) (sl2_H_pow_E ρ hvH)
  have hv₀_H : ρ.H ((ρ.E ^ r) v) = (μ + 2 * (r : K)) • (ρ.E ^ r) v := sl2_H_pow_E ρ hvH r
  have hv₀_E : ρ.E ((ρ.E ^ r) v) = 0 := by
    rwa [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
  -- Step 2: the highest weight of `(ρ.E ^ r) v` is a nonnegative integer `m`.
  obtain ⟨m, _, _, hm_eq⟩ := sl2_highest_weight_ladder_length ρ hr_ne hv₀_H hv₀_E
  refine ⟨(m : ℤ) - 2 * (r : ℤ), ?_⟩
  push_cast
  linear_combination hm_eq

/-- Every nontrivial finite-dimensional `sl_2(K)`-representation over any `[Field K] [CharZero K]`
has an integer `H`-eigenvalue directly in `K` (by descending from `AlgebraicClosure K`). -/
private lemma sl2_exists_int_eigenvector [CharZero K] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) (hne : Nontrivial V) :
    ∃ (w : ℤ) (v : V), v ≠ 0 ∧ ρ.H v = (w : K) • v := by
  -- Base-change `ρ` to `AlgebraicClosure K` to find an integer eigenvalue `w : ℤ`.
  let Kbar := AlgebraicClosure K
  let ι : K →+* Kbar := algebraMap K Kbar
  let d := Module.finrank K V
  let b : Module.Basis (Fin d) K V := Module.finBasis K V
  let toMat : Module.End K V ≃ₐ[K] Matrix (Fin d) (Fin d) K := LinearMap.toMatrixAlgEquiv b
  let mapEnd : Module.End K V →+* Module.End Kbar (Fin d → Kbar) :=
    (Matrix.toLinAlgEquiv' (R := Kbar) (n := Fin d)).toRingHom.comp
      ((RingHom.mapMatrix (m := Fin d) ι).comp toMat.toRingHom)
  have hmap_smul : ∀ (c : K) (f : Module.End K V), mapEnd (c • f) = ι c • mapEnd f := fun c f => by
    have h : (toMat (c • f)).map ι = ι c • (toMat f).map ι := by
      rw [map_smul]
      exact Matrix.ext fun _ _ => map_mul ι _ _
    exact (congrArg Matrix.toLinAlgEquiv' h).trans (map_smul Matrix.toLinAlgEquiv' (ι c) _)
  let ρbar : Sl2Rep Kbar (Fin d → Kbar) :=
    { E := mapEnd ρ.E
      F := mapEnd ρ.F
      H := mapEnd ρ.H
      comm_H_E := by
        have h := congrArg mapEnd ρ.comm_H_E
        rw [map_sub, hmap_smul, map_ofNat] at h
        simpa only [← Module.End.mul_eq_comp, map_mul] using h
      comm_H_F := by
        have h := congrArg mapEnd ρ.comm_H_F
        rw [map_sub, hmap_smul, map_neg, map_ofNat] at h
        simpa only [← Module.End.mul_eq_comp, map_mul] using h
      comm_E_F := by
        have h := congrArg mapEnd ρ.comm_E_F
        rw [map_sub] at h
        simpa only [← Module.End.mul_eq_comp, map_mul] using h }
  have hnt_bar : Nontrivial (Fin d → Kbar) := by
    have : Nonempty (Fin d) := ⟨⟨0, Module.finrank_pos⟩⟩
    infer_instance
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ρbar.H
  obtain ⟨vbar, hvbar_mem, hvbar_ne⟩ := hμ.exists_hasEigenvector
  obtain ⟨w, rfl⟩ := sl2_exists_int_eigenvalue_over_algClosed ρbar hvbar_ne
    (Module.End.mem_eigenspace_iff.mp hvbar_mem)
  -- Descend `det (toMat ρ.H - w · I) = 0` from `Kbar` to `K` via `det_eq_zero_iff_ker_ne_bot`.
  let fH : Module.End K V := ρ.H - (w : K) • LinearMap.id
  have hker_bar : LinearMap.ker (ρbar.H - (w : Kbar) • LinearMap.id) ≠ ⊥ := fun h =>
    hvbar_ne (LinearMap.ker_eq_bot'.mp h vbar (by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Module.End.mem_eigenspace_iff.mp hvbar_mem, sub_self]))
  have hmap_fH : mapEnd fH = ρbar.H - (w : Kbar) • LinearMap.id := by
    rw [map_sub, hmap_smul, map_intCast,
      show mapEnd LinearMap.id = LinearMap.id from map_one mapEnd]
  have hdet_bar : (ι.mapMatrix (LinearMap.toMatrix b b fH)).det = 0 := by
    rw [← Matrix.det_mulVecLin,
      show (ι.mapMatrix (LinearMap.toMatrix b b fH)).mulVecLin = mapEnd fH from rfl, hmap_fH]
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker_bar
  have hdet : fH.det = 0 := by
    rw [← LinearMap.det_toMatrix b]
    exact ι.injective (by
      rw [RingHom.map_det, map_zero]
      exact hdet_bar)
  have hker : fH.ker ≠ ⊥ := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet
  obtain ⟨v, hv_ne, hv_mem⟩ : ∃ v, v ≠ 0 ∧ fH v = 0 := by
    by_contra hall
    push Not at hall
    exact hker (LinearMap.ker_eq_bot'.mpr fun v hv => by_contra fun hvne => hall v hvne hv)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv_mem
  exact ⟨w, v, hv_ne, sub_eq_zero.mp hv_mem⟩

/-- Any nonzero highest-weight vector `v₀` (`ρ.H v₀ = μ • v₀`, `ρ.E v₀ = 0`) generates an
irreducible cyclic subrepresentation isomorphic to `sl2StdRep K m` with `μ = m`. -/
lemma sl2_subrep_of_highest_weight_vector [CharZero K] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) {v₀ : V} {μ : K} (hv₀_ne : v₀ ≠ 0) (hv₀_H : ρ.H v₀ = μ • v₀)
    (hv₀_E : ρ.E v₀ = 0) :
    ∃ (m : ℕ) (W : Submodule K V) (φ : (Fin (m + 1) → K) ≃ₗ[K] W),
      μ = (m : K) ∧
      v₀ ∈ W ∧
      ρ.IsSubrep W ∧
      (∀ x, (φ ((sl2StdRep K m).E x)).val = ρ.E (φ x).val) ∧
      (∀ x, (φ ((sl2StdRep K m).F x)).val = ρ.F (φ x).val) ∧
      (∀ x, (φ ((sl2StdRep K m).H x)).val = ρ.H (φ x).val) := by
  obtain ⟨m, hm_ne, hm_zero, hμ_eq⟩ := sl2_highest_weight_ladder_length ρ hv₀_ne hv₀_H hv₀_E
  have hv₀_Hm : ρ.H v₀ = (m : K) • v₀ := hμ_eq ▸ hv₀_H
  have hall_ne : ∀ j : Fin (m + 1), (ρ.F ^ j.val) v₀ ≠ 0 := fun j h0 => hm_ne (by
    have hm_eq : m = (m - j.val) + j.val := (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)).symm
    conv_lhs => rw [hm_eq, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [h0, map_zero])
  -- Build the ladder embedding via `Pi.basisFun.constr` and check equivariance on basis vectors.
  let b := Pi.basisFun K (Fin (m + 1))
  let vecs : Fin (m + 1) → V := fun j => (ρ.F ^ j.val) v₀
  have hli : LinearIndependent K vecs :=
    linearIndependent_pow_of_eigenvector_step (by norm_num : (-2 : K) ≠ 0)
      (fun k => by
        rw [sl2_H_pow_F ρ hv₀_Hm k]
        congr 1
        ring) hall_ne
  let f : (Fin (m + 1) → K) →ₗ[K] V := b.constr K vecs
  have hfb : ∀ j : Fin (m + 1), f (Pi.single j (1 : K)) = vecs j := fun j => by
    simpa only [b, Pi.basisFun_apply] using b.constr_basis K vecs j
  have hf_E : ∀ x, f ((sl2StdRep K m).E x) = ρ.E (f x) :=
    LinearMap.congr_fun (b.ext (f₁ := f.comp (sl2StdRep K m).E) (f₂ := ρ.E.comp f) fun j => by
      simp only [LinearMap.comp_apply, b, Pi.basisFun_apply]
      rw [hfb]
      cases j using Fin.cases with
      | zero => simpa [vecs, sl2StdRep_E_single_zero] using hv₀_E.symm
      | succ j' =>
        rw [sl2StdRep_E_single K m j'.succ (Nat.succ_pos j'.val), map_smul, hfb]
        dsimp only [vecs]
        rw [Fin.val_succ, Nat.add_sub_cancel, sl2_E_pow_F_succ ρ hv₀_Hm hv₀_E j'.val]
        congr 1
        rw [Nat.add_sub_add_right, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (by omega : j'.val ≤ m)])
  have hf_F : ∀ x, f ((sl2StdRep K m).F x) = ρ.F (f x) :=
    LinearMap.congr_fun (b.ext (f₁ := f.comp (sl2StdRep K m).F) (f₂ := ρ.F.comp f) fun j => by
      simp only [LinearMap.comp_apply, b, Pi.basisFun_apply]
      rw [hfb]
      by_cases hj : j.val + 1 < m + 1
      · rw [sl2StdRep_F_single K m j hj, hfb]
        dsimp only [vecs]
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      · have hlast : j = Fin.last m := Fin.ext (by
          dsimp only [Fin.last]
          omega)
        subst hlast
        rw [sl2StdRep_F_single_last, map_zero]
        dsimp only [vecs, Fin.val_last]
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ', hm_zero])
  have hf_H : ∀ x, f ((sl2StdRep K m).H x) = ρ.H (f x) :=
    LinearMap.congr_fun (b.ext (f₁ := f.comp (sl2StdRep K m).H) (f₂ := ρ.H.comp f) fun j => by
      simp only [LinearMap.comp_apply, b, Pi.basisFun_apply]
      rw [sl2StdRep_H_single, map_smul, hfb]
      dsimp only [vecs]
      rw [sl2_H_pow_F ρ hv₀_Hm j.val]
      congr 1
      simp)
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx =>
    funext fun j => Fintype.linearIndependent_iff.mp hli x
      (by simpa [f, b, Module.Basis.constr_apply_fintype] using hx) j
  let W := LinearMap.range f
  let φ : (Fin (m + 1) → K) ≃ₗ[K] W := LinearEquiv.ofInjective f hf_inj
  have hv₀_mem : v₀ ∈ W := ⟨Pi.single 0 (1 : K), by simpa [vecs] using hfb 0⟩
  exact ⟨m, W, φ, hμ_eq, hv₀_mem,
    ⟨fun _ ⟨x, h⟩ => ⟨_, h ▸ hf_E x⟩, fun _ ⟨x, h⟩ => ⟨_, h ▸ hf_F x⟩,
      fun _ ⟨x, h⟩ => ⟨_, h ▸ hf_H x⟩⟩,
    hf_E, hf_F, hf_H⟩

/-- Every nontrivial finite-dimensional `sl_2(K)`-representation over `[CharZero K]` contains an
irreducible cyclic highest-weight subrepresentation isomorphic to `sl2StdRep K m`. -/
lemma sl2_exists_highest_weight_subrep [CharZero K] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) (hne : Nontrivial V) :
    ∃ (m : ℕ) (W : Submodule K V) (φ : (Fin (m + 1) → K) ≃ₗ[K] W),
      ρ.IsSubrep W ∧
      (∀ x, (φ ((sl2StdRep K m).E x)).val = ρ.E (φ x).val) ∧
      (∀ x, (φ ((sl2StdRep K m).F x)).val = ρ.F (φ x).val) ∧
      (∀ x, (φ ((sl2StdRep K m).H x)).val = ρ.H (φ x).val) := by
  obtain ⟨w, v, hv_ne, hvH⟩ := sl2_exists_int_eigenvector ρ hne
  obtain ⟨r, hr_ne, hr_zero⟩ :=
    exists_pow_ne_zero_and_succ_eq_zero hv_ne (by norm_num : (2 : K) ≠ 0) (sl2_H_pow_E ρ hvH)
  have hv₀_E : ρ.E ((ρ.E ^ r) v) = 0 := by
    rwa [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
  obtain ⟨m, W, φ, rest⟩ :=
    sl2_subrep_of_highest_weight_vector ρ hr_ne (sl2_H_pow_E ρ hvH r) hv₀_E
  obtain ⟨_, _, hsub⟩ := rest
  exact ⟨m, W, φ, hsub⟩

/-- Casimir operator `C = 2(EF + FE) + H²` of an `sl_2`-representation `ρ`. -/
@[expose] def sl2Casimir (ρ : Sl2Rep K V) : Module.End K V :=
  (2 : K) • (ρ.E.comp ρ.F + ρ.F.comp ρ.E) + ρ.H.comp ρ.H

/-- The Casimir operator commutes with `E`. -/
lemma sl2Casimir_comm_E (ρ : Sl2Rep K V) (v : V) :
    sl2Casimir ρ (ρ.E v) = ρ.E (sl2Casimir ρ v) := by
  have hEF : ∀ u, ρ.E (ρ.F u) = ρ.F (ρ.E u) + ρ.H u := sl2_E_F_apply ρ
  have hHE : ∀ u, ρ.H (ρ.E u) = ρ.E (ρ.H u) + (2 : K) • ρ.E u := sl2_H_E_apply ρ
  simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add, map_smul, hEF, hHE]
  module

/-- The Casimir operator commutes with `F`. -/
lemma sl2Casimir_comm_F (ρ : Sl2Rep K V) (v : V) :
    sl2Casimir ρ (ρ.F v) = ρ.F (sl2Casimir ρ v) := by
  have hEF : ∀ u, ρ.E (ρ.F u) = ρ.F (ρ.E u) + ρ.H u := sl2_E_F_apply ρ
  have hHF : ∀ u, ρ.H (ρ.F u) = ρ.F (ρ.H u) - (2 : K) • ρ.F u := sl2_H_F_apply ρ
  simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add, map_sub, map_smul, hEF, hHF]
  module

/-- The Casimir operator commutes with `H`. -/
lemma sl2Casimir_comm_H (ρ : Sl2Rep K V) (v : V) :
    sl2Casimir ρ (ρ.H v) = ρ.H (sl2Casimir ρ v) := by
  have hHE : ∀ u, ρ.H (ρ.E u) = ρ.E (ρ.H u) + (2 : K) • ρ.E u := sl2_H_E_apply ρ
  have hHF : ∀ u, ρ.H (ρ.F u) = ρ.F (ρ.H u) - (2 : K) • ρ.F u := sl2_H_F_apply ρ
  simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add, map_sub, map_smul, hHE, hHF]
  module

/-- Any `sl_2`-equivariant linear map intertwines the Casimir operators. -/
private lemma sl2Casimir_intertwine {W : Type w} [AddCommGroup W] [Module K W]
    {ρ₁ : Sl2Rep K V} {ρ₂ : Sl2Rep K W} (f : V →ₗ[K] W)
    (hE : ∀ x, f (ρ₁.E x) = ρ₂.E (f x))
    (hF : ∀ x, f (ρ₁.F x) = ρ₂.F (f x))
    (hH : ∀ x, f (ρ₁.H x) = ρ₂.H (f x)) (x : V) :
    sl2Casimir ρ₂ (f x) = f (sl2Casimir ρ₁ x) := by
  simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add, map_smul, hE, hF, hH]

/-- The Casimir operator acts on `sl2StdRep K m` as the scalar `m(m + 2)`. -/
private lemma sl2Casimir_stdRep (K : Type u) [Field K] (m : ℕ) (x : Fin (m + 1) → K) :
    sl2Casimir (sl2StdRep K m) x = (((m * (m + 2) : ℕ) : K)) • x := by
  have hEF := sl2_E_F_apply (sl2StdRep K m) x
  have hC : sl2Casimir (sl2StdRep K m) x =
      (4 : K) • (sl2StdRep K m).F ((sl2StdRep K m).E x) +
        (2 : K) • (sl2StdRep K m).H x + (sl2StdRep K m).H ((sl2StdRep K m).H x) := by
    simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, hEF]
    module
  rw [hC]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sl2StdRep_H_apply]
  have hFE : (sl2StdRep K m).F ((sl2StdRep K m).E x) j =
      (j.val : K) * ((m : K) + 1 - (j.val : K)) * x j :=
    sl2StdF_sl2StdE_apply K m x j
  rw [hFE]
  push_cast
  ring

/-- On any subrepresentation `W` isomorphic to `sl2StdRep K m`, the Casimir operator acts as the
scalar `m(m + 2)`. -/
lemma sl2Casimir_eq_smul_of_stdRep_equiv {W : Submodule K V} {ρ : Sl2Rep K V} {m : ℕ}
    (φ : (Fin (m + 1) → K) ≃ₗ[K] W)
    (hE : ∀ x, (φ ((sl2StdRep K m).E x)).val = ρ.E (φ x).val)
    (hF : ∀ x, (φ ((sl2StdRep K m).F x)).val = ρ.F (φ x).val)
    (hH : ∀ x, (φ ((sl2StdRep K m).H x)).val = ρ.H (φ x).val)
    {w : V} (hw : w ∈ W) :
    sl2Casimir ρ w = (((m * (m + 2) : ℕ) : K)) • w := by
  obtain ⟨x, hx⟩ := φ.surjective ⟨w, hw⟩
  have hxw : (W.subtype.comp φ.toLinearMap) x = w := congrArg Subtype.val hx
  rw [← hxw, sl2Casimir_intertwine (W.subtype.comp φ.toLinearMap) hE hF hH x,
    sl2Casimir_stdRep, map_smul]

end LaddersAndCasimir

end Cslib.Algebra.LieAndSl2
