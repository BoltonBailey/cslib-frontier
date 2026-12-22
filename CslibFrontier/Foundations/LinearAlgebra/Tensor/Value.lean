/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: the value of a tensor)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.LevelBlock
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The value of a tensor

The *cyclic rotation* of a tensor `T ∈ U ⊗ V ⊗ W` is `T^C ∈ V ⊗ W ⊗ U` with the same
coefficients (`Cslib.Tensor.cycRot`), and its *cyclic symmetrization* is
`T ⊗ T^C ⊗ T^{C²}` (`Cslib.Tensor.cycSym`). Following [Le Gall][LeGall2014], §2.2, whose
presentation follows A. M. Davie and A. J. Stothers (*Improved bound for complexity of matrix
multiplication*, Proc. Roy. Soc. Edinburgh 143A (2013)), the *value* of `T` at `ρ ∈ [2, 3]` is
`V_ρ(T) = lim_N V_{ρ,N}(T)`, where `V_{ρ,N}(T)` is the maximum of `(e m^ρ)^{1/(3N)}` over all
pairs `(e, m)` such that `e` disjoint copies of `⟨m, m, m⟩` are a degeneration of
`(T ⊗ T^C ⊗ T^{C²})^{⊗N}` ([Le Gall][LeGall2014], Definition 2.1).

The library has no real-valued value. Instead `Cslib.Tensor.LeLogValue ρ T v` states the lower
bound `v ≤ log₂ V_ρ(T)` in witness form: for every `ε > 0` some `N ≥ 1` and `e, m ≥ 1` with
`unit e ⊗ mm m m m` a degeneration of `tpow N (cycSym T)` satisfy
`3 N (v - ε) ≤ log₂ e + ρ log₂ m`. The witness form says that the supremum over `N` of
`log₂ V_{ρ,N}(T)` is at least `v`. The supremum equals the limit of the definition by
Fekete's lemma, since the pairs `(e, m)` multiply under tensor products of witnesses; that
identification is not formalized, and nothing below depends on it. The positivity of `e` and `m`
is essential: `unit 0 ⊗ mm m m m` lives on empty index types and is a degeneration of everything.

The bound is invariant under cyclic rotation (`Cslib.Tensor.LeLogValue.cycRot`), monotone under
restriction (`Cslib.Tensor.LeLogValue.of_isRestriction`), and a tensor that restricts to
`⟨p, q, r⟩` has value at least `(pqr)^{ρ/3}` (`Cslib.Tensor.leLogValue_of_isRestriction_mm`),
since the cyclic symmetrization of `⟨p, q, r⟩` restricts to `⟨pqr, pqr, pqr⟩`
(`Cslib.Tensor.isRestriction_mm_cycSym_mm`); this is the inequality
`V_ρ(⟨m, n, p⟩) ≥ (mnp)^{ρ/3}` of [Le Gall][LeGall2014], §2.2.

## Main definitions

* `Cslib.Tensor.cycRot`: the cyclic rotation `T^C`.
* `Cslib.Tensor.cycSym`: the cyclic symmetrization `T ⊗ T^C ⊗ T^{C²}`.
* `Cslib.Tensor.LeLogValue`: `v ≤ log₂ V_ρ(T)`, in witness form.

## Main results

* `Cslib.Tensor.cycRot_mm`, `Cslib.Tensor.isRestriction_mm_cycSym_mm`: rotations and the
  cyclic symmetrization of matrix multiplication.
* `Cslib.Tensor.cycRot_levelBlock`: rotating a block is the block of the rotated tensor at the
  rotated level triple.
* `Cslib.Tensor.leLogValue_of_isRestriction_mm`, `Cslib.Tensor.LeLogValue.cycRot`,
  `Cslib.Tensor.LeLogValue.of_isRestriction`, `Cslib.Tensor.LeLogValue.mono`.
* `Cslib.Tensor.IsRestriction.ne_zero`, `Cslib.Tensor.mm_ne_zero`, `Cslib.Tensor.tprod_ne_zero`:
  nonzero tensors.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], §2.2
-/

public section

namespace Cslib.Tensor

open Matrix

variable {R : Type*} {X Y Z X' Y' Z' : Type*}

/-! ### Cyclic rotation and symmetrization -/

/-- The **cyclic rotation** `T^C` of `T ∈ U ⊗ V ⊗ W`: the tensor in `V ⊗ W ⊗ U` with
`T^C y z x = T x y z`. -/
@[expose] def cycRot (T : Tensor R X Y Z) : Tensor R Y Z X := fun y z x => T x y z

/-- The coefficients of the rotation. -/
@[simp] theorem cycRot_apply (T : Tensor R X Y Z) (y : Y) (z : Z) (x : X) :
    cycRot T y z x = T x y z :=
  rfl

/-- The rotation is the composite of two leg exchanges. -/
private theorem cycRot_eq_swap23_swap12 (T : Tensor R X Y Z) : cycRot T = swap23 (swap12 T) :=
  rfl

/-- Rotation commutes with tensor products. -/
@[simp] theorem cycRot_tprod [Mul R] (T : Tensor R X Y Z) (T' : Tensor R X' Y' Z') :
    cycRot (tprod T T') = tprod (cycRot T) (cycRot T') :=
  rfl

/-- Rotation commutes with tensor powers. -/
@[simp] theorem cycRot_tpow [CommMonoid R] (d : ℕ) (T : Tensor R X Y Z) :
    cycRot (tpow d T) = tpow d (cycRot T) :=
  rfl

/-- The unit tensor is invariant under rotation. -/
@[simp] theorem cycRot_unit [Zero R] [One R] (n : ℕ) :
    cycRot (unit n : Tensor R _ _ _) = unit n := by
  funext i j k
  simp only [cycRot_apply, unit_apply]
  exact if_congr (by grind) rfl rfl

/-- The **cyclic symmetrization** `T ⊗ T^C ⊗ T^{C²}` of `T`
([Le Gall][LeGall2014], §§2.1–2.2). -/
@[expose] def cycSym [Mul R] (T : Tensor R X Y Z) :
    Tensor R (X × Y × Z) (Y × Z × X) (Z × X × Y) :=
  tprod T (tprod (cycRot T) (cycRot (cycRot T)))

/-- The cyclic symmetrization of the rotation is the rotation of the cyclic symmetrization:
`T^C ⊗ T^{C²} ⊗ T^{C³}` with `T^{C³} = T`. -/
private theorem cycSym_cycRot [Mul R] (T : Tensor R X Y Z) :
    cycSym (cycRot T) = cycRot (cycSym T) :=
  rfl

/-- Rotating a block at level triple `(i, j, k)`, for level functions `lx`, `ly`, `lz` with values
in types `I`, `J`, `L`, gives the block of the rotated tensor at `(j, k, i)`. -/
theorem cycRot_levelBlock [Zero R] {I J L : Type*} [DecidableEq I] [DecidableEq J]
    [DecidableEq L] (lx : X → I) (ly : Y → J) (lz : Z → L) (i : I) (j : J) (k : L)
    (T : Tensor R X Y Z) :
    cycRot (levelBlock lx ly lz (i, j, k) T) = levelBlock ly lz lx (j, k, i) (cycRot T) := by
  funext y z x
  simp only [cycRot_apply, levelBlock_apply, Prod.mk.injEq]
  exact if_congr (by tauto) rfl rfl

section Semiring

variable [CommSemiring R]

/-- Rotation preserves restrictions. -/
theorem IsRestriction.cycRot [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z}
    {S : Tensor R X' Y' Z'} (h : IsRestriction T S) : IsRestriction (cycRot T) (cycRot S) :=
  h.swap12.swap23

/-- Cyclic symmetrization preserves restrictions. -/
theorem IsRestriction.cycSym [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z}
    {S : Tensor R X' Y' Z'} (h : IsRestriction T S) : IsRestriction (cycSym T) (cycSym S) :=
  h.tprod (h.cycRot.tprod h.cycRot.cycRot)

/-- The rotation of `⟨p, q, r⟩` is `⟨q, r, p⟩`, up to exchanging the factors of the second and
third legs. -/
theorem cycRot_mm (p q r : ℕ) :
    cycRot (mm p q r : Tensor R _ _ _) =
      reindex (Equiv.refl _) (Equiv.prodComm (Fin r) (Fin p)) (Equiv.prodComm (Fin q) (Fin p))
        (mm q r p) := by
  ext ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ ⟨a₁, a₂⟩
  simp only [cycRot_apply, mm_apply, reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Equiv.refl_symm, Equiv.coe_refl, id_eq, Prod.swap_prod_mk]
  grind

/-- The cyclic symmetrization of `⟨p, q, r⟩` restricts to `⟨pqr, pqr, pqr⟩`: it is
`⟨p, q, r⟩ ⊗ ⟨q, r, p⟩ ⊗ ⟨r, p, q⟩` up to reindexing. -/
theorem isRestriction_mm_cycSym_mm (p q r : ℕ) :
    IsRestriction (mm (p * q * r) (p * q * r) (p * q * r) : Tensor R _ _ _)
      (cycSym (mm p q r)) := by
  have h1 : IsRestriction (mm q r p : Tensor R _ _ _) (cycRot (mm p q r)) := by
    rw [cycRot_mm]
    exact isRestriction_of_reindex _ _ _ _
  have h2 : IsRestriction (mm r p q : Tensor R _ _ _) (cycRot (cycRot (mm p q r))) := by
    have := (isRestriction_of_reindex (R := R) (Equiv.refl _) (Equiv.prodComm (Fin p) (Fin q))
      (Equiv.prodComm (Fin r) (Fin q)) (mm r p q)).trans
        (by
          rw [← cycRot_mm]
          exact IsRestriction.refl _)
    exact this.trans h1.cycRot
  have h3 : IsRestriction (mm (q * r) (r * p) (p * q) : Tensor R _ _ _)
      (tprod (mm q r p) (mm r p q)) :=
    (tprod_mm_mm (R := R) q r p r p q).symm ▸ isRestriction_of_reindex _ _ _ _
  have h4 : IsRestriction (mm (p * (q * r)) (q * (r * p)) (r * (p * q)) : Tensor R _ _ _)
      (tprod (mm p q r) (mm (q * r) (r * p) (p * q))) :=
    (tprod_mm_mm (R := R) p q r (q * r) (r * p) (p * q)).symm ▸ isRestriction_of_reindex _ _ _ _
  refine (isRestriction_mm_of_eq (by ring) (by ring) (by ring)).trans
    (h4.trans ((IsRestriction.refl _).tprod (h3.trans (h1.tprod h2))))

/-- `T` is a restriction of `unit 1 ⊗ T`. -/
theorem isRestriction_tprod_unit_one (T : Tensor R X Y Z) [Fintype X] [Fintype Y] [Fintype Z] :
    IsRestriction T (tprod (unit 1) T) := by
  classical
  refine ⟨incl fun x => (0, x), incl fun y => (0, y), (incl fun z => (0, z))ᵀ, ?_⟩
  rw [restrict_incl]
  funext x y z
  simp

/-- `unit 1 ⊗ T` is a restriction of `T`. -/
private theorem isRestriction_unit_one_tprod (T : Tensor R X Y Z) [Fintype X] [Fintype Y]
    [Fintype Z] :
    IsRestriction (tprod (unit 1) T) T := by
  classical
  refine ⟨incl Prod.snd, incl Prod.snd, (incl Prod.snd)ᵀ, ?_⟩
  rw [restrict_incl]
  funext x y z
  simp [Fin.fin_one_eq_zero]

/-- `T` is a restriction of its first tensor power. -/
private theorem isRestriction_tpow_one (T : Tensor R X Y Z) [Fintype X] [Fintype Y]
    [Fintype Z] :
    IsRestriction T (tpow 1 T) := by
  have h : reindex (Equiv.funUnique (Fin 1) X) (Equiv.funUnique (Fin 1) Y)
      (Equiv.funUnique (Fin 1) Z) (tpow 1 T) = T := by
    funext x y z
    simp [tpow_apply]
  have := isRestriction_reindex (Equiv.funUnique (Fin 1) X) (Equiv.funUnique (Fin 1) Y)
    (Equiv.funUnique (Fin 1) Z) (tpow 1 T)
  rwa [h] at this

/-- A tensor that restricts to a nonzero tensor is nonzero. -/
theorem IsRestriction.ne_zero [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z}
    {S : Tensor R X' Y' Z'} (h : IsRestriction T S) (hT : T ≠ 0) : S ≠ 0 := by
  rintro rfl
  obtain ⟨α, β, γ, rfl⟩ := h
  exact hT (funext fun x => funext fun y => funext fun z => by simp [restrict])

/-- Matrix multiplication of positive dimensions is a nonzero tensor. -/
theorem mm_ne_zero [Nontrivial R] {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (mm p q r : Tensor R _ _ _) ≠ 0 := fun h => by
  have := congrFun (congrFun (congrFun h (⟨0, hp⟩, ⟨0, hq⟩)) (⟨0, hq⟩, ⟨0, hr⟩)) (⟨0, hp⟩, ⟨0, hr⟩)
  simp at this

end Semiring

/-- The tensor product of two nonzero tensors over a ring without zero divisors is nonzero. -/
theorem tprod_ne_zero [MulZeroClass R] [NoZeroDivisors R] {T : Tensor R X Y Z}
    {T' : Tensor R X' Y' Z'} (hT : T ≠ 0) (hT' : T' ≠ 0) : tprod T T' ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hx
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hy
  obtain ⟨x', hx'⟩ := Function.ne_iff.mp hT'
  obtain ⟨y', hy'⟩ := Function.ne_iff.mp hx'
  obtain ⟨z', hz'⟩ := Function.ne_iff.mp hy'
  intro h
  have := congrFun (congrFun (congrFun h (x, x')) (y, y')) (z, z')
  simp only [tprod_apply, Pi.zero_apply] at this hz hz'
  exact mul_ne_zero hz hz' this

/-! ### Lower bounds on the value -/

section Value

variable {K : Type*} [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]

/-- **`v ≤ log₂ V_ρ(T)`**, in witness form ([Le Gall][LeGall2014], Definition 2.1, with the
supremum over `N` in place of the limit): for every `ε > 0` there are `N, e, m ≥ 1` such that
`e` disjoint copies of `⟨m, m, m⟩`, the tensor `unit e ⊗ mm m m m`, are a degeneration of
`(T ⊗ T^C ⊗ T^{C²})^{⊗ N}` and `(e m^ρ)^{1/(3N)} ≥ 2^{v - ε}`. -/
@[expose] def LeLogValue (ρ : ℝ) (T : Tensor K X Y Z) (v : ℝ) : Prop :=
  ∀ ε > 0, ∃ N e m h : ℕ, 0 < N ∧ 0 < e ∧ 0 < m ∧
    IsDegen h (tprod (unit e) (mm m m m)) (tpow N (cycSym T)) ∧
    3 * N * (v - ε) ≤ Real.logb 2 e + ρ * Real.logb 2 m

/-- A value bound is monotone in the bound. -/
theorem LeLogValue.mono {ρ v v' : ℝ} {T : Tensor K X Y Z} (h : LeLogValue ρ T v) (hv : v' ≤ v) :
    LeLogValue ρ T v' := by
  intro ε hε
  obtain ⟨N, e, m, k, hN, he, hm, hT, hval⟩ := h ε hε
  refine ⟨N, e, m, k, hN, he, hm, hT, le_trans ?_ hval⟩
  have : (0 : ℝ) ≤ 3 * N := by positivity
  nlinarith

/-- The value is monotone under restriction. -/
theorem LeLogValue.of_isRestriction [Fintype X'] [Fintype Y'] [Fintype Z'] {ρ v : ℝ}
    {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (h : LeLogValue ρ T v) (hTS : IsRestriction T S) :
    LeLogValue ρ S v := by
  intro ε hε
  obtain ⟨N, e, m, k, hN, he, hm, hT, hval⟩ := h ε hε
  exact ⟨N, e, m, k, hN, he, hm, hT.trans_isRestriction (hTS.cycSym.tpow N), hval⟩

/-- The value is invariant under cyclic rotation: a witness for `T`, rotated, is a witness for
`T^C`, since `cycSym (cycRot T) = cycRot (cycSym T)` and `unit e ⊗ ⟨m, m, m⟩` is a
restriction of its own rotation. -/
theorem LeLogValue.cycRot {ρ v : ℝ} {T : Tensor K X Y Z} (h : LeLogValue ρ T v) :
    LeLogValue ρ (cycRot T) v := by
  intro ε hε
  obtain ⟨N, e, m, k, hN, he, hm, hT, hval⟩ := h ε hε
  refine ⟨N, e, m, k, hN, he, hm, ?_, hval⟩
  have hrot : IsDegen k (Tensor.cycRot (tprod (unit e) (mm m m m)))
      (tpow N (cycSym (Tensor.cycRot T))) := by
    rw [cycSym_cycRot, ← cycRot_tpow, cycRot_eq_swap23_swap12, cycRot_eq_swap23_swap12]
    exact hT.swap12.swap23
  have hmm : IsRestriction (tprod (unit e) (mm m m m) : Tensor K _ _ _)
      (Tensor.cycRot (tprod (unit e) (mm m m m))) := by
    rw [cycRot_tprod, cycRot_unit, cycRot_mm]
    exact (IsRestriction.refl _).tprod (isRestriction_of_reindex _ _ _ _)
  exact hmm.trans_isDegen hrot

/-- **A matrix product has value at least `(pqr)^{ρ/3}`** ([Le Gall][LeGall2014], §2.2): if
`⟨p, q, r⟩` with `p, q, r ≥ 1` is a restriction of `T`, then
`ρ / 3 · log₂ (p q r) ≤ log₂ V_ρ(T)`, witnessed at `N = 1` by one copy of `⟨pqr, pqr, pqr⟩`. -/
theorem leLogValue_of_isRestriction_mm {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ρ : ℝ) {T : Tensor K X Y Z} (hT : IsRestriction (mm p q r : Tensor K _ _ _) T) :
    LeLogValue ρ T (ρ / 3 * Real.logb 2 (p * q * r)) := by
  intro ε hε
  refine ⟨1, 1, p * q * r, 0, one_pos, one_pos, by positivity, ?_, ?_⟩
  · exact IsDegen.of_isRestriction <| (isRestriction_unit_one_tprod _).trans <|
      (isRestriction_mm_cycSym_mm p q r).trans (hT.cycSym.trans (isRestriction_tpow_one _))
  · push_cast
    simp only [Real.logb_one, zero_add]
    nlinarith

end Value

end Cslib.Tensor
