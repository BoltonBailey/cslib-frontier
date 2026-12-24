/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: the value of a tensor)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Value
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power

/-!
# Supermultiplicativity and symmetry of the value

Properties of the value `V_ρ` of [Le Gall][LeGall2014], §2.2, for the witnessed lower bounds
`Cslib.Tensor.LeLogValue`:

* the value is supermultiplicative, `V_ρ(T ⊗ T') ≥ V_ρ(T) V_ρ(T')`
  (`Cslib.Tensor.LeLogValue.tprod`): witnesses at `N₁` and `N₂` are raised to the common power
  `N₁ N₂` and multiplied;
* the value is invariant under exchanging the first two legs
  (`Cslib.Tensor.LeLogValue.swap12`): `cycSym (swap12 T)` is `swap12 (cycSym T)` with the last
  two factors of every leg exchanged, and `unit e ⊗ ⟨m, m, m⟩` is a restriction of its own
  exchange (`Cslib.Tensor.swap12_unit`, `Cslib.Tensor.swap12_mm`);
* over a ring with one element every bound holds (`Cslib.Tensor.LeLogValue.of_subsingleton`),
  since every degeneration exists there, so statements about values need no `Nontrivial`;
  over a nontrivial ring a tensor with a value bound is nonzero
  (`Cslib.Tensor.LeLogValue.ne_zero`).

With rotations (`Cslib.Tensor.LeLogValue.cycRot`), the value is invariant under all
permutations of the three legs.

## Main results

* `Cslib.Tensor.LeLogValue.tprod`: `v + v' ≤ log₂ V_ρ(T ⊗ T')`.
* `Cslib.Tensor.LeLogValue.swap12`: `log₂ V_ρ(swap12 T) ≥ log₂ V_ρ(T)`.
* `Cslib.Tensor.LeLogValue.of_subsingleton`: every `v ≤ log₂ V_ρ(T)` over a ring with one
  element.
* `Cslib.Tensor.LeLogValue.ne_zero`: over a nontrivial ring, `v ≤ log₂ V_ρ(T)` forces `T ≠ 0`.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], §2.2
-/

public section

namespace Cslib.Tensor

open Matrix

variable {K : Type*} [CommRing K] {X Y Z X' Y' Z' : Type*}

/-- A witness `unit e ⊗ ⟨m, m, m⟩` for `S^{⊗ N}` raised to the power `d` is a witness
`unit (e ^ d) ⊗ ⟨m ^ d, m ^ d, m ^ d⟩` for `S^{⊗ d N}`. -/
private theorem isDegen_pow_witness [Fintype X] [Fintype Y] [Fintype Z] {S : Tensor K X Y Z}
    {N e m k : ℕ} (hT : IsDegen k (tprod (unit e) (mm m m m)) (tpow N S)) (d : ℕ) :
    IsDegen (d * k) (tprod (unit (e ^ d)) (mm (m ^ d) (m ^ d) (m ^ d))) (tpow (d * N) S) := by
  have hd := hT.tpow d
  obtain ⟨e₁, e₂, e₃, he⟩ := exists_reindex_tpow_mul d N S
  rw [he] at hd
  have hsrc : IsRestriction (tprod (unit (e ^ d)) (mm (m ^ d) (m ^ d) (m ^ d)) : Tensor K _ _ _)
      (tpow d (tprod (unit e) (mm m m m))) := by
    rw [tpow_tprod]
    refine IsRestriction.trans ?_ (isRestriction_of_reindex _ _ _ _)
    refine IsRestriction.tprod ?_ (isRestriction_mm_pow_tpow m d)
    rw [unit_pow]
    exact isRestriction_reindex _ _ _ _
  exact hsrc.trans_isDegen (hd.trans_isRestriction (isRestriction_reindex _ _ _ _))

/-- The product of two witnesses `unit a ⊗ ⟨c, c, c⟩` and `unit b ⊗ ⟨d, d, d⟩` restricts to
`unit (a b) ⊗ ⟨c d, c d, c d⟩`. -/
private theorem isRestriction_witness_mul (a b c d : ℕ) :
    IsRestriction (tprod (unit (a * b)) (mm (c * d) (c * d) (c * d)) : Tensor K _ _ _)
      (tprod (tprod (unit a) (mm c c c)) (tprod (unit b) (mm d d d))) := by
  classical
  have h₁ : IsRestriction (tprod (tprod (unit a) (unit b)) (tprod (mm c c c) (mm d d d)) :
      Tensor K _ _ _) (tprod (tprod (unit a) (mm c c c)) (tprod (unit b) (mm d d d))) := by
    refine ⟨incl fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)),
      incl fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)),
      (incl fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))ᵀ, ?_⟩
    rw [restrict_incl]
    funext x y z
    simp only [tprod_apply]
    ring
  refine IsRestriction.trans (IsRestriction.tprod ?_ ?_) h₁
  · rw [tprod_unit_unit]
    exact isRestriction_of_reindex _ _ _ _
  · rw [tprod_mm_mm]
    exact isRestriction_of_reindex _ _ _ _

/-- The cyclic symmetrization of a tensor product restricts to the product of the cyclic
symmetrizations, up to regrouping the factors of each leg. -/
private theorem isRestriction_tprod_cycSym [Fintype X'] [Fintype Y'] [Fintype Z']
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor K X Y Z) (T' : Tensor K X' Y' Z') :
    IsRestriction (tprod (cycSym T) (cycSym T')) (cycSym (tprod T T')) := by
  simp only [cycSym, cycRot_tprod]
  rw [tprod_tprod_tprod_comm]
  exact isRestriction_of_reindex _ _ _ _

/-- **Supermultiplicativity of the value** ([Le Gall][LeGall2014], §2.2): lower bounds `v` on
`log₂ V_ρ(T)` and `v'` on `log₂ V_ρ(T')` give the lower bound `v + v'` on
`log₂ V_ρ(T ⊗ T')`. -/
theorem LeLogValue.tprod [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y']
    [Fintype Z'] {ρ v v' : ℝ} {T : Tensor K X Y Z} {T' : Tensor K X' Y' Z'}
    (h : LeLogValue ρ T v) (h' : LeLogValue ρ T' v') : LeLogValue ρ (tprod T T') (v + v') := by
  intro ε hε
  obtain ⟨N₁, e₁, m₁, k₁, hN₁, he₁, hm₁, hT₁, hv₁⟩ := h (ε / 2) (by positivity)
  obtain ⟨N₂, e₂, m₂, k₂, hN₂, he₂, hm₂, hT₂, hv₂⟩ := h' (ε / 2) (by positivity)
  refine ⟨N₂ * N₁, e₁ ^ N₂ * e₂ ^ N₁, m₁ ^ N₂ * m₂ ^ N₁, N₂ * k₁ + N₁ * k₂, by positivity,
    by positivity, by positivity, ?_, ?_⟩
  · have d₁ := isDegen_pow_witness hT₁ N₂
    have d₂ := isDegen_pow_witness hT₂ N₁
    rw [Nat.mul_comm N₁ N₂] at d₂
    have htgt : IsRestriction (Tensor.tprod (tpow (N₂ * N₁) (cycSym T))
        (tpow (N₂ * N₁) (cycSym T'))) (tpow (N₂ * N₁) (cycSym (Tensor.tprod T T'))) := by
      have := isRestriction_of_reindex
        (Equiv.arrowProdEquivProdArrow (Fin (N₂ * N₁)) (fun _ => X × Y × Z)
          (fun _ => X' × Y' × Z')).symm
        (Equiv.arrowProdEquivProdArrow (Fin (N₂ * N₁)) (fun _ => Y × Z × X)
          (fun _ => Y' × Z' × X')).symm
        (Equiv.arrowProdEquivProdArrow (Fin (N₂ * N₁)) (fun _ => Z × X × Y)
          (fun _ => Z' × X' × Y')).symm
        (Tensor.tprod (tpow (N₂ * N₁) (cycSym T)) (tpow (N₂ * N₁) (cycSym T')))
      rw [← tpow_tprod] at this
      exact this.trans ((isRestriction_tprod_cycSym T T').tpow _)
    exact (isRestriction_witness_mul _ _ _ _).trans_isDegen ((d₁.tprod d₂).trans_isRestriction htgt)
  · have hN₁' : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    have hN₂' : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg _
    have he₁' : (0 : ℝ) < e₁ := by exact_mod_cast he₁
    have he₂' : (0 : ℝ) < e₂ := by exact_mod_cast he₂
    have hm₁' : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
    have hm₂' : (0 : ℝ) < m₂ := by exact_mod_cast hm₂
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
      (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow]
    have a₁ := mul_le_mul_of_nonneg_left hv₁ hN₂'
    have a₂ := mul_le_mul_of_nonneg_left hv₂ hN₁'
    nlinarith

/-- The cyclic symmetrization of `swap12 T` restricts to `swap12 (cycSym T)`. -/
private theorem isRestriction_swap12_cycSym [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor K X Y Z) : IsRestriction (swap12 (cycSym T)) (cycSym (swap12 T)) := by
  classical
  refine ⟨incl fun p => (p.1, p.2.2, p.2.1), incl fun p => (p.1, p.2.2, p.2.1),
    (incl fun p => (p.1, p.2.2, p.2.1))ᵀ, ?_⟩
  rw [restrict_incl]
  funext x y z
  simp only [cycSym, swap12_apply, tprod_apply, cycRot_apply]
  ring

/-- **The value is invariant under exchanging the first two legs**: a lower bound on
`log₂ V_ρ(T)` is a lower bound on `log₂ V_ρ(swap12 T)`. -/
theorem LeLogValue.swap12 [Fintype X] [Fintype Y] [Fintype Z] {ρ v : ℝ} {T : Tensor K X Y Z}
    (h : LeLogValue ρ T v) : LeLogValue ρ (Tensor.swap12 T) v := by
  intro ε hε
  obtain ⟨N, e, m, k, hN, he, hm, hT, hval⟩ := h ε hε
  refine ⟨N, e, m, k, hN, he, hm, IsRestriction.trans_isDegen ?_
    (hT.swap12.trans_isRestriction ((isRestriction_swap12_cycSym T).tpow N)), hval⟩
  -- `unit e ⊗ ⟨m, m, m⟩` is a restriction of its exchange
  rw [swap12_tprod, swap12_mm, swap12_unit]
  exact (IsRestriction.refl _).tprod (isRestriction_of_reindex _ _ _ _)

/-- **Over a ring with one element every value bound holds**: every tensor equation holds there,
so `e = 2^n` copies of `⟨1, 1, 1⟩` are a degeneration of `T ⊗ T^C ⊗ T^{C²}` for every `n`. -/
theorem LeLogValue.of_subsingleton [Subsingleton K] [Fintype X] [Fintype Y] [Fintype Z]
    (ρ : ℝ) (T : Tensor K X Y Z) (v : ℝ) : LeLogValue ρ T v := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * v)
  refine ⟨1, 2 ^ n, 1, 0, one_pos, by positivity, one_pos, ⟨0, 0, 0, 0, Subsingleton.elim _ _⟩,
    ?_⟩
  simp only [Nat.cast_pow, Nat.cast_two, Nat.cast_one, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, Real.logb_one]
  linarith

/-- **A tensor with a value bound is nonzero** over a nontrivial ring: a degeneration of
`(0 ⊗ 0^C ⊗ 0^{C²})^{⊗ N} = 0` with `N ≥ 1` gives only zero tensors, but `unit e ⊗ ⟨m, m, m⟩`
is nonzero for `e, m ≥ 1`. -/
theorem LeLogValue.ne_zero [Nontrivial K] [Fintype X] [Fintype Y] [Fintype Z] {ρ v : ℝ}
    {T : Tensor K X Y Z} (h : LeLogValue ρ T v) : T ≠ 0 := by
  rintro rfl
  obtain ⟨N, e, m, k, hN, he, hm, ⟨α, β, γ, E, hD⟩, -⟩ := h 1 one_pos
  have hc : cycSym (0 : Tensor K X Y Z) = 0 := by
    funext x y z
    simp [cycSym]
  rw [hc, zero_tpow hN.ne'] at hD
  let i : Fin e × Fin m × Fin m := (⟨0, he⟩, ⟨0, hm⟩, ⟨0, hm⟩)
  have h1 := congrArg (fun p : Polynomial K => p.coeff k)
    (congrFun (congrFun (congrFun hD i) i) i)
  simp [Tensor.restrict, Tensor.map_apply, i, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow]
    at h1

end Cslib.Tensor
