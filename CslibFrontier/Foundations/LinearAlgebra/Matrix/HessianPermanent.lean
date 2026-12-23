/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Hessians of the generic permanent)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.HessianDeterminant
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Tactic.SumRing

/-!
# The Mignon–Ressayre Hessian of the permanent

Fix `o : ι` and let `N = card ι`. The *Mignon–Ressayre point* is the all-ones `ι × ι` matrix with
`1 - N` at `(o, o)`. The generic permanent vanishes there, and its Hessian at entries `(r, c)` and
`(r', c')` is
`(N - 2)! · [r ≠ r'][c ≠ c'] - N · (N - 3)! · [r, r', o distinct][c, c', o distinct]`.
This matrix is `p • (J - 1) ⊗ (J - 1) + s • (D (J - 1) D) ⊗ (D (J - 1) D)`, where `J` is the
all-ones matrix and `D` the diagonal projection away from `o`. The algebraic identities
`J J = N J`, `J D J = (N - 1) J` and `D D = D` show that it is invertible when `N - 1`, `p` and
`p + s` are nonzero. Here `p = (N - 2)!` and `p + s = -2 · (N - 3)!` for `N ≥ 3`, and `2` divides
`(N - 1)!`. So the Hessian has full rank `N ^ 2` whenever `(N - 1)! ≠ 0` in the field, that is,
in characteristic `0` or in a characteristic at least `N`
[Mignon and Ressayre][MignonRessayre2004].

Together with the upper bound `Matrix.rank_hessian_det_le`, this gives the Mignon–Ressayre
inequality: if the generic `N × N` permanent is the determinant of a `κ × κ` matrix of affine
polynomials, then `N ^ 2 ≤ 2 · card κ`.

Mignon and Ressayre state the result over fields of characteristic zero. The proof here only
uses `(N - 1)! ≠ 0`, that is, characteristic `0` or a characteristic at least `N`. For every `n`
and every field with `(2 : K) ≠ 0`, a library-original proof of `n² ≤ 2 · dc(perm_n)` is
formalized in `CslibFrontier/Computability/Circuit/Arithmetic/Determinant/CaiChenLi.lean`
(`sq_le_two_mul_determinantalComplexity_permanent_of_two_ne_zero`; see also [CaiChenLi2010] for
prior quadratic permanent-versus-determinant lower bounds in characteristic `≠ 2`).

## Main definitions

* `Matrix.mignonRessayrePoint`: the all-ones matrix with `1 - card ι` at `(o, o)`.

## Main results

* `Cslib.ForMathlib.Matrix.isHomogeneous_permanent_mvPolynomialX`: the generic `ι × ι` permanent
  is homogeneous of degree `card ι`.
* `Matrix.eval_permanent_mignonRessayrePoint`: the generic permanent vanishes at the point.
* `Matrix.hessian_permanent_mignonRessayrePoint`: the entries of the Hessian there.
* `Matrix.rank_hessian_permanent_mignonRessayrePoint`: the Hessian has full rank `N ^ 2`.
* `Matrix.card_mul_card_le_two_mul_card_of_permanent_eq_det`: the Mignon–Ressayre inequality.

## References

* [J.-Y. Cai, X. Chen, D. Li, *Quadratic lower bound for permanent vs. determinant in any
  characteristic*][CaiChenLi2010]
* [T. Mignon, N. Ressayre, *A quadratic bound for the determinant and permanent
  problem*][MignonRessayre2004]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey], chapter "Determinantal Complexity Lower Bounds",
  Lemma `lem:MR-perm-lb` and Theorem `thm:Mignon-Ressayre-mainthm`.
-/

public section

open MvPolynomial Equiv Finset

namespace Cslib.ForMathlib.Matrix

/-- The generic `ι × ι` permanent in `MvPolynomial (ι × ι) R` is homogeneous of degree `|ι|`. -/
theorem isHomogeneous_permanent_mvPolynomialX {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] :
    (_root_.Matrix.mvPolynomialX ι ι R).permanent.IsHomogeneous (Fintype.card ι) := by
  rw [_root_.Matrix.permanent_mvPolynomialX_eq_sum]
  exact IsHomogeneous.sum _ _ _ fun σ _ => by
    simpa only [one_smul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      IsHomogeneous.prod Finset.univ (fun i : ι => (X (σ i, i) : MvPolynomial (ι × ι) R))
        (fun _ => 1) (fun _ _ => isHomogeneous_X R _)

end Cslib.ForMathlib.Matrix

/-- If `J J = N J`, `J D J = (N - 1) J`, `D D = D`, and `N - 1`, `p` and `p + s` are nonzero, then
`X ↦ p • (J - 1) X (J - 1) + s • (D (J - 1) D) X (D (J - 1) D)` is injective. -/
private theorem sandwich_eq_zero {K R : Type*} [Field K] [Ring R] [Algebra K R] {J D X : R}
    {N p s : K} (hJJ : J * J = N • J) (hJDJ : J * D * J = (N - 1) • J) (hDD : D * D = D)
    (hN : N - 1 ≠ 0) (hp : p ≠ 0) (hps : p + s ≠ 0)
    (h : p • ((J - 1) * X * (J - 1)) + s • ((D * (J - 1) * D) * X * (D * (J - 1) * D)) = 0) :
    X = 0 := by
  have hJJ' : ∀ Y, J * (J * Y) = N • (J * Y) := fun Y => by rw [← mul_assoc, hJJ, smul_mul_assoc]
  have hJDJ' : ∀ Y, J * (D * (J * Y)) = (N - 1) • (J * Y) := fun Y => by
    rw [← mul_assoc, ← mul_assoc, hJDJ, smul_mul_assoc]
  have hDD' : ∀ Y, D * (D * Y) = D * Y := fun Y => by rw [← mul_assoc, hDD]
  have cancel {c : K} {Y : R} (hc : c ≠ 0) (hY : c • Y = 0) : Y = 0 :=
    (inv_smul_smul₀ hc Y).symm.trans (by simp [hY])
  set E := (N - 1) • D - D * J * D with hE
  have h1 : (p * (N - 1) ^ 2) • (D * X * D) + s • (E * X * E) = 0 := by
    have key := congrArg (fun Z => D * (J - (N - 1) • 1) * Z * ((J - (N - 1) • 1) * D)) h
    simp only [mul_zero, zero_mul] at key
    rw [← key, hE]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, mul_assoc, smul_add, smul_sub, smul_smul, hJJ', hJDJ', hDD, hDD']
    module
  have h2 : E * X * E = 0 := by
    have key := congrArg (fun Z => E * Z * E) h1
    simp only [mul_zero, zero_mul] at key
    refine cancel (mul_ne_zero hps (pow_ne_zero 2 hN)) (Eq.trans ?_ key)
    rw [hE]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, mul_assoc, smul_add, smul_sub, smul_smul, hJDJ', hDD, hDD']
    module
  have h3 : D * X * D = 0 := by
    rw [h2, smul_zero, add_zero] at h1
    exact cancel (mul_ne_zero hp (pow_ne_zero 2 hN)) h1
  have h4 : (J - 1) * X * (J - 1) = 0 := by
    have h3' := congrArg (fun Z => D * (J - 1) * Z * ((J - 1) * D)) h3
    simp only [mul_assoc, mul_zero, zero_mul] at h3'
    simp only [mul_assoc, h3', smul_zero, add_zero] at h
    simpa only [mul_assoc] using cancel hp h
  have key := congrArg (fun Z => (J - (N - 1) • 1) * Z * (J - (N - 1) • 1)) h4
  simp only [mul_zero, zero_mul] at key
  refine cancel (pow_ne_zero 2 hN) (Eq.trans ?_ key)
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, mul_assoc, smul_sub, smul_smul, hJJ, hJJ']
  module

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

private theorem sum_ite_eq_zero_else_one (o : ι) :
    ∑ k : ι, (if k = o then (0 : K) else 1) = (Fintype.card ι : K) - 1 := by
  have : ∀ k : ι, (if k = o then (0 : K) else 1) = 1 - if k = o then 1 else 0 := fun _ => by
    split_ifs <;> simp
  simp [this]

/-- The structured matrix behind the Mignon–Ressayre Hessian is invertible. -/
private theorem rank_of_ite_sandwich (o : ι) {p s : K} (hN : (Fintype.card ι : K) - 1 ≠ 0)
    (hp : p ≠ 0) (hps : p + s ≠ 0) :
    (Matrix.of fun a b : ι × ι =>
        p * ((if a.1 = b.1 then 0 else 1) * (if b.2 = a.2 then 0 else 1)) +
          s * ((if a.1 = b.1 ∨ a.1 = o ∨ b.1 = o then 0 else 1) *
            (if b.2 = a.2 ∨ b.2 = o ∨ a.2 = o then 0 else 1))).rank =
      Fintype.card ι * Fintype.card ι := by
  set J : Matrix ι ι K := Matrix.of fun _ _ => 1 with hJ
  set D : Matrix ι ι K := Matrix.diagonal fun i => if i = o then 0 else 1 with hD
  have hJJ : J * J = (Fintype.card ι : K) • J :=
    Matrix.ext fun _ _ => by simp [hJ, Matrix.mul_apply]
  have hJDJ : J * D * J = ((Fintype.card ι : K) - 1) • J :=
    Matrix.ext fun _ _ => by
      rw [Matrix.mul_apply]
      simp [hJ, hD, sum_ite_eq_zero_else_one]
  have hDD : D * D = D :=
    Matrix.ext fun i j => by by_cases hij : i = j <;> simp [hD, hij]
  have hA : ∀ i j, (J - 1) i j = if i = j then 0 else 1 := fun i j => by
    by_cases h : i = j <;> simp [hJ, h]
  have hB : ∀ i j, (D * (J - 1) * D) i j = if i = j ∨ i = o ∨ j = o then 0 else 1 :=
    fun i j => by
      rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul, hA]
      by_cases h : i = j <;> by_cases hi : i = o <;> by_cases hj : j = o <;> simp [h, hi, hj]
  set H := Matrix.of fun a b : ι × ι =>
        p * ((if a.1 = b.1 then 0 else 1) * (if b.2 = a.2 then 0 else 1)) +
          s * ((if a.1 = b.1 ∨ a.1 = o ∨ b.1 = o then 0 else 1) *
            (if b.2 = a.2 ∨ b.2 = o ∨ a.2 = o then 0 else 1)) with hH
  have hmul : ∀ u : ι × ι → K, ∀ r c, H.mulVec u (r, c) =
      (p • ((J - 1) * Matrix.of (fun r c => u (r, c)) * (J - 1)) +
        s • ((D * (J - 1) * D) * Matrix.of (fun r c => u (r, c)) * (D * (J - 1) * D))) r c := by
    intro u r c
    sum_ring [hH, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, hA, hB]
  have hinj : Function.Injective H.mulVec := fun u w huw => by
    have hX := sandwich_eq_zero hJJ hJDJ hDD hN hp hps (X := Matrix.of fun r c => (u - w) (r, c))
      (Matrix.ext fun r c => (hmul (u - w) r c).symm.trans (by simp [Matrix.mulVec_sub, huw]))
    exact funext fun ⟨r, c⟩ => sub_eq_zero.1 (congrFun (congrFun hX r) c)
  rw [Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.1 hinj), Fintype.card_prod]

/-- The Mignon–Ressayre point: the all-ones matrix with `1 - card ι` at `(o, o)`. -/
def mignonRessayrePoint (o : ι) : ι × ι → K := fun p =>
  if p = (o, o) then 1 - Fintype.card ι else 1

theorem mignonRessayrePoint_apply (o : ι) (p : ι × ι) :
    mignonRessayrePoint (K := K) o p = if p = (o, o) then 1 - (Fintype.card ι : K) else 1 := by
  rw [mignonRessayrePoint]

private theorem prod_mignonRessayrePoint (o : ι) (σ : Perm ι) (S : Finset ι) :
    ∏ i ∈ S, mignonRessayrePoint (K := K) o (σ i, i) =
      if o ∈ S ∧ σ o = o then 1 - (Fintype.card ι : K) else 1 := by
  simp only [mignonRessayrePoint_apply]
  split_ifs with h
  · rw [Finset.prod_eq_single_of_mem o h.1 fun i _ hi =>
      ite_eq_right fun he => hi (congrArg Prod.snd he), ite_eq_left (by rw [h.2])]
  · refine Finset.prod_eq_one fun i hi => ite_eq_right fun he => ?_
    obtain ⟨h1, rfl⟩ := Prod.mk.inj he
    exact h ⟨hi, h1⟩

/-- The generic permanent vanishes at the Mignon–Ressayre point. -/
theorem eval_permanent_mignonRessayrePoint (o : ι) :
    eval (mignonRessayrePoint (K := K) o) (mvPolynomialX ι ι K).permanent = 0 := by
  rw [Matrix.permanent]
  simp only [mvPolynomialX_apply, map_sum, map_prod, eval_X, prod_mignonRessayrePoint, mem_univ,
    true_and]
  have hterm : ∀ σ : Perm ι, (if σ o = o then 1 - (Fintype.card ι : K) else 1) =
      1 + (-(Fintype.card ι : K)) * (if σ o = o then 1 else 0) := fun σ => by
    split_ifs <;> ring
  have hcard : #{σ : Perm ι | σ o = o} = (Fintype.card ι - 1).factorial :=
    Perm.card_filter_apply_eq o o
  have : Nonempty ι := ⟨o⟩
  have hN : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, hcard, Finset.sum_const, card_univ, Fintype.card_perm,
    ← Nat.mul_factorial_pred hN]
  ring

private theorem card_perm_two (r c r' c' : ι) :
    #{σ : Perm ι | c ≠ c' ∧ σ c = r ∧ σ c' = r'} =
      if r = r' ∨ c' = c then 0 else (Fintype.card ι - 2).factorial := by
  by_cases hcc : c = c'
  · subst hcc; simp
  · have hne : c' ≠ c := Ne.symm hcc
    simpa only [hcc, hne, ne_eq, not_false_eq_true, true_and, or_false] using
      Perm.card_filter_apply_eq_and_apply_eq hcc r r'

private theorem card_perm_three (o r c r' c' : ι) :
    #{σ : Perm ι | (c ≠ c' ∧ σ c = r ∧ σ c' = r') ∧ (o ≠ c ∧ o ≠ c' ∧ σ o = o)} =
      if r = r' ∨ r = o ∨ r' = o ∨ c' = c ∨ c' = o ∨ c = o then 0
      else (Fintype.card ι - 3).factorial := by
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro σ - ⟨⟨hcc, hr, hr'⟩, hoc, hoc', ho⟩
    rcases h with h | h | h | h | h | h
    · exact hcc (σ.injective (hr.trans (h.trans hr'.symm)))
    · exact hoc (σ.injective (ho.trans (h.symm.trans hr.symm)))
    · exact hoc' (σ.injective (ho.trans (h.symm.trans hr'.symm)))
    · exact hcc h.symm
    · exact hoc' h.symm
    · exact hoc h.symm
  · push Not at h
    obtain ⟨hrr, hro, hr'o, hcc, hc'o, hco⟩ := h
    have := Perm.card_filter_forall_eq_of_injOn {c, c', o}
      (fun i => if i = c then r else if i = c' then r' else o) (by
      intro x hx y hy hxy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢ <;>
        simp [hrr, hro, hr'o, hcc, Ne.symm hrr, Ne.symm hro, Ne.symm hr'o, Ne.symm hc'o,
          Ne.symm hco] at hxy ⊢)
    rw [card_insert_of_notMem (by simp [Ne.symm hcc, hco]), card_pair hc'o] at this
    exact (congrArg Finset.card
      (Finset.ext fun _ => by simp [hcc, Ne.symm hcc, Ne.symm hco, Ne.symm hc'o,
        and_assoc])).trans this

/-- **The Hessian of the permanent at the Mignon–Ressayre point**: with `N = card ι`, its entry at
`(r, c)` and `(r', c')` is `(N - 2)! · [r ≠ r'][c ≠ c'] - N · (N - 3)! · [r, r', o distinct]
[c, c', o distinct]`. -/
theorem hessian_permanent_mignonRessayrePoint (o : ι) (a b : ι × ι) :
    hessian (mignonRessayrePoint (K := K) o) (mvPolynomialX ι ι K).permanent a b =
      ((Fintype.card ι - 2).factorial : K) *
          ((if a.1 = b.1 then 0 else 1) * (if b.2 = a.2 then 0 else 1)) +
        (-(Fintype.card ι : K) * ((Fintype.card ι - 3).factorial : K)) *
          ((if a.1 = b.1 ∨ a.1 = o ∨ b.1 = o then 0 else 1) *
            (if b.2 = a.2 ∨ b.2 = o ∨ a.2 = o then 0 else 1)) := by
  obtain ⟨r, c⟩ := a
  obtain ⟨r', c'⟩ := b
  rw [permanent_mvPolynomialX_eq_sum, hessian_sum_smul_prod_X]
  dsimp only
  have hterm : ∀ σ : Perm ι, (if c ≠ c' ∧ σ c = r ∧ σ c' = r' then
      (1 : K) * ∏ i ∈ (univ.erase c').erase c, mignonRessayrePoint o (σ i, i) else 0) =
      (if c ≠ c' ∧ σ c = r ∧ σ c' = r' then 1 else 0) +
        (-(Fintype.card ι : K)) * (if (c ≠ c' ∧ σ c = r ∧ σ c' = r') ∧
          (o ≠ c ∧ o ≠ c' ∧ σ o = o) then 1 else 0) := fun σ => by
    rw [prod_mignonRessayrePoint]
    simp only [mem_erase, mem_univ, and_true]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole, card_perm_two, card_perm_three]
  split_ifs <;> first | (push_cast; ring1) | (exfalso; tauto)

/-- **Mignon–Ressayre lower bound for the permanent**: the Hessian of the generic `N × N`
permanent at the Mignon–Ressayre point has full rank `N ^ 2`, provided `N ≥ 2` and
`(N - 1)! ≠ 0` in `K` (characteristic `0` or at least `N`)
[Mignon and Ressayre][MignonRessayre2004]. -/
theorem rank_hessian_permanent_mignonRessayrePoint (o : ι)
    (hfact : ((Fintype.card ι - 1).factorial : K) ≠ 0) (hN : 2 ≤ Fintype.card ι) :
    (hessian (mignonRessayrePoint (K := K) o) (mvPolynomialX ι ι K).permanent).rank =
      Fintype.card ι * Fintype.card ι := by
  rw [Matrix.ext (hessian_permanent_mignonRessayrePoint (K := K) o)]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 2 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
  have h2 : ∀ j, k = j + 1 → (2 : K) ≠ 0 := fun j hj h2 => hfact (by
    obtain ⟨c, hc⟩ := Nat.dvd_factorial two_pos (show 2 ≤ Fintype.card ι - 1 by omega)
    rw [hc, Nat.cast_mul, Nat.cast_two, h2, zero_mul])
  rw [hk, Nat.add_succ_sub_one, Nat.factorial_succ, Nat.cast_mul] at hfact
  obtain ⟨hk1, hkf⟩ := mul_ne_zero_iff.1 hfact
  refine rank_of_ite_sandwich o ?_ ?_ ?_ <;> rw [hk]
  · convert hk1 using 1
    push_cast
    ring
  · exact hkf
  · rcases k with _ | j
    · norm_num
    · rw [Nat.add_sub_cancel, Nat.add_assoc j 1 2, Nat.add_sub_cancel, Nat.factorial_succ]
      rw [Nat.factorial_succ, Nat.cast_mul] at hkf
      convert mul_ne_zero (neg_ne_zero.2 (h2 j rfl)) (right_ne_zero_of_mul hkf) using 1
      push_cast
      ring

/-- **Mignon–Ressayre inequality**: if the generic `N × N` permanent is the determinant of a
`κ × κ` matrix of affine polynomials, then `N ^ 2 ≤ 2 · card κ`, provided `(N - 1)! ≠ 0` in `K`
(characteristic `0` or at least `N`) [Mignon and Ressayre][MignonRessayre2004]. -/
theorem card_mul_card_le_two_mul_card_of_permanent_eq_det {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hfact : ((Fintype.card ι - 1).factorial : K) ≠ 0)
    (A : Matrix κ κ (MvPolynomial (ι × ι) K)) (hA : ∀ i j, (A i j).totalDegree ≤ 1)
    (hperm : (mvPolynomialX ι ι K).permanent = A.det) :
    Fintype.card ι * Fintype.card ι ≤ 2 * Fintype.card κ := by
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hN | hN
  · obtain h0 | h1 : Fintype.card ι = 0 ∨ Fintype.card ι = 1 := by omega
    · simp [h0]
    rw [h1]
    by_contra hκ
    have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (by omega)
    have h0 := congrArg (eval (0 : ι × ι → K)) hperm
    simp only [Matrix.det_isEmpty, map_one, Matrix.permanent, map_sum, map_prod,
      mvPolynomialX_apply, eval_X, Pi.zero_apply, Finset.prod_const, card_univ, h1, pow_one,
      Finset.sum_const_zero, zero_ne_one] at h0
  · obtain ⟨o⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have := rank_hessian_det_le A hA
      (hperm ▸ eval_permanent_mignonRessayrePoint o : eval _ A.det = 0)
    rwa [← hperm, rank_hessian_permanent_mignonRessayrePoint o hfact hN] at this

end Matrix
