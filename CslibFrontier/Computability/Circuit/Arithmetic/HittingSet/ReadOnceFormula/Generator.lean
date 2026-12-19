/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.DerivRank
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Internal
import CslibFrontier.Computability.Circuit.Formula.NodeCount
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialDegree
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Shpilka–Volkovich generator and black-box hitting sets for read-once formulas

Defines the `2k`-variable normalized-Lagrange Shpilka–Volkovich generator `svGenerator` and its
explicit Cartesian product evaluation grid `svGrid`, proves characteristic-free non-vanishing on
read-once arithmetic formulas by Horton–Strahler partial-derivative induction
(`aeval_svGenerator_ne_zero`), and derives explicit bounded-rank and general black-box hitting sets
(`isHittingSet_svGrid_boundedRank`, `isHittingSet_svGrid`) via the Combinatorial Nullstellensatz.

## Main definitions

* `Cslib.Circuits.Arithmetic.svGenerator`: Shpilka–Volkovich `2k`-variable Lagrange generator.
* `Cslib.Circuits.Arithmetic.svGrid`: explicit black-box product evaluation grid.

## Main results

* `Cslib.Circuits.Arithmetic.svGenerator_eq`, `Cslib.Circuits.Arithmetic.eval_aeval_svGenerator`:
  unfolding and evaluation equations for `svGenerator`.
* `Cslib.Circuits.Arithmetic.aeval_svGenerator_ne_zero`: characteristic-free non-vanishing of
  `svGenerator` on shifted read-once formulas ([ShpilkaVolkovich2015]).
* `Cslib.Circuits.Arithmetic.mem_svGrid_iff`, `Cslib.Circuits.Arithmetic.card_svGrid_le`:
  membership and cardinality bound `≤ (#S_y * #S_z) ^ k` for `svGrid`.
* `Cslib.Circuits.Arithmetic.isHittingSet_svGrid_boundedRank`,
  `Cslib.Circuits.Arithmetic.isHittingSet_svGrid`: explicit polynomial-size (for fixed rank) and
  quasipolynomial-size black-box hitting sets ([ShpilkaVolkovich2015]).

## References

* [A. Shpilka, I. Volkovich, *Read-once polynomial identity testing*][ShpilkaVolkovich2015]
-/

open Finset MvPolynomial Cslib.Circuits Cslib.Circuits.ReadOnceFormula.Internal

public section

namespace Cslib.Circuits.Arithmetic

/-! ### Shpilka–Volkovich generator and Horton–Strahler non-vanishing -/

/-- Shpilka–Volkovich `2k`-variable generator constructed from normalized Mathlib
`Lagrange.basis` polynomials over a field `F` at distinct field points `α : Fin n ↪ F`
([ShpilkaVolkovich2015]). Note that `Sum.inl` carries the scalar weights `y_ℓ` and `Sum.inr`
carries the Lagrange evaluation variables `z_ℓ` (swapped relative to the notation
`G_k(y, z)_i = ∑_j L_i(y_j) · z_j`).

Unlike the division-free `SumROABPPit.svGen` in
`CslibFrontier/Computability/Circuit/Arithmetic/SumROABPPit/Generator.lean` (which works over any
`[CommRing E]` using unnormalized products evaluating to `lagrangeScale α i` at `α i`),
normalization here ensures `(Lagrange.basis Finset.univ α i).eval (α j) = if i = j then 1 else 0`,
giving an unscaled additive shift `Polynomial.X` at coordinate `j` in the Horton–Strahler
partial-derivative induction without introducing `FractionRing` dependencies. -/
noncomputable def svGenerator {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (i : Fin n) : MvPolynomial (Fin k ⊕ Fin k) F :=
  ∑ ℓ : Fin k, X (.inl ℓ) * Polynomial.aeval (X (.inr ℓ)) (Lagrange.basis Finset.univ α i)

/-- Unfolding lemma for `svGenerator`. -/
theorem svGenerator_eq {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (i : Fin n) :
    svGenerator α k i =
      ∑ ℓ : Fin k, X (.inl ℓ) * Polynomial.aeval (X (.inr ℓ)) (Lagrange.basis Finset.univ α i) :=
  by rfl

/-- Evaluating a `svGenerator α k`-substituted polynomial at `(y, z) : Fin k ⊕ Fin k → F` equals
evaluating `p` at the Lagrange-interpolated point `i ↦ ∑ ℓ, y ℓ * L_i(z ℓ)`. -/
theorem eval_aeval_svGenerator {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) (p : MvPolynomial (Fin n) F) (y z : Fin k → F) :
    MvPolynomial.eval (Sum.elim y z) (MvPolynomial.aeval (svGenerator α k) p) =
      MvPolynomial.eval
        (fun i => ∑ ℓ : Fin k, y ℓ * (Lagrange.basis Finset.univ α i).eval (z ℓ)) p := by
  change (MvPolynomial.aeval (Sum.elim y z) : MvPolynomial (Fin k ⊕ Fin k) F →ₐ[F] F)
      (MvPolynomial.aeval (svGenerator α k) p) =
    (MvPolynomial.aeval
      (fun i => ∑ ℓ : Fin k, y ℓ * (Lagrange.basis Finset.univ α i).eval (z ℓ)) :
      MvPolynomial (Fin n) F →ₐ[F] F) p
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g => MvPolynomial.aeval g p) (funext fun i => ?_)
  simp only [svGenerator, map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Sum.elim_inr,
    Polynomial.coe_aeval_eq_eval]

private theorem eval_zero_aeval_svGenerator {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) (p : MvPolynomial (Fin n) F) :
    MvPolynomial.eval 0 (MvPolynomial.aeval (svGenerator α k) p) = MvPolynomial.eval 0 p := by
  have h0 : (0 : Fin k ⊕ Fin k → F) = Sum.elim (0 : Fin k → F) (0 : Fin k → F) := by
    ext x
    cases x <;> rfl
  rw [h0, eval_aeval_svGenerator]
  exact congrArg (fun x => MvPolynomial.eval x p) (funext fun _ => by simp)

private theorem aeval_svGenerator_ne_zero_of_eval_zero {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) {p : MvPolynomial (Fin n) F} (hz : p.eval 0 ≠ 0) :
    MvPolynomial.aeval (svGenerator α k) p ≠ 0 := fun hzero => by
  have hev := congrArg (MvPolynomial.eval 0) hzero
  rw [map_zero, eval_zero_aeval_svGenerator] at hev
  exact hz hev

private theorem svGenerator_restrict_succ {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) {p : MvPolynomial (Fin n) F}
    (h : MvPolynomial.aeval (svGenerator α k) p ≠ 0) :
    MvPolynomial.aeval (svGenerator α (k + 1)) p ≠ 0 := by
  let restrictVar : Fin (k + 1) ⊕ Fin (k + 1) → MvPolynomial (Fin k ⊕ Fin k) F
    | .inl ℓ => Fin.lastCases 0 (fun m => X (.inl m)) ℓ
    | .inr ℓ => Fin.lastCases 0 (fun m => X (.inr m)) ℓ
  have hgen (i : Fin n) :
      MvPolynomial.aeval restrictVar (svGenerator α (k + 1) i) = svGenerator α k i := by
    rw [svGenerator, svGenerator, Fin.sum_univ_castSucc, map_add, map_sum, map_mul, aeval_X]
    have hlast : restrictVar (.inl (Fin.last k)) = 0 := by simp [restrictVar]
    rw [hlast, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_mul, aeval_X]
    simp only [restrictVar, Fin.lastCases_castSucc]
    congr 1
    rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval restrictVar), MvPolynomial.aeval_X]
    simp [restrictVar]
  intro hzero
  have hcomp : MvPolynomial.aeval restrictVar (MvPolynomial.aeval (svGenerator α (k + 1)) p) =
      MvPolynomial.aeval (svGenerator α k) p := by
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun g => MvPolynomial.aeval g p) (funext hgen)
  rw [hzero, map_zero] at hcomp
  exact h hcomp.symm

private theorem bind₁_svGenerator_mono {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) {k k' : ℕ} (hk : k ≤ k') {p : MvPolynomial (Fin n) F}
    (h : MvPolynomial.aeval (svGenerator α k) p ≠ 0) :
    MvPolynomial.aeval (svGenerator α k') p ≠ 0 := by
  induction hk with
  | refl => exact h
  | step _ ih => exact svGenerator_restrict_succ α ih

private theorem aeval_C_lagrange_basis {F : Type*} [Field F] {n m : ℕ}
    (α : Fin n ↪ F) (i j : Fin n) :
    Polynomial.aeval
        (Polynomial.C (C (α j)) : Polynomial (MvPolynomial (Fin m ⊕ Fin m) F))
        (Lagrange.basis Finset.univ α i) =
      Polynomial.C (C (if i = j then (1 : F) else 0) : MvPolynomial (Fin m ⊕ Fin m) F) := by
  let R := MvPolynomial (Fin m ⊕ Fin m) F
  change Polynomial.aeval ((Polynomial.CAlgHom (R := F) (A := R)) (C (α j)))
      (Lagrange.basis Finset.univ α i) = _
  rw [Polynomial.aeval_algHom_apply (Polynomial.CAlgHom (R := F) (A := R)),
    Polynomial.CAlgHom_apply]
  congr 1
  change Polynomial.aeval ((Algebra.ofId F R) (α j)) (Lagrange.basis Finset.univ α i) = _
  rw [Polynomial.aeval_algHom_apply (Algebra.ofId F R), Polynomial.coe_aeval_eq_eval]
  change C _ = C _
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Lagrange.eval_basis_self α.injective.injOn (Finset.mem_univ _)]
  · rw [ite_eq_right hij, Lagrange.eval_basis_of_ne hij (Finset.mem_univ _)]

private theorem aeval_C_svGenerator_of_notMem_vars {F : Type*} [Field F] {n m : ℕ}
    (α : Fin n ↪ F) (j : Fin n) {q : MvPolynomial (Fin n) F} (hq : j ∉ q.vars) :
    MvPolynomial.aeval (fun i => Polynomial.C (svGenerator α m i) +
      if i = j then Polynomial.X else 0) q =
      Polynomial.C (MvPolynomial.aeval (svGenerator α m) q) := by
  let R := MvPolynomial (Fin m ⊕ Fin m) F
  have hvar :
      MvPolynomial.aeval (fun i => Polynomial.C (svGenerator α m i) +
        if i = j then Polynomial.X else 0) q =
      MvPolynomial.aeval (fun i => Polynomial.C (svGenerator α m i)) q :=
    MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => by
      simp [show i ≠ j from fun h => hq (h ▸ hi)]) rfl
  rw [hvar]
  have hcomp :
      (Polynomial.CAlgHom (R := F) (A := R)).comp (MvPolynomial.aeval (svGenerator α m)) =
        MvPolynomial.aeval (fun i => Polynomial.C (svGenerator α m i)) :=
    MvPolynomial.algHom_ext fun i => by simp
  exact (AlgHom.congr_fun hcomp q).symm

private noncomputable def evalLast {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F)
    (m : ℕ) (j : Fin n) :
    Fin (m + 1) ⊕ Fin (m + 1) → Polynomial (MvPolynomial (Fin m ⊕ Fin m) F)
  | .inl ℓ => Fin.lastCases Polynomial.X (fun t => Polynomial.C (X (.inl t))) ℓ
  | .inr ℓ => Fin.lastCases (Polynomial.C (C (α j))) (fun t => Polynomial.C (X (.inr t))) ℓ

private theorem aeval_evalLast_svGenerator {F : Type*} [Field F] {n m : ℕ}
    (α : Fin n ↪ F) (j i : Fin n) :
    MvPolynomial.aeval (evalLast α m j) (svGenerator α (m + 1) i) =
      Polynomial.C (svGenerator α m i) + if i = j then Polynomial.X else 0 := by
  let R := MvPolynomial (Fin m ⊕ Fin m) F
  let ψ : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) F →ₐ[F] Polynomial R :=
    MvPolynomial.aeval (evalLast α m j)
  change ψ (svGenerator α (m + 1) i) = _
  nth_rw 1 [svGenerator]
  rw [Fin.sum_univ_castSucc, map_add, map_sum]
  congr 1
  · rw [svGenerator, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_mul, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply ψ, MvPolynomial.aeval_X]
    simp only [evalLast, Fin.lastCases_castSucc]
    change Polynomial.C (X (Sum.inl ℓ)) *
        Polynomial.aeval ((Polynomial.CAlgHom (R := F) (A := R)) (X (R := F) (Sum.inr ℓ)))
          (Lagrange.basis Finset.univ α i) = _
    rw [Polynomial.aeval_algHom_apply (Polynomial.CAlgHom (R := F) (A := R)),
      Polynomial.CAlgHom_apply, Polynomial.C_mul]
  · rw [map_mul, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply ψ, MvPolynomial.aeval_X]
    simp only [evalLast, Fin.lastCases_last]
    rw [aeval_C_lagrange_basis (m := m) α i j]
    split_ifs <;> simp

private theorem bind₁_svGenerator_step_last {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) (hk : 1 ≤ k) (j : Fin n) {p : MvPolynomial (Fin n) F}
    (hdeg : p.degreeOf j ≤ 1) (c : F)
    (hpd : MvPolynomial.aeval (svGenerator α (k - 1)) (pderiv j p) ≠ 0) :
    MvPolynomial.aeval (svGenerator α k) (p + C c) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at hpd ⊢
  rw [Nat.add_sub_cancel] at hpd
  let R := MvPolynomial (Fin m ⊕ Fin m) F
  obtain ⟨hsplit, hj0, hjpd⟩ := eq_aeval_update_zero_add_X_mul_pderiv j hdeg
  set p₀ := MvPolynomial.aeval (Function.update (X (R := F)) j 0) p
  have hcomp :
      MvPolynomial.aeval (evalLast α m j) (MvPolynomial.aeval (svGenerator α (m + 1)) (p + C c)) =
      Polynomial.C (MvPolynomial.aeval (svGenerator α m) (p₀ + C c) +
          svGenerator α m j * MvPolynomial.aeval (svGenerator α m) (pderiv j p)) +
        Polynomial.X * Polynomial.C (MvPolynomial.aeval (svGenerator α m) (pderiv j p)) := by
    rw [MvPolynomial.comp_aeval_apply]
    simp_rw [aeval_evalLast_svGenerator α j]
    have hp_eq : p + C c = (p₀ + C c) + X j * pderiv j p := by
      conv_lhs => rw [hsplit]
      ring
    have hc_val : MvPolynomial.aeval (fun i => Polynomial.C (svGenerator α m i) +
        if i = j then Polynomial.X else 0) (C c) = Polynomial.C (C c) := by
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply F R (Polynomial R) c,
        ← Polynomial.C_eq_algebraMap, MvPolynomial.algebraMap_eq]
    rw [hp_eq, map_add, map_add, map_mul, MvPolynomial.aeval_X, ite_eq_left rfl,
      aeval_C_svGenerator_of_notMem_vars α j hj0, aeval_C_svGenerator_of_notMem_vars α j hjpd,
      hc_val, map_add (MvPolynomial.aeval (svGenerator α m)), MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Polynomial.C_add, Polynomial.C_add, Polynomial.C_mul]
    ring
  intro hzero
  have hcoeff := congrArg (fun q : Polynomial R => q.coeff 1) hcomp
  rw [hzero, map_zero, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C,
    ite_eq_right one_ne_zero, zero_add, mul_comm, Polynomial.coeff_mul_X,
    Polynomial.coeff_C, ite_eq_left rfl] at hcoeff
  exact hpd hcoeff.symm

private theorem svGenerator_nonconst_step {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F)
    {Φ₀ Φ₁ : Formula (arithSignature F) n} (c : F) {k : ℕ}
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO₀ : Φ₀.IsReadOnce)
    (hnc₀ : ∀ a : F, Φ₀.arithPoly ≠ C a) (hrk : Φ₀.svRank + 1 ≤ k)
    (hih : ∀ j : Fin n, (Φ₀.deriv j).arithPoly ≠ 0 →
      MvPolynomial.aeval (svGenerator α (Φ₀.deriv j).svRank) (Φ₀.deriv j).arithPoly ≠ 0)
    {q : MvPolynomial (Fin n) F}
    (hstep : ∀ j : Fin n, j ∉ Φ₁.arithPoly.vars → Φ₁.arithPoly.degreeOf j = 0 →
      MvPolynomial.aeval (svGenerator α (k - 1)) (pderiv j Φ₀.arithPoly) ≠ 0 →
      q.degreeOf j ≤ 1 ∧ MvPolynomial.aeval (svGenerator α (k - 1)) (pderiv j q) ≠ 0) :
    MvPolynomial.aeval (svGenerator α k) (q + C c) ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero_of_not_const
    (degreeOf_arithPoly_le_one hRO₀.isSyntacticallyMultilinear) hnc₀
  have hj0 : j ∈ Φ₀.varSupport := by
    by_contra hnot
    exact hj (pderiv_eq_zero_of_notMem_varSupport hnot)
  have hj1 : j ∉ Φ₁.arithPoly.vars :=
    fun hm => (Finset.disjoint_left.mp hdisj hj0) (arithPoly_vars_subset_varSupport _ hm)
  have hr₀ := one_le_svRank_of_nonempty ⟨j, hj0⟩
  have hle_k : (Φ₀.deriv j).svRank ≤ k - 1 := (Formula.svRank_deriv_le j hRO₀).trans (by omega)
  have hdeg1 : Φ₁.arithPoly.degreeOf j = 0 := by
    by_contra hne0
    exact hj1 (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne0)
  have hpd_nz : MvPolynomial.aeval (svGenerator α (k - 1)) (pderiv j Φ₀.arithPoly) ≠ 0 := by
    rw [← Formula.arithPoly_deriv j hRO₀]
    exact bind₁_svGenerator_mono α hle_k (hih j (by rwa [Formula.arithPoly_deriv j hRO₀]))
  obtain ⟨hdeg, hpd⟩ := hstep j hj1 hdeg1 hpd_nz
  exact bind₁_svGenerator_step_last α (by omega) j hdeg c hpd

private theorem nodeCount_gate₂_mul {F : Type*} {n : ℕ} (Φ₀ Φ₁ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₀ Φ₁).nodeCount =
      Φ₀.nodeCount + Φ₁.nodeCount + 1 := by
  dsimp only [Formula.gate₂]
  rw [Formula.nodeCount_gate, Fin.sum_univ_two]
  rfl

private theorem nodeCount_deriv_le {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    (Φ : Formula (arithSignature F) n) : (Φ.deriv j).nodeCount ≤ Φ.nodeCount := by
  induction Φ with
  | input _ => simp [Formula.deriv_input]
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.deriv_const]
    | add =>
      nth_rw 1 [gate_add_eq_gate₂, Formula.deriv_add]
      rw [Formula.nodeCount_gate, Fin.sum_univ_two]
      have h0 := ih 0
      have h1 := ih 1
      split_ifs <;> omega
    | mul =>
      nth_rw 1 [gate_mul_eq_gate₂, Formula.deriv_mul]
      rw [Formula.nodeCount_gate, Fin.sum_univ_two]
      have h0 := ih 0
      have h1 := ih 1
      split_ifs <;> simp only [nodeCount_gate₂_mul, Formula.nodeCount_gate, Finset.univ_eq_empty,
        Finset.sum_empty, zero_add] <;> omega

private theorem bind₁_svGenerator_deriv_ne_zero {F : Type*} [Field F] {n N : ℕ} (α : Fin n ↪ F)
    {Ψ : Formula (arithSignature F) n}
    (hih : ∀ (Φ : Formula (arithSignature F) n) (d : F),
      Φ.nodeCount ≤ N → Φ.IsReadOnce → Φ.arithPoly + C d ≠ 0 →
      MvPolynomial.aeval (svGenerator α Φ.svRank) (Φ.arithPoly + C d) ≠ 0)
    (hcnt : Ψ.nodeCount ≤ N) (hRO : Ψ.IsReadOnce) (j : Fin n) (hj : (Ψ.deriv j).arithPoly ≠ 0) :
    MvPolynomial.aeval (svGenerator α (Ψ.deriv j).svRank) (Ψ.deriv j).arithPoly ≠ 0 := by
  have hres := hih (Ψ.deriv j) 0 ((nodeCount_deriv_le j Ψ).trans hcnt) (hRO.deriv j)
    (by simpa [map_zero] using hj)
  simpa [map_zero] using hres

private theorem bind₁_svGenerator_add_step {F : Type*} [Field F] {n N : ℕ} (α : Fin n ↪ F)
    {Φ₀ Φ₁ : Formula (arithSignature F) n} (c : F)
    (hcnt0 : Φ₀.nodeCount ≤ N) (hcnt1 : Φ₁.nodeCount ≤ N)
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO0 : Φ₀.IsReadOnce) (hRO1 : Φ₁.IsReadOnce)
    (hne : Φ₀.arithPoly + Φ₁.arithPoly + C c ≠ 0)
    (hih : ∀ (Ψ : Formula (arithSignature F) n) (d : F),
      Ψ.nodeCount ≤ N → Ψ.IsReadOnce → Ψ.arithPoly + C d ≠ 0 →
      MvPolynomial.aeval (svGenerator α Ψ.svRank) (Ψ.arithPoly + C d) ≠ 0) :
    MvPolynomial.aeval (svGenerator α (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₀ Φ₁).svRank)
      (Φ₀.arithPoly + Φ₁.arithPoly + C c) ≠ 0 := by
  have hconst (Ψ₀ Ψ₁ : Formula (arithSignature F) n) (a : F) (k : ℕ)
      (hcnt : Ψ₁.nodeCount ≤ N) (hRO : Ψ₁.IsReadOnce) (ha : Ψ₀.arithPoly = C a)
      (hk : Ψ₁.svRank ≤ k) (hsum : Ψ₀.arithPoly + Ψ₁.arithPoly + C c ≠ 0) :
      MvPolynomial.aeval (svGenerator α k) (Ψ₀.arithPoly + Ψ₁.arithPoly + C c) ≠ 0 := by
    have heq : Ψ₀.arithPoly + Ψ₁.arithPoly + C c = Ψ₁.arithPoly + C (a + c) := by
      rw [ha, map_add]
      ring
    rw [heq] at hsum ⊢
    exact bind₁_svGenerator_mono α hk (hih Ψ₁ (a + c) hcnt hRO hsum)
  have hnonconst (Ψ₀ Ψ₁ : Formula (arithSignature F) n) {k : ℕ}
      (hcnt : Ψ₀.nodeCount ≤ N) (hd : Disjoint Ψ₀.varSupport Ψ₁.varSupport) (hRO : Ψ₀.IsReadOnce)
      (hnc : ∀ a : F, Ψ₀.arithPoly ≠ C a) (hrk : Ψ₀.svRank + 1 ≤ k) :
      MvPolynomial.aeval (svGenerator α k) (Ψ₀.arithPoly + Ψ₁.arithPoly + C c) ≠ 0 :=
    svGenerator_nonconst_step α c hd hRO hnc hrk (bind₁_svGenerator_deriv_ne_zero α hih hcnt hRO)
      fun j hj1 hdeg1 hpd_nz =>
        ⟨(MvPolynomial.degreeOf_add_le j _ _).trans
          (max_le (degreeOf_arithPoly_le_one hRO.isSyntacticallyMultilinear j) (by omega)),
        by rwa [map_add, MvPolynomial.pderiv_eq_zero_of_notMem_vars hj1, add_zero]⟩
  rw [Formula.svRank_add]
  by_cases hc0 : ∃ a : F, Φ₀.arithPoly = C a
  · rcases hc0 with ⟨a, ha⟩
    exact hconst Φ₀ Φ₁ a _ hcnt1 hRO1 ha
      (le_svRankBin_right svRank_eq_zero_of_varSupport_eq_empty
        svRank_eq_zero_of_varSupport_eq_empty) hne
  · by_cases hc1 : ∃ b : F, Φ₁.arithPoly = C b
    · rcases hc1 with ⟨b, hb⟩
      rw [add_comm Φ₀.arithPoly Φ₁.arithPoly]
      exact hconst Φ₁ Φ₀ b _ hcnt0 hRO0 hb
        (le_svRankBin_left svRank_eq_zero_of_varSupport_eq_empty)
        (by rwa [add_comm Φ₀.arithPoly Φ₁.arithPoly] at hne)
    · push Not at hc0 hc1
      rw [ite_eq_right (fun h => hc0 _ (arithPoly_eq_C_of_varSupport_eq_empty h)),
        ite_eq_right (fun h => hc1 _ (arithPoly_eq_C_of_varSupport_eq_empty h))]
      rcases le_total Φ₀.svRank Φ₁.svRank with hcmp | hcmp
      · exact hnonconst Φ₀ Φ₁ hcnt0 hdisj hRO0 hc0 (svRankBin_succ_le_of_le hcmp)
      · rw [add_comm Φ₀.arithPoly Φ₁.arithPoly]
        exact hnonconst Φ₁ Φ₀ hcnt1 hdisj.symm hRO1 hc1 (by split_ifs <;> omega)

private theorem bind₁_svGenerator_mul_const_left {F : Type*} [Field F] {n N : ℕ} (α : Fin n ↪ F)
    {Ψ₀ Ψ₁ : Formula (arithSignature F) n} {c a : F} {k : ℕ}
    (hcnt : Ψ₁.nodeCount ≤ N) (hRO : Ψ₁.IsReadOnce) (ha : Ψ₀.arithPoly = C a)
    (hev : Ψ₀.arithPoly.eval 0 ≠ 0) (hk : Ψ₁.svRank ≤ k)
    (hprod : Ψ₀.arithPoly * Ψ₁.arithPoly + C c ≠ 0)
    (hih : ∀ (Ψ : Formula (arithSignature F) n) (d : F),
      Ψ.nodeCount ≤ N → Ψ.IsReadOnce → Ψ.arithPoly + C d ≠ 0 →
      MvPolynomial.aeval (svGenerator α Ψ.svRank) (Ψ.arithPoly + C d) ≠ 0) :
    MvPolynomial.aeval (svGenerator α k) (Ψ₀.arithPoly * Ψ₁.arithPoly + C c) ≠ 0 := by
  have ha0 : a ≠ 0 := fun h => hev (by simp [ha, h])
  have hfac : Ψ₀.arithPoly * Ψ₁.arithPoly + C c = C a * (Ψ₁.arithPoly + C (c / a)) := by
    rw [ha, mul_add, ← map_mul, mul_div_cancel₀ _ ha0]
  rw [hfac, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  exact mul_ne_zero (by simpa [C_eq_zero] using ha0)
    (bind₁_svGenerator_mono α hk
      (hih Ψ₁ (c / a) hcnt hRO fun h => hprod (by rw [hfac, h, mul_zero])))

private theorem bind₁_svGenerator_mul_step {F : Type*} [Field F] {n N : ℕ} (α : Fin n ↪ F)
    {Φ₀ Φ₁ : Formula (arithSignature F) n} (c : F)
    (hcnt0 : Φ₀.nodeCount ≤ N) (hcnt1 : Φ₁.nodeCount ≤ N)
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO0 : Φ₀.IsReadOnce) (hRO1 : Φ₁.IsReadOnce)
    (hne : Φ₀.arithPoly * Φ₁.arithPoly + C c ≠ 0)
    (hih : ∀ (Ψ : Formula (arithSignature F) n) (d : F),
      Ψ.nodeCount ≤ N → Ψ.IsReadOnce → Ψ.arithPoly + C d ≠ 0 →
      MvPolynomial.aeval (svGenerator α Ψ.svRank) (Ψ.arithPoly + C d) ≠ 0) :
    MvPolynomial.aeval (svGenerator α (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₀ Φ₁).svRank)
      (Φ₀.arithPoly * Φ₁.arithPoly + C c) ≠ 0 := by
  by_cases hc_zero : c = 0
  · subst hc_zero
    rw [map_zero, add_zero] at hne ⊢
    have h0_res := hih Φ₀ 0 hcnt0 hRO0
      (by simpa [map_zero] using fun h => hne (by rw [h, zero_mul]))
    have h1_res := hih Φ₁ 0 hcnt1 hRO1
      (by simpa [map_zero] using fun h => hne (by rw [h, mul_zero]))
    simp only [map_zero, add_zero] at h0_res h1_res
    rw [map_mul]
    exact mul_ne_zero (bind₁_svGenerator_mono α (svRank_le_mul_left Φ₀ Φ₁) h0_res)
      (bind₁_svGenerator_mono α (svRank_le_mul_right Φ₀ Φ₁) h1_res)
  · by_cases hz : (Φ₀.arithPoly * Φ₁.arithPoly + C c).eval 0 ≠ 0
    · exact aeval_svGenerator_ne_zero_of_eval_zero α hz
    push Not at hz
    rw [map_add, map_mul, eval_C] at hz
    have heval0 : Φ₀.arithPoly.eval 0 ≠ 0 := fun h => by
      rw [h, zero_mul, zero_add] at hz
      exact hc_zero hz
    have heval1 : Φ₁.arithPoly.eval 0 ≠ 0 := fun h => by
      rw [h, mul_zero, zero_add] at hz
      exact hc_zero hz
    have hnonconst (Ψ₀ Ψ₁ : Formula (arithSignature F) n) {k : ℕ}
        (hcnt : Ψ₀.nodeCount ≤ N) (hd : Disjoint Ψ₀.varSupport Ψ₁.varSupport) (hRO : Ψ₀.IsReadOnce)
        (hnc : ∀ a : F, Ψ₀.arithPoly ≠ C a) (hev1 : Ψ₁.arithPoly.eval 0 ≠ 0)
        (hrk : Ψ₀.svRank + 1 ≤ k) :
        MvPolynomial.aeval (svGenerator α k) (Ψ₀.arithPoly * Ψ₁.arithPoly + C c) ≠ 0 :=
      svGenerator_nonconst_step α c hd hRO hnc hrk (bind₁_svGenerator_deriv_ne_zero α hih hcnt hRO)
        fun j hj1 hdeg1 hpd_nz =>
          ⟨(MvPolynomial.degreeOf_mul_le j _ _).trans (by
            have hdeg0 := degreeOf_arithPoly_le_one hRO.isSyntacticallyMultilinear j
            omega), by
            rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_eq_zero_of_notMem_vars hj1, mul_zero,
              add_zero, map_mul]
            exact mul_ne_zero hpd_nz (aeval_svGenerator_ne_zero_of_eval_zero α hev1)⟩
    by_cases hc0 : ∃ a : F, Φ₀.arithPoly = C a
    · rcases hc0 with ⟨a, ha⟩
      exact bind₁_svGenerator_mul_const_left α hcnt1 hRO1 ha heval0 (svRank_le_mul_right Φ₀ Φ₁)
        hne hih
    · by_cases hc1 : ∃ b : F, Φ₁.arithPoly = C b
      · rcases hc1 with ⟨b, hb⟩
        rw [mul_comm Φ₀.arithPoly Φ₁.arithPoly]
        exact bind₁_svGenerator_mul_const_left α hcnt0 hRO0 hb heval1 (svRank_le_mul_left Φ₀ Φ₁)
          (by rwa [mul_comm] at hne) hih
      · push Not at hc0 hc1
        rw [Formula.svRank_mul,
          ite_eq_right (fun h => hc0 _ (arithPoly_eq_C_of_varSupport_eq_empty h)),
          ite_eq_right (fun h => hc1 _ (arithPoly_eq_C_of_varSupport_eq_empty h))]
        rcases le_total Φ₀.svRank Φ₁.svRank with hcmp | hcmp
        · exact hnonconst Φ₀ Φ₁ hcnt0 hdisj hRO0 hc0 heval1 (svRankBin_succ_le_of_le hcmp)
        · rw [mul_comm Φ₀.arithPoly Φ₁.arithPoly]
          exact hnonconst Φ₁ Φ₀ hcnt1 hdisj.symm hRO1 hc1 heval0 (by split_ifs <;> omega)

private theorem bind₁_svGenerator_ne_zero_aux {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F) :
    ∀ (N : ℕ) (Φ : Formula (arithSignature F) n) (c : F),
      Φ.nodeCount ≤ N → Φ.IsReadOnce → Φ.arithPoly + C c ≠ 0 →
      MvPolynomial.aeval (svGenerator α Φ.svRank) (Φ.arithPoly + C c) ≠ 0
  | 0, Φ, _, hnc, _, _ => absurd (Φ.nodeCount_pos.trans_le hnc) (Nat.lt_irrefl 0)
  | N + 1, .input i, c, _, _, _ => by
    rw [Formula.arithPoly_input, Formula.svRank_input]
    intro hzero
    have hev := congrArg (MvPolynomial.eval (Sum.elim (fun _ : Fin 1 => (1 : F))
      (fun _ : Fin 1 => α i))) hzero
    have hev0 := congrArg (MvPolynomial.eval (Sum.elim (fun _ : Fin 1 => (0 : F))
      (fun _ : Fin 1 => α i))) hzero
    rw [map_zero, eval_aeval_svGenerator] at hev hev0
    simp only [map_add, eval_X, eval_C, Fin.sum_univ_one, one_mul, zero_mul, zero_add,
      Lagrange.eval_basis_self α.injective.injOn (Finset.mem_univ _)] at hev hev0
    rw [hev0, add_zero] at hev
    exact one_ne_zero hev
  | N + 1, .gate (.const a) args, c, _, _, hne => by
    refine aeval_svGenerator_ne_zero_of_eval_zero α fun hev => hne ?_
    rw [Formula.arithPoly_const, map_add, eval_C, eval_C] at hev
    rw [Formula.arithPoly_const, ← map_add, hev, map_zero]
  | N + 1, .gate .add args, c, hnc, hRO, hne => by
    rw [Formula.nodeCount_gate, Fin.sum_univ_two] at hnc
    rcases isReadOnce_gate_add_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
    rw [gate_add_eq_gate₂, arithPoly_gate₂_add] at hne ⊢
    exact bind₁_svGenerator_add_step α c (by omega) (by omega) hdisj hRO0 hRO1 hne
      (bind₁_svGenerator_ne_zero_aux α N)
  | N + 1, .gate .mul args, c, hnc, hRO, hne => by
    rw [Formula.nodeCount_gate, Fin.sum_univ_two] at hnc
    rcases isReadOnce_gate_mul_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
    rw [gate_mul_eq_gate₂, arithPoly_gate₂_mul] at hne ⊢
    exact bind₁_svGenerator_mul_step α c (by omega) (by omega) hdisj hRO0 hRO1 hne
      (bind₁_svGenerator_ne_zero_aux α N)

/-- **Shpilka–Volkovich non-vanishing theorem**: over any field `F` of arbitrary characteristic
admitting distinct interpolation nodes `α : Fin n ↪ F` (`|F| ≥ n`; so `ZMod 2` only for `n ≤ 2`,
and `GF(2 ^ m)` with `2 ^ m ≥ n` in general), for every `n`-variable read-once arithmetic formula
`Φ` and scalar `c : F` with `Φ.arithPoly + C c ≠ 0`, substituting the `2 * Φ.svRank`-variable
Shpilka–Volkovich generator yields a nonzero polynomial ([ShpilkaVolkovich2015]). -/
theorem aeval_svGenerator_ne_zero {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F)
    (Φ : Formula (arithSignature F) n) (c : F)
    (hRO : Φ.IsReadOnce) (hne : Φ.arithPoly + C c ≠ 0) :
    MvPolynomial.aeval (svGenerator α Φ.svRank) (Φ.arithPoly + C c) ≠ 0 :=
  bind₁_svGenerator_ne_zero_aux α Φ.nodeCount Φ c le_rfl hRO hne

/-! ### Explicit black-box Shpilka–Volkovich hitting sets -/

open scoped Classical in
/-- Explicit Shpilka–Volkovich product evaluation grid obtained by substituting all pairs `(y, z)`
in `S_y ^ k × S_z ^ k` into `svGenerator α k` ([ShpilkaVolkovich2015]). Unlike the total-degree
simplex grid `SumROABPPit.svHittingSet` in
`CslibFrontier/Computability/Circuit/Arithmetic/SumROABPPit/Generator.lean`, this Cartesian product
grid matches the individual-degree Combinatorial Nullstellensatz on multilinear formulas
(`degreeOf (.inl ℓ) ≤ n` and `degreeOf (.inr ℓ) ≤ n * (n - 1)`). -/
noncomputable def svGrid {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (S_y S_z : Finset F) : Finset (Fin n → F) :=
  ((Fintype.piFinset fun _ : Fin k => S_y) ×ˢ (Fintype.piFinset fun _ : Fin k => S_z)).image
    fun p i => ∑ ℓ : Fin k, p.1 ℓ * (Lagrange.basis Finset.univ α i).eval (p.2 ℓ)

/-- Membership characterization for `svGrid`. -/
theorem mem_svGrid_iff {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F) (k : ℕ)
    (S_y S_z : Finset F) (x : Fin n → F) :
    x ∈ svGrid α k S_y S_z ↔
      ∃ (y z : Fin k → F), (∀ ℓ, y ℓ ∈ S_y) ∧ (∀ ℓ, z ℓ ∈ S_z) ∧
        x = fun i => ∑ ℓ : Fin k, y ℓ * (Lagrange.basis Finset.univ α i).eval (z ℓ) := by
  classical
  simp only [svGrid, Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset, Prod.exists]
  exact ⟨fun ⟨y, z, ⟨hy, hz⟩, h⟩ => ⟨y, z, hy, hz, h.symm⟩,
    fun ⟨y, z, hy, hz, h⟩ => ⟨y, z, ⟨hy, hz⟩, h.symm⟩⟩

/-- Cardinality upper bound on `svGrid`: at most `(#S_y * #S_z) ^ k` points. -/
theorem card_svGrid_le {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (S_y S_z : Finset F) :
    (svGrid α k S_y S_z).card ≤ (S_y.card * S_z.card) ^ k := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
    Finset.prod_const, Finset.prod_const, Finset.card_fin, ← mul_pow]

private theorem degreeOf_bind₁_le_of_multilinear {F : Type*} [Field F] {n : ℕ} {τ : Type*}
    {p : MvPolynomial (Fin n) F} (hml : ∀ i, p.degreeOf i ≤ 1)
    (g : Fin n → MvPolynomial τ F) (v : τ) {d : ℕ} (hg : ∀ i, (g i).degreeOf v ≤ d) :
    (MvPolynomial.aeval g p).degreeOf v ≤ n * d := by
  refine MvPolynomial.degreeOf_aeval_le_of_support fun m hm => ?_
  rw [Finsupp.sum]
  calc ∑ i ∈ m.support, m i * (g i).degreeOf v
      ≤ ∑ _i ∈ m.support, d := Finset.sum_le_sum fun i _ => by
        have hmi := (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (hml i)
        exact ((Nat.mul_le_mul_right _ hmi).trans_eq (one_mul _)).trans (hg i)
    _ = m.support.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * d := Nat.mul_le_mul_right d
        (by simpa [Fintype.card_fin] using Finset.card_le_univ m.support)

private theorem degreeOf_svGenerator_le {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (i : Fin n) (v : Fin k ⊕ Fin k) :
    (svGenerator α k i).degreeOf v ≤ Sum.elim (fun _ => 1) (fun _ => n - 1) v := by
  classical
  rw [svGenerator]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  cases v with
  | inl ℓ =>
    have hlag := MvPolynomial.degreeOf_polynomial_aeval_le (Lagrange.basis Finset.univ α i)
      (X (R := F) (.inr m) : MvPolynomial (Fin k ⊕ Fin k) F) (.inl ℓ)
    rw [MvPolynomial.degreeOf_X_of_ne (by rintro ⟨⟩), mul_zero] at hlag
    rw [MvPolynomial.degreeOf_X, Sum.elim_inl]
    split_ifs <;> omega
  | inr ℓ =>
    rw [MvPolynomial.degreeOf_X_of_ne (by rintro ⟨⟩), zero_add, Sum.elim_inr]
    refine (MvPolynomial.degreeOf_polynomial_aeval_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X]
    split_ifs
    · rw [mul_one, Lagrange.natDegree_basis α.injective.injOn (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    · simp

/-- Explicit Shpilka–Volkovich black-box hitting set (polynomial-size for fixed `r`, via
`card_svGrid_le`) for read-once formulas of bounded Horton–Strahler rank `svRank ≤ r`, over any
field `F` with `α : Fin n ↪ F`, `#S_y ≥ n + 1`, and `#S_z ≥ n * (n - 1) + 1`
([ShpilkaVolkovich2015]). -/
theorem isHittingSet_svGrid_boundedRank {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (r : ℕ) {S_y S_z : Finset F}
    (hSy : n + 1 ≤ S_y.card) (hSz : n * (n - 1) + 1 ≤ S_z.card) :
    IsHittingSet (svGrid α r S_y S_z)
      {p | ∃ (Φ : Formula (arithSignature F) n) (c : F),
        Φ.IsReadOnce ∧ Φ.svRank ≤ r ∧ p = Φ.arithPoly + C c} := by
  rintro p ⟨Φ, c, hRO, hrk, rfl⟩ hne
  have hp_bind := bind₁_svGenerator_mono α hrk (aeval_svGenerator_ne_zero α Φ c hRO hne)
  have hml : ∀ i : Fin n, (Φ.arithPoly + C c).degreeOf i ≤ 1 := fun i =>
    (MvPolynomial.degreeOf_add_le i _ _).trans
      (max_le (degreeOf_arithPoly_le_one hRO.isSyntacticallyMultilinear i) (by simp))
  let S : Fin r ⊕ Fin r → Finset F := Sum.elim (fun _ => S_y) (fun _ => S_z)
  have hdeg : ∀ v : Fin r ⊕ Fin r,
      (MvPolynomial.aeval (svGenerator α r) (Φ.arithPoly + C c)).degreeOf v < (S v).card := fun v =>
    (degreeOf_bind₁_le_of_multilinear hml (svGenerator α r) v fun i =>
      degreeOf_svGenerator_le α r i v).trans_lt (by
        cases v <;> simp only [S, Sum.elim_inl, Sum.elim_inr, mul_one] <;> omega)
  have hex : ∃ x : Fin r ⊕ Fin r → F, (∀ v, x v ∈ S v) ∧
      MvPolynomial.eval x (MvPolynomial.aeval (svGenerator α r) (Φ.arithPoly + C c)) ≠ 0 := by
    by_contra! hzero
    exact hp_bind (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ S hdeg hzero)
  rcases hex with ⟨x, hxS, hxne⟩
  have hx_eq : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    ext (ℓ | ℓ) <;> rfl
  rw [hx_eq, eval_aeval_svGenerator] at hxne
  refine ⟨_, (mem_svGrid_iff α r S_y S_z _).mpr
    ⟨x ∘ Sum.inl, x ∘ Sum.inr, fun ℓ => hxS (.inl ℓ), fun ℓ => hxS (.inr ℓ), rfl⟩, hxne⟩

/-- Explicit quasipolynomial black-box hitting set for all `n`-variable read-once arithmetic
formulas over any field `F` with `#S_y ≥ n + 1` and `#S_z ≥ n * (n - 1) + 1`
([ShpilkaVolkovich2015]). -/
theorem isHittingSet_svGrid {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) {S_y S_z : Finset F}
    (hSy : n + 1 ≤ S_y.card) (hSz : n * (n - 1) + 1 ≤ S_z.card) :
    IsHittingSet (svGrid α (Nat.log 2 n + 1) S_y S_z)
      {p | ∃ (Φ : Formula (arithSignature F) n) (c : F),
        Φ.IsReadOnce ∧ p = Φ.arithPoly + C c} := by
  refine (isHittingSet_svGrid_boundedRank α (Nat.log 2 n + 1) hSy hSz).mono
    (Finset.Subset.refl _) ?_
  rintro p ⟨Φ, c, hRO, rfl⟩
  exact ⟨Φ, c, hRO, Φ.svRank_le_log_add_one hRO, rfl⟩

end Cslib.Circuits.Arithmetic
