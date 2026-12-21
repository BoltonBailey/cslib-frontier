/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.HurwitzRadon.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Complete Radon–Hurwitz and Hurwitz `1, 2, 4, 8` Composition Theorems

This module proves the necessity direction of the Radon–Hurwitz composition theorem over every field
`K` of characteristic `≠ 2` via a self-contained period-`4` signed-form Bott clock (avoiding
Clifford algebras and covering fields where `-1` is a square), derives the complete Radon–Hurwitz
equivalence and Hurwitz's `1, 2, 4, 8` theorem, and contrasts odd characteristic with universal
composition and the sharp `(3, 2)` detector in characteristic `2`.

## Main results

* `Cslib.Algebra.HurwitzRadonPfister.radon_hurwitz_composition_iff`: complete Radon–Hurwitz
  equivalence `HasSumSqComposition K r n ↔ r ≤ radonHurwitzNum n` over every field `K` with
  `(2 : K) ≠ 0`.
* `Cslib.Algebra.HurwitzRadonPfister.hurwitz_sum_of_squares_iff`: Hurwitz's `1, 2, 4, 8` theorem
  `HasSumSqComposition K n n ↔ n ∈ ({1, 2, 4, 8} : Set ℕ)` over every field `K` with `(2 : K) ≠ 0`.
* `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_charTwo_and_detector`: universal
  characteristic-`2` composition and exact `(3, 2)` characteristic-`2` detector.

## Implementation notes

* The upper bound `2 ^ hurwitzMinExp s ∣ n` is proved uniformly by adjoining a square root of `-1`
  via Mathlib's `QuadraticAlgebra K (-1) 0` when `K` does not already contain one, then iterating
  the Bott descent step `bott_descent` on a `SignedHurwitzSystem K ε δ s n` whose parity flags
  `(ε, δ)` cycle with period `4` (`(true, false) → (false, true) → (false, false) → (true, true) →
  (true, false)`).

## References

* A. Hurwitz, *Über die Komposition der quadratischen Formen von beliebig vielen Variabeln*,
  Nachr. Königl. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1898), 309–316.
* J. Radon, *Lineare Scharen orthogonaler Matrizen*, Abh. Math. Sem. Univ. Hamburg 1 (1922),
  1–14.
* A. Hurwitz, *Über die Komposition der quadratischen Formen*, Math. Ann. 88 (1923), 1–25.
* D. B. Shapiro, *Compositions of Quadratic Forms*, de Gruyter Expositions in Mathematics 33,
  Walter de Gruyter, 2000 (Ch. 1).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.HurwitzRadonPfister

open scoped BigOperators

universe u

/-! ### 1. Period-`4` signed-form Bott clock -/

private def signScalar (K : Type u) [Ring K] (b : Bool) : K :=
  if b then 1 else -1

private theorem signScalar_mul_self (K : Type u) [Ring K] (b : Bool) :
    signScalar K b * signScalar K b = 1 := by
  cases b <;> simp [signScalar]

private theorem signScalar_beq (K : Type u) [Ring K] (b c : Bool) :
    signScalar K (b == c) = signScalar K b * signScalar K c := by
  cases b <;> cases c <;> simp [signScalar]

private theorem signScalar_not (K : Type u) [Ring K] (b : Bool) :
    signScalar K (!b) = -signScalar K b := by
  cases b <;> simp [signScalar]

section BottClock

variable {K : Type u} [Field K]

/-- A nondegenerate bilinear form `M` of symmetry sign `ε` together with `s` pairwise anticommuting
operators `X_i` satisfying `X_i² = -1` and `X_iᵀ M = δ M X_i`. -/
private structure SignedHurwitzSystem (K : Type u) [Field K] (ε δ : Bool) (s n : ℕ) where
  M : Matrix (Fin n) (Fin n) K
  X : Fin s → Matrix (Fin n) (Fin n) K
  det_unit : IsUnit M.det
  transpose_eq : M.transpose = signScalar K ε • M
  mul_self : ∀ i : Fin s, X i * X i = -1
  adjoint : ∀ i : Fin s, (X i).transpose * M = signScalar K δ • (M * X i)
  anticomm : ∀ i j : Fin s, i ≠ j → X i * X j = -(X j * X i)

private def signedHurwitzSystem_of_isHurwitzSystem {s n : ℕ}
    {A : Fin s → Matrix (Fin n) (Fin n) K} (hA : IsHurwitzSystem A) :
    SignedHurwitzSystem K true false s n where
  M := 1
  X := A
  det_unit := by
    rw [Matrix.det_one]
    exact isUnit_one
  transpose_eq := by simp [signScalar]
  mul_self := hA.mul_self
  adjoint i := by simp [hA.transpose_eq_neg i, signScalar]
  anticomm := hA.anticomm

private theorem even_of_skew_det_unit (h2 : (2 : K) ≠ 0) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hdet : IsUnit M.det) (hskew : M.transpose = -M) : 2 ∣ n := by
  by_contra hndvd
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have h1 : M.det = -M.det := by
    conv_lhs =>
      rw [← Matrix.det_transpose, hskew, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow,
        neg_one_mul]
  exact hdet.ne_zero
    ((mul_eq_zero.mp (two_mul M.det ▸ eq_neg_iff_add_eq_zero.mp h1)).resolve_left h2)

private theorem two_dvd_of_signedHurwitz_false (h2 : (2 : K) ≠ 0) {δ : Bool} {s n : ℕ}
    (S : SignedHurwitzSystem K false δ s n) : 2 ∣ n :=
  even_of_skew_det_unit h2 S.det_unit (by simpa [signScalar] using S.transpose_eq)

private theorem two_dvd_of_signedHurwitz_true_false_succ (h2 : (2 : K) ≠ 0) {s n : ℕ}
    (S : SignedHurwitzSystem K true false (s + 1) n) : 2 ∣ n := by
  have hMt : S.M.transpose = S.M := by simpa [signScalar] using S.transpose_eq
  have hX0M : (S.X 0).transpose * S.M = -(S.M * S.X 0) := by
    simpa [signScalar] using S.adjoint 0
  have hX0det : IsUnit (S.X 0).det := by
    have hsq : (S.X 0).det * (S.X 0).det = (-1 : K) ^ n := by
      rw [← Matrix.det_mul, S.mul_self 0, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one]
    exact isUnit_of_mul_isUnit_left (hsq.symm ▸ isUnit_one.neg.pow n)
  exact even_of_skew_det_unit h2 (Matrix.det_mul S.M (S.X 0) ▸ S.det_unit.mul hX0det)
    (by rw [Matrix.transpose_mul, hMt, hX0M])

private theorem bott_descent (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι ^ 2 = -1) {ε δ : Bool} {t n : ℕ}
    (S : SignedHurwitzSystem K ε δ (t + 2) n) :
    ∃ m : ℕ, n = 2 * m ∧ Nonempty (SignedHurwitzSystem K (ε == δ) (!δ) t m) := by
  set M := S.M
  set X := S.X
  set X0 := X 0
  set X1 := X 1
  have h01 : (0 : Fin (t + 2)) ≠ 1 := fun h => zero_ne_one (congrArg Fin.val h)
  have hX10 : X1 * X0 = -(X0 * X1) := by rw [S.anticomm 0 1 h01, neg_neg]
  -- Phase 1: Build the involution `E = ι • (X0 * X1)` and its commutation relations
  set E : Matrix (Fin n) (Fin n) K := ι • (X0 * X1)
  have hE2 : E * E = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hι, Matrix.mul_assoc,
      ← Matrix.mul_assoc X1, hX10, neg_mul, mul_neg, Matrix.mul_assoc X0, ← Matrix.mul_assoc X0,
      S.mul_self 0, S.mul_self 1]
    simp
  have hEM : E.transpose * M = -(M * E) := by
    simp only [E, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [S.adjoint 0, Matrix.mul_smul, ← Matrix.mul_assoc, S.adjoint 1, Matrix.smul_mul,
      Matrix.mul_assoc, smul_smul, smul_smul, mul_assoc, signScalar_mul_self, mul_one,
      hX10, mul_neg, smul_neg, Matrix.mul_smul]
  have hEX0 : E * X0 = -(X0 * E) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, hX10, mul_neg, smul_neg, Matrix.mul_smul]
  have hEXk : ∀ k : Fin t, E * X k.succ.succ = X k.succ.succ * E := fun k => by
    have hk0 : (0 : Fin (t + 2)) ≠ k.succ.succ := (Fin.succ_ne_zero _).symm
    have hk1 : (1 : Fin (t + 2)) ≠ k.succ.succ := fun h => by
      have hv := congrArg Fin.val h
      simp only [Fin.val_one, Fin.val_succ] at hv
      omega
    rw [Matrix.smul_mul, Matrix.mul_assoc, S.anticomm 1 _ hk1, mul_neg, ← Matrix.mul_assoc,
      S.anticomm 0 _ hk0, neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_smul]
  -- Phase 2: Split `Kⁿ = Vpos ⊕ Vneg` via `E` and show `X0 : Vpos ≃ₗ Vneg`, so `n = 2 m`
  let Vpos : Submodule K (Fin n → K) := LinearMap.ker (E - 1).mulVecLin
  let Vneg : Submodule K (Fin n → K) := LinearMap.ker (E + 1).mulVecLin
  have hmem_pos : ∀ v : Fin n → K, v ∈ Vpos ↔ E.mulVec v = v := fun v => by
    simp only [Vpos, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
  have hmem_neg : ∀ v : Fin n → K, v ∈ Vneg ↔ E.mulVec v = -v := fun v => by
    simp only [Vneg, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec,
      Matrix.one_mulVec, add_eq_zero_iff_eq_neg]
  have hdisj : Vpos ⊓ Vneg = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv_eq : v = -v := ((hmem_pos v).mp hv.left).symm.trans ((hmem_neg v).mp hv.right)
    exact (smul_eq_zero.mp (two_smul K v ▸ eq_neg_iff_add_eq_zero.mp hv_eq)).resolve_left h2
  have hsup : Vpos ⊔ Vneg = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    let vp : Fin n → K := (2 : K)⁻¹ • (v + E.mulVec v)
    let vn : Fin n → K := (2 : K)⁻¹ • (v - E.mulVec v)
    have hvp : vp ∈ Vpos := by
      simp only [hmem_pos, vp, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hE2,
        Matrix.one_mulVec, add_comm]
    have hvn : vn ∈ Vneg := by
      rw [hmem_neg]
      simp only [vn, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE2,
        Matrix.one_mulVec, ← smul_neg, neg_sub]
    have hsum : vp + vn = v := by
      simp [vp, vn, ← smul_add, ← two_smul K v, smul_smul, inv_mul_cancel₀ h2]
    exact hsum ▸ Submodule.add_mem_sup hvp hvn
  have hX0_pos_to_neg : ∀ v : Fin n → K, v ∈ Vpos → X0.mulVec v ∈ Vneg := fun v hv => by
    rw [hmem_neg, Matrix.mulVec_mulVec, hEX0, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      (hmem_pos v).mp hv]
  have hX0_neg_to_pos : ∀ v : Fin n → K, v ∈ Vneg → X0.mulVec v ∈ Vpos := fun v hv => by
    rw [hmem_pos, Matrix.mulVec_mulVec, hEX0, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      (hmem_neg v).mp hv, Matrix.mulVec_neg, neg_neg]
  let eX0 : Vpos ≃ₗ[K] Vneg :=
    { toFun := fun v => ⟨X0.mulVec v.val, hX0_pos_to_neg v.val v.property⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add X0 u.val v.val)
      map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul X0 c v.val)
      invFun := fun v =>
        ⟨-(X0.mulVec v.val), Submodule.neg_mem Vpos (hX0_neg_to_pos v.val v.property)⟩
      left_inv := fun v => Subtype.ext <| by
        dsimp only
        rw [Matrix.mulVec_mulVec, S.mul_self 0, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
      right_inv := fun v => Subtype.ext <| by
        dsimp only
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, S.mul_self 0, Matrix.neg_mulVec,
          Matrix.one_mulVec, neg_neg] }
  set m := Module.finrank K Vpos
  have hn_eq : n = 2 * m := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Vpos Vneg
    rw [hsup, hdisj, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun,
      eX0.finrank_eq.symm] at hsum
    omega
  refine ⟨m, hn_eq, ?_⟩
  -- Phase 3: Induce the nondegenerate `(ε == δ)`-symmetric form `Z0` on a basis of `Vpos`
  let bPos : Module.Basis (Fin m) K Vpos := Module.finBasisOfFinrankEq K Vpos rfl
  let vPos : Fin m → (Fin n → K) := fun p => (bPos p).val
  let Z0 : Matrix (Fin m) (Fin m) K := Matrix.of fun p q =>
    dotProduct (vPos p) ((M * X0).mulVec (vPos q))
  have hVneg_iso : ∀ y u : Fin n → K, y ∈ Vneg → u ∈ Vneg → dotProduct y (M.mulVec u) = 0 := by
    intro y u hy hu
    have hstep : dotProduct y (M.mulVec u) = -dotProduct y (M.mulVec u) := by
      calc dotProduct y (M.mulVec u)
          = dotProduct (-(E.mulVec y)) (M.mulVec u) := by rw [(hmem_neg y).mp hy, neg_neg]
        _ = -dotProduct y ((E.transpose * M).mulVec u) := by
            rw [neg_dotProduct, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
              Matrix.mulVec_mulVec]
        _ = -dotProduct y (M.mulVec u) := by
            rw [hEM, Matrix.neg_mulVec, dotProduct_neg, neg_neg, ← Matrix.mulVec_mulVec,
              (hmem_neg u).mp hu, Matrix.mulVec_neg, dotProduct_neg]
    exact (mul_eq_zero.mp
      (two_mul (dotProduct y (M.mulVec u)) ▸ eq_neg_iff_add_eq_zero.mp hstep)).resolve_left h2
  have hZ0_det : IsUnit Z0.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    apply sub_eq_zero.mp
    set c : Fin m → K := u - v
    have hc : Z0.mulVec c = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let wSub : Vpos := ∑ q : Fin m, c q • bPos q
    let w : Fin n → K := wSub.val
    let x : Fin n → K := X0.mulVec w
    have hw_eq : w = ∑ q : Fin m, c q • vPos q := by
      simp only [w, wSub, Submodule.coe_sum, Submodule.coe_smul_of_tower, vPos]
    have hx_neg : x ∈ Vneg := hX0_pos_to_neg w wSub.property
    have horth_pos : ∀ y : Fin n → K, y ∈ Vpos → dotProduct y (M.mulVec x) = 0 := by
      intro y hy
      have hy_exp : y = ∑ p : Fin m, bPos.repr ⟨y, hy⟩ p • vPos p := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, vPos] using
          (congrArg Subtype.val (bPos.sum_repr ⟨y, hy⟩)).symm
      rw [hy_exp, sum_dotProduct]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [smul_dotProduct]
      have hcp : ∑ q : Fin m, dotProduct (vPos p) ((M * X0).mulVec (vPos q)) * c q = 0 := by
        simpa only [Matrix.mulVec, dotProduct, Z0, Matrix.of_apply, Pi.zero_apply] using
          congrFun hc p
      have hp0 : dotProduct (vPos p) (M.mulVec x) = 0 := by
        rw [← hcp]
        dsimp only [x]
        rw [hw_eq, Matrix.mulVec_mulVec, Matrix.mulVec_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
      rw [hp0, smul_zero]
    have horth_all : ∀ y : Fin n → K, dotProduct y (M.mulVec x) = 0 := fun y => by
      rcases Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top (x := y)) with
        ⟨yp, hyp, yn, hyn, rfl⟩
      rw [add_dotProduct, horth_pos yp hyp, hVneg_iso yn x hyn hx_neg, add_zero]
    have hMx : M.mulVec x = 0 := by
      ext i
      simpa [dotProduct, Pi.single_apply] using horth_all (Pi.single i 1)
    have hx0 : x = 0 := by
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M S.det_unit] using
        congrArg (M⁻¹.mulVec) hMx
    have hw0 : w = 0 := by
      have hX0sq : X0 * X0 = -1 := S.mul_self 0
      simpa only [x, Matrix.mulVec_mulVec, hX0sq, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero, neg_eq_zero] using congrArg X0.mulVec hx0
    ext q
    exact Fintype.linearIndependent_iff.mp bPos.linearIndependent c (Subtype.ext hw0) q
  have hMX0t : (M * X0).transpose = signScalar K (ε == δ) • (M * X0) := by
    rw [Matrix.transpose_mul, S.transpose_eq, Matrix.mul_smul, S.adjoint 0, smul_smul,
      signScalar_beq]
  have hZ0t : Z0.transpose = signScalar K (ε == δ) • Z0 := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Z0, Matrix.of_apply]
    rw [← Matrix.dotProduct_transpose_mulVec, hMX0t, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  -- Phase 4: Restrict the remaining `t` operators `X_{k+2}` to `Vpos`
  let f : Fin t → (Vpos →ₗ[K] Vpos) := fun k =>
    { toFun := fun v => ⟨(X k.succ.succ).mulVec v.val, by
        rw [hmem_pos, Matrix.mulVec_mulVec, hEXk k, ← Matrix.mulVec_mulVec,
          (hmem_pos v.val).mp v.property]⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ u.val v.val)
      map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul _ c v.val) }
  let U : Fin t → Matrix (Fin m) (Fin m) K := fun k => LinearMap.toMatrix bPos bPos (f k)
  have hU_apply : ∀ (k : Fin t) (p : Fin m),
      (∑ r : Fin m, U k r p • vPos r) = (X k.succ.succ).mulVec (vPos p) := fun k p => by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, vPos, U, LinearMap.toMatrix_apply,
      f, LinearMap.coe_mk, AddHom.coe_mk] using congrArg Subtype.val (bPos.sum_repr (f k (bPos p)))
  refine ⟨⟨Z0, U, hZ0_det, hZ0t, fun k => ?_, fun k => ?_, fun k l hkl => ?_⟩⟩
  · have hcomp : (f k).comp (f k) = -LinearMap.id := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
        Submodule.coe_neg, f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.mulVec_mulVec, S.mul_self k.succ.succ, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [← LinearMap.toMatrix_comp bPos bPos bPos, hcomp, map_neg (LinearMap.toMatrix bPos bPos),
      LinearMap.toMatrix_id]
  · ext p q
    have hXkM0 : (X k.succ.succ).transpose * (M * X0) =
        signScalar K (!δ) • ((M * X0) * X k.succ.succ) := by
      rw [← Matrix.mul_assoc, S.adjoint k.succ.succ, Matrix.smul_mul, Matrix.mul_assoc,
        S.anticomm _ 0 (Fin.succ_ne_zero _), mul_neg, smul_neg, ← neg_smul, ← signScalar_not,
        Matrix.mul_assoc]
    have hLHS : ((U k).transpose * Z0) p q =
        dotProduct (vPos p) (((X k.succ.succ).transpose * (M * X0)).mulVec (vPos q)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Z0, Matrix.of_apply]
      have hsum : ∑ r : Fin m, U k r p * dotProduct (vPos r) ((M * X0).mulVec (vPos q)) =
          dotProduct (∑ r : Fin m, U k r p • vPos r) ((M * X0).mulVec (vPos q)) := by
        rw [sum_dotProduct]
        exact Finset.sum_congr rfl fun r _ => by rw [smul_dotProduct, smul_eq_mul]
      rw [hsum, hU_apply k p, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
        Matrix.mulVec_mulVec]
    have hRHS : (Z0 * U k) p q =
        dotProduct (vPos p) (((M * X0) * X k.succ.succ).mulVec (vPos q)) := by
      simp only [Matrix.mul_apply, Z0, Matrix.of_apply]
      rw [← Matrix.mulVec_mulVec, ← hU_apply k q, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun r _ => by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hLHS, hRHS, hXkM0, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  · have hkl' : k.succ.succ ≠ l.succ.succ :=
      fun h => hkl (Fin.succ_injective _ (Fin.succ_injective _ h))
    have hcomp : (f k).comp (f l) = -((f l).comp (f k)) := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, Submodule.coe_neg,
        f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, S.anticomm _ _ hkl', Matrix.neg_mulVec]
    rw [← LinearMap.toMatrix_comp bPos bPos bPos, hcomp, map_neg (LinearMap.toMatrix bPos bPos),
      LinearMap.toMatrix_comp bPos bPos bPos]

private theorem two_pow_hurwitzMinExp_dvd_of_signed_with_i (h2 : (2 : K) ≠ 0) {ι : K}
    (hι : ι ^ 2 = -1) :
    ∀ s : ℕ, ∀ {n : ℕ}, 1 ≤ n → SignedHurwitzSystem K true false s n →
      2 ^ hurwitzMinExp s ∣ n := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro n hn S
    match s with
    | 0 =>
      rw [show hurwitzMinExp 0 = 0 by decide, pow_zero]
      exact one_dvd n
    | 1 =>
      rw [show hurwitzMinExp 1 = 1 by decide, pow_one]
      exact two_dvd_of_signedHurwitz_true_false_succ h2 S
    | 2 | 3 =>
      obtain ⟨m1, hm1, ⟨S1⟩⟩ := bott_descent h2 hι S
      obtain ⟨k, hk⟩ := two_dvd_of_signedHurwitz_false h2 S1
      rw [show hurwitzMinExp _ = 2 by decide]
      exact ⟨k, by omega⟩
    | 4 | 5 | 6 | 7 =>
      obtain ⟨m1, hm1, ⟨S1⟩⟩ := bott_descent h2 hι S
      obtain ⟨m2, hm2, ⟨S2⟩⟩ := bott_descent h2 hι S1
      obtain ⟨k, hk⟩ := two_dvd_of_signedHurwitz_false h2 S2
      rw [show hurwitzMinExp _ = 3 by decide]
      exact ⟨k, by omega⟩
    | t + 8 =>
      obtain ⟨m1, hm1, ⟨S1⟩⟩ := bott_descent h2 hι S
      obtain ⟨m2, hm2, ⟨S2⟩⟩ := bott_descent h2 hι S1
      obtain ⟨m3, hm3, ⟨S3⟩⟩ := bott_descent h2 hι S2
      obtain ⟨m4, hm4, ⟨S4⟩⟩ := bott_descent h2 hι S3
      obtain ⟨q, hq⟩ := ih t (by omega) (by omega) S4
      have hexp : hurwitzMinExp (t + 8) = hurwitzMinExp t + 4 := by
        unfold hurwitzMinExp
        rw [show (t + 8) / 8 = t / 8 + 1 by omega, show (t + 8) % 8 = t % 8 by omega]
        ring
      rw [hexp, pow_add]
      refine ⟨q, ?_⟩
      rw [show n = 16 * m4 by omega, hq]
      ring

private theorem two_pow_hurwitzMinExp_dvd_of_isHurwitzSystem (h2 : (2 : K) ≠ 0) {s n : ℕ}
    (hn : 1 ≤ n) {A : Fin s → Matrix (Fin n) (Fin n) K} (hA : IsHurwitzSystem A) :
    2 ^ hurwitzMinExp s ∣ n := by
  by_cases hi : ∃ ι : K, ι ^ 2 = -1
  · obtain ⟨ι, hι⟩ := hi
    exact two_pow_hurwitzMinExp_dvd_of_signed_with_i h2 hι s hn
      (signedHurwitzSystem_of_isHurwitzSystem hA)
  · have : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) :=
      ⟨fun r hr => hi ⟨r, by simpa only [zero_mul, add_zero] using hr⟩⟩
    let Q := QuadraticAlgebra K (-1) 0
    let f : K →+* Q := algebraMap K Q
    have h2Q : (2 : Q) ≠ 0 := fun h0 =>
      h2 (f.injective (by simpa only [map_ofNat, map_zero] using h0))
    have hι : (QuadraticAlgebra.omega : Q) ^ 2 = -1 := by
      simp [QuadraticAlgebra.omega_pow_two_eq_add]
    exact two_pow_hurwitzMinExp_dvd_of_signed_with_i h2Q hι s hn
      (signedHurwitzSystem_of_isHurwitzSystem (hA.map f))

/-! ### 2. Complete Radon–Hurwitz and Hurwitz `1, 2, 4, 8` equivalences -/

/-- Complete Hurwitz–Radon composition theorem (after Radon 1922 over ℝ and Hurwitz 1923 over ℂ;
Shapiro 2000, Ch. 1) over every field `K` of characteristic `≠ 2` (including fields where `-1` is
a square, such as `ZMod 5`). -/
theorem radon_hurwitz_composition_iff (h2 : (2 : K) ≠ 0) {r n : ℕ} (hn : 1 ≤ n) :
    HasSumSqComposition K r n ↔ r ≤ radonHurwitzNum n := by
  constructor
  · intro hcomp
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Nat.zero_le _
    · obtain ⟨A, hA⟩ := (hasSumSqComposition_iff_isHurwitzSystem h2 hr).mp hcomp
      have hdvd := two_pow_hurwitzMinExp_dvd_of_isHurwitzSystem h2 hn hA
      obtain ⟨_, _, _, _, hspec_rest⟩ := radonHurwitzNum_spec
      obtain ⟨_, hgalois, _⟩ := hspec_rest
      have hspec := (hgalois hn (s := r - 1)).mpr hdvd
      omega
  · exact hasSumSqComposition_of_le_radonHurwitzNum K hn

/-- Hurwitz's `1, 2, 4, 8` sum-of-squares theorem (`iff`; after Hurwitz 1898 over ℂ, generalized
to every field `K` with `(2 : K) ≠ 0`; Shapiro 2000, Ch. 1). -/
theorem hurwitz_sum_of_squares_iff (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    HasSumSqComposition K n n ↔ n ∈ ({1, 2, 4, 8} : Set ℕ) := by
  obtain ⟨_, _, _, _, hspec_rest⟩ := radonHurwitzNum_spec
  obtain ⟨_, _, hfixed⟩ := hspec_rest
  exact (radon_hurwitz_composition_iff h2 hn).trans (hfixed hn)

end BottClock

/-! ### 3. Characteristic-`2` contrast and `(3, 2)` detector -/

private theorem sum_sq_eq_sq_sum_of_two_eq_zero {R : Type*} [CommSemiring R] (h2 : (2 : R) = 0)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  let := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : (f a + ∑ i ∈ s, f i) ^ 2 =
        f a ^ 2 + (2 : R) * (f a * ∑ i ∈ s, f i) + (∑ i ∈ s, f i) ^ 2 := by ring
    rw [hadd, h2, zero_mul, add_zero, ih]

private theorem hasSumSqComposition_of_two_eq_zero {R : Type*} [CommSemiring R]
    (h2 : (2 : R) = 0) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    HasSumSqComposition R r n := by
  refine ⟨fun _ => Matrix.of fun k _ => if k.val = 0 then 1 else 0, fun x y => ?_⟩
  have hcoord : ∀ k : Fin n,
      (∑ i : Fin r, x i • (Matrix.of (fun k _ : Fin n =>
        if k.val = 0 then (1 : R) else 0)).mulVec y) k =
        if k.val = 0 then (∑ i : Fin r, x i) * (∑ j : Fin n, y j) else 0 := by
    intro k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    by_cases hk : k.val = 0
    · simp [hk, Finset.sum_mul]
    · simp [hk]
  simp_rw [hcoord]
  rw [← sum_sq_eq_sq_sum_of_two_eq_zero h2, ← sum_sq_eq_sq_sum_of_two_eq_zero h2, ← mul_pow]
  symm
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro k _ hk
    simp [show k.val ≠ 0 from fun h0 => hk (Fin.ext h0)]
  · exact fun h0 => absurd (Finset.mem_univ _) h0

/-- Characteristic-`2` universal composition contrast (`(∑ x_i)² (∑ y_j)² = ((∑ x_i)(∑ y_j))²`),
`ZMod 2` square composition for all `n ≥ 1`, and exact `(3, 2)` characteristic-`2` detector. -/
theorem hasSumSqComposition_charTwo_and_detector :
    (∀ {R : Type u} [CommSemiring R], (2 : R) = 0 →
      ∀ (r : ℕ) {n : ℕ}, 1 ≤ n → HasSumSqComposition R r n) ∧
    (∀ {n : ℕ}, 1 ≤ n → HasSumSqComposition (ZMod 2) n n) ∧
    (∀ {K : Type u} [Field K], HasSumSqComposition K 3 2 ↔ (2 : K) = 0) := by
  refine ⟨fun {R} _ h2 r {n} hn => hasSumSqComposition_of_two_eq_zero h2 r hn,
    fun {n} hn => hasSumSqComposition_of_two_eq_zero (by decide : (2 : ZMod 2) = 0) n hn,
    fun {K} _ => ⟨fun hcomp => by
      by_contra h2
      have hle := (radon_hurwitz_composition_iff h2 (by decide : 1 ≤ 2)).mp hcomp
      have hrho : radonHurwitzNum 2 = 2 := by decide
      omega,
      fun h2 => hasSumSqComposition_of_two_eq_zero h2 3 (by decide)⟩⟩

end Cslib.Algebra.HurwitzRadonPfister
