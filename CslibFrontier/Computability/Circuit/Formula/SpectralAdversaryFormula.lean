/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.QueryComplexity.Quantum.SpectralAdversary
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative-weight spectral adversary bounds for De Morgan formulas and block composition

This module connects the negative-weight quantum adversary bound `Cslib.Quantum.generalAdversary`
(`ADV±`) to De Morgan formula leaf size `Cslib.Circuits.Boolean.formulaSize` and block
composition `Cslib.BooleanFunction.blockCompose` (`f ⋄ g`), proving four main results:

1. **Universal sign-diagonal matrix-norm ceiling (`seminorm_le_mul_sum_hadamard_of_signDiag`,
   `generalAdversaryRel_le_card`, `generalAdversary_le_card`)**: for every finite index type `ι`,
   finite input alphabet `α`, `C`-sign-diagonal-bounded seminorm `ν` on
   `Matrix (ι → α) (ι → α) ℝ`, and matrix `Γ` vanishing on the diagonal, prefix-projection
   telescoping and `±1`-diagonal averaging (an original general seminorm pinching formulation)
   give `ν Γ ≤ C * ∑ i : ι, ν (Γ ∘ Dᵢ)`. Instantiating with the Euclidean operator norm (`C = 1`)
   yields `generalAdversaryRel P R ≤ Fintype.card ι` and `generalAdversary P f ≤ Fintype.card ι`
   for every relational problem `(P, R)` and partial function `(P, f)` (matching the `n²`
   quadratic ceiling on spectral-adversary formula lower bounds).
2. **Signed adversary De Morgan formula lower bound (`generalAdversary_sq_le_leafSize`,
   `generalAdversary_sq_le_formulaSize`)**: every De Morgan formula `F` agreeing with a partial
   Boolean function `(P, f)` on `P` satisfies `generalAdversary P f ^ 2 ≤ F.leafSize`, and every
   total Boolean function `f` satisfies `generalAdversary (fun _ => True) f ^ 2 ≤ formulaSize f`
   ([HoyerLeeSpalek2007], Theorem 7, extending the nonnegative spectral adversary formula lower
   bound of [LaplanteLeeSzegedy2006] to negative weights; proved here directly by structural
   induction on `F` via the Pythagorean column/row spectral-norm split; see also [Jukna2012]).
3. **Multiplicative lower bound under block composition (`generalAdversary_mul_le_blockCompose`)**:
   `generalAdversary (fun _ => True) f * generalAdversary (fun _ => True) g ≤
   generalAdversary (fun _ => True) (f ⋄ g)` ([HoyerLeeSpalek2007], Theorem 13, specialized to
   uniform unit input costs and identical inner function `g`; cf. [KarchmerRazWigderson1995] and
   the matching communication-complexity upper bound
   `Cslib.Circuits.Boolean.ecomplexity_differsAt_blockCompose_le`).
4. **Exact parity value (`generalAdversary_parity`)**:
   `generalAdversary (fun _ => True) (parity n) = n`, which combined with
   `generalAdversary_sq_le_formulaSize` immediately recovers Khrapchenko's `n²` De Morgan
   formula-size lower bound for `n`-bit parity.

## Main results

* `Cslib.Quantum.seminorm_le_mul_sum_hadamard_of_signDiag`: universal symmetric sign-diagonal
  pinching bound for any matrix seminorm on `Matrix (ι → α) (ι → α) ℝ`.
* `Cslib.Quantum.generalAdversaryRel_le_card`, `Cslib.Quantum.generalAdversary_le_card`:
  universal linear ceiling `ADV±(P, R) ≤ |ι|` and `ADV±(P, f) ≤ |ι|`.
* `Cslib.Circuits.Boolean.generalAdversary_sq_le_leafSize`,
  `Cslib.Circuits.Boolean.generalAdversary_sq_le_formulaSize`: negative-weight spectral adversary
  lower bound `ADV±(P, f)² ≤ F.leafSize` and `ADV±(f)² ≤ formulaSize f` for De Morgan formulas.
* `Cslib.Quantum.generalAdversary_mul_le_blockCompose`: multiplicative composition lower bound
  `ADV±(f) * ADV±(g) ≤ ADV±(f ⋄ g)` under block composition.
* `Cslib.Quantum.generalAdversary_parity`: exact value `ADV±(parity n) = n`.

## References

* [S. Laplante, T. Lee, and M. Szegedy, *The Quantum Adversary Method and Classical Formula Size
  Lower Bounds*][LaplanteLeeSzegedy2006]
* [P. Høyer, T. Lee, and R. Špalek, *Negative weights make adversaries
  stronger*][HoyerLeeSpalek2007]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Quantum

open Finset Function Matrix Cslib.BitString Cslib.BooleanFunction
open scoped RealInnerProductSpace

section SignDiagonalBarrier

/-- Prefix-equality masking of a matrix on `ι → α` along an enumeration `e : Fin N ≃ ι`:
keeps `(x, y)` iff `x` and `y` agree on all coordinates `e j` with `j < k`. -/
private def prefixMask {ι α : Type*} [DecidableEq α] {N : ℕ} (e : Fin N ≃ ι) (k : ℕ)
    (A : Matrix (ι → α) (ι → α) ℝ) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y => if ∀ j : Fin N, j.val < k → x (e j) = y (e j) then A x y else 0

private theorem prefixMask_zero {ι α : Type*} [DecidableEq α] {N : ℕ} (e : Fin N ≃ ι)
    (A : Matrix (ι → α) (ι → α) ℝ) : prefixMask e 0 A = A := by
  ext x y
  simp [prefixMask]

private theorem prefixMask_self_eq_zero {ι α : Type*} [DecidableEq α] {N : ℕ} (e : Fin N ≃ ι)
    {A : Matrix (ι → α) (ι → α) ℝ} (hdiag : ∀ x, A x x = 0) : prefixMask e N A = 0 := by
  ext x y
  simp only [prefixMask, Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro h
  have hxy : x = y := funext fun i => by
    simpa only [Equiv.apply_symm_apply] using h (e.symm i) (e.symm i).isLt
  rw [hxy, hdiag]

private theorem prefixMask_sub_succ {ι α : Type*} [DecidableEq α] {N : ℕ} (e : Fin N ≃ ι)
    (A : Matrix (ι → α) (ι → α) ℝ) (k : Fin N) :
    prefixMask e k.val A - prefixMask e (k.val + 1) A =
      prefixMask e k.val (A.hadamard (diffMatrix (e k))) := by
  ext x y
  simp only [Matrix.sub_apply, prefixMask, Matrix.of_apply, Matrix.hadamard_apply,
    diffMatrix_apply]
  by_cases hp : ∀ j : Fin N, j.val < k.val → x (e j) = y (e j)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hp)]
    by_cases hk : x (e k) = y (e k)
    · have hp1 : ∀ j : Fin N, j.val < k.val + 1 → x (e j) = y (e j) := fun j hj =>
        (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hp j) (fun heq => (Fin.ext heq : j = k) ▸ hk)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp1)]
      simp only [hk, ne_eq, not_true_eq_false, ↓reduceIte, sub_self, mul_zero]
    · have hnp1 : ¬∀ j : Fin N, j.val < k.val + 1 → x (e j) = y (e j) := fun h =>
        hk (h k (Nat.lt_succ_self k.val))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnp1)]
      simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte, sub_zero, mul_one]
  · have hnp1 : ¬∀ j : Fin N, j.val < k.val + 1 → x (e j) = y (e j) := fun h =>
      hp fun j hj => h j (Nat.lt_succ_of_lt hj)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hp),
      ite_eq_right_of_eq_false _ _ (eq_false hnp1), sub_self]

private theorem sum_signVal_mul_eq {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (∑ ε : α → Bool, signVal (ε a) * signVal (ε b)) =
      if a = b then (Fintype.card (α → Bool) : ℝ) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [signVal_mul_self]
  · simp only [hab, ↓reduceIte]
    let flip : (α → Bool) ≃ (α → Bool) :=
      { toFun := fun ε => Function.update ε a (!ε a)
        invFun := fun ε => Function.update ε a (!ε a)
        left_inv := fun ε => by
          funext c
          by_cases hca : c = a
          · subst hca
            simp
          · simp [Function.update, hca]
        right_inv := fun ε => by
          funext c
          by_cases hca : c = a
          · subst hca
            simp
          · simp [Function.update, hca] }
    have hneg :
        (∑ ε : α → Bool, signVal (ε a) * signVal (ε b)) =
          -(∑ ε : α → Bool, signVal (ε a) * signVal (ε b)) := by
      conv_lhs => rw [← Equiv.sum_comp flip]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hba : b ≠ a := Ne.symm hab
      simp [flip, Function.update, hba]
    linarith

private theorem card_smul_prefixMask_eq_sum {ι α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ ι) (k : Fin N) (A : Matrix (ι → α) (ι → α) ℝ) :
    ((Fintype.card ((Fin k.val → α) → Bool) : ℝ)) • prefixMask e k.val A =
      ∑ ε : (Fin k.val → α) → Bool,
        Matrix.of fun x y =>
          signVal (ε fun j : Fin k.val => x (e ⟨j.val, lt_trans j.isLt k.isLt⟩)) * A x y *
            signVal (ε fun j : Fin k.val => y (e ⟨j.val, lt_trans j.isLt k.isLt⟩)) := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, prefixMask, Matrix.of_apply, Matrix.sum_apply]
  let px : Fin k.val → α := fun j => x (e ⟨j.val, lt_trans j.isLt k.isLt⟩)
  let py : Fin k.val → α := fun j => y (e ⟨j.val, lt_trans j.isLt k.isLt⟩)
  have hiff : (px = py) ↔ (∀ j : Fin N, j.val < k.val → x (e j) = y (e j)) := by
    constructor
    · intro h j hj
      exact congrFun h ⟨j.val, hj⟩
    · intro h
      funext j
      exact h ⟨j.val, lt_trans j.isLt k.isLt⟩ j.isLt
  have hsum :
      (∑ ε : (Fin k.val → α) → Bool, signVal (ε px) * A x y * signVal (ε py)) =
        (∑ ε : (Fin k.val → α) → Bool, signVal (ε px) * signVal (ε py)) * A x y := by
    sum_ring
  rw [hsum, sum_signVal_mul_eq px py]
  by_cases hp : px = py
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (hiff.1 hp))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
      ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.2 hp)), zero_mul, mul_zero]

private theorem seminorm_prefixMask_le {ι α : Type*} [Finite α] [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ ι) (ν : Seminorm ℝ (Matrix (ι → α) (ι → α) ℝ)) {C : ℝ}
    (hsign : ∀ (d : (ι → α) → ℝ) (A : Matrix (ι → α) (ι → α) ℝ),
      (∀ x, |d x| = 1) →
      ν (Matrix.of fun x y => d x * A x y * d y) ≤ C * ν A)
    (k : Fin N) (A : Matrix (ι → α) (ι → α) ℝ) :
    ν (prefixMask e k.val A) ≤ C * ν A := by
  have : Fintype α := Fintype.ofFinite α
  let S := (Fin k.val → α) → Bool
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := S)
  have h1 :
      (Fintype.card S : ℝ) * ν (prefixMask e k.val A) ≤ (Fintype.card S : ℝ) * (C * ν A) := by
    calc (Fintype.card S : ℝ) * ν (prefixMask e k.val A)
        = ν (((Fintype.card S : ℝ)) • prefixMask e k.val A) := by
            rw [map_smul_eq_mul, Real.norm_of_nonneg hcard_pos.le]
      _ = ν (∑ ε : S, Matrix.of fun x y =>
            signVal (ε fun j : Fin k.val => x (e ⟨j.val, lt_trans j.isLt k.isLt⟩)) * A x y *
              signVal (ε fun j : Fin k.val => y (e ⟨j.val, lt_trans j.isLt k.isLt⟩))) := by
            rw [card_smul_prefixMask_eq_sum]
      _ ≤ ∑ ε : S, ν (Matrix.of fun x y =>
            signVal (ε fun j : Fin k.val => x (e ⟨j.val, lt_trans j.isLt k.isLt⟩)) * A x y *
              signVal (ε fun j : Fin k.val => y (e ⟨j.val, lt_trans j.isLt k.isLt⟩))) :=
            Finset.map_sum_le_sum ν _ _
      _ ≤ ∑ _ε : S, C * ν A :=
            Finset.sum_le_sum fun ε _ => hsign _ A fun _ => abs_signVal _
      _ = (Fintype.card S : ℝ) * (C * ν A) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_mul_le_mul_left h1 hcard_pos

/-- **Universal symmetric sign-diagonal matrix-norm pinching bound** (original general seminorm
formulation yielding the standard `ADV± ≤ |ι|` linear ceiling). For every seminorm `ν` on real
matrices over `ι → α` satisfying `ν (D A D) ≤ C · ν A` for all `±1`-diagonal matrices `D` and
every matrix `Γ` vanishing on the diagonal, `ν Γ ≤ C · ∑ i : ι, ν (Γ ∘ Dᵢ)`. -/
theorem seminorm_le_mul_sum_hadamard_of_signDiag {ι α : Type*} [Fintype ι] [Finite α]
    [DecidableEq α]
    (ν : Seminorm ℝ (Matrix (ι → α) (ι → α) ℝ)) {C : ℝ}
    (hsign : ∀ (d : (ι → α) → ℝ) (A : Matrix (ι → α) (ι → α) ℝ),
      (∀ x, |d x| = 1) →
      ν (Matrix.of fun x y => d x * A x y * d y) ≤ C * ν A)
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hdiag : ∀ x, Γ x x = 0) :
    ν Γ ≤ C * ∑ i : ι, ν (Γ.hadamard (diffMatrix i)) := by
  classical
  let N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  have htele : Γ = ∑ k : Fin N, prefixMask e k.val (Γ.hadamard (diffMatrix (e k))) := by
    have hsum :
        (∑ k ∈ Finset.range N, (prefixMask e k Γ - prefixMask e (k + 1) Γ)) =
          prefixMask e 0 Γ - prefixMask e N Γ :=
      Finset.sum_range_sub' (fun k => prefixMask e k Γ) N
    rw [prefixMask_zero, prefixMask_self_eq_zero e hdiag, sub_zero] at hsum
    calc Γ = ∑ k ∈ Finset.range N, (prefixMask e k Γ - prefixMask e (k + 1) Γ) := hsum.symm
      _ = ∑ k : Fin N, (prefixMask e k.val Γ - prefixMask e (k.val + 1) Γ) :=
            (Fin.sum_univ_eq_sum_range (fun k => prefixMask e k Γ - prefixMask e (k + 1) Γ) N).symm
      _ = ∑ k : Fin N, prefixMask e k.val (Γ.hadamard (diffMatrix (e k))) :=
            Finset.sum_congr rfl fun k _ => prefixMask_sub_succ e Γ k
  calc ν Γ
      = ν (∑ k : Fin N, prefixMask e k.val (Γ.hadamard (diffMatrix (e k)))) := congrArg ν htele
    _ ≤ ∑ k : Fin N, ν (prefixMask e k.val (Γ.hadamard (diffMatrix (e k)))) :=
          Finset.map_sum_le_sum ν _ _
    _ ≤ ∑ k : Fin N, C * ν (Γ.hadamard (diffMatrix (e k))) :=
          Finset.sum_le_sum fun k _ => seminorm_prefixMask_le e ν hsign k _
    _ = C * ∑ k : Fin N, ν (Γ.hadamard (diffMatrix (e k))) := (Finset.mul_sum _ _ _).symm
    _ = C * ∑ i : ι, ν (Γ.hadamard (diffMatrix i)) := by
          rw [Equiv.sum_comp e fun i => ν (Γ.hadamard (diffMatrix i))]

/-- Euclidean operator norm of real matrices as a `Seminorm`. -/
private noncomputable def opNormSeminorm (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Seminorm ℝ (Matrix κ κ ℝ) where
  toFun A := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖
  map_zero' := by simp
  add_le' A B := by simpa only [map_add] using norm_add_le _ _
  neg' A := by simpa only [map_neg] using norm_neg _
  smul' c A := by simpa only [map_smul] using norm_smul c _

private theorem opNormSeminorm_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) :
    opNormSeminorm κ A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ :=
  rfl

private theorem opNorm_signDiag_le {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℝ)
    (A : Matrix κ κ ℝ) (hd : ∀ x, |d x| = 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun x y => d x * A x y * d y)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner _ (norm_nonneg _) fun u v hu hv => ?_
  let u' : EuclideanSpace ℝ κ := WithLp.toLp 2 fun x => d x * u.ofLp x
  let v' : EuclideanSpace ℝ κ := WithLp.toLp 2 fun y => d y * v.ofLp y
  have hnorm_scale (w : EuclideanSpace ℝ κ) (hw : ‖w‖ ≤ 1) :
      ‖(WithLp.toLp 2 fun x => d x * w.ofLp x : EuclideanSpace ℝ κ)‖ ≤ 1 := by
    rw [EuclideanSpace.norm_le_one_iff_sum_sq_le_one] at hw ⊢
    refine (Finset.sum_congr rfl fun x _ => ?_).trans_le hw
    simp [mul_pow, ← sq_abs (d x), hd x]
  have heq :
      inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun x y => d x * A x y * d y) v) =
        inner ℝ u' (Matrix.toEuclideanCLM (𝕜 := ℝ) A v') := by
    sum_ring [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Matrix.of_apply, u', v']
  rw [heq]
  exact (le_abs_self _).trans
    (Matrix.abs_inner_toEuclideanCLM_le_opNorm A (hnorm_scale u hu) (hnorm_scale v hv))

/-- **Universal linear ceiling on the relational negative-weight adversary bound:**
for every relational problem `(P, R)` on `ι → α`, `ADV±(P, R) ≤ |ι|`. -/
theorem generalAdversaryRel_le_card {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    generalAdversaryRel P R ≤ (Fintype.card ι : ℝ) := by
  rw [generalAdversaryRel_le_iff (Nat.cast_nonneg _)]
  intro Γ _hsym hΓ
  have hdiag : ∀ x, Γ x x = 0 := fun x =>
    by_contra fun hne => (hΓ x x hne).2.2.1 rfl
  have hbound := seminorm_le_mul_sum_hadamard_of_signDiag (opNormSeminorm (ι → α)) (C := 1)
    (fun d A hd => by
      rw [opNormSeminorm_apply, opNormSeminorm_apply, one_mul]
      exact opNorm_signDiag_le d A hd)
    hdiag
  simp only [opNormSeminorm_apply, one_mul] at hbound
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖
      ≤ ∑ i : ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (diffMatrix i))‖ := hbound
    _ ≤ ∑ _i : ι, maxDiffNorm Γ :=
          Finset.sum_le_sum fun i _ => norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i
    _ = (Fintype.card ι : ℝ) * maxDiffNorm Γ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Universal linear ceiling on the negative-weight adversary bound:**
for every partial function `(P, f)` on `ι → α`, `ADV±(P, f) ≤ |ι|`. -/
theorem generalAdversary_le_card {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (P : (ι → α) → Prop) (f : (ι → α) → β) :
    generalAdversary P f ≤ (Fintype.card ι : ℝ) :=
  (generalAdversary_le_iff (Nat.cast_nonneg _)).2 fun _Γ hsym hΓ =>
    (generalAdversaryRel_le_iff (Nat.cast_nonneg _)).1
      (generalAdversaryRel_le_card P fun x b => f x = b) _Γ hsym
      (isAdversaryMatrix_iff_isRelAdversaryMatrix.1 hΓ)

end SignDiagonalBarrier

end Cslib.Quantum

namespace Cslib.Circuits.Boolean

open Finset Function Matrix Cslib.Quantum Cslib.BitString Cslib.BooleanFunction
open scoped RealInnerProductSpace

section FormulaLowerBound

private theorem inner_le_opNorm_mul_norm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) :
    inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * (‖u‖ * ‖v‖) := by
  calc inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) A v)
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v) (norm_nonneg _)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * (‖u‖ * ‖v‖) := by ring

private theorem opNorm_transpose_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  have hle (B : Matrix κ κ ℝ) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
    refine Matrix.opNorm_toEuclideanCLM_le_of_inner _ (norm_nonneg _) fun u v hu hv => ?_
    have heq :
        inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ v) =
          inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) B u) := by
      sum_ring [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    rw [heq]
    exact (le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm B hv hu)
  exact le_antisymm (hle A) (by simpa [Matrix.transpose_transpose] using hle Aᵀ)

private theorem maxDiffNorm_transpose {N : ℕ} (M : Matrix (BitString N) (BitString N) ℝ) :
    maxDiffNorm Mᵀ = maxDiffNorm M := by
  have hle (A : Matrix (BitString N) (BitString N) ℝ) : maxDiffNorm Aᵀ ≤ maxDiffNorm A := by
    rw [maxDiffNorm_le_iff (maxDiffNorm_nonneg A)]
    intro i
    have hhad : Aᵀ.hadamard (diffMatrix i) = (A.hadamard (diffMatrix i))ᵀ := by
      ext x y
      simp [Matrix.hadamard_apply, diffMatrix_apply, ne_comm]
    rw [hhad, opNorm_transpose_eq]
    exact norm_toEuclideanCLM_hadamard_le_maxDiffNorm A i
  exact le_antisymm (hle M) (by simpa [Matrix.transpose_transpose] using hle Mᵀ)

private theorem maxDiffNorm_mask_le {N : ℕ} (p q : BitString N → Prop)
    [DecidablePred p] [DecidablePred q] (M : Matrix (BitString N) (BitString N) ℝ) :
    maxDiffNorm (Matrix.of fun x y => if p x ∧ q y then M x y else 0) ≤ maxDiffNorm M := by
  rw [maxDiffNorm_le_iff (maxDiffNorm_nonneg M)]
  intro i
  have heq :
      (Matrix.of fun x y => if p x ∧ q y then M x y else 0).hadamard (diffMatrix i) =
        Matrix.of fun x y => if p x ∧ q y then (M.hadamard (diffMatrix i)) x y else 0 := by
    ext x y
    by_cases h : p x ∧ q y <;> simp [Matrix.hadamard_apply, h]
  rw [heq]
  exact (Matrix.opNorm_toEuclideanCLM_mask_le p q _).trans
    (norm_toEuclideanCLM_hadamard_le_maxDiffNorm M i)

/-- Pythagorean operator-norm bound for splitting columns along a predicate `q`:
`‖M‖² ≤ ‖M₁‖² + ‖M₂‖²`. -/
private theorem opNorm_sq_le_col_split {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : κ → Prop) [DecidablePred q] (M : Matrix κ κ ℝ) :
    let M₁ : Matrix κ κ ℝ := Matrix.of fun x y => if q y then M x y else 0
    let M₂ : Matrix κ κ ℝ := Matrix.of fun x y => if ¬q y then M x y else 0
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ ^ 2 := by
  intro M₁ M₂
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤
      √(‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ ^ 2) := by
    refine Matrix.opNorm_toEuclideanCLM_le_of_inner _ (Real.sqrt_nonneg _) fun u v hu hv => ?_
    let v₁ : EuclideanSpace ℝ κ := WithLp.toLp 2 fun y => if q y then v.ofLp y else 0
    let v₂ : EuclideanSpace ℝ κ := WithLp.toLp 2 fun y => if ¬q y then v.ofLp y else 0
    have hsplit :
        inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) =
          inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ v₁) +
            inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ v₂) := by
      simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum,
        ← Finset.sum_add_distrib, M₁, M₂, v₁, v₂]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : q y <;> simp [hy]
    have hnorm_sum : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun y _ => ?_).trans_le
        ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).1 hv)
      by_cases hy : q y <;> simp [v₁, v₂, hy]
    have hb (A : Matrix κ κ ℝ) (w : EuclideanSpace ℝ κ) :
        inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) A w) ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖w‖ :=
      (inner_le_opNorm_mul_norm A u w).trans <| by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu (norm_nonneg w)) (norm_nonneg _)
    have hcs :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ * ‖v₁‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ * ‖v₂‖ ≤
          √(‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ ^ 2) *
            √(‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le <| by
        nlinarith [sq_nonneg (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ * ‖v₂‖ -
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ * ‖v₁‖)]
    calc inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) M v)
        = inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ v₁) +
            inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ v₂) := hsplit
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ * ‖v₁‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ * ‖v₂‖ := add_le_add (hb M₁ v₁) (hb M₂ v₂)
      _ ≤ √(‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ ^ 2) *
            √(‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := hcs
      _ ≤ √(‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ ^ 2) *
            √1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_sum) (Real.sqrt_nonneg _)
      _ = √(‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ ^ 2) := by
            rw [Real.sqrt_one, mul_one]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hle |>.trans_eq
    (Real.sq_sqrt (by positivity))

private theorem opNorm_sq_le_add_of_split {n : ℕ} {M M₁ M₂ : Matrix (BitString n) (BitString n) ℝ}
    {L₁ L₂ : ℕ}
    (hsplit : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ ^ 2)
    (h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ ^ 2 ≤ (L₁ : ℝ) * maxDiffNorm M₁ ^ 2)
    (h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ ^ 2 ≤ (L₂ : ℝ) * maxDiffNorm M₂ ^ 2)
    (hmd₁ : maxDiffNorm M₁ ≤ maxDiffNorm M) (hmd₂ : maxDiffNorm M₂ ≤ maxDiffNorm M) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤ ((L₁ + L₂ : ℕ) : ℝ) * maxDiffNorm M ^ 2 := by
  have h1' := h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (maxDiffNorm_nonneg _) hmd₁ 2) (Nat.cast_nonneg _))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (maxDiffNorm_nonneg _) hmd₂ 2) (Nat.cast_nonneg _))
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂‖ ^ 2 :=
        hsplit
    _ ≤ (L₁ : ℝ) * maxDiffNorm M ^ 2 + (L₂ : ℝ) * maxDiffNorm M ^ 2 := add_le_add h1' h2'
    _ = ((L₁ + L₂ : ℕ) : ℝ) * maxDiffNorm M ^ 2 := by
        push_cast
        ring

private theorem opNorm_sq_le_and_step {n : ℕ} (F₀ F₁ : Formula signature n)
    (M : Matrix (BitString n) (BitString n) ℝ)
    (hsupp : ∀ x y, M x y ≠ 0 →
      (F₀.eval interpretation x && F₁.eval interpretation x) = true ∧
        (F₀.eval interpretation y && F₁.eval interpretation y) = false)
    (ih₀ : ∀ M' : Matrix (BitString n) (BitString n) ℝ,
      (∀ x y, M' x y ≠ 0 →
        F₀.eval interpretation x = true ∧ F₀.eval interpretation y = false) →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M'‖ ^ 2 ≤ (F₀.leafSize : ℝ) * maxDiffNorm M' ^ 2)
    (ih₁ : ∀ M' : Matrix (BitString n) (BitString n) ℝ,
      (∀ x y, M' x y ≠ 0 →
        F₁.eval interpretation x = true ∧ F₁.eval interpretation y = false) →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M'‖ ^ 2 ≤ (F₁.leafSize : ℝ) * maxDiffNorm M' ^ 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤
      ((F₀.leafSize + F₁.leafSize : ℕ) : ℝ) * maxDiffNorm M ^ 2 := by
  let q : BitString n → Prop := fun y => F₀.eval interpretation y = false
  let M₁ : Matrix (BitString n) (BitString n) ℝ := Matrix.of fun x y => if q y then M x y else 0
  let M₂ : Matrix (BitString n) (BitString n) ℝ := Matrix.of fun x y => if ¬q y then M x y else 0
  have hsupp₁ : ∀ x y, M₁ x y ≠ 0 →
      F₀.eval interpretation x = true ∧ F₀.eval interpretation y = false := by
    intro x y h0
    have hqy : q y := by_contra fun hnq => by simp [M₁, hnq] at h0
    have hM0 : M x y ≠ 0 := fun h => by simp [M₁, h] at h0
    obtain ⟨hx, _⟩ := hsupp x y hM0
    simp only [Bool.and_eq_true] at hx
    exact ⟨hx.1, hqy⟩
  have hsupp₂ : ∀ x y, M₂ x y ≠ 0 →
      F₁.eval interpretation x = true ∧ F₁.eval interpretation y = false := by
    intro x y h0
    have hnqy : ¬q y := by_contra fun hqy => by
      push Not at hqy
      simp [M₂, hqy] at h0
    have hM0 : M x y ≠ 0 := fun h => by simp [M₂, h] at h0
    obtain ⟨hx, hy⟩ := hsupp x y hM0
    simp only [Bool.and_eq_true] at hx
    exact ⟨hx.2, (Bool.and_eq_false_iff.1 hy).resolve_left hnqy⟩
  exact opNorm_sq_le_add_of_split (opNorm_sq_le_col_split q M) (ih₀ M₁ hsupp₁) (ih₁ M₂ hsupp₂)
    (by simpa [M₁] using maxDiffNorm_mask_le (fun _ => True) q M)
    (by simpa [M₂] using maxDiffNorm_mask_le (fun _ => True) (fun y => ¬q y) M)

private theorem opNorm_sq_le_or_via_and {n : ℕ} (F₀ F₁ : Formula signature n)
    (M : Matrix (BitString n) (BitString n) ℝ)
    (hsupp : ∀ x y, M x y ≠ 0 →
      (F₀.eval interpretation x || F₁.eval interpretation x) = true ∧
        (F₀.eval interpretation y || F₁.eval interpretation y) = false)
    (ih₀ : ∀ M' : Matrix (BitString n) (BitString n) ℝ,
      (∀ x y, M' x y ≠ 0 →
        F₀.eval interpretation x = true ∧ F₀.eval interpretation y = false) →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M'‖ ^ 2 ≤ (F₀.leafSize : ℝ) * maxDiffNorm M' ^ 2)
    (ih₁ : ∀ M' : Matrix (BitString n) (BitString n) ℝ,
      (∀ x y, M' x y ≠ 0 →
        F₁.eval interpretation x = true ∧ F₁.eval interpretation y = false) →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M'‖ ^ 2 ≤ (F₁.leafSize : ℝ) * maxDiffNorm M' ^ 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤
      ((F₀.leafSize + F₁.leafSize : ℕ) : ℝ) * maxDiffNorm M ^ 2 := by
  have hsupp' : ∀ x y, Mᵀ x y ≠ 0 →
      (F₀.not.eval interpretation x && F₁.not.eval interpretation x) = true ∧
        (F₀.not.eval interpretation y && F₁.not.eval interpretation y) = false := by
    intro x y h0
    obtain ⟨hx, hy⟩ := hsupp y x h0
    simp only [Formula.eval_not, ← Bool.not_or, hx, hy, Bool.not_false, Bool.not_true, and_self]
  have hflip (F : Formula signature n)
      (hF : ∀ M' : Matrix (BitString n) (BitString n) ℝ,
        (∀ x y, M' x y ≠ 0 →
          F.eval interpretation x = true ∧ F.eval interpretation y = false) →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M'‖ ^ 2 ≤ (F.leafSize : ℝ) * maxDiffNorm M' ^ 2)
      (M' : Matrix (BitString n) (BitString n) ℝ)
      (hM' : ∀ x y, M' x y ≠ 0 →
        F.not.eval interpretation x = true ∧ F.not.eval interpretation y = false) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M'‖ ^ 2 ≤ (F.not.leafSize : ℝ) * maxDiffNorm M' ^ 2 := by
    have h := hF M'ᵀ fun x y h0 => by
      obtain ⟨hx, hy⟩ := hM' y x h0
      simp only [Formula.eval_not, Bool.not_eq_true', Bool.not_eq_false'] at hx hy
      exact ⟨hy, hx⟩
    rw [opNorm_transpose_eq, maxDiffNorm_transpose] at h
    rwa [Formula.leafSize_not]
  have h := opNorm_sq_le_and_step F₀.not F₁.not Mᵀ hsupp' (hflip F₀ ih₀) (hflip F₁ ih₁)
  rwa [opNorm_transpose_eq, maxDiffNorm_transpose, Formula.leafSize_not, Formula.leafSize_not] at h

/-- Division-free bipartite spectral adversary bound for De Morgan formulas:
any matrix `M` supported on `F(x) = true ∧ F(y) = false` satisfies
`‖M‖² ≤ F.leafSize · (maxDiffNorm M)²`. -/
private theorem opNorm_sq_le_leafSize_mul_maxDiffNorm_sq {n : ℕ} (F : Formula signature n)
    (M : Matrix (BitString n) (BitString n) ℝ)
    (hsupp : ∀ x y, M x y ≠ 0 → F.eval interpretation x = true ∧ F.eval interpretation y = false) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤ (F.leafSize : ℝ) * maxDiffNorm M ^ 2 := by
  induction F generalizing M with
  | input i =>
    have hM : M = M.hadamard (diffMatrix i) := by
      ext x y
      by_cases h0 : M x y = 0
      · simp [h0, Matrix.hadamard_apply]
      · obtain ⟨hx, hy⟩ := hsupp x y h0
        have hne : x i ≠ y i := by
          simp only [Formula.eval_input] at hx hy
          simp [hx, hy]
        simp [Matrix.hadamard_apply, diffMatrix_apply, hne]
    rw [Formula.leafSize_input, Nat.cast_one, one_mul]
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ maxDiffNorm M := by
      conv_lhs => rw [hM]
      exact norm_toEuclideanCLM_hadamard_le_maxDiffNorm M i
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  | gate op args ih =>
    cases op with
    | const c =>
      have hM0 : M = 0 := Matrix.ext fun x y => by_contra fun h0 => by
        obtain ⟨hx, hy⟩ := hsupp x y h0
        change c = true at hx
        change c = false at hy
        exact Bool.noConfusion (hx.symm.trans hy)
      simp [hM0]
    | not =>
      have hsupp' : ∀ x y, Mᵀ x y ≠ 0 →
          (args 0).eval interpretation x = true ∧ (args 0).eval interpretation y = false := by
        intro x y h0
        obtain ⟨hx, hy⟩ := hsupp y x h0
        change (!(args 0).eval interpretation y) = true at hx
        change (!(args 0).eval interpretation x) = false at hy
        simp only [Bool.not_eq_true', Bool.not_eq_false'] at hx hy
        exact ⟨hy, hx⟩
      have h := ih 0 Mᵀ hsupp'
      rw [opNorm_transpose_eq, maxDiffNorm_transpose] at h
      simpa only [Formula.leafSize_gate, Fin.sum_univ_one] using h
    | and =>
      simpa only [Formula.leafSize_gate, Fin.sum_univ_two] using
        opNorm_sq_le_and_step (args 0) (args 1) M hsupp (ih 0) (ih 1)
    | or =>
      simpa only [Formula.leafSize_gate, Fin.sum_univ_two] using
        opNorm_sq_le_or_via_and (args 0) (args 1) M hsupp (ih 0) (ih 1)

private theorem norm_sq_bool_split {n : ℕ} (f : BooleanFunction n)
    (w : EuclideanSpace ℝ (BitString n)) (hw : ‖w‖ ≤ 1) :
    ‖(WithLp.toLp 2 fun x => if f x = true then w.ofLp x else 0 :
        EuclideanSpace ℝ (BitString n))‖ ^ 2 +
      ‖(WithLp.toLp 2 fun x => if f x = false then w.ofLp x else 0 :
        EuclideanSpace ℝ (BitString n))‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans_le
    ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one w).1 hw)
  cases hfx : f x <;> simp [hfx]

private theorem inner_symm_bipartite_split {n : ℕ} {P : BitString n → Prop} {f : BooleanFunction n}
    {Γ : Matrix (BitString n) (BitString n) ℝ} (hsym : Γ.IsSymm)
    (hΓ : IsAdversaryMatrix P f Γ) (u v : EuclideanSpace ℝ (BitString n)) :
    let M : Matrix (BitString n) (BitString n) ℝ :=
      Matrix.of fun x y => if f x = true ∧ f y = false then Γ x y else 0
    inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v) =
      inner ℝ (WithLp.toLp 2 fun x => if f x = true then u.ofLp x else 0)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M
          (WithLp.toLp 2 fun y => if f y = false then v.ofLp y else 0)) +
      inner ℝ (WithLp.toLp 2 fun y => if f y = true then v.ofLp y else 0)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M
          (WithLp.toLp 2 fun x => if f x = false then u.ofLp x else 0)) := by
  intro M
  simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum, M]
  conv_rhs => enter [2]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Γ x y = 0
  · have hyx : Γ y x = 0 := by rw [hsym.apply x y, hxy]
    simp [hxy, hyx]
  · have hne := (hΓ x y hxy).2.2
    have hsymxy : Γ y x = Γ x y := hsym.apply x y
    cases hfx : f x <;> cases hfy : f y
    · exact absurd (hfx.trans hfy.symm) hne
    · simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, ↓reduceIte, mul_zero, zero_add]
      rw [hsymxy]
      ring
    · simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, ↓reduceIte, mul_zero, add_zero]
    · exact absurd (hfx.trans hfy.symm) hne

/-- A symmetric Boolean adversary matrix `Γ` has operator norm at most that of its `true × false`
half `M`. -/
private theorem opNorm_symm_bipartite_le {n : ℕ} {P : BitString n → Prop} {f : BooleanFunction n}
    {Γ : Matrix (BitString n) (BitString n) ℝ} (hsym : Γ.IsSymm)
    (hΓ : IsAdversaryMatrix P f Γ) :
    let M : Matrix (BitString n) (BitString n) ℝ :=
      Matrix.of fun x y => if f x = true ∧ f y = false then Γ x y else 0
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by
  intro M
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner _ (norm_nonneg _) fun u v hu hv => ?_
  let u₁ : EuclideanSpace ℝ (BitString n) :=
    WithLp.toLp 2 fun x => if f x = true then u.ofLp x else 0
  let u₀ : EuclideanSpace ℝ (BitString n) :=
    WithLp.toLp 2 fun x => if f x = false then u.ofLp x else 0
  let v₁ : EuclideanSpace ℝ (BitString n) :=
    WithLp.toLp 2 fun y => if f y = true then v.ofLp y else 0
  let v₀ : EuclideanSpace ℝ (BitString n) :=
    WithLp.toLp 2 fun y => if f y = false then v.ofLp y else 0
  have hnorm_u : ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 ≤ 1 := norm_sq_bool_split f u hu
  have hnorm_v : ‖v₁‖ ^ 2 + ‖v₀‖ ^ 2 ≤ 1 := norm_sq_bool_split f v hv
  have hprod : ‖u₁‖ * ‖v₀‖ + ‖v₁‖ * ‖u₀‖ ≤ 1 := by
    have hsq :
        (‖u₁‖ * ‖v₀‖ + ‖v₁‖ * ‖u₀‖) ^ 2 ≤ (‖u₁‖ ^ 2 + ‖u₀‖ ^ 2) * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u₁‖ * ‖v₁‖ - ‖u₀‖ * ‖v₀‖)]
    have h1 : (‖u₁‖ * ‖v₀‖ + ‖v₁‖ * ‖u₀‖) ^ 2 ≤ 1 := by
      nlinarith [hsq, hnorm_u, hnorm_v, sq_nonneg ‖u₁‖, sq_nonneg ‖u₀‖, sq_nonneg ‖v₁‖,
        sq_nonneg ‖v₀‖]
    nlinarith [norm_nonneg u₁, norm_nonneg u₀, norm_nonneg v₁, norm_nonneg v₀]
  calc inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v)
      = inner ℝ u₁ (Matrix.toEuclideanCLM (𝕜 := ℝ) M v₀) +
          inner ℝ v₁ (Matrix.toEuclideanCLM (𝕜 := ℝ) M u₀) :=
        inner_symm_bipartite_split hsym hΓ u v
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * (‖u₁‖ * ‖v₀‖) +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * (‖v₁‖ * ‖u₀‖) :=
        add_le_add (inner_le_opNorm_mul_norm M u₁ v₀) (inner_le_opNorm_mul_norm M v₁ u₀)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * (‖u₁‖ * ‖v₀‖ + ‖v₁‖ * ‖u₀‖) := by ring
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := mul_one _

/-- **Negative-weight spectral adversary bound for De Morgan formulas** ([HoyerLeeSpalek2007],
Theorem 7, extending [LaplanteLeeSzegedy2006] to negative weights): for every partial Boolean
function `(P, f)` and De Morgan formula `F` agreeing with `f` on `P`,
`ADV±(P, f)² ≤ F.leafSize`. -/
theorem generalAdversary_sq_le_leafSize {n : ℕ} {P : BitString n → Prop} {f : BooleanFunction n}
    {F : Formula signature n} (hF : ∀ x, P x → F.eval interpretation x = f x) :
    generalAdversary P f ^ 2 ≤ (F.leafSize : ℝ) := by
  have hle : generalAdversary P f ≤ √(F.leafSize : ℝ) := by
    rw [generalAdversary_le_iff (Real.sqrt_nonneg _)]
    intro Γ hsym hΓ
    let M : Matrix (BitString n) (BitString n) ℝ :=
      Matrix.of fun x y => if f x = true ∧ f y = false then Γ x y else 0
    have hsupp : ∀ x y, M x y ≠ 0 →
        F.eval interpretation x = true ∧ F.eval interpretation y = false := by
      intro x y h0
      have h : f x = true ∧ f y = false := by_contra fun hn => by simp [M, hn] at h0
      have hΓ0 : Γ x y ≠ 0 := fun hzero => by simp [M, hzero] at h0
      obtain ⟨hPx, hPy, _⟩ := hΓ x y hΓ0
      exact ⟨(hF x hPx).trans h.1, (hF y hPy).trans h.2⟩
    have hM := opNorm_sq_le_leafSize_mul_maxDiffNorm_sq F M hsupp
    have hmd : maxDiffNorm M ≤ maxDiffNorm Γ :=
      maxDiffNorm_mask_le (fun x => f x = true) (fun y => f y = false) Γ
    have hΓle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ^ 2 ≤
        (√(F.leafSize : ℝ) * maxDiffNorm Γ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ^ 2
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (opNorm_symm_bipartite_le hsym hΓ) 2
        _ ≤ (F.leafSize : ℝ) * maxDiffNorm M ^ 2 := hM
        _ ≤ (F.leafSize : ℝ) * maxDiffNorm Γ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (maxDiffNorm_nonneg _) hmd 2)
              (Nat.cast_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (maxDiffNorm_nonneg _))).1 hΓle
  exact (pow_le_pow_left₀ (generalAdversary_nonneg _ _) hle 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg _))

/-- **Signed adversary bound on De Morgan formula size** ([HoyerLeeSpalek2007], Theorem 7,
extending [LaplanteLeeSzegedy2006] to negative weights): `ADV±(f)² ≤ formulaSize f`. -/
theorem generalAdversary_sq_le_formulaSize {n : ℕ} (f : BooleanFunction n) :
    generalAdversary (fun _ => True) f ^ 2 ≤ (formulaSize f : ℝ) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  exact hL ▸ generalAdversary_sq_le_leafSize (P := fun _ => True) fun x _ => hF x

end FormulaLowerBound

end Cslib.Circuits.Boolean

namespace Cslib.Quantum

open Finset Function Matrix Cslib.BitString Cslib.BooleanFunction
open scoped RealInnerProductSpace Cslib.Circuits

section BlockComposition

/-- A real symmetric matrix on a nonempty index type attains its Euclidean operator norm at some
eigenvalue. -/
private theorem exists_eigenpair_opNorm {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℝ} (hsym : A.IsSymm) :
    ∃ (lam : ℝ) (v : κ → ℝ),
      |lam| = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ∧
      (∑ x, v x ^ 2 = 1) ∧
      (A *ᵥ v = fun x => lam * v x) := by
  have hH : A.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  obtain ⟨s₀, -, hs₀⟩ :=
    Finset.exists_max_image (univ : Finset κ) (fun s => |hH.eigenvalues s|) univ_nonempty
  have hge := (Cslib.ForMathlib.Matrix.IsHermitian.opNorm_toEuclideanCLM_le_iff hH
    (abs_nonneg (hH.eigenvalues s₀))).mpr fun s => hs₀ s (mem_univ s)
  refine ⟨hH.eigenvalues s₀, ⇑(hH.eigenvectorBasis s₀),
    le_antisymm (Cslib.ForMathlib.Matrix.IsHermitian.abs_eigenvalues_le_opNorm hH s₀) hge, ?_,
    hH.mulVec_eigenvectorBasis s₀⟩
  have h1 := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis s₀)
  rw [hH.eigenvectorBasis.orthonormal.1 s₀, one_pow] at h1
  simpa only [Real.norm_eq_abs, sq_abs] using h1.symm

private theorem sum_mulVec_sq_le_opNorm_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (w : κ → ℝ) :
    ∑ x, (A *ᵥ w) x ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * ∑ x, w x ^ 2 := by
  have hop := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 w)
  rw [← Matrix.l2_opNorm_toEuclideanCLM] at hop
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  exact hsq

private theorem bipartite_eigenvector_mulVec_split {k : ℕ} {g : BooleanFunction k}
    {Γg : Matrix (BitString k) (BitString k) ℝ}
    (hg : IsAdversaryMatrix (fun _ => True) g Γg) {lam : ℝ} {v : BitString k → ℝ}
    (hmv : Γg *ᵥ v = fun x => lam * v x) (b : Bool) (x : BitString k) :
    (Γg *ᵥ fun y => if g y = !b then v y else 0) x = lam * if g x = b then v x else 0 := by
  by_cases hx : g x = b
  · simp only [hx, ↓reduceIte]
    rw [← congrFun hmv x]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : g y = !b
    · simp [hy]
    · have hy' : g y = b := by cases b <;> cases hgy : g y <;> simp_all
      have h0 : Γg x y = 0 := by_contra fun hne => (hg x y hne).2.2 (hx.trans hy'.symm)
      simp [hy, h0]
  · simp only [hx, ↓reduceIte, mul_zero]
    have hx' : g x = !b := by cases b <;> cases hgx : g x <;> simp_all
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : g y = !b
    · have h0 : Γg x y = 0 := by_contra fun hne => (hg x y hne).2.2 (hx'.trans hy.symm)
      simp [h0]
    · simp [hy]

private theorem bipartite_unit_pair_same {k : ℕ} {g : BooleanFunction k}
    {Γg : Matrix (BitString k) (BitString k) ℝ}
    (hg : IsAdversaryMatrix (fun _ => True) g Γg) (γ : Bool → BitString k → ℝ)
    (hγsupp : ∀ b x, γ b x ≠ 0 → g x = b) (hγnorm : ∀ b, ∑ x, γ b x ^ 2 = 1) (b : Bool) :
    ∑ x, ∑ y, γ b x * (1 + Γg) x y * γ b y = 1 := by
  calc ∑ x, ∑ y, γ b x * (1 + Γg) x y * γ b y
      = ∑ x, γ b x ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hterm (y : BitString k) :
              γ b x * (1 + Γg) x y * γ b y = if x = y then γ b x ^ 2 else 0 := by
            by_cases hxy : x = y
            · subst hxy
              have h0 : Γg x x = 0 := by_contra fun hne => (hg x x hne).2.2 rfl
              simp [h0, sq]
            · simp only [hxy, ↓reduceIte, Matrix.add_apply, Matrix.one_apply, zero_add]
              by_cases hgx : γ b x = 0
              · simp [hgx]
              · by_cases hgy : γ b y = 0
                · simp [hgy]
                · have h0 : Γg x y = 0 := by_contra fun hne =>
                    (hg x y hne).2.2 ((hγsupp b x hgx).trans (hγsupp b y hgy).symm)
                  simp [h0]
          simp_rw [hterm]
          simp
    _ = 1 := hγnorm b

private theorem bipartite_unit_pair_cross_eq {k : ℕ} {g : BooleanFunction k}
    (Γg : Matrix (BitString k) (BitString k) ℝ) (γ : Bool → BitString k → ℝ)
    (hγsupp : ∀ b x, γ b x ≠ 0 → g x = b) {a b : Bool} (hab : a ≠ b) :
    ∑ x, ∑ y, γ a x * (1 + Γg) x y * γ b y = ∑ x, γ a x * (Γg *ᵥ γ b) x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    by_cases hga : γ a x = 0
    · simp [hga]
    · have hgb : γ b x = 0 := by_contra fun hne =>
        hab ((hγsupp a x hga).symm.trans (hγsupp b x hne))
      simp [hgb]
  · simp only [Matrix.add_apply, Matrix.one_apply, hxy, ↓reduceIte, zero_add]
    ring

private theorem bipartite_unit_pair_false_true {k : ℕ} {g : BooleanFunction k}
    (Γg : Matrix (BitString k) (BitString k) ℝ) {lam : ℝ} (hlam2 : lam ^ 2 = 1)
    (vt vf : BitString k → ℝ) (hmv_ft : ∀ x, (Γg *ᵥ vt) x = lam * vf x)
    (hvf_half : ∑ x, vf x ^ 2 = 1 / 2)
    (hγsupp : ∀ b x, (if b then √2 * vt x else √2 * lam * vf x) ≠ 0 → g x = b) :
    let γ : Bool → BitString k → ℝ := fun b x => if b then √2 * vt x else √2 * lam * vf x
    ∑ x, ∑ y, γ false x * (1 + Γg) x y * γ true y = 1 := by
  intro γ
  rw [bipartite_unit_pair_cross_eq Γg γ hγsupp (by decide)]
  have hmv' (x : BitString k) : (Γg *ᵥ γ true) x = √2 * (lam * vf x) := by
    have hsc : γ true = √2 • vt := funext fun y => by simp [γ]
    rw [hsc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hmv_ft]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc ∑ x, γ false x * (Γg *ᵥ γ true) x
      = 2 * lam ^ 2 * ∑ x, vf x ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hmv']
          simp only [γ, Bool.false_eq_true, ↓reduceIte]
          calc √2 * lam * vf x * (√2 * (lam * vf x))
              = (√2 * √2) * lam ^ 2 * vf x ^ 2 := by ring
            _ = 2 * lam ^ 2 * vf x ^ 2 := by rw [h2]
    _ = 1 := by
          rw [hlam2, hvf_half]
          ring

/-- Given a symmetric adversary matrix `Γg` for `g : BooleanFunction k` with `‖Γg‖ = 1`, construct
unit vectors `γ true` (supported on `g = true`) and `γ false` (supported on `g = false`) such that
`∑ x y, γ a x * (1 + Γg) x y * γ b y = 1` for all `a b : Bool`. -/
private theorem exists_bipartite_unit_pair {k : ℕ} {g : BooleanFunction k}
    {Γg : Matrix (BitString k) (BitString k) ℝ} (hsym : Γg.IsSymm)
    (hg : IsAdversaryMatrix (fun _ => True) g Γg)
    (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γg‖ = 1) :
    let E : Matrix (BitString k) (BitString k) ℝ := 1 + Γg
    ∃ γ : Bool → BitString k → ℝ,
      (∀ b x, γ b x ≠ 0 → g x = b) ∧
      (∀ b, ∑ x, γ b x ^ 2 = 1) ∧
      (∀ a b, ∑ x, ∑ y, γ a x * E x y * γ b y = 1) := by
  intro E
  obtain ⟨lam, v, hlam, hv1, hmv⟩ := exists_eigenpair_opNorm hsym
  rw [hnorm] at hlam
  have hlam2 : lam ^ 2 = 1 := by rw [← sq_abs, hlam, one_pow]
  let vt : BitString k → ℝ := fun x => if g x = true then v x else 0
  let vf : BitString k → ℝ := fun x => if g x = false then v x else 0
  have hmv_tf : ∀ x, (Γg *ᵥ vf) x = lam * vt x := bipartite_eigenvector_mulVec_split hg hmv true
  have hmv_ft : ∀ x, (Γg *ᵥ vt) x = lam * vf x := bipartite_eigenvector_mulVec_split hg hmv false
  have hsum_sq : (∑ x, vt x ^ 2) + (∑ x, vf x ^ 2) = 1 := by
    rw [← Finset.sum_add_distrib, ← hv1]
    exact Finset.sum_congr rfl fun x _ => by cases hgx : g x <;> simp [vt, vf, hgx]
  have hle_half (a b : BitString k → ℝ) (h : ∀ x, (Γg *ᵥ b) x = lam * a x) :
      ∑ x, a x ^ 2 ≤ ∑ x, b x ^ 2 := by
    have h1 := sum_mulVec_sq_le_opNorm_sq Γg b
    rw [hnorm, one_pow, one_mul] at h1
    have h2 : ∑ x, (Γg *ᵥ b) x ^ 2 = ∑ x, a x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [h, mul_pow, hlam2, one_mul]
    linarith
  have hvt_half : ∑ x, vt x ^ 2 = 1 / 2 := by
    linarith [hle_half vt vf hmv_tf, hle_half vf vt hmv_ft]
  have hvf_half : ∑ x, vf x ^ 2 = 1 / 2 := by
    linarith [hle_half vt vf hmv_tf, hle_half vf vt hmv_ft]
  let γ : Bool → BitString k → ℝ := fun b x => if b then √2 * vt x else √2 * lam * vf x
  have hγsupp : ∀ b x, γ b x ≠ 0 → g x = b := by
    intro b x hx
    cases b <;> simp only [γ, ↓reduceIte, Bool.false_eq_true] at hx
    · exact by_contra fun hne => by simp [vf, hne] at hx
    · exact by_contra fun hne => by simp [vt, hne] at hx
  have hγnorm : ∀ b, ∑ x, γ b x ^ 2 = 1 := by
    intro b
    cases b <;> simp only [γ, ↓reduceIte, Bool.false_eq_true]
    · calc ∑ x, (√2 * lam * vf x) ^ 2
          = (2 * lam ^ 2) * ∑ x, vf x ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by
                rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        _ = 1 := by
              rw [hlam2, hvf_half]
              ring
    · calc ∑ x, (√2 * vt x) ^ 2
          = 2 * ∑ x, vt x ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (by norm_num)]
        _ = 1 := by
              rw [hvt_half]
              ring
  have hft : ∑ x, ∑ y, γ false x * E x y * γ true y = 1 :=
    bipartite_unit_pair_false_true Γg hlam2 vt vf hmv_ft hvf_half hγsupp
  refine ⟨γ, hγsupp, hγnorm, fun a b => ?_⟩
  cases a <;> cases b
  · exact bipartite_unit_pair_same hg γ hγsupp hγnorm false
  · exact hft
  · rw [Finset.sum_comm, ← hft]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hEsym : E y x = E x y := by
      simp only [E, Matrix.add_apply, Matrix.one_apply, eq_comm, hsym.apply x y]
    rw [hEsym]
    ring
  · exact bipartite_unit_pair_same hg γ hγsupp hγnorm true

/-- Composed adversary matrix `Γ_{f ⋄ g}` built from `Γf` and normalized `Γg` (`‖Γg‖ = 1`) via
`E = 1 + Γg`. -/
private def composeMatrix {m k : ℕ} (g : BooleanFunction k)
    (Γf : Matrix (BitString m) (BitString m) ℝ)
    (Γg : Matrix (BitString k) (BitString k) ℝ) :
    Matrix (BitString (m * k)) (BitString (m * k)) ℝ :=
  let E : Matrix (BitString k) (BitString k) ℝ := 1 + Γg
  Matrix.of fun X Y =>
    Γf (fun i => g (BitString.block X i)) (fun i => g (BitString.block Y i)) *
      ∏ i : Fin m, E (BitString.block X i) (BitString.block Y i)

private theorem composeMatrix_isSymm {m k : ℕ} (g : BooleanFunction k)
    {Γf : Matrix (BitString m) (BitString m) ℝ} (hf : Γf.IsSymm)
    {Γg : Matrix (BitString k) (BitString k) ℝ} (hg : Γg.IsSymm) :
    (composeMatrix g Γf Γg).IsSymm := by
  ext X Y
  simp only [Matrix.transpose_apply, composeMatrix, Matrix.of_apply]
  congr 1
  · exact hf.apply _ _
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.add_apply, Matrix.one_apply, eq_comm]
    congr 1
    exact hg.apply _ _

private theorem composeMatrix_isAdversary {m k : ℕ} {f : BooleanFunction m} {g : BooleanFunction k}
    {Γf : Matrix (BitString m) (BitString m) ℝ}
    (hΓf : IsAdversaryMatrix (fun _ => True) f Γf)
    (Γg : Matrix (BitString k) (BitString k) ℝ) :
    IsAdversaryMatrix (fun _ => True) (f ⋄ g) (composeMatrix g Γf Γg) := by
  intro X Y hne
  simp only [composeMatrix, Matrix.of_apply, ne_eq, mul_eq_zero, not_or] at hne
  exact ⟨trivial, trivial, (hΓf _ _ hne.1).2.2⟩

private theorem sum_prod_gamma_eq_one {m k : ℕ}
    (γ : Bool → BitString k → ℝ) (hγnorm : ∀ b, ∑ x, γ b x ^ 2 = 1) (z : BitString m) :
    ∑ B : Fin m → BitString k, ∏ i : Fin m, γ (z i) (B i) ^ 2 = 1 := by
  rw [(Fintype.prod_sum fun i x => γ (z i) x ^ 2).symm]
  exact Finset.prod_eq_one fun i _ => hγnorm (z i)

private theorem sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  sum_ring

private theorem sum_sum_prod_gamma_pair_eq_one {m k : ℕ}
    (E : Matrix (BitString k) (BitString k) ℝ) (γ : Bool → BitString k → ℝ)
    (hγpair : ∀ a b, ∑ x, ∑ y, γ a x * E x y * γ b y = 1) (z w : BitString m) :
    ∑ BX : Fin m → BitString k, ∑ BY : Fin m → BitString k,
      ∏ i : Fin m, γ (z i) (BX i) * E (BX i) (BY i) * γ (w i) (BY i) = 1 := by
  have hswap :
      (∑ BX : Fin m → BitString k, ∑ BY : Fin m → BitString k,
        ∏ i : Fin m, γ (z i) (BX i) * E (BX i) (BY i) * γ (w i) (BY i)) =
      ∑ P : Fin m → BitString k × BitString k,
        ∏ i : Fin m, γ (z i) (P i).1 * E (P i).1 (P i).2 * γ (w i) (P i).2 := by
    let e : (Fin m → BitString k × BitString k) ≃ (Fin m → BitString k) × (Fin m → BitString k) :=
      { toFun := fun P => (fun i => (P i).1, fun i => (P i).2)
        invFun := fun q i => (q.1 i, q.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp e.symm (fun P : Fin m → BitString k × BitString k =>
      ∏ i : Fin m, γ (z i) (P i).1 * E (P i).1 (P i).2 * γ (w i) (P i).2))
  rw [hswap, (Fintype.prod_sum fun i (p : BitString k × BitString k) =>
    γ (z i) p.1 * E p.1 p.2 * γ (w i) p.2).symm]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact hγpair (z i) (w i)

/-- Tensor-lifted vector on `BitString (m * k)` built from `w : EuclideanSpace ℝ (BitString m)`
and fiber unit vectors `γ`. -/
private noncomputable def liftVec {m k : ℕ} (g : BooleanFunction k) (γ : Bool → BitString k → ℝ)
    (w : EuclideanSpace ℝ (BitString m)) : EuclideanSpace ℝ (BitString (m * k)) :=
  WithLp.toLp 2 fun X =>
    w.ofLp (fun i => g (BitString.block X i)) *
      ∏ i : Fin m, γ (g (BitString.block X i)) (BitString.block X i)

private theorem liftVec_norm_le_one {m k : ℕ} {g : BooleanFunction k}
    (γ : Bool → BitString k → ℝ) (hγsupp : ∀ b x, γ b x ≠ 0 → g x = b)
    (hγnorm : ∀ b, ∑ x, γ b x ^ 2 = 1) (w : EuclideanSpace ℝ (BitString m)) (hw : ‖w‖ ≤ 1) :
    ‖liftVec g γ w‖ ≤ 1 := by
  rw [EuclideanSpace.norm_le_one_iff_sum_sq_le_one] at hw ⊢
  have hsum :
      ∑ X : BitString (m * k), (liftVec g γ w).ofLp X ^ 2 = ∑ z : BitString m, w.ofLp z ^ 2 := by
    rw [← Equiv.sum_comp BitString.blocksEquiv.symm]
    have hfactor :
        ∑ B : Fin m → BitString k, (liftVec g γ w).ofLp (BitString.blocksEquiv.symm B) ^ 2 =
          ∑ z : BitString m, ∑ B : Fin m → BitString k,
            if (fun i => g (B i)) = z then
              w.ofLp z ^ 2 * ∏ i, γ (z i) (B i) ^ 2
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp only [liftVec, BitString.block_blocksEquiv_symm, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, mul_pow, Finset.prod_pow]
    rw [hfactor]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hinner :
        ∑ B : Fin m → BitString k,
            (if (fun i => g (B i)) = z then w.ofLp z ^ 2 * ∏ i, γ (z i) (B i) ^ 2 else 0) =
          w.ofLp z ^ 2 * ∑ B : Fin m → BitString k, ∏ i, γ (z i) (B i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hBz : (fun i => g (B i)) = z
      · simp [hBz]
      · simp only [hBz, ↓reduceIte]
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hBz
        have h0 : γ (z i) (B i) = 0 := by_contra fun hne => hi (hγsupp (z i) (B i) hne)
        have hp0 : ∏ j : Fin m, γ (z j) (B j) ^ 2 = 0 :=
          Finset.prod_eq_zero (mem_univ i) (by simp [h0])
        rw [hp0, mul_zero]
    rw [hinner, sum_prod_gamma_eq_one γ hγnorm z, mul_one]
  exact hsum.le.trans hw

private theorem inner_eq_composeMatrix_liftVec {m k : ℕ} {g : BooleanFunction k}
    (Γf : Matrix (BitString m) (BitString m) ℝ) (Γg : Matrix (BitString k) (BitString k) ℝ)
    (γ : Bool → BitString k → ℝ) (hγsupp : ∀ b x, γ b x ≠ 0 → g x = b)
    (hγpair : ∀ a b, ∑ x, ∑ y, γ a x * (1 + Γg) x y * γ b y = 1)
    (u v : EuclideanSpace ℝ (BitString m)) :
    inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γf v) =
      inner ℝ (liftVec g γ u)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (composeMatrix g Γf Γg) (liftVec g γ v)) := by
  let E : Matrix (BitString k) (BitString k) ℝ := 1 + Γg
  simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, composeMatrix,
    Matrix.of_apply, mul_sum, liftVec]
  rw [← Equiv.sum_comp BitString.blocksEquiv.symm]
  conv_rhs => enter [2, BX]; rw [← Equiv.sum_comp BitString.blocksEquiv.symm]
  simp only [BitString.block_blocksEquiv_symm]
  symm
  have hprod_factor (BX BY : Fin m → BitString k) :
      u.ofLp (fun i => g (BX i)) * (∏ i, γ (g (BX i)) (BX i)) *
        (Γf (fun i => g (BX i)) (fun i => g (BY i)) * (∏ i, E (BX i) (BY i)) *
          (v.ofLp (fun i => g (BY i)) * ∏ i, γ (g (BY i)) (BY i))) =
      ∑ z : BitString m, ∑ w : BitString m,
        u.ofLp z * (Γf z w * v.ofLp w) *
          ∏ i : Fin m, γ (z i) (BX i) * E (BX i) (BY i) * γ (w i) (BY i) := by
    rw [Finset.sum_eq_single (fun i => g (BX i))]
    · rw [Finset.sum_eq_single (fun i => g (BY i))]
      · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring
      · intro w _ hw
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hw.symm
        have h0 : γ (w i) (BY i) = 0 := by_contra fun hne => hi (hγsupp _ _ hne)
        rw [Finset.prod_eq_zero (mem_univ i) (by simp [h0]), mul_zero]
      · simp
    · intro z _ hz
      refine Finset.sum_eq_zero fun w _ => ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hz.symm
      have h0 : γ (z i) (BX i) = 0 := by_contra fun hne => hi (hγsupp _ _ hne)
      rw [Finset.prod_eq_zero (mem_univ i) (by simp [h0]), mul_zero]
    · simp
  calc ∑ BX : Fin m → BitString k, ∑ BY : Fin m → BitString k,
          u.ofLp (fun i => g (BX i)) * (∏ i, γ (g (BX i)) (BX i)) *
            (Γf (fun i => g (BX i)) (fun i => g (BY i)) * (∏ i, E (BX i) (BY i)) *
              (v.ofLp (fun i => g (BY i)) * ∏ i, γ (g (BY i)) (BY i)))
      = ∑ BX : Fin m → BitString k, ∑ BY : Fin m → BitString k,
          ∑ z : BitString m, ∑ w : BitString m,
            u.ofLp z * (Γf z w * v.ofLp w) *
              ∏ i : Fin m, γ (z i) (BX i) * E (BX i) (BY i) * γ (w i) (BY i) :=
        Finset.sum_congr rfl fun BX _ => Finset.sum_congr rfl fun BY _ => hprod_factor BX BY
    _ = ∑ z : BitString m, ∑ w : BitString m,
          u.ofLp z * (Γf z w * v.ofLp w) *
            ∑ BX : Fin m → BitString k, ∑ BY : Fin m → BitString k,
              ∏ i : Fin m, γ (z i) (BX i) * E (BX i) (BY i) * γ (w i) (BY i) := by
        sum_ring
    _ = ∑ z : BitString m, ∑ w : BitString m, u.ofLp z * (Γf z w * v.ofLp w) := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
        rw [sum_sum_prod_gamma_pair_eq_one E γ hγpair z w, mul_one]

private theorem opNorm_le_composeMatrix {m k : ℕ} {g : BooleanFunction k}
    (Γf : Matrix (BitString m) (BitString m) ℝ)
    {Γg : Matrix (BitString k) (BitString k) ℝ} (hsymg : Γg.IsSymm)
    (hΓg : IsAdversaryMatrix (fun _ => True) g Γg)
    (hnormg : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γg‖ = 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γf‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (composeMatrix g Γf Γg)‖ := by
  obtain ⟨γ, hγsupp, hγnorm, hγpair⟩ := exists_bipartite_unit_pair hsymg hΓg hnormg
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner _ (norm_nonneg _) fun u v hu hv => ?_
  rw [inner_eq_composeMatrix_liftVec Γf Γg γ hγsupp hγpair u v]
  exact (le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm _
    (liftVec_norm_le_one γ hγsupp hγnorm u hu) (liftVec_norm_le_one γ hγsupp hγnorm v hv))

/-- Fiber-wise frame projection of `w : EuclideanSpace ℝ (BitString (m * k))` onto outer outputs
`z : BitString m` indexed by spectral modes `S : Fin m → BitString k`. -/
private def blockFrameProj {m k : ℕ} (g : BooleanFunction k)
    (frm : Fin m → BitString k → BitString k → ℝ)
    (w : EuclideanSpace ℝ (BitString (m * k))) (S : Fin m → BitString k) (z : BitString m) : ℝ :=
  ∑ BX : Fin m → BitString k,
    if (fun r => g (BX r)) = z then
      w.ofLp (BitString.blocksEquiv.symm BX) * ∏ r : Fin m, frm r (BX r) (S r)
    else 0

private theorem block_frame_parseval_fiber {m k : ℕ} (g : BooleanFunction k)
    (frm : Fin m → BitString k → BitString k → ℝ)
    (hfrm_orth : ∀ r x x', g x = g x' → ∑ s, frm r x s * frm r x' s = if x = x' then 1 else 0)
    (w : EuclideanSpace ℝ (BitString (m * k))) (z : BitString m) :
    ∑ S : Fin m → BitString k, blockFrameProj g frm w S z ^ 2 =
      ∑ BX : Fin m → BitString k,
        if (fun r => g (BX r)) = z then w.ofLp (BitString.blocksEquiv.symm BX) ^ 2 else 0 := by
  have hS (S : Fin m → BitString k) :
      blockFrameProj g frm w S z ^ 2 =
        ∑ BX : Fin m → BitString k, ∑ BX' : Fin m → BitString k,
          if (fun r => g (BX r)) = z ∧ (fun r => g (BX' r)) = z then
            w.ofLp (BitString.blocksEquiv.symm BX) * w.ofLp (BitString.blocksEquiv.symm BX') *
              ∏ r, frm r (BX r) (S r) * frm r (BX' r) (S r)
          else 0 := by
    simp only [blockFrameProj, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun BX _ => Finset.sum_congr rfl fun BX' _ => ?_
    by_cases h1 : (fun r => g (BX r)) = z <;> by_cases h2 : (fun r => g (BX' r)) = z
    · simp only [h1, h2, and_self, ↓reduceIte, Finset.prod_mul_distrib]
      ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hsq_exp :
      ∑ S : Fin m → BitString k, blockFrameProj g frm w S z ^ 2 =
        ∑ BX : Fin m → BitString k, ∑ BX' : Fin m → BitString k,
          if (fun r => g (BX r)) = z ∧ (fun r => g (BX' r)) = z then
            w.ofLp (BitString.blocksEquiv.symm BX) * w.ofLp (BitString.blocksEquiv.symm BX') *
              ∑ S : Fin m → BitString k, ∏ r, frm r (BX r) (S r) * frm r (BX' r) (S r)
          else 0 := by
    simp_rw [hS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun BX _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun BX' _ => ?_
    by_cases hB : (fun r => g (BX r)) = z ∧ (fun r => g (BX' r)) = z
    · simp [hB, Finset.mul_sum]
    · simp [hB]
  rw [hsq_exp]
  refine Finset.sum_congr rfl fun BX _ => ?_
  by_cases hBX : (fun r => g (BX r)) = z
  · simp only [hBX, ↓reduceIte]
    rw [Finset.sum_eq_single BX]
    · simp only [hBX, and_self, ↓reduceIte]
      rw [(Fintype.prod_sum fun r s => frm r (BX r) s * frm r (BX r) s).symm]
      have h1 : ∏ r : Fin m, ∑ s, frm r (BX r) s * frm r (BX r) s = 1 :=
        Finset.prod_eq_one fun r _ => by
          rw [hfrm_orth r _ _ rfl]
          simp
      rw [h1, mul_one, sq]
    · intro BX' _ hne
      by_cases hBX' : (fun r => g (BX' r)) = z
      · simp only [hBX', and_self, ↓reduceIte]
        rw [(Fintype.prod_sum fun r s => frm r (BX r) s * frm r (BX' r) s).symm]
        obtain ⟨r, hr⟩ := Function.ne_iff.1 hne.symm
        have hgx : g (BX r) = g (BX' r) := by rw [congrFun hBX r, congrFun hBX' r]
        have h0 : ∏ r' : Fin m, ∑ s, frm r' (BX r') s * frm r' (BX' r') s = 0 :=
          Finset.prod_eq_zero (mem_univ r) (by
            rw [hfrm_orth r _ _ hgx]
            simp [hr])
        rw [h0, mul_zero]
      · simp [hBX']
    · simp
  · simp only [hBX, ↓reduceIte]
    exact Finset.sum_eq_zero fun BX' _ => by simp

/-- Parseval identity for block-frame projections on fixed-`g` fibers. -/
private theorem block_frame_parseval {m k : ℕ} (g : BooleanFunction k)
    (frm : Fin m → BitString k → BitString k → ℝ)
    (hfrm_orth : ∀ r x x', g x = g x' → ∑ s, frm r x s * frm r x' s = if x = x' then 1 else 0)
    (w : EuclideanSpace ℝ (BitString (m * k))) (hw : ‖w‖ ≤ 1) :
    ∑ S : Fin m → BitString k, ∑ z : BitString m, blockFrameProj g frm w S z ^ 2 ≤ 1 := by
  have htot :
      ∑ S : Fin m → BitString k, ∑ z : BitString m, blockFrameProj g frm w S z ^ 2 =
        ∑ X : BitString (m * k), w.ofLp X ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [block_frame_parseval_fiber g frm hfrm_orth w]
    rw [Finset.sum_comm]
    have hcoll :
        ∑ BX : Fin m → BitString k, ∑ z : BitString m,
          (if (fun r => g (BX r)) = z then w.ofLp (BitString.blocksEquiv.symm BX) ^ 2 else 0) =
        ∑ BX : Fin m → BitString k, w.ofLp (BitString.blocksEquiv.symm BX) ^ 2 :=
      Finset.sum_congr rfl fun BX _ => by simp
    rw [hcoll]
    exact Equiv.sum_comp BitString.blocksEquiv.symm (fun X => w.ofLp X ^ 2)
  rw [htot]
  exact (EuclideanSpace.norm_le_one_iff_sum_sq_le_one w).1 hw

private theorem composeMatrix_prod_S_expansion {m k : ℕ} (i₀ : Fin m) (j₀ : Fin k)
    (Γg : Matrix (BitString k) (BitString k) ℝ)
    (lamD : BitString k → ℝ) (frm : Fin m → BitString k → BitString k → ℝ)
    (hD : ∀ x y, (Γg.hadamard (diffMatrix j₀)) x y = ∑ s, lamD s * frm i₀ x s * frm i₀ y s)
    (hE : ∀ r, r ≠ i₀ → ∀ x y, (1 + Γg) x y = ∑ s, frm r x s * frm r y s)
    (BX BY : Fin m → BitString k) :
    (Γg.hadamard (diffMatrix j₀)) (BX i₀) (BY i₀) *
        ∏ r ∈ univ.erase i₀, (1 + Γg) (BX r) (BY r) =
      ∑ S : Fin m → BitString k, lamD (S i₀) *
        ∏ r : Fin m, frm r (BX r) (S r) * frm r (BY r) (S r) := by
  have hfactor (r : Fin m) :
      (if r = i₀ then (Γg.hadamard (diffMatrix j₀)) (BX r) (BY r) else (1 + Γg) (BX r) (BY r)) =
        ∑ s : BitString k,
          (if r = i₀ then lamD s else 1) * (frm r (BX r) s * frm r (BY r) s) := by
    by_cases hr : r = i₀
    · subst hr
      simp only [↓reduceIte, hD]
      exact Finset.sum_congr rfl fun s _ => by ring
    · simp only [hr, ↓reduceIte, one_mul, hE r hr]
  have hlhs :
      (Γg.hadamard (diffMatrix j₀)) (BX i₀) (BY i₀) *
          ∏ r ∈ univ.erase i₀, (1 + Γg) (BX r) (BY r) =
        ∏ r : Fin m,
          if r = i₀ then (Γg.hadamard (diffMatrix j₀)) (BX r) (BY r)
          else (1 + Γg) (BX r) (BY r) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i₀)]
    simp only [↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun r hr => by simp [Finset.ne_of_mem_erase hr]
  rw [hlhs]
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.mul_prod_erase univ _ (mem_univ i₀)]
  simp only [↓reduceIte]
  rw [Finset.prod_eq_one (fun r hr => by simp [Finset.ne_of_mem_erase hr]), mul_one]

private theorem composeMatrix_block_expansion {m k : ℕ} {g : BooleanFunction k} (i₀ : Fin m)
    (j₀ : Fin k) (Γf : Matrix (BitString m) (BitString m) ℝ)
    {Γg : Matrix (BitString k) (BitString k) ℝ}
    (hΓg : IsAdversaryMatrix (fun _ => True) g Γg)
    (lamD : BitString k → ℝ) (frm : Fin m → BitString k → BitString k → ℝ)
    (hD : ∀ x y, (Γg.hadamard (diffMatrix j₀)) x y = ∑ s, lamD s * frm i₀ x s * frm i₀ y s)
    (hE : ∀ r, r ≠ i₀ → ∀ x y, (1 + Γg) x y = ∑ s, frm r x s * frm r y s)
    (BX BY : Fin m → BitString k) :
    Γf (fun r => g (BX r)) (fun r => g (BY r)) * (∏ r : Fin m, (1 + Γg) (BX r) (BY r)) *
        diffMatrix j₀ (BX i₀) (BY i₀) =
      ∑ S : Fin m → BitString k, lamD (S i₀) *
        (Γf.hadamard (diffMatrix i₀)) (fun r => g (BX r)) (fun r => g (BY r)) *
        ∏ r : Fin m, frm r (BX r) (S r) * frm r (BY r) (S r) := by
  have hprod_split :
      (∏ r : Fin m, (1 + Γg) (BX r) (BY r)) * diffMatrix j₀ (BX i₀) (BY i₀) =
        (Γg.hadamard (diffMatrix j₀)) (BX i₀) (BY i₀) *
          ∏ r ∈ univ.erase i₀, (1 + Γg) (BX r) (BY r) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i₀)]
    have hi₀ :
        (1 + Γg) (BX i₀) (BY i₀) * diffMatrix j₀ (BX i₀) (BY i₀) =
          (Γg.hadamard (diffMatrix j₀)) (BX i₀) (BY i₀) := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.hadamard_apply, diffMatrix_apply]
      by_cases hxy : BX i₀ = BY i₀ <;> simp [hxy]
    calc ((1 + Γg) (BX i₀) (BY i₀) * ∏ r ∈ univ.erase i₀, (1 + Γg) (BX r) (BY r)) *
            diffMatrix j₀ (BX i₀) (BY i₀)
        = ((1 + Γg) (BX i₀) (BY i₀) * diffMatrix j₀ (BX i₀) (BY i₀)) *
            ∏ r ∈ univ.erase i₀, (1 + Γg) (BX r) (BY r) := by ring
      _ = (Γg.hadamard (diffMatrix j₀)) (BX i₀) (BY i₀) *
            ∏ r ∈ univ.erase i₀, (1 + Γg) (BX r) (BY r) := by rw [hi₀]
  have hmask_i₀ :
      Γf (fun r => g (BX r)) (fun r => g (BY r)) *
          (Γg.hadamard (diffMatrix j₀)) (BX i₀) (BY i₀) =
        (Γf.hadamard (diffMatrix i₀)) (fun r => g (BX r)) (fun r => g (BY r)) *
          (Γg.hadamard (diffMatrix j₀)) (BX i₀) (BY i₀) := by
    simp only [Matrix.hadamard_apply, diffMatrix_apply]
    by_cases hneq : g (BX i₀) ≠ g (BY i₀)
    · simp [hneq]
    · push Not at hneq
      have h0 : Γg (BX i₀) (BY i₀) = 0 := by_contra fun h => (hΓg _ _ h).2.2 hneq
      simp [h0]
  calc Γf (fun r => g (BX r)) (fun r => g (BY r)) * (∏ r, (1 + Γg) (BX r) (BY r)) *
          diffMatrix j₀ (BX i₀) (BY i₀)
      = Γf (fun r => g (BX r)) (fun r => g (BY r)) *
          ((Γg.hadamard (diffMatrix j₀)) (BX i₀) (BY i₀) *
            ∏ r ∈ univ.erase i₀, (1 + Γg) (BX r) (BY r)) := by
          rw [← hprod_split]
          ring
    _ = (Γf.hadamard (diffMatrix i₀)) (fun r => g (BX r)) (fun r => g (BY r)) *
          ((Γg.hadamard (diffMatrix j₀)) (BX i₀) (BY i₀) *
            ∏ r ∈ univ.erase i₀, (1 + Γg) (BX r) (BY r)) := by
          rw [← mul_assoc, hmask_i₀, mul_assoc]
    _ = (Γf.hadamard (diffMatrix i₀)) (fun r => g (BX r)) (fun r => g (BY r)) *
          ∑ S : Fin m → BitString k, lamD (S i₀) *
            ∏ r, frm r (BX r) (S r) * frm r (BY r) (S r) := by
          rw [composeMatrix_prod_S_expansion i₀ j₀ Γg lamD frm hD hE BX BY]
    _ = ∑ S : Fin m → BitString k, lamD (S i₀) *
          (Γf.hadamard (diffMatrix i₀)) (fun r => g (BX r)) (fun r => g (BY r)) *
          ∏ r, frm r (BX r) (S r) * frm r (BY r) (S r) := by
          sum_ring

private theorem composeMatrix_regroup_fibers {m k : ℕ} (g : BooleanFunction k) (i₀ : Fin m)
    (Γf : Matrix (BitString m) (BitString m) ℝ)
    (frm : Fin m → BitString k → BitString k → ℝ)
    (u v : EuclideanSpace ℝ (BitString (m * k))) (S : Fin m → BitString k) :
    ∑ BX : Fin m → BitString k, ∑ BY : Fin m → BitString k,
        (u.ofLp (BitString.blocksEquiv.symm BX) * ∏ r, frm r (BX r) (S r)) *
          (Γf.hadamard (diffMatrix i₀)) (fun r => g (BX r)) (fun r => g (BY r)) *
          (v.ofLp (BitString.blocksEquiv.symm BY) * ∏ r, frm r (BY r) (S r)) =
      ∑ z : BitString m, ∑ w : BitString m,
        blockFrameProj g frm u S z * (Γf.hadamard (diffMatrix i₀)) z w *
          blockFrameProj g frm v S w := by
  symm
  have hzw (z w : BitString m) :
      blockFrameProj g frm u S z * (Γf.hadamard (diffMatrix i₀)) z w *
          blockFrameProj g frm v S w =
        ∑ BX : Fin m → BitString k, ∑ BY : Fin m → BitString k,
          if (fun r => g (BX r)) = z ∧ (fun r => g (BY r)) = w then
            (u.ofLp (BitString.blocksEquiv.symm BX) * ∏ r, frm r (BX r) (S r)) *
              (Γf.hadamard (diffMatrix i₀)) z w *
              (v.ofLp (BitString.blocksEquiv.symm BY) * ∏ r, frm r (BY r) (S r))
          else 0 := by
    dsimp only [blockFrameProj]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun BX _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun BY _ => ?_
    by_cases h1 : (fun r => g (BX r)) = z <;> by_cases h2 : (fun r => g (BY r)) = w
    · simp only [h1, h2, and_self, ↓reduceIte]
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]
    · simp only [h1, h2, and_self, ↓reduceIte, zero_mul]
  simp_rw [hzw]
  rw [sum4_swap]
  refine Finset.sum_congr rfl fun BX _ => Finset.sum_congr rfl fun BY _ => ?_
  rw [Finset.sum_eq_single (fun r => g (BX r))]
  · rw [Finset.sum_eq_single (fun r => g (BY r))]
    · simp
    · intro w _ hw
      simp [hw.symm]
    · simp
  · intro z _ hz
    exact Finset.sum_eq_zero fun w _ => by simp [hz.symm]
  · simp

private theorem composeMatrix_inner_expansion {m k : ℕ} {g : BooleanFunction k} (p : Fin (m * k))
    (Γf : Matrix (BitString m) (BitString m) ℝ) {Γg : Matrix (BitString k) (BitString k) ℝ}
    (hΓg : IsAdversaryMatrix (fun _ => True) g Γg)
    (lamD : BitString k → ℝ) (frm : Fin m → BitString k → BitString k → ℝ)
    (hD : ∀ x y, (Γg.hadamard (diffMatrix (finProdFinEquiv.symm p).2)) x y =
      ∑ s, lamD s * frm (finProdFinEquiv.symm p).1 x s * frm (finProdFinEquiv.symm p).1 y s)
    (hE : ∀ r, r ≠ (finProdFinEquiv.symm p).1 → ∀ x y,
      (1 + Γg) x y = ∑ s, frm r x s * frm r y s)
    (u v : EuclideanSpace ℝ (BitString (m * k))) :
    let i₀ : Fin m := (finProdFinEquiv.symm p).1
    inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((composeMatrix g Γf Γg).hadamard (diffMatrix p)) v) =
      ∑ S : Fin m → BitString k, lamD (S i₀) *
        ∑ z : BitString m, ∑ w : BitString m,
          blockFrameProj g frm u S z * (Γf.hadamard (diffMatrix i₀)) z w *
            blockFrameProj g frm v S w := by
  let i₀ : Fin m := (finProdFinEquiv.symm p).1
  let j₀ : Fin k := (finProdFinEquiv.symm p).2
  have hp_eq : p = finProdFinEquiv (i₀, j₀) := (Equiv.apply_symm_apply finProdFinEquiv p).symm
  have hdiff_p (BX BY : Fin m → BitString k) :
      diffMatrix p (BitString.blocksEquiv.symm BX) (BitString.blocksEquiv.symm BY) =
        diffMatrix j₀ (BX i₀) (BY i₀) := by
    simp only [diffMatrix_apply, hp_eq, ← BitString.block_apply, BitString.block_blocksEquiv_symm]
  have hstep1 :
      inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((composeMatrix g Γf Γg).hadamard (diffMatrix p)) v) =
        ∑ S : Fin m → BitString k, lamD (S i₀) *
          ∑ BX : Fin m → BitString k, ∑ BY : Fin m → BitString k,
            (u.ofLp (BitString.blocksEquiv.symm BX) * ∏ r, frm r (BX r) (S r)) *
              (Γf.hadamard (diffMatrix i₀)) (fun r => g (BX r)) (fun r => g (BY r)) *
              (v.ofLp (BitString.blocksEquiv.symm BY) * ∏ r, frm r (BY r) (S r)) := by
    conv_lhs =>
      simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Matrix.hadamard_apply,
        composeMatrix, Matrix.of_apply, mul_sum]
    rw [← Equiv.sum_comp BitString.blocksEquiv.symm]
    conv_lhs => enter [2, BX]; rw [← Equiv.sum_comp BitString.blocksEquiv.symm]
    simp only [BitString.block_blocksEquiv_symm]
    have hterm (BX BY : Fin m → BitString k) :
        u.ofLp (BitString.blocksEquiv.symm BX) *
          (Γf (fun r => g (BX r)) (fun r => g (BY r)) * (∏ r, (1 + Γg) (BX r) (BY r)) *
            diffMatrix p (BitString.blocksEquiv.symm BX) (BitString.blocksEquiv.symm BY) *
            v.ofLp (BitString.blocksEquiv.symm BY)) =
        ∑ S : Fin m → BitString k, lamD (S i₀) *
          ((u.ofLp (BitString.blocksEquiv.symm BX) * ∏ r, frm r (BX r) (S r)) *
            (Γf.hadamard (diffMatrix i₀)) (fun r => g (BX r)) (fun r => g (BY r)) *
            (v.ofLp (BitString.blocksEquiv.symm BY) * ∏ r, frm r (BY r) (S r))) := by
      rw [hdiff_p]
      calc u.ofLp (BitString.blocksEquiv.symm BX) *
            (Γf (fun r => g (BX r)) (fun r => g (BY r)) * (∏ r, (1 + Γg) (BX r) (BY r)) *
              diffMatrix j₀ (BX i₀) (BY i₀) * v.ofLp (BitString.blocksEquiv.symm BY))
          = u.ofLp (BitString.blocksEquiv.symm BX) * v.ofLp (BitString.blocksEquiv.symm BY) *
              (Γf (fun r => g (BX r)) (fun r => g (BY r)) * (∏ r, (1 + Γg) (BX r) (BY r)) *
                diffMatrix j₀ (BX i₀) (BY i₀)) := by ring
        _ = u.ofLp (BitString.blocksEquiv.symm BX) * v.ofLp (BitString.blocksEquiv.symm BY) *
              ∑ S : Fin m → BitString k, lamD (S i₀) *
                (Γf.hadamard (diffMatrix i₀)) (fun r => g (BX r)) (fun r => g (BY r)) *
                ∏ r, frm r (BX r) (S r) * frm r (BY r) (S r) := by
              rw [composeMatrix_block_expansion i₀ j₀ Γf hΓg lamD frm hD hE BX BY]
        _ = _ := by sum_ring [Finset.prod_mul_distrib]
    simp_rw [hterm]
    sum_ring
  rw [hstep1]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [composeMatrix_regroup_fibers g i₀ Γf frm u v S]

private theorem composeMatrix_hadamard_term_le {m k : ℕ} (g : BooleanFunction k) (i₀ : Fin m)
    (j₀ : Fin k) (Γf : Matrix (BitString m) (BitString m) ℝ)
    (Γg : Matrix (BitString k) (BitString k) ℝ) (lamD : BitString k → ℝ)
    (hlamD : ∀ s, |lamD s| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γg.hadamard (diffMatrix j₀))‖)
    (frm : Fin m → BitString k → BitString k → ℝ)
    (u v : EuclideanSpace ℝ (BitString (m * k))) (S : Fin m → BitString k) :
    lamD (S i₀) * ∑ z : BitString m, ∑ w : BitString m,
        blockFrameProj g frm u S z * (Γf.hadamard (diffMatrix i₀)) z w *
          blockFrameProj g frm v S w ≤
      (maxDiffNorm Γf * maxDiffNorm Γg) *
        (√(∑ z, blockFrameProj g frm u S z ^ 2) * √(∑ w, blockFrameProj g frm v S w ^ 2)) := by
  have hlam_le : |lamD (S i₀)| ≤ maxDiffNorm Γg :=
    (hlamD (S i₀)).trans (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γg j₀)
  have hbilin :
      |∑ z : BitString m, ∑ w : BitString m,
        blockFrameProj g frm u S z * (Γf.hadamard (diffMatrix i₀)) z w *
          blockFrameProj g frm v S w| ≤
      maxDiffNorm Γf * √(∑ z, blockFrameProj g frm u S z ^ 2) *
        √(∑ w, blockFrameProj g frm v S w ^ 2) := by
    have h1 := Matrix.abs_sum_mul_le_l2_opNorm (Γf.hadamard (diffMatrix i₀))
      (blockFrameProj g frm u S) (blockFrameProj g frm v S)
    rw [← Matrix.l2_opNorm_toEuclideanCLM] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γf i₀) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  calc lamD (S i₀) * ∑ z, ∑ w,
          blockFrameProj g frm u S z * (Γf.hadamard (diffMatrix i₀)) z w *
            blockFrameProj g frm v S w
      ≤ |lamD (S i₀)| * |∑ z, ∑ w,
          blockFrameProj g frm u S z * (Γf.hadamard (diffMatrix i₀)) z w *
            blockFrameProj g frm v S w| :=
        (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ maxDiffNorm Γg * (maxDiffNorm Γf * √(∑ z, blockFrameProj g frm u S z ^ 2) *
          √(∑ w, blockFrameProj g frm v S w ^ 2)) :=
        mul_le_mul hlam_le hbilin (abs_nonneg _) (maxDiffNorm_nonneg _)
    _ = (maxDiffNorm Γf * maxDiffNorm Γg) *
          (√(∑ z, blockFrameProj g frm u S z ^ 2) * √(∑ w, blockFrameProj g frm v S w ^ 2)) := by
        ring

private theorem exists_one_add_symm_gram {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hsym : A.IsSymm) (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ = 1) :
    ∃ w : κ → κ → ℝ, ∀ x y, (1 + A) x y = ∑ s, w x s * w y s := by
  have hH : A.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hpsd : (1 + A).PosSemidef := by
    open scoped MatrixOrder in
    have hle : (-1 : ℝ) • (1 : Matrix κ κ ℝ) ≤ A :=
      hH.smul_one_le_iff_le_eigenvalues.mpr fun s =>
        (abs_le.mp ((Cslib.ForMathlib.Matrix.IsHermitian.abs_eigenvalues_le_opNorm hH s).trans_eq
          hnorm)).1
    simpa only [neg_smul, one_smul, sub_neg_eq_add, add_comm] using Matrix.le_iff.mp hle
  obtain ⟨w, hw⟩ := hpsd.exists_gram_vectors (Equiv.refl κ)
  refine ⟨fun x s => (w x).ofLp s, fun x y => ?_⟩
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    mul_comm] using (hw x y).symm

/-- Coordinate-mask operator-norm bound for `composeMatrix`:
`‖Γ_{f ⋄ g} ∘ D_{(i, j)}‖ ≤ maxDiffNorm Γf · maxDiffNorm Γg`. -/
private theorem opNorm_composeMatrix_hadamard_le {m k : ℕ}
    {g : BooleanFunction k} {Γf : Matrix (BitString m) (BitString m) ℝ}
    {Γg : Matrix (BitString k) (BitString k) ℝ} (hsymg : Γg.IsSymm)
    (hΓg : IsAdversaryMatrix (fun _ => True) g Γg)
    (hnormg : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γg‖ = 1) (p : Fin (m * k)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((composeMatrix g Γf Γg).hadamard (diffMatrix p))‖ ≤
      maxDiffNorm Γf * maxDiffNorm Γg := by
  let i₀ : Fin m := (finProdFinEquiv.symm p).1
  let j₀ : Fin k := (finProdFinEquiv.symm p).2
  obtain ⟨wE, hE_eq⟩ := exists_one_add_symm_gram hsymg hnormg
  have hHD : (Γg.hadamard (diffMatrix j₀)).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.hadamard_apply, diffMatrix_apply,
      ne_comm]
    rw [hsymg.apply x y]
  let UD : Matrix (BitString k) (BitString k) ℝ := hHD.eigenvectorUnitary
  let frm (r : Fin m) (x s : BitString k) : ℝ := if r = i₀ then UD x s else wE x s
  have hfrm_orth (r : Fin m) (x x' : BitString k) (hgx : g x = g x') :
      ∑ s, frm r x s * frm r x' s = if x = x' then 1 else 0 := by
    by_cases hr : r = i₀
    · simp only [frm, hr, ↓reduceIte]
      have hU := Cslib.ForMathlib.Matrix.IsHermitian.eigenvectorUnitary_mul_transpose_self hHD
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun hU x) x'
    · simp only [frm, hr, ↓reduceIte, ← hE_eq, Matrix.add_apply, Matrix.one_apply]
      have h0 : Γg x x' = 0 := by_contra fun hne => (hΓg x x' hne).2.2 hgx
      simp [h0]
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner _
    (mul_nonneg (maxDiffNorm_nonneg Γf) (maxDiffNorm_nonneg Γg)) fun u v hu hv => ?_
  have hpu := block_frame_parseval g frm hfrm_orth u hu
  have hpv := block_frame_parseval g frm hfrm_orth v hv
  have hspec := Cslib.ForMathlib.Matrix.IsHermitian.eq_mul_diagonal_mul_transpose hHD
  rw [composeMatrix_inner_expansion p Γf hΓg hHD.eigenvalues frm
    (fun x y => by
      have h := congrFun (congrFun hspec x) y
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      simpa only [frm, i₀, j₀, UD, ↓reduceIte, mul_comm (hHD.eigenvalues _)] using h)
    (fun r hr x y => by simpa only [frm, i₀, hr, ↓reduceIte] using hE_eq x y) u v]
  calc ∑ S : Fin m → BitString k, hHD.eigenvalues (S i₀) * ∑ z, ∑ w,
          blockFrameProj g frm u S z * (Γf.hadamard (diffMatrix i₀)) z w *
            blockFrameProj g frm v S w
      ≤ ∑ S : Fin m → BitString k, (maxDiffNorm Γf * maxDiffNorm Γg) *
          (√(∑ z, blockFrameProj g frm u S z ^ 2) * √(∑ w, blockFrameProj g frm v S w ^ 2)) :=
        Finset.sum_le_sum fun S _ =>
          composeMatrix_hadamard_term_le g i₀ j₀ Γf Γg hHD.eigenvalues
            (Cslib.ForMathlib.Matrix.IsHermitian.abs_eigenvalues_le_opNorm hHD) frm u v S
    _ = (maxDiffNorm Γf * maxDiffNorm Γg) * ∑ S : Fin m → BitString k,
          √(∑ z, blockFrameProj g frm u S z ^ 2) * √(∑ w, blockFrameProj g frm v S w ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (maxDiffNorm Γf * maxDiffNorm Γg) *
          (√(∑ S, ∑ z, blockFrameProj g frm u S z ^ 2) *
            √(∑ S, ∑ w, blockFrameProj g frm v S w ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.sum_sqrt_mul_sqrt_le univ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (mul_nonneg (maxDiffNorm_nonneg _) (maxDiffNorm_nonneg _))
    _ ≤ (maxDiffNorm Γf * maxDiffNorm Γg) * (√1 * √1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hpu) (Real.sqrt_le_sqrt hpv)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg (maxDiffNorm_nonneg _) (maxDiffNorm_nonneg _))
    _ = maxDiffNorm Γf * maxDiffNorm Γg := by simp

private theorem maxDiffNorm_smul_pos {k : ℕ} {c : ℝ} (hcpos : 0 < c)
    (Γ : Matrix (BitString k) (BitString k) ℝ) :
    maxDiffNorm (c • Γ) = c * maxDiffNorm Γ := by
  refine le_antisymm ?_ ?_
  · rw [maxDiffNorm_le_iff (mul_nonneg hcpos.le (maxDiffNorm_nonneg _))]
    intro j
    have hhad : (c • Γ).hadamard (diffMatrix j) = c • (Γ.hadamard (diffMatrix j)) := by
      ext x y
      simp [Matrix.hadamard_apply]
    rw [hhad, map_smul, norm_smul, Real.norm_of_nonneg hcpos.le]
    exact mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ j) hcpos.le
  · have hle : maxDiffNorm Γ ≤ c⁻¹ * maxDiffNorm (c • Γ) := by
      rw [maxDiffNorm_le_iff (mul_nonneg (inv_nonneg.2 hcpos.le) (maxDiffNorm_nonneg _))]
      intro j
      have hhad : Γ.hadamard (diffMatrix j) = c⁻¹ • ((c • Γ).hadamard (diffMatrix j)) := by
        ext x y
        simp [Matrix.hadamard_apply, inv_mul_cancel_left₀ hcpos.ne']
      rw [hhad, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcpos.le)]
      exact mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_hadamard_le_maxDiffNorm (c • Γ) j)
        (inv_nonneg.2 hcpos.le)
    calc c * maxDiffNorm Γ
        ≤ c * (c⁻¹ * maxDiffNorm (c • Γ)) := mul_le_mul_of_nonneg_left hle hcpos.le
      _ = maxDiffNorm (c • Γ) := by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

private theorem compose_ratio_le_generalAdversary {m k : ℕ} {f : BooleanFunction m}
    {g : BooleanFunction k}
    {Γf : Matrix (BitString m) (BitString m) ℝ} {Γg : Matrix (BitString k) (BitString k) ℝ}
    (hsymf : Γf.IsSymm) (hΓf : IsAdversaryMatrix (fun _ => True) f Γf)
    (hsymg : Γg.IsSymm) (hΓg : IsAdversaryMatrix (fun _ => True) g Γg) :
    (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γf‖ / maxDiffNorm Γf) *
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γg‖ / maxDiffNorm Γg) ≤
      generalAdversary (fun _ => True) (f ⋄ g) := by
  have hfg0 : 0 ≤ generalAdversary (fun _ => True) (f ⋄ g) := generalAdversary_nonneg _ _
  rcases (maxDiffNorm_nonneg Γf).eq_or_lt with hmf0 | hmfpos
  · simp [← hmf0, hfg0]
  rcases (maxDiffNorm_nonneg Γg).eq_or_lt with hmg0 | hmgpos
  · simp [← hmg0, hfg0]
  rcases (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) Γg)).eq_or_lt with hng0 | hngpos
  · simp [← hng0, hfg0]
  let c : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γg‖⁻¹
  have hcpos : 0 < c := inv_pos.2 hngpos
  let Γg' : Matrix (BitString k) (BitString k) ℝ := c • Γg
  have hsymg' : Γg'.IsSymm := by
    ext x y
    simp only [Γg', Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsymg.apply x y]
  have hΓg' : IsAdversaryMatrix (fun _ => True) g Γg' := fun x y hne =>
    hΓg x y fun h0 => hne (by simp [Γg', h0])
  have hnormg' : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γg'‖ = 1 := by
    simp only [Γg', map_smul, norm_smul, Real.norm_of_nonneg hcpos.le, c,
      inv_mul_cancel₀ hngpos.ne']
  let Γcomp := composeMatrix g Γf Γg'
  have hsymc : Γcomp.IsSymm := composeMatrix_isSymm g hsymf hsymg'
  have hΓc : IsAdversaryMatrix (fun _ => True) (f ⋄ g) Γcomp := composeMatrix_isAdversary hΓf Γg'
  have hnormc : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γf‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γcomp‖ :=
    opNorm_le_composeMatrix Γf hsymg' hΓg' hnormg'
  have hmdc : maxDiffNorm Γcomp ≤ maxDiffNorm Γf * maxDiffNorm Γg' :=
    (maxDiffNorm_le_iff (mul_nonneg (maxDiffNorm_nonneg _) (maxDiffNorm_nonneg _))).2
      (opNorm_composeMatrix_hadamard_le hsymg' hΓg' hnormg')
  have hdiv_eq :
      (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γf‖ / maxDiffNorm Γf) *
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γg‖ / maxDiffNorm Γg) =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γf‖ / (maxDiffNorm Γf * maxDiffNorm Γg') := by
    rw [maxDiffNorm_smul_pos hcpos Γg]
    have hne1 : maxDiffNorm Γf ≠ 0 := hmfpos.ne'
    have hne2 : maxDiffNorm Γg ≠ 0 := hmgpos.ne'
    have hne3 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γg‖ ≠ 0 := hngpos.ne'
    dsimp only [c]
    field_simp [hne1, hne2, hne3]
  rw [hdiv_eq]
  rcases (maxDiffNorm_nonneg Γcomp).eq_or_lt with hmc0 | hmcpos
  · have h0 : Γcomp = 0 := eq_zero_of_maxDiffNorm_eq_zero hΓc hmc0.symm
    have hf0' : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γf‖ = 0 :=
      le_antisymm (hnormc.trans (by simp [h0])) (norm_nonneg _)
    simp [hf0', hfg0]
  · calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γf‖ / (maxDiffNorm Γf * maxDiffNorm Γg')
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γcomp‖ / maxDiffNorm Γcomp :=
          div_le_div₀ (norm_nonneg _) hnormc hmcpos hmdc
      _ ≤ generalAdversary (fun _ => True) (f ⋄ g) := le_generalAdversary hsymc hΓc

/-- **Multiplicative composition lower bound for the negative-weight adversary bound**
([HoyerLeeSpalek2007], Theorem 13, specialized to uniform unit costs and identical inner function
`g`): for all total Boolean functions `f` on `m` bits and `g` on `k` bits,
`ADV±(f) · ADV±(g) ≤ ADV±(f ⋄ g)`. -/
theorem generalAdversary_mul_le_blockCompose {m k : ℕ} (f : BooleanFunction m)
    (g : BooleanFunction k) :
    generalAdversary (fun _ => True) f * generalAdversary (fun _ => True) g ≤
      generalAdversary (fun _ => True) (f ⋄ g) := by
  have hfg0 : 0 ≤ generalAdversary (fun _ => True) (f ⋄ g) := generalAdversary_nonneg _ _
  rcases (generalAdversary_nonneg (fun _ => True) f).eq_or_lt with hfeq | hfpos
  · simp [← hfeq, hfg0]
  rcases (generalAdversary_nonneg (fun _ => True) g).eq_or_lt with hgeq | _hgpos
  · simp [← hgeq, hfg0]
  have h1 : ∀ Γg : Matrix (BitString k) (BitString k) ℝ,
      Γg.IsSymm → IsAdversaryMatrix (fun _ => True) g Γg →
      generalAdversary (fun _ => True) f *
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γg‖ / maxDiffNorm Γg) ≤
        generalAdversary (fun _ => True) (f ⋄ g) := by
    intro Γg hsymg hΓg
    rcases (div_nonneg (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) Γg))
      (maxDiffNorm_nonneg Γg)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact hfg0
    · rw [← le_div_iff₀ hpos, generalAdversary_le_iff (div_nonneg hfg0 hpos.le)]
      intro Γf hsymf hΓf
      rcases (maxDiffNorm_nonneg Γf).eq_or_lt with hmf0 | hmfpos
      · rw [eq_zero_of_maxDiffNorm_eq_zero hΓf hmf0.symm, map_zero, norm_zero]
        exact mul_nonneg (div_nonneg hfg0 hpos.le) (maxDiffNorm_nonneg _)
      · rw [← div_le_iff₀ hmfpos, le_div_iff₀ hpos]
        exact compose_ratio_le_generalAdversary hsymf hΓf hsymg hΓg
  rw [mul_comm, ← le_div_iff₀ hfpos, generalAdversary_le_iff (div_nonneg hfg0 hfpos.le)]
  intro Γg hsymg hΓg
  rcases (maxDiffNorm_nonneg Γg).eq_or_lt with hmg0 | hmgpos
  · rw [eq_zero_of_maxDiffNorm_eq_zero hΓg hmg0.symm, map_zero, norm_zero]
    exact mul_nonneg (div_nonneg hfg0 hfpos.le) (maxDiffNorm_nonneg _)
  · rw [← div_le_iff₀ hmgpos, le_div_iff₀ hfpos, mul_comm]
    exact h1 Γg hsymg hΓg

end BlockComposition

section ParityApplication

/-- Hypercube adjacency matrix on `BitString n`: entry `(x, y)` is `1` iff `hammingDist x y = 1`. -/
private def parityAdversaryMatrix (n : ℕ) : Matrix (BitString n) (BitString n) ℝ :=
  Matrix.of fun x y => if hammingDist x y = 1 then 1 else 0

private theorem parityAdversaryMatrix_isSymm (n : ℕ) : (parityAdversaryMatrix n).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, parityAdversaryMatrix, Matrix.of_apply, hammingDist_comm]

private theorem parityAdversaryMatrix_isAdversary (n : ℕ) :
    IsAdversaryMatrix (fun _ => True) (parity n) (parityAdversaryMatrix n) := by
  intro x y hne
  simp only [parityAdversaryMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, Classical.not_not] at hne
  obtain ⟨i, hi, _⟩ := hammingDist_eq_one_iff.1 hne
  have hxy : y = Function.update x i (!x i) :=
    (update_not_eq_of_hammingDist_le_one hne.le hi).symm
  refine ⟨trivial, trivial, ?_⟩
  rw [hxy, parity_update_not]
  cases parity n x <;> decide

private theorem parityAdversaryMatrix_opNorm_ge (n : ℕ) :
    (n : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (parityAdversaryMatrix n)‖ := by
  let Γ := parityAdversaryMatrix n
  have hcard_pos : (0 : ℝ) < (Fintype.card (BitString n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := BitString n)
  let u : EuclideanSpace ℝ (BitString n) :=
    WithLp.toLp 2 fun _ => (√(Fintype.card (BitString n) : ℝ))⁻¹
  have hu : ‖u‖ ≤ 1 := by
    rw [EuclideanSpace.norm_le_one_iff_sum_sq_le_one]
    simp only [u, inv_pow, Real.sq_sqrt hcard_pos.le, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne', le_refl]
  have hrow_sum (x : BitString n) : ∑ y : BitString n, Γ x y = (n : ℝ) := by
    have hfilt :
        (Finset.univ.filter fun y : BitString n => hammingDist x y = 1) =
          Finset.univ.image (fun i : Fin n => Function.update x i (!x i)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1
        obtain ⟨i, hi, _⟩ := hammingDist_eq_one_iff.1 h1
        exact ⟨i, update_not_eq_of_hammingDist_le_one h1.le hi⟩
      · rintro ⟨i, rfl⟩
        exact hammingDist_update_of_ne (by cases x i <;> decide)
    simp only [Γ, parityAdversaryMatrix, Matrix.of_apply, Finset.sum_boole, hfilt]
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ heq
      by_contra hne
      have h1 := congrFun heq i₁
      simp only [Function.update_self, Function.update_of_ne hne] at h1
      cases hx : x i₁ <;> simp [hx] at h1
  have hinner : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ u) = (n : ℝ) := by
    simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, u]
    have h1 (x : BitString n) :
        ∑ y : BitString n, Γ x y * (√(Fintype.card (BitString n) : ℝ))⁻¹ =
          (n : ℝ) * (√(Fintype.card (BitString n) : ℝ))⁻¹ := by
      rw [← Finset.sum_mul, hrow_sum]
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsq : (√(Fintype.card (BitString n) : ℝ))⁻¹ * (√(Fintype.card (BitString n) : ℝ))⁻¹ =
        (Fintype.card (BitString n) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hcard_pos.le]
    calc (Fintype.card (BitString n) : ℝ) *
          ((√(Fintype.card (BitString n) : ℝ))⁻¹ *
            ((n : ℝ) * (√(Fintype.card (BitString n) : ℝ))⁻¹))
        = (n : ℝ) * ((Fintype.card (BitString n) : ℝ) *
            ((√(Fintype.card (BitString n) : ℝ))⁻¹ *
              (√(Fintype.card (BitString n) : ℝ))⁻¹)) := by ring
      _ = (n : ℝ) := by rw [hsq, mul_inv_cancel₀ hcard_pos.ne', mul_one]
  rw [← hinner]
  exact (le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm Γ hu hu)

private theorem parityAdversaryMatrix_maxDiffNorm_le (n : ℕ) :
    maxDiffNorm (parityAdversaryMatrix n) ≤ 1 := by
  let Γ := parityAdversaryMatrix n
  rw [maxDiffNorm_le_iff zero_le_one]
  intro i
  have hentry (x y : BitString n) :
      (Γ.hadamard (diffMatrix i)) x y = if y = Function.update x i (!x i) then 1 else 0 := by
    simp only [Γ, parityAdversaryMatrix, Matrix.hadamard_apply, Matrix.of_apply, diffMatrix_apply]
    by_cases hy : y = Function.update x i (!x i)
    · subst hy
      have hne : x i ≠ !x i := by cases x i <;> decide
      simp [hammingDist_update_of_ne hne, hne]
    · simp only [hy, ↓reduceIte]
      by_cases h1 : hammingDist x y = 1
      · by_cases hxi : x i ≠ y i
        · exact absurd (update_not_eq_of_hammingDist_le_one h1.le hxi).symm hy
        · simp [h1, hxi]
      · simp [h1]
  have hrow (x : BitString n) : ∑ y : BitString n, |(Γ.hadamard (diffMatrix i)) x y| ≤ 1 := by
    simp_rw [hentry]
    simp [abs_ite]
  have hcol (y : BitString n) : ∑ x : BitString n, |(Γ.hadamard (diffMatrix i)) x y| ≤ 1 := by
    have hsymi (x : BitString n) : (Γ.hadamard (diffMatrix i)) x y =
        if x = Function.update y i (!y i) then 1 else 0 := by
      rw [hentry]
      have heqv : (y = Function.update x i (!x i)) ↔ (x = Function.update y i (!y i)) := by
        constructor <;> (
          rintro rfl
          funext j
          by_cases hj : j = i <;> simp [Function.update, hj])
      simp [heqv]
    simp_rw [hsymi]
    simp [abs_ite]
  exact (Matrix.opNorm_toEuclideanCLM_le_sqrt _ zero_le_one zero_le_one hrow hcol).trans_eq
    (by norm_num)

private theorem parity_le_generalAdversary (n : ℕ) :
    (n : ℝ) ≤ generalAdversary (fun _ => True) (parity n) := by
  let Γ := parityAdversaryMatrix n
  have hsym := parityAdversaryMatrix_isSymm n
  have hΓ := parityAdversaryMatrix_isAdversary n
  have hnorm_ge : (n : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := parityAdversaryMatrix_opNorm_ge n
  have hmd_le := parityAdversaryMatrix_maxDiffNorm_le n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using generalAdversary_nonneg (fun _ : BitString 0 => True) (parity 0)
  have hmd_pos : 0 < maxDiffNorm Γ := by
    rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hpos
    · exfalso
      have h0' : Γ = 0 := eq_zero_of_maxDiffNorm_eq_zero hΓ h0.symm
      have hn0 : (n : ℝ) ≤ 0 := hnorm_ge.trans (by simp [h0'])
      exact absurd hn0 (not_le.2 (Nat.cast_pos.2 hn))
    · exact hpos
  calc (n : ℝ) = (n : ℝ) / 1 := (div_one _).symm
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ :=
        div_le_div₀ (norm_nonneg _) hnorm_ge hmd_pos hmd_le
    _ ≤ generalAdversary (fun _ => True) (parity n) := le_generalAdversary hsym hΓ

/-- Exact negative-weight adversary value of `n`-bit parity: `ADV±(parity n) = n`. -/
theorem generalAdversary_parity (n : ℕ) :
    generalAdversary (fun _ => True) (parity n) = (n : ℝ) :=
  le_antisymm
    (by simpa only [Fintype.card_fin] using
      generalAdversary_le_card (fun _ : BitString n => True) (parity n))
    (parity_le_generalAdversary n)

end ParityApplication

end Cslib.Quantum
