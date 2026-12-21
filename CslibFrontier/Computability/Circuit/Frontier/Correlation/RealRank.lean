/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Basis.PairAtlas
public import CslibFrontier.Computability.Circuit.Frontier.Basis.U2
public import CslibFrontier.Computability.Circuit.Frontier.Correlation
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.CostLambda
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RealRankLindsey
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real-rank communication bounds and unconditional `2.80108 n` `U₂` correlation

Applies the real-rank Lindsey lemma (`Foundations.LinearAlgebra.Matrix.RealRankLindsey`) to
`Cslib.Communication.signMatrix` and `Cslib.Communication.communicationMatrix` across coordinate
cuts `X ⊆ ι` (`cutFun T X`) and derives unconditional `2.80108 n` quadratic-form correlation bounds
for `U₂` circuits:

* **Real-rank correlation bound** (`sq_correlation_quadForm_mul_le_rank_signMatrix`,
  `sq_correlation_quadForm_mul_le_rank_communicationMatrix_add_one`). Specializing
  `Cslib.ForMathlib.Matrix.sq_sum_matrix_bilinear_mul_two_pow_rank_le` to
  `Communication.signMatrix ℝ (cutFun T X)` gives
  `correlation S T ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤ (signMatrix ℝ (cutFun T X)).rank` and, via
  `Communication.rank_signMatrix_le`, `≤ (communicationMatrix ℝ (cutFun T X)).rank + 1`.
* **`AND → XOR` separation** (`rank_signMatrix_andXorSet`, `rank_communicationMatrix_andXorSet`,
  `nonnegRank_communicationMatrix_andXorSet`). Across `{0, 1} | {2, 3}`, the `4`-bit `AND → XOR`
  relation has `(signMatrix).rank = 2 < (communicationMatrix).rank = 3 < nonnegRank = 4`.
* **Unconditional `2.80108 n` `U₂` quadratic-form correlation bounds**
  (`eventually_abs_correlation_quadForm_le_u2_gaussian`,
  `eventually_abs_correlation_hardForm_le_u2`,
  `exists_eventually_abs_correlation_hardForm_le_of_lt_u2`,
  `exists_eventually_abs_correlation_hardForm_le_u2_280108`). Bounds correlation with any
  high-cut-rank quadratic form — and in particular with `hardForm n` (whose submatrix-robust block
  is **chosen nonconstructively by `Classical.choose`**) — by `2^{-Ω(n)}` for every `U₂` circuit up
  to `2.80108 n` inner gates (`c* > 280108 / 100000`).

The real-rank quadratic-form correlation bound (`sq_correlation_quadForm_mul_le_rank_signMatrix`)
and the unconditional `2.80108 n` `U₂` correlation bounds are original to this library.

## Main definitions

* `Cslib.Circuits.Frontier.cutFun`: Boolean communication function of `T ⊆ (ι → Bool)` across a
  coordinate cut `X : Set ι`.
* `Cslib.Circuits.Frontier.andXorSet`, `Cslib.Circuits.Frontier.andXorCut`: `4`-bit `AND → XOR`
  witness separating `signMatrix` rank (`2`), `communicationMatrix` rank (`3`), and `nonnegRank`
  (`4`).

## Main results

* `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_rank_signMatrix`,
  `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_rank_communicationMatrix_add_one`:
  quadratic-form correlation bounded by real rank across any cut `X`.
* `Cslib.Circuits.Frontier.sq_weightedSum_quadForm_mul_le_rank`: the corresponding rank/Frobenius
  bound for an arbitrary real weight function on the Boolean cube.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_mul_card_le_of_weightedRank`,
  `Cslib.Circuits.Frontier.abs_correlation_quadForm_mul_card_le_of_weightedRankSecondMoment`:
  `L¹`-plus-rank/Frobenius and second-moment correlation bounds for real approximations of the
  `{-1, 1}` acceptance sign of a target set.
* `Cslib.Circuits.Frontier.rank_signMatrix_andXorSet`,
  `Cslib.Circuits.Frontier.rank_communicationMatrix_andXorSet`,
  `Cslib.Circuits.Frontier.nonnegRank_communicationMatrix_andXorSet`: `2 < 3 < 4` rank separation.
* `Cslib.Circuits.Frontier.eventually_abs_correlation_quadForm_le_u2_gaussian`,
  `Cslib.Circuits.Frontier.eventually_abs_correlation_hardForm_le_u2`,
  `Cslib.Circuits.Frontier.exists_eventually_abs_correlation_hardForm_le_of_lt_u2`,
  `Cslib.Circuits.Frontier.exists_eventually_abs_correlation_hardForm_le_u2_280108`: unconditional
  `U₂` quadratic-form correlation bounds up to `2.80108 n` inner gates.

## References

* [S. Jukna, *Extremal Combinatorics*, Ch. 14][Jukna2011]
* [S. Fiorini, S. Massar, S. Pokutta, H. R. Tiwary, and R. de Wolf, *Exponential Lower Bounds for
  Polytopes in Combinatorial Optimization*, Section 3.1][FioriniMassarPokuttaTiwaryDeWolf2015]
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix Cslib.ForMathlib.Matrix
open scoped Finset

section CutMatrices

variable {ι : Type*}

/-- Boolean communication function of `T ⊆ (ι → Bool)` across the coordinate cut `X : Set ι`,
gluing `p : X → Bool` and `q : ↥Xᶜ → Bool` via `Equiv.piEquivPiSubtypeProd`. -/
noncomputable def cutFun (T : Set (ι → Bool)) (X : Set ι) (p : X → Bool) (q : ↥Xᶜ → Bool) :
    Bool :=
  letI := Classical.propDecidable
  decide ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (p, q) ∈ T)

open Classical in
/-- The value at a pair of partial inputs tests membership of the glued input. -/
@[simp] theorem cutFun_eq_true_iff (T : Set (ι → Bool)) (X : Set ι) (p : X → Bool)
    (q : ↥Xᶜ → Bool) :
    cutFun T X p q = true ↔
      (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (p, q) ∈ T := by
  simp only [cutFun, decide_eq_true_eq]

variable [Fintype ι] [DecidableEq ι]

/-- Equivalence between `Bool` and `ZMod 2` via `BitString.bitVal`. -/
private def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun := BitString.bitVal (ZMod 2)
  invFun z := z == 1
  left_inv b := by cases b <;> decide
  right_inv z := by revert z; decide

open Classical in
/-- **Rank--Frobenius correlation for arbitrary input weights.** View a real weight
`F : (ι → Bool) → ℝ` as a matrix across the coordinate cut `X`. Its signed sum against a
quadratic form is bounded by the real rank and squared Frobenius norm of that cut matrix:

`(∑ x, sign(Q x) * F x)² * 2^ρ ≤ rank(F_X) * (∑ x, F x²) * 2^|ι|`.

Unlike the sign-matrix specialization below, `F` need not be Boolean-valued. This form is useful
when `F` is a low-rank polynomial approximation whose error is controlled in second moment. -/
theorem sq_weightedSum_quadForm_mul_le_rank
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) (F : (ι → Bool) → ℝ) :
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    let M := Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) => F (e.symm (p, q))
    (∑ x, (if BitString.quadForm Q x then (1 : ℝ) else -1) * F x) ^ 2 *
        2 ^ (Q + Qᵀ).cutRank X ≤
      M.rank * (∑ x, F x ^ 2) * 2 ^ Fintype.card ι := by
  intro e M
  let eX : (X → Bool) ≃ (X → ZMod 2) := Equiv.piCongrRight fun _ => boolEquivZMod2
  let eY : (↥Xᶜ → Bool) ≃ (↥Xᶜ → ZMod 2) := Equiv.piCongrRight fun _ => boolEquivZMod2
  let eZ := e.trans (Equiv.prodCongr eX eY)
  let C := (Q + Qᵀ).submatrix ((↑) : X → ι) ((↑) : ↥Xᶜ → ι)
  let g (u : X → ZMod 2) : ℝ := (-1) ^ (u ⬝ᵥ Q.submatrix (↑) (↑) *ᵥ u).val
  let h (w : ↥Xᶜ → ZMod 2) : ℝ := (-1) ^ (w ⬝ᵥ Q.submatrix (↑) (↑) *ᵥ w).val
  set Mz : Matrix (X → ZMod 2) (↥Xᶜ → ZMod 2) ℝ := M.submatrix eX.symm eY.symm
  have hF (x : ι → Bool) : Mz (eZ x).1 (eZ x).2 = F x := by simp [Mz, M, eZ, eX, eY]
  have hsum : (∑ x, (if BitString.quadForm Q x then (1 : ℝ) else -1) * F x) =
      -∑ u, ∑ w, Mz u w * g u * h w * (-1 : ℝ) ^ (u ⬝ᵥ C *ᵥ w).val := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv eZ _ _ fun x => ?_
    rw [hF, show (if BitString.quadForm Q x then (1 : ℝ) else -1) =
        -(-1 : ℝ) ^ ((fun i => BitString.bitVal (ZMod 2) (x i)) ⬝ᵥ
          Q *ᵥ fun i => BitString.bitVal (ZMod 2) (x i)).val by
        rw [BitString.neg_one_pow_val_eq]
        split_ifs <;> simp_all,
      dotProduct_mulVec_self_eq_add Q X]
    simp only [ZMod.neg_one_pow_val_add]
    rw [show X.domRestrict (fun i => BitString.bitVal (ZMod 2) (x i)) = (eZ x).1 from rfl,
      show Xᶜ.domRestrict (fun i => BitString.bitVal (ZMod 2) (x i)) = (eZ x).2 from rfl]
    dsimp only [g, h, C]
    ring
  rw [hsum, neg_sq, (Q + Qᵀ).cutRank_eq_rank X]
  refine (sq_sum_matrix_bilinear_mul_two_pow_rank_le C Mz g h
    (fun _ => by simp [g]) (fun _ => by simp [h])).trans_eq ?_
  rw [Matrix.rank_submatrix, (Fintype.sum_prod_type' _).symm.trans
      (Fintype.sum_equiv eZ _ _ fun x => by rw [hF]).symm,
    mul_assoc _ ((2 : ℝ) ^ _), ← pow_add,
    show Fintype.card X + Fintype.card ↥Xᶜ = Fintype.card ι from by
      simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using ncard_add_ncard_compl X]

open Classical in
/-- **Rank--Frobenius correlation with approximation error.** For any quadratic form `Q` over `𝔽₂`,
target set `T ⊆ (ι → Bool)`, coordinate cut `X ⊆ ι`, and real weight function `F : (ι → Bool) → ℝ`,
approximating the `{-1, 1}` acceptance sign of `T` by `F` bounds the correlation by the `L¹`
approximation error plus the real-rank/Frobenius term of the cut matrix of `F`. -/
theorem abs_correlation_quadForm_mul_card_le_of_weightedRank
    (Q : Matrix ι ι (ZMod 2)) (T : Set (ι → Bool)) (X : Set ι) (F : (ι → Bool) → ℝ) :
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    let M := Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) => F (e.symm (p, q))
    let E₁ := ∑ x, |(if x ∈ T then (1 : ℝ) else -1) - F x|
    let P := ∑ x, F x ^ 2
    let C : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} T| * C ≤
      E₁ + √(M.rank * P * C / 2 ^ (Q + Qᵀ).cutRank X) := by
  intro e M E₁ P C
  let W := ∑ x, (if BitString.quadForm Q x then (1 : ℝ) else -1) * F x
  conv_lhs =>
    rw [← abs_of_nonneg (a := C) (Nat.cast_nonneg _), ← abs_mul,
      ← sub_add_cancel (correlation {x | BitString.quadForm Q x} T * C) W]
  refine (abs_add_le _ _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
  · rw [correlation_mul_card_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => sq_le_sq.mp ?_)
    by_cases hq : BitString.quadForm Q x = true <;> by_cases ht : x ∈ T <;>
      simp only [hq, ht, Set.mem_ofPred_eq, iff_true, iff_false, Bool.false_eq_true,
        not_true_eq_false, ↓reduceIte] <;>
      exact le_of_eq (by ring)
  · rw [sq_abs, le_div_iff₀ (by positivity)]
    simpa only [C, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using
      sq_weightedSum_quadForm_mul_le_rank Q X F

open Classical in
/-- **Second-moment rank--Frobenius correlation bound.** Bounding each `F x ^ 2` by
`1 + 2 |s x - F x| + |s x - F x|²` for the `{-1, 1}` acceptance sign `s` of `T` replaces the
Frobenius mass `∑ x, F x ^ 2` in `abs_correlation_quadForm_mul_card_le_of_weightedRank` by the
first and second moments of the approximation error. -/
theorem abs_correlation_quadForm_mul_card_le_of_weightedRankSecondMoment
    (Q : Matrix ι ι (ZMod 2)) (T : Set (ι → Bool)) (X : Set ι) (F : (ι → Bool) → ℝ) :
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    let M := Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) => F (e.symm (p, q))
    let E₁ := ∑ x, |(if x ∈ T then (1 : ℝ) else -1) - F x|
    let E₂ := ∑ x, |(if x ∈ T then (1 : ℝ) else -1) - F x| ^ 2
    let C : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} T| * C ≤
      E₁ + √(M.rank * (C + 2 * E₁ + E₂) * C / 2 ^ (Q + Qᵀ).cutRank X) := by
  intro e M E₁ E₂ C
  refine (abs_correlation_quadForm_mul_card_le_of_weightedRank Q T X F).trans ?_
  gcongr
  refine (Finset.sum_le_sum fun x _ => show F x ^ 2 ≤
      1 + 2 * |(if x ∈ T then (1 : ℝ) else -1) - F x| +
        |(if x ∈ T then (1 : ℝ) else -1) - F x| ^ 2 by
      split_ifs <;> simp only [sq_abs] <;>
        nlinarith [neg_le_abs (1 - F x), le_abs_self (-1 - F x)]).trans_eq ?_
  simp only [C, E₁, E₂, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

open Classical in
omit [DecidableEq ι] in
/-- **Correlation through real sign-matrix rank.** For any quadratic form `Q` over `𝔽₂`, target set
`T ⊆ (ι → Bool)`, and coordinate cut `X ⊆ ι`,
`correlation {x | BitString.quadForm Q x} T ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
  (Communication.signMatrix ℝ (cutFun T X)).rank`. -/
theorem sq_correlation_quadForm_mul_le_rank_signMatrix
    (Q : Matrix ι ι (ZMod 2)) (T : Set (ι → Bool)) (X : Set ι) :
    correlation {x | BitString.quadForm Q x} T ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
      (Communication.signMatrix ℝ (cutFun T X)).rank := by
  let F : (ι → Bool) → ℝ := fun x => if x ∈ T then 1 else -1
  have H := abs_correlation_quadForm_mul_card_le_of_weightedRank Q T X F
  have hM : (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      F ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (p, q))) =
      -Communication.signMatrix ℝ (cutFun T X) := Matrix.ext fun p q => by
    simp only [F, Matrix.of_apply, Matrix.neg_apply, Communication.signMatrix_apply,
      cutFun_eq_true_iff]
    split_ifs <;> norm_num
  simp only [F, sub_self, abs_zero, Finset.sum_const_zero, zero_add, hM,
    Cslib.ForMathlib.Matrix.rank_neg, apply_ite (· ^ 2), one_pow, neg_sq, ite_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at H
  rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, sq_abs,
    le_div_iff₀ (by positivity)] at H
  refine le_of_mul_le_mul_right ?_
    (sq_pos_of_pos (by positivity : (0 : ℝ) < Fintype.card (ι → Bool)))
  simpa only [mul_right_comm, ← sq, mul_assoc] using H

open Classical in
omit [DecidableEq ι] in
/-- **Correlation through `{0, 1}` real communication-matrix rank.** Across any coordinate cut
`X ⊆ ι`, `correlation {x | BitString.quadForm Q x} T ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
  (Communication.communicationMatrix ℝ (cutFun T X)).rank + 1`. -/
theorem sq_correlation_quadForm_mul_le_rank_communicationMatrix_add_one
    (Q : Matrix ι ι (ZMod 2)) (T : Set (ι → Bool)) (X : Set ι) :
    correlation {x | BitString.quadForm Q x} T ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
      (Communication.communicationMatrix ℝ (cutFun T X)).rank + 1 :=
  (sq_correlation_quadForm_mul_le_rank_signMatrix Q T X).trans
    (by exact_mod_cast Communication.rank_signMatrix_le (cutFun T X))

end CutMatrices

/-! ### Explicit `2 < 3 < 4` separation on the `AND → XOR` relation -/

/-- The `4`-bit `AND → XOR` input set `{x : Fin 4 → Bool | (x 2 && x 0) == (x 3 ^^ x 1)}`, matching
`Basis.andXorMatrix` across the cut `andXorCut = {0, 1}` (`(x 0, x 1) = (b, d)` on `X` and
`(x 2, x 3) = (a, c)` on `Xᶜ`). -/
@[expose]
def andXorSet : Set (Fin 4 → Bool) :=
  {x | Basis.andXorMatrix (x 0, x 1) (x 2, x 3) = true}

/-- The left half `{0, 1} ⊆ Fin 4` of the `AND → XOR` cut. -/
@[expose]
def andXorCut : Set (Fin 4) :=
  {i | i.val < 2}

private def andXorLeftEquiv : (andXorCut → Bool) ≃ Bool × Bool where
  toFun p := (p ⟨0, by simp [andXorCut]⟩, p ⟨1, by simp [andXorCut]⟩)
  invFun bd i := if i.val.val = 0 then bd.1 else bd.2
  left_inv p := by
    ext ⟨i, hi⟩
    fin_cases i
    · rfl
    · rfl
    · simp [andXorCut] at hi
    · simp [andXorCut] at hi
  right_inv := fun ⟨_, _⟩ => rfl

private def andXorRightEquiv : (↥andXorCutᶜ → Bool) ≃ Bool × Bool where
  toFun q := (q ⟨2, by simp [andXorCut]⟩, q ⟨3, by simp [andXorCut]⟩)
  invFun ac i := if i.val.val = 2 then ac.1 else ac.2
  left_inv q := by
    ext ⟨i, hi⟩
    fin_cases i
    · simp [andXorCut] at hi
    · simp [andXorCut] at hi
    · rfl
    · rfl
  right_inv := fun ⟨_, _⟩ => rfl

private theorem cutFun_andXorSet (p : andXorCut → Bool) (q : ↥andXorCutᶜ → Bool) :
    cutFun andXorSet andXorCut p q =
      Basis.andXorMatrix (andXorLeftEquiv p) (andXorRightEquiv q) := by
  classical
  rw [Bool.eq_iff_iff, cutFun_eq_true_iff]
  dsimp only [andXorSet, mem_ofPred_eq, andXorLeftEquiv, andXorRightEquiv,
    Equiv.piEquivPiSubtypeProd, Equiv.symm, Equiv.coe_fn_mk]
  simp [andXorCut]

private theorem communicationMatrix_andXorSet :
    Communication.communicationMatrix ℝ (cutFun andXorSet andXorCut) =
      (Communication.communicationMatrix ℝ Basis.andXorMatrix).submatrix
        andXorLeftEquiv andXorRightEquiv :=
  Matrix.ext fun p q => by simp [Communication.communicationMatrix, cutFun_andXorSet]

open Classical in
/-- Across `andXorCut`, the `{-1, 1}` sign matrix of `andXorSet` has real rank `2`. -/
theorem rank_signMatrix_andXorSet :
    (Communication.signMatrix ℝ (cutFun andXorSet andXorCut)).rank = 2 := by
  rw [show Communication.signMatrix ℝ (cutFun andXorSet andXorCut) =
        (Communication.signMatrix ℝ Basis.andXorMatrix).submatrix andXorLeftEquiv andXorRightEquiv
      from Matrix.ext fun p q => by simp [Communication.signMatrix, cutFun_andXorSet],
    Matrix.rank_submatrix, Basis.rank_signMatrix_andXorMatrix_real]

open Classical in
/-- Across `andXorCut`, the `{0, 1}` communication matrix of `andXorSet` has real rank `3`. -/
theorem rank_communicationMatrix_andXorSet :
    (Communication.communicationMatrix ℝ (cutFun andXorSet andXorCut)).rank = 3 := by
  rw [communicationMatrix_andXorSet, Matrix.rank_submatrix, Basis.rank_andXorMatrix_real]

/-- Across `andXorCut`, the `{0, 1}` communication matrix of `andXorSet` has nonnegative rank `4`
(strictly exceeding both `(signMatrix ℝ (cutFun andXorSet andXorCut)).rank = 2` and
`(communicationMatrix ℝ (cutFun andXorSet andXorCut)).rank = 3`). -/
theorem nonnegRank_communicationMatrix_andXorSet :
    (Communication.communicationMatrix ℝ (cutFun andXorSet andXorCut)).nonnegRank = 4 := by
  rw [← Basis.nonnegRank_andXorMatrix_real]
  exact le_antisymm (communicationMatrix_andXorSet ▸ Matrix.nonnegRank_submatrix_le _ _ _)
    ((show Communication.communicationMatrix ℝ Basis.andXorMatrix =
        (Communication.communicationMatrix ℝ (cutFun andXorSet andXorCut)).submatrix
          andXorLeftEquiv.symm andXorRightEquiv.symm by
      rw [communicationMatrix_andXorSet, submatrix_submatrix, Equiv.self_comp_symm,
        Equiv.self_comp_symm, submatrix_id_id]) ▸ Matrix.nonnegRank_submatrix_le _ _ _)

/-! ### Unconditional `2.80108 n` `U₂` quadratic-form correlation bounds -/

section U2Correlation

open Filter Asymptotics

universe v

/-- **Unconditional `U₂` quadratic-form correlation bound.** With `p = gaussianCoefficient` and
`B_pair = 271031 / 1000000`, set `δ := 2 p - B_pair`, `A := (7/8) B_pair + (1/8)(2p)`,
`L_{U₂} := 1 + (1 - δ) / A`, and `c*_{U₂} := 1 + (1/2 - δ) / A` (`> 2.80108`). For every
`c ≥ 1 / 2`, every `γ < (c*_{U₂} - c) / (2 L_{U₂})`, and every family `Q_n` whose polar matrix has
bisection cut rank `⌊n/2⌋ - o(n)`, eventually every `U₂` circuit with at most `c n` inner gates has
correlation at most `2^{-γ n}` with `BitString.quadForm (Q n)`. -/
theorem eventually_abs_correlation_quadForm_le_u2_gaussian {c γ : ℝ} (hc : 1 / 2 ≤ c)
    (hγ : γ <
      (1 + (1 / 2 - (2 * Gaussian.gaussianCoefficient - 271031 / 1000000)) /
          ((7 / 8) * (271031 / 1000000) + (1 / 8) * (2 * Gaussian.gaussianCoefficient)) - c) /
        (2 * (1 + (1 - (2 * Gaussian.gaussianCoefficient - 271031 / 1000000)) /
          ((7 / 8) * (271031 / 1000000) + (1 / 8) * (2 * Gaussian.gaussianCoefficient)))))
    (Q : ∀ n, Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ → ℝ)
    (he : e =o[atTop] fun n => (n : ℝ))
    (hQ : ∀ᶠ n in atTop, ∀ U : Set (Fin n), U.ncard = n / 2 →
      ((n / 2 : ℕ) : ℝ) ≤ (Q n + (Q n)ᵀ).cutRank U + e n) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
      (C : Circuit σ n 1), I.IsU2 → (C.innerSize : ℝ) ≤ c * n →
        |correlation {x | BitString.quadForm (Q n) x} {x | C.eval I x 0 ∈ Acc}| ≤
          (2 : ℝ) ^ (-γ * n) :=
  eventually_abs_correlation_quadForm_le_u2 Gaussian.gaussianCoefficient_pos (by norm_num)
    (by linarith [Gaussian.le_two_mul_gaussianCoefficient]) Gaussian.u2CubicPairBound_gaussian
    (by linarith [Gaussian.two_mul_gaussianCoefficient_le])
    (by linarith [Gaussian.two_mul_gaussianCoefficient_le]) hc hγ Q e he hQ

/-- **Exponentially small `U₂` correlation with `hardForm n`** (whose submatrix-robust block is
chosen nonconstructively by `Classical.choose`). -/
theorem eventually_abs_correlation_hardForm_le_u2 {c γ : ℝ} (hc : 1 / 2 ≤ c)
    (hγ : γ <
      (1 + (1 / 2 - (2 * Gaussian.gaussianCoefficient - 271031 / 1000000)) /
          ((7 / 8) * (271031 / 1000000) + (1 / 8) * (2 * Gaussian.gaussianCoefficient)) - c) /
        (2 * (1 + (1 - (2 * Gaussian.gaussianCoefficient - 271031 / 1000000)) /
          ((7 / 8) * (271031 / 1000000) + (1 / 8) * (2 * Gaussian.gaussianCoefficient))))) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
      (C : Circuit σ n 1), I.IsU2 → (C.innerSize : ℝ) ≤ c * n →
        |correlation {x | hardForm n x} {x | C.eval I x 0 ∈ Acc}| ≤ (2 : ℝ) ^ (-γ * n) :=
  eventually_abs_correlation_quadForm_le_u2_gaussian hc hγ hardMatrix _ isLittleO_hardDeficiency
    (Eventually.of_forall half_le_cutRank_hardMatrix_add)

/-- **Every gate-count coefficient strictly below `c*_{U₂}` (`> 2.80108`).** Note that `hardForm` is
chosen nonconstructively via `Classical.choose`. -/
theorem exists_eventually_abs_correlation_hardForm_le_of_lt_u2 {c : ℝ}
    (hc : c <
      1 + (1 / 2 - (2 * Gaussian.gaussianCoefficient - 271031 / 1000000)) /
        ((7 / 8) * (271031 / 1000000) + (1 / 8) * (2 * Gaussian.gaussianCoefficient))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (C : Circuit σ n 1), I.IsU2 → (C.innerSize : ℝ) ≤ c * n →
        |correlation {x | hardForm n x} {x | C.eval I x 0 ∈ Acc}| ≤ (2 : ℝ) ^ (-γ * n) := by
  have hr : 0 < (1 + (1 / 2 - (2 * Gaussian.gaussianCoefficient - 271031 / 1000000)) /
      ((7 / 8) * (271031 / 1000000) + (1 / 8) * (2 * Gaussian.gaussianCoefficient)) -
      max c (1 / 2)) /
      (2 * (1 + (1 - (2 * Gaussian.gaussianCoefficient - 271031 / 1000000)) /
        ((7 / 8) * (271031 / 1000000) + (1 / 8) * (2 * Gaussian.gaussianCoefficient)))) :=
    div_pos (sub_pos.mpr (max_lt hc (by linarith [Gaussian.u2CorrelationThreshold_gt_280108])))
      (by linarith [Gaussian.u2CircuitCoefficient_ge_46377])
  exact ⟨_ / 2, half_pos hr,
    (eventually_abs_correlation_hardForm_le_u2.{v} (le_max_right c (1 / 2)) (half_lt_self hr)).mono
      fun n hn σ I Acc C hU2 hsize => hn σ I Acc C hU2
        (hsize.trans (mul_le_mul_of_nonneg_right (le_max_left c _) (Nat.cast_nonneg n)))⟩

/-- **Unconditional `2.80108 n` `U₂` quadratic-form correlation bound (`280108 / 100000`).**
Some fixed `γ > 0` bounds, for all large `n`, the correlation of every `U₂` circuit with at most
`2.80108 n` inner gates with `hardForm n` (chosen nonconstructively by `Classical.choose`) by
`2^{-γ n}`. -/
theorem exists_eventually_abs_correlation_hardForm_le_u2_280108 :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (C : Circuit σ n 1), I.IsU2 →
        (C.innerSize : ℝ) ≤ 280108 / 100000 * n →
          |correlation {x | hardForm n x} {x | C.eval I x 0 ∈ Acc}| ≤ (2 : ℝ) ^ (-γ * n) :=
  exists_eventually_abs_correlation_hardForm_le_of_lt_u2 Gaussian.u2CorrelationThreshold_gt_280108

/-- **Unconditional `2.80108 n` De Morgan correlation bound** with `hardForm n` (nonconstructive via
`Classical.choose`). -/
theorem exists_eventually_abs_correlation_hardForm_le_deMorgan_280108 :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ (Acc : Set Bool)
      (C : Circuit Boolean.DeMorgan.signature n 1),
        (C.innerSize : ℝ) ≤ 280108 / 100000 * n →
          |correlation {x | hardForm n x}
            {x | C.eval Boolean.DeMorgan.interpretation x 0 ∈ Acc}| ≤ (2 : ℝ) ^ (-γ * n) :=
  exists_eventually_abs_correlation_hardForm_le_u2_280108.{0}.imp fun _ ⟨hγ, hev⟩ =>
    ⟨hγ, hev.mono fun _ hn Acc C => hn _ _ Acc C Boolean.DeMorgan.isU2⟩

/-- **Unconditional `2.80108 n` Boolean correlation bound** with `hardForm n` (nonconstructive via
`Classical.choose`). -/
theorem exists_eventually_abs_correlation_hardForm_le_boolean_280108 :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ (Acc : Set Bool)
      (C : Circuit Boolean.signature n 1),
        (C.innerSize : ℝ) ≤ 280108 / 100000 * n →
          |correlation {x | hardForm n x}
            {x | C.eval Boolean.interpretation x 0 ∈ Acc}| ≤ (2 : ℝ) ^ (-γ * n) :=
  exists_eventually_abs_correlation_hardForm_le_u2_280108.{0}.imp fun _ ⟨hγ, hev⟩ =>
    ⟨hγ, hev.mono fun _ hn Acc C => hn _ _ Acc C Boolean.isU2⟩

end U2Correlation

end Cslib.Circuits.Frontier
