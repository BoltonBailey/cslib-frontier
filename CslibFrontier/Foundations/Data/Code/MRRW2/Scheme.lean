/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.Code.MRRW2.Hahn
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Johnson association scheme, dual idempotency, and constant-weight Delsarte LP bounds

Constructs the Johnson association scheme adjacency and Hahn eigenprojector matrices on
`w`-subsets of `Fin n`, proves dual orthogonality (`sum_hahnQ_eval_eq`) and positive
semidefiniteness (`sum_sum_hahnQNorm_nonneg`), and derives both linear and product-form Delsarte
linear-programming bounds for constant-weight families and binary constant-weight codes
[Delsarte1973] [McElieceRodemichRumseyWelch1977].

## Main results

* `Cslib.Code.sum_hahnQ_eval_eq`: dual orthogonality of unnormalized Hahn polynomials.
* `Cslib.Code.sum_sum_hahnQNorm_nonneg`: positive semidefiniteness of the Hahn kernel matrices.
* `Cslib.Code.cw_delsarte_lp_bound`, `Cslib.Code.cw_bitstring_delsarte_lp_bound`: constant-weight
  Delsarte linear-programming bounds.
* `Cslib.Code.cw_delsarte_lp_bound_prod`, `Cslib.Code.cw_bitstring_delsarte_lp_bound_prod`:
  product-form constant-weight Delsarte linear-programming bounds via Schur-product PSDness.

## References

* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte--MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
-/

public section

namespace Cslib.Code

open Finset Polynomial Matrix

section JohnsonAssociationScheme

/-- Dual orthogonality of the unnormalized Hahn polynomials: summing `(hahnQ n w k).eval i` over
`k ≤ w` yields `C(n, w)` at `i = 0` and `0` for `1 ≤ i ≤ w`. -/
theorem sum_hahnQ_eval_eq {n w i : ℕ} (hi : i ≤ w) (hw : 2 * w ≤ n) :
    ∑ k ∈ range (w + 1), (hahnQ n w k).eval (i : ℝ) =
      if i = 0 then (n.choose w : ℝ) else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp [sum_hahnMult]
  · rw [ite_eq_right hipos.ne']
    have hC_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    let sM : ℕ → ℝ := fun k => Real.sqrt (hahnMult n k / (n.choose w : ℝ))
    let U : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ := Matrix.of fun a k =>
      Real.sqrt (hahnWeight n w a) * sM k * (hahnQNorm n w k).eval ((a : ℕ) : ℝ)
    have hUTU : Uᵀ * U = 1 := by
      ext k ℓ
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm : ∑ a : Fin (w + 1), Uᵀ k a * U a ℓ =
          (sM k * sM ℓ) * ∑ a ∈ range (w + 1), hahnWeight n w a *
            (hahnQNorm n w (k : ℕ)).eval (a : ℝ) * (hahnQNorm n w (ℓ : ℕ)).eval (a : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        simp only [Matrix.transpose_apply, U, Matrix.of_apply]
        have hsq := Real.mul_self_sqrt (by grind : 0 ≤ hahnWeight n w a)
        linear_combination (sM k * sM ℓ * (hahnQNorm n w k).eval (a : ℝ) *
          (hahnQNorm n w ℓ).eval (a : ℝ)) * hsq
      rw [hterm]
      by_cases hkℓ : (k : ℕ) = (ℓ : ℕ)
      · obtain rfl : k = ℓ := Fin.ext hkℓ
        have hm_pos : 0 < hahnMult n (k : ℕ) := by grind
        simp_rw [mul_assoc, ← sq]
        dsimp only [sM]
        rw [ite_true, ← mul_assoc, Real.mul_self_sqrt (div_nonneg hm_pos.le hC_pos.le),
          sum_hahnWeight_mul_hahnQNorm_sq (Nat.lt_succ_iff.mp k.isLt) hw]
        field_simp [hm_pos.ne', hC_pos.ne']
      · rw [ite_eq_right fun heq => hkℓ (congrArg Fin.val heq),
          sum_hahnWeight_mul_hahnQNorm_ne (Nat.lt_succ_iff.mp k.isLt)
            (Nat.lt_succ_iff.mp ℓ.isLt) hw hkℓ, mul_zero]
    have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
    have hent := congrFun (congrFun hUUT ⟨i, Nat.lt_succ_of_le hi⟩) ⟨0, Nat.succ_pos w⟩
    rw [Matrix.mul_apply, Matrix.one_apply_ne fun h => hipos.ne' (congrArg Fin.val h)] at hent
    have hent' : (Real.sqrt (hahnWeight n w i) / (n.choose w : ℝ)) *
        ∑ k : Fin (w + 1), (hahnQ n w (k : ℕ)).eval (i : ℝ) = 0 := by
      rw [← hent, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [Matrix.transpose_apply, U, Matrix.of_apply, Nat.cast_zero, hahnWeight_zero,
        hahnQ_eval, hahnQNorm_eval_zero, Real.sqrt_one, mul_one, one_mul]
      have hsq := Real.mul_self_sqrt (div_nonneg (by grind : 0 ≤ hahnMult n (k : ℕ)) hC_pos.le)
      dsimp only [sM]
      linear_combination -(Real.sqrt (hahnWeight n w i) * (hahnQNorm n w k).eval (i : ℝ)) * hsq
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (hahnQ n w k).eval (i : ℝ))]
    exact (mul_eq_zero.mp hent').resolve_left
      (div_ne_zero (Real.sqrt_pos.mpr (by grind)).ne' hC_pos.ne')

private abbrev JVertex (n w : ℕ) : Type :=
  {A : Finset (Fin n) // A.card = w}

private noncomputable def johnsonNbr (n w : ℕ) : Matrix (JVertex n w) (JVertex n w) ℝ :=
  fun A B => if w - #(A.val ∩ B.val) = 1 then 1 else 0

private noncomputable def hahnMat (n w k : ℕ) : Matrix (JVertex n w) (JVertex n w) ℝ :=
  fun A B => (hahnQ n w k).eval (((w - #(A.val ∩ B.val) : ℕ) : ℝ))

private theorem johnsonNbr_transpose (n w : ℕ) : (johnsonNbr n w)ᵀ = johnsonNbr n w := by
  ext A B
  simp [johnsonNbr, inter_comm]

private theorem hahnMat_transpose (n w k : ℕ) : (hahnMat n w k)ᵀ = hahnMat n w k := by
  ext A B
  simp [hahnMat, inter_comm]

private theorem johnsonNbr_sum_eq_product {n w : ℕ} (A B : JVertex n w) (p : Polynomial ℝ) :
    ∑ C : JVertex n w, johnsonNbr n w A C * p.eval (((w - #(C.val ∩ B.val) : ℕ) : ℝ)) =
      ∑ q ∈ A.val ×ˢ (univ \ A.val),
        p.eval (((w - #((insert q.2 (A.val.erase q.1)) ∩ B.val) : ℕ) : ℝ)) := by
  have hT : ∑ C : JVertex n w, johnsonNbr n w A C * p.eval (((w - #(C.val ∩ B.val) : ℕ) : ℝ)) =
      ∑ C ∈ univ.filter (fun C : JVertex n w => w - #(A.val ∩ C.val) = 1),
        p.eval (((w - #(C.val ∩ B.val) : ℕ) : ℝ)) := by
    rw [sum_filter]
    exact sum_congr rfl fun C _ => by simp [johnsonNbr]
  have hA := A.property
  have hswap_inter : ∀ {b c : Fin n}, c ∉ A.val →
      A.val ∩ insert c (A.val.erase b) = A.val.erase b := fun {b c} hc => by
    ext x
    simp only [mem_inter, mem_insert, mem_erase]
    grind
  have hswap_sdiff : ∀ {b c : Fin n}, c ∉ A.val → insert c (A.val.erase b) \ A.val = {c} :=
    fun {b c} hc => by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
      grind
  rw [hT]
  symm
  refine Finset.sum_bij
    (fun q hq => (⟨insert q.2 (A.val.erase q.1), by
      have hqb := (mem_product.mp hq).1
      have hqc := (mem_sdiff.mp (mem_product.mp hq).2).2
      finset_card⟩ : JVertex n w))
    (fun q hq => by
      have hqb := (mem_product.mp hq).1
      have hqc := (mem_sdiff.mp (mem_product.mp hq).2).2
      simp only [mem_filter, mem_univ, true_and, hswap_inter hqc]
      finset_card)
    (fun q₁ hq₁ q₂ hq₂ heq => by
      have h1b := (mem_product.mp hq₁).1
      have h1c := (mem_sdiff.mp (mem_product.mp hq₁).2).2
      have h2c := (mem_sdiff.mp (mem_product.mp hq₂).2).2
      have hset : insert q₁.2 (A.val.erase q₁.1) = insert q₂.2 (A.val.erase q₂.1) :=
        congrArg Subtype.val heq
      have hinter : A.val.erase q₁.1 = A.val.erase q₂.1 := by
        rw [← hswap_inter (b := q₁.1) h1c, hset, hswap_inter h2c]
      have hbq : q₁.1 = q₂.1 := by
        have hmem := congrArg (q₁.1 ∈ ·) hinter
        simp only [mem_erase, h1b, and_true] at hmem
        grind
      exact Prod.ext hbq (singleton_injective (by rw [← hswap_sdiff h1c, ← hswap_sdiff h2c, hset])))
    (fun C hC => by
      have hC1 : w - #(A.val ∩ C.val) = 1 := (mem_filter.mp hC).2
      have hCp := C.property
      obtain ⟨b, hb_eq⟩ := card_eq_one.mp (by finset_card : #(A.val \ C.val) = 1)
      obtain ⟨c, hc_eq⟩ := card_eq_one.mp (by finset_card : #(C.val \ A.val) = 1)
      have hbmem : b ∈ A.val \ C.val := hb_eq ▸ mem_singleton_self b
      have hcmem : c ∈ C.val \ A.val := hc_eq ▸ mem_singleton_self c
      refine ⟨(b, c), mem_product.mpr ⟨(mem_sdiff.mp hbmem).1,
        mem_sdiff.mpr ⟨mem_univ c, (mem_sdiff.mp hcmem).2⟩⟩, Subtype.ext ?_⟩
      ext x
      have hx1 : x ∈ A.val \ C.val ↔ x = b := by rw [hb_eq, mem_singleton]
      have hx2 : x ∈ C.val \ A.val ↔ x = c := by rw [hc_eq, mem_singleton]
      simp only [mem_insert, mem_erase, mem_sdiff] at hx1 hx2 hbmem hcmem ⊢
      grind)
    (fun _ _ => rfl)

private theorem johnsonNbr_eval_sum {n w : ℕ} (hw : 2 * w ≤ n) (A B : JVertex n w)
    (p : Polynomial ℝ) :
    ∑ C : JVertex n w, johnsonNbr n w A C * p.eval (((w - #(C.val ∩ B.val) : ℕ) : ℝ)) =
      (johnsonDiffOp n w p).eval (((w - #(A.val ∩ B.val) : ℕ) : ℝ)) := by
  set i : ℕ := w - #(A.val ∩ B.val)
  have hA := A.property
  have hB := B.property
  have hi_le : i ≤ w := Nat.sub_le _ _
  have hcard_inter : #(A.val ∩ B.val) = w - i := by finset_card
  have hc2 : #(A.val \ B.val) = i := by finset_card
  have hc3 : #((univ \ A.val) ∩ B.val) = i := by finset_card
  have hc4 : #((univ \ A.val) \ B.val) = n - (w + i) := by finset_card
  have hwi : w + i ≤ n := by finset_card
  have hsum_blk : ∀ (S₁ S₂ : Finset (Fin n)) (v : ℝ),
      (∀ b ∈ S₁, ∀ c ∈ S₂, ((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ) = v) →
      ∑ b ∈ S₁, ∑ c ∈ S₂, p.eval (((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ)) =
        (#S₁ : ℝ) * (#S₂ : ℝ) * p.eval v := fun S₁ S₂ v hconst => by
    rw [sum_congr rfl fun b hb => sum_congr rfl fun c hc => by rw [hconst b hb c hc]]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have hb_inter : ∀ b c : Fin n, (insert c (A.val.erase b)) ∩ B.val =
      if c ∈ B.val then insert c ((A.val ∩ B.val).erase b) else (A.val ∩ B.val).erase b := by
    intro b c
    split_ifs <;>
    · ext x
      simp only [mem_inter, mem_insert, mem_erase]
      grind
  have hsplit : ∀ (S : Finset (Fin n)) (g : Fin n → ℝ),
      ∑ x ∈ S, g x = ∑ x ∈ S ∩ B.val, g x + ∑ x ∈ S \ B.val, g x := fun S g => by
    rw [← sum_union (disjoint_sdiff_self_right.mono_left inter_subset_right), union_comm,
      sdiff_union_inter]
  rw [johnsonNbr_sum_eq_product A B p, sum_product]
  simp_rw [hsplit (univ \ A.val)]
  rw [sum_add_distrib, hsplit A.val, hsplit A.val,
    hsum_blk (A.val ∩ B.val) ((univ \ A.val) ∩ B.val) (i : ℝ) (fun b hb c hc => by
      have hcB : c ∈ B.val := (mem_inter.mp hc).2
      have hcnA : c ∉ A.val := (mem_sdiff.mp (mem_inter.mp hc).1).2
      rw [hb_inter, ite_eq_left hcB]
      exact_mod_cast (by finset_card : w - #(insert c ((A.val ∩ B.val).erase b)) = i)),
    hsum_blk (A.val \ B.val) ((univ \ A.val) ∩ B.val) ((i : ℝ) - 1) (fun b hb c hc => by
      have hcB : c ∈ B.val := (mem_inter.mp hc).2
      have hcnA : c ∉ A.val := (mem_sdiff.mp (mem_inter.mp hc).1).2
      have hbnB : b ∉ B.val := (mem_sdiff.mp hb).2
      have hipos : 1 ≤ i := by finset_card
      rw [hb_inter, ite_eq_left hcB,
        show w - #(insert c ((A.val ∩ B.val).erase b)) = i - 1 by finset_card,
        Nat.cast_sub hipos, Nat.cast_one]),
    hsum_blk (A.val ∩ B.val) ((univ \ A.val) \ B.val) ((i : ℝ) + 1) (fun b hb c hc => by
      have hcnB : c ∉ B.val := (mem_sdiff.mp hc).2
      rw [hb_inter, ite_eq_right hcnB, show w - #((A.val ∩ B.val).erase b) = i + 1 by finset_card]
      push_cast
      rfl),
    hsum_blk (A.val \ B.val) ((univ \ A.val) \ B.val) (i : ℝ) (fun b hb c hc => by
      have hcnB : c ∉ B.val := (mem_sdiff.mp hc).2
      have hbnB : b ∉ B.val := (mem_sdiff.mp hb).2
      rw [hb_inter, ite_eq_right hcnB]
      exact_mod_cast (by finset_card : w - #((A.val ∩ B.val).erase b) = i)),
    hcard_inter, hc2, hc3, hc4, Nat.cast_sub hi_le, Nat.cast_sub hwi, Nat.cast_add]
  simp only [johnsonDiffOp_eval (show w ≤ n by omega)]
  ring

private theorem johnsonNbr_mul_hahnMat {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    johnsonNbr n w * hahnMat n w k = johnsonEigenval n w k • hahnMat n w k := by
  ext A B
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  change ∑ C : JVertex n w,
      johnsonNbr n w A C * (hahnQ n w k).eval ((w - #(C.val ∩ B.val) : ℕ) : ℝ) =
    johnsonEigenval n w k * (hahnQ n w k).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ)
  rw [johnsonNbr_eval_sum hw A B (hahnQ n w k), johnsonDiffOp_hahnQ hk hw, eval_mul, eval_C]

private theorem hahnMat_mul_eq_zero {n w k ℓ : ℕ} (hk : k ≤ w) (hℓ : ℓ ≤ w) (hw : 2 * w ≤ n)
    (hne : k ≠ ℓ) : hahnMat n w k * hahnMat n w ℓ = 0 := by
  have hsymL : hahnMat n w k * johnsonNbr n w = johnsonEigenval n w k • hahnMat n w k := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, johnsonNbr_transpose,
      hahnMat_transpose] using congrArg Matrix.transpose (johnsonNbr_mul_hahnMat hk hw)
  have h1 : johnsonEigenval n w k • (hahnMat n w k * hahnMat n w ℓ) =
      johnsonEigenval n w ℓ • (hahnMat n w k * hahnMat n w ℓ) := by
    rw [← smul_mul_assoc, ← hsymL, Matrix.mul_assoc, johnsonNbr_mul_hahnMat hℓ hw, mul_smul_comm]
  have hsub : (johnsonEigenval n w k - johnsonEigenval n w ℓ) •
      (hahnMat n w k * hahnMat n w ℓ) = 0 := by
    rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (johnsonEigenval_sub_ne_zero (by omega) hne)

private theorem sum_hahnMat {n w : ℕ} (hw : 2 * w ≤ n) :
    ∑ k ∈ range (w + 1), hahnMat n w k =
      (n.choose w : ℝ) • (1 : Matrix (JVertex n w) (JVertex n w) ℝ) := by
  ext A B
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hahnMat]
  rw [sum_hahnQ_eval_eq (Nat.sub_le _ _) hw]
  have heq_iff : w - #(A.val ∩ B.val) = 0 ↔ A = B := by
    have hA := A.property
    have hB := B.property
    constructor
    · intro h0
      exact Subtype.ext (eq_of_subset_of_card_le inter_subset_left (by finset_card) |>.symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by finset_card)))
    · rintro rfl
      rw [inter_self, hA, tsub_self]
  simp only [heq_iff, mul_ite, mul_one, mul_zero]

private theorem hahnMat_mul_self {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnMat n w k * hahnMat n w k = (n.choose w : ℝ) • hahnMat n w k := by
  have h1 : hahnMat n w k * ∑ ℓ ∈ range (w + 1), hahnMat n w ℓ =
      (n.choose w : ℝ) • hahnMat n w k := by
    rw [sum_hahnMat hw, mul_smul_comm, Matrix.mul_one]
  rw [Matrix.mul_sum, sum_eq_single k] at h1
  · exact h1
  · intro ℓ hℓ hℓk
    exact hahnMat_mul_eq_zero hk (Nat.lt_succ_iff.mp (mem_range.mp hℓ)) hw hℓk.symm
  · exact fun hknmem => absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hknmem

/-- The normalized Hahn kernel matrix on `w`-subsets of `Fin n` is positive semidefinite for every
`k ≤ w` and `2 * w ≤ n`. -/
theorem sum_sum_hahnQNorm_nonneg {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n)
    (u : {A : Finset (Fin n) // A.card = w} → ℝ) :
    0 ≤ ∑ A, ∑ B, u A * (hahnQNorm n w k).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) * u B := by
  have hC_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm_pos : 0 < hahnMult n k := hahnMult_pos (by omega)
  have hquad : (n.choose w : ℝ) * (dotProduct u ((hahnMat n w k).mulVec u)) =
      dotProduct ((hahnMat n w k).mulVec u) ((hahnMat n w k).mulVec u) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, ← hahnMat_mul_self hk hw,
      ← Matrix.mulVec_mulVec]
    simpa only [hahnMat_transpose, dotProduct_comm] using
      Matrix.dotProduct_transpose_mulVec (hahnMat n w k) u ((hahnMat n w k).mulVec u)
  have hposQ : 0 ≤ dotProduct u ((hahnMat n w k).mulVec u) :=
    nonneg_of_mul_nonneg_right (hquad ▸ sum_nonneg fun _ _ => mul_self_nonneg _) hC_pos
  have hconv : hahnMult n k *
        (∑ A, ∑ B, u A * (hahnQNorm n w k).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) * u B) =
      dotProduct u ((hahnMat n w k).mulVec u) := by
    sum_ring [dotProduct, Matrix.mulVec, hahnMat, hahnQ_eval]
  exact nonneg_of_mul_nonneg_right (hconv ▸ hposQ) hm_pos

private theorem eval_zero_nonneg_of_hahnQNorm_sum {n w m : ℕ} {c : ℕ → ℝ} {P : Polynomial ℝ}
    (hc : ∀ k ∈ range (m + 1), 0 ≤ c k)
    (hP : P = ∑ k ∈ range (m + 1), C (c k) * hahnQNorm n w k) :
    0 ≤ P.eval 0 := by
  rw [hP, eval_sum_hahnQNorm]
  exact sum_nonneg fun k hk => by simp [hc k hk]

private theorem sum_eq_sum_JVertex_ite {n w : ℕ} (S : Finset (Finset (Fin n)))
    (hSw : ∀ A ∈ S, A.card = w) (g : Finset (Fin n) → ℝ) :
    ∑ A ∈ S, g A = ∑ A : JVertex n w, (if A.val ∈ S then (1 : ℝ) else 0) * g A.val := by
  have hflt : ∑ A : JVertex n w, (if A.val ∈ S then (1 : ℝ) else 0) * g A.val =
      ∑ A ∈ univ.filter (fun A : JVertex n w => A.val ∈ S), g A.val := by
    rw [sum_filter]
    exact sum_congr rfl fun A _ => by split_ifs <;> simp
  rw [hflt]
  exact Finset.sum_bij (fun A hA => (⟨A, hSw A hA⟩ : JVertex n w))
    (fun _ hA => mem_filter.mpr ⟨mem_univ _, hA⟩) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun A hA => ⟨A.val, (mem_filter.mp hA).2, Subtype.ext rfl⟩) (fun _ _ => rfl)

private theorem cw_delsarte_indicator_sum {n w : ℕ} (S : Finset (Finset (Fin n)))
    (hSw : ∀ A ∈ S, A.card = w) (f : ℕ → ℝ) :
    ∑ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B)) =
      ∑ A : JVertex n w, ∑ B : JVertex n w,
        (if A.val ∈ S then (1 : ℝ) else 0) * f (w - #(A.val ∩ B.val)) *
          (if B.val ∈ S then (1 : ℝ) else 0) := by
  rw [sum_eq_sum_JVertex_ite S hSw]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_eq_sum_JVertex_ite S hSw (fun B => f (w - #(A.val ∩ B)))]
  sum_ring

private theorem cw_delsarte_quad_lp_bound {n w : ℕ} (S : Finset (Finset (Fin n)))
    (hSw : ∀ A ∈ S, A.card = w) {f : ℕ → ℝ} {c0 : ℝ} (hc0 : 0 < c0) (hf0 : 0 ≤ f 0)
    (hf_nonpos : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → f (w - #(A ∩ B)) ≤ 0)
    (hlo : S.Nonempty → c0 * (S.card : ℝ) ^ 2 ≤ ∑ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B))) :
    (S.card : ℝ) ≤ f 0 / c0 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simpa using div_nonneg hf0 hc0.le
  · have hup : ∑ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B)) ≤ (S.card : ℝ) * f 0 := by
      have hrow : ∀ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B)) ≤ f 0 := fun A hA => by
        rw [← add_sum_erase S _ hA, inter_self, hSw A hA, tsub_self]
        have hoff := sum_nonpos fun B hB =>
          hf_nonpos A hA B (mem_of_mem_erase hB) (mem_erase.mp hB).1.symm
        linarith
      exact (sum_le_sum hrow).trans_eq (by simp)
    have hsq_le : c0 * (S.card : ℝ) ^ 2 ≤ (S.card : ℝ) * f 0 := (hlo hSne).trans hup
    exact (le_div_iff₀ hc0).mpr <| le_of_mul_le_mul_left
      (by simpa only [sq, mul_left_comm, mul_comm] using hsq_le)
      (Nat.cast_pos.mpr hSne.card_pos)

/-- Delsarte's linear-programming bound for constant-weight families of `w`-subsets of `Fin n`. -/
theorem cw_delsarte_lp_bound {n w m : ℕ} (hm : m ≤ w) (hw : 2 * w ≤ n)
    (S : Finset (Finset (Fin n))) (hSw : ∀ A ∈ S, A.card = w)
    {c : ℕ → ℝ} (hc0 : 0 < c 0) (hc : ∀ k ∈ range (m + 1), 0 ≤ c k)
    {P : Polynomial ℝ} (hP : P = ∑ k ∈ range (m + 1), C (c k) * hahnQNorm n w k)
    (hP_nonpos : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → P.eval ((w - #(A ∩ B) : ℕ) : ℝ) ≤ 0) :
    (S.card : ℝ) ≤ P.eval 0 / c 0 := by
  simpa only [Nat.cast_zero] using
    cw_delsarte_quad_lp_bound S hSw (f := fun d => P.eval (d : ℝ)) hc0
      (by simpa using eval_zero_nonneg_of_hahnQNorm_sum hc hP) hP_nonpos fun _ => by
      let u : JVertex n w → ℝ := fun A => if A.val ∈ S then 1 else 0
      have hexp : ∑ A ∈ S, ∑ B ∈ S, P.eval ((w - #(A ∩ B) : ℕ) : ℝ) =
          ∑ k ∈ range (m + 1), c k *
            ∑ A ∈ S, ∑ B ∈ S, (hahnQNorm n w k).eval ((w - #(A ∩ B) : ℕ) : ℝ) := by
        sum_ring [hP, eval_sum_hahnQNorm]
      rw [hexp, sum_range_succ',
        show ∑ A ∈ S, ∑ B ∈ S, (hahnQNorm n w 0).eval ((w - #(A ∩ B) : ℕ) : ℝ) =
          (S.card : ℝ) ^ 2 by simp [pow_two]]
      refine le_add_of_nonneg_left (sum_nonneg fun k hk =>
        mul_nonneg (hc (k + 1) (by simp [mem_range.mp hk])) ?_)
      rw [cw_delsarte_indicator_sum S hSw (fun d => (hahnQNorm n w (k + 1)).eval (d : ℝ))]
      have := mem_range.mp hk
      exact sum_sum_hahnQNorm_nonneg (by omega) hw u

/-- For constant-weight binary words of weight `w`, their Hamming distance equals
`2 * (w - #(supportEquiv u ∩ supportEquiv v))`. -/
theorem hammingDist_eq_two_mul_sub_card_inter_supportEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℕ} {u v : ι → Bool} (hu : BitString.weight u = w) (hv : BitString.weight v = w) :
    hammingDist u v = 2 * (w - #(BitString.supportEquiv u ∩ BitString.supportEquiv v)) := by
  have hhd : hammingDist u v = #((BitString.supportEquiv u \ BitString.supportEquiv v) ∪
      (BitString.supportEquiv v \ BitString.supportEquiv u)) := by
    rw [hammingDist]
    refine congrArg Finset.card ?_
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, BitString.mem_supportEquiv]
    cases u i <;> cases v i <;> decide
  change #(BitString.supportEquiv u) = w at hu
  change #(BitString.supportEquiv v) = w at hv
  finset_card

private theorem cw_support_image_spec {n w : ℕ} (C : Finset (Fin n → Bool))
    (hCw : ∀ u ∈ C, BitString.weight u = w) {P : Polynomial ℝ}
    (hP_nonpos : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → P.eval ((hammingDist u v / 2 : ℕ) : ℝ) ≤ 0) :
    (C.image BitString.supportEquiv).card = C.card ∧
      (∀ A ∈ C.image BitString.supportEquiv, A.card = w) ∧
      (∀ A ∈ C.image BitString.supportEquiv, ∀ B ∈ C.image BitString.supportEquiv,
        A ≠ B → P.eval ((w - #(A ∩ B) : ℕ) : ℝ) ≤ 0) := by
  refine ⟨card_image_of_injective C BitString.supportEquiv.injective, ?_, ?_⟩
  · rintro _ hA
    rcases mem_image.mp hA with ⟨u, hu, rfl⟩
    exact hCw u hu
  · rintro _ hA _ hB hne
    rcases mem_image.mp hA with ⟨u, hu, rfl⟩
    rcases mem_image.mp hB with ⟨v, hv, rfl⟩
    have hdist := hammingDist_eq_two_mul_sub_card_inter_supportEquiv (hCw u hu) (hCw v hv)
    rw [show w - #(BitString.supportEquiv u ∩ BitString.supportEquiv v) =
      hammingDist u v / 2 by omega]
    exact hP_nonpos u hu v hv fun h => hne (congrArg BitString.supportEquiv h)

/-- Delsarte's linear-programming bound for binary constant-weight codes of weight `w`. -/
theorem cw_bitstring_delsarte_lp_bound {n w m : ℕ} (hm : m ≤ w) (hw : 2 * w ≤ n)
    (C : Finset (Fin n → Bool)) (hCw : ∀ u ∈ C, BitString.weight u = w)
    {c : ℕ → ℝ} (hc0 : 0 < c 0) (hc : ∀ k ∈ range (m + 1), 0 ≤ c k)
    {P : Polynomial ℝ} (hP : P = ∑ k ∈ range (m + 1), Polynomial.C (c k) * hahnQNorm n w k)
    (hP_nonpos : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → P.eval ((hammingDist u v / 2 : ℕ) : ℝ) ≤ 0) :
    (C.card : ℝ) ≤ P.eval 0 / c 0 := by
  obtain ⟨hcard_eq, hSw, hS_nonpos⟩ := cw_support_image_spec C hCw hP_nonpos
  have hbd := cw_delsarte_lp_bound hm hw (C.image BitString.supportEquiv) hSw hc0 hc hP hS_nonpos
  rwa [hcard_eq] at hbd

private theorem hahnMat_combo_schur_psd {n w : ℕ} (hw : 2 * w ≤ n)
    {a b : ℕ → ℝ} (ha : ∀ k ∈ range (w + 1), 0 ≤ a k) (hb : ∀ k ∈ range (w + 1), 0 ≤ b k)
    (u : JVertex n w → ℝ) :
    0 ≤ dotProduct u
      (Matrix.mulVec (fun A B => (∑ k ∈ range (w + 1), a k • hahnMat n w k) A B *
        (∑ ℓ ∈ range (w + 1), b ℓ • hahnMat n w ℓ) A B) u) := by
  have hN_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hgram : ∀ r ≤ w, ∀ A B : JVertex n w,
      hahnMat n w r A B = ((n.choose w : ℝ))⁻¹ *
        ∑ C : JVertex n w, hahnMat n w r A C * hahnMat n w r B C := fun r hr A B => by
    have hself := congrFun (congrFun (hahnMat_mul_self hr hw) A) B
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hself
    rw [← inv_mul_cancel_left₀ hN_pos.ne' (hahnMat n w r A B), ← hself]
    exact congrArg (((n.choose w : ℝ))⁻¹ * ·)
      (sum_congr rfl fun C _ => by simp [hahnMat, inter_comm])
  have hterm_psd : ∀ k ∈ range (w + 1), ∀ ℓ ∈ range (w + 1),
      0 ≤ ∑ A : JVertex n w, ∑ B : JVertex n w,
        u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B := fun k hk ℓ hℓ => by
    have hpair : ∀ A B : JVertex n w, u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B =
        ((n.choose w : ℝ))⁻¹ ^ 2 * ∑ C : JVertex n w, ∑ D : JVertex n w,
          (u A * hahnMat n w k A C * hahnMat n w ℓ A D) *
            (u B * hahnMat n w k B C * hahnMat n w ℓ B D) := fun A B => by
      conv_lhs =>
        rw [hgram k (Nat.lt_succ_iff.mp (mem_range.mp hk)) A B,
          hgram ℓ (Nat.lt_succ_iff.mp (mem_range.mp hℓ)) A B]
      sum_ring
    have hsum_eq : ∑ A : JVertex n w, ∑ B : JVertex n w,
          u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B =
        ((n.choose w : ℝ))⁻¹ ^ 2 * ∑ C : JVertex n w, ∑ D : JVertex n w,
          (∑ A : JVertex n w, u A * hahnMat n w k A C * hahnMat n w ℓ A D) ^ 2 := by
      simp_rw [hpair, ← mul_sum]
      refine congrArg (((n.choose w : ℝ))⁻¹ ^ 2 * ·) ?_
      rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
      exact sum_congr rfl fun _ _ => by sum_ring
    rw [hsum_eq]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hexp : dotProduct u
        (Matrix.mulVec (fun A B => (∑ k ∈ range (w + 1), a k • hahnMat n w k) A B *
          (∑ ℓ ∈ range (w + 1), b ℓ • hahnMat n w ℓ) A B) u) =
      ∑ k ∈ range (w + 1), ∑ ℓ ∈ range (w + 1), (a k * b ℓ) *
        ∑ A : JVertex n w, ∑ B : JVertex n w,
          u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B := by
    sum_ring [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hexp]
  exact sum_nonneg fun k hk => sum_nonneg fun ℓ hℓ =>
    mul_nonneg (mul_nonneg (ha k hk) (hb ℓ hℓ)) (hterm_psd k hk ℓ hℓ)

private theorem hahnMat_eval_sum {n w : ℕ} (hw : 2 * w ≤ n) {f : ℕ → ℝ} {F : Polynomial ℝ}
    (hF : F = ∑ k ∈ range (w + 1), C (f k) * hahnQNorm n w k) (A B : JVertex n w) :
    (∑ k ∈ range (w + 1), (f k / hahnMult n k) • hahnMat n w k) A B =
      F.eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) := by
  rw [Matrix.sum_apply, hF, eval_sum_hahnQNorm]
  refine sum_congr rfl fun k hk => ?_
  have hkw := mem_range.mp hk
  have hm_ne : hahnMult n k ≠ 0 := by grind
  simp only [Matrix.smul_apply, smul_eq_mul, hahnMat, hahnQ_eval]
  field_simp [hm_ne]

private theorem hahnMat_combo_mul {n w : ℕ} (hw : 2 * w ≤ n) (a b : ℕ → ℝ) :
    (∑ k ∈ range (w + 1), a k • hahnMat n w k) * (∑ ℓ ∈ range (w + 1), b ℓ • hahnMat n w ℓ) =
      ∑ k ∈ range (w + 1), (a k * b k * (n.choose w : ℝ)) • hahnMat n w k := by
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hkw : k ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [mul_sum, sum_eq_single k]
  · rw [smul_mul_smul_comm, hahnMat_mul_self hkw hw, smul_smul, mul_assoc]
  · intro ℓ hℓ hℓk
    rw [smul_mul_smul_comm,
      hahnMat_mul_eq_zero hkw (Nat.lt_succ_iff.mp (mem_range.mp hℓ)) hw hℓk.symm, smul_zero]
  · exact fun h => absurd hk h

private theorem card_JVertex (n w : ℕ) : (Fintype.card (JVertex n w) : ℝ) = (n.choose w : ℝ) := by
  have hc := Fintype.card_of_subtype ((univ : Finset (Fin n)).powersetCard w)
    (fun A => ⟨fun h => (mem_powersetCard.mp h).2,
      fun h => mem_powersetCard.mpr ⟨subset_univ _, h⟩⟩)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hc
  exact_mod_cast hc

private theorem dotProduct_centered_mulVec {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) (v : α → ℝ) {R s N : ℝ} (hN : N ≠ 0) (hcard : (Fintype.card α : ℝ) = N)
    (hrow : ∀ B, ∑ A, M A B = R) (hcol : ∀ A, ∑ B, M A B = R) (hv : ∑ A, v A = s) :
    dotProduct (v - (s / N) • fun _ => 1) (M.mulVec (v - (s / N) • fun _ => 1)) =
      dotProduct v (M.mulVec v) - (R / N) * s ^ 2 := by
  have h1 : dotProduct v (M.mulVec fun _ => 1) = s * R := by
    simp only [dotProduct, Matrix.mulVec, mul_one, hcol, ← sum_mul, hv]
  have h2 : dotProduct (fun _ => 1) (M.mulVec v) = s * R := by
    have : dotProduct (fun _ => 1) (M.mulVec v) = ∑ B, (∑ A, M A B) * v B := by
      sum_ring [dotProduct, Matrix.mulVec]
    simp_rw [this, hrow, ← mul_sum, hv]
    ring
  have h3 : dotProduct (fun _ => 1) (M.mulVec fun _ => 1) = N * R := by
    simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, hcol, sum_const, card_univ,
      nsmul_eq_mul, hcard]
  simp only [dotProduct_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_smul,
    Matrix.mulVec_smul, smul_dotProduct, h1, h2, h3, smul_eq_mul]
  field_simp [hN]
  ring

/-- Product-form Delsarte LP bound for constant-weight families: if `G` and `Q` have non-negative
Hahn coefficients `g` and `r` (`0 ≤ g k, 0 ≤ r k` for `k ≤ w`) and `(G * Q)(w - #(A ∩ B)) ≤ 0` for
distinct `A, B ∈ S`, then `|S| ≤ (G(0) * Q(0)) / ∑ k, g k * r k / μ_k(n)`. -/
theorem cw_delsarte_lp_bound_prod {n w : ℕ} (hw : 2 * w ≤ n)
    (S : Finset (Finset (Fin n))) (hSw : ∀ A ∈ S, A.card = w)
    {g r : ℕ → ℝ} (hg : ∀ k ∈ range (w + 1), 0 ≤ g k) (hr : ∀ k ∈ range (w + 1), 0 ≤ r k)
    (hc0 : 0 < ∑ k ∈ range (w + 1), g k * r k / hahnMult n k)
    {G Q : Polynomial ℝ}
    (hG : G = ∑ k ∈ range (w + 1), Polynomial.C (g k) * hahnQNorm n w k)
    (hQ : Q = ∑ k ∈ range (w + 1), Polynomial.C (r k) * hahnQNorm n w k)
    (hGQ_nonpos : ∀ A ∈ S, ∀ B ∈ S, A ≠ B →
      (G * Q).eval ((w - #(A ∩ B) : ℕ) : ℝ) ≤ 0) :
    (S.card : ℝ) ≤ (G.eval 0 * Q.eval 0) / ∑ k ∈ range (w + 1), g k * r k / hahnMult n k := by
  let c0 : ℝ := ∑ k ∈ range (w + 1), g k * r k / hahnMult n k
  have hGQ0 : 0 ≤ (G * Q).eval ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero, eval_mul]
    exact mul_nonneg (eval_zero_nonneg_of_hahnQNorm_sum hg hG)
      (eval_zero_nonneg_of_hahnQNorm_sum hr hQ)
  simpa only [Nat.cast_zero, eval_mul] using
    cw_delsarte_quad_lp_bound S hSw (f := fun d => (G * Q).eval (d : ℝ)) hc0 hGQ0 hGQ_nonpos
      fun _ => by
        have hN_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        let N : ℝ := (n.choose w : ℝ)
        let M_G : Matrix (JVertex n w) (JVertex n w) ℝ :=
          ∑ k ∈ range (w + 1), (g k / hahnMult n k) • hahnMat n w k
        let M_Q : Matrix (JVertex n w) (JVertex n w) ℝ :=
          ∑ k ∈ range (w + 1), (r k / hahnMult n k) • hahnMat n w k
        let M : Matrix (JVertex n w) (JVertex n w) ℝ := fun A B => M_G A B * M_Q A B
        have hM_eval : ∀ A B : JVertex n w,
            M A B = (G * Q).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) := fun A B => by
          dsimp only [M, M_G, M_Q]
          rw [hahnMat_eval_sum hw hG A B, hahnMat_eval_sum hw hQ A B, eval_mul]
        have hM_row : ∀ B : JVertex n w, ∑ A : JVertex n w, M A B = N * c0 := fun B => by
          have hBB := congrFun (congrFun (hahnMat_combo_mul hw (fun k => g k / hahnMult n k)
            (fun k => r k / hahnMult n k)) B) B
          have hlhs : (M_G * M_Q) B B = ∑ A : JVertex n w, M A B := by
            rw [Matrix.mul_apply]
            exact sum_congr rfl fun A _ => by
              dsimp only [M, M_G]
              rw [hahnMat_eval_sum hw hG B A, hahnMat_eval_sum hw hG A B, inter_comm]
          rw [← hlhs, hBB, Matrix.sum_apply, mul_sum]
          refine sum_congr rfl fun k hk => ?_
          have hkw := mem_range.mp hk
          have hm_ne : hahnMult n k ≠ 0 := by grind
          simp only [Matrix.smul_apply, smul_eq_mul, hahnMat, inter_self, B.property, tsub_self,
            Nat.cast_zero, hahnQ_eval_zero, N]
          field_simp [hm_ne]
        have hM_col : ∀ A : JVertex n w, ∑ B : JVertex n w, M A B = N * c0 := fun A =>
          (sum_congr rfl fun B _ => by rw [hM_eval A B, hM_eval B A, inter_comm]).trans (hM_row A)
        let v : JVertex n w → ℝ := fun A => if A.val ∈ S then 1 else 0
        let u : JVertex n w → ℝ := v - ((S.card : ℝ) / N) • fun _ => 1
        have hM_psd : 0 ≤ dotProduct u (M.mulVec u) := hahnMat_combo_schur_psd hw
          (fun k hk => div_nonneg (hg k hk) (by
            have := mem_range.mp hk
            grind))
          (fun k hk => div_nonneg (hr k hk) (by
            have := mem_range.mp hk
            grind)) u
        have hv_sum : ∑ A : JVertex n w, v A = (S.card : ℝ) := by
          simpa [v] using (sum_eq_sum_JVertex_ite S hSw (fun _ => 1)).symm
        have hlin_u := dotProduct_centered_mulVec M v hN_pos.ne' (card_JVertex n w) hM_row hM_col
          hv_sum
        rw [mul_div_cancel_left₀ c0 hN_pos.ne'] at hlin_u
        have hvMv_eq : dotProduct v (M.mulVec v) =
            ∑ A ∈ S, ∑ B ∈ S, (G * Q).eval ((w - #(A ∩ B) : ℕ) : ℝ) := by
          rw [cw_delsarte_indicator_sum S hSw (fun d => (G * Q).eval (d : ℝ))]
          sum_ring [dotProduct, Matrix.mulVec, v, hM_eval]
        linarith

/-- Product-form Delsarte LP bound for binary constant-weight codes of weight `w`. -/
theorem cw_bitstring_delsarte_lp_bound_prod {n w : ℕ} (hw : 2 * w ≤ n)
    (C : Finset (Fin n → Bool)) (hCw : ∀ u ∈ C, BitString.weight u = w)
    {g r : ℕ → ℝ} (hg : ∀ k ∈ range (w + 1), 0 ≤ g k) (hr : ∀ k ∈ range (w + 1), 0 ≤ r k)
    (hc0 : 0 < ∑ k ∈ range (w + 1), g k * r k / hahnMult n k)
    {G Q : Polynomial ℝ}
    (hG : G = ∑ k ∈ range (w + 1), Polynomial.C (g k) * hahnQNorm n w k)
    (hQ : Q = ∑ k ∈ range (w + 1), Polynomial.C (r k) * hahnQNorm n w k)
    (hGQ_nonpos : ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      (G * Q).eval ((hammingDist u v / 2 : ℕ) : ℝ) ≤ 0) :
    (C.card : ℝ) ≤ (G.eval 0 * Q.eval 0) / ∑ k ∈ range (w + 1), g k * r k / hahnMult n k := by
  obtain ⟨hcard_eq, hSw, hS_nonpos⟩ := cw_support_image_spec C hCw hGQ_nonpos
  have hbd :=
    cw_delsarte_lp_bound_prod hw (C.image BitString.supportEquiv) hSw hg hr hc0 hG hQ hS_nonpos
  rwa [hcard_eq] at hbd

end JohnsonAssociationScheme

end Cslib.Code
