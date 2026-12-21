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
    let A : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ := fun k a =>
      hahnMult n k / (n.choose w : ℝ) * hahnWeight n w a * (hahnQNorm n w k).eval (a : ℝ)
    let B : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ := fun a ℓ => (hahnQNorm n w ℓ).eval (a : ℝ)
    have hAB : A * B = 1 := by
      ext k ℓ
      rw [Matrix.mul_apply, Matrix.one_apply, show ∑ a : Fin (w + 1), A k a * B a ℓ =
          hahnMult n k / (n.choose w : ℝ) * ∑ a ∈ range (w + 1), hahnWeight n w a *
            (hahnQNorm n w k).eval (a : ℝ) * (hahnQNorm n w ℓ).eval (a : ℝ) by
        rw [← Fin.sum_univ_eq_sum_range]
        sum_ring [A, B]]
      split_ifs with h
      · subst h
        have _ : 0 < hahnMult n k := by grind
        rw [show ∑ a ∈ range (w + 1), _ = (n.choose w : ℝ) / hahnMult n k from
          (by sum_ring : ∑ a ∈ range (w + 1), _ = _).trans
            (sum_hahnWeight_mul_hahnQNorm_sq (Nat.lt_succ_iff.mp k.isLt) hw)]
        field_simp
      · rw [sum_hahnWeight_mul_hahnQNorm_ne (Nat.lt_succ_iff.mp k.isLt)
          (Nat.lt_succ_iff.mp ℓ.isLt) hw (Fin.val_ne_of_ne h), mul_zero]
    have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
    have hent := congrFun (congrFun hBA ⟨i, Nat.lt_succ_of_le hi⟩) ⟨0, Nat.succ_pos w⟩
    rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.ne_of_val_ne hipos.ne')] at hent
    refine (mul_eq_zero.mp (?_ : (n.choose w : ℝ)⁻¹ * _ = 0)).resolve_left (inv_ne_zero hC_pos.ne')
    rw [← hent, ← Fin.sum_univ_eq_sum_range]
    sum_ring [A, B, hahnQ_eval, Nat.cast_zero, hahnWeight_zero, hahnQNorm_eval_zero]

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
  have hA := A.property
  simp only [johnsonNbr, ite_mul, one_mul, zero_mul, ← sum_filter]
  symm
  refine Finset.sum_bij
    (fun q hq => (⟨insert q.2 (A.val.erase q.1), by
      simp only [mem_product, mem_sdiff, mem_univ, true_and] at hq
      finset_card⟩ : JVertex n w))
    (fun q hq => by
      simp only [mem_product, mem_sdiff, mem_univ, true_and, mem_filter] at hq ⊢
      finset_card)
    (fun q₁ hq₁ q₂ hq₂ heq => by
      have hm := Finset.ext_iff.mp (congrArg Subtype.val heq)
      have h1 := hm q₁.1
      have h2 := hm q₁.2
      simp only [mem_product, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase] at hq₁ hq₂ h1 h2
      exact Prod.ext (by grind) (by grind))
    (fun C hC => by
      have hC1 := (mem_filter.mp hC).2
      have hCp := C.property
      obtain ⟨b, hb⟩ := card_eq_one.mp (by finset_card : #(A.val \ C.val) = 1)
      obtain ⟨c, hc⟩ := card_eq_one.mp (by finset_card : #(C.val \ A.val) = 1)
      have hbm : b ∈ A.val \ C.val := hb ▸ mem_singleton_self b
      have hcm : c ∈ C.val \ A.val := hc ▸ mem_singleton_self c
      refine ⟨(b, c), mem_product.mpr ⟨(mem_sdiff.mp hbm).1,
        mem_sdiff.mpr ⟨mem_univ c, (mem_sdiff.mp hcm).2⟩⟩, Subtype.ext (Finset.ext fun x => ?_)⟩
      have h1 := Finset.ext_iff.mp hb x
      have h2 := Finset.ext_iff.mp hc x
      simp only [mem_insert, mem_erase, mem_sdiff, mem_singleton] at h1 h2 hbm hcm ⊢; grind)
    (fun _ _ => rfl)

private theorem johnsonNbr_eval_sum {n w : ℕ} (hw : 2 * w ≤ n) (A B : JVertex n w)
    (p : Polynomial ℝ) :
    ∑ C : JVertex n w, johnsonNbr n w A C * p.eval (((w - #(C.val ∩ B.val) : ℕ) : ℝ)) =
      (johnsonDiffOp n w p).eval (((w - #(A.val ∩ B.val) : ℕ) : ℝ)) := by
  set i : ℕ := w - #(A.val ∩ B.val) with hi
  have hA := A.property
  have hB := B.property
  have hblk (S₁ S₂ : Finset (Fin n)) (d : ℕ) (v : ℝ)
      (hd : ∀ b ∈ S₁, ∀ c ∈ S₂, w - #(insert c (A.val.erase b) ∩ B.val) = d)
      (hv : S₁.Nonempty → (d : ℝ) = v) :
      ∑ b ∈ S₁, ∑ c ∈ S₂, p.eval (((w - #(insert c (A.val.erase b) ∩ B.val) : ℕ) : ℝ)) =
        (#S₁ : ℝ) * (#S₂ : ℝ) * p.eval v := by
    rcases S₁.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [sum_congr rfl fun b hb => sum_congr rfl fun c hc => by rw [hd b hb c hc, hv hne]]
      simp [mul_assoc]
  have hsplit (S : Finset (Fin n)) (g : Fin n → ℝ) :
      ∑ x ∈ S, g x = ∑ x ∈ S ∩ B.val, g x + ∑ x ∈ S \ B.val, g x := by
    rw [← sum_sdiff inter_subset_left, sdiff_inter_self_left, add_comm]
  rw [johnsonNbr_sum_eq_product A B p, sum_product]
  simp_rw [hsplit (univ \ A.val)]
  rw [sum_add_distrib, hsplit A.val, hsplit A.val,
    hblk _ _ i i (fun b hb c hc => by
      simp only [mem_inter, mem_sdiff, mem_univ, true_and] at hb hc; finset_card [hi]) fun _ => rfl,
    hblk _ _ (i - 1) ((i : ℝ) - 1) (fun b hb c hc => by
      simp only [mem_inter, mem_sdiff, mem_univ, true_and] at hb hc; finset_card [hi])
      fun ⟨_, hb⟩ => by
        simp only [mem_sdiff] at hb
        rw [Nat.cast_sub (by finset_card [hi] : 1 ≤ i), Nat.cast_one],
    hblk _ _ (i + 1) ((i : ℝ) + 1) (fun b hb c hc => by
      simp only [mem_inter, mem_sdiff, mem_univ, true_and] at hb hc; finset_card [hi])
      fun _ => by simp,
    hblk _ _ i i (fun b hb c hc => by
      simp only [mem_sdiff, mem_univ, true_and] at hb hc; finset_card [hi]) fun _ => rfl,
    show #(A.val ∩ B.val) = w - i by finset_card [hi],
    show #(A.val \ B.val) = i by finset_card [hi],
    show #((univ \ A.val) ∩ B.val) = i by finset_card [hi],
    show #((univ \ A.val) \ B.val) = n - (w + i) by finset_card [hi],
    Nat.cast_sub (Nat.sub_le w _), Nat.cast_sub (by finset_card [hi] : w + i ≤ n), Nat.cast_add]
  simp only [johnsonDiffOp_eval (show w ≤ n by omega)]; ring

private theorem johnsonNbr_mul_hahnMat {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    johnsonNbr n w * hahnMat n w k = johnsonEigenval n w k • hahnMat n w k := by
  ext A B
  simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hahnMat,
    johnsonDiffOp_hahnQ hk hw, eval_mul, eval_C] using johnsonNbr_eval_sum hw A B (hahnQ n w k)

private theorem hahnMat_mul_eq_zero {n w k ℓ : ℕ} (hk : k ≤ w) (hℓ : ℓ ≤ w) (hw : 2 * w ≤ n)
    (hne : k ≠ ℓ) : hahnMat n w k * hahnMat n w ℓ = 0 := by
  have hsymL : hahnMat n w k * johnsonNbr n w = johnsonEigenval n w k • hahnMat n w k := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, johnsonNbr_transpose,
      hahnMat_transpose] using congrArg Matrix.transpose (johnsonNbr_mul_hahnMat hk hw)
  refine (smul_eq_zero.mp (?_ : (johnsonEigenval n w k - johnsonEigenval n w ℓ) •
    (hahnMat n w k * hahnMat n w ℓ) = 0)).resolve_left
    (johnsonEigenval_sub_ne_zero (by omega) hne)
  rw [sub_smul, ← smul_mul_assoc, ← hsymL, Matrix.mul_assoc, johnsonNbr_mul_hahnMat hℓ hw,
    mul_smul_comm, sub_self]

private theorem sum_hahnMat {n w : ℕ} (hw : 2 * w ≤ n) :
    ∑ k ∈ range (w + 1), hahnMat n w k =
      (n.choose w : ℝ) • (1 : Matrix (JVertex n w) (JVertex n w) ℝ) := by
  ext A B
  have hA := A.property
  have hB := B.property
  have heq : w - #(A.val ∩ B.val) = 0 ↔ A = B :=
    ⟨fun _ => Subtype.ext (by finset_card), fun h => by subst h; finset_card⟩
  simp [Matrix.one_apply, hahnMat, sum_hahnQ_eval_eq (Nat.sub_le _ _) hw, heq]

private theorem hahnMat_mul_self {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnMat n w k * hahnMat n w k = (n.choose w : ℝ) • hahnMat n w k := by
  have h1 : hahnMat n w k * ∑ ℓ ∈ range (w + 1), hahnMat n w ℓ =
      (n.choose w : ℝ) • hahnMat n w k := by
    rw [sum_hahnMat hw, mul_smul_comm, Matrix.mul_one]
  rw [Matrix.mul_sum, sum_eq_single k] at h1
  · exact h1
  · exact fun ℓ hℓ hℓk => hahnMat_mul_eq_zero hk (Nat.lt_succ_iff.mp (mem_range.mp hℓ)) hw hℓk.symm
  · simp [Nat.lt_succ_of_le hk]

/-- The normalized Hahn kernel matrix on `w`-subsets of `Fin n` is positive semidefinite for every
`k ≤ w` and `2 * w ≤ n`. -/
theorem sum_sum_hahnQNorm_nonneg {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n)
    (u : {A : Finset (Fin n) // A.card = w} → ℝ) :
    0 ≤ ∑ A, ∑ B, u A * (hahnQNorm n w k).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) * u B := by
  have hposQ : 0 ≤ dotProduct u ((hahnMat n w k).mulVec u) :=
    nonneg_of_mul_nonneg_right
      (by
        rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, ← hahnMat_mul_self hk hw,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hahnMat_transpose]
        exact sum_nonneg fun _ _ => mul_self_nonneg _)
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  refine nonneg_of_mul_nonneg_right ?_ (hahnMult_pos (n := n) (k := k) (by omega))
  rwa [show hahnMult n k * _ = dotProduct u ((hahnMat n w k).mulVec u) by
    sum_ring [dotProduct, Matrix.mulVec, hahnMat, hahnQ_eval]]

private theorem eval_zero_nonneg_of_hahnQNorm_sum {n w m : ℕ} {c : ℕ → ℝ} {P : Polynomial ℝ}
    (hc : ∀ k ∈ range (m + 1), 0 ≤ c k)
    (hP : P = ∑ k ∈ range (m + 1), C (c k) * hahnQNorm n w k) :
    0 ≤ P.eval 0 := by
  rw [hP, eval_sum_hahnQNorm]
  exact sum_nonneg fun k hk => by simp [hc k hk]

private theorem sum_eq_sum_JVertex_ite {n w : ℕ} (S : Finset (Finset (Fin n)))
    (hSw : ∀ A ∈ S, A.card = w) (g : Finset (Fin n) → ℝ) :
    ∑ A ∈ S, g A = ∑ A : JVertex n w, (if A.val ∈ S then (1 : ℝ) else 0) * g A.val := by
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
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
  simp_rw [sum_eq_sum_JVertex_ite S hSw (fun B => f (w - #(_ ∩ B)))]
  sum_ring

private theorem cw_delsarte_quad_lp_bound {n w : ℕ} (S : Finset (Finset (Fin n)))
    (hSw : ∀ A ∈ S, A.card = w) {f : ℕ → ℝ} {c0 : ℝ} (hc0 : 0 < c0) (hf0 : 0 ≤ f 0)
    (hf_nonpos : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → f (w - #(A ∩ B)) ≤ 0)
    (hlo : S.Nonempty → c0 * (S.card : ℝ) ^ 2 ≤ ∑ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B))) :
    (S.card : ℝ) ≤ f 0 / c0 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simpa using div_nonneg hf0 hc0.le
  · have hup : ∑ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B)) ≤ (S.card : ℝ) * f 0 :=
      (sum_le_sum (g := fun _ => f 0) fun A hA => by
        rw [← add_sum_erase S _ hA, inter_self, hSw A hA, tsub_self]
        linarith [sum_nonpos fun B hB =>
          hf_nonpos A hA B (mem_of_mem_erase hB) (mem_erase.mp hB).1.symm]).trans_eq (by simp)
    exact (le_div_iff₀ hc0).mpr <| le_of_mul_le_mul_left
      (by nlinarith [hlo hSne]) (Nat.cast_pos.mpr hSne.card_pos)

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
      rw [show ∑ A ∈ S, ∑ B ∈ S, P.eval ((w - #(A ∩ B) : ℕ) : ℝ) =
          ∑ k ∈ range (m + 1), c k * ∑ A ∈ S, ∑ B ∈ S,
            (hahnQNorm n w k).eval ((w - #(A ∩ B) : ℕ) : ℝ) by sum_ring [hP, eval_sum_hahnQNorm],
        sum_range_succ',
        show ∑ A ∈ S, ∑ B ∈ S, (hahnQNorm n w 0).eval ((w - #(A ∩ B) : ℕ) : ℝ) =
          (S.card : ℝ) ^ 2 by simp [pow_two]]
      refine le_add_of_nonneg_left (sum_nonneg fun k hk =>
        mul_nonneg (hc (k + 1) (by simp [mem_range.mp hk])) ?_)
      rw [cw_delsarte_indicator_sum S hSw (fun d => (hahnQNorm n w (k + 1)).eval (d : ℝ))]
      exact sum_sum_hahnQNorm_nonneg (by have := mem_range.mp hk; omega) hw _

/-- For constant-weight binary words of weight `w`, their Hamming distance equals
`2 * (w - #(supportEquiv u ∩ supportEquiv v))`. -/
theorem hammingDist_eq_two_mul_sub_card_inter_supportEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℕ} {u v : ι → Bool} (hu : BitString.weight u = w) (hv : BitString.weight v = w) :
    hammingDist u v = 2 * (w - #(BitString.supportEquiv u ∩ BitString.supportEquiv v)) := by
  have : hammingDist u v = #((BitString.supportEquiv u \ BitString.supportEquiv v) ∪
      (BitString.supportEquiv v \ BitString.supportEquiv u)) :=
    congrArg Finset.card (Finset.ext fun i => by
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, BitString.mem_supportEquiv]
      cases u i <;> cases v i <;> decide)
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
  refine ⟨card_image_of_injective C BitString.supportEquiv.injective, forall_mem_image.mpr hCw,
    forall_mem_image.mpr fun u hu => forall_mem_image.mpr fun v hv hne => ?_⟩
  have := hammingDist_eq_two_mul_sub_card_inter_supportEquiv (hCw u hu) (hCw v hv)
  rw [show w - #(BitString.supportEquiv u ∩ BitString.supportEquiv v) =
    hammingDist u v / 2 by omega]
  exact hP_nonpos u hu v hv (mt (congrArg BitString.supportEquiv) hne)

/-- Delsarte's linear-programming bound for binary constant-weight codes of weight `w`. -/
theorem cw_bitstring_delsarte_lp_bound {n w m : ℕ} (hm : m ≤ w) (hw : 2 * w ≤ n)
    (C : Finset (Fin n → Bool)) (hCw : ∀ u ∈ C, BitString.weight u = w)
    {c : ℕ → ℝ} (hc0 : 0 < c 0) (hc : ∀ k ∈ range (m + 1), 0 ≤ c k)
    {P : Polynomial ℝ} (hP : P = ∑ k ∈ range (m + 1), Polynomial.C (c k) * hahnQNorm n w k)
    (hP_nonpos : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → P.eval ((hammingDist u v / 2 : ℕ) : ℝ) ≤ 0) :
    (C.card : ℝ) ≤ P.eval 0 / c 0 := by
  obtain ⟨hcard_eq, hSw, hS_nonpos⟩ := cw_support_image_spec C hCw hP_nonpos
  exact hcard_eq ▸
    cw_delsarte_lp_bound hm hw (C.image BitString.supportEquiv) hSw hc0 hc hP hS_nonpos

private theorem hahnMat_schur_psd {n w k ℓ : ℕ} (hk : k ≤ w) (hℓ : ℓ ≤ w) (hw : 2 * w ≤ n)
    (u : JVertex n w → ℝ) :
    0 ≤ ∑ A, ∑ B, u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B := by
  have hgram (r : ℕ) (hr : r ≤ w) (A B : JVertex n w) :
      (n.choose w : ℝ) * hahnMat n w r A B =
        ∑ C : JVertex n w, hahnMat n w r A C * hahnMat n w r B C := by
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hahnMat, inter_comm B.val] using
      (congrFun (congrFun (hahnMat_mul_self hr hw) A) B).symm
  refine nonneg_of_mul_nonneg_right ?_
    (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos (show w ≤ n by omega))))
  rw [show (n.choose w : ℝ) ^ 2 * _ = ∑ A, ∑ B, ∑ C : JVertex n w, ∑ D : JVertex n w,
        (u A * hahnMat n w k A C * hahnMat n w ℓ A D) *
          (u B * hahnMat n w k B C * hahnMat n w ℓ B D) by
        rw [show (n.choose w : ℝ) ^ 2 * _ = ∑ A, ∑ B, u A * ((n.choose w : ℝ) * hahnMat n w k A B) *
            ((n.choose w : ℝ) * hahnMat n w ℓ A B) * u B by sum_ring]
        simp_rw [hgram k hk, hgram ℓ hℓ]
        sum_ring,
    sum_congr rfl fun _ _ => sum_comm, sum_comm,
    sum_congr rfl fun C _ => (by sum_ring : ∑ A, ∑ B, ∑ D, _ =
      ∑ D, (∑ A, u A * hahnMat n w k A C * hahnMat n w ℓ A D) ^ 2)]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem hahnMat_eval_sum {n w m : ℕ} (hm : m ≤ w) (hw : 2 * w ≤ n) {f : ℕ → ℝ}
    {P : Polynomial ℝ} (hP : P = ∑ k ∈ range (m + 1), C (f k) * hahnQNorm n w k)
    (A B : JVertex n w) :
    P.eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) =
      ∑ k ∈ range (m + 1), (f k / hahnMult n k) * hahnMat n w k A B := by
  rw [hP, eval_sum_hahnQNorm]
  refine sum_congr rfl fun k hk => ?_
  have _ : hahnMult n k ≠ 0 := by grind [mem_range.mp hk]
  simp only [hahnMat, hahnQ_eval]
  field_simp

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
  let F (A B : JVertex n w) : ℝ := (G * Q).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ)
  simpa only [Nat.cast_zero, eval_mul] using
    cw_delsarte_quad_lp_bound S hSw (f := fun d => (G * Q).eval (d : ℝ)) hc0
      (by
        simpa only [Nat.cast_zero, eval_mul] using mul_nonneg
          (eval_zero_nonneg_of_hahnQNorm_sum hg hG) (eval_zero_nonneg_of_hahnQNorm_sum hr hQ))
      hGQ_nonpos fun _ => by
        have _ : (0 : ℝ) < n.choose w := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hF_exp (A B : JVertex n w) : F A B = ∑ k ∈ range (w + 1), ∑ ℓ ∈ range (w + 1),
            (g k / hahnMult n k) * (r ℓ / hahnMult n ℓ) *
              (hahnMat n w k A B * hahnMat n w ℓ A B) := by
          sum_ring [F, eval_mul, hahnMat_eval_sum le_rfl hw hG, hahnMat_eval_sum le_rfl hw hQ]
        have hrow (A : JVertex n w) : ∑ B : JVertex n w, F A B = (n.choose w : ℝ) * c0 := by
          rw [show ∑ B : JVertex n w, F A B = ∑ k ∈ range (w + 1), ∑ ℓ ∈ range (w + 1),
              (g k / hahnMult n k) * (r ℓ / hahnMult n ℓ) * (hahnMat n w k * hahnMat n w ℓ) A A by
            simp_rw [hF_exp, Matrix.mul_apply, hahnMat, inter_comm _ A.val]
            sum_ring, mul_sum]
          refine sum_congr rfl fun k hk => ?_
          have hkw : k ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have _ : hahnMult n k ≠ 0 := by grind
          rw [sum_eq_single k (fun ℓ hℓ hℓk => by
              rw [hahnMat_mul_eq_zero hkw (Nat.lt_succ_iff.mp (mem_range.mp hℓ)) hw hℓk.symm,
                Matrix.zero_apply, mul_zero]) (absurd hk), hahnMat_mul_self hkw hw]
          simp only [Matrix.smul_apply, smul_eq_mul, hahnMat, inter_self, A.property, tsub_self,
            Nat.cast_zero, hahnQ_eval_zero]
          field_simp
        let v : JVertex n w → ℝ := fun A => if A.val ∈ S then 1 else 0
        let t : ℝ := (S.card : ℝ) / (n.choose w : ℝ)
        refine sub_nonneg.mp <| (show 0 ≤ ∑ A : JVertex n w, ∑ B : JVertex n w,
            (v A - t) * F A B * (v B - t) by
          rw [show ∑ A, ∑ B, (v A - t) * F A B * (v B - t) = ∑ k ∈ range (w + 1),
              ∑ ℓ ∈ range (w + 1), (g k / hahnMult n k) * (r ℓ / hahnMult n ℓ) *
                ∑ A, ∑ B, (v A - t) * hahnMat n w k A B * hahnMat n w ℓ A B * (v B - t) by
            sum_ring [hF_exp]]
          exact sum_nonneg fun k hk => sum_nonneg fun ℓ hℓ => mul_nonneg
            (mul_nonneg (div_nonneg (hg k hk) (by grind [mem_range.mp hk]))
              (div_nonneg (hr ℓ hℓ) (by grind [mem_range.mp hℓ])))
            (hahnMat_schur_psd (Nat.lt_succ_iff.mp (mem_range.mp hk))
              (Nat.lt_succ_iff.mp (mem_range.mp hℓ)) hw _)).trans_eq ?_
        rw [show ∑ A : JVertex n w, ∑ B : JVertex n w, (v A - t) * F A B * (v B - t) =
            (∑ A, ∑ B, v A * F A B * v B) - t * (∑ A, v A * ∑ B, F A B) -
              t * (∑ A, ∑ B, F A B * v B) + t ^ 2 * ∑ A, ∑ B, F A B by sum_ring,
          show ∑ A, ∑ B, F A B * v B = ∑ B, v B * ∑ A, F B A from
            sum_comm.trans (by simp only [F, inter_comm, mul_comm, mul_sum]),
          show ∑ A, ∑ B, v A * F A B * v B = _ from
            (cw_delsarte_indicator_sum S hSw (fun d => (G * Q).eval (d : ℝ))).symm]
        simp only [hrow, ← sum_mul, sum_const, card_univ, nsmul_eq_mul,
          show ∑ A : JVertex n w, v A = (S.card : ℝ) by
            simpa [v] using (sum_eq_sum_JVertex_ite S hSw (fun _ => 1)).symm,
          show (Fintype.card (JVertex n w) : ℝ) = (n.choose w : ℝ) by
            exact_mod_cast (Fintype.card_of_subtype (univ.powersetCard w) (by simp)).trans
              (by simp), t]
        field_simp
        ring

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
  exact hcard_eq ▸ cw_delsarte_lp_bound_prod hw (C.image BitString.supportEquiv) hSw hg hr hc0
    hG hQ hS_nonpos

end JohnsonAssociationScheme

end Cslib.Code
