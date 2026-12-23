/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pole-Blowup Amplification and Newton–Vieta Power-Sum Identities

This module develops the purely algebraic and analytic tools used to convert coarse Stepanov
extension bounds into sharp Weil eigenvalue bounds:

* **Finite geometric-sum pole-blowup amplification (`pole_blowup_norm_le`):** if a power sum
  `∑ j, α j ^ m` satisfies `‖∑ j, α j ^ m‖ ≤ C * R ^ m` for all sufficiently large `m`, then every
  eigenvalue satisfies `‖α j‖ ≤ R`.
* **Linear factorization and universal Newton–Girard identities:** linear splitting over any
  algebraically closed field, the universal Newton–Vieta recurrence via the logarithmic derivative
  of `∏ i, (1 - C (α i) * X)`, power-sum recovery from multiplicative recurrences, top-coefficient
  isolation for root power sums, and Vieta formulas for sums and reciprocal sums of multiset roots.

## Main results

* `Cslib.NumberTheory.pole_blowup_norm_le`: elementary pole-blowup amplification for complex power
  sums.
* `Cslib.NumberTheory.exists_frobenius_roots_of_finite_L_poly`: factors a terminating degree-`D`
  Carlitz `L`-polynomial and recovers its reciprocal root power sums.
* `Cslib.NumberTheory.power_sum_top_isolation`: isolates the dependence of the `d`-th root power
  sum on the `(n - d)`-th polynomial coefficient.
* `Cslib.NumberTheory.multiset_prod_roots_sum_and_inv_sum`: Vieta formulas for the sum and
  reciprocal sum of a multiset of roots.

## References

* L. Carlitz, *Kloosterman sums and finite field extensions*, Acta Arith. 16 (1969), 179–194.
* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

section PolyUtils

variable {R ι : Type*} [Semiring R]

/-- Bound on the `natDegree` of a product from bounds on the factors. -/
theorem natDegree_mul_le_of_le {A B : R[X]} {a b : ℕ}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    (A * B).natDegree ≤ a + b :=
  natDegree_mul_le.trans (Nat.add_le_add hA hB)

/-- Strict `natDegree` bound for a finite sum of polynomials. -/
theorem natDegree_sum_lt (s : Finset ι) (f : ι → R[X])
    {b : ℕ} (hb : 0 < b) (hf : ∀ i ∈ s, (f i).natDegree < b) :
    (∑ i ∈ s, f i).natDegree < b := by
  have := natDegree_sum_le_of_forall_le s f fun i hi => Nat.le_sub_one_of_lt (hf i hi)
  omega

end PolyUtils

/-- Elementary finite-geometric-sum pole-blowup amplification: if `‖∑ j, α j ^ m‖ ≤ C * R ^ m` for
all `m ≥ m₀` with `R > 0`, then `‖α j₀‖ ≤ R` for every `j₀`. -/
theorem pole_blowup_norm_le {k : ℕ} (α : Fin k → ℂ) {C R : ℝ}
    (hR : 0 < R) {m₀ : ℕ}
    (hpow : ∀ m : ℕ, m₀ ≤ m → ‖∑ j : Fin k, α j ^ m‖ ≤ C * R ^ m) :
    ∀ j₀ : Fin k, ‖α j₀‖ ≤ R := by
  classical
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hpow m₀ le_rfl)) (pow_pos hR m₀)
  intro j₀
  by_contra! hgt
  let ρ : ℝ := univ.sup' ⟨j₀, mem_univ j₀⟩ fun j => ‖α j‖
  have hR_lt_ρ : R < ρ := hgt.trans_le (le_sup' (fun j => ‖α j‖) (mem_univ j₀))
  have hρ_pos : 0 < ρ := hR.trans hR_lt_ρ
  obtain ⟨j_max, _, hj_max⟩ := exists_mem_eq_sup' ⟨j₀, mem_univ j₀⟩ fun j => ‖α j‖
  let β : ℂ := α j_max
  have hβ_norm : ‖β‖ = ρ := hj_max.symm
  have hβ_ne : β ≠ 0 := norm_ne_zero_iff.mp (hβ_norm.trans_ne hρ_pos.ne')
  let w : Fin k → ℂ := fun j => α j * β⁻¹
  have hw_le : ∀ j, ‖w j‖ ≤ 1 := fun j => by
    rw [norm_mul, norm_inv, hβ_norm]
    exact (mul_le_mul_of_nonneg_right (le_sup' (fun i => ‖α i‖) (mem_univ j))
      (inv_nonneg.mpr hρ_pos.le)).trans_eq (mul_inv_cancel₀ hρ_pos.ne')
  let S_eq := univ.filter fun j : Fin k => w j = 1
  let S_ne := univ.filter fun j : Fin k => w j ≠ 1
  have hS_pos : (1 : ℝ) ≤ #S_eq := by
    exact_mod_cast card_pos.mpr ⟨j_max, mem_filter.mpr ⟨mem_univ _, mul_inv_cancel₀ hβ_ne⟩⟩
  let q : ℝ := R / ρ
  have hq_nn : 0 ≤ q := div_nonneg hR.le hρ_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hρ_pos).mpr hR_lt_ρ
  let B : ℝ := C / (1 - q) + ∑ j ∈ S_ne, 2 / ‖1 - w j‖
  have hN_le : ∀ N : ℕ, (N : ℝ) ≤ B := fun N => by
    let F_N : ℂ := ∑ m ∈ range N, ∑ j : Fin k, w j ^ (m₀ + m)
    have hsplit : F_N = (#S_eq : ℂ) * N + ∑ j ∈ S_ne, ∑ m ∈ range N, w j ^ (m₀ + m) := by
      dsimp only [F_N]
      rw [sum_comm, ← sum_filter_add_sum_filter_not univ (fun j : Fin k => w j = 1)]
      congr 1
      rw [sum_congr rfl (g := fun _ => (N : ℂ)) fun j hj => by simp [(mem_filter.mp hj).2],
        sum_const, nsmul_eq_mul]
    have hne_le : ‖∑ j ∈ S_ne, ∑ m ∈ range N, w j ^ (m₀ + m)‖ ≤ ∑ j ∈ S_ne, 2 / ‖1 - w j‖ :=
      (norm_sum_le _ _).trans <| sum_le_sum fun j hj =>
        (le_div_iff₀' (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_filter.mp hj).2.symm))).mpr <| by
          simp_rw [pow_add, ← mul_sum]
          rw [← norm_mul, mul_left_comm, mul_comm (1 - w j), geom_sum_mul_neg, norm_mul]
          have hw0 : ‖w j ^ m₀‖ ≤ 1 :=
            (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (hw_le j))
          have hwN : ‖1 - w j ^ N‖ ≤ 2 := (norm_sub_le _ _).trans <| by
            rw [norm_one, norm_pow]
            linarith [pow_le_one₀ (n := N) (norm_nonneg _) (hw_le j)]
          nlinarith [norm_nonneg (w j ^ m₀), norm_nonneg (1 - w j ^ N)]
    have hFN_le : ‖F_N‖ ≤ C / (1 - q) := by
      have hterm : ∀ m ∈ range N, ‖∑ j : Fin k, w j ^ (m₀ + m)‖ ≤ C * q ^ (m₀ + m) :=
        fun m _ => by
          rw [show (∑ j, w j ^ (m₀ + m)) = (∑ j, α j ^ (m₀ + m)) * β⁻¹ ^ (m₀ + m) by
            simp_rw [w, mul_pow, ← sum_mul], norm_mul, norm_pow, norm_inv, hβ_norm]
          exact (mul_le_mul_of_nonneg_right (hpow _ (Nat.le_add_right m₀ m))
            (by positivity)).trans_eq (by rw [show q = R * ρ⁻¹ from div_eq_mul_inv R ρ,
              mul_pow, mul_assoc])
      have hgeom : ∑ m ∈ range N, q ^ m ≤ 1 / (1 - q) :=
        (le_div_iff₀' (sub_pos.mpr hq_lt1)).mpr <| by
          rw [mul_comm, geom_sum_mul_neg]
          linarith [pow_nonneg hq_nn N]
      refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
      simp_rw [pow_add, ← mul_assoc, ← mul_sum]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hq_nn hq_lt1.le) hC) hgeom
        (sum_nonneg fun _ _ => pow_nonneg hq_nn _) (mul_nonneg hC zero_le_one)).trans_eq (by ring)
    have hSN : (#S_eq : ℝ) * N ≤ ‖F_N‖ + ∑ j ∈ S_ne, 2 / ‖1 - w j‖ := by
      rw [← show ‖(#S_eq : ℂ) * N‖ = (#S_eq : ℝ) * N by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast], eq_sub_of_add_eq hsplit.symm]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hne_le)
    linarith [mul_le_mul_of_nonneg_right hS_pos (Nat.cast_nonneg N)]
  obtain ⟨N_bad, hlt⟩ := exists_nat_gt B
  exact not_lt_of_ge (hN_le N_bad) hlt

private noncomputable def revLinearProd {R : Type*} [CommRing R] {D : ℕ} (α : Fin D → R) : R[X] :=
  ∏ i : Fin D, (1 - C (α i) * X)

private theorem coeff_revLinearProd {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ {D : ℕ} (α : Fin D → R) (k : ℕ),
      (revLinearProd α).coeff k =
        if k ≤ D then (∏ i : Fin D, (X - C (α i))).coeff (D - k) else 0
  | 0, _, k => by
    simp only [revLinearProd, Fin.prod_univ_zero]
    rcases k with _ | k <;> simp [coeff_one]
  | D + 1, α, k => by
    let α' : Fin D → R := fun i => α i.succ
    have hQ : revLinearProd α = (1 - C (α 0) * X) * revLinearProd α' := Fin.prod_univ_succ _
    have hP : (∏ i : Fin (D + 1), (X - C (α i))) = (X - C (α 0)) * ∏ i : Fin D, (X - C (α' i)) :=
      Fin.prod_univ_succ _
    rcases k with _ | k
    · have hm : (∏ i : Fin (D + 1), (X - C (α i))).Monic :=
        monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)
      have hd : (∏ i : Fin (D + 1), (X - C (α i))).natDegree = D + 1 := by
        simp [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)]
      have hc := (congrArg ((∏ i : Fin (D + 1), (X - C (α i))).coeff) hd).symm.trans
        hm.coeff_natDegree
      rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero, hc]
      simp [revLinearProd, coeff_zero_eq_eval_zero, eval_prod]
    · rw [hQ, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul,
        coeff_revLinearProd α' (k + 1), coeff_revLinearProd α' k]
      by_cases hk : k < D
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), hP,
          sub_mul, coeff_sub, coeff_C_mul, show D + 1 - (k + 1) = D - (k + 1) + 1 by omega,
          coeff_X_mul, show D - (k + 1) + 1 = D - k by omega]
      · by_cases hkD : k = D
        · subst hkD
          rw [ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_left le_rfl, Nat.sub_self,
            Nat.sub_self, zero_sub, hP, sub_mul, coeff_sub, coeff_X_mul_zero, zero_sub, coeff_C_mul]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            mul_zero, sub_zero]

private theorem exists_algClosed_linear_factors {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (D : ℕ) (P : K[X]), P.Monic → P.natDegree = D →
      ∃ α : Fin D → K, P = ∏ i : Fin D, (X - C (α i)) ∧
        ∀ m : ℕ, (P.roots.map (· ^ m)).sum = ∑ i : Fin D, (α i) ^ m
  | 0, P, hmon, hdeg => by
    have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hmon hdeg
    exact ⟨Fin.elim0, by rw [hP1, Fin.prod_univ_zero], fun m => by simp [hP1]⟩
  | D + 1, P, hmon, hdeg => by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
      (degree_eq_natDegree hmon.ne_zero ▸ hdeg ▸ Nat.cast_ne_zero.mpr D.succ_ne_zero)
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hr
    have hX_mon : (X - C r : K[X]).Monic := monic_X_sub_C r
    have hQ_mon : Q.Monic := hX_mon.of_mul_monic_left (hPQ ▸ hmon)
    have hQ_deg : Q.natDegree = D := Nat.succ_injective <| by
      simpa [natDegree_mul hX_mon.ne_zero hQ_mon.ne_zero, add_comm] using
        (congrArg natDegree hPQ).symm.trans hdeg
    obtain ⟨α', hQ_eq, hQ_sum⟩ := exists_algClosed_linear_factors D Q hQ_mon hQ_deg
    refine ⟨Fin.cons r α', ?_, fun m => ?_⟩
    · rw [Fin.prod_univ_succ, Fin.cons_zero]
      simpa only [Fin.cons_succ, ← hQ_eq] using hPQ
    · rw [hPQ, roots_mul (mul_ne_zero hX_mon.ne_zero hQ_mon.ne_zero), roots_X_sub_C,
        Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
        hQ_sum m, Fin.sum_univ_succ, Fin.cons_zero]
      rfl

private theorem newton_vieta_identity {R : Type*} [CommRing R]
    (D : ℕ) (α : Fin D → R) (n : ℕ) (hn1 : 1 ≤ n) :
    (n : R) * (revLinearProd α).coeff n +
      ∑ m ∈ Ico 1 (n + 1), (∑ i : Fin D, (α i) ^ m) * (revLinearProd α).coeff (n - m) = 0 := by
  let Q := revLinearProd α
  have hderiv_coeff : (derivative Q).coeff (n - 1) = (n : R) * Q.coeff n := by
    rw [coeff_derivative, show n - 1 + 1 = n by omega, mul_comm,
      ← Nat.cast_add_one, show n - 1 + 1 = n by omega]
  have hterm (i : Fin D) :
      ((∏ j ∈ univ.erase i, (1 - C (α j) * X)) * (-C (α i))).coeff (n - 1) =
        -∑ r ∈ range n, α i ^ (r + 1) * Q.coeff (n - 1 - r) := by
    let Qi := ∏ j ∈ univ.erase i, (1 - C (α j) * X)
    have hQi : Q = (1 - C (α i) * X) * Qi := (mul_prod_erase univ _ (mem_univ i)).symm
    have hpoly : (∑ r ∈ range n, C (α i ^ (r + 1)) * X ^ r) * Q =
        C (α i) * Qi - C (α i ^ (n + 1)) * (X ^ n * Qi) := by
      rw [show (∑ r ∈ range n, C (α i ^ (r + 1)) * X ^ r) =
          C (α i) * ∑ r ∈ range n, (C (α i) * X) ^ r by
        rw [mul_sum]
        exact sum_congr rfl fun r _ => by rw [pow_succ', map_mul, map_pow, mul_pow, mul_assoc],
        hQi, mul_assoc (C (α i)), ← mul_assoc _ (1 - _), geom_sum_mul_neg, mul_pow, map_pow]
      ring
    have hc := congrArg (fun P : R[X] => P.coeff (n - 1)) hpoly
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by omega),
      mul_zero, sub_zero, sum_mul, finsetSum_coeff, sum_congr rfl fun r hr => by
        have := mem_range.mp hr
        rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega)]] at hc
    rw [show Qi * (-C (α i)) = -(C (α i) * Qi) by ring, coeff_neg, coeff_C_mul, ← hc]
  rw [← hderiv_coeff, show derivative Q =
      ∑ i : Fin D, (∏ j ∈ univ.erase i, (1 - C (α j) * X)) * (-C (α i)) by
    dsimp only [Q, revLinearProd]
    rw [derivative_prod_finset]
    exact sum_congr rfl fun i _ => by simp,
    finsetSum_coeff, sum_congr rfl fun i _ => hterm i, sum_neg_distrib, sum_comm,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel, show (∑ x ∈ range n, ∑ i : Fin D,
        α i ^ (x + 1) * Q.coeff (n - 1 - x)) =
      ∑ k ∈ range n, (∑ i : Fin D, α i ^ (1 + k)) * (revLinearProd α).coeff (n - (1 + k)) from
      sum_congr rfl fun r _ => by
        rw [← sum_mul, add_comm 1 r, show n - (r + 1) = n - 1 - r by omega],
    neg_add_cancel]

/-- Given `(M_seq, S_seq)` over an algebraically closed field `K` satisfying the Carlitz–Newton
recurrence with `M_seq 0 = 1` and `M_seq n = 0` for all `n > D`, factors the degree-`D`
`L`-polynomial `X ^ D + ∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k)` into linear factors
`∏ i : Fin D, (X - C (α i))` and recovers `S_seq m = -∑ i : Fin D, (α i) ^ m` for every
`m ≥ 1`. -/
theorem exists_frobenius_roots_of_finite_L_poly {K : Type*} [Field K] [IsAlgClosed K]
    {D : ℕ} (M_seq S_seq : ℕ → K)
    (hM0 : M_seq 0 = 1) (hM_vanish : ∀ n : ℕ, D < n → M_seq n = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : K) * M_seq n = ∑ m ∈ Ico 1 (n + 1), S_seq m * M_seq (n - m)) :
    ∃ α : Fin D → K,
      X ^ D + ∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k) = ∏ i : Fin D, (X - C (α i)) ∧
      (∀ m : ℕ, 1 ≤ m → S_seq m = -∑ i : Fin D, (α i) ^ m) := by
  let P_L : K[X] := X ^ D + ∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k)
  have hPL : P_L.Monic ∧ P_L.natDegree = D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp [P_L]
    · have hlt : (∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k)).natDegree < D :=
        natDegree_sum_lt _ _ hD fun k hk =>
          (natDegree_C_mul_X_pow_le _ _).trans_lt (Nat.sub_lt hD (mem_Ico.mp hk).1)
      exact ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hlt)),
        (natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow])).trans
          (natDegree_X_pow D)⟩
  obtain ⟨α, hPL_fac, _⟩ := exists_algClosed_linear_factors D P_L hPL.1 hPL.2
  have hc_match (k : ℕ) : M_seq k = (revLinearProd α).coeff k := by
    rw [coeff_revLinearProd, ← hPL_fac]
    by_cases hkD : k ≤ D
    · rw [ite_eq_left hkD]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.sub_zero, hM0, ← hPL.2, hPL.1.coeff_natDegree]
      · dsimp only [P_L]
        rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff,
          sum_eq_single_of_mem k (mem_Ico.mpr ⟨hk0, by omega⟩)]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro j hj hjk
          have := (mem_Ico.mp hj).2
          simp [coeff_C_mul, coeff_X_pow, show D - k ≠ D - j by omega]
    · exact (ite_eq_right hkD).symm ▸ hM_vanish k (by omega)
  refine ⟨α, hPL_fac, fun m₀ hm₀ => ?_⟩
  induction m₀ using Nat.strong_induction_on with
  | ind n ih =>
    have h1 := hrec n hm₀
    have h2 := newton_vieta_identity D α n hm₀
    simp_rw [← hc_match] at h2
    rw [sum_Ico_succ_top hm₀, Nat.sub_self, hM0, mul_one] at h1 h2
    rw [sum_congr rfl fun m hm => by
      rw [ih m (mem_Ico.mp hm).2 (mem_Ico.mp hm).1, neg_mul], sum_neg_distrib] at h1
    linear_combination -h1 + h2

/-- For a monic polynomial `P : K[X]` of degree `n` (`d ≤ n`) over `[IsAlgClosed K]`, the `d`-th
root power sum minus `-(d : K) * P.coeff (n - d)` depends only on the top `d - 1` coefficients
`P.coeff (n - 1), …, P.coeff (n - (d - 1))`. -/
theorem power_sum_top_isolation {K : Type*} [Field K] [IsAlgClosed K]
    {n d : ℕ} (hdn : d ≤ n) {P₁ P₂ : K[X]}
    (hm₁ : P₁.Monic) (hdeg₁ : P₁.natDegree = n)
    (hm₂ : P₂.Monic) (hdeg₂ : P₂.natDegree = n)
    (htop : ∀ j : ℕ, 1 ≤ j → j < d → P₁.coeff (n - j) = P₂.coeff (n - j)) :
    (∀ m : ℕ, 1 ≤ m → m < d →
      (P₁.roots.map (· ^ m)).sum = (P₂.roots.map (· ^ m)).sum) ∧
    ((P₁.roots.map (· ^ d)).sum + (d : K) * P₁.coeff (n - d) =
      (P₂.roots.map (· ^ d)).sum + (d : K) * P₂.coeff (n - d)) := by
  obtain ⟨α₁, hfac₁, hsum₁⟩ := exists_algClosed_linear_factors n P₁ hm₁ hdeg₁
  obtain ⟨α₂, hfac₂, hsum₂⟩ := exists_algClosed_linear_factors n P₂ hm₂ hdeg₂
  have hiso : ∀ m : ℕ, 1 ≤ m → m ≤ d →
      (∀ x : ℕ, 1 ≤ x → x < m → (∑ i : Fin n, (α₁ i) ^ x) = ∑ i : Fin n, (α₂ i) ^ x) →
      (∑ i : Fin n, (α₁ i) ^ m) + (m : K) * P₁.coeff (n - m) =
        (∑ i : Fin n, (α₂ i) ^ m) + (m : K) * P₂.coeff (n - m) := fun m hm1 hmd hprev => by
    have hni {P : K[X]} (α : Fin n → K) (hfac : P = ∏ i, (X - C (α i)))
        (hmP : P.Monic) (hdP : P.natDegree = n) :
        (m : K) * (if m ≤ n then P.coeff (n - m) else 0) +
          ((∑ x ∈ Ico 1 m, (∑ i, α i ^ x) * (if m - x ≤ n then P.coeff (n - (m - x)) else 0)) +
            ∑ i, α i ^ m) = 0 := by
      have h := newton_vieta_identity n α m hm1
      simp_rw [coeff_revLinearProd, ← hfac] at h
      rwa [sum_Ico_succ_top hm1, Nat.sub_self, ite_eq_left (Nat.zero_le n),
        Nat.sub_zero, (show P.coeff n = 1 from hdP ▸ hmP.coeff_natDegree), mul_one] at h
    have hn1 := hni α₁ hfac₁ hm₁ hdeg₁
    have hn2 := hni α₂ hfac₂ hm₂ hdeg₂
    rw [ite_eq_left (hmd.trans hdn)] at hn1 hn2
    have htail :
        (∑ x ∈ Ico 1 m, (∑ i, α₁ i ^ x) * (if m - x ≤ n then P₁.coeff (n - (m - x)) else 0)) =
          ∑ x ∈ Ico 1 m, (∑ i, α₂ i ^ x) * (if m - x ≤ n then P₂.coeff (n - (m - x)) else 0) :=
      sum_congr rfl fun x hx => by
        obtain ⟨hx1, hxm⟩ := mem_Ico.mp hx
        rw [hprev x hx1 hxm, ite_eq_left (by omega), ite_eq_left (by omega),
          htop (m - x) (by omega) (by omega)]
    rw [htail] at hn1
    linear_combination hn1 - hn2
  have hlow : ∀ m : ℕ, 1 ≤ m → m < d → (∑ i, α₁ i ^ m) = ∑ i, α₂ i ^ m := fun m₀ hm₀1 hm₀d => by
    induction m₀ using Nat.strong_induction_on with
    | ind m ih =>
      have h1 := hiso m hm₀1 hm₀d.le fun x hx1 hxm => ih x hxm hx1 (hxm.trans hm₀d)
      rw [htop m hm₀1 hm₀d] at h1
      exact add_right_cancel h1
  refine ⟨fun m hm1 hmd => by rw [hsum₁ m, hsum₂ m, hlow m hm1 hmd], ?_⟩
  rw [hsum₁ d, hsum₂ d]
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · simp
  · exact hiso d hd1 le_rfl hlow

/-- Vieta formulas for the sum and reciprocal sum of a multiset of roots of a monic polynomial. -/
theorem multiset_prod_roots_sum_and_inv_sum {K : Type*} [Field K] :
    ∀ (m : Multiset K), 1 ≤ m.card →
      ((m.map fun z => X - C z).prod).coeff (m.card - 1) = -m.sum ∧
        ((∀ z ∈ m, z ≠ 0) →
          -((m.map fun z => X - C z).prod).coeff 1 *
            (((m.map fun z => X - C z).prod).coeff 0)⁻¹ =
            (m.map Inv.inv).sum) := by
  suffices h : ∀ m : Multiset K,
      ((m.map fun z => X - C z).prod).natDegree = m.card ∧
      (1 ≤ m.card → ((m.map fun z => X - C z).prod).coeff (m.card - 1) = -m.sum) ∧
      ((∀ z ∈ m, z ≠ 0) → ((m.map fun z => X - C z).prod).coeff 0 ≠ 0 ∧
        -((m.map fun z => X - C z).prod).coeff 1 *
          (((m.map fun z => X - C z).prod).coeff 0)⁻¹ = (m.map Inv.inv).sum) from
    fun m hm => ⟨(h m).2.1 hm, fun hnz => ((h m).2.2 hnz).2⟩
  intro m
  induction m using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons,
      Multiset.map_cons, Multiset.sum_cons]
    set Ps : K[X] := (s.map fun z => X - C z).prod
    obtain ⟨hdeg, ih_sum, ih_inv⟩ := ih
    have hPs_mon : Ps.Monic := monic_multisetProd_X_sub_C s
    refine ⟨by rw [natDegree_mul (X_sub_C_ne_zero a) hPs_mon.ne_zero, natDegree_X_sub_C, hdeg,
      add_comm], fun _ => ?_, fun hnz => ?_⟩
    · rw [Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos s.card with hs0 | hs1
      · simp [Ps, Multiset.card_eq_zero.mp hs0]
      · have hcx : (X * Ps).coeff s.card = Ps.coeff (s.card - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hs1, coeff_X_mul]
        rw [sub_mul, coeff_sub, hcx, coeff_C_mul, ← hdeg, hPs_mon.coeff_natDegree, mul_one,
          hdeg, ih_sum hs1]
        ring
    · have ha_ne : a ≠ 0 := hnz a (Multiset.mem_cons_self a s)
      obtain ⟨hc0_ne, hinv_s⟩ := ih_inv fun z hz => hnz z (Multiset.mem_cons_of_mem hz)
      have hc0 : ((X - C a) * Ps).coeff 0 = -a * Ps.coeff 0 := by
        rw [sub_mul, coeff_sub, coeff_X_mul_zero, zero_sub, coeff_C_mul, neg_mul]
      have hc1 : ((X - C a) * Ps).coeff 1 = Ps.coeff 0 - a * Ps.coeff 1 := by
        rw [sub_mul, coeff_sub, coeff_X_mul (n := 0), coeff_C_mul]
      refine ⟨hc0 ▸ mul_ne_zero (neg_ne_zero.mpr ha_ne) hc0_ne, ?_⟩
      rw [hc0, hc1, ← hinv_s]
      field_simp [ha_ne, hc0_ne]
      ring

end Cslib.NumberTheory
