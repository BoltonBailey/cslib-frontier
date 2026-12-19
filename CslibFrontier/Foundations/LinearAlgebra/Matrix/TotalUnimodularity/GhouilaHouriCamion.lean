/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.HoffmanKruskal
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ghouila-Houri equitable signings, Gomory–Camion minimal obstructions, and Camion's criterion

Zero-`Real` (`assert_not_exists Real`) and zero-`Complex` (`assert_not_exists Complex`)
combinatorial characterizations of total unimodularity:

* `ghouila_houri_equitable_signing_iff`: A. Ghouila-Houri's (1962) row and column equitable
  `{±1}`-bicoloring characterizations (`iff`).
* `gomory_camion_minimal_nonTU_structure`: R. E. Gomory and P. Camion's (1965) structural theorem
  for minimal non-totally-unimodular matrices (`det = ±2`, `±1` adjugate cofactors, even row and
  column sums, total entry sum `≡ 2 (mod 4)`).
* `camion_eulerian_submatrix_iff`: P. Camion's (1965) Eulerian submatrix `4`-divisibility
  characterization (`iff`).

## References

* A. Ghouila-Houri, *Caractérisation des matrices totalement unimodulaires*, *C. R. Acad. Sci.
  Paris* 254 (1962), 1192–1194.
* P. Camion, *Characterization of totally unimodular matrices*, *Proc. Amer. Math. Soc.* 16(5)
  (1965), 1068–1073.
* [Schrijver1986], Chapter 19, Theorem 19.3.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.TotalUnimodularity

open scoped BigOperators

private theorem sum_eq_zero_of_triSign_same_support_even {α : Type*} (s : Finset α)
    (u v w : α → ℤ)
    (hsupp : ∀ i ∈ s, (v i = 0 → u i = 0) ∧ (v i ≠ 0 → u i = 1 ∨ u i = -1) ∧ IsTriSign (v i))
    (heven : Even (∑ i ∈ s, v i * w i)) (htri : IsTriSign (∑ i ∈ s, u i * w i)) :
    ∑ i ∈ s, u i * w i = 0 := by
  have hdiff : (2 : ℤ) ∣ ∑ i ∈ s, (u i - v i) * w i := by
    refine Finset.dvd_sum fun i hi => ?_
    obtain ⟨h0, hnz, hv⟩ := hsupp i hi
    have hd2 : (2 : ℤ) ∣ u i - v i := by
      by_cases hv0 : v i = 0
      · rw [hv0, h0 hv0, sub_self]
        exact dvd_zero 2
      · have hu := hnz hv0
        rcases hv with h | h | h
        · rcases hu with hu1 | hu1 <;> rw [h, hu1] <;> omega
        · exact absurd h hv0
        · rcases hu with hu1 | hu1 <;> rw [h, hu1] <;> omega
    exact dvd_mul_of_dvd_left hd2 (w i)
  have heq : ∑ i ∈ s, u i * w i =
      ∑ i ∈ s, (u i - v i) * w i + ∑ i ∈ s, v i * w i := by sum_ring
  have hdvd_u : (2 : ℤ) ∣ ∑ i ∈ s, u i * w i :=
    heq ▸ dvd_add hdiff (even_iff_two_dvd.mp heven)
  obtain ⟨q, hq⟩ := hdvd_u
  rw [isTriSign_iff_abs_le_one, abs_le] at htri
  omega

private theorem four_dvd_sum_sub_dot_of_pm_even {α : Type*} (s : Finset α) (u w : α → ℤ)
    (hu : ∀ i ∈ s, u i = 1 ∨ u i = -1) (hw : ∀ i ∈ s, Even (w i)) :
    (4 : ℤ) ∣ (∑ i ∈ s, w i) - ∑ i ∈ s, u i * w i := by
  have heq : (∑ i ∈ s, w i) - ∑ i ∈ s, u i * w i = ∑ i ∈ s, (1 - u i) * w i := by sum_ring
  rw [heq]
  refine Finset.dvd_sum fun i hi => ?_
  have hd2_u : (2 : ℤ) ∣ 1 - u i := by
    rcases hu i hi with h | h <;> rw [h] <;> omega
  simpa only [show (2 : ℤ) * 2 = 4 by norm_num] using
    mul_dvd_mul hd2_u (even_iff_two_dvd.mp (hw i hi))

private theorem even_sum_of_pm_dot_zero {k : ℕ} (u v : Fin k → ℤ)
    (hu : ∀ i : Fin k, u i = 1 ∨ u i = -1) (h0 : ∑ i : Fin k, u i * v i = 0) :
    Even (∑ i : Fin k, v i) := by
  have heq : ∑ i : Fin k, v i = ∑ i : Fin k, (1 - u i) * v i := by
    calc ∑ i : Fin k, v i = ∑ i : Fin k, v i - ∑ i : Fin k, u i * v i := by rw [h0, sub_zero]
      _ = ∑ i : Fin k, (1 - u i) * v i := by sum_ring
  rw [heq, even_iff_two_dvd]
  refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left ?_ (v i)
  rcases hu i with h | h <;> rw [h] <;> omega

private theorem adjugate_entry_triSign {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hmin : ∀ (r c : Fin k → Fin (k + 1)),
      Function.Injective r → Function.Injective c → IsTriSign (M.submatrix r c).det)
    (i j : Fin (k + 1)) : IsTriSign (M.adjugate i j) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hpow : IsTriSign ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) := by
    rw [isTriSign_iff_abs_le_one, abs_pow, abs_neg, abs_one, one_pow]
  exact isTriSign_mul hpow (hmin j.succAbove i.succAbove
    Fin.succAbove_right_injective Fin.succAbove_right_injective)

private theorem ghouila_houri_row_fwd {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hTU : IsTotallyUnimodular A) (R : Finset (Fin m)) :
    ∃ s : Fin m → ℤ,
      (∀ i ∈ R, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ R, s i = 0) ∧
      ∀ j : Fin n, IsTriSign (∑ i : Fin m, s i * A i j) := by
  let e := R.orderEmbOfFin rfl
  let B : Matrix (Fin n) (Fin R.card) ℤ := fun j a => A (e a) j
  have hB_tu : IsTotallyUnimodular B :=
    (isTotallyUnimodular_closure_and_pivot (A.submatrix e id)).1.mpr
      ((isTotallyUnimodular_closure_and_pivot A).2.1 hTU e id)
  let σ : Fin n → ℤ := fun j => ∑ a : Fin R.card, B j a
  let c : Fin n → ℤ := fun j => σ j / 2
  let d : Fin n → ℤ := fun j => σ j / 2 + σ j % 2
  have hfeas : ∃ y : Fin R.card → ℚ, inRatBoxPolyhedron B (fun _ => 0) (fun _ => 1) c d y := by
    refine ⟨fun _ => (1 / 2 : ℚ), fun _ => by norm_num, fun j => ?_⟩
    have hmv : (B.map (Int.cast : ℤ → ℚ)).mulVec (fun _ => (1 / 2 : ℚ)) j =
        (1 / 2 : ℚ) * (σ j : ℚ) := by
      sum_ring [σ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum]
    rw [hmv]
    have hc_le : 2 * c j ≤ σ j := by
      dsimp only [c]
      omega
    have hd_ge : σ j ≤ 2 * d j := by
      dsimp only [d]
      omega
    have hc_q : (2 : ℚ) * (c j : ℚ) ≤ (σ j : ℚ) := by exact_mod_cast hc_le
    have hd_q : (σ j : ℚ) ≤ (2 : ℚ) * (d j : ℚ) := by exact_mod_cast hd_ge
    constructor <;> linarith
  obtain ⟨z, hz_lu, hz_cd⟩ :=
    (hoffman_kruskal_integral_polyhedra_iff B).2.2 hB_tu (fun _ => 0) (fun _ => 1) c d hfeas
  let s : Fin m → ℤ := Function.extend e (fun a => 2 * z a - 1) 0
  have hrange : Set.range e = (R : Set (Fin m)) := Finset.range_orderEmbOfFin R rfl
  refine ⟨s, fun i hi => ?_, fun i hi => Function.extend_apply' _ (0 : Fin m → ℤ) i
      fun ⟨a, ha⟩ => hi (ha ▸ Finset.orderEmbOfFin_mem R rfl a), fun j => ?_⟩
  · obtain ⟨a, rfl⟩ : i ∈ Set.range e := hrange.symm ▸ hi
    rw [show s (e a) = 2 * z a - 1 from e.injective.extend_apply _ 0 a]
    have hz0 : 0 ≤ z a := by exact_mod_cast (show (0 : ℚ) ≤ (z a : ℚ) from (hz_lu a).1)
    have hz1 : z a ≤ 1 := by exact_mod_cast (show (z a : ℚ) ≤ (1 : ℚ) from (hz_lu a).2)
    omega
  · have hsum_e : ∑ i : Fin m, s i * A i j = 2 * (∑ a : Fin R.card, B j a * z a) - σ j := by
      calc ∑ i : Fin m, s i * A i j = ∑ a : Fin R.card, (2 * z a - 1) * B j a :=
            extend_zero_dotProduct e.injective (fun a => 2 * z a - 1) (fun i => A i j)
        _ = 2 * (∑ a : Fin R.card, B j a * z a) - σ j := by sum_ring [σ]
    have hBz : ((∑ a : Fin R.card, B j a * z a : ℤ) : ℚ) =
        (B.map (Int.cast : ℤ → ℚ)).mulVec (fun a => (z a : ℚ)) j := by
      simp [Matrix.mulVec, dotProduct]
    have hcz : c j ≤ ∑ a : Fin R.card, B j a * z a := by exact_mod_cast (hBz ▸ (hz_cd j).1)
    have hdz : ∑ a : Fin R.card, B j a * z a ≤ d j := by exact_mod_cast (hBz ▸ (hz_cd j).2)
    rw [hsum_e, isTriSign_iff_abs_le_one, abs_le]
    dsimp only [c, d] at hcz hdz
    omega

private theorem ghouila_houri_row_bwd {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hGH : ∀ R : Finset (Fin m), ∃ s : Fin m → ℤ,
      (∀ i ∈ R, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ R, s i = 0) ∧
      ∀ j : Fin n, IsTriSign (∑ i : Fin m, s i * A i j)) :
    IsTotallyUnimodular A := by
  intro k
  induction k with
  | zero => exact fun _ _ _ _ => by simp [IsTriSign]
  | succ k ih =>
    intro r c hr hc
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := A.submatrix r c
    by_cases hd0 : M.det = 0
    · exact hd0 ▸ Or.inr (Or.inl rfl)
    let u : Fin (k + 1) → ℤ := fun a => M.adjugate 0 a
    have hu_tri : ∀ a, IsTriSign (u a) := adjugate_entry_triSign M (fun ra cb hra hcb => by
      rw [Matrix.submatrix_submatrix]
      exact ih (r ∘ ra) (c ∘ cb) (hr.comp hra) (hc.comp hcb)) 0
    have huM (b : Fin (k + 1)) :
        ∑ a, u a * M a b = if (0 : Fin (k + 1)) = b then M.det else 0 := by
      simpa [u, Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun X => X 0 b) (Matrix.adjugate_mul M)
    let U : Finset (Fin (k + 1)) := Finset.univ.filter fun a => u a ≠ 0
    obtain ⟨s, hs_on, hs_off, hs_tri⟩ := hGH (U.image r)
    let v : Fin (k + 1) → ℤ := fun a => s (r a)
    have hv_supp (a : Fin (k + 1)) :
        (u a = 0 → v a = 0) ∧ (u a ≠ 0 → v a = 1 ∨ v a = -1) ∧ IsTriSign (u a) :=
      ⟨fun hua => hs_off (r a) fun hmem => by
          obtain ⟨a', ha'U, ha'eq⟩ := Finset.mem_image.mp hmem
          exact (Finset.mem_filter.mp ha'U).2 (hr ha'eq ▸ hua),
        fun hua => hs_on (r a)
          (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hua⟩, rfl⟩),
        hu_tri a⟩
    have hvM_eq (b : Fin (k + 1)) : ∑ a, v a * M a b = ∑ i : Fin m, s i * A i (c b) := by
      calc ∑ a, v a * M a b = ∑ i ∈ Finset.univ.image r, s i * A i (c b) :=
            (Finset.sum_image (f := fun i => s i * A i (c b)) fun _ _ _ _ h => hr h).symm
        _ = ∑ i : Fin m, s i * A i (c b) :=
            Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
              rw [hs_off i fun h => hi (Finset.image_subset_image (Finset.subset_univ U) h),
                zero_mul]
    let ε : ℤ := ∑ a, v a * M a 0
    have hv_vecMul : Matrix.vecMul v M = fun b => if (0 : Fin (k + 1)) = b then ε else 0 := by
      funext b
      by_cases hb0 : b = 0
      · subst hb0
        simp [Matrix.vecMul, dotProduct, ε]
      · simp only [Matrix.vecMul, dotProduct, Ne.symm hb0, ↓reduceIte]
        refine sum_eq_zero_of_triSign_same_support_even Finset.univ v u (fun a => M a b)
          (fun a _ => hv_supp a) ?_ (hvM_eq b ▸ hs_tri (c b))
        rw [huM b, ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hb0)]
        exact Even.zero
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, u a₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      exact hd0 (by simpa [hall0] using (huM 0).symm)
    have hv_adj : M.det * v a₀ = ε * u a₀ := by
      have h := congrFun (congrArg (Matrix.vecMul · M.adjugate) hv_vecMul) a₀
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at h
      simpa [Matrix.vecMul, dotProduct, u] using h
    have hv_abs : |v a₀| = 1 := by rcases (hv_supp a₀).2.1 ha₀ with h | h <;> simp [h]
    have hdet_abs : |M.det| = |ε * u a₀| := by rw [← hv_adj, abs_mul, hv_abs, mul_one]
    have hε_tri : IsTriSign (∑ a, v a * M a 0) := hvM_eq 0 ▸ hs_tri (c 0)
    rw [isTriSign_iff_abs_le_one, hdet_abs]
    exact (isTriSign_iff_abs_le_one _).mp (isTriSign_mul hε_tri (hu_tri a₀))

/-- A. Ghouila-Houri's (1962) equitable bicoloring theorem (`iff`, both row and column forms):
`A` is totally unimodular iff every subset of rows (resp. columns) admits a `{+1, -1}`-signing
whose signed sum lies in `{-1, 0, 1}` in every coordinate. -/
theorem ghouila_houri_equitable_signing_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A ↔
      ∀ R : Finset (Fin m), ∃ s : Fin m → ℤ,
        (∀ i ∈ R, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ R, s i = 0) ∧
        ∀ j : Fin n, IsTriSign (∑ i : Fin m, s i * A i j)) ∧
    (IsTotallyUnimodular A ↔
      ∀ C : Finset (Fin n), ∃ t : Fin n → ℤ,
        (∀ j ∈ C, t j = 1 ∨ t j = -1) ∧ (∀ j ∉ C, t j = 0) ∧
        ∀ i : Fin m, IsTriSign (∑ j : Fin n, A i j * t j)) := by
  refine ⟨⟨ghouila_houri_row_fwd, ghouila_houri_row_bwd⟩, ?_⟩
  rw [← (isTotallyUnimodular_closure_and_pivot A).1]
  refine ⟨fun hTU C => ?_, fun hC => ghouila_houri_row_bwd fun C => ?_⟩
  · obtain ⟨t, ht_on, ht_off, ht_tri⟩ := ghouila_houri_row_fwd hTU C
    exact ⟨t, ht_on, ht_off, fun i => by
      simpa only [Matrix.transpose_apply, mul_comm (A i _)] using ht_tri i⟩
  · obtain ⟨t, ht_on, ht_off, ht_tri⟩ := hC C
    exact ⟨t, ht_on, ht_off, fun i => by
      simpa only [Matrix.transpose_apply, mul_comm (t _)] using ht_tri i⟩

private theorem gomory_camion_det_two :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ),
      (∀ i j : Fin k, IsTriSign (M i j)) →
      ¬ IsTriSign M.det →
      (∀ (t : ℕ), t < k → ∀ (r c : Fin t → Fin k),
        Function.Injective r → Function.Injective c → IsTriSign (M.submatrix r c).det) →
      2 ≤ k ∧ (M.det = 2 ∨ M.det = -2) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro M hent hdet hproper
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k'
      · exact absurd (by simpa [Matrix.det_fin_zero] using (show IsTriSign 1 by grind)) hdet
      · exact absurd (by simpa [Matrix.det_fin_one] using hent 0 0) hdet
      · omega
    refine ⟨hk2, ?_⟩
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      rw [Matrix.det_fin_two] at hdet ⊢
      have hp1 := isTriSign_mul (hent 0 0) (hent 1 1)
      have hp2 := isTriSign_mul (hent 0 1) (hent 1 0)
      grind
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hM_nz : ∃ i₀ j₀ : Fin (k' + 1), M i₀ j₀ ≠ 0 := by
        by_contra hall0
        push Not at hall0
        exact hdet (by simpa [show M = 0 from Matrix.ext hall0] using (show IsTriSign 0 by grind))
      obtain ⟨i₀, j₀, hij₀⟩ := hM_nz
      have hp : M i₀ j₀ = 1 ∨ M i₀ j₀ = -1 := by
        have := hent i₀ j₀
        grind
      have hp_abs : |M i₀ j₀| = 1 := by rcases hp with h | h <;> simp [h]
      let σ := Equiv.swap (0 : Fin (k' + 1)) i₀
      let τ := Equiv.swap (0 : Fin (k' + 1)) j₀
      let r' : Fin k' → Fin (k' + 1) := fun a => σ a.succ
      let c' : Fin k' → Fin (k' + 1) := fun b => τ b.succ
      have hr'_ne (a : Fin k') : r' a ≠ i₀ := fun ha =>
        Fin.succ_ne_zero a (σ.injective (by simpa [r', σ] using ha))
      have hc'_ne (b : Fin k') : c' b ≠ j₀ := fun hb =>
        Fin.succ_ne_zero b (τ.injective (by simpa [c', τ] using hb))
      let S : Matrix (Fin k') (Fin k') ℤ := (tuPivot M i₀ j₀).submatrix r' c'
      have habs_det : |M.det| = |S.det| := by
        rw [← Matrix.abs_det_submatrix_equiv_equiv σ τ M,
          show (σ : Fin (k' + 1) → Fin (k' + 1)) = Fin.cons i₀ r' from
            funext (Fin.cases (Equiv.swap_apply_left 0 i₀) fun _ => rfl),
          show (τ : Fin (k' + 1) → Fin (k' + 1)) = Fin.cons j₀ c' from
            funext (Fin.cases (Equiv.swap_apply_left 0 j₀) fun _ => rfl),
          det_cons_tuPivot M i₀ j₀ hp r' c' hr'_ne hc'_ne, abs_mul, hp_abs, one_mul]
      have hS_proper : ∀ (t : ℕ), t < k' → ∀ (ra cb : Fin t → Fin k'),
          Function.Injective ra → Function.Injective cb → IsTriSign (S.submatrix ra cb).det := by
        intro t ht ra cb hra hcb
        have hbig := (isTriSign_iff_abs_le_one _).mp (hproper (t + 1) (Nat.add_lt_add_right ht 1)
          (Fin.cons i₀ (r' ∘ ra)) (Fin.cons j₀ (c' ∘ cb))
          (Fin.cons_injective_of_injective (fun ⟨x, hx⟩ => hr'_ne (ra x) hx)
            ((σ.injective.comp Fin.strictMono_succ.injective).comp hra))
          (Fin.cons_injective_of_injective (fun ⟨x, hx⟩ => hc'_ne (cb x) hx)
            ((τ.injective.comp Fin.strictMono_succ.injective).comp hcb)))
        rw [det_cons_tuPivot M i₀ j₀ hp (r' ∘ ra) (c' ∘ cb) (fun x => hr'_ne (ra x))
          (fun x => hc'_ne (cb x)), abs_mul, hp_abs, one_mul] at hbig
        simpa [S, Matrix.submatrix_submatrix, isTriSign_iff_abs_le_one] using hbig
      have hS_ent (a b : Fin k') : IsTriSign (S a b) := by
        simpa using hS_proper 1 (by omega) (fun _ => a) (fun _ => b)
          (fun x y _ => Subsingleton.elim x y) (fun x y _ => Subsingleton.elim x y)
      rcases (ih k' (Nat.lt_succ_self k') S hS_ent (by grind) hS_proper).2 with h | h <;>
        exact (abs_eq (by norm_num)).mp (by simpa [h] using habs_det)

private theorem gomory_camion_adjugate_pm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (hdet2 : M.det = 2 ∨ M.det = -2)
    (hproper : ∀ (t : ℕ), t < k → ∀ (r c : Fin t → Fin k),
      Function.Injective r → Function.Injective c → IsTriSign (M.submatrix r c).det)
    (i₀ j₀ : Fin k) : M.adjugate i₀ j₀ = 1 ∨ M.adjugate i₀ j₀ = -1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel (Fin.pos i₀)).symm⟩
  have hadj_tri : ∀ i j, IsTriSign (M.adjugate i j) :=
    adjugate_entry_triSign M (hproper k' (Nat.lt_succ_self k'))
  by_cases h0 : M.adjugate i₀ j₀ = 0
  · exfalso
    let u : Fin (k' + 1) → ℤ := fun a => M.adjugate i₀ a
    let U : Finset (Fin (k' + 1)) := Finset.univ.filter fun a => u a ≠ 0
    have hU_lt : U.card < k' + 1 :=
      (Finset.card_lt_card (Finset.ssubset_insert (show j₀ ∉ U by simp [U, u, h0]))).trans_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    let eU := U.orderEmbOfFin rfl
    have hN_tu : IsTotallyUnimodular (M.submatrix eU id) := fun t ra cb hra hcb => by
      have ht_le : t ≤ U.card := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ra hra
      rw [Matrix.submatrix_submatrix]
      exact hproper t (lt_of_le_of_lt ht_le hU_lt) (eU ∘ ra) cb (eU.injective.comp hra) hcb
    obtain ⟨sU, hsU_on, _, hsU_tri⟩ :=
      (ghouila_houri_equitable_signing_iff (M.submatrix eU id)).1.mp hN_tu Finset.univ
    let s : Fin (k' + 1) → ℤ := Function.extend eU sU 0
    have hrange : Set.range eU = (U : Set (Fin (k' + 1))) := Finset.range_orderEmbOfFin U rfl
    have hsM_zero (b : Fin (k' + 1)) : ∑ a, s a * M a b = 0 := by
      have hsM_eq : ∑ a, s a * M a b = ∑ x : Fin U.card, sU x * M (eU x) b :=
        extend_zero_dotProduct eU.injective sU fun a => M a b
      have huM_b : ∑ a, u a * M a b = if i₀ = b then M.det else 0 := by
        simpa [u, Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun X => X i₀ b) (Matrix.adjugate_mul M)
      refine sum_eq_zero_of_triSign_same_support_even Finset.univ s u (fun a => M a b)
        (fun a _ => ⟨fun hua => Function.extend_apply' sU (0 : Fin (k' + 1) → ℤ) a fun ⟨x, hx⟩ => by
            have hmem : a ∈ U := hx ▸ Finset.orderEmbOfFin_mem U rfl x
            exact (Finset.mem_filter.mp hmem).2 hua,
          fun hua => by
            obtain ⟨x, rfl⟩ : a ∈ Set.range eU :=
              hrange.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hua⟩
            simpa [s, eU.injective.extend_apply] using hsU_on x (Finset.mem_univ x),
          hadj_tri i₀ a⟩)
        ?_ (hsM_eq ▸ hsU_tri b)
      rw [huM_b, even_iff_two_dvd]
      split_ifs <;> omega
    have hdet_s : M.det • s = 0 := by
      simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate] using
        congrArg (fun v => Matrix.vecMul v M.adjugate) (funext hsM_zero : Matrix.vecMul s M = 0)
    have hs_zero (a : Fin (k' + 1)) : s a = 0 :=
      (mul_eq_zero.mp (by simpa using congrFun hdet_s a)).resolve_left (by omega)
    have hu_zero (a : Fin (k' + 1)) : u a = 0 := by
      by_contra hnz
      obtain ⟨x, rfl⟩ : a ∈ Set.range eU :=
        hrange.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnz⟩
      have hx0 : sU x = 0 := by simpa [s, eU.injective.extend_apply] using hs_zero (eU x)
      rcases hsU_on x (Finset.mem_univ x) with h1 | hm1 <;> omega
    have hdet0 : M.det = 0 := by
      simpa [u, hu_zero, Matrix.mul_apply, Matrix.one_apply] using
        (congrArg (fun X => X i₀ i₀) (Matrix.adjugate_mul M)).symm
    omega
  · have := hadj_tri i₀ j₀
    grind

/-- R. E. Gomory and P. Camion's (1965) minimal non-totally-unimodular obstruction theorem: if
`M : Matrix (Fin k) (Fin k) ℤ` has entries in `{-1, 0, 1}`, `¬ IsTriSign M.det`, and every proper
square minor lies in `{-1, 0, 1}`, then `2 ≤ k`, `M.det = ±2`, every adjugate cofactor lies in
`{1, -1}`, all row and column sums are even, and the total entry sum satisfies `∑∑ M i j % 4 = 2`
(hence is not divisible by `4`). -/
theorem gomory_camion_minimal_nonTU_structure {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (hent : ∀ i j : Fin k, IsTriSign (M i j))
    (hdet : ¬ IsTriSign M.det)
    (hproper : ∀ (t : ℕ), t < k → ∀ (r c : Fin t → Fin k),
      Function.Injective r → Function.Injective c → IsTriSign (M.submatrix r c).det) :
    2 ≤ k ∧
    (M.det = 2 ∨ M.det = -2) ∧
    (∀ i j : Fin k, M.adjugate i j = 1 ∨ M.adjugate i j = -1) ∧
    (∀ i : Fin k, Even (∑ j : Fin k, M i j)) ∧
    (∀ j : Fin k, Even (∑ i : Fin k, M i j)) ∧
    (∑ i : Fin k, ∑ j : Fin k, M i j) % 4 = 2 ∧
    ¬ ((4 : ℤ) ∣ ∑ i : Fin k, ∑ j : Fin k, M i j) := by
  obtain ⟨hk2, hdet2⟩ := gomory_camion_det_two k M hent hdet hproper
  have hadj_pm : ∀ i j, M.adjugate i j = 1 ∨ M.adjugate i j = -1 :=
    gomory_camion_adjugate_pm M hdet2 hproper
  have hex_ne (x : Fin k) : ∃ y : Fin k, y ≠ x :=
    ⟨if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun h => by
      have hv := congrArg Fin.val h
      split_ifs at hv <;> simp_all⟩
  have hcol_even (j : Fin k) : Even (∑ i : Fin k, M i j) := by
    obtain ⟨i₀, hi₀⟩ := hex_ne j
    refine even_sum_of_pm_dot_zero (fun i => M.adjugate i₀ i) (fun i => M i j) (hadj_pm i₀) ?_
    simpa [Matrix.mul_apply, Matrix.one_apply, hi₀] using
      congrArg (fun X => X i₀ j) (Matrix.adjugate_mul M)
  have hrow_even (i : Fin k) : Even (∑ j : Fin k, M i j) := by
    obtain ⟨j₀, hj₀⟩ := hex_ne i
    refine even_sum_of_pm_dot_zero (fun j => M.adjugate j j₀) (fun j => M i j)
      (fun j => hadj_pm j j₀) ?_
    have h := congrArg (fun X => X i j₀) (Matrix.mul_adjugate M)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Ne.symm hj₀, ↓reduceIte,
      smul_eq_mul, mul_zero] at h
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
  let r0 : Fin k := ⟨0, by omega⟩
  have hsum_det : ∑ i : Fin k, M.adjugate r0 i * (∑ j : Fin k, M i j) = M.det := by
    calc ∑ i : Fin k, M.adjugate r0 i * (∑ j : Fin k, M i j)
        = ∑ j : Fin k, ∑ i : Fin k, M.adjugate r0 i * M i j := by sum_ring
      _ = ∑ j : Fin k, if r0 = j then M.det else 0 := Finset.sum_congr rfl fun j _ => by
          simpa [Matrix.mul_apply, Matrix.one_apply] using
            congrArg (fun X => X r0 j) (Matrix.adjugate_mul M)
      _ = M.det := by simp
  have hdvd4_diff := hsum_det ▸ four_dvd_sum_sub_dot_of_pm_even Finset.univ
    (fun i => M.adjugate r0 i) (fun i => ∑ j : Fin k, M i j)
    (fun i _ => hadj_pm r0 i) (fun i _ => hrow_even i)
  obtain ⟨q, hq⟩ := hdvd4_diff
  have hmod4 : (∑ i : Fin k, ∑ j : Fin k, M i j) % 4 = 2 := by
    rcases hdet2 with hd | hd <;> omega
  exact ⟨hk2, hdet2, hadj_pm, hrow_even, hcol_even, hmod4, fun h4 => by omega⟩

/-- P. Camion's (1965) Eulerian submatrix criterion (`iff`): an integer matrix `A` with entries in
`{-1, 0, 1}` is totally unimodular iff every nonempty submatrix with even row sums and even column
sums has total entry sum divisible by `4`. -/
theorem camion_eulerian_submatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hent : ∀ i : Fin m, ∀ j : Fin n, IsTriSign (A i j)) :
    IsTotallyUnimodular A ↔
      ∀ (R : Finset (Fin m)) (C : Finset (Fin n)), R.Nonempty → C.Nonempty →
        (∀ i ∈ R, Even (∑ j ∈ C, A i j)) →
        (∀ j ∈ C, Even (∑ i ∈ R, A i j)) →
        (4 : ℤ) ∣ ∑ i ∈ R, ∑ j ∈ C, A i j := by
  constructor
  · intro hTU R C _ _ hrow hcol
    obtain ⟨s, hs_on, hs_off, hs_tri⟩ :=
      (ghouila_houri_equitable_signing_iff A).1.mp hTU R
    have hs_col_zero (j : Fin n) (hjC : j ∈ C) : ∑ i ∈ R, s i * A i j = 0 := by
      have htri : IsTriSign (∑ i ∈ R, s i * A i j) := by
        have heq : ∑ i ∈ R, s i * A i j = ∑ i : Fin m, s i * A i j :=
          Finset.sum_subset (Finset.subset_univ R) fun i _ hiR => by rw [hs_off i hiR, zero_mul]
        exact heq ▸ hs_tri j
      refine sum_eq_zero_of_triSign_same_support_even R s (fun _ => 1) (fun i => A i j)
        (fun i hiR => ⟨fun h => absurd h one_ne_zero, fun _ => hs_on i hiR, Or.inr (Or.inr rfl)⟩)
        ?_ htri
      simpa only [one_mul] using hcol j hjC
    have hsum_zero : ∑ i ∈ R, s i * (∑ j ∈ C, A i j) = 0 := by
      calc ∑ i ∈ R, s i * (∑ j ∈ C, A i j) = ∑ j ∈ C, ∑ i ∈ R, s i * A i j := by sum_ring
        _ = 0 := Finset.sum_eq_zero hs_col_zero
    simpa only [hsum_zero, sub_zero] using
      four_dvd_sum_sub_dot_of_pm_even R s (fun i => ∑ j ∈ C, A i j) hs_on hrow
  · intro h4 k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro r c hr hc
      by_contra hnot
      let M : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
      have hM_proper : ∀ (t : ℕ), t < k → ∀ (ra cb : Fin t → Fin k),
          Function.Injective ra → Function.Injective cb → IsTriSign (M.submatrix ra cb).det :=
        fun t ht ra cb hra hcb => by
          rw [Matrix.submatrix_submatrix]
          exact ih t ht (r ∘ ra) (c ∘ cb) (hr.comp hra) (hc.comp hcb)
      obtain ⟨hk2, _, _, hM_row, hM_col, _, hnot4⟩ :=
        gomory_camion_minimal_nonTU_structure M (fun a b => hent (r a) (c b)) hnot hM_proper
      let R : Finset (Fin m) := Finset.univ.image r
      let C : Finset (Fin n) := Finset.univ.image c
      let a0 : Fin k := ⟨0, by omega⟩
      have hdvd := h4 R C ⟨r a0, Finset.mem_image_of_mem r (Finset.mem_univ a0)⟩
        ⟨c a0, Finset.mem_image_of_mem c (Finset.mem_univ a0)⟩
        (fun i hiR => by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiR
          rw [Finset.sum_image fun _ _ _ _ hb => hc hb]
          exact hM_row a)
        (fun j hjC => by
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hjC
          rw [Finset.sum_image fun _ _ _ _ ha => hr ha]
          exact hM_col b)
      rw [Finset.sum_image fun _ _ _ _ ha => hr ha] at hdvd
      have hsum_eq : ∑ a : Fin k, ∑ j ∈ C, A (r a) j = ∑ a : Fin k, ∑ b : Fin k, M a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_image fun _ _ _ _ hb => hc hb
      exact hnot4 (hsum_eq ▸ hdvd)

end Cslib.Matrix.TotalUnimodularity
