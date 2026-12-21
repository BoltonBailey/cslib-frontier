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

private theorem adjugate_mul_entry {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    ∑ a : Fin k, M.adjugate i a * M a j = if i = j then M.det else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun X => X i j) (Matrix.adjugate_mul M)

private theorem sum_eq_zero_of_triSign_same_support_even {α : Type*} (s : Finset α)
    (u v w : α → ℤ)
    (hsupp : ∀ i ∈ s, (v i = 0 → u i = 0) ∧ (v i ≠ 0 → u i = 1 ∨ u i = -1) ∧ IsTriSign (v i))
    (heven : Even (∑ i ∈ s, v i * w i)) (htri : IsTriSign (∑ i ∈ s, u i * w i)) :
    ∑ i ∈ s, u i * w i = 0 := by
  have hdiff : (2 : ℤ) ∣ ∑ i ∈ s, (u i - v i) * w i :=
    Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left
      (Int.dvd_iff_emod_eq_zero.mpr (by grind [hsupp i hi])) (w i)
  obtain ⟨q, hq⟩ := (show ∑ i ∈ s, u i * w i = ∑ i ∈ s, (u i - v i) * w i + ∑ i ∈ s, v i * w i by
    sum_ring) ▸ dvd_add hdiff (even_iff_two_dvd.mp heven)
  rw [isTriSign_iff_abs_le_one, abs_le] at htri
  omega

private theorem four_dvd_sum_sub_dot_of_pm_even {α : Type*} (s : Finset α) (u w : α → ℤ)
    (hu : ∀ i ∈ s, u i = 1 ∨ u i = -1) (hw : ∀ i ∈ s, Even (w i)) :
    (4 : ℤ) ∣ (∑ i ∈ s, w i) - ∑ i ∈ s, u i * w i := by
  rw [show (∑ i ∈ s, w i) - ∑ i ∈ s, u i * w i = ∑ i ∈ s, (1 - u i) * w i by sum_ring]
  exact Finset.dvd_sum fun i hi => mul_dvd_mul
    (show (2 : ℤ) ∣ 1 - u i from Int.dvd_iff_emod_eq_zero.mpr (by grind [hu i hi]))
    (even_iff_two_dvd.mp (hw i hi))

private theorem even_sum_of_pm_dot_zero {k : ℕ} (u v : Fin k → ℤ)
    (hu : ∀ i : Fin k, u i = 1 ∨ u i = -1) (h0 : ∑ i : Fin k, u i * v i = 0) :
    Even (∑ i : Fin k, v i) := by
  rw [show ∑ i : Fin k, v i = ∑ i : Fin k, (1 - u i) * v i by
    rw [← sub_zero (∑ i, v i), ← h0]
    sum_ring, even_iff_two_dvd]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left
    (show (2 : ℤ) ∣ 1 - u i from Int.dvd_iff_emod_eq_zero.mpr (by grind [hu i])) (v i)

private theorem adjugate_same_support_det_mul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (i₀ : Fin k) (v : Fin k → ℤ)
    (hsupp : ∀ a, (M.adjugate i₀ a = 0 → v a = 0) ∧
      (M.adjugate i₀ a ≠ 0 → v a = 1 ∨ v a = -1) ∧ IsTriSign (M.adjugate i₀ a))
    (htri : ∀ b, IsTriSign (∑ a, v a * M a b)) :
    ∀ a, M.det * v a = (∑ x, v x * M x i₀) * M.adjugate i₀ a := fun a => by
  have hv : Matrix.vecMul v M = fun b => if i₀ = b then ∑ x, v x * M x i₀ else 0 :=
    funext fun b => by
    by_cases hb : b = i₀
    · simp [hb, Matrix.vecMul, dotProduct]
    · simpa [Matrix.vecMul, dotProduct, Ne.symm hb] using
        sum_eq_zero_of_triSign_same_support_even Finset.univ v (fun a => M.adjugate i₀ a)
          (fun a => M a b) (fun a _ => hsupp a)
          (by simpa [Ne.symm hb] using congrArg Even (adjugate_mul_entry M i₀ b)) (htri b)
  have h := congrFun (congrArg (Matrix.vecMul · M.adjugate) hv) a
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at h
  simpa [Matrix.vecMul, dotProduct] using h

private theorem adjugate_entry_triSign {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hmin : ∀ (r c : Fin k → Fin (k + 1)),
      Function.Injective r → Function.Injective c → IsTriSign (M.submatrix r c).det)
    (i j : Fin (k + 1)) : IsTriSign (M.adjugate i j) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact isTriSign_mul (by simp [isTriSign_iff_abs_le_one])
    (hmin j.succAbove i.succAbove Fin.succAbove_right_injective Fin.succAbove_right_injective)

private theorem ghouila_houri_row_fwd {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hTU : IsTotallyUnimodular A) (R : Finset (Fin m)) :
    ∃ s : Fin m → ℤ,
      (∀ i ∈ R, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ R, s i = 0) ∧
      ∀ j : Fin n, IsTriSign (∑ i : Fin m, s i * A i j) := by
  let e := R.orderEmbOfFin rfl
  let B : Matrix (Fin n) (Fin R.card) ℤ := fun j a => A (e a) j
  let σ : Fin n → ℤ := fun j => ∑ a : Fin R.card, B j a
  let c : Fin n → ℤ := fun j => σ j / 2
  let d : Fin n → ℤ := fun j => σ j / 2 + σ j % 2
  have hfeas : ∃ y : Fin R.card → ℚ, inRatBoxPolyhedron B (fun _ => 0) (fun _ => 1) c d y := by
    refine ⟨fun _ => (1 / 2 : ℚ), fun _ => by grind, fun j => ?_⟩
    rw [show (B.map (Int.cast : ℤ → ℚ)).mulVec (fun _ => (1 / 2 : ℚ)) j = (1 / 2 : ℚ) * σ j by
      sum_ring [σ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum]]
    grind [show (2 : ℚ) * c j ≤ σ j by exact_mod_cast (show 2 * (σ j / 2) ≤ σ j by omega),
      show (σ j : ℚ) ≤ 2 * d j by exact_mod_cast (show σ j ≤ 2 * (σ j / 2 + σ j % 2) by omega)]
  obtain ⟨z, hz_lu, hz_cd⟩ := (hoffman_kruskal_integral_polyhedra_iff B).2.2
    ((isTotallyUnimodular_closure_and_pivot (A.submatrix e id)).1.mpr
      ((isTotallyUnimodular_closure_and_pivot A).2.1 hTU e id)) (fun _ => 0) (fun _ => 1) c d hfeas
  let s : Fin m → ℤ := Function.extend e (fun a => 2 * z a - 1) 0
  refine ⟨s, fun i hi => ?_, fun i hi => Function.extend_apply' _ (0 : Fin m → ℤ) i
      fun ⟨a, ha⟩ => hi (ha ▸ Finset.orderEmbOfFin_mem R rfl a), fun j => ?_⟩
  · obtain ⟨a, rfl⟩ : i ∈ Set.range e := (Finset.range_orderEmbOfFin R rfl).symm ▸ hi
    have hse : s (e a) = 2 * z a - 1 := e.injective.extend_apply _ 0 a
    grind [Int.cast_le.mp (hz_lu a).1, Int.cast_le.mp (hz_lu a).2]
  · have hsum_e : ∑ i : Fin m, s i * A i j = 2 * B.mulVec z j - σ j :=
      (extend_zero_dotProduct e.injective (fun a => 2 * z a - 1) (fun i => A i j)).trans
        (by sum_ring [σ, B, Matrix.mulVec, dotProduct, Function.comp_apply])
    have hBz : (B.map (Int.cast : ℤ → ℚ)).mulVec (fun a => (z a : ℚ)) j = (B.mulVec z j : ℚ) :=
      ((Int.castRingHom ℚ).map_mulVec B z j).symm
    grind [Int.cast_le.mp (hBz ▸ (hz_cd j).1), Int.cast_le.mp (hBz ▸ (hz_cd j).2)]

private theorem ghouila_houri_row_bwd {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hGH : ∀ R : Finset (Fin m), ∃ s : Fin m → ℤ,
      (∀ i ∈ R, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ R, s i = 0) ∧
      ∀ j : Fin n, IsTriSign (∑ i : Fin m, s i * A i j)) :
    IsTotallyUnimodular A := fun k => by
  induction k with
  | zero => exact fun _ _ _ _ => by simp [IsTriSign]
  | succ k ih =>
    intro r c hr hc
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := A.submatrix r c
    by_cases hd0 : M.det = 0
    · exact hd0 ▸ Or.inr (Or.inl rfl)
    have hu_tri : ∀ a, IsTriSign (M.adjugate 0 a) := adjugate_entry_triSign M
      (fun ra cb hra hcb => Matrix.submatrix_submatrix .. ▸ ih _ _ (hr.comp hra) (hc.comp hcb)) 0
    let U : Finset (Fin (k + 1)) := Finset.univ.filter fun a => M.adjugate 0 a ≠ 0
    obtain ⟨s, hs_on, hs_off, hs_tri⟩ := hGH (U.image r)
    let v : Fin (k + 1) → ℤ := fun a => s (r a)
    have hv_supp (a) : (M.adjugate 0 a = 0 → v a = 0) ∧
        (M.adjugate 0 a ≠ 0 → v a = 1 ∨ v a = -1) ∧ IsTriSign (M.adjugate 0 a) :=
      ⟨fun hua => hs_off (r a) fun h => (Finset.mem_image.mp h).elim fun _ ⟨ha', heq⟩ =>
          (Finset.mem_filter.mp ha').2 (hr heq ▸ hua),
        fun hua => hs_on (r a) (Finset.mem_image.mpr ⟨a, by simp [U, hua], rfl⟩), hu_tri a⟩
    have hvM_eq (b) : ∑ a, v a * M a b = ∑ i : Fin m, s i * A i (c b) :=
      (Finset.sum_image (f := fun i => s i * A i (c b)) fun _ _ _ _ h => hr h).symm.trans <|
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          rw [hs_off i fun h => hi (Finset.image_subset_image (Finset.subset_univ U) h), zero_mul]
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, M.adjugate 0 a₀ ≠ 0 := by_contra fun h => hd0
      (by simpa [show ∀ a, M.adjugate 0 a = 0 by simpa using h] using
        (adjugate_mul_entry M 0 0).symm)
    grind [adjugate_same_support_det_mul M 0 v hv_supp (fun b => hvM_eq b ▸ hs_tri (c b)) a₀,
      isTriSign_mul (hvM_eq 0 ▸ hs_tri (c 0)) (hu_tri a₀), (hv_supp a₀).2.1 ha₀]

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
  simpa only [Matrix.transpose_apply, mul_comm (A _ _)] using
    (⟨ghouila_houri_row_fwd (A := A.transpose), ghouila_houri_row_bwd (A := A.transpose)⟩ :
      IsTotallyUnimodular A.transpose ↔ _)

private theorem gomory_camion_det_two :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ),
      (∀ i j : Fin k, IsTriSign (M i j)) →
      ¬ IsTriSign M.det →
      (∀ (t : ℕ), t < k → ∀ (r c : Fin t → Fin k),
        Function.Injective r → Function.Injective c → IsTriSign (M.submatrix r c).det) →
      2 ≤ k ∧ (M.det = 2 ∨ M.det = -2) := fun k => by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro M hent hdet hproper
    rcases k with _ | _ | _ | k'
    · exact absurd (by simp [IsTriSign]) hdet
    · exact absurd (by simpa [Matrix.det_fin_one] using hent 0 0) hdet
    · rw [Matrix.det_fin_two] at hdet ⊢
      exact ⟨le_rfl,
        by grind [isTriSign_mul (hent 0 0) (hent 1 1), isTriSign_mul (hent 0 1) (hent 1 0)]⟩
    · obtain ⟨i₀, j₀, hp⟩ : ∃ i₀ j₀ : Fin (k' + 3), M i₀ j₀ = 1 ∨ M i₀ j₀ = -1 := by_contra fun h =>
        hdet (by simp [show M = 0 from Matrix.ext fun i j => (hent i j).elim
          (fun h1 => (h ⟨i, j, .inr h1⟩).elim) fun h1 =>
            h1.elim id fun h1 => (h ⟨i, j, .inl h1⟩).elim,
          IsTriSign])
      let S := (tuPivot M i₀ j₀).submatrix i₀.succAbove j₀.succAbove
      have hdet_eq {t} (ra cb : Fin t → Fin (k' + 2)) :
          |(S.submatrix ra cb).det| =
            |(M.submatrix (Fin.cons i₀ (i₀.succAbove ∘ ra))
              (Fin.cons j₀ (j₀.succAbove ∘ cb))).det| := by
        rw [Matrix.submatrix_submatrix,
          det_cons_tuPivot M i₀ j₀ hp (i₀.succAbove ∘ ra) (j₀.succAbove ∘ cb)
          (fun _ => Fin.succAbove_ne _ _) (fun _ => Fin.succAbove_ne _ _), abs_mul,
          show |M i₀ j₀| = 1 by grind, one_mul]
      have hci {t} {p : Fin (k' + 3)} {f : Fin t → Fin (k' + 2)} (hf : Function.Injective f) :
          Function.Injective (Fin.cons p (p.succAbove ∘ f)) :=
        Fin.cons_injective_of_injective (by simp [Fin.succAbove_ne])
          (Fin.succAbove_right_injective.comp hf)
      let eqv (p : Fin (k' + 3)) :=
        Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hci (p := p) Function.injective_id))
      have habs_det : |S.det| = |M.det| :=
        (hdet_eq id id).trans <| Matrix.abs_det_submatrix_equiv_equiv (eqv i₀) (eqv j₀) M
      have hS_proper : ∀ t < k' + 2, ∀ (ra cb : Fin t → Fin (k' + 2)),
          Function.Injective ra → Function.Injective cb → IsTriSign (S.submatrix ra cb).det :=
        fun t ht ra cb hra hcb => (isTriSign_iff_abs_le_one _).mpr <| hdet_eq ra cb ▸
          (isTriSign_iff_abs_le_one _).mp (hproper (t + 1) (by omega) _ _ (hci hra) (hci hcb))
      have hS_ent (a b : Fin (k' + 2)) : IsTriSign (S a b) := by
        simpa using hS_proper 1 (by omega) (fun _ => a) (fun _ => b)
          (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
      exact ⟨by omega, by grind [(ih (k' + 2) (by omega) S hS_ent (by grind) hS_proper).2]⟩

private theorem gomory_camion_adjugate_pm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (hdet2 : M.det = 2 ∨ M.det = -2)
    (hproper : ∀ (t : ℕ), t < k → ∀ (r c : Fin t → Fin k),
      Function.Injective r → Function.Injective c → IsTriSign (M.submatrix r c).det)
    (i₀ j₀ : Fin k) : M.adjugate i₀ j₀ = 1 ∨ M.adjugate i₀ j₀ = -1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel (Fin.pos i₀)).symm⟩
  have hadj_tri := adjugate_entry_triSign M (hproper k' (Nat.lt_succ_self k'))
  by_contra hnot
  have h0 : M.adjugate i₀ j₀ = 0 := by grind [hadj_tri i₀ j₀]
  let U := Finset.univ.filter fun a : Fin (k' + 1) => M.adjugate i₀ a ≠ 0
  have hU_lt : U.card < k' + 1 := (Finset.card_lt_card
    ⟨Finset.subset_univ U, fun h => (Finset.mem_filter.mp (h (Finset.mem_univ j₀))).2 h0⟩).trans_eq
      (Fintype.card_fin (k' + 1))
  let eU := U.orderEmbOfFin rfl
  obtain ⟨sU, hsU_on, _, hsU_tri⟩ := (ghouila_houri_equitable_signing_iff (M.submatrix eU id)).1.mp
    (fun t ra cb hra hcb => Matrix.submatrix_submatrix .. ▸ hproper t
      (lt_of_le_of_lt (by simpa using Fintype.card_le_of_injective ra hra) hU_lt)
      (eU ∘ ra) cb (eU.injective.comp hra) hcb) Finset.univ
  let s : Fin (k' + 1) → ℤ := Function.extend eU sU 0
  have hs_supp (a) : (M.adjugate i₀ a = 0 → s a = 0) ∧
      (M.adjugate i₀ a ≠ 0 → s a = 1 ∨ s a = -1) ∧ IsTriSign (M.adjugate i₀ a) :=
    ⟨fun hua => Function.extend_apply' sU (0 : Fin (k' + 1) → ℤ) a fun ⟨x, hx⟩ =>
        (Finset.mem_filter.mp (hx ▸ Finset.orderEmbOfFin_mem U rfl x : a ∈ U)).2 hua,
      fun hua => by
        obtain ⟨x, rfl⟩ : a ∈ Set.range eU :=
          (Finset.range_orderEmbOfFin U rfl).symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hua⟩
        simpa [s, eU.injective.extend_apply] using hsU_on x (Finset.mem_univ x), hadj_tri i₀ a⟩
  have hs_tri (b) : IsTriSign (∑ a, s a * M a b) :=
    (show ∑ a, s a * M a b = ∑ x : Fin U.card, sU x * M (eU x) b from
      extend_zero_dotProduct eU.injective sU fun a => M a b) ▸ hsU_tri b
  have hε0 : ∑ x, s x * M x i₀ = 0 :=
    sum_eq_zero_of_triSign_same_support_even Finset.univ s (fun a => M.adjugate i₀ a)
      (fun a => M a i₀) (fun a _ => hs_supp a)
      (by simpa [adjugate_mul_entry, even_iff_two_dvd] using show (2 : ℤ) ∣ M.det by omega)
      (hs_tri i₀)
  have hu_zero (a) : M.adjugate i₀ a = 0 := by_contra fun hnz =>
    mul_ne_zero (show M.det ≠ 0 by omega)
      (show s a ≠ 0 by rcases (hs_supp a).2.1 hnz with h | h <;> omega)
      (by simpa [hε0] using adjugate_same_support_det_mul M i₀ s hs_supp hs_tri a)
  have hdet0 : M.det = 0 := by simpa [hu_zero] using (adjugate_mul_entry M i₀ i₀).symm
  omega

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
  have hadj_pm := gomory_camion_adjugate_pm M hdet2 hproper
  have : Nontrivial (Fin k) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hcol_even (j) : Even (∑ i, M i j) := let ⟨i₀, hi₀⟩ := exists_ne j
    even_sum_of_pm_dot_zero _ _ (hadj_pm i₀) (by simpa [hi₀] using adjugate_mul_entry M i₀ j)
  have hrow_even (i) : Even (∑ j, M i j) := let ⟨j₀, hj₀⟩ := exists_ne i
    even_sum_of_pm_dot_zero _ _ (fun j => hadj_pm j j₀) <| by
      simpa [Matrix.mul_apply, Matrix.one_apply, Ne.symm hj₀, mul_comm] using
        congrArg (fun X => X i j₀) (Matrix.mul_adjugate M)
  let r0 : Fin k := ⟨0, by omega⟩
  have hsum_det : ∑ i, M.adjugate r0 i * (∑ j, M i j) = M.det := by
    rw [show ∑ i, M.adjugate r0 i * (∑ j, M i j) = ∑ j, ∑ i, M.adjugate r0 i * M i j by sum_ring]
    simp [adjugate_mul_entry]
  obtain ⟨q, hq⟩ := hsum_det ▸ four_dvd_sum_sub_dot_of_pm_even Finset.univ
    (fun i => M.adjugate r0 i) (fun i => ∑ j, M i j) (fun i _ => hadj_pm r0 i)
    fun i _ => hrow_even i
  exact ⟨hk2, hdet2, hadj_pm, hrow_even, hcol_even, by grind, fun ⟨t, ht⟩ => by grind⟩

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
    obtain ⟨s, hs_on, hs_off, hs_tri⟩ := (ghouila_houri_equitable_signing_iff A).1.mp hTU R
    have hsum_zero : ∑ i ∈ R, s i * (∑ j ∈ C, A i j) = 0 := by
      rw [show ∑ i ∈ R, s i * (∑ j ∈ C, A i j) = ∑ j ∈ C, ∑ i ∈ R, s i * A i j by sum_ring]
      exact Finset.sum_eq_zero fun j hjC => sum_eq_zero_of_triSign_same_support_even R s
        (fun _ => 1) (fun i => A i j)
        (fun i hiR => ⟨fun h => absurd h one_ne_zero, fun _ => hs_on i hiR, Or.inr (Or.inr rfl)⟩)
        (by simpa only [one_mul] using hcol j hjC)
        ((Finset.sum_subset (f := fun i => s i * A i j) (Finset.subset_univ R)
          fun i _ hiR => by rw [hs_off i hiR, zero_mul]) ▸ hs_tri j)
    simpa only [hsum_zero, sub_zero] using
      four_dvd_sum_sub_dot_of_pm_even R s (fun i => ∑ j ∈ C, A i j) hs_on hrow
  · intro h4 k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro r c hr hc
      by_contra hnot
      obtain ⟨hk2, _, _, hM_row, hM_col, _, hnot4⟩ :=
        gomory_camion_minimal_nonTU_structure (A.submatrix r c) (fun a b => hent (r a) (c b)) hnot
          fun t ht ra cb hra hcb => Matrix.submatrix_submatrix .. ▸
            ih t ht (r ∘ ra) (c ∘ cb) (hr.comp hra) (hc.comp hcb)
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      exact hnot4 <| by
        simpa only [Matrix.submatrix_apply, Finset.sum_image fun _ _ _ _ h => hr h,
          Finset.sum_image fun _ _ _ _ h => hc h] using
          h4 (Finset.univ.image r) (Finset.univ.image c)
            (Finset.univ_nonempty.image r) (Finset.univ_nonempty.image c)
            (by simpa [Finset.sum_image fun _ _ _ _ h => hc h] using hM_row)
            (by simpa [Finset.sum_image fun _ _ _ _ h => hr h] using hM_col)

end Cslib.Matrix.TotalUnimodularity
