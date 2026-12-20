/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus
import Mathlib.Tactic.Linarith

/-!
# Extremal Subspace Compression and Log-Determinant Minimization for Integer PSD Matrices

Implements the extremal subspace compression and log-determinant minimization framework for
integer positive semidefinite matrices: given nonzero integer PSD matrices `B₁, …, Bₘ`
in `ℤ^{d × d}`, extracts an extremal nonempty subset `S ⊆ Fin m` maximizing `|S| / dim W(S)`
(with minimal `d' = dim W(S)`), compresses onto an orthonormal basis `Q : ℝ^{d × d'}` of `W(S)`,
and develops the spectral/Abel-summation KKT machinery needed for `ExtremalPSDKkt` and
`ExtremalPSDBalance`.

## Main definitions

* `Cslib.Matrix.psdRangeSub`: span of the ranges of `(B e).map Int.cast` over `e ∈ T`.
* `Cslib.Matrix.SubspaceGap`: gap inequality hypothesis on proper nonzero subspaces of `W(S)`.
* `Cslib.Matrix.ExtremalPSDData`: compressed coordinate data `(S, d', Q, B', X*, p)` with `p > 0`,
  `∑ e ∈ S, p e • B' e = X*⁻¹`, and the subspace gap inequality.

## Main results

* `Cslib.Matrix.exists_extremal_subset_gap`: extracts an extremal nonempty subset `S ⊆ Fin m`
  with minimal `d' = finrank ℝ W(S)` satisfying `SubspaceGap B S`.
* `Cslib.Matrix.exists_orthonormal_compression`: constructs an orthonormal basis `Q` of `W(S)`
  and verifies `B'_e ⪰ 0`, `B'_e ≠ 0` (`e ∈ S`), and `∑_{e ∈ S} B'_e ≻ 0`.
* `Cslib.Matrix.abel_sum_identity`: Abel summation identity used in `ExtremalPSDKkt` and
  `ExtremalPSDBalance`.
-/

public section

namespace Cslib.Matrix

open _root_.Matrix Finset
open scoped BigOperators Matrix RealInnerProductSpace

section ExtremalSubspace

/-- Subspace `∑_{e ∈ T} range (B_e : Matrix (Fin d) (Fin d) ℝ)` in `Fin d → ℝ`. -/
@[expose] noncomputable def psdRangeSub {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℤ)
    (T : Finset (Fin m)) : Submodule ℝ (Fin d → ℝ) :=
  ⨆ e ∈ T, LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin

private theorem finrank_psdRangeSub_bounds {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hNe : ∀ e, B e ≠ 0) {T : Finset (Fin m)} (hT : T.Nonempty) :
    1 ≤ Module.finrank ℝ (psdRangeSub B T) ∧ Module.finrank ℝ (psdRangeSub B T) ≤ d := by
  refine ⟨Module.finrank_pos_iff_exists_ne_zero.mpr ?_,
    (Submodule.finrank_le _).trans_eq (by simp)⟩
  obtain ⟨e, he⟩ := hT
  have hne : ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≠ 0 := fun h => hNe e <|
    Matrix.ext fun i j => Int.cast_injective (α := ℝ) <| by
      simpa using
        congrFun (congrFun (Matrix.mulVecLin_injective (h.trans Matrix.mulVecLin_zero.symm)) i) j
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hne
  exact ⟨⟨_, le_biSup (fun x => LinearMap.range ((B x).map (Int.cast : ℤ → ℝ)).mulVecLin) he
    ⟨v, rfl⟩⟩, Subtype.coe_ne_coe.mp hv⟩

open Classical in
private theorem gap_of_min_finrank {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hNe : ∀ e, B e ≠ 0) {S : Finset (Fin m)} (hSne : S.Nonempty)
    (score : Finset (Fin m) → ℚ) (M_max : ℚ) (hS_score : score S = M_max)
    (hmax : ∀ T : Finset (Fin m), T.Nonempty → score T ≤ M_max)
    (hmin : ∀ T : Finset (Fin m), T.Nonempty → score T = M_max →
      Module.finrank ℝ (psdRangeSub B S) ≤ Module.finrank ℝ (psdRangeSub B T))
    (hscore_def : ∀ T, score T = (T.card : ℚ) / (Module.finrank ℝ (psdRangeSub B T) : ℚ))
    {U : Submodule ℝ (Fin d → ℝ)} (hUpos : 0 < Module.finrank ℝ U)
    (hUlt : Module.finrank ℝ U < Module.finrank ℝ (psdRangeSub B S)) :
    let S_U := S.filter fun e => LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ U
    (1 : ℝ) / (Module.finrank ℝ (psdRangeSub B S) * S.card) ≤
      (Module.finrank ℝ U : ℝ) / Module.finrank ℝ (psdRangeSub B S) - (S_U.card : ℝ) / S.card := by
  intro S_U
  set d' := Module.finrank ℝ (psdRangeSub B S)
  set r := Module.finrank ℝ U
  obtain ⟨hd'_pos, _⟩ := finrank_psdRangeSub_bounds hNe hSne
  have hcross : S_U.card * d' < S.card * r := by
    by_cases hSU : S_U.Nonempty
    · have hsubU : psdRangeSub B S_U ≤ U := iSup₂_le fun e he => (mem_filter.mp he).2
      have hrat : (S_U.card : ℚ) / r < (S.card : ℚ) / d' := by
        rw [← hscore_def S, hS_score]
        refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (hmax S_U hSU) fun heq =>
          not_le.mpr ((Submodule.finrank_mono hsubU).trans_lt hUlt) (hmin S_U hSU heq))
        rw [hscore_def S_U]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (by exact_mod_cast (finrank_psdRangeSub_bounds hNe hSU).1)
          (by exact_mod_cast Submodule.finrank_mono hsubU)
      exact_mod_cast (div_lt_div_iff₀ (by exact_mod_cast hUpos) (by exact_mod_cast hd'_pos)).mp hrat
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSU, card_empty, zero_mul]
      exact Nat.mul_pos hSne.card_pos hUpos
  rw [div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff_of_pos_right (by positivity)]
  linarith [(by exact_mod_cast hcross : (S_U.card * d' + 1 : ℝ) ≤ S.card * r)]

open Classical in
/-- Gap inequality hypothesis on proper nonzero subspaces of `psdRangeSub B S`. -/
abbrev SubspaceGap {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin m)) :
    Prop :=
  ∀ U : Submodule ℝ (Fin d → ℝ), U ≤ psdRangeSub B S → 0 < Module.finrank ℝ U →
    Module.finrank ℝ U < Module.finrank ℝ (psdRangeSub B S) →
    let S_U := S.filter fun e => LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ U
    (1 : ℝ) / (Module.finrank ℝ (psdRangeSub B S) * S.card) ≤
      (Module.finrank ℝ U : ℝ) / Module.finrank ℝ (psdRangeSub B S) - (S_U.card : ℝ) / S.card

open Classical in
theorem exists_extremal_subset_gap {d m : ℕ} (hm : 1 ≤ m)
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (hNe : ∀ e, B e ≠ 0) :
    ∃ S : Finset (Fin m), S.Nonempty ∧
      ((Module.finrank ℝ (psdRangeSub B S) : ℝ) / S.card ≤ (d : ℝ) / m) ∧
      SubspaceGap B S := by
  let nonemp : Finset (Finset (Fin m)) := Finset.univ.filter Finset.Nonempty
  have hne : nonemp.Nonempty := ⟨{⟨0, hm⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _⟩⟩
  let score (T : Finset (Fin m)) : ℚ := (T.card : ℚ) / Module.finrank ℝ (psdRangeSub B T)
  obtain ⟨T₀, hT₀m, hT₀eq⟩ := Finset.exists_mem_eq_sup' hne score
  obtain ⟨S, hSbest, hSmin⟩ :=
    (nonemp.filter fun T => score T = nonemp.sup' hne score).exists_min_image
    (fun T => Module.finrank ℝ (psdRangeSub B T)) ⟨T₀, mem_filter.mpr ⟨hT₀m, hT₀eq.symm⟩⟩
  obtain ⟨hSm, hS_score⟩ := mem_filter.mp hSbest
  have hSne : S.Nonempty := (mem_filter.mp hSm).2
  obtain ⟨hd'_pos, _⟩ := finrank_psdRangeSub_bounds hNe hSne
  refine ⟨S, hSne, ?_, fun U _ hUpos hUlt =>
    gap_of_min_finrank hNe hSne score (nonemp.sup' hne score) hS_score
      (fun T hT => Finset.le_sup' score (mem_filter.mpr ⟨mem_univ _, hT⟩))
      (fun T hT heq => hSmin T (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hT⟩, heq⟩))
      (fun _ => rfl) hUpos hUlt⟩
  obtain ⟨hd_u_pos, hd_u_le⟩ := finrank_psdRangeSub_bounds hNe ⟨⟨0, hm⟩, mem_univ _⟩
  have hle : (m : ℚ) / Module.finrank ℝ (psdRangeSub B Finset.univ) ≤
      S.card / Module.finrank ℝ (psdRangeSub B S) := by
    simpa only [score, card_univ, Fintype.card_fin, hS_score] using
      Finset.le_sup' score
        (mem_filter.mpr ⟨mem_univ (Finset.univ : Finset (Fin m)), ⟨⟨0, hm⟩, mem_univ _⟩⟩)
  rw [div_le_div_iff₀ (by exact_mod_cast hSne.card_pos) (by exact_mod_cast hm)]
  have hnat : m * Module.finrank ℝ (psdRangeSub B S) ≤ S.card * d :=
    (by exact_mod_cast (div_le_div_iff₀ (by exact_mod_cast hd_u_pos)
      (by exact_mod_cast hd'_pos)).mp hle : m * _ ≤ S.card * _).trans
        (Nat.mul_le_mul_left _ hd_u_le)
  exact_mod_cast (by linarith : Module.finrank ℝ (psdRangeSub B S) * m ≤ d * S.card)

end ExtremalSubspace

section CompressionAndKKT

theorem abs_entry_le_trace_of_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (i j : Fin n) :
    |X i j| ≤ X.trace := by
  have hdiag (k : Fin n) : X k k ≤ X.trace :=
    Finset.single_le_sum (fun l _ => hX.diag_nonneg (i := l)) (mem_univ k)
  have hsq : X i j ^ 2 ≤ X.trace ^ 2 :=
    (hX.sq_le_diag_mul_diag i j).trans <| by
      nlinarith [hdiag i, hdiag j, hX.diag_nonneg (i := i), hX.diag_nonneg (i := j)]
  exact abs_le_of_sq_le_sq hsq (Finset.sum_nonneg fun l _ => hX.diag_nonneg (i := l))

theorem sum_range_sub_fin {d' : ℕ} (b : Fin d' → ℝ) (k : Fin d') :
    b k - b ⟨0, Nat.pos_of_ne_zero (Fin.pos k).ne'⟩ =
      ∑ r : Fin (d' - 1), if r.val < k.val then
        b ⟨r.val + 1, by have := r.isLt; omega⟩ - b ⟨r.val, by have := r.isLt; omega⟩ else 0 := by
  let f (i : ℕ) : ℝ := if h : i < d' then b ⟨i, h⟩ else 0
  rw [show (∑ r : Fin (d' - 1), if r.val < k.val then
      b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩ else 0) =
      ∑ r ∈ Finset.range (d' - 1), if r < k.val then f (r + 1) - f r else 0 by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => by
      simp [f, show r.val < d' by omega, show r.val + 1 < d' by omega],
    ← Finset.sum_filter, show (Finset.range (d' - 1)).filter (· < k.val) = Finset.range k.val by
      ext r
      simp only [mem_filter, mem_range]; omega, Finset.sum_range_sub f k.val]
  simp [f, k.isLt, Nat.pos_of_ne_zero (Fin.pos k).ne']

private theorem abel_sum_terms_eq {α : Type} {d' : ℕ} (hd' : 1 ≤ d') (T : Finset α)
    (hT : (T.card : ℝ) ≠ 0) (b : Fin d' → ℝ) (g : α → Fin d') :
    (∑ a ∈ T, b (g a)) / T.card = b ⟨0, hd'⟩ + ∑ r : Fin (d' - 1),
      (b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩) *
        (1 - ((T.filter fun a => (g a).val ≤ r.val).card : ℝ) / T.card) := by
  rw [← sub_eq_iff_eq_add', show (∑ a ∈ T, b (g a)) / T.card - b ⟨0, hd'⟩ =
      (∑ a ∈ T, (b (g a) - b ⟨0, hd'⟩)) / T.card by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hT]]
  simp_rw [sum_range_sub_fin b (g _)]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
    eq_sub_of_add_eq (a := ((T.filter fun a => r.val < (g a).val).card : ℝ)) (by
      simpa only [not_lt, Nat.cast_add] using congrArg (Nat.cast (R := ℝ))
        (Finset.card_filter_add_card_filter_not (s := T) (fun a => r.val < (g a).val))),
    mul_div_assoc, sub_div, div_self hT]

theorem abel_sum_identity {d' m : ℕ} (hd' : 1 ≤ d') (S : Finset (Fin m)) (hS : S.Nonempty)
    (b : Fin d' → ℝ) (idx : Fin m → Fin d') :
    (∑ e ∈ S, b (idx e)) / S.card - (∑ j : Fin d', b j) / d' =
      ∑ r : Fin (d' - 1), (b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩) *
        (((r.val + 1 : ℝ) / d') -
          ((S.filter fun e => (idx e).val ≤ r.val).card : ℝ) / S.card) := by
  have hfin (r : Fin (d' - 1)) :
      ((Finset.univ.filter fun j : Fin d' => j.val ≤ r.val).card : ℝ) = r.val + 1 := by
    rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun j => if j ≤ r.val then 1 else 0),
      ← Finset.card_filter, congrArg card (Finset.ext fun j => by
        simp only [mem_filter, mem_range]; omega :
          (Finset.range d').filter (· ≤ r.val) = Finset.range (r.val + 1)),
      Finset.card_range, Nat.cast_add, Nat.cast_one]
  have h2 := abel_sum_terms_eq hd' (Finset.univ : Finset (Fin d'))
    (by simpa only [card_univ, Fintype.card_fin, ne_eq, Nat.cast_eq_zero] using (by omega : d' ≠ 0))
    b (fun j => j)
  rw [card_univ, Fintype.card_fin] at h2
  rw [abel_sum_terms_eq hd' S (by positivity) b idx, h2, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hfin r]
  ring

private theorem conj_eq_of_ortho {d d' m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hPSD : ∀ e, ((B e).map (Int.cast : ℤ → ℝ)).PosSemidef)
    {S : Finset (Fin m)} {Q : Matrix (Fin d) (Fin d') ℝ}
    (hQproj : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w) (e : Fin m) (he : e ∈ S) :
    (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ := by
  have hleft : Q * Qᵀ * (B e).map (Int.cast : ℤ → ℝ) = (B e).map Int.cast :=
    Matrix.ext_iff_mulVec.mpr fun v => by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hQproj _
        (le_biSup (fun x => LinearMap.range ((B x).map (Int.cast : ℤ → ℝ)).mulVecLin) he ⟨v, rfl⟩)
  have hright : (B e).map (Int.cast : ℤ → ℝ) * (Q * Qᵀ) = (B e).map Int.cast := by
    simpa [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      (hPSD e).isHermitian.eq] using congrArg Matrix.transpose hleft
  simp only [← Matrix.mul_assoc]
  rw [hleft, Matrix.mul_assoc, hright]

private theorem sum_conj_posDef_of_ortho {d d' m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hPSD : ∀ e, ((B e).map (Int.cast : ℤ → ℝ)).PosSemidef)
    {S : Finset (Fin m)} {Q : Matrix (Fin d) (Fin d') ℝ}
    (hQo : Qᵀ * Q = 1) (hQmem : ∀ v : Fin d' → ℝ, Q *ᵥ v ∈ psdRangeSub B S)
    (hBe_conj : ∀ e ∈ S,
      (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ)
    (hB'_psd : ∀ e, (Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosSemidef) :
    (∑ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (posSemidef_sum S fun e _ => hB'_psd e).isHermitian
    fun v hv => ?_
  rw [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
  have hnn (e : Fin m) : 0 ≤ v ⬝ᵥ ((Qᵀ * (B e).map Int.cast * Q) *ᵥ v) := by
    simpa using (hB'_psd e).dotProduct_mulVec_nonneg v
  refine (Finset.sum_nonneg fun e _ => hnn e).lt_of_ne' fun hsum0 => hv ?_
  have hdot : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = 0 := Submodule.iSup_induction
    (motive := fun x => (Q *ᵥ v) ⬝ᵥ x = 0) _ (hQmem v) (fun e x hx => by
      by_cases he : e ∈ S
      · obtain ⟨u, rfl⟩ : ∃ u, (B e).map (Int.cast : ℤ → ℝ) *ᵥ u = x := by
          simpa only [iSup_pos he, LinearMap.mem_range, Matrix.mulVecLin_apply] using hx
        have hBv : (B e).map (Int.cast : ℤ → ℝ) *ᵥ (Q *ᵥ v) = 0 := by
          rw [hBe_conj e he, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQo,
            Matrix.mul_one, ← Matrix.mulVec_mulVec, (hB'_psd e).dotProduct_mulVec_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun e' _ => hnn e').mp hsum0 e he),
            Matrix.mulVec_zero]
        simpa [hBv] using ((hPSD e).isHermitian.star_dotProduct_mulVec_comm u (Q *ᵥ v)).symm
      · rw [show x = 0 by simpa only [iSup_neg he, Submodule.mem_bot] using hx, dotProduct_zero])
    (dotProduct_zero _) (fun _ _ ha hb => by rw [dotProduct_add, ha, hb, add_zero])
  rw [← one_mulVec v, ← hQo, ← Matrix.mulVec_mulVec, dotProduct_self_eq_zero.mp hdot,
    Matrix.mulVec_zero]

private theorem submodule_orthonormal_matrix {d : ℕ} (W : Submodule ℝ (Fin d → ℝ)) :
    let d' := Module.finrank ℝ W
    ∃ Q : Matrix (Fin d) (Fin d') ℝ,
      Qᵀ * Q = 1 ∧ (∀ v : Fin d' → ℝ, Q *ᵥ v ∈ W) ∧
      (∀ w ∈ W, Q *ᵥ (Qᵀ *ᵥ w) = w) := by
  intro d'
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let b : OrthonormalBasis (Fin d') ℝ (W.comap e.toLinearMap) :=
    (stdOrthonormalBasis ℝ _).reindex
      (finCongr ((Submodule.comap_equiv_eq_map_symm e W).symm ▸ e.symm.finrank_map_eq W))
  let Q : Matrix (Fin d) (Fin d') ℝ := Matrix.of fun i j => (b j).val.ofLp i
  have hmulVec (v : Fin d' → ℝ) : Q *ᵥ v = e (∑ j : Fin d', v j • (b j).val) := by
    ext i
    simp [Q, e, Matrix.mulVec, dotProduct, mul_comm (v _)]
  have hQt (w : Fin d → ℝ) (j : Fin d') : (Qᵀ *ᵥ w) j = inner ℝ (b j).val (e.symm w) := by
    rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by simp [Q, e, mul_comm]
  refine ⟨Q, ?_, fun v => hmulVec v ▸ Submodule.sum_mem (W.comap e.toLinearMap) fun j _ =>
      Submodule.smul_mem _ _ (b j).property, fun w hwW => ?_⟩
  · ext j k
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal j k]
    exact (hQt (e (b k).val) j).trans (congrArg (inner ℝ (b j).val) (e.symm_apply_apply (b k).val))
  · let wE : W.comap e.toLinearMap := ⟨e.symm w, show e (e.symm w) ∈ W by rwa [e.apply_symm_apply]⟩
    rw [hmulVec]
    simp_rw [hQt w, show ∀ j, inner ℝ (b j).val (e.symm w) = inner ℝ (b j) wE from fun _ => rfl,
      ← SetLike.val_smul, ← Submodule.coe_sum, b.sum_repr' wE]
    exact e.apply_symm_apply w

theorem exists_orthonormal_compression {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hPSD : ∀ e, ((B e).map (Int.cast : ℤ → ℝ)).PosSemidef) (hNe : ∀ e, B e ≠ 0)
    {S : Finset (Fin m)} :
    let W := psdRangeSub B S
    let d' := Module.finrank ℝ W
    ∃ Q : Matrix (Fin d) (Fin d') ℝ,
      Qᵀ * Q = 1 ∧
      (∀ v : Fin d' → ℝ, Q *ᵥ v ∈ W) ∧
      (∀ w ∈ W, Q *ᵥ (Qᵀ *ᵥ w) = w) ∧
      (∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ) ∧
      (∀ e, (Qᵀ * (B e).map Int.cast * Q).PosSemidef) ∧
      (∀ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q ≠ 0) ∧
      (∑ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosDef := by
  intro W d'
  obtain ⟨Q, hQo, hQmem, hQproj⟩ := submodule_orthonormal_matrix W
  have hBe_conj := conj_eq_of_ortho hPSD hQproj
  have hB'_psd (e : Fin m) : (Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (hPSD e).mul_mul_conjTranspose_same Qᵀ
  exact ⟨Q, hQo, hQmem, hQproj, hBe_conj, hB'_psd, fun e he h0 => hNe e <|
    Matrix.ext fun i j => Int.cast_injective (α := ℝ) <| by
      simpa [h0] using congrFun (congrFun (hBe_conj e he) i) j,
    sum_conj_posDef_of_ortho hPSD hQo hQmem hBe_conj hB'_psd⟩

open Classical in
/-- Orthonormal subspace compression and balanced KKT witness data for nonzero integer PSD
matrices `B : Fin m → Matrix (Fin d) (Fin d) ℤ`. -/
structure ExtremalPSDData {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℤ) where
  /-- Nonempty extremal subset `S ⊆ Fin m` maximizing `|S| / dim W(S)` with minimal `d'`. -/
  S : Finset (Fin m)
  /-- Nonemptiness of `S`. -/
  S_nonempty : S.Nonempty
  /-- Dimension `d' = finrank ℝ W(S) ∈ [1, d]`. -/
  d' : ℕ
  /-- Positivity of `d'`. -/
  d'_pos : 1 ≤ d'
  /-- Exact equality `d' = Module.finrank ℝ (psdRangeSub B S)`. -/
  d'_eq : d' = Module.finrank ℝ (psdRangeSub B S)
  /-- Extremality bound `d' / |S| ≤ d / m`. -/
  stretch_le : (d' : ℝ) / S.card ≤ (d : ℝ) / m
  /-- Orthonormal basis matrix `Q : ℝ^{d × d'}` with columns spanning `W(S)`. -/
  Q : Matrix (Fin d) (Fin d') ℝ
  /-- Orthonormality `Qᵀ * Q = 1`. -/
  Q_ortho : Qᵀ * Q = 1
  /-- Column-space inclusion `Q *ᵥ v ∈ W(S)`. -/
  Q_mem_range : ∀ v : Fin d' → ℝ, Q *ᵥ v ∈ psdRangeSub B S
  /-- Projection identity `Q *ᵥ (Qᵀ *ᵥ w) = w` for `w ∈ W(S)`. -/
  Q_proj_eq : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w
  /-- Compressed matrices `B'_e = Qᵀ * B_e * Q` in `ℝ^{d' × d'}`. -/
  B' : Fin m → Matrix (Fin d') (Fin d') ℝ
  /-- Definition of `B'_e`. -/
  B'_def : ∀ e, B' e = Qᵀ * (B e).map Int.cast * Q
  /-- Exact reconstruction `B_e = Q * B'_e * Qᵀ` for `e ∈ S`. -/
  B_eq_conj : ∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * B' e * Qᵀ
  /-- Each compressed matrix `B'_e` is positive semidefinite. -/
  B'_posSemidef : ∀ e, (B' e).PosSemidef
  /-- For `e ∈ S`, `B'_e ≠ 0`. -/
  B'_ne_zero : ∀ e ∈ S, B' e ≠ 0
  /-- Positive balancing weights `p e` supported on `S`. -/
  p : Fin m → ℝ
  /-- Strict positivity of `p e` for `e ∈ S`. -/
  p_pos : ∀ e ∈ S, 0 < p e
  /-- Vanishing of `p e` outside `S`. -/
  p_zero : ∀ e ∉ S, p e = 0
  /-- Weighted balanced matrix `B* = ∑_{e ∈ S} p_e • B'_e`. -/
  Bstar' : Matrix (Fin d') (Fin d') ℝ
  /-- Formula for `B*`. -/
  Bstar'_eq : Bstar' = ∑ e ∈ S, p e • B' e
  /-- `B*` is positive definite on `ℝ^{d'}`. -/
  Bstar'_posDef : Bstar'.PosDef
  /-- Primal minimizer `X* = (B*)⁻¹` with `det X* = 1`. -/
  Xstar : Matrix (Fin d') (Fin d') ℝ
  /-- `X*` is positive definite. -/
  Xstar_posDef : Xstar.PosDef
  /-- Determinant normalization `det X* = 1`. -/
  Xstar_det : Xstar.det = 1
  /-- Inverse duality `X*⁻¹ = B*`. -/
  Xstar_inv_eq : Xstar⁻¹ = Bstar'
  /-- Objective comparison `∑ log Tr(X* B'_e) ≤ ∑ log Tr(B'_e)`. -/
  obj_le_id : (∑ e ∈ S, Real.log (Xstar * B' e).trace) ≤ ∑ e ∈ S, Real.log (B' e).trace
  /-- Isotropic leverage equality `p_e Tr((B*)⁻¹ B'_e) = d' / |S|`. -/
  leverage_eq : ∀ e ∈ S, p e * (Bstar'⁻¹ * B' e).trace = (d' : ℝ) / S.card
  /-- Extremal subspace gap inequality for proper nonzero subspaces `U < W(S)`. -/
  gap_ineq : ∀ U : Submodule ℝ (Fin d → ℝ), U ≤ psdRangeSub B S →
    0 < Module.finrank ℝ U → Module.finrank ℝ U < d' →
    let S_U := S.filter fun e => LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ U
    (1 : ℝ) / (d' * S.card) ≤ (Module.finrank ℝ U : ℝ) / d' - (S_U.card : ℝ) / S.card

attribute [nolint simpNF] ExtremalPSDData.mk.injEq ExtremalPSDData.mk.sizeOf_spec

end CompressionAndKKT

end Cslib.Matrix
