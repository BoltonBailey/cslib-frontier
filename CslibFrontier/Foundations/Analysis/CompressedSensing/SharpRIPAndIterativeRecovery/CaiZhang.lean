/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.Internal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cai–Zhang Sparse Polytope Decomposition and Sharp `δ_{2s} < 1 / √2` Recovery

Sparse polytope convex representation (`exists_sparse_polytope_convex_comb`; [CaiZhang2014],
Lemma 1.1) and skew-polarization proof of `ℓ₂`-robust NSP under `δ_{2s} < 1 / √2`
(`cai_zhang_rip_robustNSP`), yielding exact uniform Basis Pursuit recovery
(`cai_zhang_exact_basisPursuit`), the noiseless `t = 2` case of [CaiZhang2014], Theorem 2.1, and
instance-optimal stable/noisy `ℓ₂` and `ℓ₁` recovery (`cai_zhang_noisy_basisPursuit_l2`). The
noisy result is after that theorem and is not its `t = 2` case: it has the same threshold but
different error constants, and only the `ℓ₂` constraint with radius equal to the noise bound.

## Main definitions

* `Cslib.CompressedSensing.caiZhangRho`, `Cslib.CompressedSensing.caiZhangTau`: explicit
  `ℓ₂`-robust NSP contraction and stability parameters for `δ < 1 / √2`.

## Main results

* `Cslib.CompressedSensing.exists_sparse_polytope_convex_comb`: sparse polytope decomposition
  ([CaiZhang2014], Lemma 1.1).
* `Cslib.CompressedSensing.cai_zhang_rip_robustNSP`,
  `Cslib.CompressedSensing.cai_zhang_exact_basisPursuit`: sharp `δ_{2s} < 1 / √2` robust NSP and
  exact Basis Pursuit recovery ([CaiZhang2014], Theorem 2.1, noiseless `t = 2`).
* `Cslib.CompressedSensing.cai_zhang_noisy_basisPursuit_l2`: stable and noisy Basis Pursuit
  recovery for `δ_{2s} < 1 / √2`, after [CaiZhang2014], Theorem 2.1, with different error constants.

## References

* [CaiZhang2014]
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing

open Finset Cslib.CompressedSensing.SharpRIPInternal
open scoped BigOperators Cslib.CompressedSensing.SharpRIPInternal

/-! ### 1. Sparse polytope convex decomposition (`B₁(k β) ∩ B_∞(β)`) -/

private def IsPolytopeVertex {N : ℕ} (k : ℕ) (β : ℝ) (D : Finset (Fin N)) (w : Fin N → ℝ) : Prop :=
  IsSparse k w ∧ (∀ j : Fin N, j ∉ D → w j = 0) ∧
    (∀ j : Fin N, w j = 0 ∨ w j = β ∨ w j = -β) ∧ l2NormSq w ≤ (k : ℝ) * β ^ 2

private def HasVertexComb {N : ℕ} (k : ℕ) (β : ℝ) (D : Finset (Fin N)) (w : Fin N → ℝ) : Prop :=
  ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin N → ℝ),
    (∀ ℓ, 0 ≤ lam ℓ) ∧ (∑ ℓ : Fin L, lam ℓ) = 1 ∧ (∑ ℓ : Fin L, lam ℓ • u ℓ) = w ∧
    ∀ ℓ : Fin L, IsPolytopeVertex k β D (u ℓ)

private noncomputable def sgn1 (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma abs_mul_sgn1 (x : ℝ) : |x| * sgn1 x = x := by
  simp only [sgn1]
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (not_le.mp h)]
    ring

private lemma abs_add_mul_sgn1 {x t : ℝ} (ht : -|x| ≤ t) : |x + t * sgn1 x| = |x| + t := by
  simp only [sgn1]
  split_ifs with h
  · rw [abs_of_nonneg h] at ht ⊢
    rw [mul_one, abs_of_nonneg (by linarith)]
  · rw [abs_of_neg (not_le.mp h)] at ht ⊢
    rw [abs_of_nonpos (by linarith)]
    ring

private noncomputable def pairStep {N : ℕ} (w : Fin N → ℝ) (i j : Fin N) (t : ℝ) : Fin N → ℝ :=
  Function.update (Function.update w i (w i + t * sgn1 (w i))) j (w j - t * sgn1 (w j))

private lemma val_of_not_frac {β x : ℝ} (hβ : 0 < β) (hle : |x| ≤ β)
    (hnot : ¬ (0 < |x| ∧ |x| < β)) : x = 0 ∨ x = β ∨ x = -β := by
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · exact Or.inl (abs_eq_zero.mp h0.symm)
  · rcases eq_or_lt_of_le hle with hβeq | hlt
    · exact Or.inr ((abs_eq hβ.le).mp hβeq)
    · exact absurd ⟨hpos, hlt⟩ hnot

private lemma l1Norm_update {N : ℕ} (w : Fin N → ℝ) (j : Fin N) (c : ℝ) :
    l1Norm (Function.update w j c) + |w j| = l1Norm w + |c| := by
  rw [l1Norm, l1Norm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun r => |w r|) (Finset.mem_univ j), Function.update_self]
  have hcongr : ∑ r ∈ Finset.univ.erase j, |Function.update w j c r| =
      ∑ r ∈ Finset.univ.erase j, |w r| :=
    Finset.sum_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
  linarith

private lemma singleVertexComb {N k : ℕ} {β : ℝ} {D : Finset (Fin N)} {w : Fin N → ℝ}
    (hw : IsPolytopeVertex k β D w) : HasVertexComb k β D w :=
  ⟨1, fun _ => 1, fun _ => w, fun _ => zero_le_one,
    by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_one],
    by simp only [one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin],
    fun _ => hw⟩

private lemma vertex_of_val_card {N k : ℕ} {β : ℝ} (hβpos : 0 < β)
    (D : Finset (Fin N)) (w : Fin N → ℝ) (hwD : ∀ j, j ∉ D → w j = 0)
    (hval : ∀ j, w j = 0 ∨ w j = β ∨ w j = -β)
    (hcard : (Finset.univ.filter fun j : Fin N => |w j| = β).card ≤ k) :
    IsPolytopeVertex k β D w := by
  classical
  set E := Finset.univ.filter fun j : Fin N => |w j| = β
  have hzero : ∀ j, j ∉ E → w j = 0 := fun j hj =>
    (hval j).resolve_right fun h => hj <| Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      rcases h with h | h <;> simp [h, abs_of_pos hβpos]⟩
  refine ⟨⟨E, hcard, hzero⟩, hwD, hval, ?_⟩
  have hterm : ∀ j : Fin N, w j ^ 2 = if j ∈ E then β ^ 2 else 0 := fun j => by
    by_cases hj : j ∈ E
    · rw [ite_eq_left hj, ← sq_abs, (Finset.mem_filter.mp hj).2]
    · rw [ite_eq_right hj, hzero j hj, zero_pow (by decide : 2 ≠ 0)]
  simp only [l2NormSq, hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by cast_linarith : (E.card : ℝ) ≤ (k : ℝ)) (sq_nonneg β)

private lemma convex_comb_merge {N k : ℕ} {β : ℝ} {D : Finset (Fin N)} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : 0 ≤ 1 - θ) {v₁ v₂ w : Fin N → ℝ} (hcomb : θ • v₁ + (1 - θ) • v₂ = w)
    (hv₁ : HasVertexComb k β D v₁) (hv₂ : HasVertexComb k β D v₂) :
    HasVertexComb k β D w := by
  obtain ⟨L₁, lam₁, u₁, hlam₁0, hlam₁1, hu₁sum, hu₁ok⟩ := hv₁
  obtain ⟨L₂, lam₂, u₂, hlam₂0, hlam₂1, hu₂sum, hu₂ok⟩ := hv₂
  refine ⟨L₁ + L₂, Fin.addCases (fun ℓ => θ * lam₁ ℓ) (fun ℓ => (1 - θ) * lam₂ ℓ),
    Fin.addCases u₁ u₂, fun ℓ => ?_, ?_, ?_, fun ℓ => ?_⟩
  · cases ℓ using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]
    · exact mul_nonneg hθ0 (hlam₁0 _)
    · exact mul_nonneg hθ1 (hlam₂0 _)
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hlam₁1, hlam₂1]
    ring
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, mul_smul, ← Finset.smul_sum,
      hu₁sum, hu₂sum, hcomb]
  · cases ℓ using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]
    · exact hu₁ok _
    · exact hu₂ok _

private lemma pairStep_props {N : ℕ} {β : ℝ} (D : Finset (Fin N)) (w : Fin N → ℝ)
    (hsupp : ∀ j, j ∉ D → w j = 0) (hlinf : ∀ j, |w j| ≤ β)
    {i j : Fin N} (hij : i ≠ j)
    (hi0 : 0 < |w i|) (hiβ : |w i| < β) (hj0 : 0 < |w j|) (hjβ : |w j| < β) :
    let t : ℝ := min (β - |w i|) |w j|
    let v := pairStep w i j t
    0 < t ∧ (∀ r, r ∉ D → v r = 0) ∧ l1Norm v = l1Norm w ∧ (∀ r, |v r| ≤ β) ∧
      (Finset.univ.filter fun r : Fin N => 0 < |v r| ∧ |v r| < β).card <
        (Finset.univ.filter fun r : Fin N => 0 < |w r| ∧ |w r| < β).card := by
  intro t v
  have ht_pos : 0 < t := lt_min (by linarith) hj0
  have hvi : |v i| = |w i| + t := by
    simp only [v, pairStep, Function.update_of_ne hij, Function.update_self]
    exact abs_add_mul_sgn1 (by linarith [abs_nonneg (w i)])
  have hvj : |v j| = |w j| - t := by
    simp only [v, pairStep, Function.update_self]
    rw [sub_eq_add_neg, ← neg_mul,
      abs_add_mul_sgn1 (by linarith [min_le_right (β - |w i|) |w j|]), ← sub_eq_add_neg]
  have hvrest : ∀ r, r ≠ i → r ≠ j → v r = w r := fun r hri hrj => by
    simp only [v, pairStep, Function.update_of_ne hrj, Function.update_of_ne hri]
  have hmemD : ∀ {r}, 0 < |w r| → r ∈ D := fun hr =>
    of_not_not fun h => hr.ne' (by rw [hsupp _ h, abs_zero])
  have hl1 : l1Norm v = l1Norm w := by
    have h1 := l1Norm_update w i (w i + t * sgn1 (w i))
    have h2 := l1Norm_update (Function.update w i (w i + t * sgn1 (w i))) j (w j - t * sgn1 (w j))
    rw [Function.update_of_ne hij.symm] at h2
    simp only [v, pairStep, Function.update_of_ne hij, Function.update_self] at hvi hvj ⊢
    linarith
  have hsub : (Finset.univ.filter fun r : Fin N => 0 < |v r| ∧ |v r| < β) ⊆
      (Finset.univ.filter fun r : Fin N => 0 < |w r| ∧ |w r| < β) := fun r hr => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
    by_cases hri : r = i
    · exact hri ▸ ⟨hi0, hiβ⟩
    · by_cases hrj : r = j
      · exact hrj ▸ ⟨hj0, hjβ⟩
      · simpa only [hvrest r hri hrj] using (Finset.mem_filter.mp hr).2
  refine ⟨ht_pos, fun r hr => by
      rw [hvrest r (fun h => hr (h ▸ hmemD hi0)) (fun h => hr (h ▸ hmemD hj0)), hsupp r hr],
    hl1, fun r => ?_, Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hsub).mpr ?_⟩
  · by_cases hri : r = i
    · exact hri ▸ (by linarith [hvi, min_le_left (β - |w i|) |w j|])
    · by_cases hrj : r = j
      · exact hrj ▸ (by linarith [hvj])
      · rw [hvrest r hri hrj]
        exact hlinf r
  · rcases le_total (β - |w i|) |w j| with hle | hle
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0, hiβ⟩, fun hi => ?_⟩
      linarith [(Finset.mem_filter.mp hi).2.2, min_eq_left hle]
    · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hjβ⟩, fun hj => ?_⟩
      linarith [(Finset.mem_filter.mp hj).2.1, min_eq_right hle]

private lemma card_one_step {N k : ℕ} {β : ℝ} (hβpos : 0 < β)
    (D : Finset (Fin N)) (w : Fin N → ℝ)
    (hm1 : (Finset.univ.filter fun j : Fin N => 0 < |w j| ∧ |w j| < β).card = 1)
    (hwD : ∀ j, j ∉ D → w j = 0) (hwl1 : l1Norm w ≤ (k : ℝ) * β)
    (hwlinf : ∀ j, |w j| ≤ β) :
    HasVertexComb k β D w := by
  classical
  set E := Finset.univ.filter fun j : Fin N => |w j| = β
  obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp hm1
  obtain ⟨hj₀pos, hj₀lt⟩ :=
    (Finset.mem_filter.mp (hj₀eq.symm ▸ Finset.mem_singleton_self j₀)).2
  have hj₀D : j₀ ∈ D := of_not_not fun h => hj₀pos.ne' (by rw [hwD j₀ h, abs_zero])
  have hj₀notE : j₀ ∉ E := fun h => by linarith [(Finset.mem_filter.mp h).2]
  have hEcard_lt : E.card < k := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => |w r|)
      (Finset.subset_univ (insert j₀ E)) fun _ _ _ => abs_nonneg _
    rw [Finset.sum_insert hj₀notE, sum_eq_card_mul fun j hj => (Finset.mem_filter.mp hj).2] at hsum
    cast_nlinarith [hwl1, hj₀pos, show l1Norm w = ∑ r : Fin N, |w r| from rfl]
  have hmk : ∀ c : ℝ, (c = 0 ∨ c = β ∨ c = -β) →
      HasVertexComb k β D (Function.update w j₀ c) := fun c hc => by
    refine singleVertexComb <| vertex_of_val_card hβpos D _
      (fun r hr => by rw [Function.update_of_ne (fun h : r = j₀ => hr (h ▸ hj₀D)), hwD r hr])
      (fun r => ?_) ?_
    · by_cases h : r = j₀
      · simpa only [h, Function.update_self] using hc
      · rw [Function.update_of_ne h]
        exact val_of_not_frac hβpos (hwlinf r) fun hf =>
          h (Finset.mem_singleton.mp (hj₀eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hf⟩))
    · have hsub : (Finset.univ.filter fun j => |Function.update w j₀ c j| = β) ⊆ insert j₀ E :=
        fun r hr => by
          by_cases h : r = j₀
          · exact Finset.mem_insert.mpr (Or.inl h)
          · exact Finset.mem_insert_of_mem <| Finset.mem_filter.mpr
              ⟨Finset.mem_univ r, Function.update_of_ne h c w ▸ (Finset.mem_filter.mp hr).2⟩
      finset_card
  have hcomb : (|w j₀| / β) • Function.update w j₀ (β * sgn1 (w j₀)) +
      (1 - |w j₀| / β) • Function.update w j₀ 0 = w := funext fun r => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hr : r = j₀
    · subst hr
      simp only [Function.update_self, mul_zero, add_zero]
      rw [← mul_assoc, div_mul_cancel₀ _ hβpos.ne', abs_mul_sgn1]
    · simp only [Function.update_of_ne hr]
      ring
  have hs₀ : β * sgn1 (w j₀) = 0 ∨ β * sgn1 (w j₀) = β ∨ β * sgn1 (w j₀) = -β := by
    simp only [sgn1]
    split_ifs <;> simp only [mul_one, mul_neg, or_true, true_or]
  exact convex_comb_merge (div_nonneg (abs_nonneg _) hβpos.le)
    (by linarith [(div_le_one hβpos).mpr hj₀lt.le]) hcomb
    (hmk _ hs₀) (hmk 0 (Or.inl rfl))

private lemma exists_sparse_polytope_pos {N k : ℕ} {β : ℝ} (hβpos : 0 < β)
    (D : Finset (Fin N)) (m : ℕ) (w : Fin N → ℝ)
    (hm : (Finset.univ.filter fun j : Fin N => 0 < |w j| ∧ |w j| < β).card = m)
    (hwD : ∀ j, j ∉ D → w j = 0) (hwl1 : l1Norm w ≤ (k : ℝ) * β)
    (hwlinf : ∀ j, |w j| ≤ β) :
    HasVertexComb k β D w := by
  classical
  induction m using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    by_cases hm0 : m = 0
    · set E := Finset.univ.filter fun j : Fin N => |w j| = β
      have hF0 := Finset.card_eq_zero.mp (hm.trans hm0)
      have hEcard : E.card ≤ k := by
        have hsum := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => |w r|)
          (Finset.subset_univ E) fun _ _ _ => abs_nonneg _).trans hwl1
        rw [sum_eq_card_mul fun j hj => (Finset.mem_filter.mp hj).2] at hsum
        cast_nlinarith [hsum, hβpos]
      exact singleVertexComb <| vertex_of_val_card hβpos D w hwD (fun j =>
        val_of_not_frac hβpos (hwlinf j) fun hf =>
          Finset.notMem_empty j (hF0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hf⟩)) hEcard
    · by_cases hm1 : m = 1
      · exact card_one_step hβpos D w (hm.trans hm1) hwD hwl1 hwlinf
      · set F := Finset.univ.filter fun j : Fin N => 0 < |w j| ∧ |w j| < β
        obtain ⟨i, hiF, j, hjF, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
        obtain ⟨hi0, hiβ⟩ := (Finset.mem_filter.mp hiF).2
        obtain ⟨hj0, hjβ⟩ := (Finset.mem_filter.mp hjF).2
        obtain ⟨ht₁pos, hv₁D, hv₁l1, hv₁linf, hv₁lt⟩ :=
          pairStep_props D w hwD hwlinf hij hi0 hiβ hj0 hjβ
        obtain ⟨ht₂pos, hv₂D, hv₂l1, hv₂linf, hv₂lt⟩ :=
          pairStep_props D w hwD hwlinf hij.symm hj0 hjβ hi0 hiβ
        set t₁ := min (β - |w i|) |w j|
        set t₂ := min (β - |w j|) |w i|
        have ht_pos : 0 < t₁ + t₂ := by linarith
        have hcomb : (t₂ / (t₁ + t₂)) • pairStep w i j t₁ +
            (1 - t₂ / (t₁ + t₂)) • pairStep w j i t₂ = w := funext fun r => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairStep]
          by_cases hri : r = i
          · subst hri
            update_simp
            field_simp [ht_pos.ne']
            ring
          · by_cases hrj : r = j
            · subst hrj
              update_simp
              field_simp [ht_pos.ne']
              ring
            · update_simp
              ring
        exact convex_comb_merge (div_nonneg ht₂pos.le ht_pos.le)
          (by linarith [(div_le_one ht_pos).mpr (by linarith : t₂ ≤ t₁ + t₂)]) hcomb
          (ih _ (hm ▸ hv₁lt) _ rfl hv₁D (hv₁l1.trans_le hwl1) hv₁linf)
          (ih _ (hm ▸ hv₂lt) _ rfl hv₂D (hv₂l1.trans_le hwl1) hv₂linf)

/-- **Sparse polytope decomposition** ([CaiZhang2014], Lemma 1.1): every vector `v` supported in
`D` with `l1Norm v ≤ k * β` and coordinatewise bound `|v j| ≤ β` (`B₁(k β) ∩ B_∞(β)`) is a
convex combination of `k`-sparse `{0, β, -β}` vertices supported in `D`, each with squared `ℓ₂`
norm at most `k * β²`. -/
theorem exists_sparse_polytope_convex_comb {N k : ℕ} {β : ℝ}
    (D : Finset (Fin N)) (v : Fin N → ℝ) (hsupp : ∀ j : Fin N, j ∉ D → v j = 0)
    (hl1 : l1Norm v ≤ (k : ℝ) * β) (hlinf : ∀ j : Fin N, |v j| ≤ β) :
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin N → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧
      (∑ ℓ : Fin L, lam ℓ) = 1 ∧
      (∑ ℓ : Fin L, lam ℓ • u ℓ) = v ∧
      ∀ ℓ : Fin L,
        IsSparse k (u ℓ) ∧
          (∀ j : Fin N, j ∉ D → u ℓ j = 0) ∧
          (∀ j : Fin N, u ℓ j = 0 ∨ u ℓ j = β ∨ u ℓ j = -β) ∧
          l2NormSq (u ℓ) ≤ (k : ℝ) * β ^ 2 := by
  by_cases hv0 : v = 0
  · subst hv0
    exact singleVertexComb ⟨isSparse_zero, fun _ _ => rfl, fun _ => Or.inl rfl, by
      simp only [l2NormSq, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      positivity⟩
  · have hβpos : 0 < β := by
      have ⟨j, hj⟩ : ∃ j : Fin N, v j ≠ 0 := Function.ne_iff.mp hv0
      exact lt_of_lt_of_le (abs_pos.mpr hj) (hlinf j)
    exact exists_sparse_polytope_pos hβpos D _ v rfl hsupp hl1 hlinf

/-! ### 2. Sharp `δ_{2s} < 1 / √2` robust NSP and Basis Pursuit recovery -/

/-- Cai–Zhang contraction parameter `ρ(δ) = √(√2 δ / (4 - 3√2 δ)) ∈ [0, 1)` for `δ < 1 / √2`. -/
@[expose] noncomputable def caiZhangRho (δ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt 2 * δ / (4 - 3 * Real.sqrt 2 * δ))

/-- Cai–Zhang stability parameter `τ(δ) = 4√(1 + δ) / (4 - 3√2 δ)`. -/
@[expose] noncomputable def caiZhangTau (δ : ℝ) : ℝ :=
  4 * Real.sqrt (1 + δ) / (4 - 3 * Real.sqrt 2 * δ)

private lemma l2NormSq_smul_add_disjoint {N : ℕ} (a b : ℝ) {x y : Fin N → ℝ}
    (hdisj : ∀ j : Fin N, x j * y j = 0) :
    l2NormSq (a • x + b • y) = a ^ 2 * l2NormSq x + b ^ 2 * l2NormSq y := by
  simp only [l2NormSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [show (a * x j + b * y j) ^ 2 = a ^ 2 * x j ^ 2 + b ^ 2 * y j ^ 2 + 2 * a * b * (x j * y j)
      by ring, hdisj j, mul_zero, add_zero]

private lemma caiZhang_den_bounds {δ : ℝ} (hδ : δ < 1 / Real.sqrt 2) :
    Real.sqrt 2 * δ < 1 ∧ 0 < 4 - 3 * Real.sqrt 2 * δ := by
  have hrt2δ : Real.sqrt 2 * δ < 1 := by
    linarith [(lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp hδ]
  exact ⟨hrt2δ, by linarith⟩

private lemma quadratic_root_bound {a b c x : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hquad : a * x ^ 2 ≤ b * x + c) :
    x ≤ b / a + Real.sqrt (c / a) := by
  by_cases hx : x ≤ b / a
  · linarith [Real.sqrt_nonneg (c / a)]
  · have hsq : (x - b / a) ^ 2 ≤ c / a := by
      rw [le_div_iff₀ ha]
      have h1 : a * (x - b / a) ^ 2 = (a * x ^ 2 - b * x) - b * (x - b / a) := by
        field_simp [ha.ne']
      nlinarith [mul_nonneg hb (by linarith : 0 ≤ x - b / a)]
    linarith [Real.le_sqrt_of_sq_le hsq]

private lemma cai_zhang_zero_tail_case {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2)
    (v : Fin N → ℝ) (S : Finset (Fin N)) (hS : S.card ≤ s)
    (hl1h : l1Norm (restrictSupport Sᶜ v) = 0) :
    l2Norm (restrictSupport S v) ≤
      caiZhangRho δ / Real.sqrt s * l1Norm (restrictSupport Sᶜ v) +
        caiZhangTau δ * l2Norm (A.mulVec v) := by
  have hδ0 : 0 ≤ δ := hrip.1
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hrt2δ, hden⟩ := caiZhang_den_bounds hδ
  set x₀ := restrictSupport S v
  have hv_eq : v = x₀ := by
    rw [← restrictSupport_add_compl S v, (l1Norm_eq_zero_iff _).mp hl1h, add_zero]
  have hrip_lo : (1 - δ) * l2NormSq x₀ ≤ l2NormSq (A.mulVec v) :=
    hv_eq.symm ▸ (hrip.2 x₀ (isSparse_restrictSupport (by omega) v)).1
  have htau_ge : 1 ≤ (1 - δ) * (caiZhangTau δ) ^ 2 := by
    rw [caiZhangTau, div_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_div_assoc', one_le_div (sq_pos_of_pos hden)]
    have : 34 * δ ≤ 24 * Real.sqrt 2 := by nlinarith
    nlinarith
  have hsq : l2Norm x₀ ^ 2 ≤ (caiZhangTau δ * l2Norm (A.mulVec v)) ^ 2 := by
    rw [l2Norm_sq, mul_pow, l2Norm_sq]
    nlinarith [l2NormSq_nonneg x₀, mul_le_mul_of_nonneg_right hrip_lo (sq_nonneg (caiZhangTau δ))]
  have hτ0 : 0 ≤ caiZhangTau δ := div_nonneg (by positivity) hden.le
  rw [hl1h, mul_zero, zero_add]
  nlinarith [l2Norm_nonneg x₀, mul_nonneg hτ0 (l2Norm_nonneg (A.mulVec v))]

private lemma skew_polar_constants :
    let c : ℝ := Real.sqrt 2 - 1
    1 - c ^ 4 = 2 * c * (1 + c ^ 2) ∧ 0 < 1 - c ^ 4 ∧
      (1 + c ^ 4) / (1 - c ^ 4) = 3 * Real.sqrt 2 / 4 ∧
      2 * c ^ 2 / (1 - c ^ 4) = Real.sqrt 2 / 4 := by
  intro c
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1mc4 : 1 - c ^ 4 = 2 * c * (1 + c ^ 2) := by
    dsimp only [c]
    nlinarith [hrt2_sq]
  have h1mc4_pos : 0 < 1 - c ^ 4 := by
    have hcpos : 0 < c := by
      dsimp only [c]
      nlinarith [hrt2_sq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [h1mc4]
    positivity
  have hdiv : ∀ p q : ℝ, p * 4 = q * (1 - c ^ 4) → p / (1 - c ^ 4) = q / 4 := fun p q h =>
    (div_eq_div_iff h1mc4_pos.ne' (by norm_num)).mpr h
  refine ⟨h1mc4, h1mc4_pos, hdiv _ _ ?_, hdiv _ _ ?_⟩
  · dsimp only [c]
    nlinarith [hrt2_sq]
  · dsimp only [c]
    nlinarith [hrt2_sq]

private lemma cai_zhang_skew_polar_vertex {m N s k : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ α : ℝ}
    (hrip : HasRIP A (2 * s) δ) {S D₁ D₂ : Finset (Fin N)} {z₀ w : Fin N → ℝ}
    (hD₂_eq : D₂ = Sᶜ \ D₁) (hk_le : k ≤ s) (hcard_SD : (S ∪ D₁).card + k ≤ 2 * s)
    (hz₀_supp : ∀ j : Fin N, j ∉ S ∪ D₁ → z₀ j = 0)
    (hw_sp : IsSparse k w) (hwD₂ : ∀ j : Fin N, j ∉ D₂ → w j = 0)
    (hwl2 : l2NormSq w ≤ (k : ℝ) * α ^ 2) :
    (1 - 3 * Real.sqrt 2 / 4 * δ) * l2NormSq z₀ - (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * α ^ 2) ≤
      ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w) i := by
  classical
  let c : ℝ := Real.sqrt 2 - 1
  obtain ⟨h1mc4, h1mc4_pos, hratio1, hratio2⟩ := skew_polar_constants
  obtain ⟨Sw, hSw_card, hSw_0⟩ := hw_sp
  let W := (S ∪ D₁) ∪ (Sw ∩ D₂)
  have hW_card : W.card ≤ 2 * s :=
    (Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left ((Finset.card_le_card Finset.inter_subset_left).trans hSw_card) _).trans
        hcard_SD)
  have hw_W : ∀ j, j ∉ W → w j = 0 := fun j hj => by
    by_cases hjD₂ : j ∈ D₂
    · exact hSw_0 j fun h => hj (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hjD₂⟩))
    · exact hwD₂ j hjD₂
  have hz₀_W : ∀ j, j ∉ W → z₀ j = 0 := fun j hj =>
    hz₀_supp j fun h => hj (Finset.mem_union_left _ h)
  have hdisj : ∀ j : Fin N, z₀ j * w j = 0 := fun j => by
    by_cases hj : j ∈ D₂
    · rw [hz₀_supp j (by grind [Finset.mem_compl]), zero_mul]
    · rw [hwD₂ j hj, mul_zero]
  have hlo := (hrip.2 (z₀ + c • w) (isSparse_add_of_vanish hW_card hz₀_W fun j hj => by
    simp only [Pi.smul_apply, hw_W j hj, smul_zero])).1
  have hhi := (hrip.2 (c • z₀ - w) (isSparse_sub_of_vanish hW_card (fun j hj => by
    simp only [Pi.smul_apply, hz₀_W j hj, smul_zero]) hw_W)).2
  have hnorm1 : l2NormSq (z₀ + c • w) = l2NormSq z₀ + c ^ 2 * l2NormSq w := by
    simpa only [one_smul, one_pow, one_mul] using l2NormSq_smul_add_disjoint 1 c hdisj
  have hnorm2 : l2NormSq (c • z₀ - w) = c ^ 2 * l2NormSq z₀ + l2NormSq w := by
    simpa only [neg_one_smul, ← sub_eq_add_neg, neg_one_sq, one_mul] using
      l2NormSq_smul_add_disjoint c (-1) hdisj
  rw [hnorm1] at hlo
  rw [hnorm2] at hhi
  have hpol : l2NormSq (A.mulVec (z₀ + c • w)) - c ^ 2 * l2NormSq (A.mulVec (c • z₀ - w)) =
      (1 - c ^ 4) * ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w) i := by
    simp only [l2NormSq, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      have h1 : (A.mulVec z₀ i + c * A.mulVec w i) ^ 2 -
          c ^ 2 * (c * A.mulVec z₀ i - A.mulVec w i) ^ 2 =
          (1 - c ^ 4) * (A.mulVec z₀ i) ^ 2 +
            2 * c * (1 + c ^ 2) * (A.mulVec z₀ i * A.mulVec w i) := by ring
      rw [h1, ← h1mc4]
      ring
  have hwl2_s : l2NormSq w ≤ (s : ℝ) * α ^ 2 :=
    hwl2.trans (mul_le_mul_of_nonneg_right (by cast_linarith : (k : ℝ) ≤ (s : ℝ)) (sq_nonneg α))
  have hmul := mul_le_mul_of_nonneg_left hwl2_s
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hrip.1) (sq_nonneg c))
  have hmul_eq : (1 - c ^ 4) * ((1 - 3 * Real.sqrt 2 / 4 * δ) * l2NormSq z₀ -
        (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * α ^ 2)) =
      (1 - c ^ 4 - δ * (1 + c ^ 4)) * l2NormSq z₀ - 2 * δ * c ^ 2 * ((s : ℝ) * α ^ 2) := by
    rw [← hratio1, ← hratio2]
    field_simp [h1mc4_pos.ne']
    ring
  nlinarith [mul_le_mul_of_nonneg_left hhi (sq_nonneg c), hpol]

private lemma cai_zhang_convex_avg_inner {m N L : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {z₀ h₂ v : Fin N → ℝ} {lam : Fin L → ℝ} {w : Fin L → Fin N → ℝ} {B : ℝ}
    (hv_eq : z₀ + h₂ = v) (hlam0 : ∀ ℓ, 0 ≤ lam ℓ) (hlam1 : ∑ ℓ, lam ℓ = 1)
    (hwsum : ∑ ℓ, lam ℓ • w ℓ = h₂)
    (hstep : ∀ ℓ, B ≤ ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w ℓ) i) :
    B ≤ ∑ i : Fin m, A.mulVec z₀ i * A.mulVec v i := by
  have hsumz : ∑ ℓ : Fin L, lam ℓ • (z₀ + w ℓ) = v := funext fun j => by
    have hwj := congrFun hwsum j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, hlam1, one_mul] at hwj ⊢
    rw [hwj, ← hv_eq, Pi.add_apply]
  have h1 : ∑ ℓ : Fin L, lam ℓ * B = B := by rw [← Finset.sum_mul, hlam1, one_mul]
  have h2 : ∑ ℓ : Fin L, lam ℓ * ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w ℓ) i =
      ∑ i : Fin m, A.mulVec z₀ i * A.mulVec v i := by
    rw [← hsumz]
    sum_ring [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply]
  rw [← h1, ← h2]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hstep ℓ) (hlam0 ℓ)

private lemma cai_zhang_finish_quad {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hs : 1 ≤ s) (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2)
    {v z₀ h : Fin N → ℝ} (hz₀_sp2s : IsSparse (2 * s) z₀)
    (havg : (1 - 3 * Real.sqrt 2 / 4 * δ) * l2NormSq z₀ -
        (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * (l1Norm h / (s : ℝ)) ^ 2) ≤
      ∑ i : Fin m, A.mulVec z₀ i * A.mulVec v i) :
    l2Norm z₀ ≤ caiZhangRho δ / Real.sqrt s * l1Norm h + caiZhangTau δ * l2Norm (A.mulVec v) := by
  have hδ0 : 0 ≤ δ := hrip.1
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨_, hden⟩ := caiZhang_den_bounds hδ
  have hquad : (1 - 3 * Real.sqrt 2 / 4 * δ) * l2Norm z₀ ^ 2 ≤
      (Real.sqrt (1 + δ) * l2Norm (A.mulVec v)) * l2Norm z₀ +
        (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * (l1Norm h / (s : ℝ)) ^ 2) := by
    rw [l2Norm_sq]
    linarith [sum_mul_le_l2Norm (A.mulVec z₀) (A.mulVec v),
      mul_le_mul_of_nonneg_right (l2Norm_mulVec_le_of_hasRIP hrip hz₀_sp2s)
        (l2Norm_nonneg (A.mulVec v))]
  have hroot := quadratic_root_bound (x := l2Norm z₀)
    (by linarith : 0 < 1 - 3 * Real.sqrt 2 / 4 * δ)
    (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _)) hquad
  have hterm1 : Real.sqrt (1 + δ) * l2Norm (A.mulVec v) / (1 - 3 * Real.sqrt 2 / 4 * δ) =
      caiZhangTau δ * l2Norm (A.mulVec v) := by
    rw [caiZhangTau]
    field_simp [hden.ne']
  have hterm2 : Real.sqrt ((Real.sqrt 2 / 4 * δ) * ((s : ℝ) * (l1Norm h / (s : ℝ)) ^ 2) /
        (1 - 3 * Real.sqrt 2 / 4 * δ)) =
      caiZhangRho δ / Real.sqrt s * l1Norm h := by
    have hinside : (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * (l1Norm h / (s : ℝ)) ^ 2) /
          (1 - 3 * Real.sqrt 2 / 4 * δ) =
        (Real.sqrt 2 * δ / (4 - 3 * Real.sqrt 2 * δ)) * (l1Norm h / Real.sqrt s) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hs_pos.le]
      field_simp [hs_pos.ne', hden.ne']
    rw [hinside, Real.sqrt_mul (div_nonneg (by positivity) hden.le),
      Real.sqrt_sq (div_nonneg (l1Norm_nonneg h) (Real.sqrt_nonneg _)), caiZhangRho]
    ring
  linarith

private lemma cai_zhang_tail_split {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ) (S : Finset (Fin N))
    (hα_pos : 0 < l1Norm (restrictSupport Sᶜ v) / (s : ℝ)) :
    let h := restrictSupport Sᶜ v
    let α := l1Norm h / (s : ℝ)
    let D₁ : Finset (Fin N) := Sᶜ.filter fun j => α < |h j|
    let D₂ : Finset (Fin N) := Sᶜ \ D₁
    let h₁ := restrictSupport D₁ h
    let h₂ := restrictSupport D₂ h
    D₁.card < s ∧ l1Norm h₂ ≤ ((s - D₁.card : ℕ) : ℝ) * α ∧ (∀ j : Fin N, |h₂ j| ≤ α) ∧
      (restrictSupport S v + h₁) + h₂ = v ∧
      l2Norm (restrictSupport S v) ≤ l2Norm (restrictSupport S v + h₁) := by
  classical
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  intro h α D₁ D₂ h₁ h₂
  have hD₁_sub : D₁ ⊆ Sᶜ := Finset.filter_subset _ _
  have hh_idem : restrictSupport Sᶜ h = h := funext fun j => by
    by_cases hj : j ∈ Sᶜ <;> grind
  have hl1_eq : (s : ℝ) * α = l1Norm h := mul_div_cancel₀ (l1Norm h) hs_pos.ne'
  have hD₁_const : ∑ _ ∈ D₁, α = (D₁.card : ℝ) * α := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hD₁_lt : D₁.card < s := by
    rcases D₁.eq_empty_or_nonempty with hD₁e | hD₁ne
    · rw [hD₁e, Finset.card_empty]
      omega
    · have hstrict : (D₁.card : ℝ) * α < ∑ j ∈ D₁, |h j| :=
        hD₁_const ▸ Finset.sum_lt_sum_of_nonempty hD₁ne fun j hj => (Finset.mem_filter.mp hj).2
      have hle : ∑ j ∈ D₁, |h j| ≤ l1Norm h :=
        Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |h j|)
          (Finset.subset_univ D₁) fun _ _ _ => abs_nonneg _
      cast_nlinarith [hstrict, hle, hl1_eq, hα_pos]
  have hh₂_l1 : l1Norm h₂ ≤ ((s - D₁.card : ℕ) : ℝ) * α := by
    have hD₁_sum : (D₁.card : ℝ) * α ≤ l1Norm h₁ := by
      rw [l1Norm_restrictSupport_eq, ← hD₁_const]
      exact Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
    have hl1_split : l1Norm h₁ + l1Norm h₂ = l1Norm h := by
      rw [l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq,
        ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hD₁_sub,
        ← l1Norm_restrictSupport_eq Sᶜ h, hh_idem]
    rw [Nat.cast_sub (Nat.le_of_lt hD₁_lt)]
    nlinarith
  have hh₂_linf : ∀ j : Fin N, |h₂ j| ≤ α := fun j => by
    by_cases hj : j ∈ D₂
    · simp only [h₂, restrictSupport_of_mem hj]
      simp only [D₂, D₁, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hj
      exact hj.2 hj.1
    · simp only [h₂, restrictSupport_of_notMem hj, abs_zero]
      exact hα_pos.le
  have hv_eq : (restrictSupport S v + h₁) + h₂ = v := by
    rw [add_assoc, restrictSupport_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hD₁_sub, hh_idem, restrictSupport_add_compl]
  have hx₀_le : l2Norm (restrictSupport S v) ≤ l2Norm (restrictSupport S v + h₁) := by
    have hadd := l2NormSq_smul_add_disjoint 1 1 (x := restrictSupport S v) (y := h₁) fun j => by
      by_cases hj : j ∈ S
      · have hjD : j ∉ D₁ := fun hm => (Finset.mem_compl.mp (hD₁_sub hm)) hj
        grind
      · grind
    simp only [one_smul, one_pow, one_mul] at hadd
    exact Real.sqrt_le_sqrt (by linarith [l2NormSq_nonneg h₁])
  exact ⟨hD₁_lt, hh₂_l1, hh₂_linf, hv_eq, hx₀_le⟩

/-- A step towards recovery at the `t = 2` threshold of [CaiZhang2014], Theorem 2.1, which states
recovery bounds and not a null space property: **`ℓ₂`-robust NSP for `δ_{2s} < 1 / √2`**, holding
for all `s : ℕ`. -/
theorem cai_zhang_rip_robustNSP {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2) :
    HasRobustNSP A s (caiZhangRho δ) (caiZhangTau δ) := by
  classical
  have hδ0 : 0 ≤ δ := hrip.1
  obtain ⟨hrt2δ, hden⟩ := caiZhang_den_bounds hδ
  have hρ1 : caiZhangRho δ < 1 := by
    rw [caiZhangRho, Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden]
    linarith
  have hτ0 : 0 ≤ caiZhangTau δ := div_nonneg (by positivity) hden.le
  refine ⟨Real.sqrt_nonneg _, hρ1, hτ0, fun v S hS => ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hS), l2Norm, l2NormSq_restrictSupport_eq,
      Finset.sum_empty, Real.sqrt_zero]
    exact add_nonneg
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (l1Norm_nonneg _))
      (mul_nonneg hτ0 (l2Norm_nonneg _))
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    set h := restrictSupport Sᶜ v
    set α := l1Norm h / (s : ℝ)
    rcases eq_or_lt_of_le (div_nonneg (l1Norm_nonneg h) hs_pos.le : 0 ≤ α) with hα_eq | hα_pos
    · exact cai_zhang_zero_tail_case hrip hδ v S hS
        ((div_eq_zero_iff.mp hα_eq.symm).resolve_right hs_pos.ne')
    · set D₁ : Finset (Fin N) := Sᶜ.filter fun j => α < |h j|
      set D₂ : Finset (Fin N) := Sᶜ \ D₁
      obtain ⟨hD₁_lt, hh₂_l1, hh₂_linf, hv_eq, hx₀_le⟩ := cai_zhang_tail_split hs v S hα_pos
      obtain ⟨L, lam, w, hlam0, hlam1, hwsum, hwok⟩ :=
        exists_sparse_polytope_convex_comb D₂ (restrictSupport D₂ h)
          (fun _ hj => restrictSupport_of_notMem hj) hh₂_l1 hh₂_linf
      set z₀ := restrictSupport S v + restrictSupport D₁ h
      have hz₀_supp : ∀ j : Fin N, j ∉ S ∪ D₁ → z₀ j = 0 := fun j hj => by
        grind [Pi.add_apply]
      have hz₀_card : (S ∪ D₁).card + (s - D₁.card) ≤ 2 * s := by
        have := Finset.card_union_le S D₁
        change D₁.card < s at hD₁_lt
        omega
      have havg := cai_zhang_convex_avg_inner hv_eq hlam0 hlam1 hwsum fun ℓ =>
        cai_zhang_skew_polar_vertex hrip rfl (Nat.sub_le s D₁.card) hz₀_card hz₀_supp
          (hwok ℓ).1 (hwok ℓ).2.1 (hwok ℓ).2.2.2
      exact hx₀_le.trans (cai_zhang_finish_quad hs hrip hδ ⟨S ∪ D₁, by omega, hz₀_supp⟩ havg)

/-- **Sharp `δ_{2s} < 1 / √2` exact uniform Basis Pursuit recovery** ([CaiZhang2014],
Theorem 2.1, `t = 2`), holding for all `s : ℕ`. -/
theorem cai_zhang_exact_basisPursuit {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2)
    {x xHat : Fin N → ℝ} (hx : IsSparse s x) (hsol : IsBasisPursuitSol A (A.mulVec x) xHat) :
    xHat = x :=
  ((hasNullSpaceProperty_iff_basisPursuit_unique A).mp
    (cai_zhang_rip_robustNSP hrip hδ).toL1RobustNSP.toNullSpaceProperty x hx).2 xHat hsol

/-- A recovery bound after [CaiZhang2014], Theorem 2.1, and not that theorem: stable and noisy Basis
Pursuit `ℓ₂` and `ℓ₁` recovery for `s ≥ 1` at its `t = 2` threshold `δ_{2s} < 1 / √2`, with
different error constants.

The constants here come from the robust null space property (`cai_zhang_rip_robustNSP`). In the `ℓ₂`
bound, compared with the source's at constraint radius `η = ε`, the coefficient of `ε` is larger by
the factor `(1 + ρ) * (2 + ρ) / √2`, `ρ = caiZhangRho δ`, and the coefficient of
`bestSparseErrL1 s x` is smaller at `δ = 0` but larger near `1 / √2`. The source also allows `η ≥ ε`
and covers the Dantzig selector constraint; neither is stated here. It has no `ℓ₁` bound. -/
theorem cai_zhang_noisy_basisPursuit_l2 {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hs : 1 ≤ s) (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2)
    {x xHat : Fin N → ℝ} {y : Fin m → ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hsol : IsNoisyBasisPursuitSol A y ε xHat) :
    let ρ := caiZhangRho δ
    let τ := caiZhangTau δ
    l2Norm (xHat - x) ≤
      (1 + 2 * ρ) * (1 + ρ) / ((1 - ρ) * Real.sqrt s) * bestSparseErrL1 s x +
        2 * (2 + ρ) / (1 - ρ) * τ * ε ∧
      l1Norm (xHat - x) ≤
        2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x +
          4 * τ * Real.sqrt s / (1 - ρ) * ε := by
  have hr := cai_zhang_rip_robustNSP hrip hδ
  exact ⟨hr.noisy_recovery_l2 hs hx hsol, hr.noisy_recovery_l1 hx hsol⟩

end Cslib.CompressedSensing
