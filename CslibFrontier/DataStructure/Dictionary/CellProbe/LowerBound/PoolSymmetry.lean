/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.CellProbe.LowerBound.CandidateReplay
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Symmetry

/-!
# Query-Free Inner Pool Symmetry and `stateFiber` Markov Bound

Uniformity of the post-segment dictionary `pairBOf` under `actSeed8Equiv` (from
`InnerGame.PoolDist`) and Markov sub-conditioning on decoded-state fiber multiplicities
(`prob_gt_cap_stateFiber_le`).

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.pairBOf`: post-segment `SizedDict` extracted from
  `(s, B)`.

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.val_pairBOf_eq`: pointwise value of `pairBOf`.
* `Cslib.DataStructure.Dictionary.CellProbe.prob_gt_cap_stateFiber_le`: Markov bound restricting the
  multiplicity of `stateFiber` relative to its uniform marginal.
-/

public section

open scoped BigOperators ENNReal

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.Probability

/-! #### `T_B` uniformity and Markov sub-conditioning -/

open Classical in
private noncomputable def sizedDictOfFinset {U V n : ℕ} (S : Finset (Fin U)) (hS : S.card = n)
    (kv : Fin U → Fin V) : SizedDict U V n :=
  ⟨fun u => if u ∈ S then some (kv u).val else none,
   by rw [dom_ite_eq]; exact hS,
   fun u w hw => by
     by_cases hu : u ∈ S
     · simp only [hu, ↓reduceIte, Option.some.injEq] at hw; exact hw ▸ (kv u).isLt
     · simp only [hu, ↓reduceIte, reduceCtorEq] at hw⟩

open Classical in
private theorem dom_sizedDictOfFinset {U V n : ℕ} (S : Finset (Fin U)) (hS : S.card = n)
    (kv : Fin U → Fin V) : Dictionary.dom (sizedDictOfFinset S hS kv).val = S :=
  dom_ite_eq S kv

open Classical in
private theorem sizedDictOfFinset_apply {U V n : ℕ} (S : Finset (Fin U)) (hS : S.card = n)
    (kv : Fin U → Fin V) (u : Fin U) :
    (sizedDictOfFinset S hS kv).val u = if u ∈ S then some (kv u).val else none := rfl

open Classical in
private noncomputable def dictKV {U V n : ℕ} [NeZero V] (p : SizedDict U V n) (u : Fin U) :
    Fin V :=
  if h : (p.val u).isSome then ⟨(p.val u).get h, p.property.2 u _ (Option.some_get h).symm⟩
  else ⟨0, NeZero.pos V⟩

open Classical in
private theorem sizedDict_val_eq_ite {U V n : ℕ} [NeZero V] (p : SizedDict U V n) (u : Fin U) :
    p.val u = if u ∈ Dictionary.dom p.val then some (dictKV p u).val else none := by
  by_cases hu : u ∈ Dictionary.dom p.val
  · have his : (p.val u).isSome := Dictionary.mem_dom_iff_isSome.mp hu
    simp only [hu, ↓reduceIte, dictKV, dite_eq_left his]
    exact (Option.some_get his).symm
  · rw [ite_eq_right hu]; exact Dictionary.notMem_dom_iff.mp hu

open Classical in
private theorem dictKV_sizedDictOfFinset {U V n : ℕ} [NeZero V] (S : Finset (Fin U))
    (hS : S.card = n) (kv : Fin U → Fin V) {u : Fin U} (hu : u ∈ S) :
    dictKV (sizedDictOfFinset S hS kv) u = kv u :=
  Fin.ext <| by
    simp only [dictKV, sizedDictOfFinset, hu, ↓reduceIte, Option.isSome_some, ↓reduceDIte,
      Option.get_some]

open Classical in
private theorem sizedDictOfFinset_ext {U V n : ℕ} {S₁ S₂ : Finset (Fin U)} (hS₁ : S₁.card = n)
    (hS₂ : S₂.card = n) {kv₁ kv₂ : Fin U → Fin V}
    (hS : S₁ = S₂) (hkv : ∀ u ∈ S₁, kv₁ u = kv₂ u) :
    sizedDictOfFinset S₁ hS₁ kv₁ = sizedDictOfFinset S₂ hS₂ kv₂ := by
  subst hS; refine Subtype.ext (funext fun u => ?_)
  by_cases hu : u ∈ S₁
  · simp only [sizedDictOfFinset, hu, ↓reduceIte, hkv u hu]
  · simp only [sizedDictOfFinset, hu, ↓reduceIte]

open Classical in
private noncomputable def actSizedDictEquiv {U V n : ℕ} [NeZero V]
    (τ : Equiv.Perm (Fin U)) (δ : Fin U → Fin V) : SizedDict U V n ≃ SizedDict U V n where
  toFun p := sizedDictOfFinset ((Dictionary.dom p.val).map τ.toEmbedding)
    (by rw [Finset.card_map]; exact p.property.1) (fun u => dictKV p (τ.symm u) + δ u)
  invFun p := sizedDictOfFinset ((Dictionary.dom p.val).map τ.symm.toEmbedding)
    (by rw [Finset.card_map]; exact p.property.1) (fun u => dictKV p (τ u) - δ (τ u))
  left_inv p := Subtype.ext (funext fun u => by
    rw [sizedDict_val_eq_ite p u]
    dsimp only
    rw [sizedDictOfFinset_apply, dom_sizedDictOfFinset, Finset.map_map]
    rw [show (Dictionary.dom p.val).map (τ.toEmbedding.trans τ.symm.toEmbedding) =
        Dictionary.dom p.val by
      ext x
      simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.symm_apply_apply, exists_eq_right]]
    by_cases hu : u ∈ Dictionary.dom p.val
    · have hτu : τ u ∈ (Dictionary.dom p.val).map τ.toEmbedding := Finset.mem_map.mpr ⟨u, hu, rfl⟩
      simp only [hu, ↓reduceIte, dictKV_sizedDictOfFinset _ _ _ hτu,
        Equiv.symm_apply_apply, add_sub_cancel_right]
    · simp only [hu, ↓reduceIte])
  right_inv p := Subtype.ext (funext fun u => by
    rw [sizedDict_val_eq_ite p u]
    dsimp only
    rw [sizedDictOfFinset_apply, dom_sizedDictOfFinset, Finset.map_map]
    rw [show (Dictionary.dom p.val).map (τ.symm.toEmbedding.trans τ.toEmbedding) =
        Dictionary.dom p.val by
      ext x
      simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.apply_symm_apply, exists_eq_right]]
    by_cases hu : u ∈ Dictionary.dom p.val
    · have hτu : τ.symm u ∈ (Dictionary.dom p.val).map τ.symm.toEmbedding :=
        Finset.mem_map.mpr ⟨u, hu, rfl⟩
      simp only [hu, ↓reduceIte, dictKV_sizedDictOfFinset _ _ _ hτu,
        Equiv.apply_symm_apply, sub_add_cancel]
    · simp only [hu, ↓reduceIte])

open Classical in
private theorem exists_actSizedDictEquiv {U V n : ℕ} [NeZero V] (p₁ p₂ : SizedDict U V n) :
    ∃ (τ : Equiv.Perm (Fin U)) (δ : Fin U → Fin V), actSizedDictEquiv τ δ p₁ = p₂ := by
  obtain ⟨τ, hτ_map⟩ := Equiv.Perm.exists_map_finset_eq
    (Dictionary.dom p₁.val) (Dictionary.dom p₂.val) (p₁.property.1.trans p₂.property.1.symm)
  let δ (u : Fin U) : Fin V := dictKV p₂ u - dictKV p₁ (τ.symm u)
  refine ⟨τ, δ, Subtype.ext (funext fun u => ?_)⟩
  rw [sizedDict_val_eq_ite p₂ u]
  dsimp only [actSizedDictEquiv, Equiv.coe_fn_mk]
  rw [sizedDictOfFinset_apply, hτ_map]
  by_cases hu : u ∈ Dictionary.dom p₂.val
  · simp only [hu, ↓reduceIte, δ, add_sub_cancel]
  · simp only [hu, ↓reduceIte]

open Classical in
/-- Decoded post-segment `SizedDict` built from `(s, B)` by replacing deleted keys with `B`. -/
noncomputable def pairBOf {U V n : ℕ} (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n)
    (sb : HardKeyValSeed U V n × Finset (Fin U)) : SizedDict U V n :=
  let K_cand := (sb.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀) \
    Finset.univ.image (segDeletedKeys sb.1.keys sb.1.delPerm t₀ m ht₀)) ∪ sb.2
  if hK : K_cand.card = n then
    sizedDictOfFinset K_cand hK sb.1.kv
  else
    sizedDictOfFinset (sb.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀))
      (card_activeKeys sb.1 (Nat.le_of_add_right_le ht₀)) sb.1.kv

open Classical in
private theorem actSizedDictEquiv_pairBOf {U V n t₀ m : ℕ} [NeZero V] (ht₀ : t₀ + m ≤ n)
    (τ : Equiv.Perm (Fin U)) (δ : Fin U → Fin V)
    (sb : HardKeyValSeed U V n × Finset (Fin U)) :
    pairBOf t₀ m ht₀ (actSeed8Equiv τ δ sb.1, sb.2.map τ.toEmbedding) =
      actSizedDictEquiv τ δ (pairBOf t₀ m ht₀ sb) := by
  rcases sb with ⟨s, B⟩
  let S₀ := (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀) \
    Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)) ∪ B
  have hmap_S₀ : (((actSeed8Equiv τ δ s).activeKeys t₀ (Nat.le_of_add_right_le ht₀) \
        Finset.univ.image (segDeletedKeys (actSeed8Equiv τ δ s).keys
          (actSeed8Equiv τ δ s).delPerm t₀ m ht₀)) ∪ B.map τ.toEmbedding) =
      S₀.map τ.toEmbedding := by
    dsimp only [S₀]
    rw [actSeed8Equiv_activeKeys, actSeed8Equiv_deletedSet, Finset.map_union, Finset.map_sdiff]
  have hcard := (congrArg Finset.card hmap_S₀).trans (Finset.card_map _)
  have hkv_eq {T : Finset (Fin U)} (hT : T.card = n) {u : Fin U} (hu : u ∈ T.map τ.toEmbedding) :
      (actSeed8Equiv τ δ s).kv u = dictKV (sizedDictOfFinset T hT s.kv) (τ.symm u) + δ u := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      dictKV_sizedDictOfFinset T hT s.kv hx, actSeed8Equiv, Equiv.coe_fn_mk]
  dsimp only [pairBOf, actSizedDictEquiv, Equiv.coe_fn_mk]
  by_cases hc : S₀.card = n
  · rw [dite_eq_left (hcard.trans hc), dite_eq_left hc]
    exact sizedDictOfFinset_ext _ _ (dom_sizedDictOfFinset .. ▸ hmap_S₀) fun _ hu =>
      hkv_eq hc (hmap_S₀ ▸ hu)
  · rw [dite_eq_right (hcard.trans_ne hc), dite_eq_right hc]
    exact sizedDictOfFinset_ext _ _ (dom_sizedDictOfFinset .. ▸ actSeed8Equiv_activeKeys τ δ s t₀ _)
      fun _ hu => hkv_eq (card_activeKeys s _) (actSeed8Equiv_activeKeys τ δ s t₀ _ ▸ hu)

private theorem card_sdiff_deleted_union_eq {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n)
    (ht₀ : t₀ + m ≤ n) {B : Finset (Fin U)} (hB : B.card = m)
    (hdisj : Disjoint B (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀))) :
    ((s.activeKeys t₀ (Nat.le_of_add_right_le ht₀) \
      Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)) ∪ B).card = n := by
  rw [Finset.card_union_of_disjoint (Disjoint.mono_left Finset.sdiff_subset hdisj.symm),
    Finset.card_sdiff_of_subset (segDeletedKeys_subset_activeKeys s ht₀),
    card_activeKeys s (Nat.le_of_add_right_le ht₀), card_deletedSet s ht₀, hB]
  exact Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left m t₀) ht₀)

open Classical in
theorem val_pairBOf_eq {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n)
    (ht₀ : t₀ + m ≤ n) {B : Finset (Fin U)} (hB : B.card = m)
    (hdisj : Disjoint B (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀))) :
    (pairBOf t₀ m ht₀ (s, B)).val =
      fun u => if u ∈ (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀) \
          Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)) ∪ B
        then some (s.kv u).val else none := by
  dsimp only [pairBOf]
  rw [dite_eq_left (card_sdiff_deleted_union_eq s ht₀ hB hdisj)]
  rfl

open Classical in
theorem prob_gt_cap_stateFiber_le {U V n t₀ m g P_size cells w : ℕ} {γ R : ℝ}
    (hU : 2 * n ≤ U) (hU_pos_nat : 1 ≤ U) (hV : 1 ≤ V) {ht₀ : t₀ + m ≤ n}
    (hspace : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R)
    (ctx : PoolCtx U V n t₀ m g P_size ht₀)
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (stepIdx : ℕ) :
    let μ_g := innerPoolDist hU hV ctx.Fg ctx.hne
    let M_cap := (2 : ℝ) ^ (R + 1) * (U : ℝ) ^ (γ * (m : ℝ))
    (((μ_g.map fun sb => decide (M_cap <
      ((stateFiber D_det stepIdx (pairBOf t₀ m ht₀ sb).val).card : ℝ))) true).toReal) ≤
      (1 / 2) * (U : ℝ) ^ (-γ * (m : ℝ)) := by
  let _ : NeZero V := ⟨Nat.ne_of_gt hV⟩
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  let μ_g := innerPoolDist hU hV ctx.Fg ctx.hne
  let M_cap := (2 : ℝ) ^ (R + 1) * (U : ℝ) ^ (γ * (m : ℝ))
  have hunif_pair (p₁ p₂ : SizedDict U V n) :
      ((μ_g.map (pairBOf t₀ m ht₀)) p₁).toReal = ((μ_g.map (pairBOf t₀ m ht₀)) p₂).toReal := by
    obtain ⟨τ, δ, rfl⟩ := exists_actSizedDictEquiv p₁ p₂
    exact (PMF.toReal_map_apply_equiv μ_g (pairBOf t₀ m ht₀)
      ((actSeed8Equiv τ δ).prodCongr τ.finsetCongr) (actSizedDictEquiv τ δ)
      (fun sb => toReal_innerPoolDist_actSeed8Equiv hU hV ctx τ δ sb.1 sb.2)
      (fun sb => actSizedDictEquiv_pairBOf ht₀ τ δ sb) p₁).symm
  let N_tot := Fintype.card (SizedDict U V n)
  have hnU : n ≤ U := Nat.le_trans (Nat.le_mul_of_pos_left n Nat.two_pos) hU
  have hN_eq : N_tot = U.choose n * V ^ n := card_sizedDict U V n
  have hN_pos : (0 : ℝ) < (N_tot : ℝ) :=
    hN_eq ▸ Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hnU) (Nat.pow_pos hV))
  have hpair_prob := PMF.toReal_eq_inv_card_of_const (μ_g.map (pairBOf t₀ m ht₀)) hunif_pair
  have hexp_fiber : (∑ sb : HardKeyValSeed U V n × Finset (Fin U),
      (μ_g sb).toReal *
        ((stateFiber D_det stepIdx (pairBOf t₀ m ht₀ sb).val).card : ℝ)) ≤
      (2 : ℝ) ^ R := by
    rw [← PMF.sum_map_mul μ_g (pairBOf t₀ m ht₀)
      (fun p => ((stateFiber D_det stepIdx p.val).card : ℝ))]
    simp_rw [hpair_prob, ← Finset.mul_sum]
    have hlogN : Real.logb 2 (N_tot : ℝ) = benchmarkBits U V n := by
      rw [hN_eq, benchmarkBits_eq, Nat.cast_mul, Nat.cast_pow,
        Real.logb_mul (Nat.cast_pos.mpr (Nat.choose_pos hnU)).ne'
          (pow_pos (Nat.cast_pos.mpr hV) n).ne',
        Real.logb_pow]
    have h2cw : (2 : ℝ) ^ (cells * w) ≤ (N_tot : ℝ) * (2 : ℝ) ^ R := by
      have h2 := Real.rpow_le_rpow_of_exponent_le one_le_two (hlogN ▸ hspace)
      rwa [Real.rpow_natCast, Real.rpow_add two_pos,
        Real.rpow_logb two_pos one_lt_two.ne' hN_pos] at h2
    exact (mul_le_mul_of_nonneg_left
      ((mod_cast sum_card_stateFiber_le D_det stepIdx : _ ≤ (2 : ℝ) ^ (cells * w)).trans h2cw)
      (inv_nonneg.mpr hN_pos.le)).trans_eq (inv_mul_cancel_left₀ hN_pos.ne' _)
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU_pos_nat
  have hmarkov : (((μ_g.map fun sb => decide (M_cap <
      ((stateFiber D_det stepIdx (pairBOf t₀ m ht₀ sb).val).card : ℝ))) true).toReal) *
        M_cap ≤
      ∑ sb, (μ_g sb).toReal *
        ((stateFiber D_det stepIdx (pairBOf t₀ m ht₀ sb).val).card : ℝ) := by
    rw [PMF.map_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun sb _ => ?_
    by_cases hgt : M_cap < ((stateFiber D_det stepIdx (pairBOf t₀ m ht₀ sb).val).card : ℝ)
    · simp only [hgt, decide_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg
    · simp only [hgt, decide_false, Bool.true_eq_false, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  calc _ ≤ (2 : ℝ) ^ R / M_cap :=
        (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos two_pos _)
          (Real.rpow_pos_of_pos hU_pos _))).mpr (hmarkov.trans hexp_fiber)
    _ = (1 / 2) * (U : ℝ) ^ (-γ * (m : ℝ)) := by
        dsimp only [M_cap]
        rw [Real.rpow_add two_pos, Real.rpow_one, mul_assoc, div_mul_eq_div_div,
          div_self (Real.rpow_pos_of_pos two_pos R).ne', div_mul_eq_div_div, div_eq_mul_inv,
          ← Real.rpow_neg hU_pos.le, neg_mul]

end Cslib.DataStructure.Dictionary.CellProbe
