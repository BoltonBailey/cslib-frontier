/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Core
import CslibFrontier.Foundations.Data.List.OfFnInsertNth
import CslibFrontier.Foundations.MeasureTheory.Integral.UnitInterval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Take

/-!
# Full-information secretary problem: monotonicity via minimum-deletion coupling

Proves that the optimal full-information win probability `gmValue n 0` is antitone in `n ≥ 1`
(`gmValue_zero_succ_le`, `gmValue_zero_antitoneOn`) by conditioning on the position and value of
the minimum observation and projecting an `(n + 1)`-item stopping rule to an `n`-item rule via
affine rescaling of `[m, 1)` onto `[0, 1)`.

## Main results

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_succ_le`:
  `gmValue (n + 1) 0 ≤ gmValue n 0` for all `n ≥ 1`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_antitoneOn`:
  `AntitoneOn (fun n => gmValue n 0) (Set.Ici 1)`.

## References

* [J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*][GilbertMosteller1966]
-/

public section

namespace Cslib.Probability.OptimalStopping.FullInfoSecretary

open MeasureTheory Filter Topology
open Cslib.ForMathlib.MeasureTheory (ofReal_intervalIntegral_eq_lintegral)
open scoped ENNReal

/-! ### Affine rescaling of truncated uniform draws -/

private theorem volume_restrict_Ico_eq_map {m : ℝ} (hm : m < 1) :
    volume.restrict (Set.Ico m 1) =
      ENNReal.ofReal (1 - m) • Measure.map (fun t : ℝ => m + (1 - m) * t) unitUniform := by
  have hpos : 0 < 1 - m := sub_pos.mpr hm
  have haff : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  ext s hs
  rw [Measure.restrict_apply hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply haff hs, unitUniform, Measure.restrict_apply (haff hs)]
  have hpre : ((fun t : ℝ => m + (1 - m) * t) ⁻¹' s) ∩ Set.Ico 0 1 =
      ((1 - m) * ·) ⁻¹' ((m + ·) ⁻¹' (s ∩ Set.Ico m 1)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨ht, h0, h1⟩ => ⟨ht, by nlinarith, by nlinarith⟩,
      fun ⟨ht, h0, h1⟩ => ⟨ht, by nlinarith, by nlinarith⟩⟩
  rw [hpre, Real.volume_preimage_mul_left hpos.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_inv_of_pos hpos, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

private theorem iidUniform_inter_pi_Ico (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ico (0 : ℝ) 1)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    iidUniform n (S ∩ Set.univ.pi fun _ : Fin n => Set.Ico m 1) =
      ENNReal.ofReal (1 - m) ^ n *
        iidUniform n ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' S) := by
  have haff1 : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  have hmeas_aff : Measurable (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) :=
    measurable_pi_iff.mpr fun j => haff1.comp (measurable_pi_apply j)
  have hpi : (iidUniform n).restrict (Set.univ.pi fun _ : Fin n => Set.Ico m 1) =
      ENNReal.ofReal (1 - m) ^ n •
        Measure.map (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) (iidUniform n) := by
    have hrest : (iidUniform n).restrict (Set.univ.pi fun _ : Fin n => Set.Ico m 1) =
        Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) := by
      refine (Measure.pi_eq fun s hs => ?_).symm
      rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
        iidUniform, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ => by
        rw [unitUniform, Measure.restrict_apply ((hs j).inter measurableSet_Ico),
          Measure.restrict_apply (hs j), Set.inter_assoc,
          Set.inter_eq_left.mpr (Set.Ico_subset_Ico_left hm.1)]
    rw [hrest]
    refine Measure.pi_eq fun s hs => ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hmeas_aff (MeasurableSet.univ_pi hs),
      show (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j : Fin n => (fun t : ℝ => m + (1 - m) * t) ⁻¹' (s j) from by ext y; simp,
      iidUniform, Measure.pi_pi]
    have h1 (j : Fin n) : volume.restrict (Set.Ico m 1) (s j) =
        ENNReal.ofReal (1 - m) * unitUniform ((fun t : ℝ => m + (1 - m) * t) ⁻¹' (s j)) := by
      rw [volume_restrict_Ico_eq_map hm.2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.map_apply haff1 (hs j)]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Measure.restrict_apply hS, hpi, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply hmeas_aff hS]

private theorem ae_mem_Ioo_iidUniform (m : ℕ) :
    ∀ᵐ x ∂iidUniform m, ∀ j : Fin m, x j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcompl : iidUniform m (Set.univ.pi fun _ : Fin m => Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
      iidUniform, Measure.pi_pi]
    simp [unitUniform, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ico_self, Real.volume_Ioo]
  exact ae_iff.mpr (by simpa only [Set.compl_def, Set.mem_univ_pi] using hcompl)

/-! ### Minimum-injection stopping rule -/

/-- Deterministic `n`-item rule obtained by injecting a fixed value `m` at position `k : Fin (n+1)`
and rescaling all observed values via `u ↦ m + (1 - m) * u`. -/
private def injectRule {n : ℕ} (stop : List ℝ → Bool) (k : Fin (n + 1)) (m : ℝ) : List ℝ → Bool :=
  fun h =>
    let h' := h.map fun u => m + (1 - m) * u
    if h.length ≤ k.val then
      stop h'
    else
      let d := h.length - k.val
      !(stop (m :: h'.drop d)) && stop (h'.take d ++ m :: h'.drop d)

private theorem injectRule_reverse_of_gt {n : ℕ} (stop : List ℝ → Bool) (k : Fin (n + 1)) (m : ℝ)
    {l : List ℝ} (hk : k.val < l.length) :
    let l' := l.map fun u => m + (1 - m) * u
    injectRule stop k m l.reverse =
      (!(stop (m :: (l'.take k.val).reverse)) &&
        stop (l'.take k.val ++ m :: l'.drop k.val).reverse) := by
  intro l'
  have hlen : l'.length = l.length := List.length_map _
  have hdrop : l'.reverse.drop (l.length - k.val) = (l'.take k.val).reverse := by
    simpa only [hlen] using (List.reverse_take (l := l') (i := k.val)).symm
  have htake : l'.reverse.take (l.length - k.val) = (l'.drop k.val).reverse := by
    simpa only [hlen] using (List.reverse_drop (l := l') (i := k.val)).symm
  have hcat : l'.reverse.take (l.length - k.val) ++ m :: l'.reverse.drop (l.length - k.val) =
      (l'.take k.val ++ m :: l'.drop k.val).reverse := by
    rw [htake, hdrop]
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  simp only [injectRule, List.length_reverse, not_le.mpr hk, ↓reduceIte, List.map_reverse]
  change (!(stop (m :: l'.reverse.drop (l.length - k.val))) &&
      stop (l'.reverse.take (l.length - k.val) ++ m :: l'.reverse.drop (l.length - k.val))) = _
  rw [hcat, hdrop]

private theorem measurableRule_injectRule {n : ℕ} {stop : List ℝ → Bool}
    (hmeas : MeasurableRule stop (n + 1)) (k : Fin (n + 1)) (m : ℝ) :
    MeasurableRule (injectRule stop k m) n := by
  intro j
  let f : ℝ → ℝ := fun t => m + (1 - m) * t
  have hf : Measurable f := by fun_prop
  have hfv : Measurable fun (v : Fin (j.val + 1) → ℝ) (i : Fin (j.val + 1)) => f (v i) :=
    measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  by_cases hjk : j.val + 1 ≤ k.val
  · have hrew : (fun v : Fin (j.val + 1) → ℝ => injectRule stop k m (List.ofFn v).reverse) =
        (fun u : Fin (j.val + 1) → ℝ => stop (List.ofFn u).reverse) ∘ (fun v i => f (v i)) := by
      funext v
      simp only [injectRule, Function.comp_apply, List.length_reverse, List.length_ofFn, hjk,
        ↓reduceIte, List.map_reverse, List.map_ofFn]
      rfl
    rw [hrew]
    exact (hmeas ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).comp hfv
  · push Not at hjk
    let g1 : (Fin (j.val + 1) → ℝ) → (Fin (k.val + 1) → ℝ) := fun v =>
      Fin.snoc (fun i : Fin k.val => f (v ⟨i.val, by omega⟩)) m
    let k' : Fin (j.val + 2) := ⟨k.val, by omega⟩
    let g2 : (Fin (j.val + 1) → ℝ) → (Fin (j.val + 2) → ℝ) := fun v =>
      Fin.insertNth k' m (fun i => f (v i))
    have hg1 : Measurable g1 :=
      measurable_pi_iff.mpr fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [g1, Fin.snoc_last] using measurable_const
        · have heq : (fun v : Fin (j.val + 1) → ℝ => g1 v i.castSucc) =
              f ∘ fun v => v ⟨i.val, by omega⟩ := by
            funext v
            simp [g1, Fin.snoc_castSucc]
          rw [heq]
          exact hf.comp (measurable_pi_apply _)
    have hg2 : Measurable g2 :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j.val + 2) => ℝ) k').symm.measurable.comp
        (measurable_const.prodMk hfv)
    have hrew : (fun v : Fin (j.val + 1) → ℝ => injectRule stop k m (List.ofFn v).reverse) =
        (fun p : Bool × Bool => !p.1 && p.2) ∘ fun v =>
          (stop (List.ofFn (g1 v)).reverse, stop (List.ofFn (g2 v)).reverse) := by
      funext v
      rw [injectRule_reverse_of_gt stop k m (by simp only [List.length_ofFn]; omega)]
      have h1 : m :: ((List.ofFn v).map f |>.take k.val).reverse = (List.ofFn (g1 v)).reverse := by
        rw [List.map_ofFn, ← List.reverse_concat,
          ← Fin.ofFn_take_eq_take_ofFn (show k.val ≤ j.val + 1 by omega), List.ofFn_succ']
        simp only [g1, Fin.snoc_last, Fin.snoc_castSucc, List.concat_eq_append]
        rfl
      have h2 : ((List.ofFn v).map f).take k.val ++ m :: ((List.ofFn v).map f).drop k.val =
          List.ofFn (g2 v) := by
        simpa only [g2, k', List.map_ofFn, Function.comp_def] using
          (Cslib.List.ofFn_insertNth k' m (f ∘ v)).symm
      dsimp only [Function.comp_apply]
      rw [h1, h2]
    rw [hrew]
    exact (Measurable.of_discrete (f := fun p : Bool × Bool => !p.1 && p.2)).comp
      (((hmeas k).comp hg1).prodMk ((hmeas ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).comp hg2))

private theorem wins_injectRule_of_wins {n : ℕ} (hn : 1 ≤ n) (stop : List ℝ → Bool)
    (k : Fin (n + 1)) {m : ℝ} (hm : m < 1) {y : Fin n → ℝ} (hy_pos : ∀ j : Fin n, 0 < y j)
    (hw : Wins stop (Fin.insertNth k m fun j => m + (1 - m) * y j)) :
    Wins (injectRule stop k m) y := by
  let f : ℝ → ℝ := fun u => m + (1 - m) * u
  set z : Fin n → ℝ := fun j => f (y j)
  set x : Fin (n + 1) → ℝ := Fin.insertNth k m z
  obtain ⟨p, hstop_p, hmax_p⟩ := hw
  have hp_ne : p ≠ k := fun hpk => by
    have hle := hpk ▸ hmax_p (k.succAbove ⟨0, hn⟩)
    simp only [x, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, z, f] at hle
    nlinarith [hy_pos ⟨0, hn⟩]
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp_ne
  have hsi := (stopIndex_eq_some_iff stop (k.succAbove i).val [] (List.ofFn x)
    (by simp [(k.succAbove i).isLt])).mp hstop_p
  simp only [List.append_nil] at hsi
  have hx_list : List.ofFn x = (List.ofFn z).take k.val ++ m :: (List.ofFn z).drop k.val :=
    Cslib.List.ofFn_insertNth k m z
  have hlen_tk : ((List.ofFn z).take k.val).length = k.val := by
    simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.le_of_lt_succ k.isLt)]
  have hval_eval (j : ℕ) (hjn : j < n) (hj_le : j ≤ i.val) :
      injectRule stop k m ((List.ofFn y).take (j + 1)).reverse =
        stop ((List.ofFn x).take ((k.succAbove ⟨j, hjn⟩).val + 1)).reverse := by
    have hmap_take : ((List.ofFn y).take (j + 1)).map f = (List.ofFn z).take (j + 1) := by
      rw [List.map_take, List.map_ofFn]
      rfl
    by_cases hjk : j < k.val
    · have hsucc_val : (k.succAbove ⟨j, hjn⟩).val = j := by
        simp [Fin.succAbove, Fin.lt_def, hjk]
      simp only [injectRule, List.length_reverse, List.length_take, List.length_ofFn,
        min_eq_left (show j + 1 ≤ n by omega), show j + 1 ≤ k.val by omega, ↓reduceIte, hsucc_val]
      congr 1
      rw [List.map_reverse, hmap_take, hx_list, List.take_append_of_le_length (by omega),
        List.take_take, min_eq_left (by omega)]
    · push Not at hjk
      have hsucc_val : (k.succAbove ⟨j, hjn⟩).val = j + 1 := by
        simp [Fin.succAbove, Fin.lt_def, not_lt.mpr hjk]
      have hk_lt_p : k.val < (k.succAbove i).val := by
        have hv : (k.succAbove i).val = i.val + 1 := by
          simp [Fin.succAbove, Fin.lt_def, show ¬ (i.val < k.val) by omega]
        omega
      rw [injectRule_reverse_of_gt stop k m (by simp; omega), hsucc_val]
      have hhist_k : m :: (((List.ofFn y).take (j + 1)).map f |>.take k.val).reverse =
          ((List.ofFn x).take (k.val + 1)).reverse := by
        rw [hmap_take, List.take_take, min_eq_left (by omega), hx_list, List.take_append,
          hlen_tk, Nat.add_sub_cancel_left, List.take_take, min_eq_right (Nat.le_succ k.val),
          List.take_succ_cons, List.take_zero, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append]
      have hhist_ge : (((List.ofFn y).take (j + 1)).map f).take k.val ++
            m :: (((List.ofFn y).take (j + 1)).map f).drop k.val =
          (List.ofFn x).take (j + 2) := by
        rw [hmap_take, List.take_take, min_eq_left (by omega), hx_list, List.take_append,
          hlen_tk, List.take_take, min_eq_right (show k.val ≤ j + 2 by omega),
          show j + 2 - k.val = (j + 1 - k.val) + 1 by omega, List.take_succ_cons, List.drop_take]
      rw [hhist_k, hhist_ge, hsi.1 k.val hk_lt_p]
      rfl
  refine ⟨i, ?_, fun j => ?_⟩
  · rw [stopIndex_eq_some_iff (injectRule stop k m) i.val [] (List.ofFn y) (by simp)]
    simp only [List.append_nil]
    exact ⟨fun j hj => by
        rw [hval_eval j (lt_trans hj i.isLt) hj.le]
        exact hsi.1 _ (Fin.strictMono_succAbove k hj),
      by
        rw [hval_eval i.val i.isLt le_rfl]
        exact hsi.2⟩
  · have hle := hmax_p (k.succAbove j)
    simp only [x, Fin.insertNth_apply_succAbove, z, f] at hle
    nlinarith

/-! ### Monotonicity of `gmValue n 0` -/

/-- **Monotonicity of optimal full-information win probability** via minimum-deletion coupling:
for every `n ≥ 1`, `gmValue (n + 1) 0 ≤ gmValue n 0`. -/
theorem gmValue_zero_succ_le {n : ℕ} (hn : 1 ≤ n) : gmValue (n + 1) 0 ≤ gmValue n 0 := by
  rw [← winProb_gmThresholdRule (n + 1)]
  set stop := gmThresholdRule (n + 1)
  have hmeas : MeasurableRule stop (n + 1) := measurableRule_gmThresholdRule (n + 1)
  set W : Set (Fin (n + 1) → ℝ) := {x | Wins stop x}
  have hWm : MeasurableSet W := measurableSet_wins hmeas
  have htie_zero (i j : Fin (n + 1)) (hij : i ≠ j) :
      iidUniform (n + 1) {x : Fin (n + 1) → ℝ | x i = x j} = 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    rw [iidUniform_succ_eq_prod i, Measure.prod_apply_symm (e.symm.measurable
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)))]
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    refine (lintegral_congr (g := fun _ => 0) fun y => ?_).trans (by simp)
    have hpre : (fun t => (t, y)) ⁻¹' (e.symm ⁻¹' {x | x i = x (i.succAbove j')}) = {y j'} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [hpre, unitUniform, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  -- Cover `[0, 1)^{n+1}` (a.e.) by the `n + 1` regions where coordinate `k` is the strict minimum.
  let E : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun k =>
    {x | (∀ j, x j ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ j, j ≠ k → x k < x j}
  have hcover : iidUniform (n + 1) W ≤ ∑ k : Fin (n + 1), iidUniform (n + 1) (W ∩ E k) := by
    have hties : ∀ᵐ x ∂iidUniform (n + 1), ∀ i j : Fin (n + 1), i ≠ j → x i ≠ x j := by
      simp only [ae_all_iff]
      intro i j hij
      exact ae_iff.mpr (by simpa only [not_not] using htie_zero i j hij)
    have hae_sub : (W : Set _) ≤ᵐ[iidUniform (n + 1)] (⋃ k : Fin (n + 1), W ∩ E k : Set _) := by
      filter_upwards [ae_mem_Ioo_iidUniform (n + 1), hties] with x hx_oo hx_ne hxW
      obtain ⟨k, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
      exact Set.mem_iUnion.mpr ⟨k, hxW, fun j => Set.Ioo_subset_Ico_self (hx_oo j),
        fun j hjk => lt_of_le_of_ne (hmin j (Finset.mem_univ j)) (hx_ne k j hjk.symm)⟩
    exact (measure_mono_ae hae_sub).trans (measure_iUnion_fintype_le _ _)
  have hpiece (k : Fin (n + 1)) :
      iidUniform (n + 1) (W ∩ E k) ≤
        ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * ENNReal.ofReal (gmValue n 0) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
    have hEm : MeasurableSet (E k) := by
      rw [show E k = (⋂ j : Fin (n + 1), (fun x : Fin (n + 1) → ℝ => x j) ⁻¹' Set.Ico 0 1) ∩
          ⋂ j : {j : Fin (n + 1) // j ≠ k}, {x : Fin (n + 1) → ℝ | x k < x j.val} from by
        ext x
        simp [E, Subtype.forall]]
      exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ico).inter
        (MeasurableSet.iInter fun j =>
          measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j.val))
    rw [iidUniform_succ_eq_prod k, Measure.prod_apply (e.symm.measurable (hWm.inter hEm))]
    have hslice : (fun m : ℝ => iidUniform n (Prod.mk m ⁻¹' (e.symm ⁻¹' (W ∩ E k))))
        ≤ᵐ[unitUniform] fun m => ENNReal.ofReal (1 - m) ^ n * ENNReal.ofReal (gmValue n 0) := by
      rw [unitUniform]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with m hm
      have hpre_sub : Prod.mk m ⁻¹' (e.symm ⁻¹' (W ∩ E k)) ⊆
          {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} ∩
            Set.univ.pi fun _ : Fin n => Set.Ico m 1 := fun z ⟨hzW, hzE⟩ =>
        ⟨by simpa [e, W] using hzW, fun j _ =>
          ⟨by simpa [e] using (hzE.2 (k.succAbove j) (Fin.succAbove_ne k j)).le,
            by simpa [e] using (hzE.1 (k.succAbove j)).2⟩⟩
      have hS_meas : MeasurableSet {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} :=
        (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hWm
      refine (measure_mono hpre_sub).trans ?_
      rw [iidUniform_inter_pi_Ico n hm _ hS_meas]
      gcongr
      have hae_inj : ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹'
            {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)}) ≤ᵐ[iidUniform n]
          ({y : Fin n → ℝ | Wins (injectRule stop k m) y} : Set _) := by
        filter_upwards [ae_mem_Ioo_iidUniform n] with y hy hyw
        exact wins_injectRule_of_wins hn stop k hm.2 (fun j => (hy j).1) hyw
      exact (measure_mono_ae hae_inj).trans
        (iidUniform_wins_le (measurableRule_injectRule hmeas k m))
    refine (lintegral_mono_ae hslice).trans_eq ?_
    rw [lintegral_mul_const _ (by measurability)]
    congr 1
    rw [unitUniform, setLIntegral_congr Ioo_ae_eq_Ico.symm,
      setLIntegral_congr_fun (g := fun m => ENNReal.ofReal ((1 - m) ^ n)) measurableSet_Ioo
        fun m hm => (ENNReal.ofReal_pow (by linarith [hm.2]) n).symm,
      ← ofReal_intervalIntegral_eq_lintegral zero_le_one
        ((by fun_prop : Continuous fun m : ℝ => (1 - m) ^ n).intervalIntegrable 0 1)
        (fun y hy => pow_nonneg (by linarith [hy.2]) n),
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n) 1]
    norm_num only
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    push_cast
    rfl
  have htotal : iidUniform (n + 1) W ≤ ENNReal.ofReal (gmValue n 0) :=
    (hcover.trans (Finset.sum_le_sum fun k _ => hpiece k)).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (n + 1)),
        mul_one_div_cancel (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), ENNReal.ofReal_one, one_mul]
  have hnn : 0 ≤ gmValue n 0 := gmValue_nonneg n ⟨le_rfl, zero_le_one⟩
  unfold winProb
  ennreal_to_real at htotal
  exact htotal

/-- The optimal win probability `gmValue n 0` is antitone on `n ≥ 1`. -/
theorem gmValue_zero_antitoneOn : AntitoneOn (fun n : ℕ => gmValue n 0) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  induction hab with
  | refl => exact le_rfl
  | @step m hle ih =>
      exact (gmValue_zero_succ_le (le_trans ha1 hle)).trans (ih (le_trans ha1 hle))

end Cslib.Probability.OptimalStopping.FullInfoSecretary
