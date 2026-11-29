/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.FiniteAngleOrder
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Path
import CslibFrontier.Foundations.Geometry.StripCrossing
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Topology.Algebra.Affine

/-!
# Disjoint paths between concentric circles

Two clockwise enumerations of distinct ports determine matched continuous paths through
the annulus. The distance from the center grows linearly, while the arguments interpolate
between compatible real lifts. These paths supply continuous routing for a later polygonal
construction. On the closed unit interval they also have Lipschitz bounds for estimating
chord lengths. Conversely, disjoint paths that stay strictly in the annulus between
their endpoints preserve cyclic order. This gives a stable order of last contacts
with sufficiently small circles for paths meeting at a common origin.
-/

public section

namespace Cslib.Polygonal

open AffineMap
open scoped NNReal

private theorem norm_mul_circle_exp_of_angle {x : ℂ} {a : ℝ}
    (ha : (a : Real.Angle) = x.arg) : (‖x‖ : ℂ) * (Circle.exp a : ℂ) = x := by
  have he : Circle.exp a = Circle.exp x.arg := congrArg Real.Angle.toCircle ha
  rw [he, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I x

private theorem lipschitzWith_coe_circle_exp :
    LipschitzWith 1 (fun t : ℝ => (Circle.exp t : ℂ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : (Circle.exp x : ℂ) - (Circle.exp y : ℂ) =
      ((Circle.exp (x - y) : ℂ) - 1) * (Circle.exp y : ℂ) := by
    rw [sub_mul, one_mul, ← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel]
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, ← Real.norm_eq_abs, he,
    norm_mul, Circle.norm_coe, mul_one, Circle.coe_exp, mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Match two clockwise lists of ports by continuous paths in their concentric annulus.
The direction order is specified using the last entry as a cut, as in
`Cslib.Polygonal.exists_reverse_ordered_angle_lift`. Each path's radius interpolates
linearly, and the paths are Lipschitz and jointly injective in the port index and time
on `[0,1]`. The Lipschitz bound is for each separate path. -/
theorem exists_annular_paths (n : ℕ) (z : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p q : Fin (n + 1) → ℂ) (hp : ∀ i, ‖p i - z‖ = r) (hq : ∀ i, ‖q i - z‖ = R)
    (hp' : Function.Injective (fun i => ((p i - z).arg : Real.Angle)))
    (hq' : Function.Injective (fun i => ((q i - z).arg : Real.Angle)))
    (hpo : ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → i ≠ j →
      (sbtw ((p (Fin.last n) - z).arg : Real.Angle) ((p i - z).arg : Real.Angle)
        ((p j - z).arg : Real.Angle) ↔ j.val < i.val))
    (hqo : ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → i ≠ j →
      (sbtw ((q (Fin.last n) - z).arg : Real.Angle) ((q i - z).arg : Real.Angle)
        ((q j - z).arg : Real.Angle) ↔ j.val < i.val)) :
    ∃ γ : Fin (n + 1) → ℝ → ℂ, (∀ i, Continuous (γ i)) ∧
      (∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (γ i) (Set.Icc 0 1)) ∧
      (∀ i, γ i 0 = p i) ∧ (∀ i, γ i 1 = q i) ∧
      (∀ i t, t ∈ Set.Icc 0 1 → ‖γ i t - z‖ = lineMap r R t) ∧
      Set.InjOn (fun x : Fin (n + 1) × ℝ => γ x.1 x.2) {x | x.2 ∈ Set.Icc 0 1} := by
  obtain ⟨a, P, hP, hPcoe, hPlt⟩ :=
    exists_reverse_ordered_angle_lift n (fun i => ((p i - z).arg : Real.Angle)) hp' hpo
  obtain ⟨b, Q, hQ, hQcoe, hQlt⟩ :=
    exists_reverse_ordered_angle_lift n (fun i => ((q i - z).arg : Real.Angle)) hq' hqo
  let angle (i : Fin (n + 1)) : ℝ → ℝ :=
    lineMap (P ((p i - z).arg : Real.Angle)) (Q ((q i - z).arg : Real.Angle))
  let γ (i : Fin (n + 1)) (t : ℝ) : ℂ :=
    z + (lineMap r R t : ℂ) * (Circle.exp (angle i t) : ℂ)
  have hradOrder : StrictMono (lineMap r R : ℝ → ℝ) := fun _ _ h =>
    (lineMap_lt_lineMap_iff_of_lt' hrR).mpr h
  have hrad (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 0 < lineMap r R t :=
    hr.trans_le (by simpa only [lineMap_apply_zero] using hradOrder.monotone ht.1)
  have hnorm (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      ‖γ i t - z‖ = lineMap r R t := by
    dsimp only [γ]
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (hrad t ht).le]
  refine ⟨γ, ?_, ?_, ?_, ?_, hnorm, ?_⟩
  · exact fun i => continuous_const.add ((Complex.continuous_ofReal.comp lineMap_continuous).mul
      (continuous_subtypeVal.comp (Circle.exp.continuous.comp lineMap_continuous)))
  · intro i
    let Ka := nndist (P ((p i - z).arg : Real.Angle)) (Q ((q i - z).arg : Real.Angle))
    let Kr := nndist r R
    have hangle : LipschitzWith Ka (angle i) := lipschitzWith_lineMap _ _
    have hc := lipschitzWith_coe_circle_exp.comp hangle
    refine ⟨Kr + R.toNNReal * Ka, LipschitzOnWith.of_dist_le_mul fun s _ t ht => ?_⟩
    have hR : 0 ≤ R := (hr.trans hrR).le
    have hrt : lineMap r R t ≤ R := by
      simpa only [lineMap_apply_one] using hradOrder.monotone ht.2
    have hrd : ‖(lineMap r R s : ℂ) - (lineMap r R t : ℂ)‖ ≤ (Kr : ℝ) * dist s t := by
      rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
      exact (lipschitzWith_lineMap (𝕜 := ℝ) r R).dist_le_mul s t
    have hcd : ‖(Circle.exp (angle i s) : ℂ) - (Circle.exp (angle i t) : ℂ)‖ ≤
        (Ka : ℝ) * dist s t := by
      simpa only [one_mul, Function.comp_apply, dist_eq_norm] using hc.dist_le_mul s t
    have hsplit : γ i s - γ i t =
        ((lineMap r R s : ℂ) - (lineMap r R t : ℂ)) * (Circle.exp (angle i s) : ℂ) +
          (lineMap r R t : ℂ) *
            ((Circle.exp (angle i s) : ℂ) - (Circle.exp (angle i t) : ℂ)) := by
      dsimp only [γ]
      ring
    rw [dist_eq_norm, hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hrad t ht).le]
    calc
      _ ≤ (Kr : ℝ) * dist s t + R * ((Ka : ℝ) * dist s t) :=
        add_le_add hrd (mul_le_mul hrt hcd (norm_nonneg _) hR)
      _ = _ := by rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hR]; ring
  · intro i
    dsimp only [γ, angle]
    rw [lineMap_apply_zero, lineMap_apply_zero, ← hp i,
      norm_mul_circle_exp_of_angle (hPcoe _)]
    abel
  · intro i
    dsimp only [γ, angle]
    rw [lineMap_apply_one, lineMap_apply_one, ← hq i,
      norm_mul_circle_exp_of_angle (hQcoe _)]
    abel
  · rintro ⟨i, s⟩ (hs : s ∈ Set.Icc 0 1) ⟨j, t⟩ (ht : t ∈ Set.Icc 0 1) (he : γ i s = γ j t)
    obtain rfl : s = t := hradOrder.injective <|
      (hnorm i s hs).symm.trans ((congrArg (fun x : ℂ => ‖x - z‖) he).trans (hnorm j t ht))
    have hcircle : Circle.exp (angle i s) = Circle.exp (angle j s) := Subtype.ext <|
      mul_left_cancel₀ (by exact_mod_cast (hrad s hs).ne') (add_left_cancel he)
    have hin (k : Fin (n + 1)) : angle k s ∈
        Set.Ico (lineMap a b s) (lineMap a b s + 2 * Real.pi) := by
      refine ⟨(lineMap_strict_mono_endpoints (hP k).1 (hQ k).1 hs.1 hs.2).le, ?_⟩
      exact (lineMap_strict_mono_endpoints (hP k).2 (hQ k).2 hs.1 hs.2).trans_eq
        (by simp only [lineMap_apply_ring]; ring)
    have hangle : angle i s = angle j s :=
      Circle.exp_injOn_Ico (by linarith) (hin i) (hin j) hcircle
    have hlt {i j : Fin (n + 1)} (h : i < j) : angle j s < angle i s :=
      lineMap_strict_mono_endpoints ((hPlt j i).mpr h) ((hQlt j i).mpr h) hs.1 hs.2
    exact Prod.ext (le_antisymm (not_lt.1 fun h => (hlt h).ne hangle)
      (not_lt.1 fun h => (hlt h).ne hangle.symm)) rfl


private theorem exists_logLift_from_angle {a b : ℂ} (p : Path a b)
    (hp : ∀ t, p t ≠ 0) {θ : ℝ} (hθ : (θ : Real.Angle) = a.arg) :
    ∃ f : C(unitInterval, ℂ), (f 0).im = θ ∧ ∀ t, Complex.exp (f t) = p t := by
  let v : ℂ := (Real.log ‖a‖ : ℂ) + (θ : ℂ) * Complex.I
  have hv : Complex.exp v = a := by
    change Complex.exp ((Real.log ‖a‖ : ℂ) + (θ : ℂ) * Complex.I) = a
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr
      (fun h => hp 0 (p.source.trans h))), ← Circle.coe_exp]
    exact norm_mul_circle_exp_of_angle hθ
  let P : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩
  have hzero : P 0 = ⟨Complex.exp v, Complex.exp_ne_zero _⟩ :=
    Subtype.ext (p.source.trans hv.symm)
  let f := Complex.isCoveringMap_exp.liftPath P v hzero
  refine ⟨f, ?_, fun t => ?_⟩
  · change (Complex.isCoveringMap_exp.liftPath P v hzero 0).im = θ
    rw [Complex.isCoveringMap_exp.liftPath_zero]
    simp [v, Complex.mul_im]
  · exact congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftPath_lifts P v hzero) t)

private theorem im_lt_at_end_of_disjoint_annular_lifts {a b c d : ℂ} {r R : ℝ}
    (p : Path a b) (q : Path c d)
    (ha : ‖a‖ = r) (hb : ‖b‖ = R) (hc : ‖c‖ = r) (hd : ‖d‖ = R) (hrR : r < R)
    (hp : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖p t‖ ∈ Set.Ioo r R)
    (hq : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖q t‖ ∈ Set.Ioo r R)
    (hdisj : ∀ s t, p s ≠ q t)
    (f g : C(unitInterval, ℂ))
    (hf : ∀ t, Complex.exp (f t) = p t) (hg : ∀ t, Complex.exp (g t) = q t)
    (hstart : (f 0).im < (g 0).im) : (f 1).im < (g 1).im := by
  let P : Path ((f 0).im, r) ((f 1).im, R) :=
    ⟨⟨fun t => ((f t).im, ‖p t‖),
      (Complex.continuous_im.comp f.continuous).prodMk p.continuous.norm⟩,
      Prod.ext rfl (congrArg norm p.source |>.trans ha),
      Prod.ext rfl (congrArg norm p.target |>.trans hb)⟩
  let Q : Path ((g 0).im, r) ((g 1).im, R) :=
    ⟨⟨fun t => ((g t).im, ‖q t‖),
      (Complex.continuous_im.comp g.continuous).prodMk q.continuous.norm⟩,
      Prod.ext rfl (congrArg norm q.source |>.trans hc),
      Prod.ext rfl (congrArg norm q.target |>.trans hd)⟩
  have hrange {u v : ℝ × ℝ} (A : Path u v) (h₀ : u.2 = r) (h₁ : v.2 = R)
      (hi : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → (A t).2 ∈ Set.Ioo r R) (t : unitInterval) :
      (A t).2 ∈ Set.Icc r R := by
    by_cases ht₀ : t = 0
    · rw [ht₀, A.source, h₀]
      exact Set.left_mem_Icc.mpr hrR.le
    by_cases ht₁ : t = 1
    · rw [ht₁, A.target, h₁]
      exact Set.right_mem_Icc.mpr hrR.le
    exact Set.Ioo_subset_Icc_self (hi t ht₀ ht₁)
  have hbottom (t : unitInterval) (he : (P t).2 = r) : P t = ((f 0).im, r) := by
    by_cases h : t = 0
    · rw [h, P.source]
    by_cases h' : t = 1
    · rw [h', P.target] at he
      exact (hrR.ne he.symm).elim
    exact ((hp t h h').1.ne he.symm).elim
  have htop (t : unitInterval) (he : (P t).2 = R) : P t = ((f 1).im, R) := by
    by_cases h : t = 1
    · rw [h, P.target]
    by_cases h' : t = 0
    · rw [h', P.source] at he
      exact (hrR.ne he).elim
    exact ((hp t h' h).2.ne he).elim
  have hneq (s t : unitInterval) : P s ≠ Q t := by
    intro he
    have hnorm : ‖p s‖ = ‖q t‖ := congrArg Prod.snd he
    rw [← hf s, ← hg t, Complex.norm_exp, Complex.norm_exp] at hnorm
    have hlift : f s = g t :=
      Complex.ext (Real.exp_injective hnorm) (congrArg Prod.fst he)
    exact hdisj s t ((hf s).symm.trans ((congrArg Complex.exp hlift).trans (hg t)))
  refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (fun h => hneq 1 1 ?_)
  · obtain ⟨s, t, h⟩ := exists_eq_of_paths_crossing_strip P Q rfl rfl
      (hrange P rfl rfl hp) (hrange Q rfl rfl hq) hbottom htop hstart h
    exact hneq s t h
  · rw [P.target, Q.target, h]

private theorem sbtw_arg_end_of_disjoint_annular_paths {a b : Fin 3 → ℂ} {r R : ℝ}
    (p : ∀ i, Path (a i) (b i)) (hr : 0 < r) (hrR : r < R)
    (ha : ∀ i, ‖a i‖ = r) (hb : ∀ i, ‖b i‖ = R)
    (hp : ∀ i (t : unitInterval), t ≠ 0 → t ≠ 1 → ‖p i t‖ ∈ Set.Ioo r R)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, p i s ≠ p j t)
    (hstart : sbtw ((a 0).arg : Real.Angle) ((a 1).arg : Real.Angle)
      ((a 2).arg : Real.Angle)) :
    sbtw ((b 0).arg : Real.Angle) ((b 1).arg : Real.Angle) ((b 2).arg : Real.Angle) := by
  let α := (a 0).arg
  let β := toIcoMod Real.two_pi_pos α (a 1).arg
  let γ := toIcoMod Real.two_pi_pos α (a 2).arg
  have hβ := toIcoMod_mem_Ico Real.two_pi_pos α (a 1).arg
  have hγ := toIcoMod_mem_Ico Real.two_pi_pos α (a 2).arg
  have hbβ : (β : Real.Angle) = (a 1).arg := Real.Angle.coe_toIcoMod _ _
  have hbγ : (γ : Real.Angle) = (a 2).arg := Real.Angle.coe_toIcoMod _ _
  have horder : sbtw (α : Real.Angle) (β : Real.Angle) (γ : Real.Angle) := by
    simpa only [α, hbβ, hbγ] using hstart
  have hαβ : α < β := hβ.1.lt_of_ne (fun he => sbtw_irrefl_left (he ▸ horder))
  have hαγ : α < γ := hγ.1.lt_of_ne (fun he => sbtw_irrefl_left_right (he ▸ horder))
  have hβγ : β < γ := (sbtw_angle_cut_iff_lt ⟨hαβ, hβ.2⟩ ⟨hαγ, hγ.2⟩).mp horder
  let θ : Fin 3 → ℝ := ![α, β, γ]
  have hθ (i : Fin 3) : (θ i : Real.Angle) = (a i).arg := by
    fin_cases i
    · rfl
    · exact hbβ
    · exact hbγ
  have hne (i : Fin 3) (t : unitInterval) : p i t ≠ 0 := by
    apply norm_pos_iff.mp
    by_cases h₀ : t = 0
    · rw [h₀, (p i).source, ha i]
      exact hr
    by_cases h₁ : t = 1
    · rw [h₁, (p i).target, hb i]
      exact hr.trans hrR
    exact hr.trans (hp i t h₀ h₁).1
  choose f hf₀ hf using fun i => exists_logLift_from_angle (p i) (hne i) (hθ i)
  have step (i j : Fin 3) (hij : i ≠ j) (hlt : (f i 0).im < (f j 0).im) :
      (f i 1).im < (f j 1).im :=
    im_lt_at_end_of_disjoint_annular_lifts (p i) (p j) (ha i) (hb i) (ha j) (hb j)
      hrR (hp i) (hp j) (hdisj i j hij) (f i) (f j) (hf i) (hf j) hlt
  have h01 := step 0 1 (by decide) (by rw [hf₀, hf₀]; exact hαβ)
  have h12 := step 1 2 (by decide) (by rw [hf₀, hf₀]; exact hβγ)
  let g : C(unitInterval, ℂ) := ⟨fun t => f 0 t + (((2 * Real.pi : ℝ) : ℂ) * Complex.I),
    (f 0).continuous.add continuous_const⟩
  have hg (t : unitInterval) : Complex.exp (g t) = p 0 t := by
    change Complex.exp (f 0 t + (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = _
    rw [Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
      mul_one, hf]
  have him (t : unitInterval) : (g t).im = (f 0 t).im + 2 * Real.pi := by
    change (f 0 t + (((2 * Real.pi : ℝ) : ℂ) * Complex.I)).im = _
    simp [Complex.mul_im]
  have hspan := im_lt_at_end_of_disjoint_annular_lifts (p 2) (p 0) (ha 2) (hb 2)
    (ha 0) (hb 0) hrR (hp 2) (hp 0) (hdisj 2 0 (by decide)) (f 2) g (hf 2) hg
    (by rw [him, hf₀, hf₀]; exact hγ.2)
  rw [him] at hspan
  have harg (i : Fin 3) : ((f i 1).im : Real.Angle) = (b i).arg := by
    rw [← (p i).target, ← hf i 1, Complex.arg_exp, Real.Angle.coe_toIocMod]
  simpa only [harg] using
    sbtw_angle_of_lt_of_span_lt h01 h12 (by linarith : (f 2 1).im - (f 0 1).im < 2 * Real.pi)

/-- Three disjoint paths running through a concentric annulus preserve the strict
counterclockwise order of their endpoints. The annulus is centered at the origin
and the interior of each path stays strictly between its boundary circles. -/
theorem sbtw_arg_ends_iff_of_disjoint_annular_paths {a b : Fin 3 → ℂ} {r R : ℝ}
    (p : ∀ i, Path (a i) (b i)) (hr : 0 < r) (hrR : r < R)
    (ha : ∀ i, ‖a i‖ = r) (hb : ∀ i, ‖b i‖ = R)
    (hp : ∀ i (t : unitInterval), t ≠ 0 → t ≠ 1 → ‖p i t‖ ∈ Set.Ioo r R)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, p i s ≠ p j t) :
    sbtw ((a 0).arg : Real.Angle) ((a 1).arg : Real.Angle) ((a 2).arg : Real.Angle) ↔
      sbtw ((b 0).arg : Real.Angle) ((b 1).arg : Real.Angle) ((b 2).arg : Real.Angle) := by
  refine ⟨sbtw_arg_end_of_disjoint_annular_paths p hr hrR ha hb hp hdisj, fun h => ?_⟩
  by_contra hn
  have hinj : Function.Injective (fun i => ((a i).arg : Real.Angle)) := by
    intro i j he
    by_contra hij
    apply hdisj i j hij 0 0
    rw [(p i).source, (p j).source]
    calc
      a i = (‖a i‖ : ℂ) * Complex.exp (((a i).arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I (a i)).symm
      _ = (‖a j‖ : ℂ) * Complex.exp (((a j).arg : ℂ) * Complex.I) := by
        rw [ha i, ha j, Complex.arg_coe_angle_eq_iff.mp he]
      _ = a j := Complex.norm_mul_exp_arg_mul_I (a j)
  have hrev : sbtw ((a 2).arg : Real.Angle) ((a 1).arg : Real.Angle) ((a 0).arg : Real.Angle) := by
    apply sbtw_iff_not_btw.mpr
    intro he
    rcases he.antisymm (btw_iff_not_sbtw.mpr hn) with h01 | h12 | h20
    · exact (by decide : (0 : Fin 3) ≠ 1) (hinj h01)
    · exact (by decide : (1 : Fin 3) ≠ 2) (hinj h12)
    · exact (by decide : (2 : Fin 3) ≠ 0) (hinj h20)
  have hb_rev := sbtw_arg_end_of_disjoint_annular_paths (fun i => p i.rev) hr hrR
    (fun i => ha i.rev) (fun i => hb i.rev) (fun i => hp i.rev)
    (fun i j hij => hdisj i.rev j.rev (Fin.rev_involutive.injective.ne hij)) hrev
  exact h.not_sbtw hb_rev

/-- The strict angular order of the last contacts of three outgoing paths is
constant for sufficiently small circles. The reference points are their first
contacts with a fixed outer circle. The paths can return across that circle later. -/
theorem exists_stable_sbtw_last_contacts {b : Fin 3 → ℂ} {R : ℝ}
    (p : ∀ i, Path 0 (b i)) (hR : 0 < R) (hfar : ∀ i, R < ‖b i‖)
    (hnz : ∀ i (t : unitInterval), t ≠ 0 → p i t ≠ 0)
    (hdisj : ∀ i j, i ≠ j → ∀ (s t : unitInterval), s ≠ 0 → t ≠ 0 → p i s ≠ p j t) :
    ∃ (δ : ℝ) (v : Fin 3 → unitInterval), 0 < δ ∧ (∀ i, ‖p i (v i)‖ = R) ∧
      ∀ {r : ℝ}, 0 < r → r < δ → ∀ t : Fin 3 → unitInterval,
        (∀ i, ‖p i (t i)‖ = r) →
        (∀ i (u : unitInterval), t i < u → r < ‖p i u‖) →
        (sbtw ((p 0 (t 0)).arg : Real.Angle) ((p 1 (t 1)).arg : Real.Angle)
          ((p 2 (t 2)).arg : Real.Angle) ↔
        sbtw ((p 0 (v 0)).arg : Real.Angle) ((p 1 (v 1)).arg : Real.Angle)
          ((p 2 (v 2)).arg : Real.Angle)) := by
  have first (i : Fin 3) : ∃ v : unitInterval, v ≠ 0 ∧ ‖p i v‖ = R ∧
      ∀ u : unitInterval, u < v → ‖p i u‖ < R := by
    let f (t : ℝ) := ‖(p i).extend t‖
    have hf : Continuous f := (p i).continuous_extend.norm
    have hzero : f 0 = 0 := by simp [f]
    have hone : f 1 = ‖b i‖ := by simp [f]
    obtain ⟨s, hs, hge, hpre⟩ := hf.exists_first_mem_closed zero_le_one
      (K := Set.Ici R) isClosed_Ici (by rw [hzero]; exact hR.not_ge)
      (by rw [hone]; exact (hfar i).le)
    have hse : f s = R := by
      apply le_antisymm _ hge
      by_contra! hh
      obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hs.1.le hf.continuousOn
        ⟨by rw [hzero]; exact hR.le, hh.le⟩
      have hws : w < s := hw.2.lt_of_ne (fun he => hh.ne' (he ▸ hwe))
      exact hpre w ⟨hw.1, hws⟩ hwe.ge
    let v : unitInterval := ⟨s, hs.1.le, hs.2⟩
    have hv : v ≠ 0 := fun h => hs.1.ne' (congrArg Subtype.val h)
    refine ⟨v, hv, ?_, fun u hu => ?_⟩
    · have he : f s = ‖p i v‖ := congrArg norm ((p i).extend_apply v.property)
      exact he.symm.trans hse
    · have h := hpre (u : ℝ) ⟨u.property.1, hu⟩
      simpa only [f, (p i).extend_apply u.property, Set.mem_Ici, not_le] using h
  choose v hv₀ hv hpre using first
  have tailMin (i : Fin 3) : ∃ m : ℝ, 0 < m ∧
      ∀ u : unitInterval, v i ≤ u → m ≤ ‖p i u‖ := by
    obtain ⟨w, hw, hmin⟩ := (isCompact_Icc (a := v i) (b := (1 : unitInterval))).exists_isMinOn
      ⟨v i, ⟨le_rfl, (v i).property.2⟩⟩ (p i).continuous.norm.continuousOn
    have hw₀ : w ≠ 0 := fun h => hv₀ i (le_antisymm (h ▸ hw.1) (v i).property.1)
    exact ⟨‖p i w‖, norm_pos_iff.mpr (hnz i w hw₀),
      fun u hu => hmin ⟨hu, u.property.2⟩⟩
  choose m hm₀ hm using tailMin
  let δ := min (min (m 0) (m 1)) (m 2)
  have hδ (i : Fin 3) : δ ≤ m i := by
    fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  refine ⟨δ, v, lt_min (lt_min (hm₀ 0) (hm₀ 1)) (hm₀ 2), hv, ?_⟩
  intro r hr hrδ t ht hpost
  have hrR := hrδ.trans_le ((hδ 0).trans ((hm 0 (v 0) le_rfl).trans_eq (hv 0)))
  have htv (i : Fin 3) : t i < v i := lt_of_not_ge fun h =>
    (hrδ.trans_le ((hδ i).trans (hm i (t i) h))).ne' (ht i)
  have ht₀ (i : Fin 3) : t i ≠ 0 := by
    intro he
    have h := ht i
    rw [he, (p i).source, norm_zero] at h
    exact hr.ne' h.symm
  let q (i : Fin 3) := (p i).subpath (t i) (v i)
  have hmid (i : Fin 3) (u : unitInterval) (hu₀ : u ≠ 0) (hu₁ : u ≠ 1) :
      ‖q i u‖ ∈ Set.Ioo r R := by
    let w := Set.Icc.convexComb (t i) (v i) u
    have hlo : (0 : ℝ) < u := u.property.1.lt_of_ne
      (fun h => hu₀ (Subtype.ext h.symm))
    have hhi : (u : ℝ) < 1 := u.property.2.lt_of_ne
      (fun h => hu₁ (Subtype.ext h))
    have hlt : (t i : ℝ) < (v i : ℝ) := htv i
    have htw : t i < w := by
      change (t i : ℝ) < (w : ℝ)
      rw [Set.Icc.coe_convexComb]
      nlinarith [mul_pos hlo (sub_pos.mpr hlt)]
    have hwv : w < v i := by
      change (w : ℝ) < (v i : ℝ)
      rw [Set.Icc.coe_convexComb]
      nlinarith [mul_pos (sub_pos.mpr hhi) (sub_pos.mpr hlt)]
    exact ⟨hpost i w htw, hpre i w hwv⟩
  have hqdisj (i j : Fin 3) (he : i ≠ j) (s u : unitInterval) : q i s ≠ q j u := by
    have hne (a : Fin 3) (x : unitInterval) :
        Set.Icc.convexComb (t a) (v a) x ≠ 0 := by
      intro h
      exact ht₀ a (le_antisymm (h ▸ Set.Icc.le_convexComb (htv a).le x) (t a).property.1)
    exact hdisj i j he _ _ (hne i s) (hne j u)
  exact sbtw_arg_ends_iff_of_disjoint_annular_paths q hr hrR ht hv hmid hqdisj

end Cslib.Polygonal
