/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Path
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitOrder
import CslibFrontier.Foundations.Geometry.StripCrossing
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath

/-!
# Disjoint paths between concentric circles

Two clockwise enumerations of distinct ports determine matched continuous paths through
the annulus. The distance from the center grows linearly, while the arguments interpolate
between compatible real lifts. These paths supply continuous routing for a later polygonal
construction. On the closed unit interval they also have Lipschitz bounds for estimating
chord lengths. Conversely, disjoint paths that stay strictly in the annulus between
their endpoints preserve cyclic order. This gives a stable order of last contacts
with sufficiently small circles for paths meeting at a common origin.

Matching clockwise lists of inner and outer ports give simple polygonal spokes with the
prescribed initial directions. The spokes meet only at their common center and reach the
outer circle only at their assigned endpoints. The proof joins straight inner rays to a
common fine sampling of the continuous annular paths. This is original finite geometry.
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
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, Circle.coe_exp, Circle.coe_exp]
  exact Complex.norm_exp_ofReal_mul_I_sub_le x y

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
    simp only [γ, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (hrad t ht).le]
  refine ⟨γ, ?_, ?_, ?_, ?_, hnorm, ?_⟩
  · exact fun i => continuous_const.add ((Complex.continuous_ofReal.comp lineMap_continuous).mul
      (continuous_subtypeVal.comp (Circle.exp.continuous.comp lineMap_continuous)))
  · intro i
    have hR : 0 ≤ R := (hr.trans hrR).le
    have hc := lipschitzWith_coe_circle_exp.comp (lipschitzWith_lineMap (𝕜 := ℝ)
      (P ((p i - z).arg : Real.Angle)) (Q ((q i - z).arg : Real.Angle)))
    refine ⟨nnDist r R + R.toNNReal * nnDist (P ((p i - z).arg : Real.Angle))
        (Q ((q i - z).arg : Real.Angle)), LipschitzOnWith.of_dist_le_mul fun s _ t ht => ?_⟩
    rw [dist_eq_norm, show γ i s - γ i t =
        ((lineMap r R s : ℂ) - (lineMap r R t : ℂ)) * (Circle.exp (angle i s) : ℂ) +
        (lineMap r R t : ℂ) * ((Circle.exp (angle i s) : ℂ) - (Circle.exp (angle i t) : ℂ)) by
      dsimp only [γ]
      ring]
    have hrd : ‖(lineMap r R s : ℂ) - (lineMap r R t : ℂ)‖ ≤ (nnDist r R : ℝ) * dist s t := by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] using
        (lipschitzWith_lineMap (𝕜 := ℝ) r R).dist_le_mul s t
    have hcd : ‖(Circle.exp (angle i s) : ℂ) - (Circle.exp (angle i t) : ℂ)‖ ≤
        (nnDist (P ((p i - z).arg : Real.Angle)) (Q ((q i - z).arg : Real.Angle)) : ℝ) *
          dist s t := by
      simpa only [one_mul, Function.comp_apply, dist_eq_norm] using hc.dist_le_mul s t
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hrad t ht).le, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hR]
    nlinarith [mul_le_mul (by simpa only [lineMap_apply_one] using hradOrder.monotone ht.2 :
      lineMap r R t ≤ R) hcd (norm_nonneg _) hR]
  · exact fun i => by simp only [γ, angle, lineMap_apply_zero, ← hp i,
      norm_mul_circle_exp_of_angle (hPcoe _), add_sub_cancel]
  · exact fun i => by simp only [γ, angle, lineMap_apply_one, ← hq i,
      norm_mul_circle_exp_of_angle (hQcoe _), add_sub_cancel]
  · rintro ⟨i, s⟩ (hs : s ∈ Set.Icc 0 1) ⟨j, t⟩ (ht : t ∈ Set.Icc 0 1) (he : γ i s = γ j t)
    obtain rfl : s = t := hradOrder.injective <|
      (hnorm i s hs).symm.trans ((congrArg (fun x : ℂ => ‖x - z‖) he).trans (hnorm j t ht))
    have hcircle : Circle.exp (angle i s) = Circle.exp (angle j s) := Subtype.ext <|
      mul_left_cancel₀ (by exact_mod_cast (hrad s hs).ne') (add_left_cancel he)
    have hin (k : Fin (n + 1)) : angle k s ∈
        Set.Ico (lineMap a b s) (lineMap a b s + 2 * Real.pi) :=
      ⟨(lineMap_strict_mono_endpoints (hP k).1 (hQ k).1 hs.1 hs.2).le,
        (lineMap_strict_mono_endpoints (hP k).2 (hQ k).2 hs.1 hs.2).trans_eq
          (by simp only [lineMap_apply_ring]; ring)⟩
    have hanti : StrictAnti (fun k => angle k s) := fun _ _ h =>
      lineMap_strict_mono_endpoints ((hPlt _ _).mpr h) ((hQlt _ _).mpr h) hs.1 hs.2
    exact Prod.ext (hanti.injective (Circle.exp_injOn_Ico (by linarith) (hin i) (hin j) hcircle))
      rfl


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
  let mkP {a' b' : ℂ} (A : Path a' b') (f' : C(unitInterval, ℂ))
      (ha' : ‖a'‖ = r) (hb' : ‖b'‖ = R) : Path ((f' 0).im, r) ((f' 1).im, R) :=
    ⟨⟨fun t => ((f' t).im, ‖A t‖), (Complex.continuous_im.comp f'.continuous).prodMk
      A.continuous.norm⟩, Prod.ext rfl (congrArg norm A.source |>.trans ha'),
      Prod.ext rfl (congrArg norm A.target |>.trans hb')⟩
  let P := mkP p f ha hb
  let Q := mkP q g hc hd
  have hrange {u v : ℝ × ℝ} (A : Path u v) (h₀ : u.2 = r) (h₁ : v.2 = R)
      (hi : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → (A t).2 ∈ Set.Ioo r R) (t : unitInterval) :
      (A t).2 ∈ Set.Icc r R :=
    if ht₀ : t = 0 then ht₀ ▸ A.source.symm ▸ h₀.symm ▸ Set.left_mem_Icc.mpr hrR.le
    else if ht₁ : t = 1 then ht₁ ▸ A.target.symm ▸ h₁.symm ▸ Set.right_mem_Icc.mpr hrR.le
    else Set.Ioo_subset_Icc_self (hi t ht₀ ht₁)
  have hbottom (t : unitInterval) (he : (P t).2 = r) : P t = ((f 0).im, r) :=
    if h : t = 0 then h ▸ P.source
    else if h' : t = 1 then (hrR.ne ((congrArg Prod.snd P.target).symm.trans (h' ▸ he)).symm).elim
    else ((hp t h h').1.ne he.symm).elim
  have htop (t : unitInterval) (he : (P t).2 = R) : P t = ((f 1).im, R) :=
    if h : t = 1 then h ▸ P.target
    else if h' : t = 0 then (hrR.ne ((congrArg Prod.snd P.source).symm.trans (h' ▸ he))).elim
    else ((hp t h' h).2.ne he).elim
  have hneq (s t : unitInterval) (he : P s = Q t) : False := by
    have hnorm : ‖p s‖ = ‖q t‖ := congrArg Prod.snd he
    rw [← hf s, ← hg t, Complex.norm_exp, Complex.norm_exp] at hnorm
    exact hdisj s t ((hf s).symm.trans ((congrArg Complex.exp
      (Complex.ext (Real.exp_injective hnorm) (congrArg Prod.fst he))).trans (hg t)))
  refine lt_of_le_of_ne (le_of_not_gt fun h =>
    let ⟨s, t, he⟩ := exists_eq_of_paths_crossing_strip P Q rfl rfl
      (hrange P rfl rfl hp) (hrange Q rfl rfl hq) hbottom htop hstart h
    hneq s t he) fun h => hneq 1 1 (by rw [P.target, Q.target, h])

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
    exacts [rfl, hbβ, hbγ]
  have hne (i : Fin 3) (t : unitInterval) : p i t ≠ 0 := norm_pos_iff.mp <|
    if h₀ : t = 0 then by simpa only [h₀, (p i).source, ha i] using hr
    else if h₁ : t = 1 then by simpa only [h₁, (p i).target, hb i] using hr.trans hrR
    else hr.trans (hp i t h₀ h₁).1
  choose f hf₀ hf using fun i => exists_logLift_from_angle (p i) (hne i) (hθ i)
  have step (i j : Fin 3) (hij : i ≠ j) (hlt : (f i 0).im < (f j 0).im) :
      (f i 1).im < (f j 1).im :=
    im_lt_at_end_of_disjoint_annular_lifts (p i) (p j) (ha i) (hb i) (ha j) (hb j)
      hrR (hp i) (hp j) (hdisj i j hij) (f i) (f j) (hf i) (hf j) hlt
  let g : C(unitInterval, ℂ) := ⟨fun t => f 0 t + (((2 * Real.pi : ℝ) : ℂ) * Complex.I),
    (f 0).continuous.add continuous_const⟩
  have him (t : unitInterval) : (g t).im = (f 0 t).im + 2 * Real.pi := by simp [g, Complex.mul_im]
  have hspan := im_lt_at_end_of_disjoint_annular_lifts (p 2) (p 0) (ha 2) (hb 2) (ha 0) (hb 0)
    hrR (hp 2) (hp 0) (hdisj 2 0 (by decide)) (f 2) g (hf 2)
    (fun t => by simp only [g, ContinuousMap.coe_mk, Complex.exp_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one, hf])
    (by simpa [him, hf₀, θ] using hγ.2)
  have harg (i : Fin 3) : ((f i 1).im : Real.Angle) = (b i).arg := by
    rw [← (p i).target, ← hf i 1, Complex.arg_exp, Real.Angle.coe_toIocMod]
  simpa only [harg] using sbtw_angle_of_lt_of_span_lt
    (step 0 1 (by decide) (by simpa [hf₀, θ] using hαβ))
    (step 1 2 (by decide) (by simpa [hf₀, θ] using hβγ))
    (by linarith [him 1] : (f 2 1).im - (f 0 1).im < 2 * Real.pi)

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
  have hinj : Function.Injective (fun i => ((a i).arg : Real.Angle)) := fun i j he =>
    by_contra fun hij => hdisj i j hij 0 0 <| by
      rw [(p i).source, (p j).source, ← norm_mul_circle_exp_of_angle (a := (a i).arg) rfl,
        ← norm_mul_circle_exp_of_angle (a := (a j).arg) rfl, ha i, ha j,
        Complex.arg_coe_angle_eq_iff.mp he]
  have hrev : sbtw ((a 2).arg : Real.Angle) ((a 1).arg : Real.Angle) ((a 0).arg : Real.Angle) :=
    sbtw_iff_not_btw.mpr fun he => by
      rcases he.antisymm (btw_iff_not_sbtw.mpr hn) with h01 | h12 | h20 <;>
        exact absurd (hinj ‹_›) (by decide)
  exact h.not_sbtw <| sbtw_arg_end_of_disjoint_annular_paths (fun i => p i.rev) hr hrR
    (fun i => ha i.rev) (fun i => hb i.rev) (fun i => hp i.rev)
    (fun i j hij => hdisj i.rev j.rev (Fin.rev_involutive.injective.ne hij)) hrev

/-- On three paths that meet only at their common source, the last contacts
with an inner circle have the same order as the first contacts with an outer
circle whenever the inner contacts precede the outer ones. -/
theorem sbtw_arg_last_contacts_iff_first_contacts {z : ℂ} {b : Fin 3 → ℂ} {r R : ℝ}
    (p : ∀ i, Path z (b i)) (hr : 0 < r) (hrR : r < R) (t v : Fin 3 → unitInterval)
    (htv : ∀ i, t i < v i)
    (ht : ∀ i, dist (p i (t i)) z = r) (hv : ∀ i, dist (p i (v i)) z = R)
    (hpost : ∀ i (u : unitInterval), t i < u → r < dist (p i u) z)
    (hpre : ∀ i (u : unitInterval), u < v i → dist (p i u) z < R)
    (hdisj : ∀ i j, i ≠ j → ∀ (s u : unitInterval), s ≠ 0 → u ≠ 0 → p i s ≠ p j u) :
    sbtw ((p 0 (t 0) - z).arg : Real.Angle) ((p 1 (t 1) - z).arg : Real.Angle)
      ((p 2 (t 2) - z).arg : Real.Angle) ↔
    sbtw ((p 0 (v 0) - z).arg : Real.Angle) ((p 1 (v 1) - z).arg : Real.Angle)
      ((p 2 (v 2) - z).arg : Real.Angle) := by
  have ht₀ (i : Fin 3) : t i ≠ 0 := fun he =>
    hr.ne' <| by simpa only [he, (p i).source, dist_self] using (ht i).symm
  let q (i : Fin 3) := ((p i).subpath (t i) (v i)).map
    (continuous_id.sub (continuous_const (y := z)))
  have hmid (i : Fin 3) (u : unitInterval) (hu₀ : u ≠ 0) (hu₁ : u ≠ 1) :
      ‖q i u‖ ∈ Set.Ioo r R := by
    have hw := Set.Icc.strictMono_convexComb (htv i)
    change ‖p i (Set.Icc.convexComb (t i) (v i) u) - z‖ ∈ Set.Ioo r R
    rw [← dist_eq_norm]
    exact ⟨hpost i _ (by
        simpa only [Set.Icc.convexComb_zero] using
          hw (show (0 : unitInterval) < u from bot_lt_iff_ne_bot.mpr hu₀)),
      hpre i _ (by
        simpa only [Set.Icc.convexComb_one] using
          hw (show u < (1 : unitInterval) from lt_top_iff_ne_top.mpr hu₁))⟩
  have hqdisj (i j : Fin 3) (he : i ≠ j) (s u : unitInterval) (h : q i s = q j u) : False :=
    have hne (a : Fin 3) (x : unitInterval) : Set.Icc.convexComb (t a) (v a) x ≠ 0 := fun h0 =>
      ht₀ a (le_antisymm (h0 ▸ Set.Icc.le_convexComb (htv a).le x) (t a).property.1)
    hdisj i j he _ _ (hne i s) (hne j u) (sub_left_injective h)
  exact sbtw_arg_ends_iff_of_disjoint_annular_paths q hr hrR
    (fun i => (dist_eq_norm _ _).symm.trans (ht i))
    (fun i => (dist_eq_norm _ _).symm.trans (hv i)) hmid hqdisj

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
    obtain ⟨v, hv, he, hpre⟩ := (p i).exists_first_sphere_contact (c := (0 : ℂ))
      (by simpa only [dist_self] using hR) (by simpa only [dist_zero_right] using (hfar i).le)
    exact ⟨v, hv, (dist_zero_right _).symm.trans he, fun u hu =>
      (dist_zero_right _).symm.trans_lt (hpre u hu)⟩
  choose v hv₀ hv hpre using first
  have tailMin (i : Fin 3) : ∃ m : ℝ, 0 < m ∧ ∀ u : unitInterval, v i ≤ u → m ≤ ‖p i u‖ := by
    obtain ⟨w, hw, hmin⟩ := (isCompact_Icc (a := v i) (b := (1 : unitInterval))).exists_isMinOn
      ⟨v i, ⟨le_rfl, (v i).property.2⟩⟩ (p i).continuous.norm.continuousOn
    exact ⟨‖p i w‖, norm_pos_iff.mpr (hnz i w fun h =>
      hv₀ i (le_antisymm (h ▸ hw.1) (v i).property.1)), fun u hu => hmin ⟨hu, u.property.2⟩⟩
  choose m hm₀ hm using tailMin
  let δ := Finset.univ.inf' Finset.univ_nonempty m
  have hδ (i : Fin 3) : δ ≤ m i := Finset.inf'_le m (Finset.mem_univ i)
  refine ⟨δ, v, (Finset.lt_inf'_iff _).mpr fun i _ => hm₀ i, hv, fun {r} hr hrδ t ht hpost => ?_⟩
  have hrR := hrδ.trans_le ((hδ 0).trans ((hm 0 (v 0) le_rfl).trans_eq (hv 0)))
  have htv (i : Fin 3) : t i < v i := lt_of_not_ge fun h =>
    (hrδ.trans_le ((hδ i).trans (hm i (t i) h))).ne' (ht i)
  simpa only [sub_zero] using sbtw_arg_last_contacts_iff_first_contacts p hr hrR t v htv
    (fun i => (dist_zero_right _).trans (ht i)) (fun i => (dist_zero_right _).trans (hv i))
    (fun i u hu => (hpost i u hu).trans_eq (dist_zero_right _).symm)
    (fun i u hu => (dist_zero_right _).trans_lt (hpre i u hu)) hdisj

end Cslib.Polygonal

/-! ### Polygonal spokes through an annulus -/

namespace Cslib.Polygonal

open AffineMap Set

/-- Connect the center to matching outer ports along prescribed inner rays. Each route is
simple, meets the complement of the open outer disk only at its finish, and shares only
its start with any other route in the family. -/
theorem exists_annular_spokes (n : ℕ) (z : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p q : Fin (n + 1) → ℂ) (hp : ∀ i, ‖p i - z‖ = r) (hq : ∀ i, ‖q i - z‖ = R)
    (hp' : Function.Injective (fun i => ((p i - z).arg : Real.Angle)))
    (hq' : Function.Injective (fun i => ((q i - z).arg : Real.Angle)))
    (hpo : ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → i ≠ j →
      (sbtw ((p (Fin.last n) - z).arg : Real.Angle) ((p i - z).arg : Real.Angle)
        ((p j - z).arg : Real.Angle) ↔ j.val < i.val))
    (hqo : ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → i ≠ j →
      (sbtw ((q (Fin.last n) - z).arg : Real.Angle) ((q i - z).arg : Real.Angle)
        ((q j - z).arg : Real.Angle) ↔ j.val < i.val)) :
    ∃ T : Fin (n + 1) → Route,
      (∀ i, (T i).start = z ∧ (T i).finish = q i ∧ (T i).germ false = p i - z ∧
        (T i).IsSimple ∧ (T i).support \ Metric.ball z R = {q i}) ∧
      Pairwise (fun i j => (T i).support ∩ (T j).support = {z}) := by
  obtain ⟨γ, hcont, hlip, hstart, hfinish, hnorm, hinj⟩ :=
    exists_annular_paths n z hr hrR p q hp hq hp' hq' hpo hqo
  have hsep : Pairwise (fun i j => Disjoint (γ i '' Icc 0 1) (γ j '' Icc 0 1)) :=
    fun i j hij => Set.disjoint_left.mpr fun _ ⟨s, hs, hx⟩ ⟨t, ht, heq⟩ =>
      hij (congrArg Prod.fst (hinj hs ht (hx.trans heq.symm) : (i, s) = (j, t)))
  choose K hK using hlip
  obtain ⟨m, hchord, hpair⟩ := ((Filter.eventually_all.mpr fun i =>
    Route.eventually_sampled_outward (γ i) z (hK i) hr hrR (hnorm i)).and
    (Route.eventually_pairwise_disjoint_sampled γ (fun i => (hcont i).continuousOn) hsep)).exists
  let P (i : Fin (n + 1)) := Route.sampled (γ i) m
  let T (i : Fin (n + 1)) := Route.prepend z (P i)
  have hPstart (i : Fin (n + 1)) : (P i).start = p i :=
    (Route.sampled_start (γ i) m).trans (hstart i)
  have hPfinish (i : Fin (n + 1)) : (P i).finish = q i :=
    (Route.sampled_finish (γ i) m).trans (hfinish i)
  have hnear (i : Fin (n + 1)) (k : Fin (P i).segments) {t : ℝ} (ht : t ∈ Icc 0 1)
      (h : ‖(P i).eval k t - z‖ ≤ r) : (P i).AtEnd k t false := by_contra fun hne =>
    h.not_gt <| by
      have hlt := ((P i).norm_eval_lt_iff_position_lt_of_outward z (hchord i) 0 k 0 t
        ⟨le_rfl, zero_le_one⟩ ht).mpr (by
          simpa [Route.position] using ((P i).position_mem k ht).1.lt_of_ne (Ne.symm hne))
      simpa only [show (P i).eval 0 0 = (P i).start from (P i).eval_zero 0, hPstart, hp] using hlt
  have hfar (i : Fin (n + 1)) (k : Fin (P i).segments) {t : ℝ} (ht : t ∈ Icc 0 1)
      (h : R ≤ ‖(P i).eval k t - z‖) : (P i).AtEnd k t true := by_contra fun hne =>
    h.not_gt <| by
      have hlt := ((P i).norm_eval_lt_iff_position_lt_of_outward z (hchord i) k
        (Fin.last (P i).bends) t 1 ht ⟨zero_le_one, le_rfl⟩).mpr (by
          simpa [Route.position, Route.segments] using ((P i).position_mem k ht).2.lt_of_ne hne)
      simpa only [show (P i).eval (Fin.last (P i).bends) 1 = (P i).finish from (P i).eval_one _,
        hPfinish, hq] using hlt
  have hcenter : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hport (i : Fin (n + 1)) : p i ∈ Metric.sphere z r := by
    simpa only [Metric.mem_sphere, dist_eq_norm] using hp i
  have hpinj : Function.Injective p := fun _ _ h =>
    hp' (congrArg (fun x : ℂ => ((x - z).arg : Real.Angle)) h)
  have hseg_le (i : Fin (n + 1)) {x : ℂ} (hx : x ∈ segment ℝ z (p i)) : ‖x - z‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using (convex_closedBall z r).segment_subset
      (Metric.mem_closedBall_self hr.le) (Metric.sphere_subset_closedBall (hport i)) hx
  have hray_end (i : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc 0 1)
      (h : ‖lineMap z (p i) t - z‖ = r) : t = 1 :=
    lineMap_sphere_parameter hcenter (hport i) ht (by simpa only [Metric.mem_sphere, dist_eq_norm])
  have hTend (i : Fin (n + 1)) : (T i).finish = q i :=
    (Route.endpoint_prepend z (P i) true).trans (hPfinish i)
  have hTsupp (i : Fin (n + 1)) : (T i).support = (P i).support ∪ segment ℝ z (p i) := by
    rw [Route.support_prepend, hPstart]
  have hsample_ray {i j : Fin (n + 1)} (hij : i ≠ j) {x : ℂ}
      (hx : x ∈ (P i).support) (hseg : x ∈ segment ℝ z (p j)) : False := by
    obtain ⟨k, s, hs, hk⟩ := ((P i).mem_support_iff x).mp hx
    obtain ⟨t, ht, heq⟩ := segment_eq_image_lineMap ℝ z (p j) ▸ hseg
    have hx' : x = p i :=
      hk.symm.trans (((P i).at_eq_start k hs (hnear i k hs (hk.symm ▸ hseg_le j hseg))).trans
        (hPstart i))
    rw [hray_end j ht (by rw [heq, hx', hp]), lineMap_apply_one] at heq
    exact hij (hpinj (hx'.symm.trans heq.symm))
  refine ⟨T, fun i => ⟨rfl, hTend i,
    by simp only [T, Route.germ_prepend, Bool.false_eq_true, ↓reduceIte, hPstart],
    ((P i).isSimple_of_outward z (hchord i)).prepend
      (fun heq => by simpa [← hPstart i, ← heq, hr.ne] using hp i) fun k s t hs ht heq =>
        have heq' : lineMap z (p i) s = (P i).eval k t := hPstart i ▸ heq
        let hend := hnear i k ht (heq' ▸ hseg_le i (lineMap_mem_segment ℝ z (p i) hs))
        .inl ⟨hray_end i hs (by rw [heq', ((P i).at_eq_start k ht hend).trans (hPstart i), hp]),
          hend⟩,
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hTend i ▸ (T i).point_mem_support (Fin.last _),
        by simp only [Metric.mem_ball, dist_eq_norm, hq, lt_irrefl, not_false_eq_true]⟩,
      fun x ⟨hx, hxR⟩ => by
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hxR
        exact (hTsupp i ▸ hx).elim (fun hp' =>
            let ⟨k, t, ht, heq⟩ := ((P i).mem_support_iff x).mp hp'
            heq.symm.trans (((P i).at_eq_finish k ht (hfar i k ht (heq.symm ▸ hxR))).trans
              (hPfinish i)))
          fun hseg => (hrR.not_ge (hxR.trans (hseg_le i hseg))).elim⟩⟩,
    fun i j hij => Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨(hTsupp i).symm ▸ .inr (left_mem_segment ℝ z (p i)),
        (hTsupp j).symm ▸ .inr (left_mem_segment ℝ z (p j))⟩, fun x ⟨hi, hj⟩ => by
        rcases (hTsupp i ▸ hi) with hi | hi <;> rcases (hTsupp j ▸ hj) with hj | hj
        exacts [(Set.disjoint_left.mp (hpair hij) hi hj).elim, (hsample_ray hij hi hj).elim,
          (hsample_ray hij.symm hj hi).elim, by
            obtain ⟨s, hs, heqs⟩ := segment_eq_image_lineMap ℝ z (p i) ▸ hi
            obtain ⟨t, ht, heqt⟩ := segment_eq_image_lineMap ℝ z (p j) ▸ hj
            have h := fan_contact hcenter (hport i) (hport j) (hpinj.ne hij) hs ht
              (heqs.trans heqt.symm)
            simpa only [h.1, lineMap_apply_zero] using heqs.symm]⟩⟩

end Cslib.Polygonal
