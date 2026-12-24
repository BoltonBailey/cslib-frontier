/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Basic
public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.GridHalfplane
import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.PolygonGeometry

/-!
# Piecewise-Affine Euclidean Projection onto Probability Lorenz Polygons

General piecewise-affine Euclidean projection building block motivated by Steinberger and Zhang
([SteinbergerZhang2026], Section 5, Lemma 4, pp. 4–5): for every probability Lorenz polygon `L`,
there exist coefficient functions `lam : Fin L.gens.length → ℝ² → [0, 1]` representing
`L.euclidProj` together with a single threshold-independent cover of `ℝ²` by `m ≤ 6 * L.gens.length`
convex regions, each defined by at most `3` affine half-planes, on which every `lam j` agrees with
an explicit affine function `t ↦ a r j * t.1 + b r j * t.2 + c r j`. Intersecting each region with
the threshold half-plane `u ≤ a r j * t.1 + b r j * t.2 + c r j` yields the `≤ 4`-half-plane
`RegionHalfplaneRep` superlevel-set bound as an immediate corollary.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_piecewiseAffine_lorenzProj`: `u`-independent
  piecewise-affine projection coefficient decomposition on at most `6 * L.gens.length` regions of
  at most `3` affine half-planes, handling both non-degenerate polygons and degenerate diagonal
  segments (motivated by [SteinbergerZhang2026], Section 5, Lemma 4, pp. 4–5).
* `Cslib.Analysis.Convex.LorenzHull.exists_regionHalfplaneRep_superlevel_of_piecewiseAffine`:
  superlevel-set `RegionHalfplaneRep` derivation adding one threshold half-plane per piece.
* `Cslib.Analysis.Convex.LorenzHull.exists_lorenzProj_halfplane_superlevel`: threshold-set
  corollary representing `{t | u ≤ lam j t}` with at most `6 * L.gens.length` regions of at most
  `4` affine half-planes.

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 5, Lemma 4, pp. 4–5.
-/

public section

open scoped BigOperators

namespace Cslib.Analysis.Convex.LorenzHull

private abbrev PolyReg (K : ℕ) := Fin (2 * K) ⊕ Fin (2 * K) ⊕ Fin (2 * K)

private noncomputable def polyCenter : ℝ × ℝ := (1 / 2, 1 / 2)

private noncomputable def polyDm (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ :=
  dot2 (polyNormOut W m) (polyVert W m - polyCenter)

private def polyEm (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ :=
  dot2 (polyEdge W m) (polyEdge W m)

private noncomputable def polyAlphaFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let q := polyVert W (polyNext W.gens.length m) - polyCenter
  ⟨q.2 / polyDm W m, -q.1 / polyDm W m, (-polyCenter.1 * q.2 + polyCenter.2 * q.1) / polyDm W m⟩

private noncomputable def polyBetaFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let p := polyVert W m - polyCenter
  ⟨-p.2 / polyDm W m, p.1 / polyDm W m, (polyCenter.1 * p.2 - polyCenter.2 * p.1) / polyDm W m⟩

private noncomputable def polyGammaFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let n := polyNormOut W m
  let v := polyVert W m
  ⟨-n.1 / polyDm W m, -n.2 / polyDm W m, dot2 n v / polyDm W m⟩

private noncomputable def polySFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let e := polyEdge W m
  let v := polyVert W m
  ⟨e.1 / polyEm W m, e.2 / polyEm W m, -dot2 v e / polyEm W m⟩

private noncomputable def polyOneSubSFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let f := polySFun W m
  ⟨-f.a, -f.b, 1 - f.c⟩

private def polyNormOutFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : AffineFun :=
  let n := polyNormOut W m
  let v := polyVert W m
  ⟨n.1, n.2, -dot2 n v⟩

private def polyConePrevFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : AffineFun :=
  let ep := polyEdge W (polyPrev W.gens.length m)
  let v := polyVert W m
  ⟨ep.1, ep.2, -dot2 v ep⟩

private def polyConeCurrFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : AffineFun :=
  let e := polyEdge W m
  let v := polyVert W m
  ⟨-e.1, -e.2, dot2 v e⟩

private noncomputable def polyRegHps (W : LorenzPolygon) :
    PolyReg W.gens.length → List AffineHalfplane
  | .inl m => [(polyAlphaFun W m).toHalfplane, (polyBetaFun W m).toHalfplane,
      (polyGammaFun W m).toHalfplane]
  | .inr (.inl m) => [(polyNormOutFun W m).toHalfplane, (polySFun W m).toHalfplane,
      (polyOneSubSFun W m).toHalfplane]
  | .inr (.inr m) => [(polyConePrevFun W m).toHalfplane, (polyConeCurrFun W m).toHalfplane]

private noncomputable def polyRegFun (W : LorenzPolygon) :
    PolyReg W.gens.length → Fin W.gens.length → AffineFun
  | .inl m, i => AffineFun.linComb3 (polyAlphaFun W m) (polyBetaFun W m) (polyGammaFun W m)
      (polyVCoeff W.gens.length m i)
      (polyVCoeff W.gens.length (polyNext W.gens.length m) i) (1 / 2)
  | .inr (.inl m), i => AffineFun.linComb3 (polyOneSubSFun W m) (polySFun W m) (AffineFun.const 0)
      (polyVCoeff W.gens.length m i)
      (polyVCoeff W.gens.length (polyNext W.gens.length m) i) 0
  | .inr (.inr m), i => AffineFun.const (polyVCoeff W.gens.length m i)

private def polyRegMem (W : LorenzPolygon) (reg : PolyReg W.gens.length) (t : ℝ × ℝ) : Prop :=
  ∀ h ∈ polyRegHps W reg, h.mem t

private theorem polyRegMem_tri_iff (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    polyRegMem W (.inl m) t ↔
      0 ≤ (polyAlphaFun W m).eval t ∧ 0 ≤ (polyBetaFun W m).eval t ∧
        0 ≤ (polyGammaFun W m).eval t := by
  simp only [polyRegMem, polyRegHps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineFun.toHalfplane, AffineHalfplane.mem, AffineFun.eval]

private theorem polyRegMem_strip_iff (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    polyRegMem W (.inr (.inl m)) t ↔
      0 ≤ (polyNormOutFun W m).eval t ∧ 0 ≤ (polySFun W m).eval t ∧
        0 ≤ (polyOneSubSFun W m).eval t := by
  simp only [polyRegMem, polyRegHps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineFun.toHalfplane, AffineHalfplane.mem, AffineFun.eval]

private theorem polyRegMem_cone_iff (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    polyRegMem W (.inr (.inr m)) t ↔
      0 ≤ (polyConePrevFun W m).eval t ∧ 0 ≤ (polyConeCurrFun W m).eval t := by
  simp only [polyRegMem, polyRegHps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineFun.toHalfplane, AffineHalfplane.mem, AffineFun.eval]

private theorem polyAlphaFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    (polyAlphaFun W m).eval t =
      det2 (t - polyCenter) (polyVert W (polyNext W.gens.length m) -
        polyCenter) / polyDm W m := by
  simp only [polyAlphaFun, AffineFun.eval, det2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyBetaFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    (polyBetaFun W m).eval t = det2 (polyVert W m - polyCenter) (t - polyCenter) / polyDm W m := by
  simp only [polyBetaFun, AffineFun.eval, det2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyGammaFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    (polyGammaFun W m).eval t = -dot2 (polyNormOut W m) (t - polyVert W m) / polyDm W m := by
  simp only [polyGammaFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polySFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    (polySFun W m).eval t = dot2 (t - polyVert W m) (polyEdge W m) / polyEm W m := by
  simp only [polySFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyOneSubSFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    (polyOneSubSFun W m).eval t = 1 - (polySFun W m).eval t := by
  simp only [polyOneSubSFun, AffineFun.eval]; ring

private theorem polyNormOutFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    (polyNormOutFun W m).eval t = dot2 (polyNormOut W m) (t - polyVert W m) := by
  simp only [polyNormOutFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyConePrevFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    (polyConePrevFun W m).eval t =
      dot2 (t - polyVert W m) (polyEdge W (polyPrev W.gens.length m)) := by
  simp only [polyConePrevFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyConeCurrFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    (polyConeCurrFun W m).eval t = -dot2 (t - polyVert W m) (polyEdge W m) := by
  simp only [polyConeCurrFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyNormOut_ray_sub_vert (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) (s : ℝ) :
    dot2 (polyNormOut W m) ((polyCenter + s⁻¹ • (t - polyCenter)) - polyVert W m) =
      s⁻¹ * dot2 (polyNormOut W m) (t - polyCenter) - polyDm W m := by
  simp only [polyDm, dot2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private theorem polyVert_next_coords (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    (polyVert W (polyNext W.gens.length m)).1 =
        (polyVert W m).1 + (polyEdge W m).1 ∧
      (polyVert W (polyNext W.gens.length m)).2 =
        (polyVert W m).2 + (polyEdge W m).2 := by
  have he := polyVert_next_sub_eq W m
  exact ⟨by have := congrArg Prod.fst he; simp only [Prod.fst_sub] at this; linarith,
    by have := congrArg Prod.snd he; simp only [Prod.snd_sub] at this; linarith⟩

private theorem poly_seg_comb_eq (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (s : ℝ) :
    (∑ i : Fin W.gens.length,
      ((1 - s) * polyVCoeff W.gens.length m i +
        s * polyVCoeff W.gens.length (polyNext W.gens.length m) i) •
          W.gens[i]) =
      polyVert W m + s • polyEdge W m := by
  have hexp : ∀ i : Fin W.gens.length,
      ((1 - s) * polyVCoeff W.gens.length m i +
        s * polyVCoeff W.gens.length (polyNext W.gens.length m) i) •
          W.gens[i] =
      (1 - s) • (polyVCoeff W.gens.length m i • W.gens[i]) +
      s • (polyVCoeff W.gens.length (polyNext W.gens.length m) i •
        W.gens[i]) := fun i => by rw [add_smul, smul_smul, smul_smul]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.smul_sum]
  change (1 - s) • polyVert W m +
    s • polyVert W (polyNext W.gens.length m) = _
  obtain ⟨h1, h2⟩ := polyVert_next_coords W m
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    h1, h2] <;> ring

private theorem poly_bary_identities (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    det2 (polyVert W m - polyCenter)
        (polyVert W (polyNext W.gens.length m) - polyCenter) = polyDm W m ∧
    (∀ t, (polyAlphaFun W m).eval t + (polyBetaFun W m).eval t + (polyGammaFun W m).eval t = 1) ∧
    (∀ t, (polyAlphaFun W m).eval t • polyVert W m +
      (polyBetaFun W m).eval t • polyVert W (polyNext W.gens.length m) +
      (polyGammaFun W m).eval t • polyCenter = t) := by
  have hDm_pos : 0 < polyDm W m := polyNormOut_center_pos W hK hW_lt m
  obtain ⟨h1, h2⟩ := polyVert_next_coords W m
  have hdet : det2 (polyVert W m - polyCenter)
      (polyVert W (polyNext W.gens.length m) - polyCenter) = polyDm W m := by
    simp only [polyDm, polyNormOut, det2_def, dot2_def, Prod.fst_sub, Prod.snd_sub, h1, h2]; ring
  have hsum : ∀ t, (polyAlphaFun W m).eval t + (polyBetaFun W m).eval t +
      (polyGammaFun W m).eval t = 1 := fun t => by
    rw [polyAlphaFun_eval, polyBetaFun_eval, polyGammaFun_eval, ← add_div, ← add_div,
      div_eq_one_iff_eq hDm_pos.ne']
    simp only [polyDm, polyNormOut, det2_def, dot2_def, Prod.fst_sub, Prod.snd_sub, h1, h2]; ring
  refine ⟨hdet, hsum, fun t => ?_⟩
  have hγ : (polyGammaFun W m).eval t =
      1 - det2 (t - polyCenter)
            (polyVert W (polyNext W.gens.length m) - polyCenter) / polyDm W m -
      det2 (polyVert W m - polyCenter) (t - polyCenter) / polyDm W m := by
    rw [← polyAlphaFun_eval, ← polyBetaFun_eval]; linarith [hsum t]
  rw [polyAlphaFun_eval, polyBetaFun_eval, hγ]
  have hne := hDm_pos.ne'
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2_def, Prod.fst_sub,
      Prod.snd_sub] at hdet ⊢
    field_simp [hne]; linear_combination (t.1 - polyCenter.1) * hdet
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2_def, Prod.fst_sub,
      Prod.snd_sub] at hdet ⊢
    field_simp [hne]; linear_combination (t.2 - polyCenter.2) * hdet

private theorem polyCenter_bary (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    (polyAlphaFun W m).eval polyCenter = 0 ∧ (polyBetaFun W m).eval polyCenter = 0 ∧
      (polyGammaFun W m).eval polyCenter = 1 := by
  have hα : (polyAlphaFun W m).eval polyCenter = 0 := by
    rw [polyAlphaFun_eval]
    simp only [sub_self, det2_def, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_self, zero_div]
  have hβ : (polyBetaFun W m).eval polyCenter = 0 := by
    rw [polyBetaFun_eval]
    simp only [sub_self, det2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self, zero_div]
  exact ⟨hα, hβ, by linarith [(poly_bary_identities W hK hW_lt m).2.1 polyCenter]⟩

private theorem poly_reg_tri_sum (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    ∑ i, (polyRegFun W (.inl m) i).eval t • W.gens[i] = t := by
  have hexp : ∀ i : Fin W.gens.length,
      (polyRegFun W (.inl m) i).eval t • W.gens[i] =
        (polyAlphaFun W m).eval t • (polyVCoeff W.gens.length m i • W.gens[i]) +
        (polyBetaFun W m).eval t •
          (polyVCoeff W.gens.length (polyNext W.gens.length m) i • W.gens[i]) +
        (polyGammaFun W m).eval t • ((1 / 2 : ℝ) • W.gens[i]) := fun i => by
    dsimp only [polyRegFun]; rw [AffineFun.linComb3_eval]
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.smul_sum]
  have ho : (1 / 2 : ℝ) • ∑ x : Fin W.gens.length, W.gens[x] = polyCenter := by
    rw [W.sum_fin_gens]
    ext <;> simp only [polyCenter, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
  rw [ho]; exact (poly_bary_identities W hK hW_lt m).2.2 t

private theorem poly_reg_strip_sum (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    ∑ i, (polyRegFun W (.inr (.inl m)) i).eval t • W.gens[i] =
      polyVert W m + (polySFun W m).eval t • polyEdge W m := by
  rw [← poly_seg_comb_eq W m ((polySFun W m).eval t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [polyRegFun]
  rw [AffineFun.linComb3_eval, polyOneSubSFun_eval]
  simp only [AffineFun.const, AffineFun.eval]; congr 1; ring

private theorem poly_cone_dot_ident (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (u v : ℝ × ℝ) :
    det2 (polyEdge W (polyPrev W.gens.length m)) (polyEdge W m) *
        dot2 u v =
      dot2 u (polyEdge W (polyPrev W.gens.length m)) *
        dot2 (polyNormOut W m) v +
      (-dot2 u (polyEdge W m)) *
        dot2 (polyNormOut W (polyPrev W.gens.length m)) v := by
  have hdec := poly_cone_decomp (polyEdge W (polyPrev W.gens.length m))
    (polyEdge W m) u
  have hfst := congrArg Prod.fst hdec; have hsnd := congrArg Prod.snd hdec
  unfold polyNormOut
  simp only [dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hfst hsnd ⊢
  linear_combination v.1 * hfst + v.2 * hsnd

private theorem polyNormOut_sub_center (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    dot2 (polyNormOut W m) (t - polyCenter) =
      dot2 (polyNormOut W m) (t - polyVert W m) + polyDm W m := by
  simp only [polyDm, dot2_def, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem poly_boundary_eq_seg (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {p : ℝ × ℝ} (hp : p ∈ W.hull)
    (hbd : dot2 (polyNormOut W m) (p - polyVert W m) = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ p = polyVert W m + s • polyEdge W m := by
  rcases hp with ⟨c, hc, hp_eq⟩
  obtain ⟨s, hs0, hs1, hseg⟩ := poly_boundary_exists_seg W hW_lt m hc (hp_eq ▸ hbd)
  exact ⟨s, hs0, hs1, by
    rw [hp_eq, ← poly_seg_comb_eq W m s]
    exact Finset.sum_congr rfl fun i _ => by rw [hseg i]⟩

private theorem poly_reg_sound (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (reg : PolyReg W.gens.length) (t : ℝ × ℝ) (hmem : polyRegMem W reg t) :
    (∀ i, 0 ≤ (polyRegFun W reg i).eval t ∧ (polyRegFun W reg i).eval t ≤ 1) ∧
    ∑ i, (polyRegFun W reg i).eval t • W.gens[i] = W.euclidProj t := by
  rcases reg with m | m | m
  · obtain ⟨hα, hβ, hγ⟩ := (polyRegMem_tri_iff W m t).mp hmem
    have hsum1 := (poly_bary_identities W hK hW_lt m).2.1 t
    have hIcc : ∀ i, 0 ≤ (polyRegFun W (.inl m) i).eval t ∧
        (polyRegFun W (.inl m) i).eval t ≤ 1 := fun i => by
      dsimp only [polyRegFun]
      rw [AffineFun.linComb3_eval]
      have h1 := polyVCoeff_mem_Icc W.gens.length m i
      have h2 := polyVCoeff_mem_Icc W.gens.length (polyNext W.gens.length m) i
      exact ⟨by nlinarith, by nlinarith⟩
    have hpt := poly_reg_tri_sum W hK hW_lt m t
    exact ⟨hIcc, by rw [hpt, W.euclidProj_eq_self_of_mem (hpt ▸ W.sum_smul_mem_hull hIcc)]⟩
  · obtain ⟨hno, hs0, h1s⟩ := (polyRegMem_strip_iff W m t).mp hmem
    rw [polyNormOutFun_eval] at hno
    rw [polyOneSubSFun_eval] at h1s
    have hIcc : ∀ i, 0 ≤ (polyRegFun W (.inr (.inl m)) i).eval t ∧
        (polyRegFun W (.inr (.inl m)) i).eval t ≤ 1 := fun i => by
      dsimp only [polyRegFun]
      rw [AffineFun.linComb3_eval, polyOneSubSFun_eval, zero_mul, add_zero]
      have h1 := polyVCoeff_mem_Icc W.gens.length m i
      have h2 := polyVCoeff_mem_Icc W.gens.length (polyNext W.gens.length m) i
      exact ⟨by nlinarith, by nlinarith⟩
    set p := ∑ i, (polyRegFun W (.inr (.inl m)) i).eval t • W.gens[i]
    have hp_eq : p = polyVert W m + (polySFun W m).eval t • polyEdge W m :=
      poly_reg_strip_sum W m t
    have hEm_pos : 0 < polyEm W m := polyEdge_dot_self_pos W hW_lt m
    have htp : t - p =
        (dot2 (polyNormOut W m) (t - polyVert W m) / polyEm W m) • polyNormOut W m := by
      rw [hp_eq, polySFun_eval]
      have hne := hEm_pos.ne'
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> field_simp [hne] <;>
        simp only [polyEm, polyNormOut, dot2_def, Prod.fst_sub, Prod.snd_sub] <;> ring
    refine ⟨hIcc, (W.euclidProj_eq_of_dot2_le (W.sum_smul_mem_hull hIcc) fun r hr => ?_).symm⟩
    have hnr : dot2 (polyNormOut W m) (r - p) = dot2 (polyNormOut W m) (r - polyVert W m) := by
      rw [hp_eq]
      unfold polyNormOut
      simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    rw [htp, dot2_smul_left, hnr]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hno hEm_pos.le)
      (polyNormOut_dot_sub_nonpos W hW_lt m hr)
  · obtain ⟨hcp, hcc⟩ := (polyRegMem_cone_iff W m t).mp hmem
    rw [polyConePrevFun_eval] at hcp
    rw [polyConeCurrFun_eval] at hcc
    have hval : ∀ i, (polyRegFun W (.inr (.inr m)) i).eval t = polyVCoeff W.gens.length m i :=
      fun i => by simp only [polyRegFun, AffineFun.const, AffineFun.eval, zero_mul, add_zero,
        zero_add]
    refine ⟨fun i => hval i ▸ polyVCoeff_mem_Icc W.gens.length m i, ?_⟩
    rw [show ∑ i, (polyRegFun W (.inr (.inr m)) i).eval t • W.gens[i] = polyVert W m from
      Finset.sum_congr rfl fun i _ => by rw [hval i]]
    refine (W.euclidProj_eq_of_dot2_le (polyVert_mem_hull W m) fun r hr => ?_).symm
    have hle_p : dot2 (polyNormOut W (polyPrev W.gens.length m))
        (r - polyVert W m) ≤ 0 := by
      rw [polyNormOut_prev_sub_vert_eq W m r]
      exact polyNormOut_dot_sub_nonpos W hW_lt _ hr
    refine nonpos_of_mul_nonpos_right ?_ (polyEdge_prev_det2_pos W hK hW_lt m)
    rw [poly_cone_dot_ident W m (t - polyVert W m) (r - polyVert W m)]
    nlinarith [polyNormOut_dot_sub_nonpos W hW_lt m hr]

private theorem eq_zero_of_det2_ne_zero_dots {a b x : ℝ × ℝ}
    (hdet : det2 a b ≠ 0) (ha : dot2 (a.2, -a.1) x = 0) (hb : dot2 (b.2, -b.1) x = 0) :
    x = (0, 0) := by
  simp only [dot2_def, det2_def] at hdet ha hb
  have h1 : (a.1 * b.2 - a.2 * b.1) * x.1 = 0 := by linear_combination a.1 * hb - b.1 * ha
  have h2 : (a.1 * b.2 - a.2 * b.1) * x.2 = 0 := by linear_combination a.2 * hb - b.2 * ha
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hdet) ((mul_eq_zero.mp h2).resolve_left hdet)

private theorem poly_bary_eval_of_comb (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {t : ℝ × ℝ} {a b : ℝ}
    (ht : t - polyCenter = a • (polyVert W m - polyCenter) +
      b • (polyVert W (polyNext W.gens.length m) - polyCenter)) :
    (polyAlphaFun W m).eval t = a ∧ (polyBetaFun W m).eval t = b ∧
      (polyGammaFun W m).eval t = 1 - a - b := by
  have hbary := poly_bary_identities W hK hW_lt m
  have hDm_pos : 0 < polyDm W m := polyNormOut_center_pos W hK hW_lt m
  have hDm_ne : polyDm W m ≠ 0 := hDm_pos.ne'
  have hα : (polyAlphaFun W m).eval t = a := by
    rw [polyAlphaFun_eval, ht, show det2 _ _ = a * polyDm W m by
      rw [← hbary.1]
      simp only [det2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring, mul_div_cancel_right₀ _ hDm_ne]
  have hβ : (polyBetaFun W m).eval t = b := by
    rw [polyBetaFun_eval, ht, show det2 _ _ = b * polyDm W m by
      rw [← hbary.1]
      simp only [det2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring, mul_div_cancel_right₀ _ hDm_ne]
  exact ⟨hα, hβ, by linarith [hbary.2.1 t]⟩

private theorem eq_of_sub_eq_zero_prod {a b : ℝ × ℝ} (h : a - b = (0, 0)) : a = b :=
  Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h)) (sub_eq_zero.mp (congrArg Prod.snd h))

private theorem poly_reg_cover_interior (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {t : ℝ × ℝ} (ht : t ∈ W.hull) :
    ∃ m : Fin (2 * W.gens.length), polyRegMem W (.inl m) t := by
  have hKpos : 0 < W.gens.length := W.one_le_gens_length
  by_cases hto : t = polyCenter
  · subst hto
    obtain ⟨hα, hβ, hγ⟩ := polyCenter_bary W hK hW_lt ⟨0, by omega⟩
    exact ⟨⟨0, by omega⟩, (polyRegMem_tri_iff W _ _).mpr ⟨hα.ge, hβ.ge, by linarith⟩⟩
  let ratio : Fin (2 * W.gens.length) → ℝ := fun m =>
    dot2 (polyNormOut W m) (t - polyCenter) / polyDm W m
  obtain ⟨m, _, hm_max⟩ :=
    Finset.exists_max_image Finset.univ ratio ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set lamM := ratio m
  have hDm_pos : ∀ m', 0 < polyDm W m' := polyNormOut_center_pos W hK hW_lt
  have hlam_le1 : lamM ≤ 1 := (div_le_one (hDm_pos m)).mpr <| by
    linarith [polyNormOut_sub_center W m t, polyNormOut_dot_sub_nonpos W hW_lt m ht]
  have hlam_pos : 0 < lamM := by_contra fun hle => by
    have hle0 : ∀ m', dot2 (polyNormOut W m') (t - polyCenter) ≤ 0 := fun m' => by
      have := (div_le_iff₀ (hDm_pos m')).mp ((hm_max m' (Finset.mem_univ _)).trans (not_lt.mp hle))
      linarith
    have h0eq : ∀ k : Fin W.gens.length,
        dot2 (polyNormOut W ⟨k.val, by omega⟩) (t - polyCenter) = 0 := fun k => by
      have h2 := polyNormOut_add_length W k ▸ hle0 ⟨W.gens.length + k.val, by omega⟩
      have h1 := hle0 ⟨k.val, by omega⟩
      simp only [dot2_def, Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢
      linarith
    exact hto (eq_of_sub_eq_zero_prod (eq_zero_of_det2_ne_zero_dots
      (hW_lt ⟨0, hKpos⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).ne'
      (by simpa [polyNormOut, polyEdge, hKpos] using h0eq ⟨0, hKpos⟩)
      (by simpa [polyNormOut, polyEdge, show 1 < W.gens.length by omega] using h0eq ⟨1, by omega⟩)))
  let q : ℝ × ℝ := polyCenter + lamM⁻¹ • (t - polyCenter)
  have hq_hull : q ∈ W.hull := (poly_hull_iff_normOut W hK hW_lt q).mpr fun m' => by
    rw [polyNormOut_ray_sub_vert, sub_nonpos]
    simpa [inv_mul_cancel_left₀ hlam_pos.ne'] using
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (hDm_pos m')).mp (hm_max m' (Finset.mem_univ _)))
        (inv_nonneg.mpr hlam_pos.le)
  have hq_bd : dot2 (polyNormOut W m) (q - polyVert W m) = 0 := by
    rw [polyNormOut_ray_sub_vert,
      show dot2 (polyNormOut W m) (t - polyCenter) = lamM * polyDm W m from
        ((eq_div_iff (hDm_pos m).ne').mp rfl).symm,
      ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul, sub_self]
  obtain ⟨s, hs0, hs1, hq_seg⟩ := poly_boundary_eq_seg W hW_lt m hq_hull hq_bd
  obtain ⟨h1, h2⟩ := polyVert_next_coords W m
  have ht_bary : t - polyCenter = (lamM * (1 - s)) • (polyVert W m - polyCenter) +
      (lamM * s) • (polyVert W (polyNext W.gens.length m) - polyCenter) := by
    rw [show t - polyCenter = lamM • (q - polyCenter) by
      ext <;> simp [q] <;> field_simp [hlam_pos.ne'], hq_seg]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1, h2] <;> ring
  obtain ⟨hα, hβ, hγ⟩ := poly_bary_eval_of_comb W hK hW_lt m ht_bary
  exact ⟨m, (polyRegMem_tri_iff W m t).mpr ⟨by nlinarith, by nlinarith, by linarith⟩⟩

private theorem poly_reg_cover_exterior (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {t : ℝ × ℝ} (ht : t ∉ W.hull) :
    ∃ reg : PolyReg W.gens.length, polyRegMem W reg t := by
  set p := W.euclidProj t
  have hp_mem : p ∈ W.hull := W.euclidProj_mem t
  have htp_ne : t - p ≠ (0, 0) := fun h0 => ht ((eq_of_sub_eq_zero_prod h0).symm ▸ hp_mem)
  have hvar : ∀ r ∈ W.hull, dot2 (t - p) (r - p) ≤ 0 :=
    (LorenzPolygon.isMin_euclidDistSq_iff_dot2_le W.convex_hull hp_mem).mp (W.euclidProj_isMin t)
  rcases poly_dir_region W hW_lt htp_ne with ⟨m, c, hc, huc⟩ | ⟨m, h1, h2⟩
  · have hp_bd : dot2 (polyNormOut W m) (p - polyVert W m) = 0 := by
      have hle1 := polyNormOut_dot_sub_nonpos W hW_lt m hp_mem
      have hle2 := huc ▸ hvar (polyVert W m) (polyVert_mem_hull W m)
      simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hle1 hle2 ⊢
      nlinarith
    obtain ⟨s, hs0, hs1, hp_seg⟩ := poly_boundary_eq_seg W hW_lt m hp_mem hp_bd
    have ht_eq : t - polyVert W m = s • polyEdge W m + c • polyNormOut W m := by
      rw [← sub_add_sub_cancel t p (polyVert W m), huc, hp_seg, add_sub_cancel_left, add_comm]
    have hEm_pos : 0 < polyEm W m := polyEdge_dot_self_pos W hW_lt m
    have hs_eq : (polySFun W m).eval t = s := by
      rw [polySFun_eval, ht_eq, show dot2 _ (polyEdge W m) = s * polyEm W m by
        unfold polyEm polyNormOut
        simp only [dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring, mul_div_cancel_right₀ _ hEm_pos.ne']
    have hno_pos : 0 ≤ (polyNormOutFun W m).eval t := by
      rw [polyNormOutFun_eval, ht_eq, show dot2 (polyNormOut W m) _ = c * polyEm W m by
        unfold polyEm polyNormOut
        simp only [dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring]
      exact mul_nonneg hc.le hEm_pos.le
    exact ⟨.inr (.inl m), (polyRegMem_strip_iff W m t).mpr
      ⟨hno_pos, hs_eq.symm ▸ hs0, by rw [polyOneSubSFun_eval]; linarith⟩⟩
  · have hp_eq_v : p = polyVert W m := by
      have hle_m := polyNormOut_dot_sub_nonpos W hW_lt m hp_mem
      have hle_p := polyNormOut_prev_sub_vert_eq W m p ▸
        polyNormOut_dot_sub_nonpos W hW_lt (polyPrev W.gens.length m) hp_mem
      have hge0 : 0 ≤ dot2 (t - p) (p - polyVert W m) := by
        have := hvar (polyVert W m) (polyVert_mem_hull W m)
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub] at this ⊢
        linarith
      have hmul := poly_cone_dot_ident W m (t - p) (p - polyVert W m)
      have hdet_pos := polyEdge_prev_det2_pos W hK hW_lt m
      exact eq_of_sub_eq_zero_prod (eq_zero_of_det2_ne_zero_dots hdet_pos.ne'
        (by nlinarith :
          dot2 (polyNormOut W (polyPrev W.gens.length m)) (p - polyVert W m) = 0)
        (by nlinarith : dot2 (polyNormOut W m) (p - polyVert W m) = 0))
    exact ⟨.inr (.inr m), (polyRegMem_cone_iff W m t).mpr
      ⟨by rw [polyConePrevFun_eval, ← hp_eq_v]; exact h1.le,
       by rw [polyConeCurrFun_eval, ← hp_eq_v]; linarith⟩⟩

private theorem poly_reg_cover (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) (t : ℝ × ℝ) :
    ∃ reg : PolyReg W.gens.length, polyRegMem W reg t := by
  by_cases ht : t ∈ W.hull
  · obtain ⟨m, hm⟩ := poly_reg_cover_interior W hK hW_lt ht
    exact ⟨.inl m, hm⟩
  · exact poly_reg_cover_exterior W hK hW_lt ht

private theorem poly_reg_ray_boundary (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {t : ℝ × ℝ} (hto : t ≠ polyCenter) (m : Fin (2 * W.gens.length))
    (hm : polyRegMem W (.inl m) t) (hγpos : 0 < (polyGammaFun W m).eval t) :
    ∃ (s : ℝ), 0 < s ∧ s < 1 ∧ (polyGammaFun W m).eval t = 1 - s ∧
      let q := polyCenter + s⁻¹ • (t - polyCenter)
      q ∈ W.hull ∧ dot2 (polyNormOut W m) (q - polyVert W m) = 0 ∧
      ∃ cq : Fin W.gens.length → ℝ, (∀ i, 0 ≤ cq i ∧ cq i ≤ 1) ∧
        ∑ i, cq i • W.gens[i] = q ∧
        ∀ i, (polyRegFun W (.inl m) i).eval t = s * cq i + (1 - s) * (1 / 2) := by
  have hDm_pos : 0 < polyDm W m := polyNormOut_center_pos W hK hW_lt m
  obtain ⟨hα, hβ, _⟩ := (polyRegMem_tri_iff W m t).mp hm
  have hbary := poly_bary_identities W hK hW_lt m
  have hsum := hbary.2.1 t
  set s := (polyAlphaFun W m).eval t + (polyBetaFun W m).eval t
  have hs_pos : 0 < s := (add_nonneg hα hβ).lt_of_ne' fun h0 => by
    have hpt := hbary.2.2 t
    rw [show (polyAlphaFun W m).eval t = 0 by linarith,
      show (polyBetaFun W m).eval t = 0 by linarith,
      show (polyGammaFun W m).eval t = 1 by linarith, zero_smul, zero_smul, one_smul, add_zero,
      zero_add] at hpt
    exact hto hpt.symm
  let cq : Fin W.gens.length → ℝ := fun i =>
    ((polyAlphaFun W m).eval t / s) * polyVCoeff W.gens.length m i +
    ((polyBetaFun W m).eval t / s) *
      polyVCoeff W.gens.length (polyNext W.gens.length m) i
  have hcq_Icc : ∀ i, 0 ≤ cq i ∧ cq i ≤ 1 := fun i => by
    have h1 := polyVCoeff_mem_Icc W.gens.length m i
    have h2 := polyVCoeff_mem_Icc W.gens.length (polyNext W.gens.length m) i
    have ha1 : 0 ≤ (polyAlphaFun W m).eval t / s := div_nonneg hα hs_pos.le
    have hb1 : 0 ≤ (polyBetaFun W m).eval t / s := div_nonneg hβ hs_pos.le
    have hab : (polyAlphaFun W m).eval t / s + (polyBetaFun W m).eval t / s = 1 := by
      rw [← add_div, div_self hs_pos.ne']
    exact ⟨by nlinarith, by nlinarith⟩
  have hcq_sum : ∑ i, cq i • W.gens[i] = polyCenter + s⁻¹ • (t - polyCenter) := by
    have h1 : ∑ i, cq i • W.gens[i] =
        ((polyAlphaFun W m).eval t / s) • polyVert W m +
        ((polyBetaFun W m).eval t / s) •
          polyVert W (polyNext W.gens.length m) := by
      simp_rw [show ∀ i, cq i • W.gens[i] =
          ((polyAlphaFun W m).eval t / s) • (polyVCoeff W.gens.length m i • W.gens[i]) +
          ((polyBetaFun W m).eval t / s) •
            (polyVCoeff W.gens.length (polyNext W.gens.length m) i •
              W.gens[i]) from fun i => by dsimp only [cq]; rw [add_smul, smul_smul, smul_smul],
        Finset.sum_add_distrib, ← Finset.smul_sum]
      rfl
    rw [h1]
    have hpt := hbary.2.2 t
    rw [show (polyGammaFun W m).eval t = 1 - s by linarith] at hpt
    have hx := congrArg Prod.fst hpt
    have hy := congrArg Prod.snd hpt
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub] at hx hy ⊢ <;> field_simp [hs_pos.ne'] <;> linarith
  have hq_bd :
      dot2 (polyNormOut W m) ((polyCenter + s⁻¹ • (t - polyCenter)) - polyVert W m) = 0 := by
    have h1 : dot2 (polyNormOut W m) (t - polyVert W m) = -(1 - s) * polyDm W m := by
      have hge := polyGammaFun_eval W m t
      rw [show (polyGammaFun W m).eval t = 1 - s by linarith] at hge
      linarith [(eq_div_iff hDm_pos.ne').mp hge]
    rw [polyNormOut_ray_sub_vert, polyNormOut_sub_center, h1]
    field_simp [hs_pos.ne']
    ring
  refine ⟨s, hs_pos, by linarith, by linarith, hcq_sum ▸ W.sum_smul_mem_hull hcq_Icc, hq_bd,
    cq, hcq_Icc, hcq_sum, fun i => ?_⟩
  dsimp only [polyRegFun, cq]
  rw [AffineFun.linComb3_eval, show (polyGammaFun W m).eval t = 1 - s by linarith]
  field_simp [hs_pos.ne']

private theorem poly_ray_scale_not_lt (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {t : ℝ × ℝ} {m : Fin (2 * W.gens.length)} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hlt : s₁ < s₂) (hq₁ : polyCenter + s₁⁻¹ • (t - polyCenter) ∈ W.hull)
    (hq₂_bd : dot2 (polyNormOut W m) ((polyCenter + s₂⁻¹ • (t - polyCenter)) - polyVert W m) = 0) :
    False := by
  have hq₂_le := polyNormOut_dot_sub_nonpos W hW_lt m hq₁
  have hrel : dot2 (polyNormOut W m) ((polyCenter + s₁⁻¹ • (t - polyCenter)) - polyVert W m) =
      (s₂ / s₁) * dot2 (polyNormOut W m) ((polyCenter + s₂⁻¹ • (t - polyCenter)) - polyVert W m) +
      (s₂ / s₁ - 1) * polyDm W m := by
    rw [polyNormOut_ray_sub_vert, polyNormOut_ray_sub_vert]
    field_simp [hs₁.ne', hs₂.ne']; ring
  have hDm_pos : 0 < polyDm W m := polyNormOut_center_pos W hK hW_lt m
  rw [hrel, hq₂_bd, mul_zero, zero_add] at hq₂_le
  nlinarith [(one_lt_div hs₁).mpr hlt]

private theorem poly_reg_boundary_or_tri (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (reg : PolyReg W.gens.length) (t : ℝ × ℝ) (hmem : polyRegMem W reg t) :
    (∃ m, dot2 (polyNormOut W m) (W.euclidProj t - polyVert W m) = 0) ∨
    (∃ m, reg = .inl m ∧ 0 < (polyGammaFun W m).eval t) := by
  rcases reg with m | m | m
  · obtain ⟨_, _, hγ⟩ := (polyRegMem_tri_iff W m t).mp hmem
    rcases hγ.eq_or_lt with h0 | hpos
    · left
      refine ⟨m, ?_⟩
      have hpt := poly_reg_tri_sum W hK hW_lt m t
      have hmem_t : t ∈ W.hull :=
        hpt ▸ W.sum_smul_mem_hull (poly_reg_sound W hK hW_lt (.inl m) t hmem).1
      rw [W.euclidProj_eq_self_of_mem hmem_t]
      rw [polyGammaFun_eval] at h0
      have hDm_ne : polyDm W m ≠ 0 := (polyNormOut_center_pos W hK hW_lt m).ne'
      linarith [(div_eq_zero_iff.mp h0.symm).resolve_right hDm_ne]
    · exact Or.inr ⟨m, rfl, hpos⟩
  · left; refine ⟨m, ?_⟩
    rw [← (poly_reg_sound W hK hW_lt (.inr (.inl m)) t hmem).2, poly_reg_strip_sum W m t]
    unfold polyNormOut
    simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  · left; refine ⟨m, ?_⟩
    rw [← (poly_reg_sound W hK hW_lt (.inr (.inr m)) t hmem).2,
      show ∑ j, (polyRegFun W (.inr (.inr m)) j).eval t • W.gens[j] = polyVert W m from
        Finset.sum_congr rfl fun _ _ => by simp only [polyRegFun, AffineFun.const, AffineFun.eval,
          zero_mul, add_zero, zero_add], sub_self]
    simp only [dot2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]

private theorem poly_reg_agree (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (reg₁ reg₂ : PolyReg W.gens.length) (t : ℝ × ℝ)
    (h1 : polyRegMem W reg₁ t) (h2 : polyRegMem W reg₂ t) (i : Fin W.gens.length) :
    (polyRegFun W reg₁ i).eval t = (polyRegFun W reg₂ i).eval t := by
  have hs1 := poly_reg_sound W hK hW_lt reg₁ t h1
  have hs2 := poly_reg_sound W hK hW_lt reg₂ t h2
  rcases poly_reg_boundary_or_tri W hK hW_lt reg₁ t h1 with ⟨m, hmbd⟩ | ⟨m₁, rfl, hγ₁⟩
  · exact (congrFun (poly_boundary_coeff_unique W hW_lt m hs1.1 hs2.1 (hs1.2.symm ▸ hmbd)
      (hs2.2.trans hs1.2.symm)) i).symm
  · rcases poly_reg_boundary_or_tri W hK hW_lt reg₂ t h2 with ⟨m, hmbd⟩ | ⟨m₂, rfl, hγ₂⟩
    · exact congrFun (poly_boundary_coeff_unique W hW_lt m hs2.1 hs1.1 (hs2.2.symm ▸ hmbd)
        (hs1.2.trans hs2.2.symm)) i
    · by_cases hto : t = polyCenter
      · subst hto
        obtain ⟨h1a, h1b, h1g⟩ := polyCenter_bary W hK hW_lt m₁
        obtain ⟨h2a, h2b, h2g⟩ := polyCenter_bary W hK hW_lt m₂
        simp [polyRegFun, AffineFun.linComb3_eval, h1a, h1b, h1g, h2a, h2b, h2g]
      · obtain ⟨s₁, hs₁0, _, _, hq₁_hull, hq₁_bd, cq₁, hcq₁_Icc, hcq₁_sum, hval₁⟩ :=
          poly_reg_ray_boundary W hK hW_lt hto m₁ h1 hγ₁
        obtain ⟨s₂, hs₂0, _, _, hq₂_hull, hq₂_bd, cq₂, hcq₂_Icc, hcq₂_sum, hval₂⟩ :=
          poly_reg_ray_boundary W hK hW_lt hto m₂ h2 hγ₂
        obtain rfl : s₁ = s₂ := le_antisymm
          (not_lt.mp fun hgt => poly_ray_scale_not_lt W hK hW_lt hs₂0 hs₁0 hgt hq₂_hull hq₁_bd)
          (not_lt.mp fun hlt => poly_ray_scale_not_lt W hK hW_lt hs₁0 hs₂0 hlt hq₁_hull hq₂_bd)
        rw [hval₁ i, hval₂ i, poly_boundary_coeff_unique W hW_lt m₁ hcq₁_Icc hcq₂_Icc
          (hcq₁_sum.symm ▸ hq₁_bd) (hcq₂_sum.trans hcq₁_sum.symm)]

private def polyAllRegs (K : ℕ) : List (PolyReg K) :=
  (List.finRange (2 * K)).map Sum.inl ++
  (List.finRange (2 * K)).map (Sum.inr ∘ Sum.inl) ++
  (List.finRange (2 * K)).map (Sum.inr ∘ Sum.inr)

private theorem mem_polyAllRegs {K : ℕ} (reg : PolyReg K) : reg ∈ polyAllRegs K := by
  rcases reg with m | m | m
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)

private theorem exists_piecewiseAffine_lorenzProj_one (W : LorenzPolygon)
    (hK1 : W.gens.length = 1) :
    ∃ (lam : Fin W.gens.length → (ℝ × ℝ) → ℝ)
      (m : ℕ) (hps : Fin m → List AffineHalfplane)
      (a b c : Fin m → Fin W.gens.length → ℝ),
      m ≤ 6 * W.gens.length ∧
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • W.gens[j] = W.euclidProj t) ∧
      (∀ r : Fin m, (hps r).length ≤ 3) ∧
      (∀ t, ∃ r : Fin m, ∀ h ∈ hps r, h.mem t) ∧
      (∀ r : Fin m, ∀ t, (∀ h ∈ hps r, h.mem t) →
        ∀ j, lam j t = a r j * t.1 + b r j * t.2 + c r j) := by
  have hj0 : Fin W.gens.length := ⟨0, W.one_le_gens_length⟩
  have hsingle (f : Fin W.gens.length → ℝ × ℝ) : ∑ i, f i = f hj0 :=
    Finset.sum_eq_single hj0 (fun i _ hi => absurd (Fin.ext (by omega)) hi)
      (fun h => absurd (Finset.mem_univ _) h)
  have hW : W.gens[hj0] = (1, 1) := (hsingle _).symm.trans W.sum_fin_gens
  have hsum (c : Fin W.gens.length → ℝ) : ∑ i, c i • W.gens[i] = (c hj0, c hj0) := by
    rw [hsingle, hW, Prod.smul_mk, smul_eq_mul, mul_one]
  let lam : Fin W.gens.length → (ℝ × ℝ) → ℝ := fun _ t => min 1 (max 0 ((t.1 + t.2) / 2))
  let hps : Fin 3 → List AffineHalfplane := fun r =>
    if r.val = 0 then [⟨-1, -1, 0⟩] else if r.val = 1 then [⟨1, 1, 0⟩, ⟨-1, -1, 2⟩]
    else [⟨1, 1, -2⟩]
  have hIcc (j t) : 0 ≤ lam j t ∧ lam j t ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  refine ⟨lam, 3, hps, fun r _ => if r.val = 1 then 1 / 2 else 0,
    fun r _ => if r.val = 1 then 1 / 2 else 0, fun r _ => if r.val = 2 then 1 else 0,
    by omega, hIcc, fun t => ?_, fun r => by fin_cases r <;> decide, fun t => ?_,
    fun r t ht _ => ?_⟩
  · refine (W.euclidProj_eq_of_dot2_le (W.sum_smul_mem_hull (fun i => hIcc i t))
      fun _ ⟨d, hd, hde⟩ => ?_).symm
    rw [hde, hsum, hsum]
    simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, lam]
    rcases min_cases 1 (max 0 ((t.1 + t.2) / 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases max_cases 0 ((t.1 + t.2) / 2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      nlinarith [(hd hj0).1, (hd hj0).2]
  · rcases le_total (t.1 + t.2) 0 with h0 | h0
    · exact ⟨0, fun _ h => (List.mem_singleton.mp h).symm ▸
        (by linarith : 0 ≤ -1 * t.1 + -1 * t.2 + 0)⟩
    · rcases le_total (t.1 + t.2) 2 with h2 | h2
      · exact ⟨1, fun _ h => (List.mem_cons.mp h).elim
          (fun h1 => h1.symm ▸ (by linarith : 0 ≤ 1 * t.1 + 1 * t.2 + 0))
          (fun h2' => (List.mem_singleton.mp h2').symm ▸
            (by linarith : 0 ≤ -1 * t.1 + -1 * t.2 + 2))⟩
      · exact ⟨2, fun _ h => (List.mem_singleton.mp h).symm ▸
          (by linarith : 0 ≤ 1 * t.1 + 1 * t.2 + -2)⟩
  · fin_cases r <;>
      simp only [hps, lam, zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, AffineHalfplane.mem] at ht ⊢ <;>
      rcases min_cases 1 (max 0 ((t.1 + t.2) / 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases max_cases 0 ((t.1 + t.2) / 2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith

private theorem exists_piecewiseAffine_lorenzProj_strict (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) :
    ∃ (lam : Fin W.gens.length → (ℝ × ℝ) → ℝ)
      (m : ℕ) (hps : Fin m → List AffineHalfplane)
      (a b c : Fin m → Fin W.gens.length → ℝ),
      m ≤ 6 * W.gens.length ∧
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • W.gens[j] = W.euclidProj t) ∧
      (∀ r : Fin m, (hps r).length ≤ 3) ∧
      (∀ t, ∃ r : Fin m, ∀ h ∈ hps r, h.mem t) ∧
      (∀ r : Fin m, ∀ t, (∀ h ∈ hps r, h.mem t) →
        ∀ j, lam j t = a r j * t.1 + b r j * t.2 + c r j) := by
  by_cases hK1 : W.gens.length = 1
  · exact exists_piecewiseAffine_lorenzProj_one W hK1
  have hK2 : 2 ≤ W.gens.length := lt_of_le_of_ne W.one_le_gens_length (Ne.symm hK1)
  have hcover := poly_reg_cover W hK2 hW_lt
  have hsound := fun t => poly_reg_sound W hK2 hW_lt _ t (Classical.choose_spec (hcover t))
  let regs := polyAllRegs W.gens.length
  refine ⟨fun i t => (polyRegFun W (Classical.choose (hcover t)) i).eval t,
    regs.length, fun r => polyRegHps W regs[r],
    fun r i => (polyRegFun W regs[r] i).a, fun r i => (polyRegFun W regs[r] i).b,
    fun r i => (polyRegFun W regs[r] i).c,
    by simp only [regs, polyAllRegs, List.length_append, List.length_map, List.length_finRange]
       omega,
    fun i t => (hsound t).1 i, fun t => (hsound t).2,
    fun r => by rcases h : regs[r] with _ | _ | _ <;> simp [polyRegHps, h],
    fun t =>
      let ⟨idx, hidx, hget⟩ :=
        List.mem_iff_getElem.mp (mem_polyAllRegs (Classical.choose (hcover t)))
      ⟨⟨idx, hidx⟩, by simpa only [polyRegMem, regs, Fin.getElem_fin, hget] using
        Classical.choose_spec (hcover t)⟩,
    fun r t ht i => poly_reg_agree W hK2 hW_lt _ regs[r] t (Classical.choose_spec (hcover t)) ht i⟩

/-- Piecewise-affine Euclidean projection coefficients (motivated by [SteinbergerZhang2026],
Section 5, Lemma 4, pp. 4–5): for every probability Lorenz polygon `L`, there exist coefficient
functions `lam : Fin L.gens.length → ℝ² → [0, 1]` representing `L.euclidProj` and a single
threshold-independent cover of `ℝ²` by `m ≤ 6 * L.gens.length` regions, each defined by at most `3`
affine half-plane inequalities, such that on every region `r : Fin m` each coefficient `lam j`
equals the affine function `t ↦ a r j * t.1 + b r j * t.2 + c r j`. -/
theorem exists_piecewiseAffine_lorenzProj (L : LorenzPolygon) :
    ∃ (lam : Fin L.gens.length → (ℝ × ℝ) → ℝ)
      (m : ℕ) (hps : Fin m → List AffineHalfplane)
      (a b c : Fin m → Fin L.gens.length → ℝ),
      m ≤ 6 * L.gens.length ∧
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • L.gens[j] = L.euclidProj t) ∧
      (∀ r : Fin m, (hps r).length ≤ 3) ∧
      (∀ t, ∃ r : Fin m, ∀ h ∈ hps r, h.mem t) ∧
      (∀ r : Fin m, ∀ t, (∀ h ∈ hps r, h.mem t) →
        ∀ j, lam j t = a r j * t.1 + b r j * t.2 + c r j) := by
  classical
  obtain ⟨W, cls, hW_len, hW_hull, _, hW_lt, hcls_none, hcls_sum⟩ :=
    exists_strictSlope_equiv_lorenzPolygon L
  obtain ⟨μ, m, hps, aW, bW, cW, hm_le, hμ_Icc, hμ_proj, hhps_le, hcover, haff⟩ :=
    exists_piecewiseAffine_lorenzProj_strict W hW_lt
  let lam : Fin L.gens.length → (ℝ × ℝ) → ℝ := fun j t => (cls j).elim 0 (fun k => μ k t)
  refine ⟨lam, m, hps, fun r j => (cls j).elim 0 (aW r), fun r j => (cls j).elim 0 (bW r),
    fun r j => (cls j).elim 0 (cW r), hm_le.trans (by omega),
    fun j t => by cases h : cls j <;> simp [lam, h, hμ_Icc], fun t => ?_, hhps_le, hcover,
    fun r t ht j => by cases h : cls j <;> simp [lam, h, haff r t ht]⟩
  rw [← (L.euclidProj_eq_of_isMin (hW_hull ▸ W.euclidProj_mem t) fun r hr =>
    W.euclidProj_isMin t r (hW_hull.symm ▸ hr)).symm, ← hμ_proj t]
  simp_rw [← hcls_sum, Finset.smul_sum, smul_ite, Prod.mk_zero_zero, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : cls j <;> simp [lam, h, hcls_none]

/-- Superlevel-set `RegionHalfplaneRep` corollary for any piecewise-affine function on a finite
half-plane cover `hps : Fin m → List AffineHalfplane` of `ℝ²`: appending the threshold half-plane
`0 ≤ a r * t.1 + b r * t.2 + (c r - u)` to each region `hps r` represents `{t | u ≤ f t}` with
`m` regions of `(hps r).length + 1` half-planes. -/
theorem exists_regionHalfplaneRep_superlevel_of_piecewiseAffine {m : ℕ}
    (hps : Fin m → List AffineHalfplane) (a b c : Fin m → ℝ) (f : ℝ × ℝ → ℝ)
    (hcover : ∀ t, ∃ r : Fin m, ∀ h ∈ hps r, h.mem t)
    (haff : ∀ r : Fin m, ∀ t, (∀ h ∈ hps r, h.mem t) → f t = a r * t.1 + b r * t.2 + c r)
    (u : ℝ) :
    ∃ rep : RegionHalfplaneRep,
      rep.regions.length = m ∧
      (∀ hs ∈ rep.regions, ∃ r : Fin m, hs.length = (hps r).length + 1) ∧
      ∀ t, u ≤ f t ↔ rep.mem t := by
  refine ⟨⟨(List.finRange m).map fun r => hps r ++ [⟨a r, b r, c r - u⟩]⟩,
    by simp only [List.length_map, List.length_finRange],
    fun hs hhs => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hhs
      exact ⟨r, by simp only [List.length_append, List.length_singleton]⟩,
    fun t => ?_⟩
  constructor
  · intro hu
    obtain ⟨r, hr⟩ := hcover t
    refine ⟨hps r ++ [⟨a r, b r, c r - u⟩],
      List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, fun h hh => ?_⟩
    rcases List.mem_append.mp hh with h1 | h2
    · exact hr h h1
    · rw [List.mem_singleton.mp h2]
      dsimp only [AffineHalfplane.mem]
      linarith [haff r t hr]
  · rintro ⟨hs, hhs, ht⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hhs
    have hr : ∀ h ∈ hps r, h.mem t := fun h hh => ht h (List.mem_append_left _ hh)
    have hthr : (⟨a r, b r, c r - u⟩ : AffineHalfplane).mem t :=
      ht _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    dsimp only [AffineHalfplane.mem] at hthr
    linarith [haff r t hr]

/-- Superlevel-set corollary of `exists_piecewiseAffine_lorenzProj` (motivated by
[SteinbergerZhang2026], Section 5, Lemma 4, pp. 4–5): every threshold set `{t | u ≤ lam j t}` of
the piecewise-affine projection coefficients is a `RegionHalfplaneRep` with at most
`6 * L.gens.length` regions, each defined by at most `4` affine half-plane inequalities. -/
theorem exists_lorenzProj_halfplane_superlevel (L : LorenzPolygon) :
    ∃ lam : Fin L.gens.length → (ℝ × ℝ) → ℝ,
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • L.gens[j] = L.euclidProj t) ∧
      ∀ j (u : ℝ), ∃ rep : RegionHalfplaneRep,
        rep.regions.length ≤ 6 * L.gens.length ∧
        (∀ hs ∈ rep.regions, hs.length ≤ 4) ∧
        ∀ t, u ≤ lam j t ↔ rep.mem t := by
  obtain ⟨lam, m, hps, a, b, c, hm_le, hIcc, hproj, hhps_le, hcover, haff⟩ :=
    exists_piecewiseAffine_lorenzProj L
  refine ⟨lam, hIcc, hproj, fun j u => ?_⟩
  obtain ⟨rep, hlen, h4, hiff⟩ :=
    exists_regionHalfplaneRep_superlevel_of_piecewiseAffine hps
      (fun r => a r j) (fun r => b r j) (fun r => c r j) (lam j)
      hcover (fun r t ht => haff r t ht j) u
  refine ⟨rep, hlen ▸ hm_le, fun hs hhs => ?_, hiff⟩
  obtain ⟨r, hr⟩ := h4 hs hhs
  have := hhps_le r
  omega

/-- Positive witness: `exists_piecewiseAffine_lorenzProj` returns a `u`-independent finite cover of
`ℝ²` by at most `6 * L.gens.length` regions of at most `3` half-planes with exact per-region affine
formulas for `lam`, and `exists_lorenzProj_halfplane_superlevel` derives the `≤ 4`-half-plane
superlevel sets. -/
private example :
    let boxPoly : LorenzPolygon :=
      { gens := [(1, 0), (0, 1)]
        nonneg := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> constructor <;> norm_num
        sum_eq := by ext <;> simp }
    (∃ (lam : Fin boxPoly.gens.length → (ℝ × ℝ) → ℝ)
      (m : ℕ) (hps : Fin m → List AffineHalfplane) (a b c : Fin m → Fin boxPoly.gens.length → ℝ),
      m ≤ 12 ∧ (∀ r, (hps r).length ≤ 3) ∧
      (∀ t, ∃ r, ∀ h ∈ hps r, h.mem t) ∧
      (∀ r t, (∀ h ∈ hps r, h.mem t) → ∀ j, lam j t = a r j * t.1 + b r j * t.2 + c r j) ∧
      ∃ rep : RegionHalfplaneRep,
        rep.regions.length ≤ 12 ∧ (∀ hs ∈ rep.regions, hs.length ≤ 4) ∧
        ∀ t, (1 / 2 : ℝ) ≤ lam ⟨0, by decide⟩ t ↔ rep.mem t) ∧
    (∃ lam : Fin LorenzPolygon.one.gens.length → (ℝ × ℝ) → ℝ,
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • LorenzPolygon.one.gens[j] = LorenzPolygon.one.euclidProj t) ∧
      ∃ rep : RegionHalfplaneRep,
        rep.regions.length ≤ 6 ∧ (∀ hs ∈ rep.regions, hs.length ≤ 4) ∧
        ∀ t, (1 / 3 : ℝ) ≤ lam ⟨0, by decide⟩ t ↔ rep.mem t) := by
  intro boxPoly
  obtain ⟨lam₁, m₁, hps₁, a₁, b₁, c₁, hm₁, _, _, hhps₁, hcov₁, haff₁⟩ :=
    exists_piecewiseAffine_lorenzProj boxPoly
  obtain ⟨rep₁, hlen₁, h4₁, hiff₁⟩ :=
    exists_regionHalfplaneRep_superlevel_of_piecewiseAffine hps₁
      (fun r => a₁ r ⟨0, by decide⟩) (fun r => b₁ r ⟨0, by decide⟩)
      (fun r => c₁ r ⟨0, by decide⟩) (lam₁ ⟨0, by decide⟩)
      hcov₁ (fun r t ht => haff₁ r t ht ⟨0, by decide⟩) (1 / 2)
  obtain ⟨lam₂, hIcc₂, hproj₂, hrep₂⟩ := exists_lorenzProj_halfplane_superlevel LorenzPolygon.one
  obtain ⟨rep₂, hlen₂, h4₂, hiff₂⟩ := hrep₂ ⟨0, by decide⟩ (1 / 3)
  exact ⟨⟨lam₁, m₁, hps₁, a₁, b₁, c₁, hm₁, hhps₁, hcov₁, haff₁, rep₁, hlen₁ ▸ hm₁,
      fun hs hhs => by
        obtain ⟨r, hr⟩ := h4₁ hs hhs
        have := hhps₁ r
        omega,
      hiff₁⟩,
    ⟨lam₂, hIcc₂, hproj₂, rep₂, hlen₂, h4₂, hiff₂⟩⟩

/-- Negative witness: the quadratic projection coefficient
`t ↦ (min 1 (max 0 ((t.1 + t.2) / 2))) ^ 2` admits a `1`-region, `1`-half-plane
`RegionHalfplaneRep` for every superlevel set `{t | u ≤ f t}`, yet cannot agree with affine
functions on any finite cover of `ℝ²`. -/
private example :
    let f : ℝ × ℝ → ℝ := fun t => (min 1 (max 0 ((t.1 + t.2) / 2))) ^ 2
    ¬ ∃ (m : ℕ) (hps : Fin m → List AffineHalfplane) (a b c : Fin m → ℝ),
      (∀ t, ∃ r : Fin m, ∀ h ∈ hps r, h.mem t) ∧
      (∀ r : Fin m, ∀ t, (∀ h ∈ hps r, h.mem t) → f t = a r * t.1 + b r * t.2 + c r) := by
  classical
  intro f
  rintro ⟨m, hps, a, b, c, hcover, haff⟩
  let x : Fin (2 * m + 1) → ℝ := fun k => ((k.val + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)
  let reg : Fin (2 * m + 1) → Fin m := fun k => Classical.choose (hcover (x k, x k))
  have hreg_mem : ∀ k, ∀ h ∈ hps (reg k), h.mem (x k, x k) :=
    fun k => Classical.choose_spec (hcover (x k, x k))
  have hsum : ∑ r : Fin m, (Finset.univ.filter fun k : Fin (2 * m + 1) => reg k = r).card =
      2 * m + 1 := by
    rw [← Finset.card_biUnion]
    · convert Finset.card_univ (α := Fin (2 * m + 1))
      · ext k
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, exists_eq']
      · exact (Fintype.card_fin _).symm
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hex_r : ∃ r : Fin m,
      3 ≤ (Finset.univ.filter fun k : Fin (2 * m + 1) => reg k = r).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ r : Fin m, (Finset.univ.filter fun k : Fin (2 * m + 1) => reg k = r).card ≤
        ∑ _r : Fin m, 2 := Finset.sum_le_sum fun r _ => Nat.lt_succ_iff.mp (hall r)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨r, hr3⟩ := hex_r
  obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega :
      2 < (Finset.univ.filter fun k : Fin (2 * m + 1) => reg k = r).card)
  have hx_sq : ∀ k : Fin (2 * m + 1), reg k = r →
      (x k) ^ 2 = (a r + b r) * x k + c r := fun k hk => by
    have hden : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by positivity
    have hx0 : 0 ≤ x k := div_nonneg (Nat.cast_nonneg _) hden.le
    have hx1 : x k ≤ 1 := (div_le_one hden).mpr (Nat.cast_le.mpr (by omega))
    have hmid : ((x k, x k).1 + (x k, x k).2) / 2 = x k := by ring
    have hf : f (x k, x k) = (x k) ^ 2 := by
      simp only [f, hmid, max_eq_right hx0, min_eq_right hx1]
    have ha := haff r (x k, x k) (hk ▸ hreg_mem k)
    linarith
  have h1 := hx_sq k₁ (Finset.mem_filter.mp hk₁).2
  have h2 := hx_sq k₂ (Finset.mem_filter.mp hk₂).2
  have h3 := hx_sq k₃ (Finset.mem_filter.mp hk₃).2
  have hx_inj : Function.Injective x := fun i j hij => by
    have hden : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnum : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) :=
      (div_left_inj₀ hden).mp hij
    have hnat : i.val + 1 = j.val + 1 := Nat.cast_injective hnum
    exact Fin.ext (by omega)
  have hne12 : x k₁ - x k₂ ≠ 0 := sub_ne_zero.mpr fun h => h12 (hx_inj h)
  have hne13 : x k₁ - x k₃ ≠ 0 := sub_ne_zero.mpr fun h => h13 (hx_inj h)
  have hne23 : x k₂ - x k₃ ≠ 0 := sub_ne_zero.mpr fun h => h23 (hx_inj h)
  have heq12 : x k₁ + x k₂ = a r + b r := by
    have hfac : (x k₁ - x k₂) * (x k₁ + x k₂ - (a r + b r)) = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left hne12]
  have heq13 : x k₁ + x k₃ = a r + b r := by
    have hfac : (x k₁ - x k₃) * (x k₁ + x k₃ - (a r + b r)) = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left hne13]
  exact hne23 (by linarith)

end Cslib.Analysis.Convex.LorenzHull
