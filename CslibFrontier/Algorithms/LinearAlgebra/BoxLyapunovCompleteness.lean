/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.BoxGainCertificate
public import CslibFrontier.Foundations.Analysis.ODE.Hurwitz

/-!
# Completeness of box certificates under subdivision

`Cslib.LinearAlgebra.BoxLyapunovCert` certifies stability for a box of constant gains, and may not
exist for a box in which every gain vector gives a stable system. Here it is shown that subdivision
suffices: for a rational system with `m` gains and a rational box, some tree of sub-boxes carries
accepted certificates **exactly when** at every real gain vector of the box the algebraic loop is
solvable and the closed loop is Hurwitz
(`Cslib.LinearAlgebra.BoxLyapunovCert.exists_boxTree_check_iff`). The solvability is a hypothesis of
its own: stability is a statement about the closed loop, which exists only where the loop is
solvable.

## The argument

At one gain vector `h`, let `P` solve `A_clᵀ P + P A_cl = -1` for the closed loop, and take `l = 0`
and a large common multiplier `τ`. The decay form is then negative definite for the range that
consists of `h` alone: along `w = h z` it is `-‖x‖²`, and off it the multiplier term dominates. The
inequality is strict, so on the unit sphere it persists for nearby `P`, `τ` and ranges; so there
are rational `P` and `τ` that serve every small enough range around `h`, whether or not `h` is
rational. A Lebesgue number of the box makes "small enough" uniform. The checker's own conditions
are then met: for `l = 0` it asks nothing about feedthrough, and rational strict inequalities have
exact rational `LDLᵀ` witnesses (`Cslib.LinearAlgebra.BoxLyapunovCert.exists_check`). No
recentring is needed, since the decay form is stated for ranges `[a, b]` that need not contain `0`.

## What it does not give

There is **no bound on the number of sub-boxes**. As background, deciding stability for unknown
constant gains is NP-hard ([Boyd, El Ghaoui, Feron and
Balakrishnan][BoydElGhaouiFeronBalakrishnan1994], Notes and References of Chapter 8, p. 128, for
the system (8.16), p. 124); this alone says nothing about the number of sub-boxes. The certificates
that the proof provides have `l = 0`, a Lyapunov function that does not depend on the gains within
a leaf; the terms `l` make larger leaves possible, which the statement does not express. Nothing is
computed.

## Main results

* `Cslib.ForMathlib.ParametricLoop.exists_isLyapunov_of_isHurwitz`: the certificate conditions can
  be met at one stable gain vector.
* `Cslib.ForMathlib.ParametricLoop.exists_rat_isLyapunov_of_isCompact`: one radius for a compact set
  of stable gain vectors.
* `Cslib.ForMathlib.ParametricLoop.IsLyapunov.isExponentiallyStable`: the closed loop is
  exponentially stable at every gain vector of a certified box.
* `Cslib.LinearAlgebra.BoxLyapunovCert.exists_boxTree_check_iff`: soundness and completeness of
  subdivided certificates.

## References

* [S. Boyd, L. El Ghaoui, E. Feron and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*][BoydElGhaouiFeronBalakrishnan1994].
-/

public section

open Set Matrix Filter Topology Mathlib.Tactic.Matrix
open Cslib.ForMathlib (ParametricLoop)
open Cslib.ForMathlib.Matrix (IsHurwitz)

namespace Cslib.ForMathlib.ParametricLoop

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  {L : ParametricLoop n m} {h : m → ℝ}

/-- **At one stable gain vector the certificate conditions can be met**, for the range that consists
of that vector: with the Lyapunov matrix of the closed loop, `l = 0` and one large multiplier. -/
theorem exists_isLyapunov_of_isHurwitz (hu : IsUnit (1 - diagonal h * L.signal.D))
    (hA : IsHurwitz (L.closedLoop h hu).A) :
    ∃ (P : Matrix n n ℝ) (τ : ℝ), 0 ≤ τ ∧ L.IsLyapunov h h P 0 fun _ => τ := by
  obtain ⟨P, ⟨hP, hlyap⟩, -⟩ := hA.existsUnique_posDef_lyapunov_eq PosDef.one
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  set N := (1 - diagonal h * L.signal.D)⁻¹ with hN
  set Acl := (L.closedLoop h hu).A with hAcl
  -- `P x` paired with the input matrix of the defect `u = w - h z`
  obtain ⟨K, hK, hKle⟩ := (Pᵀ * (L.B * N)).exists_pos_forall_div_le_norm
  have hPt : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.1
  refine ⟨P, 2 * K ^ 2 + 1, by positivity, hPt, fun _ => by positivity, by simp, fun x hx => ?_,
    fun x w hxw => ?_⟩
  · simpa [energyForm, storageBound, dotProduct_comm] using hP.dotProduct_mulVec_pos hx
  set u := w - diagonal h *ᵥ (L.signal.C *ᵥ x + L.signal.D *ᵥ w) with hu'
  have hw : w = N *ᵥ (diagonal h *ᵥ (L.signal.C *ᵥ x)) + N *ᵥ u := by
    have h1 : (1 - diagonal h * L.signal.D) *ᵥ w = diagonal h *ᵥ (L.signal.C *ᵥ x) + u := by
      rw [hu', sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add]
      abel
    rw [← mulVec_add, ← h1, mulVec_mulVec, hN, nonsing_inv_mul _ hdet, one_mulVec]
  have hr : L.A *ᵥ x + L.B *ᵥ w = Acl *ᵥ x + (L.B * N) *ᵥ u := by
    conv_lhs => rw [hw]
    simp only [hAcl, closedLoop, LTISystem.closeLoop, add_mulVec, mulVec_add, mulVec_mulVec,
      Matrix.mul_assoc, ← add_assoc]
    rfl
  have hform : L.decayForm h h P 0 (fun _ => 2 * K ^ 2 + 1) x w =
      2 * (P *ᵥ x ⬝ᵥ (Acl *ᵥ x + (L.B * N) *ᵥ u)) - (2 * K ^ 2 + 1) * (u ⬝ᵥ u) := by
    rw [decayForm, hr]
    simp only [Pi.zero_apply, mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib, dotProduct,
      ← Finset.mul_sum, hu', Pi.sub_apply, mulVec_diagonal]
    ring
  have hq : 2 * (P *ᵥ x ⬝ᵥ Acl *ᵥ x) = -(x ⬝ᵥ x) := by
    have h1 := congrArg (fun M => x ⬝ᵥ M *ᵥ x) hlyap
    simp only [add_mulVec, dotProduct_add, neg_mulVec, one_mulVec, dotProduct_neg,
      ← mulVec_mulVec] at h1
    have h2 : x ⬝ᵥ Aclᵀ *ᵥ (P *ᵥ x) = P *ᵥ x ⬝ᵥ Acl *ᵥ x := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    have h3 : x ⬝ᵥ P *ᵥ (Acl *ᵥ x) = P *ᵥ x ⬝ᵥ Acl *ᵥ x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hPt]
    linarith
  set y := (Pᵀ * (L.B * N)) *ᵥ u with hy
  have hxy : P *ᵥ x ⬝ᵥ (L.B * N) *ᵥ u = x ⬝ᵥ y := by
    rw [hy, ← mulVec_mulVec u Pᵀ (L.B * N), dotProduct_mulVec x, vecMul_transpose]
  have hyu : y ⬝ᵥ y ≤ K ^ 2 * (u ⬝ᵥ u) := by
    have h1 := (div_le_iff₀ hK).1 (hKle u _ le_rfl)
    rw [← norm_toLp_sq, ← norm_toLp_sq, ← mul_pow, mul_comm K]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq : 0 ≤ (x - (2 : ℝ) • y) ⬝ᵥ (x - (2 : ℝ) • y) := by
    simpa using dotProduct_star_self_nonneg (x - (2 : ℝ) • y)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y x] at hsq
  have hx0 : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  have hu0 : 0 ≤ u ⬝ᵥ u := by simpa using dotProduct_star_self_nonneg u
  rw [hform, dotProduct_add, hxy, mul_add, hq]
  by_contra! hneg
  have hx : x ⬝ᵥ x = 0 := by nlinarith
  have hux : u ⬝ᵥ u = 0 := by nlinarith
  rw [dotProduct_self_eq_zero] at hx hux
  rw [hx, hux] at hw
  simp only [mulVec_zero, add_zero] at hw
  exact hxw.elim (· hx) (· hw)

/-- A function that is homogeneous of degree two and negative on the unit sphere is negative off
`0`. -/
private theorem neg_of_forall_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ∀ (c : ℝ) u, f (c • u) = c ^ 2 * f u)
    (h : ∀ u ∈ Metric.sphere (0 : E) 1, f u < 0) {u : E} (hu : u ≠ 0) : f u < 0 := by
  have h1 := h (‖u‖⁻¹ • u) (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hu))
  rw [hf] at h1
  have : 0 < ‖u‖ := norm_pos_iff.2 hu
  exact (pos_iff_neg_of_mul_neg h1).1 (by positivity)

/-- **Near one stable gain, one rational Lyapunov matrix with one multiplier serves every small
range.** -/
private theorem exists_rat_isLyapunov (hu : IsUnit (1 - diagonal h * L.signal.D))
    (hA : IsHurwitz (L.closedLoop h hu).A) :
    ∃ (P : Matrix n n ℚ) (τ : ℚ), ∀ᶠ q : (m → ℝ) × (m → ℝ) in 𝓝 (h, h),
      L.IsLyapunov q.1 q.2 (P.map (↑)) 0 fun _ => (τ : ℝ) := by
  obtain ⟨P, τ, hτ, H⟩ := exists_isLyapunov_of_isHurwitz hu hA
  -- the strict inequalities persist near `P`, `τ` and the point range, on the unit spheres
  have hdecay : ∀ᶠ q : ((Matrix n n ℝ) × ℝ) × ((m → ℝ) × (m → ℝ)) in 𝓝 ((P, τ), (h, h)),
      ∀ y ∈ Metric.sphere (0 : (n → ℝ) × (m → ℝ)) 1,
        L.decayForm q.2.1 q.2.2 q.1.1 0 (fun _ => q.1.2) y.1 y.2 < 0 := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun y hy => ?_
    have hc : Continuous fun z : (((Matrix n n ℝ) × ℝ) × ((m → ℝ) × (m → ℝ))) ×
        ((n → ℝ) × (m → ℝ)) =>
        L.decayForm z.1.2.1 z.1.2.2 z.1.1.1 0 (fun _ => z.1.1.2) z.2.1 z.2.2 := by
      simp only [decayForm, Pi.zero_apply, mul_zero, zero_mul, zero_sub]
      fun_prop
    refine (hc.continuousAt (x := (((P, τ), (h, h)), y))).eventually_lt continuousAt_const
      (H.decay _ _ ?_)
    by_contra! h0
    simp [show y = 0 from Prod.ext h0.1 h0.2] at hy
  have henergy : ∀ᶠ R : Matrix n n ℝ in 𝓝 P,
      ∀ x ∈ Metric.sphere (0 : n → ℝ) 1, -(R *ᵥ x ⬝ᵥ x) < 0 := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : Continuous fun z : Matrix n n ℝ × (n → ℝ) => -(z.1 *ᵥ z.2 ⬝ᵥ z.2) := by fun_prop
    refine (hc.continuousAt (x := (P, x))).eventually_lt continuousAt_const ?_
    simpa [energyForm, storageBound] using H.energy x (by rintro rfl; simp at hx)
  -- a rational matrix near `P`, made symmetric, and a rational multiplier near `τ`
  let σ : Matrix n n ℝ × ℝ → Matrix n n ℝ × ℝ := fun R => ((2⁻¹ : ℝ) • (R.1 + R.1ᵀ), |R.2|)
  have hσ : Tendsto σ (𝓝 (P, τ)) (𝓝 (P, τ)) := by
    have hc : Continuous σ := by fun_prop
    have h0 : σ (P, τ) = (P, τ) :=
      Prod.ext (by simp [σ, H.symm, ← two_smul ℝ P, smul_smul]) (abs_of_nonneg hτ)
    simpa only [h0] using hc.tendsto (P, τ)
  have hd : DenseRange (Prod.map (fun R : Matrix n n ℚ => R.map ((↑) : ℚ → ℝ)) ((↑) : ℚ → ℝ)) :=
    (DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap
      Rat.denseRange_cast
  obtain ⟨⟨R, v⟩, hE, hD⟩ := hd.mem_nhds ((hσ.eventually (henergy.prod_inl_nhds τ)).and
    (hσ.eventually hdecay.curry_nhds))
  have hR : ((2⁻¹ : ℚ) • (R + Rᵀ)).map ((↑) : ℚ → ℝ) =
      (2⁻¹ : ℝ) • (R.map ((↑) : ℚ → ℝ) + (R.map (↑))ᵀ) := by
    ext
    simp [mul_add]
  refine ⟨(2⁻¹ : ℚ) • (R + Rᵀ), |v|, hD.mono fun q hq => ?_⟩
  rw [hR, Rat.cast_abs]
  refine ⟨by simp [add_comm], fun _ => abs_nonneg _, by simp, fun x hx => ?_, fun x w hxw => ?_⟩
  · have := neg_lt_zero.1 (neg_of_forall_sphere (fun c u => by
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring) hE hx)
    simpa only [energyForm, storageBound, Pi.zero_apply, zero_mul, min_self, Finset.sum_const_zero,
      add_zero, σ, Prod.map] using this
  · exact neg_of_forall_sphere (E := (n → ℝ) × (m → ℝ)) (u := (x, w))
      (fun c u => IsLyapunov.decayForm_smul c u.1 u.2) hq
      (by rw [Ne, Prod.mk_eq_zero]; tauto)

/-- **One radius for a compact set of stable gains.** If the loop is solvable and Hurwitz at every
gain vector of a compact set `K`, there is `δ > 0` such that around each `h` in `K` some rational
`P` and `τ` satisfy the certificate conditions, with `l = 0`, for every range with both ends within
`δ` of `h`. -/
theorem exists_rat_isLyapunov_of_isCompact {K : Set (m → ℝ)} (hK : IsCompact K)
    (hs : ∀ h ∈ K, ∃ hu, IsHurwitz (L.closedLoop h hu).A) :
    ∃ δ > 0, ∀ h ∈ K, ∃ (P : Matrix n n ℚ) (τ : ℚ), ∀ a b, dist a h < δ → dist b h < δ →
      L.IsLyapunov a b (P.map (↑)) 0 fun _ => (τ : ℝ) := by
  let U : Matrix n n ℚ × ℚ → Set ((m → ℝ) × (m → ℝ)) := fun d =>
    interior {q | L.IsLyapunov q.1 q.2 (d.1.map (↑)) 0 fun _ => (d.2 : ℝ)}
  obtain ⟨δ, hδ, hsub⟩ := lebesgue_number_lemma_of_metric (c := U)
    (hK.image (f := fun h : m → ℝ => (h, h)) (by fun_prop)) (fun _ => isOpen_interior) (by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨hu, hA⟩ := hs h hh
      obtain ⟨P, τ, hev⟩ := exists_rat_isLyapunov hu hA
      exact mem_iUnion.2 ⟨(P, τ), mem_interior_iff_mem_nhds.2 hev⟩)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  obtain ⟨⟨P, τ⟩, hball⟩ := hsub _ (mem_image_of_mem _ hh)
  refine ⟨P, τ, fun a b ha hb => ?_⟩
  have hab : (a, b) ∈ U (P, τ) := hball (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ha hb)
  exact interior_subset hab

/-- **Exponential stability at every gain vector of the box**, for the state matrix of the closed
loop. -/
theorem IsLyapunov.isExponentiallyStable {a b : m → ℝ} {P : Matrix n n ℝ} {l τ : m → ℝ}
    (H : L.IsLyapunov a b P l τ) (hh : h ∈ Icc a b) :
    (toEuclideanCLM (𝕜 := ℝ) (L.closedLoop h (H.isUnit hh)).A).IsExponentiallyStable := by
  obtain ⟨M, α, hα, hdec⟩ := H.exists_norm_le_exp
  refine ⟨M, α, hα, fun x hx t ht => ?_⟩
  have := Matrix.isTrajectoryOn_toEuclideanCLM_iff (x := fun t => (x t).ofLp)
    (A := (L.closedLoop h (H.isUnit hh)).A) (s := Ici 0) |>.1 (by simpa using hx)
  simpa using (hdec h hh _ _ ((isSolutionOn_iff (H.isUnit hh)).2 ⟨this, fun _ _ => rfl⟩) t ht).1

end Cslib.ForMathlib.ParametricLoop

namespace Cslib.LinearAlgebra

open BoxGain (BoxTree)

/-- **A subdivision into small boxes.** If every sub-box of `[lo, hi]` whose first `m` widths are
less than `δ > 0` has leaf data that pass, then some tree on `[lo, hi]` passes. -/
private theorem exists_boxTree_check {α : Type} {cell : α → (ℕ → ℚ) → (ℕ → ℚ) → Bool} {m : ℕ}
    {lo hi : ℕ → ℚ} {δ : ℚ} (hδ : 0 < δ) (hbox : lo ≤ hi)
    (h : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (∀ i < m, b i - a i < δ) → ∃ d, cell d a b = true) :
    ∃ t : BoxTree α, t.check cell lo hi = true := by
  -- the first `j` coordinates may still be wide
  have key : ∀ j, ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (∀ i < m, j ≤ i → b i - a i < δ) →
      ∃ t : BoxTree α, t.check cell a b = true := by
    intro j
    induction j with
    | zero =>
      intro a b ha hab hb hw
      obtain ⟨d, hd⟩ := h a b ha hab hb fun i hi => hw i hi (Nat.zero_le i)
      exact ⟨.leaf d, hd⟩
    | succ j ih =>
      -- halve the coordinate `j` until it is narrow
      have halve : ∀ p : ℕ, ∀ a b, lo ≤ a → a ≤ b → b ≤ hi →
          (∀ i < m, j + 1 ≤ i → b i - a i < δ) → b j - a j < 2 ^ p * δ →
          ∃ t : BoxTree α, t.check cell a b = true := by
        intro p
        induction p with
        | zero =>
          intro a b ha hab hb hw hj
          refine ih a b ha hab hb fun i hi hji => ?_
          rcases Nat.eq_or_lt_of_le hji with rfl | hlt
          · simpa using hj
          · exact hw i hi hlt
        | succ p ihp =>
          intro a b ha hab hb hw hj
          have habj := hab j
          rw [pow_succ] at hj
          set c := (a j + b j) / 2 with hc
          have hac : a j ≤ c := by linarith
          have hcb : c ≤ b j := by linarith
          have hup : ∀ x : ℕ → ℚ, (fun k => if k = j then c else x k) = Function.update x j c :=
            fun x => by ext; simp [Function.update_apply]
          obtain ⟨t₁, h₁⟩ := ihp a (Function.update b j c) ha
            (le_update_iff.2 ⟨hac, fun k _ => hab k⟩)
            (update_le_iff.2 ⟨hcb.trans (hb j), fun k _ => hb k⟩)
            (fun i hi hji => by
              rw [Function.update_of_ne (by omega)]
              exact hw i hi hji) (by rw [Function.update_self]; linarith)
          obtain ⟨t₂, h₂⟩ := ihp (Function.update a j c) b
            (le_update_iff.2 ⟨(ha j).trans hac, fun k _ => ha k⟩)
            (update_le_iff.2 ⟨hcb, fun k _ => hab k⟩) hb
            (fun i hi hji => by
              rw [Function.update_of_ne (by omega)]
              exact hw i hi hji) (by rw [Function.update_self]; linarith)
          exact ⟨.split j c t₁ t₂, by rw [BoxTree.check, hup, hup, h₁, h₂]; rfl⟩
      intro a b ha hab hb hw
      obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt ((b j - a j) / δ) (one_lt_two (α := ℚ))
      exact halve p a b ha hab hb hw ((div_lt_iff₀ hδ).1 hp)
  exact key m lo hi le_rfl hbox le_rfl fun i hi hmi => absurd hi (not_lt.2 hmi)

/-- The check of a tree depends only on the coordinates that its cells read. -/
private theorem check_congr {α : Type} {cell : α → (ℕ → ℚ) → (ℕ → ℚ) → Bool} {m : ℕ}
    (hcell : ∀ d a b a' b', (∀ k < m, a k = a' k ∧ b k = b' k) → cell d a b = cell d a' b')
    (t : BoxTree α) {lo hi lo' hi' : ℕ → ℚ} (h : ∀ k < m, lo k = lo' k ∧ hi k = hi' k) :
    t.check cell lo hi = t.check cell lo' hi' := by
  induction t generalizing lo hi lo' hi' with
  | leaf d => exact hcell d _ _ _ _ h
  | split i c l r ihl ihr =>
    exact congrArg₂ (· && ·) (ihl fun k hk => ⟨(h k hk).1, by simp only [(h k hk).2]⟩)
      (ihr fun k hk => ⟨by simp only [(h k hk).1], (h k hk).2⟩)

namespace BoxLyapunovCert

variable {n m : ℕ}

/-- A rational Lyapunov matrix with one multiplier has an accepted certificate. -/
private theorem exists_check_of_isLyapunov {G : RatLTI n m m} {R : List GainRange}
    {P : Matrix (Fin n) (Fin n) ℚ} {τ : ℚ}
    (H : (G.parametricLoop R).IsLyapunov (fun k => ((R.getD k default).lo : ℝ))
      (fun k => ((R.getD k default).hi : ℝ)) (P.map (↑)) 0 fun _ => (τ : ℝ)) :
    ∃ c : BoxLyapunovCert, c.check G R = true := by
  obtain ⟨rows, hrows, rfl⟩ := exists_isShape_ofLists_eq P
  refine (exists_check (l := []) (τ := List.replicate m τ) hrows ?_).imp fun _ h => h.1
  have h₁ : (fun k : Fin m => ((([] : List ℚ).getD k 0 : ℚ) : ℝ)) = 0 := by ext; simp
  have h₂ : (fun k : Fin m => (((List.replicate m τ).getD k 0 : ℚ) : ℝ)) = fun _ => (τ : ℝ) := by
    ext k
    simp [List.getD_eq_getElem?_getD]
  rwa [h₁, h₂]

/-- **Soundness and completeness of subdivided certificates.** For a rational system `G` and a
nonempty rational box, some tree of sub-boxes with accepted certificates exists exactly when, at
every real gain vector `h` of the box, the algebraic loop is solvable (`hu`) and the closed loop is
Hurwitz. The number of sub-boxes is not bounded. For an empty box the right-hand side holds
trivially and says nothing about certificates, hence `hbox`. -/
theorem exists_boxTree_check_iff {G : RatLTI n m m} {rate : Fin m → Bool} {lo hi : ℕ → ℚ}
    (hbox : ∀ k < m, lo k ≤ hi k) :
    (∃ t : BoxTree BoxLyapunovCert,
        t.check (fun c a b => c.check G (boxRanges rate a b)) lo hi = true) ↔
      ∀ h : Fin m → ℝ, (∀ k : Fin m, (lo k : ℝ) ≤ h k ∧ h k ≤ hi k) →
        ∃ hu, IsHurwitz (({ G.toSystem with rate } : ParametricLoop _ _).closedLoop h hu).A := by
  -- the coordinates from `m` on do not matter
  wlog hbox' : lo ≤ hi generalizing lo hi
  · have hbox₀ : ∀ k, (if k < m then lo k else 0) ≤ if k < m then hi k else 0 := fun k => by
      split_ifs with hk
      exacts [hbox k hk, le_rfl]
    have key := this (fun k _ => hbox₀ k) hbox₀
    simp only [Fin.is_lt, ↓reduceIte] at key
    rw [← key]
    refine exists_congr fun t => Bool.eq_iff_iff.1 (check_congr (m := m) (fun c a b a' b' h => ?_) t
      fun k hk => by simp [hk])
    simp only [boxRanges, h _ (Fin.is_lt _)]
  constructor
  · rintro ⟨t, ht⟩ h hh
    obtain ⟨c, a, b, hc, hab⟩ := t.exists_leaf ht
      (x := fun i => if hi' : i < m then h ⟨i, hi'⟩ else lo i) fun i => by
        by_cases hi' : i < m
        · simpa only [hi', ↓reduceDIte] using hh ⟨i, hi'⟩
        · simpa only [hi', ↓reduceDIte, le_refl, true_and] using Rat.cast_le.2 (hbox' i)
    have H := c.isLyapunov_of_check hc
    rw [RatLTI.parametricLoop_boxRanges] at H
    exact ⟨_, isHurwitz_of_isExponentiallyStable
      (H.isExponentiallyStable (h := h)
        ⟨fun k => by simp only [boxRanges_getD]; simpa using (hab k).1,
          fun k => by simp only [boxRanges_getD]; simpa using (hab k).2⟩)⟩
  · intro hs
    obtain ⟨δ, hδ, hsmall⟩ := ParametricLoop.exists_rat_isLyapunov_of_isCompact
      (K := Icc (fun k : Fin m => (lo k : ℝ)) fun k => (hi k : ℝ)) isCompact_Icc
      fun h hh => hs h fun k => ⟨hh.1 k, hh.2 k⟩
    obtain ⟨ε, hε, hεδ⟩ := exists_rat_btwn hδ
    refine exists_boxTree_check (m := m) (Rat.cast_pos.1 hε) hbox' fun a b ha hab hb hw => ?_
    have hla : ∀ i, (lo i : ℝ) ≤ a i := fun i => Rat.cast_le.2 (ha i)
    have hah : ∀ i, (a i : ℝ) ≤ hi i := fun i => Rat.cast_le.2 ((hab i).trans (hb i))
    obtain ⟨P, τ, H⟩ := hsmall (fun k => (a k : ℝ)) ⟨fun k => hla k, fun k => hah k⟩
    refine exists_check_of_isLyapunov (P := P) (τ := τ) ?_
    rw [RatLTI.parametricLoop_boxRanges]
    simp only [boxRanges_getD]
    refine H _ _ (by simpa using hδ) ((dist_pi_lt_iff hδ).2 fun k => ?_)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Rat.cast_le.2 (hab k)))]
    exact lt_of_lt_of_le (by exact_mod_cast hw k k.is_lt) hεδ.le

end BoxLyapunovCert

end Cslib.LinearAlgebra
