/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.MayerVietoris
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.ZeroPatterns
import CslibFrontier.Foundations.AlgebraicGeometry.AlgebraicSard
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Real Algebraic Connected-Component Bounds (Petrovskii–Oleinik–Milnor–Thom)

Elementary connected-component upper bounds for real algebraic varieties and their intersections
with closed Euclidean balls, proved without Sard's theorem, Morse theory, Bézout's theorem, or
homology.

## Main results

* `Cslib.ForMathlib.MvPolynomial.card_components_mvPolyZero_le`: a real algebraic variety defined
  by polynomials of total degree at most `d` in `ℝ^n` has at most `(2 * d + 1) ^ n` connected
  components (*Proc. AMS* 1964).
* `Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns.compBound_variety_inter_ball`: intersecting
  such a variety with a closed Euclidean ball `{x | ∑ j, x j ^ 2 ≤ R}` yields at most
  `2 * (2 * max d 2 + 1) ^ n` connected components.

## Implementation notes

* The proof of `card_components_mvPolyZero_le` uses only the pure polynomial-induction lemma
  `MvPolynomial.hasStrictFDerivAt_eval` (never algebraic Sard):
  1. `exists_compact_separation` applies Šura-Bura clopen separation inside a compact truncation
     `K = V ∩ {∑ x_j^(2p) ≤ R}` to separate the representatives into pairwise `3 * ρ`-separated
     compact pieces `E`.
  2. A coercive polynomial penalty `L = C μ * ∑ h_r ^ 2 + ∑ X_j ^ (2p)` attains an interior minimum
     in each `ρ`-tube around `E t.castSucc`.
  3. First-order optimality (`eval_pderiv_eq_zero_of_isMinOn_open`) and the algebraic identity
     `pderiv_coercivePenalty` reduce the number of interior minimizers directly to the
     diagonal-monic common-zero bound
     `Cslib.ForMathlib.MvPolynomial.card_commonZeros_diagMonic_le`.
* `compBound_variety_inter_ball` splits components of `V ∩ B_R` into those disjoint from the
  boundary sphere (which remain full components of `V` by Šura-Bura compactness) and those meeting
  the sphere (bounded by applying `card_components_mvPolyZero_le` to `V ∩ ∂B_R`).

## Scope

**REFEREE WATCH:** AI-agent assisted formalization, NOT human peer review; human mathematician
referee review REQUIRED before external citation; internal literature locators not verified
offline.
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns

open Finset
open scoped BigOperators

/-! ### Directional derivatives and even-power coercivity -/

section CalculusAndCoercivity

/-- Directional derivative of polynomial evaluation along the ray `t ↦ x + t • v` at `t = 0`.
Uses only the pure polynomial-induction lemma `MvPolynomial.hasStrictFDerivAt_eval` (no Sard). -/
lemma hasDerivAt_eval_add_smul {n : ℕ} (x v : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => eval (x + t • v) P)
      (∑ j : Fin n, eval x (pderiv j P) * v j) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp := (hasStrictFDerivAt_eval P x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa only [Function.comp_def, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using hcomp

/-- Partial derivative of the coercive even-power sum `∑ i, X i ^ (2 * p)`. -/
lemma pderiv_sum_pow_even {n : ℕ} (p : ℕ) (j : Fin n) :
    pderiv j (∑ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ (2 * p)) =
      C (2 * p : ℝ) * X j ^ (2 * p - 1) := by
  rw [map_sum]
  refine (Finset.sum_eq_single j ?_ ?_).trans ?_
  · intro i _ hij
    rw [pderiv_pow, pderiv_X_of_ne hij, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj
  · rw [pderiv_pow, pderiv_X_self, mul_one]
    have hC : ((2 * p : ℕ) : MvPolynomial (Fin n) ℝ) = C (2 * p : ℝ) := by
      simp [map_mul, map_ofNat]
    rw [hC]

/-- Sublevel sets `{x | ∑ j, x j ^ (2 * p) ≤ R}` (`p ≥ 1`) are compact in `Fin n → ℝ`. -/
lemma isCompact_sum_pow_le {n p : ℕ} (hp : 1 ≤ p) (R : ℝ) :
    IsCompact {x : Fin n → ℝ | ∑ j : Fin n, x j ^ (2 * p) ≤ R} := by
  have hcont : Continuous fun x : Fin n → ℝ => ∑ j : Fin n, x j ^ (2 * p) :=
    continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).pow (2 * p)
  have hclosed : IsClosed {x : Fin n → ℝ | ∑ j : Fin n, x j ^ (2 * p) ≤ R} :=
    isClosed_le hcont continuous_const
  have hsub : {x : Fin n → ℝ | ∑ j : Fin n, x j ^ (2 * p) ≤ R} ⊆
      Set.pi Set.univ fun _ : Fin n => Set.Icc (-(R + 1)) (R + 1) := by
    intro x hx j _
    have hnonneg : ∀ i : Fin n, 0 ≤ x i ^ (2 * p) := fun i => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg (x i)) p
    have hR_nonneg : 0 ≤ R := (Finset.sum_nonneg fun i _ => hnonneg i).trans hx
    have hterm : x j ^ (2 * p) ≤ R :=
      (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)).trans hx
    have habs : |x j| ≤ R + 1 := by
      by_cases h1 : |x j| ≤ 1
      · linarith
      · push Not at h1
        have hpow : |x j| ≤ |x j| ^ (2 * p) := by
          calc |x j| = |x j| ^ 1 := (pow_one _).symm
            _ ≤ |x j| ^ (2 * p) := pow_le_pow_right₀ (le_of_lt h1) (by omega)
        have heven : |x j| ^ (2 * p) = x j ^ (2 * p) := (even_two_mul p).pow_abs (x j)
        linarith
    exact abs_le.mp habs
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

end CalculusAndCoercivity

/-! ### Šura-Bura compact separation and coercive penalty helpers -/

section MilnorThomHelpers

/-- A finite compact partition of a compact set `K ⊆ ℝ^n` separating representatives
`a : Fin T → ℝ^n` by a positive metric gap `3 * radius`. -/
private structure CompactSeparation {n T : ℕ} (K : Set (Fin n → ℝ)) (a : Fin T → Fin n → ℝ) where
  pieces : Fin (T + 1) → Set (Fin n → ℝ)
  radius : ℝ
  radius_pos : 0 < radius
  compact : ∀ u : Fin (T + 1), IsCompact (pieces u)
  mem_piece : ∀ t : Fin T, a t ∈ pieces t.castSucc
  disjoint : ∀ u v : Fin (T + 1), u ≠ v → Disjoint (pieces u) (pieces v)
  cover : ∀ x ∈ K, ∃ u : Fin (T + 1), x ∈ pieces u
  sep : ∀ u v : Fin (T + 1), u ≠ v → ∀ x ∈ pieces u, ∀ y ∈ pieces v, 3 * radius ≤ dist x y

/-- Šura-Bura separation in a compact set `K ⊆ ℝ^n`: finitely many points `a : Fin T → K` in
pairwise distinct connected components of `K` can be isolated into pairwise `3 * ρ`-separated
compact pieces covering `K`. -/
private lemma exists_compact_separation {n T : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (a : Fin T → Fin n → ℝ) (haK : ∀ t : Fin T, a t ∈ K)
    (hsepK : ∀ s t : Fin T, s ≠ t →
      (⟨a t, haK t⟩ : K) ∉ connectedComponent (⟨a s, haK s⟩ : K)) :
    Nonempty (CompactSeparation K a) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let aK : Fin T → K := fun t => ⟨a t, haK t⟩
  -- Step 1: Isolate each `aK t` from all other `aK s` via a clopen set in `K` (Šura-Bura).
  have hclopen_pair : ∀ t s : Fin T, t ≠ s →
      ∃ Z : Set K, IsClopen Z ∧ aK t ∈ Z ∧ aK s ∉ Z := by
    intro t s hts
    have hnot := hsepK t s hts
    rw [connectedComponent_eq_iInter_isClopen (aK t), Set.mem_iInter] at hnot
    push Not at hnot
    obtain ⟨⟨Z, hZc, hZt⟩, hZs⟩ := hnot
    exact ⟨Z, hZc, hZt, hZs⟩
  let clopenSep (t s : Fin T) (hts : t ≠ s) : Set K := (hclopen_pair t s hts).choose
  have hclopenSep_spec : ∀ t s (hts : t ≠ s),
      IsClopen (clopenSep t s hts) ∧ aK t ∈ clopenSep t s hts ∧ aK s ∉ clopenSep t s hts :=
    fun t s hts => (hclopen_pair t s hts).choose_spec
  let W : Fin T → Set K := fun t =>
    ⋂ s ∈ (Finset.univ.erase t),
      if hts : t ≠ s then clopenSep t s hts else Set.univ
  have hW_clopen : ∀ t : Fin T, IsClopen (W t) := by
    intro t
    refine ⟨isClosed_biInter fun s _ => ?_, isOpen_biInter_finset fun s _ => ?_⟩
    · by_cases hts : t ≠ s
      · rw [dite_eq_left hts]
        exact (hclopenSep_spec t s hts).1.isClosed
      · rw [dite_eq_right hts]
        exact isClosed_univ
    · by_cases hts : t ≠ s
      · rw [dite_eq_left hts]
        exact (hclopenSep_spec t s hts).1.isOpen
      · rw [dite_eq_right hts]
        exact isOpen_univ
  have hW_self : ∀ t : Fin T, aK t ∈ W t := by
    intro t
    refine Set.mem_iInter₂.mpr fun s hs => ?_
    have hts : t ≠ s := (Finset.ne_of_mem_erase hs).symm
    rw [dite_eq_left hts]
    obtain ⟨_, hmem, _⟩ := hclopenSep_spec t s hts
    exact hmem
  have hW_ne : ∀ t s : Fin T, t ≠ s → aK s ∉ W t := by
    intro t s hts hmem
    have hmem' := Set.mem_iInter₂.mp hmem s (Finset.mem_erase.mpr ⟨hts.symm, Finset.mem_univ s⟩)
    rw [dite_eq_left hts] at hmem'
    obtain ⟨_, _, hnot⟩ := hclopenSep_spec t s hts
    exact hnot hmem'
  -- Step 2: Disjointify `W` into a closed partition `Ehat` of `K` and push forward to `ℝ^n`.
  let Ehat : Fin (T + 1) → Set K := fun u =>
    if hu : u.val < T then
      W ⟨u.val, hu⟩ \ ⋃ s ∈ (Finset.univ.filter fun s : Fin T => s.val < u.val), W s
    else
      Set.univ \ ⋃ s : Fin T, W s
  have hEhat_closed : ∀ u : Fin (T + 1), IsClosed (Ehat u) := by
    intro u
    by_cases hu : u.val < T
    · simp only [Ehat, dite_eq_left hu]
      exact (hW_clopen _).isClosed.sdiff (isOpen_biUnion fun s _ => (hW_clopen s).isOpen)
    · simp only [Ehat, dite_eq_right hu]
      exact isClosed_univ.sdiff (isOpen_iUnion fun s => (hW_clopen s).isOpen)
  have hEhat_aK : ∀ t : Fin T, aK t ∈ Ehat t.castSucc := by
    intro t
    have ht : t.castSucc.val < T := t.isLt
    simp only [Ehat, dite_eq_left ht, Fin.val_castSucc, Fin.eta]
    refine ⟨hW_self t, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro s hs hmem
    refine hW_ne s t ?_ hmem
    intro heq
    subst heq
    omega
  have hEhat_disj : ∀ u v : Fin (T + 1), u ≠ v → Disjoint (Ehat u) (Ehat v) := by
    have hlt_disj : ∀ {u v : Fin (T + 1)} {x : K}, u.val < v.val →
        x ∈ Ehat u → x ∈ Ehat v → False := by
      intro u v x hlt hxu hxv
      have hu : u.val < T := by omega
      simp only [Ehat, dite_eq_left hu] at hxu
      by_cases hv : v.val < T
      · simp only [Ehat, dite_eq_left hv] at hxv
        exact hxv.2 (Set.mem_iUnion₂.mpr ⟨⟨u.val, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hxu.1⟩)
      · simp only [Ehat, dite_eq_right hv] at hxv
        exact hxv.2 (Set.mem_iUnion.mpr ⟨⟨u.val, hu⟩, hxu.1⟩)
    intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    rcases lt_or_gt_of_ne (mt Fin.ext huv) with hlt | hgt
    · exact hlt_disj hlt hxu hxv
    · exact hlt_disj hgt hxv hxu
  have hEhat_cover : ∀ x : K, ∃ u : Fin (T + 1), x ∈ Ehat u := by
    intro x
    by_cases hex : (Finset.univ.filter fun s : Fin T => x ∈ W s).Nonempty
    · let s₀ : Fin T := (Finset.univ.filter fun s : Fin T => x ∈ W s).min' hex
      have hs₀ : x ∈ W s₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2
      refine ⟨s₀.castSucc, ?_⟩
      simp only [Ehat, dite_eq_left s₀.isLt, Fin.val_castSucc, Fin.eta]
      refine ⟨hs₀, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro s hslt hxs
      have hle : s₀ ≤ s := Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxs⟩)
      exact absurd hslt (not_lt.mpr hle)
    · refine ⟨Fin.last T, ?_⟩
      have hnot : ¬ (Fin.last T).val < T := by simp
      simp only [Ehat, dite_eq_right hnot]
      refine ⟨Set.mem_univ x, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro s hxs
      exact hex ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxs⟩⟩
  let E : Fin (T + 1) → Set (Fin n → ℝ) := fun u => Subtype.val '' Ehat u
  have hE_compact : ∀ u : Fin (T + 1), IsCompact (E u) := fun u =>
    (hEhat_closed u).isCompact.image continuous_subtypeVal
  have hE_a : ∀ t : Fin T, a t ∈ E t.castSucc := fun t => ⟨aK t, hEhat_aK t, rfl⟩
  have hE_disj : ∀ u v : Fin (T + 1), u ≠ v → Disjoint (E u) (E v) := by
    intro u v huv
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy' : x = y := Subtype.ext hxy.symm
    subst hxy'
    exact Set.disjoint_left.mp (hEhat_disj u v huv) hx hy
  have hE_cover : ∀ x ∈ K, ∃ u : Fin (T + 1), x ∈ E u := by
    intro x hx
    obtain ⟨u, hu⟩ := hEhat_cover ⟨x, hx⟩
    exact ⟨u, ⟨x, hx⟩, hu, rfl⟩
  -- Step 3: Take one-third of the minimum pairwise distance between distinct nonempty pieces.
  let P : Finset (Fin (T + 1) × Fin (T + 1)) :=
    Finset.univ.filter fun uv => uv.1 ≠ uv.2 ∧ (E uv.1).Nonempty ∧ (E uv.2).Nonempty
  have hpair_dist : ∀ uv ∈ P, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E uv.1, ∀ y ∈ E uv.2, δ ≤ dist x y := by
    intro uv huv
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    obtain ⟨huv_ne, hne1, hne2⟩ := huv
    have hprod_comp : IsCompact (E uv.1 ×ˢ E uv.2) :=
      (hE_compact uv.1).prod (hE_compact uv.2)
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
      hprod_comp.exists_isMinOn (hne1.prod hne2) (continuous_fst.dist continuous_snd).continuousOn
    have hne : x₀ ≠ y₀ := fun h =>
      Set.disjoint_left.mp (hE_disj uv.1 uv.2 huv_ne) hx₀ (h ▸ hy₀)
    exact ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy => hmin (Set.mk_mem_prod hx hy)⟩
  let dPair : Fin (T + 1) × Fin (T + 1) → ℝ := fun uv =>
    if huv : uv ∈ P then (hpair_dist uv huv).choose else 1
  let ρ : ℝ := if hP : P.Nonempty then min 1 ((P.inf' hP dPair) / 3) else 1
  have hρ_pos : 0 < ρ := by
    by_cases hP : P.Nonempty
    · simp only [ρ, dite_eq_left hP]
      refine lt_min zero_lt_one ?_
      have hinf_pos : 0 < P.inf' hP dPair := by
        rw [Finset.lt_inf'_iff]
        intro uv huv
        simp only [dPair, dite_eq_left huv]
        exact (hpair_dist uv huv).choose_spec.1
      linarith
    · simp only [ρ, dite_eq_right hP]
      exact zero_lt_one
  have hρ_sep : ∀ u v : Fin (T + 1), u ≠ v → ∀ x ∈ E u, ∀ y ∈ E v, 3 * ρ ≤ dist x y := by
    intro u v huv x hx y hy
    have hmem : (u, v) ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huv, ⟨x, hx⟩, ⟨y, hy⟩⟩
    have hP : P.Nonempty := ⟨(u, v), hmem⟩
    have hle1 : ρ ≤ (P.inf' hP dPair) / 3 := by
      simp only [ρ, dite_eq_left hP]
      exact min_le_right _ _
    have hle2 : P.inf' hP dPair ≤ dPair (u, v) := Finset.inf'_le dPair hmem
    have hle3 : dPair (u, v) ≤ dist x y := by
      simp only [dPair, dite_eq_left hmem]
      exact (hpair_dist (u, v) hmem).choose_spec.2 x hx y hy
    linarith
  exact ⟨⟨E, ρ, hρ_pos, hE_compact, hE_a, hE_disj, hE_cover, hρ_sep⟩⟩

/-- Degree bound for the gradient remainder of the coercive penalty polynomial. -/
private lemma totalDegree_coercivePenaltyRemainder_lt {n d k : ℕ}
    (h : Fin k → MvPolynomial (Fin n) ℝ) (hd : ∀ r, (h r).totalDegree ≤ d)
    (μ : ℝ) (j : Fin n) :
    (-(C (μ / ((d + 1 : ℕ) : ℝ)) * ∑ r : Fin k, h r * pderiv j (h r))).totalDegree <
      2 * d + 1 := by
  have hsum_deg : (∑ r : Fin k, h r * pderiv j (h r)).totalDegree ≤ 2 * d := by
    refine totalDegree_finsetSum_le fun r _ => ?_
    calc (h r * pderiv j (h r)).totalDegree
        ≤ (h r).totalDegree + (pderiv j (h r)).totalDegree := totalDegree_mul _ _
      _ ≤ d + d :=
          Nat.add_le_add (hd r)
            ((Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le (h r) j).trans
              ((Nat.sub_le _ _).trans (hd r)))
      _ = 2 * d := by omega
  have hle :
      (-(C (μ / ((d + 1 : ℕ) : ℝ)) * ∑ r : Fin k, h r * pderiv j (h r))).totalDegree ≤ 2 * d := by
    rw [totalDegree_neg]
    exact (totalDegree_mul _ _).trans (by simp [hsum_deg])
  omega

/-- Rescaled partial derivative of the coercive penalty `C μ * ∑ h_r^2 + ∑ X_j^(2(d+1))` is
diagonal-monic of degree `2 * d + 1`. -/
private lemma pderiv_coercivePenalty {n d k : ℕ}
    (h : Fin k → MvPolynomial (Fin n) ℝ) (μ : ℝ) (j : Fin n) :
    C ((2 * (d + 1 : ℕ) : ℝ)⁻¹) *
        pderiv j (C μ * (∑ r : Fin k, h r ^ 2) + ∑ i : Fin n, X i ^ (2 * (d + 1))) =
      X j ^ (2 * d + 1) - (-(C (μ / ((d + 1 : ℕ) : ℝ)) * ∑ r : Fin k, h r * pderiv j (h r))) := by
  let p : ℕ := d + 1
  let L : MvPolynomial (Fin n) ℝ := C μ * (∑ r : Fin k, h r ^ 2) + ∑ i : Fin n, X i ^ (2 * p)
  let rPen : MvPolynomial (Fin n) ℝ := -(C (μ / (p : ℝ)) * ∑ r : Fin k, h r * pderiv j (h r))
  change C ((2 * p : ℝ)⁻¹) * pderiv j L = X j ^ (2 * d + 1) - rPen
  have h2p_eq : 2 * p - 1 = 2 * d + 1 := by omega
  have hL_deriv : pderiv j L =
      C μ * (∑ r : Fin k, C (2 : ℝ) * h r * pderiv j (h r)) +
        C (2 * p : ℝ) * X j ^ (2 * d + 1) := by
    dsimp only [L]
    rw [map_add, pderiv_C_mul, map_sum, pderiv_sum_pow_even p j, h2p_eq]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pderiv_pow]
    simp [map_ofNat]
  rw [hL_deriv, mul_add]
  have h2p_ne : (2 * p : ℝ) ≠ 0 := by positivity
  have hlead : C ((2 * p : ℝ)⁻¹) * (C (2 * p : ℝ) * X j ^ (2 * d + 1)) = X j ^ (2 * d + 1) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2p_ne, map_one, one_mul]
  rw [hlead]
  have hrem : C ((2 * p : ℝ)⁻¹) *
      (C μ * ∑ r : Fin k, C (2 : ℝ) * h r * pderiv j (h r)) = -rPen := by
    simp only [rPen, neg_neg]
    have hfactor : (∑ r : Fin k, C (2 : ℝ) * h r * pderiv j (h r)) =
        C (2 : ℝ) * ∑ r : Fin k, h r * pderiv j (h r) := by
      sum_ring
    rw [hfactor]
    have hcoeff : (C ((2 * p : ℝ)⁻¹) : MvPolynomial (Fin n) ℝ) * (C μ * C (2 : ℝ)) =
        C (μ / (p : ℝ)) := by
      rw [← map_mul, ← map_mul]
      congr 1
      have hp_ne : (p : ℝ) ≠ 0 := by positivity
      field_simp
    calc C ((2 * p : ℝ)⁻¹) * (C μ * (C (2 : ℝ) * ∑ r : Fin k, h r * pderiv j (h r)))
        = (C ((2 * p : ℝ)⁻¹) * (C μ * C (2 : ℝ))) * ∑ r : Fin k, h r * pderiv j (h r) := by ring
      _ = C (μ / (p : ℝ)) * ∑ r : Fin k, h r * pderiv j (h r) := by rw [hcoeff]
  rw [hrem]
  ring

/-- First-order optimality: all partial derivatives of a polynomial vanish at an interior minimum
on a set `U`. -/
private lemma eval_pderiv_eq_zero_of_isMinOn_open {n : ℕ} (L : MvPolynomial (Fin n) ℝ)
    {O U : Set (Fin n → ℝ)} (hO : IsOpen O) (hOU : O ⊆ U)
    {x : Fin n → ℝ} (hxO : x ∈ O) (hmin : IsMinOn (fun y => eval y L) U x) (j : Fin n) :
    eval x (pderiv j L) = 0 := by
  have hloc : IsLocalMin (fun u : ℝ => eval (x + u • Pi.single j (1 : ℝ)) L) 0 := by
    have hcont_line : Continuous (fun u : ℝ => x + u • Pi.single j (1 : ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : {u : ℝ | x + u • Pi.single j (1 : ℝ) ∈ O} ∈ nhds (0 : ℝ) := by
      refine (hO.preimage hcont_line).mem_nhds ?_
      simpa using hxO
    filter_upwards [hnhds] with u hu
    have h0 : x + (0 : ℝ) • Pi.single j (1 : ℝ) = x := by simp
    rw [h0]
    exact hmin (hOU hu)
  have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_eval_add_smul x (Pi.single j (1 : ℝ)) L)
  have hsingle :
      (∑ i : Fin n, eval x (pderiv i L) * (Pi.single j (1 : ℝ) : Fin n → ℝ) i) =
        eval x (pderiv j L) := by
    refine (Finset.sum_eq_single j ?_ ?_).trans ?_
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
    · simp
  rwa [hsingle] at hzero

end MilnorThomHelpers

end Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns

/-! ### Petrovskii–Oleinik–Milnor–Thom real algebraic component bound -/

namespace Cslib.ForMathlib.MvPolynomial

open Finset WarrenZeroPatterns
open scoped BigOperators

/-- **3. Elementary Petrovskii–Oleinik–Milnor–Thom real algebraic component bound**
(*Proc. AMS* 1964): a real algebraic variety defined by polynomials of total degree at most `d` in
`ℝ^n` has at most `(2 * d + 1) ^ n` connected components. Proved without Sard, Morse, Bézout, or
homology via Šura-Bura clopen separation and a coercive penalty reducing to
`card_commonZeros_diagMonic_le`. -/
theorem card_components_mvPolyZero_le {n d k : ℕ}
    (h : Fin k → MvPolynomial (Fin n) ℝ) (hd : ∀ r, (h r).totalDegree ≤ d)
    (A : Finset (Fin n → ℝ)) (hV : ∀ a ∈ A, ∀ r, eval a (h r) = 0)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      b ∉ connectedComponentIn {x : Fin n → ℝ | ∀ r, eval x (h r) = 0} a) :
    #A ≤ (2 * d + 1) ^ n := by
  classical
  by_cases hA0 : A = ∅
  · subst hA0
    simp
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨a₀, ha₀⟩ := Finset.ne_empty_iff_nonempty.mp hA0
    have hsub : A ⊆ {a₀} := fun a _ => Finset.mem_singleton.mpr (Subsingleton.elim a a₀)
    exact (Finset.card_le_card hsub).trans (by simp)
  -- Step 1: Enumerate `A` and truncate `V` to the compact set `K = V ∩ {Φ x ≤ R}`.
  let T : ℕ := #A
  let e : Fin T ≃ {a // a ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let a : Fin T → (Fin n → ℝ) := fun t => (e t).val
  have ha_mem : ∀ t : Fin T, a t ∈ A := fun t => (e t).property
  have ha_inj : Function.Injective a := fun s t hst => e.injective (Subtype.ext hst)
  let p : ℕ := d + 1
  let D : ℕ := 2 * d + 1
  have hp_pos : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le d)
  have hD_pos : 1 ≤ D := by omega
  let Φ : (Fin n → ℝ) → ℝ := fun x => ∑ j : Fin n, x j ^ (2 * p)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).pow (2 * p)
  have hΦ_nonneg : ∀ x, 0 ≤ Φ x := fun x =>
    Finset.sum_nonneg fun j _ => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg (x j)) p
  let R : ℝ := 1 + ∑ t : Fin T, Φ (a t)
  have hR_ge_one : 1 ≤ R := by
    linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => hΦ_nonneg (a t)]
  have hΦ_lt_R : ∀ t : Fin T, Φ (a t) < R := fun t => by
    linarith [Finset.single_le_sum (fun s _ => hΦ_nonneg (a s)) (Finset.mem_univ t)]
  let B_R : Set (Fin n → ℝ) := {x | Φ x ≤ R}
  have hBR_compact : IsCompact B_R := isCompact_sum_pow_le hp_pos R
  let V : Set (Fin n → ℝ) := {x | ∀ r : Fin k, eval x (h r) = 0}
  have hV_closed : IsClosed V := by
    have hV_eq : V = ⋂ r : Fin k, {x : Fin n → ℝ | eval x (h r) = 0} := by
      ext x
      simp [V]
    rw [hV_eq]
    exact isClosed_iInter fun r => isClosed_eq (continuous_eval (h r)) continuous_const
  let K : Set (Fin n → ℝ) := V ∩ B_R
  have hK_compact : IsCompact K := hBR_compact.inter_left hV_closed
  have haK : ∀ t : Fin T, a t ∈ K := fun t => ⟨hV (a t) (ha_mem t), le_of_lt (hΦ_lt_R t)⟩
  have hsepK : ∀ s t : Fin T, s ≠ t →
      (⟨a t, haK t⟩ : K) ∉ connectedComponent (⟨a s, haK s⟩ : K) := by
    intro s t hst hmem
    have hconn : IsConnected (Subtype.val '' connectedComponent (⟨a s, haK s⟩ : K)) :=
      isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn
    have hsubV : Subtype.val '' connectedComponent (⟨a s, haK s⟩ : K) ⊆ V := by
      rintro _ ⟨y, _, rfl⟩
      exact y.property.1
    have hsub_cc :
        Subtype.val '' connectedComponent (⟨a s, haK s⟩ : K) ⊆ connectedComponentIn V (a s) :=
      hconn.isPreconnected.subset_connectedComponentIn
        ⟨⟨a s, haK s⟩, mem_connectedComponent, rfl⟩ hsubV
    exact hsep (a s) (ha_mem s) (a t) (ha_mem t) (fun heq => hst (ha_inj heq))
      (hsub_cc ⟨⟨a t, haK t⟩, hmem, rfl⟩)
  -- Step 2: Obtain Šura-Bura compact separation `S` of `K` with metric gap `3 * S.radius`.
  obtain ⟨S⟩ := exists_compact_separation hK_compact a haK hsepK
  let E := S.pieces
  let ρ := S.radius
  -- Step 3: Build disjoint tubular neighborhoods `U t`, open interiors `O t`, and shells `F t`.
  let U : Fin T → Set (Fin n → ℝ) := fun t => {x ∈ B_R | Metric.infDist x (E t.castSucc) ≤ ρ}
  let O : Fin T → Set (Fin n → ℝ) := fun t => {x | Φ x < R ∧ Metric.infDist x (E t.castSucc) < ρ}
  let F : Fin T → Set (Fin n → ℝ) := fun t => {x ∈ B_R | Metric.infDist x (E t.castSucc) = ρ}
  have hU_compact : ∀ t : Fin T, IsCompact (U t) := fun t =>
    hBR_compact.inter_right (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
  have hF_compact : ∀ t : Fin T, IsCompact (F t) := fun t =>
    hBR_compact.inter_right (isClosed_eq (Metric.continuous_infDist_pt _) continuous_const)
  have hO_open : ∀ t : Fin T, IsOpen (O t) := fun t =>
    (isOpen_lt hΦ_cont continuous_const).inter
      (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  have hO_sub_U : ∀ t : Fin T, O t ⊆ U t := fun t _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have ha_mem_O : ∀ t : Fin T, a t ∈ O t := fun t =>
    ⟨hΦ_lt_R t, (Metric.infDist_zero_of_mem (S.mem_piece t)).symm ▸ S.radius_pos⟩
  have hU_disj : ∀ s t : Fin T, s ≠ t → Disjoint (U s) (U t) := by
    intro s t hst
    rw [Set.disjoint_left]
    intro x hxs hxt
    obtain ⟨ys, hys, hds⟩ := (S.compact s.castSucc).exists_infDist_eq_dist ⟨a s, S.mem_piece s⟩ x
    obtain ⟨yt, hyt, hdt⟩ := (S.compact t.castSucc).exists_infDist_eq_dist ⟨a t, S.mem_piece t⟩ x
    have hne : s.castSucc ≠ t.castSucc := fun h => hst (Fin.castSucc_injective T h)
    have hsep_st := S.sep s.castSucc t.castSucc hne ys hys yt hyt
    have htri : dist ys yt ≤ dist ys x + dist x yt := dist_triangle ys x yt
    rw [dist_comm ys x] at htri
    linarith [hxs.2, hxt.2, S.radius_pos]
  have hF_disj_V : ∀ t : Fin T, Disjoint (F t) V := by
    intro t
    rw [Set.disjoint_left]
    intro x hxF hxV
    obtain ⟨u, hxu⟩ := S.cover x ⟨hxV, hxF.1⟩
    by_cases hut : u = t.castSucc
    · subst hut
      have h0 : Metric.infDist x (E t.castSucc) = 0 := Metric.infDist_zero_of_mem hxu
      linarith [hxF.2, S.radius_pos]
    · obtain ⟨yt, hyt, hdt⟩ := (S.compact t.castSucc).exists_infDist_eq_dist ⟨a t, S.mem_piece t⟩ x
      have hsep_tu := S.sep t.castSucc u (Ne.symm hut) yt hyt x hxu
      rw [dist_comm yt x] at hsep_tu
      linarith [hxF.2, S.radius_pos]
  -- Step 4: Choose penalty weight `μ > 0` forcing `μ * ∑ h_r² > R` on every shell `F t`.
  let H : (Fin n → ℝ) → ℝ := fun x => ∑ r : Fin k, eval x (h r) ^ 2
  have hH_cont : Continuous H :=
    continuous_finsetSum Finset.univ fun r _ => (continuous_eval (h r)).pow 2
  have hH_nonneg : ∀ x, 0 ≤ H x := fun x => Finset.sum_nonneg fun r _ => sq_nonneg _
  have hH_pos_on_F : ∀ t : Fin T, ∀ x ∈ F t, 0 < H x := by
    intro t x hxF
    have hnotV : ¬ ∀ r : Fin k, eval x (h r) = 0 := Set.disjoint_left.mp (hF_disj_V t) hxF
    push Not at hnotV
    obtain ⟨r₀, hr₀⟩ := hnotV
    have hpos : 0 < eval x (h r₀) ^ 2 := sq_pos_of_ne_zero hr₀
    have hle : eval x (h r₀) ^ 2 ≤ H x :=
      Finset.single_le_sum (fun r _ => sq_nonneg (eval x (h r))) (Finset.mem_univ r₀)
    linarith
  have hα_ex : ∀ t : Fin T, (F t).Nonempty → ∃ α : ℝ, 0 < α ∧ ∀ x ∈ F t, α ≤ H x := by
    intro t hFt
    obtain ⟨x₀, hx₀, hmin⟩ := (hF_compact t).exists_isMinOn hFt hH_cont.continuousOn
    exact ⟨H x₀, hH_pos_on_F t x₀ hx₀, fun x hx => hmin hx⟩
  let μ : ℝ := 1 + ∑ t : Fin T, if hFt : (F t).Nonempty then R / (hα_ex t hFt).choose else 0
  have hμ_term_nonneg : ∀ s : Fin T,
      0 ≤ if hFs : (F s).Nonempty then R / (hα_ex s hFs).choose else 0 := by
    intro s
    by_cases hFs : (F s).Nonempty
    · rw [dite_eq_left hFs]
      exact div_nonneg (by linarith) (le_of_lt (hα_ex s hFs).choose_spec.1)
    · rw [dite_eq_right hFs]
  have hμ_pos : 0 < μ := by
    linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => hμ_term_nonneg t]
  have hμH_gt_R : ∀ t : Fin T, ∀ x ∈ F t, R < μ * H x := by
    intro t x hxF
    have hFt : (F t).Nonempty := ⟨x, hxF⟩
    set α := (hα_ex t hFt).choose
    have hα_pos : 0 < α := (hα_ex t hFt).choose_spec.1
    have hα_le : α ≤ H x := (hα_ex t hFt).choose_spec.2 x hxF
    have hRdiv_le : R / α ≤ ∑ s : Fin T,
        if hFs : (F s).Nonempty then R / (hα_ex s hFs).choose else 0 := by
      have hsingle := Finset.single_le_sum (fun s _ => hμ_term_nonneg s) (Finset.mem_univ t)
      rwa [dite_eq_left hFt] at hsingle
    have hμ_gt : R / α < μ := by linarith
    have hH_pos : 0 < H x := lt_of_lt_of_le hα_pos hα_le
    calc R = (R / α) * α := by field_simp
      _ ≤ (R / α) * H x :=
          mul_le_mul_of_nonneg_left hα_le (div_nonneg (by linarith) (le_of_lt hα_pos))
      _ < μ * H x := mul_lt_mul_of_pos_right hμ_gt hH_pos
  -- Step 5: Minimize `L = C μ * ∑ h_r² + ∑ X_j^(2p)` on each `U t`; each minimizer is interior.
  let L : MvPolynomial (Fin n) ℝ :=
    C μ * (∑ r : Fin k, h r ^ 2) + ∑ j : Fin n, X j ^ (2 * p)
  have heval_L : ∀ x : Fin n → ℝ, eval x L = μ * H x + Φ x := by
    intro x
    simp [L, H, Φ, map_add, map_mul, eval_C, map_sum, map_pow, eval_X]
  have hmin_ex : ∀ t : Fin T, ∃ x ∈ O t, IsMinOn (fun y => eval y L) (U t) x := by
    intro t
    have hUt_ne : (U t).Nonempty := ⟨a t, hO_sub_U t (ha_mem_O t)⟩
    obtain ⟨x, hxU, hxmin⟩ :=
      (hU_compact t).exists_isMinOn hUt_ne (continuous_eval L).continuousOn
    have haL : eval (a t) L < R := by
      rw [heval_L]
      have hHa : H (a t) = 0 := Finset.sum_eq_zero fun r _ => by
        rw [hV (a t) (ha_mem t) r, zero_pow two_ne_zero]
      rw [hHa, mul_zero, zero_add]
      exact hΦ_lt_R t
    have hxL_lt : eval x L < R := lt_of_le_of_lt (hxmin (hO_sub_U t (ha_mem_O t))) haL
    refine ⟨x, ⟨?_, ?_⟩, hxmin⟩
    · by_contra hge
      push Not at hge
      rw [heval_L] at hxL_lt
      linarith [mul_nonneg (le_of_lt hμ_pos) (hH_nonneg x)]
    · by_contra hge
      push Not at hge
      rw [heval_L] at hxL_lt
      linarith [hμH_gt_R t x ⟨hxU.1, le_antisymm hxU.2 hge⟩, hΦ_nonneg x]
  let xstar : Fin T → (Fin n → ℝ) := fun t => (hmin_ex t).choose
  have hxstar_O : ∀ t : Fin T, xstar t ∈ O t := fun t => (hmin_ex t).choose_spec.1
  have hxstar_min : ∀ t : Fin T, IsMinOn (fun y => eval y L) (U t) (xstar t) :=
    fun t => (hmin_ex t).choose_spec.2
  -- Step 6: First-order optimality reduces the minimizers to `card_commonZeros_diagMonic_le`.
  let rPen : Fin n → MvPolynomial (Fin n) ℝ := fun j =>
    -(C (μ / (p : ℝ)) * ∑ r : Fin k, h r * pderiv j (h r))
  have hxstar_zero : ∀ t : Fin T, ∀ j : Fin n, eval (xstar t) (X j ^ D - rPen j) = 0 := by
    intro t j
    have hzero : eval (xstar t) (pderiv j L) = 0 :=
      eval_pderiv_eq_zero_of_isMinOn_open L (hO_open t) (hO_sub_U t) (hxstar_O t) (hxstar_min t) j
    rw [← pderiv_coercivePenalty h μ j, map_mul, hzero, mul_zero]
  have hxstar_inj : Function.Injective xstar := by
    intro s t hst
    by_contra hne
    exact Set.disjoint_left.mp (hU_disj s t hne)
      (hO_sub_U s (hxstar_O s)) (hst ▸ hO_sub_U t (hxstar_O t))
  let Z : Finset (Fin n → ℝ) := Finset.univ.image xstar
  have hZ_card : #Z = T := by
    rw [Finset.card_image_of_injective _ hxstar_inj, Finset.card_univ, Fintype.card_fin]
  have hZ_bound : #Z ≤ D ^ n := by
    refine card_commonZeros_diagMonic_le hD_pos rPen
      (fun j => totalDegree_coercivePenaltyRemainder_lt h hd μ j) Z ?_
    intro z hz j
    rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
    exact hxstar_zero t j
  simpa only [T, D, hZ_card] using hZ_bound

end Cslib.ForMathlib.MvPolynomial

/-! ### Component bound for a real algebraic variety intersected with a closed ball -/

namespace Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns

open Finset
open scoped BigOperators

section VarietyInterBall

/-- If a connected component of `V ∩ B_R` is disjoint from the boundary sphere `∂B_R`, then the
full connected component of `V` through that point stays inside `V ∩ B_R`. -/
private lemma connectedComponentIn_subset_ball_of_disjoint_sphere {n : ℕ}
    {V : Set (Fin n → ℝ)} (hV_closed : IsClosed V) {R : ℝ}
    {a : Fin n → ℝ} (ha : a ∈ V ∩ {x | ∑ j : Fin n, x j ^ 2 ≤ R})
    (hdisj : Disjoint (connectedComponentIn (V ∩ {x | ∑ j : Fin n, x j ^ 2 ≤ R}) a)
      {x | ∑ j : Fin n, x j ^ 2 = R}) :
    connectedComponentIn V a ⊆ V ∩ {x | ∑ j : Fin n, x j ^ 2 ≤ R} := by
  let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  let bdryB : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 = R}
  have hX_compact : IsCompact BX := by
    simpa [BX] using isCompact_sum_pow_le (n := n) (p := 1) le_rfl R
  have hVX_compact : IsCompact (V ∩ BX) := hX_compact.inter_left hV_closed
  have : CompactSpace (V ∩ BX : Set (Fin n → ℝ)) := isCompact_iff_compactSpace.mp hVX_compact
  let aY : (V ∩ BX : Set (Fin n → ℝ)) := ⟨a, ha⟩
  let BY : Set (V ∩ BX : Set (Fin n → ℝ)) := {y | y.val ∈ bdryB}
  have hBY_compact : IsCompact BY := by
    have hcont : Continuous fun y : (V ∩ BX : Set (Fin n → ℝ)) => ∑ j : Fin n, y.val j ^ 2 :=
      continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp continuous_subtypeVal).pow 2
    exact (isClosed_eq hcont continuous_const).isCompact
  -- By Šura-Bura compactness, some clopen neighborhood `W` of `aY` in `V ∩ BX` misses `∂B_R`.
  let ιC := {W : Set (V ∩ BX : Set (Fin n → ℝ)) // IsClopen W ∧ aY ∈ W}
  have : Nonempty ιC := ⟨⟨Set.univ, isClopen_univ, Set.mem_univ _⟩⟩
  have hdir : Directed (· ⊇ ·) (fun W : ιC => W.val) := fun W₁ W₂ =>
    ⟨⟨W₁.val ∩ W₂.val, W₁.property.1.inter W₂.property.1, W₁.property.2, W₂.property.2⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩
  have hdisj_iInter : Disjoint BY (⋂ W : ιC, W.val) := by
    rw [← connectedComponent_eq_iInter_isClopen aY, Set.disjoint_left]
    intro y hyB hyC
    have hconn_img : IsConnected (Subtype.val '' connectedComponent aY) :=
      isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn
    have hsub_VX : Subtype.val '' connectedComponent aY ⊆ V ∩ BX := by
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    have hsub_cc : Subtype.val '' connectedComponent aY ⊆ connectedComponentIn (V ∩ BX) a :=
      hconn_img.isPreconnected.subset_connectedComponentIn
        ⟨aY, mem_connectedComponent, rfl⟩ hsub_VX
    exact Set.disjoint_left.mp hdisj (hsub_cc ⟨y, hyC, rfl⟩) hyB
  obtain ⟨⟨W, hW_clopen, haW⟩, hdisjW⟩ :=
    hBY_compact.elim_directed_family_closed (fun W : ιC => W.val)
      (fun W => W.property.1.isClosed) hdisj_iInter hdir
  -- Push `W` into `ℝ^n`; since `W` misses `∂B_R`, its image `W'` is clopen in `V`.
  let W' : Set (Fin n → ℝ) := Subtype.val '' W
  have hW'_compact : IsCompact W' := hW_clopen.isClosed.isCompact.image continuous_subtypeVal
  have hO2_open : IsOpen W'ᶜ := hW'_compact.isClosed.isOpen_compl
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hW_clopen.isOpen
  have hBR_int_open : IsOpen {x : Fin n → ℝ | ∑ j : Fin n, x j ^ 2 < R} :=
    isOpen_lt (continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).pow 2)
      continuous_const
  let O₁ : Set (Fin n → ℝ) := O ∩ {x : Fin n → ℝ | ∑ j : Fin n, x j ^ 2 < R}
  have hO₁_open : IsOpen O₁ := hO_open.inter hBR_int_open
  have hW'_eq : W' = V ∩ O₁ := by
    ext x
    constructor
    · rintro ⟨y, hyW, rfl⟩
      have hyO : y.val ∈ O := by
        rw [← hO_eq] at hyW
        exact hyW
      have hnotB : y ∉ BY := fun hB => Set.disjoint_left.mp hdisjW hB hyW
      have hlt : ∑ j : Fin n, y.val j ^ 2 < R := lt_of_le_of_ne y.property.2 hnotB
      exact ⟨y.property.1, hyO, hlt⟩
    · rintro ⟨hxV, hxO, hxlt⟩
      have hxX : x ∈ BX := show ∑ j : Fin n, x j ^ 2 ≤ R from le_of_lt hxlt
      have hmemW : (⟨x, hxV, hxX⟩ : (V ∩ BX : Set (Fin n → ℝ))) ∈ W := by
        rw [← hO_eq]
        exact hxO
      exact ⟨⟨x, hxV, hxX⟩, hmemW, rfl⟩
  have hcc_sub : connectedComponentIn V a ⊆ W' := by
    have hpc : IsPreconnected (connectedComponentIn V a) := isPreconnected_connectedComponentIn
    have hcov : connectedComponentIn V a ⊆ O₁ ∪ W'ᶜ := fun z hz => by
      by_cases h : z ∈ W'
      · exact Or.inl ((Set.ext_iff.mp hW'_eq z).mp h).2
      · exact Or.inr h
    have haO1 : a ∈ O₁ := ((Set.ext_iff.mp hW'_eq a).mp ⟨aY, haW, rfl⟩).2
    have hnot_r : ¬ (connectedComponentIn V a ∩ W'ᶜ).Nonempty := by
      intro hne_r
      obtain ⟨z, hzcc, hz1, hz2⟩ :=
        hpc O₁ W'ᶜ hO₁_open hO2_open hcov
          ⟨a, mem_connectedComponentIn ha.1, haO1⟩ hne_r
      exact hz2 ((Set.ext_iff.mp hW'_eq z).mpr ⟨connectedComponentIn_subset V a hzcc, hz1⟩)
    intro z hz
    by_contra hznot
    exact hnot_r ⟨z, hz, hznot⟩
  have hW'_sub : W' ⊆ V ∩ BX := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  exact hcc_sub.trans hW'_sub

/-- A real algebraic variety of degree at most `d` intersected with a closed Euclidean ball
`{x | ∑ j, x j ^ 2 ≤ R}` has at most `2 * (2 * max d 2 + 1) ^ n` connected components. -/
theorem compBound_variety_inter_ball {n d k : ℕ}
    (h : Fin k → MvPolynomial (Fin n) ℝ) (hd : ∀ r, (h r).totalDegree ≤ d)
    (R : ℝ) :
    CompBound ({x : Fin n → ℝ | ∀ r : Fin k, eval x (h r) = 0} ∩
        {x : Fin n → ℝ | ∑ j : Fin n, x j ^ 2 ≤ R})
      (2 * (2 * max d 2 + 1) ^ n) := by
  classical
  let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  let V : Set (Fin n → ℝ) := {x | ∀ r : Fin k, eval x (h r) = 0}
  intro F hF
  have hV_closed : IsClosed V := by
    have hV_eq : V = ⋂ r : Fin k, {x : Fin n → ℝ | eval x (h r) = 0} := by
      ext x
      simp [V]
    rw [hV_eq]
    exact isClosed_iInter fun r => isClosed_eq (continuous_eval (h r)) continuous_const
  let bdryB : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 = R}
  let F₁ : Finset (Fin n → ℝ) :=
    F.filter fun a => Disjoint (connectedComponentIn (V ∩ BX) a) bdryB
  let F₂ : Finset (Fin n → ℝ) :=
    F.filter fun a => ¬ Disjoint (connectedComponentIn (V ∩ BX) a) bdryB
  have hF_split : #F = #F₁ + #F₂ := by
    have hunion : F₁ ∪ F₂ = F := by
      ext a
      simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Part 1: Interior components (`F₁`) stay separated in the full variety `V`.
  have hF₁_bound : #F₁ ≤ (2 * max d 2 + 1) ^ n := by
    have hF₁_V : ∀ a ∈ F₁, ∀ r : Fin k, eval a (h r) = 0 := fun a ha =>
      (hF.subset a (Finset.mem_filter.mp ha).1).1
    have hF₁_sep : ∀ a ∈ F₁, ∀ b ∈ F₁, a ≠ b → b ∉ connectedComponentIn V a := by
      intro a ha b hb hab hmemV
      have haF : a ∈ F := (Finset.mem_filter.mp ha).1
      have hbF : b ∈ F := (Finset.mem_filter.mp hb).1
      have haDisj : Disjoint (connectedComponentIn (V ∩ BX) a) bdryB := (Finset.mem_filter.mp ha).2
      have hcc_in_VX : connectedComponentIn V a ⊆ V ∩ BX :=
        connectedComponentIn_subset_ball_of_disjoint_sphere hV_closed (hF.subset a haF) haDisj
      have hb_VX : b ∈ connectedComponentIn (V ∩ BX) a :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hF.subset a haF).1) hcc_in_VX hmemV
      exact hF.separated a haF b hbF hab hb_VX
    exact (card_components_mvPolyZero_le h hd F₁ hF₁_V hF₁_sep).trans
      (Nat.pow_le_pow_left (by omega) n)
  -- Part 2: Boundary-meeting components (`F₂`) yield separated points in the variety `V ∩ ∂B_R`.
  have hF₂_bound : #F₂ ≤ (2 * max d 2 + 1) ^ n := by
    have hz_ex : ∀ a ∈ F₂, ∃ z : Fin n → ℝ, z ∈ connectedComponentIn (V ∩ BX) a ∧ z ∈ bdryB := by
      intro a ha
      exact Set.not_disjoint_iff.mp (Finset.mem_filter.mp ha).2
    let zMap : {a // a ∈ F₂} → (Fin n → ℝ) := fun a => (hz_ex a.val a.property).choose
    have hz_cc : ∀ a : {a // a ∈ F₂}, zMap a ∈ connectedComponentIn (V ∩ BX) a.val :=
      fun a => (hz_ex a.val a.property).choose_spec.1
    have hz_B : ∀ a : {a // a ∈ F₂}, zMap a ∈ bdryB :=
      fun a => (hz_ex a.val a.property).choose_spec.2
    have hz_inj : Function.Injective zMap := by
      intro a b hEq
      have haF : a.val ∈ F := (Finset.mem_filter.mp a.property).1
      have hbF : b.val ∈ F := (Finset.mem_filter.mp b.property).1
      exact Subtype.ext (hF.eq_of_mem_connectedComponentIn haF hbF (hz_cc a) (hEq ▸ hz_cc b))
    let hExt : Fin (k + 1) → MvPolynomial (Fin n) ℝ := fun r =>
      if hr : r.val < k then h ⟨r.val, hr⟩ else (∑ j : Fin n, X j ^ 2) - C R
    have hhExt_deg : ∀ r : Fin (k + 1), (hExt r).totalDegree ≤ max d 2 := by
      intro r
      by_cases hr : r.val < k
      · simp only [hExt, dite_eq_left hr]
        exact (hd _).trans (le_max_left d 2)
      · simp only [hExt, dite_eq_right hr]
        have hsum_deg : (∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ 2).totalDegree ≤ 2 := by
          refine totalDegree_finsetSum_le fun j _ => ?_
          rw [totalDegree_X_pow]
        have hsub_deg :
            ((∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ 2) - C R).totalDegree ≤ 2 :=
          (totalDegree_sub _ _).trans (max_le hsum_deg (by simp))
        exact hsub_deg.trans (le_max_right d 2)
    have hVext_eq : {x : Fin n → ℝ | ∀ r : Fin (k + 1), eval x (hExt r) = 0} = V ∩ bdryB := by
      ext x
      constructor
      · intro hx
        refine ⟨fun r => ?_, ?_⟩
        · have hr := hx r.castSucc
          simp only [hExt, dite_eq_left r.isLt, Fin.val_castSucc, Fin.eta] at hr
          exact hr
        · have hlast := hx (Fin.last k)
          have hnot : ¬ (Fin.last k).val < k := by simp
          simp only [hExt, dite_eq_right hnot, map_sub, map_sum, map_pow, eval_X, eval_C] at hlast
          change ∑ j : Fin n, x j ^ 2 = R
          linarith
      · rintro ⟨hxV, hxB⟩ r
        by_cases hr : r.val < k
        · simp only [hExt, dite_eq_left hr]
          exact hxV ⟨r.val, hr⟩
        · simp only [hExt, dite_eq_right hr, map_sub, map_sum, map_pow, eval_X, eval_C]
          have hsq : ∑ j : Fin n, x j ^ 2 = R := hxB
          linarith
    let Z : Finset (Fin n → ℝ) := Finset.univ.image zMap
    have hZ_card : #Z = #F₂ := by
      rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_coe]
    have hZ_V : ∀ z ∈ Z, ∀ r : Fin (k + 1), eval z (hExt r) = 0 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
      exact (Set.ext_iff.mp hVext_eq (zMap a)).mpr
        ⟨(connectedComponentIn_subset _ _ (hz_cc a)).1, hz_B a⟩
    have hZ_sep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ →
        z₂ ∉ connectedComponentIn
          {x : Fin n → ℝ | ∀ r : Fin (k + 1), eval x (hExt r) = 0} z₁ := by
      intro z₁ hz₁ z₂ hz₂ hne hconn
      rcases Finset.mem_image.mp hz₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨b, _, rfl⟩
      have hab : a.val ≠ b.val := fun h => hne (by rw [Subtype.ext h])
      rw [hVext_eq] at hconn
      have hsub_VX : V ∩ bdryB ⊆ V ∩ BX := fun x ⟨hxV, hxB⟩ => ⟨hxV, le_of_eq hxB⟩
      have hconn_VX : zMap b ∈ connectedComponentIn (V ∩ BX) (zMap a) :=
        connectedComponentIn_mono (zMap a) hsub_VX hconn
      have hzb_a : zMap b ∈ connectedComponentIn (V ∩ BX) a.val := by
        rw [connectedComponentIn_eq (hz_cc a)]
        exact hconn_VX
      have haF : a.val ∈ F := (Finset.mem_filter.mp a.property).1
      have hbF : b.val ∈ F := (Finset.mem_filter.mp b.property).1
      exact hab (hF.eq_of_mem_connectedComponentIn haF hbF hzb_a (hz_cc b))
    exact hZ_card ▸ card_components_mvPolyZero_le hExt hhExt_deg Z hZ_V hZ_sep
  omega

end VarietyInterBall

end Cslib.ForMathlib.MvPolynomial.WarrenZeroPatterns

end
