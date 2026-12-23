/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.HarmonicMean
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Fibers
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Korten's harmonic mean transform

The harmonic mean transform of a function on the cube (`harmonicTransform`,
[Korten, Definition 5][Korten2026]) projects the function to a set of selected coordinates and takes
the harmonic mean (`Cslib.harmonicMean`) of the projection. It is the harmonic mean of the marginal
on the selected coordinates (`harmonicTransform_eq_harmonicMean_coordinateMarginal`), and it is
concave in the function, antitone in the selected set and at most the mean
[Korten, Corollary 1][Korten2026]. Korten's inequality bounds the expected square root of a function
by the expected square root of its transform at a random set containing each coordinate with
probability `1 / 4` [Korten, Lemma 12][Korten2026]
(`expect_sqrt_le_bernoulliAverage_sqrt_harmonicTransform`), which gives the sampling estimate in the
proof of Lemma 10 (`le_bernoulliAverage_le_harmonicTransform`). The sparse sampling conclusion of
Lemma 10 is `BitString.le_bernoulliAverage_le_harmonicTransform_of_rpow`.

## Main definitions

* `Cslib.BitString.harmonicTransform`: Korten's harmonic mean transform.

## Main results

* `Cslib.BitString.concaveOn_harmonicTransform`,
  `Cslib.BitString.harmonicTransform_antitone`,
  `Cslib.BitString.harmonicTransform_le_expect`: the transform is concave in the function,
  antitone in the selected set, and at most the mean.
* `Cslib.BitString.expect_sqrt_le_bernoulliAverage_sqrt_harmonicTransform`: Korten's
  inequality.
* `Cslib.BitString.le_bernoulliAverage_le_harmonicTransform`: the sampling estimate of Lemma 10.

## References

* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
-/

@[expose] public section

namespace Cslib.BitString

open scoped BigOperators
open Finset

/-! ### The harmonic mean transform

A coordinate set is its Boolean membership function. The transform is represented on the full cube:
`projectionAverage f selected` depends only on the selected coordinates, and averaging on the full
cube gives each projected pattern the same multiplicity, so its harmonic mean is the harmonic mean
over the projected patterns (`harmonicTransform_eq_harmonicMean_coordinateMarginal`). -/

/-- Korten's harmonic mean transform [Korten, Definition 5][Korten2026]: the harmonic mean of the
projection of `f` to the selected coordinates, represented on the full cube. -/
noncomputable def harmonicTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (selected : ι → Bool) : ℝ :=
  harmonicMean (projectionAverage f selected)

/-- An equivalence of coordinate types commutes with the harmonic transform. -/
theorem harmonicTransform_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (f : (κ → Bool) → ℝ)
    (s : ι → Bool) :
    harmonicTransform (fun y => f (fun j => y (e.symm j))) s =
      harmonicTransform f (fun j => s (e.symm j)) :=
  (congrArg harmonicMean (funext (projectionAverage_reindex e f s))).trans
    (harmonicMean_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _)

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The transform agrees with Definition 5 on the actual projected cube;
repeating each pattern on the full cube does not change its harmonic mean. -/
theorem harmonicTransform_eq_harmonicMean_coordinateMarginal
    (f : (ι → Bool) → ℝ) (selected : ι → Bool) :
    harmonicTransform f selected = harmonicMean (coordinateMarginal f selected) := by
  have hz : (∃ x, projectionAverage f selected x = 0) ↔ ∃ z, coordinateMarginal f selected z = 0 :=
    ⟨fun ⟨x, hx⟩ => ⟨fun i => x i, by rwa [← projectionAverage_eq_coordinateMarginal]⟩,
      fun ⟨z, hz⟩ => ⟨completePattern selected (fun _ => false) z,
        (projectionAverage_eq_coordinateMarginal _ _ _).trans <|
          (congrArg _ (funext fun i => dite_eq_left i.property)).trans hz⟩⟩
  simp only [harmonicTransform, harmonicMean, hz, expect_comp_projectionAverage]

/-- Lemma 11 on the selected-coordinate cube, with nonnegative weights of mean one. -/
theorem harmonicTransform_variational {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (selected : ι → Bool) :
    harmonicTransform f selected = sInf {a : ℝ |
      ∃ w : ({i // selected i = true} → Bool) → ℝ,
        (∀ z, 0 ≤ w z) ∧ (𝔼 z, w z) = 1 ∧
          (𝔼 z, coordinateMarginal f selected z * w z ^ 2) = a} := by
  rw [harmonicTransform_eq_harmonicMean_coordinateMarginal]
  exact harmonicMean_variational fun _ => Finset.expect_nonneg fun _ _ => hf _

/-- The harmonic transform is nonnegative on nonnegative functions. -/
theorem harmonicTransform_nonneg {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (selected : ι → Bool) : 0 ≤ harmonicTransform f selected :=
  harmonicMean_nonneg (projectionAverage_nonneg hf selected)

/-- Constants are fixed by the harmonic transform. -/
theorem harmonicTransform_const (c : ℝ) (selected : ι → Bool) :
    harmonicTransform (fun _ => c) selected = c :=
  (congrArg harmonicMean (funext fun _ => by simp [projectionAverage])).trans
    (harmonicMean_const c)

/-- Selecting no coordinates gives the ordinary mean. -/
theorem harmonicTransform_empty (f : (ι → Bool) → ℝ) :
    harmonicTransform f (fun _ => false) = 𝔼 x, f x :=
  (congrArg harmonicMean (funext fun _ => by simp only [projectionAverage, resample_false])).trans
    (harmonicMean_const _)

/-- Selecting all coordinates gives the harmonic mean of the original function. -/
theorem harmonicTransform_full (f : (ι → Bool) → ℝ) :
    harmonicTransform f (fun _ => true) = harmonicMean f :=
  congrArg harmonicMean <| funext fun _ => by
    simp only [projectionAverage, resample_true, Fintype.expect_const]

/-- **The transform is concave in the function** [Korten, Corollary 1][Korten2026]: for every
selected set, it is concave on nonnegative functions. -/
theorem concaveOn_harmonicTransform (selected : ι → Bool) :
    ConcaveOn ℝ (Set.Ici 0) (fun f : (ι → Bool) → ℝ => harmonicTransform f selected) := by
  refine ⟨convex_Ici 0, fun f hf g hg a b ha hb hab => ?_⟩
  have he : projectionAverage (a • f + b • g) selected =
      a • projectionAverage f selected + b • projectionAverage g selected := funext fun x => by
    simp only [projectionAverage, Pi.add_apply, Pi.smul_apply, smul_eq_mul, expect_add_distrib,
      ← mul_expect]
  simpa only [harmonicTransform, he] using concaveOn_harmonicMean.2
    (projectionAverage_nonneg hf selected) (projectionAverage_nonneg hg selected) ha hb hab

private theorem harmonicTransform_midpoint {f g : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (selected : ι → Bool) :
    (harmonicTransform f selected + harmonicTransform g selected) / 2 ≤
      harmonicTransform (fun x => (f x + g x) / 2) selected := by
  have he : (2⁻¹ : ℝ) • f + (2⁻¹ : ℝ) • g = fun x => (f x + g x) / 2 := funext fun _ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, ← add_div]
  simpa only [one_div, he, smul_eq_mul, inv_mul_eq_div, ← add_div] using
    (concaveOn_harmonicTransform selected).2 hf hg one_half_pos.le one_half_pos.le (add_halves 1)

end

/-! ### Splitting off the first coordinate

The proofs of the antitonicity of the transform and of Korten's Lemma 12 are inductions on the
dimension, on the cube `Fin n → Bool`, which split off the first coordinate. -/

private theorem resample_cons {n : ℕ} (s y x : Fin n → Bool) (a b c : Bool) :
    resample (Fin.cons a s : Fin (n + 1) → Bool) (Fin.cons b y) (Fin.cons c x) =
      Fin.cons (if a then c else b) (resample s y x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [resample, Set.piecewise]

theorem projectionAverage_cons_false {n : ℕ}
    (f : (Fin (n + 1) → Bool) → ℝ) (selected x : Fin n → Bool) (b : Bool) :
    projectionAverage f (Fin.cons false selected) (Fin.cons b x) =
      projectionAverage (fun x => (f (Fin.cons false x) + f (Fin.cons true x)) / 2)
        selected x := by
  rw [projectionAverage, Fin.expect_univ_cons_bool]
  simp only [resample_cons, Bool.false_eq_true, ite_false, ← expect_div, expect_add_distrib,
    projectionAverage]

theorem projectionAverage_cons_true {n : ℕ}
    (f : (Fin (n + 1) → Bool) → ℝ) (selected x : Fin n → Bool) (b : Bool) :
    projectionAverage f (Fin.cons true selected) (Fin.cons b x) =
      projectionAverage (fun x => f (Fin.cons b x)) selected x := by
  rw [projectionAverage, Fin.expect_univ_cons_bool]
  simp only [resample_cons, ite_true, add_div, add_halves, projectionAverage]

theorem harmonicTransform_cons_false {n : ℕ}
    (f : (Fin (n + 1) → Bool) → ℝ) (selected : Fin n → Bool) :
    harmonicTransform f (Fin.cons false selected) =
      harmonicTransform
        (fun x => (f (Fin.cons false x) + f (Fin.cons true x)) / 2) selected := by
  rw [harmonicTransform, ← harmonicMean_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))]
  simp only [Fin.consEquiv_apply, projectionAverage_cons_false, harmonicTransform, harmonicMean,
    Fintype.expect_prod_type, Fintype.expect_const, Prod.exists, exists_const]

theorem harmonicTransform_cons_true {n : ℕ}
    {f : (Fin (n + 1) → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (selected : Fin n → Bool) :
    harmonicTransform f (Fin.cons true selected) =
      2 * harmonicTransform (fun x => f (Fin.cons false x)) selected *
        harmonicTransform (fun x => f (Fin.cons true x)) selected /
      (harmonicTransform (fun x => f (Fin.cons false x)) selected +
        harmonicTransform (fun x => f (Fin.cons true x)) selected) := by
  rw [harmonicTransform, ← harmonicMean_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))]
  simpa only [Function.comp_def, Fin.consEquiv_apply, projectionAverage_cons_true,
    harmonicTransform] using
    harmonicMean_pair fun b => projectionAverage_nonneg (fun x => hf (Fin.cons b x)) selected

/-! ### The transform is antitone in the selected set -/

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Selecting more coordinates decreases the harmonic transform**
[Korten, Corollary 1][Korten2026]. -/
theorem harmonicTransform_antitone {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Antitone (harmonicTransform f) := by
  have hfin : ∀ {n : ℕ} {g : (Fin n → Bool) → ℝ}, (∀ x, 0 ≤ g x) →
      Antitone (harmonicTransform g) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ => le_of_eq (congrArg _ (Subsingleton.elim _ _))
    | succ n ih =>
      intro g hg r s hrs
      obtain ⟨⟨rb, r⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective r
      obtain ⟨⟨sb, s⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective s
      have htail : r ≤ s := fun i => hrs i.succ
      have h0 : ∀ x, 0 ≤ g (Fin.cons false x) := fun x => hg _
      have h1 : ∀ x, 0 ≤ g (Fin.cons true x) := fun x => hg _
      have havg : ∀ x, 0 ≤ (g (Fin.cons false x) + g (Fin.cons true x)) / 2 :=
        fun x => div_nonneg (add_nonneg (h0 x) (h1 x)) zero_le_two
      have h0s := harmonicTransform_nonneg h0 s
      have h1s := harmonicTransform_nonneg h1 s
      cases rb <;> cases sb
      · simpa only [Fin.consEquiv_apply, harmonicTransform_cons_false] using ih havg htail
      · simp only [Fin.consEquiv_apply, harmonicTransform_cons_true hg,
          harmonicTransform_cons_false]
        rw [← harmonicMean_bool h0s h1s]
        refine (harmonicMean_le_expect (Bool.rec h0s h1s)).trans ?_
        rw [Fintype.expect_bool]
        exact (harmonicTransform_midpoint h0 h1 s).trans (ih havg htail)
      · exact absurd (hrs 0) (by simp)
      · simp only [Fin.consEquiv_apply, harmonicTransform_cons_true hg]
        rw [← harmonicMean_bool h0s h1s,
          ← harmonicMean_bool (harmonicTransform_nonneg h0 r) (harmonicTransform_nonneg h1 r)]
        exact harmonicMean_mono (Bool.rec h0s h1s) (Bool.rec (ih h0 htail) (ih h1 htail))
  intro s t hst
  let e := (Fintype.equivFin ι).symm
  simpa only [harmonicTransform_reindex, Equiv.apply_symm_apply] using
    hfin (g := fun y => f (fun j => y (e.symm j))) (fun _ => hf _)
      (show (fun j => s (e j)) ≤ fun j => t (e j) from fun j => hst (e j))

/-- The harmonic transform is at most the ordinary mean [Korten, Corollary 1][Korten2026]. -/
theorem harmonicTransform_le_expect {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (selected : ι → Bool) : harmonicTransform f selected ≤ 𝔼 x, f x :=
  harmonicTransform_empty f ▸ harmonicTransform_antitone hf fun _ => Bool.false_le _

/-! ### Korten's harmonic mean inequality

The inequality [Korten, Lemma 12][Korten2026] follows from a scalar inequality by induction on the
dimension, using concavity of the harmonic mean. No strict-positivity assumption is needed. -/

/-- **Korten's harmonic mean inequality** [Korten, Lemma 12][Korten2026]: on the `1/4`-biased
coordinate cube, the mean square root of the harmonic transform dominates the uniform mean square
root of `f`. -/
theorem expect_sqrt_le_bernoulliAverage_sqrt_harmonicTransform {f : (ι → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, Real.sqrt (f x)) ≤
      bernoulliAverage (1 / 4) (fun selected => Real.sqrt (harmonicTransform f selected)) := by
  have hfin (n : ℕ) : ∀ {g : (Fin n → Bool) → ℝ}, (∀ x, 0 ≤ g x) → (𝔼 x, Real.sqrt (g x)) ≤
      bernoulliAverage (1 / 4) (fun s => Real.sqrt (harmonicTransform g s)) := by
    induction n with
    | zero =>
      intro g _
      obtain ⟨c, rfl⟩ : ∃ c, g = fun _ => c :=
        ⟨g Fin.elim0, funext fun _ => congrArg g (Subsingleton.elim _ _)⟩
      simp [harmonicTransform_const, bernoulliAverage_const]
    | succ n ih =>
      intro g hg
      rw [Fin.expect_univ_cons_bool, bernoulliAverage_cons]
      simp only [harmonicTransform_cons_false, ← bernoulliAverage_const_mul, ← bernoulliAverage_add]
      refine le_trans (b := bernoulliAverage (1 / 4) fun s =>
          1 / 2 * Real.sqrt (harmonicTransform (fun x => g (Fin.cons false x)) s) +
            1 / 2 * Real.sqrt (harmonicTransform (fun x => g (Fin.cons true x)) s)) ?_
        (bernoulliAverage_mono (by norm_num) (by norm_num) fun s => ?_)
      · simp only [bernoulliAverage_add, bernoulliAverage_const_mul]
        linarith [ih (fun x => hg (Fin.cons false x)), ih (fun x => hg (Fin.cons true x))]
      · rw [harmonicTransform_cons_true hg]
        refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (harmonicTransform_midpoint (fun _ => hg _) (fun _ => hg _) s)) (by norm_num)) le_rfl)
        set a := harmonicTransform (fun x => g (Fin.cons false x)) s
        set b := harmonicTransform (fun x => g (Fin.cons true x)) s
        have ha : 0 ≤ a := harmonicTransform_nonneg (fun _ => hg _) s
        have hb : 0 ≤ b := harmonicTransform_nonneg (fun _ => hg _) s
        rcases (add_nonneg ha hb).eq_or_lt with h | hp
        · simp [(add_eq_zero_iff_of_nonneg_left ha hb).mp h.symm]
        have hc : 0 < Real.sqrt ((a + b) / 2) := Real.sqrt_pos.mpr (by positivity)
        rw [show 2 * a * b / (a + b) = a * b / ((a + b) / 2) by field_simp,
          Real.sqrt_div (mul_nonneg ha hb), Real.sqrt_mul ha, ← mul_le_mul_iff_left₀ hc, add_mul,
          add_mul, mul_assoc (1 / 4 : ℝ), div_mul_cancel₀ _ hc.ne']
        nlinarith [Real.sq_sqrt (show 0 ≤ (a + b) / 2 by positivity), Real.sq_sqrt ha,
          Real.sq_sqrt hb, sq_nonneg (2 * Real.sqrt ((a + b) / 2) - (Real.sqrt a + Real.sqrt b))]
  let e := (Fintype.equivFin ι).symm
  simpa only [harmonicTransform_reindex e,
    bernoulliAverage_reindex e (1 / 4) (fun s => Real.sqrt (harmonicTransform f s)),
    Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl Bool))
      (fun x => Real.sqrt (f (fun j => x (e.symm j)))) (fun x => Real.sqrt (f x)) fun _ => rfl]
    using hfin (Fintype.card ι) (g := fun y => f (fun j => y (e.symm j))) fun _ => hf _

/-! ### Dense distributions and good coordinate projections

The first probability estimate in the proof of Korten's Lemma 10, before transference to a sparse
coordinate set. We use a pointwise density bound `B` instead of writing it as `2 ^ k`. -/

/-- Intermediate estimate in the proof of Lemma 10: a normalized density bounded
by `B` has harmonic transform at least `1 / (4 * B)` with probability at least
`1 / (2 * sqrt B)` under `1/4`-coordinate sampling. The `LightPatterns` module
transfers this estimate to sparse sampling. -/
theorem le_bernoulliAverage_le_harmonicTransform
    {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (hmean : (𝔼 x, f x) = 1)
    {B : ℝ} (hB : 1 ≤ B) (hbound : ∀ x, f x ≤ B) :
    1 / (2 * Real.sqrt B) ≤ bernoulliAverage (1 / 4)
      (fun selected => if 1 / (4 * B) ≤ harmonicTransform f selected then 1 else 0) := by
  have hBs : 0 < Real.sqrt B := Real.sqrt_pos.mpr (zero_lt_one.trans_le hB)
  have hlower : 1 / Real.sqrt B ≤ 𝔼 x, Real.sqrt (f x) := by
    rw [div_le_iff₀ hBs, ← hmean, expect_mul]
    exact expect_le_expect fun x _ => (Real.mul_self_sqrt (hf x)).symm.trans_le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hbound x)) (Real.sqrt_nonneg _))
  have hpoint (s : ι → Bool) : Real.sqrt (harmonicTransform f s) ≤
      1 / (2 * Real.sqrt B) + if 1 / (4 * B) ≤ harmonicTransform f s then 1 else 0 := by
    split_ifs with hs
    · have := Real.sqrt_le_sqrt (harmonicTransform_le_expect hf s)
      rw [hmean, Real.sqrt_one] at this
      linarith [show 0 ≤ 1 / (2 * Real.sqrt B) by positivity]
    · rw [add_zero, show 1 / (2 * Real.sqrt B) = Real.sqrt (1 / (4 * B)) by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul zero_le_four,
          (Real.sqrt_eq_iff_eq_sq zero_le_four zero_le_two).2 (by norm_num)]]
      exact Real.sqrt_le_sqrt (le_of_not_ge hs)
  have havg := bernoulliAverage_mono (p := 1 / 4) (by norm_num) (by norm_num) hpoint
  rw [bernoulliAverage_add, bernoulliAverage_const] at havg
  linarith [expect_sqrt_le_bernoulliAverage_sqrt_harmonicTransform hf,
    show 2 * (1 / (2 * Real.sqrt B)) = 1 / Real.sqrt B by field_simp]

/-- A positive transform lower bound bounds the fraction of light projected
patterns. The expectation ranges over the actual selected-coordinate cube. -/
theorem coordinateMarginal_light_fraction_le {f : (ι → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (selected : ι → Bool) {a b : ℝ} (ha : 0 < a)
    (ha' : a ≤ harmonicTransform f selected) (hb : 0 ≤ b) :
    (𝔼 z, if coordinateMarginal f selected z ≤ b then (1 : ℝ) else 0) ≤ b / a :=
  harmonicMean_light_fraction_le (fun _ => Finset.expect_nonneg fun _ _ => hf _) ha
    (harmonicTransform_eq_harmonicMean_coordinateMarginal f selected ▸ ha') hb

end

end Cslib.BitString
