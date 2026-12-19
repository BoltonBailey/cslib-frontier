/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Padding
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Product

/-!
# From finite-scale capped seeds to Theorem 1.1 (`MainTheorem`)

Defines the finite-scale intermediate target `Cslib.Polyhedra.Hirsch.CapLemma` (using
`Cslib.Polyhedra.Hirsch.CappedSeed`) and proves the diagonalization step
`Cslib.Polyhedra.Hirsch.main_of_cap : CapLemma → MainTheorem`. Neither `CapLemma` nor
`MainTheorem` is proved unconditionally here (`#9001`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.CappedSeed`: a regular rational H-polytope at a single finite scale with
  subpolynomial dimension, controlled facet count, and polynomial distance lower bounds for both
  extreme and objective-separated vertex pairs.
* `Cslib.Polyhedra.Hirsch.CapLemma`: existence of `CappedSeed`s for every degree `≥ 2`, exponent
  `0 < η < 1`, sufficiently large scale `base ^ height`, and multiplicity `mult ≥ 1`.

## Main results

* `Cslib.Polyhedra.Hirsch.eventually_scale`: trapping powers of `base ≥ 2` between `n ^ lo` and
  `n ^ hi` whenever `lo < hi` and `0 < hi`.
* `Cslib.Polyhedra.Hirsch.main_regular_of_cap`: regular-presentation form of `main_of_cap`,
  retaining `InequalitySystem.IsRegular` for downstream LP reductions.
* `Cslib.Polyhedra.Hirsch.main_of_cap`: `CapLemma` implies `MainTheorem`
  ([OpenAI2026Hirsch, Theorem 1.1]).

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Statements` (`CappedSeed`, `CapLemma`) and
`OAI.Geometry.Hirsch.Asymptotics` of [OpenAI2026Hirsch] (source revision `3344da5`).
Internal diagonalization helpers (`accuracy*`, `exists_stage`, `StageBound`, `stage_of_cap`) are
`private`.

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Filter

namespace Cslib.Polyhedra.Hirsch

/-- A regular rational H-polytope at finite scale `scale` with multiplicity `mult`: dimension at
most `scale ^ eta`, facet count at most `mult * scale ^ (1 + eta)`, and `⌊scale ^ gamma⌋₊`-move
distance at least `mult * scale ^ degree` between gap-`1` vertices and at least
`mult * scale ^ (degree - 1) * max 0 (scale * gap - 8)` for every vertex pair. -/
@[expose] def CappedSeed (degree scale mult : ℕ) (eta gamma : ℝ) : Prop :=
  ∃ poly : RationalHPolytope, ∃ obj : poly.Objective, poly.sys.IsRegular ∧
    (poly.dimension : ℝ) ≤ (scale : ℝ) ^ eta ∧
    (poly.facetCount : ℝ) ≤ mult * (scale : ℝ) ^ (1 + eta) ∧
    ∀ first last : poly.V,
      (obj.gap first last = 1 → mult * scale ^ degree ≤
        poly.dist ⌊(scale : ℝ) ^ gamma⌋₊ first last) ∧
      mult * (scale : ℝ) ^ (degree - 1 : ℕ) * max 0 (scale * obj.gap first last - 8) ≤
        poly.dist ⌊(scale : ℝ) ^ gamma⌋₊ first last

/-- Intermediate finite-scale target of [OpenAI2026Hirsch] (`#9001`): for every `degree ≥ 2` and
`0 < eta < 1`, there exist `base ≥ 2` and `gamma > 0` yielding a `CappedSeed` at scale
`base ^ height` for all sufficiently large `height` and all `mult ≥ 1`. -/
@[expose] def CapLemma : Prop :=
  ∀ degree : ℕ, 2 ≤ degree → ∀ eta : ℝ, 0 < eta → eta < 1 →
    ∃ base : ℕ, 2 ≤ base ∧ ∃ gamma : ℝ, 0 < gamma ∧
      ∀ᶠ height : ℕ in atTop, ∀ mult : ℕ, 1 ≤ mult →
        CappedSeed degree (base ^ height) mult eta gamma

/-- For any positive exponent `exp`, `(n : ℝ) ^ exp` eventually exceeds any fixed real `bound`. -/
theorem eventually_power {exp : ℝ} (hp : 0 < exp) (bound : ℝ) :
    ∀ᶠ n : ℕ in atTop, bound ≤ (n : ℝ) ^ exp :=
  ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop bound)

/-- For `base ≥ 2`, `threshold`, and `lo < hi` with `0 < hi`, every large enough `n` admits a
power `base ^ height` (`height ≥ threshold`) trapped between `n ^ lo` and `n ^ hi`. -/
theorem eventually_scale {base : ℕ} (hb : 2 ≤ base) (threshold : ℕ)
    {lo hi : ℝ} (hhi : 0 < hi) (hh : lo < hi) :
    ∀ᶠ n : ℕ in atTop, ∃ height ≥ threshold,
      (n : ℝ) ^ lo ≤ (base ^ height : ℕ) ∧ (base ^ height : ℕ) ≤ (n : ℝ) ^ hi := by
  have hb' : 1 < (base : ℝ) := by exact_mod_cast hb
  by_cases hl : 0 < lo
  · filter_upwards [eventually_power hl ((base : ℝ) ^ threshold),
      eventually_mul_rpow_le_rpow hh base] with n hn hd
    obtain ⟨height, hle, hlt⟩ := exists_nat_pow_near ((one_le_pow₀ hb'.le).trans hn) hb'
    refine ⟨height + 1, ?_, by simpa using hlt.le, ?_⟩
    · by_contra! he
      exact (hn.trans_lt hlt).not_ge (pow_le_pow_right₀ hb'.le he.le)
    · rw [Nat.cast_pow, pow_succ']
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hd
  · filter_upwards [eventually_ge_atTop 1,
      eventually_power hhi ((base : ℝ) ^ threshold)] with n hn hup
    refine ⟨threshold, le_rfl, ?_, by simpa using hup⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (Real.rpow_le_one_of_one_le_of_nonpos hn1 (not_lt.mp hl)).trans
      (by simpa using one_le_pow₀ (n := threshold) hb'.le)

private def accuracy (stage : ℕ) : ℝ := 1 / (stage + 2 : ℝ)

private theorem accuracy_pos (stage : ℕ) : 0 < accuracy stage := by
  unfold accuracy
  positivity

private theorem accuracy_le_one (stage : ℕ) : accuracy stage ≤ 1 := by
  unfold accuracy
  apply (div_le_one (by positivity)).mpr
  linarith

private theorem accuracy_anti : Antitone accuracy := by
  intro first last hh
  unfold accuracy
  gcongr

private theorem exists_stage {eps : ℝ} (he : 0 < eps) (exp : ℝ) :
    ∃ stage : ℕ, accuracy stage ≤ eps ∧ exp ≤ stage := by
  obtain ⟨stage, hs⟩ := exists_nat_gt (max (1 / eps) exp)
  refine ⟨stage, ?_, (le_max_right _ _).trans hs.le⟩
  have hh := (div_le_iff₀ he).mp ((le_max_left _ _).trans hs.le)
  unfold accuracy
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

private def StageBound (moves n stage : ℕ) (ex : Example) : Prop :=
  ex.poly.sys.IsRegular ∧ ex.poly.facetCount = n ∧
    (ex.poly.dimension : ℝ) ≤ (n : ℝ) ^ accuracy stage ∧
    ∀ first last : ex.poly.V, (n : ℝ) ^ (accuracy stage - 1) ≤ ex.obj.gap first last →
      (n : ℝ) ^ (stage : ℝ) ≤ ex.poly.dist moves first last

private theorem stage_of_cap (cap : CapLemma) (moves : ℕ → ℕ) (hm : ∀ n, 0 < moves n)
    (sub : Subpolynomial moves) (stage : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ ex, StageBound (moves n) n stage ex := by
  have he : 0 < accuracy stage := accuracy_pos stage
  have he' : accuracy stage ≤ 1 := accuracy_le_one stage
  have hl : 0 < 1 - accuracy stage / 2 := by linarith
  have hh : 1 - accuracy stage / 2 < 1 - accuracy stage / 4 := by linarith
  have hb : (1 - accuracy stage / 4) * (1 + accuracy stage / 8) < 1 := by nlinarith
  obtain ⟨base, hbase, gamma, hg, hseed⟩ :=
    cap (2 * stage + 2) (by omega) (accuracy stage / 8) (by linarith) (by linarith)
  obtain ⟨threshold, hseed⟩ := eventually_atTop.mp hseed
  filter_upwards [eventually_ge_atTop 6, eventually_scale hbase threshold (hl.trans hh) hh,
    sub _ (mul_pos hl hg), eventually_mul_rpow_le_rpow hb 2,
    eventually_mul_rpow_le_rpow (show accuracy stage / 8 < accuracy stage by linarith) 3,
    eventually_power (half_pos he) 9] with n hn ⟨height, hheight, lower, upper⟩
      hmove hbudget hdim hgap
  let scale := base ^ height
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0 : ℝ) < n := by linarith
  have hs : (0 : ℝ) < scale := (Real.rpow_pos_of_pos hp _).trans_le lower
  obtain ⟨poly, obj, reg, hd, hf, cost⟩ := hseed height hheight 1 le_rfl
  have hallow : moves n ≤ ⌊(scale : ℝ) ^ gamma⌋₊ := by
    rw [Real.rpow_mul hp.le] at hmove
    exact Nat.le_floor (hmove.trans (Real.rpow_le_rpow (by positivity) lower hg.le))
  have hf' : 2 * poly.facetCount ≤ n := by
    rw [Real.rpow_mul hp.le, Real.rpow_one] at hbudget
    have hc := Real.rpow_le_rpow hs.le upper (show 0 ≤ 1 + accuracy stage / 8 by linarith)
    simp only [Nat.cast_one, one_mul] at hf
    exact_mod_cast (show 2 * (poly.facetCount : ℝ) ≤ n by linarith)
  obtain ⟨pad, hreg, hpd, hpf⟩ := polygon (n - poly.facetCount) (by omega)
  refine ⟨⟨poly.product pad, poly.productObjective pad obj⟩,
    poly.product_isRegular pad reg hreg, ?_, ?_, fun first last hsep => ?_⟩
  · rw [poly.product_facetCount pad reg hreg, hpf]
    omega
  · rw [poly.product_dimension pad, hpd, Nat.cast_add, Nat.cast_ofNat]
    have hsn : (scale : ℝ) ≤ n := upper.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hn'
        (show 1 - accuracy stage / 4 ≤ 1 by linarith))
    linarith [hd.trans (Real.rpow_le_rpow hs.le hsn (by linarith)),
      Real.one_le_rpow hn' (show 0 ≤ accuracy stage / 8 by linarith)]
  · rw [poly.productObjective_gap] at hsep
    have hsep' : 9 ≤ (scale : ℝ) * obj.gap (poly.project pad first) (poly.project pad last) := by
      refine (hgap.trans_eq ?_).trans (mul_le_mul lower hsep (by positivity) hs.le)
      rw [← Real.rpow_add hp]
      congr 1
      ring
    have hpow : (stage : ℝ) ≤ (1 - accuracy stage / 2) * (2 * stage + 1 : ℕ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) stage]
    have hc := (cost (poly.project pad first) (poly.project pad last)).2
    simp only [Nat.cast_one, one_mul] at hc
    calc
      (n : ℝ) ^ (stage : ℝ) ≤ (n : ℝ) ^ ((1 - accuracy stage / 2) * (2 * stage + 1 : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le hn' hpow
      _ ≤ (scale : ℝ) ^ (2 * stage + 1) := by
        rw [Real.rpow_mul hp.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) lower _
      _ ≤ (scale : ℝ) ^ (2 * stage + 1) *
            max 0 (scale * obj.gap (poly.project pad first) (poly.project pad last) - 8) :=
        le_mul_of_one_le_right (by positivity) (le_max_of_le_right (by linarith))
      _ ≤ _ := hc.trans (Nat.cast_le.mpr ((poly.dist_anti reg (hm n) hallow _ _).trans
        (poly.product_dist pad reg hreg (hm n) first last)))

/-- Regular-presentation version of `main_of_cap`: `CapLemma` produces a family of `Example`s whose
inequality systems are eventually regular (`IsRegular`), with connected edge graphs, exact facet
count `n`, subpolynomial dimension, and superpolynomial `moves n`-face-graph distances. -/
theorem main_regular_of_cap (cap : CapLemma) :
    ∀ moves : ℕ → ℕ, (∀ n, 0 < moves n) → Subpolynomial moves →
      ∃ family : ℕ → Example,
        (∀ᶠ n in atTop, let poly := (family n).poly
          poly.sys.IsRegular ∧ (faceGraph poly.body 1).Connected ∧ poly.facetCount = n) ∧
        Subpolynomial (fun n => (family n).poly.dimension) ∧
        Superpolynomial (fun n => (family n).poly.dist (moves n)
          (family n).obj.high (family n).obj.low) ∧
        ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
          ∀ first last : (family n).poly.V, (n : ℝ) ^ (-alpha) ≤ (family n).obj.gap first last →
            (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last := by
  classical
  intro moves hm sub
  let good := fun n stage => ∃ ex, StageBound (moves n) n stage ex
  have hev : ∀ stage, ∀ᶠ n in atTop, good n stage := stage_of_cap cap moves hm sub
  let level := fun n => Nat.findGreatest (good n) n
  obtain ⟨_, defaultEx, _⟩ := (hev 0).exists
  let family := fun n => if hh : good n (level n) then hh.choose else defaultEx
  have hlevel : ∀ stage, ∀ᶠ n in atTop,
      stage ≤ level n ∧ StageBound (moves n) n (level n) (family n) := by
    intro stage
    filter_upwards [hev stage, eventually_ge_atTop stage] with n hn hle
    have hh : good n (level n) := Nat.findGreatest_spec hle hn
    exact ⟨Nat.le_findGreatest hle hn, by simpa [family, hh] using hh.choose_spec⟩
  have separated : ∀ alpha : ℝ, alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ first last : (family n).poly.V, (n : ℝ) ^ (-alpha) ≤ (family n).obj.gap first last →
        (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last := by
    intro alpha ha exponent
    obtain ⟨stage, hs, he⟩ := exists_stage (sub_pos.mpr ha) exponent
    filter_upwards [hlevel stage, eventually_ge_atTop 1] with n hn hp first last hgap
    have hp' : (1 : ℝ) ≤ n := by exact_mod_cast hp
    have hh := (accuracy_anti hn.1).trans hs
    have hsep := (Real.rpow_le_rpow_of_exponent_le hp'
      (show accuracy (level n) - 1 ≤ -alpha by linarith)).trans hgap
    exact (Real.rpow_le_rpow_of_exponent_le hp' (he.trans (Nat.cast_le.mpr hn.1))).trans
      (hn.2.2.2.2 first last hsep)
  refine ⟨family, ?_, ?_, ?_, fun alpha _ ha => separated alpha ha⟩
  · filter_upwards [hlevel 0] with n hn
    exact ⟨hn.2.1, (family n).poly.connected hn.2.1 le_rfl, hn.2.2.1⟩
  · intro eps he
    obtain ⟨stage, hs, _⟩ := exists_stage he 0
    filter_upwards [hlevel stage, eventually_ge_atTop 1] with n hn hp
    exact hn.2.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp)
      ((accuracy_anti hn.1).trans hs))
  · intro exponent
    filter_upwards [separated 0 zero_lt_one exponent] with n hn
    exact hn _ _ (by simp [RationalHPolytope.Objective.gap_extremes])

/-- A step toward [OpenAI2026Hirsch, Theorem 1.1] (`#9001`): `CapLemma`, which is not proved here,
implies `MainTheorem` by diagonalizing across stages and padding facet counts with polygons. -/
theorem main_of_cap (cap : CapLemma) : MainTheorem := by
  intro moves hm sub
  obtain ⟨family, hf, hd, hh, hs⟩ := main_regular_of_cap cap moves hm sub
  refine ⟨family, ?_, hd, hh, hs⟩
  filter_upwards [hf] with n ⟨hreg, hconn, hfac⟩
  exact ⟨hreg.isSimple, hconn, hfac⟩

end Cslib.Polyhedra.Hirsch
