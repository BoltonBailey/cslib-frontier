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
      (n : ℝ) ^ lo ≤ (base ^ height : ℕ) ∧ (base ^ height : ℕ) ≤ (n : ℝ) ^ hi :=
  have hb' : 1 < (base : ℝ) := by exact_mod_cast hb
  if hl : 0 < lo then ((eventually_power hl ((base : ℝ) ^ threshold)).and
    (eventually_mul_rpow_le_rpow hh base)).mono fun _ ⟨hn, hd⟩ =>
      (exists_nat_pow_near ((one_le_pow₀ hb'.le).trans hn) hb').elim fun height ⟨hle, hlt⟩ =>
        ⟨height + 1, ((pow_lt_pow_iff_right₀ hb').mp (hn.trans_lt hlt)).le, by simpa using hlt.le,
          by simpa [pow_succ'] using (mul_le_mul_of_nonneg_left hle (by positivity)).trans hd⟩
  else ((eventually_ge_atTop 1).and (eventually_power hhi ((base : ℝ) ^ threshold))).mono
    fun _ ⟨hn, hup⟩ => ⟨threshold, le_rfl,
      (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (not_lt.mp hl)).trans
        (by simpa using one_le_pow₀ (n := threshold) hb'.le), by simpa using hup⟩

private def accuracy (stage : ℕ) : ℝ := 1 / (stage + 2 : ℝ)

private theorem accuracy_pos (stage : ℕ) : 0 < accuracy stage := one_div_pos.mpr (by positivity)

private theorem accuracy_le_one (stage : ℕ) : accuracy stage ≤ 1 :=
  (div_le_one (by positivity)).mpr (by linarith)

private theorem accuracy_anti : Antitone accuracy :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem exists_stage {eps : ℝ} (he : 0 < eps) (exp : ℝ) :
    ∃ stage : ℕ, accuracy stage ≤ eps ∧ exp ≤ stage := by
  obtain ⟨stage, hs⟩ := exists_nat_gt (max (1 / eps) exp)
  refine ⟨stage, (div_le_iff₀ (by positivity)).mpr ?_, (le_max_right _ _).trans hs.le⟩
  linarith [(div_le_iff₀ he).mp ((le_max_left _ _).trans hs.le)]

private def StageBound (moves n stage : ℕ) (ex : Example) : Prop :=
  ex.poly.sys.IsRegular ∧ ex.poly.facetCount = n ∧
    (ex.poly.dimension : ℝ) ≤ (n : ℝ) ^ accuracy stage ∧
    ∀ first last : ex.poly.V, (n : ℝ) ^ (accuracy stage - 1) ≤ ex.obj.gap first last →
      (n : ℝ) ^ (stage : ℝ) ≤ ex.poly.dist moves first last

private theorem stage_of_cap (cap : CapLemma) (moves : ℕ → ℕ) (hm : ∀ n, 0 < moves n)
    (sub : Subpolynomial moves) (stage : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ ex, StageBound (moves n) n stage ex := by
  let e := accuracy stage
  have ⟨he, he'⟩ : _ ∧ _ := ⟨accuracy_pos stage, accuracy_le_one stage⟩
  obtain ⟨base, hbase, gamma, hg, hseed⟩ :=
    cap (2 * stage + 2) (by omega) (e / 8) (by linarith) (by linarith)
  obtain ⟨threshold, hseed⟩ := eventually_atTop.mp hseed
  filter_upwards [eventually_ge_atTop 6, eventually_scale hbase threshold (by linarith)
      (by linarith : 1 - e / 2 < 1 - e / 4), sub _ (mul_pos (by linarith : 0 < 1 - e / 2) hg),
    eventually_mul_rpow_le_rpow (by nlinarith : (1 - e / 4) * (1 + e / 8) < 1) 2,
    eventually_mul_rpow_le_rpow (by linarith : e / 8 < e) 3, eventually_power (half_pos he) 9] with
      n hn ⟨height, hheight, lower, upper⟩ hmove hbudget hdim hgap
  let scale := base ^ height
  have ⟨hn', hp⟩ : (1 : ℝ) ≤ n ∧ (0 : ℝ) < n := ⟨Nat.one_le_cast.mpr (by omega), by positivity⟩
  have hs : (0 : ℝ) < scale := (Real.rpow_pos_of_pos hp _).trans_le lower
  obtain ⟨poly, obj, reg, hd, hf, cost⟩ := hseed height hheight 1 le_rfl
  have hf' : 2 * poly.facetCount ≤ n := by
    rw [Real.rpow_mul hp.le, Real.rpow_one] at hbudget
    exact_mod_cast (by linarith [Real.rpow_le_rpow hs.le upper (by linarith : 0 ≤ 1 + e / 8),
      (show (poly.facetCount : ℝ) ≤ _ by simpa using hf)] : 2 * (poly.facetCount : ℝ) ≤ n)
  obtain ⟨pad, hreg, hpd, hpf⟩ := polygon (n - poly.facetCount) (by omega)
  refine ⟨⟨poly.product pad, poly.productObjective pad obj⟩, poly.product_isRegular pad reg hreg,
    by simpa [poly.product_facetCount pad reg hreg, hpf] using Nat.add_sub_of_le (by omega),
    ?_, fun first last hsep => ?_⟩
  · rw [poly.product_dimension pad, hpd, Nat.cast_add, Nat.cast_ofNat]
    linarith [hd.trans (Real.rpow_le_rpow hs.le (upper.trans ((Real.rpow_le_rpow_of_exponent_le hn'
      (by linarith : 1 - e / 4 ≤ 1)).trans_eq (Real.rpow_one _))) (by linarith)),
      Real.one_le_rpow hn' (by linarith : 0 ≤ e / 8)]
  · let proj := poly.project pad
    have hsep' : 9 ≤ (scale : ℝ) * obj.gap (proj first) (proj last) :=
      ((show e / 2 = 1 - e / 2 + (e - 1) by ring) ▸ hgap).trans ((Real.rpow_add hp ..).trans_le
        (mul_le_mul lower (hsep.trans_eq (poly.productObjective_gap pad obj first last))
          (by positivity) hs.le))
    have hc := (cost (proj first) (proj last)).2
    simp only [Nat.cast_one, one_mul] at hc
    exact (((Real.rpow_le_rpow_of_exponent_le hn' (z := (1 - e / 2) * (2 * stage + 1 : ℕ)) (by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) stage])).trans
      ((Real.rpow_mul hp.le ..).trans_le
        ((Real.rpow_natCast ..).trans_le (pow_le_pow_left₀ (by positivity) lower _)))).trans
      (le_mul_of_one_le_right (by positivity) (le_max_of_le_right (by linarith)))).trans
      (hc.trans (Nat.cast_le.mpr ((poly.dist_anti reg (hm n) (Nat.le_floor <|
        (Real.rpow_mul hp.le .. ▸ hmove).trans (Real.rpow_le_rpow (by positivity) lower hg.le))
        (proj first) (proj last)).trans (poly.product_dist pad reg hreg (hm n) first last))))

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
            (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last := fun moves hm sub => by
  classical
  let good n stage := ∃ ex, StageBound (moves n) n stage ex
  let level n := Nat.findGreatest (good n) n
  let family n := if hh : good n (level n) then hh.choose
    else (stage_of_cap cap moves hm sub 0).exists.choose_spec.choose
  have hlevel s : ∀ᶠ n in atTop, s ≤ level n ∧ StageBound (moves n) n (level n) (family n) :=
    ((stage_of_cap cap moves hm sub s).and (eventually_ge_atTop s)).mono fun n ⟨hn, hle⟩ =>
      have hh : good n (level n) := Nat.findGreatest_spec hle hn
      ⟨Nat.le_findGreatest hle hn, by simpa [family, hh] using hh.choose_spec⟩
  have sep {a : ℝ} (ha : a < 1) (k : ℝ) := (exists_stage (sub_pos.mpr ha) k).elim fun s ⟨hs, he⟩ =>
    ((hlevel s).and (eventually_ge_atTop 1)).mono fun n ⟨hn, hp⟩ u v
      (hgap : (n : ℝ) ^ (-a) ≤ (family n).obj.gap u v) =>
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp)
        (he.trans (Nat.cast_le.mpr hn.1))).trans (hn.2.2.2.2 u v
        ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp)
          (by linarith [accuracy_anti hn.1])).trans hgap))
  exact ⟨family,
    (hlevel 0).mono fun n hn => ⟨hn.2.1, (family n).poly.connected hn.2.1 le_rfl, hn.2.2.1⟩,
    fun eps he => (exists_stage he 0).elim fun s ⟨hs, _⟩ => ((hlevel s).and
      (eventually_ge_atTop 1)).mono fun n ⟨hn, hp⟩ =>
      hn.2.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp)
        ((accuracy_anti hn.1).trans hs)),
    fun k => (sep zero_lt_one k).mono fun _ hn =>
      hn _ _ (by simp [RationalHPolytope.Objective.gap_extremes]), fun _ _ ha => sep ha⟩

/-- A step toward [OpenAI2026Hirsch, Theorem 1.1] (`#9001`): `CapLemma`, which is not proved here,
implies `MainTheorem` by diagonalizing across stages and padding facet counts with polygons. -/
theorem main_of_cap (cap : CapLemma) : MainTheorem := fun moves hm sub =>
  (main_regular_of_cap cap moves hm sub).imp fun _ ⟨hf, hd, hh, hs⟩ =>
    ⟨hf.mono fun _ ⟨hreg, hconn, hfac⟩ => ⟨hreg.isSimple, hconn, hfac⟩, hd, hh, hs⟩

end Cslib.Polyhedra.Hirsch
