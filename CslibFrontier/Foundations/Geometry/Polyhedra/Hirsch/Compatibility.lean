/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Parameters

/-!
# Envelope compatibility and plate construction

Formulates the envelope-compatibility condition `Cslib.Polyhedra.Hirsch.Layer.Setup.Compatible` on a
layer `Setup`, proves that any compatible `Setup.Result` yields a `Plate` for sufficiently large
carrier scale (`Cslib.Polyhedra.Hirsch.Layer.Setup.Result.plate`), and constructs a compatible
`Setup` from any strictly bent child `Shift` (`Cslib.Polyhedra.Hirsch.Layer.compatible`) in
[OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Setup.Compatible`: envelope-support conditions on a `Setup`'s
  shift profile, branch indicators, child shifts, and within-block affine offsets.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Setup.Result.plate`: a compatible `Setup.Result` yields a `Plate`
  for `c.lift a R` whenever the carrier scale `a` is sufficiently large.
* `Cslib.Polyhedra.Hirsch.Layer.compatible`: builds a compatible `Setup` with
  `cfg.child = shift.val` and `10 * cfg.delta < size` from a strictly bent child `Shift`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Compatibility` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace Cslib.Polyhedra.Hirsch.Layer

/-- Transfers `Supported` between pointwise equal functions. -/
private theorem Supported.congr {T : Type*} {time f g : T → ℝ} (hs : Supported time f)
    (he : ∀ t, f t = g t) : Supported time g := funext he ▸ hs

variable {N B L V C : ℕ} {code : Bundles L V}
  {time : Probe N B → ℝ} {block : Probe N B → ℕ} {site : Probe N B → Fin L}
  {atlas : Atlas code time block site C}

/-- Compatibility of a `Setup` with affine supporting envelopes: the price, first-kind, and
second-kind stencil terms are `Supported`, and each site offset is affine on every block. -/
structure Setup.Compatible (cfg : Setup atlas) : Prop where
  /-- The negated shift profile `-cfg.g` is `Supported` over `time`. -/
  price : Supported time (fun t => -cfg.g t)
  /-- For every branch `d`, `-cfg.g t - [d = t.2]` is `Supported` over `time`. -/
  first : ∀ d, Supported time (fun t => -cfg.g t - if d = t.2 then 1 else 0)
  /-- For every branch `d`, `cfg.child t ± cfg.lam` (minus when `d = t.2`) is `Supported`. -/
  second : ∀ d, Supported time (fun t => cfg.child t + if d = t.2 then -cfg.lam else cfg.lam)
  /-- For every site `s`, `cfg.offset · s` agrees with an affine line on each block. -/
  offset : ∀ s t, ∃ f : Line, ∀ u, block u = block t → cfg.offset u s = f (time u)

namespace Setup.Result

variable {cfg : Setup atlas} (res : cfg.Result) (c : Carrier time block) {R : ℝ}

/-- Every standard stencil bound function of a compatible `Setup.Result` becomes `Supported` under
`c.lift a R` for sufficiently large `a`. -/
private theorem ordinary (hg : cfg.Compatible) (hr : 0 ≤ R) (r : Stencil code B) :
    ∀ᶠ a : ℝ in atTop, Supported time (fun t => bound (res.data t) (c.lift a R t) t.2 r) := by
  have hd : ∀ᶠ a : ℝ in atTop, Supported time (c.lift a R) :=
    (eventually_ge_atTop 0).mono fun _ ha => c.supported ha hr
  let par := res.par
  rcases r with ⟨_ | d, _ | _, l⟩ | l | e
  · filter_upwards [hd] with a ha
    exact (ha.scale (a := 1 / 2) (by norm_num)).congr (fun _ => by simp [bound]; ring)
  · filter_upwards [hd] with a ha
    have h₁ := (ha.scale (a := 1 / 2) (by norm_num)).add (hg.price.scale par.sigpos.le)
    apply (h₁.add (Supported.const time (-3 * par.mu))).congr
    intro t
    simp only [bound, res.shift, par]
    ring
  · filter_upwards [hd] with a ha
    have h₁ := (ha.scale (a := 1 / 2) (by norm_num)).add ((hg.first d).scale par.sigpos.le)
    apply h₁.congr
    intro t
    simp only [bound, res.shift, par]
    split <;> ring
  · apply Eventually.of_forall
    intro a
    apply ((hg.second d).scale par.epos.le).congr
    intro t
    simp only [bound, res.child, res.lam, par]
  · filter_upwards [hd] with a ha
    exact ha.add (Supported.const time (-(par.K * par.eps)))
  · have ev : ∀ᶠ a : ℝ in atTop,
        Supported time (fun t => par.eps * cfg.offset t e.1 + 1 * c.lift a R t) := by
      apply c.patch hr one_pos
      intro t
      obtain ⟨f, hf⟩ := hg.offset e.1 t
      exact ⟨par.eps • f, by simp [hf t rfl], fun s hs => by simp [hf s hs]⟩
    filter_upwards [ev] with a ha
    apply (ha.scale (code.bid_pos par.qpos e).le).congr
    intro t
    simp only [bound, res.offset, par]
    ring

/-- A compatible `Setup.Result` yields a `Plate` for the lifted shift `c.lift a R` whenever the
carrier scale `a` is sufficiently large. -/
theorem plate (hg : cfg.Compatible) (hr : 0 ≤ R) :
    ∀ᶠ a : ℝ in atTop, Plate time res.par res.data (c.lift a R) C := by
  have ho := eventually_all.mpr (res.ordinary c hg hr)
  have hc : ∀ᶠ a : ℝ in atTop, ∀ t (v : ↥(res.data t).cuts) (mask : Fin V → Bool),
      let D := c.lift a R
      let w := replace res.par.M v.val mask
      ∃ line : Line, line (time t) = 1 + (D t / 2 + (res.data t).shift) * dot w 1 ∧
        ∀ s ≠ t, ∀ y : Values V, (∀ l, D s / 2 ≤ y l) →
          Expanded (res.data s).cuts res.par.M (adjusted (res.data s) (D s) y) →
            line (time s) < dot w y := by
    apply eventually_all.mpr
    intro t
    apply eventually_all.mpr
    intro v
    apply eventually_all.mpr
    intro m
    have hv : v.val ∈ atlas.cuts t := (res.cuts t) ▸ v.property
    obtain ⟨f, hf, hl⟩ := res.ready t v.val hv m
    obtain ⟨hn, hp⟩ := atlas.weights t _ hv
    apply coarse_patch c R hr res.data t v.val hn hp ((res.data t).bounded _ v.property) m f
    · rw [res.shift]
      exact hf
    · intro s hs hn w hw
      rw [res.cuts s] at hw
      exact hl s hs hn w hw
  filter_upwards [ho, hc] with a h₁ h₂
  refine ⟨fun t => ?_, fun t => ?_, h₁, fun t v hv => h₂ t ⟨v, hv⟩⟩
  · rw [res.cuts]
    exact atlas.count t
  · rw [res.cuts]
    exact atlas.weights t

end Setup.Result

/-- Given an `Atlas` over injective probe times in `[0, 1]` and a strictly bent child `Shift`
linked by `block t * L + (site t).val = prev t`, constructs a compatible `Setup` with
`cfg.child = shift.val` and `10 * cfg.delta < size`. -/
theorem compatible (atlas : Atlas code time block site C)
    (hi : Function.Injective time) (ht : ∀ t, time t ∈ Icc 0 1)
    {prev : Probe N B → ℕ} (link : ∀ t, block t * L + (site t).val = prev t)
    {size : ℝ} (hp : 0 < size) (shift : Shift time prev size) (hb : 0 < shift.bend) :
    ∃ cfg : Setup atlas, cfg.Compatible ∧ cfg.child = shift.val ∧ 10 * cfg.delta < size := by
  let delta := size / 20
  have hd : 0 < delta := by unfold delta; linarith
  let sign := fun (d : Fin B) (t : Probe N B) => if d = t.2 then (-1 : ℝ) else 1
  have ev := eventually_all.mpr (fun d => shift.perturb hi hb (sign d))
  obtain ⟨lam, hl, hlow, hsec⟩ :=
    small_positive ((eventually_le_nhds (by linarith : 0 < delta / 4)).and ev)
  let ind := fun (d : Fin B) (t : Probe N B) => if d = t.2 then (-1 : ℝ) else 0
  obtain ⟨A, hA, hfirst⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_all.mpr (fun d => big_square hi (ind d)))).exists
  let g := fun t => A * (1 - (time t) ^ 2)
  have small : ∀ t, (time t) ^ 2 ≤ 1 := fun t => by nlinarith [(ht t).1, (ht t).2]
  let offset := fun t (s : Fin L) => -(shift.line (block t * L + s.val) (time t)) - delta
  let cfg : Setup atlas := {
    child := shift.val, offset := offset, delta := delta, lam := lam, g := g, pos := hl, small :=
      hlow,
    nonneg := fun t => mul_nonneg hA.le (sub_nonneg.mpr (small t)),
    current := fun t => by
      unfold offset
      rw [link, shift.value]
      have h₁ := mul_le_mul_of_nonneg_left (small t) hb.le
      have h₂ := mul_nonneg hb.le (sq_nonneg (time t))
      unfold delta
      constructor <;> linarith [shift.small] }
  refine ⟨cfg, ⟨?_, ?_, ?_, ?_⟩, rfl, by change 10 * (size / 20) < size; linarith⟩
  · apply (((Supported.square time).scale hA.le).add (Supported.const time (-A))).congr
    intro t
    dsimp only [cfg, g]
    ring
  · intro d
    apply (hfirst d).congr
    intro t
    dsimp only [cfg, g, ind]
    split <;> ring
  · intro d
    apply (hsec d).congr
    intro t
    dsimp only [cfg, sign]
    split <;> ring
  · intro s t
    refine ⟨(-1 : ℝ) • shift.line (block t * L + s.val) + Line.const (-delta), fun u hu => ?_⟩
    simp [cfg, offset, hu, sub_eq_add_neg]

end Cslib.Polyhedra.Hirsch.Layer
