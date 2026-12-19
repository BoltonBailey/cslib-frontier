/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Atlas

/-!
# Layer parameter tuning from an atlas setup

Defines the pre-parameterized schedule configuration `Cslib.Polyhedra.Hirsch.Layer.Setup` over an
`Atlas` and its realized parameter bundle `Cslib.Polyhedra.Hirsch.Layer.Setup.Result`, and proves
`Cslib.Polyhedra.Hirsch.Layer.Setup.result`: every `Setup` on a finite domain admits valid
`Parameters code` and per-point `SampleData` satisfying all margin, tightness, pinning, and
`Atlas.Ready` bounds of [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Setup`: child-shift, site-offset, gap-scale, and shift-profile
  configuration over an `Atlas`.
* `Cslib.Polyhedra.Hirsch.Layer.Setup.Result`: choice of `Parameters code` and per-point
  `SampleData` realizing a `Setup` with `atlas.Ready`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Setup.result`: every `Setup` on a finite domain has a nonempty
  `Setup.Result`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Parameters` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace Cslib.Polyhedra.Hirsch.Layer

variable {T : Type*} {L V C : ℕ} {code : Bundles L V}
  {time : T → ℝ} {block : T → ℕ} {site : T → Fin L}

/-- Pre-parameterized schedule data over an `Atlas`, fixing child shifts, site offsets, gap
scales `delta` and `lam`, and a nonnegative shift profile `g`. -/
structure Setup (atlas : Atlas code time block site C) where
  /-- Child-layer shift value at each point `t`. -/
  child : T → ℝ
  /-- Site-dependent offset vector at each point `t`. -/
  offset : T → Fin L → ℝ
  /-- Primary separation scale for the current-site offset constraint. -/
  delta : ℝ
  /-- Secondary margin parameter satisfying `0 < lam ≤ delta / 4`. -/
  lam : ℝ
  /-- Nonnegative profile scaling the layer shift `par.sigma * g t`. -/
  g : T → ℝ
  /-- Strict positivity of `lam`. -/
  pos : 0 < lam
  /-- Margin bound `lam ≤ delta / 4`. -/
  small : lam ≤ delta / 4
  /-- Nonnegativity of the shift profile `g`. -/
  nonneg : ∀ t, 0 ≤ g t
  /-- Traps `offset t (site t) + child t` in `[-delta, -delta / 2]` for every point `t`. -/
  current : ∀ t, -delta ≤ offset t (site t) + child t ∧ offset t (site t) + child t ≤ -delta / 2

namespace Setup

variable {atlas : Atlas code time block site C} (cfg : Setup atlas)

/-- Realization of a `Setup` as a concrete `Parameters code` and per-point `SampleData par`
satisfying `atlas.Ready par.M par.sigma cfg.g`. -/
structure Result where
  /-- Constructed layer parameters for `code`. -/
  par : Parameters code
  /-- Per-point `SampleData par` realizing the setup. -/
  data : T → SampleData par
  /-- Each point's sample cuts agree with `atlas.cuts t`. -/
  cuts : ∀ t, (data t).cuts = atlas.cuts t
  /-- Each point's child shift agrees with `cfg.child t`. -/
  child : ∀ t, (data t).child = cfg.child t
  /-- Each point's site offset agrees with `cfg.offset t`. -/
  offset : ∀ t, (data t).offset = cfg.offset t
  /-- Each point's shift equals `par.sigma * cfg.g t`. -/
  shift : ∀ t, (data t).shift = par.sigma * cfg.g t
  /-- Parameter `par.delta` matches `cfg.delta`. -/
  delta : par.delta = cfg.delta
  /-- Parameter `par.lam` matches `cfg.lam`. -/
  lam : par.lam = cfg.lam
  /-- The atlas satisfies `atlas.Ready par.M par.sigma cfg.g`. -/
  ready : atlas.Ready par.M par.sigma cfg.g

variable [Finite T]

/-- Chooses positive `K` and `upper` placing every `cfg.offset t s + K` in `(0, upper]`. -/
private theorem range : ∃ K upper : ℝ, 0 < K ∧ 0 < upper ∧
    ∀ t s, 0 < cfg.offset t s + K ∧ cfg.offset t s + K ≤ upper := by
  obtain ⟨A, hA⟩ := (Set.finite_range (fun p : T × Fin L => |cfg.offset p.1 p.2|)).bddAbove
  let K := |A|+1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, 2 * K, hK, by positivity, fun t s => ?_⟩
  have hh : |cfg.offset t s| < K :=
    (hA (mem_range_self (t, s))).trans_lt (by unfold K; linarith [le_abs_self A])
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hh
  constructor <;> linarith

/-- Chooses `sigma > 0` small enough for `atlas.Ready M sigma cfg.g` and
`M * (V * (sigma * cfg.g t)) ≤ 1`. -/
private theorem sigma (M : ℝ) : ∃ sigma > 0, atlas.Ready M sigma cfg.g ∧
    ∀ t, M * (V * (sigma * cfg.g t)) ≤ 1 := by
  apply small_positive
  apply Eventually.and (atlas.ready M cfg.g)
  apply eventually_all.mpr
  intro t
  filter_upwards [eventually_small (a := M * V * cfg.g t) one_pos] with sigma hh
  linarith

/-- Chooses `eps > 0` small enough to satisfy the floor, price, low-price, and tight-price bounds
relative to `mu` and `tau`. -/
private theorem epsilon {tau mu : ℝ} (hm : 0 < mu) (ht : 3 * mu < tau) (K lower : ℝ) :
    ∃ eps > 0, eps * cfg.lam / 4 ≤ mu ∧ K * eps < 2 * mu ∧
      (∀ t, eps * (cfg.lam / 4 - cfg.child t) + 3 * mu ≤ tau) ∧
      ∀ t s, eps * (cfg.offset t s + lower) + 3 * mu ≤ tau := by
  apply small_positive
  have ev : ∀ a : ℝ, ∀ᶠ eps in 𝓝 (0 : ℝ), eps * a + 3 * mu ≤ tau :=
    fun a => (eventually_small (a := a) (sub_pos.mpr ht)).mono (fun _ hh => by linarith)
  have ev₁ := eventually_all.mpr (fun t => ev (cfg.lam / 4 - cfg.child t))
  have ev₂ :=
    eventually_all.mpr (fun t => eventually_all.mpr (fun s => ev (cfg.offset t s + lower)))
  filter_upwards [ev₁, ev₂, eventually_small (a := cfg.lam) hm, eventually_small (a := K) hm]
    with eps h₁ h₂ h₃ h₄
  exact ⟨by linarith, by linarith, h₁, h₂⟩

/-- On a finite domain, every `Setup` extends to a `Setup.Result` with valid `Parameters code` and
per-point `SampleData`. -/
theorem result : Nonempty cfg.Result := by
  obtain ⟨M, hM, hcuts⟩ := atlas.bounded
  obtain ⟨sig, hsg, hready, hsize⟩ := cfg.sigma M
  obtain ⟨K, U, hK, hU, hrange⟩ := cfg.range
  have hd : 0 < cfg.delta := by linarith [cfg.pos, cfg.small]
  obtain ⟨q, hq, hhalf, hqsmall⟩ : ∃ q > 0, q ≤ 1 / 2 ∧ q * (2 * U) ≤ cfg.delta / 2 := by
    apply small_positive
    filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_small (a := 2 * U) (half_pos hd)] with q h₁ h₂
    exact ⟨h₁.le, h₂.le⟩
  obtain ⟨low, _, htight⟩ := code.tight_bound hq hhalf hU.le
  choose bound hbound hnear using fun t => pinned_vertex (atlas.cuts t) (half_pos hsg)
  obtain ⟨tau, ht, hle⟩ : ∃ tau > 0, ∀ t, tau ≤ bound t :=
    small_positive (eventually_all.mpr fun t => eventually_le_nhds (hbound t))
  let mu := tau / 4
  have hm : 0 < mu := by unfold mu; linarith
  obtain ⟨eps, he, hf, hprice, hlo, hhi⟩ :=
    cfg.epsilon hm (by unfold mu; linarith : 3 * mu < tau) K low
  let par : Parameters code := {
    M := M, sigma := sig, mu := mu, eps := eps, lam := cfg.lam, delta := cfg.delta, K := K,
    upper := U, lower := low, q := q, tau := tau,
    Mpos := hM, sigpos := hsg, mupos := hm, epos := he, lpos := cfg.pos, lsmall := cfg.small,
    Kpos := hK, upos := hU, qpos := hq, qhalf := hhalf, qsmall := hqsmall,
    floorSmall := hf, priceSmall := hprice, small := by unfold mu; linarith, tight := htight }
  let data : T → SampleData par := fun t => {
    cuts := atlas.cuts t, site := site t, child := cfg.child t, offset := cfg.offset t, shift :=
      sig * cfg.g t,
    shiftPos := mul_nonneg hsg.le (cfg.nonneg t), shiftSmall := hsize t, current := cfg.current t,
    range := hrange t, lowPrice := hlo t, tightPrice := hhi t, bounded := hcuts t,
    identifies := atlas.identifies t, near := hnear t tau (hle t) }
  exact ⟨⟨par, data, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, hready⟩⟩

end Setup
end Cslib.Polyhedra.Hirsch.Layer
