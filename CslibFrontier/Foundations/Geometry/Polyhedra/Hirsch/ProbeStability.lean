/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Generic
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Scheduler

/-!
# Openness and perturbation stability of scheduler probes

Studies generic right-hand side perturbations of restricted blocking systems attached to a
`Cslib.Polyhedra.Hirsch.Coloring`, distinguishing perturbations of colored ("red") rows alone
(`Coloring.vary true`) from full perturbations (`Coloring.vary false`). Bridges vertex-level
viability (`Coloring.VertexTest`) to open pattern-level viability (`Coloring.PatternTest`) and
combined `Coloring.Good` right-hand sides, proving that `Good` is open (`Coloring.open_good`),
implies `Coloring.Probe` on open neighborhoods (`Coloring.probe_of_good`), and can be achieved
simultaneously across finitely many base slices by an arbitrarily small shift
(`Coloring.perturb_probes`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Coloring.Retained`: subtype of rows of `pkg` retained by `usable`.
* `Cslib.Polyhedra.Hirsch.Coloring.vary`, `Cslib.Polyhedra.Hirsch.Coloring.restrictMap`:
  perturbation mask (zeroing uncolored rows when `redOnly = true`) and its restriction to
  `Retained pkg usable`.
* `Cslib.Polyhedra.Hirsch.Coloring.Generic`: genericity of `rhs` relative to `restrictMap` across
  every coordinate subset `usable`.
* `Cslib.Polyhedra.Hirsch.Coloring.VertexTest`, `Cslib.Polyhedra.Hirsch.Coloring.PatternTest`:
  viability of represented client coordinates at vertices and along determining active-row patterns
  for all viable `usable`.
* `Cslib.Polyhedra.Hirsch.Coloring.Good`: conjunction of `PatternTest` and full-perturbation
  `Generic false`.

## Main results

* `Cslib.Polyhedra.Hirsch.Coloring.vary_all`: `paint.vary false` is the identity map.
* `Cslib.Polyhedra.Hirsch.Coloring.open_good`: `{rhs | paint.Good bucket rhs}` is open.
* `Cslib.Polyhedra.Hirsch.Coloring.probe_of_good`: `Good` on the `tol`-ball around a time slice
  yields `paint.Probe bucket time tol`.
* `Cslib.Polyhedra.Hirsch.Coloring.perturb_probes`: given `VertexTest` under small nonnegative
  red-only raises across finitely many base slices, there is an `eps`-small full shift `delta`
  making every shifted slice `Good`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.ProbeStability` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Cslib.Polyhedra.Hirsch.Coloring

variable {pkg : Package} {client : Program} {buckets : ℕ} (paint : Coloring pkg client buckets)

/-- Subtype of rows of `pkg` whose coordinate support is contained in `usable`. -/
abbrev Retained (pkg : Package) (usable : Set pkg.prog.Coord) := ↥(pkg.block.retained usable)

/-- Fintype instance on retained rows. -/
local instance (usable : Set pkg.prog.Coord) : Fintype (Retained pkg usable) := Fintype.ofFinite _

/-- Linear mask on right-hand side perturbations that zeroes uncolored rows when `redOnly` is
`true` and acts as the identity when `redOnly` is `false`. -/
def vary (redOnly : Bool) : (pkg.Row → ℝ) →ₗ[ℝ] (pkg.Row → ℝ) :=
  open Classical in
  LinearMap.pi fun row => if redOnly ∧ paint.color row = none then 0 else LinearMap.proj row

/-- Composition of `paint.vary redOnly` with restriction to the retained rows of `usable`. -/
def restrictMap (usable : Set pkg.prog.Coord) (redOnly : Bool) :=
  (LinearMap.funLeft ℝ ℝ (Subtype.val : Retained pkg usable → pkg.Row)).comp (paint.vary redOnly)

open Classical in
/-- With `redOnly = false`, `paint.vary` leaves every perturbation `delta` unchanged. -/
@[simp] theorem vary_all (delta : pkg.Row → ℝ) : paint.vary false delta = delta := by
  ext row
  simp [vary]

/-- Full perturbations (`redOnly = false`) restrict surjectively onto `Retained pkg usable → ℝ`. -/
private theorem restrict_surjective (usable : Set pkg.prog.Coord) : Function.Surjective
    (paint.restrictMap usable false) := by
  classical
  intro values
  refine ⟨fun row => if hr : row ∈ pkg.block.retained usable then values ⟨row, hr⟩ else 0, ?_⟩
  ext row
  simp [restrictMap]

/-- `rhs` is generic relative to `paint.restrictMap usable redOnly` for every coordinate subset
`usable`. -/
def Generic (redOnly : Bool) (rhs : pkg.Row → ℝ) : Prop :=
  ∀ usable,
    (pkg.block.restriction usable 0).Generic (paint.restrictMap usable redOnly) (rhs ∘ Subtype.val)

/-- The set of `Generic redOnly` right-hand sides is open. -/
private theorem open_generic (redOnly : Bool) : IsOpen {rhs | paint.Generic redOnly rhs} := by
  unfold Generic
  rw [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro usable
  exact ((pkg.block.restriction usable 0).open_generic _).preimage
    (continuous_pi fun idx => continuous_apply idx.val)

/-- Shifts `delta` making `base idx + paint.vary redOnly delta` simultaneously `Generic redOnly`
for all `idx` in a finite index set form a dense set. -/
private theorem generic_vary {Index : Type*} [Finite Index] (base : Index → pkg.Row → ℝ)
    (redOnly : Bool) :
    Dense {delta | ∀ idx, paint.Generic redOnly (base idx + paint.vary redOnly delta)} := by
  apply And.right
  apply generic_all
  intro idx
  apply generic_all
  intro usable
  exact (pkg.block.restriction usable 0).generic_assign (paint.restrictMap usable redOnly)
    (base idx ∘ Subtype.val)

/-- Every extreme point of every viable restriction `pkg.block.restriction usable rhs` represents
a viable set of client coordinates in `bucket`. -/
def VertexTest (bucket : Fin buckets) (rhs : pkg.Row → ℝ) : Prop :=
  ∀ usable, pkg.prog.viable usable →
    let sys := pkg.block.restriction usable rhs
    ∀ pt ∈ sys.body.extremePoints ℝ,
      client.viable (paint.represented bucket (Subtype.val '' sys.active pt))

/-- Every nonempty determining active-row pattern `rows` of a viable restriction
`pkg.block.restriction usable rhs` represents a viable client coordinate set in `bucket`. -/
def PatternTest (bucket : Fin buckets) (rhs : pkg.Row → ℝ) : Prop :=
  ∀ usable, pkg.prog.viable usable → ∀ rows : Set (Retained pkg usable),
    (pkg.block.restriction usable 0).directions rows = ⊥ →
    ((pkg.block.restriction usable rhs).locus rows).Nonempty →
    client.viable (paint.represented bucket (Subtype.val '' rows))

/-- The set of right-hand sides satisfying `paint.PatternTest bucket` is open. -/
private theorem open_pattern (bucket : Fin buckets) : IsOpen
    {rhs | paint.PatternTest bucket rhs} := by
  apply isOpen_iff_mem_nhds.mpr
  intro rhs hp
  apply eventually_all.mpr
  intro usable
  have hc : Continuous (fun rhs : pkg.Row → ℝ =>
    rhs ∘ (Subtype.val : Retained pkg usable → pkg.Row)) :=
    continuous_pi fun idx => continuous_apply idx.val
  filter_upwards [hc.continuousAt.eventually ((pkg.block.restriction usable 0).stable_patterns _)]
    with other hh hv rows hd hn
  exact hp usable hv rows hd (hh rows hd hn)

/-- Under red-only genericity `paint.Generic true rhs`, `VertexTest` upgrades to `PatternTest`
because every colored active row at a vertex is forced into any determining subpattern. -/
private theorem pattern_of_red {bucket : Fin buckets} {rhs : pkg.Row → ℝ} (hg
    : paint.Generic true rhs)
    (hv : paint.VertexTest bucket rhs) : paint.PatternTest bucket rhs := by
  classical
  rintro usable hu rows hd ⟨point, hp, hs⟩
  let sys := pkg.block.restriction usable rhs
  have hvertex : point ∈ sys.body.extremePoints ℝ := by
    apply (InequalitySystem.vertex_iff hp).mpr
    apply le_bot_iff.mp
    intro dir hh
    rw [← hd]
    exact (InequalitySystem.mem_directions _).mpr fun row hr =>
      (InequalitySystem.mem_directions _).mp hh row (hs hr)
  have he : paint.represented bucket (Subtype.val '' rows) =
      paint.represented bucket (Subtype.val '' sys.active point) := by
    ext idx
    constructor
    · rintro ⟨row, hr, hh⟩
      exact ⟨row, image_mono hs hr, hh⟩
    · rintro ⟨_, ⟨row, hr, rfl⟩, hh⟩
      refine ⟨_, ⟨row, (hg usable).required hs hd hr ?_, rfl⟩, hh⟩
      have heq : paint.color row.val = some (bucket, idx) := hh
      refine ⟨Pi.single row.val 1, by simp [restrictMap, vary, heq], ?_⟩
      intro other hn
      have hn' : other.val ≠ row.val := fun he => hn (Subtype.ext he)
      by_cases hz : paint.color other.val = none <;> simp [restrictMap, vary, hn', hz]
  rw [he]
  exact hv usable hu point hvertex

/-- A right-hand side is `Good` for `bucket` when it satisfies both `PatternTest bucket` and
full-perturbation genericity `Generic false`. -/
def Good (bucket : Fin buckets) (rhs : pkg.Row → ℝ) := paint.PatternTest bucket rhs ∧
    paint.Generic false rhs

/-- The set of right-hand sides satisfying `paint.Good bucket` is open. -/
theorem open_good (bucket : Fin buckets) : IsOpen {rhs | paint.Good bucket rhs} :=
  (paint.open_pattern bucket).inter (paint.open_generic false)

/-- If every `tol`-perturbation of the time-`time` slice right-hand side is `Good` for `bucket`,
then `paint.Probe bucket time tol` holds. -/
theorem probe_of_good {bucket : Fin buckets} {time tol : ℝ}
    (hh : ∀ rhs, (∀ row, |rhs row - (pkg.block.slice time).rhs row| < tol) →
      paint.Good bucket rhs) :
    paint.Probe bucket time tol := by
  intro usable rhs hr
  obtain ⟨ht, hg⟩ := hh rhs hr
  refine ⟨(hg usable).regular (paint.restrict_surjective usable), fun hu pt hp => ?_⟩
  exact ht usable hu _ ((InequalitySystem.vertex_iff hp.1).mp hp) ⟨pt, hp.1, Subset.rfl⟩

/-- If every small nonnegative red-only raise satisfies `VertexTest (bucket idx)` across a finite
family `base`, then some `eps`-small shift `delta` makes every `base idx + delta` satisfy
`Good (bucket idx)`. -/
theorem perturb_probes {Index : Type*} [Finite Index] (base : Index → pkg.Row → ℝ)
    (bucket : Index → Fin buckets) {eps : ℝ} (he : 0 < eps)
    (hv : ∀ delta : pkg.Row → ℝ, (∀ row, 0 ≤ delta row ∧ delta row < eps) →
      ∀ idx, paint.VertexTest (bucket idx) (base idx + paint.vary true delta)) :
    ∃ delta : pkg.Row → ℝ, (∀ row, |delta row| < eps) ∧
      ∀ idx, paint.Good (bucket idx) (base idx + delta) := by
  have ho : IsOpen {delta : pkg.Row → ℝ | ∀ row, delta row ∈ Ioo 0 eps} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun row => isOpen_Ioo.preimage (continuous_apply row)
  obtain ⟨raises, hg, hr⟩ := (paint.generic_vary base true).exists_mem_open ho
    ⟨fun _ => eps/2, fun _ => ⟨half_pos he, half_lt_self he⟩⟩
  let initial := paint.vary true raises
  have hsmall : ∀ row, |initial row| < eps := by
    intro row
    by_cases hn : paint.color row = none
    · simpa [initial, vary, hn] using he
    · simpa [initial, vary, hn, abs_of_pos (hr row).1] using (hr row).2
  have ht := hv raises (fun row => ⟨(hr row).1.le, (hr row).2⟩)
  have hpat : ∀ᶠ delta in 𝓝 initial, ∀ idx, paint.PatternTest (bucket idx) (base idx + delta) := by
    apply eventually_all.mpr
    intro idx
    exact ((paint.open_pattern _).preimage (continuous_const_add (base idx))).mem_nhds
      (paint.pattern_of_red (hg idx) (ht idx))
  have hnear : ∀ᶠ delta in 𝓝 initial, ∀ row, |delta row| < eps :=
    eventually_all.mpr fun row =>
      (isOpen_lt (continuous_apply row).abs continuous_const).mem_nhds (hsmall row)
  obtain ⟨delta, ⟨hd, hp⟩, hh⟩ :=
    mem_closure_iff_nhds.mp (paint.generic_vary base false initial) _ (hnear.and hpat)
  exact ⟨delta, hd, fun idx => ⟨hp idx, by simpa using hh idx⟩⟩

end Cslib.Polyhedra.Hirsch.Coloring
