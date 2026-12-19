/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.ModulePlan

/-!
# Stencil rows, coarse cuts, and plate certificates

Defines the local linear forms of a layer module (`Cslib.Polyhedra.Hirsch.Layer.standard`,
`Cslib.Polyhedra.Hirsch.Layer.coarseForm`), their target right-hand sides
(`Cslib.Polyhedra.Hirsch.Layer.bound`), the lower-envelope condition
`Cslib.Polyhedra.Hirsch.Layer.Supported`, and the `Cslib.Polyhedra.Hirsch.Layer.Plate` certificate
packaging affine envelopes for both standard stencil rows and masked coarse cuts across probes in
[OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Supported`: existence of an affine supporting line touching each
  point of a graph over `time` and lying below all other points.
* `Cslib.Polyhedra.Hirsch.Layer.Index`, `Cslib.Polyhedra.Hirsch.Layer.Stencil`: local coordinate
  and standard inequality row index types for a module.
* `Cslib.Polyhedra.Hirsch.Layer.widths`, `Cslib.Polyhedra.Hirsch.Layer.prices`,
  `Cslib.Polyhedra.Hirsch.Layer.standard`, `Cslib.Polyhedra.Hirsch.Layer.coarseForm`: linear maps
  for module widths, prices, standard stencil rows, and coarse cut functionals.
* `Cslib.Polyhedra.Hirsch.Layer.bound`, `Cslib.Polyhedra.Hirsch.Layer.adjusted`: target stencil
  right-hand sides and shifted width coordinates.
* `Cslib.Polyhedra.Hirsch.Layer.Localized`: locality of a linear form to a single module and one
  branch.
* `Cslib.Polyhedra.Hirsch.Layer.Plate`: affine-envelope certificate for standard rows and strictly
  separating masked coarse cuts across all probes.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.dot_adjusted`, `Cslib.Polyhedra.Hirsch.Layer.bid_formula`:
  algebraic identities rewriting adjusted coarse cuts and contest bids.
* `Cslib.Polyhedra.Hirsch.Layer.dot_mono`, `Cslib.Polyhedra.Hirsch.Layer.dot_weights`: monotonicity
  of `dot` in its vector and weight arguments.
* `Cslib.Polyhedra.Hirsch.Layer.standard_ok`, `Cslib.Polyhedra.Hirsch.Layer.coarse_ok`:
  monotonicity, strict positivity on `1`, and locality of standard stencil and coarse cut forms.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Stencil` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

open Forest

variable {I : Type*} {L V B N : ℕ} {code : Bundles L V} {par : Parameters code}

/-- `value` is supported over `time` if at every `t` an affine line hits `(time t, value t)` and
lies at or below `(time s, value s)` for all `s`. -/
def Supported {T : Type*} (time value : T → ℝ) : Prop :=
  ∀ t, ∃ f : Line, f (time t) = value t ∧ ∀ s, f (time s) ≤ value s

/-- Local port index within one module, pairing an optional branch role with a `Position V`. -/
abbrev Index (B V : ℕ) := Option (Fin B) × Position V
/-- Index type for a module's standard stencil inequalities: coordinate projections, price floors,
and contest bid rows. -/
abbrev Stencil (code : Bundles L V) (B : ℕ) := Index B V ⊕ Fin V ⊕ code.Contest

/-- Linear map extracting the `V`-tuple of width coordinates `W i` at module `i`. -/
def widths (i : I) : Space I B V →ₗ[ℝ] Values V := LinearMap.pi (W i)
/-- Linear map extracting the `V`-tuple of price coordinates `P i` at module `i`. -/
def prices (i : I) : Space I B V →ₗ[ℝ] Values V := LinearMap.pi (P i)

/-- Linear functional on `Space I B V` associated to each standard stencil row at module `i`. -/
def standard (par : Parameters code) (i : I) : Stencil code B → Form I B V
  | .inl key => LinearMap.proj (i, key)
  | .inr (.inl l) => P i l
  | .inr (.inr e) => (code.bid par.q e).comp (prices i)

/-- Target right-hand side for each standard stencil row at shift `D` and active branch `b`. -/
def bound (data : SampleData par) (D : ℝ) (b : Fin B) : Stencil code B → ℝ
  | .inl (none, false, _) => D / 2
  | .inl (none, true, _) => D / 2 - data.shift - 3 * par.mu
  | .inl (some d, false, _) => D / 2 - data.shift - if d = b then par.sigma else 0
  | .inl (some d, true, _) => par.eps * (data.child + if d = b then -par.lam else par.lam)
  | .inr (.inl _) => D - par.K * par.eps
  | .inr (.inr e) => (D + par.eps * data.offset e.1) * code.bid par.q e 1

/-- Linear functional evaluating a coarse cut vector `c` against the widths of module `i`. -/
def coarseForm (i : I) (c : Values V) : Form I B V := (dot c).comp (widths i)

/-- Width coordinates shifted by `D / 2 + data.shift` for dilation and pricing constraints. -/
def adjusted (data : SampleData par) (D : ℝ) (w : Values V) :=
  fun l => w l - D / 2 - data.shift

/-- Rewrites `dot c (adjusted data D w)` as `dot c w - (D / 2 + data.shift) * dot c 1`. -/
theorem dot_adjusted (data : SampleData par) (D : ℝ) (w c : Values V) :
    dot c (adjusted data D w) = dot c w - (D / 2 + data.shift) * dot c 1 := by
  have he : adjusted data D w = w - (D / 2 + data.shift) • 1 := by
    ext l
    simp [adjusted]
    ring
  rw [he, map_sub, map_smul, smul_eq_mul]

/-- Rewrites the scaled contest bid `par.eps * code.bid par.q e (data.u (p - D) e.1)` as the
stencil bound minus `code.bid par.q e p`. -/
theorem bid_formula (data : SampleData par) (D : ℝ) (p : Values V) (e : code.Contest) :
    par.eps * code.bid par.q e (data.u (fun l => p l - D) e.1) =
      (D + par.eps * data.offset e.1) * code.bid par.q e 1 - code.bid par.q e p := by
  have he : par.eps • data.u (fun l => p l - D) e.1 = (D + par.eps * data.offset e.1) • 1 - p := by
    ext l
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply, mul_one, SampleData.u]
    field_simp [par.epos.ne']
    ring
  simpa only [map_smul, smul_eq_mul, map_sub] using congrArg (code.bid par.q e) he

/-- For a nonnegative weight vector `c`, the inner-product functional `dot c` is monotone. -/
theorem dot_mono {c : Values V} (hc : 0 ≤ c) : Monotone (dot c) :=
  fun _ _ hh => Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    mul_le_mul_of_nonneg_left (hh l) (hc l)

/-- For a nonnegative vector `w`, `dot c w` is monotone in the weight vector `c`. -/
theorem dot_weights {c c' w : Values V} (hc : c ≤ c') (hw : 0 ≤ w) : dot c w ≤ dot c' w :=
  Finset.sum_le_sum (s := Finset.univ) fun l _ => mul_le_mul_of_nonneg_right (hc l) (hw l)

/-- A linear form is localized at module `i` if some branch `b` together with the base ports of
module `i` completely determines its value. -/
def Localized (i : I) (form : Form I B V) :=
  ∃ b : Fin B, ∀ x, (∀ pos, x (i, none, pos) = 0 ∧ x (i, some b, pos) = 0) → form x = 0

/-- Every standard stencil form is monotone, strictly positive on `1`, and localized at `i`. -/
theorem standard_ok [NeZero B] (par : Parameters code) (i : I) (r : Stencil code B) :
    Monotone (standard par i r) ∧ 0 < standard par i r 1 ∧ Localized i (standard par i r) := by
  rcases r with ⟨role, pos⟩ | l | e
  · refine ⟨fun _ _ h => h _, one_pos, ?_⟩
    cases role with
    | none => exact ⟨0, fun _ h => (h _).1⟩
    | some b => exact ⟨b, fun _ h => (h _).2⟩
  · exact ⟨fun _ _ h => add_le_add (h _) (h _), add_pos one_pos one_pos,
      0, fun _ h => (congrArg₂ (· + ·) (h (false, l)).1 (h (true, l)).1).trans (add_zero _)⟩
  · refine ⟨fun _ _ h => code.bid_mono par.qpos.le e (fun l => add_le_add (h _) (h _)), ?_, 0, ?_⟩
    · apply (code.bid_pos par.qpos e).trans_le
      exact code.bid_mono par.qpos.le e (fun _ => le_add_of_nonneg_right zero_le_one)
    · intro x hx
      apply code.bid_zero
      intro l _
      change x (i, none, false, l) + x (i, none, true, l) = 0
      rw [(hx _).1, (hx _).1, add_zero]

/-- A coarse cut form with `0 ≤ c` and `0 < dot c 1` is monotone, strictly positive on `1`, and
localized at module `i`. -/
theorem coarse_ok [NeZero B] (i : I) (c : Values V) (hc : 0 ≤ c) (hp : 0 < dot c 1) :
    Monotone (coarseForm (B := B) i c) ∧ 0 < coarseForm (B := B) i c 1 ∧
      Localized (B := B) i (coarseForm i c) := by
  refine ⟨fun _ _ h => dot_mono hc (fun l => h _), hp, 0, fun x hx => ?_⟩
  have he : widths i x = 0 := funext fun l => (hx (false, l)).1
  change dot c (widths i x) = 0
  rw [he, map_zero]

/-- Certificate that a probe-indexed family of sample data and shifts admits affine supporting
lines for all standard stencil rows and strictly separating lines for all masked coarse cuts. -/
structure Plate (time : Probe N B → ℝ) (par : Parameters code)
    (data : Probe N B → SampleData par) (D : Probe N B → ℝ) (C : ℕ) : Prop where
  /-- Upper bound `C` on the number of coarse cuts at each probe. -/
  count : ∀ t, (data t).cuts.card ≤ C
  /-- Every coarse cut vector is entrywise nonnegative with strictly positive coordinate sum. -/
  weights : ∀ t c, c ∈ (data t).cuts → 0 ≤ c ∧ 0 < dot c 1
  /-- Each standard stencil bound function is supported by affine lines over `time`. -/
  ordinary : ∀ r : Stencil code B, Supported time (fun t => bound (data t) (D t) t.2 r)
  /-- Each masked coarse cut at probe `t` has an affine line matching the shifted cut threshold
  at `time t` and lying strictly below `dot v w` for all valid width vectors at other probes. -/
  extra : ∀ t c, c ∈ (data t).cuts → ∀ mask,
    let v := replace par.M c mask
    ∃ line : Line, line (time t) = 1 + (D t / 2 + (data t).shift) * dot v 1 ∧
      ∀ s ≠ t, ∀ w : Values V, (∀ l, D s / 2 ≤ w l) →
        Expanded (data s).cuts par.M (adjusted (data s) (D s) w) → line (time s) < dot v w

end Cslib.Polyhedra.Hirsch.Layer
