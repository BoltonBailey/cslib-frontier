/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.LocalBooks

/-!
# Inductive tracking of network processes under local agreement

Defines the per-stage agreement radii (`Network.reach`, `Network.radius`, `Network.checkRadius`,
`Network.midRadius`) and the `Network.Tracks` invariant relating two `Process` states across
locally agreeing networks under a vertex permutation `e`. Shows that tracking is preserved through
screening, scale selection, mid-round refinement, bin selection, final-round refinement, and
stage advancement (`Tracks.succ`).

## Main definitions

* `Network.reach`, `Network.radius`, `Network.checkRadius`, `Network.midRadius`: agreement-radius
  schedule across process stages `k`.
* `Network.Tracks`: equivariant tracking invariant bundling pin equivariance, round matching, and
  passing-set correspondence at radius `radius u k`.

## Main results

* `Network.radius_mono`: monotonicity of `radius u` in the stage index.
* `Tracks.checked`, `Tracks.scale`, `Tracks.pick`: locality of screened passing sets, chosen
  scales, and chosen bins under `Tracks`.
* `Tracks.succ`: advancing both processes by one stage preserves `Tracks` whenever `2 * k + 1 < p`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Tracks` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board.Network

variable {u : Dials} {I : Type*} [Fintype I] {Q Q' : Network u I} {e : Equiv.Perm I}
  {p R k : ℕ} {v : u.Valid} {c : u.History k}

open Classical in
/-- Ledger-localization radius margin `Matches.span u (u.D k)` at stage `k`. -/
def reach (u : Dials) (k : ℕ) := Matches.span u (u.D k)

open Classical in
/-- Recursive agreement radius required to track a `Process` through stage `k`. -/
def radius (u : Dials) : ℕ → ℕ
  | 0 => 1
  | k + 1 => radius u k + reach u k + reach u k + 2 + reach u k + 2

open Classical in
/-- The process-tracking radius `radius u k` is monotone in the stage index `k`. -/
theorem radius_mono (u : Dials) : Monotone (radius u) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [radius]
  omega

open Classical in
/-- Agreement radius `radius u k + reach u k` needed for the screened passing set at stage `k`. -/
def checkRadius (u : Dials) (k : ℕ) := radius u k + reach u k
open Classical in
/-- Agreement radius `checkRadius u k + reach u k + 2` needed after the mid-stage round
refinement at stage `k`. -/
def midRadius (u : Dials) (k : ℕ) := checkRadius u k + reach u k + 2

open Classical in
/-- Stage-`k` processes `g` on `Q` and `g'` on `Q'` track each other under permutation `e` up to
phase `p`: their pins are equivariant, their rounds match at `radius u k`, and their passing sets
are related at `radius u k`. -/
structure Tracks (e : Equiv.Perm I) (p : ℕ) (g : Q.Process v k c)
    (g' : Q'.Process v k c) : Prop where
  /-- The raw pin systems of `g` and `g'` are equivariant under `(e, u.tables e)`. -/
  pins : g.raw.pins.Equivariant g'.raw.pins e (u.tables e)
  /-- The rounds of `g` and `g'` match up to phase `p` and radius `radius u k`. -/
  round : Q.Matches Q' e p (radius u k) g.round g'.round
  /-- The rule passing sets of `g` and `g'` correspond on radius-`radius u k` agreeing vertices. -/
  pass : Q.Related Q' e p (radius u k) (u.tables e) g.rule.pass g'.rule.pass

namespace Tracks

variable {g : Q.Process v k c} {g' : Q'.Process v k c} (h : Tracks e p g g') {i : I}

open Classical in
include h in
/-- Screened passing sets `g.checked.pass` and `g'.checked.pass` are related at radius
`checkRadius u k`. -/
theorem checked : Q.Related Q' e p (checkRadius u k) (u.tables e) g.checked.pass g'.checked.pass :=
    by
  intro i hi x
  have hD := (u.D k).order
  have cost := Matches.bound u (D := u.D k) (show flat (u.D k).step ≤ flat (u.D k).max from
    fun _ => show (u.D k).step ≤ (u.D k).max by
      have := (u.D k).order
      unfold Depths.near at *
      omega)
  have hh := hi.cut (show radius u k + 1 + total u (flat (u.D k).step) ≤ checkRadius u k by
    unfold checkRadius reach
    omega)
  have eq := (hh.cut (show radius u k + 1 ≤ _ by omega)).place
  let d := u.east k c
  have bad : ∀ x, Stage.bad u k g.rule g.round d i x ↔
    Stage.bad u k g'.rule g'.round d (e i) (u.tables e x) := by
    intro x
    simp only [Stage.bad, Stamp.bad, Round.Cover, home, ← eq]
    apply h.round.covers (Nat.le_succ _) hh
    intro j hj
    simp only [Coins.Rules.watch, Coins.Raw.force_empty, Finset.mem_sdiff, Stamp.hidden,
      Finset.mem_filter, Finset.mem_univ, true_and, hj.place, eq,
        h.pass _ (hj.cut (Nat.le_succ _)) x]
  have base := h.pass i (hh.cut (by omega)) x
  have hs := h.pins.screen u.tests bad x
  simp only [Process.checked, Stage.screened, Coins.Rules.mem, Coins.Rules.screen, ← and_assoc] at *
  exact and_congr base hs

variable (hk : k < u.h) (s : u.Scale) (b : u.Bin)

open Classical in
include h in
/-- Stage-`k` scale selection agrees at `i` and `e i` whenever local agreement holds to radius
`checkRadius u k + reach u k`. -/
theorem scale (hi : Q.Agree Q' e p (checkRadius u k + reach u k) i) :
    g.stage.scale v hk i = g'.stage.scale v hk (e i) := by
  have eq := (hi.cut (show 1 ≤ _ by unfold reach Matches.span; omega)).place
  let j := Q.w.place i / u.a ^ (k + 1)
  let d := u.east k c
  have hr := h.round.up (show radius u k ≤ checkRadius u k by unfold checkRadius; omega)
  have hh : ∀ z, e.finsetCongr.finsetCongr
      (Ledger.close (g.stage.gate v hk.le) g.round (piece (u.a ^ (k + 1)) j) d (u.D k) i z) =
      Ledger.close (g'.stage.gate v hk.le) g'.round (piece (u.a ^ (k + 1)) j) d (u.D k)
        (e i) z :=
    fun z => Matches.close h.checked (u.D k) hr hi z
  have hs : Ledger.colors (g.stage.gate v hk.le) g.round (piece (u.a ^ (k + 1)) j) d
      (u.D k) u.a u.h u.theta i =
      Ledger.colors (g'.stage.gate v hk.le) g'.round (piece (u.a ^ (k + 1)) j) d (u.D k)
        u.a u.h u.theta (e i) := by
    funext t
    simp only [Ledger.colors, h.pins.mass, hh]
  exact hs.trans
    (congrArg (fun a => Ledger.colors (g'.stage.gate v hk.le) g'.round
      (piece (u.a ^ (k + 1)) (a / u.a ^ (k + 1))) d (u.D k) u.a u.h u.theta (e i)) eq)

open Classical in
include h in
/-- The mid-stage refined rounds `g.mid hk s` and `g'.mid hk s` match at radius `midRadius u k`
when `2 * k < p`. -/
private theorem mid (hp : 2 * k < p) :
    Q.Matches Q' e p (midRadius u k) (g.mid hk s) (g'.mid hk s) := by
  apply h.round.refine (a := u.ticket hk c s none) hp (S := checkRadius u k + reach u k)
  · intro i hi
    rw [h.scale hk hi]
  · unfold checkRadius
    omega

open Classical in
include h in
/-- The stage-`k` band cut family of `g` maps under `e` to that of `g'` at any vertex with
agreement radius `midRadius u k + reach u k`. -/
private theorem band (hp : 2 * k < p) (hi : Q.Agree Q' e p (midRadius u k + reach u k) i) :
    e.finsetCongr.finsetCongr (g.stage.band v hk (g.mid hk s) i) =
      g'.stage.band v hk (g'.mid hk s) (e i) := by
  have eq := (hi.cut (show 1 ≤ _ by unfold midRadius; omega)).place
  let j := Q.w.place i / u.a ^ (k + 1)
  have h₁ : Q.w.place i ∈ piece (u.a ^ (k + 1)) j := rfl
  have h₂ : Q'.w.place (e i) ∈ piece (u.a ^ (k + 1)) j := eq ▸ h₁
  rw [g.stage.band_eq v hk h₁, g'.stage.band_eq v hk h₂]
  apply (h.mid hk s hp).band (h.checked.up (by unfold midRadius; omega)) (u.D k) hi

open Classical in
include h in
/-- Stage-`k` bin selection `pick` agrees at `i` and `e i` when `2 * k < p` and local agreement
holds to radius `midRadius u k + reach u k`. -/
theorem pick (hp : 2 * k < p) (hi : Q.Agree Q' e p (midRadius u k + reach u k) i) :
    g.stage.pick v hk (g.mid hk s) i = g'.stage.pick v hk (g'.mid hk s) (e i) := by
  unfold Stage.pick
  rw [h.pins.mass, h.band hk s hp hi]

open Classical in
include h in
/-- The final refined rounds `g.last hk s b` and `g'.last hk s b` match at radius
`radius u (k + 1)` when `2 * k + 1 < p`. -/
private theorem last (hp : 2 * k + 1 < p) :
    Q.Matches Q' e p (radius u (k + 1)) (g.last hk s b) (g'.last hk s b) := by
  apply (h.mid hk s (by omega)).refine (a := u.ticket hk c s (some b)) hp (S :=
    midRadius u k + reach u k)
  · intro i hi
    rw [h.pick hk s (by omega) hi]
  · omega

open Classical in
include h in
/-- The stage-`k` foil barrier events `Stage.bars` correspond under `u.tables e` at vertices
with agreement radius `midRadius u k + reach u k`. -/
private theorem bars (hp : 2 * k < p) (hi : Q.Agree Q' e p (midRadius u k + reach u k) i)
    (x : Table (u.Cell I)) :
    Coins.All (g.stage.bars v hk (v.foil hk g.stage.rate) (g.mid hk s) i) x ↔
    Coins.All (g'.stage.bars v hk (v.foil hk g'.stage.rate) (g'.mid hk s) (e i)) (u.tables e x) :=
      by
  unfold Stage.bars
  rw [h.pick hk s hp hi, ← h.band hk s hp hi]
  split
  · simp [Coins.All]
  · rename_i j hj
    simp only [Coins.All, Foil.bits, Finset.forall_mem_image, Equiv.finsetCongr_apply,
      Finset.forall_mem_map]
    apply forall_congr'
    intro a
    apply imp_congr_right
    intro _
    exact iff_of_eq (congrArg (· = true) (u.tables_apply e x (⟨k + 1, by omega⟩,.inr (j, a))).symm)

open Classical in
include h in
/-- Advancing tracked stage-`k` processes with the same scale `s` and bin `b` yields tracked
stage-`(k + 1)` processes whenever `2 * k + 1 < p`. -/
theorem succ (hp : 2 * k + 1 < p) : Tracks e p (g.succ hk s b) (g'.succ hk s b) := by
  have atom := v.atom_same e (⟨k + 1, by omega⟩ : Fin (u.h + 1))
  refine ⟨⟨(g.succ hk s b).stage.rate.trans (g'.succ hk s b).stage.rate.symm, v.invariant e, ?_⟩,
    h.last hk s b hp, ?_⟩
  · intro i x
    simp only [Process.succ, Coins.Raw.join_success, Finset.mem_inter]
    exact and_congr (h.pins.success _ _) (atom _ _)
  intro i hi x
  have hh := hi.cut (show midRadius u k + reach u k ≤ radius u (k + 1) by
    unfold midRadius checkRadius
    rw [radius]
    omega)
  have hg := h.checked i (hh.cut (by unfold midRadius; omega)) x
  have hb := h.bars hk s (by omega) hh x
  simp only [Process.succ, Stage.advance, Stamp.Fresh.advance, Coins.Rules.next_pass]
  exact and_congr hg (and_congr (atom i x) hb)

end Tracks
end Cslib.Polyhedra.Hirsch.Layer.Board.Network
