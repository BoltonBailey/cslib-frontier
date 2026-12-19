/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Foil

/-!
# Parameter dials, validity inequalities, and stage screening

Defines the parameter bundle `Cslib.Polyhedra.Hirsch.Layer.Dials`, its validity conditions
`Cslib.Polyhedra.Hirsch.Layer.Dials.Valid`, the recursive depth schedule
`Cslib.Polyhedra.Hirsch.Layer.depths`, and the inductive stage invariant
`Cslib.Polyhedra.Hirsch.Layer.Board.Stage` in [OpenAI2026Hirsch]. From a stage-`k` invariant,
merges `a` adjacent blocks, screens against `Stage.bad`, constructs the stage gate `Stage.gate`,
and produces a `Board.Ledger` on each coarsened block via `Stage.ledger`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.depths`: recursive sequence of `Board.Depths K` schedules.
* `Cslib.Polyhedra.Hirsch.Layer.Dials`, `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid`: master
  parameter bundle for the multi-stage construction and its consistency inequalities.
* `Cslib.Polyhedra.Hirsch.Layer.Dials.D`, `Cslib.Polyhedra.Hirsch.Layer.Dials.rate`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.margin`, `Cslib.Polyhedra.Hirsch.Layer.Dials.cost`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.err`, `Cslib.Polyhedra.Hirsch.Layer.Dials.U`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.loss`, `Cslib.Polyhedra.Hirsch.Layer.Dials.key`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.beta`, `Cslib.Polyhedra.Hirsch.Layer.Dials.capacity`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.error`: derived per-stage rates, margins, costs, and error
  quantities.
* `Cslib.Polyhedra.Hirsch.Layer.Dials.Scale`, `Cslib.Polyhedra.Hirsch.Layer.Dials.Bin`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.dir`: scale-color type, dyadic bin type, and next-stage
  direction selector.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Stage`, `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.bad`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.screened`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.gate`: stage-`k` invariant and its screened rule and
  trial gates.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.tpos`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.crude_pos`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.rate_pos`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.rate_le`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.err_pos`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.error_pos`: positivity and monotonicity bounds from
  `Dials.Valid`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.view`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.checked`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.crude`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.ledger`: visibility, reliability, crude covering
  bounds, and ledger construction for the screened stage-`k` rule.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Tuning` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

open Classical in
/-- Recursively builds stage depth schedules starting from step `1`, multiplying `2 + max` by
`cycles` at each stage. -/
def depths (K cycles : ℕ) (hc : 0 < cycles) : ℕ → Board.Depths K
  | 0 => ⟨1, le_rfl⟩
  | k + 1 => ⟨cycles * (2 + (depths K cycles hc k).max), Nat.mul_pos hc (by omega)⟩

open Classical in
/-- Master numerical and threshold parameters governing all `h` stages of the layered board
construction. -/
structure Dials where
  /-- Cut-size parameter `K` for trial gates and ledger books. -/
  K : ℕ
  /-- Block-merging branching factor `a` per stage. -/
  a : ℕ
  /-- Total number of refinement stages `h`. -/
  h : ℕ
  /-- Number of dyadic mass buckets `J` used for foil barriers. -/
  J : ℕ
  /-- Number of direction-switching contraction iterations per stage. -/
  cycles : ℕ
  /-- Positivity of the cycle count `cycles`. -/
  run : 0 < cycles
  /-- Screening thresholds of arity `K`. -/
  tests : Thresholds K
  /-- Initial stage-`0` raw pin rate `p`. -/
  p : ℝ
  /-- Per-stage fresh pin thinning rate `z`. -/
  z : ℝ
  /-- Per-stage target covering-probability cap `t`. -/
  t : ℝ
  /-- Exponential foil barrier parameter `L`. -/
  L : ℝ
  /-- Ledger cut-family mass bound `M`. -/
  M : ℝ
  /-- Ledger cut-link error parameter `A`. -/
  A : ℝ
  /-- Straddler scale-coloring threshold `theta`. -/
  theta : ℝ
  /-- Passage-probability lower bound `gamma` for trial gates. -/
  gamma : ℝ

namespace Dials

variable (u : Dials)

open Classical in
/-- Stage depth schedule `depths u.K u.cycles u.run`. -/
def D := depths u.K u.cycles u.run
open Classical in
/-- Cumulative pin success rate `u.p * u.z ^ k` at stage `k`. -/
def rate (k : ℕ) := u.p * u.z ^ k
open Classical in
/-- Cumulative barrier weight margin `exp (-8 * u.L) ^ k` at stage `k`. -/
def margin (k : ℕ) := Real.exp (-8 * u.L) ^ k
open Classical in
/-- Cumulative screening reliability loss after `k` stages. -/
def cost (k : ℕ) := (k : ℝ) * ((1 + 4 ^ u.K) * u.tests.value u.K)
open Classical in
/-- Upper bound `Ledger.factor u.a u.h ^ u.K * u.theta` on straddler mass per stage. -/
def err := Board.Ledger.factor u.a u.h ^ u.K * u.theta
open Classical in
/-- Crude covering-probability bound `u.a * u.t` after merging `u.a` blocks. -/
def U := u.a * u.t
open Classical in
/-- Ledger discard loss `(u.K + 1) * u.A * u.M`. -/
def loss := (u.K + 1) * u.A * u.M
open Classical in
/-- Per-key weight bound `(1 + u.A) * u.p` for pair-collision estimates. -/
def key := (1 + u.A) * u.p
open Classical in
/-- Pair-collision parameter `2 * u.M * (u.K * (u.key + u.loss))`. -/
def beta := 2 * u.M * (u.K * (u.key + u.loss))
open Classical in
/-- Test-family capacity at stage `k` for `(u.D k).max` and `(u.D k).step`. -/
def capacity (k : ℕ) := Trial.Tests.capacity u.K (u.D k).max (u.D k).step
open Classical in
/-- Extraction error bound at stage `k` for fresh rate `u.z`. -/
def error (k : ℕ) := u.capacity k * u.U * u.z ^ u.K + (u.K + 1) * u.loss

open Classical in
/-- System of parameter inequalities ensuring all `h` stages of the construction go through. -/
structure Valid : Prop where
  /-- At least two keys per cut (`2 ≤ u.K`). -/
  keys : 2 ≤ u.K
  /-- Block-merging factor is at least two (`2 ≤ u.a`). -/
  base : 2 ≤ u.a
  /-- Initial pin rate `u.p` is positive. -/
  initial : 0 < u.p
  /-- Initial pin rate `u.p` is at most the target cap `u.t`. -/
  initial_le : u.p ≤ u.t
  /-- Target covering cap `u.t` is at most `1`. -/
  target : u.t ≤ 1
  /-- Fresh thinning rate `u.z` is positive. -/
  thin : 0 < u.z
  /-- Fresh thinning rate `u.z` is at most `1`. -/
  thin_le : u.z ≤ 1
  /-- Barrier exponent `u.L` is nonnegative. -/
  lambda : 0 ≤ u.L
  /-- Ledger mass bound `u.M` is nonnegative. -/
  mass : 0 ≤ u.M
  /-- Ledger link parameter `u.A` is nonnegative. -/
  link : 0 ≤ u.A
  /-- Straddler threshold `u.theta` is positive. -/
  scale : 0 < u.theta
  /-- Gate passage lower bound `u.gamma` is positive. -/
  passage : 0 < u.gamma
  /-- Merged crude covering bound `u.U` is at most the base threshold `u.tests.value 0`. -/
  crude : u.U ≤ u.tests.value 0
  /-- For each `k ≤ u.h`, the reliable passage margin minus screening cost is at least `u.gamma`. -/
  reliable : ∀ k ≤ u.h, u.gamma ≤ u.margin k ^ u.K - 2 * u.K * u.cost (k + 1)
  /-- For each `k < u.h`, stage-`k` capacities fit within `u.gamma * u.M` and `u.gamma * u.A`. -/
  bounds : ∀ k < u.h, u.capacity k * u.U ≤ u.gamma * u.M ∧
    u.capacity k * (u.tests.value u.K + (u.K * (u.D k).max + (u.D k).step + 1) * u.p) ≤ u.gamma *
      u.A
  /-- Pair-collision parameter satisfies `3 * u.beta < u.theta ^ 2`. -/
  compare : 3 * u.beta < u.theta ^ 2
  /-- Sum of per-key weight and discard loss is at most `u.theta`. -/
  discard : u.key + u.loss ≤ u.theta
  /-- Straddler mass bound `u.err` is at most `u.t / 32`. -/
  rare : u.err ≤ u.t / 32
  /-- Ledger mass bound `u.M` falls below the top dyadic bucket threshold `price u.t u.J`. -/
  bins : u.M < price u.t u.J
  /-- Combined per-stage error terms are at most `u.t / 4` for every `k < u.h`. -/
  small : ∀ k < u.h, 2 * u.p + u.error k + u.err + u.K * u.p * u.M ≤ u.t / 4
  /-- Single-step contraction factor `u.K * exp (-u.L)` is at most `1 / 2`. -/
  contraction : u.K * Real.exp (-u.L) ≤ 1 / 2
  /-- After `u.cycles` contractions, `(u.K * exp (-u.L)) ^ u.cycles ≤ u.t / 2`. -/
  stop : (u.K * Real.exp (-u.L)) ^ u.cycles ≤ u.t / 2

namespace Valid

variable {u} (v : u.Valid)
include v

open Classical in
/-- Target covering cap `u.t` is positive. -/
theorem tpos : 0 < u.t := v.initial.trans_le v.initial_le
open Classical in
/-- Merged crude covering bound `u.U` is positive. -/
theorem crude_pos : 0 < u.U :=
    mul_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) v.base) v.tpos
open Classical in
/-- Stage-`k` pin rate `u.rate k` is positive. -/
theorem rate_pos (k : ℕ) : 0 < u.rate k := mul_pos v.initial (pow_pos v.thin _)
open Classical in
/-- Stage-`k` pin rate `u.rate k` is at most the initial rate `u.p`. -/
theorem rate_le (k : ℕ) : u.rate k ≤ u.p :=
    mul_le_of_le_one_right v.initial.le (pow_le_one₀ v.thin.le v.thin_le)
open Classical in
/-- Ledger discard loss `u.loss` is nonnegative. -/
private theorem loss_pos : 0 ≤ u.loss := mul_nonneg (mul_nonneg (by positivity) v.link) v.mass
open Classical in
/-- Straddler error bound `u.err` is at least `u.theta`. -/
theorem err_pos : u.theta ≤ u.err :=
  le_mul_of_one_le_left v.scale.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
open Classical in
/-- Stage-`k` extraction error `u.error k` is nonnegative. -/
theorem error_pos (k : ℕ) : 0 ≤ u.error k := by
  have := v.crude_pos
  have := v.thin
  have := v.loss_pos
  unfold error
  positivity

end Valid

open Classical in
/-- Recurrence expressing `u.cost (k + 1)` as `u.cost k` plus one screening-step loss. -/
private theorem cost_succ (k : ℕ) : u.cost (k + 1) = u.cost k +
    (1 + 4 ^ u.K) * u.tests.value u.K := by
  unfold cost
  push_cast
  ring

open Classical in
/-- Type `Fin u.h → Bool` of straddler scale-color signatures. -/
abbrev Scale := Fin u.h → Bool
open Classical in
/-- Type `Option (Fin u.J)` of dyadic band-mass bucket labels. -/
abbrev Bin := Option (Fin u.J)

open Classical in
/-- Selects the covered direction for the next stage: `east` for a nonempty bin and `!east` for
`none`. -/
def dir (east : Bool) (bin : u.Bin) := if bin.isSome then east else !east

end Dials

namespace Board

open Coins

variable {I Bit : Type*} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw : coin.Raw I} {n : ℕ} {w : Board I n} {tag : Stamp Bit I} {k : ℕ} {u : Dials}

open Classical in
/-- Inductive stage-`k` invariant recording pin rate, visibility at block width `u.a ^ k`,
`(!d)`-capping at budget `(u.D k).step`, and rule reliability. -/
structure Stage (tag : Stamp Bit I) (u : Dials) (k : ℕ) (rule : Rules raw) (old : w.Round)
    (d : Bool) : Prop where
  /-- Raw pin success rate equals `u.rate k`. -/
  rate : raw.rate = u.rate k
  /-- Rule `rule` is visible at stage `k` and block width `u.a ^ k`. -/
  visible : tag.Visible w rule k (u.a ^ k)
  /-- Rule `rule` is capped at bound `u.t` in direction `!d` on `u.a ^ k`-blocks. -/
  capped : tag.Capped rule old (!d) (u.a ^ k) (u.D k).step u.t
  /-- Rule `rule` is reliable with margin `u.margin k` and loss `u.cost k`. -/
  reliable : rule.Reliable w.place u.K (u.margin k) (u.cost k)

namespace Stage

variable {rule : Rules raw} {old : w.Round} {d : Bool}
  (G : Stage tag u k rule old d) (v : u.Valid)

open Classical in
/-- Bad covering event in direction `!d` on coarsened `u.a ^ (k + 1)`-blocks at stage `k`. -/
def bad (u : Dials) (k : ℕ) (rule : Rules raw) (old : w.Round) (d : Bool) :=
  Stamp.bad rule old (!d) (u.a ^ (k + 1)) (u.D k).step

open Classical in
/-- Rule obtained by screening `rule` against `Stage.bad` with thresholds `u.tests`. -/
def screened (u : Dials) (k : ℕ) (rule : Rules raw) (old : w.Round) (d : Bool) :=
  rule.screen u.tests (bad u k rule old d)

open Classical in
include G v in
/-- Merging `u.a` blocks upgrades stage-`k` capping to block width `u.a ^ (k + 1)` and bound
`u.U`. -/
private theorem merge : tag.Capped rule old (!d) (u.a ^ (k + 1)) (u.D k).step u.U := by
  rw [pow_succ]
  exact G.capped.merge (by have := v.base; omega)

open Classical in
include G in
/-- The screened stage-`k` rule is visible at age `k` and coarsened block width `u.a ^ (k + 1)`. -/
theorem view : tag.Visible w (screened u k rule old d) k (u.a ^ (k + 1)) := by
  apply Stamp.Visible.screen
  rw [pow_succ]
  exact G.visible.enlarge _

open Classical in
include G v in
/-- The screened stage-`k` rule is reliable with margin `u.margin k` and loss `u.cost (k + 1)`. -/
theorem checked : (screened u k rule old d).Reliable w.place u.K (u.margin k) (u.cost (k + 1)) := by
  rw [u.cost_succ]
  exact rule.reliable_screen _ _ G.reliable (fun g s _ hs =>
    ((G.merge v).given g s hs).trans v.crude)

open Classical in
/-- Trial gates extracted from the screened stage-`k` rule when `k ≤ u.h`. -/
def gate (hk : k ≤ u.h) := (G.checked v).gates (v.reliable k hk) u.tests (bad u k rule old d)
  (fun _ _ h => h.2)

open Classical in
include G v in
/-- Crude covering probability bound `u.U` for watched keys of the screened rule on each
`u.a ^ (k + 1)`-block. -/
theorem crude (hide s : Finset I) (hs : s ⊆ hide) (j : ℕ) (i : I)
    (hi : w.place i ∈ piece (u.a ^ (k + 1)) j) :
    coin.law.prob (old.Cover (piece (u.a ^ (k + 1)) j) (!d) (u.D k).step
      ((screened u k rule old d).watch hide s) i) ≤ u.U := by
  apply le_trans _ (((G.merge v) hide s hs j).bound i hi)
  apply coin.law.mono
  intro x hc
  exact hc.mono (Finset.sdiff_subset_sdiff (rule.screen_pass ..) Finset.Subset.rfl)

open Classical in
/-- Constructs a `Board.Ledger` for `G.gate` on each `u.a ^ (k + 1)`-block when `k < u.h`. -/
theorem ledger (hk : k < u.h) (j : ℕ) :
    Ledger (G.gate v hk.le) old (piece (u.a ^ (k + 1)) j) d (u.D k) u.M u.A := by
  have h := v.bounds k hk
  have hr : raw.pins.rate ≤ u.p := G.rate.le.trans (v.rate_le k)
  apply Ledger.make v.passage (u.tests.positive _).le v.mass v.link
    ((G.checked v).resample _ _ _ _) h.1 ?_ ?_ ?_
  · apply le_trans _ h.2
    unfold Dials.capacity
    gcongr
  · intro x g hg hn
    rw [← w.home_eq hg]
    exact Stamp.available rule u.tests hn
  · intro i hi
    have hh := G.crude v ∅ ∅ Finset.Subset.rfl j i hi
    apply le_trans _ hh
    apply coin.law.mono
    intro x hc
    simp only [Round.Cover, Rules.watch, Raw.force_empty, Finset.sdiff_empty]
    exact hc

end Stage
end Board
end Cslib.Polyhedra.Hirsch.Layer
