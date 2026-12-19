/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.BlockNetwork
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block-trajectory partitions, fan-out-1 live-slot factor graphs, and Savitch–HPV envelopes

Combinatorial and analytic formalizations for Hopcroft–Paul–Valiant [HopcroftPaulValiant1977]
block-trajectory decompositions and their `d`-dimensional and Savitch-hybrid [Savitch1970]
generalizations, built on `Turing.MultiTapePTM.Schedule`, `lastBefore`, `firstAfter`, and
`Cslib.Circuits.Frontier.TensorNetwork`:

1. **`1`-Lipschitz block windows on `ℤ` and `ℤ^d`:** for block width `b > 0` and any `1`-Lipschitz
   trajectory `h : ℕ → ℤ`, steps `s ∈ [e * b, (e + 1) * b]` stay inside the 3-block window
   `[b * (j(e) - 1), b * (j(e) + 2))` around `j(e) = ⌊h(e * b) / b⌋` with unit epoch shifts, and on
   `ℤ^d` stay inside the `3 ^ d` neighboring hypercubes (`gridWindow`), yielding
   `3 ^ ((d * k + 1) * m)` grid schedules (`card_gridTrajectory`).
2. **`prevSlot` / `nextSlot` duality and fan-out `≤ 1`:** input slot `(e, ℓ, η)` reads output slot
   `(e', ℓ, η')` iff `nextSlot τ e' ℓ η' = some (e, η)`, so every output slot has `1` consumer if
   live and `0` otherwise (`card_consumers_eq`).
3. **Live-slot bipartite Boolean factor graph (`EpochSystem.liveFactorGraph`):** for an abstract
   `m`-epoch, `k`-tape `EpochSystem` with control width `c_α` and block width `c_blk`, wiring only
   `LiveSlot τ` outputs and subdividing yields a bipartite Boolean `TensorNetwork` satisfying
   `#acc = ∑ τ, Z(H_τ)` with `≤ 2 * m * (3 * k * c_blk + c_α)` edges and maximum degree
   `≤ max 2 (6 * k * c_blk + 2 * c_α)`. Unlike `Turing.MultiTapePTM.blockNetwork`
   (`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/BlockNetwork.lean`) and
   `explicitBlockNetwork` (see
   `CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/ExplicitBlockNetwork.lean`),
   dead-slot wires and sink vertices are omitted completely. No `MultiTapePTM → EpochSystem` bridge
   is constructed here (`headBlock none` tracks input shifts for `trajectory w = τ`, while
   `stepEpoch` does not read `headBlock none` directly).
4. **Hybrid Savitch–HPV envelope (`hybridSavitchHPVEnvelope`):** defines the real recurrence
   envelope `S*(t, s) = min (t / √(log₂ t)) (s * log₂ (2 + t / (s * √(log₂ t))))` (without claiming
   a Turing-machine space simulation here), proves recursion-depth balancing, and shows that at
   `s = t / log₂ t`, `S*(t, s) ≤ t * log₂ (log₂ t) / log₂ t` (`t ≥ 16`), strictly beating both pure
   HPV and Savitch for `t > 16`.

## Main definitions

* `Cslib.Complexity.HPV.IsOneLipschitz`, `Cslib.Complexity.HPV.epochBlock`,
  `Cslib.Complexity.HPV.trajectoryOfHeads`: `1`-Lipschitz head trajectories, `b`-cell epoch blocks,
  and movement schedules.
* `Cslib.Complexity.HPV.IsOneLipschitzGrid`, `Cslib.Complexity.HPV.gridEpochBlock`,
  `Cslib.Complexity.HPV.gridWindow`, `Cslib.Complexity.HPV.GridTrajectory`: `d`-dimensional `ℤ^d`
  hypercube block windows and trajectories.
* `Cslib.Complexity.HPV.prevSlot`, `Cslib.Complexity.HPV.nextSlot`: upstream provider and unique
  downstream consumer of a work-tape window slot.
* `Cslib.Complexity.HPV.EpochStepOut`, `Cslib.Complexity.HPV.EpochSystem`,
  `Cslib.Complexity.HPV.GlobalEpochState`, `Cslib.Complexity.HPV.LiveSlot`,
  `Cslib.Complexity.HPV.LiveWire`, `Cslib.Complexity.HPV.EpochSystem.liveFactorGraph`: abstract
  `k`-tape epoch system and its fan-out-1 live-slot bipartite Boolean factor graph.
* `Cslib.Complexity.HPV.hybridSavitchHPVEnvelope`: the hybrid Savitch–HPV envelope `S*(t, s)`.

## Main results

* `Cslib.Complexity.HPV.cell_mem_threeBlockWindow`,
  `Cslib.Complexity.HPV.abs_div_sub_epochBlock_le_one`,
  `Cslib.Complexity.HPV.abs_epochBlock_succ_sub_le_one`,
  `Cslib.Complexity.HPV.scheduleBlock_trajectoryOfHeads`: 3-block window containment, block-shift
  bound, and schedule reconstruction.
* `Cslib.Complexity.HPV.card_gridWindow`, `Cslib.Complexity.HPV.gridBlock_mem_gridWindow`,
  `Cslib.Complexity.HPV.card_gridTrajectory`: `3 ^ d` hypercube window containment and
  `3 ^ ((d * k + 1) * m)` grid trajectory count.
* `Cslib.Complexity.HPV.prevSlot_eq_some_iff_nextSlot_eq_some`,
  `Cslib.Complexity.HPV.prevSlot_unique`, `Cslib.Complexity.HPV.card_consumers_eq`: exact
  `prevSlot`/`nextSlot` duality and fan-out `0`/`1` consumer count.
* `Cslib.Complexity.HPV.EpochSystem.isBipartite_liveFactorGraph`,
  `Cslib.Complexity.HPV.EpochSystem.contraction_liveFactorGraph`,
  `Cslib.Complexity.HPV.EpochSystem.sum_contraction_liveFactorGraph`,
  `Cslib.Complexity.HPV.EpochSystem.card_liveFactorGraph_edges_eq`,
  `Cslib.Complexity.HPV.EpochSystem.card_liveFactorGraph_edges_le`,
  `Cslib.Complexity.HPV.EpochSystem.maxDegreeLE_liveFactorGraph`: bipartiteness,
  `#acc = ∑ τ, Z(H_τ)`, and exact edge/degree bounds.
* `Cslib.Complexity.HPV.exists_depth_savitchHPV_le`,
  `Cslib.Complexity.HPV.hybridSavitchHPVEnvelope_div_logb_le`,
  `Cslib.Complexity.HPV.hybridSavitchHPVEnvelope_div_logb_lt_hpv_and_savitch`: non-asymptotic
  Savitch–HPV compression and strict dominance at `s = t / log₂ t`.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On Time Versus Space*][HopcroftPaulValiant1977]
* [W. J. Savitch, *Relationships Between Nondeterministic and Deterministic Tape
  Complexities*][Savitch1970]
-/

public section

namespace Cslib.Complexity.HPV

open Finset Function Cslib.Circuits.Frontier Turing.MultiTapePTM
open scoped BigOperators

/-! ### Section 1: `1`-Lipschitz head motion, `b`-cell blocks, and `ℤ^d` hypercube windows -/

/-- Trajectory `h : ℕ → ℤ` moves by at most one cell per step: `|h(s + 1) - h(s)| ≤ 1`. -/
@[expose] def IsOneLipschitz (h : ℕ → ℤ) : Prop :=
  ∀ s, |h (s + 1) - h s| ≤ 1

private theorem abs_sub_le_of_isOneLipschitz {h : ℕ → ℤ} (hlip : IsOneLipschitz h) {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) :
    |h s₂ - h s₁| ≤ (s₂ : ℤ) - s₁ := by
  induction s₂, hs using Nat.le_induction with
  | base => simp only [sub_self, abs_zero, le_refl]
  | succ s₂ _ ih =>
    have hstep := abs_le.mp (hlip s₂)
    have hprev := abs_le.mp ih
    rw [abs_le]; push_cast; constructor <;> linarith

/-- Block index `⌊h(e * b) / b⌋` occupied by `h` at the start of epoch `e`. -/
@[expose] def epochBlock (b : ℕ) (h : ℕ → ℤ) (e : ℕ) : ℤ :=
  h (e * b) / b

/-- **3-block window cell containment:** for `b > 0` and `1`-Lipschitz `h`, every
`s ∈ [e * b, (e + 1) * b]` satisfies
`b * (epochBlock b h e - 1) ≤ h s < b * (epochBlock b h e + 2)`. -/
theorem cell_mem_threeBlockWindow {b : ℕ} (hb : 0 < b) {h : ℕ → ℤ} (hlip : IsOneLipschitz h)
    {e s : ℕ} (hlo : e * b ≤ s) (hhi : s ≤ (e + 1) * b) :
    (b : ℤ) * (epochBlock b h e - 1) ≤ h s ∧ h s < (b : ℤ) * (epochBlock b h e + 2) := by
  have hb' : (0 : ℤ) < b := mod_cast hb
  have hdist : |h s - h (e * b)| ≤ b := (abs_sub_le_of_isOneLipschitz hlip hlo).trans <| by
    have hsub : s - e * b ≤ b := by rw [Nat.succ_mul] at hhi; omega
    zify [hlo] at hsub; exact hsub
  have hdiv := Int.mul_ediv_add_emod (h (e * b)) b
  have hmod0 := Int.emod_nonneg (h (e * b)) hb'.ne'
  have hmod1 := Int.emod_lt_of_pos (h (e * b)) hb'
  have habs := abs_le.mp hdist
  unfold epochBlock
  rw [mul_sub, mul_one, mul_add, show (b : ℤ) * 2 = 2 * b from mul_comm _ _]
  constructor <;> omega

/-- **3-block window index bound:** `|h s / b - epochBlock b h e| ≤ 1` on `[e * b, (e + 1) * b]`. -/
theorem abs_div_sub_epochBlock_le_one {b : ℕ} (hb : 0 < b) {h : ℕ → ℤ} (hlip : IsOneLipschitz h)
    {e s : ℕ} (hlo : e * b ≤ s) (hhi : s ≤ (e + 1) * b) :
    |h s / b - epochBlock b h e| ≤ 1 := by
  obtain ⟨hc₁, hc₂⟩ := cell_mem_threeBlockWindow hb hlip hlo hhi
  have hb' : (0 : ℤ) < b := mod_cast hb
  have hdiv := Int.mul_ediv_add_emod (h s) b
  have hmod0 := Int.emod_nonneg (h s) hb'.ne'
  have hmod1 := Int.emod_lt_of_pos (h s) hb'
  have hu := lt_of_mul_lt_mul_left (by linarith : (b : ℤ) * (h s / b) < b * (epochBlock b h e + 2))
    hb'.le
  have hl := lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; linarith :
    (b : ℤ) * (epochBlock b h e - 1) < b * (h s / b + 1)) hb'.le
  rw [abs_le]; constructor <;> omega

/-- Consecutive epoch blocks shift by at most `1`. -/
theorem abs_epochBlock_succ_sub_le_one {b : ℕ} (hb : 0 < b) {h : ℕ → ℤ} (hlip : IsOneLipschitz h)
    (e : ℕ) :
    |epochBlock b h (e + 1) - epochBlock b h e| ≤ 1 :=
  abs_div_sub_epochBlock_le_one hb hlip (Nat.mul_le_mul_right b (Nat.le_succ e)) le_rfl

/-- Movement schedule of `k + 1` head trajectories across `m` epochs. -/
@[expose] def trajectoryOfHeads {k : ℕ} (b m : ℕ) (heads : Option (Fin k) → ℕ → ℤ) :
    Schedule k m :=
  fun e head =>
      SignType.sign (epochBlock b (heads head) (e.val + 1) - epochBlock b (heads head) e.val)

/-- Each entry of `trajectoryOfHeads` casts to `epochBlock ... (e + 1) - epochBlock ... e`. -/
theorem coe_trajectoryOfHeads {k b m : ℕ} (hb : 0 < b) {heads : Option (Fin k) → ℕ → ℤ}
    {head : Option (Fin k)} (hlip : IsOneLipschitz (heads head)) (e : Fin m) :
    ((trajectoryOfHeads b m heads e head : SignType) : ℤ) =
      epochBlock b (heads head) (e.val + 1) - epochBlock b (heads head) e.val := by
  have hd := abs_epochBlock_succ_sub_le_one hb hlip e.val
  unfold trajectoryOfHeads
  generalize epochBlock b (heads head) (e.val + 1) - epochBlock b (heads head) e.val = d at hd ⊢
  rcases (by rw [abs_le] at hd; omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl <;> rfl

/-- `scheduleBlock` of `trajectoryOfHeads` recovers `epochBlock` when starting in block `0`. -/
theorem scheduleBlock_trajectoryOfHeads {k b m : ℕ} (hb : 0 < b) {heads : Option (Fin k) → ℕ → ℤ}
    {head : Option (Fin k)} (hlip : IsOneLipschitz (heads head))
    (hzero : epochBlock b (heads head) 0 = 0) {e : ℕ} (he : e ≤ m) :
    scheduleBlock (trajectoryOfHeads b m heads) e head = epochBlock b (heads head) e := by
  induction e with
  | zero => rw [scheduleBlock_zero, hzero]
  | succ e ih =>
    have hem : e < m := by omega
    rw [scheduleBlock_succ _ hem, ih (by omega), coe_trajectoryOfHeads hb hlip ⟨e, hem⟩]; ring

/-- Coordinatewise `1`-Lipschitz `ℤ^d` head trajectory. -/
@[expose] def IsOneLipschitzGrid {d : ℕ} (h : ℕ → Fin d → ℤ) : Prop :=
  ∀ coord, IsOneLipschitz fun s => h s coord

/-- Hypercube block coordinate `⌊h(e * ℓ)_c / ℓ⌋` on `ℤ^d` at epoch `e`. -/
@[expose] def gridEpochBlock {d : ℕ} (ℓ : ℕ) (h : ℕ → Fin d → ℤ) (e : ℕ) (coord : Fin d) : ℤ :=
  epochBlock ℓ (fun s => h s coord) e

/-- The `3 ^ d` neighboring hypercube blocks `center + {-1, 0, +1}^d`. -/
@[expose] def gridWindow {d : ℕ} (center : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  univ.image fun η : Fin d → SignType => fun coord => center coord + (η coord : ℤ)

/-- Every `d`-dimensional window has cardinality `3 ^ d`. -/
theorem card_gridWindow {d : ℕ} (center : Fin d → ℤ) :
    #(gridWindow center) = 3 ^ d := by
  unfold gridWindow
  rw [card_image_of_injective]
  · simp only [card_univ, Fintype.card_fun, Fintype.card_fin]; rfl
  · intro η₁ η₂ h
    funext coord
    have hcast : ((η₁ coord : SignType) : ℤ) = (η₂ coord : SignType) := by
      have hc := congrFun h coord; dsimp only at hc; omega
    revert hcast; cases η₁ coord <;> cases η₂ coord <;> decide

/-- **`3 ^ d` hypercube window containment** for `1`-Lipschitz `ℤ^d` trajectories. -/
theorem gridBlock_mem_gridWindow {d ℓ : ℕ} (hℓ : 0 < ℓ) {h : ℕ → Fin d → ℤ}
    (hlip : IsOneLipschitzGrid h) {e s : ℕ} (hlo : e * ℓ ≤ s) (hhi : s ≤ (e + 1) * ℓ) :
    (fun coord => h s coord / ℓ) ∈ gridWindow (gridEpochBlock ℓ h e) := by
  rw [gridWindow, mem_image]
  refine ⟨fun coord => SignType.sign (h s coord / ℓ - gridEpochBlock ℓ h e coord), mem_univ _,
    funext fun coord => ?_⟩
  have hd := abs_div_sub_epochBlock_le_one hℓ (hlip coord) hlo hhi
  dsimp only [gridEpochBlock]
  have hsign :
      ((SignType.sign (h s coord / ℓ - epochBlock ℓ (fun s => h s coord) e) : SignType) : ℤ) =
        h s coord / ℓ - epochBlock ℓ (fun s => h s coord) e := by
    generalize h s coord / ℓ - epochBlock ℓ (fun s => h s coord) e = d at hd ⊢
    rcases (by rw [abs_le] at hd; omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl <;> rfl
  linarith [hsign]

/-- `m`-epoch movement schedule for `k` `d`-dimensional work tapes plus a `1`-D input tape. -/
abbrev GridTrajectory (d k m : ℕ) : Type :=
  Fin m → Option (Fin k × Fin d) → SignType

/-- Cardinality `3 ^ ((d * k + 1) * m)` of `GridTrajectory d k m`. -/
theorem card_gridTrajectory (d k m : ℕ) :
    Fintype.card (GridTrajectory d k m) = 3 ^ ((d * k + 1) * m) := by
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card SignType = 3 from rfl, ← pow_mul]
  exact congrArg (3 ^ ·) (by ring)

/-! ### Section 2: `prevSlot`, `nextSlot`, exact duality, and fan-out `≤ 1` -/

/-- `portOf` recovers the port index `η` from `portBlock τ e ℓ η`. -/
theorem portOf_portBlock {k m : ℕ} (τ : Schedule k m) (e : Fin m) (ℓ : Fin k)
    (η : Fin 3) :
    portOf τ e ℓ (portBlock τ e ℓ η) = η := by
  have := η.isLt
  apply Fin.ext
  simp only [portOf, portBlock]
  omega

/-- Most recent earlier epoch slot `(e', η')` (`e' < e`) visiting `portBlock τ e ℓ η`, or `none`. -/
def prevSlot {k m : ℕ} (τ : Schedule k m) (e : Fin m) (ℓ : Fin k) (η : Fin 3) :
    Option (Fin m × Fin 3) :=
  (lastBefore (InWindow τ ℓ (portBlock τ e ℓ η)) e).map fun e' =>
    (e', portOf τ e' ℓ (portBlock τ e ℓ η))

/-- Earliest later epoch slot `(e, η)` (`e > e'`) reading `portBlock τ e' ℓ η'`, or `none`. -/
def nextSlot {k m : ℕ} (τ : Schedule k m) (e' : Fin m) (ℓ : Fin k) (η' : Fin 3) :
    Option (Fin m × Fin 3) :=
  (firstAfter (InWindow τ ℓ (portBlock τ e' ℓ η')) e').map fun e =>
    (e, portOf τ e ℓ (portBlock τ e' ℓ η'))

/-- Characterization of `prevSlot τ e ℓ η = some (e', η')`. -/
theorem prevSlot_eq_some_iff {k m : ℕ} {τ : Schedule k m} {e e' : Fin m} {ℓ : Fin k}
    {η η' : Fin 3} :
    prevSlot τ e ℓ η = some (e', η') ↔
      e' < e ∧ portBlock τ e' ℓ η' = portBlock τ e ℓ η ∧
        ∀ j : Fin m, e' < j → j < e → ¬ InWindow τ ℓ (portBlock τ e ℓ η) j := by
  rw [prevSlot, Option.map_eq_some_iff]
  refine ⟨fun ⟨_, hlast, heq⟩ => ?_, fun ⟨hlt, hpb, hbetween⟩ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hlt, hin, hbetween⟩ := lastBefore_eq_some_iff.mp hlast
    exact ⟨hlt, portBlock_portOf hin, hbetween⟩
  · refine ⟨e', lastBefore_eq_some_iff.mpr ⟨hlt, hpb ▸ inWindow_portBlock τ e' ℓ η', hbetween⟩, ?_⟩
    rw [← hpb, portOf_portBlock]

/-- `prevSlot τ e ℓ η = none` iff no `j < e` visits `portBlock τ e ℓ η`. -/
theorem prevSlot_eq_none_iff {k m : ℕ} {τ : Schedule k m} {e : Fin m} {ℓ : Fin k}
    {η : Fin 3} :
    prevSlot τ e ℓ η = none ↔ ∀ j : Fin m, j < e → ¬ InWindow τ ℓ (portBlock τ e ℓ η) j := by
  rw [prevSlot, Option.map_eq_none_iff, lastBefore_eq_none_iff]

/-- `nextSlot τ e' ℓ η' = none` iff no `j > e'` visits `portBlock τ e' ℓ η'`. -/
theorem nextSlot_eq_none_iff {k m : ℕ} {τ : Schedule k m} {e' : Fin m} {ℓ : Fin k}
    {η' : Fin 3} :
    nextSlot τ e' ℓ η' = none ↔ ∀ j : Fin m, e' < j → ¬ InWindow τ ℓ (portBlock τ e' ℓ η') j := by
  rw [nextSlot, Option.map_eq_none_iff, firstAfter_eq_none_iff]

/-- **Exact `prevSlot` / `nextSlot` duality.** -/
theorem prevSlot_eq_some_iff_nextSlot_eq_some {k m : ℕ} (τ : Schedule k m) (e e' : Fin m)
    (ℓ : Fin k) (η η' : Fin 3) :
    prevSlot τ e ℓ η = some (e', η') ↔ nextSlot τ e' ℓ η' = some (e, η) := by
  simp only [prevSlot, nextSlot, Option.map_eq_some_iff]
  constructor <;> rintro ⟨_, hopt, heq⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  · have hpb := portBlock_portOf (lastBefore_eq_some_iff.mp hopt).2.1
    rw [hpb]
    exact ⟨e, firstAfter_of_lastBefore (inWindow_portBlock τ e ℓ η) hopt, by rw [portOf_portBlock]⟩
  · have hpb := portBlock_portOf (firstAfter_eq_some_iff.mp hopt).2.1
    rw [hpb]
    exact ⟨e', lastBefore_of_firstAfter (inWindow_portBlock τ e' ℓ η') hopt,
      by rw [portOf_portBlock]⟩

/-- Any slot selected by `prevSlot` is live (`nextSlot.isSome = true`). -/
theorem isSome_nextSlot_of_prevSlot {k m : ℕ} {τ : Schedule k m} {e e' : Fin m} {ℓ : Fin k}
    {η η' : Fin 3} (h : prevSlot τ e ℓ η = some (e', η')) :
    (nextSlot τ e' ℓ η').isSome = true := by
  rw [(prevSlot_eq_some_iff_nextSlot_eq_some τ e e' ℓ η η').mp h]; rfl

/-- **Fan-out `≤ 1`:** at most one downstream `(e, η)` consumes output slot `(e', ℓ, η')`. -/
theorem prevSlot_unique {k m : ℕ} {τ : Schedule k m} {e₁ e₂ e' : Fin m} {ℓ : Fin k}
    {η₁ η₂ η' : Fin 3} (h₁ : prevSlot τ e₁ ℓ η₁ = some (e', η'))
    (h₂ : prevSlot τ e₂ ℓ η₂ = some (e', η')) :
    (e₁, η₁) = (e₂, η₂) := by
  rw [prevSlot_eq_some_iff_nextSlot_eq_some] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- **Consumer count:** output slot `(e', ℓ, η')` has `1` consumer if live, else `0`. -/
theorem card_consumers_eq {k m : ℕ} (τ : Schedule k m) (e' : Fin m) (ℓ : Fin k) (η' : Fin 3) :
    #(univ.filter fun p : Fin m × Fin 3 => prevSlot τ p.1 ℓ p.2 = some (e', η')) =
      if (nextSlot τ e' ℓ η').isSome then 1 else 0 := by
  cases hn : nextSlot τ e' ℓ η' with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, card_eq_zero,
      filter_eq_empty_iff, mem_univ, forall_true_left]
    exact fun _ hp => Bool.noConfusion (hn ▸ isSome_nextSlot_of_prevSlot hp)
  | some p₀ =>
    simp only [Option.isSome_some, ↓reduceIte]
    rw [show (univ.filter fun p : Fin m × Fin 3 => prevSlot τ p.1 ℓ p.2 = some (e', η')) = {p₀} by
      ext ⟨e, η⟩
      rw [mem_filter, mem_singleton, and_iff_right (mem_univ _),
        prevSlot_eq_some_iff_nextSlot_eq_some, hn, Option.some.injEq, eq_comm], card_singleton]

/-! ### Section 3: Abstract `k`-tape `EpochSystem` and live-slot bipartite factor graph -/

/-- Local epoch step output: next control, leaving 3-block windows, and head block shifts. -/
structure EpochStepOut (k : ℕ) (Control BlockVal : Type*) where
  /-- Leaving control metadata. -/
  nextControl : Control
  /-- Leaving 3-block window contents on each work tape. -/
  outWindow : Fin k → Fin 3 → BlockVal
  /-- Head block shifts for input (`none`) and work tapes (`some ℓ`). -/
  shift : Option (Fin k) → SignType

/-- Abstract `m`-epoch, `k`-work-tape transition system with fixed-width work-tape blocks. -/
structure EpochSystem (k m : ℕ) (Control BlockVal EpochWitness : Type*) where
  /-- Initial control metadata at epoch `0`. -/
  initControl : Control
  /-- Blank contents of untouched work-tape blocks. -/
  blankBlock : BlockVal
  /-- Deterministic local epoch step from `(epoch, witness, inControl, inWindow)`. -/
  stepEpoch : Fin m → EpochWitness → Control → (Fin k → Fin 3 → BlockVal) →
    EpochStepOut k Control BlockVal
  /-- Acceptance predicate on final control after epoch `m - 1`. -/
  isAccept : Control → Bool

/-- Global `ℤ`-indexed tape state between epochs of an `EpochSystem`. -/
structure GlobalEpochState (k : ℕ) (Control BlockVal : Type*) where
  /-- Current control metadata. -/
  control : Control
  /-- Current integer block positions of all `k + 1` heads. -/
  headBlock : Option (Fin k) → ℤ
  /-- `ℤ`-indexed block contents on each work tape. -/
  tapes : Fin k → ℤ → BlockVal

/-- Live work-tape output slot `(epoch, tape, port)` read at a later epoch (`nextSlot.isSome`). -/
@[ext]
structure LiveSlot {k m : ℕ} (τ : Schedule k m) : Type where
  /-- Emitting epoch `e' : Fin m`. -/
  epoch : Fin m
  /-- Work-tape index `ℓ : Fin k`. -/
  tape : Fin k
  /-- Leaving window slot `η' : Fin 3`. -/
  port : Fin 3
  /-- Proof that a later epoch reads this slot again. -/
  isLive : (nextSlot τ epoch tape port).isSome = true
  deriving DecidableEq

instance {k m : ℕ} (τ : Schedule k m) : Fintype (LiveSlot τ) :=
  Fintype.ofEquiv
    { s : Fin m × Fin k × Fin 3 // let (e', ℓ, η') := s; (nextSlot τ e' ℓ η').isSome = true }
    { toFun | ⟨(e', ℓ, η'), h⟩ => ⟨e', ℓ, η', h⟩
      invFun := fun s => ⟨(s.epoch, s.tape, s.port), s.isLive⟩
      left_inv | ⟨(_, _, _), _⟩ => rfl
      right_inv := fun s => by cases s; rfl }

/-- Boolean wires before subdivision: `(m - 1)` control bundles and `LiveSlot τ` bundles. -/
abbrev LiveWire {k m : ℕ} (τ : Schedule k m) (c_α c_blk : ℕ) : Type :=
  (Fin (m - 1) × Fin c_α) ⊕ (LiveSlot τ × Fin c_blk)

instance {k m c_α c_blk : ℕ} (τ : Schedule k m) : DecidableEq (LiveWire τ c_α c_blk) :=
  inferInstanceAs (DecidableEq ((Fin (m - 1) × Fin c_α) ⊕ (LiveSlot τ × Fin c_blk)))

namespace EpochSystem

variable {k m : ℕ} {Control BlockVal EpochWitness : Type*}
variable (S : EpochSystem k m Control BlockVal EpochWitness)

/-- Initial global state at epoch `0`. -/
@[expose] def initGlobalState : GlobalEpochState k Control BlockVal where
  control := S.initControl
  headBlock := fun _ => 0
  tapes := fun _ _ => S.blankBlock

/-- Global transition for epoch `e` updating only the 3-block window around each work head. -/
@[expose] def stepGlobal (e : Fin m) (we : EpochWitness)
    (st : GlobalEpochState k Control BlockVal) : GlobalEpochState k Control BlockVal :=
  let win : Fin k → Fin 3 → BlockVal :=
    fun ℓ η => st.tapes ℓ (st.headBlock (some ℓ) + (η : ℕ) - 1)
  let out := S.stepEpoch e we st.control win
  { control := out.nextControl
    headBlock := fun head => st.headBlock head + (out.shift head : ℤ)
    tapes := fun ℓ z =>
      if |st.headBlock (some ℓ) - z| ≤ 1 then
        out.outWindow ℓ ⟨(z - st.headBlock (some ℓ) + 1).toNat % 3, Nat.mod_lt _ (by decide)⟩
      else st.tapes ℓ z }

/-- Global state after the first `n` epochs on witness sequence `w`. -/
@[expose] def runUpTo (w : Fin m → EpochWitness) : ℕ → GlobalEpochState k Control BlockVal
  | 0 => S.initGlobalState
  | n + 1 =>
    if hn : n < m then S.stepGlobal ⟨n, hn⟩ (w ⟨n, hn⟩) (runUpTo w n)
    else runUpTo w n

@[simp] theorem runUpTo_zero (w : Fin m → EpochWitness) :
    S.runUpTo w 0 = S.initGlobalState := rfl

theorem runUpTo_succ_of_lt (w : Fin m → EpochWitness) {n : ℕ} (hn : n < m) :
    S.runUpTo w (n + 1) = S.stepGlobal ⟨n, hn⟩ (w ⟨n, hn⟩) (S.runUpTo w n) := by
  simp only [runUpTo, dite_eq_left hn]

/-- Local step output at epoch `e` along the global run of `w`. -/
@[expose] def epochStepAt (w : Fin m → EpochWitness) (e : Fin m) :
    EpochStepOut k Control BlockVal :=
  let st := S.runUpTo w e.val
  S.stepEpoch e (w e) st.control fun ℓ η => st.tapes ℓ (st.headBlock (some ℓ) + (η : ℕ) - 1)

/-- Movement schedule realized by witness sequence `w`. -/
@[expose] def trajectory (w : Fin m → EpochWitness) : Schedule k m :=
  fun e => (S.epochStepAt w e).shift

/-- Global acceptance of witness sequence `w` after `m` epochs. -/
@[expose] def accepts (w : Fin m → EpochWitness) : Bool :=
  S.isAccept (S.runUpTo w m).control

/-- Local factor condition at epoch `e` on wire assignment `y` and witness `we`. -/
private def EpochLocalHolds {c_α c_blk : ℕ} (τ : Schedule k m)
    (codeControl : Control → Fin c_α → Bool) (codeBlock : BlockVal → Fin c_blk → Bool)
    (e : Fin m) (y : LiveWire τ c_α c_blk → Bool) (we : EpochWitness) : Prop :=
  ∃ (α_in : Control) (win_in : Fin k → Fin 3 → BlockVal),
    (if he0 : e.val = 0 then α_in = S.initControl
      else (fun bit => y (.inl (⟨e.val - 1, by omega⟩, bit))) = codeControl α_in) ∧
    (∀ ℓ η, prevSlot τ e ℓ η = none → win_in ℓ η = S.blankBlock) ∧
    (∀ ℓ η e' η' (hprev : prevSlot τ e ℓ η = some (e', η')),
      (fun bit => y (.inr (⟨e', ℓ, η', isSome_nextSlot_of_prevSlot hprev⟩, bit))) =
        codeBlock (win_in ℓ η)) ∧
    let out := S.stepEpoch e we α_in win_in
    out.shift = τ e ∧
    (if hlast : e.val + 1 < m then
      (fun bit => y (.inl (⟨e.val, by omega⟩, bit))) = codeControl out.nextControl
    else S.isAccept out.nextControl = true) ∧
    ∀ ℓ η' (hlive : (nextSlot τ e ℓ η').isSome = true),
      (fun bit => y (.inr (⟨e, ℓ, η', hlive⟩, bit))) = codeBlock (out.outWindow ℓ η')

/-- Source epoch of a wire in `LiveWire τ c_α c_blk`. -/
private def liveWireSrc {c_α c_blk : ℕ} (τ : Schedule k m) : LiveWire τ c_α c_blk → Fin m
  | .inl (b, _) => ⟨b.val, by omega⟩
  | .inr (s, _) => s.epoch

/-- Target epoch of a wire in `LiveWire τ c_α c_blk`. -/
private def liveWireTgt {c_α c_blk : ℕ} (τ : Schedule k m) : LiveWire τ c_α c_blk → Fin m
  | .inl (b, _) => ⟨b.val + 1, by omega⟩
  | .inr (s, _) => ((nextSlot τ s.epoch s.tape s.port).get s.isLive).1

private theorem liveWireSrc_lt_tgt {c_α c_blk : ℕ} (τ : Schedule k m)
    (w : LiveWire τ c_α c_blk) :
    liveWireSrc τ w < liveWireTgt τ w := by
  rcases w with ⟨b, _⟩ | ⟨⟨e', ℓ, η', hlive⟩, _⟩
  · simp only [liveWireSrc, liveWireTgt, Fin.lt_def]; omega
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hlive
    simp only [liveWireSrc, liveWireTgt, hp, Option.get_some]
    exact (prevSlot_eq_some_iff.mp
      ((prevSlot_eq_some_iff_nextSlot_eq_some τ p.1 e' ℓ p.2 η').mpr hp)).1

private theorem epochLocalHolds_congr {c_α c_blk : ℕ} (τ : Schedule k m)
    (codeControl : Control → Fin c_α → Bool) (codeBlock : BlockVal → Fin c_blk → Bool)
    (e : Fin m) {y y' : LiveWire τ c_α c_blk → Bool}
    (h : ∀ w, liveWireSrc τ w = e ∨ liveWireTgt τ w = e → y w = y' w)
    (we : EpochWitness) :
    S.EpochLocalHolds τ codeControl codeBlock e y we ↔
      S.EpochLocalHolds τ codeControl codeBlock e y' we := by
  unfold EpochLocalHolds
  refine exists_congr fun α_in => exists_congr fun win_in =>
    and_congr ?_ (and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ ?_))))
  · split_ifs with he0
    · exact Iff.rfl
    · rw [funext fun bit => h _ (Or.inr (Fin.ext (by simp only [liveWireTgt]; omega)))]
  · refine forall_congr' fun ℓ => forall_congr' fun η =>
      forall_congr' fun e' => forall_congr' fun η' => forall_congr' fun hprev => ?_
    have hnext := (prevSlot_eq_some_iff_nextSlot_eq_some τ e e' ℓ η η').mp hprev
    rw [funext fun bit => h _ (Or.inr (by simp only [liveWireTgt, hnext, Option.get_some]))]
  · split_ifs with hlast
    · rw [funext fun bit => h _ (Or.inl rfl)]
    · exact Iff.rfl
  · refine forall_congr' fun ℓ => forall_congr' fun η' => forall_congr' fun hlive => ?_
    rw [funext fun bit => h _ (Or.inl rfl)]

/-- Live-slot Boolean network on `Fin m` epoch vertices before subdivision (zero wires on
unconsumed output slots). -/
private noncomputable def liveBinaryNetwork [Fintype EpochWitness] {c_α c_blk : ℕ}
    (τ : Schedule k m) (codeControl : Control → Fin c_α → Bool)
    (codeBlock : BlockVal → Fin c_blk → Bool) :
    TensorNetwork ℕ Bool (Fin m) (LiveWire τ c_α c_blk) where
  src := liveWireSrc τ
  tgt := liveWireTgt τ
  tensor e y :=
    @Finset.card _ (@Finset.filter _ (fun we => S.EpochLocalHolds τ codeControl codeBlock e y we)
      (fun _ => Classical.propDecidable _) univ)
  tensor_congr e y y' h := by
    classical
    congr 1
    ext we
    simp only [mem_filter, mem_univ, true_and]
    exact S.epochLocalHolds_congr τ codeControl codeBlock e h we

/-- **Live-slot bipartite Boolean factor graph** `H_τ` via `TensorNetwork.subdivide`. -/
noncomputable def liveFactorGraph [Fintype EpochWitness] {c_α c_blk : ℕ}
    (τ : Schedule k m) (codeControl : Control → Fin c_α → Bool)
    (codeBlock : BlockVal → Fin c_blk → Bool) :
    TensorNetwork ℕ Bool (Fin m ⊕ LiveWire τ c_α c_blk)
      (LiveWire τ c_α c_blk ⊕ LiveWire τ c_α c_blk) :=
  (S.liveBinaryNetwork τ codeControl codeBlock).subdivide

/-- `liveFactorGraph` is bipartite. -/
theorem isBipartite_liveFactorGraph [Fintype EpochWitness] {c_α c_blk : ℕ}
    (τ : Schedule k m) (codeControl : Control → Fin c_α → Bool)
    (codeBlock : BlockVal → Fin c_blk → Bool) :
    (S.liveFactorGraph τ codeControl codeBlock).IsBipartite :=
  TensorNetwork.isBipartite_subdivide _

private theorem headBlock_runUpTo_eq_scheduleBlock (w : Fin m → EpochWitness) (τ : Schedule k m)
    {n : ℕ} (hn : n ≤ m) (hpref : ∀ j : Fin m, j.val < n → S.trajectory w j = τ j) :
    (S.runUpTo w n).headBlock = scheduleBlock τ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnm : n < m := by omega
    funext head
    rw [S.runUpTo_succ_of_lt w hnm, stepGlobal]
    change (S.runUpTo w n).headBlock head + ((S.trajectory w ⟨n, hnm⟩ head : SignType) : ℤ) = _
    rw [congrFun (hpref ⟨n, hnm⟩ (Nat.lt_succ_self n)) head,
      ih (by omega) fun j hj => hpref j (by omega), scheduleBlock_succ τ hnm]

private theorem tapes_runUpTo_eq_of_untouched (w : Fin m → EpochWitness) {ℓ : Fin k} {z : ℤ}
    {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) (hi₂ : i₂ ≤ m)
    (hnot : ∀ j : Fin m,
        i₁ ≤ j.val → j.val < i₂ → ¬ |(S.runUpTo w j.val).headBlock (some ℓ) - z| ≤ 1) :
    (S.runUpTo w i₂).tapes ℓ z = (S.runUpTo w i₁).tapes ℓ z := by
  induction i₂, hle using Nat.le_induction with
  | base => rfl
  | succ i₂ hle ih =>
    have hi₂m : i₂ < m := by omega
    rw [S.runUpTo_succ_of_lt w hi₂m, stepGlobal]; dsimp only
    rw [ite_eq_right (hnot ⟨i₂, hi₂m⟩ hle (Nat.lt_succ_self i₂))]
    exact ih (by omega) fun j hj₁ hj₂ => hnot j hj₁ (by omega)

private theorem tapes_runUpTo_succ_port (w : Fin m → EpochWitness) (j : Fin m) (ℓ : Fin k)
    (η' : Fin 3) :
    (S.runUpTo w (j.val + 1)).tapes ℓ ((S.runUpTo w j.val).headBlock (some ℓ) + (η' : ℕ) - 1) =
      (S.epochStepAt w j).outWindow ℓ η' := by
  have := η'.isLt
  rw [S.runUpTo_succ_of_lt w j.isLt, stepGlobal, epochStepAt]; dsimp only
  rw [ite_eq_left (by rw [abs_le]; omega)]
  exact congrArg ((S.epochStepAt w j).outWindow ℓ) (Fin.ext (by dsimp only; omega))

private theorem control_runUpTo_succ (w : Fin m → EpochWitness) (e : Fin m) :
    (S.runUpTo w (e.val + 1)).control = (S.epochStepAt w e).nextControl := by
  rw [S.runUpTo_succ_of_lt w e.isLt, stepGlobal, epochStepAt]

private def trueWires {c_α c_blk : ℕ} (τ : Schedule k m)
    (codeControl : Control → Fin c_α → Bool) (codeBlock : BlockVal → Fin c_blk → Bool)
    (w : Fin m → EpochWitness) : LiveWire τ c_α c_blk → Bool
  | .inl (b, bit) => codeControl (S.runUpTo w (b.val + 1)).control bit
  | .inr (s, bit) => codeBlock ((S.epochStepAt w s.epoch).outWindow s.tape s.port) bit

private theorem trueWinIn_eq {τ : Schedule k m} (w : Fin m → EpochWitness) (e : Fin m)
    (hpref : ∀ j : Fin m, j.val < e.val → S.trajectory w j = τ j) (ℓ : Fin k) (η : Fin 3) :
    (S.runUpTo w e.val).tapes ℓ (portBlock τ e ℓ η) =
      match prevSlot τ e ℓ η with
      | none => S.blankBlock
      | some (e', η') => (S.epochStepAt w e').outWindow ℓ η' := by
  have hhead (n : ℕ) (hn : n ≤ e.val) : (S.runUpTo w n).headBlock = scheduleBlock τ n :=
    S.headBlock_runUpTo_eq_scheduleBlock w τ (hn.trans e.isLt.le) fun j hj => hpref j (by omega)
  cases hprev : prevSlot τ e ℓ η with
  | none =>
    rw [S.tapes_runUpTo_eq_of_untouched w (Nat.zero_le e.val) e.isLt.le fun j _ hje => by
      rw [hhead j.val hje.le]; exact prevSlot_eq_none_iff.mp hprev j hje]
    rfl
  | some p =>
    rcases p with ⟨e', η'⟩
    obtain ⟨hlt, hpb, hbetween⟩ := prevSlot_eq_some_iff.mp hprev
    rw [S.tapes_runUpTo_eq_of_untouched w hlt e.isLt.le (fun j hj₁ hj₂ => by
      rw [hhead j.val hj₂.le]; exact hbetween j hj₁ hj₂), ← hpb, portBlock,
      congrFun (hhead e'.val hlt.le).symm (some ℓ)]
    exact S.tapes_runUpTo_succ_port w e' ℓ η'

private theorem epochLocalHolds_step_at {c_α c_blk : ℕ}
    (τ : Schedule k m) {codeControl : Control → Fin c_α → Bool}
    {codeBlock : BlockVal → Fin c_blk → Bool} (hctrl : Injective codeControl)
    (hblk : Injective codeBlock) (y : LiveWire τ c_α c_blk → Bool)
    (w : Fin m → EpochWitness) (e : Fin m)
    (he : S.EpochLocalHolds τ codeControl codeBlock e y (w e))
    (ih_tr : ∀ j : Fin m, j.val < e.val → S.trajectory w j = τ j)
    (ih_ctrl : ∀ b : Fin (m - 1), b.val < e.val →
      (fun bit => y (.inl (b, bit))) = codeControl (S.runUpTo w (b.val + 1)).control)
    (ih_slot : ∀ s : LiveSlot τ, s.epoch.val < e.val →
      (fun bit => y (.inr (s, bit))) =
        codeBlock ((S.epochStepAt w s.epoch).outWindow s.tape s.port)) :
    S.trajectory w e = τ e ∧
      (if hlt_m : e.val + 1 < m then
        (fun bit => y (.inl (⟨e.val, by omega⟩, bit))) =
          codeControl (S.epochStepAt w e).nextControl
      else S.isAccept (S.epochStepAt w e).nextControl = true) ∧
      ∀ ℓ η' (hlive : (nextSlot τ e ℓ η').isSome = true),
        (fun bit => y (.inr (⟨e, ℓ, η', hlive⟩, bit))) =
          codeBlock ((S.epochStepAt w e).outWindow ℓ η') := by
  obtain ⟨α_in, win_in, hα, hwin_none, hwin_some, hshift, hout_ctrl, hout_slot⟩ := he
  have hα_eq : α_in = (S.runUpTo w e.val).control := by
    split_ifs at hα with he0
    · rwa [he0, runUpTo_zero]
    · have hprev := ih_ctrl ⟨e.val - 1, by omega⟩ (by dsimp only; omega)
      rw [show (⟨e.val - 1,
          by omega⟩ : Fin (m - 1)).val + 1 = e.val by dsimp only; omega] at hprev
      exact hctrl (hα.symm.trans hprev)
  have hhead_e := S.headBlock_runUpTo_eq_scheduleBlock w τ e.isLt.le ih_tr
  have hwin_eq : win_in = fun ℓ (η : Fin 3) =>
      (S.runUpTo w e.val).tapes ℓ ((S.runUpTo w e.val).headBlock (some ℓ) + (η : ℕ) - 1) := by
    funext ℓ η
    have hpb : portBlock τ e ℓ η = (S.runUpTo w e.val).headBlock (some ℓ) + (η : ℕ) - 1 := by
      rw [portBlock, congrFun hhead_e (some ℓ)]
    rw [← hpb, S.trueWinIn_eq w e ih_tr ℓ η]
    cases hprev : prevSlot τ e ℓ η with
    | none => exact hwin_none ℓ η hprev
    | some p =>
      exact hblk ((hwin_some ℓ η p.1 p.2 hprev).symm.trans
        (ih_slot ⟨p.1, ℓ, p.2, isSome_nextSlot_of_prevSlot hprev⟩
          (prevSlot_eq_some_iff.mp hprev).1))
  have hstep_eq : S.stepEpoch e (w e) α_in win_in = S.epochStepAt w e := by
    rw [hα_eq, hwin_eq]
    rfl
  rw [hstep_eq] at hshift hout_ctrl hout_slot
  exact ⟨hshift, by split_ifs with hlt_m <;> simpa [hlt_m] using hout_ctrl, hout_slot⟩

private theorem forall_epochLocalHolds_iff {c_α c_blk : ℕ} [NeZero m]
    (τ : Schedule k m) {codeControl : Control → Fin c_α → Bool}
    {codeBlock : BlockVal → Fin c_blk → Bool} (hctrl : Injective codeControl)
    (hblk : Injective codeBlock) (y : LiveWire τ c_α c_blk → Bool)
    (w : Fin m → EpochWitness) :
    (∀ e : Fin m, S.EpochLocalHolds τ codeControl codeBlock e y (w e)) ↔
      y = S.trueWires τ codeControl codeBlock w ∧ S.accepts w = true ∧ S.trajectory w = τ := by
  have hm : 0 < m := Nat.pos_of_neZero m
  constructor
  · intro hall
    have hpref (n : ℕ) (hn : n ≤ m) :
        (∀ j : Fin m, j.val < n → S.trajectory w j = τ j) ∧
        (∀ b : Fin (m - 1), b.val < n →
          (fun bit => y (.inl (b, bit))) = codeControl (S.runUpTo w (b.val + 1)).control) ∧
        (∀ s : LiveSlot τ, s.epoch.val < n →
          (fun bit => y (.inr (s, bit))) =
            codeBlock ((S.epochStepAt w s.epoch).outWindow s.tape s.port)) := by
      induction n with
      | zero => exact ⟨by intro _ h; omega, by intro _ h; omega, by intro _ h; omega⟩
      | succ n ih =>
        obtain ⟨ih_tr, ih_ctrl, ih_slot⟩ := ih (by omega)
        let e : Fin m := ⟨n, by omega⟩
        obtain ⟨hshift, hout_ctrl, hout_slot⟩ :=
          S.epochLocalHolds_step_at τ hctrl hblk y w e (hall e) ih_tr ih_ctrl ih_slot
        refine ⟨fun j hj => ?_, fun b hb => ?_, fun s hs => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact ih_tr j hj
          · obtain rfl : j = e := Fin.ext hj
            exact hshift
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | hb
          · exact ih_ctrl b hb
          · have hbm := b.isLt
            simp only [show e.val + 1 < m by dsimp only [e]; omega, ↓reduceDIte,
              show (⟨e.val, by dsimp only [e]; omega⟩ : Fin (m - 1)) = b from Fin.ext hb.symm]
              at hout_ctrl
            rw [hout_ctrl, hb, S.control_runUpTo_succ w e]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
          · exact ih_slot s hs
          · rcases s with ⟨e', ℓ, η', hlive⟩
            obtain rfl : e' = e := Fin.ext hs
            exact hout_slot ℓ η' hlive
    obtain ⟨htr_all, hctrl_all, hslot_all⟩ := hpref m le_rfl
    let elast : Fin m := ⟨m - 1, by omega⟩
    have hout_last :=
      (S.epochLocalHolds_step_at τ hctrl hblk y w elast (hall elast)
        (fun j _ => htr_all j j.isLt) (fun b _ => hctrl_all b (by omega))
        (fun s _ => hslot_all s s.epoch.isLt)).2.1
    simp only [show ¬ elast.val + 1 < m by dsimp only [elast]; omega, ↓reduceDIte] at hout_last
    refine ⟨funext ?_, ?_, funext fun j => htr_all j j.isLt⟩
    · rintro (⟨b, bit⟩ | ⟨s, bit⟩)
      · exact congrFun (hctrl_all b (by omega)) bit
      · exact congrFun (hslot_all s s.epoch.isLt) bit
    · rw [accepts, show S.runUpTo w m = S.runUpTo w (elast.val + 1) from
        congrArg (S.runUpTo w) (by dsimp only [elast]; omega), S.control_runUpTo_succ w elast]
      exact hout_last
  · rintro ⟨rfl, hacc, htr⟩ e
    have hhead_e := S.headBlock_runUpTo_eq_scheduleBlock w τ e.isLt.le fun j _ => congrFun htr j
    have hpb (ℓ : Fin k) (η : Fin 3) :
        portBlock τ e ℓ η = (S.runUpTo w e.val).headBlock (some ℓ) + (η : ℕ) - 1 := by
      rw [portBlock, congrFun hhead_e (some ℓ)]
    refine ⟨(S.runUpTo w e.val).control,
      fun ℓ η => (S.runUpTo w e.val).tapes ℓ ((S.runUpTo w e.val).headBlock (some ℓ) + (η : ℕ) - 1),
      ?_, fun ℓ η hp => ?_, fun ℓ η e' η' hp => ?_, congrFun htr e, ?_, fun _ _ _ => rfl⟩
    · split_ifs with he0
      · rw [he0]; rfl
      · exact funext fun bit => by simp only [trueWires, show e.val - 1 + 1 = e.val by omega]
    · dsimp only
      rw [← hpb ℓ η, S.trueWinIn_eq w e (fun j _ => congrFun htr j) ℓ η, hp]
    · dsimp only
      rw [← hpb ℓ η, S.trueWinIn_eq w e (fun j _ => congrFun htr j) ℓ η, hp]; rfl
    · split_ifs with hlast
      · exact funext fun bit => by simp only [trueWires, S.control_runUpTo_succ w e]; rfl
      · rw [accepts, show S.runUpTo w m = S.runUpTo w (e.val + 1) from
          congrArg (S.runUpTo w) (by omega), S.control_runUpTo_succ w e] at hacc
        exact hacc

/-- **Factor-graph contraction `Z(H_τ)`** counts accepting witness sequences with schedule `τ`. -/
theorem contraction_liveFactorGraph [Fintype EpochWitness] [NeZero m] {c_α c_blk : ℕ}
    (τ : Schedule k m) {codeControl : Control → Fin c_α → Bool}
    {codeBlock : BlockVal → Fin c_blk → Bool} (hctrl : Injective codeControl)
    (hblk : Injective codeBlock) :
    (S.liveFactorGraph τ codeControl codeBlock).contraction =
      #(univ.filter fun w : Fin m → EpochWitness => S.accepts w = true ∧ S.trajectory w = τ) := by
  classical
  rw [liveFactorGraph, TensorNetwork.contraction_subdivide, TensorNetwork.contraction]
  have hcard (y : LiveWire τ c_α c_blk → Bool) (e : Fin m) :
      (S.liveBinaryNetwork τ codeControl codeBlock).tensor e y =
        ∑ we : EpochWitness, if S.EpochLocalHolds τ codeControl codeBlock e y we then 1 else 0 :=
    card_filter _ _
  have hprod (y : LiveWire τ c_α c_blk → Bool) :
      (∏ e : Fin m, ∑ we : EpochWitness,
        if S.EpochLocalHolds τ codeControl codeBlock e y we then (1 : ℕ) else 0) =
      ∑ w : Fin m → EpochWitness,
        if ∀ e, S.EpochLocalHolds τ codeControl codeBlock e y (w e) then 1 else 0 := by
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, Fintype.prod_boole]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : ∀ e, S.EpochLocalHolds τ codeControl codeBlock e y (w e) <;>
      simp only [h, ↓reduceIte]
  simp only [hcard, hprod, S.forall_epochLocalHolds_iff τ hctrl hblk]
  rw [sum_comm, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (S.trueWires τ codeControl codeBlock w)]
  · simp only [true_and]
  · exact fun _ _ hne => ite_eq_right fun h => hne h.1
  · exact fun h => absurd (mem_univ _) h

/-- **Exact `#acc = ∑ τ, Z(H_τ)` counting partition.** -/
theorem sum_contraction_liveFactorGraph [Fintype EpochWitness] [NeZero m] {c_α c_blk : ℕ}
    {codeControl : Control → Fin c_α → Bool} {codeBlock : BlockVal → Fin c_blk → Bool}
    (hctrl : Injective codeControl) (hblk : Injective codeBlock) :
    (∑ τ : Schedule k m, (S.liveFactorGraph τ codeControl codeBlock).contraction) =
      #(univ.filter fun w : Fin m → EpochWitness => S.accepts w = true) := by
  classical
  simp only [S.contraction_liveFactorGraph _ hctrl hblk]
  rw [← card_biUnion]
  · congr 1; ext w
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, exists_and_left, exists_eq', and_true]
  · intro τ₁ _ τ₂ _ hne
    exact disjoint_left.mpr fun w hw₁ hw₂ =>
      hne ((mem_filter.mp hw₁).2.2.symm.trans (mem_filter.mp hw₂).2.2)

/-- **Exact edge count** `2 * ((m - 1) * c_α + |LiveSlot τ| * c_blk)` of `liveFactorGraph`. -/
theorem card_liveFactorGraph_edges_eq {c_α c_blk : ℕ} (τ : Schedule k m) :
    Fintype.card (LiveWire τ c_α c_blk ⊕ LiveWire τ c_α c_blk) =
      2 * ((m - 1) * c_α + Fintype.card (LiveSlot τ) * c_blk) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- **Schedule-uniform edge bound** `≤ 2 * m * (3 * k * c_blk + c_α)`. -/
theorem card_liveFactorGraph_edges_le {c_α c_blk : ℕ} (τ : Schedule k m) :
    Fintype.card (LiveWire τ c_α c_blk ⊕ LiveWire τ c_α c_blk) ≤
      2 * m * (3 * k * c_blk + c_α) := by
  rw [card_liveFactorGraph_edges_eq]
  have hlive_le : Fintype.card (LiveSlot τ) ≤ 3 * k * m :=
    (Fintype.card_le_of_injective (fun s : LiveSlot τ => (s.epoch, s.tape, s.port))
      fun s₁ s₂ h => by cases s₁; cases s₂; simpa using h).trans_eq
      (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add
    (Nat.mul_le_mul_right c_α (Nat.sub_le m 1))
    (Nat.mul_le_mul_right c_blk hlive_le))).trans_eq (by ring)

/-- **Maximum-degree bound** `Δ₀ ≤ max 2 (6 * k * c_blk + 2 * c_α)` by fan-out `≤ 1`. -/
theorem maxDegreeLE_liveFactorGraph [Fintype EpochWitness] {c_α c_blk : ℕ}
    (τ : Schedule k m) (codeControl : Control → Fin c_α → Bool)
    (codeBlock : BlockVal → Fin c_blk → Bool) :
    (S.liveFactorGraph τ codeControl codeBlock).MaxDegreeLE
      (max 2 (6 * k * c_blk + 2 * c_α)) := by
  refine TensorNetwork.maxDegreeLE_subdivide _ (fun w => (liveWireSrc_lt_tgt τ w).ne)
    (fun e => ?_) (le_max_left _ _)
  have hbound {A : Set (LiveWire τ c_α c_blk)}
      {f : LiveWire τ c_α c_blk → Fin c_α ⊕ ((Fin k × Fin 3) × Fin c_blk)}
      (hf : Set.InjOn f A) : A.ncard ≤ 3 * k * c_blk + c_α :=
    (Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hf (Set.toFinite _)).trans_eq <| by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hout : {w : LiveWire τ c_α c_blk | liveWireSrc τ w = e}.ncard ≤ 3 * k * c_blk + c_α :=
    hbound (f := fun | .inl (_, bit) => .inl bit | .inr (s, bit) => .inr ((s.tape, s.port), bit))
      fun w₁ he₁ w₂ he₂ heq => by
        rcases w₁ with ⟨b₁, _⟩ | ⟨⟨_, _, _, _⟩, _⟩ <;>
          rcases w₂ with ⟨b₂, _⟩ | ⟨⟨_, _, _, _⟩, _⟩
        · simp only [Set.mem_ofPred_eq, liveWireSrc, Fin.ext_iff] at he₁ he₂
          obtain rfl := Sum.inl.inj heq
          exact congrArg Sum.inl (Prod.ext (Fin.ext (he₁.trans he₂.symm)) rfl)
        · exact absurd heq Sum.inl_ne_inr
        · exact absurd heq Sum.inr_ne_inl
        · simp only [Set.mem_ofPred_eq, liveWireSrc] at he₁ he₂
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
          subst he₁ he₂; rfl
  have hin : {w : LiveWire τ c_α c_blk | liveWireTgt τ w = e}.ncard ≤ 3 * k * c_blk + c_α :=
    hbound (f := fun
      | .inl (_, bit) => .inl bit
      | .inr (s, bit) => .inr ((s.tape, ((nextSlot τ s.epoch s.tape s.port).get s.isLive).2), bit))
      fun w₁ he₁ w₂ he₂ heq => by
        rcases w₁ with ⟨b₁, _⟩ | ⟨⟨e₁, ℓ₁, η₁, h₁⟩, _⟩ <;>
          rcases w₂ with ⟨b₂, _⟩ | ⟨⟨e₂, ℓ₂, η₂, h₂⟩, _⟩
        · simp only [Set.mem_ofPred_eq, liveWireTgt, Fin.ext_iff] at he₁ he₂
          obtain rfl := Sum.inl.inj heq
          exact congrArg Sum.inl (Prod.ext (Fin.ext (by omega : b₁.val = b₂.val)) rfl)
        · exact absurd heq Sum.inl_ne_inr
        · exact absurd heq Sum.inr_ne_inl
        · simp only [Set.mem_ofPred_eq, liveWireTgt] at he₁ he₂
          simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
          obtain ⟨⟨rfl, hη⟩, rfl⟩ := heq
          set p₁ := (nextSlot τ e₁ ℓ₁ η₁).get h₁
          have hp_eq : p₁ = (nextSlot τ e₂ ℓ₁ η₂).get h₂ := Prod.ext (he₁.trans he₂.symm) hη
          have hpv₁ := (prevSlot_eq_some_iff_nextSlot_eq_some τ p₁.1 e₁ ℓ₁ p₁.2 η₁).mpr
            (Option.some_get h₁).symm
          have hpv₂ := (prevSlot_eq_some_iff_nextSlot_eq_some τ p₁.1 e₂ ℓ₁ p₁.2 η₂).mpr
            (by rw [hp_eq]; exact (Option.some_get h₂).symm)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hpv₁.symm.trans hpv₂))
          rfl
  exact (((Set.ncard_le_ncard (fun _ hw => hw) (Set.toFinite _)).trans
    (Set.ncard_union_le _ _)).trans (Nat.add_le_add hout hin)).trans
    ((le_of_eq (by ring)).trans (le_max_right _ _))

end EpochSystem

/-! ### Section 4: Hybrid Savitch–HPV recurrence envelope `S*(t, s)` and strict dominance -/

/-- **Hybrid Savitch–HPV recurrence envelope**
`S*(t, s) = min (t / √(log₂ t)) (s * log₂ (2 + t / (s * √(log₂ t))))` over `ℝ` (purely algebraic;
no Turing-machine space simulation is claimed here). -/
@[expose] noncomputable def hybridSavitchHPVEnvelope (t s : ℝ) : ℝ :=
  min (t / Real.sqrt (Real.logb 2 t))
    (s * Real.logb 2 (2 + t / (s * Real.sqrt (Real.logb 2 t))))

/-- **Discrete recursion-depth balance lemma** for `1 < t` and `0 < s < t / √(log₂ t)`. -/
theorem exists_depth_savitchHPV_le {t s : ℝ} (ht : 1 < t) (hs : 0 < s)
    (hslt : s < t / Real.sqrt (Real.logb 2 t)) :
    let R := t / (s * Real.sqrt (Real.logb 2 t))
    ∃ d : ℕ,
      t / ((2 : ℝ) ^ d * Real.sqrt (Real.logb 2 t)) ≤ s ∧
      (d : ℝ) * s + t / ((2 : ℝ) ^ d * Real.sqrt (Real.logb 2 t)) ≤
        2 * s * Real.logb 2 (2 + R) := by
  intro R
  have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 t) :=
    Real.sqrt_pos.mpr (Real.logb_pos (by norm_num) ht)
  have hR_gt_one : 1 < R :=
    (one_lt_div (mul_pos hs hsqrt_pos)).mpr ((lt_div_iff₀ hsqrt_pos).mp hslt)
  have hlogR_pos : 0 < Real.logb 2 R := Real.logb_pos (by norm_num) hR_gt_one
  let d : ℕ := ⌊Real.logb 2 R⌋₊ + 1
  have hR_lt : R < (2 : ℝ) ^ d := by real_log [d, Real.logb, Nat.lt_floor_add_one (Real.logb 2 R)]
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hleaf_le : t / ((2 : ℝ) ^ d * Real.sqrt (Real.logb 2 t)) ≤ s := by
    rw [show t / ((2 : ℝ) ^ d * Real.sqrt (Real.logb 2 t)) = s * (R / (2 : ℝ) ^ d) by
      dsimp only [R]; field_simp [hs.ne', hsqrt_pos.ne', h2d_pos.ne']]
    exact mul_le_of_le_one_right hs.le ((div_le_one h2d_pos).mpr hR_lt.le)
  refine ⟨d, hleaf_le, ?_⟩
  have hd_le : (d : ℝ) ≤ Real.logb 2 R + 1 := by
    dsimp only [d]
    cast_linarith [Nat.floor_le hlogR_pos.le]
  have h4R : 4 * R ≤ (2 + R) ^ 2 := by
    linarith [sq_nonneg (R - 2), sub_sq R 2, add_sq (2 : ℝ) R]
  have hlog : 2 + Real.logb 2 R ≤ 2 * Real.logb 2 (2 + R) := by real_log [Real.logb, h4R]
  have hds := mul_le_mul_of_nonneg_right hd_le hs.le
  have hslog := mul_le_mul_of_nonneg_left hlog hs.le
  rw [add_mul, one_mul] at hds
  rw [mul_add, ← mul_assoc] at hslog
  linarith

private theorem sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]

private theorem logb_two_sixteen : Real.logb 2 (16 : ℝ) = 4 := by
  real_log [Real.logb, Real.log_pos one_lt_two]

/-- **Non-asymptotic compression bound at `s = t / log₂ t` (`t ≥ 16`).** -/
theorem hybridSavitchHPVEnvelope_div_logb_le {t : ℝ} (ht : 16 ≤ t) :
    hybridSavitchHPVEnvelope t (t / Real.logb 2 t) ≤
      t * Real.logb 2 (Real.logb 2 t) / Real.logb 2 t := by
  set L := Real.logb 2 t
  have hL4 : 4 ≤ L := by
    linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) ht, logb_two_sixteen]
  have ht_pos : 0 < t := by linarith
  have hL_pos : 0 < L := by linarith
  have hsqrtL_ge2 : 2 ≤ Real.sqrt L := sqrt_four_eq_two ▸ Real.sqrt_le_sqrt hL4
  have hsqrtL_pos : 0 < Real.sqrt L := by linarith
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
  have hratio : t / ((t / L) * Real.sqrt L) = Real.sqrt L := by
    field_simp [ht_pos.ne', hL_pos.ne', hsqrtL_pos.ne']; linarith [Real.sq_sqrt hL_pos.le]
  have hlog_bound : Real.logb 2 (2 + Real.sqrt L) ≤ Real.logb 2 L :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith)
      (by linarith [mul_le_mul_of_nonneg_left hsqrtL_ge2 hsqrtL_pos.le])
  calc hybridSavitchHPVEnvelope t (t / L)
      ≤ (t / L) * Real.logb 2 (2 + Real.sqrt L) := hratio ▸ min_le_right _ _
    _ ≤ (t / L) * Real.logb 2 L :=
        mul_le_mul_of_nonneg_left hlog_bound (div_nonneg ht_pos.le hL_pos.le)
    _ = t * Real.logb 2 L / L := by ring

/-- **Strict dominance over both pure HPV and Savitch (`t > 16`)** at `s = t / log₂ t`. -/
theorem hybridSavitchHPVEnvelope_div_logb_lt_hpv_and_savitch {t : ℝ} (ht : 16 < t) :
    let s := t / Real.logb 2 t
    hybridSavitchHPVEnvelope t s < t / Real.sqrt (Real.logb 2 t) ∧
      t / Real.sqrt (Real.logb 2 t) < s * Real.logb 2 t := by
  intro s
  set L := Real.logb 2 t
  have hL4 : 4 < L := by
    linarith [Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) ht, logb_two_sixteen]
  have ht_pos : 0 < t := by linarith
  have hL_pos : 0 < L := by linarith
  set u := Real.sqrt L
  have hu2 : 2 < u := sqrt_four_eq_two ▸ Real.sqrt_lt_sqrt (by norm_num) hL4
  have hu_pos : 0 < u := by linarith
  have hsq : u ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hratio : t / (s * u) = u := by
    dsimp only [s]; field_simp [ht_pos.ne', hL_pos.ne', hu_pos.ne']; linarith
  have h2pow : 2 + u < (2 : ℝ) ^ u := by
    set δ := u - 2
    have hu_eq : u = 2 + δ := by dsimp only [δ]; ring
    have hδ_pos : 0 < δ := by linarith
    have hln : δ / 2 < δ * Real.log 2 := by
      have := mul_lt_mul_of_pos_left (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2)
        hδ_pos
      linarith
    have hexp := Real.add_one_le_exp (δ * Real.log 2)
    rw [show (2 : ℝ) ^ u = 4 * Real.exp (δ * Real.log 2) by
      rw [hu_eq]
      real_log]
    linarith
  have hlog_lt : Real.logb 2 (2 + u) < u := by real_log [Real.logb, h2pow]
  refine ⟨?_, by
    rw [show s * L = t from div_mul_cancel₀ t hL_pos.ne']; exact div_lt_self ht_pos (by linarith)⟩
  calc hybridSavitchHPVEnvelope t s
      ≤ s * Real.logb 2 (2 + u) := hratio ▸ min_le_right _ _
    _ < s * u := mul_lt_mul_of_pos_left hlog_lt (div_pos ht_pos hL_pos)
    _ = t / u := by
        dsimp only [s]; rw [show Real.logb 2 t = u ^ 2 from hsq.symm]; field_simp [hu_pos.ne']

end Cslib.Complexity.HPV
