/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.Label
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.ResidueAdd
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
import Mathlib.Tactic.Linarith
import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# Sparse counter interval charts and live-time iteration circuits

Cutting the linear order on `BitVec n` after each edge where a permutation `f` disagrees with unit
increment (`x + 1`) yields at most `r + 1` intervals on which iteration agrees with numerical
increment (`CounterIntervalChart`, `exists_counterIntervalChart`). Each interval stores its cycle
representative, cycle length, and initial phase so one modular addition encodes any state in the
interval (`CounterIntervalChart.encode`, `CounterIntervalChart.encode_spec`) and one modular
difference decodes a canonical cycle label back to its word (`CounterIntervalChart.decode`,
`CounterIntervalChart.decode_spec`).

Both chart conversions have linear gate count `O((n + 1) * R)` (`synthesis_encode`,
`synthesis_decode`), and advancing a cycle label by an `m`-bit input time uses one streamed
remainder at cost `O((n + 1) * (m + 1))` (`advanceCycleLabel`, `synthesis_advanceCycleLabel`).
Combining the three stages yields native De Morgan circuits of size `O((n + 1) * (r + m + 1))` for
live-time iteration of sparsely edited counter permutations (`sparse_counter_variable_time`),
canonical cycle labeling (`sparse_counter_labels`), and coordinate-transferred permutations
(`sparse_coordinate_variable_time`).

All NOT, AND, OR and constant gates are charged, while wiring and fanout are free. The charts are
chosen nonuniformly; no bound on chart preprocessing or circuit construction time is asserted.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.CounterIntervalChart`: intervals on which iteration is
  numerical translation.
* `Cslib.Circuits.Boolean.Iteration.nextBoundary`: next interval start above `a`, or `N`.
* `Cslib.Circuits.Boolean.Iteration.chartWidth`: widened bit-vector width `n + 2`.
* `Cslib.Circuits.Boolean.Iteration.wordCycleLabel`: canonical word-cycle coordinates.
* `Cslib.Circuits.Boolean.Iteration.CounterIntervalChart.encode`,
  `Cslib.Circuits.Boolean.Iteration.CounterIntervalChart.decode`: interval-chart encoding and
  decoding.
* `Cslib.Circuits.Boolean.Iteration.advanceCycleLabel`: advance a cycle label by an input binary
  time.

## Main results

* `Cslib.Circuits.Boolean.Iteration.exists_counterIntervalChart`: cover with at most `r + 1`
  intervals.
* `Cslib.Circuits.Boolean.Iteration.CounterIntervalChart.encode_spec`,
  `Cslib.Circuits.Boolean.Iteration.CounterIntervalChart.decode_spec`: correctness of encoding and
  decoding for injective word maps.
* `Cslib.Circuits.Boolean.Iteration.CounterIntervalChart.synthesis_encode`,
  `Cslib.Circuits.Boolean.Iteration.CounterIntervalChart.synthesis_decode`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_advanceCycleLabel`: linear gate bounds for encoding,
  decoding, and streaming phase advancement.
* `Cslib.Circuits.Boolean.Iteration.CounterIntervalChart.variable_time`,
  `Cslib.Circuits.Boolean.Iteration.sparse_counter_variable_time`,
  `Cslib.Circuits.Boolean.Iteration.sparse_counter_labels`,
  `Cslib.Circuits.Boolean.Iteration.sparse_coordinate_variable_time`: additive live-time and
  cycle-label circuit bounds for sparsely edited counter permutations.

## References

* Adapted from lean/Proofs/{CounterIntervals,CounterChart,CounterChartDecode,CounterChartCircuits,
  CounterChartTime,SparseCounterTime}.lean at revision `c4cfa198` of
  [S. Schlesinger, *Square-root circuit bounds for iterated functions*]
  [Schlesinger2026IteratedFunctions].
-/

@[expose] public section

/-! ### Linear intervals between edited counter edges -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Cslib.FunctionalGraph

variable {n R : ℕ}

/-- A covering by ordinary intervals on which iteration is translation.
No permutation hypothesis is needed for this local trajectory certificate. -/
structure CounterIntervalChart (f : BitVec n → BitVec n) (R : ℕ) where
  /-- First natural-number index of each interval. -/
  start : Fin R → ℕ
  /-- Exclusive upper endpoint of each interval. -/
  stop : Fin R → ℕ
  /-- Each interval is nonempty. -/
  start_lt_stop : ∀ j, start j < stop j
  /-- Every interval stays within the word universe. -/
  stop_le : ∀ j, stop j ≤ 2 ^ n
  /-- Every word belongs to at least one interval. -/
  covers : ∀ x : BitVec n, ∃ j, start j ≤ x.toNat ∧ x.toNat < stop j
  /-- Inside an interval, iteration agrees with numerical increment. -/
  path : ∀ j d, d < stop j - start j →
    f^[d] (BitVec.ofNat n (start j)) = BitVec.ofNat n (start j + d)

namespace CounterIntervalChart

variable {f : BitVec n → BitVec n} (chart : CounterIntervalChart f R)

/-- Every interval start `chart.start j` is strictly below `2 ^ n`. -/
theorem start_lt (j : Fin R) : chart.start j < 2 ^ n :=
  (chart.start_lt_stop j).trans_le (chart.stop_le j)

/-- A word `x` inside interval `j` is reached from `chart.start j` after `x.toNat - chart.start j`
steps of `f`. -/
theorem point_eq (j : Fin R) (x : BitVec n)
    (hlo : chart.start j ≤ x.toNat) (hhi : x.toNat < chart.stop j) :
    f^[x.toNat - chart.start j] (BitVec.ofNat n (chart.start j)) = x := by
  rw [chart.path j _ (by lia), Nat.add_sub_of_le hlo, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- A nonrepeating interval cannot be longer than its permutation cycle. -/
theorem length_le_period (hf : Function.Injective f) (j : Fin R) :
    chart.stop j - chart.start j ≤ cycleLength f (BitVec.ofNat n (chart.start j)) := by
  let x := BitVec.ofNat n (chart.start j)
  have hp : f^[cycleLength f x] x = x := by
    simpa [transientDepth_eq_zero_of_mem_periodicPts f (hf.mem_periodicPts x)] using
      (isPeriodicPt_cycleLength f x).eq
  by_contra hlen
  have he := congrArg BitVec.toNat (hp ▸ chart.path j _ (by lia))
  have hfit : chart.start j + cycleLength f x < 2 ^ n :=
    lt_of_lt_of_le (by lia) (chart.stop_le j)
  simp only [x, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (chart.start_lt j),
    Nat.mod_eq_of_lt hfit] at he
  grind [cycleLength_pos f x]

end CounterIntervalChart

/-- Starts of the linear pieces; the last counter edge creates no additional piece. -/
private noncomputable def counterIntervalStarts (f : BitVec n → BitVec n) : Finset ℕ :=
  insert 0 (((disagreement f (fun x => x + 1)).image
    (fun x => x.toNat + 1)).filter fun a => a < 2 ^ n)

/-- The next start, or the upper endpoint of the whole universe. -/
def nextBoundary (S : Finset ℕ) (N a : ℕ) : ℕ :=
  (insert N (S.filter fun b => a < b)).min' (by simp)

private theorem nextBoundary_gt (S : Finset ℕ) {N a : ℕ} (ha : a < N) :
    a < nextBoundary S N a :=
  (Finset.mem_insert.mp (Finset.min'_mem _ (by simp))).elim
    (fun he => by rwa [show nextBoundary S N a = N from he]) fun he => (Finset.mem_filter.mp he).2

private theorem nextBoundary_le (S : Finset ℕ) (N a : ℕ) : nextBoundary S N a ≤ N :=
  Finset.min'_le _ _ (by simp)

/-- Every element `b ∈ S` strictly above `a` is an upper bound on `nextBoundary S N a`. -/
theorem nextBoundary_le_of_mem (S : Finset ℕ) (N a b : ℕ)
    (hb : b ∈ S) (hab : a < b) : nextBoundary S N a ≤ b :=
  Finset.min'_le _ _ (by simp [hb, hab])

/-- A finite set of starts containing zero covers the whole linear universe. -/
private theorem exists_covering_interval (S : Finset ℕ) {N x : ℕ}
    (hzero : 0 ∈ S) (hx : x < N) :
    ∃ a ∈ S, a ≤ x ∧ x < nextBoundary S N a := by
  let before := S.filter (· ≤ x)
  let a := before.max' ⟨0, by simp [before, hzero]⟩
  obtain ⟨haS, hax⟩ := Finset.mem_filter.mp (Finset.max'_mem before _)
  refine ⟨a, haS, hax, ?_⟩
  by_contra! h
  rcases Finset.mem_insert.mp (Finset.min'_mem (insert N (S.filter (a < ·))) (by simp)) with he | he
  · exact ((he : nextBoundary S N a = N).symm.trans_le h).not_gt hx
  · exact (Finset.le_max' before _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, h⟩)).not_gt
      (nextBoundary_gt S (hax.trans_lt hx))

/-- Before the next cut, the actual update agrees with numerical increment. -/
private theorem counterInterval_step (f : BitVec n → BitVec n) {a i : ℕ}
    (hai : a ≤ i) (hi : i + 1 < nextBoundary (counterIntervalStarts f) (2 ^ n) a) :
    f (BitVec.ofNat n i) = BitVec.ofNat n (i + 1) := by
  classical
  have hiN : i + 1 < 2 ^ n := hi.trans_le (nextBoundary_le _ _ _)
  suffices hnot : BitVec.ofNat n i ∉ disagreement f (· + 1) by
    simpa only [mem_disagreement, not_not, BitVec.ofNat_add, BitVec.ofNat_eq_ofNat] using hnot
  intro hbad
  have hstart : i + 1 ∈ counterIntervalStarts f := Finset.mem_insert_of_mem <|
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨BitVec.ofNat n i, hbad,
      by simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ n)]⟩, hiN⟩
  exact hi.not_ge (nextBoundary_le_of_mem _ (2 ^ n) a (i + 1) hstart (by omega))

/-- Every sparse counter modification has a chart of at most `r+1` intervals.
This existence theorem does not charge a preprocessing algorithm. -/
theorem exists_counterIntervalChart (f : BitVec n → BitVec n) :
    ∃ R ≤ (disagreement f (fun x => x + 1)).card + 1, Nonempty (CounterIntervalChart f R) := by
  classical
  let e : Fin (counterIntervalStarts f).card ≃ counterIntervalStarts f :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let start (j : Fin (counterIntervalStarts f).card) := (e j).val
  have hs (j : Fin (counterIntervalStarts f).card) : (e j).val < 2 ^ n :=
    (Finset.mem_insert.mp (e j).property).elim (·.symm ▸ Nat.two_pow_pos n) fun h =>
      (Finset.mem_filter.mp h).2
  refine ⟨(counterIntervalStarts f).card, (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_filter_le _ _).trans Finset.card_image_le) 1),
    ⟨{ start := start
       stop := fun j => nextBoundary (counterIntervalStarts f) (2 ^ n) (start j)
       start_lt_stop := fun j => nextBoundary_gt _ (hs j)
       stop_le := fun j => nextBoundary_le _ _ _
       covers := fun x => by
         obtain ⟨a, ha, hlo, hhi⟩ :=
           exists_covering_interval (counterIntervalStarts f) (by simp [counterIntervalStarts])
             x.isLt
         exact ⟨e.symm ⟨a, ha⟩, by simpa [start] using hlo, by simpa [start] using hhi⟩
       path := fun j d hd => by
         induction d with
         | zero => simp
         | succ d ih =>
           rw [Function.iterate_succ_apply', ih (by lia)]
           simpa only [Nat.add_assoc] using counterInterval_step f (a := start j) (i := start j + d)
             (Nat.le_add_right _ _) (by omega) }⟩⟩

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Encoding sparse orbit coordinates from interval labels -/

section

namespace Cslib.Circuits.Boolean.Iteration


/-- Numeric order chooses canonical representatives of word cycles. Kept local to charts. -/
local instance counterChartWordOrder (n : ℕ) : LinearOrder (BitVec n) :=
  LinearOrder.lift' BitVec.toNat BitVec.toNat_injective

open Cslib.FunctionalGraph

variable {n R w : ℕ}

/-- Two spare bits hold cycle lengths and sums even for a cycle of length `2^n`. -/
abbrev chartWidth (n : ℕ) := n + 2

/-- Every cycle length of a map on `BitVec n` is at most `2 ^ n`. -/
theorem cycleLength_le_words (f : BitVec n → BitVec n) (x : BitVec n) :
    cycleLength f x ≤ 2 ^ n := by
  simpa [Fintype.card_congr BitVec.equivFin.toEquiv] using
    (Nat.le_add_left _ _).trans (transientDepth_add_cycleLength_le_card f x)

/-- Any natural number `a ≤ 2 ^ n` fits without wraparound in `BitVec (chartWidth n)`. -/
theorem chart_ofNat_toNat {a : ℕ} (ha : a ≤ 2 ^ n) :
    (BitVec.ofNat (chartWidth n) a).toNat = a :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt ha
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_add_of_pos_right (by decide) : n < chartWidth n)))

private theorem chart_setWidth_toNat (x : BitVec n) :
    (x.setWidth (chartWidth n)).toNat = x.toNat := by
  simpa only [BitVec.ofNat_toNat] using chart_ofNat_toNat x.isLt.le

/-- Canonical coordinates of a cyclic word. -/
noncomputable def wordCycleLabel (f : BitVec n → BitVec n) (x : BitVec n) :
    BitString (n + (chartWidth n + chartWidth n)) :=
  labelBits (fun i => (canonicalCycle f x).getLsbD i.val)
    (BitVec.ofNat (chartWidth n) (cycleLength f x))
    (BitVec.ofNat (chartWidth n) (phase f x))

namespace CounterIntervalChart

variable {f : BitVec n → BitVec n} (chart : CounterIntervalChart f R)

/-- The first word of an interval. -/
def first (j : Fin R) : BitVec n := BitVec.ofNat n (chart.start j)

/-- Cycle length of the interval, in the widened coordinate width. -/
noncomputable def period (j : Fin R) : BitVec (chartWidth n) :=
  BitVec.ofNat (chartWidth n) (cycleLength f (chart.first j))

/-- Canonical phase of the interval start. -/
noncomputable def initialPhase (j : Fin R) : BitVec (chartWidth n) :=
  BitVec.ofNat (chartWidth n) (phase f (chart.first j))

/-- Number of words in an interval. -/
def length (j : Fin R) : BitVec (chartWidth n) :=
  BitVec.ofNat (chartWidth n) (chart.stop j - chart.start j)

/-- The natural-number value of `chart.period j` is the cycle length of `chart.first j`. -/
@[simp] theorem period_toNat (j : Fin R) :
    (chart.period j).toNat = cycleLength f (chart.first j) :=
  chart_ofNat_toNat (cycleLength_le_words f _)

/-- The natural-number value of `chart.initialPhase j` is the phase of `chart.first j`. -/
@[simp] theorem initialPhase_toNat (j : Fin R) :
    (chart.initialPhase j).toNat = phase f (chart.first j) :=
  chart_ofNat_toNat ((phase_lt f _).le.trans (cycleLength_le_words f _))

/-- The natural-number value of `chart.length j` is `chart.stop j - chart.start j`. -/
@[simp] theorem length_toNat (j : Fin R) :
    (chart.length j).toNat = chart.stop j - chart.start j :=
  chart_ofNat_toNat ((Nat.sub_le _ _).trans (chart.stop_le j))

/-- Test membership in the half-open numerical interval. -/
def contains (j : Fin R) (x : BitVec n) : Bool :=
  !(x.setWidth (chartWidth n)).ult (BitVec.ofNat (chartWidth n) (chart.start j)) &&
    (x.setWidth (chartWidth n)).ult (BitVec.ofNat (chartWidth n) (chart.stop j))

/-- `chart.contains j x` is `true` iff `x.toNat` lies in `[chart.start j, chart.stop j)`. -/
@[simp] theorem contains_iff (j : Fin R) (x : BitVec n) :
    chart.contains j x = true ↔ chart.start j ≤ x.toNat ∧ x.toNat < chart.stop j := by
  simp only [contains, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, chart_setWidth_toNat x,
    chart_ofNat_toNat (chart.start_lt j).le, chart_ofNat_toNat (chart.stop_le j),
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq]

/-- Numerical distance from the interval start. -/
def offset (j : Fin R) (x : BitVec n) : BitVec (chartWidth n) :=
  x.setWidth (chartWidth n) - BitVec.ofNat (chartWidth n) (chart.start j)

private theorem offset_toNat (j : Fin R) (x : BitVec n) (hx : chart.start j ≤ x.toNat) :
    (chart.offset j x).toNat = x.toNat - chart.start j := by
  rw [offset, BitVec.toNat_sub_of_le (by
      simpa only [BitVec.le_def, chart_setWidth_toNat, chart_ofNat_toNat (chart.start_lt j).le]
        using hx),
    chart_setWidth_toNat, chart_ofNat_toNat (chart.start_lt j).le]

/-- Canonical coordinates predicted by one interval. -/
noncomputable def encodedRow (j : Fin R) (x : BitVec n) :
    BitString (n + (chartWidth n + chartWidth n)) :=
  labelBits (fun i => (canonicalCycle f (chart.first j)).getLsbD i.val) (chart.period j)
    (addResidue (chart.period j) (chart.initialPhase j) (chart.offset j x))

private theorem encodedRow_spec (hf : Function.Injective f) (j : Fin R) (x : BitVec n)
    (hx : chart.contains j x = true) : chart.encodedRow j x = wordCycleLabel f x := by
  obtain ⟨hlo, hhi⟩ := (chart.contains_iff j x).mp hx
  have hpath : f^[x.toNat - chart.start j] (chart.first j) = x := chart.point_eq j x hlo hhi
  have hd : x.toNat - chart.start j < cycleLength f (chart.first j) :=
    lt_of_lt_of_le (by lia) (chart.length_le_period hf j)
  have he : addResidue (chart.period j) (chart.initialPhase j) (chart.offset j x) =
      BitVec.ofNat (chartWidth n) (phase f x) := BitVec.eq_of_toNat_eq <| by
    rw [toNat_addResidue _ _ _ (by simpa using phase_lt f _)
      (by simpa [chart.offset_toNat j x hlo] using hd),
      initialPhase_toNat, period_toNat, chart.offset_toNat j x hlo, ← phase_iterate, hpath,
      chart_ofNat_toNat ((phase_lt f x).le.trans (cycleLength_le_words f x))]
  rw [encodedRow, wordCycleLabel, he, ← hpath, canonicalCycle_iterate]
  simp only [period, cycleLength_iterate]

/-- Encode by selecting any interval containing the input. -/
noncomputable def encode (x : BitVec n) : BitString (n + (chartWidth n + chartWidth n)) :=
  chooseRecord (fun j => chart.contains j x) (fun j => chart.encodedRow j x) (fun _ => false) R

/-- Encoding a word `x` under an injective map `f` produces its canonical cycle coordinates
`wordCycleLabel f x`. -/
theorem encode_spec (hf : Function.Injective f) (x : BitVec n) :
    chart.encode x = wordCycleLabel f x := by
  obtain ⟨j, hlo, hhi⟩ := chart.covers x
  obtain ⟨k, _, hk, hout⟩ := chooseRecord_spec (fun j => chart.contains j x)
    (fun j => chart.encodedRow j x) (fun _ => false) R
    ⟨j, j.isLt, (chart.contains_iff j x).mpr ⟨hlo, hhi⟩⟩
  exact hout.trans (chart.encodedRow_spec hf k x hk)

end CounterIntervalChart

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Decoding sparse interval coordinates -/

section

namespace Cslib.Circuits.Boolean.Iteration.CounterIntervalChart

attribute [local instance] counterChartWordOrder


open Cslib.FunctionalGraph

variable {n R : ℕ} {f : BitVec n → BitVec n} (chart : CounterIntervalChart f R)

/-- Additive inverse of the initial phase modulo the cycle length. -/
noncomputable def negativePhase (j : Fin R) : BitVec (chartWidth n) :=
  BitVec.ofNat (chartWidth n) ((cycleLength f (chart.first j) - phase f (chart.first j)) %
    cycleLength f (chart.first j))

/-- The natural-number value of `chart.negativePhase j` is the additive inverse of the initial
phase of interval `j` modulo its cycle length. -/
@[simp] theorem negativePhase_toNat (j : Fin R) :
    (chart.negativePhase j).toNat =
      (cycleLength f (chart.first j) - phase f (chart.first j)) %
        cycleLength f (chart.first j) :=
  chart_ofNat_toNat ((Nat.mod_lt _ (cycleLength_pos f _)).le.trans (cycleLength_le_words f _))

/-- Distance from the interval start, modulo its cycle length. -/
noncomputable def phaseDistance (j : Fin R) (p : BitVec (chartWidth n)) : BitVec (chartWidth n) :=
  addResidue (chart.period j) p (chart.negativePhase j)

private theorem phaseDistance_toNat (j : Fin R) (p : BitVec (chartWidth n))
    (hp : p.toNat < cycleLength f (chart.first j)) :
    (chart.phaseDistance j p).toNat =
      (p.toNat + cycleLength f (chart.first j) -
        phase f (chart.first j) % cycleLength f (chart.first j)) %
        cycleLength f (chart.first j) := by
  rw [phaseDistance, toNat_addResidue _ _ _ (by simpa using hp)
    (by simpa using Nat.mod_lt _ (cycleLength_pos f _)),
    period_toNat, negativePhase_toNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (phase_lt f _)]
  congr 1
  grind [phase_lt f (chart.first j)]

/-- The decoded distance is exactly the numerical offset within a containing interval. -/
private theorem phaseDistance_of_contains (hf : Function.Injective f) (j : Fin R) (y : BitVec n)
    (hy : chart.contains j y = true) :
    (chart.phaseDistance j (BitVec.ofNat (chartWidth n) (phase f y))).toNat =
      y.toNat - chart.start j := by
  obtain ⟨hlo, hhi⟩ := (chart.contains_iff j y).mp hy
  have hpath : f^[y.toNat - chart.start j] (chart.first j) = y := chart.point_eq j y hlo hhi
  have hl : cycleLength f y = cycleLength f (chart.first j) := by
    rw [← hpath, cycleLength_iterate]
  have hp := chart_ofNat_toNat ((phase_lt f y).le.trans (cycleLength_le_words f y))
  rw [chart.phaseDistance_toNat j _ (by simpa only [hp, ← hl] using phase_lt f y), hp]
  refine Nat.add_sub_mod_mod_eq_of_modEq (cycleLength_pos f _)
    (lt_of_lt_of_le (by lia) (chart.length_le_period hf j)) ?_
  have hphase := phase_iterate f (chart.first j) (y.toNat - chart.start j)
  rw [hpath] at hphase
  simp [Nat.ModEq, hphase, Nat.add_comm]

/-- On a matching cycle, the decoded distance really reaches the requested state. -/
private theorem phaseDistance_hit (hf : Function.Injective f) (j : Fin R) (y : BitVec n)
    (hc : canonicalCycle f (chart.first j) = canonicalCycle f y) :
    f^[(chart.phaseDistance j (BitVec.ofNat (chartWidth n) (phase f y))).toNat]
      (chart.first j) = y := by
  have hy := hf.mem_periodicPts y
  obtain ⟨t, ht⟩ := (exists_iterate_eq_iff_canonicalCycle_eq f (chart.first j) y hy).mpr hc
  have hp := chart_ofNat_toNat ((phase_lt f y).le.trans (cycleLength_le_words f y))
  rw [chart.phaseDistance_toNat j _
    (hp.trans_lt ((phase_lt f y).trans_eq (by rw [← ht, cycleLength_iterate]))), hp]
  simpa [cyclicDistance, transientDepth_eq_zero_of_mem_periodicPts f (hf.mem_periodicPts _)] using
    (cyclic_first_hit f (chart.first j) y hy hc).1

/-- Recover the word by adding the phase distance to the interval start. -/
noncomputable def decodedRow (j : Fin R) (p : BitVec (chartWidth n)) : BitVec n :=
  BitVec.ofNat n (chart.start j) + (chart.phaseDistance j p).setWidth n

private theorem decodedRow_eq (j : Fin R) (p : BitVec (chartWidth n)) :
    chart.decodedRow j p = BitVec.ofNat n (chart.start j + (chart.phaseDistance j p).toNat) := by
  simp only [decodedRow, BitVec.ofNat_add, BitVec.ofNat_toNat]

/-- Test the representative and whether the phase distance lies in the interval. -/
noncomputable def decodeFlag (j : Fin R) (rep : BitVec n) (p : BitVec (chartWidth n)) : Bool :=
  decide (rep = canonicalCycle f (chart.first j)) && (chart.phaseDistance j p).ult (chart.length j)

private theorem decodeFlag_of_contains (hf : Function.Injective f) (j : Fin R) (y : BitVec n)
    (hy : chart.contains j y = true) :
    chart.decodeFlag j (canonicalCycle f y) (BitVec.ofNat (chartWidth n) (phase f y)) = true := by
  obtain ⟨hlo, hhi⟩ := (chart.contains_iff j y).mp hy
  have hc : canonicalCycle f y = canonicalCycle f (chart.first j) := by
    rw [← chart.point_eq j y hlo hhi, canonicalCycle_iterate]
    rfl
  simp only [decodeFlag, hc, decide_true, Bool.true_and, BitVec.ult, decide_eq_true_eq,
    chart.phaseDistance_of_contains hf j y hy, length_toNat]
  lia

private theorem decodedRow_spec (hf : Function.Injective f) (j : Fin R) (y : BitVec n)
    (hy : chart.decodeFlag j (canonicalCycle f y)
      (BitVec.ofNat (chartWidth n) (phase f y)) = true) :
    chart.decodedRow j (BitVec.ofNat (chartWidth n) (phase f y)) = y := by
  simp only [decodeFlag, Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, length_toNat] at hy
  rw [chart.decodedRow_eq, ← chart.path j _ hy.2]
  exact chart.phaseDistance_hit hf j y hy.1.symm

/-- Select a matching interval and return its decoded word. -/
noncomputable def decode (rep : BitVec n) (p : BitVec (chartWidth n)) : BitString n :=
  chooseRecord (fun j => chart.decodeFlag j rep p)
    (fun j i => (chart.decodedRow j p).getLsbD i.val) (fun _ => false) R

/-- For injective `f`, decoding the canonical cycle representative and phase of `y` recovers the
bits of `y`. -/
theorem decode_spec (hf : Function.Injective f) (y : BitVec n) :
    chart.decode (canonicalCycle f y) (BitVec.ofNat (chartWidth n) (phase f y)) =
      fun i => y.getLsbD i.val := by
  obtain ⟨j, hlo, hhi⟩ := chart.covers y
  obtain ⟨k, _, hk, hout⟩ := chooseRecord_spec
    (fun j => chart.decodeFlag j (canonicalCycle f y) (BitVec.ofNat (chartWidth n) (phase f y)))
    (fun (j : Fin R) (i : Fin n) =>
      (chart.decodedRow j (BitVec.ofNat (chartWidth n) (phase f y))).getLsbD i.val)
    (fun _ => false) R
    ⟨j, j.isLt, chart.decodeFlag_of_contains hf j y ((chart.contains_iff j y).mpr ⟨hlo, hhi⟩)⟩
  exact hout.trans (by rw [chart.decodedRow_spec hf k y hk])

end Cslib.Circuits.Boolean.Iteration.CounterIntervalChart

end

/-! ### Native Boolean circuits for sparse orbit charts -/

section

namespace Cslib.Circuits.Boolean.Iteration.CounterIntervalChart

attribute [local instance] counterChartWordOrder



open Cslib.FunctionalGraph

variable {n R a : ℕ} {f : BitVec n → BitVec n} (chart : CounterIntervalChart f R)

/-- Synthesize the interval-chart encoding `chart.encode` using at most `R * (220 * (n + 3))`
gates. -/
theorem synthesis_encode (s : Set (BitString a → Bool)) (x : BitString a → BitVec n)
    (hx : wordWires x ⊆ s) (hc : ∀ b : Bool, (fun _ : BitString a => b) ∈ s) :
    Synthesis Boolean.interpretation s (wires fun z => chart.encode (x z))
      (R * (220 * (n + 3))) := by
  let wide z := (x z).setWidth (chartWidth n)
  have hw := wordWires_setWidth_subset (v := chartWidth n) (s := s) (value := x) hx (hc false)
  refine (synthesis_flaggedRecords s (fun j z => chart.contains j (x z))
    (fun j z => chart.encodedRow j (x z)) (200 * (n + 3)) (hc false) fun j => ?_).mono
    .rfl .rfl (Nat.mul_le_mul_left R (by grind))
  let s1 := s ∪ wordWires (fun z => chart.offset j (x z))
  have hflag := (Synthesis.word_ult (s := s) wide
    (fun _ => BitVec.ofNat (chartWidth n) (chart.start j)) (fun i => hw ⟨i, rfl⟩)
    (fun _ => hc _)).not.and (Synthesis.word_ult (s := s) wide
      (fun _ => BitVec.ofNat (chartWidth n) (chart.stop j)) (fun i => hw ⟨i, rfl⟩) (fun _ => hc _))
  have hrec := (Synthesis.word_sub (s := s) wide
    (fun _ => BitVec.ofNat (chartWidth n) (chart.start j)) (fun i => hw ⟨i, rfl⟩)
    (fun _ => hc _)).trans ((synthesis_addResidue s1 (fun _ => chart.period j)
      (fun _ => chart.initialPhase j) (fun z => chart.offset j (x z))
      (fun _ ⟨_, h⟩ => h ▸ Or.inl (hc _)) (fun _ ⟨_, h⟩ => h ▸ Or.inl (hc _))
      (fun _ => Or.inr)).trans (Synthesis.of_subset (labelBits_wires_subset (n := n)
        (s1 ∪ wordWires fun z =>
          addResidue (chart.period j) (chart.initialPhase j) (chart.offset j (x z)))
        (fun _ i => (canonicalCycle f (chart.first j)).getLsbD i.val) (fun _ => chart.period j) _
        (fun _ ⟨_, h⟩ => h ▸ Or.inl (Or.inl (hc _))) (fun _ ⟨_, h⟩ => h ▸ Or.inl (Or.inl (hc _)))
        (fun _ => Or.inr))))
  exact (hflag.union hrec).mono .rfl .rfl (by grind)

/-- Synthesize the interval-chart decoding `chart.decode` using at most `R * (150 * (n + 3))`
gates. -/
theorem synthesis_decode (s : Set (BitString a → Bool))
    (rep : BitString a → BitVec n) (p : BitString a → BitVec (chartWidth n))
    (hr : wordWires rep ⊆ s) (hp : wordWires p ⊆ s)
    (hc : ∀ b : Bool, (fun _ : BitString a => b) ∈ s) :
    Synthesis Boolean.interpretation s (wires fun z => chart.decode (rep z) (p z))
      (R * (150 * (n + 3))) := by
  refine (synthesis_flaggedRecords s (fun j z => chart.decodeFlag j (rep z) (p z))
    (fun j z i => (chart.decodedRow j (p z)).getLsbD i.val)
    (140 * (n + 3)) (hc false) fun j => ?_).mono
    .rfl .rfl (Nat.mul_le_mul_left R (by lia))
  let dist z := chart.phaseDistance j (p z)
  let src := s ∪ wordWires dist
  have hn := wordWires_setWidth_subset (v := n) (s := src) (value := dist)
    (fun _ => Or.inr) (Or.inl (hc false))
  exact ((synthesis_addResidue s (fun _ => chart.period j) p (fun _ => chart.negativePhase j)
      (fun _ ⟨_, h⟩ => h ▸ hc _) hp (fun _ ⟨_, h⟩ => h ▸ hc _)).trans
    (((Synthesis.word_eq_const (s := src) rep (fun i => Or.inl (hr ⟨i, rfl⟩))
        (canonicalCycle f (chart.first j))).and (Synthesis.word_ult (s := src) dist
          (fun _ => chart.length j) (fun i => Or.inr ⟨i, rfl⟩) (fun _ => Or.inl (hc _)))).union
      (Synthesis.word_add (s := src) (fun _ => BitVec.ofNat n (chart.start j))
        (fun z => (dist z).setWidth n) (fun _ => Or.inl (hc _)) (fun i => hn ⟨i, rfl⟩)))).mono
    .rfl .rfl (by grind)

end Cslib.Circuits.Boolean.Iteration.CounterIntervalChart

end

/-! ### Advancing sparse orbit coordinates with a streamed remainder -/

section

namespace Cslib.Circuits.Boolean.Iteration

attribute [local instance] counterChartWordOrder



open Cslib.FunctionalGraph

variable {n m a : ℕ}

/-- Keep the cycle representative and length, advancing its phase by the input time. -/
def advanceCycleLabel (r : BitString (n + (chartWidth n + chartWidth n)))
    (bits : Fin m → Bool) :
    BitString (n + (chartWidth n + chartWidth n)) :=
  labelBits (labelRepresentative r) (labelLength r)
    (addResidue (labelLength r) (labelPhase r)
      (streamRemainder (labelLength r) bits))

/-- Advancing the cycle label of `x` by `bits` yields the cycle label of
`f^[(BitString.equivBitVec bits).toNat] x`. -/
theorem advanceCycleLabel_spec (f : BitVec n → BitVec n) (x : BitVec n) (bits : Fin m → Bool) :
    advanceCycleLabel (wordCycleLabel f x) bits =
      wordCycleLabel f (f^[(BitString.equivBitVec bits).toNat] x) := by
  have hel := chart_ofNat_toNat (cycleLength_le_words f x)
  have hp := chart_ofNat_toNat ((phase_lt f x).le.trans (cycleLength_le_words f x))
  have hpos : 0 < (BitVec.ofNat (chartWidth n) (cycleLength f x)).toNat :=
    hel.symm ▸ cycleLength_pos f x
  have hrem := toNat_streamRemainder (BitVec.ofNat (chartWidth n) (cycleLength f x)) bits hpos (by
    rw [hel, chartWidth, Nat.pow_succ, Nat.pow_succ]
    linarith [cycleLength_le_words f x])
  simp only [advanceCycleLabel, wordCycleLabel, labelRepresentative_labelBits,
    labelLength_labelBits, labelPhase_labelBits, canonicalCycle_iterate, cycleLength_iterate]
  refine congrArg (labelBits _ _) (BitVec.eq_of_toNat_eq ?_)
  rw [toNat_addResidue _ _ _ (by simpa only [hp, hel] using phase_lt f x)
    (by simpa only [hrem] using Nat.mod_lt _ hpos), hrem, hp, hel,
    chart_ofNat_toNat ((phase_lt f _).le.trans (cycleLength_le_words f _)),
    phase_iterate, Nat.add_mod_mod]

/-- Streaming is performed once after the input's cycle length is selected. -/
theorem synthesis_advanceCycleLabel (s : Set (BitString a → Bool))
    (r : BitString a → BitString (n + (chartWidth n + chartWidth n)))
    (bits : BitString a → Fin m → Bool) (hr : wires r ⊆ s)
    (hb : ∀ j, (fun z => bits z j) ∈ s) (hz : (fun _ => false) ∈ s) :
    Synthesis Boolean.interpretation s (wires fun z => advanceCycleLabel (r z) (bits z))
      (200 * (n + 3) * (m + 1)) := by
  let ell z := labelLength (r z)
  let p z := labelPhase (r z)
  let rem z := streamRemainder (ell z) (bits z)
  have he : wordWires ell ⊆ s := fun _ ⟨_, h⟩ => h ▸ by
    simpa only [ell, labelLength, BitString.getLsbD_equivBitVec] using hr ⟨_, rfl⟩
  have hp : wordWires p ⊆ s := fun _ ⟨_, h⟩ => h ▸ by
    simpa only [p, labelPhase, BitString.getLsbD_equivBitVec] using hr ⟨_, rfl⟩
  have hrem := synthesis_streamRemainder s ell bits (fun i => he ⟨i, rfl⟩) hb hz
  have hadd := synthesis_addResidue (s ∪ wordWires rem) ell p rem
    (fun _ h => Or.inl (he h)) (fun _ h => Or.inl (hp h)) (fun _ => Or.inr)
  have hout := labelBits_wires_subset
    ((s ∪ wordWires rem) ∪ wordWires fun z => addResidue (ell z) (p z) (rem z))
    (fun z => labelRepresentative (r z)) ell _
    (fun _ ⟨_, h⟩ => h ▸ Or.inl (Or.inl (hr ⟨_, rfl⟩)))
    (fun _ h => Or.inl (Or.inl (he h))) (fun _ => Or.inr)
  refine (hrem.trans (hadd.trans (Synthesis.of_subset hout))).mono .rfl .rfl ?_
  dsimp only [chartWidth]
  nlinarith

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Sparse counter modifications with a live iteration count -/

section

namespace Cslib.Circuits.Boolean.Iteration

attribute [local instance] counterChartWordOrder



open Cslib.FunctionalGraph

variable {n R : ℕ}

/-- Given a `CounterIntervalChart` with `R` runs for an injective map `f : BitVec n → BitVec n`,
iterating `f` by an `m`-bit input time on an `n`-bit input state has a Boolean circuit of size at
most `1000 * (n + 3) * (R + m)`. -/
theorem CounterIntervalChart.variable_time {f : BitVec n → BitVec n}
    (chart : CounterIntervalChart f R) (hf : Function.Injective f) (m : ℕ) :
    ∃ out : Circuit Boolean.signature (n + m) n,
      out.Computes Boolean.interpretation (fun z i =>
        (f^[(BitString.equivBitVec (fun j => z (Fin.natAdd n j))).toNat]
          (BitString.equivBitVec fun j => z (Fin.castAdd m j))).getLsbD i.val) ∧
      out.size ≤ 1000 * (n + 3) * (R + m) := by
  let x (z : BitString (n + m)) := BitString.equivBitVec fun i => z (Fin.castAdd m i)
  let bits (z : BitString (n + m)) (j : Fin m) := z (Fin.natAdd n j)
  let constants : Set (BitString (n + m) → Bool) := {fun _ => false, fun _ => true}
  let src := inputs (n + m) ∪ constants
  have hc (b : Bool) : (fun _ : BitString (n + m) => b) ∈ src := by
    cases b <;> simp [src, constants]
  let encoded z := chart.encode (x z)
  let advanced z := advanceCycleLabel (encoded z) (bits z)
  have henc := chart.synthesis_encode src x
    (fun _ ⟨i, h⟩ => Or.inl ⟨Fin.castAdd m i, h ▸ funext fun _ => by
      simp only [x, BitString.getLsbD_equivBitVec]⟩) hc
  have hadv := synthesis_advanceCycleLabel (src ∪ wires encoded) encoded bits (fun _ => Or.inr)
    (fun j => Or.inl (Or.inl ⟨Fin.natAdd n j, rfl⟩)) (Or.inl (hc false))
  have hdec := chart.synthesis_decode ((src ∪ wires encoded) ∪ wires advanced)
    (fun z => BitString.equivBitVec (labelRepresentative (advanced z)))
    (fun z => labelPhase (advanced z))
    (fun _ ⟨i, h⟩ => Or.inr ⟨Fin.castAdd (chartWidth n + chartWidth n) i, h ▸ funext fun _ => by
      simp only [labelRepresentative, BitString.getLsbD_equivBitVec]⟩)
    (fun _ ⟨i, h⟩ => Or.inr ⟨Fin.natAdd n (Fin.natAdd (chartWidth n) i), h ▸ funext fun _ => by
      simp only [labelPhase, BitString.getLsbD_equivBitVec]⟩)
    (fun b => Or.inl (Or.inl (hc b)))
  obtain ⟨out, hout, hs⟩ :=
    (((Synthesis.const false).union (Synthesis.const true)).trans
      (henc.trans (hadv.trans hdec))).exists_circuit_outputs
  refine ⟨out, fun z => ?_, ?_⟩
  · rw [hout z]
    dsimp only [advanced, encoded]
    rw [chart.encode_spec hf, advanceCycleLabel_spec]
    simp only [wordCycleLabel, labelRepresentative_labelBits, BitString.equivBitVec_getLsbD,
      labelPhase_labelBits, chart.decode_spec hf]
    rfl
  · obtain ⟨j, _, _⟩ := chart.covers 0
    nlinarith [Nat.le_mul_of_pos_left (n + 3) (Fin.pos j)]

/-- Every sparsely edited counter permutation has an additive live-time bound.
Both the time and initial state are inputs; no edit-list or chart certificate is
an input or hypothesis of the resulting Boolean circuit. -/
theorem sparse_counter_variable_time (f : Equiv.Perm (BitVec n)) (m : ℕ) :
    ∃ out : Circuit Boolean.signature (n + m) n,
      out.Computes Boolean.interpretation (fun z i =>
        ((f : BitVec n → BitVec n)^[(BitString.equivBitVec (fun j => z (Fin.natAdd n j))).toNat]
          (BitString.equivBitVec fun j => z (Fin.castAdd m j))).getLsbD i.val) ∧
      out.size ≤ 1000 * (n + 3) * ((disagreement f (fun x => x + 1)).card + m + 1) := by
  obtain ⟨R, hR, ⟨chart⟩⟩ := exists_counterIntervalChart (f : BitVec n → BitVec n)
  obtain ⟨out, hout, hs⟩ := chart.variable_time f.injective m
  exact ⟨out, hout, hs.trans (Nat.mul_le_mul_left (1000 * (n + 3)) (by lia))⟩

/-- The same chart computes canonical cycle labels and phase in linear table cost. -/
theorem sparse_counter_labels (f : Equiv.Perm (BitVec n)) :
    ∃ out : Circuit Boolean.signature n (n + (chartWidth n + chartWidth n)),
      out.Computes Boolean.interpretation (fun x => wordCycleLabel f (BitString.equivBitVec x)) ∧
      out.size ≤ 500 * (n + 3) * ((disagreement f (fun x => x + 1)).card + 1) := by
  obtain ⟨R, hR, ⟨chart⟩⟩ := exists_counterIntervalChart (f : BitVec n → BitVec n)
  let constants : Set (BitString n → Bool) := {fun _ => false, fun _ => true}
  have henc := chart.synthesis_encode (inputs n ∪ constants) (⇑BitString.equivBitVec)
    (fun _ ⟨i, h⟩ => Or.inl ⟨i, h ▸ funext fun _ => (BitString.getLsbD_equivBitVec _ _).symm⟩)
    (fun b => by cases b <;> simp [constants])
  obtain ⟨out, hout, hs⟩ :=
    (((Synthesis.const false).union (Synthesis.const true)).trans henc).exists_circuit_outputs
  exact ⟨out, fun x => (hout x).trans (chart.encode_spec f.injective _),
    by nlinarith [Nat.mul_le_mul_right (220 * (n + 3)) hR]⟩

/-- Charged coordinate changes preserve the additive live-time bound. -/
theorem sparse_coordinate_variable_time (f g e : Equiv.Perm (BitVec n))
    (hcycle : ∀ x, e (g x) = e x + 1)
    (encode decode : Circuit Boolean.signature n n)
    (he : encode.Computes Boolean.interpretation
      (fun x i => (e (BitString.equivBitVec x)).getLsbD i.val))
    (hd : decode.Computes Boolean.interpretation
      (fun x i => (e.symm (BitString.equivBitVec x)).getLsbD i.val))
    (m : ℕ) :
    ∃ out : Circuit Boolean.signature (n + m) n,
      out.Computes Boolean.interpretation (fun z i =>
        ((f : BitVec n → BitVec n)^[(BitString.equivBitVec (fun j => z (Fin.natAdd n j))).toNat]
          (BitString.equivBitVec fun j => z (Fin.castAdd m j))).getLsbD i.val) ∧
      out.size ≤ encode.size + decode.size +
        1000 * (n + 3) * ((disagreement f g).card + m + 1) := by
  let conjugate := e.permCongrHom f
  obtain ⟨middle, hm, hs⟩ := sparse_counter_variable_time conjugate m
  rw [show (disagreement (conjugate : BitVec n → BitVec n) (· + 1)).card = (disagreement f g).card
    from disagreement_semiconj_card (f : BitVec n → BitVec n) g e (· + 1) hcycle] at hs
  let x (z : BitString (n + m)) (i : Fin n) := z (Fin.castAdd m i)
  let bits (z : BitString (n + m)) (j : Fin m) := z (Fin.natAdd n j)
  let encoded z := encode.eval Boolean.interpretation (x z)
  let args z := Fin.append (encoded z) (bits z)
  let mid z := middle.eval Boolean.interpretation (args z)
  obtain ⟨out, hout, ho⟩ :=
    ((Synthesis.circuit (I := Boolean.interpretation) (s := inputs (n + m))
        encode (fun i z => x z i) (fun _ => ⟨_, rfl⟩)).trans
      ((Synthesis.circuit (I := Boolean.interpretation) (s := inputs (n + m) ∪ wires encoded)
          middle (fun i z => args z i) fun i => Fin.addCases
            (fun i => Or.inr ⟨i, funext fun z => by simp [args]⟩)
            (fun i => Or.inl ⟨Fin.natAdd n i, funext fun z => by simp [args, bits]⟩) i).trans
        (Synthesis.circuit (I := Boolean.interpretation)
          (s := (inputs (n + m) ∪ wires encoded) ∪ wires mid) decode (fun i z => mid z i)
          (fun i => Or.inr ⟨i, rfl⟩)))).exists_circuit_outputs
  refine ⟨out, fun z => ?_, by lia⟩
  have hmid_eval : mid z = fun i =>
      ((conjugate : BitVec n → BitVec n)^[(BitString.equivBitVec (bits z)).toNat]
        (e (BitString.equivBitVec (x z)))).getLsbD i.val := by
    simpa only [mid, args, encoded, Fin.append_left, Fin.append_right, he (x z),
      BitString.equivBitVec_getLsbD] using hm (args z)
  rw [hout z]
  change decode.eval Boolean.interpretation (mid z) = _
  rw [hd (mid z), hmid_eval]
  dsimp only
  rw [BitString.equivBitVec_getLsbD,
    ← (show Function.Semiconj (e : BitVec n → BitVec n) f conjugate from
      fun v => by simp [conjugate]).iterate_right _ _, Equiv.symm_apply_apply]

end Cslib.Circuits.Boolean.Iteration

end
