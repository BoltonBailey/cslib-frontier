/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.Witnesses
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordBoxProduct
import CslibFrontier.Algorithms.ExactTriangle.FailureAccounting
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PreparationBounds
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PreparationSpec
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.QuerySpec
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Detection
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.QueryValues
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global accounting, traversal potential and aggregate charges for fixed-prime Exact Triangle

Relates the producer's occupied runtime ordinals to the finite instance family
(`occupied_index_unique`, `exists_occupied_order`), accounts for failed occurrences across distinct
records under one global false-positive budget (`sum_recordFailures_le`), proves the reserve
potential step for early-stop traversal (`remainingCharge_step`), and establishes the conservative
complete charge envelope and its aggregate product saving at `m = 9k` (`timeBound`,
`products_time_le`, `timeBound_le`).

## Main definitions

* `FixedPrime.recordHit`: original-weight witness predicate restricted to one chunk and piece.
* `FixedPrime.recordBase`: per-record product, root, query and controller charge excluding scans.
* `FixedPrime.recordFailures`: failed accepted queries in one actual producer block.
* `FixedPrime.remainingCharge`: reserve potential for a finite sequence of base and failure charges.
* `FixedPrime.timeBound`: conservative halt-inclusive fixed-prime charge envelope.

## Main results

* `FixedPrime.occupied_index_unique`: every occupied runtime ordinal names a unique finite instance.
* `FixedPrime.exists_occupied_order`: occupied ordinals enumerate all finite instances bijectively.
* `FixedPrime.actual_queries_chunk`: decoded queries are duplicate-free and match `chunkOf`.
* `FixedPrime.sum_recordFailures_le`: sum of per-record failures bounded by `falsePositiveCount`.
* `FixedPrime.remainingCharge_step`: one iteration decreases the reserve potential by charged work.
* `FixedPrime.products_time_le`: aggregate box-product time saving at `m = 9k`.
* `FixedPrime.timeBound_le`: complete halt-inclusive charge bound at `m = 9k`.
-/

public section

open Cslib.ForMathlib.Nat (mem_sqrtPrimeWindow_iff_sq sqrtPrimeWindow)

namespace Cslib.Algorithms.WordRAM.ExactTriangle.FixedPrime

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Every occupied runtime ordinal has exactly one existing finite meaning. -/
theorem occupied_index_unique {n D g p i : ℕ} (values : ℕ → ℤ)
    {initial a : Data 64} (h : Instances.Output n D g p values initial a)
    (hD : 16 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g) (hp : p ≠ 0)
    (hi : i < a.regs Instances.produced) :
    ∃! idx : InstanceIndex p,
      idx ∈ instanceIndices (fun u v : Fin n => values (pairIndex (u, v))) D g p ∧
        RecordProduct.recordOrdinal n D g p values idx = i := by
  obtain ⟨idx, hidx, huniq⟩ := PreparationSpec.index_unique values
    (fun u v : Fin n => values (pairIndex (u, v))) hp (fun _ _ => rfl) hD hDn hg i
    (h.2.2.2.2.1 ▸ hi)
  exact ⟨idx, ⟨hidx.1, hidx.2.symm⟩, fun other hother => huniq other ⟨hother.1, hother.2.symm⟩⟩

/-- The actual occupied range enumerates every existing instance exactly once. This is a
proof-side interpretation of the native ordinal, not a table consumed by the program. -/
theorem exists_occupied_order {n D g p : ℕ} (values : ℕ → ℤ)
    {initial a : Data 64} (h : Instances.Output n D g p values initial a)
    (hD : 16 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g) (hp : p ≠ 0) :
    ∃ f : Fin (a.regs Instances.produced) → InstanceIndex p,
      Function.Injective f ∧
      (∀ i, f i ∈ instanceIndices
        (fun u v : Fin n => values (pairIndex (u, v))) D g p ∧
        RecordProduct.recordOrdinal n D g p values (f i) = i.val) ∧
      ∀ idx ∈ instanceIndices (fun u v : Fin n => values (pairIndex (u, v))) D g p,
        ∃ i, f i = idx := by
  classical
  let I := instanceIndices (fun u v : Fin n => values (pairIndex (u, v))) D g p
  choose f hf using fun i : Fin (a.regs Instances.produced) =>
    (occupied_index_unique values h hD hDn hg hp i.isLt).exists
  have hinj : Function.Injective f := fun i j hij => Fin.ext <|
    (hf i).2.symm.trans ((congrArg (RecordProduct.recordOrdinal n D g p values) hij).trans
      (hf j).2)
  have hcard : Fintype.card (Fin (a.regs Instances.produced)) = Fintype.card I := by
    simpa only [Fintype.card_fin, Fintype.card_coe, I] using
      PreparationSpec.count_eq_card values _ hp (fun _ _ => rfl) h
  have hsurj := ((Fintype.bijective_iff_injective_and_card (fun i => (⟨f i, (hf i).1⟩ : I))).mpr
    ⟨fun _ _ hij => hinj (congrArg Subtype.val hij), hcard⟩).2
  refine ⟨f, hinj, hf, fun idx hidx => ?_⟩
  obtain ⟨i, hi⟩ := hsurj ⟨idx, hidx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- Original interleaved query readback survives changes outside its protected span. -/
theorem decodedQueries_eq_of_eqOn {n q Q heap : ℕ} (hn : 0 < n)
    (x y : ℕ → ℕ) (h : Set.EqOn x y (Set.Iio heap)) (hspan : q + 2 * Q ≤ heap) :
    RecordProduct.decodedQueries hn x q Q = RecordProduct.decodedQueries hn y q Q := by
  unfold RecordProduct.decodedQueries
  refine congrArg List.ofFn (funext fun i => Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · exact congrArg (· % n) (h (show q + 2 * i.val < heap by have := i.isLt; omega))
  · exact congrArg (· % n) (h (show q + 2 * i.val + 1 < heap by have := i.isLt; omega))

/-- Existing original-weight witness condition restricted to one existing chunk and piece. -/
@[expose] def recordHit {m n g p : ℕ} (values : ℕ → ℤ) (idx : InstanceIndex p) : Prop :=
  ∃ q ∈ chunkOf (fun u v : Fin n => values (pairIndex (u, v))) (D m) p idx.residue idx.chunk,
    ∃ c ∈ piece n (D m) g idx.piece,
      weightSum (fun u v : Fin n => values (pairIndex (u, v)))
        (fun b c => values (n * n + pairIndex (b, c)))
        (fun u c => values (2 * (n * n) + pairIndex (u, c))) q.1 q.2 c = 0

/-- Real per-record product, root, query and controller charges, excluding interval scans.
The constant includes the outer loop's two control instructions. -/
@[expose] noncomputable def recordBase {m n p : ℕ} (hn : 0 < n)
    (values : ℕ → ℤ) (mem : ℕ → ℕ) (idx : InstanceIndex p) : ℕ :=
  let Q := RecordProduct.recordQueryCount n (D m) p values idx
  let qs := RecordProduct.decodedQueries hn mem (RecordProduct.recordQueries n (D m) p idx) Q
  RecordBoxProduct.timeBound (m := m) qs + 5 * Nat.sqrt (D m) + 8 * Q + 61

/-- Number of accepted queries without an original witness in one actual producer block.
This is a value specification for charged native scans, not an executable scan oracle. -/
@[expose] noncomputable def recordFailures {m n g p : ℕ} (hn : 0 < n)
    (values : ℕ → ℤ) (mem : ℕ → ℕ) (idx : InstanceIndex p) : ℕ :=
  let qs := RecordProduct.decodedQueries hn mem (RecordProduct.recordQueries n (D m) p idx)
    (RecordProduct.recordQueryCount n (D m) p values idx)
  let default : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  Nat.count (fun i =>
    (RecordProduct.leftMatrix m n g p values idx * RecordProduct.rightMatrix m n g p values idx)
        (qs.getD i default).1 (qs.getD i default).2 ≠ 0 ∧
      scanPiece (fun a b => values (pairIndex (a, b)))
        (fun b c => values (n * n + pairIndex (b, c)))
        (fun a c => values (2 * (n * n) + pairIndex (a, c))) (D m) g idx.piece
        (qs.getD i default).1 (qs.getD i default).2 = none) qs.length

/-- Every original query occurs at most once in each actual chunk. -/
theorem actual_queries_chunk {m n g p : ℕ} (hn : 0 < n) (values : ℕ → ℤ)
    {initial a : Data 64} (h : Instances.Output n (D m) g p values initial a)
    (hD : 16 ≤ D m) (hDn : D m ≤ n) (hp : p ≠ 0) (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun u v : Fin n => values (pairIndex (u, v))) (D m) g p) :
    let qs := RecordProduct.decodedQueries hn a.mem (RecordProduct.recordQueries n (D m) p idx)
      (RecordProduct.recordQueryCount n (D m) p values idx)
    qs.Nodup ∧ qs.toFinset = chunkOf
      (fun u v : Fin n => values (pairIndex (u, v))) (D m) p idx.residue idx.chunk := by
  let wAB := fun u v : Fin n => values (pairIndex (u, v))
  have hc := QuerySpec.card_residueClass wAB hp
    (fun q => (values q % (p : ℤ)).toNat) (by intro pair; rfl) idx.residue
  obtain ⟨-, hnodup, hset⟩ := RecordProduct.decodedQueries_chunkOf values wAB hn hp
    (by intro u v; rfl) (by omega) hDn h idx.residue idx.chunk
    ((mem_instanceIndices wAB idx).mp hidx).1
  rw [hc] at hnodup hset
  exact ⟨hnodup, hset⟩

/-- Add distinct actual records before applying the global bound; no per-record false-positive
allowance is duplicated. The real product's detection theorem supplies answer correctness. -/
theorem sum_recordFailures_le {m n g p : ℕ} (hn : 0 < n) (values : ℕ → ℤ)
    {initial a : Data 64} (h : Instances.Output n (D m) g p values initial a)
    (hD : 16 ≤ D m) (hDn : D m ≤ n) (hg : 1 ≤ g)
    (hp : p ∈ sqrtPrimeWindow (D m))
    (I : Finset (InstanceIndex p))
    (hI : I ⊆ instanceIndices (fun u v : Fin n => values (pairIndex (u, v))) (D m) g p) :
    (∑ idx ∈ I, recordFailures (m := m) (g := g) hn values a.mem idx) ≤
      falsePositiveCount (fun u v : Fin n => values (pairIndex (u, v)))
        (fun b c => values (n * n + pairIndex (b, c)))
        (fun u c => values (2 * (n * n) + pairIndex (u, c))) p := by
  classical
  let wAB := fun u v : Fin n => values (pairIndex (u, v))
  let wBC := fun b c : Fin n => values (n * n + pairIndex (b, c))
  let wAC := fun u c : Fin n => values (2 * (n * n) + pairIndex (u, c))
  let queries := fun idx => RecordProduct.decodedQueries hn a.mem
    (RecordProduct.recordQueries n (D m) p idx)
    (RecordProduct.recordQueryCount n (D m) p values idx)
  let ans := fun (idx : InstanceIndex p) (q : Fin n × Fin n) => decide
    ((RecordProduct.leftMatrix m n g p values idx *
      RecordProduct.rightMatrix m n g p values idx) q.1 q.2 ≠ 0)
  have hp0 := (mem_sqrtPrimeWindow_iff_sq.mp hp).1.ne_zero
  have hans : AnswersCorrect wAB wBC wAC (D m) g p ans :=
    RecordProduct.product_answers_correct values wAB wBC wAC hD hg hp
      (by intro b c; rfl) (by intro u c; rfl)
  have hquery (idx) (hi : idx ∈ I) :=
    actual_queries_chunk hn values h hD hDn hp0 idx (hI hi)
  have hbound := sum_failed_occurrences_le wAB wBC wAC hp0 ans hans I hI queries
    (⟨0, hn⟩, ⟨0, hn⟩) (fun idx hi => (hquery idx hi).1) (by
      intro idx hi q hq
      change q ∈ chunkOf wAB (D m) p idx.residue idx.chunk
      rw [← (hquery idx hi).2, List.mem_toFinset]
      exact hq)
  simpa only [recordFailures, queries, ans, decide_eq_true_eq] using hbound

/-- One actual return consumes its failed occurrences and, only on success, the single reserve.
The base charge includes this iteration's real call/controller/loop overhead. -/
theorem pay_return {T base C scans failures flag restBase restFailures : ℕ}
    (hT : T + 2 ≤ base + C * scans) (hscans : scans ≤ failures + flag)
    (hflag : flag ≤ 1) :
    T + 2 + (restBase + C * (restFailures + 1 - flag)) ≤
      base + restBase + C * (failures + restFailures + 1) := by
  have he : failures + flag + (restFailures + 1 - flag) =
      failures + restFailures + 1 := by omega
  have hpaid := Nat.mul_le_mul_left C hscans
  calc
    _ ≤ base + C * (failures + flag) +
        (restBase + C * (restFailures + 1 - flag)) := by omega
    _ = base + restBase + C * (failures + flag + (restFailures + 1 - flag)) := by ring
    _ = _ := by rw [he]

/-- Nonnegative charges in a visited prefix are bounded by those in the complete range. -/
theorem sum_prefix_le (charge : ℕ → ℕ) {i M : ℕ} (hi : i ≤ M) :
    ∑ j ∈ Finset.range i, charge j ≤ ∑ j ∈ Finset.range M, charge j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hi)

/-- Reserve potential for a concrete finite sequence of base and failed-occurrence charges. -/
@[expose] def remainingCharge (base failures : ℕ → ℕ) (C M i flag : ℕ) : ℕ :=
  ((∑ j ∈ Finset.range M, base j) - (∑ j ∈ Finset.range i, base j)) +
    C * (((∑ j ∈ Finset.range M, failures j) -
      (∑ j ∈ Finset.range i, failures j)) + 1 - flag)

/-- The actual per-call bound decreases the potential by the charged body and loop work.
The loop invariant establishes zero prior success whenever its guard still holds. -/
theorem remainingCharge_step {base failures : ℕ → ℕ} {C M i T scans flag : ℕ}
    (hi : i < M) (hT : T + 2 ≤ base i + C * scans)
    (hscans : scans ≤ failures i + flag) (hflag : flag ≤ 1) :
    T + 2 + remainingCharge base failures C M (i + 1) flag ≤
      remainingCharge base failures C M i 0 := by
  have hB := sum_prefix_le base (Nat.succ_le_of_lt hi)
  have hF := sum_prefix_le failures (Nat.succ_le_of_lt hi)
  rw [Finset.sum_range_succ] at hB hF
  have eqB : (∑ j ∈ Finset.range M, base j) - (∑ j ∈ Finset.range i, base j) =
      base i + ((∑ j ∈ Finset.range M, base j) -
        ((∑ j ∈ Finset.range i, base j) + base i)) := by omega
  have eqF : (∑ j ∈ Finset.range M, failures j) - (∑ j ∈ Finset.range i, failures j) =
      failures i + ((∑ j ∈ Finset.range M, failures j) -
        ((∑ j ∈ Finset.range i, failures j) + failures i)) := by omega
  unfold remainingCharge
  rw [Finset.sum_range_succ, Finset.sum_range_succ, eqB, eqF]
  simpa only [Nat.sub_zero, Nat.add_assoc] using pay_return hT hscans hflag

/-- Conservative complete envelope: standalone preparation, all logical record charges, one
global failed-scan budget and controller/loop/halt work. The one-slot solver fits this envelope
without executing the standalone all-record preparation. No workspace clearing is charged. -/
@[expose] noncomputable def timeBound {m n : ℕ} (hn : 0 < n) (g p : ℕ)
    (values : List ℤ) (mem : ℕ → ℕ) : ℕ :=
  let V := fun q => values.getD q 0
  let wAB := fun u v : Fin n => V (pairIndex (u, v))
  let wBC := fun b c : Fin n => V (n * n + pairIndex (b, c))
  let wAC := fun u c : Fin n => V (2 * (n * n) + pairIndex (u, c))
  RecordProduct.preparationTime n (D m) g p values +
    (∑ idx ∈ instanceIndices wAB (D m) g p, recordBase (m := m) hn V mem idx) +
    (42 * pieceSize (D m) g + 28) * (falsePositiveCount wAB wBC wAC p + 1) + 7

/-- The existing finite family bounds the sum of actual queried-product charges, including a
standalone halt for each term as a conservative upper bound. Every occurrence bound is derived
from the real chunk count; there is no supplied sparse execution or solver premise. -/
theorem products_time_le {k n g p : ℕ} (hn : 0 < n) (values : ℕ → ℤ) (mem : ℕ → ℕ)
    (hD : 16 ≤ D (9 * k)) (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D (9 * k)))
    (hN : D (9 * k) ^ 18 ≤ n) :
    let I := instanceIndices (fun u v : Fin n => values (pairIndex (u, v))) (D (9 * k)) g p
    let qs := fun idx => RecordProduct.decodedQueries hn mem
      (RecordProduct.recordQueries n (D (9 * k)) p idx)
      (RecordProduct.recordQueryCount n (D (9 * k)) p values idx)
    ((∑ idx ∈ I, (RecordBoxProduct.timeBound (m := 9 * k) (qs idx) + 1) : ℕ) : ℝ) ≤
      125829120 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
        (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) * (n : ℝ) ^ 3 * g := by
  let I := instanceIndices (fun u v : Fin n => values (pairIndex (u, v))) (D (9 * k)) g p
  let qs (idx) := RecordProduct.decodedQueries hn mem
    (RecordProduct.recordQueries n (D (9 * k)) p idx)
    (RecordProduct.recordQueryCount n (D (9 * k)) p values idx)
  let R : ℝ := 31457280 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
    (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) * (n : ℝ) ^ 2
  have hc : (I.card : ℝ) ≤ 4 * (n : ℝ) * g := card_instanceIndices_le _ hD
    ((Nat.le_self_pow (by decide : 18 ≠ 0) (D (9 * k))).trans hN) hg hp
  calc ((∑ idx ∈ I, (RecordBoxProduct.timeBound (m := 9 * k) (qs idx) + 1) : ℕ) : ℝ)
      ≤ ∑ _idx ∈ I, R := by
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun idx _ => RecordBoxProduct.thin_timeBound _ hN ?_
        rw [RecordProduct.decodedQueries_length]
        exact (Nat.mul_le_mul_right (2 ^ (9 * k)) (min_le_left _ _)).trans
          (RecordProduct.queryCap_mul_two_pow_le n (9 * k))
    _ ≤ (4 * (n : ℝ) * g) * R := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by dsimp only [R]; positivity)
    _ = _ := by dsimp only [R]; ring

/-- Complete halt-inclusive charged bound, retaining the one-time producer and the single
global failed-scan reserve. Root, query, ordinal, call, return and loop overheads are explicit.
In particular this is not a prime-selection or an unconditional aggregate exponent theorem. -/
theorem timeBound_le {k n g p : ℕ} (hn : 0 < n) (values : List ℤ) (mem : ℕ → ℕ)
    (hD : 16 ≤ D (9 * k)) (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D (9 * k)))
    (hN : D (9 * k) ^ 18 ≤ n) :
    let V := fun q => values.getD q 0
    let F := falsePositiveCount (fun u v : Fin n => V (pairIndex (u, v)))
      (fun b c => V (n * n + pairIndex (b, c)))
      (fun u c => V (2 * (n * n) + pairIndex (u, c))) p
    ((timeBound (m := 9 * k) hn g p values mem : ℕ) : ℝ) ≤
      690 * (n : ℝ) ^ 2 * D (9 * k) * g +
        125829120 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
          (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) * (n : ℝ) ^ 3 * g +
        (4 * (n : ℝ) * g) * ((5 * Nat.sqrt (D (9 * k)) + 8 * queryCap n (D (9 * k)) + 61 : ℕ) : ℝ) +
        (((42 * pieceSize (D (9 * k)) g + 28) * (F + 1) + 7 : ℕ) : ℝ) := by
  let V (q) := values.getD q 0
  let I := instanceIndices (fun u v : Fin n => V (pairIndex (u, v))) (D (9 * k)) g p
  let qs (idx) := RecordProduct.decodedQueries hn mem
    (RecordProduct.recordQueries n (D (9 * k)) p idx)
    (RecordProduct.recordQueryCount n (D (9 * k)) p V idx)
  let extra := 5 * Nat.sqrt (D (9 * k)) + 8 * queryCap n (D (9 * k)) + 61
  have hDn : D (9 * k) ≤ n := (Nat.le_self_pow (by decide : 18 ≠ 0) (D (9 * k))).trans hN
  have hprep : (RecordProduct.preparationTime n (D (9 * k)) g p values : ℝ) ≤
      690 * (n : ℝ) ^ 2 * D (9 * k) * g := by
    exact_mod_cast (by simpa only [RecordProduct.preparationTime, pow_two] using
      PreparationBounds.computed_timeBound_le values hD hDn hg hp :
        RecordProduct.preparationTime n (D (9 * k)) g p values ≤ 690 * n ^ 2 * D (9 * k) * g)
  have hterms : (∑ idx ∈ I, recordBase (m := 9 * k) hn V mem idx) ≤
      (∑ idx ∈ I, (RecordBoxProduct.timeBound (m := 9 * k) (qs idx) + 1)) + I.card * extra := by
    rw [show I.card * extra = ∑ _idx ∈ I, extra by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun idx _ => ?_
    have hQ : RecordProduct.recordQueryCount n (D (9 * k)) p V idx ≤ queryCap n (D (9 * k)) :=
      min_le_left _ _
    dsimp only [recordBase, extra, qs]
    omega
  have hextra := mul_le_mul_of_nonneg_right
    (card_instanceIndices_le (fun u v : Fin n => V (pairIndex (u, v))) hD hDn hg hp)
    (Nat.cast_nonneg extra : (0 : ℝ) ≤ extra)
  have hprod := products_time_le hn V mem hD hg hp hN
  dsimp only [timeBound]
  dsimp only [I, V, extra, qs] at hterms hextra hprod hprep ⊢
  cast_linarith only [hterms, hextra, hprod, hprep]

end Cslib.Algorithms.WordRAM.ExactTriangle.FixedPrime
