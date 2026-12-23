/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CellProbe.InformationTransfer
public import CslibFrontier.DataStructure.CellProbe.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.PrefixSums.Spec
public import CslibFrontier.Foundations.Data.Nat.Radix.Reversal
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Foundations.Data.Finset.SumAveraging

/-!
# Pătraşcu–Demaine `Ω(log n)` lower bound for dynamic partial sums

This file proves the Pătraşcu–Demaine ([PatrascuDemaine2006], §2.1, Theorem 2.1; §3) `Ω(log n)`
cell-probe lower bound for dynamic partial sums over `ZMod (2 ^ w)`
(`Cslib.DataStructure.PrefixSums.spec (ZMod (2 ^ w))`), for both deterministic amortized schemes
and zero-error (Las Vegas) randomized schemes, using the information transfer framework of
`CslibFrontier.Computability.CellProbe.InformationTransfer` and cell-probe Yao averaging
(`Cslib.DataStructure.CellProbe.Randomized`, [Yao1977]).

## Scope

* Covers the symmetric amortized `Ω(log n)` lower bound (`Nat.log 2 n ≤ 4 * (c + 1) * (tu + tq)`
  for `S ≤ 2 ^ (c * w)` cells of `w ≥ 1` bits; in particular `Nat.log 2 n ≤ 8 * (tu + tq)` when
  `S ≤ 2 ^ w`) for deterministic step-indexed schemes (`IndexedScheme`), certified deterministic
  `StateTransitionImpl`s, and zero-error (Las Vegas) randomized schemes (`Randomized.Scheme`,
  `Randomized.StateTransitionImpl`, `ObliviousSequenceImpl`).
* Asymmetric trade-offs (`t_q log(t_u / t_q) = Ω(log n)` via `B`-ary trees) and reductions to
  dynamic connectivity are out of scope.

## Proof outline

Let `n ≥ 2 ^ k`, `w ≥ 1`, and suppose the memory has `S ≤ 2 ^ (c * w)` cells of `w`-bit words
(in particular `c = 1` for the standard `S ≤ 2 ^ w` word-RAM regime, or any constant `c` for
polynomial space `S = poly(n)` when `w = Ω(log n)`).

1. **Bit-reversal hard sequence (`pdSeg`, `pdOps`):** Given `x : Fin (2 ^ k) → ZMod (2 ^ w)`,
   segment `t < 2 ^ k` adds `x t` at index `bitRev k t` and queries the prefix sum up to
   `bitRev k t + 1` (covering indices `0, …, bitRev k t`). Because `bitRev k` is an involution on
   `[0, 2 ^ k)`, every index is updated at most once, so increment (`PrefixSums.Op.add`) and
   assignment produce the exact same array state.
2. **Interleaving at every internal tree node:** At depth `d < k` and node `j < 2 ^ d` (half-width
   `m = 2 ^ (k - d - 1)`, left child `[a, a + m)`, right child `[a + m, a + 2 * m)` with
   `a = 2 * j * m`), the `m` left-child update indices `q * 2 ^ (d + 1) + bitRev d j` and the `m`
   right-child query indices `q * 2 ^ (d + 1) + 2 ^ d + bitRev d j` strictly interleave. Holding
   all segments outside `[a, a + m)` fixed, the right-child transcript uniquely determines all `m`
   left-child updates via consecutive differences in `ZMod (2 ^ w)`.
3. **Overlay counting and binary-tree summation:** By
   `Cslib.CellProbe.IndexedScheme.card_mul_le_sum_card_infoTransfer` with
   `r = (m - 1) / (c + 1)`, the average information transfer across node `(d, j)` is at least
   `m / (2 * (c + 1))`. Summing across `j < 2 ^ d` and `d < k` and applying
   `Cslib.CellProbe.IndexedScheme.sum_nodeInfoTransfer_le_seqProbes` yields
   `E_x[D.seqProbes (pdOps k x)] ≥ (2 ^ k * k) / (4 * (c + 1))`, i.e., amortized per-operation
   cost `tu + tq ≥ Nat.log 2 n / (4 * (c + 1))` (`≥ (1 / 8) * Nat.log 2 n` when `S ≤ 2 ^ w`).
4. **Las Vegas transfer:** Pairing the distributional lower bound on `pdHardDist` with
   `StateTransitionImpl.le_expected_totalCost_of_det_indexedScheme` and
   `ObliviousSequenceImpl.le_expected_charge_of_det_indexedScheme` (in
   `Cslib.DataStructure.CellProbe.Randomized`) transfers the identical `Ω(log n)` bound to
   zero-error randomized schemes.

## Main definitions

* `Cslib.DataStructure.PrefixSums.CellProbe.PDInput`: hard-instance input
  `Fin (2 ^ k) → ZMod (2 ^ w)`.
* `Cslib.DataStructure.PrefixSums.CellProbe.pdSeg`,
  `Cslib.DataStructure.PrefixSums.CellProbe.pdOps`: bit-reversal update/query hard sequence on
  `PrefixSums.Op (ZMod (2 ^ w))` (using `Cslib.Radix.bitRev`).
* `Cslib.DataStructure.PrefixSums.CellProbe.pdOpsAlphabet`,
  `Cslib.DataStructure.PrefixSums.CellProbe.pdHardDist`: finite operation alphabet and uniform
  hard-sequence distribution for cell-probe Yao averaging.

## Main results

* `Cslib.DataStructure.PrefixSums.CellProbe.length_pdOps`,
  `Cslib.DataStructure.PrefixSums.CellProbe.mem_pdOpsAlphabet_of_mem_pdOps`:
  length and finite-alphabet membership of the hard operation sequence `pdOps`.
* `Cslib.DataStructure.PrefixSums.CellProbe.card_mul_le_sum_seqProbes`,
  `Cslib.DataStructure.PrefixSums.CellProbe.exists_le_mul_seqProbes`,
  `Cslib.DataStructure.PrefixSums.CellProbe.tsum_pdHardDist_seqProbes_ge`:
  deterministic Pătraşcu–Demaine lower bounds for step-indexed cell-probe schemes.
* `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_amortized_of_stateTransitionImpl`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_mul_amortized_of_stateTransitionImpl`:
  amortized `Ω(log n)` lower bounds for certified deterministic `StateTransitionImpl`s of
  `PrefixSums.spec (ZMod (2 ^ w))`.
* `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_expectedSeqProbes_of_randomized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.exists_le_mul_expectedSeqProbes_of_randomized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_amortized_of_randomized_stateTransitionImpl`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_mul_amortized_of_randomized_stateTransitionImpl`,
  `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_amortized_of_obliviousSequenceImpl`:
  Las Vegas randomized `Ω(log n)` lower bounds via cell-probe Yao averaging.

## References

* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe
  Model*][PatrascuDemaine2006]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/

public section

namespace Cslib.DataStructure.PrefixSums.CellProbe

open Finset Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.PrefixSums Cslib.Radix
open scoped ENNReal

/-! ### Bit-reversal hard sequence on `PrefixSums.spec (ZMod (2 ^ w))` -/

/-- Input vector for the height-`k` Pătraşcu–Demaine partial-sums hard instance over
`ZMod (2 ^ w)`. -/
abbrev PDInput (k w : ℕ) : Type :=
  Fin (2 ^ k) → ZMod (2 ^ w)

/-- Segment `t` of the hard instance: adds `x t` at `bitRev k t`, then queries the prefix sum
through `bitRev k t` (length `bitRev k t + 1`). -/
@[expose] def pdSeg {w : ℕ} (k : ℕ) (x : PDInput k w) (t : ℕ) :
    List (PrefixSums.Op (ZMod (2 ^ w))) :=
  if h : t < 2 ^ k then
    [.add (bitRev k t) (x ⟨t, h⟩), .sum (bitRev k t + 1)]
  else
    []

/-- Full hard operation sequence of length `2 * 2 ^ k` for input `x : PDInput k w`. -/
@[expose] def pdOps {w : ℕ} (k : ℕ) (x : PDInput k w) :
    List (PrefixSums.Op (ZMod (2 ^ w))) :=
  (List.range (2 ^ k)).flatMap (pdSeg k x)

/-- Finite operation alphabet containing every operation appearing in `pdOps k x`. -/
@[expose] def pdOpsAlphabet (k w : ℕ) : Finset (PrefixSums.Op (ZMod (2 ^ w))) :=
  ((Finset.range (2 ^ k)).product (Finset.univ : Finset (ZMod (2 ^ w)))).image
      (fun p => PrefixSums.Op.add p.1 p.2) ∪
    (Finset.range (2 ^ k)).image (fun i => PrefixSums.Op.sum (i + 1))

/-- Uniform hard distribution over `pdOps k x` for `x : PDInput k w`. -/
@[expose] noncomputable def pdHardDist (k w : ℕ) :
    PMF (List (PrefixSums.Op (ZMod (2 ^ w)))) :=
  (Cslib.Probability.PMF.uniformOfFintype (PDInput k w)).map (pdOps k)

private theorem length_pdSeg {w : ℕ} {k t : ℕ} (x : PDInput k w) (ht : t < 2 ^ k) :
    (pdSeg k x t).length = 2 := by
  simp [pdSeg, ht]

private theorem length_segBlock_pdSeg {w : ℕ} {k a len : ℕ} (x : PDInput k w)
    (hle : a + len ≤ 2 ^ k) :
    (IndexedScheme.segBlock (pdSeg k x) a len).length = 2 * len := by
  rw [IndexedScheme.length_segBlock_of_const (c := 2) fun i hi => length_pdSeg x (by omega),
    mul_comm]

/-- `pdOps k x` has exact length `2 * 2 ^ k`. -/
theorem length_pdOps {w : ℕ} (k : ℕ) (x : PDInput k w) :
    (pdOps k x).length = 2 * 2 ^ k := by
  rw [pdOps, ← IndexedScheme.segBlock_zero_eq_flatMap, length_segBlock_pdSeg x (by omega)]

private theorem mem_pdOpsAlphabet_of_mem_pdSeg {w : ℕ} {k t : ℕ} (x : PDInput k w)
    {o : PrefixSums.Op (ZMod (2 ^ w))} (ho : o ∈ pdSeg k x t) :
    o ∈ pdOpsAlphabet k w := by
  simp only [pdSeg] at ho
  split_ifs at ho with ht
  · rcases List.mem_cons.mp ho with rfl | ho'
    · simp [pdOpsAlphabet, bitRev_lt]
    · simp [pdOpsAlphabet, List.mem_singleton.mp ho', bitRev_lt]
  · simp at ho

/-- Every operation in `pdOps k x` belongs to the finite alphabet `pdOpsAlphabet k w`. -/
theorem mem_pdOpsAlphabet_of_mem_pdOps {w : ℕ} {k : ℕ} (x : PDInput k w)
    {o : PrefixSums.Op (ZMod (2 ^ w))} (ho : o ∈ pdOps k x) :
    o ∈ pdOpsAlphabet k w := by
  rw [pdOps, List.mem_flatMap] at ho
  obtain ⟨t, _, hot⟩ := ho
  exact mem_pdOpsAlphabet_of_mem_pdSeg x hot

private theorem validHistory_prefixSums {w : ℕ} (s : List (ZMod (2 ^ w)))
    (ops : List (PrefixSums.Op (ZMod (2 ^ w)))) :
    (PrefixSums.spec (ZMod (2 ^ w))).ValidHistory s ops :=
  (PrefixSums.spec (ZMod (2 ^ w))).validHistory_of_forall_valid (fun _ _ => trivial) s ops

/-! ### Exact abstract execution of `PrefixSums.spec (ZMod (2 ^ w))` on `pdOps` -/

private theorem length_fst_run_prefixSums {w : ℕ} (s : List (ZMod (2 ^ w)))
    (ops : List (PrefixSums.Op (ZMod (2 ^ w)))) :
    ((PrefixSums.spec (ZMod (2 ^ w))).run s ops).1.length = s.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons o rest ih =>
    simp only [StateTransitionSpec.run_cons, ih, PrefixSums.length_stepFn]

private theorem length_snd_run_prefixSums {w : ℕ} (s : List (ZMod (2 ^ w)))
    (ops : List (PrefixSums.Op (ZMod (2 ^ w)))) :
    ((PrefixSums.spec (ZMod (2 ^ w))).run s ops).2.length = ops.length := by
  rw [← StateTransitionSpec.canonicalTranscript_labels,
    StateTransitionSpec.Transcript.length_labels,
    ← StateTransitionSpec.Transcript.length_ops, StateTransitionSpec.canonicalTranscript_ops]

private theorem list_take_sum_eq_sum_range_getD {α : Type*} [AddCommMonoid α]
    (s : List α) {len : ℕ} (hlen : len ≤ s.length) :
    (s.take len).sum = ∑ i ∈ Finset.range len, s.getD i 0 := by
  induction len generalizing s with
  | zero => simp
  | succ len ih =>
    cases s with
    | nil => simp at hlen
    | cons a rest =>
      simp [List.take_succ_cons, Finset.sum_range_succ', ih rest (by simpa using hlen), add_comm]

/-- Exact array entry `i` after executing the first `t` segments of `pdSeg k x` from
`List.replicate n 0` (when `2 ^ k ≤ n` and `t ≤ 2 ^ k`). -/
private theorem getD_fst_run_segBlock {n k w t : ℕ} (hn : 2 ^ k ≤ n) (ht : t ≤ 2 ^ k)
    (x : PDInput k w) (i : ℕ) :
    ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0)
        (IndexedScheme.segBlock (pdSeg k x) 0 t)).1.getD i 0 =
      if h : i < 2 ^ k ∧ bitRev k i < t then
        x ⟨bitRev k i, lt_of_lt_of_le h.2 ht⟩
      else 0 := by
  induction t with
  | zero => by_cases hi : i < n <;> simp [List.getD_eq_getElem?_getD, hi]
  | succ t ih =>
    have ht_lt : t < 2 ^ k := by omega
    rw [IndexedScheme.segBlock_append, IndexedScheme.segBlock_one, Nat.zero_add,
      StateTransitionSpec.run_append]
    set s := ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0)
      (IndexedScheme.segBlock (pdSeg k x) 0 t)).1 with hs
    have hpos : bitRev k t < s.length := by
      rw [hs, length_fst_run_prefixSums, List.length_replicate]
      exact lt_of_lt_of_le (bitRev_lt k t) hn
    have hstep : ((PrefixSums.spec (ZMod (2 ^ w))).run s (pdSeg k x t)).1 =
        PrefixSums.addAt s (bitRev k t) (x ⟨t, ht_lt⟩) := by
      simp [pdSeg, ht_lt, StateTransitionSpec.stepFn, PrefixSums.step]
    rw [hstep, PrefixSums.getD_addAt s _ hpos i]
    by_cases hi : i = bitRev k t
    · subst hi
      have hinv := bitRev_involutive ht_lt
      have hprev : s.getD (bitRev k t) 0 = 0 := by
        rw [hs, ih (by omega)]
        simp [hinv]
      simp only [↓reduceIte, bitRev_lt k t, hinv, Nat.lt_succ_self, and_self, ↓reduceDIte, hprev,
        zero_add]
    · simp only [hi, ↓reduceIte]
      rw [hs, ih (by omega)]
      by_cases hcond : i < 2 ^ k ∧ bitRev k i < t + 1
      · have hne : bitRev k i ≠ t := fun heq => hi (by rw [← heq, bitRev_involutive hcond.1])
        have hlt' : i < 2 ^ k ∧ bitRev k i < t := ⟨hcond.1, by omega⟩
        rw [dite_eq_left hlt', dite_eq_left hcond]
      · have hnot : ¬ (i < 2 ^ k ∧ bitRev k i < t) := fun h => hcond ⟨h.1, by omega⟩
        rw [dite_eq_right hnot, dite_eq_right hcond]

/-- Exact prefix-sum observation returned at segment `a + u` inside the transcript of
`segBlock (pdSeg k x) a len`. -/
private theorem getElem_snd_run_segBlock {n k w a len u : ℕ} (hn : 2 ^ k ≤ n)
    (hle : a + len ≤ 2 ^ k) (hu : u < len) (x : PDInput k w) :
    let D := PrefixSums.spec (ZMod (2 ^ w))
    let s₀ := List.replicate n (0 : ZMod (2 ^ w))
    let pos := bitRev k (a + u)
    let tr := (D.run (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 a)).1
      (IndexedScheme.segBlock (pdSeg k x) a len)).2
    tr[2 * u + 1]? = some
      ⟨.sum (pos + 1),
        ∑ i ∈ Finset.range (pos + 1),
          if h : i < 2 ^ k ∧ bitRev k i < a + u + 1 then
            x ⟨bitRev k i, by omega⟩
          else 0⟩ := by
  intro D s₀ pos tr
  have hblk : IndexedScheme.segBlock (pdSeg k x) a len =
      IndexedScheme.segBlock (pdSeg k x) a u ++
        (pdSeg k x (a + u) ++ IndexedScheme.segBlock (pdSeg k x) (a + u + 1) (len - (u + 1))) := by
    conv_lhs => rw [show len = u + 1 + (len - (u + 1)) by omega]
    rw [IndexedScheme.segBlock_append, IndexedScheme.segBlock_append, IndexedScheme.segBlock_one,
      List.append_assoc, Nat.add_assoc]
  have hst₁ :
      (D.run (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 a)).1
        (IndexedScheme.segBlock (pdSeg k x) a u)).1 =
      (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u))).1 := by
    rw [IndexedScheme.segBlock_append, Nat.zero_add, StateTransitionSpec.run_append]
  have htr : tr =
      (D.run (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 a)).1
        (IndexedScheme.segBlock (pdSeg k x) a u)).2 ++
      ((D.run (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u))).1 (pdSeg k x (a + u))).2 ++
       (D.run (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u + 1))).1
        (IndexedScheme.segBlock (pdSeg k x) (a + u + 1) (len - (u + 1)))).2) := by
    have hst₂ :
        (D.run (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u))).1 (pdSeg k x (a + u))).1 =
        (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u + 1))).1 := by
      conv_rhs =>
        rw [IndexedScheme.segBlock_append, IndexedScheme.segBlock_one, Nat.zero_add,
          StateTransitionSpec.run_append]
    dsimp only [tr]
    rw [hblk, StateTransitionSpec.run_append, StateTransitionSpec.run_append, hst₁, hst₂]
  have hlen_pre :
      (D.run (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 a)).1
        (IndexedScheme.segBlock (pdSeg k x) a u)).2.length = 2 * u := by
    rw [length_snd_run_prefixSums, length_segBlock_pdSeg x (by omega)]
  rw [htr, List.getElem?_append_right (by omega), hlen_pre, show 2 * u + 1 - 2 * u = 1 by omega]
  have hau : a + u < 2 ^ k := by omega
  have hnext : (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u + 1))).1 =
      PrefixSums.addAt (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u))).1
        pos (x ⟨a + u, hau⟩) := by
    rw [IndexedScheme.segBlock_append, IndexedScheme.segBlock_one, Nat.zero_add,
      StateTransitionSpec.run_append]
    simp [D, pdSeg, hau, pos, StateTransitionSpec.stepFn, PrefixSums.step]
  have hseg : (D.run (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u))).1
        (pdSeg k x (a + u))).2 =
      [⟨.add pos (x ⟨a + u, hau⟩), ()⟩,
       ⟨.sum (pos + 1),
         ((D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u + 1))).1.take
           (pos + 1)).sum⟩] := by
    rw [hnext]
    simp [D, pdSeg, hau, pos, StateTransitionSpec.stepFn, PrefixSums.step]
  rw [hseg]
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
  congr 1
  have htake_le : pos + 1 ≤
      (D.run s₀ (IndexedScheme.segBlock (pdSeg k x) 0 (a + u + 1))).1.length := by
    rw [length_fst_run_prefixSums, List.length_replicate]
    have := bitRev_lt k (a + u)
    omega
  rw [list_take_sum_eq_sum_range_getD _ htake_le]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => getD_fst_run_segBlock hn (by omega) x i)

/-! ### Left-child patching, involution averaging, and right-child injectivity -/

/-- Replace the `m = 2 ^ (k - d - 1)` left-child entries `[2 * j * m, (2 * j + 1) * m)` of `x`
with `y`. -/
private def patchLeft {w : ℕ} (k d j : ℕ) (x : PDInput k w)
    (y : Fin (2 ^ (k - d - 1)) → ZMod (2 ^ w)) : PDInput k w :=
  let m := 2 ^ (k - d - 1)
  let a := 2 * j * m
  fun t =>
    if h : a ≤ t.val ∧ t.val < a + m then
      y ⟨t.val - a, by omega⟩
    else
      x t

private theorem node_right_end_le {k d j : ℕ} (hd : d < k) (hj : j < 2 ^ d) :
    2 * j * 2 ^ (k - d - 1) + 2 ^ (k - d - 1) + 2 ^ (k - d - 1) ≤ 2 ^ k := by
  calc 2 * j * 2 ^ (k - d - 1) + 2 ^ (k - d - 1) + 2 ^ (k - d - 1)
      = (2 * j + 2) * 2 ^ (k - d - 1) := by ring
    _ ≤ (2 * 2 ^ d) * 2 ^ (k - d - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (d + (k - d - 1) + 1) := by rw [mul_assoc, ← pow_add, ← pow_succ']
    _ = 2 ^ k := congrArg (2 ^ ·) (by omega)

/-- Extracting the left-child entries of `x` at internal node `(d, j)`. -/
private def extractLeft {w : ℕ} {k d j : ℕ} (hd : d < k) (hj : j < 2 ^ d) (x : PDInput k w) :
    Fin (2 ^ (k - d - 1)) → ZMod (2 ^ w) :=
  let m := 2 ^ (k - d - 1)
  let a := 2 * j * m
  have hbound : a + m ≤ 2 ^ k := le_trans (Nat.le_add_right _ _) (node_right_end_le hd hj)
  fun u => x ⟨a + u.val, lt_of_lt_of_le (by omega) hbound⟩

private theorem sum_patchLeft_eq {w : ℕ} {k d j : ℕ} (hd : d < k) (hj : j < 2 ^ d)
    (F : PDInput k w → ℕ) :
    ∑ x : PDInput k w, ∑ y : Fin (2 ^ (k - d - 1)) → ZMod (2 ^ w), F (patchLeft k d j x y) =
      (2 ^ w) ^ (2 ^ (k - d - 1)) * ∑ x : PDInput k w, F x := by
  let swap : PDInput k w × (Fin (2 ^ (k - d - 1)) → ZMod (2 ^ w)) →
      PDInput k w × (Fin (2 ^ (k - d - 1)) → ZMod (2 ^ w)) :=
    fun p => (patchLeft k d j p.1 p.2, extractLeft hd hj p.1)
  have hinv : Function.Involutive swap := by
    rintro ⟨x, y⟩
    refine Prod.ext (funext fun t => ?_) (funext fun u => ?_)
    · dsimp only [swap, patchLeft, extractLeft]
      split_ifs with h
      · exact congrArg x (Fin.ext (Nat.add_sub_cancel' h.1))
      · rfl
    · have hu := u.isLt
      dsimp only [swap, patchLeft, extractLeft]
      rw [dite_eq_left (by omega)]
      exact congrArg y (Fin.ext (Nat.add_sub_cancel_left _ _))
  have hsum := Fintype.sum_bijective swap hinv.bijective (fun p => F (swap p).1)
    (fun p => F p.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      smul_eq_mul]

/-- If two functions `f, g : Fin m → G` into an additive commutative group have equal prefix sums
for every `q < m`, then `f = g`. -/
private theorem eq_of_prefix_sum_eq {G : Type*} [AddCommGroup G] {m : ℕ} {f g : Fin m → G}
    (h : ∀ q : Fin m,
      ∑ r ∈ Finset.range (q.val + 1), (if hr : r < m then f ⟨r, hr⟩ else 0) =
        ∑ r ∈ Finset.range (q.val + 1), (if hr : r < m then g ⟨r, hr⟩ else 0)) :
    f = g := by
  funext ⟨q, hq⟩
  cases q with
  | zero => simpa [hq] using h ⟨0, hq⟩
  | succ q =>
    have h1 := h ⟨q + 1, hq⟩
    rw [Finset.sum_range_succ (n := q + 1), Finset.sum_range_succ (n := q + 1),
      h ⟨q, by omega⟩] at h1
    simpa [hq] using add_left_cancel h1

private theorem pdSeg_patchLeft_of_lt {w k d j i : ℕ} (x₀ : PDInput k w)
    (y : Fin (2 ^ (k - d - 1)) → ZMod (2 ^ w)) (hi : i < 2 * j * 2 ^ (k - d - 1)) :
    pdSeg k (patchLeft k d j x₀ y) i = pdSeg k x₀ i := by
  dsimp only [pdSeg, patchLeft]
  split_ifs <;> first | rfl | omega

private theorem pdSeg_patchLeft_of_ge {w k d j i : ℕ} (x₀ : PDInput k w)
    (y : Fin (2 ^ (k - d - 1)) → ZMod (2 ^ w))
    (hi : 2 * j * 2 ^ (k - d - 1) + 2 ^ (k - d - 1) ≤ i) :
    pdSeg k (patchLeft k d j x₀ y) i = pdSeg k x₀ i := by
  dsimp only [pdSeg, patchLeft]
  split_ifs <;> first | rfl | omega

private theorem rightChild_transcript_eq_spec {n k S w d j : ℕ}
    (hd : d < k) (hj : j < 2 ^ d)
    (D : IndexedScheme (PrefixSums.Op (ZMod (2 ^ w))) (PrefixSums.Op.Result (ZMod (2 ^ w))) S w)
    (hD : ∀ x : PDInput k w,
      (D.runSeq (pdOps k x)).1 =
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2)
    (x₀ : PDInput k w) (y : Fin (2 ^ (k - d - 1)) → ZMod (2 ^ w)) :
    let m := 2 ^ (k - d - 1)
    let a := 2 * j * m
    let t₀ := IndexedScheme.segStart (pdSeg k x₀) 0 a
    let m₀ := D.segMem (pdSeg k x₀) 0 D.init a
    (D.runInterval (t₀ + 2 * m)
      (D.runInterval t₀ m₀ (IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y)) a m)).2
      (IndexedScheme.segBlock (pdSeg k x₀) (a + m) m)).1 =
    ((PrefixSums.spec (ZMod (2 ^ w))).run
      ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0)
        (IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y)) 0 (a + m))).1
      (IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y)) (a + m) m)).2 := by
  dsimp only
  let m := 2 ^ (k - d - 1)
  let a := 2 * j * m
  let t₀ := IndexedScheme.segStart (pdSeg k x₀) 0 a
  let m₀ := D.segMem (pdSeg k x₀) 0 D.init a
  let x := patchLeft k d j x₀ y
  have h2m : a + m + m ≤ 2 ^ k := node_right_end_le hd hj
  have hstart_a : IndexedScheme.segStart (pdSeg k x) 0 a = t₀ :=
    IndexedScheme.segStart_congr 0 fun _ hi => pdSeg_patchLeft_of_lt x₀ y hi
  have hmem_a : D.segMem (pdSeg k x) 0 D.init a = m₀ :=
    D.segMem_congr 0 D.init fun _ hi => pdSeg_patchLeft_of_lt x₀ y hi
  have hstart_am : IndexedScheme.segStart (pdSeg k x) 0 (a + m) = t₀ + 2 * m := by
    rw [← hstart_a, ← IndexedScheme.segStart_add_length_segBlock (pdSeg k x) 0 a m,
      length_segBlock_pdSeg x (le_trans (Nat.le_add_right _ m) h2m)]
  have hmem_am : D.segMem (pdSeg k x) 0 D.init (a + m) =
      (D.runInterval t₀ m₀ (IndexedScheme.segBlock (pdSeg k x) a m)).2 := by
    rw [← hstart_a, ← hmem_a, D.runInterval_segBlock_snd]
  have hblk_r : IndexedScheme.segBlock (pdSeg k x₀) (a + m) m =
      IndexedScheme.segBlock (pdSeg k x) (a + m) m :=
    IndexedScheme.segBlock_congr fun i _ =>
      (pdSeg_patchLeft_of_ge x₀ y (Nat.le_add_right (a + m) i)).symm
  rw [← hstart_am, ← hmem_am, hblk_r,
    ← D.runInterval_segBlock_slice (pdSeg k x) 0 D.init (a := a + m) (len := m) (n := 2 ^ k) h2m,
    show (D.runInterval 0 D.init (IndexedScheme.segBlock (pdSeg k x) 0 (2 ^ k))).1 =
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0)
          (IndexedScheme.segBlock (pdSeg k x) 0 (2 ^ k))).2 by
      simpa only [IndexedScheme.runSeq, pdOps, IndexedScheme.segBlock_zero_eq_flatMap] using hD x]
  have hseg_split : IndexedScheme.segBlock (pdSeg k x) 0 (2 ^ k) =
      IndexedScheme.segBlock (pdSeg k x) 0 (a + m) ++
        (IndexedScheme.segBlock (pdSeg k x) (a + m) m ++
          IndexedScheme.segBlock (pdSeg k x) (a + m + m) (2 ^ k - (a + m + m))) := by
    conv_lhs => rw [show 2 ^ k = (a + m) + (m + (2 ^ k - (a + m + m))) by omega]
    rw [IndexedScheme.segBlock_append, Nat.zero_add, IndexedScheme.segBlock_append (a := a + m)]
  rw [hseg_split, StateTransitionSpec.run_append, StateTransitionSpec.run_append,
    ← length_snd_run_prefixSums (List.replicate n 0) (IndexedScheme.segBlock (pdSeg k x) 0 (a + m)),
    List.drop_left,
    ← length_snd_run_prefixSums ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0)
      (IndexedScheme.segBlock (pdSeg k x) 0 (a + m))).1
      (IndexedScheme.segBlock (pdSeg k x) (a + m) m),
    List.take_left]

private theorem prefix_sum_eq_of_rightChild_spec_eq {n k w d j : ℕ} (hn : 2 ^ k ≤ n)
    (hd : d < k) (hj : j < 2 ^ d) (x₀ : PDInput k w)
    {y₁ y₂ : Fin (2 ^ (k - d - 1)) → ZMod (2 ^ w)}
    (heq :
      ((PrefixSums.spec (ZMod (2 ^ w))).run
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0)
          (IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y₁)) 0
            (2 * j * 2 ^ (k - d - 1) + 2 ^ (k - d - 1)))).1
        (IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y₁))
          (2 * j * 2 ^ (k - d - 1) + 2 ^ (k - d - 1)) (2 ^ (k - d - 1)))).2 =
      ((PrefixSums.spec (ZMod (2 ^ w))).run
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0)
          (IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y₂)) 0
            (2 * j * 2 ^ (k - d - 1) + 2 ^ (k - d - 1)))).1
        (IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y₂))
          (2 * j * 2 ^ (k - d - 1) + 2 ^ (k - d - 1)) (2 ^ (k - d - 1)))).2)
    (q : Fin (2 ^ (k - d - 1))) :
    ∑ r ∈ Finset.range (q.val + 1),
      (if _ : r < 2 ^ (k - d - 1) then
        y₁ ⟨bitRev (k - d - 1) r, bitRev_lt (k - d - 1) r⟩
      else 0) =
    ∑ r ∈ Finset.range (q.val + 1),
      (if _ : r < 2 ^ (k - d - 1) then
        y₂ ⟨bitRev (k - d - 1) r, bitRev_lt (k - d - 1) r⟩
      else 0) := by
  let h := k - d - 1
  let m := 2 ^ h
  let a := 2 * j * m
  have h2m : a + m + m ≤ 2 ^ k := node_right_end_le hd hj
  rcases q with ⟨q, hq⟩
  let u := bitRev h q
  have hu : u < m := bitRev_lt h q
  have hentry := congrArg (fun l => l[2 * u + 1]?) heq
  rw [getElem_snd_run_segBlock hn h2m hu (patchLeft k d j x₀ y₁),
    getElem_snd_run_segBlock hn h2m hu (patchLeft k d j x₀ y₂)] at hentry
  have hsum_eq := eq_of_heq (Sigma.mk.inj (Option.some.inj hentry)).2
  let f (y : Fin m → ZMod (2 ^ w)) (i : ℕ) : ZMod (2 ^ w) :=
    if h' : i < 2 ^ k ∧ bitRev k i < a + m + u + 1 then
      patchLeft k d j x₀ y ⟨bitRev k i, by omega⟩
    else 0
  have hpos_eq : bitRev k (a + m + u) = q * 2 ^ (d + 1) + 2 ^ d + bitRev d j := by
    rw [show a + m + u = (2 * j + 1) * m + u by ring, bitRev_right_child hd hu,
      bitRev_involutive hq]
  let g (r : ℕ) : ℕ := r * 2 ^ (d + 1) + bitRev d j
  have hg_inj : Function.Injective g := fun _ _ hr =>
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (d + 1)) (Nat.add_right_cancel hr)
  have hg_sub : (Finset.range (q + 1)).image g ⊆ Finset.range (bitRev k (a + m + u) + 1) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range, hpos_eq]
    have := Nat.mul_le_mul_right (2 ^ (d + 1)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    dsimp only [g]
    omega
  have hzero_out : ∀ i ∈ Finset.range (bitRev k (a + m + u) + 1),
      i ∉ (Finset.range (q + 1)).image g → f y₁ i - f y₂ i = 0 := by
    intro i hi hnot
    dsimp only [f]
    by_cases hcond : i < 2 ^ k ∧ bitRev k i < a + m + u + 1
    · rw [dite_eq_left hcond, dite_eq_left hcond]
      have hnot_left : ¬ (a ≤ bitRev k i ∧ bitRev k i < a + m) := by
        intro hleft
        set v := bitRev k i - a
        have hv : v < m := by omega
        set r := bitRev h v
        have hi_eq : i = g r := by
          have hinv : i = bitRev k (a + v) := by
            rw [show a + v = bitRev k i by omega, bitRev_involutive hcond.1]
          rw [hinv, bitRev_left_child hd hv]
        have hr_le : r ≤ q := by
          by_contra hgt
          have hi_le : i ≤ q * 2 ^ (d + 1) + 2 ^ d + bitRev d j := by
            have := Finset.mem_range.mp hi
            omega
          have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
          have hpow_d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
          have hmul : (q + 1) * 2 ^ (d + 1) ≤ r * 2 ^ (d + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [g] at hi_eq
          linarith
        exact hnot (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), hi_eq.symm⟩)
      dsimp only [patchLeft]
      rw [dite_eq_right hnot_left, dite_eq_right hnot_left, sub_self]
    · rw [dite_eq_right hcond, dite_eq_right hcond, sub_self]
  have hterm_g : ∀ r ∈ Finset.range (q + 1),
      f y₁ (g r) - f y₂ (g r) =
        (if _ : r < m then y₁ ⟨bitRev h r, bitRev_lt h r⟩ else 0) -
        (if _ : r < m then y₂ ⟨bitRev h r, bitRev_lt h r⟩ else 0) := by
    intro r hr
    have hrm : r < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hq
    have hbr : bitRev h r < m := bitRev_lt h r
    have hgr_eq : g r = bitRev k (a + bitRev h r) := by
      have hlr := bitRev_left_child hd hbr (j := j)
      rw [bitRev_involutive hrm] at hlr
      exact hlr.symm
    have hinv_gr : bitRev k (g r) = a + bitRev h r := hgr_eq ▸ bitRev_involutive (by omega)
    have hcond : g r < 2 ^ k ∧ bitRev k (g r) < a + m + u + 1 :=
      ⟨hgr_eq ▸ bitRev_lt k _, by omega⟩
    have hleft : a ≤ bitRev k (g r) ∧ bitRev k (g r) < a + m := by omega
    dsimp only [f]
    rw [dite_eq_left hcond, dite_eq_left hcond, dite_eq_left hrm, dite_eq_left hrm]
    dsimp only [patchLeft]
    rw [dite_eq_left hleft, dite_eq_left hleft]
    congr 2 <;> exact Fin.ext (show bitRev k (g r) - a = bitRev h r by
      rw [hinv_gr, Nat.add_sub_cancel_left])
  have hsub0 : ∑ r ∈ Finset.range (q + 1),
      ((if _ : r < m then y₁ ⟨bitRev h r, bitRev_lt h r⟩ else 0) -
       (if _ : r < m then y₂ ⟨bitRev h r, bitRev_lt h r⟩ else 0)) = 0 := by
    rw [← Finset.sum_congr rfl hterm_g,
      ← Finset.sum_image (f := fun i => f y₁ i - f y₂ i) (fun _ _ _ _ h => hg_inj h),
      Finset.sum_subset hg_sub hzero_out, Finset.sum_sub_distrib, hsum_eq, sub_self]
  rwa [Finset.sum_sub_distrib, sub_eq_zero] at hsub0

/-- Core bit-reversal interleaving injectivity: holding all entries outside the left child of
internal node `(d, j)` fixed to `x₀`, the right-child transcript of any correct cell-probe scheme
uniquely determines all `m = 2 ^ (k - d - 1)` left-child entries `y`. -/
private theorem rightChild_transcript_injective {n k S w d j : ℕ} (hn : 2 ^ k ≤ n)
    (hd : d < k) (hj : j < 2 ^ d)
    (D : IndexedScheme (PrefixSums.Op (ZMod (2 ^ w))) (PrefixSums.Op.Result (ZMod (2 ^ w))) S w)
    (hD : ∀ x : PDInput k w,
      (D.runSeq (pdOps k x)).1 =
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2)
    (x₀ : PDInput k w) :
    let m := 2 ^ (k - d - 1)
    let a := 2 * j * m
    let t₀ := IndexedScheme.segStart (pdSeg k x₀) 0 a
    let m₀ := D.segMem (pdSeg k x₀) 0 D.init a
    Function.Injective fun y : Fin m → ZMod (2 ^ w) =>
      (D.runInterval (t₀ + 2 * m)
        (D.runInterval t₀ m₀ (IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y)) a m)).2
        (IndexedScheme.segBlock (pdSeg k x₀) (a + m) m)).1 := by
  dsimp only
  set h := k - d - 1
  set m := 2 ^ h
  intro y₁ y₂ heq
  dsimp only at heq
  rw [rightChild_transcript_eq_spec hd hj D hD x₀ y₁,
    rightChild_transcript_eq_spec hd hj D hD x₀ y₂] at heq
  have hrev_eq : (fun r : Fin m => y₁ ⟨bitRev h r.val, bitRev_lt h r.val⟩) =
      (fun r : Fin m => y₂ ⟨bitRev h r.val, bitRev_lt h r.val⟩) :=
    eq_of_prefix_sum_eq (prefix_sum_eq_of_rightChild_spec_eq hn hd hj x₀ heq)
  funext ⟨v, hv⟩
  have hval := congrFun hrev_eq ⟨bitRev h v, bitRev_lt h v⟩
  have hfin : (⟨bitRev h (bitRev h v), bitRev_lt h (bitRev h v)⟩ : Fin m) = ⟨v, hv⟩ :=
    Fin.ext (bitRev_involutive hv)
  dsimp only at hval
  rwa [hfin] at hval

/-! ### Deterministic Pătraşcu–Demaine `Ω(log n)` lower bounds -/

/-- Arithmetic counting bound for a single tree node of half-width `m ≥ 1` with `S ≤ 2 ^ (c * w)`
cells and `w ≥ 1`: setting `r = (m - 1) / (c + 1)` gives
`2 * (S * (2 ^ w - 1) + 1) ^ r ≤ (2 ^ w) ^ m`. -/
private theorem two_mul_hamming_le_pow {S c w m : ℕ} (hw : 1 ≤ w) (hm : 1 ≤ m)
    (hS : S ≤ 2 ^ (c * w)) :
    2 * (S * (2 ^ w - 1) + 1) ^ ((m - 1) / (c + 1)) ≤ (2 ^ w) ^ m := by
  set r := (m - 1) / (c + 1)
  have hbase : S * (2 ^ w - 1) + 1 ≤ 2 ^ ((c + 1) * w) := by
    have h1 : 1 ≤ 2 ^ w := Nat.two_pow_pos w
    have h2 : 1 ≤ 2 ^ (c * w) := Nat.two_pow_pos (c * w)
    have hmul := Nat.mul_le_mul_right (2 ^ w - 1) hS
    have hsub : 2 ^ (c * w) * (2 ^ w - 1) + 2 ^ (c * w) = 2 ^ ((c + 1) * w) := by
      rw [Nat.mul_sub_left_distrib, mul_one,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ h1), ← pow_add, Nat.add_mul, one_mul]
    omega
  have hexp_le : 1 + (c + 1) * w * r ≤ w * m := by
    have : w * ((c + 1) * r) ≤ w * (m - 1) := Nat.mul_le_mul_left w (Nat.mul_div_le (m - 1) (c + 1))
    have : w + w * (m - 1) = w * m := by rw [← mul_one_add, Nat.add_sub_of_le hm]
    have : (c + 1) * w * r = w * ((c + 1) * r) := by ring
    omega
  calc 2 * (S * (2 ^ w - 1) + 1) ^ r
      ≤ 2 * (2 ^ ((c + 1) * w)) ^ r := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase r)
    _ = 2 ^ (1 + (c + 1) * w * r) := by rw [← pow_mul, pow_add, pow_one]
    _ ≤ 2 ^ (w * m) := Nat.pow_le_pow_right (by norm_num) hexp_le
    _ = (2 ^ w) ^ m := by rw [pow_mul]

/-- Average information transfer lower bound at a single internal node `(d, j)` (`d < k`,
`j < 2 ^ d`) of the binary tree. -/
private theorem node_card_mul_le_sum_infoTransfer {n k S c w d j : ℕ} (hn : 2 ^ k ≤ n)
    (hw : 1 ≤ w) (hS : S ≤ 2 ^ (c * w)) (hd : d < k) (hj : j < 2 ^ d)
    (D : IndexedScheme (PrefixSums.Op (ZMod (2 ^ w))) (PrefixSums.Op.Result (ZMod (2 ^ w))) S w)
    (hD : ∀ x : PDInput k w,
      (D.runSeq (pdOps k x)).1 =
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2) :
    Fintype.card (PDInput k w) * 2 ^ (k - d - 1) ≤
      2 * (c + 1) * ∑ x : PDInput k w, #(D.nodeInfoTransfer (pdSeg k x) 0 D.init k d j) := by
  set m := 2 ^ (k - d - 1)
  set a := 2 * j * m
  set r := (m - 1) / (c + 1)
  have hm_pos : 1 ≤ m := Nat.two_pow_pos (k - d - 1)
  have h2m : a + m + m ≤ 2 ^ k := node_right_end_le hd hj
  have hcardX : Fintype.card (Fin m → ZMod (2 ^ w)) = (2 ^ w) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hpoint : ∀ x₀ : PDInput k w,
      (2 ^ w) ^ m * m ≤
        2 * (c + 1) * ∑ y : Fin m → ZMod (2 ^ w),
          #(D.nodeInfoTransfer (pdSeg k (patchLeft k d j x₀ y)) 0 D.init k d j) := by
    intro x₀
    have hit := D.card_mul_le_sum_card_infoTransfer
      (IndexedScheme.segStart (pdSeg k x₀) 0 a) (D.segMem (pdSeg k x₀) 0 D.init a)
      (fun y => IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y)) a m)
      (IndexedScheme.segBlock (pdSeg k x₀) (a + m) m) (2 * m)
      (fun y => length_segBlock_pdSeg (patchLeft k d j x₀ y) (by omega))
      (rightChild_transcript_injective hn hd hj D hD x₀)
      (hcardX ▸ two_mul_hamming_le_pow hw hm_pos hS)
    have hcongr (y : Fin m → ZMod (2 ^ w)) :
        D.infoTransfer (IndexedScheme.segStart (pdSeg k x₀) 0 a)
          (D.segMem (pdSeg k x₀) 0 D.init a)
          (IndexedScheme.segBlock (pdSeg k (patchLeft k d j x₀ y)) a m)
          (IndexedScheme.segBlock (pdSeg k x₀) (a + m) m) =
        D.nodeInfoTransfer (pdSeg k (patchLeft k d j x₀ y)) 0 D.init k d j := by
      dsimp only [IndexedScheme.nodeInfoTransfer]
      rw [IndexedScheme.segStart_congr 0 (fun _ hi => pdSeg_patchLeft_of_lt x₀ y hi),
        D.segMem_congr 0 D.init (fun _ hi => pdSeg_patchLeft_of_lt x₀ y hi),
        IndexedScheme.segBlock_congr (fun i _ =>
          pdSeg_patchLeft_of_ge x₀ y (Nat.le_add_right (a + m) i))]
    simp_rw [hcongr] at hit
    rw [hcardX] at hit
    have hm_le : m ≤ (c + 1) * (r + 1) := by
      have : m - 1 < (c + 1) * (r + 1) := by
        simpa only [r, Nat.mul_add, mul_one] using Nat.lt_mul_div_succ (m - 1) (Nat.succ_pos c)
      omega
    calc (2 ^ w) ^ m * m
        ≤ (2 ^ w) ^ m * ((c + 1) * (r + 1)) := Nat.mul_le_mul_left _ hm_le
      _ = (c + 1) * ((2 ^ w) ^ m * (r + 1)) := by ring
      _ ≤ (c + 1) * (2 * ∑ y : Fin m → ZMod (2 ^ w),
            #(D.nodeInfoTransfer (pdSeg k (patchLeft k d j x₀ y)) 0 D.init k d j)) :=
          Nat.mul_le_mul_left _ hit
      _ = _ := by ring
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (PDInput k w)))
    fun x₀ _ => hpoint x₀
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum,
    sum_patchLeft_eq (w := w) hd hj
      (fun x => #(D.nodeInfoTransfer (pdSeg k x) 0 D.init k d j))] at hsum_all
  exact Nat.le_of_mul_le_mul_left
    (by linarith : (2 ^ w) ^ m * (Fintype.card (PDInput k w) * m) ≤ _)
    (pow_pos (Nat.two_pow_pos w) m)

/-- **Pătraşcu–Demaine `Ω(log n)` lower bound (average form)** [PatrascuDemaine2006]:
any deterministic step-indexed cell-probe scheme with `S ≤ 2 ^ (c * w)` cells of `w ≥ 1` bits
implementing `PrefixSums.spec (ZMod (2 ^ w))` from `List.replicate n 0` (`2 ^ k ≤ n`) averages at
least `(2 ^ k * k) / (4 * (c + 1))` probes across the `2 * 2 ^ k`-operation bit-reversal sequence
`pdOps k x`. -/
theorem card_mul_le_sum_seqProbes {n k S c w : ℕ} (hn : 2 ^ k ≤ n) (hw : 1 ≤ w)
    (hS : S ≤ 2 ^ (c * w))
    (D : IndexedScheme (PrefixSums.Op (ZMod (2 ^ w))) (PrefixSums.Op.Result (ZMod (2 ^ w))) S w)
    (hD : ∀ x : PDInput k w,
      (D.runSeq (pdOps k x)).1 =
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2) :
    Fintype.card (PDInput k w) * (2 ^ k * k) ≤
      4 * (c + 1) * ∑ x : PDInput k w, D.seqProbes (pdOps k x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [mul_zero, Nat.zero_le]
  have hlevel : ∀ d ∈ Finset.range k,
      Fintype.card (PDInput k w) * 2 ^ (k - 1) ≤
        2 * (c + 1) * ∑ x : PDInput k w, ∑ j ∈ Finset.range (2 ^ d),
          #(D.nodeInfoTransfer (pdSeg k x) 0 D.init k d j) := by
    intro d hd
    have hd_lt : d < k := Finset.mem_range.mp hd
    have hsum_j := Finset.sum_le_sum (s := Finset.range (2 ^ d)) fun j hj =>
      node_card_mul_le_sum_infoTransfer hn hw hS hd_lt (Finset.mem_range.mp hj) D hD
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
      at hsum_j
    have hpow : 2 ^ d * 2 ^ (k - d - 1) = 2 ^ (k - 1) := by
      rw [← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    calc Fintype.card (PDInput k w) * 2 ^ (k - 1)
        = 2 ^ d * (Fintype.card (PDInput k w) * 2 ^ (k - d - 1)) := by
            rw [← hpow]
            ring
      _ ≤ _ := hsum_j
  have hsum_d := Finset.sum_le_sum hlevel
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
    at hsum_d
  have htree := Finset.sum_le_sum (s := (Finset.univ : Finset (PDInput k w))) fun x _ =>
    D.sum_nodeInfoTransfer_le_seqProbes (pdSeg k x) k
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rw [← pow_succ']
    exact congrArg (2 ^ ·) (by omega)
  calc Fintype.card (PDInput k w) * (2 ^ k * k)
      = Fintype.card (PDInput k w) * (2 * 2 ^ (k - 1) * k) :=
          congrArg (fun t => Fintype.card (PDInput k w) * (t * k)) h2k.symm
    _ = 2 * (k * (Fintype.card (PDInput k w) * 2 ^ (k - 1))) := by ring
    _ ≤ 2 * (2 * (c + 1) * ∑ x : PDInput k w, ∑ d ∈ Finset.range k, ∑ j ∈ Finset.range (2 ^ d),
          #(D.nodeInfoTransfer (pdSeg k x) 0 D.init k d j)) := Nat.mul_le_mul_left 2 hsum_d
    _ = 4 * (c + 1) * ∑ x : PDInput k w, ∑ d ∈ Finset.range k, ∑ j ∈ Finset.range (2 ^ d),
          #(D.nodeInfoTransfer (pdSeg k x) 0 D.init k d j) := by ring
    _ ≤ 4 * (c + 1) * ∑ x : PDInput k w, D.seqProbes (pdOps k x) := Nat.mul_le_mul_left _ htree

/-- **Pătraşcu–Demaine `Ω(log n)` lower bound (worst-case existential form)**
[PatrascuDemaine2006]: some hard input `x : PDInput k w` forces at least
`(2 ^ k * k) / (4 * (c + 1))` total cell probes across `pdOps k x`. -/
theorem exists_le_mul_seqProbes {n k S c w : ℕ} (hn : 2 ^ k ≤ n) (hw : 1 ≤ w)
    (hS : S ≤ 2 ^ (c * w))
    (D : IndexedScheme (PrefixSums.Op (ZMod (2 ^ w))) (PrefixSums.Op.Result (ZMod (2 ^ w))) S w)
    (hD : ∀ x : PDInput k w,
      (D.runSeq (pdOps k x)).1 =
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2) :
    ∃ x : PDInput k w, 2 ^ k * k ≤ 4 * (c + 1) * D.seqProbes (pdOps k x) := by
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_card_mul_le_sum Finset.univ_nonempty
    (f := fun x => 4 * (c + 1) * D.seqProbes (pdOps k x)) (c := 2 ^ k * k) <| by
      rw [Finset.card_univ, ← Finset.mul_sum]
      exact card_mul_le_sum_seqProbes hn hw hS D hD
  exact ⟨x, hx⟩

/-- **Distributional Pătraşcu–Demaine `Ω(log n)` lower bound in `ℝ≥0∞`** for cell-probe Yao
averaging against `pdHardDist k w`. -/
theorem tsum_pdHardDist_seqProbes_ge {n k S c w : ℕ} (hn : 2 ^ k ≤ n) (hw : 1 ≤ w)
    (hS : S ≤ 2 ^ (c * w))
    (D : IndexedScheme (PrefixSums.Op (ZMod (2 ^ w))) (PrefixSums.Op.Result (ZMod (2 ^ w))) S w)
    (hD : ∀ x : PDInput k w,
      (D.runSeq (pdOps k x)).1 =
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2) :
    ((2 ^ k * k : ℕ) : ℝ≥0∞) ≤
      ((4 * (c + 1) : ℕ) : ℝ≥0∞) *
        ∑' ops, pdHardDist k w ops * (D.seqProbes ops : ℝ≥0∞) := by
  rw [pdHardDist, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  have hcard_ne_zero : (Fintype.card (PDInput k w) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := PDInput k w)).ne'
  have hnat : (Fintype.card (PDInput k w) : ℝ≥0∞) * ((2 ^ k * k : ℕ) : ℝ≥0∞) ≤
      ((4 * (c + 1) : ℕ) : ℝ≥0∞) * ∑ x : PDInput k w, (D.seqProbes (pdOps k x) : ℝ≥0∞) := by
    rw [← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (card_mul_le_sum_seqProbes hn hw hS D hD)
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  calc ((2 ^ k * k : ℕ) : ℝ≥0∞)
      = (Fintype.card (PDInput k w) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (PDInput k w) : ℝ≥0∞) * ((2 ^ k * k : ℕ) : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne_zero (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ (Fintype.card (PDInput k w) : ℝ≥0∞)⁻¹ *
          (((4 * (c + 1) : ℕ) : ℝ≥0∞) *
            ∑ x : PDInput k w, (D.seqProbes (pdOps k x) : ℝ≥0∞)) := mul_le_mul_right hnat _
    _ = _ := by rw [mul_left_comm]

/-! ### Amortized cost bounds on `pdOps` -/

private theorem totalCost_pdOps_le {w k tu tq : ℕ}
    (charge : List (ZMod (2 ^ w)) → PrefixSums.Op (ZMod (2 ^ w)) → ℕ)
    (htu : ∀ s pos δ, pos < 2 ^ k → charge s (.add pos δ) ≤ tu)
    (htq : ∀ s len, 1 ≤ len → len ≤ 2 ^ k → charge s (.sum len) ≤ tq)
    (s₀ : List (ZMod (2 ^ w))) (x : PDInput k w) :
    (PrefixSums.spec (ZMod (2 ^ w))).totalCost charge s₀ (pdOps k x) ≤ 2 ^ k * (tu + tq) := by
  have hgen : ∀ m ≤ 2 ^ k,
      (PrefixSums.spec (ZMod (2 ^ w))).totalCost charge s₀
        (IndexedScheme.segBlock (pdSeg k x) 0 m) ≤ m * (tu + tq) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [IndexedScheme.segBlock_append, IndexedScheme.segBlock_one, Nat.zero_add,
        StateTransitionSpec.totalCost_append, Nat.succ_mul]
      have hm_lt : m < 2 ^ k := by omega
      have hpos : bitRev k m < 2 ^ k := bitRev_lt k m
      set s := ((PrefixSums.spec (ZMod (2 ^ w))).run s₀
        (IndexedScheme.segBlock (pdSeg k x) 0 m)).1
      simp only [pdSeg, hm_lt, ↓reduceDIte, StateTransitionSpec.totalCost_cons,
        StateTransitionSpec.totalCost_nil, add_zero]
      have := htu s (bitRev k m) (x ⟨m, hm_lt⟩) hpos
      have := htq ((PrefixSums.spec (ZMod (2 ^ w))).stepFn s
        (.add (bitRev k m) (x ⟨m, hm_lt⟩))).1 (bitRev k m + 1) (by omega) (by omega)
      have := ih (by omega)
      omega
  simpa only [pdOps, IndexedScheme.segBlock_zero_eq_flatMap] using hgen (2 ^ k) le_rfl

private theorem map_charge_pdOps_le {w k tu tq : ℕ}
    (charge : PrefixSums.Op (ZMod (2 ^ w)) → ℕ)
    (htu : ∀ pos δ, pos < 2 ^ k → charge (.add pos δ) ≤ tu)
    (htq : ∀ len, 1 ≤ len → len ≤ 2 ^ k → charge (.sum len) ≤ tq)
    (x : PDInput k w) :
    ((pdOps k x).map charge).sum ≤ 2 ^ k * (tu + tq) := by
  have hgen : ∀ m ≤ 2 ^ k,
      ((IndexedScheme.segBlock (pdSeg k x) 0 m).map charge).sum ≤ m * (tu + tq) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [IndexedScheme.segBlock_append, IndexedScheme.segBlock_one, Nat.zero_add,
        List.map_append, List.sum_append, Nat.succ_mul]
      have hm_lt : m < 2 ^ k := by omega
      have hpos : bitRev k m < 2 ^ k := bitRev_lt k m
      simp only [pdSeg, hm_lt, ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have := htu (bitRev k m) (x ⟨m, hm_lt⟩) hpos
      have := htq (bitRev k m + 1) (by omega) (by omega)
      have := ih (by omega)
      omega
  simpa only [pdOps, IndexedScheme.segBlock_zero_eq_flatMap] using hgen (2 ^ k) le_rfl

/-! ### Deterministic amortized `StateTransitionImpl` lower bounds -/

/-- **Amortized Pătraşcu–Demaine lower bound for certified deterministic cell-probe
implementations** (`DataStructure.CellProbe.StateTransitionImpl`) of
`PrefixSums.spec (ZMod (2 ^ w))`. -/
theorem le_mul_amortized_of_stateTransitionImpl {n k S c w tu tq : ℕ} (hn : 2 ^ k ≤ n)
    (hw : 1 ≤ w) (hS : S ≤ 2 ^ (c * w))
    {P : CellProbe.Scheme (PrefixSums.Op (ZMod (2 ^ w)))
      (PrefixSums.Op.Result (ZMod (2 ^ w))) S w}
    (C : DataStructure.CellProbe.StateTransitionImpl (PrefixSums.spec (ZMod (2 ^ w))) P
      (List.replicate n 0))
    (htu : ∀ s pos δ, pos < 2 ^ k → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ s len, 1 ≤ len → len ≤ 2 ^ k → C.charge s (.sum len) ≤ tq) :
    2 ^ k * k ≤ 4 * (c + 1) * (C.initPotential + 2 ^ k * (tu + tq)) := by
  have hcorr : ∀ x : PDInput k w,
      (P.toIndexed.runSeq (pdOps k x)).1 =
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2 := by
    intro x
    simpa only [CellProbe.Scheme.toIndexed_runSeq] using
      (C.runSeq_ofFn (pdOps k x) (validHistory_prefixSums _ _)).1
  obtain ⟨x, hx⟩ := exists_le_mul_seqProbes hn hw hS P.toIndexed hcorr
  have hprobes : P.toIndexed.seqProbes (pdOps k x) ≤ C.initPotential + 2 ^ k * (tu + tq) := by
    rw [CellProbe.Scheme.toIndexed_seqProbes]
    exact (C.seqProbes_le_ofFn (pdOps k x) (validHistory_prefixSums _ _)).trans
      (Nat.add_le_add_left (totalCost_pdOps_le C.charge htu htq _ x) _)
  exact hx.trans (Nat.mul_le_mul_left _ hprobes)

private theorem cancel_two_pow_of_zero_init {k c tu tq initPot : ℕ} (hinit : initPot = 0)
    (hle : 2 ^ k * k ≤ 4 * (c + 1) * (initPot + 2 ^ k * (tu + tq))) :
    k ≤ 4 * (c + 1) * (tu + tq) := by
  rw [hinit, zero_add] at hle
  have hrearr : 2 ^ k * k ≤ 2 ^ k * (4 * (c + 1) * (tu + tq)) := by
    calc 2 ^ k * k ≤ 4 * (c + 1) * (2 ^ k * (tu + tq)) := hle
      _ = 2 ^ k * (4 * (c + 1) * (tu + tq)) := by ring
  exact Nat.le_of_mul_le_mul_left hrearr (Nat.two_pow_pos k)

/-- **`Ω(log n)` amortized deterministic lower bound** [PatrascuDemaine2006]: any certified
deterministic cell-probe implementation of `PrefixSums.spec (ZMod (2 ^ w))` on an array of length
`n ≥ 1` with `S ≤ 2 ^ (c * w)` cells of `w ≥ 1` bits, zero initial potential, update charge `≤ tu`,
and query charge `≤ tq` satisfies `Nat.log 2 n ≤ 4 * (c + 1) * (tu + tq)` (in particular
`Nat.log 2 n ≤ 8 * (tu + tq)` when `S ≤ 2 ^ w`). -/
theorem log_le_mul_amortized_of_stateTransitionImpl {n S c w tu tq : ℕ} (hn : 1 ≤ n)
    (hw : 1 ≤ w) (hS : S ≤ 2 ^ (c * w))
    {P : CellProbe.Scheme (PrefixSums.Op (ZMod (2 ^ w)))
      (PrefixSums.Op.Result (ZMod (2 ^ w))) S w}
    (C : DataStructure.CellProbe.StateTransitionImpl (PrefixSums.spec (ZMod (2 ^ w))) P
      (List.replicate n 0))
    (hinit : C.initPotential = 0)
    (htu : ∀ s pos δ, pos < n → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ s len, 1 ≤ len → len ≤ n → C.charge s (.sum len) ≤ tq) :
    Nat.log 2 n ≤ 4 * (c + 1) * (tu + tq) := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact cancel_two_pow_of_zero_init hinit
    (le_mul_amortized_of_stateTransitionImpl hpow hw hS C
      (fun s pos δ hp => htu s pos δ (lt_of_lt_of_le hp hpow))
      (fun s len h1 hl => htq s len h1 (hl.trans hpow)))

/-! ### Las Vegas randomized `Ω(log n)` lower bounds via cell-probe Yao averaging -/

private theorem pdHardDist_support_spec {n k w : ℕ} {ops : List (PrefixSums.Op (ZMod (2 ^ w)))}
    (hops : ops ∈ (pdHardDist k w).support) :
    (PrefixSums.spec (ZMod (2 ^ w))).ValidHistory (List.replicate n 0) ops ∧
      ops.length ≤ 2 * 2 ^ k ∧ ∀ o ∈ ops, o ∈ pdOpsAlphabet k w := by
  rw [pdHardDist, PMF.support_map] at hops
  obtain ⟨x, -, rfl⟩ := hops
  exact ⟨validHistory_prefixSums _ _, (length_pdOps k x).le,
    fun _ ho => mem_pdOpsAlphabet_of_mem_pdOps x ho⟩

/-- **Las Vegas randomized Pătraşcu–Demaine `Ω(log n)` lower bound (distributional form)**
[PatrascuDemaine2006] [Yao1977]: any zero-error randomized cell-probe scheme with `S ≤ 2 ^ (c * w)`
cells of `w ≥ 1` bits matching `PrefixSums.spec (ZMod (2 ^ w))` on `pdOps k` incurs expected
probes at least `(2 ^ k * k) / (4 * (c + 1))` over `pdHardDist k w`. -/
theorem le_mul_expectedSeqProbes_of_randomized {n k S c w : ℕ} (hn : 2 ^ k ≤ n) (hw : 1 ≤ w)
    (hS : S ≤ 2 ^ (c * w))
    (P : CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod (2 ^ w)))
      (PrefixSums.Op.Result (ZMod (2 ^ w))) S w)
    (hcorr : ∀ x : PDInput k w, ∀ tr ∈ ((P.runSeq (pdOps k x)).map Prod.fst).support,
      tr = ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2) :
    ((2 ^ k * k : ℕ) : ℝ≥0∞) ≤
      ((4 * (c + 1) : ℕ) : ℝ≥0∞) *
        ∑' ops, pdHardDist k w ops * P.expectedSeqProbes ops := by
  have : ∀ o : PrefixSums.Op (ZMod (2 ^ w)), Inhabited (PrefixSums.Op.Result (ZMod (2 ^ w)) o) :=
    fun o => ⟨(PrefixSums.step (List.replicate n 0) o).2⟩
  obtain ⟨D_det, -, hdet_corr, hdet_le⟩ :=
    P.exists_det_indexedScheme_le_expectedSeqProbes (pdOpsAlphabet k w) (2 * 2 ^ k)
      (Set.range (pdOps k))
      (fun ops hops => by
        obtain ⟨x, rfl⟩ := hops
        exact ⟨(length_pdOps k x).le, fun _ ho => mem_pdOpsAlphabet_of_mem_pdOps x ho⟩)
      (fun ops tr => tr = ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) ops).2)
      (fun ops hops tr htr => by
        obtain ⟨x, rfl⟩ := hops
        exact hcorr x tr htr)
      (pdHardDist k w)
      (fun ops hops => (pdHardDist_support_spec (n := n) hops).2)
  have hD : ∀ x : PDInput k w,
      (D_det.runSeq (pdOps k x)).1 =
        ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2 :=
    fun x => hdet_corr (pdOps k x) ⟨x, rfl⟩
  exact (tsum_pdHardDist_seqProbes_ge hn hw hS D_det hD).trans
    (mul_le_mul_right hdet_le _)

/-- **Las Vegas randomized Pătraşcu–Demaine `Ω(log n)` lower bound (worst-case existential form)**
[PatrascuDemaine2006] [Yao1977]: some hard sequence `pdOps k x` forces expected probes at least
`(2 ^ k * k) / (4 * (c + 1))`. -/
theorem exists_le_mul_expectedSeqProbes_of_randomized {n k S c w : ℕ} (hn : 2 ^ k ≤ n)
    (hw : 1 ≤ w) (hS : S ≤ 2 ^ (c * w))
    (P : CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod (2 ^ w)))
      (PrefixSums.Op.Result (ZMod (2 ^ w))) S w)
    (hcorr : ∀ x : PDInput k w, ∀ tr ∈ ((P.runSeq (pdOps k x)).map Prod.fst).support,
      tr = ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) (pdOps k x)).2) :
    ∃ x : PDInput k w,
      ((2 ^ k * k : ℕ) : ℝ≥0∞) ≤
        ((4 * (c + 1) : ℕ) : ℝ≥0∞) * P.expectedSeqProbes (pdOps k x) := by
  have hdist := le_mul_expectedSeqProbes_of_randomized hn hw hS P hcorr
  rw [pdHardDist, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype] at hdist
  let f : PDInput k w → ℝ≥0∞ := fun x =>
    ((4 * (c + 1) : ℕ) : ℝ≥0∞) * P.expectedSeqProbes (pdOps k x)
  obtain ⟨x₀, -, hx₀_eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  have hx₀ : ∀ x : PDInput k w, f x ≤ f x₀ := fun x =>
    hx₀_eq ▸ Finset.le_sup (f := f) (Finset.mem_univ x)
  refine ⟨x₀, ?_⟩
  calc ((2 ^ k * k : ℕ) : ℝ≥0∞)
      ≤ ((4 * (c + 1) : ℕ) : ℝ≥0∞) *
          ∑ x : PDInput k w,
            Cslib.Probability.PMF.uniformOfFintype (PDInput k w) x *
              P.expectedSeqProbes (pdOps k x) := hdist
    _ = ∑ x : PDInput k w, Cslib.Probability.PMF.uniformOfFintype (PDInput k w) x * f x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [mul_left_comm]
    _ ≤ ∑ x : PDInput k w, Cslib.Probability.PMF.uniformOfFintype (PDInput k w) x * f x₀ :=
          Finset.sum_le_sum fun x _ => mul_le_mul_right (hx₀ x) _
    _ = f x₀ := by
          have hsum1 :
              ∑ x : PDInput k w, Cslib.Probability.PMF.uniformOfFintype (PDInput k w) x = 1 := by
            simpa only [tsum_fintype] using
              (Cslib.Probability.PMF.uniformOfFintype (PDInput k w)).tsum_coe
          rw [← Finset.sum_mul, hsum1, one_mul]

private theorem nat_le_mul_of_pdHardDist_div_le {k c w initPot bound : ℕ}
    (cost : List (PrefixSums.Op (ZMod (2 ^ w))) → ℕ)
    (hbound : ∀ x : PDInput k w, cost (pdOps k x) ≤ bound)
    (htransfer : ((2 ^ k * k : ℕ) : ℝ≥0∞) / ((4 * (c + 1) : ℕ) : ℝ≥0∞) ≤
      (initPot : ℝ≥0∞) + ∑' ops, pdHardDist k w ops * (cost ops : ℝ≥0∞)) :
    2 ^ k * k ≤ 4 * (c + 1) * (initPot + bound) := by
  have hcost_le :
      ∑' ops, pdHardDist k w ops * (cost ops : ℝ≥0∞) ≤ (bound : ℝ≥0∞) := by
    calc ∑' ops, pdHardDist k w ops * (cost ops : ℝ≥0∞)
        ≤ ∑' ops, pdHardDist k w ops * (bound : ℝ≥0∞) := by
          refine tsum_le_tsum fun ops => ?_
          by_cases hops : ops ∈ (pdHardDist k w).support
          · rw [pdHardDist, PMF.support_map] at hops
            obtain ⟨x, -, rfl⟩ := hops
            exact mul_le_mul_right (Nat.cast_le.mpr (hbound x)) _
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hops, zero_mul, zero_mul]
      _ = (bound : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, (pdHardDist k w).tsum_coe, one_mul]
  have henn : ((2 ^ k * k : ℕ) : ℝ≥0∞) / ((4 * (c + 1) : ℕ) : ℝ≥0∞) ≤
      ((initPot + bound : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_add]
    exact htransfer.trans (add_le_add_right hcost_le _)
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    at henn
  rw [mul_comm (((initPot + bound : ℕ) : ℝ≥0∞)), ← Nat.cast_mul] at henn
  exact Nat.cast_le.mp henn

private theorem pdOps_range_spec {n k w : ℕ} {ops : List (PrefixSums.Op (ZMod (2 ^ w)))}
    (hops : ops ∈ Set.range (pdOps k)) :
    (PrefixSums.spec (ZMod (2 ^ w))).ValidHistory (List.replicate n 0) ops ∧
      ops.length ≤ 2 * 2 ^ k ∧ ∀ o ∈ ops, o ∈ pdOpsAlphabet k w := by
  obtain ⟨x, rfl⟩ := hops
  exact ⟨validHistory_prefixSums _ _, (length_pdOps k x).le,
    fun _ ho => mem_pdOpsAlphabet_of_mem_pdOps x ho⟩

private theorem pdHardDist_div_le_tsum {n k S c w : ℕ} (hn : 2 ^ k ≤ n) (hw : 1 ≤ w)
    (hS : S ≤ 2 ^ (c * w))
    (D_det : IndexedScheme (PrefixSums.Op (ZMod (2 ^ w)))
      (PrefixSums.Op.Result (ZMod (2 ^ w))) S w)
    (hdet : ∀ ops ∈ Set.range (pdOps k),
      (D_det.runSeq ops).1 = ((PrefixSums.spec (ZMod (2 ^ w))).run (List.replicate n 0) ops).2) :
    ((2 ^ k * k : ℕ) : ℝ≥0∞) / ((4 * (c + 1) : ℕ) : ℝ≥0∞) ≤
      ∑' ops, pdHardDist k w ops * (D_det.seqProbes ops : ℝ≥0∞) := by
  have hge := tsum_pdHardDist_seqProbes_ge hn hw hS D_det (fun x => hdet (pdOps k x) ⟨x, rfl⟩)
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
  simpa only [mul_comm] using hge

/-- **Las Vegas randomized amortized lower bound for certified
`Randomized.StateTransitionImpl`s** of `PrefixSums.spec (ZMod (2 ^ w))`. -/
theorem le_mul_amortized_of_randomized_stateTransitionImpl {n k S c w tu tq : ℕ}
    (hn : 2 ^ k ≤ n) (hw : 1 ≤ w) (hS : S ≤ 2 ^ (c * w))
    {P : CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod (2 ^ w)))
      (PrefixSums.Op.Result (ZMod (2 ^ w))) S w}
    (C : DataStructure.CellProbe.Randomized.StateTransitionImpl (PrefixSums.spec (ZMod (2 ^ w))) P
      (List.replicate n 0))
    (htu : ∀ s pos δ, pos < 2 ^ k → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ s len, 1 ≤ len → len ≤ 2 ^ k → C.charge s (.sum len) ≤ tq) :
    2 ^ k * k ≤ 4 * (c + 1) * (C.initPotential + 2 ^ k * (tu + tq)) :=
  nat_le_mul_of_pdHardDist_div_le
    (fun ops => (PrefixSums.spec (ZMod (2 ^ w))).totalCost C.charge (List.replicate n 0) ops)
    (fun x => totalCost_pdOps_le C.charge htu htq _ x)
    (C.le_expected_totalCost_of_det_indexedScheme (pdOpsAlphabet k w) (2 * 2 ^ k)
      (Set.range (pdOps k)) (fun _ => pdOps_range_spec) (pdHardDist k w)
      (fun _ => pdHardDist_support_spec) (pdHardDist_div_le_tsum hn hw hS))

/-- **`Ω(log n)` Las Vegas randomized amortized lower bound** [PatrascuDemaine2006] [Yao1977]:
any certified Las Vegas randomized cell-probe implementation of `PrefixSums.spec (ZMod (2 ^ w))`
on an array of length `n ≥ 1` with `S ≤ 2 ^ (c * w)` cells of `w ≥ 1` bits, zero initial potential,
update charge `≤ tu`, and query charge `≤ tq` satisfies
`Nat.log 2 n ≤ 4 * (c + 1) * (tu + tq)`. -/
theorem log_le_mul_amortized_of_randomized_stateTransitionImpl {n S c w tu tq : ℕ} (hn : 1 ≤ n)
    (hw : 1 ≤ w) (hS : S ≤ 2 ^ (c * w))
    {P : CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod (2 ^ w)))
      (PrefixSums.Op.Result (ZMod (2 ^ w))) S w}
    (C : DataStructure.CellProbe.Randomized.StateTransitionImpl (PrefixSums.spec (ZMod (2 ^ w))) P
      (List.replicate n 0))
    (hinit : C.initPotential = 0)
    (htu : ∀ s pos δ, pos < n → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ s len, 1 ≤ len → len ≤ n → C.charge s (.sum len) ≤ tq) :
    Nat.log 2 n ≤ 4 * (c + 1) * (tu + tq) := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact cancel_two_pow_of_zero_init hinit
    (le_mul_amortized_of_randomized_stateTransitionImpl hpow hw hS C
      (fun s pos δ hp => htu s pos δ (lt_of_lt_of_le hp hpow))
      (fun s len h1 hl => htq s len h1 (hl.trans hpow)))

/-- **Las Vegas randomized amortized lower bound for `ObliviousSequenceImpl`s** of
`(PrefixSums.spec (ZMod (2 ^ w))).toObliviousSequenceSpec (List.replicate n 0)`. -/
theorem le_mul_amortized_of_obliviousSequenceImpl {n k S c w tu tq : ℕ}
    (hn : 2 ^ k ≤ n) (hw : 1 ≤ w) (hS : S ≤ 2 ^ (c * w))
    {P : CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod (2 ^ w)))
      (PrefixSums.Op.Result (ZMod (2 ^ w))) S w}
    (C : DataStructure.CellProbe.Randomized.ObliviousSequenceImpl
      ((PrefixSums.spec (ZMod (2 ^ w))).toObliviousSequenceSpec (List.replicate n 0)) P)
    (htu : ∀ pos δ, pos < 2 ^ k → C.charge (.add pos δ) ≤ tu)
    (htq : ∀ len, 1 ≤ len → len ≤ 2 ^ k → C.charge (.sum len) ≤ tq) :
    2 ^ k * k ≤ 4 * (c + 1) * (C.initPotential + 2 ^ k * (tu + tq)) :=
  nat_le_mul_of_pdHardDist_div_le (fun ops => (ops.map C.charge).sum)
    (fun x => map_charge_pdOps_le C.charge htu htq x)
    (C.le_expected_charge_of_det_indexedScheme (pdOpsAlphabet k w) (2 * 2 ^ k)
      (Set.range (pdOps k)) (fun _ => pdOps_range_spec) (pdHardDist k w)
      (fun _ => pdHardDist_support_spec) (pdHardDist_div_le_tsum hn hw hS))

end Cslib.DataStructure.PrefixSums.CellProbe
