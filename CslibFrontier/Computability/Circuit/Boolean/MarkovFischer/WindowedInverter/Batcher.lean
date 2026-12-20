/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter.Primitives
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Circuit.Simps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Batcher odd–even sorting and top-down complement inversion

This module implements Stage 1 (bottom-up monotone Batcher odd–even merge sorting, [Batcher1968])
and Stage 4 (top-down complement-array propagation) of the windowed truncated Markov–Fischer
inverter, using zero `NOT` gates and zero constant gates.

Both stages operate on padded power-of-two arrays of length `2 ^ q`:

1. **All-levels Batcher sorter (`sortLevels`)**: recursively merges sorted sub-blocks of length
   `2 ^ ℓ` into sorted blocks of length `2 ^ (ℓ + 1)` via monotone `(a ∨ b, a ∧ b)` comparators,
   retaining every intermediate level `0, …, m` (`(m + 1) * 2 ^ q` output wires) so Stage 4 can
   invert block weights top-down.
2. **Top-down complement inverter (`topDownInvert`)**: given a shared `false` wire, all sorted
   levels `0, …, m - 1`, and the complement-sorted top level `z_m` (whose blocks hold
   `2 ^ m - blockWeight x m b` leading `true`s), refines down to `z_0`, whose `i`-th entry is
   `decide (0 < 1 - (x i).toNat) = !(x i)`.

## Main definitions

* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.blockWeight`: Hamming weight of the `b`-th
  block of length `2 ^ ℓ` inside a `2 ^ q`-bit string.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.LevelSorted`,
  `CompSorted`: level-`ℓ` descending-sorted and complement-sorted block invariants.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.sortLevels`: `0`-`NOT` all-levels
  Batcher sorting circuit.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.topDownInvert`: `0`-`NOT` top-down
  complement-propagation circuit.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.SortLevelsSpec`,
  `TopDownInvertSpec`: structured specifications for `sortLevels` and `topDownInvert`.

## Main results

* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.sortLevels_spec`: exact gate/binary cost,
  zero `NOT` cost, `∑ ℓ < m, (ℓ + 1)` depth, and `LevelSorted` invariant across all levels `ℓ ≤ m`.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.topDownInvert_spec`: exact gate/binary
  cost, zero `NOT` cost, `∑ ℓ < m, (ℓ + 2)` depth, and `CompSorted` propagation down to level `0`.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.batcher_size_sum_le`,
  `batcher_depth_sum_le`: closed-form `O(q² · 2^q)` binary-gate and `q² + 2q` depth bounds for the
  combined Stage 1 + Stage 4 Batcher network.

## Implementation notes

The odd–even merge network uses the `0`-`NOT` single-bit comparator `maxMin = (a ∨ b, a ∧ b)`
rather than `Cslib.Circuits.Boolean.bitonicSortCircuit`, whose general record comparator introduces
`NOT` gates. Retaining all `q + 1` sorted levels in `sortLevels` avoids recomputing sub-block
sorts during the top-down complement pass.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
-/

public section

namespace Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter

open Cslib.BitString Finset

/-! ### Monotone descending Batcher odd–even merge -/

private def IsDesc {m : ℕ} (x : BitString m) (wt : ℕ) : Prop :=
  ∀ i : Fin m, x i = decide (i.val < wt)

private def oeMergeLayer (m : ℕ) (hm : 2 ≤ m) : Circuit signature (m + m) (2 * m) :=
  let pairs : Circuit signature (m + m) ((m - 1) * 2) :=
    (maxMin.replicate (m - 1)).comp (Circuit.wiring signature fun idx : Fin ((m - 1) * 2) =>
      let ab := finProdFinEquiv.symm idx
      if ab.2.val = 0 then ⟨m + ab.1.val, by omega⟩
      else ⟨ab.1.val + 1, by omega⟩)
  let ends : Circuit signature (m + m) 2 :=
    Circuit.wiring signature ![⟨0, by omega⟩, ⟨m + (m - 1), by omega⟩]
  (Circuit.wiring signature fun j : Fin (2 * m) =>
    if hj0 : j.val = 0 then Fin.castAdd ((m - 1) * 2) 0
    else if hjl : j.val = 2 * m - 1 then Fin.castAdd ((m - 1) * 2) 1
    else
      let i : Fin (m - 1) := ⟨(j.val - 1) / 2, by omega⟩
      let b : Fin 2 := ⟨(j.val - 1) % 2, by omega⟩
      Fin.natAdd 2 (finProdFinEquiv (i, b))).comp (ends.append pairs)

private structure OEMergeLayerSpec (m : ℕ) (hm : 2 ≤ m) (c : Circuit signature (m + m) (2 * m)) :
    Prop where
  size_eq : c.size = 2 * (m - 1)
  binaryCost_eq : c.program.cost binaryCost = 2 * (m - 1)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ 1
  eval_isDesc : ∀ (ev od : BitString m) (E O : ℕ),
    IsDesc ev E → IsDesc od O → E ≤ m → O ≤ E → E ≤ O + 2 →
    IsDesc (c.eval interpretation (Fin.append ev od)) (E + O)

private theorem oeMergeLayer_spec (m : ℕ) (hm : 2 ≤ m) :
    OEMergeLayerSpec m hm (oeMergeLayer m hm) := by
  refine
    { size_eq := by simp [oeMergeLayer, Nat.mul_comm]
      binaryCost_eq := by
        simpa only [oeMergeLayer, circuit_simps, Circuit.cost_program_replicate, cost_maxMin,
          binaryCost_or, binaryCost_and, Nat.zero_add, Nat.add_zero] using Nat.mul_comm (m - 1) 2
      notCost_eq := by
        simp only [oeMergeLayer, circuit_simps, Circuit.cost_program_replicate, cost_maxMin,
          notCost_or, notCost_and, Nat.add_zero, Nat.mul_zero]
      depth_le := by circuit_bound [oeMergeLayer, depth_maxMin]
      eval_isDesc := ?_ }
  intro ev od E O hE hO hEm hOE hEO j
  simp only [oeMergeLayer, circuit_simps]
  split_ifs with h0 hlast
  · change Fin.append ev od (Fin.castAdd m ⟨0, by omega⟩) = _
    rw [Fin.append_left, hE]
    grind
  · change Fin.append ev od (Fin.natAdd m ⟨m - 1, by omega⟩) = _
    rw [Fin.append_right, hO]
    grind
  · rw [Fin.append_right, Circuit.eval_replicate_apply]
    rcases Nat.mod_two_eq_zero_or_one (j.val - 1) with hpar | hpar <;>
      (first
        | rw [show (⟨(j.val - 1) % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hpar, eval_maxMin_zero]
        | rw [show (⟨(j.val - 1) % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hpar, eval_maxMin_one])
    all_goals
      simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply,
        Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      rw [show (⟨m + (j.val - 1) / 2, _⟩ : Fin (m + m)) = Fin.natAdd m ⟨(j.val - 1) / 2, by omega⟩
          from rfl,
        show (⟨(j.val - 1) / 2 + 1, _⟩ : Fin (m + m)) =
          Fin.castAdd m ⟨(j.val - 1) / 2 + 1, by omega⟩
          from rfl,
        Fin.append_right, Fin.append_left, hO, hE]
      grind

private def oeMergeSplit (q : ℕ) :
    Fin (2 ^ q + 2 ^ q + (2 ^ q + 2 ^ q)) → Fin (2 ^ (q + 1) + 2 ^ (q + 1)) :=
  let m := 2 ^ (q + 1)
  have hm : m = 2 * 2 ^ q := by
    dsimp only [m]
    rw [pow_succ, Nat.mul_comm]
  Fin.addCases
    (Fin.addCases (fun i : Fin (2 ^ q) => (⟨2 * i.val, by omega⟩ : Fin (m + m)))
      (fun i => ⟨m + 2 * i.val, by omega⟩))
    (Fin.addCases (fun i : Fin (2 ^ q) => (⟨2 * i.val + 1, by omega⟩ : Fin (m + m)))
      (fun i => ⟨m + (2 * i.val + 1), by omega⟩))

/-- Monotone descending Batcher odd–even merge of two sorted arrays of length `2 ^ q` [Batcher1968].
Uses zero `NOT` gates and zero constant gates. -/
private def oeMerge : (q : ℕ) → Circuit signature (2 ^ q + 2 ^ q) (2 ^ (q + 1))
  | 0 => maxMin
  | q + 1 =>
      let m := 2 ^ (q + 1)
      let hm : 2 ≤ m := by
        have : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
        dsimp [m]
        rw [pow_succ]
        omega
      let split : Circuit signature (m + m) ((2 ^ q + 2 ^ q) + (2 ^ q + 2 ^ q)) :=
        Circuit.wiring signature (oeMergeSplit q)
      have hcast : 2 ^ (q + 1 + 1) = 2 * m := by
        dsimp [m]
        rw [pow_succ, Nat.mul_comm]
      (Circuit.wiring signature (Fin.cast hcast)).comp
        ((oeMergeLayer m hm).comp (((oeMerge q).parallel (oeMerge q)).comp split))

private structure OEMergeSpec (q : ℕ) (c : Circuit signature (2 ^ q + 2 ^ q) (2 ^ (q + 1))) :
    Prop where
  size_eq : c.size = 2 * (q * 2 ^ q + 1)
  binaryCost_eq : c.program.cost binaryCost = 2 * (q * 2 ^ q + 1)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ q + 1
  eval_isDesc : ∀ (a b : BitString (2 ^ q)) (u v : ℕ),
    u ≤ 2 ^ q → v ≤ 2 ^ q → IsDesc a u → IsDesc b v →
    IsDesc (c.eval interpretation (Fin.append a b)) (u + v)

private theorem oeMerge_spec (q : ℕ) : OEMergeSpec q (oeMerge q) := by
  induction q with
  | zero =>
    refine
      { size_eq := by simp [oeMerge]
        binaryCost_eq := by simp [oeMerge]
        notCost_eq := by simp [oeMerge]
        depth_le := by rw [oeMerge, depth_maxMin]
        eval_isDesc := fun a b u v hu hv ha hb j => ?_ }
    have h0 : Fin.append a b (0 : Fin 2) = decide (0 < u) := ha 0
    have h1 : Fin.append a b (1 : Fin 2) = decide (0 < v) := hb 0
    simp only [pow_zero] at hu hv
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [oeMerge, eval_maxMin_zero]
      grind
    · rw [oeMerge, eval_maxMin_one]
      grind
  | succ q ih =>
    have hm2 : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
    have hm : 2 ≤ 2 ^ (q + 1) := by linarith [Nat.one_le_two_pow (n := q)]
    obtain ⟨hs, hb, hn, hd, he⟩ := ih
    obtain ⟨hsL, hbL, hnL, hdL, heL⟩ := oeMergeLayer_spec (2 ^ (q + 1)) hm
    have hsum : (2 * (q * 2 ^ q + 1) + 2 * (q * 2 ^ q + 1)) + 2 * (2 ^ (q + 1) - 1) =
        2 * ((q + 1) * 2 ^ (q + 1) + 1) := by
      nlinarith [show 2 * (2 ^ (q + 1) - 1) + 2 = 2 * 2 ^ (q + 1) by omega]
    refine
      { size_eq := by simpa only [oeMerge, circuit_simps, Circuit.size_parallel, hs, hsL,
          Nat.zero_add, Nat.add_zero] using hsum
        binaryCost_eq := by simpa only [oeMerge, circuit_simps, Circuit.cost_program_parallel,
          hb, hbL, Nat.zero_add, Nat.add_zero] using hsum
        notCost_eq := by simpa only [oeMerge, circuit_simps, Circuit.cost_program_parallel,
          hn, Nat.zero_add, Nat.add_zero] using hnL
        depth_le := by circuit_bound [oeMerge, Circuit.parallel]
        eval_isDesc := ?_ }
    intro a b u v hu hv ha hb j
    have hstr {x : BitString (2 ^ (q + 1))} {w : ℕ} (hx : IsDesc x w) (r : ℕ) (hr : r ≤ 1) :
        IsDesc (fun i : Fin (2 ^ q) => x ⟨2 * i.val + r, by omega⟩) ((w + (1 - r)) / 2) :=
      fun i => (hx ⟨2 * i.val + r, by omega⟩).trans (by grind)
    have hsp (r : ℕ) (hr : r ≤ 1) :
        (Fin.append a b ∘ oeMergeSplit q) ∘
            (if r = 0 then Fin.castAdd (2 ^ q + 2 ^ q) else Fin.natAdd (2 ^ q + 2 ^ q)) =
          Fin.append (fun i : Fin (2 ^ q) => a ⟨2 * i.val + r, by omega⟩)
            (fun i : Fin (2 ^ q) => b ⟨2 * i.val + r, by omega⟩) := by
      funext i
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> cases i using Fin.addCases <;>
        simp only [oeMergeSplit, Function.comp_apply, ↓reduceIte, one_ne_zero,
          Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Nat.add_zero]
      all_goals first
        | exact Fin.append_left a b ⟨_, by omega⟩
        | exact Fin.append_right a b ⟨_, by omega⟩
    simp only [oeMerge, circuit_simps, Circuit.eval_parallel]
    rw [show (Fin.append a b ∘ oeMergeSplit q) ∘ Fin.castAdd (2 ^ q + 2 ^ q) = _ from
        hsp 0 (by omega),
      show (Fin.append a b ∘ oeMergeSplit q) ∘ Fin.natAdd (2 ^ q + 2 ^ q) = _ from hsp 1 le_rfl]
    have hres := heL _ _ ((u + 1) / 2 + (v + 1) / 2) (u / 2 + v / 2)
      (he _ _ _ _ (by omega) (by omega) (hstr ha 0 (by omega)) (hstr hb 0 (by omega)))
      (he _ _ _ _ (by omega) (by omega) (hstr ha 1 le_rfl) (hstr hb 1 le_rfl))
      (by omega) (by omega) (by omega) (Fin.cast (by ring) j)
    grind

/-! ### Block weights and level-by-level Batcher sorting -/

section BlockWeights

variable {q : ℕ}

private theorem pow_split {ℓ : ℕ} (h : ℓ < q) :
    2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1) = 2 ^ q := by
  rw [← pow_add]
  congr 1
  omega

private theorem pow_split_sum {ℓ : ℕ} (h : ℓ < q) :
    2 ^ (q - 1 - ℓ) * (2 ^ ℓ + 2 ^ ℓ) = 2 ^ q := by
  rw [← Nat.two_mul, Nat.mul_comm 2, ← pow_succ]
  exact pow_split h

private theorem mul_pow_succ_add_le {ℓ p : ℕ} (h : ℓ < q) (hp : p < 2 ^ (q - 1 - ℓ)) :
    p * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) ≤ 2 ^ q := by
  have hp1 := (Nat.mul_le_mul_right (2 ^ (ℓ + 1)) hp).trans_eq (pow_split h)
  rwa [Nat.succ_mul] at hp1

private theorem level_slice_lt {m : ℕ} (i : Fin (2 ^ q)) :
    m * 2 ^ q + i.val < (m + 1) * 2 ^ q := by
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left i.isLt _

/-- Hamming weight of the `b`-th aligned block of length `2 ^ ℓ` inside `x : BitString (2 ^ q)`. -/
@[expose] def blockWeight (x : BitString (2 ^ q)) (ℓ b : ℕ) : ℕ :=
  #{k : Fin (2 ^ ℓ) | if h : b * 2 ^ ℓ + k.val < 2 ^ q then x ⟨b * 2 ^ ℓ + k.val, h⟩ else false}

private theorem blockWeight_le (x : BitString (2 ^ q)) (ℓ b : ℕ) :
    blockWeight x ℓ b ≤ 2 ^ ℓ :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- At level `0`, `blockWeight x 0 b` is the single bit `x b` as a natural number. -/
theorem blockWeight_zero (x : BitString (2 ^ q)) (b : Fin (2 ^ q)) :
    blockWeight x 0 b.val = (x b).toNat := by
  unfold blockWeight
  cases hxb : x b <;> simp [hxb]

/-- At the root level `q`, `blockWeight x q 0` is the total Hamming weight of `x`. -/
theorem blockWeight_full (x : BitString (2 ^ q)) :
    blockWeight x q 0 = weight x := by
  unfold blockWeight weight
  congr 1
  ext k
  simp

private theorem blockWeight_succ (x : BitString (2 ^ q)) (ℓ b : ℕ) :
    blockWeight x (ℓ + 1) b = blockWeight x ℓ (2 * b) + blockWeight x ℓ (2 * b + 1) := by
  simp only [blockWeight, Finset.card_filter]
  rw [← Equiv.sum_comp (finCongr (show 2 ^ ℓ + 2 ^ ℓ = 2 ^ (ℓ + 1) by ring)), Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd,
      show b * 2 ^ (ℓ + 1) + k.val = 2 * b * 2 ^ ℓ + k.val by ring]
  · simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      show b * 2 ^ (ℓ + 1) + (2 ^ ℓ + k.val) = (2 * b + 1) * 2 ^ ℓ + k.val by ring]

/-- Invariant asserting that every aligned block of length `2 ^ ℓ` in `y` is sorted in descending
order with the same Hamming weight as the corresponding block of `x`. -/
@[expose] def LevelSorted (x y : BitString (2 ^ q)) (ℓ : ℕ) : Prop :=
  ∀ (b : ℕ) (k : Fin (2 ^ ℓ)) (h : b * 2 ^ ℓ + k.val < 2 ^ q),
    y ⟨b * 2 ^ ℓ + k.val, h⟩ = decide (k.val < blockWeight x ℓ b)

/-- Invariant asserting that every aligned block of length `2 ^ ℓ` in `z` is sorted in descending
order with the complement weight `2 ^ ℓ - blockWeight x ℓ b`. -/
@[expose] def CompSorted (x z : BitString (2 ^ q)) (ℓ : ℕ) : Prop :=
  ∀ (b : ℕ) (k : Fin (2 ^ ℓ)) (h : b * 2 ^ ℓ + k.val < 2 ^ q),
    z ⟨b * 2 ^ ℓ + k.val, h⟩ = decide (k.val < 2 ^ ℓ - blockWeight x ℓ b)

end BlockWeights

private def sortStep (q ℓ : ℕ) (h : ℓ < q) : Circuit signature (2 ^ q) (2 ^ q) :=
  (Circuit.wiring signature (Fin.cast (pow_split h).symm)).comp
    (((oeMerge ℓ).replicate (2 ^ (q - 1 - ℓ))).comp
      (Circuit.wiring signature (Fin.cast (pow_split_sum h))))

private structure SortStepSpec {q ℓ : ℕ} (h : ℓ < q) (c : Circuit signature (2 ^ q) (2 ^ q)) :
    Prop where
  size_eq : c.size = ℓ * 2 ^ q + 2 ^ (q - ℓ)
  binaryCost_eq : c.program.cost binaryCost = ℓ * 2 ^ q + 2 ^ (q - ℓ)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ ℓ + 1
  eval_levelSorted : ∀ x y : BitString (2 ^ q),
    LevelSorted x y ℓ → LevelSorted x (c.eval interpretation y) (ℓ + 1)

private theorem sortStep_spec {q ℓ : ℕ} (h : ℓ < q) :
    SortStepSpec h (sortStep q ℓ h) := by
  have hM := oeMerge_spec ℓ
  have hmul : 2 ^ (q - 1 - ℓ) * (2 * (ℓ * 2 ^ ℓ + 1)) = ℓ * 2 ^ q + 2 ^ (q - ℓ) := by
    have h1 : 2 ^ (q - 1 - ℓ) * 2 = 2 ^ (q - ℓ) :=
      pow_succ 2 (q - 1 - ℓ) ▸ congrArg (2 ^ ·) (by omega)
    rw [show 2 ^ (q - 1 - ℓ) * (2 * (ℓ * 2 ^ ℓ + 1)) =
        ℓ * (2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1)) + 2 ^ (q - 1 - ℓ) * 2 by ring, pow_split h, h1]
  refine
    { size_eq := by simp [sortStep, hM.size_eq, hmul]
      binaryCost_eq := by rw [sortStep, cost_wiring_replicate_wiring, hM.binaryCost_eq, hmul]
      notCost_eq := by rw [sortStep, cost_wiring_replicate_wiring, hM.notCost_eq, Nat.mul_zero]
      depth_le := (depth_wiring_replicate_wiring_le _ _ _).trans hM.depth_le
      eval_levelSorted := ?_ }
  intro x y hy b k hbk
  have hps := pow_split h
  have hb_lt : b < 2 ^ (q - 1 - ℓ) := Nat.lt_of_mul_lt_mul_right (a := 2 ^ (ℓ + 1)) (by omega)
  have hidx : Fin.cast (pow_split h).symm ⟨b * 2 ^ (ℓ + 1) + k.val, hbk⟩ =
      finProdFinEquiv (⟨b, hb_lt⟩, k) :=
    Fin.ext (by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm])
  simp only [sortStep, circuit_simps, hidx, Circuit.eval_replicate_apply]
  have htot : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ hb_lt).trans_eq hps
  have h2pow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
  let aL : BitString (2 ^ ℓ) := fun i => y ⟨(2 * b) * 2 ^ ℓ + i.val, by nlinarith [i.isLt]⟩
  let aR : BitString (2 ^ ℓ) := fun i => y ⟨(2 * b + 1) * 2 ^ ℓ + i.val, by nlinarith [i.isLt]⟩
  have hblk : BitString.block (y ∘ Fin.cast (pow_split_sum h)) ⟨b, hb_lt⟩ =
      Fin.append aL aR := by
    funext i
    cases i using Fin.addCases <;>
      simp only [BitString.block_apply, Function.comp_apply, Fin.append_left, Fin.append_right,
        aL, aR] <;>
      refine congrArg y (Fin.ext ?_)
    all_goals
      simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_castAdd, Fin.val_natAdd]
      ring
  rw [hblk, hM.eval_isDesc aL aR (blockWeight x ℓ (2 * b)) (blockWeight x ℓ (2 * b + 1))
    (blockWeight_le x ℓ (2 * b)) (blockWeight_le x ℓ (2 * b + 1))
    (fun i => hy (2 * b) i _) (fun i => hy (2 * b + 1) i _) k,
    blockWeight_succ x ℓ b]

/-- Outputs all `m + 1` sorted levels `0, …, m` concatenated (`(m + 1) * 2 ^ q` wires). -/
def sortLevels (q : ℕ) : (m : ℕ) → m ≤ q → Circuit signature (2 ^ q) ((m + 1) * 2 ^ q)
  | 0, _ => Circuit.wiring signature (Fin.cast (Nat.one_mul (2 ^ q)))
  | m + 1, hm =>
      let prev := sortLevels q m (by omega)
      let takeLast : Circuit signature ((m + 1) * 2 ^ q) (2 ^ q) :=
        Circuit.wiring signature fun i : Fin (2 ^ q) =>
          ⟨m * 2 ^ q + i.val, level_slice_lt i⟩
      let extend : Circuit signature ((m + 1) * 2 ^ q) ((m + 1) * 2 ^ q + 2 ^ q) :=
        (Circuit.id signature ((m + 1) * 2 ^ q)).append
          ((sortStep q m (by omega)).comp takeLast)
      (Circuit.wiring signature (Fin.cast (Nat.succ_mul (m + 1) (2 ^ q)))).comp (extend.comp prev)

/-- Specification of the all-levels Batcher sorting circuit `sortLevels q m hm`. -/
structure SortLevelsSpec (q m : ℕ) (c : Circuit signature (2 ^ q) ((m + 1) * 2 ^ q)) : Prop where
  /-- Exact gate count summed across merge levels `0, …, m - 1`. -/
  size_eq : c.size = ∑ ℓ ∈ Finset.range m, (ℓ * 2 ^ q + 2 ^ (q - ℓ))
  /-- Exact binary-gate count (all gates are binary). -/
  binaryCost_eq : c.program.cost binaryCost = ∑ ℓ ∈ Finset.range m, (ℓ * 2 ^ q + 2 ^ (q - ℓ))
  /-- Uses zero `NOT` gates. -/
  notCost_eq : c.program.cost notCost = 0
  /-- Depth bound `∑ ℓ < m, (ℓ + 1)`. -/
  depth_le : c.depth ≤ ∑ ℓ ∈ Finset.range m, (ℓ + 1)
  /-- Slice `ℓ` of the output is `LevelSorted` with respect to `x` for every `ℓ ≤ m`. -/
  eval_levelSorted : ∀ (x : BitString (2 ^ q)) (ℓ : ℕ) (hℓ : ℓ ≤ m),
    LevelSorted x (fun i : Fin (2 ^ q) =>
      c.eval interpretation x ⟨ℓ * 2 ^ q + i.val, by
        have : (ℓ + 1) * 2 ^ q ≤ (m + 1) * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        omega⟩) ℓ

/-- Full specification of `sortLevels q m hm`. -/
theorem sortLevels_spec (q m : ℕ) (hm : m ≤ q) :
    SortLevelsSpec q m (sortLevels q m hm) := by
  induction m with
  | zero =>
    refine
      { size_eq := by simp [sortLevels]
        binaryCost_eq := by
          simp only [sortLevels, circuit_simps, Finset.range_zero, Finset.sum_empty]
        notCost_eq := by simp only [sortLevels, circuit_simps]
        depth_le := by simp [sortLevels]
        eval_levelSorted := fun x ℓ hℓ b k hbk => ?_ }
    obtain rfl : ℓ = 0 := by omega
    obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    have hb : b < 2 ^ q := by simpa using hbk
    simp only [sortLevels, circuit_simps, Fin.val_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [blockWeight_zero x ⟨b, hb⟩]
    cases hx : x ⟨b, hb⟩ <;> simp [hx]
  | succ m ih =>
    obtain ⟨hs, hb, hn, hd, he⟩ := ih (by omega)
    obtain ⟨hsS, hbS, hnS, hdS, heS⟩ := sortStep_spec (q := q) (ℓ := m) (by omega)
    refine
      { size_eq := by simp [sortLevels, Circuit.id, hs, hsS, Finset.sum_range_succ]
        binaryCost_eq := by
          simp only [sortLevels, Circuit.id, circuit_simps, hb, hbS, Finset.sum_range_succ,
            Nat.zero_add, Nat.add_zero]
        notCost_eq := by
          simp only [sortLevels, Circuit.id, circuit_simps, hn, hnS, Nat.zero_add]
        depth_le := by
          rw [Finset.sum_range_succ]
          circuit_bound [sortLevels, Circuit.id]
        eval_levelSorted := ?_ }
    intro x ℓ hℓ b k hbk
    simp only [sortLevels, circuit_simps, Circuit.id]
    by_cases hlt : ℓ ≤ m
    · have hidx : ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val) < (m + 1) * 2 ^ q := by
        linarith [Nat.mul_le_mul_right (2 ^ q) hlt]
      rw [show Fin.cast (Nat.succ_mul (m + 1) (2 ^ q)) ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), _⟩ =
            Fin.castAdd (2 ^ q) ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hidx⟩ from rfl,
        Fin.append_left]
      exact he x ℓ hlt b k hbk
    · obtain rfl : ℓ = m + 1 := by omega
      rw [show Fin.cast (Nat.succ_mul (m + 1) (2 ^ q))
          ⟨(m + 1) * 2 ^ q + (b * 2 ^ (m + 1) + k.val), _⟩ =
            Fin.natAdd ((m + 1) * 2 ^ q) ⟨b * 2 ^ (m + 1) + k.val, hbk⟩ from rfl,
        Fin.append_right]
      exact heS x _ (he x m le_rfl) b k hbk

/-! ### Top-down complement propagation -/

private theorem shift_lt_pow_add_two {ℓ : ℕ} (i : Fin (2 ^ ℓ)) :
    2 ^ ℓ + i.val < 2 ^ (ℓ + 1 + 1) := by
  rw [pow_succ, pow_succ]
  omega

private def downStepCell (ℓ : ℕ) :
    Circuit signature (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)) (2 ^ ℓ + 2 ^ ℓ) :=
  let h := 2 ^ ℓ
  let mergeFrom (isRight : Bool) :
      Circuit signature (1 + (h + h) + 2 ^ (ℓ + 1)) h :=
    let feed : Circuit signature (1 + (h + h) + 2 ^ (ℓ + 1)) (2 ^ (ℓ + 1) + 2 ^ (ℓ + 1)) :=
      Circuit.wiring signature (Fin.addCases
        (fun i : Fin (2 ^ (ℓ + 1)) =>
          if hi : i.val < h then
            if isRight then ⟨1 + h + i.val, by omega⟩ else ⟨1 + i.val, by omega⟩
          else ⟨0, by omega⟩)
        (fun i : Fin (2 ^ (ℓ + 1)) => ⟨1 + (h + h) + i.val, by omega⟩))
    (Circuit.wiring signature fun i : Fin h =>
      ⟨h + i.val, shift_lt_pow_add_two i⟩).comp ((oeMerge (ℓ + 1)).comp feed)
  (mergeFrom true).append (mergeFrom false)

private structure DownStepCellSpec (ℓ : ℕ)
    (c : Circuit signature (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)) (2 ^ ℓ + 2 ^ ℓ)) : Prop where
  size_eq : c.size = 4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1)
  binaryCost_eq : c.program.cost binaryCost = 4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ ℓ + 2
  eval_side : ∀ (inp : BitString (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1))) (a b : ℕ),
    inp 0 = false → a ≤ 2 ^ ℓ → b ≤ 2 ^ ℓ →
    (∀ i : Fin (2 ^ ℓ), inp ⟨1 + i.val, by omega⟩ = decide (i.val < a)) →
    (∀ i : Fin (2 ^ ℓ), inp ⟨1 + 2 ^ ℓ + i.val, by omega⟩ = decide (i.val < b)) →
    (∀ i : Fin (2 ^ (ℓ + 1)),
      inp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + i.val, by omega⟩ = decide (i.val < 2 ^ (ℓ + 1) - (a + b))) →
    ∀ (r : ℕ) (hr : r ≤ 1) (i : Fin (2 ^ ℓ)),
      c.eval interpretation inp ⟨r * 2 ^ ℓ + i.val, by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl <;> omega⟩ =
        decide (i.val < 2 ^ ℓ - if r = 0 then a else b)

private theorem downStepCell_spec (ℓ : ℕ) : DownStepCellSpec ℓ (downStepCell ℓ) := by
  obtain ⟨hs, hb, hn, hd, he⟩ := oeMerge_spec (ℓ + 1)
  refine
    { size_eq := by
        simp only [downStepCell, circuit_simps, hs]
        omega
      binaryCost_eq := by
        simp only [downStepCell, circuit_simps, hb, Nat.zero_add, Nat.add_zero]
        omega
      notCost_eq := by simp only [downStepCell, circuit_simps, hn, Nat.zero_add]
      depth_le := by circuit_bound [downStepCell]
      eval_side := ?_ }
  intro inp a b hz ha hb hL hR hZ r hr i
  have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
  have hbranch (f : Fin (2 ^ (ℓ + 1)) → Fin (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)))
      (w : ℕ) (hw : w ≤ 2 ^ ℓ) (hf : IsDesc (inp ∘ f) w) :
      (oeMerge (ℓ + 1)).eval interpretation
        (inp ∘ Fin.addCases f
          (fun k : Fin (2 ^ (ℓ + 1)) => ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩))
        ⟨2 ^ ℓ + i.val, shift_lt_pow_add_two i⟩ = decide (i.val < 2 ^ ℓ - (a + b - w)) := by
    have hfeed : inp ∘ Fin.addCases f
          (fun k : Fin (2 ^ (ℓ + 1)) => ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩) =
        Fin.append (inp ∘ f)
          (fun k : Fin (2 ^ (ℓ + 1)) => inp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩) := by
      funext k
      cases k using Fin.addCases <;>
        simp only [Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
          Fin.append_right]
    rw [hfeed, he _ _ w (2 ^ (ℓ + 1) - (a + b)) (by omega) (Nat.sub_le _ _) hf hZ]
    grind
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · rw [show (⟨0 * 2 ^ ℓ + i.val, _⟩ : Fin (2 ^ ℓ + 2 ^ ℓ)) = Fin.castAdd (2 ^ ℓ) i
      from Fin.ext (by simp)]
    simp only [downStepCell, circuit_simps, ↓reduceIte]
    simpa [Nat.add_sub_cancel] using hbranch _ b hb fun k => by
      dsimp only [Function.comp_apply]
      split_ifs with hk
      · exact hR ⟨k.val, hk⟩
      · rw [hz]
        grind
  · rw [show (⟨1 * 2 ^ ℓ + i.val, _⟩ : Fin (2 ^ ℓ + 2 ^ ℓ)) = Fin.natAdd (2 ^ ℓ) i
      from Fin.ext (by simp [Nat.add_comm])]
    simp only [downStepCell, circuit_simps, one_ne_zero, ↓reduceIte]
    simpa [Nat.add_sub_cancel_left] using hbranch _ a ha fun k => by
      dsimp only [Function.comp_apply]
      split_ifs with hk
      · exact hL ⟨k.val, hk⟩
      · rw [hz]
        grind

private def downStepCellInput {q ℓ : ℕ} (h : ℓ < q) (inp : BitString (1 + 2 ^ q + 2 ^ q))
    {p : ℕ} (hp : p < 2 ^ (q - 1 - ℓ)) : BitString (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)) :=
  have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
  have hp_le := mul_pow_succ_add_le h hp
  fun j =>
    if hj0 : j.val = 0 then inp ⟨0, by omega⟩
    else if hjl : j.val < 1 + (2 ^ ℓ + 2 ^ ℓ) then
      inp ⟨1 + p * 2 ^ (ℓ + 1) + (j.val - 1), by omega⟩
    else
      inp ⟨1 + 2 ^ q + p * 2 ^ (ℓ + 1) + (j.val - (1 + (2 ^ ℓ + 2 ^ ℓ))), by omega⟩

private def downStep (q ℓ : ℕ) (h : ℓ < q) :
    Circuit signature (1 + 2 ^ q + 2 ^ q) (2 ^ q) :=
  let r := 2 ^ (q - 1 - ℓ)
  let hps := pow_split h
  let wCell := 1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)
  let gather : Circuit signature (1 + 2 ^ q + 2 ^ q) (r * wCell) :=
    Circuit.wiring signature fun idx : Fin (r * wCell) =>
      let ab := finProdFinEquiv.symm idx
      let b := ab.1.val
      let pos := ab.2.val
      if hpos0 : pos = 0 then ⟨0, by omega⟩
      else if hposl : pos < 1 + (2 ^ ℓ + 2 ^ ℓ) then
        ⟨1 + b * 2 ^ (ℓ + 1) + (pos - 1), by
          have : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ ab.1.isLt).trans_eq hps
          have : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
          have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
          omega⟩
      else
        ⟨1 + 2 ^ q + b * 2 ^ (ℓ + 1) + (pos - (1 + (2 ^ ℓ + 2 ^ ℓ))), by
          have : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ ab.1.isLt).trans_eq hps
          have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
          have : pos < wCell := ab.2.isLt
          dsimp [wCell] at this
          omega⟩
  (Circuit.wiring signature (Fin.cast (pow_split_sum h).symm)).comp
    (((downStepCell ℓ).replicate r).comp gather)

private theorem downStep_cell_index {q ℓ : ℕ} (h : ℓ < q) (inp : BitString (1 + 2 ^ q + 2 ^ q))
    {p : ℕ} (hp : p < 2 ^ (q - 1 - ℓ)) (pos : Fin (2 ^ ℓ + 2 ^ ℓ)) :
    (downStep q ℓ h).eval interpretation inp ⟨p * (2 ^ ℓ + 2 ^ ℓ) + pos.val, by
      have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
      have := mul_pow_succ_add_le h hp
      nlinarith [pos.isLt]⟩ =
        (downStepCell ℓ).eval interpretation (downStepCellInput h inp hp) pos := by
  have hc : Fin.cast (pow_split_sum h).symm ⟨p * (2 ^ ℓ + 2 ^ ℓ) + pos.val, by
      have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
      have := mul_pow_succ_add_le h hp
      nlinarith [pos.isLt]⟩ = finProdFinEquiv (⟨p, hp⟩, pos) :=
    Fin.ext (by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm])
  simp only [downStep, circuit_simps, hc, Circuit.eval_replicate_apply]
  congr 1
  funext j
  simp only [downStepCellInput, BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply]
  split_ifs <;> rfl

private theorem downStep_eval {q ℓ : ℕ} (h : ℓ < q) (x lvl z : BitString (2 ^ q))
    (hlvl : LevelSorted x lvl ℓ) (hz : CompSorted x z (ℓ + 1)) :
    CompSorted x ((downStep q ℓ h).eval interpretation
      (Fin.append (Fin.append (fun _ => false) lvl) z)) ℓ := by
  intro b k hbk
  have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
  set p := b / 2
  set r := b % 2
  have hp : p < 2 ^ (q - 1 - ℓ) :=
    Nat.lt_of_mul_lt_mul_right (a := 2 ^ (ℓ + 1)) (by
      have := Nat.mul_le_mul_right (2 ^ ℓ) (show 2 * p ≤ b by omega)
      have : p * 2 ^ (ℓ + 1) = 2 * p * 2 ^ ℓ := (congrArg (p * ·) h2).trans (by ring)
      linarith [pow_split h])
  have hp_le := mul_pow_succ_add_le h hp
  let inp : BitString (1 + 2 ^ q + 2 ^ q) := Fin.append (Fin.append (fun _ => false) lvl) z
  let cellInp := downStepCellInput h inp hp
  have hcell0 : cellInp 0 = false := by
    simp only [cellInp, downStepCellInput, Fin.val_zero, ↓reduceDIte]
    exact Fin.append_left _ z (Fin.castAdd (2 ^ q) 0)
  have hlvl_side (s : ℕ) (hs : s ≤ 1) (i : Fin (2 ^ ℓ)) :
      cellInp ⟨1 + s * 2 ^ ℓ + i.val, by
        have := Nat.mul_le_mul_right (2 ^ ℓ) hs
        omega⟩ =
        decide (i.val < blockWeight x ℓ (2 * p + s)) := by
    have hs2 : s * 2 ^ ℓ ≤ 2 ^ ℓ := by simpa using Nat.mul_le_mul_right (2 ^ ℓ) hs
    have hlt : (2 * p + s) * 2 ^ ℓ + i.val < 2 ^ q := by nlinarith [i.isLt]
    simp only [cellInp, downStepCellInput]
    rw [dite_eq_right (by omega), dite_eq_left (by omega),
      show (⟨1 + p * 2 ^ (ℓ + 1) + (1 + s * 2 ^ ℓ + i.val - 1), _⟩ : Fin (1 + 2 ^ q + 2 ^ q)) =
          Fin.castAdd (2 ^ q) (Fin.natAdd 1 ⟨(2 * p + s) * 2 ^ ℓ + i.val, hlt⟩)
        from Fin.ext (by
          simp only [Fin.val_castAdd, Fin.val_natAdd, h2]
          rw [Nat.add_assoc 1 (s * 2 ^ ℓ) i.val, Nat.add_sub_cancel_left]
          ring)]
    simp only [inp, Fin.append_left, Fin.append_right]
    exact hlvl (2 * p + s) i hlt
  have hcellZ (i : Fin (2 ^ (ℓ + 1))) :
      cellInp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + i.val, by omega⟩ =
        decide (i.val < 2 ^ (ℓ + 1) - (blockWeight x ℓ (2 * p) + blockWeight x ℓ (2 * p + 1))) := by
    simp only [cellInp, downStepCellInput]
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
      show (⟨1 + 2 ^ q + p * 2 ^ (ℓ + 1) +
        (1 + (2 ^ ℓ + 2 ^ ℓ) + i.val - (1 + (2 ^ ℓ + 2 ^ ℓ))), _⟩ :
          Fin (1 + 2 ^ q + 2 ^ q)) = Fin.natAdd (1 + 2 ^ q) ⟨p * 2 ^ (ℓ + 1) + i.val, by omega⟩
        from Fin.ext (by
          simp only [Fin.val_natAdd]
          omega)]
    simp only [inp, Fin.append_right, hz p i (by omega), blockWeight_succ x ℓ p]
  have hr_le : r ≤ 1 := by omega
  have hr2 : r * 2 ^ ℓ ≤ 2 ^ ℓ := by simpa using Nat.mul_le_mul_right (2 ^ ℓ) hr_le
  have hval : b * 2 ^ ℓ + k.val = p * (2 ^ ℓ + 2 ^ ℓ) + (r * 2 ^ ℓ + k.val) := by
    rw [show b = 2 * p + r by omega]
    ring
  rw [show (⟨b * 2 ^ ℓ + k.val, hbk⟩ : Fin (2 ^ q)) =
        ⟨p * (2 ^ ℓ + 2 ^ ℓ) + (⟨r * 2 ^ ℓ + k.val, by omega⟩ : Fin (2 ^ ℓ + 2 ^ ℓ)).val,
          hval ▸ hbk⟩ from Fin.ext hval,
    downStep_cell_index h inp hp ⟨r * 2 ^ ℓ + k.val, by omega⟩,
    (downStepCell_spec ℓ).eval_side cellInp (blockWeight x ℓ (2 * p)) (blockWeight x ℓ (2 * p + 1))
      hcell0 (blockWeight_le x ℓ _) (blockWeight_le x ℓ _)
      (fun i => by simpa using hlvl_side 0 (by omega) i)
      (fun i => by simpa using hlvl_side 1 le_rfl i) hcellZ r hr_le k]
  congr 2
  split_ifs <;> grind

private structure DownStepSpec {q ℓ : ℕ} (h : ℓ < q)
    (c : Circuit signature (1 + 2 ^ q + 2 ^ q) (2 ^ q)) : Prop where
  size_eq : c.size = 4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ)
  binaryCost_eq : c.program.cost binaryCost = 4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ ℓ + 2
  eval_compSorted : ∀ (x lvl z : BitString (2 ^ q)),
    LevelSorted x lvl ℓ → CompSorted x z (ℓ + 1) →
    CompSorted x (c.eval interpretation (Fin.append (Fin.append (fun _ => false) lvl) z)) ℓ

private theorem downStep_spec {q ℓ : ℕ} (h : ℓ < q) :
    DownStepSpec h (downStep q ℓ h) := by
  have hCell := downStepCell_spec ℓ
  have hmul : 2 ^ (q - 1 - ℓ) * (4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1)) =
      4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ) := by
    have h1 : 2 ^ (q - 1 - ℓ) * 2 = 2 ^ (q - ℓ) :=
      pow_succ 2 (q - 1 - ℓ) ▸ congrArg (2 ^ ·) (by omega)
    rw [show 2 ^ (q - 1 - ℓ) * (4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1)) =
        4 * (ℓ + 1) * (2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1)) + 2 * (2 ^ (q - 1 - ℓ) * 2) by ring,
      pow_split h, h1]
  exact
    { size_eq := by simp [downStep, hCell.size_eq, hmul]
      binaryCost_eq := by rw [downStep, cost_wiring_replicate_wiring, hCell.binaryCost_eq, hmul]
      notCost_eq := by rw [downStep, cost_wiring_replicate_wiring, hCell.notCost_eq, Nat.mul_zero]
      depth_le := (depth_wiring_replicate_wiring_le _ _ _).trans hCell.depth_le
      eval_compSorted := downStep_eval h }

/-- Top-down single-slice inversion reading `(zero, levels_{0..m-1}, z_m)` and outputting `z_0`. -/
def topDownInvert (q : ℕ) : (m : ℕ) → m ≤ q →
    Circuit signature (1 + m * 2 ^ q + 2 ^ q) (2 ^ q)
  | 0, _ => Circuit.wiring signature fun i => Fin.natAdd (1 + 0 * 2 ^ q) i
  | m + 1, hm =>
      let keep : Circuit signature (1 + (m + 1) * 2 ^ q + 2 ^ q) (1 + m * 2 ^ q) :=
        Circuit.wiring signature fun i : Fin (1 + m * 2 ^ q) =>
          ⟨i.val, lt_of_lt_of_le i.isLt (by
            rw [Nat.succ_mul]
            exact (Nat.add_le_add_left (Nat.le_add_right _ _) 1).trans (Nat.le_add_right _ _))⟩
      let feedStep : Circuit signature (1 + (m + 1) * 2 ^ q + 2 ^ q) (1 + 2 ^ q + 2 ^ q) :=
        Circuit.wiring signature (Fin.addCases
          (Fin.addCases
            (fun _ => ⟨0, by positivity⟩)
            (fun i => ⟨1 + m * 2 ^ q + i.val, by
              have := level_slice_lt (m := m) i
              omega⟩))
          (fun i => ⟨1 + (m + 1) * 2 ^ q + i.val, by omega⟩))
      (topDownInvert q m (by omega)).comp
        (keep.append ((downStep q m (by omega)).comp feedStep))

/-- Specification of the top-down complement-propagation circuit `topDownInvert q m hm`. -/
structure TopDownInvertSpec (q m : ℕ)
    (c : Circuit signature (1 + m * 2 ^ q + 2 ^ q) (2 ^ q)) : Prop where
  /-- Exact gate count summed across levels `0, …, m - 1`. -/
  size_eq : c.size = ∑ ℓ ∈ Finset.range m, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ))
  /-- Exact binary-gate count (all gates are binary). -/
  binaryCost_eq : c.program.cost binaryCost =
    ∑ ℓ ∈ Finset.range m, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ))
  /-- Uses zero `NOT` gates. -/
  notCost_eq : c.program.cost notCost = 0
  /-- Depth bound `∑ ℓ < m, (ℓ + 2)`. -/
  depth_le : c.depth ≤ ∑ ℓ ∈ Finset.range m, (ℓ + 2)
  /-- Propagates `CompSorted` from level `m` down to level `0` given sorted levels `0, …, m - 1`. -/
  eval_compSorted : ∀ (x : BitString (2 ^ q)) (inp : BitString (1 + m * 2 ^ q + 2 ^ q)),
    inp ⟨0, by positivity⟩ = false →
    (∀ (ℓ : ℕ) (hℓ : ℓ < m),
      LevelSorted x (fun i : Fin (2 ^ q) => inp ⟨1 + ℓ * 2 ^ q + i.val, by
        have := Nat.mul_le_mul_right (2 ^ q) hℓ
        rw [Nat.succ_mul] at this
        omega⟩) ℓ) →
    CompSorted x (fun i : Fin (2 ^ q) => inp ⟨1 + m * 2 ^ q + i.val, by omega⟩) m →
    CompSorted x (c.eval interpretation inp) 0

/-- Full specification of `topDownInvert q m hm`. -/
theorem topDownInvert_spec (q m : ℕ) (hm : m ≤ q) :
    TopDownInvertSpec q m (topDownInvert q m hm) := by
  induction m with
  | zero =>
    refine
      { size_eq := by simp [topDownInvert]
        binaryCost_eq := by
          simp only [topDownInvert, circuit_simps, Finset.range_zero, Finset.sum_empty]
        notCost_eq := by simp only [topDownInvert, circuit_simps]
        depth_le := by simp [topDownInvert]
        eval_compSorted := fun x inp _ _ hz => hz }
  | succ m ih =>
    obtain ⟨hs, hb, hn, hd, he⟩ := ih (by omega)
    obtain ⟨hsS, hbS, hnS, hdS, heS⟩ := downStep_spec (q := q) (ℓ := m) (by omega)
    refine
      { size_eq := by simp [topDownInvert, hs, hsS, Finset.sum_range_succ, Nat.add_comm]
        binaryCost_eq := by
          simp only [topDownInvert, circuit_simps, hb, hbS, Finset.sum_range_succ, Nat.zero_add,
            Nat.add_comm]
        notCost_eq := by
          simp only [topDownInvert, circuit_simps, hn, hnS, Nat.zero_add]
        depth_le := by
          rw [Finset.sum_range_succ]
          circuit_bound [topDownInvert]
        eval_compSorted := ?_ }
    intro x inp hz hlvls hzm
    simp only [topDownInvert, Circuit.eval_comp]
    apply he x
    · rw [Circuit.eval_append]
      exact (Fin.append_left _ _ ⟨0, by positivity⟩).trans hz
    · intro ℓ hℓ b k hbk
      have hlt : 1 + ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val) < 1 + m * 2 ^ q := by
        linarith [Nat.mul_le_mul_right (2 ^ q) hℓ]
      dsimp only
      rw [Circuit.eval_append]
      exact (Fin.append_left _ _ ⟨1 + ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hlt⟩).trans
        (hlvls ℓ (by omega) b k hbk)
    · intro b k hbk
      dsimp only
      rw [Circuit.eval_append,
        show (⟨1 + m * 2 ^ q + (b * 2 ^ m + k.val), _⟩ : Fin (1 + m * 2 ^ q + 2 ^ q)) =
          Fin.natAdd (1 + m * 2 ^ q) ⟨b * 2 ^ m + k.val, hbk⟩ from rfl,
        Fin.append_right, Circuit.eval_comp, Circuit.eval_wiring]
      have hz0 : inp 0 = false := hz
      convert heS x _ _ (hlvls m (Nat.lt_succ_self m)) hzm b k hbk using 2
      funext i
      cases i using Fin.addCases with
      | left i => cases i using Fin.addCases <;> simp [hz0]
      | right _ => simp

/-! ### Arithmetic bounds for the Batcher stages -/

section ArithmeticBounds

variable (q : ℕ)

/-- Combined binary-gate bound for `sortLevels q q` and `topDownInvert q q`. -/
theorem batcher_size_sum_le :
    (∑ ℓ ∈ Finset.range q, (ℓ * 2 ^ q + 2 ^ (q - ℓ))) +
      (∑ ℓ ∈ Finset.range q, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ))) ≤
    (5 * 2 ^ q * q ^ 2 + 3 * 2 ^ q * q) / 2 + 6 * 2 ^ q := by
  have hpow : ∑ ℓ ∈ Finset.range q, 2 ^ (q - ℓ) + 2 = 2 * 2 ^ q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, pow_succ]
      rw [show ∑ ℓ ∈ Finset.range q, 2 ^ (q + 1 - ℓ) = 2 * ∑ ℓ ∈ Finset.range q, 2 ^ (q - ℓ) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ hℓ => by
          rw [Nat.succ_sub (Finset.mem_range.mp hℓ).le, pow_succ, Nat.mul_comm]]
      omega
  have hlin : 2 * ∑ ℓ ∈ Finset.range q, (5 * ℓ + 4) = 5 * q ^ 2 + 3 * q := by
    clear hpow
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ]
      linarith
  have hsum : (∑ ℓ ∈ Finset.range q, (ℓ * 2 ^ q + 2 ^ (q - ℓ))) +
      (∑ ℓ ∈ Finset.range q, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ))) =
      (∑ ℓ ∈ Finset.range q, (5 * ℓ + 4)) * 2 ^ q + 3 * ∑ ℓ ∈ Finset.range q, 2 ^ (q - ℓ) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : 2 * ((∑ ℓ ∈ Finset.range q, (5 * ℓ + 4)) * 2 ^ q) =
      5 * 2 ^ q * q ^ 2 + 3 * 2 ^ q * q :=
    (mul_assoc _ _ _).symm.trans ((congrArg (· * 2 ^ q) hlin).trans (by ring))
  rw [hsum]
  omega

/-- Combined depth sum for `sortLevels q q` and `topDownInvert q q`. -/
theorem batcher_depth_sum_le :
    (∑ ℓ ∈ Finset.range q, (ℓ + 1)) + (∑ ℓ ∈ Finset.range q, (ℓ + 2)) = q ^ 2 + 2 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

end ArithmeticBounds

end Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter
