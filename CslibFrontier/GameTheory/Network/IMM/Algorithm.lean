/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseReachability
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# IMM on a single tape of reverse reachable sets

In [TangShiXiao2015], Algorithms 1–3, pp. 1542–1545, each probe uses a prefix of
the same sequence. This module gives the random-tape semantics. A probe is indexed
by `i` starting at one. Both sampling loops continue at equality, hence the strict
rounding up even at integer targets. The last probe is retained in its entirety.

`Schedule.required` is the requested prefix length at a probe and lower bound.
`Schedule.length_le` bounds this length at the stopping time by the tape capacity.
`Schedule.card_seeds` counts the distinct selected candidates even on a shorter tape.
These bounds are independent of the sample law.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Cslib.Algorithms.Lean.Submodular Finset

/-- Parameters of Algorithm 2 in units of the number of vertices. -/
structure Schedule where
  /-- Relative slack ε′ in the probe test. -/
  d : ℝ
  /-- λ′ divided by the number of vertices. -/
  pilot : ℝ
  /-- λ* divided by the number of vertices. -/
  target : ℝ

/-- Last possible iteration of the doubling loop. -/
@[expose] def rounds (n : ℕ) : ℕ := Nat.log 2 n - 1

variable (P : Schedule)

/-- Number of records at probe `i`. Index zero is reserved for the empty prefix. -/
@[expose] noncomputable def Schedule.probe (i : ℕ) : ℕ :=
  if i = 0 then 0 else ⌊P.pilot * 2 ^ i⌋₊ + 1

/-- The last probe is retained even if its size already exceeds the final target.
An integer target requires one additional record. -/
@[expose] noncomputable def Schedule.required (i : ℕ) (lower : ℝ) : ℕ :=
  max (P.probe i) (⌊P.target / lower⌋₊ + 1)

/-- The strict stopping rule covers the target even when the estimate is exact. -/
theorem Schedule.target_lt_required_mul (i : ℕ) {l : ℝ} (hl : 0 < l) :
    P.target < P.required i l * l := by
  apply (div_lt_iff₀ hl).mp
  refine (Nat.lt_floor_add_one _).trans_le ?_
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  exact Nat.cast_le.mpr (le_max_right _ _)

/-- Tape capacity, independent of the samples. The initial lower bound is one vertex. -/
@[expose] noncomputable def Schedule.horizon (n : ℕ) : ℕ :=
  P.required (rounds n) (1 / n)

variable {V : Type*} [DecidableEq V] {N : ℕ} (xs : List V) (k : ℕ)
  (ω : Fin N → Finset V)

/-- The candidate lower bound divided by `n`. Out-of-tape probes are unreachable
on the prescribed tape. -/
@[expose] noncomputable def Schedule.estimate (i : ℕ) : ℝ :=
  if h : P.probe i ≤ N then
    let samples := Fin.take (P.probe i) h ω
    let seeds := submodularGreedy (rrCoverage samples) xs k
    rrCoverage samples seeds / ((1 + P.d) * P.probe i)
  else 0

variable [Fintype V]

/-- First successful probe, or the final iteration if none passes. The sentinel
also gives zero iterations on graphs with fewer than four vertices. -/
@[expose] noncomputable def Schedule.stop : ℕ :=
  let J := rounds (Fintype.card V)
  let tests := (Icc 1 J).filter fun i => 1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i
  (insert J tests).min' (insert_nonempty _ _)

/-- Line 11 of Algorithm 2 uses the real-valued estimate. If no test passes,
the normalized lower bound stays at `1/n`. -/
@[expose] noncomputable def Schedule.lower : ℝ :=
  let i := P.stop xs k ω
  if 0 < i ∧ 1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i then P.estimate xs k ω i
  else 1 / (Fintype.card V : ℝ)

/-- Sampling never truncates the current tape, even when the final target is smaller. -/
@[expose] noncomputable def Schedule.length : ℕ :=
  P.required (P.stop xs k ω) (P.lower xs k ω)

theorem Schedule.probe_pos {i : ℕ} (hi : 0 < i) : 0 < P.probe i := by
  rw [probe, ite_eq_right hi.ne']
  exact Nat.succ_pos _

/-- The sampling loop draws through equality at a probe, including integer targets. -/
theorem Schedule.lt_probe {i : ℕ} (hi : 0 < i) :
    P.pilot * 2 ^ i < P.probe i := by
  rw [probe, ite_eq_right hi.ne', Nat.cast_add_one]
  exact Nat.lt_floor_add_one _

-- Negative scales round to zero, so the tape invariants need no sign assumptions.
private theorem floor_mul_mono {x y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    ⌊x * y⌋₊ ≤ ⌊x * z⌋₊ := by
  rcases le_total x 0 with hx | hx
  · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy)]
    exact Nat.zero_le _
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyz hx)

theorem Schedule.probe_mono : Monotone P.probe := by
  intro i j hij
  simp only [probe]
  split_ifs with hi hj
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.add_le_add_right
      (floor_mul_mono (by positivity) (pow_le_pow_right₀ (by norm_num) hij)) _

/-- A later probe and a smaller positive lower bound can only increase the prefix. -/
theorem Schedule.required_le {i j : ℕ} {a b : ℝ} (hij : i ≤ j) (hb : 0 < b) (hba : b ≤ a) :
    P.required i a ≤ P.required j b := by
  refine max_le_max (P.probe_mono hij) (Nat.add_le_add_right ?_ _)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact floor_mul_mono (inv_nonneg.mpr (hb.le.trans hba)) (inv_anti₀ hb hba)

theorem Schedule.stop_le : P.stop xs k ω ≤ rounds (Fintype.card V) :=
  min'_le _ _ (mem_insert_self _ _)

theorem Schedule.stop_le_of_pass {i : ℕ} (hi : 1 ≤ i)
    (h : 1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i) : P.stop xs k ω ≤ i := by
  rcases le_total i (rounds (Fintype.card V)) with hj | hj
  · exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, hj⟩, h⟩))
  · exact (P.stop_le xs k ω).trans hj

theorem Schedule.stop_pass (h : P.stop xs k ω < rounds (Fintype.card V)) :
    0 < P.stop xs k ω ∧ 1 / (2 : ℝ) ^ P.stop xs k ω ≤ P.estimate xs k ω (P.stop xs k ω) := by
  have hm : P.stop xs k ω ∈ insert (rounds (Fintype.card V))
      ((Icc 1 (rounds (Fintype.card V))).filter fun i =>
        1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i) := min'_mem _ _
  obtain ⟨hi, hp⟩ := mem_filter.mp ((mem_insert.mp hm).resolve_left h.ne)
  exact ⟨(mem_Icc.mp hi).1, hp⟩

/-- In a nonempty graph the initial lower bound represents one vertex. -/
theorem Schedule.lower_ge [Nonempty V] : 1 / (Fintype.card V : ℝ) ≤ P.lower xs k ω := by
  simp only [lower]
  split
  · rename_i h
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) h.2
    exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
      ((P.stop_le xs k ω).trans (Nat.sub_le _ _))).trans
        (Nat.pow_log_le_self 2 Fintype.card_ne_zero)
  · exact le_rfl

/-- The sample-independent capacity suffices on every tape. -/
theorem Schedule.length_le [Nonempty V] : P.length xs k ω ≤ P.horizon (Fintype.card V) :=
  P.required_le (P.stop_le xs k ω) (by positivity) (P.lower_ge xs k ω)

/-- Seeds returned by Algorithm 3 on its input tape. -/
@[expose] noncomputable def Schedule.seeds : Finset V :=
  let samples := Fin.take (min (P.length xs k ω) N) (min_le_right _ _) ω
  submodularGreedy (rrCoverage samples) xs k

/-- NodeSelection exhausts either the budget or the distinct candidates. -/
@[simp] theorem Schedule.card_seeds :
    (P.seeds xs k ω).card = min k xs.toFinset.card :=
  card_submodularGreedy_eq_min _ _ _

/-- Sum of the costs of the first `t` records, truncated at the tape capacity. -/
@[expose] noncomputable def scans
    (cost : Finset V → ℕ) (ω : Fin N → Finset V) (t : ℕ) : ℝ :=
  ∑ i : Fin N with i.val < t, (cost (ω i) : ℝ)

/-- Total scan volume through probe `j` and a final prefix of length `T`. Probe zero is empty. -/
@[expose] noncomputable def Schedule.work (P : Schedule) (cost : Finset V → ℕ)
    (ω : Fin N → Finset V) (T j : ℕ) : ℝ :=
  scans cost ω T + ∑ i ∈ range (j + 1), scans cost ω (P.probe i)

/-- Sum of record weights for the probe selections and the final selection.
This quantity counts sampled record costs, with multiplicity across invocations. -/
@[expose] noncomputable def Schedule.volume (P : Schedule)
    (cost : Finset V → ℕ) (xs : List V) (k : ℕ) (ω : Fin N → Finset V) : ℝ :=
  P.work cost ω (P.length xs k ω) (P.stop xs k ω)

-- The only probe has integer target 4. Its loop takes five draws and the final
-- selection keeps them all, even though the final target alone needs just one.
private example (ω : Fin 5 → Finset (Fin 4)) :
    let P : Schedule := ⟨1, 2, 0⟩
    P.length [0, 1, 2, 3] 1 ω = 5 := by
  intro P
  have h : P.probe 1 = 5 := by norm_num [Schedule.probe, P]
  have hs : P.stop [0, 1, 2, 3] 1 ω = 1 :=
    le_antisymm (P.stop_le _ _ _) (le_of_not_gt fun h =>
      Nat.not_lt.mpr (P.stop_pass _ _ _ h).1 h)
  rw [Schedule.length, Schedule.required, hs, h]
  norm_num [P]

end Cslib.GameTheory.Network.IMM
