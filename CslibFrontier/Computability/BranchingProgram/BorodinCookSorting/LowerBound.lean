/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting.Counting
public import CslibFrontier.Computability.BranchingProgram.Space
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.GetD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strictly ordered write-only sorting time–space lower bounds (`R`-way BP and `MultiTapeTM`)

Proves unconditional quadratic time–space lower bounds `T · S = Ω(n²)` for strictly ordered
write-only sorting of `n` integers in `Fin R` (`4 * n ≤ R`) on both multi-output `R`-way
deterministic branching programs and canonical multi-tape Turing machines (`Turing.MultiTapeTM`),
adapted from the phase-slicing method of [BorodinCook1982] via `card_blockOffset_solved_le`.

## Main results

* `Cslib.BranchingPrograms.orderedSorting_timeSpace_lower_bound`: every
  `MultiOutputBranchingProgram (Fin n) (Fin R) (Fin R)` (`4 * n ≤ R`) emitting `sortedList x` in
  time `T` satisfies `n ^ 2 ≤ 64 * T * Nat.clog 2 P.size`.
* `Cslib.BranchingPrograms.orderedSorting_sq_range_timeSpace_lower_bound`: specialization to
  `R = n ^ 2` (`4 ≤ n`).
* `Cslib.BranchingPrograms.bitStream_orderedSorting_timeSpace_lower_bound`: bit-stream variant
  emitting `encodeSortedList b x` (`1 ≤ b`, `R ≤ 2 ^ b`) satisfies
  `n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 2)`.
* `Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`: time-bounded compilation of
  a visited-space-`s` `MultiTapeTM` to a bit-stream `MultiOutputBranchingProgram`.
* `Turing.MultiTapeTM.orderedSorting_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.clog_boundedStorage_config_card_le`,
  `Turing.MultiTapeTM.orderedSorting_linearSpace_lower_bound`: native `MultiTapeTM` write-only
  ordered sorting time–space lower bounds.

## References

* [A. Borodin, S. A. Cook, *A Time-Space Tradeoff for Sorting on a General Sequential Model of
  Computation*, *SIAM J. Comput.* 11(2):287–297][BorodinCook1982]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Function
open scoped BigOperators

/-! ### Phase-slicing and union-bound lower-bound engine -/

/-- Every input coordinate must be queried on every `blockOffsetInput` when `P` uniquely determines
all `n` offsets `c 0, …, c (n - 1)`. -/
private theorem le_evalTime_of_determines_offsets {n R : ℕ} {Out : Type*}
    (hnR : 4 * n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (hdet : ∀ (e₁ e₂ : Equiv.Perm (Fin n) × (Fin n → Fin 4)),
      P.eval (blockOffsetInput hnR e₁) = P.eval (blockOffsetInput hnR e₂) → e₁.2 = e₂.2)
    (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) :
    n ≤ P.evalTime (blockOffsetInput hnR e) := by
  have hcov : ∀ i : Fin n, i ∈ P.nodes.queriedCoords (blockOffsetInput hnR e) P.start := by
    intro i
    by_contra hnot
    let j := e.1 i
    let altVal : Fin 4 := if e.2 j = 0 then 1 else 0
    have halt : altVal ≠ e.2 j := by
      dsimp only [altVal]
      split_ifs with h0
      · rw [h0]
        decide
      · exact Ne.symm h0
    let e' : Equiv.Perm (Fin n) × (Fin n → Fin 4) := (e.1, Function.update e.2 j altVal)
    have hagree : ∀ i' ∈ P.nodes.queriedCoords (blockOffsetInput hnR e) P.start,
        blockOffsetInput hnR e' i' = blockOffsetInput hnR e i' := fun i' hi' => by
      have hjne : e.1 i' ≠ j := fun h => hnot (e.1.injective h ▸ hi')
      simp only [blockOffsetInput, e', update_of_ne hjne]
    have hc := congrFun (hdet e' e (P.nodes.eval_eq_of_eq_on_queriedCoords P.start hagree)) j
    simp only [e', update_self] at hc
    exact halt hc
  calc n = #(univ : Finset (Fin n)) := (Fintype.card_fin n).symm
    _ ≤ #(P.nodes.queriedCoords (blockOffsetInput hnR e) P.start) :=
      card_le_card fun i _ => hcov i
    _ ≤ P.evalTime (blockOffsetInput hnR e) := P.nodes.card_queriedCoords_le _ P.start

/-- Every program determining all `n` block offsets requires time `≥ n` and size `≥ n + 1`. -/
private theorem le_time_and_size_of_determines_offsets {n R T : ℕ} {Out : Type*}
    (hnR : 4 * n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (hT : P.RunsInTime T)
    (hdet : ∀ (e₁ e₂ : Equiv.Perm (Fin n) × (Fin n → Fin 4)),
      P.eval (blockOffsetInput hnR e₁) = P.eval (blockOffsetInput hnR e₂) → e₁.2 = e₂.2) :
    n ≤ T ∧ n + 1 ≤ P.size := by
  have h0 := le_evalTime_of_determines_offsets hnR P hdet (1, fun _ => 0)
  exact ⟨h0.trans (hT _), Nat.succ_le_of_lt (h0.trans_lt (P.evalTime_lt_size _))⟩

/-- Pigeonhole on flattened phase emissions: if `l = (List.range r).map f |>.flatten` has length
`> r * B`, then some `p < r` has `B < (f p).length` and `(f p)` is the contiguous slice of `l`
starting at `off = ((List.range p).map (fun i => (f i).length)).sum`. -/
private theorem exists_phase_length_gt {α : Type*} (f : ℕ → List α) (r B : ℕ)
    (hL : r * B < ((List.range r).map f).flatten.length) :
    ∃ p < r, B < (f p).length ∧
      let off := ((List.range p).map fun i => (f i).length).sum
      ∃ hoff_le : off + (f p).length ≤ ((List.range r).map f).flatten.length,
        ∀ (t : ℕ) (ht : t < (f p).length),
          (f p)[t]'ht = (((List.range r).map f).flatten)[off + t]'(by omega) := by
  have hsum_len (m : ℕ) :
      ((List.range m).map f).flatten.length = ((List.range m).map fun i => (f i).length).sum := by
    simp only [List.length_flatten, List.map_map, Function.comp_def]
  obtain ⟨p, hp, hpB⟩ := Finset.exists_lt_of_card_mul_lt_sum (s := range r)
    (f := fun p => (f p).length) (c := B) (by
      rw [card_range]
      change r * B < ((List.range r).map fun i => (f i).length).sum
      rwa [← hsum_len])
  have hpr : p < r := mem_range.1 hp
  have hsplit :
      ((List.range r).map f).flatten =
        ((List.range p).map f).flatten ++ f p ++
          ((List.range (r - p - 1)).map fun j => f (p + 1 + j)).flatten := by
    have hr : List.range r = List.range p ++ [p] ++ (List.range (r - p - 1)).map (p + 1 + ·) := by
      conv_lhs => rw [show r = p + 1 + (r - p - 1) by omega]
      rw [List.range_add, List.range_succ]
    rw [hr, List.map_append, List.map_append, List.map_singleton, List.map_map,
      List.flatten_append, List.flatten_append, List.flatten_singleton]
    rfl
  refine ⟨p, hpr, hpB, by rw [hsplit, List.length_append, List.length_append, hsum_len p]; omega,
    fun t ht => ?_⟩
  have hpre := hsum_len p
  simp only [hsplit]
  rw [List.getElem_append_left (by rw [List.length_append, hpre]; omega),
    List.getElem_append_right (by rw [hpre]; exact Nat.le_add_right _ _)]
  simp only [hpre, Nat.add_sub_cancel_left]

/-- If `P` finishes in `< r * q` steps on `x` and emits more than `r * B` output symbols, then some
`q`-step phase starts from an unfinished node `(v, false)` and emits a contiguous slice
`out = P.emitFromState x (v, false) q` of `P.eval x` of length `> B` at some offset `off`. -/
private theorem exists_heavy_phase_slice {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (q r B : ℕ)
    (ht : P.evalTime x < r * q) (hL : r * B < (P.eval x).length) :
    ∃ (v : Fin P.size) (off : ℕ),
      let out := P.emitFromState x (v, false) q
      B < out.length ∧
      ∃ hoff_le : off + out.length ≤ (P.eval x).length,
        ∀ (t : ℕ) (ht : t < out.length),
          out[t]'ht = (P.eval x)[off + t]'(by omega) := by
  let f : ℕ → List Out := fun p =>
    P.emitFromState x (P.iterState x (p * q) (P.start, false)) q
  have hflat : ((List.range r).map f).flatten = P.eval x := by
    rw [← P.emitFromState_mul_eq_flatMap x q r (P.start, false)]
    exact P.emitFromState_eq_eval_of_evalTime_lt x (r * q) P.start ht
  obtain ⟨p, _, hp_gt, hoff_le, hget⟩ :=
    exists_phase_length_gt f r B (by rw [hflat]; exact hL)
  rcases hst : P.iterState x (p * q) (P.start, false) with ⟨v, flg⟩
  cases flg with
  | true =>
    have hemp : f p = [] := by
      dsimp only [f]
      rw [hst]
      exact MultiOutputBranchingProgram.emitFromState_true P x v q
    rw [hemp, List.length_nil] at hp_gt
    exact absurd hp_gt (Nat.not_lt_zero _)
  | false =>
    have hfp : f p = P.emitFromState x (v, false) q := hst ▸ rfl
    refine ⟨v, ((List.range p).map fun i => (f i).length).sum,
      hfp ▸ hp_gt, by rw [← hfp, ← hflat]; exact hoff_le, fun t ht => ?_⟩
    simpa only [← hfp, hflat] using hget t (hfp ▸ ht)

/-- Contiguous length-`k` index window `[j₀, j₀ + k)` inside `Fin n`. -/
private def finWindow (n j₀ k : ℕ) : Finset (Fin n) :=
  univ.filter fun j : Fin n => j₀ ≤ j.val ∧ j.val < j₀ + k

private theorem card_finWindow {n j₀ k : ℕ} (hjk : j₀ + k ≤ n) :
    #(finWindow n j₀ k) = k := by
  refine (Finset.card_bij (t := range k) (fun (j : Fin n) _ => j.val - j₀)
    (fun j hj => mem_range.2 (by
      obtain ⟨_, h1, h2⟩ := mem_filter.1 hj
      omega))
    (fun j₁ hj₁ j₂ hj₂ hsub => Fin.ext (by
      obtain ⟨_, h1, _⟩ := mem_filter.1 hj₁
      obtain ⟨_, h2, _⟩ := mem_filter.1 hj₂
      omega))
    fun t ht => ?_).trans (card_range k)
  have htk : t < k := mem_range.1 ht
  exact ⟨⟨j₀ + t, by omega⟩,
    mem_filter.2 ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
    by dsimp only; omega⟩

/-- Union-bound contradiction over `blockOffsetInput` executions specialized to contiguous
length-`k` windows `finWindow n (startOf u) k` indexed by `(v : Fin P.size, u : Fin m)` when
`P.size * m < 2 ^ k`. -/
private theorem not_cover_finWindow_of_mul_lt_two_pow {n R k m : ℕ} {Out : Type*}
    (hnR : 4 * n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (startOf : Fin m → ℕ) (extOf : Fin m → List Out → Fin n → Fin 4)
    (hlt : P.size * m < 2 ^ k)
    (hcov : ∀ e : Equiv.Perm (Fin n) × (Fin n → Fin 4),
      ∃ (v : Fin P.size) (u : Fin m),
        startOf u + k ≤ n ∧
        ∀ j ∈ finWindow n (startOf u) k,
          e.2 j = extOf u (P.emitFromState (blockOffsetInput hnR e) (v, false) (n / 8)) j) :
    False := by
  let idxSet := (univ : Finset (Fin P.size)) ×ˢ
    ((univ : Finset (Fin m)).filter fun u => startOf u + k ≤ n)
  have hidx_lt : #idxSet < 2 ^ k := by
    have hnat : #idxSet ≤ P.size * m := by
      rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _
        ((card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin]))
    exact hnat.trans_lt hlt
  let Nall : ℕ := Fintype.card (Equiv.Perm (Fin n) × (Fin n → Fin 4))
  have hNall_pos : (0 : ℝ) < Nall := Nat.cast_pos.2 Fintype.card_pos
  have hsum_card :
      (Nall : ℝ) ≤
        ∑ p ∈ idxSet,
          (#{e : Equiv.Perm (Fin n) × (Fin n → Fin 4) |
            ∀ j ∈ finWindow n (startOf p.2) k,
              e.2 j = extOf p.2
                (P.emitFromState (blockOffsetInput hnR e) (p.1, false) (n / 8)) j} : ℝ) := by
    have hsub : (univ : Finset (Equiv.Perm (Fin n) × (Fin n → Fin 4))) ⊆
        idxSet.biUnion fun p => univ.filter fun e => ∀ j ∈ finWindow n (startOf p.2) k,
          e.2 j = extOf p.2
            (P.emitFromState (blockOffsetInput hnR e) (p.1, false) (n / 8)) j := fun e _ => by
      obtain ⟨v, u, hjk, hmatch⟩ := hcov e
      exact mem_biUnion.2 ⟨(v, u), mem_product.2 ⟨mem_univ v, mem_filter.2 ⟨mem_univ u, hjk⟩⟩,
        mem_filter.2 ⟨mem_univ e, hmatch⟩⟩
    exact_mod_cast (card_univ (α := Equiv.Perm (Fin n) × (Fin n → Fin 4))).symm.le.trans
      ((card_le_card hsub).trans card_biUnion_le)
  have hone_le : (1 : ℝ) ≤ (#idxSet : ℝ) * (1 / 2 : ℝ) ^ k := by
    conv_lhs => rw [← div_self hNall_pos.ne']
    calc (Nall : ℝ) / (Nall : ℝ)
        ≤ _ / (Nall : ℝ) := div_le_div_of_nonneg_right hsum_card hNall_pos.le
      _ = ∑ p ∈ idxSet, _ / (Nall : ℝ) := sum_div _ _ _
      _ ≤ ∑ _p ∈ idxSet, (1 / 2 : ℝ) ^ k := sum_le_sum fun p hp => by
          simpa only [card_finWindow (mem_filter.1 (mem_product.1 hp).2).2] using
            card_blockOffset_solved_le hnR P (p.1, false) (extOf p.2)
              (finWindow n (startOf p.2) k)
      _ = (#idxSet : ℝ) * (1 / 2 : ℝ) ^ k := by rw [sum_const, nsmul_eq_mul]
  have hlt_one : (#idxSet : ℝ) * (1 / 2 : ℝ) ^ k < 1 := by
    rw [one_div, inv_pow, mul_inv_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast hidx_lt
  linarith

/-- Combine `n ≤ r * M` with `r = ⌈(T + 1) / (n / 8)⌉` to obtain `n ^ 2 ≤ 32 * T * M`,
discharging the small-`n` (`n < 8`) and large-`M` (`n ≤ M`) regimes upfront. -/
private theorem sq_le_of_not_small_phases {n T M : ℕ} (hT_ge : n ≤ T) (hM_pos : 2 ≤ M)
    (hstep :
      let q := n / 8
      let r := (T + 1) ⌈/⌉ q
      T + 1 ≤ r * q → n ≤ r * M) :
    n ^ 2 ≤ 32 * T * M := by
  by_cases hn8 : n < 8
  · nlinarith
  by_cases hbigM : n ≤ M
  · nlinarith
  set q := n / 8
  have hq_pos : 0 < q := Nat.div_pos (by omega) (by decide)
  set r := (T + 1) ⌈/⌉ q
  have hr_le : r * q ≤ T + q := by
    have hlt : r * q < T + 1 + q := Nat.ceilDiv_mul_lt hq_pos
    omega
  have hnq : n * q ≤ (T + q) * M :=
    calc n * q ≤ (r * M) * q :=
          Nat.mul_le_mul_right q (hstep (Nat.le_ceilDiv_mul hq_pos))
      _ = (r * q) * M := by ring
      _ ≤ (T + q) * M := Nat.mul_le_mul_right M hr_le
  calc n ^ 2 = n * n := sq n
    _ ≤ n * (16 * q) := Nat.mul_le_mul_left n (by dsimp only [q]; omega)
    _ = 16 * (n * q) := by ring
    _ ≤ 16 * ((T + q) * M) := Nat.mul_le_mul_left 16 hnq
    _ ≤ 16 * ((2 * T) * M) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right M (by omega))
    _ = 32 * T * M := by ring

private theorem mul_lt_two_pow_two_clog {n s : ℕ} (h : n + 1 ≤ s) :
    s * n < 2 ^ (2 * Nat.clog 2 s) := by
  have h1 : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog one_lt_two s
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt h1 (by omega) (Nat.two_pow_pos _)

/-! ### `R`-way and bit-stream branching-program sorting lower bounds -/

/-- **Strictly ordered write-only `R`-way branching-program sorting time–space lower bound
(`T · S = Ω(n²)`)** (library-original variant adapted from the phase-slicing method of
[BorodinCook1982]; not [BorodinCook1982]'s Main Theorem in §2 or Theorem in §4 for arbitrary-order
`(index, rank)` outputs): for every `n`, `R ≥ 4 * n`, and every multi-output `R`-way deterministic
branching program `P` that outputs `sortedList x` sequentially in strictly sorted order on every
input `x : Fin n → Fin R` within `T` queries, `n ^ 2 ≤ 64 * T * Nat.clog 2 P.size`.

Unlike Borodin and Cook's `Ω(n² / log n)` lower bound for arbitrary-order `(index, rank)` outputs,
requiring strictly ordered write-only emission (`P.eval x = sortedList x`) yields the `Ω(n²)`
bound directly without a `log n` factor. -/
theorem orderedSorting_timeSpace_lower_bound {n R T : ℕ} (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) (Fin R))
    (hT : P.RunsInTime T) (hsort : ∀ x : Fin n → Fin R, P.eval x = sortedList x) :
    n ^ 2 ≤ 64 * T * Nat.clog 2 P.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  have hdet : ∀ (e₁ e₂ : Equiv.Perm (Fin n) × (Fin n → Fin 4)),
      P.eval (blockOffsetInput hnR e₁) = P.eval (blockOffsetInput hnR e₂) → e₁.2 = e₂.2 := by
    intro e₁ e₂ heq
    rw [hsort, hsort, sortedList_blockOffsetInput, sortedList_blockOffsetInput] at heq
    funext j
    have hget := congrArg (fun l => l[j.val]?) heq
    simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Fin.eta, Option.some.injEq,
      Fin.ext_iff] at hget
    have h1 := (e₁.2 j).isLt
    have h2 := (e₂.2 j).isLt
    exact Fin.ext (by omega)
  obtain ⟨hT_ge, hP_ge⟩ := le_time_and_size_of_determines_offsets hnR P hT hdet
  set S := Nat.clog 2 P.size
  have hS_pos : 1 ≤ S := Nat.clog_pos one_lt_two (by omega)
  set k := 2 * S
  have hsq : n ^ 2 ≤ 32 * T * k :=
    sq_le_of_not_small_phases hT_ge (by omega) fun hrq => by
      set q := n / 8
      set r := (T + 1) ⌈/⌉ q
      have hnot_small : ¬ r * (k - 1) < n := by
        intro hrk
        let extOf (j₀ : Fin n) (out : List (Fin R)) (j : Fin n) : Fin 4 :=
          ⟨(out.getD (j.val - j₀.val) ⟨0, by omega⟩).val % 4, Nat.mod_lt _ (by decide)⟩
        exact not_cover_finWindow_of_mul_lt_two_pow hnR P Fin.val extOf
          (mul_lt_two_pow_two_clog hP_ge) fun e => by
          set x := blockOffsetInput hnR e
          have hlen_eval : (P.eval x).length = n := by
            rw [hsort x, sortedList_blockOffsetInput, List.length_ofFn]
          obtain ⟨v, off, hp_gt, hoff_le, hget⟩ := exists_heavy_phase_slice P x q r (k - 1)
            (Nat.lt_of_le_of_lt (hT x) (by omega)) (by rw [hlen_eval]; exact hrk)
          rw [hlen_eval] at hoff_le
          refine ⟨v, ⟨off, by omega⟩, by dsimp only; omega, fun j hj => ?_⟩
          dsimp only [finWindow] at hj
          obtain ⟨_, hj1, hj2⟩ := mem_filter.1 hj
          have ht_lt : j.val - off < (P.emitFromState x (v, false) q).length := by omega
          dsimp only [extOf]
          rw [List.getD_eq_getElem _ _ ht_lt, hget (j.val - off) ht_lt]
          have hget_sort : (P.eval x)[off + (j.val - off)]'(by omega) =
              (sortedList x)[j.val]'(by
                rw [sortedList_blockOffsetInput, List.length_ofFn]; exact j.isLt) := by
            simp only [hsort x, Nat.add_sub_cancel' hj1]
          rw [hget_sort]
          simp only [x, sortedList_blockOffsetInput, List.getElem_ofFn, Fin.eta]
          apply Fin.ext
          dsimp only
          have := (e.2 j).isLt
          omega
      exact (not_lt.1 hnot_small).trans (Nat.mul_le_mul_left r (Nat.sub_le k 1))
  calc n ^ 2 ≤ 32 * T * (2 * S) := hsq
    _ = 64 * T * S := by ring

/-- **Strictly ordered write-only `R`-way sorting time–space lower bound on `Fin (n ^ 2)`**
(specialization of `orderedSorting_timeSpace_lower_bound` to `R = n ^ 2`, `4 ≤ n`, adapted from
[BorodinCook1982]; not [BorodinCook1982]'s arbitrary-order `(index, rank)` Main Theorem): every
multi-output branching program emitting `sortedList x` sequentially in strictly sorted order within
`T` queries satisfies `n ^ 2 ≤ 64 * T * Nat.clog 2 P.size`. -/
theorem orderedSorting_sq_range_timeSpace_lower_bound {n T : ℕ} (hn4 : 4 ≤ n)
    (P : MultiOutputBranchingProgram (Fin n) (Fin (n ^ 2)) (Fin (n ^ 2)))
    (hT : P.RunsInTime T) (hsort : ∀ x : Fin n → Fin (n ^ 2), P.eval x = sortedList x) :
    n ^ 2 ≤ 64 * T * Nat.clog 2 P.size :=
  orderedSorting_timeSpace_lower_bound (by nlinarith) P hT hsort

private theorem length_encodeSortedList {n R : ℕ} (b : ℕ) (x : Fin n → Fin R) :
    (encodeSortedList b x).length = n * b := by
  simp only [encodeSortedList, List.length_flatMap, List.length_ofFn, List.map_const',
    List.sum_replicate, smul_eq_mul, sortedList, List.length_mergeSort, List.length_ofFn]

private theorem decode_encodeSortedList_blockOffsetInput {n R b : ℕ} (hnR : 4 * n ≤ R)
    (hRb : R ≤ 2 ^ b) (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) (j : Fin n) :
    (((encodeSortedList b (blockOffsetInput hnR e)).drop (j.val * b)).take b).foldr Nat.bit 0 =
      j.val * 4 + (e.2 j).val := by
  set l := sortedList (blockOffsetInput hnR e)
  have hj : j.val < l.length := by
    simp only [l, sortedList_blockOffsetInput, List.length_ofFn]
    exact j.isLt
  have hsplit : l = l.take j.val ++ [l[j.val]'hj] ++ l.drop (j.val + 1) := by
    conv_lhs => rw [← List.take_append_drop j.val l, List.drop_eq_getElem_cons hj]
    rw [List.append_assoc, List.singleton_append]
  have htake_len :
      ((l.take j.val).flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val).length =
        j.val * b := by
    simp only [List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate,
      smul_eq_mul, List.length_take, Nat.min_eq_left hj.le]
  have hdec :
      (((l.flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val).drop (j.val * b)).take
        b).foldr Nat.bit 0 = (l[j.val]'hj).val := by
    conv_lhs => rw [hsplit, List.flatMap_append, List.flatMap_append, List.append_assoc]
    rw [List.drop_left' htake_len, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.take_left' List.length_ofFn, ← Cslib.BitString.lowBits_eq_ofFn, Cslib.BitString.lowBits]
    exact Nat.foldr_bit_testBit (Nat.size_le.2 ((l[j.val]'hj).isLt.trans_le hRb))
  simpa only [l, encodeSortedList, sortedList_blockOffsetInput, List.getElem_ofFn, Fin.eta]
    using hdec

private theorem determines_offsets_of_encodeSortedList {n R b : ℕ} (hnR : 4 * n ≤ R)
    (hRb : R ≤ 2 ^ b) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hsort : ∀ x : Fin n → Fin R, P.eval x = encodeSortedList b x)
    (e₁ e₂ : Equiv.Perm (Fin n) × (Fin n → Fin 4))
    (heq : P.eval (blockOffsetInput hnR e₁) = P.eval (blockOffsetInput hnR e₂)) :
    e₁.2 = e₂.2 := by
  rw [hsort, hsort] at heq
  funext j
  have hval := congrArg (fun l => ((l.drop (j.val * b)).take b).foldr Nat.bit 0) heq
  rw [decode_encodeSortedList_blockOffsetInput hnR hRb e₁ j,
    decode_encodeSortedList_blockOffsetInput hnR hRb e₂ j] at hval
  have h1 := (e₁.2 j).isLt
  have h2 := (e₂.2 j).isLt
  exact Fin.ext (by omega)

private theorem bitStream_slice_decode_mod_four {n R b : ℕ} (hnR : 4 * n ≤ R) (hRb : R ≤ 2 ^ b)
    (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) (out : List Bool) (off : ℕ)
    (hoff_le : off + out.length ≤ n * b)
    (hget : ∀ (t : ℕ) (ht : t < out.length),
      out[t]'ht =
        (encodeSortedList b (blockOffsetInput hnR e))[off + t]'(by
          rw [length_encodeSortedList]; omega))
    (j : Fin n) (hjb_ge : off ≤ j.val * b) (hjb_hi : j.val * b + b ≤ off + out.length) :
    (⟨((out.drop (j.val * b - off)).take b).foldr Nat.bit 0 % 4,
      Nat.mod_lt _ (by decide)⟩ : Fin 4) = e.2 j := by
  have hslice_eq :
      (out.drop (j.val * b - off)).take b =
        ((encodeSortedList b (blockOffsetInput hnR e)).drop (j.val * b)).take b := by
    have hnb : j.val * b + b ≤ n * b :=
      (Nat.succ_mul j.val b).symm ▸ Nat.mul_le_mul_right b j.isLt
    refine List.ext_getElem
      (by simp only [List.length_take, List.length_drop, length_encodeSortedList]; omega)
      fun t ht _ => ?_
    simp only [List.length_take, List.length_drop] at ht
    simp only [List.getElem_take, List.getElem_drop]
    simpa only [show off + (j.val * b - off + t) = j.val * b + t by omega] using
      hget (j.val * b - off + t) (by omega)
  apply Fin.ext
  dsimp only
  rw [hslice_eq, decode_encodeSortedList_blockOffsetInput hnR hRb e j]
  have := (e.2 j).isLt
  omega

/-- **Strictly ordered write-only bit-stream `R`-way sorting time–space lower bound**
(library-original variant adapted from the phase-slicing method of [BorodinCook1982]; not
[BorodinCook1982]'s arbitrary-order `(index, rank)` Main Theorem): for every `n`, `4 * n ≤ R`,
`1 ≤ b` with `R ≤ 2 ^ b`, and every bit-emitting `R`-way branching program `P` that outputs
`encodeSortedList b x` sequentially in strictly sorted order on every input `x : Fin n → Fin R`
within `T` queries, `n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 2)`. -/
theorem bitStream_orderedSorting_timeSpace_lower_bound {n R b T : ℕ}
    (hnR : 4 * n ≤ R) (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T) (hsort : ∀ x : Fin n → Fin R, P.eval x = encodeSortedList b x) :
    n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 2) := by
  obtain ⟨hT_ge, hP_ge⟩ := le_time_and_size_of_determines_offsets hnR P hT
    (determines_offsets_of_encodeSortedList hnR hRb P hsort)
  set S := Nat.clog 2 P.size + Nat.clog 2 b + 2
  set k := 2 * S
  have hsq : n ^ 2 ≤ 32 * T * (k + 2) :=
    sq_le_of_not_small_phases hT_ge (by omega) fun hrq => by
      set q := n / 8
      set r := (T + 1) ⌈/⌉ q
      have hnot_small : ¬ r * ((k + 2) * b - 1) < n * b := by
        intro hrk
        let startOf (off : Fin (n * b)) : ℕ := off.val ⌈/⌉ b
        let extOf (off : Fin (n * b)) (out : List Bool) (j : Fin n) : Fin 4 :=
          ⟨((out.drop (j.val * b - off.val)).take b).foldr Nat.bit 0 % 4,
            Nat.mod_lt _ (by decide)⟩
        have hmul_lt : P.size * (n * b) < 2 ^ k := by
          have hmul2 : P.size * (n * b) < 2 ^ (2 * Nat.clog 2 P.size + Nat.clog 2 b) := by
            rw [← mul_assoc, pow_add]
            exact Nat.mul_lt_mul_of_lt_of_le (mul_lt_two_pow_two_clog hP_ge)
              (Nat.le_pow_clog one_lt_two b) (Nat.two_pow_pos _)
          exact hmul2.trans_le (Nat.pow_le_pow_right two_pos (by omega))
        exact not_cover_finWindow_of_mul_lt_two_pow hnR P startOf extOf hmul_lt fun e => by
          set x := blockOffsetInput hnR e
          have hlen_eval : (P.eval x).length = n * b := by rw [hsort x, length_encodeSortedList]
          obtain ⟨v, off, hp_gt, hoff_le, hget⟩ := exists_heavy_phase_slice P x q r
            ((k + 2) * b - 1) (Nat.lt_of_le_of_lt (hT x) (by omega)) (by rw [hlen_eval]; exact hrk)
          have hkb_le : (k + 2) * b ≤ (P.emitFromState x (v, false) q).length := by
            have := Nat.mul_pos (by omega : 0 < k + 2) hb1
            omega
          rw [hlen_eval] at hoff_le
          set j₀ := off ⌈/⌉ b
          have hj₀_lo : off ≤ j₀ * b := Nat.le_ceilDiv_mul hb1
          have hj₀_lt : j₀ * b < off + b := Nat.ceilDiv_mul_lt hb1
          have hj₀k_out : (j₀ + k) * b ≤ off + (P.emitFromState x (v, false) q).length := by
            rw [Nat.add_mul]
            have : (k + 2) * b = k * b + 2 * b := Nat.add_mul k 2 b
            omega
          refine ⟨v, ⟨off, by omega⟩, Nat.le_of_mul_le_mul_right (hj₀k_out.trans hoff_le) hb1,
            fun j hj => ?_⟩
          dsimp only [finWindow, startOf] at hj
          obtain ⟨_, hj1, hj2⟩ := mem_filter.1 hj
          have hjb_hi : j.val * b + b ≤ off + (P.emitFromState x (v, false) q).length := by
            have : (j.val + 1) * b ≤ (j₀ + k) * b := Nat.mul_le_mul_right b (by omega)
            rw [Nat.succ_mul] at this
            omega
          exact (bitStream_slice_decode_mod_four hnR hRb e (P.emitFromState x (v, false) q) off
            hoff_le (fun t ht => by simpa only [hsort x] using hget t ht) j
            (hj₀_lo.trans (Nat.mul_le_mul_right b hj1)) hjb_hi).symm
      have hge_nb : n * b ≤ r * ((k + 2) * b) :=
        (not_lt.1 hnot_small).trans (Nat.mul_le_mul_left r (Nat.sub_le _ 1))
      exact Nat.le_of_mul_le_mul_right (by rwa [← mul_assoc] at hge_nb) hb1
  calc n ^ 2 ≤ 32 * T * (k + 2) := hsq
    _ ≤ 32 * T * (4 * S) := Nat.mul_le_mul_left (32 * T) (by omega)
    _ = 128 * T * S := by ring

end Cslib.BranchingPrograms

/-! ### Native `Turing.MultiTapeTM` compilation and sorting time–space tradeoff -/

namespace Turing.MultiTapeTM

open Cslib.BranchingPrograms

/-- Output symbols emitted by a single step of `tm` from timed configuration core `v` on reading
input symbol `inp : Option Bool`. -/
private noncomputable def stepEmit {k n s T : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    (v : SpaceConfigNode k State n s T) (inp : Option Bool) : List Bool :=
  let st := Storage.ofBounded v.storage
  match st.state with
  | none => []
  | some q => (tm.tr q inp (fun i => st.workTapes i (st.workTapePos i))).output.toList

private theorem stepEmit_ofCfg {k n s T : ℕ} {State : Type*} {tm : MultiTapeTM k Bool State}
    {x : Fin n → Bool} {t : Fin (T + 1)} {c : Cfg k Bool State (List.ofFn x)}
    (hc : c.storage.FitsIn (fun _ => s)) :
    (tm.step c).output = c.output ++ tm.stepEmit (SpaceConfigNode.ofCfg (T := T) s t c)
      c.inputSymbol := by
  dsimp only [stepEmit, SpaceConfigNode.ofCfg]
  rw [Storage.ofBounded_toBounded hc]
  cases hq : c.state with
  | none =>
    have hstate : c.storage.state = none := hq
    rw [hstate, step_of_halt hq, List.append_nil]
  | some q =>
    have hstate : c.storage.state = some q := hq
    rw [hstate, step_of_state hq]
    rfl

/-- Ranked multi-output graph on `SpaceConfigNode k State (n * b) s T` simulating `T` steps of `tm`
reading `encodeWordVec b x` and emitting its exact write-only output tape stream. -/
private noncomputable def wordVecOutputGraph {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    (n R b s T : ℕ) (hn : 0 < n) :
    MultiOutputBranchingProgram.Graph (Fin n) (Fin R) Bool (SpaceConfigNode k State (n * b) s T)
    where
  start := SpaceConfigNode.init tm (n * b) s T
  node v :=
    if ht : v.step.val < T then
      if hpos : 1 ≤ v.inputPos.val ∧ v.inputPos.val ≤ n * b then
        let idx := v.inputPos.val - 1
        .branch ⟨idx / b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
          (fun a => tm.stepEmit v (some (a.val.testBit (idx % b))))
          (fun a => v.stepNode tm (some (a.val.testBit (idx % b))) ht)
      else
        .branch ⟨0, hn⟩ (fun _ => tm.stepEmit v none) (fun _ => v.stepNode tm none ht)
    else
      .sink []
  rank v := T - v.step.val
  rank_lt v i em next a h := by
    split_ifs at h with ht hpos <;> cases h <;>
      · dsimp only [SpaceConfigNode.stepNode]
        split <;> exact Nat.sub_lt_sub_left ht (Nat.lt_succ_self _)

/-- One-step unfolding of `wordVecOutputGraph` at a timed configuration core `ofCfg s t c`. -/
private theorem evalNode_wordVecOutputGraph_step {k n R b s T : ℕ} {State : Type*}
    {tm : MultiTapeTM k Bool State} (hn : 0 < n) (hb : 1 ≤ b) (x : Fin n → Fin R)
    {w : Fin (n * b) → Bool} (hw : List.ofFn w = encodeWordVec b x)
    {t : Fin (T + 1)} (ht : t.val < T) (c : Cfg k Bool State (List.ofFn w)) :
    let G := tm.wordVecOutputGraph n R b s T hn
    let v := SpaceConfigNode.ofCfg (T := T) s t c
    G.evalNode x v =
      tm.stepEmit v c.inputSymbol ++ G.evalNode x (v.stepNode tm c.inputSymbol ht) := by
  intro G v
  by_cases hpos : 1 ≤ v.inputPos.val ∧ v.inputPos.val ≤ n * b
  · set idx := v.inputPos.val - 1
    have hidx_lt : idx < n * b := by omega
    have hnode : G.node v =
        .branch ⟨idx / b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)⟩
          (fun a => tm.stepEmit v (some (a.val.testBit (idx % b))))
          (fun a => v.stepNode tm (some (a.val.testBit (idx % b))) ht) :=
      (dite_eq_left ht).trans (dite_eq_left hpos)
    have hinp : c.inputSymbol = some ((x ⟨idx / b,
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)⟩).val.testBit (idx % b)) := by
      rw [inputSymbolInner idx (by change v.inputPos.val = _; omega)
        (by rw [List.length_ofFn]; exact hidx_lt)]
      simp only [hw, getElem_encodeWordVec hb x idx hidx_lt]
    rw [G.evalNode_branch x hnode, hinp]
  · have hnode : G.node v =
        .branch ⟨0, hn⟩ (fun _ => tm.stepEmit v none) (fun _ => v.stepNode tm none ht) :=
      (dite_eq_left ht).trans (dite_eq_right hpos)
    have hinp : c.inputSymbol = none := inputSymbol_eq_none_of_boundary (by
      have hlen : (List.ofFn w).length = n * b := List.length_ofFn
      change ¬ (1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ n * b) at hpos
      omega)
    rw [G.evalNode_branch x hnode, hinp]

/-- **Native `MultiTapeTM` compilation to a bit-stream `R`-way `MultiOutputBranchingProgram`**:
every `k`-tape binary `MultiTapeTM` running for `T` steps within visited work-tape space `s` on
`encodeWordVec b x` compiles into a `MultiOutputBranchingProgram (Fin n) (Fin R) Bool` of size
`(T + 1) * (n * b + 2) * Fintype.card (BoundedStorage Bool State (fun _ => s)) * 3` running in time
at most `T` and reproducing `(tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output`. -/
theorem exists_multiOutputBranchingProgram_runsInTime {k : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State) {n R b : ℕ} (hn : 0 < n) (hb : 1 ≤ b) (s T : ℕ) :
    ∃ P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool,
      P.size = (T + 1) * (n * b + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3 ∧
      P.RunsInTime T ∧
      ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s →
        P.eval x = (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output := by
  let G := tm.wordVecOutputGraph n R b s T hn
  obtain ⟨P, hsize, heval, htime⟩ := G.exists_program_runsInTime
  refine ⟨P, by rw [hsize, SpaceConfigNode.card_eq],
    by simpa only [G, wordVecOutputGraph, SpaceConfigNode.init, Nat.sub_zero] using htime,
    fun x hs => ?_⟩
  rw [heval x]
  let w : Fin (n * b) → Bool := fun idx =>
    (encodeWordVec b x)[idx.val]'(by rw [length_encodeWordVec]; exact idx.isLt)
  have hw_eq : List.ofFn w = encodeWordVec b x :=
    List.ext_getElem (by rw [List.length_ofFn, length_encodeWordVec])
      fun _ _ _ => List.getElem_ofFn _
  have hs' : tm.RunsInSpace (List.ofFn w) s := hw_eq.symm ▸ hs
  let run (k : ℕ) := tm.runFrom (tm.initCfg (List.ofFn w)) k
  have hrec : ∀ (rem : ℕ) (t : Fin (T + 1)), T - t.val = rem →
      (run t.val).output ++ G.evalNode x (SpaceConfigNode.ofCfg s t (run t.val)) =
        (run T).output := fun rem => by
    induction rem with
    | zero =>
      intro t hrem
      have ht : t.val = T := by omega
      rw [G.evalNode_sink x (out := []) (by simp only [G, wordVecOutputGraph, SpaceConfigNode.ofCfg,
        show ¬ t.val < T by omega, ↓reduceDIte]), List.append_nil, ht]
    | succ rem ih =>
      intro t hrem
      have ht : t.val < T := by omega
      have hc : (run t.val).storage.FitsIn (fun _ => s) := tm.fitsIn_runFrom hs' t.val
      rw [evalNode_wordVecOutputGraph_step hn hb x hw_eq ht (run t.val), ← List.append_assoc,
        ← stepEmit_ofCfg (T := T) (s := s) (t := t) hc,
        SpaceConfigNode.stepNode_ofCfg (tm := tm) (T := T) (s := s) ht hc,
        show tm.step (run t.val) = run (t.val + 1) from
          (Function.iterate_succ_apply' tm.step t.val _).symm]
      exact ih ⟨t.val + 1, Nat.succ_lt_succ ht⟩ (by dsimp only; omega)
  have hstart : SpaceConfigNode.ofCfg (T := T) s ⟨0, Nat.zero_lt_succ T⟩ (run 0) = G.start := by
    ext <;> rfl
  rw [← hw_eq]
  simpa only [hstart, show (run 0).output = [] from rfl, List.nil_append] using
    hrec T ⟨0, Nat.zero_lt_succ T⟩ (Nat.sub_zero T)

/-- **Native `Turing.MultiTapeTM` write-only ordered sorting time–space lower bound** (adapted from
the phase-slicing method of [BorodinCook1982], derived from
`bitStream_orderedSorting_timeSpace_lower_bound` via `exists_multiOutputBranchingProgram_runsInTime`
rather than [BorodinCook1982] §5's extension of the arbitrary-order `(index, rank)` model): every
`k`-tape `State`-state `MultiTapeTM` that sorts `encodeWordVec b x` onto its one-way write-only
output tape as `encodeSortedList b x` on all `x : Fin n → Fin R` (`4 * n ≤ R`, `1 ≤ b`,
`R ≤ 2 ^ b`) within `T` steps and visited work-tape space `s` satisfies
`n ^ 2 ≤ 128 * T * (Nat.clog 2 ((T + 1) * (n * b + 2) * |BoundedStorage| * 3) + Nat.clog 2 b + 2)`.
Because `MultiTapeTM`'s one-way write-only output tape inherently enforces sequential ordered
emission, no extra output-order restriction is imposed on the machine. -/
theorem orderedSorting_timeSpace_lower_bound {k n R b s T : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State) (hnR : 4 * n ≤ R) (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hsort : ∀ x : Fin n → Fin R,
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = encodeSortedList b x) :
    n ^ 2 ≤ 128 * T *
      (Nat.clog 2 ((T + 1) * (n * b + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) +
        Nat.clog 2 b + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨P, hsize, hT, heval⟩ :=
    tm.exists_multiOutputBranchingProgram_runsInTime (R := R) hn hb1 s T
  rw [← hsize]
  exact bitStream_orderedSorting_timeSpace_lower_bound hnR hb1 hRb P hT
    fun x => (heval x (hspace x)).trans (hsort x)

/-- Logarithmic upper bound on the compiled `MultiOutputBranchingProgram` state count
`(T + 1) * (m + 2) * |BoundedStorage Bool State (fun _ : Fin k => s)| * 3` in terms of
linear visited work-tape space `s`. -/
theorem clog_boundedStorage_config_card_le {k m s T : ℕ} {State : Type*}
    [Fintype State] :
    Nat.clog 2 ((T + 1) * (m + 2) *
      Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) ≤
      storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (m + 2) + 2 := by
  set B := storageBoundBase Bool State k
  set D := storageBoundExp Bool k * (k + 1)
  have hsbk : Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) ≤ B * 2 ^ (D * s) := by
    refine (card_boundedStorage_le (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl])).trans
      ((storageBound_le_base_mul_pow (k * s)).trans (Nat.mul_le_mul_left B ?_))
    refine Nat.pow_le_pow_right two_pos ?_
    dsimp only [D]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right s (Nat.mul_le_mul_left _ (Nat.le_succ k))
  refine Nat.clog_le_of_le_pow ?_
  calc (T + 1) * (m + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3
      ≤ 2 ^ Nat.clog 2 (T + 1) * 2 ^ Nat.clog 2 (m + 2) *
          (2 ^ Nat.clog 2 B * 2 ^ (D * s)) * 2 ^ 2 := by
        gcongr
        · exact Nat.le_pow_clog one_lt_two _
        · exact Nat.le_pow_clog one_lt_two _
        · exact hsbk.trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two _))
        · decide
    _ = 2 ^ (D * s + Nat.clog 2 B + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 2) + 2) := by
        simp only [← pow_add]
        congr 1
        omega

/-- **Linear-space-parameter form of the native `MultiTapeTM` write-only ordered sorting lower
bound** (corollary of `Turing.MultiTapeTM.orderedSorting_timeSpace_lower_bound`, adapted from
[BorodinCook1982]): eliminates `Fintype.card (BoundedStorage ...)` explicitly in terms of
visited work-tape space `s`, yielding `n ^ 2 ≤ 128 * T * (storageBoundExp Bool k * (k + 1) * s +
Nat.clog 2 (storageBoundBase Bool State k) + Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) +
Nat.clog 2 b + 4)`. -/
theorem orderedSorting_linearSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State) (hnR : 4 * n ≤ R) (hb1 : 1 ≤ b)
    (hRb : R ≤ 2 ^ b)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hsort : ∀ x : Fin n → Fin R,
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = encodeSortedList b x) :
    n ^ 2 ≤ 128 * T *
      (storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) + Nat.clog 2 b + 4) := by
  have hbase := orderedSorting_timeSpace_lower_bound tm hnR hb1 hRb hspace hsort
  have hclog := clog_boundedStorage_config_card_le (k := k) (m := n * b) (s := s) (T := T)
    (State := State)
  exact hbase.trans (Nat.mul_le_mul_left _ (by omega))

end Turing.MultiTapeTM
