/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Quicksort.LocalIteration
import CslibFrontier.Algorithms.WordRAM.Quicksort.StackInvariant
public import CslibFrontier.Languages.Probabilistic.Expect
import CslibFrontier.Tactic.SuppCases

/-!
# Local-address quicksort loop

The program makes one unit-cost uniform rank draw per partition and walks to that rank by
following successors. It overwrites the input payload cells in place. The input records and
stack are prepared before execution.

The loop invariant pairs the live frames with the WordRAM sortedness and permutation invariants.
Each partition pushes the larger child first, so the smaller child is processed first. The prepared
stack needs two cells per frame and at most `Nat.log 2 n + 1` frames.

## Main definitions

* `localSortInput`: the finite interval containing the list and its initial work stack.
* `localSortLoop`: the linked quicksort loop.
* `pointerSortOutput`: read the input payload cells from the pointer-machine heap.

## Main results

* `localSort_exec`: sorting and cost guarantees for the local-address implementation.
* `pointerSort_exec`: the corresponding guarantees for the compiled pointer machine.

## References

[CLRS2009], §7.3 and Problems 7-2–7-3, for randomized quicksort and equal-key partitioning.
This implementation reuses the native WordRAM partition invariant and expected-cost recurrence.
-/

public section

namespace Cslib.Algorithms.WordRAM.Quicksort

open Cslib.WordRAM Reg
open scoped ENNReal

private abbrev SortState (n : ℕ) := Local.Data localModel n 16 16
private abbrev sortSet (n : ℕ) := Local.instructionSet localModel n 16 16

/-- A frame at depth `i` from the bottom has length at most `n / 2^i`. -/
private def DepthBound (n : ℕ) (S : List (ℕ × ℕ)) : Prop :=
  ∀ i (hi : i < S.length), (S[i].2 - S[i].1) * 2 ^ i ≤ n

private theorem depth_append {n : ℕ} {S : List (ℕ × ℕ)} {a b : ℕ}
    (hs : DepthBound n S) (hr : (b - a) * 2 ^ S.length ≤ n) :
    DepthBound n (S ++ [(a, b)]) := fun i hi => by
  by_cases h : i < S.length
  · simpa only [List.getElem_append_left h] using hs i h
  · obtain rfl : i = S.length := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    simpa using hr

private theorem depth_queue {n : ℕ} {S : List (ℕ × ℕ)} {a b : ℕ}
    (hs : DepthBound n S) (hr : (b - a) * 2 ^ S.length ≤ n) :
    DepthBound n (queueRange S a b) := by
  unfold queueRange
  split_ifs
  · exact depth_append hs hr
  · exact hs

private theorem depth_length_le {n : ℕ} {S : List (ℕ × ℕ)}
    (hs : DepthBound n S) (hv : ValidStack n S) : S.length ≤ Nat.log 2 n + 1 := by
  rcases List.eq_nil_or_concat' S with rfl | ⟨T, ⟨a, b⟩, rfl⟩
  · simp
  · have hsize := (hv.1 (a, b) (by simp)).2.1
    have hdepth : (b - a) * 2 ^ T.length ≤ n := by simpa using hs T.length (by simp)
    have hpow := (Nat.le_mul_of_pos_left (2 ^ T.length) (by omega)).trans hdepth
    simpa only [List.length_append, List.length_singleton] using
      Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hpow)

/-- The number of interval cells prepared for an input of length `n`, including two cells per
stack frame and a fixed number of boundary cells. -/
@[expose] def preparedCapacity (n : ℕ) : ℕ :=
  n + 2 * (Nat.log 2 n + 1) + 6

private theorem input_lt_capacity (n : ℕ) : n + 4 < preparedCapacity n := by
  dsimp only [preparedCapacity]; omega

/-- The prepared stack and the partial sorting invariant. -/
private structure LocalSortInv {n : ℕ} (input : List ℕ) (x : Local.Data localModel n 16 16)
    (pending : List (ℕ × ℕ)) : Prop where
  stack : StackRealizes x (input.length + 2) pending
  valid : ValidStack input.length pending
  depth : DepthBound input.length pending
  base : ∃ b : Fin n, x.addr stackHi = some b ∧ b.val = input.length + 2
  zero : x.scalars zero = 0
  one : x.scalars one = 1
  perm : (memSlice 1 (input.length + 1) (partitionView x).mem).Perm input
  ordered : NoExternalInversions input.length (partitionView x).mem pending

private def replaceRange (S : List (ℕ × ℕ)) (a l r b : ℕ) : List (ℕ × ℕ) :=
  if l - a < b - r then queueRange (queueRange S r b) a l
  else queueRange (queueRange S a l) r b

private theorem queueRange_append (S : List (ℕ × ℕ)) (a b : ℕ) :
    queueRange S a b = S ++ queueRange [] a b := by
  by_cases h : a + 2 ≤ b <;> simp [queueRange, h]

private theorem replaceRange_perm (S : List (ℕ × ℕ)) (a l r b : ℕ) :
    (replaceRange S a l r b).Perm (queueRange (queueRange S a l) r b) := by
  unfold replaceRange
  split_ifs
  · rw [queueRange_append (queueRange S r b), queueRange_append (queueRange S a l),
      queueRange_append S, queueRange_append S, List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left S
  · exact .refl _

private theorem depth_smaller_last {n parent : ℕ} {S : List (ℕ × ℕ)} {a b c d : ℕ}
    (hs : DepthBound n S) (hp : parent * 2 ^ S.length ≤ n)
    (hbig : b - a ≤ parent) (hsmall : 2 * (d - c) ≤ parent) :
    DepthBound n (queueRange (queueRange S a b) c d) := by
  apply depth_queue (depth_queue hs ((Nat.mul_le_mul_right _ hbig).trans hp))
  by_cases h : a + 2 ≤ b
  · simpa [queueRange, h, pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
      (Nat.mul_le_mul_right (2 ^ S.length) hsmall).trans hp
  · simpa only [queueRange, ite_eq_right h] using
      (Nat.mul_le_mul_right _ (show d - c ≤ parent by omega)).trans hp

private theorem depth_replace {n : ℕ} {S : List (ℕ × ℕ)} {a l r b : ℕ}
    (hs : DepthBound n (S ++ [(a, b)])) (hal : a ≤ l) (hlr : l < r) (hrb : r ≤ b) :
    DepthBound n (replaceRange S a l r b) := by
  have hp : (b - a) * 2 ^ S.length ≤ n := by simpa using hs S.length (by simp)
  have hprefix : DepthBound n S := fun i hi => by
    have := hs i (by simp only [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at this
  unfold replaceRange
  split_ifs <;> exact depth_smaller_last hprefix hp (by omega) (by omega)

private theorem phase_preserves {n w : ℕ} {input : List ℕ} {S : List (ℕ × ℕ)}
    {x y : SortState n} (start stop slot : Fin n) (rank : ℕ)
    (hrank : start.val + rank < stop.val) (hroom : slot.val + 4 < n)
    (hs : LocalSortInv input x (S ++ [(start.val, stop.val)]))
    (hslot : slot.val = input.length + 2 + 2 * S.length)
    (hphase : PartitionResult (w := w) (rankedFrame x start stop slot rank) y
      start stop slot rank hrank hroom) :
    ∃ l r, start.val ≤ l ∧ l < r ∧ r ≤ stop.val ∧
      LocalSortInv input y (replaceRange S start.val l r stop.val) ∧
      let data := memSlice start.val stop.val (partitionView x).mem
      let pivot := x.values ⟨start.val + rank, hrank.trans stop.isLt⟩
      l - start.val = data.countP (· < pivot) ∧ stop.val - r = data.countP (pivot < ·) := by
  obtain ⟨z, left, right, hinv, hmeet, hleft, hright, hstrict, hsp, hbase, hzero, hrefs, hcounts,
    rfl⟩ := hphase
  let measured := countedChildren z start left right stop
  let out := scheduledChildren z start left right stop slot hroom
  have hspm : measured.addr sp = some slot := by
    simpa [measured, countedChildren, rankedFrame] using hsp
  obtain ⟨b, hb, hbval⟩ := hs.base
  have hxmem : (partitionView (rankedFrame x start stop slot rank)).mem =
      (partitionView x).mem := partitionView_mem_congr rfl
  have hbounds := hs.valid.1 _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hleft' : start.val ≤ left.val := hleft.symm ▸ hinv.lo_le_lt
  have hright' : right.val ≤ stop.val := hright.symm ▸ hinv.gt_le_hi
  have hsm : StackRealizes measured (input.length + 2) S :=
    (hs.stack.pop (y := rankedFrame x start stop slot rank) slot hslot
      (by simp [rankedFrame]) rfl rfl).frames_congr (hspm.trans (by simp [rankedFrame]))
      (fun a ha _ => by
        change z.values a = (rankedFrame x start stop slot rank).values a
        simpa only [← partitionView_mem] using
          hinv.modifies a.val (by simp only [Finset.mem_Ico]; omega))
      (fun a _ _ => congrFun hrefs a)
  have hout : StackExtension measured out (input.length + 2)
      (replaceRange S start.val left.val right.val stop.val) slot := by
    dsimp only [out, scheduledChildren, replaceRange]
    split_ifs
    · exact hsm.enqueuePair right stop start left slot hroom hspm
    · exact hsm.enqueuePair start left right stop slot hroom hspm
  have horder := replaceRange_perm S start.val left.val right.val stop.val
  have hvalid := (validStack_push_children hs.valid ⟨hleft', hstrict, hright'⟩).2
  have hcongr : ∀ i, 1 ≤ i → i < input.length + 1 →
      (partitionView out).mem i = (partitionView z).mem i := fun i _ hi => by
    have ha : i < n := by have := b.isLt; omega
    exact (partitionView_mem out ⟨i, ha⟩).trans
      ((hout.valuesBelow ⟨i, ha⟩ (by dsimp; omega)).trans (partitionView_mem z ⟨i, ha⟩).symm)
  have hno := noExternalInversions_after_partition hs.valid hs.ordered
    ⟨hleft', hstrict, hright'⟩ (hxmem ▸ hinv.perm) (hxmem ▸ hinv.modifies)
    (hleft ▸ hinv.lt_zone)
    (fun i hi hj => hinv.eq_zone i (hleft ▸ hi) (hmeet.symm ▸ hright ▸ hj))
    (hright ▸ hinv.gt_zone)
  exact ⟨left.val, right.val, hleft', hstrict, hright',
    ⟨hout.stack,
      ⟨fun p hp => hvalid.1 p (horder.mem_iff.mp hp),
        (horder.pairwise_iff IntervalDisjoint.symm).mpr hvalid.2⟩,
      depth_replace hs.depth hleft' hstrict hright',
      ⟨b, hout.stackBase_eq.trans
        (by simpa [measured, countedChildren, rankedFrame, hb] using hbase), hbval⟩,
      (congrFun hout.scalars_eq zero).trans
        (by simpa [measured, countedChildren, rankedFrame, hs.zero] using hzero),
      (congrFun hout.scalars_eq one).trans
        (by simpa [measured, countedChildren] using (partitionView_one z).symm.trans hinv.one_eq),
      memSlice_congr hcongr ▸ (hxmem ▸ perm_full_of_subslice (n := input.length)
        ⟨hbounds.1, by omega, hbounds.2.2⟩ hinv.perm hinv.modifies).trans hs.perm,
      fun i j hi hij hj hnot => by
        rw [hcongr i hi (hij.trans hj), hcongr j (hi.trans hij.le) hj]
        exact hno i j hi hij hj fun p hp => hnot p (horder.mem_iff.mpr hp)⟩,
    hxmem ▸ hcounts⟩

private noncomputable def pendingRanges {n : ℕ} (input : List ℕ) (x : SortState n) :
    List (ℕ × ℕ) :=
  open Classical in
  if h : ∃ S, StackRealizes x (input.length + 2) S then h.choose else []

private theorem pending_eq {n : ℕ} {input : List ℕ} {x : SortState n} {S : List (ℕ × ℕ)}
    (h : StackRealizes x (input.length + 2) S) : pendingRanges input x = S := by
  classical
  have hex : ∃ T, StackRealizes x (input.length + 2) T := ⟨S, h⟩
  exact (dite_eq_left hex).trans (StackRealizes.unique hex.choose_spec h)

private def stackMass (S : List (ℕ × ℕ)) : ℕ := (S.map fun r => r.2 - r.1).sum

private noncomputable def stackPotential (S : List (ℕ × ℕ)) : ℝ :=
  (S.map fun r => 2 * subCost (r.2 - r.1)).sum

private theorem stackPotential_nonneg (S : List (ℕ × ℕ)) : 0 ≤ stackPotential S :=
  List.sum_nonneg fun _ h => by
    rcases List.mem_map.mp h with ⟨_, _, rfl⟩
    exact mul_nonneg (by norm_num) (subCost_nonneg _)

private theorem stackMass_children {S : List (ℕ × ℕ)} {a l r b : ℕ}
    (hal : a ≤ l) (hlr : l < r) (hrb : r ≤ b) :
    stackMass (replaceRange S a l r b) < stackMass (S ++ [(a, b)]) := by
  unfold stackMass
  rw [((replaceRange_perm S a l r b).map _).sum_eq]
  unfold queueRange
  split_ifs <;> simp <;> omega

private theorem stackPotential_children {S : List (ℕ × ℕ)} {a l r b : ℕ}
    (hal : a ≤ l) (hrb : r ≤ b) :
    stackPotential (replaceRange S a l r b) =
      stackPotential S + 2 * (subCost (l - a) + subCost (b - r)) := by
  unfold stackPotential
  rw [((replaceRange_perm S a l r b).map _).sum_eq]
  unfold queueRange
  split_ifs
  · simp; ring
  · simp [subCost_of_lt_two (m := l - a) (by omega)]
  · simp [subCost_of_lt_two (m := b - r) (by omega)]
  · simp [subCost_of_lt_two (m := l - a) (by omega), subCost_of_lt_two (m := b - r) (by omega)]

private theorem stack_empty_iff {n : ℕ} {input : List ℕ} {x : SortState n} {S : List (ℕ × ℕ)}
    (h : LocalSortInv input x S) : x.addr sp = x.addr stackHi ↔ S = [] := by
  obtain ⟨b, hb, hbase⟩ := h.base
  obtain ⟨p, hp, htop⟩ := h.stack.top
  rw [hp, hb, Option.some.injEq, Fin.ext_iff, htop, hbase, ← List.length_eq_zero_iff]
  omega

private abbrev invariant {n : ℕ} (input : List ℕ) (x : SortState n) : Prop :=
  LocalSortInv input x (pendingRanges input x)

private noncomputable def mass {n : ℕ} (input : List ℕ) (x : SortState n) : ℕ :=
  stackMass (pendingRanges input x)

private noncomputable def potential {n : ℕ} (input : List ℕ) (x : SortState n) : ℝ≥0∞ :=
  ENNReal.ofReal (stackPotential (pendingRanges input x))

private theorem phase_average (u : List ℕ) {m : ℕ} (hlen : u.length = m) (hm : 2 ≤ m)
    (t : Fin (m - 1 + 1) → ℕ) (ht : ∀ k, t k ≤ 15 * m + 4 * k.val + 29)
    (base : ℝ) (hb : 0 ≤ base) :
    ProbComp.expect (ProbComp.unifFin (m - 1)) (fun k =>
      (↑(6 + t k) : ℝ≥0∞) + 2 + ENNReal.ofReal (base +
        2 * (subCost (u.countP (· < u[k.val]'(by have := k.isLt; omega))) +
          subCost (u.countP (u[k.val]'(by have := k.isLt; omega) < ·))))) ≤
      ENNReal.ofReal (base + 2 * subCost m) := by
  let e : Fin (m - 1 + 1) ≃ Fin u.length := finCongr (by omega)
  let f (k : Fin u.length) : ℝ := ((8 + t (e.symm k) : ℕ) : ℝ) +
    2 * (subCost (u.countP (· < u[k.val])) + subCost (u.countP (u[k.val] < ·)))
  have hsub_nn (a b : ℕ) : 0 ≤ 2 * (subCost a + subCost b) := by
    linarith [subCost_nonneg a, subCost_nonneg b]
  have havg : (∑ k : Fin u.length, f k) / (u.length : ℝ) ≤ 2 * subCost m := by
    simpa only [hlen] using localIteration_average_le u (by omega) (fun k => t (e.symm k))
      (fun k => by simpa [e, hlen] using ht (e.symm k))
  have hpos : (0 : ℝ) < u.length := by exact_mod_cast (by omega : 0 < u.length)
  have hden : ((m - 1 : ℕ) : ℝ≥0∞) + 1 = ENNReal.ofReal (u.length : ℝ) := by
    rw [ENNReal.ofReal_natCast]; exact_mod_cast (by omega : m - 1 + 1 = u.length)
  rw [ProbComp.expect_unifFin, hden]
  have heq (k : Fin (m - 1 + 1)) :
      (↑(6 + t k) : ℝ≥0∞) + 2 + ENNReal.ofReal (base +
        2 * (subCost (u.countP (· < u[k.val]'(by have := k.isLt; omega))) +
          subCost (u.countP (u[k.val]'(by have := k.isLt; omega) < ·)))) =
        ENNReal.ofReal (base + f (e k)) := by
    have hcast : (↑(6 + t k) : ℝ≥0∞) + 2 = ENNReal.ofReal ((8 + t k : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]; push_cast; ring
    rw [hcast, ← ENNReal.ofReal_add (by positivity) (add_nonneg hb (hsub_nn _ _))]
    congr 1
    simp only [f, Equiv.symm_apply_apply, show (e k).val = k.val from rfl]
    ring
  simp only [heq]
  rw [Fintype.sum_equiv e _ (fun k => ENNReal.ofReal (base + f k)) (fun _ => rfl),
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      add_nonneg hb (add_nonneg (by positivity) (hsub_nn _ _))),
    ← ENNReal.ofReal_div_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hpos.ne']
  linarith

private def stackEmpty : Local.Test localModel 16 16 := .addrEq sp stackHi

/-- Repeat the verified randomized iteration until the prepared stack is empty. -/
def localSortLoop : Program.Code (Local.Op localModel 16 16) (Local.Test localModel 16 16) :=
  .loopUntil stackEmpty localIteration

private theorem iteration_step {n w : ℕ} {input : List ℕ}
    (hcap : preparedCapacity input.length ≤ n) (hfit : Fits w (input.length + 1))
    (x : SortState n) (hx : invariant input x) (hactive : ¬(sortSet n).Holds stackEmpty x) :
    ∃ m, Program.ExecRand (I := sortSet n) (Local.evalRand localKernel) localIteration x m ∧
      (∀ z ∈ m.support, invariant input z.1 ∧ mass input z.1 < mass input x ∧
        z.2 + 2 ≤ 19 * input.length + 33) ∧
      ProbComp.expect m (fun z => (z.2 : ℝ≥0∞) + 2 + potential input z.1) ≤
        potential input x := by
  have hne : pendingRanges input x ≠ [] := fun he => hactive ((stack_empty_iff hx).2 he)
  obtain ⟨S, ⟨a, b⟩, hS⟩ := (List.eq_nil_or_concat' (pendingRanges input x)).resolve_left hne
  have hxS : LocalSortInv input x (S ++ [(a, b)]) := hS ▸ hx
  obtain ⟨slot, start, stop, _, hslot, ha, hb, hsp, hfirst, hlast, hlen⟩ := hxS.stack.last
  have hvalid := hxS.valid.1 (a, b) (by simp)
  have hroom : slot.val + 4 < n := by
    have hlenBound := depth_length_le hxS.depth hxS.valid
    simp only [preparedCapacity, List.length_append, List.length_singleton] at hcap hlenBound
    omega
  let len := stop.val - start.val
  obtain ⟨y, t, hrun, hpost⟩ := localIteration_exec x start stop slot hroom hsp hfirst hlast
    hlen (by omega) hxS.zero hxS.one (hfit.of_le (by omega))
  have hx' : LocalSortInv input x (S ++ [(start.val, stop.val)]) := by simpa only [ha, hb] using hxS
  have phasePreserves {k : Fin (len - 1 + 1)} (phase : PartitionResult (w := w)
      (rankedFrame x start stop slot k.val) (y k) start stop slot k.val
      (by have := k.isLt; omega) hroom) :=
    phase_preserves start stop slot k.val _ hroom hx' hslot phase
  have hxpending : pendingRanges input x = S ++ [(start.val, stop.val)] := pending_eq hx'.stack
  refine ⟨_, hrun, fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨k, rfl⟩
    obtain ⟨phase⟩ := (hpost k).2
    obtain ⟨l, r, hal, hlr, hrb, hInv, _⟩ := phasePreserves phase
    have hp := pending_eq hInv.stack
    exact ⟨by simpa only [invariant, hp] using hInv,
      by simpa only [mass, hp, hxpending] using stackMass_children (S := S) hal hlr hrb,
      by have := k.isLt; have := (hpost k).1; dsimp [len] at *; omega⟩
  · let u := memSlice start.val stop.val (partitionView x).mem
    rw [ProbComp.expect_map, potential, hxpending]
    simp only [stackPotential, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    refine (ProbComp.expect_mono fun k => ?_).trans
      (phase_average u (length_memSlice _ _ _) (by omega) t (fun k => (hpost k).1)
        (stackPotential S) (stackPotential_nonneg S))
    obtain ⟨phase⟩ := (hpost k).2
    obtain ⟨l, r, hal, hlr, hrb, hInv, hleft, hright⟩ := phasePreserves phase
    have hk : k.val < stop.val - start.val := by have := k.isLt; omega
    have hget : u[k.val]'(by rw [length_memSlice]; exact hk) =
        x.values ⟨start.val + k.val, by have := stop.isLt; omega⟩ :=
      (getElem_memSlice hk).trans
        (partitionView_mem x ⟨start.val + k.val, by have := stop.isLt; omega⟩)
    change (↑(6 + t k) : ℝ≥0∞) + 2 + potential input (y k) ≤ _
    rw [potential, pending_eq hInv.stack, stackPotential_children hal hrb, hleft, hright, ← hget]

private theorem loop_with_bound {n : ℕ} (input : List ℕ) (K : ℕ)
    (step : ∀ x : SortState n, invariant input x → ¬(sortSet n).Holds stackEmpty x →
      ∃ m, Program.ExecRand (I := sortSet n) (Local.evalRand localKernel) localIteration x m ∧
        (∀ z ∈ m.support, invariant input z.1 ∧ mass input z.1 < mass input x ∧ z.2 + 2 ≤ K) ∧
        ProbComp.expect m (fun z => (z.2 : ℝ≥0∞) + 2 + potential input z.1) ≤ potential input x)
    (x : SortState n) (hx : invariant input x) :
    ∃ m, Program.ExecRand (I := sortSet n) (Local.evalRand localKernel) localSortLoop x m ∧
      (∀ z ∈ m.support, invariant input z.1 ∧ (sortSet n).Holds stackEmpty z.1 ∧
        z.2 ≤ K * mass input x + 1) ∧
      ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) ≤ potential input x + 1 := by
  classical
  induction hm : mass input x using Nat.strong_induction_on generalizing x with
  | _ measure ih =>
    by_cases ht : (sortSet n).Holds stackEmpty x
    · refine ⟨pure (x, 1), Program.ExecRand.loopUntil_exit ht, fun z hz => ?_,
        by simpa only [ProbComp.expect_pure, Nat.cast_one] using le_add_self⟩
      supp_cases hz
      exact ⟨hx, ht, Nat.le_add_left _ _⟩
    · obtain ⟨m, he, hsupport, hdrift⟩ := step x hx ht
      let Good (s : SortState n) (q : ProbComp (SortState n × ℕ)) :=
        Program.ExecRand (I := sortSet n) (Local.evalRand localKernel) localSortLoop s q ∧
          (∀ z ∈ q.support, invariant input z.1 ∧ (sortSet n).Holds stackEmpty z.1 ∧
            z.2 ≤ K * mass input s + 1) ∧
          ProbComp.expect q (fun z => (z.2 : ℝ≥0∞)) ≤ potential input s + 1
      let next (s : SortState n) : ProbComp (SortState n × ℕ) :=
        if h : ∃ q, Good s q then h.choose else pure (s, 0)
      have hnext (z : SortState n × ℕ) (hz : z ∈ m.support) : Good z.1 (next z.1) := by
        have hex : ∃ q, Good z.1 q := ih _ (hm ▸ (hsupport z hz).2.1) z.1 (hsupport z hz).1 rfl
        simpa only [next, dite_eq_left hex] using hex.choose_spec
      refine ⟨_, Program.ExecRand.loopUntil_iter ht he fun z hz => (hnext z hz).1,
        fun y hy => ?_, ?_⟩
      · supp_cases hy with ⟨z, hz, u, hu, rfl⟩
        obtain ⟨hi, hstop, htime⟩ := (hnext z hz).2.1 u hu
        have hmul := Nat.mul_le_mul_left K
          (show mass input z.1 + 1 ≤ mass input x by have := (hsupport z hz).2.1; omega)
        simp only [Nat.mul_add, Nat.mul_one, hm] at hmul
        exact ⟨hi, hstop, by have := (hsupport z hz).2.2; omega⟩
      · rw [ProbComp.expect_bind]
        calc
          _ ≤ ProbComp.expect m (fun z => ((z.2 : ℝ≥0∞) + 2 + potential input z.1) + 1) :=
            ProbComp.expect_mono_on_support fun z hz => by
              rw [ProbComp.expect_bind]
              simp only [ProbComp.expect_pure, Nat.cast_add, Nat.cast_ofNat]
              have hcost : (fun u : SortState n × ℕ => (z.2 : ℝ≥0∞) + u.2 + 2) =
                  (fun u => ((z.2 : ℝ≥0∞) + 2) + u.2) := funext fun _ => by ac_rfl
              rw [hcost, ProbComp.expect_add, ProbComp.expect_const]
              exact (add_le_add le_rfl (hnext z hz).2.2).trans_eq (by ac_rfl)
          _ ≤ _ := by
            simpa only [ProbComp.expect_add, ProbComp.expect_const] using add_le_add hdrift le_rfl

private def rootRanges (input : List ℕ) : List (ℕ × ℕ) :=
  if 2 ≤ input.length then [(1, input.length + 1)] else []

/-- Prepared local quicksort state. The first input cell is at address one. The stack base is
one cell beyond the exclusive input endpoint. A nontrivial input starts with a single frame. -/
def localSortInput (input : List ℕ) : Local.Data localModel (preparedCapacity input.length) 16 16 :=
  let n := input.length
  have hcap := input_lt_capacity input.length
  let b : Fin (preparedCapacity input.length) := ⟨n + 2, by omega⟩
  let p : Fin (preparedCapacity input.length) := ⟨n + 2 + 2 * (rootRanges input).length, by
    simp only [rootRanges]
    split <;> simp <;> omega⟩
  { addr := fun r => if r = stackHi then some b else if r = sp then some p else none
    scalars := fun r => if r = one then 1 else 0
    values := fun a => if a.val = n + 2 then n else input[a.val - 1]?.getD 0
    refs := fun a =>
      if a.val = n + 2 then some ⟨1, by omega⟩
      else if a.val = n + 3 then some ⟨n + 1, by omega⟩ else none }

private theorem localSortInput_realizes (input : List ℕ) :
    memSlice 1 (input.length + 1) (partitionView (localSortInput input)).mem = input :=
  List.ext_getElem (by simp) fun i hi hj => by
    have hcap := input_lt_capacity input.length
    rw [getElem_memSlice (by omega)]
    change (partitionView (localSortInput input)).mem
      (⟨1 + i, by omega⟩ : Fin (preparedCapacity input.length)).val = _
    rw [partitionView_mem]
    simp [localSortInput, show 1 + i ≠ input.length + 2 by omega, List.getElem?_eq_getElem hj]

private theorem localSortInput_inv (input : List ℕ) :
    LocalSortInv input (localSortInput input) (rootRanges input) := by
  have hcap := input_lt_capacity input.length
  let b : Fin (preparedCapacity input.length) := ⟨input.length + 2, by omega⟩
  refine ⟨⟨⟨⟨input.length + 2 + 2 * (rootRanges input).length,
        by dsimp only [rootRanges]; split <;> simp <;> omega⟩, by simp [localSortInput], rfl⟩,
      fun i => ?_⟩,
    by dsimp only [rootRanges]; split <;> simp_all [ValidStack],
    fun i hi => by
      by_cases h : 2 ≤ input.length
      · obtain rfl : i = 0 := by simpa [rootRanges, h] using hi
        simp [rootRanges, h]
      · simp [rootRanges, h] at hi,
    ⟨b, by simp [b, localSortInput], rfl⟩, by simp [localSortInput], by simp [localSortInput],
    by rw [localSortInput_realizes], fun i j hi hij hj hno => by
      by_cases h : 2 ≤ input.length
      · exact (hno (1, input.length + 1) (by simp [rootRanges, h]) ⟨hi, hj⟩).elim
      · omega⟩
  by_cases h : 2 ≤ input.length
  · have hi : i.val = 0 := Nat.lt_one_iff.mp (by simpa [rootRanges, h] using i.isLt)
    exact ⟨b, ⟨1, by omega⟩, ⟨input.length + 1, by omega⟩, by dsimp [b]; omega,
      by simp [b, hi], by simp [rootRanges, h, hi], by simp [rootRanges, h, hi],
      by simp [b, localSortInput], by simp [b, localSortInput, Nat.add_assoc],
      by simp [b, localSortInput]⟩
  · exact absurd i.isLt (by simp [rootRanges, h])

private theorem sorted_of_empty {n : ℕ} {input : List ℕ} {x : SortState n}
    (h : LocalSortInv input x []) :
    memSlice 1 (input.length + 1) (partitionView x).mem = input.mergeSort := by
  have hs : (memSlice 1 (input.length + 1) (partitionView x).mem).Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [length_memSlice] at hi hj
      rw [getElem_memSlice hi, getElem_memSlice hj]
      exact h.ordered (1 + i) (1 + j) (by omega) (by omega) (by omega) fun _ hp => nomatch hp
  exact (h.perm.trans (List.mergeSort_perm input _).symm).eq_of_pairwise' hs
    (List.pairwise_mergeSort' (· ≤ ·) input)

private theorem rootPotential_bound (input : List ℕ) :
    stackPotential (rootRanges input) ≤
      224 * (input.length : ℝ) * (Nat.log 2 input.length + 1) := by
  by_cases hm : 2 ≤ input.length
  · have hlen : (1 : ℝ) ≤ input.length := by exact_mod_cast (by omega : 1 ≤ input.length)
    have hlog : ((harmonic input.length : ℚ) : ℝ) ≤ Nat.log 2 input.length + 1 := by
      exact_mod_cast harmonic_le_log_add_one input.length
    simp only [rootRanges, ite_eq_left hm, stackPotential, List.map_singleton,
      List.sum_singleton, Nat.add_sub_cancel_right]
    calc
      2 * subCost input.length ≤ 112 * ((input.length : ℝ) + 1) * (harmonic input.length : ℝ) := by
        linarith [subCost_le_formula input.length]
      _ ≤ 112 * ((input.length : ℝ) + 1) * (Nat.log 2 input.length + 1) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · simp only [rootRanges, ite_eq_right hm, stackPotential, List.map_nil, List.sum_nil]
    positivity

/-- From its prepared input, local quicksort sorts on every path and has a quadratic pathwise
instruction budget and an `O(n log n)` expected instruction bound. -/
theorem localSort_exec (input : List ℕ) :
    let n := input.length
    ∃ m : ProbComp (Local.Data localModel (preparedCapacity n) 16 16 × ℕ),
      Program.ExecRand (I := Local.instructionSet localModel (preparedCapacity n) 16 16)
        (Local.evalRand localKernel) localSortLoop (localSortInput input) m ∧
      (∀ z ∈ m.support, z.2 ≤ (19 * n + 33) * n + 1 ∧
        memSlice 1 (n + 1) (partitionView z.1).mem = input.mergeSort) ∧
      ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) ≤
        ((224 * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ≥0∞) := by
  intro n
  have hinit := localSortInput_inv input
  have hpending : pendingRanges input (localSortInput input) = rootRanges input :=
    pending_eq hinit.stack
  have hfit : Fits (logWidth 3 n) (n + 1) :=
    (fits_three_mul_add_three (w := logWidth 3 n) (n := n) le_rfl).of_le (by omega)
  obtain ⟨m, hrun, hs, he⟩ := loop_with_bound input (19 * n + 33)
    (fun s hs ht => iteration_step le_rfl hfit s hs ht) (localSortInput input)
    (by simpa only [invariant, hpending] using hinit)
  have hmass : mass input (localSortInput input) ≤ n := by
    rw [mass, hpending]; exact hinit.valid.sum_len_le
  refine ⟨m, hrun, fun z hz => ?_, ?_⟩
  · obtain ⟨hi, hempty, htime⟩ := hs z hz
    exact ⟨htime.trans (by gcongr), sorted_of_empty (((stack_empty_iff hi).1 hempty) ▸ hi)⟩
  · rw [Nat.cast_add, Nat.cast_one, ← ENNReal.ofReal_natCast]
    push_cast
    exact he.trans (add_le_add
      (by rw [potential, hpending]; exact ENNReal.ofReal_le_ofReal (rootPotential_bound input))
      le_rfl)

/-- Read the `n` input payloads in interval order from the compiled machine's heap. -/
def pointerSortOutput (n : ℕ) (x : Cslib.PointerMachine.State localModel (Local.layout 16 16)) :
    List ℕ :=
  memSlice 1 (n + 1) fun i => (x.heap[i]?).elim 0 fun r => r.data 0

private theorem pointerSortOutput_encode {n : ℕ} (x : SortState (preparedCapacity n))
    (pc : ℕ) :
    pointerSortOutput n { Local.encode x with pc := pc } =
      memSlice 1 (n + 1) (partitionView x).mem :=
  memSlice_congr fun i _ hi => by
    have hc := input_lt_capacity n
    let a : Fin (preparedCapacity n) := ⟨i, by omega⟩
    have hh : a.val < (Local.encode x).heap.length := by simp
    rw [List.getElem?_eq_getElem hh]
    exact (Local.encode_heap_getElem_data x a hh).trans (partitionView_mem x a).symm

/-- Compiled three-way quicksort sorts the payloads in place and reaches the halt within the
stated pathwise budget. The initial state `Local.encode (localSortInput input)` has
`preparedCapacity n = n + 2 * (Nat.log 2 n + 1) + 6` doubly linked records. These include two
records for each of the at most `Nat.log 2 n + 1` stack frames and six boundary and spare records.
The input and, for a nontrivial range, the root frame `(1, n + 1)` are prepared before execution.

The scalar model uses unbounded natural numbers and charges one instruction per bounded uniform
draw. The instruction count `z.2` in the encoded execution counts flat steps up to the halt label
`c.size`. -/
theorem pointerSort_exec (input : List ℕ) :
    let n := input.length
    let x := Local.encode (localSortInput input)
    let c := Local.compile localSortLoop
    let run := Cslib.PointerMachine.runRand localKernel c.program ((19 * n + 33) * n + 1) x
    ∃ m : ProbComp (Local.Data localModel (preparedCapacity n) 16 16 × ℕ),
      Program.ExecRand (I := Cslib.PointerMachine.instructionSet localModel (Local.layout 16 16))
        (Cslib.PointerMachine.Op.evalRand localKernel) c x
        ((fun z => (Local.encode z.1, z.2)) <$> m) ∧
      run = ((fun z => { Local.encode z.1 with pc := c.size }) <$> m) ∧
      (∀ y ∈ run.support, y.pc = c.size ∧ pointerSortOutput n y = input.mergeSort ∧
        y.heap.length = preparedCapacity n) ∧
      ProbComp.expect ((fun z => (Local.encode z.1, z.2)) <$> m) (fun z => (z.2 : ℝ≥0∞)) ≤
        ((224 * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ≥0∞) := by
  intro n x c run
  obtain ⟨m, h, hs, he⟩ := localSort_exec input
  have hflat : run = ((fun z => { Local.encode z.1 with pc := c.size }) <$> m) :=
    Local.runRand_compile (M := localModel) localKernel h (fun z hz => (hs z hz).1)
  exact ⟨m, Local.execRand_compile (M := localModel) localKernel h, hflat, fun cfg hcfg => by
    supp_cases hcfg [hflat] with ⟨q, hq, rfl⟩
    exact ⟨rfl, (pointerSortOutput_encode q.1 _).trans (hs q hq).2, Local.encode_heap_length q.1⟩,
    by rw [ProbComp.expect_map]; exact he⟩

end Cslib.Algorithms.WordRAM.Quicksort
