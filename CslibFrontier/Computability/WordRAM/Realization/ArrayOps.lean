/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.ArrayFill
public import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.Copy
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Reusable verified Word-RAM array primitives over `Memory.Prog`

This module provides reusable verified array and block primitives over `Memory.Prog`, equipping
both newly defined array routines (`fillConstProg`, `prefixSumProg`) and the existing memory
operations (`Memory.copy`, `Memory.allocBlock`, `Memory.allocBlockDirty`) with uniform
`Realizes .exact` certificates (`work := 0`) and `Memory.FramedTriple` specifications.

## Main definitions

* `fillConstProg`: fill `[base, base + count)` with a constant `val`.
* `prefixSumProg`: in-place exclusive prefix sum over `[base, base + count)` storing
  `[0, a₀, a₀ + a₁, ...]` and returning the total sum.

## Main results

* `fillConstProg_spec`, `realizes_fillConstProg`: framed triple and `Realizes .exact`
  certificate for `fillConstProg`.
* `realizes_copy`: uniform `Realizes .exact` certificate for `Memory.copy` (paired with
  `Memory.FramedTriple.copy`).
* `prefixSumProg_spec`, `realizes_prefixSumProg`: framed triple and `Realizes .exact`
  certificate for `prefixSumProg`.
* `allocBlock_spec`, `realizes_allocBlock`, `allocBlockDirty_spec`, `realizes_allocBlockDirty`:
  framed triples and `Realizes .exact` certificates for `Memory.allocBlock` and
  `Memory.allocBlockDirty`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

/-! ## Uniform realization of `Memory.copy` -/

private def copySliceStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((src, dst), idx) => do
    let v ← Memory.read (src + idx)
    Memory.write (dst + idx) v
    pure (idx + 1)

private def copySliceStepSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (_ : Memory.State) : Prop :=
  Fits w (d.2 + 1)

private theorem realizes_copySliceStep :
    Realizes .exact copySliceStep WordEncoding.encode WordEncoding.encode copySliceStepSafe
      (fun _ _ => 0) := by
  realize with hv
  all_goals
    rcases d with ⟨⟨_, _⟩, _⟩
    dsimp only [StateTransitionSpec.clientHistory, copySliceStep] at hv
    simp only [StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.validHistory_cons,
      StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read, Memory.step_write,
      Memory.valid] at hv
    dsimp only
    fits

private theorem copySliceStep_bind {β : Type} (src dst k : ℕ) (q : ℕ → Memory.Prog β) :
    (copySliceStep ((src, dst), k) >>= q) =
      (Memory.read (src + k) >>= fun v => Memory.write (dst + k) v >>= fun _ => q (k + 1)) := by
  simp only [copySliceStep, bind_assoc, pure_bind]

private theorem iterate_copySliceStep_bind {β : Type} (src dst n k : ℕ)
    (q : ℕ → Memory.Prog β) :
    (iterate copySliceStep (src, dst) n k >>= q) =
      (iterate copySliceStep (src, dst) n k >>= fun _ => q (k + n)) := by
  induction n generalizing k with
  | zero => simp [iterate]
  | succ n ih =>
    change (copySliceStep ((src, dst), k) >>= fun a => iterate copySliceStep (src, dst) n a) >>= q =
      (copySliceStep ((src, dst), k) >>= fun a => iterate copySliceStep (src, dst) n a) >>=
        fun _ => q (k + (n + 1))
    rw [bind_assoc, copySliceStep_bind, show k + (n + 1) = k + 1 + n from by omega,
      bind_assoc, copySliceStep_bind]
    congr 1 with v : 1
    congr 1 with u : 1
    exact ih (k + 1)

private theorem copy_eq_iterate (src dst count : ℕ) :
    Memory.copy src dst count =
      (iterate copySliceStep (src, dst) count 0 >>= fun _ => pure ()) := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have hunit : (fun _ : Unit => (Pure.pure () : Memory.Prog Unit)) = Pure.pure :=
      funext fun () => rfl
    rw [Memory.copy_succ, ih, iterate_add,
      iterate_copySliceStep_bind (q := iterate copySliceStep (src, dst) 1), Nat.zero_add]
    simp only [iterate, bind_assoc, copySliceStep_bind, pure_bind, hunit, bind_pure]

private theorem copySlice_iterationSafe {w src dst count : ℕ} {s : Memory.State}
    (hcnt : Fits w count) :
    iterationSafe copySliceStep copySliceStepSafe w (src, dst) count 0 s := by
  refine iterationSafe_of_stepInv _ _ w _ (fun rem idx _ => idx + rem = count) ?_ (Nat.zero_add _)
  intro rem idx t hsum
  refine ⟨hcnt.of_le (by omega), ?_⟩
  dsimp only [copySliceStep]
  simp only [clientResult_bind_read, clientResult_bind_write,
    StateTransitionSpec.clientResult_pure]
  omega

/-- Uniform `Realizes .exact` certificate for `Memory.copy` with `work = 0`. -/
theorem realizes_copy :
    Realizes .exact (fun ((src, dst), count) => Memory.copy src dst count)
      WordEncoding.encode WordEncoding.encode
      (fun _ ((src, dst), count) s => src + count ≤ s.frontier ∧ dst + count ≤ s.frontier)
      (fun _ _ => 0) := by
  realize [realizes_copySliceStep] rewriting [copy_eq_iterate]
  rcases d with ⟨⟨src, dst⟩, count⟩
  exact iterationSafe_imp (copySlice_iterationSafe (hwords 2))
    (fun _ => rfl) (fun _ _ hs => hs)

/-! ## In-place exclusive prefix sum (`prefixSumProg`) -/

private def prefixSumStep : ℕ × ℕ × ℕ → Memory.Prog (ℕ × ℕ)
  | (base, idx, acc) => do
    let x ← Memory.read (base + idx)
    Memory.write (base + idx) acc
    pure (idx + 1, acc + x)

private def prefixSumStepSafe (w : ℕ) : ℕ × ℕ × ℕ → Memory.State → Prop
  | (base, idx, acc), s => Fits w (idx + 1) ∧ Fits w (acc + s.mem (base + idx))

private theorem realizes_prefixSumStep :
    Realizes .exact prefixSumStep WordEncoding.encode WordEncoding.encode prefixSumStepSafe
      (fun _ _ => 0) := by
  realize with hv
  all_goals
    rcases d with ⟨_, _, _⟩
    obtain ⟨hfit1, hfit2⟩ := h
    dsimp only [StateTransitionSpec.clientHistory, prefixSumStep] at hv
    simp only [StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.validHistory_cons,
      StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read, Memory.step_write,
      Memory.valid] at hv
    dsimp only
    fits

/-- In-place exclusive prefix sum over `[base, base + count)`: overwrites `mem (base + j)` with
`∑ i ∈ Finset.range j, mem (base + i)` for `j < count`, and returns the total sum
`∑ i ∈ Finset.range count, mem (base + i)`. -/
def prefixSumProg (base count : ℕ) : Memory.Prog ℕ := do
  let res ← iterate prefixSumStep base count (0, 0)
  pure res.2

private theorem prefixSum_loop_spec {w base count : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hcnt : Fits w count) (hbound : base + count ≤ s.frontier)
    (hsum : Fits w (∑ i ∈ Finset.range count, s.mem (base + i))) :
    iterationSafe prefixSumStep prefixSumStepSafe w base count (0, 0) s ∧
    Memory.FramedTriple w s (prefixSumProg base count) (2 * count) (Set.Ico base (base + count))
      fun res s' =>
        res = ∑ i ∈ Finset.range count, s.mem (base + i) ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        ∀ j < count, s'.mem (base + j) = ∑ i ∈ Finset.range j, s.mem (base + i) := by
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (s := s) (c := 2)
    (S := Set.Ico base (base + count)) (body := prefixSumStep) (safe := prefixSumStepSafe)
    (d := base) (n := count) (a₀ := (0, 0))
    (Q := fun a s' =>
      a.2 = ∑ i ∈ Finset.range count, s.mem (base + i) ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      ∀ j < count, s'.mem (base + j) = ∑ i ∈ Finset.range j, s.mem (base + i))
    (fun k a t =>
      a.1 = k ∧ a.2 = ∑ i ∈ Finset.range k, s.mem (base + i) ∧
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < k, t.mem (base + j) = ∑ i ∈ Finset.range j, s.mem (base + i)) ∧
      (∀ i, k ≤ i → i < count → t.mem (base + i) = s.mem (base + i)))
    ⟨rfl, by simp, rfl, hwf, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk ⟨idx, acc⟩ t ⟨hidx, hacc, htfr, hwt, hpref, hrest⟩ _ => by
      dsimp only at hidx hacc
      subst idx
      have hcur : t.mem (base + k) = s.mem (base + k) := hrest k le_rfl hk
      have hacc_next : acc + t.mem (base + k) = ∑ i ∈ Finset.range (k + 1), s.mem (base + i) := by
        rw [hacc, hcur, Finset.sum_range_succ]
      have hfit_acc : Fits w acc :=
        hsum.of_le (hacc ▸ Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
      have hfit_next : Fits w (acc + t.mem (base + k)) :=
        hsum.of_le (hacc_next ▸ Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
      refine ⟨⟨hcnt.of_le (by omega), hfit_next⟩, ?_⟩
      dsimp only [prefixSumStep]
      framed_triple
      have hwf_next : Memory.WellFormed w ⟨Function.update t.mem (base + k) acc, t.frontier⟩ :=
        hwt.step (o := Memory.Op.write (base + k) acc) ⟨by omega, hfit_acc⟩
      exact ⟨rfl, hacc_next, htfr, hwf_next,
        fun j hj => by grind [Function.update_apply],
        fun i hik hic => by grind [Function.update_apply]⟩)
    fun _ _ ⟨_, hres, htfr, hwf', hpref, _⟩ _ => ⟨hres, htfr, hwf', hpref⟩
  refine ⟨hsafe, ?_⟩
  unfold prefixSumProg
  framed_triple
  exact clientResult_width _ _ _ ▸ clientState_width _ _ _ ▸ hloop.post

/-- Framed specification for `prefixSumProg`: computes the in-place exclusive prefix sum over
`[base, base + count)`, returns the total sum `∑ i ∈ Finset.range count, s.mem (base + i)`,
preserves frontier and all cells outside `[base, base + count)`, costs at most `2 * count`, and
preserves `WellFormed`. -/
theorem prefixSumProg_spec {w base count : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hcnt : Fits w count) (hbound : base + count ≤ s.frontier)
    (hsum : Fits w (∑ i ∈ Finset.range count, s.mem (base + i))) :
    Memory.FramedTriple w s (prefixSumProg base count) (2 * count) (Set.Ico base (base + count))
      fun res s' =>
        res = ∑ i ∈ Finset.range count, s.mem (base + i) ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        ∀ j < count, s'.mem (base + j) = ∑ i ∈ Finset.range j, s.mem (base + i) :=
  (prefixSum_loop_spec hwf hcnt hbound hsum).2

/-- Uniform `Realizes .exact` certificate for `prefixSumProg` with `work = 0`. -/
theorem realizes_prefixSumProg :
    Realizes .exact (fun d : ℕ × ℕ => prefixSumProg d.1 d.2)
      WordEncoding.encode WordEncoding.encode
      (fun w d s => d.1 + d.2 ≤ s.frontier ∧
        Fits w (∑ i ∈ Finset.range d.2, s.mem (d.1 + i)))
      (fun _ _ => 0) := by
  realize [realizes_prefixSumStep]
  exact iterationSafe_imp (prefixSum_loop_spec hmem (hwords 1) h.1 h.2).1
    (fun _ => rfl) (fun _ _ hs => hs)

/-! ## Uniform realization and framed specs for `Memory.allocBlock` / `Memory.allocBlockDirty` -/

/-- Uniform `Realizes .exact` certificate for `Memory.allocBlock` with `work = 0`. -/
theorem realizes_allocBlock :
    Realizes .exact Memory.allocBlock WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold Memory.allocBlock
  realize

/-- Framed specification for `Memory.allocBlock`: costs `size + 1`, preserves all cells below
`s.frontier` (`Memory.Modifies ∅`), returns `⟨s.frontier, size⟩` allocated and zeroed, preserves
`WellFormed`, and guarantees disjointness from every block previously allocated in `s`. -/
theorem allocBlock_spec {w size : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfit : Fits w (s.frontier + size)) :
    Memory.FramedTriple w s (Memory.allocBlock size) (size + 1) ∅ fun b s' =>
      b = ⟨s.frontier, size⟩ ∧
      b.Allocated s' ∧
      Memory.WellFormed w s' ∧
      (∀ j < size, s'.mem (b.base + j) = 0) ∧
      ∀ b' : Block, b'.Allocated s → b'.Disjoint b := by
  refine Memory.FramedTriple.mono
    (Memory.FramedTriple.allocBlock_bind (c := 0) hfit (Memory.FramedTriple.pure ?_))
    (Nat.zero_add _).le fun _ _ h => h
  exact ⟨rfl, le_rfl, hwf.step (o := .alloc size) hfit,
    fun j hj => clear_of_owns (Block.owns_add (b := ⟨s.frontier, size⟩) hj),
    fun b' hb' => Block.disjoint_of_allocated_frontier hb' size⟩

/-- Uniform `Realizes .exact` certificate for `Memory.allocBlockDirty` with `work = 0`. -/
theorem realizes_allocBlockDirty :
    Realizes .exact Memory.allocBlockDirty WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold Memory.allocBlockDirty
  realize

/-- Framed specification for `Memory.allocBlockDirty` under `Memory.ZeroAbove s`: costs `1`,
modifies nothing below `s.frontier` (`Memory.Modifies ∅`), returns `⟨s.frontier, size⟩` allocated
and zeroed, preserves `WellFormed` and `ZeroAbove`, and guarantees disjointness from every block
previously allocated in `s`. -/
theorem allocBlockDirty_spec {w size : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hz : Memory.ZeroAbove s) (hfit : Fits w (s.frontier + size)) :
    Memory.FramedTriple w s (Memory.allocBlockDirty size) 1 ∅ fun b s' =>
      b = ⟨s.frontier, size⟩ ∧
      b.Allocated s' ∧
      Memory.WellFormed w s' ∧
      Memory.ZeroAbove s' ∧
      (∀ j < size, s'.mem (b.base + j) = 0) ∧
      ∀ b' : Block, b'.Allocated s → b'.Disjoint b := by
  refine Memory.FramedTriple.allocBlockDirty_bind (c := 0) hfit (Memory.FramedTriple.pure ?_)
  refine ⟨rfl, le_rfl, hwf.step (o := .allocDirty size) hfit, hz.allocDirty size,
    fun j hj => hz (s.frontier + j) (by omega), fun b' hb' => ?_⟩
  exact Block.disjoint_of_allocated_frontier hb' size

end Cslib.WordRAM.Realization
