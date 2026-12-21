/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeJobMass

/-!
# Choose a register index by binary branching

The six instructions in `indexGate` test a half-open interval and draw one bit
at a time. Each index has exactly one path to the continuation. The remaining
path rejects. These paths need not have the same number of draws.

## Main results

* `Cslib.WordRAM.RegisterTrace.BinaryChoice.indexGate_weight` sums the continuation
  weights, including for an empty interval.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs

variable {r : ℕ} {M : Type*} [AddCommMonoid M]

/-- A one bit selects the current index. A zero bit advances to the next index.
Running out of indices rejects. The limit register holds the exclusive upper bound. -/
@[expose] def indexGate (idx limit draw one zero : Fin r) (pc entry : ℕ) :
    List (Instruction .exact r) :=
  [.native (.branch (.lt idx limit) (pc + 2)),
   .native (.halt zero),
   .native (.rand draw one),
   .native (.branch (.lt zero draw) entry),
   .native (.op (.exactBin .add idx idx one)),
   .native (.jump pc)]

variable {w pc entry : ℕ} {program : List (Instruction .exact r)}
  {idx limit draw one zero : Fin r}

/-- The continuation is called once at each index in the half-open interval
starting at the current counter and ending at the limit. This also covers
an empty interval and dimensions that are not powers of two. -/
theorem indexGate_weight (x : Data r) (d fuel budget : ℕ)
    (f : Option (JobPath r) → M) (a : Fin d → M)
    (h : Cslib.Program.Contains program pc (indexGate idx limit draw one zero pc entry))
    (hu : x.regs one = 1) (hz : x.regs zero = 0)
    (hid : idx ≠ draw) (hld : limit ≠ draw)
    (hod : one ≠ draw) (hoi : one ≠ idx) (hzd : zero ≠ draw) (hzi : zero ≠ idx)
    (hf : Fits w (x.regs limit))
    (hlen : x.regs idx + d = x.regs limit) (ht : budget + 5 * d + 2 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (hn : ∀ (i : Fin d) (y : Data r) (t : ℕ), budget ≤ t → y.mem = x.mem →
      y.regs idx = x.regs idx + i.val →
      (∀ j, j ≠ idx → j ≠ draw → y.regs j = x.regs j) →
      jobMass w program f t entry y = a i) :
    jobMass w program f fuel pc x = ∑ i, a i := by
  unfold indexGate at h
  have coin := h.cons_tail.cons_tail
  have advance := coin.cons_tail.cons_tail
  induction d generalizing x fuel with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ fuel by omega)
    rw [jobMass.of_emission f _ (Emission.branch x (.lt idx limit) h.head)]
    simp only [Cond.holds_lt]
    rw [ite_eq_right (by omega),
      jobMass.halt f x _ h.cons_tail.head, hz, hr]
    simp
  | succ d ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ fuel by omega)
    have tail : budget + 5 * d + 2 ≤ t := by omega
    have hw : Fits w 1 := hf.of_le (by omega)
    have hli : limit ≠ idx := by
      rintro rfl
      omega
    let y := x.set draw 0
    have yi : y.regs idx = x.regs idx := by simp [y, hid]
    have yu : y.regs one = 1 := by simp [y, hod, hu]
    have fit : Fits w (y.regs idx + 1) := hf.of_le (by omega)
    let z := y.set idx (y.regs idx + 1)
    have next : jobMass w program f (t + 2) (pc + 4) y = ∑ i : Fin d, a i.succ := by
      have inc : (Op.exactBin .add idx idx one).eval w y = some z := by
        rw [Op.eval_exactBin, yu, BinOp.evalExact]
        exact Data.put_of_fits fit
      rw [jobMass.of_emission f _ (Emission.op advance.head inc),
        jobMass.of_emission f t (Emission.jump _ advance.cons_tail.head)]
      have zi : z.regs idx = x.regs idx + 1 := by simp [z, yi]
      have frame (j : Fin r) (hj : j ≠ idx) (hd : j ≠ draw) : z.regs j = x.regs j := by
        simp [z, y, hj, hd]
      have zl := frame limit hli hld
      refine ih z t (fun i => a i.succ) ((frame one hoi hod).trans hu)
        ((frame zero hzi hzd).trans hz) (zl.symm ▸ hf) (by omega) tail ?_
      intro i u t' htime hm hi hrest
      exact hn i.succ u t' htime hm (by simp only [Fin.val_succ]; omega)
        fun j hj hd => (hrest j hj hd).trans (frame j hj hd)
    have take : jobMass w program f (t + 2) entry (x.set draw 1) = a 0 :=
      hn 0 _ _ (by omega) rfl (by simp [hid]) fun j _ hj => by simp [hj]
    rw [jobMass.of_emission f _ (Emission.branch x (.lt idx limit) h.head)]
    simp only [Cond.holds_lt]
    rw [ite_eq_left (by omega),
      jobMass.coin_branch _ _ _ coin.head coin.cons_tail.head hu hz hzd hw]
    rw [next, take, Fin.sum_univ_succ, add_comm]

end Cslib.WordRAM.RegisterTrace.BinaryChoice
