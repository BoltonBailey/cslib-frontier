/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeJobMass
import CslibFrontier.Computability.Program.Contains

/-!
# Multiplicity from a binary integer in memory

A compressor matrix entry can require many words. Read its bits in little-endian
order. At each bit one path tests the bit and two paths continue at the next bit.
The total multiplicity therefore satisfies the same recurrence as binary decoding.

## Main definitions

* `bitMultiplicityGate` is a fixed ten-instruction block with a continuation address.

## Main results

* `bitMultiplicityGate_weight` computes the total path weight at the block entrance.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs

variable {r : ℕ}

/-- Branch on a binary multiplicity occupying the memory interval from `ptr` to `stop`.
Both endpoints are registers. The stop address is exclusive. -/
@[expose] def bitMultiplicityGate (ptr stop draw one zero : Fin r) (pc entry : ℕ) :
    List (Instruction .exact r) :=
  [.native (.branch (.lt ptr stop) (pc + 2)),
   .native (.halt zero),
   .native (.rand draw one),
   .native (.branch (.lt zero draw) (pc + 7)),
   .native (.op (.load draw ptr)),
   .native (.branch (.lt zero draw) entry),
   .native (.halt zero),
   .native (.rand draw one),
   .native (.op (.exactBin .add ptr ptr one)),
   .native (.jump pc)]

variable {w pc entry : ℕ} {program : List (Instruction .exact r)}
  {ptr stop draw one zero : Fin r}

/-- A public `width`-bit entry multiplies the weight of the continuation by its
value. The code is fixed before the width or the entry is known. -/
theorem bitMultiplicityGate_weight {M : Type*} [AddMonoid M]
    (x : Data r) (n width fuel budget : ℕ)
    (f : Option (JobPath r) → M) (a : M)
    (h : Cslib.Program.Contains program pc (bitMultiplicityGate ptr stop draw one zero pc entry))
    (hu : x.regs one = 1) (hz : x.regs zero = 0)
    (hpd : ptr ≠ draw) (hsd : stop ≠ draw)
    (hod : one ≠ draw) (hop : one ≠ ptr) (hzd : zero ≠ draw) (hzp : zero ≠ ptr)
    (hf : Fits w (x.regs stop))
    (hlen : x.regs ptr + width = x.regs stop) (hsize : n < 2 ^ width)
    (hm : ∀ i < width, x.mem (x.regs ptr + i) = (n.testBit i).toNat)
    (ht : budget + 6 * width + 2 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (hn : ∀ (y : Data r) (t : ℕ), budget ≤ t → y.mem = x.mem →
      (∀ j, j ≠ ptr → j ≠ draw → y.regs j = x.regs j) →
      jobMass w program f t entry y = a) :
    jobMass w program f fuel pc x = n • a := by
  unfold bitMultiplicityGate at h
  induction width generalizing x n fuel with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ fuel by omega)
    rw [pow_zero] at hsize
    rw [jobMass.of_emission f _ (Emission.branch x (.lt ptr stop) h.head)]
    simp only [Cond.holds_lt]
    rw [ite_eq_right (by omega),
      jobMass.halt f x _ (h.fetch 1), hz, hr]
    simp [show n = 0 by omega]
  | succ width ih =>
    rw [pow_succ] at hsize
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ fuel by omega)
    have tail : budget + 6 * width + 2 ≤ t := by omega
    have hw : Fits w 1 := hf.of_le (by omega)
    have hsp : stop ≠ ptr := by
      rintro rfl
      omega
    have hb : x.mem (x.regs ptr) = (n.testBit 0).toNat := hm 0 (Nat.succ_pos _)
    -- Each continuation skips the low bit, leaving the quotient encoded in memory.
    have step (k : ℕ) : jobMass w program f (t + 2) (pc + 8)
        ((x.set draw 1).set draw k) = (n / 2) • a := by
      let y := (x.set draw 1).set draw k
      have yp : y.regs ptr = x.regs ptr := by simp [y, hpd]
      have yu : y.regs one = 1 := by simp [y, hod, hu]
      have fit : Fits w (y.regs ptr + 1) := hf.of_le (by omega)
      have inc : (Op.exactBin .add ptr ptr one).eval w y =
          some (y.set ptr (y.regs ptr + 1)) := by
        rw [Op.eval_exactBin, yu, BinOp.evalExact]
        exact Data.put_of_fits fit
      rw [jobMass.of_emission f _ (Emission.op (h.fetch 8) inc),
        jobMass.of_emission f t (Emission.jump _ (h.fetch 9))]
      let z := y.set ptr (y.regs ptr + 1)
      have fr (j : Fin r) (jp : j ≠ ptr) (jd : j ≠ draw) : z.regs j = x.regs j := by
        simp [z, y, jp, jd]
      have zp : z.regs ptr = x.regs ptr + 1 := by simp [z, yp]
      have zs := fr stop hsp hsd
      refine ih z (n / 2) t ((fr one hop hod).trans hu) ((fr zero hzp hzd).trans hz)
        (zs.symm ▸ hf) (by omega) (by omega) ?_ tail ?_
      · intro i hi
        rw [zp, Nat.add_assoc, Nat.add_comm 1 i, Nat.testBit_div_two]
        exact hm (i + 1) (Nat.succ_lt_succ hi)
      · exact fun u t' ht' hm' he => hn u t' ht' hm' fun j jp jd =>
          (he j jp jd).trans (fr j jp jd)
    have test : jobMass w program f (t + 3) (pc + 4) (x.set draw 0) =
        (n.testBit 0).toNat • a := by
      rw [jobMass.of_emission f _ (Emission.op (h.fetch 4) (Op.eval_load ..)),
        jobMass.of_emission f _ (Emission.branch _ (.lt zero draw) (h.fetch 5))]
      simp only [Cond.holds_lt, Data.set_mem, Data.set_regs, Function.update_of_ne hpd, hb,
        Function.update_self, Function.update_of_ne hzd, hz]
      cases n.testBit 0
      · rw [ite_eq_right (by decide), jobMass.halt _ _ _ (h.fetch 6)]
        simp [hzd, hz, hr]
      · rw [ite_eq_left (by decide), Bool.toNat_true, one_smul]
        exact hn _ _ (by omega) rfl fun j _ jd => by simp [jd]
    rw [jobMass.of_emission f _ (Emission.branch x (.lt ptr stop) h.head)]
    simp only [Cond.holds_lt]
    rw [ite_eq_left (by omega),
      jobMass.coin_branch _ _ _ (h.fetch 2) (h.fetch 3) hu hz hzd hw]
    rw [test, jobMass.coin _ _ _ (h.fetch 7) (by simp [hod, hu]) hw, step, step,
      ← add_nsmul, ← add_nsmul,
      Nat.toNat_testBit, pow_zero, Nat.div_one, ← two_mul, Nat.mod_add_div]

end Cslib.WordRAM.RegisterTrace.BinaryChoice
