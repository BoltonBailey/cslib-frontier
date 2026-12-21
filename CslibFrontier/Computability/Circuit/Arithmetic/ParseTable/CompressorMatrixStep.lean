/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixTape
public import CslibFrontier.Computability.WordRAM.Trace.NativeIndexGate
public import CslibFrontier.Computability.WordRAM.Trace.NativeBitMultiplicity
import CslibFrontier.Computability.Program.Contains

/-!
# A native matrix step for the compressor tally

Choose a column with the index gate, compute the bit interval of its entry in the
specified row, and apply the multiplicity gate. The total continuation weight is the
row sum with natural multiplicities. Only the entries of this row need to fit.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.BinaryChoice

variable {r w pc entry : ℕ} {program : List (Instruction .exact r)}

/-- Slots 0 and 1 hold the new index and its limit. Slot 2 is the coin.
Slots 3 and 4 hold one and zero. Slots 5 through 7 hold the old index, matrix
address and entry width. Slots 8 and 9 delimit the selected entry. -/
@[expose] def matrixStep (R : Fin 10 ↪ Fin r) (pc entry : ℕ) : List (Instruction .exact r) :=
  indexGate (R 0) (R 1) (R 2) (R 3) (R 4) pc (pc + 6) ++
    [.native (.op (.exactBin .mul (R 8) (R 1) (R 5))),
     .native (.op (.exactBin .add (R 8) (R 0) (R 8))),
     .native (.op (.exactBin .mul (R 8) (R 7) (R 8))),
     .native (.op (.exactBin .add (R 8) (R 6) (R 8))),
     .native (.op (.exactBin .add (R 9) (R 8) (R 7)))] ++
    bitMultiplicityGate (R 8) (R 9) (R 2) (R 3) (R 4) (pc + 11) entry

variable {s b d width : ℕ} {M : Type*} [AddCommMonoid M]

private theorem exactBin (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    {bin : BinOp} {dst i j : Fin r} {a : ℕ}
    (h : program[pc]? = some (.native (.op (.exactBin bin dst i j))))
    (he : bin.evalExact (x.regs i) (x.regs j) = some a) (hf : Fits w a) :
    jobMass w program f (t + 1) pc x = jobMass w program f t (pc + 1) (x.set dst a) := by
  have eval : (Op.exactBin bin dst i j).eval w x = some (x.set dst a) := by
    rw [Op.eval_exactBin, he]
    exact Data.put_of_fits hf
  exact jobMass.of_emission f t (Emission.op h eval)

/-- Given a continuation of weight `a v` at each next index, execute exactly
the dot product of the selected row with these weights. -/
theorem matrixStep_weight {base : ℕ} (R : Fin 10 ↪ Fin r)
    (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ))
    (i : Fin s) (e : Fin b) (u : Fin d)
    (hpos : 0 < width) (hval : ∀ v, Fits width ((rows i).getD e.val 0 u v))
    (x : Data r) (fuel budget : ℕ) (f : Option (JobPath r) → M) (a : Fin d → M)
    (h : Cslib.Program.Contains program pc (matrixStep R pc entry))
    (hinit : x.regs (R 0) = 0) (hd : x.regs (R 1) = d)
    (hu : x.regs (R 3) = 1) (hz : x.regs (R 4) = 0) (hrow : x.regs (R 5) = u.val)
    (hbase : x.regs (R 6) = matrixAddress base d width b i.val e.val)
    (hbits : x.regs (R 7) = width)
    (hf : Fits w (base + (tableWords rows b width).length))
    (hread : ∀ k, ∀ hk : k < (tableWords rows b width).length,
      x.mem (base + k) = (tableWords rows b width)[k])
    (ht : budget + 5 * d + 6 * width + 9 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (hn : ∀ (v : Fin d) (y : Data r) (t : ℕ), budget ≤ t → y.mem = x.mem →
      y.regs (R 0) = v.val →
      (∀ j, j ≠ R 0 → j ≠ R 2 → j ≠ R 8 → j ≠ R 9 → y.regs j = x.regs j) →
      jobMass w program f t entry y = a v) :
    jobMass w program f fuel pc x =
      ∑ v, (rows i).getD e.val 0 u v • a v := by
  unfold matrixStep at h
  have hi := h.append_left.append_left
  have ha := h.append_left.append_right
  change Cslib.Program.Contains program (pc + 6) _ at ha
  have hb := h.append_right
  change Cslib.Program.Contains program (pc + 11) _ at hb
  have ne {j k : Fin 10} (hjk : j ≠ k) : R j ≠ R k := fun he => hjk (R.injective he)
  have hdf : Fits w d := by
    have hs := Nat.zero_lt_of_lt i.isLt
    have hb := Nat.zero_lt_of_lt e.isLt
    have hd := Nat.zero_lt_of_lt u.isLt
    apply hf.of_le
    rw [length_tableWords]
    exact le_trans ((Nat.le_mul_of_pos_left d (show 0 < s * b * d by positivity)).trans
      (Nat.le_mul_of_pos_right _ hpos)) (Nat.le_add_left ..)
  refine indexGate_weight x d fuel (budget + 6 * width + 7) f
    (fun v => (rows i).getD e.val 0 u v • a v) hi hu hz
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (hd.symm ▸ hdf)
    (by omega) (by omega) hr ?_
  intro v y t htime hm hy hkeep
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ t by omega)
  rw [hinit, Nat.zero_add] at hy
  have fit : Fits w (base + entryOffset width i e u v + width) := by
    apply hf.of_le
    rw [Nat.add_assoc, length_tableWords]
    exact Nat.add_le_add_left (entryOffset_end_le width i e u v) _
  let pos := v.val + d * u.val
  -- Every intermediate address calculation fits below the selected entry's endpoint.
  have hoff := entryAddress_eq base width i e u v
  have hf₄ : Fits w (base + entryOffset width i e u v) := fit.of_le (Nat.le_add_right ..)
  have hf₃ : Fits w (width * pos) := hf₄.of_le (hoff.symm ▸ Nat.le_add_left ..)
  have hf₂ : Fits w pos := hf₃.of_le (Nat.le_mul_of_pos_left _ hpos)
  have hf₁ : Fits w (d * u.val) := hf₂.of_le (Nat.le_add_left ..)
  have kept (k : Fin 10) (h0 : k ≠ 0 := by decide) (h2 : k ≠ 2 := by decide) :=
    hkeep (R k) (ne h0) (ne h2)
  change jobMass w program f (t + 5) (pc + 6) y = _
  erw [exactBin f _ _ ha.head (by rw [kept 1, kept 5, hd, hrow]; rfl) hf₁,
    exactBin f _ _ (ha.fetch 1) (by
      simp [R.injective.eq_iff, hy, pos, BinOp.evalExact]) hf₂,
    exactBin f _ _ (ha.fetch 2) (by
      simp [R.injective.eq_iff, kept 7, hbits, BinOp.evalExact]) hf₃,
    exactBin f _ _ (ha.fetch 3) (by
      simp [R.injective.eq_iff, kept 6, hbase, BinOp.evalExact, hoff, pos]) hf₄,
    exactBin f _ _ (ha.fetch 4) (by
      simp [R.injective.eq_iff, kept 7, hbits, BinOp.evalExact]) fit]
  refine bitMultiplicityGate_weight _ _ width t budget f (a v) hb ?_ ?_
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) ?_ ?_ (hval v) ?_ (by omega) hr ?_
  · simpa [R.injective.eq_iff] using (kept 3).trans hu
  · simpa [R.injective.eq_iff] using (kept 4).trans hz
  · simpa [R.injective.eq_iff] using fit
  · simp [R.injective.eq_iff]
  · intro k hk
    simpa [R.injective.eq_iff, hm] using read_tableWords rows hread i e u v ⟨k, hk⟩
  · intro z t' ht' hm' hrest
    refine hn v z t' ht' (hm'.trans hm) ?_ ?_
    · rw [hrest _ (ne (by decide)) (ne (by decide))]
      simp [R.injective.eq_iff, hy]
    · intro j h0 h2 h8 h9
      rw [hrest j h8 h2]
      simp [h8, h9, hkeep j h0 h2]

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
