/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixTape
public import CslibFrontier.Computability.WordRAM.Trace.NativeJobMass
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixPowers
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixStep
import CslibFrontier.Computability.Program.Contains

/-!
# A fixed native scan of the compressor matrix table

For each row the scan adds the claim counters and reads the low `b` bits of the sum.
A set bit executes the stored transition matrix. A clear bit skips it.
`matrixScan_weight` relates the resulting job mass to a matrix path count. The scan
starts and ends at the same distinguished vertex. Counts need only fit a machine word.
A caller using the full exponent must establish that the selected bit width suffices.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.BinaryChoice

variable {r w pc entry : ℕ} {program : List (Instruction .exact r)}

variable {s b d width base counters J : ℕ} {M : Type*} [AddCommMonoid M]

/-- The first ten registers implement a single matrix transition. -/
private def stepRegs (R : Fin 19 ↪ Fin r) : Fin 10 ↪ Fin r :=
  (Fin.castLEEmb (by decide)).trans R

/-- Process one exponent in little-endian order. Registers 12 and 13 hold the
residual exponent and bit count. Register 15 holds the stride, 16 holds two. -/
private def scanRow (R : Fin 19 ↪ Fin r) (pc next : ℕ) : List (Instruction .exact r) :=
  [.native (.branch (.lt (R 4) (R 13)) (pc + 2)),
   .native (.jump next),
   .native (.op (.copy (R 0) (R 4))),
   .native (.op (.exactBin .mod (R 2) (R 12) (R 16))),
   .native (.branch (.lt (R 4) (R 2)) (pc + 11)),
   .native (.op (.exactBin .div (R 12) (R 12) (R 16))),
   .native (.op (.exactBin .sub (R 13) (R 13) (R 3))),
   .native (.op (.exactBin .add (R 6) (R 6) (R 15))),
   .native (.jump pc),
   .native (.op (.copy (R 5) (R 0))),
   .native (.jump (pc + 5))] ++ matrixStep (stepRegs R) (pc + 11) (pc + 9)

/-- The claim interval is in registers 10 and 11, the exponent width in
register 14 and the distinguished index in register 17. Register 18 holds the job count. -/
def matrixScan (R : Fin 19 ↪ Fin r) (pc entry : ℕ) : List (Instruction .exact r) :=
  [.native (.branch (.lt (R 10) (R 11)) (pc + 3)),
   .native (.branch (.eq (R 5) (R 17)) entry),
   .native (.halt (R 4)),
   .native (.op (.copy (R 12) (R 4))),
   .native (.op (.copy (R 9) (R 18))),
   .native (.branch (.lt (R 4) (R 9)) (pc + 8)),
   .native (.op (.copy (R 13) (R 14))),
   .native (.jump (pc + 13)),
   .native (.op (.load (R 8) (R 10))),
   .native (.op (.exactBin .add (R 12) (R 12) (R 8))),
   .native (.op (.exactBin .add (R 10) (R 10) (R 3))),
   .native (.op (.exactBin .sub (R 9) (R 9) (R 3))),
   .native (.jump (pc + 5))] ++ scanRow R (pc + 13) pc

/-- The scan block has constant length in any register bank. -/
theorem length_matrixScan (R : Fin 19 ↪ Fin r) :
    (matrixScan R pc entry).length = 45 := by
  unfold matrixScan scanRow
  rfl

private def fixed : List (Fin 19) := [1, 3, 4, 7, 11, 14, 15, 16, 17, 18]

private structure Kept (R : Fin 19 ↪ Fin r) (x y : Data r) : Prop where
  mem : y.mem = x.mem
  outside : ∀ j, (∀ i, j ≠ R i) → y.regs j = x.regs j
  keep : ∀ i ∈ fixed, y.regs (R i) = x.regs (R i)

private theorem Kept.set {R : Fin 19 ↪ Fin r} {x y : Data r} (h : Kept R x y)
    (i : Fin 19) (a : ℕ) (hi : i ∉ fixed := by decide) : Kept R x (y.set (R i) a) where
  mem := h.mem
  outside j hj := by simp [hj i, h.outside j hj]
  keep k hk := by simp [R.injective.eq_iff, show k ≠ i from fun e => hi (e ▸ hk), h.keep k hk]

/-- A rectangular table whose entries are representable at the stored bit width. -/
structure TableFits (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (b width : ℕ) : Prop where
  /-- Each row contains one matrix per exponent bit. -/
  length : ∀ i, (rows i).length = b
  /-- The multiplicity gate reads a nonempty interval. -/
  pos : 0 < width
  /-- The tape stores each entry without truncation. -/
  entry : ∀ (i : Fin s) (e : Fin b) (u v : Fin d), Fits width ((rows i).getD e.val 0 u v)

/-- View the matrix tape as one stride per exponent bit in each row. -/
theorem length_tableWords_stride {rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)} :
    (tableWords rows b width).length = s * b * (width * (d * d)) := by
  rw [length_tableWords, Nat.mul_comm width]
  simp only [Nat.mul_assoc]

private theorem addr_fits {rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)}
    (hf : Fits w (base + (tableWords rows b width).length)) (i : Fin s) {k : ℕ} (hk : k ≤ b) :
    Fits w (matrixAddress base d width b i.val k) :=
  hf.of_le <| by
    rw [length_tableWords_stride, matrixAddress]
    refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
    exact (Nat.add_le_add_right hk _).trans
      (by simpa [Nat.mul_succ, Nat.add_comm, Nat.mul_comm s] using Nat.mul_le_mul_left b i.isLt)

/-- Registers and memory on entry. `J` consecutive counts supply each exponent.
With no counters, every exponent vanishes and the loop exits immediately. -/
structure ScanInput (w : ℕ) (R : Fin 19 ↪ Fin r) (x : Data r)
    (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (t : Fin s → ℕ)
    (j : Fin d) (b width base counters J : ℕ) : Prop where
  /-- Rectangular rows with representable entries. -/
  rowsFit : TableFits rows b width
  /-- Matrix dimension. -/
  dim : x.regs (R 1) = d
  /-- Unit increment. -/
  one : x.regs (R 3) = 1
  /-- Zero for tests and rejection. -/
  zero : x.regs (R 4) = 0
  /-- Initial vertex. -/
  start : x.regs (R 5) = j.val
  /-- Initial matrix address. -/
  table : x.regs (R 6) = base
  /-- Bits per matrix entry. -/
  bits : x.regs (R 7) = width
  /-- Next counter to read. -/
  ptr : x.regs (R 10) = counters
  /-- Exclusive end of the counters. -/
  stop : x.regs (R 11) = counters + s * J
  /-- Counters per row. -/
  jobs : x.regs (R 18) = J
  /-- Exponent bits per row. -/
  count : x.regs (R 14) = b
  /-- Cells per matrix. -/
  stride : x.regs (R 15) = width * (d * d)
  /-- Radix for the bit loop. -/
  two : x.regs (R 16) = 2
  /-- Required final vertex. -/
  target : x.regs (R 17) = j.val
  /-- The end of the matrix tape fits. -/
  tableFits : Fits w (base + (tableWords rows b width).length)
  /-- The end of the counter array fits. -/
  counterFits : Fits w (counters + s * J)
  /-- Every running counter sum is bounded by a fitting final sum. -/
  exponentFits : ∀ i, Fits w (t i)
  /-- Matrix data at the specified base. -/
  read : ∀ k, ∀ hk : k < (tableWords rows b width).length,
    x.mem (base + k) = (tableWords rows b width)[k]
  /-- The stored counts sum to the stated exponents. -/
  exponent : ∀ i : Fin s, (∑ l : Fin J, x.mem (counters + i.val * J + l.val)) = t i

-- One counter selects a one-by-one matrix with entry one. The two memory cells
-- hold the sole matrix bit and the counter respectively.
private example :
    let rows : Fin 1 → List (Matrix (Fin 1) (Fin 1) ℕ) := fun _ => [Matrix.of fun _ _ => 1]
    let tape := tableWords rows 1 1
    ScanInput 2 (Function.Embedding.refl _)
      ⟨![0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1], fun k => tape.getD k 1⟩
      rows (fun _ => 1) (0 : Fin 1) 1 1 0 1 1 := by
  intro rows tape
  refine ⟨⟨fun _ => rfl, by decide, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, ?_, by decide, fun _ => by decide, ?_, ?_⟩
  · intro i e u v
    fin_cases e
    exact show Fits 1 1 by decide
  · rw [length_tableWords]
    decide
  · intro k hk
    simp [tape, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  · intro i
    have h : tape.length = 1 := length_tableWords rows
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show tape.length ≤ 1 from h.le)]

variable {R : Fin 19 ↪ Fin r} {x : Data r} {j : Fin d}
  {rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)} {t : Fin s → ℕ}

-- Every loop maintains the current vertex, matrix address and claim cursor.
private structure Cursor (R : Fin 19 ↪ Fin r) (x y : Data r)
    (u : Fin d) (a c : ℕ) : Prop extends Kept R x y where
  vertex : y.regs (R 5) = u.val
  address : y.regs (R 6) = a
  counter : y.regs (R 10) = c

private theorem Cursor.set {y : Data r} {u : Fin d} {a c : ℕ}
    (h : Cursor R x y u a c) (i : Fin 19) (val : ℕ)
    (hi : i ∉ fixed ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 10 := by decide) :
    Cursor R x (y.set (R i) val) u a c :=
  ⟨h.toKept.set i val hi.1, by simp [R.injective.ne hi.2.1.symm, h.vertex],
    by simp [R.injective.ne hi.2.2.1.symm, h.address],
    by simp [R.injective.ne hi.2.2.2.symm, h.counter]⟩

-- The bit loop additionally tracks the residual exponent and unprocessed width.
private structure BitState (R : Fin 19 ↪ Fin r) (x y : Data r)
    (u : Fin d) (a c n m : ℕ) : Prop extends Cursor R x y u a c where
  exponent : y.regs (R 12) = n
  remaining : y.regs (R 13) = m

private theorem splitFuel {budget cost fuel : ℕ} (h : budget + cost ≤ fuel) :
    ∃ t, fuel = t + cost ∧ budget ≤ t :=
  ⟨fuel - cost, by omega, by omega⟩

private theorem fetch_inst {block : List (Instruction .exact r)} {inst : Instruction .exact r}
    (h : Cslib.Program.Contains program pc block) (k : ℕ) (hk : block[k]? = some inst := by rfl) :
    program[pc + k]? = some inst :=
  (h.fetch k (List.getElem?_eq_some_iff.mp hk).1).trans hk

private theorem step_jump {n tgt : ℕ} (f : Option (JobPath r) → M) (y : Data r)
    (hf : program[pc]? = some (.native (.jump tgt))) :
    jobMass w program f (n + 1) pc y = jobMass w program f n tgt y :=
  jobMass.of_emission f n (Emission.jump y hf)

private theorem step_op {n : ℕ} {o : Op .exact r} {y z : Data r}
    (f : Option (JobPath r) → M) (hf : program[pc]? = some (.native (.op o)))
    (he : o.eval w y = some z) :
    jobMass w program f (n + 1) pc y = jobMass w program f n (pc + 1) z :=
  jobMass.of_emission f n (Emission.op hf he)

private theorem step_branch {n tgt : ℕ} {c : Cond r} (f : Option (JobPath r) → M) (y : Data r)
    (hf : program[pc]? = some (.native (.branch c tgt))) :
    jobMass w program f (n + 1) pc y =
      jobMass w program f n (if c.Holds y then tgt else pc + 1) y :=
  jobMass.of_emission f n (Emission.branch y c hf)

private theorem step_branch_true {n tgt : ℕ} {c : Cond r} (f : Option (JobPath r) → M) (y : Data r)
    (hf : program[pc]? = some (.native (.branch c tgt))) (hc : c.Holds y) :
    jobMass w program f (n + 1) pc y = jobMass w program f n tgt y :=
  (step_branch f y hf).trans (by simp [hc])

private theorem step_branch_false {n tgt : ℕ} {c : Cond r} (f : Option (JobPath r) → M) (y : Data r)
    (hf : program[pc]? = some (.native (.branch c tgt))) (hc : ¬ c.Holds y) :
    jobMass w program f (n + 1) pc y = jobMass w program f n (pc + 1) y :=
  (step_branch f y hf).trans (by simp [hc])

private theorem advance_bit (H : ScanInput w R x rows t j b width base counters J)
    (i : Fin s) (k m n c : ℕ) (hk : k + (m + 1) = b) (hn : Fits w n)
    (u : Fin d) (y : Data r) (fuel : ℕ) (f : Option (JobPath r) → M) (a : M)
    (h : Cslib.Program.Contains program pc (scanRow R pc entry))
    (hy : BitState R x y u (matrixAddress base d width b i.val k) c n (m + 1))
    (next : ∀ z : Data r, BitState R x z u (matrixAddress base d width b i.val (k + 1)) c
      (n / 2) m → jobMass w program f fuel pc z = a) :
    jobMass w program f (fuel + 4) (pc + 5) y = a := by
  have body := h.append_left
  have hd := hn.of_le (Nat.div_le_self n 2)
  have hb : Fits w m := H.tableFits.of_le <| by
    rw [length_tableWords_stride]
    have := Nat.zero_lt_of_lt j.isLt
    have := H.rowsFit.pos
    exact (show m ≤ b by omega).trans <| (Nat.le_mul_of_pos_left b
      (Nat.zero_lt_of_lt i.isLt)).trans <| (Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_add_left _ _)
  have hf := addr_fits H.tableFits i (show k + 1 ≤ b by omega)
  have hadd : matrixAddress base d width b i.val (k + 1) =
      matrixAddress base d width b i.val k + width * (d * d) := by
    rw [matrixAddress, matrixAddress, Nat.add_right_comm k 1, Nat.succ_mul, Nat.add_assoc]
  rw [jobMass.exactBin f _ _ (fetch_inst body 5)
      (by simp [hy.exponent, hy.keep 16 (by decide), H.two, BinOp.evalExact]) hd,
    jobMass.exactBin f _ _ (fetch_inst body 6) (by
      simp [R.injective.eq_iff, hy.remaining, hy.keep 3 (by decide), H.one, BinOp.evalExact]) hb,
    jobMass.exactBin f _ _ (fetch_inst body 7)
      (by simp [R.injective.eq_iff, hy.address, hy.keep 15 (by decide), H.stride,
        BinOp.evalExact, hadd]) hf,
    step_jump f _ (fetch_inst body 8)]
  refine next _ ⟨⟨((hy.toKept.set 12 _).set 13 _).set 6 _, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals simp [R.injective.eq_iff, hy.vertex, hy.counter]

private theorem selected_bit {c n m : ℕ} (H : ScanInput w R x rows t j b width base counters J)
    (i : Fin s) (e : Fin b) (u : Fin d) (y : Data r) (fuel budget : ℕ)
    (f : Option (JobPath r) → M) (a : Fin d → M)
    (h : Cslib.Program.Contains program pc (scanRow R pc entry))
    (hy : BitState R x y u (matrixAddress base d width b i.val e.val) c n m)
    (h0 : y.regs (R 0) = 0)
    (ht : budget + 5 * d + 6 * width + 11 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (next : ∀ (v : Fin d) (z : Data r) (l : ℕ), budget ≤ l →
      BitState R x z v (matrixAddress base d width b i.val e.val) c n m →
      jobMass w program f l (pc + 5) z = a v) :
    jobMass w program f fuel (pc + 11) y = ∑ v, (rows i).getD e.val 0 u v • a v := by
  have body := h.append_left
  refine matrixStep_weight (stepRegs R) rows i e u H.rowsFit.pos (H.rowsFit.entry i e u) y
    fuel (budget + 2) f a h.append_right h0 ((hy.keep 1 (by decide)).trans H.dim)
    ((hy.keep 3 (by decide)).trans H.one) ((hy.keep 4 (by decide)).trans H.zero)
    hy.vertex hy.address ((hy.keep 7 (by decide)).trans H.bits)
    H.tableFits (by rw [hy.mem]; exact H.read) (by omega) hr ?_
  intro v z l hl hm hv hs
  change z.regs (R 0) = v.val at hv
  change ∀ j, j ≠ R 0 → j ≠ R 2 → j ≠ R 8 → j ≠ R 9 → z.regs j = y.regs j at hs
  have hreg (k : Fin 19) (hk : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 8 ∧ k ≠ 9 := by decide) :
      z.regs (R k) = y.regs (R k) :=
    hs _ (R.injective.ne hk.1) (R.injective.ne hk.2.1) (R.injective.ne hk.2.2.1)
      (R.injective.ne hk.2.2.2)
  have keep : Kept R x z :=
    ⟨hm.trans hy.mem, fun k hk => (hs k (hk 0) (hk 2) (hk 8) (hk 9)).trans (hy.outside k hk),
      fun k hk => (hreg k (by revert k; decide)).trans (hy.keep k hk)⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ l by omega)
  rw [step_op f (fetch_inst body 9) (Op.eval_copy ..), step_jump f _ (fetch_inst body 10)]
  refine next v _ l (by omega) ⟨⟨keep.set 5 _, by simp [hv], ?_, ?_⟩, ?_, ?_⟩
  all_goals simp [R.injective.eq_iff, hreg, hy.address, hy.counter, hy.exponent, hy.remaining]

/-- Worst-case clock for one exponent bit, including the full matrix step. -/
private def bitClock (d width : ℕ) := 5 * d + 6 * width + 20

private theorem scanRow_weight (H : ScanInput w R x rows t j b width base counters J)
    (i : Fin s) (k m n c : ℕ) (hk : k + m = b) (hn : Fits w n)
    (u : Fin d) (y : Data r) (fuel budget : ℕ) (f : Option (JobPath r) → M) (a : M)
    (tail : List (Matrix (Fin d) (Fin d) ℕ))
    (h : Cslib.Program.Contains program pc (scanRow R pc entry))
    (hy : BitState R x y u (matrixAddress base d width b i.val k) c n m)
    (ht : budget + m * bitClock d width + 2 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (next : ∀ (v : Fin d) (z : Data r) (l : ℕ), budget ≤ l →
      Cursor R x z v (matrixAddress base d width b i.val b) c →
      jobMass w program f l entry z = paths tail v j • a) :
    jobMass w program f fuel pc y =
      paths (select ((rows i).drop k) n ++ tail) u j • a := by
  have body := h.append_left
  induction m generalizing k n u y fuel
  all_goals have hz := (hy.keep 4 (by decide)).trans H.zero
  case zero =>
    rw [Nat.zero_mul, Nat.add_zero] at ht
    obtain ⟨l, rfl, left⟩ := splitFuel ht
    obtain rfl : k = b := by omega
    rw [step_branch_false f y body.head (by simp [Cond.holds_lt, hy.remaining, hz]),
      step_jump f y (fetch_inst body 1), List.drop_eq_nil_of_le (H.rowsFit.length i).le]
    exact next u y l left hy.toCursor
  case succ m ih =>
    have time : budget + m * bitClock d width + 6 + 5 * d + 6 * width + 11 + 4 ≤ fuel := by
      simp only [Nat.succ_mul, bitClock] at ht ⊢
      omega
    obtain ⟨l, rfl, enough⟩ := splitFuel time
    have hmod : Fits w (n % 2) := hn.of_le (Nat.mod_le _ _)
    rw [step_branch_true f y body.head (by simp [Cond.holds_lt, hy.remaining, hz]),
      step_op f (fetch_inst body 2) (Op.eval_copy ..), hz,
      jobMass.exactBin f _ _ (fetch_inst body 3)
        (by simp [R.injective.eq_iff, hy.exponent, hy.keep 16 (by decide), H.two, BinOp.evalExact])
        hmod,
      step_branch f _ (fetch_inst body 4)]
    simp only [Cond.holds_lt]
    let z := (y.set (R 0) 0).set (R 2) (n % 2)
    have hz' : BitState R x z u (matrixAddress base d width b i.val k) c n (m + 1) :=
      ⟨(hy.toCursor.set 0 0).set 2 (n % 2),
        by simp [z, R.injective.eq_iff, hy.exponent],
        by simp [z, R.injective.eq_iff, hy.remaining]⟩
    have hk' : k < (rows i).length := (H.rowsFit.length i).symm ▸ by omega
    rw [List.drop_eq_getElem_cons hk', select]
    let rest := select ((rows i).drop (k + 1)) (n / 2) ++ tail
    have adv (v : Fin d) (q : Data r) (l' : ℕ)
        (hl : budget + m * bitClock d width + 6 ≤ l')
        (hq : BitState R x q v (matrixAddress base d width b i.val k) c n (m + 1)) :
        jobMass w program f l' (pc + 5) q = paths rest v j • a := by
      obtain ⟨l', rfl, left⟩ :=
        splitFuel (budget := budget + m * bitClock d width + 2) (cost := 4) hl
      exact advance_bit H i k m n c hk hn v q l' f _ h hq fun q' hq' =>
        ih _ _ (by omega) (hn.of_le (Nat.div_le_self n 2)) v q' l' hq' left
    have htest : z.regs (R 4) < z.regs (R 2) ↔ n % 2 = 1 := by
      have : z.regs (R 4) = 0 ∧ z.regs (R 2) = n % 2 := by simp [z, R.injective.eq_iff, hz]
      omega
    change jobMass w program f l (if z.regs (R 4) < z.regs (R 2) then pc + 11 else _) z = _
    simp only [htest]
    split
    · rw [List.cons_append, paths_cons, Finset.sum_smul]
      have hsel := selected_bit H i ⟨k, by omega⟩ u z l (budget + m * bitClock d width + 6)
        f (fun v => paths rest v j • a) h hz' (by simp [z, R.injective.eq_iff]) enough hr adv
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', rest, mul_smul] using hsel
    · exact adv u z l (by omega) hz'

private theorem sum_claims (H : ScanInput w R x rows t j b width base counters J)
    (u : Fin d) (a ca acc m : ℕ) (y : Data r) (fuel : ℕ) (f : Option (JobPath r) → M)
    (h : Cslib.Program.Contains program pc (matrixScan R pc entry))
    (hy : Cursor R x y u a ca) (he : y.regs (R 12) = acc) (hm : y.regs (R 9) = m)
    (hf : Fits w (ca + m)) (hs : Fits w (acc + ∑ l : Fin m, x.mem (ca + l.val)))
    (v : M) (next : ∀ z : Data r,
      BitState R x z u a (ca + m) (acc + ∑ l : Fin m, x.mem (ca + l.val)) b →
      jobMass w program f fuel (pc + 13) z = v) :
    jobMass w program f (fuel + 6 * m + 3) (pc + 5) y = v := by
  have body := h.append_left
  induction m generalizing ca acc y
  all_goals have hz := (hy.keep 4 (by decide)).trans H.zero
  case zero =>
    rw [Nat.mul_zero, Nat.add_zero,
      step_branch_false f y (fetch_inst body 5) (by simp [Cond.holds_lt, hz, hm]),
      step_op f (fetch_inst body 6) (Op.eval_copy ..),
      hy.keep 14 (by decide), H.count, step_jump f _ (fetch_inst body 7)]
    exact next _ ⟨hy.set 13 b, by simp [R.injective.eq_iff, he], by simp⟩
  case succ m ih =>
    have hsum : acc + ∑ l : Fin (m + 1), x.mem (ca + l.val) =
        acc + x.mem ca + ∑ l : Fin m, x.mem (ca + 1 + l.val) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]
    rw [hsum] at hs next
    rw [show ca + (m + 1) = ca + 1 + m by omega] at hf next
    have hu' := (hy.keep 3 (by decide)).trans H.one
    rw [show fuel + 6 * (m + 1) + 3 = (fuel + 6 * m + 3) + 6 by omega,
      step_branch_true f y (fetch_inst body 5) (by simp [Cond.holds_lt, hz, hm]),
      step_op f (fetch_inst body 8) (Op.eval_load ..), hy.counter, hy.mem,
      jobMass.exactBin f _ _ (fetch_inst body 9)
        (by simp [R.injective.eq_iff, he, BinOp.evalExact]) (hs.of_le (Nat.le_add_right ..)),
      jobMass.exactBin f _ _ (fetch_inst body 10)
        (by simp [R.injective.eq_iff, hy.counter, hu', BinOp.evalExact])
        (hf.of_le (show ca + 1 ≤ _ by omega)),
      jobMass.exactBin f _ _ (fetch_inst body 11)
        (by simp [R.injective.eq_iff, hm, hu', BinOp.evalExact])
        (hf.of_le (show m ≤ _ by omega)),
      step_jump f _ (fetch_inst body 12)]
    refine ih (ca + 1) (acc + x.mem ca) _ ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ hf hs next
    · exact (((hy.toKept.set 8 _).set 12 _).set 10 _).set 9 _
    all_goals simp [R.injective.eq_iff, hy.vertex, hy.address]

/-- The outer loop incurs six instructions per claim, eight per scalar and three at exit. -/
def scanClock (s J b d width : ℕ) := s * (6 * J + b * bitClock d width + 8) + 3

/-- Bound the scan by a row cost and a linear charge for the serialized matrix table. -/
theorem scanClock_le (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (b J width : ℕ)
    (hd : 0 < d) (hw : 0 < width) :
    scanClock s J b d width ≤ s * (6 * J + 8) + 3 + 31 * (tableWords rows b width).length := by
  have hd' : d ≤ d * d := Nat.le_mul_of_pos_right _ hd
  have hdd := Nat.le_mul_of_pos_left (d * d) hw
  have hw' := Nat.le_mul_of_pos_right width (Nat.mul_pos hd hd)
  have h : bitClock d width ≤ 31 * (width * (d * d)) := by unfold bitClock; omega
  rw [length_tableWords_stride, Nat.mul_left_comm 31]
  calc
    _ = s * (6 * J + 8) + 3 + s * b * bitClock d width := by
      simp only [scanClock, Nat.mul_add, Nat.mul_assoc]
      ac_rfl
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

private theorem select_zero {α : Type} (xs : List α) : select xs 0 = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [select, ih]

private theorem scan_suffix (H : ScanInput w R x rows t j b width base counters J)
    (i m : ℕ) (hi : i + m = if J = 0 then 0 else s) (u : Fin d) (y : Data r) (fuel budget : ℕ)
    (f : Option (JobPath r) → M) (a : M)
    (h : Cslib.Program.Contains program pc (matrixScan R pc entry))
    (hy : Cursor R x y u (matrixAddress base d width b i 0) (counters + i * J))
    (ht : budget + scanClock m J b d width ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (next : ∀ (z : Data r) (l : ℕ), budget ≤ l → Kept R x z →
      jobMass w program f l entry z = a) :
    jobMass w program f fuel pc y =
      paths (((List.ofFn fun k => select (rows k) (t k)).drop i).flatten) u j • a := by
  have body := h.append_left
  induction m generalizing i u y fuel with
  | zero =>
    simp only [scanClock, Nat.zero_mul, Nat.zero_add] at ht
    obtain ⟨l, rfl, left⟩ := splitFuel ht
    rw [Nat.add_zero] at hi
    have endPos : i * J = s * J := by by_cases hJ : J = 0 <;> simp_all
    have empty : ((List.ofFn fun k => select (rows k) (t k)).drop i).flatten = [] := by
      split at hi
      · subst J
        have zero (k : Fin s) : t k = 0 := by simpa using (H.exponent k).symm
        simp [hi, zero, select_zero]
      · simp [hi, List.drop_eq_nil_of_le]
    rw [step_branch_false f y body.head
        (by simp [Cond.holds_lt, hy.counter, hy.keep 11 (by decide), H.stop, endPos]),
      step_branch f y (fetch_inst body 1)]
    simp only [Cond.holds_eq, hy.vertex, hy.keep 17 (by decide), H.target, empty]
    by_cases he : u = j
    · simp [he, paths, next y (l + 1) (Nat.le_succ_of_le left) hy.toKept]
    · rw [ite_eq_right (fun eq => he (Fin.ext eq)), jobMass.halt f y l (fetch_inst body 2),
        hy.keep 4 (by decide), H.zero, hr]
      simp [paths, he]
  | succ m ih =>
    have time :
        budget + scanClock m J b d width + b * bitClock d width + 2 + (6 * J + 3 + 3) ≤ fuel := by
      simp only [scanClock, Nat.succ_mul] at ht ⊢
      omega
    obtain ⟨l, eq, enough⟩ := splitFuel time
    rw [← Nat.add_assoc, ← Nat.add_assoc] at eq
    subst fuel
    have pos : 0 < J := by
      split at hi <;> omega
    rw [ite_eq_right pos.ne'] at hi
    let k : Fin s := ⟨i, by omega⟩
    have hlt : i * J < s * J := Nat.mul_lt_mul_of_pos_right k.isLt pos
    rw [step_branch_true f y body.head
        (by simp [Cond.holds_lt, hy.counter, hy.keep 11 (by decide), H.stop, hlt]),
      step_op f (fetch_inst body 3) (Op.eval_copy ..), hy.keep 4 (by decide), H.zero,
      step_op f (fetch_inst body 4) (Op.eval_copy ..),
      show (y.set (R 12) 0).regs (R 18) = J by
        simp [R.injective.eq_iff, hy.keep 18 (by decide), H.jobs],
      List.drop_eq_getElem_cons (by rw [List.length_ofFn]; omega), List.getElem_ofFn,
      List.flatten_cons]
    have he : 0 + ∑ l : Fin J, x.mem (counters + i * J + l.val) = t k :=
      (Nat.zero_add _).trans (H.exponent k)
    have hf : Fits w (counters + i * J + J) := H.counterFits.of_le <| by
      simpa [Nat.add_assoc, ← Nat.succ_mul] using
        Nat.add_le_add_left (Nat.mul_le_mul_right J k.isLt) counters
    refine sum_claims H u (matrixAddress base d width b i 0) (counters + i * J) 0 J _ l f h
      ((hy.set 12 0).set 9 J) (by simp [R.injective.eq_iff]) (by simp) hf
      (he.symm ▸ H.exponentFits k) _ fun y' hy' => ?_
    rw [he] at hy'
    let tail := ((List.ofFn fun k => select (rows k) (t k)).drop (i + 1)).flatten
    refine scanRow_weight H k 0 b (t k) (counters + i * J + J) (by omega) (H.exponentFits k)
      u y' l (budget + scanClock m J b d width) f a tail h.append_right hy' enough hr ?_
    intro v z l' hl hz
    have eq : matrixAddress base d width b k.val b = matrixAddress base d width b (i + 1) 0 := by
      simp [matrixAddress, k, Nat.mul_succ, Nat.add_comm]
    rw [eq, Nat.add_assoc, ← Nat.succ_mul] at hz
    exact ih (i + 1) (by rw [ite_eq_right pos.ne']; omega) v z l' hz hl

/-- A fixed program realizes the exact natural path count between the distinguished
endpoints. The continuation has a common weight whenever memory and external
registers are preserved and the remaining clock covers its budget. The resulting weight
is repeated once per path through the matrices selected by the low bits of the sums. -/
theorem matrixScan_weight (H : ScanInput w R x rows t j b width base counters J)
    (fuel budget : ℕ) (f : Option (JobPath r) → M) (a : M)
    (h : Cslib.Program.Contains program pc (matrixScan R pc entry))
    (ht : budget + scanClock s J b d width ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (next : ∀ (z : Data r) (l : ℕ), budget ≤ l → z.mem = x.mem →
      (∀ j, (∀ i, j ≠ R i) → z.regs j = x.regs j) →
      jobMass w program f l entry z = a) :
    jobMass w program f fuel pc x =
      paths (List.ofFn fun k => select (rows k) (t k)).flatten j j • a := by
  have clock : budget + scanClock (if J = 0 then 0 else s) J b d width ≤ fuel := by
    split
    · unfold scanClock at ht ⊢
      omega
    · exact ht
  exact scan_suffix H 0 _ (Nat.zero_add _) j x fuel budget f a h
    ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, H.start, by simp [matrixAddress, H.table],
      by simp [H.ptr]⟩ clock hr (fun z l hl hz => next z l hl hz.mem hz.outside)

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
