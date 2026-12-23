/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLayoutScore
public import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Computability.WordRAM.BoundedWordScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PackedFieldStream
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp

/-!
# Directory and layout scans of a local job

A local job guesses a directory tape: a `q`-bit width word for every arc, followed by a packed
payload. Before using it, the job decodes every width with the packed field decoder
`Cslib.WordRAM.PackedFieldStream.code`, records the prefix sum that locates each slice, and runs
the public capacity test followed by the zero-tail scan `Cslib.WordRAM.BoundedWordScan.boundCode`
with bound zero. The same admission step also decides the shrinking layout of each stage. Both
scans are fixed exact-basis WordRAM programs whose sizes do not depend on the input length; the
arc count, the word width, the payload length and the stage table are runtime arguments.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DirectoryPrefix.code`: decode the
  directory widths into a table, store the slice starts, and test the payload.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LayoutScan.code`: run the layout score
  on every stage of a table and pack the chosen layouts into one word.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DirectoryPrefix.exec`: the directory
  scan writes `Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape.width` and the
  start of every slice of
  `Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape.layout`, and returns the
  public test `Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape.PubOK`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LayoutScan.exec`: the read-only layout
  scan returns the number whose bits, least significant first, are the cheaper layouts of the
  stages.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.BitString Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.SixPartyLayout

/-- The layout scan accumulates bits least significant first. One step fits because the new
partial value is smaller than the new power of two. -/
private theorem read_bit {w n : ℕ} (bits : BitString n) (k : ℕ) (hk : k < n)
    (bound : Fits w (2 ^ n)) :
    let acc := lsbValue ((List.ofFn bits).take k)
    let digit := (bits ⟨k, hk⟩).toNat * 2 ^ k
    lsbValue ((List.ofFn bits).take (k + 1)) = acc + digit ∧
    Fits w (acc + digit) ∧ Fits w (2 ^ k + 2 ^ k) := by
  have h : k < (List.ofFn bits).length := by simpa
  have eq : lsbValue ((List.ofFn bits).take (k + 1)) =
      lsbValue ((List.ofFn bits).take k) + (bits ⟨k, hk⟩).toNat * 2 ^ k := by
    rw [List.take_succ_eq_append_getElem h, lsbValue_append,
      List.length_take_of_le h.le, List.getElem_ofFn, lsbValue_singleton, Nat.mul_comm]
  have pow := bound.of_le (Nat.pow_le_pow_right Nat.zero_lt_two hk)
  refine ⟨eq, ?_, by rwa [← Nat.mul_two, ← pow_succ]⟩
  rw [← eq]
  apply pow.of_le
  simpa only [List.length_take_of_le (Nat.succ_le_of_lt h)] using
    (lsbValue_lt ((List.ofFn bits).take (k + 1))).le

/-! ### Directory widths, slice starts and the public test -/

namespace DirectoryPrefix

/-- Address of the directory words. -/
abbrev dirPtr : Fin 25 := 0
/-- Address of the payload. -/
abbrev payPtr : Fin 25 := 1
/-- Cursor into the output table of widths. -/
abbrev wPtr : Fin 25 := 2
/-- Cursor into the output table of slice starts. -/
abbrev sPtr : Fin 25 := 3
/-- Number of directory words. -/
abbrev eCnt : Fin 25 := 4
/-- Bits per directory word. -/
abbrev qReg : Fin 25 := 5
/-- Length of the payload. -/
abbrev rcReg : Fin 25 := 6
private abbrev idx : Fin 25 := 7
private abbrev total : Fin 25 := 8
private abbrev one : Fin 25 := 9
private abbrev tmp : Fin 25 := 10
private abbrev streamBank (i : Fin 14) : Fin 25 := Fin.natAdd 11 i
private abbrev scanBank (i : Fin 8) : Fin 25 := Fin.natAdd 11 (Fin.castAdd 6 i)
private abbrev scanSrc : Fin 25 := scanBank BoundedWordScan.Reg.src
private abbrev scanLen : Fin 25 := scanBank BoundedWordScan.Reg.len
private abbrev scanCap : Fin 25 := scanBank BoundedWordScan.Reg.cap
/-- The result of the public test, as the word zero or one. -/
abbrev ok : Fin 25 := 18

private def streamSetup : Code .exact 25 :=
  .seq (.op (.copy (streamBank 0) dirPtr)) <| .seq (.op (.copy (streamBank 1) wPtr)) <|
  .seq (.op (.copy (streamBank 2) eCnt)) <| .seq (.op (.copy (streamBank 3) qReg)) <|
  .seq (.op (.const (streamBank 4) 0)) <| .seq (.op (.const (streamBank 5) 1)) <|
  .seq (.op (.const (streamBank 6) 0)) <| .seq (.op (.const (streamBank 7) 0)) <|
  .seq (.op (.const (streamBank 8) 0)) <| .seq (.op (.const (streamBank 9) 0)) <|
  .seq (.op (.const (streamBank 10) 0)) <| .seq (.op (.const (streamBank 11) 0)) <|
  .seq (.op (.const (streamBank 12) 0)) (.op (.const (streamBank 13) 0))

private def decode : Code .exact 25 :=
  .seq streamSetup (PackedFieldStream.code.rename streamBank)

private def prefixInit : Code .exact 25 :=
  ram_exact[idx ← #0; total ← #0; one ← #1]

private def prefixBody : Code .exact 25 :=
  ram_exact[tmp ← *wPtr; *sPtr ← total; total ← total + tmp;
    wPtr ← wPtr + one; sPtr ← sPtr + one; idx ← idx + one]

private def setFail : Code .exact 25 :=
  ram_exact[ok ← #0]

private def scanSetup : Code .exact 25 :=
  ram_exact[scanSrc ← payPtr + total; scanLen ← rcReg - total; scanCap ← #0]

private def tailCheck : Code .exact 25 :=
  .branch (.lt rcReg total) setFail (.seq scanSetup (BoundedWordScan.boundCode.rename scanBank))

/-- Decode the directory widths into a table, store their prefix sums, and test the payload. -/
def code : Code .exact 25 :=
  .seq decode (.seq prefixInit (.seq (.loop (.lt idx eCnt) prefixBody) tailCheck))

/-- Instruction budget for `E` directory words of `q` bits and a payload of `size` bits. -/
@[expose] def ticks (E q size : ℕ) : ℕ :=
  E * (11 * q + 24) + 7 * size + 31

/-- Load the registers of the field decoder and run it on the directory. -/
private theorem decode_exec {w q E : ℕ} (words : Fin E → BitString q) (src dst : ℕ) (x : Data 25)
    (hs : x.regs dirPtr = src) (hd : x.regs wPtr = dst) (hc : x.regs eCnt = E)
    (hq : x.regs qReg = q) (hTwo : Fits w 2) (hWidth : q ≤ w) (hSep : src + E * q ≤ dst)
    (hSpace : Fits w (dst + E))
    (hRead : ∀ (i : Fin E) (j : Fin q), x.mem (src + i.val * q + j.val) = (words i j).toNat) :
    ∃ y, ExecWithin w decode x y (E * (11 * q + 16) + 16) ∧
      (∀ i : Fin E, y.mem (dst + i.val) = (equivFin q (words i)).val) ∧
      (∀ a, a < dst ∨ dst + E ≤ a → y.mem a = x.mem a) ∧
      ∀ j : Fin 25, j.val < 11 → y.regs j = x.regs j := by
  have inj : Function.Injective streamBank := Fin.natAdd_injective 14 11
  let init := PackedFieldStream.initial src dst E q x.mem
  have outside (j : Fin 25) (hj : j.val < 11) : j ∉ Set.range streamBank := by
    rintro ⟨i, rfl⟩
    simp at hj
  have setup : ExecWithin w streamSetup x (init.extend streamBank x) 14 := by
    refine WP.execWithin ?_
    wram_exec [streamSetup, fits_zero, hTwo.of_le (by decide : 1 ≤ 2)]
    refine Data.ext (funext fun j => ?_) rfl
    refine Fin.addCases (m := 11) (n := 14) (motive := fun j => _ = _) (fun j => ?_) (fun j => ?_) j
    · rw [Data.extend_regs_of_notMem _ _ (outside _ j.isLt)]
      fin_cases j <;> wram_simp
    · rw [Data.extend_regs_of_eq inj _ _ j _ rfl]
      fin_cases j <;> wram_simp [init, PackedFieldStream.initial, hs, hd, hc, hq] <;> rfl
  obtain ⟨y, run, widths, frame⟩ := PackedFieldStream.exec src dst words x.mem hTwo hWidth hSep
    hSpace hRead
  refine ⟨y.extend streamBank (init.extend streamBank x),
    (setup.seq (ExecWithin.rename inj (by rwa [Data.comap_extend inj]))).mono (by omega),
    widths, frame, fun j hj => ?_⟩
  rw [Data.extend_regs_of_notMem _ _ (outside j hj), Data.extend_regs_of_notMem _ _ (outside j hj)]

/-- With the total of the widths, the payload test returns the public test of the directory. -/
private theorem tail_exec {w n d r q size : ℕ} (dir : DirectoryTape.Rec n d r q size)
    (base : ℕ) (x : Data 25) (hp : x.regs payPtr = base) (hr : x.regs rcReg = size)
    (ht : x.regs total = (DirectoryTape.layout (DirectoryTape.width dir)).extent)
    (bits : ∀ i : Fin size, x.mem (base + i.val) = (dir.2 i).toNat)
    (fits : Fits w (base + size)) (h1 : Fits w 1) :
    ∃ y, ExecWithin w tailCheck x y (7 * size + 10) ∧
      y.mem = x.mem ∧ y.regs ok = (decide (DirectoryTape.PubOK dir)).toNat := by
  let total := (DirectoryTape.layout (DirectoryTape.width dir)).extent
  wram_exec [tailCheck, setFail, scanSetup, hr, ht, hp]
  · have h : ¬DirectoryTape.PubOK dir := fun h => by have := h.1; omega
    wram_simp [decide_eq_false h, Bool.toNat_false]
  · have cell (j : ℕ) (hj : j < size - total) : x.mem (base + total + j) = (dir.2 ⟨total + j,
        by omega⟩).toNat := by rw [Nat.add_assoc]; exact bits ⟨_, _⟩
    wram_call (BoundedWordScan.bound_exec (w := w) (base := base + total) (count := size - total)
        (limit := 0)) renamed ((Fin.natAdd_injective 14 11).comp (Fin.castAdd_injective 8 6))
      [fits_zero, h1, fun j hj => (cell j hj).symm ▸ h1.of_le (Bool.toNat_le _)]
      with y ⟨⟨mem, -, -, -, verdict, -⟩, -⟩
    simp only [Data.set_mem] at mem verdict
    refine ⟨by omega, mem, (verdict : y.regs ok = _).trans (congrArg _ (decide_eq_decide.2
      ⟨fun h => ⟨by omega, fun i hi => ?_⟩, fun h j hj => ?_⟩))⟩
    · have e := h (i.val - total) (by omega)
      rwa [cell _ (by omega), show (⟨total + (i.val - total), _⟩ : Fin size) = i from
        Fin.ext (by simp only; omega), Nat.le_zero, Bool.toNat_eq_zero] at e
    · simp [cell j hj, h.2 ⟨total + j, by omega⟩ (Nat.le_add_right _ _)]

/-- The directory scan reads the `q`-bit word of every arc in arc-number order and the payload
of length `size`. It stores the width of the `i`-th arc at `widthBase + i` and the start of its
slice in `DirectoryTape.layout` at `startBase + i`, returns the public test in `ok`, and changes
no other memory. -/
theorem exec {w n d r q size : ℕ} (dir : DirectoryTape.Rec n d r q size)
    (dirBase payBase widthBase startBase : ℕ) (x : Data 25)
    (hDirPtr : x.regs dirPtr = dirBase) (hPayPtr : x.regs payPtr = payBase)
    (hWPtr : x.regs wPtr = widthBase) (hSPtr : x.regs sPtr = startBase)
    (hECnt : x.regs eCnt = n * d * 2 ^ r) (hQ : x.regs qReg = q)
    (hRc : x.regs rcReg = size)
    (hDirBits : ∀ (a : Arc n d r) (j : Fin q),
      x.mem (dirBase + ((arcNumber n d r a).val * q + j.val)) = (dir.1 a j).toNat)
    (hPayBits : ∀ i : Fin size, x.mem (payBase + i.val) = (dir.2 i).toNat)
    (hTwo : Fits w 2) (hWidth : q ≤ w)
    (hFitPay : Fits w (payBase + size))
    (hFitW : Fits w (widthBase + n * d * 2 ^ r))
    (hFitS : Fits w (startBase + n * d * 2 ^ r))
    (hFitTot : Fits w (n * d * 2 ^ r * 2 ^ q))
    (hDirW : dirBase + n * d * 2 ^ r * q ≤ widthBase)
    (hDisjPayW : payBase + size ≤ widthBase ∨ widthBase + n * d * 2 ^ r ≤ payBase)
    (hDisjPayS : payBase + size ≤ startBase ∨ startBase + n * d * 2 ^ r ≤ payBase)
    (hDisjWS : widthBase + n * d * 2 ^ r ≤ startBase ∨
      startBase + n * d * 2 ^ r ≤ widthBase) :
    let E := n * d * 2 ^ r
    ∃ y, ExecWithin w code x y (ticks E q size) ∧
      y.regs ok = (decide (DirectoryTape.PubOK dir)).toNat ∧
      (∀ i : Fin E, y.mem (widthBase + i.val) =
        DirectoryTape.width dir ((arcNumber n d r).symm i)) ∧
      (∀ i : Fin E, y.mem (startBase + i.val) =
        ((DirectoryTape.layout (DirectoryTape.width dir)).slice ((arcNumber n d r).symm i)).start) ∧
      (∀ a, (a < widthBase ∨ widthBase + E ≤ a) →
        (a < startBase ∨ startBase + E ≤ a) → y.mem a = x.mem a) := by
  intro E
  let lens := (DirectoryTape.layout (DirectoryTape.width dir)).lengths
  have totalFit : Fits w (∑ i, lens i) := hFitTot.of_le <|
    (Finset.sum_le_sum fun i _ => (equivFin q (dir.1 ((arcNumber n d r).symm i))).isLt.le).trans
      (by simp)
  wram_exec [code]
  wram_call (decode_exec (fun i => dir.1 ((arcNumber n d r).symm i)) dirBase widthBase
      (hRead := fun i j => by
        simpa only [Equiv.apply_symm_apply, Nat.add_assoc] using
          hDirBits ((arcNumber _ _ _).symm i) j))
    [hDirPtr, hWPtr, hECnt, hQ, hTwo, hWidth, hDirW, hFitW] with y ⟨widths, yFrame, yRegs⟩
  wram_exec [prefixInit]
  let I (k : ℕ) (z : Data 25) : Prop :=
    z.regs wPtr = widthBase + k ∧ z.regs sPtr = startBase + k ∧
      (∃ hk : k ≤ E, z.regs total = ∑ i : Fin k, lens (Fin.castLE hk i)) ∧
      (∀ i : Fin E, i.val < k → z.mem (startBase + i.val) = Packing.offset lens id i) ∧
      ∀ a, (a < startBase ∨ startBase + k ≤ a) → z.mem a = y.mem a
  wram_loop_count I limit E cost 6 [yRegs wPtr (by decide), yRegs sPtr (by decide),
    yRegs eCnt (by decide), hWPtr, hSPtr, hECnt, hTwo.of_le (by decide : 1 ≤ 2)]
  · exact ⟨Nat.zero_le _, by simp⟩
  · rintro k hk v m hi ⟨hu, hs, ⟨_, ha⟩, hcells, hframe⟩
    have hw : m (widthBase + k) = lens ⟨k, hk⟩ := (hframe _ (by omega)).trans (widths ⟨k, hk⟩)
    have room : Fits w (v total + lens ⟨k, hk⟩) := by
      rw [ha, ← Packing.offset_id_eq_sum lens ⟨k, hk⟩]
      exact totalFit.of_le (Packing.offset_add_le_sum lens id _)
    wram_exec [prefixBody, hu, hs, hi, hw, room]
    wram_simp
    refine ⟨by omega, by omega, ⟨hk, by rw [ha, Fin.sum_univ_castSucc]; rfl⟩, ?_, ?_⟩
    swap
    · intro a ha'
      update_simp
      exact hframe a (by omega)
    intro j hj
    rcases (show j.val < k ∨ j.val = k by omega) with hlt | heq
    · update_simp
      exact hcells j hlt
    · obtain rfl : j = ⟨k, hk⟩ := Fin.ext heq
      update_simp
      rw [ha, Packing.offset_id_eq_sum]
  · rintro v m _ ⟨_, _, ⟨_, hsum⟩, hcells, hframe⟩
    have frame (a) (h1 : a < widthBase ∨ widthBase + E ≤ a)
        (h2 : a < startBase ∨ startBase + E ≤ a) : m a = x.mem a :=
      (hframe a h2).trans (yFrame a h1)
    wram_call (tail_exec dir payBase) [yRegs payPtr (by decide), yRegs rcReg (by decide), hPayPtr,
      hRc, (by simpa using hsum : v total = ∑ i, lens i), hFitPay, hTwo.of_le (by decide : 1 ≤ 2),
      fun i => (frame _ (by omega) (by omega)).trans (hPayBits i)] with z ⟨mem, flag⟩
    rw [Data.havoc_mem] at mem
    have : E * (11 * q + 24) = n * d * 2 ^ r * (11 * q + 16) + E * 8 := Nat.mul_add _ _ 8
    simp only [ticks]
    refine ⟨by omega, flag, fun i => mem ▸ (hframe _ (by omega)).trans (widths i),
      fun i => mem ▸ (hcells i i.isLt).trans (by
        rw [FieldTape.slice_start]
        exact congrArg (Packing.offset lens id) ((arcNumber n d r).apply_symm_apply i).symm),
      fun a h1 h2 => mem ▸ frame a h1 h2⟩

end DirectoryPrefix
/-! ### Layouts of a stage table -/

namespace LayoutScan

private abbrev lowBank : Fin 10 → Fin 17 := Fin.castAdd 7
/-- Cursor into the stage table. -/
abbrev tabPtr : Fin 17 := 10
private abbrev idx : Fin 17 := 11
/-- Number of stages. -/
abbrev count : Fin 17 := 12
private abbrev one : Fin 17 := 13
/-- The packed layouts. -/
abbrev lamAcc : Fin 17 := 14
private abbrev lamPow : Fin 17 := 15
private abbrev tmp : Fin 17 := 16

private def init : Code .exact 17 :=
  ram_exact[idx ← #0; one ← #1; lamAcc ← #0; lamPow ← #1]

private def stepLoad : Code .exact 17 :=
  .seq (.op (.load (lowBank 0) tabPtr))
    (.seq (.op (.exactBin .add tabPtr tabPtr one))
      (.seq (.op (.load (lowBank 1) tabPtr)) (.op (.exactBin .add tabPtr tabPtr one))))

private def stepUpd : Code .exact 17 :=
  .seq (.op (.exactBin .mul tmp (lowBank NativeLayout.result) lamPow))
    (.seq (.op (.exactBin .add lamAcc lamAcc tmp))
      (.seq (.op (.exactBin .add lamPow lamPow lamPow)) (.op (.exactBin .add idx idx one))))

private def stepBody : Code .exact 17 :=
  .seq stepLoad (.seq (NativeLayout.code.rename lowBank) stepUpd)

/-- Run `NativeLayout.code` on every `(row base, motif count)` pair of a table and pack the
chosen layouts into `lamAcc`. -/
def code : Code .exact 17 :=
  .seq init (.loop (.lt idx count) stepBody)

/-- Instruction budget for stages with the given motif counts. -/
@[expose] def ticks (motifCounts : List ℕ) : ℕ :=
  (motifCounts.map fun n => 51 * n + 19).sum + 6

/-- The stage table at `tabBase` lists the row base and motif count of every stage. The scan
leaves memory unchanged and returns, least significant bit first, the cheaper layout of every
stage. -/
theorem exec {w : ℕ} (tabBase : ℕ) (stages : List (ℕ × ℕ))
    (widths : (k : Fin stages.length) → Fin stages[k.val].2 → Supply → ℕ)
    (W : ℕ) (x : Data 17)
    (hTab : x.regs tabPtr = tabBase) (hCnt : x.regs count = stages.length)
    (hTable : ∀ k : Fin stages.length,
      x.mem (tabBase + 2 * k.val) = stages[k.val].1 ∧
      x.mem (tabBase + 2 * k.val + 1) = stages[k.val].2)
    (hRows : ∀ (k : Fin stages.length) (i : Fin stages[k.val].2) (j : Fin 8),
      x.mem (stages[k.val].1 + 8 * i.val + j.val) = widths k i (supplyOrder j))
    (hBounded : ∀ k i e, widths k i e ≤ W)
    (hFitTab : Fits w (tabBase + 2 * stages.length))
    (hFitStages : ∀ k : Fin stages.length,
      Fits w (stages[k.val].1 + 8 * stages[k.val].2) ∧
      Fits w (stages[k.val].2 * (41 * W ^ 2)))
    (hFit20 : Fits w 20)
    (hFitPow : Fits w (2 ^ stages.length)) :
    let layouts : List Bool := List.ofFn fun k : Fin stages.length => cheaperLayout (widths k)
    ∃ y, ExecWithin w code x y (ticks (stages.map Prod.snd)) ∧
      y.mem = x.mem ∧ y.regs lamAcc = lsbValue layouts := by
  intro layouts
  let I (z : Data 17) : Prop :=
    let k := z.regs idx
    k ≤ stages.length ∧ z.mem = x.mem ∧ z.regs tabPtr = tabBase + 2 * k ∧
      z.regs lamAcc = lsbValue (layouts.take k) ∧ z.regs lamPow = 2 ^ k
  let Φ (z : Data 17) : ℕ :=
    ((stages.drop (z.regs idx)).map fun p => 51 * p.2 + 19).sum
  have hCntP : stepBody.Preserves count :=
    ⟨by decide, NativeLayout.code.preserves_rename_of_forall_ne _ _ (by decide), by decide⟩
  have hOneP : stepBody.Preserves one :=
    ⟨by decide, NativeLayout.code.preserves_rename_of_forall_ne _ _ (by decide), by decide⟩
  have hNIdx : ¬stepBody.Preserves idx := fun h => absurd h.2.2 (by decide)
  have hNTab : ¬stepBody.Preserves tabPtr := fun h => absurd h.1 (by decide)
  have hNAcc : ¬stepBody.Preserves lamAcc := fun h => absurd h.2.2 (by decide)
  have hNPow : ¬stepBody.Preserves lamPow := fun h => absurd h.2.2 (by decide)
  wram_exec [code, init]
  wram_loop_potential I potential Φ
    [hCntP, hOneP, hNIdx, hNTab, hNAcc, hNPow, hTab, hCnt,
      List.take_zero, lsbValue, pow_zero]
  · rintro v m ⟨_, hm, ht, ha, hp⟩ hlt
    have hklt : v idx < stages.length := by omega
    let kFin : Fin stages.length := ⟨v idx, hklt⟩
    obtain ⟨next, sumFit, powFit⟩ :=
      read_bit (fun i => cheaperLayout (widths i)) (v idx) hklt hFitPow
    obtain ⟨left, right⟩ : x.mem (tabBase + 2 * v idx) = stages[v idx].1 ∧
        x.mem (tabBase + 2 * v idx + 1) = stages[v idx].2 := hTable kFin
    change WP w (.seq stepLoad (.seq (NativeLayout.code.rename lowBank) stepUpd)) _ _
    wram_exec [stepLoad, hOneP, hNIdx, hNTab, hNAcc, hNPow, ht, hm, left, right]
    wram_call (NativeLayout.exec (W := W) (base := stages[v idx].1) (widths kFin)) renamed
      (Fin.castAdd_injective 10 7)
      [hRows kFin, hBounded kFin, (hFitStages kFin).1, (hFitStages kFin).2, hm]
      with y ⟨⟨mem, result⟩, frame⟩
    wram_exec * [stepUpd, result]
    have hyt := frame tabPtr (by decide)
    wram_simp [Φ, hNIdx, hyt] at *
    refine ⟨⟨by omega, mem.trans hm, by omega, next.symm, by rw [← Nat.mul_two, ← pow_succ]⟩, ?_⟩
    rw [List.drop_eq_getElem_cons hklt]
    simp only [List.map_cons, List.sum_cons, kFin]
    omega
  · rintro v m ⟨hle, hm, _, ha, _⟩ hstop
    have hend : v idx = stages.length := by omega
    refine ⟨?_, hm, ?_⟩
    · wram_simp [Φ, ticks, List.drop_zero, List.map_map, Function.comp_def]
      omega
    · rwa [hend, List.take_of_length_le
        (show layouts.length ≤ stages.length from List.length_ofFn.le)] at ha

end LayoutScan

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
