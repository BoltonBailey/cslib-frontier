/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.PackedFieldScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Scatter consecutively selected bit fields into a strided column

One fixed native loop reads a selector, fetches its field width from a read-only
table, packs that many actual bits and emits the coordinate in a strided output
column. The consumed bit length is exactly the sum of the selected widths. A
zero table stride supports a constant field width.
-/

public section

namespace Cslib.WordRAM.SelectedFieldScatter

/-- Addresses and strides for one selected input and output column. -/
structure Layout where
  /-- The admitted numeric selector tape. -/
  selectors : ℕ
  /-- The first payload bit. -/
  payload : ℕ
  /-- The first output word of this column. -/
  output : ℕ
  /-- Width-table address for selector zero. -/
  table : ℕ
  /-- Width table row stride, possibly zero. -/
  tableStride : ℕ
  /-- Output column row stride. -/
  pitch : ℕ

private abbrev selectPtr : Fin 21 := 0
private abbrev bitPtr : Fin 21 := 1
private abbrev outPtr : Fin 21 := 2
private abbrev remaining : Fin 21 := 3
private abbrev tableReg : Fin 21 := 4
private abbrev stride : Fin 21 := 5
private abbrev pitchReg : Fin 21 := 6
private abbrev zero : Fin 21 := 7
private abbrev one : Fin 21 := 8
private abbrev selected : Fin 21 := 9
private abbrev lengthReg : Fin 21 := 10
private abbrev address : Fin 21 := 11
private abbrev reader (i : Fin 9) : Fin 21 := Fin.natAdd 12 i

private def metadata : Code .exact 21 := ram_exact[
  selected ← *selectPtr; address ← selected * stride; address ← tableReg + address;
  lengthReg ← *address]

private def prepare : Code .exact 21 :=
  .seq (.op (.exactBin .add (reader 0) bitPtr lengthReg)) <|
  .seq (.op (.copy (reader 1) lengthReg)) <|
  .seq (.op (.const (reader 2) 0)) <|
  .seq (.op (.const (reader 3) 1)) <|
  .seq (.op (.const (reader 4) 2)) <|
  .seq (.op (.const (reader 5) 0)) <|
  .seq (.op (.const (reader 6) 0)) <|
  .seq (.op (.const (reader 7) 1)) (.op (.copy (reader 8) outPtr))

private def advance : Code .exact 21 := ram_exact[
  selectPtr ← selectPtr + one; bitPtr ← bitPtr + lengthReg;
  outPtr ← outPtr + pitchReg; remaining ← remaining - one]

private def body : Code .exact 21 :=
  .seq (.seq metadata prepare) (.seq (PackedFieldScan.writeCode.rename reader) advance)

/-- The native cursor, bit scan and scatter program is independent of the number of fields. -/
def code : Code .exact 21 := .loop (.lt zero remaining) body

/-- Initialize pointers and control words for one column. -/
@[expose] def initial (L : Layout) (count : ℕ) (mem : ℕ → ℕ) : Data 21 :=
  ⟨![L.selectors, L.payload, L.output, count, L.table, L.tableStride, L.pitch, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

private theorem bank_disjoint (i : Fin 9) (j : Fin 21) (hj : j.val < 12) : reader i ≠ j := by
  intro h
  have hv : 12 + i.val = j.val := congrArg Fin.val h
  omega

private def loaded (x : Data 21) (q n : ℕ) : Data 21 :=
  ((x.set selected q).set address (x.regs tableReg + q * x.regs stride)).set lengthReg n

private theorem loaded_regs (x : Data 21) (q n : ℕ) (j : Fin 21) (hj : j.val < 9) :
    (loaded x q n).regs j = x.regs j := by
  have hne (i : Fin 21) (hi : 9 ≤ i.val) : j ≠ i :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (hj.trans_le hi))
  rw [loaded, Data.set_regs_of_ne (hne lengthReg (by decide)),
    Data.set_regs_of_ne (hne address (by decide)),
    Data.set_regs_of_ne (hne selected (by decide))]

private theorem metadata_exec {w q n : ℕ} (x : Data 21)
    (hSel : x.mem (x.regs selectPtr) = q)
    (hTable : x.mem (x.regs tableReg + q * x.regs stride) = n)
    (hAddr : Fits w (x.regs tableReg + q * x.regs stride)) :
    ExecWithin w metadata x (loaded x q n) 4 := by
  refine WP.execWithin ?_
  wram_exec * [metadata, loaded, hSel, hTable]
  apply Data.ext
  · funext j
    fin_cases j <;> wram_simp [loaded]
  · rfl

private theorem prepare_exec {w : ℕ} (x : Data 21) (hTwo : Fits w 2)
    (hEnd : Fits w (x.regs bitPtr + x.regs lengthReg)) :
    ExecWithin w prepare x
      ((PackedFieldScan.writeInitial (x.regs bitPtr) (x.regs lengthReg) (x.regs outPtr)
        x.mem).extend reader x) 9 := by
  have hinj := Fin.natAdd_injective 9 12
  refine WP.execWithin ?_
  wram_exec * [prepare]
  apply Data.ext
  · funext i
    refine Fin.addCases (m := 12) (n := 9) (motive := fun _ => _ = _) ?_ ?_ i
    · intro j
      rw [Data.extend_regs_of_forall_ne _ _ _ (fun i => bank_disjoint i _ j.isLt)]
      fin_cases j <;> wram_simp
    · intro j
      rw [Data.extend_regs_of_eq hinj _ _ j _ rfl]
      fin_cases j <;> wram_simp [PackedFieldScan.writeInitial, PackedFieldScan.initial] <;> rfl
  · rfl

private def advanced (x : Data 21) : Data 21 :=
  (((x.set selectPtr (x.regs selectPtr + 1)).set bitPtr (x.regs bitPtr + x.regs lengthReg)).set
    outPtr (x.regs outPtr + x.regs pitchReg)).set remaining (x.regs remaining - 1)

private theorem advance_exec {w : ℕ} (x : Data 21) (hOne : x.regs one = 1)
    (hs : Fits w (x.regs selectPtr + 1)) (hb : Fits w (x.regs bitPtr + x.regs lengthReg))
    (ho : Fits w (x.regs outPtr + x.regs pitchReg)) (hPos : 0 < x.regs remaining)
    (hn : Fits w (x.regs remaining - 1)) : ExecWithin w advance x (advanced x) 4 := by
  refine WP.execWithin ?_
  wram_exec * [advance, advanced, hOne]
  rfl

private theorem step_exec {w q n : ℕ} (x : Data 21) (field : BitString n)
    (hTwo : Fits w 2) (hWidth : n ≤ w) (hOne : x.regs one = 1)
    (hSel : x.mem (x.regs selectPtr) = q)
    (hTable : x.mem (x.regs tableReg + q * x.regs stride) = n)
    (hAddr : Fits w (x.regs tableReg + q * x.regs stride))
    (hs : Fits w (x.regs selectPtr + 1)) (hb : Fits w (x.regs bitPtr + n))
    (ho : Fits w (x.regs outPtr + x.regs pitchReg)) (hPos : 0 < x.regs remaining)
    (hn : Fits w (x.regs remaining - 1))
    (hRead : ∀ i : Fin n, x.mem (x.regs bitPtr + i.val) = (field i).toNat) :
    ∃ y, ExecWithin w body x y (11 * n + 20) ∧
      y.regs selectPtr = x.regs selectPtr + 1 ∧ y.regs bitPtr = x.regs bitPtr + n ∧
      y.regs outPtr = x.regs outPtr + x.regs pitchReg ∧
      y.regs remaining = x.regs remaining - 1 ∧ y.regs tableReg = x.regs tableReg ∧
      y.regs stride = x.regs stride ∧ y.regs pitchReg = x.regs pitchReg ∧
      y.regs zero = x.regs zero ∧ y.regs one = 1 ∧
      y.mem (x.regs outPtr) = (BitString.equivFin n field).val ∧
      ∀ a, a ≠ x.regs outPtr → y.mem a = x.mem a := by
  let z := loaded x q n
  have hMeta : ExecWithin w metadata x z 4 := metadata_exec x hSel hTable hAddr
  have zLen : z.regs lengthReg = n := by wram_simp [z, loaded]
  have zBit : z.regs bitPtr = x.regs bitPtr := loaded_regs x q n bitPtr (by decide)
  have zOut : z.regs outPtr = x.regs outPtr := loaded_regs x q n outPtr (by decide)
  let callInput := PackedFieldScan.writeInitial (x.regs bitPtr) n (x.regs outPtr) x.mem
  let prep := callInput.extend reader z
  have zMem : z.mem = x.mem := rfl
  have hPrep0 := prepare_exec z hTwo (by rwa [zBit, zLen])
  have hPrep : ExecWithin w prepare z prep 9 := by
    simpa only [prep, callInput, zBit, zLen, zOut, zMem] using hPrep0
  obtain ⟨a, ha, hm, hv, _⟩ :=
    PackedFieldScan.exec_encoded (x.regs bitPtr) x.mem field hb hWidth hRead
  obtain ⟨packed, hPacked, hMem⟩ := PackedFieldScan.write_of_exec (destination := x.regs outPtr)
    ⟨a, ha, hm, hv⟩
  have hinj := Fin.natAdd_injective 9 12
  have hView : prep.comap reader = callInput := Data.comap_extend hinj callInput z
  let t := packed.extend reader prep
  have hPack : ExecWithin w (PackedFieldScan.writeCode.rename reader) prep t (11 * n + 3) :=
    ExecWithin.rename hinj (hView.symm ▸ hPacked)
  have frame (j : Fin 21) (hj : j.val < 12) : t.regs j = z.regs j :=
    (Data.extend_regs_of_forall_ne packed prep j (fun i => bank_disjoint i j hj)).trans
      (Data.extend_regs_of_forall_ne callInput z j (fun i => bank_disjoint i j hj))
  have keep (j : Fin 21) (hj : j.val < 9) : t.regs j = x.regs j :=
    (frame j (hj.trans (by decide))).trans (loaded_regs x q n j hj)
  have hs' := keep selectPtr (by decide)
  have hb' := keep bitPtr (by decide)
  have ho' := keep outPtr (by decide)
  have hLen := (frame lengthReg (by decide)).trans zLen
  have hRem := keep remaining (by decide)
  have hPitch := keep pitchReg (by decide)
  have hTable' := keep tableReg (by decide)
  have hStride := keep stride (by decide)
  have hZero := keep zero (by decide)
  have hOne' := (keep one (by decide)).trans hOne
  have hAdv := advance_exec t hOne' (by rwa [hs']) (by rwa [hb', hLen]) (by rwa [ho', hPitch])
    (by rwa [hRem]) (by rwa [hRem])
  have htMem : t.mem = _ := hMem
  refine ⟨advanced t, ((hMeta.seq hPrep).seq (hPack.seq hAdv)).mono (by omega), ?_⟩
  wram_simp [advanced, hs', hb', ho', hLen, hRem, hPitch, hTable', hStride, hZero, hOne', htMem]
  exact ⟨Function.update_self .., fun a ha => by rw [Function.update_apply, ite_eq_right ha]⟩

/-- Raw fields, with their actual variable lengths, concatenated in selector order. -/
def bitOffset {count : ℕ} (sizes : Fin count → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if h : j < count then sizes ⟨j, h⟩ else 0

/-- Advancing past an in-range field adds its size to the prefix. -/
theorem bitOffset_next {count : ℕ} (sizes : Fin count → ℕ) (i : Fin count) :
    bitOffset sizes (i.val + 1) = bitOffset sizes i.val + sizes i := by
  rw [bitOffset, bitOffset, Finset.sum_range_succ, dite_eq_left i.isLt]

/-- Later bit offsets never precede earlier ones, even when some fields are empty. -/
theorem bitOffset_mono {count : ℕ} (sizes : Fin count → ℕ) :
    Monotone (bitOffset sizes) := by
  intro _ _ h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => Nat.zero_le _)

/-- The prefix counter is exactly the position of the corresponding dependent field.
The planned compressor local-entry and refresh-copy proofs for #8623 use this to identify
the first bit of the selected field in the packed input. -/
theorem offset_eq {count : ℕ} (sizes : Fin count → ℕ) (i : Fin count) :
    bitOffset sizes i.val = ∑ j : Fin i.val, sizes (Fin.castLE i.isLt.le j) := by
  rw [bitOffset, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dite_eq_left (j.isLt.trans i.isLt)]
  rfl

/-- The end of a selected slice lies within the complete sequence. -/
theorem offset_add_width_le {count : ℕ} (sizes : Fin count → ℕ) (i : Fin count) :
    bitOffset sizes i.val + sizes i ≤ bitOffset sizes count := by
  rw [← bitOffset_next]
  exact bitOffset_mono sizes i.isLt

/-- The final cursor runs through precisely the concatenation of all selected fields.
The planned compressor local-entry and refresh-copy proofs for #8623 use this to recover
the complete payload span. -/
theorem offset_end {count : ℕ} (sizes : Fin count → ℕ) :
    bitOffset sizes count = ∑ i, sizes i := by
  rw [bitOffset, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.isLt]

/-- Every iteration only reads its selected admitted field and saves one word. The
output addresses are `output + pitch*i`. All other memory remains unchanged. -/
theorem exec {w N count cap : ℕ} (L : Layout) (widths : Fin N → ℕ)
    (selector : Fin count → Fin N) (fields : (i : Fin count) → BitString (widths (selector i)))
    (mem : ℕ → ℕ) (hTwo : Fits w 2) (hCap : cap ≤ w) (hSizes : ∀ i, widths (selector i) ≤ cap)
    (hPitch : 0 < L.pitch)
    (hTable : ∀ q : Fin N, L.table + q.val * L.tableStride < L.output)
    (hNumbers : L.selectors + count ≤ L.output)
    (hPayload : L.payload + bitOffset (widths ∘ selector) count ≤ L.output)
    (hEnd : Fits w (L.output + count * L.pitch))
    (hTableRead : ∀ q : Fin N, mem (L.table + q.val * L.tableStride) = widths q)
    (hNumberRead : ∀ i : Fin count, mem (L.selectors + i.val) = (selector i).val)
    (hRead : ∀ (i : Fin count) (j : Fin (widths (selector i))),
      mem (L.payload + bitOffset (widths ∘ selector) i.val + j.val) = (fields i j).toNat) :
    ∃ y, ExecWithin w code (initial L count mem) y (count * (11 * cap + 22) + 2) ∧
      (∀ i : Fin count, y.mem (L.output + i.val * L.pitch) =
        (BitString.equivFin _ (fields i)).val) ∧
      ∀ a, (∀ i : Fin count, a ≠ L.output + i.val * L.pitch) → y.mem a = mem a := by
  let size := widths ∘ selector
  let outputAt (i : ℕ) := L.output + i * L.pitch
  let I (x : Data 21) := ∃ k ≤ count,
    x.regs selectPtr = L.selectors + k ∧ x.regs bitPtr = L.payload + bitOffset size k ∧
    x.regs outPtr = outputAt k ∧ x.regs remaining = count - k ∧ x.regs tableReg = L.table ∧
    x.regs stride = L.tableStride ∧ x.regs pitchReg = L.pitch ∧ x.regs zero = 0 ∧
    x.regs one = 1 ∧
    (∀ i : Fin count, i.val < k → x.mem (outputAt i.val) = (BitString.equivFin _ (fields i)).val) ∧
    ∀ a, (∀ j < k, a ≠ outputAt j) → x.mem a = mem a
  have before (a : ℕ) (ha : a < L.output) (j : ℕ) : a ≠ outputAt j := by dsimp [outputAt]; omega
  have inc (a b : ℕ) (h : a < b) : outputAt a < outputAt b :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hPitch) _
  have xStart : I (initial L count mem) :=
    ⟨0, Nat.zero_le _, by simp [initial], by simp [initial, bitOffset],
      by simp [initial, outputAt, outPtr],
      by simp [initial, remaining], rfl, rfl, rfl, rfl, rfl, by simp, fun _ _ => rfl⟩
  unfold code
  wram_loop_invariant I measure (fun x => x.regs remaining) cost (11 * cap + 20)
  · intro v m hx hgo
    set x := Data.havoc body (initial L count mem) v m
    obtain ⟨k, hk, hsel, hp, ho, hn, ht, hs, hPitch', h0, h1, written, frame⟩ := hx
    have hklt : k < count := by omega
    let i : Fin count := ⟨k, hklt⟩
    have offsetNext : bitOffset size (k + 1) = bitOffset size k + size i :=
      bitOffset_next size i
    have hEndBit : L.payload + bitOffset size k + size i ≤ L.output := by
      rw [Nat.add_assoc, ← offsetNext]
      exact (Nat.add_le_add_left (bitOffset_mono size (show k + 1 ≤ count by omega)) _).trans
        hPayload
    have tableAddr := hTable (selector i)
    have hxmem : x.mem = m := Data.havoc_mem ..
    have readSel : x.mem (x.regs selectPtr) = (selector i).val :=
      hsel.symm ▸ (hxmem ▸ frame _ (fun j _ => before _ (by omega) j)).trans (hNumberRead i)
    have readTable : x.mem (x.regs tableReg + (selector i).val * x.regs stride) = size i :=
      ht.symm ▸ hs.symm ▸ (hxmem ▸ frame _ (fun j _ => before _ tableAddr j)).trans
        (hTableRead (selector i))
    have hLit : ∀ j : Fin (size i), x.mem (x.regs bitPtr + j.val) = (fields i j).toNat := fun j =>
      hp.symm ▸ (hxmem ▸ frame _ (fun q _ => before _ (by have := j.isLt; omega) q)).trans
        (hRead i j)
    have plusOut : outputAt k + L.pitch = outputAt (k + 1) := by
      simp only [outputAt, Nat.succ_mul, Nat.add_assoc]
    have outputFit : Fits w (x.regs outPtr + x.regs pitchReg) := by
      have hmul := Nat.mul_le_mul_right L.pitch (show k + 1 ≤ count by omega)
      rw [ho, hPitch', plusOut]
      dsimp only [outputAt]
      fits [hmul]
    wram_call (step_exec x (fields i) hTwo ((hSizes i).trans hCap) h1 readSel
      readTable (by rw [ht, hs]; fits) (by fits) (by rw [hp]; fits [hEndBit]) outputFit
      (by omega) (by fits) hLit)
      with y ⟨hNewSel, hNewBit, hNewOut, hNewRem, hNewTab, hNewStride, hNewPitch, hNewZero,
        hNewOne, hmSelf, hmNe⟩
    refine ⟨by have := hSizes i; dsimp [size] at *; omega,
      ⟨k + 1, by omega, by omega, by rw [hNewBit, hp, offsetNext, Nat.add_assoc]; rfl,
        by rw [hNewOut, ho, hPitch', plusOut], by omega, hNewTab.trans ht, hNewStride.trans hs,
        hNewPitch.trans hPitch', hNewZero.trans h0, hNewOne, fun j hj => ?_, fun a ha => ?_⟩,
      by omega⟩
    · by_cases he : j.val = k
      · obtain rfl : j = i := Fin.ext he
        exact ho ▸ hmSelf
      · exact (hmNe _ (ho ▸ ne_of_lt (inc _ _ (by omega)))).trans (hxmem ▸ written j (by omega))
    · exact (hmNe a (ho ▸ ha k (by omega))).trans (hxmem ▸ frame a fun j hj => ha j (by omega))
  · intro v m ⟨k, hk, _, _, _, hlen, _, _, _, hzero, _, hWritten, frame⟩ hStop
    obtain rfl : k = count := by omega
    exact ⟨le_rfl, fun i => hWritten i i.isLt, fun a ha => frame _ fun j hj => ha ⟨j, hj⟩⟩

end Cslib.WordRAM.SelectedFieldScatter

end
