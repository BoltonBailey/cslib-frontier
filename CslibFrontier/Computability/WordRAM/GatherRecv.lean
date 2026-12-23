/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.MemorySlice
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.TableRows
import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Gather the received blocks of a lane

The local directory stores a table of pairs `(base, mask)`. A lane `s` selects
the arc `base + (mask ^^^ s)` from each row. Every arc owns a directory block of
`q` words and a payload block whose offset and width are read from two arrays.
The program copies both blocks of each selected arc to the output, in table order.

## Main definitions

* `code` gathers the blocks with the exact-basis copy program.

## Main results

* `exec` gives the output block, its end address, the memory frame and the cost:
  seven steps per copied word, thirty-six per row and three more.
-/

public section

namespace Cslib.WordRAM.GatherRecv

/-- Address of the next table row. -/
abbrev tblPtr : Fin 17 := 0
/-- Base address of the directory blocks. -/
abbrev dirBase : Fin 17 := 1
/-- Base address of the payload blocks. -/
abbrev payBase : Fin 17 := 2
/-- Base address of the payload widths. -/
abbrev widthArr : Fin 17 := 3
/-- Base address of the payload offsets. -/
abbrev startArr : Fin 17 := 4
/-- Width of every directory block. -/
abbrev qDir : Fin 17 := 5
/-- Lane used to select the arcs. -/
abbrev sVal : Fin 17 := 6
/-- Address of the next output cell. -/
abbrev dst : Fin 17 := 7
/-- Number of rows still to read. -/
abbrev rem : Fin 17 := 8
private abbrev zero : Fin 17 := 9
private abbrev bank (i : Fin 7) : Fin 17 := Fin.natAdd 10 i
private abbrev src : Fin 17 := bank ArrayCopy.src
private abbrev dest : Fin 17 := bank ArrayCopy.dst
private abbrev len : Fin 17 := bank ArrayCopy.len
private abbrev arc : Fin 17 := bank ArrayCopy.addr
private abbrev tmp : Fin 17 := bank ArrayCopy.value
private abbrev one : Fin 17 := bank ArrayCopy.one

private def copy : Code .exact 17 := ArrayCopy.exactProgram.rename bank

private def prepDir : Code .exact 17 :=
  ram_exact[one ← #1; arc ← *tblPtr; tmp ← tblPtr + one; tmp ← *tmp; tmp ← tmp ^^^ sVal;
    arc ← arc + tmp; src ← arc * qDir; src ← dirBase + src; dest ← dst; len ← qDir]

private def prepPay : Code .exact 17 :=
  ram_exact[dst ← dest + len; one ← #1;
    arc ← *tblPtr; tblPtr ← tblPtr + one; tmp ← *tblPtr; tblPtr ← tblPtr + one;
    rem ← rem - one; tmp ← tmp ^^^ sVal; arc ← arc + tmp;
    len ← widthArr + arc; len ← *len; src ← startArr + arc; src ← *src; src ← payBase + src;
    dest ← dst]

private def body : Code .exact 17 :=
  .seq prepDir (.seq copy (.seq prepPay (.seq copy ram_exact[dst ← dest + len])))

/-- Copy the directory and payload blocks of `rem` selected arcs to `dst`, advancing `dst`. -/
def code : Code .exact 17 :=
  .seq ram_exact[zero ← #0] (.loop (.lt zero rem) body)

/-- A copied prefix holds the words of its source slice. -/
private theorem holdsList_copyPrefix (mem : ℕ → ℕ) (s d k : ℕ) :
    Block.HoldsList d (readMemSlice mem s k) (ArrayCopy.copyPrefix mem s d k) := by
  intro i
  have hi : i.val < k := by simpa using i.isLt
  change ArrayCopy.copyPrefix mem s d k (d + i.val) = (readMemSlice mem s k)[i.val]
  rw [ArrayCopy.copyPrefix_read hi, getElem_readMemSlice]

/-- The directory block and then the payload block of the arc that row `e` selects. -/
private def block (mem : ℕ → ℕ) (dir0 pay0 wArr0 stArr0 q s0 : ℕ) (e : ℕ × ℕ) : List ℕ :=
  readMemSlice mem (dir0 + (e.1 + (e.2 ^^^ s0)) * q) q ++
    readMemSlice mem (pay0 + mem (stArr0 + (e.1 + (e.2 ^^^ s0))))
      (mem (wArr0 + (e.1 + (e.2 ^^^ s0))))

/-- One row: memory below `lo` still holds the sources, and the output starts at `cur ≥ lo`. -/
private theorem body_exec {w tCur dir0 pay0 wArr0 stArr0 q s0 lo cur n : ℕ} {mem : ℕ → ℕ}
    {e : ℕ × ℕ} (z : Data 17)
    (ht : z.regs tblPtr = tCur) (hd : z.regs dirBase = dir0) (hp : z.regs payBase = pay0)
    (hwA : z.regs widthArr = wArr0) (hsA : z.regs startArr = stArr0) (hq : z.regs qDir = q)
    (hs : z.regs sVal = s0) (hdz : z.regs dst = cur) (hr : z.regs rem = n + 1)
    (hAgree : ∀ a < lo, z.mem a = mem a) (hLo : lo ≤ cur)
    (hE : mem tCur = e.1 ∧ mem (tCur + 1) = e.2) (hTbl : tCur + 2 ≤ lo) (hn : n < lo)
    (hDir : dir0 + (e.1 + (e.2 ^^^ s0)) * q + q ≤ lo)
    (hArr : wArr0 + (e.1 + (e.2 ^^^ s0)) < lo ∧ stArr0 + (e.1 + (e.2 ^^^ s0)) < lo)
    (hPay : pay0 + mem (stArr0 + (e.1 + (e.2 ^^^ s0))) + mem (wArr0 + (e.1 + (e.2 ^^^ s0))) ≤ lo)
    (hFit : Fits w (cur + (block mem dir0 pay0 wArr0 stArr0 q s0 e).length)) :
    let blk := block mem dir0 pay0 wArr0 stArr0 q s0 e
    ∃ y, ExecWithin w body z y (7 * blk.length + 34) ∧ y.regs tblPtr = tCur + 2 ∧
      y.regs dst = cur + blk.length ∧ y.regs rem = n ∧ Block.HoldsList cur blk y.mem ∧
      ∀ b, b < cur ∨ cur + blk.length ≤ b → y.mem b = z.mem b := by
  obtain ⟨e1, e2⟩ := e
  dsimp only [block] at hE hDir hArr hPay hFit ⊢
  have hDirS := readMemSlice_congr (base := dir0 + (e1 + (e2 ^^^ s0)) * q) (len := q)
    fun i _ => hAgree _ (by omega)
  have hW := hAgree _ hArr.1
  have hSt := hAgree _ hArr.2
  rw [← hW, ← hSt] at hPay hFit ⊢
  have hPayS := readMemSlice_congr (base := pay0 + z.mem (stArr0 + (e1 + (e2 ^^^ s0))))
    (len := z.mem (wArr0 + (e1 + (e2 ^^^ s0)))) fun i _ => hAgree _ (by omega)
  rw [← hDirS, ← hPayS]
  simp only [List.length_append, length_readMemSlice] at hFit ⊢
  have hE1 : z.mem tCur = e1 := (hAgree _ (by omega)).trans hE.1
  have hE2 : z.mem (tCur + 1) = e2 := (hAgree _ (by omega)).trans hE.2
  unfold body prepDir prepPay copy
  wram_exec [ht, hd, hq, hs, hdz, hE1, hE2]
  wram_call (ArrayCopy.exec_exact_with_registers (w := w)) renamed
    with z1 ⟨⟨img1, src1, out1, len1⟩, regs1⟩
  wram_simp at img1 src1 out1 len1
  have r1 : z1.mem tCur = e1 := by rw [img1, ArrayCopy.copyPrefix_outside (by omega)]; exact hE1
  have r2 : z1.mem (tCur + 1) = e2 := by
    rw [img1, ArrayCopy.copyPrefix_outside (by omega)]; exact hE2
  have rW : z1.mem (wArr0 + (e1 + (e2 ^^^ s0))) = z.mem (wArr0 + (e1 + (e2 ^^^ s0))) := by
    rw [img1, ArrayCopy.copyPrefix_outside (by omega)]
  have rS : z1.mem (stArr0 + (e1 + (e2 ^^^ s0))) = z.mem (stArr0 + (e1 + (e2 ^^^ s0))) := by
    rw [img1, ArrayCopy.copyPrefix_outside (by omega)]
  wram_exec [regs1, src1, out1, len1, ht, hp, hwA, hsA, hs, hr, hdz, r1, r2, rW, rS]
  wram_call (ArrayCopy.exec_exact_with_registers (w := w)) renamed
    with z2 ⟨⟨img2, src2, out2, len2⟩, regs2⟩
  wram_simp at img2 src2 out2 len2
  wram_exec [regs2, src2, out2, len2]
  rw [img1] at img2
  have hPS : readMemSlice (ArrayCopy.copyPrefix z.mem (dir0 + (e1 + (e2 ^^^ s0)) * q) cur q)
      (pay0 + z.mem (stArr0 + (e1 + (e2 ^^^ s0)))) (z.mem (wArr0 + (e1 + (e2 ^^^ s0)))) =
      readMemSlice z.mem (pay0 + z.mem (stArr0 + (e1 + (e2 ^^^ s0))))
        (z.mem (wArr0 + (e1 + (e2 ^^^ s0)))) :=
    readMemSlice_congr fun i hi => ArrayCopy.copyPrefix_outside (by omega)
  have hPay' := holdsList_copyPrefix
    (ArrayCopy.copyPrefix z.mem (dir0 + (e1 + (e2 ^^^ s0)) * q) cur q)
    (pay0 + z.mem (stArr0 + (e1 + (e2 ^^^ s0)))) (cur + q) (z.mem (wArr0 + (e1 + (e2 ^^^ s0))))
  rw [← img2, hPS] at hPay'
  have hDir' := (holdsList_copyPrefix z.mem (dir0 + (e1 + (e2 ^^^ s0)) * q) cur q).frame
    (mem' := z2.mem) fun b _ hb => by
      rw [img2, ArrayCopy.copyPrefix_outside (by simp at hb; omega)]
  wram_simp [regs2]
  refine ⟨by omega, hDir'.append (by simpa using hPay'), fun b hb => ?_⟩
  rw [img2, ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega)]

/-- The blocks of all rows have `q` directory words and the payload width for each row. -/
private theorem length_flatMap_block (mem : ℕ → ℕ) (dir0 pay0 wArr0 stArr0 q s0 : ℕ)
    (l : List (ℕ × ℕ)) :
    (l.flatMap (block mem dir0 pay0 wArr0 stArr0 q s0)).length =
      l.length * q + (l.map fun e => mem (wArr0 + (e.1 + (e.2 ^^^ s0)))).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.flatMap_cons, List.length_append, block, length_readMemSlice,
      ih, List.length_cons, List.map_cons, List.sum_cons, Nat.add_one_mul]; omega

/-- Gather in seven steps per copied word, thirty-six per row and three more. Row `(base, mask)`
selects the arc `a = base + (mask ^^^ s0)`; its directory block is the `q` words at
`dir0 + a * q` and its payload block is the `width[a]` words at `pay0 + start[a]`. The table,
both arrays and all selected blocks lie below the output, so every address the program forms
fits a word once the end of the output does. -/
theorem exec {w : ℕ} (tblBase dir0 pay0 wArr0 stArr0 q s0 dst0 : ℕ) (entries : List (ℕ × ℕ))
    (x : Data 17)
    (hTbl : x.regs tblPtr = tblBase) (hDir : x.regs dirBase = dir0)
    (hPay : x.regs payBase = pay0) (hWArr : x.regs widthArr = wArr0)
    (hStArr : x.regs startArr = stArr0) (hQ : x.regs qDir = q) (hS : x.regs sVal = s0)
    (hDst : x.regs dst = dst0) (hRem : x.regs rem = entries.length)
    (image : Block.HoldsList tblBase (Block.pairWords entries) x.mem)
    (hTblBelow : tblBase + 2 * entries.length ≤ dst0)
    (hDirBelow : ∀ e ∈ entries, dir0 + (e.1 + (e.2 ^^^ s0)) * q + q ≤ dst0)
    (hArrBelow : ∀ e ∈ entries,
      wArr0 + (e.1 + (e.2 ^^^ s0)) < dst0 ∧ stArr0 + (e.1 + (e.2 ^^^ s0)) < dst0)
    (hPayBelow : ∀ e ∈ entries,
      pay0 + x.mem (stArr0 + (e.1 + (e.2 ^^^ s0))) + x.mem (wArr0 + (e.1 + (e.2 ^^^ s0))) ≤ dst0)
    (hFitDst : Fits w (dst0 + entries.length * q +
      (entries.map fun e => x.mem (wArr0 + (e.1 + (e.2 ^^^ s0)))).sum)) :
    let out := entries.flatMap fun e =>
      readMemSlice x.mem (dir0 + (e.1 + (e.2 ^^^ s0)) * q) q ++
        readMemSlice x.mem (pay0 + x.mem (stArr0 + (e.1 + (e.2 ^^^ s0))))
          (x.mem (wArr0 + (e.1 + (e.2 ^^^ s0))))
    ∃ y, ExecWithin w code x y (7 * out.length + 36 * entries.length + 3) ∧
      y.regs dst = dst0 + out.length ∧ Block.HoldsList dst0 out y.mem ∧
      ∀ a, a < dst0 ∨ dst0 + out.length ≤ a → y.mem a = x.mem a := by
  change let out := entries.flatMap (block x.mem dir0 pay0 wArr0 stArr0 q s0); _
  intro out
  have hLen : out.length = entries.length * q +
      (entries.map fun e => x.mem (wArr0 + (e.1 + (e.2 ^^^ s0)))).sum :=
    length_flatMap_block ..
  have hEntries := Block.holdsList_pairs_iff.mp image
  apply WP.exists_execWithin
  unfold code
  wram_exec []
  let pre (k : ℕ) := (entries.take k).flatMap (block x.mem dir0 pay0 wArr0 stArr0 q s0)
  let I (z : Data 17) : Prop :=
    ∃ k ≤ entries.length, z.regs tblPtr = tblBase + 2 * k ∧ z.regs dst = dst0 + (pre k).length ∧
      z.regs rem = entries.length - k ∧ Block.HoldsList dst0 (pre k) z.mem ∧
      ∀ a, a < dst0 ∨ dst0 + (pre k).length ≤ a → z.mem a = x.mem a
  let Φ (z : Data 17) : ℕ := 7 * (dst0 + out.length - z.regs dst) + 36 * z.regs rem
  wram_loop_potential I potential Φ [hTbl, hDir, hPay, hWArr, hStArr, hQ, hS, hDst, hRem]
  · exact ⟨0, Nat.zero_le _, by simp [pre, Block.holdsList_nil]⟩
  · rintro v m ⟨k, hk, ht, hd, hr, hBits, hFr⟩ hlt
    have hklt : k < entries.length := by omega
    have heIn : entries[k] ∈ entries := List.getElem_mem hklt
    have hPreE : pre (k + 1) = pre k ++ block x.mem dir0 pay0 wArr0 stArr0 q s0 entries[k] := by
      change (entries.take (k + 1)).flatMap _ = _
      rw [List.take_succ_eq_append_getElem hklt, List.flatMap_append, List.flatMap_singleton]
    have hPre : (pre (k + 1)).length ≤ out.length := ((List.take_prefix (k + 1) entries).flatMap
      (block x.mem dir0 pay0 wArr0 stArr0 q s0)).length_le
    rw [hPreE, List.length_append] at hPre
    have hAgree : ∀ a < dst0, m a = x.mem a := fun a ha => hFr a (.inl ha)
    have hFitE : Fits w (dst0 + (pre k).length +
        (block x.mem dir0 pay0 wArr0 stArr0 q s0 entries[k]).length) := by
      fits
    wram_call (body_exec (w := w) (tCur := tblBase + 2 * k) (dir0 := dir0) (pay0 := pay0)
        (wArr0 := wArr0) (stArr0 := stArr0) (q := q) (s0 := s0) (lo := dst0)
        (cur := dst0 + (pre k).length) (n := entries.length - k - 1) (mem := x.mem)
        (e := entries[k]) ..) framed
      [ht, hDir, hPay, hWArr, hStArr, hQ, hS, hd, hr, hAgree, hEntries ⟨k, hklt⟩,
        hDirBelow _ heIn, hArrBelow _ heIn, hPayBelow _ heIn, hFitE]
      with v' m' ⟨ht', hd', hr', hBitsE, hFrE⟩
    refine ⟨⟨k + 1, by omega, by omega, ?_, by omega, ?_, fun a ha => ?_⟩, ?_⟩
    · rw [hPreE, List.length_append]
      omega
    · rw [hPreE]
      exact (hBits.frame fun a _ ha => hFrE a (.inl ha)).append hBitsE
    · rw [hPreE, List.length_append] at ha
      exact (hFrE a (by omega)).trans (hFr a (by omega))
    · wram_simp [Φ, hd, hd', hr, hr']
      omega
  · rintro v m ⟨k, hk, _, hd, hr, hBits, hFr⟩ hstop
    obtain rfl : k = entries.length := by omega
    have hAll : pre entries.length = out := by simp only [pre, out, List.take_length]
    rw [hAll] at hd hBits hFr
    refine ⟨?_, hd, hBits, hFr⟩
    wram_simp [Φ, hRem, hDst]
    exact le_rfl

end Cslib.WordRAM.GatherRecv
