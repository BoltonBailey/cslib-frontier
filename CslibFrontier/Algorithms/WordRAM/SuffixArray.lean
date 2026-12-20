/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SuffixArray.Kasai
public import CslibFrontier.Algorithms.Lean.SuffixArray.Search
public import CslibFrontier.Algorithms.WordRAM.BinarySearch
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Tactic.UpdateSimp

/-!
# Suffix-Array LCP Construction and Pattern Search on the Word RAM

This module implements Kasai et al.'s linear-time LCP array construction
(`[KasaiLeeArimuraArikawaPark2001]`) and Manber and Myers's `O(|p| log |sa|)` suffix-array pattern
search (`[ManberMyers1993]`) as uniform 20-register `Basis.standard` Word-RAM programs over word
arrays, charging every memory read and write, rank-array scatter step, character comparison,
arithmetic operation, and loop branch.

## Memory layouts and cost bounds

1. **Kasai LCP array construction (`kasaiCode`, `kasaiProgram`):**
   * **Input (`State.init I.encode`):** `KasaiInput.encode I = |text| :: |sa| :: (text ++ sa)`
     places `|text|` at `mem[1]`, `|sa|` at `mem[2]`, `text` at `[3, 3 + |text|)`, and `sa` at
     `[3 + |text|, 3 + |text| + |sa|)`.
   * **Workspace and output:** zero-initializes the rank array `rk` at
     `[3 + |text| + |sa|, 3 + 2 * |text| + |sa|)` via `Cslib.WordRAM.zeroFill`, scatters ranks from
     `sa`, and writes `kasai I.text I.sa` (`= lcpArray I.text I.sa` when
     `IsSuffixArray I.text I.sa`) as a length-prefixed array at
     `y.regs Reg.out = 3 + 2 * |text| + |sa|`, preserving `text` and `sa`.
   * **Amortized analysis and time:** using the potential
     $$\Phi(i, h) = 47 \cdot (|text| - i) - 14 \cdot \min(h, |text| - i),$$
     each matched character in `kasaiExtBody` (`14` instructions) increases `h` up to at most
     `|text| - i`, while `h` drops by at most `1` between text positions. On every input
     `(text, sa)` and word width `w` with `Fits w (3 * |text| + |sa| + 4)`, `kasaiCode` executes
     within `55 * |text| + 8 * |sa| + 25` instructions (`55 * |text| + 8 * |sa| + 26` for
     `kasaiProgram`, and `63 * |text| + 26` when `IsSuffixArray I.text I.sa`).

2. **Suffix-array rank-interval and occurrence search (`rangeSearchCode`, `rangeSearchProgram`,
   `occurrencesCode`, `occurrencesProgram`):**
   * **Input (`State.init I.encode`):**
     `SearchInput.encode I = |text| :: |sa| :: |pat| :: (text ++ sa ++ pat)` places `|text|`,
     `|sa|`, `|pat|` at `mem[1..3]` and `text`, `sa`, `pat` contiguously from `mem[4]`.
   * **Execution and time:** runs `Cslib.Algorithms.WordRAM.BinarySearch.bisectCode` twice over
     `[0, |sa|)` using an overflow-safe `O(|pat|)` suffix-comparison probe (`16 * |pat| + 24`
     instructions per probe).
     - `rangeSearchProgram` outputs `[(search I.text I.sa I.pat).1, (search I.text I.sa I.pat).2]`
       at `y.regs Reg.out = 4 + |text| + |sa| + |pat|` within
       `(32 * |pat| + 63) * (Nat.log 2 |sa| + 1) + 26` instructions (`O(|pat| log |sa|)` independent
       of occurrence count) whenever `Fits w (|text| + |sa| + |pat| + 6)`.
     - `occurrencesProgram` outputs `occurrences I.text I.sa I.pat` within
       `(32 * |pat| + 63) * (Nat.log 2 |sa| + 1) + 9 * |occurrences I.text I.sa I.pat| + 27`
       instructions whenever `Fits w (|text| + 2 * |sa| + |pat| + 6)`.

## Main definitions

* `Cslib.Algorithms.WordRAM.SuffixArray.KasaiInput`, `KasaiInput.encode`: input record and word
  encoding for Kasai LCP construction.
* `Cslib.Algorithms.WordRAM.SuffixArray.SearchInput`, `SearchInput.encode`: input record and word
  encoding for suffix-array pattern search.
* `Cslib.Algorithms.WordRAM.SuffixArray.Reg.out`: output base register (`19`).
* `Cslib.Algorithms.WordRAM.SuffixArray.kasaiCode`, `kasaiProgram`: Word-RAM Kasai LCP construction.
* `Cslib.Algorithms.WordRAM.SuffixArray.rangeSearchCode`, `rangeSearchProgram`: Word-RAM
  `O(|pat| log |sa|)` suffix-array rank-interval search.
* `Cslib.Algorithms.WordRAM.SuffixArray.occurrencesCode`, `occurrencesProgram`: Word-RAM
  `O(|pat| log |sa| + occ)` suffix-array occurrence-list search.

## Main results

* `Cslib.Algorithms.WordRAM.SuffixArray.kasaiCode_exec`, `kasaiProgram_computesListInTime`, and
  `kasaiProgram_computesLcpArrayInTime`: linear-time Word-RAM Kasai LCP bounds.
* `Cslib.Algorithms.WordRAM.SuffixArray.rangeSearchCode_exec` and
  `rangeSearchProgram_computesListInTime`: `O(|pat| log |sa|)` Word-RAM rank-interval search bounds.
* `Cslib.Algorithms.WordRAM.SuffixArray.occurrencesCode_exec`,
  `occurrencesProgram_computesListInTime`, and `occurrencesProgram_computesListInTime_worstCase`:
  `O(|pat| log |sa| + occ)` and `O(|pat| log |sa| + |sa|)` Word-RAM occurrence-reporting bounds.

## References

* [T. Kasai, G. Lee, H. Arimura, S. Arikawa, and K. Park, *Linear-Time Longest-Common-Prefix
  Computation in Suffix Arrays and Its Applications*][KasaiLeeArimuraArikawaPark2001]
* [U. Manber and G. Myers, *Suffix Arrays: A New Method for On-Line String
  Searches*][ManberMyers1993]
-/

public section

namespace Cslib.Algorithms.WordRAM.SuffixArray

open Cslib.ForMathlib.List
open Cslib.WordRAM
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.WordRAM.BinarySearch (bisectCode bisectCode_exec)

/-! ## Input encodings and registers -/

/-- Input to Word-RAM Kasai LCP array construction: a word `text` and a candidate suffix array
`sa`. -/
structure KasaiInput where
  /-- Input text over word alphabet `ℕ`. -/
  text : List ℕ
  /-- Candidate suffix array (list of starting positions). -/
  sa : List ℕ
  deriving DecidableEq, Repr

/-- Flat word-list encoding `[|text|, |sa|] ++ text ++ sa`: `State.init I.encode` places `|text|`
at `mem[1]`, `|sa|` at `mem[2]`, `text` at `[3, 3 + |text|)`, and `sa` at
`[3 + |text|, 3 + |text| + |sa|)`. -/
@[expose] def KasaiInput.encode (I : KasaiInput) : List ℕ :=
  I.text.length :: I.sa.length :: (I.text ++ I.sa)

/-- Input to Word-RAM suffix-array pattern search: text `text`, suffix array `sa`, and pattern
`pat`. -/
structure SearchInput where
  /-- Input text over word alphabet `ℕ`. -/
  text : List ℕ
  /-- Suffix array of `text` (list of starting positions). -/
  sa : List ℕ
  /-- Pattern to search for in `text`. -/
  pat : List ℕ
  deriving DecidableEq, Repr

/-- Flat word-list encoding `[|text|, |sa|, |pat|] ++ text ++ sa ++ pat`: `State.init I.encode`
places `|text|`, `|sa|`, `|pat|` at `mem[1..3]`, `text` at `[4, 4 + |text|)`, `sa` at
`[4 + |text|, 4 + |text| + |sa|)`, and `pat` at
`[4 + |text| + |sa|, 4 + |text| + |sa| + |pat|)`. -/
@[expose] def SearchInput.encode (I : SearchInput) : List ℕ :=
  I.text.length :: I.sa.length :: I.pat.length :: (I.text ++ I.sa ++ I.pat)

private abbrev zero : Fin 20 := 0
private abbrev one : Fin 20 := 1
private abbrev textBase : Fin 20 := 2
private abbrev textLen : Fin 20 := 3
private abbrev saBase : Fin 20 := 4
private abbrev saLen : Fin 20 := 5
private abbrev rkBase : Fin 20 := 6
private abbrev patBase : Fin 20 := 6
private abbrev lcpBase : Fin 20 := 7
private abbrev patLen : Fin 20 := 7
private abbrev regi : Fin 20 := 8
private abbrev loReg : Fin 20 := 8
private abbrev regh : Fin 20 := 9
private abbrev hiReg : Fin 20 := 9
private abbrev regr : Fin 20 := 10
private abbrev midReg : Fin 20 := 10
private abbrev regj : Fin 20 := 11
private abbrev resReg : Fin 20 := 11
private abbrev savedLo : Fin 20 := 12
private abbrev posReg : Fin 20 := 13
private abbrev regk : Fin 20 := 14
private abbrev go : Fin 20 := 15
private abbrev t0 : Fin 20 := 16
private abbrev t1 : Fin 20 := 17
private abbrev twoReg : Fin 20 := 18

/-- Output base register (`19`) for all programs in `Cslib.Algorithms.WordRAM.SuffixArray`. -/
abbrev Reg.out : Fin 20 := 19

open Reg

/-! ## Shared memory helpers -/

private theorem holdsList_replicate_clear (m : ℕ → ℕ) (base k : ℕ) :
    Block.HoldsList base (List.replicate k 0) (clear m base k) := fun i => by
  change clear m base k (base + i.val) = (List.replicate k 0)[i.val]
  rw [List.getElem_replicate]
  exact Block.realizes_clear m base k ⟨i.val, by simpa using i.isLt⟩

private theorem holdsList_set!_lt {base : ℕ} {arr : Array ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList base arr.toList mem) {idx : ℕ} (hidx : idx < arr.size) (v : ℕ) :
    Block.HoldsList base (arr.set! idx v).toList (Function.update mem (base + idx) v) := by
  rintro ⟨jv, hjv⟩
  have hj : jv < arr.size := by
    simpa only [Array.length_toList, Array.set!_eq_setIfInBounds,
      Array.size_setIfInBounds] using hjv
  change Function.update mem (base + idx) v (base + jv) = (arr.set! idx v).toList[jv]
  rw [Array.getElem_toList]
  simp only [Array.set!_eq_setIfInBounds]
  by_cases heq : jv = idx
  · subst heq; rw [Function.update_self, Array.getElem_setIfInBounds_self]
  · update_simp
    rw [Array.getElem_setIfInBounds_ne hj (Ne.symm heq)]
    exact (h.get jv (by simpa using hj)).trans (Array.getElem_toList _)

private theorem holdsList_set!_ge {base : ℕ} {arr : Array ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList base arr.toList mem) {idx : ℕ} (hidx : ¬idx < arr.size) (v : ℕ) :
    Block.HoldsList base (arr.set! idx v).toList mem := by
  rwa [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_right hidx]

/-! ## Part 1: Kasai et al.'s `O(n)` LCP array construction -/

private def kasaiSetup : Code .standard 20 := ram[
  zero ← #0;
  one ← #1;
  t0 ← #2;
  textBase ← #3;
  textLen ← *one;
  saLen ← *t0;
  saBase ← textBase + textLen;
  rkBase ← saBase + saLen;
  out ← rkBase + textLen;
  *out ← textLen;
  lcpBase ← out + one ]

private def kasaiZeroInit : Code .standard 20 := ram[
  t0 ← rkBase;
  ⟪zeroFill t0 out zero one⟫;
  t0 ← lcpBase;
  t1 ← lcpBase + textLen;
  ⟪zeroFill t0 t1 zero one⟫ ]

private def scatterBody : Code .standard 20 := ram[
  t0 ← saBase + regi;
  t0 ← *t0;
  if t0 < textLen then [
    t1 ← rkBase + t0;
    *t1 ← regi;
    regi ← regi + one
  ] else [
    regi ← regi + one
  ] ]

private def scatterCode : Code .standard 20 :=
  .seq (ram[ regi ← zero ]) (.loop (.lt regi saLen) scatterBody)

private def kasaiExtLoads : Code .standard 20 := ram[
  t0 ← regj + regh;
  t0 ← textBase + t0;
  t0 ← *t0;
  t1 ← regi + regh;
  t1 ← textBase + t1;
  t1 ← *t1 ]

private def kasaiExtBody : Code .standard 20 := ram[
  t0 ← textLen - regi;
  if regh < t0 then [
    t0 ← textLen - regh;
    if regj < t0 then [
      ⟪kasaiExtLoads⟫;
      if t0 = t1 then [
        regh ← regh + one
      ] else [
        go ← zero
      ]
    ] else [
      go ← zero
    ]
  ] else [
    go ← zero
  ] ]

private def kasaiBody : Code .standard 20 := ram[
  t0 ← rkBase + regi;
  regr ← *t0;
  if regr = zero then [
    regi ← regi + one
  ] else [
    t0 ← regr - one;
    if t0 < saLen then [
      t1 ← saBase + t0;
      regj ← *t1
    ] else [
      regj ← zero
    ];
    go ← one;
    ⟪.loop (.lt zero go) kasaiExtBody⟫;
    if regr < textLen then [
      t0 ← lcpBase + regr;
      *t0 ← regh
    ] else [
      t0 ← zero
    ];
    regh ← regh - one;
    regi ← regi + one
  ] ]

private def kasaiMainCode : Code .standard 20 :=
  .seq (ram[ regi ← zero; regh ← zero ]) (.loop (.lt regi textLen) kasaiBody)

/-- Structured 20-register Word-RAM program computing `kasai I.text I.sa` at `Reg.out`. -/
def kasaiCode : Code .standard 20 :=
  .seq (.seq kasaiSetup kasaiZeroInit) (.seq scatterCode kasaiMainCode)

/-- Uniform `Basis.standard` Word-RAM program for Kasai et al.'s LCP array construction. -/
def kasaiProgram : Program .standard 20 := kasaiCode.program out

private structure KasaiRegs (I : KasaiInput) (x : Data 20) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  tb_eq : x.regs textBase = 3
  tl_eq : x.regs textLen = I.text.length
  sb_eq : x.regs saBase = 3 + I.text.length
  sl_eq : x.regs saLen = I.sa.length
  rkb_eq : x.regs rkBase = 3 + I.text.length + I.sa.length
  out_eq : x.regs out = 3 + 2 * I.text.length + I.sa.length
  lcpb_eq : x.regs lcpBase = 4 + 2 * I.text.length + I.sa.length

private structure KasaiMem (I : KasaiInput) (rk lcp : List ℕ) (m : ℕ → ℕ) : Prop where
  out_hdr : m (3 + 2 * I.text.length + I.sa.length) = I.text.length
  txt_holds : Block.HoldsList 3 I.text m
  sa_holds : Block.HoldsList (3 + I.text.length) I.sa m
  rk_holds : Block.HoldsList (3 + I.text.length + I.sa.length) rk m
  lcp_holds : Block.HoldsList (4 + 2 * I.text.length + I.sa.length) lcp m

private theorem init_kasaiEncode (I : KasaiInput) :
    let x : Data 20 := Data.init I.encode
    x.mem 1 = I.text.length ∧ x.mem 2 = I.sa.length ∧
      Block.HoldsList 3 I.text x.mem ∧
      Block.HoldsList (3 + I.text.length) I.sa x.mem := by
  simpa only [KasaiInput.encode, Block.holdsList_cons_iff, Block.holdsList_append_iff] using
    Block.holdsList_init (r := 20) I.encode

private theorem kasaiSetupAndZero_spec (I : KasaiInput) {w : ℕ}
    (hw : Fits w (3 * I.text.length + I.sa.length + 4)) :
    ∃ x₁, ExecWithin w (.seq kasaiSetup kasaiZeroInit) (Data.init I.encode) x₁
        (8 * I.text.length + 18) ∧
      KasaiRegs I x₁ ∧
      KasaiMem I (rankArray I.text.length []).toList (List.replicate I.text.length 0) x₁.mem := by
  obtain ⟨hm1, hm2, htxt, hsa⟩ := init_kasaiEncode I
  let n := I.text.length
  let m := I.sa.length
  wram_exec * [kasaiSetup, kasaiZeroInit, Data.init_regs, hm1, hm2]
  refine WP.of_execWithin (zeroFill_exec (cur := t0) (stop := out) (zero := zero) (one := one)
    (by decide) (by decide) (by decide) (by wram_simp) (by wram_simp) ?_ ?_).within ?_
  · wram_simp; omega
  · wram_simp; fits
  wram_exec * [← Data.set_regs]
  refine WP.of_execWithin (zeroFill_exec (cur := t0) (stop := t1) (zero := zero) (one := one)
    (by decide) (by decide) (by decide) (by wram_simp [← Data.set_regs])
    (by wram_simp [← Data.set_regs]) ?_ ?_).within ?_
  · wram_simp [← Data.set_regs]; omega
  · wram_simp [← Data.set_regs]; fits
  have hout : 3 + I.text.length + I.sa.length + I.text.length =
      3 + 2 * I.text.length + I.sa.length := by omega
  have hlcp : 3 + 2 * I.text.length + I.sa.length + 1 =
      4 + 2 * I.text.length + I.sa.length := by omega
  have hsub₁ : 3 + 2 * I.text.length + I.sa.length - (3 + I.text.length + I.sa.length) =
      I.text.length := by omega
  have hsub₂ : 4 + 2 * I.text.length + I.sa.length + I.text.length -
      (4 + 2 * I.text.length + I.sa.length) = I.text.length := by omega
  wram_simp [← Data.set_regs, Data.write_mem, Data.set_mem, hout, hlcp, hsub₁, hsub₂]
  refine ⟨by omega, by constructor <;> wram_simp [← Data.set_regs], ?_⟩
  have hclr (a : ℕ) (ha : a < 3 + n + m ∨ a = 3 + 2 * n + m) :
      clear (clear (Function.update (Data.init I.encode : Data 20).mem (3 + 2 * n + m) n)
        (3 + n + m) n) (4 + 2 * n + m) n a =
      Function.update (Data.init I.encode : Data 20).mem (3 + 2 * n + m) n a := by
    rw [clear_of_not_owns (by simp only [Block.Owns]; omega),
      clear_of_not_owns (by simp only [Block.Owns]; omega)]
  refine ⟨(hclr _ (Or.inr rfl)).trans (Function.update_self _ _ _),
    htxt.frame fun a _ ha2 => by
      rw [hclr a (Or.inl (by omega))]
      update_simp,
    hsa.frame fun a _ ha2 => by
      rw [hclr a (Or.inl (by omega))]
      update_simp,
    ?_, holdsList_replicate_clear _ (4 + 2 * n + m) n⟩
  rw [rankArray_nil, Array.toList_replicate]
  exact (holdsList_replicate_clear _ (3 + n + m) n).frame fun a _ ha2 => by
    simp only [List.length_replicate] at ha2
    exact clear_of_not_owns (by simp only [Block.Owns]; omega)

private theorem scatterCode_spec (I : KasaiInput) {w : ℕ}
    (hw : Fits w (3 * I.text.length + I.sa.length + 4))
    (x₁ : Data 20) (hrx₁ : KasaiRegs I x₁)
    (hmem₁ : KasaiMem I (rankArray I.text.length []).toList
      (List.replicate I.text.length 0) x₁.mem) :
    ∃ x₂, ExecWithin w scatterCode x₁ x₂ (8 * I.sa.length + 3) ∧
      KasaiRegs I x₂ ∧
      KasaiMem I (rankArray I.text.length I.sa).toList (List.replicate I.text.length 0) x₂.mem := by
  let n := I.text.length
  let m := I.sa.length
  let P (r : ℕ) (s : Data 20) : Prop :=
    KasaiMem I (rankArray n (I.sa.take r)).toList (List.replicate n 0) s.mem
  wram_exec * [scatterCode]
  wram_loop_count P limit m cost 6 [hrx₁.sl_eq]
  · intro r hr v m' hidx hmem'
    have hs_sar : m' (3 + I.text.length + r) = I.sa[r] := hmem'.sa_holds.get r hr
    have htake : rankArray n (I.sa.take (r + 1)) = (rankArray n (I.sa.take r)).set! I.sa[r] r := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
        rankArray_append_singleton, List.length_take_of_le (by omega)]
    wram_exec * [scatterBody, hidx, hs_sar]
    · wram_simp [P, Data.set_mem, Data.write_mem, htake]
      refine ⟨by update_simp using hmem'.out_hdr,
        by ram_keep hmem'.txt_holds,
        by ram_keep hmem'.sa_holds,
        holdsList_set!_lt hmem'.rk_holds (by rw [size_rankArray]; exact hc) r,
        by ram_keep hmem'.lcp_holds⟩
    · wram_simp [P, Data.set_mem, htake]
      exact ⟨hmem'.out_hdr, hmem'.txt_holds, hmem'.sa_holds,
        holdsList_set!_ge hmem'.rk_holds (by simpa only [size_rankArray] using hc) r,
        hmem'.lcp_holds⟩
  · intro v m' _ hmem'
    rw [List.take_length] at hmem'
    exact ⟨by omega, by struct_frame hrx₁, hmem'⟩

private theorem kasaiExt_spec (I : KasaiInput) {w : ℕ}
    (hw : Fits w (3 * I.text.length + I.sa.length + 4))
    (x : Data 20) (hrx : KasaiRegs I x) (hgo : x.regs go = 1)
    (htxt : Block.HoldsList 3 I.text x.mem) :
    ∃ y, ExecWithin w (.loop (.lt zero go) kasaiExtBody) x y
        (14 * lcpLen (I.text.drop (x.regs regj + x.regs regh))
          (I.text.drop (x.regs regi + x.regs regh)) + 17) ∧
      y.regs regh = x.regs regh +
        lcpLen (I.text.drop (x.regs regj + x.regs regh))
          (I.text.drop (x.regs regi + x.regs regh)) ∧
      y.mem = x.mem := by
  suffices ∀ (k : ℕ) (x : Data 20),
      lcpLen (I.text.drop (x.regs regj + x.regs regh))
        (I.text.drop (x.regs regi + x.regs regh)) = k →
      KasaiRegs I x → x.regs go = 1 → Block.HoldsList 3 I.text x.mem →
      ∃ y, ExecWithin w (.loop (.lt zero go) kasaiExtBody) x y (14 * k + 17) ∧
        y.regs regh = x.regs regh + k ∧ y.mem = x.mem from
    this _ x rfl hrx hgo htxt
  intro k
  induction k with
  | zero =>
    intro x hk hrx hgo htxt
    refine WP.exists_execWithin
      (WP.loop_iter (by simp only [Cond.holds_lt, hrx.zero_eq, hgo]; exact Nat.zero_lt_one) ?_)
    wram_exec * [kasaiExtBody]
    · have hjh : x.regs regj + x.regs regh < I.text.length := by omega
      have hih : x.regs regi + x.regs regh < I.text.length := by omega
      have hne : I.text[x.regs regj + x.regs regh] ≠ I.text[x.regs regi + x.regs regh] := by
        intro heq
        rw [List.drop_eq_getElem_cons hjh, List.drop_eq_getElem_cons hih, heq,
          lcpLen_cons_cons_self] at hk
        omega
      wram_exec * [kasaiExtLoads, htxt.get _ hjh, htxt.get _ hih, hne]
      exact WP.loop_exit (by wram_simp [Cond.holds_lt, *]) ⟨by omega, by wram_simp, rfl⟩
    · exact WP.loop_exit (by wram_simp [Cond.holds_lt, *]) ⟨by omega, by wram_simp, rfl⟩
    · exact WP.loop_exit (by wram_simp [Cond.holds_lt, *]) ⟨by omega, by wram_simp, rfl⟩
  | succ k ih =>
    intro x hk hrx hgo htxt
    obtain ⟨hjh, hih, _⟩ := le_lcpLen_iff.mp (by omega : 1 ≤ lcpLen
      (I.text.drop (x.regs regj + x.regs regh)) (I.text.drop (x.regs regi + x.regs regh)))
    simp only [List.length_drop] at hjh hih
    have hjh' : x.regs regj + x.regs regh < I.text.length := by omega
    have hih' : x.regs regi + x.regs regh < I.text.length := by omega
    rw [List.drop_eq_getElem_cons hjh', List.drop_eq_getElem_cons hih',
      lcpLen_cons_cons] at hk
    split_ifs at hk with heq
    have hk' : lcpLen (I.text.drop (x.regs regj + (x.regs regh + 1)))
        (I.text.drop (x.regs regi + (x.regs regh + 1))) = k := by
      simpa only [Nat.add_assoc] using Nat.succ.inj hk
    refine WP.exists_execWithin
      (WP.loop_iter (by simp only [Cond.holds_lt, hrx.zero_eq, hgo]; exact Nat.zero_lt_one) ?_)
    wram_exec * [kasaiExtBody, kasaiExtLoads, htxt.get _ hjh', htxt.get _ hih', heq]
    wram_call (ih _ (by wram_simp [hk']) (by struct_frame hrx) (by wram_simp [hgo]) htxt)
      framed with v m ⟨hh, hm⟩
    exact ⟨by omega, by omega, hm⟩

private theorem getElem!_rankArray_le (n : ℕ) (sa : List ℕ) {i : ℕ} (hi : i < n) :
    (rankArray n sa)[i]! ≤ sa.length := by
  induction sa using List.reverseRecOn with
  | nil =>
    rw [rankArray_nil, getElem!_pos _ i (by rw [Array.size_replicate]; exact hi),
      Array.getElem_replicate]
    exact Nat.zero_le _
  | append_singleton l pos ih =>
    rw [rankArray_append_singleton, List.length_append, List.length_singleton,
      Array.set!_eq_setIfInBounds,
      getElem!_pos _ i (by rw [Array.size_setIfInBounds, size_rankArray]; exact hi)]
    by_cases hp : pos = i
    · subst hp; rw [Array.getElem_setIfInBounds_self]; omega
    · rw [Array.getElem_setIfInBounds_ne (by rw [size_rankArray]; exact hi) hp,
        ← getElem!_pos (rankArray n l) i (by rw [size_rankArray]; exact hi)]
      omega

private structure KasaiLoopInv (I : KasaiInput) (x : Data 20) : Prop where
  regs : KasaiRegs I x
  i_le : x.regs regi ≤ I.text.length
  h_le : x.regs regh ≤ I.text.length
  lcp_witness : ∃ lcp : Array ℕ, lcp.size = I.text.length ∧
    KasaiMem I (rankArray I.text.length I.sa).toList lcp.toList x.mem ∧
    (kasaiLoop I.text.toArray I.sa.toArray (rankArray I.text.length I.sa)
      (x.regs regi) (x.regs regh) lcp).toList = kasai I.text I.sa

private def kasaiPotential (I : KasaiInput) (x : Data 20) : ℕ :=
  47 * (I.text.length - x.regs regi) -
    14 * min (x.regs regh) (I.text.length - x.regs regi)

private theorem kasaiPotential_step {n i h k t : ℕ} (hi : i < n) (hk : 0 < k → h + k ≤ n - i)
    (ht : t ≤ 14 * k + 31) :
    t + 2 + (47 * (n - (i + 1)) - 14 * min (h + k - 1) (n - (i + 1))) ≤
      47 * (n - i) - 14 * min h (n - i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · omega
  · have := hk hpos; omega

private theorem kasaiBody_spec (I : KasaiInput) {w : ℕ}
    (hw : Fits w (3 * I.text.length + I.sa.length + 4))
    (x : Data 20) (hx : KasaiLoopInv I x) (hi : x.regs regi < I.text.length) :
    ∃ y T, ExecWithin w kasaiBody x y T ∧ KasaiLoopInv I y ∧
      T + 2 + kasaiPotential I y ≤ kasaiPotential I x := by
  let n := I.text.length
  let m := I.sa.length
  set i := x.regs regi
  set h := x.regs regh
  have hh_le_n : h ≤ n := hx.h_le
  set rk := rankArray n I.sa
  obtain ⟨lcp, hlcp_sz, hmem, hlcp_eq⟩ := hx.lcp_witness
  have hrk_i_mem : x.mem (3 + I.text.length + I.sa.length + x.regs regi) = rk[i]! := by
    have hsz : i < rk.size := by rw [size_rankArray]; exact hi
    have h1 := hmem.rk_holds.get i (by simpa [size_rankArray] using hi)
    rwa [Array.getElem_toList, ← getElem!_pos rk i hsz] at h1
  by_cases hr0 : rk[i]! = 0
  · change WP w kasaiBody x _
    wram_exec * [kasaiBody, hrk_i_mem, hr0]
    refine ⟨⟨by struct_frame hx.regs, by wram_simp; omega, by wram_simp; exact hh_le_n,
      ⟨lcp, hlcp_sz, hmem, ?_⟩⟩, ?_⟩
    · wram_simp
      rw [← kasaiLoop_of_rk_zero I.text.toArray I.sa.toArray rk
        (by simpa only [List.size_toArray] using hi) hr0 h lcp]
      exact hlcp_eq
    · unfold kasaiPotential; wram_simp; clear hlcp_eq hmem hrk_i_mem; omega
  · have hrk_le_m : rk[i]! ≤ m := getElem!_rankArray_le n I.sa hi
    set j_val := I.sa.toArray[rk[i]! - 1]!
    set k := lcpLen (I.text.drop (j_val + h)) (I.text.drop (i + h))
    have hk_bound : 0 < k → h + k ≤ n - i := fun hk_pos => by
      have hk_len := lcpLen_le_length_right (I.text.drop (j_val + h)) (I.text.drop (i + h))
      simp only [List.length_drop] at hk_len
      change 0 < lcpLen (I.text.drop (j_val + h)) (I.text.drop (i + h)) at hk_pos
      omega
    have hh'_le_n : h + k - 1 ≤ n := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · omega
      · have := hk_bound hkpos; omega
    have hlcp_step : (kasaiLoop I.text.toArray I.sa.toArray rk (i + 1) (h + k - 1)
        (lcp.set! rk[i]! (h + k))).toList = kasai I.text I.sa :=
      (congrArg Array.toList (kasaiLoop_of_rk_ne_zero I.text.toArray I.sa.toArray rk
        (by simpa only [List.size_toArray] using hi) hr0 h lcp)).symm.trans hlcp_eq
    have hlcp_sz' : (lcp.set! rk[i]! (h + k)).size = n := by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hlcp_sz
    have hrm : rk[i]! - 1 < m := by omega
    have hmem_sa : x.mem (3 + I.text.length + (rk[i]! - 1)) = j_val := by
      dsimp only [j_val]
      rw [hmem.sa_holds.get _ hrm, getElem!_pos I.sa.toArray (rk[i]! - 1) (by simpa using hrm),
        List.getElem_toArray]
    change WP w kasaiBody x _
    wram_exec * [kasaiBody, hrk_i_mem, hr0, hmem_sa]
    wram_call (kasaiExt_spec I hw _ (by struct_frame hx.regs) (by wram_simp) hmem.txt_holds)
      framed with v₆ m₆ ⟨hv₆_h, hm₆⟩
    wram_exec * [hv₆_h]
    all_goals
      refine ⟨⟨by struct_frame hx.regs, by wram_simp; omega, by wram_simp; exact hh'_le_n,
        ⟨lcp.set! rk[i]! (h + k), hlcp_sz', ?_, by wram_simp; exact hlcp_step⟩⟩,
        by unfold kasaiPotential; wram_simp; exact kasaiPotential_step hi hk_bound (by omega)⟩
    · wram_simp [Data.set_mem, Data.write_mem, hm₆]
      refine ⟨by update_simp using hmem.out_hdr,
        by ram_keep hmem.txt_holds, by ram_keep hmem.sa_holds,
        hmem.rk_holds.frame fun a _ ha2 => by
          rw [Array.length_toList, size_rankArray] at ha2
          update_simp,
        holdsList_set!_lt hmem.lcp_holds (by omega) (h + k)⟩
    · wram_simp [Data.set_mem, hm₆]
      exact ⟨hmem.out_hdr, hmem.txt_holds, hmem.sa_holds, hmem.rk_holds,
        holdsList_set!_ge hmem.lcp_holds (by omega) (h + k)⟩

/-- `kasaiCode` executes within `55 * |I.text| + 8 * |I.sa| + 25` instructions from
`Data.init I.encode` whenever `Fits w (3 * |I.text| + |I.sa| + 4)`, writing `kasai I.text I.sa`
as a length-prefixed array at `y.regs Reg.out = 3 + 2 * |I.text| + |I.sa|` and preserving both
`I.text` and `I.sa`. -/
theorem kasaiCode_exec (I : KasaiInput) {w : ℕ}
    (hw : Fits w (3 * I.text.length + I.sa.length + 4)) :
    ∃ y, ExecWithin w kasaiCode (Data.init I.encode) y
        (55 * I.text.length + 8 * I.sa.length + 25) ∧
      outputList y.mem (y.regs out) = kasai I.text I.sa ∧
      y.regs out = 3 + 2 * I.text.length + I.sa.length ∧
      Fits w (y.regs out + (kasai I.text I.sa).length) ∧
      Block.HoldsList 3 I.text y.mem ∧
      Block.HoldsList (3 + I.text.length) I.sa y.mem := by
  refine WP.exists_execWithin ?_
  unfold kasaiCode
  wram_call (kasaiSetupAndZero_spec I hw) with x₁ ⟨hrx₁, hmem₁⟩
  wram_call (scatterCode_spec I hw x₁ hrx₁ hmem₁) with x₂ ⟨hrx₂, hmem₂⟩
  wram_exec * [kasaiMainCode]
  wram_loop_potential (KasaiLoopInv I) potential (kasaiPotential I) [hrx₂.tl_eq, hrx₂.out_eq]
  · exact ⟨by struct_frame hrx₂, by wram_simp; exact Nat.zero_le _,
      by wram_simp; exact Nat.zero_le _,
      ⟨Array.replicate I.text.length 0, Array.size_replicate,
        by simpa only [Array.toList_replicate, Data.set_mem] using hmem₂, by wram_simp; rfl⟩⟩
  · intro v m hinv hc
    obtain ⟨z, t, hz, hz_inv, hpot⟩ := kasaiBody_spec I hw _ hinv (by wram_simp [hc])
    exact WP.of_execWithin hz ⟨hz_inv, hpot⟩
  · intro v m hy_inv hnc
    have hy_i : (Data.havoc kasaiBody ((x₂.set regi 0).set regh 0) v m).regs regi = I.text.length :=
      le_antisymm hy_inv.i_le (by wram_simp; omega)
    have hpot₀ : kasaiPotential I ((x₂.set regi 0).set regh 0) = 47 * I.text.length := by
      unfold kasaiPotential; wram_simp; simp
    obtain ⟨lcp_fin, _, hmem_fin, hlcp_fin_eq⟩ := hy_inv.lcp_witness
    rw [kasaiLoop_of_le _ _ _ (by simpa only [List.size_toArray, hy_i] using le_rfl)] at hlcp_fin_eq
    have hlcp_fin_holds := hmem_fin.lcp_holds
    rw [hlcp_fin_eq] at hlcp_fin_holds
    have hout_list : outputList m (3 + 2 * I.text.length + I.sa.length) = kasai I.text I.sa := by
      have hlcp_addr :
          3 + 2 * I.text.length + I.sa.length + 1 = 4 + 2 * I.text.length + I.sa.length := by omega
      rw [outputList_eq_iff, length_kasai]
      exact ⟨by simpa [Data.havoc_mem] using hmem_fin.out_hdr,
        by simpa only [hlcp_addr, Data.havoc_mem] using hlcp_fin_holds⟩
    exact ⟨by rw [hpot₀]; omega, hout_list,
      by rw [length_kasai]; fits,
      by simpa [Data.havoc_mem] using hmem_fin.txt_holds,
      by simpa [Data.havoc_mem] using hmem_fin.sa_holds⟩

/-- `kasaiProgram` computes `kasai I.text I.sa` in `55 * |I.text| + 8 * |I.sa| + 26` instructions
on every `KasaiInput` at every word width `w` with `Fits w (3 * |I.text| + |I.sa| + 4)`. -/
theorem kasaiProgram_computesListInTime :
    kasaiProgram.ComputesListInTime (fun _ (I : KasaiInput) => I.encode)
      (fun I _ => 55 * I.text.length + 8 * I.sa.length + 26)
      (fun I w => Fits w (3 * I.text.length + I.sa.length + 4))
      (fun I => kasai I.text I.sa) :=
  kasaiCode.computesListInTime_program out fun I _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _, _⟩ := kasaiCode_exec I hw
    exact ⟨y, hexec, hout, hfit⟩

/-- **Linear-time Word-RAM Kasai LCP theorem.** On valid suffix-array inputs (`IsSuffixArray`),
`kasaiProgram` computes `lcpArray I.text I.sa` within `63 * |I.text| + 26` instructions at every
word width `w` with `Fits w (4 * |I.text| + 4)`. -/
theorem kasaiProgram_computesLcpArrayInTime :
    kasaiProgram.ComputesListInTime
      (fun _ (I : {I : KasaiInput // IsSuffixArray I.text I.sa}) => I.val.encode)
      (fun I _ => 63 * I.val.text.length + 26)
      (fun I w => Fits w (4 * I.val.text.length + 4))
      (fun I => lcpArray I.val.text I.val.sa) := by
  rintro ⟨I, hsa⟩ w hw hfits
  dsimp only at hw hfits ⊢
  have hlen := hsa.length_eq
  obtain ⟨t, hexec, ht⟩ := kasaiProgram_computesListInTime I w (by fits) hfits
  dsimp only at hexec ht
  rw [kasai_eq_lcpArray hsa] at hexec
  exact ⟨t, hexec, by omega⟩

/-! ## Part 2: `O(|p| log |sa|)` Suffix-Array Pattern Search -/

private def encodeOrd : Ordering → ℕ
  | .lt => 0
  | .eq => 1
  | .gt => 2

private def searchSetup : Code .standard 20 := ram[
  zero ← #0;
  one ← #1;
  twoReg ← #2;
  t0 ← #3;
  textBase ← #4;
  textLen ← *one;
  saLen ← *twoReg;
  patLen ← *t0;
  saBase ← textBase + textLen;
  patBase ← saBase + saLen;
  out ← patBase + patLen;
  loReg ← zero;
  hiReg ← saLen ]

private def cmpLoads : Code .standard 20 := ram[
  t0 ← patBase + regk;
  t0 ← *t0;
  t1 ← posReg + regk;
  t1 ← textBase + t1;
  t1 ← *t1 ]

private def cmpBody : Code .standard 20 := ram[
  if regk < patLen then [
    if regk < textLen then [
      t0 ← textLen - regk;
      if posReg < t0 then [
        ⟪cmpLoads⟫;
        if t0 < t1 then [
          resReg ← zero;
          go ← zero
        ] else [
          if t1 < t0 then [
            resReg ← twoReg;
            go ← zero
          ] else [
            regk ← regk + one
          ]
        ]
      ] else [
        resReg ← twoReg;
        go ← zero
      ]
    ] else [
      resReg ← twoReg;
      go ← zero
    ]
  ] else [
    go ← zero
  ] ]

private def cmpPrep : Code .standard 20 := ram[
  t0 ← saBase + midReg;
  posReg ← *t0;
  regk ← zero;
  resReg ← one;
  go ← one ]

private def cmpSuffixCode : Code .standard 20 :=
  .seq cmpPrep (.loop (.lt zero go) cmpBody)

private def probeBelowCode : Code .standard 20 :=
  .seq cmpSuffixCode (ram[ resReg ← resReg - one ])

private def probeAtMostCode : Code .standard 20 :=
  cmpSuffixCode

private def twoBisectionsCode : Code .standard 20 := ram[
  ⟪bisectCode loReg hiReg midReg resReg zero one probeBelowCode⟫;
  savedLo ← loReg;
  loReg ← zero;
  hiReg ← saLen;
  ⟪bisectCode loReg hiReg midReg resReg zero one probeAtMostCode⟫ ]

private def rangeSearchFinish : Code .standard 20 := ram[
  *out ← twoReg;
  t0 ← out + one;
  *t0 ← savedLo;
  t0 ← out + twoReg;
  *t0 ← loReg ]

private def occCopyBody : Code .standard 20 := ram[
  t0 ← savedLo + regk;
  t0 ← saBase + t0;
  t0 ← *t0;
  t1 ← out + one;
  t1 ← t1 + regk;
  *t1 ← t0;
  regk ← regk + one ]

private def occCopyInit : Code .standard 20 := ram[
  hiReg ← loReg - savedLo;
  *out ← hiReg;
  regk ← zero ]

private def occurrencesFinish : Code .standard 20 := ram[
  if savedLo < loReg then [
    ⟪occCopyInit⟫;
    ⟪.loop (.lt regk hiReg) occCopyBody⟫
  ] else [
    *out ← zero
  ] ]

/-- Structured 20-register Word-RAM program computing the rank interval
`[(search I.text I.sa I.pat).1, (search I.text I.sa I.pat).2]` at `Reg.out`. -/
def rangeSearchCode : Code .standard 20 :=
  .seq (.seq searchSetup twoBisectionsCode) rangeSearchFinish

/-- Uniform `Basis.standard` Word-RAM program for `O(|pat| log |sa|)` suffix-array rank-interval
search. -/
def rangeSearchProgram : Program .standard 20 := rangeSearchCode.program out

/-- Structured 20-register Word-RAM program computing `occurrences I.text I.sa I.pat` at
`Reg.out`. -/
def occurrencesCode : Code .standard 20 :=
  .seq (.seq searchSetup twoBisectionsCode) occurrencesFinish

/-- Uniform `Basis.standard` Word-RAM program for suffix-array occurrence search. -/
def occurrencesProgram : Program .standard 20 := occurrencesCode.program out

private structure SearchRegs (I : SearchInput) (x : Data 20) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  two_eq : x.regs twoReg = 2
  tb_eq : x.regs textBase = 4
  tl_eq : x.regs textLen = I.text.length
  sb_eq : x.regs saBase = 4 + I.text.length
  sl_eq : x.regs saLen = I.sa.length
  pb_eq : x.regs patBase = 4 + I.text.length + I.sa.length
  pl_eq : x.regs patLen = I.pat.length
  out_eq : x.regs out = 4 + I.text.length + I.sa.length + I.pat.length
  txt_holds : Block.HoldsList 4 I.text x.mem
  sa_holds : Block.HoldsList (4 + I.text.length) I.sa x.mem
  pat_holds : Block.HoldsList (4 + I.text.length + I.sa.length) I.pat x.mem

private theorem init_searchEncode (I : SearchInput) :
    let x : Data 20 := Data.init I.encode
    x.mem 1 = I.text.length ∧ x.mem 2 = I.sa.length ∧ x.mem 3 = I.pat.length ∧
      Block.HoldsList 4 I.text x.mem ∧
      Block.HoldsList (4 + I.text.length) I.sa x.mem ∧
      Block.HoldsList (4 + I.text.length + I.sa.length) I.pat x.mem := by
  simpa only [SearchInput.encode, Block.holdsList_cons_iff, Block.holdsList_append_iff,
    List.length_append, ← Nat.add_assoc, and_assoc] using
    Block.holdsList_init (r := 20) I.encode

private theorem cmpLoop_spec (I : SearchInput) {w : ℕ}
    (hw : Fits w (I.text.length + I.sa.length + I.pat.length + 6)) :
    ∀ (rem : ℕ) (x : Data 20),
      I.pat.length - x.regs regk = rem →
      SearchRegs I x →
      x.regs resReg = 1 →
      x.regs go = 1 →
      ∃ y, ExecWithin w (.loop (.lt zero go) cmpBody) x y (16 * rem + 18) ∧
        y.regs resReg = encodeOrd (cmpSuffix I.text.toArray (I.pat.drop (x.regs regk))
          (x.regs posReg + x.regs regk)) ∧
        y.mem = x.mem := by
  intro rem
  induction rem with
  | zero =>
    intro x hrem hrx hres hgo
    refine WP.exists_execWithin
      (WP.loop_iter (by simp only [Cond.holds_lt, hrx.zero_eq, hgo]; exact Nat.zero_lt_one) ?_)
    wram_exec * [cmpBody]
    refine WP.loop_exit (by wram_simp [Cond.holds_lt, *]) ⟨by omega, ?_, rfl⟩
    wram_simp [hres, List.drop_eq_nil_of_le (by omega : I.pat.length ≤ x.regs regk),
      cmpSuffix, encodeOrd]
  | succ rem ih =>
    intro x hrem hrx hres hgo
    have hk_lt : x.regs regk < I.pat.length := by omega
    refine WP.exists_execWithin
      (WP.loop_iter (by simp only [Cond.holds_lt, hrx.zero_eq, hgo]; exact Nat.zero_lt_one) ?_)
    wram_exec * [cmpBody]
    · have hpk : x.regs posReg + x.regs regk < I.text.length := by omega
      wram_exec * [cmpLoads, hrx.pat_holds.get (x.regs regk) hk_lt,
        hrx.txt_holds.get (x.regs posReg + x.regs regk) hpk]
      · refine WP.loop_exit (by wram_simp [Cond.holds_lt, *]) ⟨by omega, ?_, rfl⟩
        wram_simp
        rw [List.drop_eq_getElem_cons hk_lt, cmpSuffix,
          dite_eq_left (by simpa only [List.size_toArray] using hpk), List.getElem_toArray,
          compare_lt_iff_lt.mpr hc]; rfl
      · refine WP.loop_exit (by wram_simp [Cond.holds_lt, *]) ⟨by omega, ?_, rfl⟩
        wram_simp
        rw [List.drop_eq_getElem_cons hk_lt, cmpSuffix,
          dite_eq_left (by simpa only [List.size_toArray] using hpk), List.getElem_toArray,
          compare_gt_iff_gt.mpr hc]; rfl
      · have heq : I.pat[x.regs regk] = I.text[x.regs posReg + x.regs regk] := by omega
        wram_call (ih _ (by wram_simp; omega) (by struct_frame hrx) (by wram_simp [hres])
          (by wram_simp [hgo])) framed with v m ⟨hres', hmem'⟩
        refine ⟨by omega, ?_, hmem'⟩
        rw [hres', List.drop_eq_getElem_cons hk_lt, cmpSuffix,
          dite_eq_left (by simpa only [List.size_toArray] using hpk), List.getElem_toArray,
          compare_eq_iff_eq.mpr heq, ← Nat.add_assoc (x.regs posReg) (x.regs regk) 1]
    all_goals
      refine WP.loop_exit (by wram_simp [Cond.holds_lt, *]) ⟨by omega, ?_, rfl⟩
      wram_simp
      rw [List.drop_eq_getElem_cons hk_lt, cmpSuffix,
        dite_eq_right (by simp only [List.size_toArray]; omega)]; rfl

private theorem cmpSuffixCode_spec (I : SearchInput) {w : ℕ}
    (hw : Fits w (I.text.length + I.sa.length + I.pat.length + 6))
    (s : Data 20) (hs : SearchRegs I s) (hm : s.regs midReg < I.sa.length) :
    ∃ s', ExecWithin w cmpSuffixCode s s' (16 * I.pat.length + 23) ∧
      s'.regs resReg = encodeOrd (cmpSuffix I.text.toArray I.pat I.sa[s.regs midReg]) ∧
      s'.mem = s.mem := by
  wram_exec * [cmpSuffixCode, cmpPrep, hs.sa_holds.get (s.regs midReg) hm]
  wram_call (cmpLoop_spec I hw I.pat.length _ (by wram_simp) (by struct_frame hs)
    (by wram_simp) (by wram_simp)) framed with v m ⟨hres, hmem⟩
  wram_simp [List.drop_zero] at hres hmem ⊢
  exact ⟨by omega, hres, hmem⟩

private theorem searchBisect_exec (I : SearchInput) {w T_probe : ℕ}
    (hw : Fits w (I.text.length + I.sa.length + I.pat.length + 6))
    {probe : Code .standard 20} (t : ℕ → Bool)
    (hprobe : ∀ s, SearchRegs I s → s.regs midReg < I.sa.length →
      ∃ s', ExecWithin w probe s s' T_probe ∧ SearchRegs I s' ∧
        s'.regs loReg = s.regs loReg ∧ s'.regs hiReg = s.regs hiReg ∧
        s'.regs midReg = s.regs midReg ∧ s'.regs savedLo = s.regs savedLo ∧
        (0 < s'.regs resReg ↔ t (s.regs midReg) = true))
    {x : Data 20} (hx : SearchRegs I x) (hlo : x.regs loReg = 0)
    (hhi : x.regs hiReg = I.sa.length) :
    ∃ y, ExecWithin w (bisectCode loReg hiReg midReg resReg zero one probe) x y
        ((T_probe + 8) * (Nat.log 2 I.sa.length + 1) + 2) ∧
      SearchRegs I y ∧ y.regs savedLo = x.regs savedLo ∧
      y.regs loReg = lowerBound t 0 I.sa.length := by
  obtain ⟨y, hy, ⟨hinv, hsv⟩, hy_lo, _⟩ := bisectCode_exec (L := 0) (R := I.sa.length)
    (Inv := fun s => SearchRegs I s ∧ s.regs savedLo = x.regs savedLo)
    (by decide : [loReg, hiReg, midReg, resReg, zero, one].Nodup) t
    (fun _ h => h.1.zero_eq) (fun _ h => h.1.one_eq)
    (fun _ _ h => ⟨by struct_frame h.1, by wram_simp [h.2]⟩)
    (fun _ _ h => ⟨by struct_frame h.1, by wram_simp [h.2]⟩)
    (fun _ _ h => ⟨by struct_frame h.1, by wram_simp [h.2]⟩)
    (fun s ⟨hs, hsv⟩ _ hm => by
      obtain ⟨s', hs', hrs', hlo', hhi', hmid', hsv', hres⟩ := hprobe s hs hm
      exact ⟨s', hs', ⟨hrs', hsv'.trans hsv⟩, hlo', hhi', hmid', hres⟩)
    x ⟨hx, rfl⟩ (by omega) (by omega) (by rw [hhi]; fits)
  rw [hlo, hhi, Nat.sub_zero] at hy
  exact ⟨y, hy, hinv, hsv, by rwa [hlo, hhi] at hy_lo⟩

private theorem twoBisections_spec (I : SearchInput) {w : ℕ}
    (hw : Fits w (I.text.length + I.sa.length + I.pat.length + 6)) :
    ∃ x₂, ExecWithin w (.seq searchSetup twoBisectionsCode) (Data.init I.encode) x₂
        ((32 * I.pat.length + 63) * (Nat.log 2 I.sa.length + 1) + 20) ∧
      SearchRegs I x₂ ∧
      x₂.regs savedLo = (search I.text I.sa I.pat).1 ∧
      x₂.regs loReg = (search I.text I.sa I.pat).2 := by
  obtain ⟨hm1, hm2, hm3, htxt, hsa, hpat⟩ := init_searchEncode I
  have hprobe (strict : Bool) : ∀ s, SearchRegs I s → s.regs midReg < I.sa.length →
      ∃ s', ExecWithin w (cond strict probeBelowCode probeAtMostCode) s s'
          (16 * I.pat.length + cond strict 24 23) ∧
        SearchRegs I s' ∧ s'.regs loReg = s.regs loReg ∧ s'.regs hiReg = s.regs hiReg ∧
        s'.regs midReg = s.regs midReg ∧ s'.regs savedLo = s.regs savedLo ∧
        (0 < s'.regs resReg ↔
          cond strict probeBelow probeAtMost
            I.text.toArray I.sa.toArray I.pat (s.regs midReg) = true) := by
    intro s hs hm
    have hget : I.sa.toArray[s.regs midReg]! = I.sa[s.regs midReg] := by
      rw [getElem!_pos I.sa.toArray (s.regs midReg) (by simpa using hm), List.getElem_toArray]
    refine WP.exists_execWithin ?_
    cases strict <;> simp only [Bool.cond_false, Bool.cond_true]
    · unfold probeAtMostCode
      wram_call (cmpSuffixCode_spec I hw s hs hm) framed with v m ⟨hres, hmem⟩
      refine ⟨le_rfl, by struct_frame hs, ?_⟩
      simp only [hres, probeAtMost, hget]
      cases cmpSuffix I.text.toArray I.pat I.sa[s.regs midReg] <;> decide
    · unfold probeBelowCode
      wram_call (cmpSuffixCode_spec I hw s hs hm) framed with v m ⟨hres, hmem⟩
      have hfit_sub : Fits w (v resReg - 1) := by
        rw [hres]
        cases cmpSuffix I.text.toArray I.pat I.sa[s.regs midReg] <;> simp only [encodeOrd] <;> fits
      wram_exec * [hfit_sub]
      refine ⟨by struct_frame hs, by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_⟩
      wram_simp [hres, probeBelow, hget]
      cases cmpSuffix I.text.toArray I.pat I.sa[s.regs midReg] <;> decide
  wram_exec * [searchSetup, twoBisectionsCode, Data.init_regs, hm1, hm2, hm3]
  wram_call (searchBisect_exec I hw _ (hprobe true)
    (by constructor <;> first | assumption | wram_simp)
    (by wram_simp) (by wram_simp)) with u₁ ⟨hru₁, _, hu₁_lo⟩
  wram_exec * [hu₁_lo]
  wram_call (searchBisect_exec I hw _ (hprobe false) (by struct_frame hru₁) (by wram_simp)
    (by wram_simp)) with x₂ ⟨hrx₂, hx₂_sv, hx₂_lo⟩
  wram_simp at hx₂_sv
  refine ⟨by simp only [Bool.cond_true, Bool.cond_false]; linarith, hrx₂, hx₂_sv,
    by simpa [search, searchArray] using hx₂_lo⟩

/-- `rangeSearchCode` executes within `(32 * |I.pat| + 63) * (Nat.log 2 |I.sa| + 1) + 25`
instructions from `Data.init I.encode` whenever
`Fits w (|I.text| + |I.sa| + |I.pat| + 6)`, writing
`[(search I.text I.sa I.pat).1, (search I.text I.sa I.pat).2]` at
`y.regs Reg.out = 4 + |I.text| + |I.sa| + |I.pat|`. -/
theorem rangeSearchCode_exec (I : SearchInput) {w : ℕ}
    (hw : Fits w (I.text.length + I.sa.length + I.pat.length + 6)) :
    ∃ y, ExecWithin w rangeSearchCode (Data.init I.encode) y
        ((32 * I.pat.length + 63) * (Nat.log 2 I.sa.length + 1) + 25) ∧
      outputList y.mem (y.regs out) =
        [(search I.text I.sa I.pat).1, (search I.text I.sa I.pat).2] ∧
      y.regs out = 4 + I.text.length + I.sa.length + I.pat.length ∧
      Fits w (y.regs out + 2) ∧
      Block.HoldsList 4 I.text y.mem ∧
      Block.HoldsList (4 + I.text.length) I.sa y.mem ∧
      Block.HoldsList (4 + I.text.length + I.sa.length) I.pat y.mem := by
  refine WP.exists_execWithin ?_
  unfold rangeSearchCode
  wram_call (twoBisections_spec I hw) with x₂ ⟨hrx₂, hx₂_sv, hx₂_lo⟩
  wram_exec * [rangeSearchFinish]
  refine ⟨?_, by wram_simp [hrx₂.out_eq], by wram_simp [hrx₂.out_eq]; fits,
    by ram_keep hrx₂.txt_holds, by ram_keep hrx₂.sa_holds, by ram_keep hrx₂.pat_holds⟩
  rw [outputList_eq_iff, Block.holdsList_cons_iff, Block.holdsList_cons_iff]
  refine ⟨by wram_simp [hrx₂.out_eq]; rfl, by wram_simp [hrx₂.out_eq],
    by wram_simp [hrx₂.out_eq, Nat.add_assoc], Block.holdsList_nil _ _⟩

/-- `rangeSearchProgram` computes
`[(search I.text I.sa I.pat).1, (search I.text I.sa I.pat).2]` in
`(32 * |I.pat| + 63) * (Nat.log 2 |I.sa| + 1) + 26` instructions (`O(|I.pat| log |I.sa|)`) at every
word width `w` with `Fits w (|I.text| + |I.sa| + |I.pat| + 6)`. -/
theorem rangeSearchProgram_computesListInTime :
    rangeSearchProgram.ComputesListInTime (fun _ (I : SearchInput) => I.encode)
      (fun I _ => (32 * I.pat.length + 63) * (Nat.log 2 I.sa.length + 1) + 26)
      (fun I w => Fits w (I.text.length + I.sa.length + I.pat.length + 6))
      (fun I => [(search I.text I.sa I.pat).1, (search I.text I.sa I.pat).2]) :=
  rangeSearchCode.computesListInTime_program out fun I _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _, _, _⟩ := rangeSearchCode_exec I hw
    exact ⟨y, hexec, hout, hfit⟩

/-- `occurrencesCode` executes within
`(32 * |I.pat| + 63) * (Nat.log 2 |I.sa| + 1) + 9 * |occurrences I.text I.sa I.pat| + 26`
instructions from `Data.init I.encode` whenever
`Fits w (|I.text| + 2 * |I.sa| + |I.pat| + 6)`, writing `occurrences I.text I.sa I.pat` at
`y.regs Reg.out = 4 + |I.text| + |I.sa| + |I.pat|`. -/
theorem occurrencesCode_exec (I : SearchInput) {w : ℕ}
    (hw : Fits w (I.text.length + 2 * I.sa.length + I.pat.length + 6)) :
    ∃ y, ExecWithin w occurrencesCode (Data.init I.encode) y
        ((32 * I.pat.length + 63) * (Nat.log 2 I.sa.length + 1) +
          9 * (occurrences I.text I.sa I.pat).length + 26) ∧
      outputList y.mem (y.regs out) = occurrences I.text I.sa I.pat ∧
      y.regs out = 4 + I.text.length + I.sa.length + I.pat.length ∧
      Fits w (y.regs out + (occurrences I.text I.sa I.pat).length) ∧
      Block.HoldsList 4 I.text y.mem ∧
      Block.HoldsList (4 + I.text.length) I.sa y.mem ∧
      Block.HoldsList (4 + I.text.length + I.sa.length) I.pat y.mem := by
  let out₀ := 4 + I.text.length + I.sa.length + I.pat.length
  let lo := (search I.text I.sa I.pat).1
  let hi := (search I.text I.sa I.pat).2
  let occ := occurrences I.text I.sa I.pat
  have hhi_le_m : hi ≤ I.sa.length := by
    have := (lowerBound_bounds (probeAtMost I.text.toArray I.sa.toArray I.pat) 0 I.sa.length).2
    simpa only [hi, search, searchArray, List.size_toArray, Nat.zero_max] using this
  refine WP.exists_execWithin ?_
  unfold occurrencesCode
  wram_call (twoBisections_spec I (by fits)) with x₂ ⟨hrx₂, hx₂_sv, hx₂_lo⟩
  by_cases hlt : lo < hi
  · have hocc_len : occ.length = hi - lo := by
      simp only [occ, occurrences, List.length_drop, List.length_take]; omega
    wram_exec * [occurrencesFinish, occCopyInit, show lo < hi from hlt]
    let P (k : ℕ) (s : Data 20) : Prop :=
      (∀ a < out₀, s.mem a = x₂.mem a) ∧
      s.mem out₀ = hi - lo ∧
      Block.HoldsList (out₀ + 1) (occ.take k) s.mem
    wram_loop_count P limit (hi - lo) cost 7 [hrx₂.out_eq]
    · wram_simp [Data.write_mem]
      exact ⟨fun a ha => by update_simp, rfl, Block.holdsList_nil _ _⟩
    · intro k hk v m' hidx ⟨hlow, hout_hdr, hout_holds⟩
      have hread_sa :
          m' (4 + I.text.length + ((search I.text I.sa I.pat).1 + k)) = I.sa[lo + k]'(by omega) :=
        (hlow _ (by omega)).trans (hrx₂.sa_holds.get (lo + k) (by omega))
      wram_exec * [occCopyBody, hidx, hread_sa]
      wram_simp [P, Data.set_mem, Data.write_mem]
      refine ⟨fun a ha => ?_, ?_, ?_⟩
      · update_simp using hlow a ha
      · update_simp using hout_hdr
      have htake_step : occ.take (k + 1) = occ.take k ++ [I.sa[lo + k]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        simp only [occ, lo, occurrences, List.getElem_drop, List.getElem_take]
      rw [htake_step, show out₀ + 1 + k = (out₀ + 1) + (occ.take k).length by
        rw [List.length_take_of_le (by omega)]]
      exact hout_holds.append_one _
    · intro v m' _ ⟨hlow, hout_hdr, hout_holds⟩
      rw [← hocc_len, List.take_length] at hout_holds
      exact ⟨by rw [hocc_len]; omega,
        outputList_eq_iff.mpr ⟨hout_hdr.trans hocc_len.symm, hout_holds⟩,
        by rw [hocc_len]; fits,
        hrx₂.txt_holds.frame fun a _ ha2 => hlow a (by omega),
        hrx₂.sa_holds.frame fun a _ ha2 => hlow a (by omega),
        hrx₂.pat_holds.frame fun a _ ha2 => hlow a (by omega)⟩
  · have hocc_nil : occurrences I.text I.sa I.pat = [] := List.eq_nil_of_length_eq_zero (by
      simp only [occurrences, List.length_drop, List.length_take]; omega)
    wram_exec * [occurrencesFinish, show ¬lo < hi from hlt]
    wram_simp [Data.write_mem, hrx₂.out_eq]
    refine ⟨?_, by rw [hocc_nil, List.length_nil]; fits,
      by ram_keep hrx₂.txt_holds, by ram_keep hrx₂.sa_holds, by ram_keep hrx₂.pat_holds⟩
    rw [hocc_nil, outputList_eq_iff]
    exact ⟨Function.update_self _ _ _, Block.holdsList_nil _ _⟩

/-- `occurrencesProgram` computes `occurrences I.text I.sa I.pat` in
`(32 * |I.pat| + 63) * (Nat.log 2 |I.sa| + 1) + 9 * |occurrences I.text I.sa I.pat| + 27`
instructions at every word width `w` with
`Fits w (|I.text| + 2 * |I.sa| + |I.pat| + 6)`. -/
theorem occurrencesProgram_computesListInTime :
    occurrencesProgram.ComputesListInTime (fun _ (I : SearchInput) => I.encode)
      (fun I _ => (32 * I.pat.length + 63) * (Nat.log 2 I.sa.length + 1) +
        9 * (occurrences I.text I.sa I.pat).length + 27)
      (fun I w => Fits w (I.text.length + 2 * I.sa.length + I.pat.length + 6))
      (fun I => occurrences I.text I.sa I.pat) :=
  occurrencesCode.computesListInTime_program out fun I _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _, _, _⟩ := occurrencesCode_exec I hw
    exact ⟨y, hexec, hout, hfit⟩

/-- Worst-case input-size bound for `occurrencesProgram`: since
`|occurrences I.text I.sa I.pat| ≤ |I.sa|`, `occurrencesProgram` runs within
`(32 * |I.pat| + 63) * (Nat.log 2 |I.sa| + 1) + 9 * |I.sa| + 27` instructions. -/
theorem occurrencesProgram_computesListInTime_worstCase :
    occurrencesProgram.ComputesListInTime (fun _ (I : SearchInput) => I.encode)
      (fun I _ => (32 * I.pat.length + 63) * (Nat.log 2 I.sa.length + 1) +
        9 * I.sa.length + 27)
      (fun I w => Fits w (I.text.length + 2 * I.sa.length + I.pat.length + 6))
      (fun I => occurrences I.text I.sa I.pat) :=
  occurrencesProgram_computesListInTime.mono
    (fun I _ => by
      have hlen : (occurrences I.text I.sa I.pat).length ≤ I.sa.length := by
        simp only [occurrences, List.length_drop, List.length_take]; omega
      omega)
    (fun _ _ h => h)

end Cslib.Algorithms.WordRAM.SuffixArray

