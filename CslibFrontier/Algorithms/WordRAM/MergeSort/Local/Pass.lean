/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Merge
public import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Tactic.UpdateSimp

/-!
# Merge passes, buffer initialization, and outer doubling loop

Internal implementation module for `CslibFrontier.Algorithms.WordRAM.MergeSort.Local`. Proves
lockstep execution, stability invariants, and exact instruction bounds for pair preparation
(`preparePair`), single-pair merging (`mergePair`), full bottom-up passes (`mergePass`), initial
buffer population (`initEntries`), the outer run-doubling loop (`outer_both`), and local permutation
readback (`localEntries_permutation`).

## Implementation notes

`PassFrame` and `LocalPassProgress` replace nested conjunctions with named-field `Prop` structures
so pass-invariant preservation stays free of positional projection chains. `outerBudget p n k`
bounds the remaining geometric sum of pair counts from width `2 ^ k` onward, yielding the unified
`19 n ⌈log₂ n⌉ + ...` (local/pointer) and `22 n ⌈log₂ n⌉ + ...` (interleaved Word-RAM) bounds.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal

open Cslib.WordRAM.Local

/-! ### Pair preparation and pass frame -/

/-- Postcondition of `preparePair`: `lcount`, `rcount`, and `remain` are updated and `right` is
advanced `lcount` cells past `left`. -/
private structure LocalPairSetup {cells : ℕ} (x e : MachineState cells) : Prop where
  /-- Left run length equals `min remain width`. -/
  lcount_eq : e.scalars lcount = min (x.scalars remain : ℕ) (x.scalars width)
  /-- Right run length equals `min (remain - lcount) width`. -/
  rcount_eq : e.scalars rcount = min ((x.scalars remain : ℕ) - e.scalars lcount) (x.scalars width)
  /-- Remaining count drops by `2 * width`. -/
  remain_eq : e.scalars remain = (x.scalars remain : ℕ) - 2 * x.scalars width
  /-- Scalars outside `{lcount, rcount, remain, walk}` are preserved. -/
  scalars : ∀ i, i ≠ lcount → i ≠ rcount → i ≠ remain → i ≠ walk → e.scalars i = x.scalars i
  /-- Pointers other than `right` are preserved. -/
  addr : ∀ i, i ≠ right → e.addr i = x.addr i
  /-- `right` sits `lcount` cells past `left`. -/
  right_addr : localPos (e.addr right) = localPos (x.addr left) + e.scalars lcount
  /-- Cell values are unchanged. -/
  values : e.values = x.values
  /-- Cell references are unchanged. -/
  refs : e.refs = x.refs

private theorem preparePair_both {n : ℕ} (x : MachineState (3 * n))
    (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hrem : x.scalars remain ≤ 5 * n + 2)
    (hlo : n ≤ localPos (x.addr left))
    (hhi : localPos (x.addr left) + min (x.scalars remain : ℕ) (x.scalars width) ≤ 3 * n) :
    ∃ e, BothWithin n preparePair x e
        (4 * min (x.scalars remain : ℕ) (x.scalars width) + 11)
        (4 * min (x.scalars remain : ℕ) (x.scalars width) + 11) ∧
      LocalPairSetup x e := by
  obtain ⟨a, ha, hta⟩ := takeRun_both (count := lcount) x (by decide) hrem
  obtain ⟨b, hb, htb⟩ := takeRun_both (count := rcount) a (by decide)
    (hta.remain_eq.symm ▸ (Nat.sub_le _ _).trans hrem)
  have hab (i : Fin 11) (hl : i ≠ lcount) (hr : i ≠ rcount) (hm : i ≠ remain) :
      b.scalars i = x.scalars i := (htb.scalars i hr hm).trans (hta.scalars i hl hm)
  let c := (Op.copyAddr right left).eval b
  let d := (Op.copyData walk lcount).eval c
  have hdc (i : Fin 11) (hi : i ≠ walk) : d.scalars i = b.scalars i := by
    simp [d, c, Op.eval, hi]
  have hdwalk : d.scalars walk = b.scalars lcount := by simp [d, c, Op.eval]
  have hbl := (htb.scalars lcount (by decide) (by decide)).trans hta.count_eq
  have hdAddr : d.addr right = x.addr left := by simp [d, c, Op.eval, htb.addr, hta.addr]
  obtain ⟨e, he, hwe⟩ := walk_both d
    ((hdc one (by decide)).trans ((hab one (by decide) (by decide) (by decide)).trans ho))
    ((hdc two (by decide)).trans ((hab two (by decide) (by decide) (by decide)).trans ht))
    (hdAddr.symm ▸ hlo) (by rw [hdAddr, hdwalk, hbl]; omega)
  have heq (i : Fin 11) (hi : i ≠ walk) : e.scalars i = b.scalars i :=
    (hwe.scalars i hi).trans (hdc i hi)
  have heL := (heq lcount (by decide)).trans hbl
  refine ⟨e,
    (ha.seq (hb.seq ((both_copyAddr right left b).seq ((both_copyData walk lcount c).seq he)))).mono
      (by rw [hdwalk, hbl]; omega) (by rw [hdwalk, hbl]; omega),
    ⟨heL, ?_, ?_, fun i hl hr hm hw => (heq i hw).trans (hab i hl hr hm),
      fun i hi => (hwe.addr i hi).trans
        (by simp [d, c, Op.eval, hi, htb.addr, hta.addr]),
      by rw [hwe.right_pos, hdAddr, hdwalk, hbl, heL],
      hwe.values.trans (htb.values.trans hta.values),
      hwe.refs.trans (htb.refs.trans hta.refs)⟩⟩
  · rw [heq rcount (by decide), htb.count_eq, hta.scalars width (by decide) (by decide),
      heL, hta.remain_eq]
    simp only [Nat.min_def]
    split_ifs <;> omega
  · rw [heq remain (by decide), htb.remain_eq, hta.remain_eq,
      hta.scalars width (by decide) (by decide), Nat.sub_sub, two_mul]

/-- Scalar constants and pass parameters (`zero`, `one`, `two`, `len`, `width`) preserved across
every pair merge inside a merge pass. -/
private structure PassFrame {cells : ℕ} (x y : MachineState cells) : Prop where
  /-- Constant `zero` register is preserved. -/
  zero_eq : y.scalars zero = x.scalars zero
  /-- Constant `one` register is preserved. -/
  one_eq : y.scalars one = x.scalars one
  /-- Constant `two` register is preserved. -/
  two_eq : y.scalars two = x.scalars two
  /-- Array length `len` register is preserved. -/
  len_eq : y.scalars len = x.scalars len
  /-- Current run width `width` register is preserved. -/
  width_eq : y.scalars width = x.scalars width

private theorem PassFrame.refl {cells : ℕ} (x : MachineState cells) : PassFrame x x :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem PassFrame.trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : PassFrame x y) (hyz : PassFrame y z) : PassFrame x z :=
  ⟨hyz.zero_eq.trans hxy.zero_eq, hyz.one_eq.trans hxy.one_eq, hyz.two_eq.trans hxy.two_eq,
    hyz.len_eq.trans hxy.len_eq, hyz.width_eq.trans hxy.width_eq⟩

/-! ### Single pair merge -/

/-- Precondition for merging the next adjacent pair `(L, R)` into `base` after `emitted`. -/
private structure LocalPairContents (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact in `[0, n)`. -/
  keys_mem : LocalKeyMem keys x
  /-- Output buffer lies above the key slice. -/
  keys_separate : keys.length ≤ base
  /-- Left run `L` begins at cursor `left`. -/
  left_entries : LocalEntries x (localPos (x.addr left)) L
  /-- Right run `R` immediately follows `L`. -/
  right_entries : LocalEntries x (localPos (x.addr left) + L.length) R
  /-- Previously emitted prefix sits at `base`. -/
  output_entries : LocalEntries x base emitted
  /-- Output cursor sits past `emitted`. -/
  output_cursor : localPos (x.addr out) = base + emitted.length
  /-- Left cursor lies in the buffer region `[n, 3 * n]`. -/
  left_lo : keys.length ≤ localPos (x.addr left)
  /-- Left run length equals `min remain width`. -/
  left_length : L.length = min (x.scalars remain : ℕ) (x.scalars width)
  /-- Right run length equals `min (remain - L.length) width`. -/
  right_length : R.length = min ((x.scalars remain : ℕ) - L.length) (x.scalars width)
  /-- Source pair fits inside `[0, 3 * n)`. -/
  source_room : localPos (x.addr left) + (L.length + R.length) ≤ 3 * keys.length
  /-- Output slice for this pair fits inside `[0, 3 * n)`. -/
  output_room : localPos (x.addr out) + (L.length + R.length) ≤ 3 * keys.length
  /-- Source pair is disjoint from the output slice. -/
  separate : localPos (x.addr left) + (L.length + R.length) ≤ base ∨
    localPos (x.addr out) + (L.length + R.length) ≤ localPos (x.addr left)
  /-- Every index in `emitted`, `L`, and `R` is a valid key index. -/
  indices : ∀ i ∈ emitted ++ (L ++ R), i < keys.length

/-- Postcondition after merging a single pair `(L, R)`. -/
private structure LocalPairOutput (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x y : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact. -/
  keys_mem : LocalKeyMem keys y
  /-- Output slice holds `emitted ++ List.merge L R (localKeyLE keys)`. -/
  output : LocalEntries y base (emitted ++ List.merge L R (localKeyLE keys))
  /-- `left` advances past both runs. -/
  left_cursor : localPos (y.addr left) = localPos (x.addr left) + (L.length + R.length)
  /-- `out` advances by `L.length + R.length`. -/
  out_cursor : localPos (y.addr out) = localPos (x.addr out) + (L.length + R.length)
  /-- `src` buffer register is unchanged. -/
  source : y.addr src = x.addr src
  /-- `dst` buffer register is unchanged. -/
  destination : y.addr dst = x.addr dst
  /-- Only cells in `[out_x, out_y)` were written. -/
  memory : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out))
  /-- Pass-level scalar registers are preserved. -/
  frame : PassFrame x y
  /-- `remain` drops by `2 * width`. -/
  remain_eq : y.scalars remain = (x.scalars remain : ℕ) - 2 * x.scalars width

private theorem mergePair_both {keys : List ℕ} {base : ℕ} {L R emitted : List ℕ}
    {x : MachineState (3 * keys.length)}
    (hx : LocalPairContents keys base L R emitted x)
    (hzero : x.scalars zero = 0) (hone : x.scalars one = 1) (htwo : x.scalars two = 2)
    (hrem : x.scalars remain ≤ 5 * keys.length + 2) :
    ∃ y, BothWithin keys.length mergePair x y
        (19 * min (x.scalars remain : ℕ) (2 * x.scalars width) + 14)
        (22 * min (x.scalars remain : ℕ) (2 * x.scalars width) + 14) ∧
      LocalPairOutput keys base L R emitted x y := by
  obtain ⟨e, he, hs⟩ := preparePair_both x hone htwo hrem hx.left_lo
    (by grind [hx.left_length, hx.source_room])
  have hleft : localPos (e.addr left) = localPos (x.addr left) :=
    congrArg localPos (hs.addr left (by decide))
  have hout : localPos (e.addr out) = localPos (x.addr out) :=
    congrArg localPos (hs.addr out (by decide))
  have hcntL := hs.lcount_eq.trans hx.left_length.symm
  have hcntR : e.scalars rcount = R.length := by rw [hs.rcount_eq, hcntL, ← hx.right_length]
  have hright : localPos (e.addr right) = localPos (x.addr left) + L.length := by
    rw [hs.right_addr, hcntL]
  have frame (i : Fin (3 * keys.length)) : e.values i = x.values i ∧ e.refs i = x.refs i :=
    ⟨congrFun hs.values i, congrFun hs.refs i⟩
  have hm : LocalMergeContents keys base L R emitted e :=
    ⟨fun i => (frame _).1.trans (hx.keys_mem i), hx.keys_separate,
      hleft.symm ▸ hx.left_entries.frame (fun a _ _ => frame a),
      hright.symm ▸ hx.right_entries.frame (fun a _ _ => frame a),
      hx.output_entries.frame (fun a _ _ => frame a), hout.trans hx.output_cursor,
      hcntL, hcntR, hleft.symm ▸ hx.left_lo,
      by grind [hx.left_lo],
      by grind [hx.separate],
      by grind [hx.separate],
      hout.symm ▸ hx.output_room⟩
  have hsc (r : Fin 11) (h : r ≠ lcount ∧ r ≠ rcount ∧ r ≠ remain ∧ r ≠ walk := by decide) :
      e.scalars r = x.scalars r := hs.scalars r h.1 h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨y, hy, hms⟩ := localMergeSuffix_both hm hx.indices
    ((hsc zero).trans hzero) ((hsc one).trans hone) ((hsc two).trans htwo)
  have hsum : L.length + R.length = min (x.scalars remain : ℕ) (2 * x.scalars width) := by
    grind [hx.left_length, hx.right_length]
  have hpf (r : Fin 11)
      (h : r ≠ lcount ∧ r ≠ rcount ∧ r ≠ lvalue ∧ r ≠ rvalue ∧ r ≠ remain ∧ r ≠ walk := by decide) :
      y.scalars r = x.scalars r :=
    (hms.scalars r h.1 h.2.1 h.2.2.1 h.2.2.2.1).trans
      (hs.scalars r h.1 h.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  exact ⟨y, (he.seq hy).mono (by grind) (by grind),
    ⟨hms.keys_mem, hms.output, by grind [hms.left_cursor],
      hms.out_cursor.trans (by rw [hout]),
      hms.src.trans (hs.addr src (by decide)), hms.dst.trans (hs.addr dst (by decide)),
      fun i hi => ⟨(hms.memory i (hout.symm ▸ hi)).1.trans (frame i).1,
        (hms.memory i (hout.symm ▸ hi)).2.trans (frame i).2⟩,
      ⟨hpf _, hpf _, hpf _, hpf _, hpf _⟩,
      (hms.scalars remain (by decide) (by decide) (by decide) (by decide)).trans hs.remain_eq⟩⟩

/-! ### Full merge pass -/

/-- Number of pairs of width `w` needed to cover `r` remaining elements, including a possibly
partial last pair. -/
private def pairs (r w : ℕ) : ℕ :=
  if r = 0 then 0 else (r - 1) / (2 * w) + 1

private theorem pairs_step {r w : ℕ} (hr : 0 < r) (hw : 0 < w) :
    pairs r w = pairs (r - 2 * w) w + 1 := by
  by_cases h : r ≤ 2 * w
  · simp [pairs, hr.ne', Nat.sub_eq_zero_of_le h, Nat.div_eq_of_lt (show r - 1 < 2 * w by omega)]
  · unfold pairs
    rw [ite_eq_right hr.ne', ite_eq_right (by omega : r - 2 * w ≠ 0),
      show r - 1 = (r - 2 * w - 1) + 2 * w by omega, Nat.add_div_right _ (by omega)]

/-- The `src` and `dst` buffer registers occupy the two disjoint slices `[n, 2 * n)` and
`[2 * n, 3 * n)` in either orientation. -/
def LocalBuffers (n : ℕ) (x : MachineState (3 * n)) : Prop :=
  (localPos (x.addr src) = n ∧ localPos (x.addr dst) = 2 * n) ∨
    (localPos (x.addr src) = 2 * n ∧ localPos (x.addr dst) = n)

/-- Progress invariant after merging `q` adjacent pairs (yielding prefix `emitted`) within a pass
of run width `W`. -/
private structure LocalPassProgress (keys source : List ℕ) (W : ℕ) (emitted : List ℕ) (q : ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Emitted prefix occupies the beginning of `dst`. -/
  output : LocalEntries x (localPos (x.addr dst)) emitted
  /-- Emitted length plus `remain` equals `keys.length`. -/
  remain_add : emitted.length + x.scalars remain = keys.length
  /-- Emitted length equals `min keys.length (q * (2 * W))`. -/
  emitted_len : emitted.length = min keys.length (q * (2 * W))
  /-- `left` cursor sits `emitted.length` cells into `src`. -/
  left_cursor : localPos (x.addr left) = localPos (x.addr src) + emitted.length
  /-- `out` cursor sits `emitted.length` cells into `dst`. -/
  out_cursor : localPos (x.addr out) = localPos (x.addr dst) + emitted.length
  /-- `emitted` is a valid stable merge prefix of `source` at width `2 * W`. -/
  prefix_stable : StableMergePrefix keys source (2 * W) emitted.length emitted

/-- Full loop invariant for one bottom-up merge pass of run width `W`. -/
private structure LocalPassModel (keys source : List ℕ) (W : ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact in `[0, n)`. -/
  keys_mem : LocalKeyMem keys x
  /-- `src` and `dst` occupy the two disjoint merge buffers. -/
  buffers : LocalBuffers keys.length x
  /-- Source buffer holds `source`. -/
  input : LocalEntries x (localPos (x.addr src)) source
  /-- `source` has length `keys.length`. -/
  source_length : source.length = keys.length
  /-- Every index in `source` is a valid key index. -/
  source_indices : ∀ i ∈ source, i < keys.length
  /-- Register `width` equals `W`. -/
  width_eq : x.scalars width = W
  /-- There exists an emitted prefix from `q` merged pairs satisfying `LocalPassProgress`. -/
  progress : ∃ emitted q, LocalPassProgress keys source W emitted q x

private theorem passPair_indices {keys source emitted : List ℕ} {m l r width : ℕ}
    (h : StableMergePrefix keys source width m emitted) :
    (emitted ++ (source.drop m).take l ++ (source.drop (m + l)).take r).Subset source := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_of_mem_take (h.perm.subset hi)
    · exact List.mem_of_mem_drop (List.mem_of_mem_take hi)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take hi)

/-- Execute one pair-merge step inside a bottom-up pass of width `W`. -/
private theorem localPassModel_step
    {keys source : List ℕ} {W : ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalPassModel keys source W x)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hr : 0 < x.scalars remain) (hstable : StableRuns keys W source) :
    ∃ y, BothWithin keys.length mergePair x y
        (19 * min (x.scalars remain : ℕ) (2 * W) + 14)
        (22 * min (x.scalars remain : ℕ) (2 * W) + 14) ∧
      LocalPassModel keys source W y ∧ PassFrame x y ∧
      y.scalars remain = (x.scalars remain : ℕ) - 2 * W := by
  obtain ⟨emitted, q, hprog⟩ := h.progress
  let n := keys.length
  let m := emitted.length
  let r : ℕ := x.scalars remain
  let l := min r W
  let b := min (r - l) W
  let L := (source.drop m).take l
  let R := (source.drop (m + l)).take b
  let tail := List.merge L R (localKeyLE keys)
  have hcl : L.length = l := by
    simp only [L, List.length_take, List.length_drop, h.source_length]
    grind [hprog.remain_add]
  have hcr : R.length = b := by
    simp only [R, List.length_take, List.length_drop, h.source_length]
    grind [hprog.remain_add]
  have hpair : l + b = min r (2 * W) := by grind
  have ⟨hdst_lo, hsrc_lo, hbuf_sep, hsrc_hi, hdst_hi⟩ :
      n ≤ localPos (x.addr dst) ∧ n ≤ localPos (x.addr src) ∧
      (localPos (x.addr src) + n ≤ localPos (x.addr dst) ∨
        localPos (x.addr dst) + n ≤ localPos (x.addr src)) ∧
      localPos (x.addr src) + n ≤ 3 * n ∧ localPos (x.addr dst) + n ≤ 3 * n := by
    rcases h.buffers with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [h₁, h₂] <;> omega
  have hpairContents : LocalPairContents keys (localPos (x.addr dst)) L R emitted x :=
    ⟨h.keys_mem, hdst_lo, hprog.left_cursor.symm ▸ localEntries_slice h.input m l,
      (by grind [hprog.left_cursor] :
          localPos (x.addr left) + L.length = localPos (x.addr src) + (m + l)) ▸
        localEntries_slice h.input (m + l) b,
      hprog.output, hprog.out_cursor, by grind [hprog.left_cursor],
      by rw [hcl, h.width_eq], by rw [hcr, hcl, h.width_eq],
      by grind [hprog.left_cursor, hprog.remain_add], by grind [hprog.out_cursor, hprog.remain_add],
      by grind [hprog.left_cursor, hprog.out_cursor, hprog.remain_add],
      fun i hi => h.source_indices i (passPair_indices (l := l) (r := b) hprog.prefix_stable
        (by simpa only [List.append_assoc] using hi))⟩
  obtain ⟨y, hy, hp⟩ := mergePair_both hpairContents hz ho ht (by grind [hprog.remain_add])
  have hnewlen : (emitted ++ tail).length = m + l + b := by
    have := (List.merge_perm_append (localKeyLE keys) (xs := L) (ys := R)).length_eq
    simp only [tail, List.length_append, this, hcl, hcr]; omega
  have hm : m = q * (2 * W) := by grind [hprog.emitted_len, hprog.remain_add]
  have hpre : StableMergePrefix keys source (2 * W) (m + l + b) (emitted ++ tail) :=
    stableMergePrefix_step h.source_length hstable hprog.prefix_stable hm (mid := m + l)
      (by grind [hprog.remain_add]) (by grind [hprog.remain_add])
      (by simp only [tail, L, R, m, Nat.add_sub_cancel_left])
  exact ⟨y, h.width_eq ▸ hy,
    ⟨hp.keys_mem, by simpa only [LocalBuffers, hp.source, hp.destination] using h.buffers,
      hp.source.symm ▸ h.input.frame fun a ha1 ha2 =>
        hp.memory a (by grind [hp.out_cursor, hprog.out_cursor, hprog.remain_add, h.source_length]),
      h.source_length, h.source_indices, hp.frame.width_eq.trans h.width_eq,
      ⟨emitted ++ tail, q + 1, hp.destination.symm ▸ hp.output,
        by grind [hp.remain_eq, h.width_eq, hprog.remain_add],
        by grind [hprog.remain_add],
        by grind [hp.source, hp.left_cursor, hprog.left_cursor],
        by grind [hp.destination, hp.out_cursor, hprog.out_cursor],
        hnewlen.symm ▸ hpre⟩⟩,
    hp.frame, h.width_eq ▸ hp.remain_eq⟩

/-- Invariant held between bottom-up merge passes: the active source buffer stores a permutation
of `List.range keys.length` partitioned into stable sorted runs of length `width`. -/
structure LocalSortContents (keys : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact in `[0, n)`. -/
  keys_mem : LocalKeyMem keys x
  /-- `src` and `dst` occupy the two disjoint merge buffers. -/
  buffers : LocalBuffers keys.length x
  /-- Active `src` buffer holds a stable-run permutation of `List.range keys.length`. -/
  entries : ∃ indices,
    LocalEntries x (localPos (x.addr src)) indices ∧
    indices.Perm (List.range keys.length) ∧
    StableRuns keys (x.scalars width) indices

private theorem mergePass_both {keys : List ℕ} {x : MachineState (3 * keys.length)}
    (hi : LocalSortContents keys x) (hl : x.scalars len = keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hw : 0 < x.scalars width) (hwn : x.scalars width < keys.length) :
    ∃ y, BothWithin keys.length mergePass x y
        (19 * keys.length + 16 * pairs keys.length (x.scalars width) + 8)
        (22 * keys.length + 16 * pairs keys.length (x.scalars width) + 8) ∧
      LocalSortContents keys y ∧ y.scalars zero = 0 ∧ y.scalars one = 1 ∧
      y.scalars two = 2 ∧ y.scalars len = keys.length ∧
      y.scalars width = 2 * (x.scalars width : ℕ) := by
  obtain ⟨source, hse, hperm, hstable⟩ := hi.entries
  let W : ℕ := x.scalars width
  let a := (Op.copyData remain len).eval x
  let b := (Op.copyAddr left src).eval a
  let c := (Op.copyAddr out dst).eval b
  have hc (r : Fin 11) (hr : r ≠ remain := by decide) : c.scalars r = x.scalars r :=
    Function.update_of_ne hr _ _
  have hcr : c.scalars remain = keys.length := by simp [c, b, a, Op.eval, hl]
  have hs : c.addr src = x.addr src := by update_simp [c, b, a, Op.eval]
  have hd' : c.addr dst = x.addr dst := by update_simp [c, b, a, Op.eval]
  have hmodel : LocalPassModel keys source W c :=
    ⟨hi.keys_mem, by simpa only [LocalBuffers, hs, hd'] using hi.buffers, hs.symm ▸ hse,
      by simpa using hperm.length_eq, fun i hi => List.mem_range.mp (hperm.subset hi), hc width,
      ⟨[], 0, fun _ hj => by simp at hj, by simp [hcr], by simp,
        by update_simp [c, b, a, Op.eval], by update_simp [c, b, a, Op.eval],
        stableMergePrefix_empty keys source _⟩⟩
  have hcz : c.scalars zero = 0 := (hc zero).trans hz
  have hco1 : c.scalars one = 1 := (hc one).trans ho
  have hct2 : c.scalars two = 2 := (hc two).trans ht
  obtain ⟨d, hd, ⟨hoModel, hcf⟩, hstop⟩ := BothWithin.loopUntil_potential remain one mergePair
    (fun z => LocalPassModel keys source W z ∧ PassFrame c z)
    (fun z => 19 * z.scalars remain + 16 * pairs (z.scalars remain) W)
    (fun z => 22 * z.scalars remain + 16 * pairs (z.scalars remain) W)
    (fun z ⟨hm, hpf⟩ hnt => by
      have hpos : 0 < (z.scalars remain : ℕ) := Nat.le_of_not_gt (by rwa [hpf.one_eq, hco1] at hnt)
      obtain ⟨u, hu, hmu, hfu, hrem⟩ := localPassModel_step hm
        (hpf.zero_eq.trans hcz) (hpf.one_eq.trans hco1) (hpf.two_eq.trans hct2) hpos hstable
      have hpa := pairs_step hpos hw
      refine ⟨u, _, _, hu, ⟨hmu, hpf.trans hfu⟩, ?_, ?_⟩
      · rw [hrem]
        dsimp only [W] at hpa ⊢
        omega
      · rw [hrem]
        dsimp only [W] at hpa ⊢
        omega)
    ⟨hmodel, PassFrame.refl c⟩
  have hrem0 : d.scalars remain = 0 := Nat.lt_one_iff.mp ((hcf.one_eq.trans hco1) ▸ hstop)
  obtain ⟨output, _, hprog⟩ := hoModel.progress
  have hper : output.Perm source := by
    have hlen : output.length = source.length := by
      have h1 := hprog.remain_add
      have h2 := hoModel.source_length
      rw [hrem0] at h1
      omega
    simpa only [hlen, List.take_length] using hprog.prefix_stable.perm
  let d₁ := (Op.copyAddr left src).eval d
  let d₂ := (Op.copyAddr src dst).eval d₁
  let d₃ := (Op.copyAddr dst left).eval d₂
  let y := (Op.scalar (M := model) .add width width width).eval d₃
  have hfin := ((both_copyAddr left src d).seq
    ((both_copyAddr src dst d₁).seq (both_copyAddr dst left d₂))).seq
    (both_scalar .add width width width d₃
      (by simpa only [d₃, d₂, d₁, Op.eval, hoModel.width_eq] using
        ((Nat.add_le_add hwn.le hwn.le).trans (by omega) : W + W ≤ 5 * keys.length + 2)))
  have hsrc : y.addr src = d.addr dst := by update_simp [y, d₃, d₂, d₁, Op.eval]
  have hdst : y.addr dst = d.addr src := by update_simp [y, d₃, d₂, d₁, Op.eval]
  have hyw : y.scalars width = 2 * W := by
    simpa only [y, d₃, d₂, d₁, Op.eval, Function.update_self, hoModel.width_eq] using
      (two_mul W).symm
  have hysc (r : Fin 11) (hr : r ≠ width := by decide) : y.scalars r = d.scalars r :=
    Function.update_of_ne hr _ _
  have hrun := (both_copyData remain len x).seq
    ((both_copyAddr left src a).seq ((both_copyAddr out dst b).seq (hd.seq hfin)))
  exact ⟨y, hrun.mono
      (by
        rw [hcr]
        dsimp only [W]
        omega)
      (by
        rw [hcr]
        dsimp only [W]
        omega),
    ⟨hoModel.keys_mem, by
        simpa only [LocalBuffers, hsrc, hdst] using
          hoModel.buffers.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
      ⟨output, hsrc.symm ▸ hprog.output, hper.trans hperm, hyw.symm ▸ hprog.prefix_stable.runs⟩⟩,
    (hysc zero).trans (hcf.zero_eq.trans hcz), (hysc one).trans (hcf.one_eq.trans hco1),
    (hysc two).trans (hcf.two_eq.trans hct2),
    (hysc len).trans (hcf.len_eq.trans ((hc len).trans hl)), hyw⟩

/-! ### Initial buffer population -/

/-- Loop invariant for `initEntries`: the initialized prefix `[0, n - remain)` occupies the
beginning of the primary buffer `[n, 2 * n)`. -/
structure LocalInitInv (keys : List ℕ) (hn : 0 < keys.length)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- `remain` never exceeds `keys.length`. -/
  remain_le : x.scalars remain ≤ keys.length
  /-- Scalars outside `{remain, lvalue}` match `inputState keys`. -/
  scalars : ∀ r, r ≠ remain → r ≠ lvalue → x.scalars r = (inputState keys).scalars r
  /-- `src` matches `inputState keys`. -/
  src : x.addr Internal.src = (inputState keys).addr Internal.src
  /-- `dst` matches `inputState keys`. -/
  dst : x.addr Internal.dst = (inputState keys).addr Internal.dst
  /-- `key` cursor sits at `keys.length - remain`. -/
  key : x.addr Internal.key = some ⟨keys.length - x.scalars remain, by omega⟩
  /-- `out` cursor sits at `keys.length + (keys.length - remain)`. -/
  out : x.addr Internal.out =
    some ⟨keys.length + (keys.length - x.scalars remain), by omega⟩
  /-- Input keys in `[0, n)` remain intact. -/
  keys_eq : ∀ i : Fin keys.length, x.values ⟨i.val, by omega⟩ = keys[i]
  /-- Initialized prefix entries hold their own index `i`. -/
  values : ∀ i : Fin keys.length, i.val < keys.length - x.scalars remain →
    x.values ⟨keys.length + i.val, by omega⟩ = i.val
  /-- Initialized prefix entries reference key cell `i`. -/
  refs : ∀ i : Fin keys.length, i.val < keys.length - x.scalars remain →
    x.refs ⟨keys.length + i.val, by omega⟩ = some ⟨i.val, by omega⟩

theorem initEntries_both (keys : List ℕ) (hn : 0 < keys.length) :
    ∃ y, BothWithin keys.length initEntries (inputState keys) y
        (8 * keys.length + 3) (9 * keys.length + 3) ∧
      y.scalars remain = 0 ∧ LocalInitInv keys hn y := by
  let n := keys.length
  let a := (Op.copyAddr out src).eval (inputState keys)
  let b := (Op.copyData remain len).eval a
  have hbr : b.scalars remain = n := by simp [b, a, Op.eval, inputState, n]
  have hone (z : MachineState (3 * n)) (hz : LocalInitInv keys hn z) : z.scalars one = 1 :=
    (hz.scalars one (by decide) (by decide)).trans rfl
  have hstep (z : MachineState (3 * n)) (hz : LocalInitInv keys hn z) (hp : 0 < z.scalars remain) :
      ∃ y, BothWithin n initStep z y 6 7 ∧ LocalInitInv keys hn y ∧
        y.scalars remain = z.scalars remain - 1 := by
    let rem : ℕ := z.scalars remain
    let k : ℕ := n - rem
    have ⟨hzrem, hremPos⟩ : rem ≤ n ∧ 0 < rem := ⟨hz.remain_le, hp⟩
    let ka : Fin (3 * n) := ⟨k, by omega⟩
    let oa : Fin (3 * n) := ⟨n + k, by omega⟩
    let c := (Op.scalar (M := model) .sub lvalue len remain).eval z
    have hcLen : z.scalars len = n := (hz.scalars len (by decide) (by decide)).trans rfl
    have hcVal : c.scalars lvalue = k := by simp [c, Op.eval, model, hcLen, k, rem]
    obtain ⟨hd, hws⟩ := writeEntry_both key key c (a := oa) (h := ka)
      hz.out hz.key (by decide) (by simp [oa])
      (by update_simp [c, Op.eval] using hone z hz)
      (by update_simp [c, Op.eval] using (hz.scalars two (by decide) (by decide)).trans rfl)
      (by simp [ka, k]; omega)
    let d := writeEntryState key key c
    let y := (Op.scalar (M := model) .sub remain remain one).eval d
    have hr : y.scalars remain = rem - 1 := by
      rw [show y.scalars remain = d.scalars remain - d.scalars one from rfl,
        show d.scalars = c.scalars from hws.scalars]
      update_simp [c, Op.eval] using congrArg (rem - ·) (hone z hz)
    have hik : n - y.scalars remain = k + 1 := by
      rw [hr]
      dsimp only [k]
      omega
    refine ⟨y,
      (both_scalar .sub lvalue len remain z
        (hcLen.symm ▸ (Nat.sub_le n _).trans (by omega))).seq (hd.seq
        (both_scalar .sub remain remain one d (by
          update_simp [d, hws.scalars, c, Op.eval]
          rw [hone z hz]
          dsimp only [rem, n] at hzrem ⊢
          omega))),
      ⟨hr ▸ (Nat.sub_le rem 1).trans hzrem,
        fun r h₁ h₂ => by
          update_simp [y, d, hws.scalars, c, Op.eval, h₁, h₂] using hz.scalars r h₁ h₂,
        by update_simp [y, d, Op.eval, hws.addr] using hz.src,
        by update_simp [y, d, Op.eval, hws.addr] using hz.dst, ?_, ?_,
        fun i => by update_simp [y, d, Op.eval, hws.values, oa] using hz.keys_eq i, ?_, ?_⟩, hr⟩
    · simp only [show y.addr key = Direction.move .next ka by update_simp [y, d, Op.eval, hws.addr],
        Direction.move, ka, dite_eq_left (by omega : k + 1 < 3 * n), Option.some.injEq,
        Fin.ext_iff]
      omega
    · simp only [show y.addr out = Direction.move .next oa by update_simp [y, d, Op.eval, hws.addr],
        Direction.move, oa, dite_eq_left (by omega : n + k + 1 < 3 * n), Option.some.injEq,
        Fin.ext_iff]
      omega
    · intro i hi
      by_cases hi' : i.val = k
      · simp [y, d, Op.eval, hws.values, hcVal, oa, n, hi']
      · update_simp [y, d, Op.eval, hws.values, oa, hi'] using hz.values i (by omega)
    · intro i hi
      by_cases hi' : i.val = k
      · simp [y, d, Op.eval, hws.refs, show c.addr key = some ka from hz.key, ka, oa, n, hi']
      · update_simp [y, d, Op.eval, hws.refs, oa, hi'] using hz.refs i (by omega)
  have hb : LocalInitInv keys hn b :=
    ⟨hbr.le, fun r h₁ _ => Function.update_of_ne h₁ _ _,
      by update_simp [b, a, Op.eval], by update_simp [b, a, Op.eval],
      by simp [b, a, Op.eval, Function.update_of_ne (show key ≠ out by decide), inputState, hn],
      by simp [b, a, Op.eval, inputState, hn],
      fun i => by simp [b, a, Op.eval, inputState, i.isLt],
      fun _ hi => (Nat.not_lt_zero _ (by simpa only [hbr, n, Nat.sub_self] using hi)).elim,
      fun _ hi => (Nat.not_lt_zero _ (by simpa only [hbr, n, Nat.sub_self] using hi)).elim⟩
  obtain ⟨y, hy, hinv, hrem⟩ :=
    BothWithin.countdown remain initStep (LocalInitInv keys hn) hone hstep hb
  exact ⟨y, ((both_copyAddr out src (inputState keys)).seq
    ((both_copyData remain len a).seq hy)).mono
    (by
      rw [hbr]
      omega)
    (by
      rw [hbr]
      omega), hrem, hinv⟩

/-! ### Outer run-doubling loop and permutation readback -/

/-- Remaining instruction budget from run width `2 ^ k` onward (`p = 19` local, `p = 22` Word RAM).
The quotient term bounds the remaining geometric sum of pair counts. -/
def outerBudget (p n k : ℕ) : ℕ :=
  (Nat.clog 2 n - k) * (p * n + 26) + 16 * ((n - 1) / 2 ^ k) + 2

private theorem outerBudget_step {p n k : ℕ} (hn : 0 < n) (hk : k < Nat.clog 2 n) :
    (p * n + 16 * pairs n (2 ^ k) + 8) + 2 + outerBudget p n (k + 1) ≤ outerBudget p n k := by
  have hdiv : (n - 1) / (2 * 2 ^ k) = ((n - 1) / 2 ^ k) / 2 := by
    rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  unfold outerBudget
  rw [show Nat.clog 2 n - k = (Nat.clog 2 n - (k + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul,
    show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ, Nat.mul_comm]]
  simp only [pairs, ite_eq_right hn.ne', hdiv]
  omega

theorem outer_both {keys : List ℕ} {k : ℕ} {x : MachineState (3 * keys.length)}
    (hi : LocalSortContents keys x) (hl : x.scalars len = keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hw : x.scalars width = 2 ^ k) :
    ∃ y, BothWithin keys.length (.loop (less width len) mergePass) x y
        (outerBudget 19 keys.length k) (outerBudget 22 keys.length k) ∧
      LocalSortContents keys y ∧ keys.length ≤ y.scalars width := by
  induction h : Nat.clog 2 keys.length - k using Nat.strong_induction_on generalizing k x with
  | _ remaining ih =>
    by_cases hlt : x.scalars width < x.scalars len
    · have hpowLt : 2 ^ k < keys.length := by rwa [hw, hl] at hlt
      have hk : k < Nat.clog 2 keys.length := (Nat.lt_clog_iff_pow_lt (by decide)).2 hpowLt
      obtain ⟨z, hzExec, hzs, hz0, hz1, hz2, hzl, hzw⟩ :=
        mergePass_both hi hl hz ho ht (by rw [hw]; positivity) (by rwa [hl] at hlt)
      obtain ⟨y, hy, hys, hyw⟩ :=
        ih (Nat.clog 2 keys.length - (k + 1)) (by omega) hzs hzl hz0 hz1 hz2
        (by rw [hzw, hw, pow_succ, Nat.mul_comm]) rfl
      have hbL := outerBudget_step (p := 19) (Nat.zero_lt_of_lt hpowLt) hk
      have hbW := outerBudget_step (p := 22) (Nat.zero_lt_of_lt hpowLt) hk
      exact ⟨y, (BothWithin.loop_iter hlt hzExec hy).mono (by rw [hw]; omega) (by rw [hw]; omega),
        hys, hyw⟩
    · exact ⟨x, (BothWithin.loop_exit hlt).mono (by unfold outerBudget; omega)
        (by unfold outerBudget; omega), hi, Nat.le_of_not_gt (by rwa [hl] at hlt)⟩

theorem localEntries_permutation {n : ℕ}
    {x : MachineState (3 * n)} {indices : List ℕ}
    (h : LocalEntries x (localPos (x.addr src)) indices) (hlen : indices.length = n) :
    permutation x = indices := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : indices = [] := List.eq_nil_of_length_eq_zero hlen
    unfold permutation
    cases x.addr resultReg <;> rfl
  · cases hs : x.addr src with
    | none =>
      obtain ⟨a, _, ha, _⟩ := h 0 (hlen ▸ hn)
      have := a.isLt
      simp only [hs, localPos, Option.elim_none] at ha
      omega
    | some base =>
      have hres : x.addr resultReg = some base := hs
      rw [permutation, hres, Option.elim_some, congrArg List.range hlen.symm]
      conv_rhs => rw [← List.filterMap_range_getElem? (xs := indices)]
      simp only [List.filterMap_eq_flatMap_toList]
      refine List.flatMap_congr fun i hi => congrArg Option.toList ?_
      have hi' := List.mem_range.mp hi
      obtain ⟨a, k, ha, hk, hv, _⟩ := h i hi'
      simp only [hs, localPos, Option.elim_some] at ha
      have hb : base.val + i < 3 * n := ha ▸ a.isLt
      rw [dite_eq_left hb, List.getElem?_eq_getElem hi', show (⟨base.val + i, hb⟩ : Fin (3 * n)) = a
        from Fin.ext ha.symm, hv, hk]

end Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal
