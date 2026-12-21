/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTagScan
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native least available label for a shrinking base

Each compressor degree fixes a palette and a bounded number of forbidden
labels per base. The native routine examines their actual memory words. Starting
at zero, it advances the candidate exactly when it occurs in that row. Repeating
the test through the palette returns the first free label, including on rows
with repeated forbidden labels.

## Main results

* `exec` finds the first available word.
* `visit_exec` interprets this word as the greedy label in an ordered palette.
* `store_exec` writes the label and advances a base-order sweep.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativeFreeLabel

open WordRAM

private abbrev baseReg : Fin 7 := 0
/-- The least available label is returned here. -/
abbrev result : Fin 7 := 1
private abbrev seen : Fin 7 := 2
private abbrev word : Fin 7 := 3
private abbrev addr : Fin 7 := 4
private abbrev zero : Fin 7 := 5
private abbrev one : Fin 7 := 6

private def inspect (i : ℕ) : Code .exact 7 :=
  ram_exact[⟪.op (.const addr i)⟫; addr ← baseReg + addr; word ← *addr;
    if word = result then [seen ← one] else [seen ← seen]]

private def mark : ℕ → Code .exact 7
  | 0 => .op (.const seen 0)
  | l + 1 => .seq (mark l) (inspect l)

private def advance : Code .exact 7 :=
  ram_exact[if seen = zero then [result ← result] else [result ← result + one]]

private def trials (len : ℕ) : ℕ → Code .exact 7
  | 0 => .op (.const result 0)
  | p + 1 => .seq (trials len p) (.seq (mark len) advance)

/-- Code specialized to the level's fixed palette and row length, valid for every
base address and every row of that shape. -/
def code (palette len : ℕ) : Code .exact 7 :=
  .seq (ram_exact[zero ← #0; one ← #1]) (trials len palette)

private structure Constants (base : ℕ) (x : Data 7) : Prop where
  address : x.regs 0 = base
  zeroWord : x.regs 5 = 0
  oneWord : x.regs 6 = 1

private theorem inspect_exec {w base c : ℕ} (x : Data 7) (i : ℕ) (cfg : Constants base x)
    (candidate : x.regs result = c) (room : Fits w (base + i)) :
    ∃ y, ExecWithin w (inspect i) x y 6 ∧ y.mem = x.mem ∧ Constants base y ∧
      y.regs result = c ∧ (y.regs seen = 0 ↔ x.regs seen = 0 ∧ x.mem (base + i) ≠ c) := by
  have hbase : x.regs baseReg = base := cfg.address
  have hone : x.regs one = 1 := cfg.oneWord
  have hi := room.of_le (Nat.le_add_left i base)
  by_cases eq : x.mem (base + i) = c <;>
    apply WP.exists_execWithin <;> wram_exec [inspect, hbase, hone, hi, candidate, room, eq] <;>
    refine ⟨rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    wram_simp [cfg.address, cfg.zeroWord, cfg.oneWord, candidate, eq] <;> simp [eq]

private theorem mark_exec {w base c : ℕ} (l : ℕ) (x : Data 7) (cfg : Constants base x)
    (candidate : x.regs result = c) (room : Fits w (base + l)) :
    ∃ y, ExecWithin w (mark l) x y (6 * l + 1) ∧ y.mem = x.mem ∧ Constants base y ∧
      y.regs result = c ∧ (y.regs seen = 0 ↔ ∀ i < l, x.mem (base + i) ≠ c) := by
  induction l with
  | zero =>
    refine ⟨x.set seen 0, ExecWithin.const (fits_zero w), rfl, ⟨cfg.address, cfg.zeroWord,
      cfg.oneWord⟩, ?_, ?_⟩ <;> wram_simp [candidate]
    simp
  | succ l ih =>
    have fits := room.of_le (Nat.add_le_add_left (Nat.le_succ l) base)
    obtain ⟨a, run, hm, ca, hc, hz⟩ := ih fits
    obtain ⟨y, test, hym, cy, hyc, hy⟩ := inspect_exec a l ca hc fits
    refine ⟨y, (run.seq test).mono (by omega), hym.trans hm, cy, hyc, ?_⟩
    rw [hy, hz, hm]
    exact ⟨fun ⟨old, last⟩ i hi => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact old i h
      · exact last,
      fun all => ⟨fun i h => all i (by omega), all l (by omega)⟩⟩

private theorem trials_exec {w base len target : ℕ} (p : ℕ) (x : Data 7) (cfg : Constants base x)
    (room : Fits w (base + len)) (fits : Fits w target)
    (earlier : ∀ t < target, ∃ i < len, x.mem (base + i) = t)
    (free : ∀ i < len, x.mem (base + i) ≠ target) :
    ∃ y, ExecWithin w (trials len p) x y ((6 * len + 4) * p + 1) ∧ y.mem = x.mem ∧
      Constants base y ∧ y.regs result = min p target := by
  induction p with
  | zero =>
    refine ⟨x.set result 0, ExecWithin.const (fits_zero w), rfl, ⟨cfg.address, cfg.zeroWord,
      cfg.oneWord⟩, ?_⟩
    wram_simp [Nat.zero_min]
  | succ p ih =>
    obtain ⟨a, ra, am, ac, av⟩ := ih
    obtain ⟨b, rb, bm, bc, bv, bz⟩ := mark_exec len a ac av room
    have z : b.regs zero = 0 := bc.zeroWord
    have o : b.regs one = 1 := bc.oneWord
    have step : ∃ y, ExecWithin w advance b y 3 ∧ y.mem = b.mem ∧ Constants base y ∧
        y.regs result = min (p + 1) target := by
      by_cases h : p < target
      · obtain ⟨i, hi, eq⟩ := earlier p h
        rw [Nat.min_eq_left h.le] at bz bv
        have neq : b.regs seen ≠ 0 := fun hz => (bz.mp hz i hi) (am ▸ eq)
        have next := fits.of_le h
        apply WP.exists_execWithin
        wram_exec [advance, neq, z, o, bv, next]
        refine ⟨rfl, ⟨bc.address, bc.zeroWord, bc.oneWord⟩, ?_⟩
        wram_simp [Nat.min_eq_left h]
      · have le := Nat.le_of_not_gt h
        rw [Nat.min_eq_right le] at bz bv
        have clear := bz.mpr (am ▸ free)
        apply WP.exists_execWithin
        wram_exec [advance, clear, z, bv]
        exact ⟨rfl, ⟨bc.address, bc.zeroWord, bc.oneWord⟩, by
          wram_simp [bv, Nat.min_eq_right (le.trans (Nat.le_succ p))]⟩
    obtain ⟨y, ry, ym, cy, val⟩ := step
    refine ⟨y, (ra.seq (rb.seq ry)).mono (by rw [Nat.mul_succ]; omega),
      ym.trans (bm.trans am), cy, val⟩

/-- Read the forbidden row, leave memory unchanged and return the exact label used
by the greedy scan. The clock depends only on the palette and the number of entries. -/
theorem exec {w base palette len : ℕ} (bad : Finset (Fin palette))
    (capacity : bad.card < Fintype.card (Fin palette)) (x : Data 7) (address : x.regs 0 = base)
    (row : ∀ v : Fin palette, v ∈ bad ↔ ∃ i < len, x.mem (base + i) = v.val)
    (room : Fits w (base + len)) (size : Fits w palette) :
    ∃ y, ExecWithin w (code palette len) x y ((6 * len + 4) * palette + 3) ∧
      y.mem = x.mem ∧ y.regs result = (firstFree bad capacity).val := by
  let label := firstFree bad capacity
  obtain ⟨free, below⟩ := (eq_firstFree_iff bad capacity label).mp rfl
  have pos := label.isLt
  let a := (x.set zero 0).set one 1
  have hone := size.of_le (show 1 ≤ palette by omega)
  have init : ExecWithin (B := .exact) w (ram_exact[zero ← #0; one ← #1]) x a 2 :=
    (ExecWithin.const (fits_zero w)).seq (ExecWithin.const hone)
  have cfg : Constants base a := by refine ⟨address, ?_, ?_⟩ <;> wram_simp [a]
  obtain ⟨y, run, hm, _, out⟩ := trials_exec (target := label.val) palette a cfg room
    (size.of_le pos.le) (fun t h => (row ⟨t, lt_trans h pos⟩).mp (below _ h))
    (fun i hi eq => free ((row label).mpr ⟨i, hi, eq⟩))
  exact ⟨y, (init.seq run).mono (by omega), hm, out.trans (Nat.min_eq_right pos.le)⟩

/-- A base visit reads the encoded forbidden list for its earlier labels. Its
output is the exact final color or tag offset at this base. The ordered encoding
also allows a tuple of tag bits to be represented by a single machine word. -/
theorem visit_exec {T : Type*} [LinearOrder T] [Fintype T] {m w base palette len : ℕ}
    (number : T ≃o Fin palette) (init : Fin m → T) (bad : Fin m → (Fin m → T) → Finset T)
    (hb : ∀ i t, (bad i t).card < Fintype.card T) (v : Fin m) (x : Data 7)
    (address : x.regs 0 = base) (room : Fits w (base + len)) (size : Fits w palette) :
    let final := labelScan init bad hb m
    let before := fun u => if u < v then final u else init u
    (∀ t, t ∈ bad v before ↔ ∃ i < len, x.mem (base + i) = (number t).val) →
    ∃ y, ExecWithin w (code palette len) x y ((6 * len + 4) * palette + 3) ∧
      y.mem = x.mem ∧ y.regs result = (number (final v)).val := by
  intro final before stored
  let blocked := (bad v before).map number.toEquiv.toEmbedding
  have cap : blocked.card < Fintype.card (Fin palette) := by
    simpa only [blocked, Finset.card_map, ← Fintype.card_congr number.toEquiv] using hb v before
  have mapped (a : T) : number a ∈ blocked ↔ a ∈ bad v before := by simp [blocked]
  have image (q : Fin palette) : q ∈ blocked ↔ ∃ i < len, x.mem (base + i) = q.val := by
    obtain ⟨a, rfl⟩ := number.surjective q
    exact (mapped a).trans (stored a)
  obtain ⟨y, run, hm, val⟩ := exec blocked cap x address image room size
  have conditions := (eq_labelScan_iff init bad hb final).mp rfl v
  have exactLabel : number (final v) = firstFree blocked cap := by
    apply (eq_firstFree_iff ..).mpr
    refine ⟨fun h => conditions.1 ((mapped _).mp h), ?_⟩
    intro q h
    obtain ⟨a, rfl⟩ := number.surjective q
    exact (mapped a).mpr (conditions.2 a (number.lt_iff_lt.mp h))
  exact ⟨y, run, hm, val.trans (congrArg Fin.val exactLabel.symm)⟩

private abbrev search : Fin 7 → Fin 10 := Fin.castAdd 3
private abbrev cursor : Fin 10 := 7
private abbrev labels : Fin 10 := 8
private abbrev step : Fin 10 := 9
private abbrev dest : Fin 10 := search baseReg
private abbrev value : Fin 10 := search result

private def save : Code .exact 10 :=
  ram_exact[dest ← labels + cursor; *dest ← value; cursor ← cursor + step]

/-- Search the forbidden row at register 0, then reuse that register for the output address.
Registers 7, 8 and 9 hold the cursor, the output base and one, respectively. -/
def store (palette len : ℕ) : Code .exact 10 :=
  .seq ((code palette len).rename search) save

/-- A search computing a specified word can be used directly by the store routine.
The embedded search leaves the three caller registers to the final write and increment. -/
theorem store_of_exec {w palette len dst i tag : ℕ} (x : Data 10)
    (idx : x.regs 7 = i) (out : x.regs 8 = dst) (unit : x.regs 9 = 1)
    (target : Fits w (dst + i)) (next : Fits w (i + 1))
    (found : ∃ y, ExecWithin w (code palette len) (x.comap (Fin.castAdd 3)) y
      ((6 * len + 4) * palette + 3) ∧ y.mem = x.mem ∧ y.regs result = tag) :
    ∃ y, ExecWithin w (store palette len) x y ((6 * len + 4) * palette + 6) ∧
      y.regs 7 = i + 1 ∧ y.regs 8 = dst ∧ y.regs 9 = 1 ∧
      y.mem = Function.update x.mem (dst + i) tag := by
  obtain ⟨c, run, ⟨hm, hv⟩, frame⟩ := ExecWithin.rename_post (Fin.castAdd_injective 7 3) found
  have cv : c.regs cursor = i := (frame cursor (by decide)).trans idx
  have off : c.regs labels = dst := (frame labels (by decide)).trans out
  have inc : c.regs step = 1 := (frame step (by decide)).trans unit
  change c.regs value = tag at hv
  let y := ((c.set dest (dst + i)).write (dst + i) tag).set cursor (i + 1)
  have write : ExecWithin w save c y 3 := by
    apply WP.execWithin
    wram_exec [save, off, cv, inc, hv, target, next]
    rfl
  refine ⟨y, (run.seq write).mono (by omega), rfl, off, inc, ?_⟩
  change c.mem = x.mem at hm
  exact congrArg (fun mem => Function.update mem (dst + i) tag) hm

/-- Store the canonical label at this vertex and advance the cursor, preserving the output
base and increment. The forbidden row may have repeated entries. -/
theorem store_exec {T : Type*} [LinearOrder T] [Fintype T] {m w base palette len dst : ℕ}
    (number : T ≃o Fin palette) (init : Fin m → T) (bad : Fin m → (Fin m → T) → Finset T)
    (hb : ∀ i t, (bad i t).card < Fintype.card T) (v : Fin m) (x : Data 10)
    (address : x.regs 0 = base) (idx : x.regs 7 = v.val) (out : x.regs 8 = dst)
    (unit : x.regs 9 = 1) (room : Fits w (base + len)) (size : Fits w palette)
    (target : Fits w (dst + v.val)) (next : Fits w (v.val + 1)) :
    let final := labelScan init bad hb m
    let before := fun u => if u < v then final u else init u
    (∀ t, t ∈ bad v before ↔ ∃ i < len, x.mem (base + i) = (number t).val) →
    ∃ y, ExecWithin w (store palette len) x y ((6 * len + 4) * palette + 6) ∧
      y.regs 7 = v.val + 1 ∧ y.regs 8 = dst ∧ y.regs 9 = 1 ∧
      y.mem = Function.update x.mem (dst + v.val) (number (final v)).val := by
  intro final before stored
  exact store_of_exec x idx out unit target next
    (visit_exec number init bad hb v (x.comap search) address room size stored)

end Cslib.Circuits.Frontier.ShrinkPacking.NativeFreeLabel
