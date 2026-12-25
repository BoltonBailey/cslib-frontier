/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactLocalDecode
public import CslibFrontier.Foundations.Combinatorics.Packing.PrefixSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.EncLen

/-!
# Compact register programs and operation encoding bounds

A compact head (`Recipe.CompactHead`) computes its widths with a register program: a list of
`Recipe.CompactReg` instructions, run by `Recipe.runCompactRegs`, which appends the value of each
instruction, capped by `bound`, to the registers computed before it. A compiler builds such a
program by appending instructions, either one at a time (`Recipe.emitReg`) or as a batch indexed
by `Fin m` (`Recipe.emitFinRegs`), and keeps the index of each new register.

Appending never changes a register already computed, so a fact about a register survives every
later append. `Recipe.RegHolds bound input prog r v` records that register `r` exists in `prog`
and holds `v`; it is stable under extension (`Recipe.RegHolds.mono`). The instructions the head
compiler emits (all but `.word`) have introduction rules, for single registers
(`Recipe.RegHolds.emitReg_*`: constants, sums, balanced block sizes, linear combinations and grid
copy counts) or for batches (`Recipe.RegHolds.emitFinRegs_*`: sums, balanced block sizes, grid copy
counts, grid directions, linear combinations, products and truncated differences). Each states
that a fresh register holds the uncapped value of its instruction. Balanced block sizes and
truncated differences never exceed a register they read, and every register is at most `bound`
(`Recipe.RegHolds.le_bound`), so only the other rules take a hypothesis that the value is at most
`bound`. Within a batch, an instruction may read any register of the program it extends, so
offsets of packed fields can be computed in one batch (`Recipe.getD_runCompactRegs_offsetsFrom`).

The second part bounds the encoded length of compact operations. `Recipe.CompactOp.Bounded M L`
says that every natural in an operation is at most `M` and every list in it has length at most
`L`; such an operation encodes in `O((L + 1) ^ 3 * (M + 1))` bits (`Recipe.length_eCompactOp_le`).
With `Recipe.length_eCompactHead_le`, this bounds the encoded length of a whole compact head.

## Main definitions

* `Recipe.emitReg`, `Recipe.emitFinRegs`: append one instruction or a batch of instructions.
* `Recipe.RegHolds`: register `r` of a program exists and holds value `v`.
* `Recipe.CompactOp.Bounded`: every natural in a compact operation is at most `M` and every list
  has length at most `L`.
* `Recipe.compactOpEncBound`: the encoding-length bound `2000 * (L + 1) ^ 3 * (M + 1)`.

## Main results

* `Recipe.getD_runCompactRegs_append_at`: an instruction of an appended batch evaluates on the
  registers of the program it extends.
* `Recipe.getD_runCompactRegs_offsetsFrom`: one batch of sums computes the offsets of packed
  fields from a base register and the field widths.
* `Recipe.length_eCompactOp_le`: an `(M, L)`-bounded compact operation encodes in at most
  `Recipe.compactOpEncBound M L` bits.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM

/-! ### Reading registers of extended programs -/

/-- A sum instruction over a finite vector of registers adds their values. -/
theorem CompactReg.evalRaw_sum_ofFn {n : ℕ} {input : List Bool} {rs : List ℕ}
    {reg val : Fin n → ℕ} (h : ∀ i, rs.getD (reg i) 0 = val i) :
    (CompactReg.sum (List.ofFn reg)).evalRaw input rs = ∑ i, val i := by
  simp only [CompactReg.evalRaw, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ => h i

/-- A grid-copy instruction over two registers evaluates to the larger of the two register values,
divided by `d`, plus one. -/
theorem CompactReg.evalRaw_gridCopies_pair (input : List Bool) (rs : List ℕ) (r₁ r₂ d : ℕ) :
    (CompactReg.gridCopies [r₁, r₂] d).evalRaw input rs =
      max (rs.getD r₁ 0) (rs.getD r₂ 0) / d + 1 := by
  simp [CompactReg.evalRaw, listMax]

/-- If `prog` is a prefix of `progFull`, every register `k < prog.length` keeps its value. -/
private theorem getD_runCompactRegs_of_prefix {bound : ℕ} {input : List Bool}
    {prog progFull : List CompactReg} (hp : prog <+: progFull) {k : ℕ} (hk : k < prog.length) :
    (runCompactRegs bound input progFull).getD k 0 =
      (runCompactRegs bound input prog).getD k 0 := by
  obtain ⟨rest, rfl⟩ := hp
  have htake : (prog ++ rest).take prog.length = prog := by
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  rw [← getD_runCompactRegs_take bound input (prog ++ rest) hk, htake]

/-- An instruction in an appended batch may use the values of any register in the
original program. Its index is the old length plus its position in the batch. -/
theorem getD_runCompactRegs_append_at {bound : ℕ} {input : List Bool}
    {prog batch : List CompactReg} {i v : ℕ} (hi : i < batch.length)
    (hval : ∀ rs : List ℕ,
      (∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound input prog).getD k 0) →
      batch[i].evalRaw input rs = v)
    (hle : v ≤ bound) :
    (runCompactRegs bound input (prog ++ batch)).getD (prog.length + i) 0 = v := by
  have hlt : prog.length + i < (prog ++ batch).length := by simpa using hi
  have pref : prog <+: (prog ++ batch).take (prog.length + i) :=
    List.prefix_take_iff.mpr ⟨List.prefix_append .., Nat.le_add_right ..⟩
  rw [getD_runCompactRegs bound input _ hlt,
    List.getElem_append_right (Nat.le_add_right prog.length i)]
  simp only [Nat.add_sub_cancel_left]
  rw [hval _ (fun k hk => getD_runCompactRegs_of_prefix pref hk), min_eq_right hle]

/-- Reading a register emitted with uncapped value `v ≤ bound` returns `v`. -/
theorem getD_runCompactRegs_append_last {bound : ℕ} {input : List Bool}
    {prog : List CompactReg} {g : CompactReg} {v : ℕ}
    (hv : g.evalRaw input (runCompactRegs bound input prog) = v) (hle : v ≤ bound) :
    (runCompactRegs bound input (prog ++ [g])).getD prog.length 0 = v := by
  rw [runCompactRegs_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), length_runCompactRegs, Nat.sub_self]
  simp [hv, min_eq_right hle]

private theorem getD_runCompactRegs_le (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    (r : ℕ) : (runCompactRegs bound input prog).getD r 0 ≤ bound := by
  by_cases hr : r < prog.length
  · rw [getD_runCompactRegs bound input prog hr]
    exact min_le_left ..
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [length_runCompactRegs]; omega)]
    exact Nat.zero_le bound

/-- `regVal` of a register computed by `runCompactRegs` equals `getD`, since every register is
already capped. -/
theorem regVal_runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg) (r : ℕ) :
    regVal bound (runCompactRegs bound input prog) r =
      (runCompactRegs bound input prog).getD r 0 :=
  min_eq_right (getD_runCompactRegs_le bound input prog r)

/-! ### Emitting one register -/

/-- Append one instruction to a compact register program, returning its register index
`prog.length` and the extended program `prog ++ [g]`. -/
def emitReg (prog : List CompactReg) (g : CompactReg) : ℕ × List CompactReg :=
  (prog.length, prog ++ [g])

/-- `emitReg` extends the program. -/
theorem emitReg_prefix (prog : List CompactReg) (g : CompactReg) :
    prog <+: (emitReg prog g).2 :=
  List.prefix_append prog [g]

/-- The register emitted by `emitReg` is in bounds. -/
theorem emitReg_lt (prog : List CompactReg) (g : CompactReg) :
    (emitReg prog g).1 < (emitReg prog g).2.length := by
  simp [emitReg]

/-- `emitReg` preserves `CompactReg.Bounded`. -/
theorem emitReg_bounded {M L B : ℕ} {prog : List CompactReg} {g : CompactReg}
    (hp : ∀ r ∈ prog, r.Bounded M L B) (hg : g.Bounded M L B) :
    ∀ r ∈ (emitReg prog g).2, r.Bounded M L B :=
  List.forall_mem_append.mpr ⟨hp, List.forall_mem_singleton.mpr hg⟩

/-- A balanced block size of `v` is at most `v`. -/
private theorem balanced_le (v p i : ℕ) : v / p + (if i < v % p then 1 else 0) ≤ v := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · split_ifs with h <;> simp only [Nat.div_zero, Nat.mod_zero] at h ⊢ <;> omega
  · have := Nat.div_add_mod v p
    have : v / p ≤ p * (v / p) := Nat.le_mul_of_pos_left _ hp
    split_ifs <;> omega

/-- Register `r` is in bounds in `prog` and holds value `v` under `runCompactRegs`. -/
def RegHolds (bound : ℕ) (input : List Bool) (prog : List CompactReg) (r v : ℕ) : Prop :=
  r < prog.length ∧ (runCompactRegs bound input prog).getD r 0 = v

namespace RegHolds

variable {bound : ℕ} {input : List Bool} {prog prog' : List CompactReg} {r v : ℕ}

/-- A register keeps its value in every extension of its program. -/
theorem mono (hp : prog <+: prog') (h : RegHolds bound input prog r v) :
    RegHolds bound input prog' r v :=
  ⟨h.1.trans_le hp.length_le, (getD_runCompactRegs_of_prefix hp h.1).trans h.2⟩

/-- The value of a register, read in an extension of its program. -/
theorem getD (hp : prog <+: prog') (h : RegHolds bound input prog r v) :
    (runCompactRegs bound input prog').getD r 0 = v :=
  (h.mono hp).2

/-- The value of a register, materialized with `regVal` in an extension of its program. The
interpreter already caps each register, so no second size bound is needed. -/
theorem regVal (hp : prog <+: prog') (h : RegHolds bound input prog r v) :
    Recipe.regVal bound (runCompactRegs bound input prog') r = v :=
  (regVal_runCompactRegs ..).trans (h.getD hp)

/-- The value of a register is at most `bound`, since the interpreter caps every register. -/
theorem le_bound (h : RegHolds bound input prog r v) : v ≤ bound :=
  h.2 ▸ getD_runCompactRegs_le bound input prog r

private theorem of_emitReg {g : CompactReg}
    (hv : g.evalRaw input (runCompactRegs bound input prog) = v) (hle : v ≤ bound) :
    RegHolds bound input (emitReg prog g).2 (emitReg prog g).1 v :=
  ⟨emitReg_lt prog g, getD_runCompactRegs_append_last hv hle⟩

/-- An emitted constant `v ≤ bound` holds `v`. -/
theorem emitReg_const (hle : v ≤ bound) :
    RegHolds bound input (emitReg prog (.const v)).2 (emitReg prog (.const v)).1 v :=
  of_emitReg rfl hle

/-- An emitted sum of registers holds the sum of their values, if it is at most `bound`. -/
theorem emitReg_sum_ofFn {n : ℕ} {reg val : Fin n → ℕ}
    (h : ∀ i, RegHolds bound input prog (reg i) (val i)) (hle : ∑ i, val i ≤ bound) :
    RegHolds bound input (emitReg prog (.sum (List.ofFn reg))).2
      (emitReg prog (.sum (List.ofFn reg))).1 (∑ i, val i) :=
  of_emitReg (CompactReg.evalRaw_sum_ofFn fun i => (h i).2) hle

/-- An emitted sum of two registers holds the sum of their values, if it is at most `bound`. -/
theorem emitReg_sum_pair {r₁ r₂ v₁ v₂ : ℕ}
    (h₁ : RegHolds bound input prog r₁ v₁) (h₂ : RegHolds bound input prog r₂ v₂)
    (hle : v₁ + v₂ ≤ bound) :
    RegHolds bound input (emitReg prog (.sum [r₁, r₂])).2
      (emitReg prog (.sum [r₁, r₂])).1 (v₁ + v₂) :=
  of_emitReg (by simp only [CompactReg.evalRaw, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, h₁.2, h₂.2]) hle

/-- An emitted balanced block size holds its value. -/
theorem emitReg_balanced {p i : ℕ} (h : RegHolds bound input prog r v) :
    RegHolds bound input (emitReg prog (.balanced r p i)).2
      (emitReg prog (.balanced r p i)).1 (v / p + if i < v % p then 1 else 0) :=
  of_emitReg (by simp only [CompactReg.evalRaw, h.2]) ((balanced_le v p i).trans h.le_bound)

/-- An emitted linear combination holds its value, if it is at most `bound`. -/
theorem emitReg_linear {m a vm va c : ℕ}
    (hm : RegHolds bound input prog m vm) (ha : RegHolds bound input prog a va)
    (hle : vm * c + va ≤ bound) :
    RegHolds bound input (emitReg prog (.linear m c a)).2
      (emitReg prog (.linear m c a)).1 (vm * c + va) :=
  of_emitReg (by simp only [CompactReg.evalRaw, hm.2, ha.2]) hle

/-- An emitted grid copy count of two registers holds its value, if it is at most `bound`. -/
theorem emitReg_gridCopies_pair {r₁ r₂ v₁ v₂ d : ℕ}
    (h₁ : RegHolds bound input prog r₁ v₁) (h₂ : RegHolds bound input prog r₂ v₂)
    (hle : max v₁ v₂ / d + 1 ≤ bound) :
    RegHolds bound input (emitReg prog (.gridCopies [r₁, r₂] d)).2
      (emitReg prog (.gridCopies [r₁, r₂] d)).1 (max v₁ v₂ / d + 1) :=
  of_emitReg (by rw [CompactReg.evalRaw_gridCopies_pair, h₁.2, h₂.2]) hle

/-- An emitted grid copy count of a list of registers holds its value, if it is at most
`bound`. -/
theorem emitReg_gridCopies_map {α : Type*} {l : List α} {reg val : α → ℕ} {d : ℕ}
    (h : ∀ a ∈ l, RegHolds bound input prog (reg a) (val a)) (hle : listMax val l / d + 1 ≤ bound) :
    RegHolds bound input (emitReg prog (.gridCopies (l.map reg) d)).2
      (emitReg prog (.gridCopies (l.map reg) d)).1 (listMax val l / d + 1) :=
  of_emitReg (by
    simp only [CompactReg.evalRaw, listMax, List.map_map, Function.comp_def]
    rw [List.map_congr_left fun a ha => (h a ha).2]) hle

end RegHolds

/-- Extending a compact program preserves a register's index and value, and carries along a
bound `v ≤ limit` on that value. -/
theorem bounded_register_of_prefix {bound : ℕ} {input : List Bool}
    {prog progFull : List CompactReg} (hp : prog <+: progFull) {k v limit : ℕ}
    (h : k < prog.length ∧ (runCompactRegs bound input prog).getD k 0 = v ∧ v ≤ limit) :
    k < progFull.length ∧ (runCompactRegs bound input progFull).getD k 0 = v ∧ v ≤ limit :=
  have h' : RegHolds bound input progFull k v := RegHolds.mono hp ⟨h.1, h.2.1⟩
  ⟨h'.1, h'.2, h.2.2⟩

/-! ### Emitting a batch of registers -/

/-- Append `m` register instructions `f 0, …, f (m - 1)` to `prog`, returning the index map
`i ↦ prog.length + i.val` and the extended program. -/
def emitFinRegs {m : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg) :
    (Fin m → ℕ) × List CompactReg :=
  (fun i => prog.length + i.val, prog ++ List.ofFn f)

/-- `emitFinRegs` extends the program. -/
theorem emitFinRegs_prefix {m : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg) :
    prog <+: (emitFinRegs f prog).2 :=
  List.prefix_append prog _

/-- `emitFinRegs` appends exactly `m` instructions. -/
@[simp] theorem emitFinRegs_length {m : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg) :
    (emitFinRegs f prog).2.length = prog.length + m := by
  simp [emitFinRegs]

/-- Every register emitted by `emitFinRegs` is in bounds. -/
theorem emitFinRegs_lt {m : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg) (i : Fin m) :
    (emitFinRegs f prog).1 i < (emitFinRegs f prog).2.length := by
  simp [emitFinRegs, i.isLt]

/-- Work backwards from a bound on the final program. Each batch supplies both a length
bound for the preceding program and bounds on all the indices it allocated. -/
theorem emitFinRegs_le_of_length_le {m M : ℕ} {f : Fin m → CompactReg} {prog : List CompactReg}
    (h : (emitFinRegs f prog).2.length ≤ M) :
    prog.length ≤ M ∧ ∀ i, (emitFinRegs f prog).1 i ≤ M :=
  ⟨(emitFinRegs_prefix ..).length_le.trans h, fun i => (emitFinRegs_lt _ _ i).le.trans h⟩

/-- `emitFinRegs` preserves `CompactReg.Bounded`. -/
theorem emitFinRegs_bounded {m M L B : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg)
    (hp : ∀ g ∈ prog, g.Bounded M L B) (hf : ∀ i, (f i).Bounded M L B) :
    ∀ g ∈ (emitFinRegs f prog).2, g.Bounded M L B :=
  List.forall_mem_append.mpr ⟨hp, List.forall_mem_ofFn_iff.mpr hf⟩

/-- Inside an appended batch, a register written by any prefix still has its original value. -/
theorem getD_of_prefix_agreement {bound k val : ℕ} {input : List Bool} {rs : List ℕ}
    {prog prefixProg : List CompactReg}
    (agree : ∀ i < prog.length, rs.getD i 0 = (runCompactRegs bound input prog).getD i 0)
    (hp : prefixProg <+: prog) (hk : k < prefixProg.length)
    (hv : (runCompactRegs bound input prefixProg).getD k 0 = val) :
    rs.getD k 0 = val :=
  (agree _ (hk.trans_le hp.length_le)).trans ((getD_runCompactRegs_of_prefix hp hk).trans hv)

/-- Read a single instruction of a batch. Only its own evaluation and bound are needed. -/
theorem getD_runCompactRegs_emitFinRegs_at {m bound : ℕ} {input : List Bool}
    {prog : List CompactReg} (f : Fin m → CompactReg) (i : Fin m) {val : ℕ}
    (hval : ∀ rs : List ℕ,
      (∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound input prog).getD k 0) →
      (f i).evalRaw input rs = val)
    (hle : val ≤ bound) :
    (runCompactRegs bound input (emitFinRegs f prog).2).getD ((emitFinRegs f prog).1 i) 0 =
      val :=
  getD_runCompactRegs_append_at (by simp) (fun rs agree => by simpa using hval rs agree) hle

/-- Every instruction of a batch whose uncapped value is at most `bound` stores that value. -/
private theorem getD_runCompactRegs_emitFinRegs {m bound : ℕ} {input : List Bool}
    {prog : List CompactReg} (f : Fin m → CompactReg) (val : Fin m → ℕ)
    (hval : ∀ (i : Fin m) (rs : List ℕ),
      (∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound input prog).getD k 0) →
      (f i).evalRaw input rs = val i)
    (hle : ∀ i, val i ≤ bound) (i : Fin m) :
    (runCompactRegs bound input (emitFinRegs f prog).2).getD ((emitFinRegs f prog).1 i) 0 =
      val i :=
  getD_runCompactRegs_emitFinRegs_at f i (hval i) (hle i)

/-- Summing preceding width registers computes each field's offset.
A bound on the entire payload suffices for every prefix. -/
theorem getD_runCompactRegs_offsets {n bound : ℕ} {input : List Bool} {prog : List CompactReg}
    (reg width : Fin n → ℕ)
    (hw : ∀ i, reg i < prog.length ∧ (runCompactRegs bound input prog).getD (reg i) 0 = width i)
    (hsum : ∑ i, width i ≤ bound) :
    let result := emitFinRegs (fun i : Fin n =>
      .sum (List.ofFn fun j : Fin i.val => reg (Fin.castLE i.isLt.le j))) prog
    ∀ i, (runCompactRegs bound input result.2).getD (result.1 i) 0 =
      Packing.offset width id i := by
  refine getD_runCompactRegs_emitFinRegs _ _ ?_ fun i =>
    ((Nat.le_add_right ..).trans (Packing.offset_add_le_sum _ id i)).trans hsum
  intro i rs hrs
  rw [Packing.offset_id_eq_sum]
  refine CompactReg.evalRaw_sum_ofFn fun j => ?_
  have h := hw (Fin.castLE i.isLt.le j)
  exact (hrs _ h.1).trans h.2

/-- Offsets relative to an earlier base register, requested in an arbitrary point order.
The stored base and the individual widths may come from different program prefixes. -/
theorem getD_runCompactRegs_offsetsFrom {n bound base : ℕ} {input : List Bool}
    {prog pBase pWidth : List CompactReg} (start : ℕ) (reg width : Fin n → ℕ)
    (order : Fin n → Fin n) (hb : pBase <+: prog) (hp : pWidth <+: prog)
    (hlt : start < pBase.length) (hbase : (runCompactRegs bound input pBase).getD start 0 = base)
    (hw : ∀ i, reg i < pWidth.length ∧
      (runCompactRegs bound input pWidth).getD (reg i) 0 = width i)
    (hsum : base + ∑ i, width i ≤ bound) :
    let result := emitFinRegs (fun i : Fin n =>
      .sum (start :: List.ofFn fun j : Fin (order i).val =>
        reg (Fin.castLE (order i).isLt.le j))) prog
    ∀ i, (runCompactRegs bound input result.2).getD (result.1 i) 0 =
      base + Packing.offset width id (order i) := by
  refine getD_runCompactRegs_emitFinRegs _ _ ?_ fun i =>
    (Nat.add_le_add_left ((Nat.le_add_right ..).trans
      (Packing.offset_add_le_sum _ id (order i))) base).trans hsum
  intro i rs hrs
  have read (j) := getD_of_prefix_agreement hrs hp (hw j).1 (hw j).2
  rw [Packing.offset_id_eq_sum]
  simp only [CompactReg.evalRaw, List.map_cons, List.sum_cons]
  rw [getD_of_prefix_agreement hrs hb hlt hbase]
  exact congrArg (base + ·) (CompactReg.evalRaw_sum_ofFn (input := input)
    (fun j : Fin (order i).val => read (Fin.castLE (order i).isLt.le j)))

/-- A sum of at most `L` registers, each at most `M`, is bounded. -/
theorem CompactReg.Bounded.sum_ofFn {m M L B : ℕ} {f : Fin m → ℕ}
    (hm : m ≤ L) (hf : ∀ i, f i ≤ M) : (CompactReg.sum (List.ofFn f)).Bounded M L B :=
  ⟨by simp [hm], List.forall_mem_ofFn_iff.mpr hf⟩

/-- A sum of a register and `m` more, with `m + 1 ≤ L` and each register at most `M`, is
bounded. -/
theorem CompactReg.Bounded.sum_cons_ofFn {m M L B a : ℕ} {f : Fin m → ℕ}
    (hm : m + 1 ≤ L) (ha : a ≤ M) (hf : ∀ i, f i ≤ M) :
    (CompactReg.sum (a :: List.ofFn f)).Bounded M L B :=
  ⟨by simp [hm], List.forall_mem_cons.mpr ⟨ha, List.forall_mem_ofFn_iff.mpr hf⟩⟩

/-- A sum of two registers, each at most `M`, is bounded when `2 ≤ L`. -/
theorem CompactReg.Bounded.sum_pair {M L B a b : ℕ} (hL : 2 ≤ L) (ha : a ≤ M) (hb : b ≤ M) :
    (CompactReg.sum [a, b]).Bounded M L B :=
  ⟨by simp [hL], by simp [ha, hb]⟩

namespace RegHolds

variable {bound : ℕ} {input : List Bool} {prog : List CompactReg}

/-- Every instruction of a batch whose uncapped value is at most `bound` holds that value. -/
theorem of_emitFinRegs {m : ℕ} (f : Fin m → CompactReg) (val : Fin m → ℕ)
    (hval : ∀ (i : Fin m) (rs : List ℕ),
      (∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound input prog).getD k 0) →
      (f i).evalRaw input rs = val i)
    (hle : ∀ i, val i ≤ bound) (i : Fin m) :
    RegHolds bound input (emitFinRegs f prog).2 ((emitFinRegs f prog).1 i) (val i) :=
  ⟨emitFinRegs_lt f prog i, getD_runCompactRegs_emitFinRegs f val hval hle i⟩

/-- A batch of sums holds the sums of the values of their registers, if each is at most
`bound`. -/
theorem emitFinRegs_sum_ofFn {m k : ℕ} {reg val : Fin m → Fin k → ℕ}
    (h : ∀ i j, RegHolds bound input prog (reg i j) (val i j))
    (hle : ∀ i, ∑ j, val i j ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .sum (List.ofFn (reg i))) prog
    RegHolds bound input res.2 (res.1 i) (∑ j, val i j) :=
  .of_emitFinRegs _ _ (fun i _ hrs =>
    CompactReg.evalRaw_sum_ofFn fun j => (hrs _ (h i j).1).trans (h i j).2) hle i

/-- A batch of balanced block sizes holds their values. -/
theorem emitFinRegs_balanced {m : ℕ} {reg val p idx : Fin m → ℕ}
    (h : ∀ i, RegHolds bound input prog (reg i) (val i)) (i : Fin m) :
    let res := emitFinRegs (fun i => .balanced (reg i) (p i) (idx i)) prog
    RegHolds bound input res.2 (res.1 i) (val i / p i + if idx i < val i % p i then 1 else 0) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (h i).1).trans (h i).2])
    (fun i => (balanced_le _ _ _).trans (h i).le_bound) i

/-- A batch of grid copy counts of register pairs holds their values, if each is at most
`bound`. -/
theorem emitFinRegs_gridCopies_pair {m : ℕ} {r₁ r₂ v₁ v₂ : Fin m → ℕ} {d : ℕ}
    (h₁ : ∀ i, RegHolds bound input prog (r₁ i) (v₁ i))
    (h₂ : ∀ i, RegHolds bound input prog (r₂ i) (v₂ i))
    (hle : ∀ i, max (v₁ i) (v₂ i) / d + 1 ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .gridCopies [r₁ i, r₂ i] d) prog
    RegHolds bound input res.2 (res.1 i) (max (v₁ i) (v₂ i) / d + 1) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    rw [CompactReg.evalRaw_gridCopies_pair, (hrs _ (h₁ i).1).trans (h₁ i).2,
      (hrs _ (h₂ i).1).trans (h₂ i).2]) hle i

/-- A batch of grid directions holds their values, if each is at most `bound`. -/
theorem emitFinRegs_gridDir {m : ℕ} {rv rc vv vc : Fin m → ℕ} {p : ℕ}
    (hv : ∀ i, RegHolds bound input prog (rv i) (vv i))
    (hc : ∀ i, RegHolds bound input prog (rc i) (vc i))
    (hle : ∀ i, vv i / (vc i * p) + 1 ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .gridDir (rv i) (rc i) p) prog
    RegHolds bound input res.2 (res.1 i) (vv i / (vc i * p) + 1) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (hv i).1).trans (hv i).2,
      (hrs _ (hc i).1).trans (hc i).2]) hle i

/-- A batch of linear combinations holds their values, if each is at most `bound`. -/
theorem emitFinRegs_linear {m : ℕ} {rm ra vm va c : Fin m → ℕ}
    (hm : ∀ i, RegHolds bound input prog (rm i) (vm i))
    (ha : ∀ i, RegHolds bound input prog (ra i) (va i))
    (hle : ∀ i, vm i * c i + va i ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .linear (rm i) (c i) (ra i)) prog
    RegHolds bound input res.2 (res.1 i) (vm i * c i + va i) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (hm i).1).trans (hm i).2,
      (hrs _ (ha i).1).trans (ha i).2]) hle i

/-- A batch of products holds their values, if each is at most `bound`. -/
theorem emitFinRegs_mul {m : ℕ} {ra rb va vb : Fin m → ℕ}
    (ha : ∀ i, RegHolds bound input prog (ra i) (va i))
    (hb : ∀ i, RegHolds bound input prog (rb i) (vb i))
    (hle : ∀ i, va i * vb i ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .mul (ra i) (rb i)) prog
    RegHolds bound input res.2 (res.1 i) (va i * vb i) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (ha i).1).trans (ha i).2,
      (hrs _ (hb i).1).trans (hb i).2]) hle i

/-- A batch of truncated differences holds their values. -/
theorem emitFinRegs_sub {m : ℕ} {ra rb va vb : Fin m → ℕ}
    (ha : ∀ i, RegHolds bound input prog (ra i) (va i))
    (hb : ∀ i, RegHolds bound input prog (rb i) (vb i)) (i : Fin m) :
    let res := emitFinRegs (fun i => .sub (ra i) (rb i)) prog
    RegHolds bound input res.2 (res.1 i) (va i - vb i) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (ha i).1).trans (ha i).2,
      (hrs _ (hb i).1).trans (hb i).2]) (fun i => (Nat.sub_le _ _).trans (ha i).le_bound) i

end RegHolds

/-! ### Encoding-length bounds for compact operations -/

/-- Every natural in a `CompactPiece` is at most `M` and its field list has length at most `L`. -/
def CompactPiece.Bounded (M L : ℕ) : CompactPiece → Prop
  | .hid s w => s ≤ M ∧ w ≤ M
  | .recv s w => s ≤ M ∧ w ≤ M
  | .zero w => w ≤ M
  | .slice fs s w => fs.length ≤ L ∧ (∀ f ∈ fs, f ≤ M) ∧ s ≤ M ∧ w ≤ M

/-- Every natural in a `CompactMapSpec` is at most `M` and every list has length at most `L`. -/
def CompactMapSpec.Bounded (M L : ℕ) (m : CompactMapSpec) : Prop :=
  m.partyIdx ≤ M ∧ m.copiesReg ≤ M ∧ m.dirRegs.length ≤ L ∧ (∀ r ∈ m.dirRegs, r ≤ M) ∧
    m.anchor ≤ M ∧ m.supply.length ≤ L ∧ (∀ s ∈ m.supply, s ≤ M) ∧
    m.checkRegs.length ≤ L ∧ (∀ c ∈ m.checkRegs, c ≤ M) ∧ m.demand ≤ M

/-- Every natural in a `CompactStageSpec` is at most `M` and every list has length at most `L`. -/
def CompactStageSpec.Bounded (M L : ℕ) (s : CompactStageSpec) : Prop :=
  s.hiddenReg ≤ M ∧
    s.fieldSpecs.length ≤ L ∧
    (∀ ps ∈ s.fieldSpecs, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L) ∧
    s.maps.length ≤ L ∧ (∀ m ∈ s.maps, m.Bounded M L) ∧
    s.oldOut.length ≤ L ∧
    (∀ ps ∈ s.oldOut, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L)

/-- Every natural in a `CompactCopyMapSpec` is at most `M` and every list has length at most `L`. -/
def CompactCopyMapSpec.Bounded (M L : ℕ) (m : CompactCopyMapSpec) : Prop :=
  m.portIdx ≤ M ∧ m.copiesReg ≤ M ∧ m.dirRegs.length ≤ L ∧ (∀ r ∈ m.dirRegs, r ≤ M) ∧
    m.anchor ≤ M ∧ m.supply.length ≤ L ∧ (∀ s ∈ m.supply, s ≤ M) ∧
    m.payloadRegs.length ≤ L ∧ (∀ r ∈ m.payloadRegs, r ≤ M) ∧
    m.tieFields.length ≤ L ∧ (∀ f ∈ m.tieFields, f ≤ M) ∧
    m.tieWidthRegs.length ≤ L ∧ (∀ r ∈ m.tieWidthRegs, r ≤ M)

/-- Every natural in a `CompactCopyStageSpec` is at most `M` and every list has length at most
`L`. -/
def CompactCopyStageSpec.Bounded (M L : ℕ) (s : CompactCopyStageSpec) : Prop :=
  s.hiddenReg ≤ M ∧
    s.fieldSpecs.length ≤ L ∧
    (∀ ps ∈ s.fieldSpecs, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L) ∧
    s.maps.length ≤ L ∧ (∀ m ∈ s.maps, m.Bounded M L) ∧
    s.oldOut.length ≤ L ∧
    (∀ ps ∈ s.oldOut, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L)

/-- Every natural in a `LocalRecipe.Route` is at most `M` and every list has length at most `L`. -/
def LocalRecipe.Route.Bounded (M L : ℕ) (r : LocalRecipe.Route) : Prop :=
  r.fields.length ≤ L ∧
    (∀ x ∈ r.fields, match x with
      | .inl i => i ≤ M
      | .inr (a, b) => a ≤ M ∧ b ≤ M) ∧
    r.old.length ≤ L ∧
    (∀ p ∈ r.old, p.1 ≤ M ∧ p.2 ≤ M)

/-- Every natural in a `CompactOp` is at most `M` and every list has length at most `L`. -/
def CompactOp.Bounded (M L : ℕ) : CompactOp → Prop
  | .shrink s => s.Bounded M L
  | .refresh s => s.Bounded M L
  | .identity f w => f ≤ M ∧ w ≤ M
  | .rekey r => r.length ≤ L ∧ ∀ x, some x ∈ r → x ≤ M
  | .append low r => low ≤ M ∧ r.Bounded M L

private theorem length_eCompactPiece_le {M L : ℕ} {p : CompactPiece} (hp : p.Bounded M L) :
    (eCompactPiece p).length ≤ 2 * (L * (2 * M + 1)) + 4 * M + 10 := by
  cases p <;>
    simp only [CompactPiece.Bounded, eCompactPiece_apply, eCompactPiece_toSum, encSum,
      Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, List.length_cons,
      length_encProd, encUnary_apply, List.length_replicate] at hp ⊢
  case' slice => have := length_encList_unary_le hp.1 hp.2.1
  all_goals omega

private theorem length_eCompactMapSpec_le {M L : ℕ} {m : CompactMapSpec} (hm : m.Bounded M L) :
    (eCompactMapSpec m).length ≤ 100 * (L + 1) * (M + 1) := by
  rcases hm with ⟨hp, hc, hdL, hdM, ha, hsL, hsM, hckL, hckM, hdem⟩
  have h1 := length_encList_unary_le hdL hdM
  have h2 := length_encList_unary_le hsL hsM
  have h3 := length_encList_unary_le hckL hckM
  simp only [eCompactMapSpec_apply, length_encProd, encUnary_apply, List.length_replicate]
  nlinarith

private theorem length_eCompactCopyMapSpec_le {M L : ℕ} {m : CompactCopyMapSpec}
    (hm : m.Bounded M L) : (eCompactCopyMapSpec m).length ≤ 100 * (L + 1) * (M + 1) := by
  rcases hm with ⟨hp, hc, hdL, hdM, ha, hsL, hsM, hpayL, hpayM, htfL, htfM, htwL, htwM⟩
  have h1 := length_encList_unary_le hdL hdM
  have h2 := length_encList_unary_le hsL hsM
  have h3 := length_encList_unary_le hpayL hpayM
  have h4 := length_encList_unary_le htfL htfM
  have h5 := length_encList_unary_le htwL htwM
  simp only [eCompactCopyMapSpec_apply, length_encProd, encUnary_apply, List.length_replicate]
  nlinarith

private theorem length_encList_pieces_le {M L : ℕ} {pss : List (List CompactPiece)}
    (hL : pss.length ≤ L) (hmem : ∀ ps ∈ pss, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L) :
    (encList (encList eCompactPiece) pss).length ≤ 100 * (L + 1) ^ 3 * (M + 1) :=
  (length_encList_le_pow (encList eCompactPiece) (k := 2) hL fun ps hps =>
    length_encList_le_pow eCompactPiece (c := 10 * (M + 1)) (k := 1) (hmem ps hps).1 fun p hp =>
      (length_eCompactPiece_le ((hmem ps hps).2 p hp)).trans (by nlinarith)).trans
    ((Nat.mul_le_mul_right _ (by omega : _ ≤ 100 * (M + 1))).trans_eq (by ring))

/-- Uniform polynomial upper bound on `(eCompactOp op).length` for any `(M, L)`-bounded
`CompactOp`: `2000 * (L + 1) ^ 3 * (M + 1)`. -/
def compactOpEncBound (M L : ℕ) : ℕ :=
  2000 * (L + 1) ^ 3 * (M + 1)

/-- **An `(M, L)`-bounded compact operation encodes in at most `compactOpEncBound M L`
bits.** -/
theorem length_eCompactOp_le {M L : ℕ} {op : CompactOp} (hop : op.Bounded M L) :
    (eCompactOp op).length ≤ compactOpEncBound M L := by
  unfold compactOpEncBound
  have h1 : 1 ≤ (L + 1) ^ 3 * (M + 1) :=
    Nat.mul_pos (pow_pos (Nat.succ_pos L) 3) (Nat.succ_pos M)
  have hM1 : M + 1 ≤ (L + 1) ^ 3 * (M + 1) :=
    Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos L) 3)
  have listBound {α : Type} (enc : α ↪ List Bool) {l : List α} {b : ℕ} (k : ℕ) (hL : l.length ≤ L)
      (hmem : ∀ x ∈ l, (enc x).length ≤ b) (hb : 2 * b + 1 ≤ k * (L + 1) * (M + 1)) :
      (encList enc l).length ≤ k * (L + 1) ^ 3 * (M + 1) :=
    ((length_encList_le enc l hmem).trans (Nat.mul_le_mul_right _ hL)).trans
      ((Nat.mul_le_mul (by nlinarith : L ≤ (L + 1) ^ 2) hb).trans_eq (by ring))
  cases op <;>
    simp only [CompactOp.Bounded, eCompactOp_apply, eCompactOp_toSum, encSum,
      Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, List.length_cons,
      eCompactStageSpec_apply, eCompactCopyStageSpec_apply, eRoute_apply, LocalRecipe.Route.tuple,
      length_encProd, encUnary_apply, List.length_replicate] at hop ⊢
  case shrink s | refresh s =>
    rcases hop with ⟨hhid, hfL, hfm, hmL, hmm, hoL, hom⟩
    have hf := length_encList_pieces_le hfL hfm
    have ho := length_encList_pieces_le hoL hom
    have hm := listBound _ 300 hmL (fun m hm => by
      first
        | exact length_eCompactMapSpec_le (hmm m hm)
        | exact length_eCompactCopyMapSpec_le (hmm m hm)) (by nlinarith)
    nlinarith
  case identity f w => nlinarith
  case rekey r =>
    have hr := listBound (encOption encUnary) (b := M + 1) 3 hop.1 (fun o ho => by
      cases o with
      | none => simp [encOption]
      | some x =>
        have := hop.2 x ho
        simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, List.length_cons,
          encUnary_apply, List.length_replicate]
        omega) (by nlinarith)
    nlinarith
  case append low r =>
    rcases hop with ⟨hlow, hfL, hfm, hoL, hom⟩
    have hf := listBound (encSum encUnary (encProd encUnary encUnary)) (b := 3 * M + 2) 10 hfL
      (fun x hx => by
        have := hfm x hx
        cases x <;> simp only [encSum, Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr,
          List.length_cons, length_encProd, encUnary_apply, List.length_replicate] <;> omega)
      (by nlinarith)
    have ho := listBound (encProd encUnary encUnary) (b := 3 * M + 1) 10 hoL (fun p hp => by
      have := hom p hp
      enc_len) (by nlinarith)
    simp only [encSum, encUnary_apply] at hf
    nlinarith

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
