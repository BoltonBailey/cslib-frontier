/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Quicksort
public import CslibFrontier.Algorithms.WordRAM.Quicksort.PointerPivot
public import CslibFrontier.Algorithms.WordRAM.Quicksort.LocalStack
public import CslibFrontier.Computability.WordRAM.PointerMachine.Local
public import CslibFrontier.Algorithms.WordRAM.Quicksort.LocalModel
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Local-address three-way quicksort partition

Three held addresses delimit the partition zones. The loop exits when the scan cursor
and the upper cursor meet. Payload swaps use only the held addresses.

## Main results

* `partitionAndEnqueue_exec`: select the pivot by rank, partition the range, measure each strict
  child once, and push the smaller child last.
-/

public section

namespace Cslib.Algorithms.WordRAM.Quicksort

open Cslib.WordRAM Reg

private abbrev partModel := localModel

private abbrev PartCode := Program.Code (Local.Op partModel 16 16) (Local.Test partModel 16 16)

private def localSwap (a b : Fin 16) : PartCode :=
  .seq (.op (.loadData val a)) (.seq (.op (.loadData val2 b))
    (.seq (.op (.storeData a val2)) (.op (.storeData b val))))

private def localPartStep : PartCode :=
  .seq (.op (.loadData val cur))
    (.branch (.scalar () val piv)
      (.seq (localSwap lt cur) (.seq (.op (.move .next lt lt)) (.op (.move .next cur cur))))
      (.branch (.scalar () piv val)
        (.seq (.op (.move .prev gt gt)) (localSwap cur gt))
        (.op (.move .next cur cur))))

/-- Structured local-address three-way partition loop. -/
private def localPartition : Program.Code (Local.Op localModel 16 16)
    (Local.Test localModel 16 16) :=
  .loopUntil (.addrEq cur gt) localPartStep

private def isAddressReg (r : Fin 16) : Bool := r == lo || r == hi || r == lt || r == cur || r == gt

private abbrev LocalData (n : ℕ) := Local.Data partModel n 16 16

/-- Observe the local partition state as a WordRAM state. Null cursors and cells past the
allocated interval are assigned an observation for use in the numeric invariant. -/
def partitionView {n : ℕ} (x : Local.Data localModel n 16 16) : Data 16 :=
  ⟨fun r => if isAddressReg r then ((x.addr r).map Fin.val).getD n else x.scalars r,
    fun a => if h : a < n then x.values ⟨a, h⟩ else 0⟩

/-- The numeric observation reads exactly the payload of every allocated cell. -/
theorem partitionView_mem {n : ℕ} (x : Local.Data localModel n 16 16) (a : Fin n) :
    (partitionView x).mem a.val = x.values a := by
  simp [partitionView, a.isLt]

/-- The memory observation depends only on payloads. -/
theorem partitionView_mem_congr {n : ℕ} {x y : Local.Data localModel n 16 16}
    (h : x.values = y.values) : (partitionView x).mem = (partitionView y).mem := by
  simp only [partitionView, h]

/-- Registers zero and one are scalar registers in the numeric partition observation. -/
theorem partitionView_one {n : ℕ} (x : Local.Data localModel n 16 16) :
    (partitionView x).regs one = x.scalars one := by
  simp [partitionView, isAddressReg]

private theorem cursor_lookup {n : ℕ} (x : LocalData n) {r : Fin 16} (hr : isAddressReg r = true)
    (h : (partitionView x).regs r < n) :
    x.addr r = some ⟨(partitionView x).regs r, h⟩ := by
  cases ha : x.addr r <;> simp [partitionView, ha, hr] at h ⊢

private theorem view_setScalar {n : ℕ} (x : LocalData n) {r : Fin 16} (hr : isAddressReg r = false)
    (v : ℕ) :
    partitionView { x with scalars := Function.update x.scalars r v } =
      (partitionView x).set r v :=
  Data.ext (funext fun j => by by_cases h : j = r <;> simp [partitionView, hr, h]) rfl

private theorem view_setCursor {n : ℕ} (x : LocalData n) {r : Fin 16} (hr : isAddressReg r = true)
    (a : Fin n) :
    partitionView { x with addr := Function.update x.addr r (some a) } =
      (partitionView x).set r a.val :=
  Data.ext (funext fun j => by by_cases h : j = r <;> simp [partitionView, hr, h]) rfl

private theorem view_load {n : ℕ} (x : LocalData n) {r a : Fin 16} (hr : isAddressReg r = false)
    (ha : isAddressReg a = true) (h : (partitionView x).regs a < n) :
    partitionView ((Local.Op.loadData r a).eval x) =
      (partitionView x).set r ((partitionView x).mem ((partitionView x).regs a)) := by
  rw [Local.Op.eval, cursor_lookup x ha h, Option.elim_some, view_setScalar x hr,
    ← partitionView_mem x ⟨_, h⟩]

private theorem view_store {n : ℕ} (x : LocalData n) {a r : Fin 16} (ha : isAddressReg a = true)
    (hr : isAddressReg r = false) (h : (partitionView x).regs a < n) :
    partitionView ((Local.Op.storeData a r).eval x) =
      (partitionView x).write ((partitionView x).regs a) ((partitionView x).regs r) := by
  simp only [Local.Op.eval, cursor_lookup x ha h, Option.elim_some]
  refine Data.ext rfl (funext fun j => ?_)
  simp only [partitionView, Data.write_mem, ha, hr, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hj : j = ((x.addr a).map Fin.val).getD n <;>
    split_ifs <;> simp_all [Function.update, Fin.ext_iff]

private theorem view_next {n : ℕ} (x : LocalData n) {r : Fin 16} (hr : isAddressReg r = true)
    (h : (partitionView x).regs r + 1 < n) :
    partitionView ((Local.Op.move .next r r).eval x) =
      (partitionView x).set r ((partitionView x).regs r + 1) := by
  simp [Local.Op.eval, cursor_lookup x hr (by omega), Local.Direction.move, h, view_setCursor x hr]

private theorem view_prev {n : ℕ} (x : LocalData n) {r : Fin 16} (hr : isAddressReg r = true)
    (h : (partitionView x).regs r < n) (hp : 0 < (partitionView x).regs r) :
    partitionView ((Local.Op.move .prev r r).eval x) =
      (partitionView x).set r ((partitionView x).regs r - 1) := by
  simp [Local.Op.eval, cursor_lookup x hr h, Local.Direction.move, Nat.ne_of_gt hp,
    view_setCursor x hr]

private def swapEffect {n : ℕ} (a b : Fin 16) (x : LocalData n) : LocalData n :=
  ((Local.Op.storeData b val).eval
    ((Local.Op.storeData a val2).eval
      ((Local.Op.loadData val2 b).eval ((Local.Op.loadData val a).eval x))))

private theorem swap_exec {n : ℕ} (a b : Fin 16) (x : LocalData n) :
    Program.Exec (Local.instructionSet partModel n 16 16) (localSwap a b) x (swapEffect a b x) 4 :=
  .seq (.op rfl) (.seq (.op rfl) (.seq (.op rfl) (.op rfl)))

private theorem view_swap {n : ℕ} (x : LocalData n) {a b : Fin 16}
    (ha : isAddressReg a = true) (hb : isAddressReg b = true)
    (hva : (partitionView x).regs a < n) (hvb : (partitionView x).regs b < n) :
    partitionView (swapEffect a b x) =
      { ((partitionView x).set val ((partitionView x).mem ((partitionView x).regs a))).set val2
          ((partitionView x).mem ((partitionView x).regs b)) with
        mem := swapMem (partitionView x).mem
          ((partitionView x).regs a) ((partitionView x).regs b) } := by
  have hne : a ≠ val ∧ b ≠ val ∧ a ≠ val2 ∧ b ≠ val2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [isAddressReg] at ha hb
  let a₁ := (Local.Op.loadData val a).eval x
  let a₂ := (Local.Op.loadData val2 b).eval a₁
  let a₃ := (Local.Op.storeData a val2).eval a₂
  have h₁ := view_load x (r := val) (by decide) ha hva
  have h₂ := view_load a₁ (r := val2) (by decide) hb (by simpa [a₁, h₁, hne.2.1] using hvb)
  have h₃ := view_store a₂ (r := val2) ha (by decide)
    (by simpa [a₂, a₁, h₂, h₁, hne.1, hne.2.2.1] using hva)
  have h₄ := view_store a₃ (r := val) hb (by decide)
    (by simpa [a₃, a₂, a₁, h₃, h₂, h₁, hne.2.1, hne.2.2.2] using hvb)
  rw [swapEffect, h₄, h₃, h₂, h₁]
  simp [Data.write, Data.set, hne, swapMem]

private theorem view_lt {n : ℕ} (x : LocalData n) {a b : Fin 16}
    (ha : isAddressReg a = false) (hb : isAddressReg b = false) :
    (Local.instructionSet partModel n 16 16).Holds (.scalar () a b) x ↔
      (partitionView x).regs a < (partitionView x).regs b := by
  simp [partModel, localModel, partitionView, ha, hb]

private theorem localStep_refines {n w vlo vhi vpiv : ℕ} {mem₀ : ℕ → ℕ}
    (x : LocalData n) (hI : PartInv w vlo vhi vpiv mem₀ (partitionView x))
    (hcg : (partitionView x).regs cur < (partitionView x).regs gt) (hbound : vhi < n) :
    ∃ z t, Program.Exec (Local.instructionSet partModel n 16 16) localPartStep x z t ∧
      Exec w partStep (partitionView x) (partitionView z) t := by
  set s := partitionView x
  have ⟨_, _, _, _, _, _, hltcur, _, hgthi, _, _, _, _, _⟩ := hI
  have hfit (v : ℕ) (hv : v ≤ vhi) : Fits w v := hI.fits_hi.of_le hv
  let x₁ := (Local.Op.loadData val cur).eval x
  have hv₁ : partitionView x₁ = s.set val (s.mem (s.regs cur)) :=
    view_load x (r := val) (by decide) (by decide) (lt_trans (hcg.trans_le hgthi) hbound)
  have hvp : (Local.instructionSet partModel n 16 16).Holds (.scalar () val piv) x₁ ↔
      s.mem (s.regs cur) < vpiv := by
    rw [view_lt x₁ (a := val) (b := piv) (by decide) (by decide), hv₁]
    wram_simp [hI.piv_eq]
  have hpv : (Local.instructionSet partModel n 16 16).Holds (.scalar () piv val) x₁ ↔
      vpiv < s.mem (s.regs cur) := by
    rw [view_lt x₁ (a := piv) (b := val) (by decide) (by decide), hv₁]
    wram_simp [hI.piv_eq]
  suffices ∃ y t, Exec w partStep s y t ∧ ∃ z t',
      Program.Exec (Local.instructionSet partModel n 16 16) localPartStep x z t' ∧
      partitionView z = y ∧ t' = t by
    obtain ⟨_, _, hw, z, t, hl, rfl, rfl⟩ := this
    exact ⟨z, t, hl, hw⟩
  wram_exec [partStep, swapCells, hI.piv_eq, hI.one_eq, hfit]
  · refine ⟨_, _, .seq (.op rfl) (.branch_pos (hvp.2 ‹_›) (.seq (swap_exec lt cur x₁)
      (.seq (.op rfl) (.op rfl)))), ?_, rfl⟩
    have hsw := view_swap x₁ (a := lt) (b := cur) (by decide) (by decide)
      (by wram_simp [hv₁]; omega) (by wram_simp [hv₁]; omega)
    have hlt' := view_next (swapEffect lt cur x₁) (r := lt) (by decide)
      (by wram_simp [hsw, hv₁]; omega)
    rw [view_next ((Local.Op.move .next lt lt).eval (swapEffect lt cur x₁)) (r := cur) (by decide)
      (by wram_simp [hlt', hsw, hv₁]; omega), hlt', hsw, hv₁]
    wram_simp [Data.write, swapMem]
  · refine ⟨_, _, .seq (.op rfl) (.branch_neg (mt hvp.1 ‹_›) (.branch_pos (hpv.2 ‹_›)
      (.seq (.op rfl) (swap_exec cur gt _)))), ?_, rfl⟩
    have hgt' := view_prev x₁ (r := gt) (by decide)
      (by wram_simp [hv₁]; omega) (by wram_simp [hv₁]; omega)
    rw [view_swap ((Local.Op.move .prev gt gt).eval x₁) (a := cur) (b := gt) (by decide) (by decide)
      (by wram_simp [hgt', hv₁]; omega) (by wram_simp [hgt', hv₁]; omega), hgt', hv₁]
    wram_simp [Data.write, swapMem]
  · refine ⟨_, _, .seq (.op rfl)
      (.branch_neg (mt hvp.1 ‹_›) (.branch_neg (mt hpv.1 ‹_›) (.op rfl))), ?_, rfl⟩
    rw [view_next x₁ (r := cur) (by decide) (by wram_simp [hv₁]; omega), hv₁]
    wram_simp

private theorem cursors_meet {n : ℕ} (x : LocalData n)
    (hc : (partitionView x).regs cur < n) (hg : (partitionView x).regs gt < n) :
    (Local.instructionSet partModel n 16 16).Holds (.addrEq cur gt) x ↔
      (partitionView x).regs cur = (partitionView x).regs gt := by
  simp [cursor_lookup x (r := cur) (by decide) hc,
    cursor_lookup x (r := gt) (by decide) hg, Fin.ext_iff]

/-- The local-address three-way partition preserves the WordRAM partition invariant, and finishes
when the scan and upper cursors meet. The exclusive endpoint has an allocated record, so all
three cursors remain nonnull throughout the scan. -/
private theorem localPartition_exec {n w vlo vhi vpiv : ℕ}
    (x : Local.Data localModel n 16 16)
    (hI : PartInv w vlo vhi vpiv (partitionView x).mem (partitionView x))
    (hcur : (partitionView x).regs cur = vlo) (hgt : (partitionView x).regs gt = vhi)
    (hbound : vhi < n) :
    ∃ y : Local.Data localModel n 16 16,
      Program.ExecWithin (Local.instructionSet localModel n 16 16)
        localPartition x y (11 * (vhi - vlo) + 1) ∧
      PartInv w vlo vhi vpiv (partitionView x).mem (partitionView y) ∧
      (partitionView y).regs cur = (partitionView y).regs gt := by
  have meet (z : LocalData n)
      (hz : PartInv w vlo vhi vpiv (partitionView x).mem (partitionView z)) :
      (Local.instructionSet partModel n 16 16).Holds (.addrEq cur gt) z ↔
        (partitionView z).regs cur = (partitionView z).regs gt :=
    cursors_meet z ((hz.cur_le_gt.trans hz.gt_le_hi).trans_lt hbound) (hz.gt_le_hi.trans_lt hbound)
  obtain ⟨y, ⟨t, ht, he⟩, hy, hend⟩ := Program.ExecWithin.loopUntil_invariant
    (I := Local.instructionSet partModel n 16 16) (t := .addrEq cur gt) (body := localPartStep)
    (fun z => PartInv w vlo vhi vpiv (partitionView x).mem (partitionView z))
    (fun z => (partitionView z).regs gt - (partitionView z).regs cur) (T := 9) (fun z hz hn => by
      have hlt := lt_of_le_of_ne hz.cur_le_gt fun he => hn ((meet z hz).2 he)
      obtain ⟨a, time, hlocal, hword⟩ := localStep_refines z hz hlt hbound
      obtain ⟨_, ⟨_, hcost, hstep⟩, hb, hrem⟩ := partStep_spec hz hlt
      obtain ⟨rfl, rfl⟩ := hword.unique hstep
      exact ⟨a, ⟨time, hcost, hlocal⟩, hb, hrem⟩) hI
  exact ⟨y, ⟨t, by simpa [hcur, hgt, Nat.mul_comm] using ht, he⟩, hy, (meet y hy).1 hend⟩

private def initPartition : PartCode :=
  .seq (.op (.copyAddr lt lo)) (.seq (.op (.copyAddr cur lo)) (.op (.copyAddr gt hi)))

/-- Set up the three cursors from the held endpoints, then partition around the key in `piv`. -/
private def localPartitionFromPivot : Program.Code (Local.Op localModel 16 16)
    (Local.Test localModel 16 16) :=
  .seq initPartition localPartition

private theorem partition_frame {n t : ℕ} {x y : LocalData n}
    (h : Program.Exec (Local.instructionSet partModel n 16 16) localPartitionFromPivot x y t) :
    y.addr sp = x.addr sp ∧ y.addr stackHi = x.addr stackHi ∧
      y.scalars zero = x.scalars zero ∧ y.refs = x.refs := by
  refine h.invariant_ops
    (fun z : LocalData n =>
      z.addr sp = x.addr sp ∧ z.addr stackHi = x.addr stackHi ∧
        z.scalars zero = x.scalars zero ∧ z.refs = x.refs)
    (fun o ho a b he hab => ?_) ⟨rfl, rfl, rfl, rfl⟩
  have hcheck := List.all_eq_true.mp (by decide : localPartitionFromPivot.ops.all (fun
    | .copyAddr d _ | .move _ d _ | .loadAddr d _ | .null d => d != sp && d != stackHi
    | .copyData d _ | .scalar _ d _ _ | .loadData d _ => d != zero
    | .storeData _ _ => true
    | .storeAddr _ _ => false) = true) o ho
  obtain rfl := Option.some.inj he
  cases o <;> simp only [Local.Op.eval, Option.elim, Bool.and_eq_true, bne_iff_ne] at hcheck ⊢ <;>
    try (split <;> simp_all [Ne.symm])
  all_goals simp_all [Ne.symm]

/-- A held range and pivot key suffice to initialize and run the verified partition. -/
private theorem localPartitionFromPivot_exec {n w : ℕ}
    (x : Local.Data localModel n 16 16)
    (start stop : Fin n) (hlo : x.addr lo = some start) (hhi : x.addr hi = some stop)
    (horder : start.val ≤ stop.val) (hfit : Fits w stop.val) (hone : x.scalars one = 1) :
    ∃ y : Local.Data localModel n 16 16,
      Program.ExecWithin (Local.instructionSet localModel n 16 16)
        localPartitionFromPivot x y (11 * (stop.val - start.val) + 4) ∧
      PartInv w start.val stop.val (x.scalars piv) (partitionView x).mem (partitionView y) ∧
      (partitionView y).regs cur = (partitionView y).regs gt := by
  let x₃ := (Local.Op.copyAddr gt hi).eval
    ((Local.Op.copyAddr cur lo).eval ((Local.Op.copyAddr lt lo).eval x))
  have hview : partitionView x₃ =
      (((partitionView x).set lt start.val).set cur start.val).set gt stop.val :=
    Data.ext (funext fun j => by
      fin_cases j <;> simp [x₃, Local.Op.eval, partitionView, isAddressReg, hlo, hhi]) rfl
  obtain ⟨y, hy, hyInv, hend⟩ :=
    localPartition_exec (vlo := start.val) (vpiv := x.scalars piv) x₃ (by
      rw [hview]
      refine ⟨?_, ?_, ?_, ?_, hfit, ?_, ?_, ?_, ?_, .refl _, Modifies.refl _ _,
        fun _ _ h => by wram_simp at h; omega,
        fun _ h₁ h₂ => by wram_simp at h₁ h₂; omega,
        fun _ h _ => by wram_simp at h; omega⟩
      all_goals simp [partitionView, isAddressReg, hlo, hhi, hone, horder])
    (by simp [hview]) (by simp [hview]) stop.isLt
  exact ⟨y, (Program.ExecWithin.seq ⟨3, le_rfl, .seq (.op rfl) (.seq (.op rfl) (.op rfl))⟩ hy).mono
    (by omega), (show (partitionView x₃).mem = (partitionView x).mem by simp [hview]) ▸ hyInv, hend⟩

/-- Read the pivot at the rank in `tmp`, then partition the held range. -/
private def partitionAtRank : Program.Code (Local.Op localModel 16 16)
    (Local.Test localModel 16 16) :=
  .seq (.op (.copyAddr cur lo))
    (.seq (pivotWalk cur tmp zero one piv) localPartitionFromPivot)

/-- The countdown and partition share the existing WordRAM invariant. A supplied rank strictly
inside the range costs at most `11 * length + 4 * rank + 8` instructions. -/
private theorem partitionAtRank_exec {n w : ℕ} (x : Local.Data localModel n 16 16)
    (start stop : Fin n) (rank : ℕ)
    (hlo : x.addr lo = some start) (hhi : x.addr hi = some stop)
    (hoffset : x.scalars tmp = rank) (hzero : x.scalars zero = 0) (hone : x.scalars one = 1)
    (hrank : start.val + rank < stop.val) (hfit : Fits w stop.val) :
    ∃ y : Local.Data localModel n 16 16,
      Program.ExecWithin (Local.instructionSet localModel n 16 16)
        partitionAtRank x y (11 * (stop.val - start.val) + 4 * rank + 8) ∧
      PartInv w start.val stop.val (x.values ⟨start.val + rank, hrank.trans stop.isLt⟩)
        (partitionView x).mem (partitionView y) ∧
      (partitionView y).regs cur = (partitionView y).regs gt ∧
      y.addr sp = x.addr sp ∧ y.addr stackHi = x.addr stackHi ∧
      y.scalars zero = x.scalars zero ∧ y.refs = x.refs := by
  let a : Fin n := ⟨start.val + rank, hrank.trans stop.isLt⟩
  let x₁ := (Local.Op.copyAddr cur lo).eval x
  let x₂ := { x₁ with
    addr := Function.update x₁.addr cur (some a)
    scalars := Function.update (Function.update x₁.scalars tmp 0) piv (x₁.values a) }
  have hpivot : Program.ExecWithin (Local.instructionSet partModel n 16 16)
      (pivotWalk cur tmp zero one piv) x₁ x₂ (4 * rank + 3) :=
    pivotWalk_exec cur tmp zero one piv (by decide) (by decide) x₁ start rank
      (by simp [x₁, Local.Op.eval, hlo]) hoffset hzero hone (hrank.trans stop.isLt)
  obtain ⟨y, ⟨t_p, ht_p, he⟩, hy, hend⟩ := localPartitionFromPivot_exec x₂ start stop
    (by simp [x₂, x₁, Local.Op.eval, hlo]) (by simpa [x₂, x₁, Local.Op.eval] using hhi)
    (by omega) hfit (by simpa [x₂, x₁, Local.Op.eval] using hone)
  rw [show x₂.scalars piv = x.values a by simp [x₂, x₁, Local.Op.eval]] at hy
  exact ⟨y, (Program.ExecWithin.seq ⟨1, le_rfl, .op rfl⟩
      (hpivot.seq ⟨t_p, ht_p, he⟩)).mono (by omega),
    hy, hend, by simpa [x₂, x₁, Local.Op.eval] using partition_frame he⟩

private def countChildren : PartCode :=
  .seq (localRangeLength lo lt) (.seq (.op (.copyData val tmp)) (localRangeLength gt hi))

private def pushLargerFirst : PartCode :=
  .branch (.scalar () val tmp)
    (.seq (localPushIf gt hi tmp) (localPushIf lo lt val))
    (.seq (localPushIf lo lt val) (localPushIf gt hi tmp))

/-- Partition at the supplied pivot rank and put the smaller nontrivial child on top. -/
def partitionAndEnqueue : Program.Code (Local.Op localModel 16 16)
    (Local.Test localModel 16 16) :=
  .seq partitionAtRank (.seq countChildren pushLargerFirst)

/-- Once given the sampled rank, the entire partition and scheduling phase is deterministic. -/
theorem partitionAndEnqueue_noDraw : NoDraw partitionAndEnqueue := by
  intro dst a b hm
  simp [partitionAndEnqueue, partitionAtRank, localPartitionFromPivot, initPartition,
    localPartition, localPartStep, localSwap, countChildren, pushLargerFirst,
    pivotWalk_noDraw _ _ _ _ _ dst a b, localPushIf_noDraw _ _ _ dst a b,
    localRangeLength_noDraw _ _ dst a b] at hm

/-- The scratch state after recording the child lengths. -/
@[expose] def countedChildren {n : ℕ} (x : Local.Data localModel n 16 16)
    (start left right stop : Fin n) : Local.Data localModel n 16 16 :=
  { x with
    addr := Function.update x.addr stackLo (some stop)
    scalars := Function.update (Function.update x.scalars val (left.val - start.val))
      tmp (stop.val - right.val) }

/-- The state after the two children have been measured and pushed in decreasing size order. -/
@[expose] def scheduledChildren {n : ℕ} (x : Local.Data localModel n 16 16)
    (start left right stop slot : Fin n) (hroom : slot.val + 4 < n) :
    Local.Data localModel n 16 16 :=
  let z := countedChildren x start left right stop
  if left.val - start.val < stop.val - right.val then
    enqueuePairState z right stop start left slot hroom
  else enqueuePairState z start left right stop slot hroom

private theorem countChildren_exec {n : ℕ} (x : LocalData n) (start left right stop : Fin n)
    (hlo : x.addr lo = some start) (hlt : x.addr lt = some left)
    (hgt : x.addr gt = some right) (hhi : x.addr hi = some stop)
    (h₁ : start.val ≤ left.val) (h₂ : right.val ≤ stop.val)
    (hzero : x.scalars zero = 0) (hone : x.scalars one = 1) :
    Program.ExecWithin (Local.instructionSet localModel n 16 16)
      countChildren x (countedChildren x start left right stop)
        (4 * (left.val - start.val) + 4 * (stop.val - right.val) + 7) := by
  let u := { x with
    addr := Function.update x.addr stackLo (some left)
    scalars := Function.update x.scalars tmp (left.val - start.val) }
  refine (Program.ExecWithin.seq
    ⟨_, le_rfl, localRangeLength_exec lo lt (by decide) x start left hlo hlt h₁ hzero hone⟩
    (Program.ExecWithin.seq ⟨1, le_rfl, .op rfl⟩
      ⟨4 * (stop.val - right.val) + 3, le_rfl, ?_⟩)).mono (by omega)
  simpa [countedChildren, u, Local.Op.eval,
    Function.update_comm (show tmp ≠ val by decide), Function.update_idem] using
    localRangeLength_exec gt hi (by decide) ((Local.Op.copyData val tmp).eval u) right stop
      (by simpa [u, Local.Op.eval] using hgt) (by simpa [u, Local.Op.eval] using hhi) h₂
      (by simpa [u, Local.Op.eval] using hzero) (by simpa [u, Local.Op.eval] using hone)

private theorem schedule_exec {n : ℕ} (x : LocalData n) (start left right stop slot : Fin n)
    (hlo : x.addr lo = some start) (hlt : x.addr lt = some left)
    (hgt : x.addr gt = some right) (hhi : x.addr hi = some stop)
    (h₁ : start.val ≤ left.val) (h₂ : right.val ≤ stop.val)
    (hzero : x.scalars zero = 0) (hone : x.scalars one = 1)
    (hslot : x.addr sp = some slot) (hroom : slot.val + 4 < n) :
    Program.ExecWithin (Local.instructionSet localModel n 16 16)
      (.seq countChildren pushLargerFirst) x (scheduledChildren x start left right stop slot hroom)
        (4 * (left.val - start.val) + 4 * (stop.val - right.val) + 21) := by
  have he := countChildren_exec x start left right stop hlo hlt hgt hhi h₁ h₂ hzero hone
  dsimp only [scheduledChildren]
  split_ifs with h
  · refine (he.seq (.branch_pos (by simp [countedChildren, h])
      (localPushPair_exec gt hi tmp lo lt val (by decide) (by decide) (by decide) _
        right stop start left slot ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hroom))).mono (by omega)
    all_goals simp [countedChildren, hlo, hlt, hgt, hhi, hone, hslot]
  · refine (he.seq (.branch_neg (by simp [countedChildren, h])
      (localPushPair_exec lo lt val gt hi tmp (by decide) (by decide) (by decide) _
        start left right stop slot ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hroom))).mono (by omega)
    all_goals simp [countedChildren, hlo, hlt, hgt, hhi, hone, hslot]

/-- The intermediate partition and final scheduling state of one ranked phase. -/
structure PartitionResult {n w : ℕ} (x y : Local.Data localModel n 16 16)
    (start stop slot : Fin n) (rank : ℕ) (hrank : start.val + rank < stop.val)
    (hroom : slot.val + 4 < n) where
  /-- State after partitioning, before measuring or pushing either child. -/
  partitioned : Local.Data localModel n 16 16
  /-- Exclusive endpoint of the left child. -/
  left : Fin n
  /-- First cell of the right child. -/
  right : Fin n
  /-- The numeric partition invariant, evaluated on the linked state. -/
  invariant : PartInv w start.val stop.val (x.values ⟨start.val + rank, hrank.trans stop.isLt⟩)
    (partitionView x).mem (partitionView partitioned)
  /-- The scan has reached the right child. -/
  cursorsMeet : (partitionView partitioned).regs cur = (partitionView partitioned).regs gt
  /-- The left endpoint agrees with the numeric view. -/
  left_eq : left.val = (partitionView partitioned).regs lt
  /-- The right endpoint agrees with the numeric view. -/
  right_eq : right.val = (partitionView partitioned).regs gt
  /-- The pivot zone is nonempty. -/
  pivotZone : left.val < right.val
  /-- Partitioning preserves the stack cursor. -/
  stackCursor_eq : partitioned.addr sp = x.addr sp
  /-- Partitioning preserves the stack base reference. -/
  stackBase_eq : partitioned.addr stackHi = x.addr stackHi
  /-- Partitioning preserves the zero constant. -/
  zero_eq : partitioned.scalars zero = x.scalars zero
  /-- Partitioning leaves the references stored in memory unchanged. -/
  refs_eq : partitioned.refs = x.refs
  /-- The two strict child lengths count keys below and above the pivot. -/
  childLengths :
    let input := memSlice start.val stop.val (partitionView x).mem
    let key := x.values ⟨start.val + rank, hrank.trans stop.isLt⟩
    left.val - start.val = input.countP (· < key) ∧
      stop.val - right.val = input.countP (key < ·)
  /-- The phase finishes by measuring and enqueuing the children. -/
  output_eq : y = scheduledChildren partitioned start left right stop slot hroom

/-- A full partition and scheduling phase for a supplied rank. The intermediate state satisfies
the numeric partition invariant, and the final state is obtained by recording the strict children
with the smaller child on top. Four prepared stack slots suffice for this phase. -/
theorem partitionAndEnqueue_exec {n w : ℕ} (x : Local.Data localModel n 16 16)
    (start stop slot : Fin n) (rank : ℕ)
    (hlo : x.addr lo = some start) (hhi : x.addr hi = some stop) (hslot : x.addr sp = some slot)
    (hoffset : x.scalars tmp = rank) (hzero : x.scalars zero = 0) (hone : x.scalars one = 1)
    (hrank : start.val + rank < stop.val) (hfit : Fits w stop.val) (hroom : slot.val + 4 < n) :
    ∃ y, Program.ExecWithin (Local.instructionSet localModel n 16 16)
        partitionAndEnqueue x y (15 * (stop.val - start.val) + 4 * rank + 29) ∧
      Nonempty (PartitionResult (w := w) x y start stop slot rank hrank hroom) := by
  obtain ⟨z, hz, hinv, hmeet, hsp, hbase, hzero', hrefs⟩ :=
    partitionAtRank_exec x start stop rank hlo hhi hoffset hzero hone hrank hfit
  let left : Fin n := ⟨(partitionView z).regs lt,
    (hinv.lt_le_cur.trans (hinv.cur_le_gt.trans hinv.gt_le_hi)).trans_lt stop.isLt⟩
  let right : Fin n := ⟨(partitionView z).regs gt, hinv.gt_le_hi.trans_lt stop.isLt⟩
  have hqueued := schedule_exec z start left right stop slot
    ((cursor_lookup z (r := lo) (by decide) (hinv.lo_eq ▸ start.isLt)).trans
      (congrArg some (Fin.ext hinv.lo_eq)))
    (cursor_lookup z (r := lt) (by decide) left.isLt)
    (cursor_lookup z (r := gt) (by decide) right.isLt)
    ((cursor_lookup z (r := hi) (by decide) (hinv.hi_eq ▸ stop.isLt)).trans
      (congrArg some (Fin.ext hinv.hi_eq)))
    hinv.lo_le_lt hinv.gt_le_hi (hzero'.trans hzero)
    (by simpa [partitionView, isAddressReg] using hinv.one_eq) (hsp.trans hslot) hroom
  obtain ⟨hstrict, hleftCount, hrightCount⟩ := partition_counts_and_lt
    ⟨hinv.lo_le_lt, hinv.lt_le_cur.trans hinv.cur_le_gt, hinv.gt_le_hi⟩ hinv.perm hinv.lt_zone
    (fun a ha hb => hinv.eq_zone a ha (hmeet.symm ▸ hb)) hinv.gt_zone
    (mem_memSlice_iff.mpr ⟨start.val + rank, by omega, hrank, dite_eq_left (hrank.trans stop.isLt)⟩)
  exact ⟨_, (hz.seq hqueued).mono (by
      have := hinv.lo_le_lt
      have := hinv.gt_le_hi
      dsimp only [left, right] at hstrict ⊢
      omega),
    ⟨⟨z, left, right, hinv, hmeet, rfl, rfl, hstrict, hsp, hbase, hzero', hrefs,
      ⟨hleftCount, hrightCount⟩, rfl⟩⟩⟩

end Cslib.Algorithms.WordRAM.Quicksort
