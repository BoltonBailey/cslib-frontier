/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyLayoutScore
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Scanning the selected supply-width rows for the common shrinking layout

The number of rows and the base of their eight physical supply columns are runtime arguments.
The two integer scores require only multiplication and addition. A final strict comparison
selects the same tie break as the weighted expansion.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeLayout

open WordRAM Finset

private abbrev ptr : Fin 10 := 0
private abbrev limit : Fin 10 := 1
private abbrev index : Fin 10 := 2
private abbrev one : Fin 10 := 3
private abbrev left : Fin 10 := 4
private abbrev right : Fin 10 := 5
private abbrev tmp : Fin 10 := 6
private abbrev coef : Fin 10 := 7
/-- The Boolean layout chosen by the weighted term, as the word zero or one. -/
abbrev result : Fin 10 := 8

private def mac (k : ℕ) (acc : Fin 10) : Code .exact 10 :=
  ram_exact[tmp ← *ptr; tmp ← tmp * tmp; coef ← #k; tmp ← coef * tmp;
    acc ← acc + tmp; ptr ← ptr + one]
private def group (acc : Fin 10) : Code .exact 10 :=
  .seq (mac 10 acc) (.seq (mac 20 acc) (.seq (mac 6 acc) (mac 5 acc)))
private def init : Code .exact 10 := ram_exact[index ← #0; left ← #0; right ← #0; one ← #1]
private def inc : Code .exact 10 := ram_exact[index ← index + one]
private def body : Code .exact 10 := .seq (group left) (.seq (group right) inc)
private def pick : Code .exact 10 :=
  ram_exact[if left < right then [result ← #0] else [result ← #1]]

/-- Scan the eight selected supply widths of every motif and compare both totals. -/
def code : Code .exact 10 := .seq init (.seq (.loop (.lt index limit) body) pick)

private def score (mem : ℕ → ℕ) (p : ℕ) :=
  groupScore (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3))

private theorem group_exec {w p : ℕ} (x : Data 10) (acc : Fin 10)
    (which : acc = left ∨ acc = right)
    (atPtr : x.regs ptr = p) (unit : x.regs one = 1) (room : Fits w (p + 4))
    (big : Fits w 20) (fit : Fits w (x.regs acc + score x.mem p)) :
    ∃ y, ExecWithin w (group acc) x y 24 ∧ y.mem = x.mem ∧ y.regs ptr = p + 4 ∧
      y.regs acc = x.regs acc + score x.mem p ∧
      ∀ j, j ≠ ptr → j ≠ acc → j ≠ tmp → j ≠ coef → y.regs j = x.regs j := by
  have addr (i : ℕ) (hi : i ≤ 4) : Fits w (p + i) := by fits
  have small (i : ℕ) (hi : i ≤ 20) := big.of_le hi
  unfold score groupScore at *
  simp only [sq] at *
  rcases which with rfl | rfl <;> apply WP.exists_execWithin <;>
    wram_exec [group, mac, atPtr, unit, addr 1 (by decide), addr 2 (by decide), addr 3 (by decide),
      room, small 5 (by decide), small 6 (by decide), small 10 (by decide), big]
  all_goals simp only [Nat.add_assoc, Nat.reduceAdd]
  all_goals
    refine ⟨rfl, rfl, by simp only [Data.set]; rfl, ?_⟩
    intro j jp ja jt jc
    simp [Data.set, Function.update_of_ne, jp, ja, jt, jc]

private theorem row_score {mem : ℕ → ℕ} {p : ℕ} {width : Supply → ℕ}
    (row : ∀ j : Fin 8, mem (p + j.val) = width (supplyOrder j)) (f : Bool) :
    score mem (p + if f then 4 else 0) = layoutScore f width := by
  cases f <;> unfold score layoutScore
  · congr 1 <;> first | exact row 0 | exact row 1 | exact row 2 | exact row 3
  · congr 1 <;> first | exact row 4 | exact row 5 | exact row 6 | exact row 7

private theorem groups_exec {w p : ℕ} (x : Data 10)
    (atPtr : x.regs ptr = p) (unit : x.regs one = 1) (room : Fits w (p + 8))
    (big : Fits w 20) (lf : Fits w (x.regs left + score x.mem p))
    (rf : Fits w (x.regs right + score x.mem (p + 4))) :
    ∃ a b, ExecWithin w (group left) x a 24 ∧ ExecWithin w (group right) a b 24 ∧
      b.mem = x.mem ∧ b.regs ptr = p + 8 ∧ b.regs one = 1 ∧
      b.regs index = x.regs index ∧ b.regs limit = x.regs limit ∧
      b.regs left = x.regs left + score x.mem p ∧
      b.regs right = x.regs right + score x.mem (p + 4) := by
  obtain ⟨a, lrun, am, ap, al, keepL⟩ := group_exec x left (.inl rfl) atPtr unit
    (by fits) big lf
  have kl (k : Fin 10) (h : k ≠ ptr ∧ k ≠ left ∧ k ≠ tmp ∧ k ≠ coef := by decide) :=
    keepL k h.1 h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨b, rrun, bm, bp, br, keepR⟩ := group_exec a right (.inr rfl) ap
    ((kl one).trans unit) room big (by rwa [kl right, am])
  have kr (k : Fin 10) (h : k ≠ ptr ∧ k ≠ right ∧ k ≠ tmp ∧ k ≠ coef := by decide) :=
    keepR k h.1 h.2.1 h.2.2.1 h.2.2.2
  refine ⟨a, b, lrun, rrun, bm.trans am, bp, (kr one).trans ((kl one).trans unit),
    (kr index).trans (kl index), (kr limit).trans (kl limit), (kr left).trans al, ?_⟩
  rw [br, kl right, am]

private def clearScores : Code .exact 10 := ram_exact[left ← #0; right ← #0; one ← #1]

/-- Compute both integer layout scores of one contiguous physical supply row. -/
def pair : Code .exact 10 := .seq clearScores (.seq (group left) (group right))

/-- A single read-only pass returns the two retained scores, including for an all-zero row. -/
theorem pair_exec {w p : ℕ} (width : Supply → ℕ) (x : Data 10) (atPtr : x.regs 0 = p)
    (row : ∀ j : Fin 8, x.mem (p + j.val) = width (supplyOrder j))
    (space : Fits w (p + 8)) (big : Fits w 20) (fit : ∀ b, Fits w (layoutScore b width)) :
    ∃ y, ExecWithin w pair x y 51 ∧ y.mem = x.mem ∧
      y.regs 4 = layoutScore false width ∧ y.regs 5 = layoutScore true width := by
  have readL : score x.mem p = layoutScore false width := row_score row false
  have readR : score x.mem (p + 4) = layoutScore true width := row_score row true
  have start : ∃ z, ExecWithin w clearScores x z 3 ∧ z.mem = x.mem ∧
      z.regs ptr = p ∧ z.regs left = 0 ∧ z.regs right = 0 ∧ z.regs one = 1 := by
    wram_exec [clearScores, big.of_le (by decide : 1 ≤ 20)]
    exact ⟨rfl, atPtr, rfl, rfl, rfl⟩
  obtain ⟨z, initRun, zm, zp, zl, zr, unit⟩ := start
  obtain ⟨a, b, leftRun, rightRun, bm, _, _, _, _, bl, br⟩ := groups_exec z zp unit space big
    (by rw [zl, zm, Nat.zero_add, readL]; exact fit false)
    (by rw [zr, zm, Nat.zero_add, readR]; exact fit true)
  refine ⟨b, initRun.seq (leftRun.seq rightRun), bm.trans zm, ?_, ?_⟩
  · exact bl.trans (by rw [zl, zm, Nat.zero_add, readL])
  · exact br.trans (by rw [zr, zm, Nat.zero_add, readR])

/-- The read-only scan chooses the actual weighted layout of the selected physical supply rows.
The word bound covers both totals, including every partial multiply and add. -/
theorem exec {w n base W : ℕ} (width : Fin n → Supply → ℕ) (x : Data 10)
    (start : x.regs 0 = base) (size : x.regs 1 = n)
    (rows : ∀ (i : Fin n) (j : Fin 8), x.mem (base + 8 * i.val + j.val) =
      width i (supplyOrder j))
    (bounded : ∀ i e, width i e ≤ W) (space : Fits w (base + 8 * n))
    (big : Fits w 20) (budget : Fits w (n * (41 * W ^ 2))) :
    ∃ y, ExecWithin w code x y (51 * n + 9) ∧ y.mem = x.mem ∧
      y.regs result = (cheaperLayout width).toNat := by
  let val (f : Bool) (k : ℕ) := score x.mem (base + 8 * k + if f then 4 else 0)
  let acc (f : Bool) (k : ℕ) := ∑ i ∈ range k, val f i
  have full (f : Bool) : acc f n = ∑ i, layoutScore f (width i) := by
    change (∑ i ∈ range n, val f i) = _
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => row_score (rows i) f
  have fits (f : Bool) (k : ℕ) (hk : k ≤ n) : Fits w (acc f k) := by
    apply budget.of_le
    calc
      acc f k ≤ acc f n :=
        sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => Nat.zero_le _)
      _ = ∑ i, layoutScore f (width i) := full f
      _ ≤ ∑ _ : Fin n, 41 * W ^ 2 := by
        apply sum_le_sum
        intro i _
        cases f <;> exact groupScore_le (bounded i _) (bounded i _) (bounded i _) (bounded i _)
      _ = _ := by simp
  let inv (k : ℕ) (z : Data 10) := z.mem = x.mem ∧ z.regs one = 1 ∧ z.regs limit = n ∧
    z.regs ptr = base + 8 * k ∧ z.regs left = acc false k ∧ z.regs right = acc true k
  have unit := big.of_le (by decide : 1 ≤ 20)
  have beginPass : ∃ z, ExecWithin w init x z 4 ∧ inv 0 z ∧ z.regs index = 0 := by
    wram_exec [init, unit]
    refine ⟨⟨rfl, rfl, size, ?_, ?_, ?_⟩, rfl⟩
    · change x.regs 0 = base + 8 * 0
      simpa using start
    all_goals change 0 = ∑ _ ∈ range 0, _; simp
  obtain ⟨z, initRun, ready, zero⟩ := beginPass
  have advance (v : Data 10) (valid : inv (v.regs index) v) (hi : v.regs index < n) :
      ∃ y, ExecWithin w body v y 49 ∧ inv (v.regs index + 1) y ∧
        y.regs index = v.regs index + 1 := by
    obtain ⟨mem, oneAt, limitAt, ptrAt, leftAt, rightAt⟩ := valid
    let i := v.regs index
    have eq (f : Bool) : acc f i + val f i = acc f (i + 1) := (sum_range_succ ..).symm
    have next (f : Bool) : Fits w (acc f i + val f i) := (eq f).symm ▸ fits f _ hi
    obtain ⟨a, b, lrun, rrun, bm, bp, bu, bi, bl, l, r⟩ := groups_exec v ptrAt oneAt
      (by fits) big (by rw [mem, leftAt]; exact next false)
      (by rw [mem, rightAt]; exact next true)
    have tip := space.of_le (show i + 1 ≤ _ by omega)
    have tail : ∃ y, ExecWithin w inc b y 1 ∧ inv (i + 1) y ∧ y.regs index = i + 1 := by
      wram_exec [inc, bi, bu, tip]
      refine ⟨⟨bm.trans mem, bu, bl.trans limitAt, ?_, l.trans ?_, r.trans ?_⟩, rfl⟩
      · change b.regs ptr = base + 8 * (i + 1)
        rw [bp]
        omega
      · rw [leftAt, mem]
        exact eq false
      · rw [rightAt, mem]
        exact eq true
    obtain ⟨y, irun, hy⟩ := tail
    exact ⟨y, lrun.seq (rrun.seq irun), hy⟩
  obtain ⟨b, scan, ⟨mem, _, _, _, leftAt, rightAt⟩, _⟩ := ExecWithin.loop_count
    (index := index) (limit := limit) (N := n) (x := z) inv (fun _ h => h.2.2.1)
    advance (by omega) (by rwa [zero])
  rw [full] at leftAt rightAt
  have select : ∃ y, ExecWithin w pick b y 3 ∧ y.mem = x.mem ∧
      y.regs result = (cheaperLayout width).toNat := by
    rw [cheaperLayout_eq_score]
    rw [← leftAt, ← rightAt]
    wram_exec [pick, unit]
    · exact ⟨mem, by rw [decide_eq_false (Nat.not_le_of_gt hc)]; rfl⟩
    · exact ⟨mem, by rw [decide_eq_true (Nat.le_of_not_gt hc)]; rfl⟩
  obtain ⟨y, last, hy⟩ := select
  exact ⟨y, (initRun.seq (scan.seq last)).mono (by rw [zero, Nat.sub_zero]; omega), hy⟩

end Cslib.Circuits.Frontier.SixPartyLayout.NativeLayout
