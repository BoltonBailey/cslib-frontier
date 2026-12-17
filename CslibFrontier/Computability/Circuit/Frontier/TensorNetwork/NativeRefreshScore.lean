/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshEnergy
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Guarded scan of a refresh payload

Every input cell is tested before the machine adds the header or squares the width. Thus its
score fits the same public bound even when some raw input words exceed the rectangle.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeScore

open WordRAM Finset

private abbrev src : Fin 10 := 0
private abbrev len : Fin 10 := 1
private abbrev header : Fin 10 := 2
private abbrev cap : Fin 10 := 3
private abbrev idx : Fin 10 := 4
private abbrev one : Fin 10 := 5
private abbrev addr : Fin 10 := 6
private abbrev value : Fin 10 := 7
/-- Accumulator for the squared sizes of all accepted words. -/
abbrev score : Fin 10 := 8
/-- Register equal to one exactly while every scanned word is within the limit. -/
abbrev verdict : Fin 10 := 9

private def scanWord : Code .exact 10 := ram_exact[
  addr ← src + idx; value ← *addr;
  if cap < value then [verdict ← #0] else
    [value ← header + value; value ← value * value; score ← score + value];
  idx ← idx + one]

/-- Scan the payload, checking its widths and accumulating their score. -/
def code : Code .exact 10 := ram_exact[
  idx ← #0; one ← #1; verdict ← #1; score ← #0;
  while idx < len do [⟪scanWord⟫]]

/-- Initialize the input interval, header size and width limit. -/
@[expose] def initial (base count head limit : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![base, count, head, limit, 0, 0, 0, 0, 0, 0], mem⟩

/-- Contribution of a single width, with zero contribution for an invalid width. -/
def guarded (head limit word : ℕ) := if word ≤ limit then (head + word) ^ 2 else 0

/-- Total guarded score of a contiguous payload interval. -/
def scoreSum (mem : ℕ → ℕ) (base head limit count : ℕ) :=
  ∑ i ∈ range count, guarded head limit (mem (base + i))

theorem scoreSum_le (mem : ℕ → ℕ) (base head limit count : ℕ) :
    scoreSum mem base head limit count ≤ count * (head + limit) ^ 2 := by
  apply (sum_le_sum (g := fun _ => (head + limit) ^ 2) (fun i _ => ?_)).trans
  · simp
  · unfold guarded
    split
    · exact Nat.pow_le_pow_left (Nat.add_le_add_left ‹_› _) _
    · exact Nat.zero_le _

/-- Index the whole interval by the coordinates that the network assigns to this region. -/
theorem scoreSum_eq {ι : Type} [Fintype ι] {count : ℕ} (ord : ι ≃ Fin count)
    (mem : ℕ → ℕ) (base head limit : ℕ) (ok : ∀ i, mem (base + (ord i).val) ≤ limit) :
    scoreSum mem base head limit count =
      squareScore (fun i => head + mem (base + (ord i).val)) := by
  unfold scoreSum squareScore
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv ord.symm
  intro j
  have fit : mem (base + j.val) ≤ limit := by simpa using ok (ord.symm j)
  simp only [Equiv.apply_symm_apply, guarded, ite_eq_left fit]

theorem stored_iff {ι : Type*} {count : ℕ} (ord : ι ≃ Fin count)
    (mem : ℕ → ℕ) (base limit : ℕ) :
    (∀ j < count, mem (base + j) ≤ limit) ↔ ∀ i, mem (base + (ord i).val) ≤ limit := by
  refine ⟨fun h i => h _ (ord i).isLt, ?_⟩
  intro h j hj
  simpa only [Equiv.apply_symm_apply] using h (ord.symm ⟨j, hj⟩)

open Classical in
theorem exec {w base count head limit : ℕ} (x : Data 10)
    (hs₀ : x.regs 0 = base) (hl₀ : x.regs 1 = count) (hh₀ : x.regs 2 = head)
    (hc₀ : x.regs 3 = limit) (span : Fits w (base + count)) (unit : Fits w 1)
    (room : Fits w (count * (head + limit) ^ 2)) :
    ∃ y, ExecWithin w code x y (11 * count + 6) ∧ y.mem = x.mem ∧
      y.regs score = scoreSum x.mem base head limit count ∧
      y.regs verdict = (decide (∀ i < count, x.mem (base + i) ≤ limit)).toNat := by
  let mem := x.mem
  wram_exec [code]
  let P (j : ℕ) (y : Data 10) : Prop :=
    y.regs src = base ∧ y.regs len = count ∧ y.regs header = head ∧ y.regs cap = limit ∧
    y.regs one = 1 ∧ y.mem = mem ∧ y.regs score = scoreSum mem base head limit j ∧
    y.regs verdict = (decide (∀ i < j, mem (base + i) ≤ limit)).toNat
  refine WP.of_spec (ExecWithin.loop_count (N := count) (T := 9) P
    (fun _ hy => hy.2.1) ?_ ?_ ?_) ?_
  · rintro y ⟨hs, hl, hh, hc, ho, hm, acc, hv⟩ hi
    let j := y.regs idx
    let a := mem (base + j)
    have hj : y.regs idx = j := rfl
    have read : y.mem (base + j) = a := congrFun hm _
    have add : scoreSum mem base head limit (j + 1) = scoreSum mem base head limit j +
        guarded head limit a := sum_range_succ ..
    have legal : (∀ i < j + 1, mem (base + i) ≤ limit) ↔
        (∀ i < j, mem (base + i) ≤ limit) ∧ a ≤ limit := by
      constructor
      · exact fun h => ⟨fun i hi => h i (by omega), h j (Nat.lt_succ_self j)⟩
      · rintro ⟨h, last⟩ i hi
        by_cases same : i = j
        · exact same ▸ last
        · exact h i (by omega)
    by_cases bad : limit < a
    · have rejected : ¬a ≤ limit := Nat.not_le_of_gt bad
      have next : scoreSum mem base head limit (j + 1) = scoreSum mem base head limit j := by
        simp [add, guarded, rejected]
      wram_exec [scanWord, hs, hh, hc, ho, hj, read, bad]
      dsimp only [P]
      wram_simp [hs, hl, hh, hc, ho, hm, hj, hv, acc, next, legal, rejected]
      simp
    · have ok := Nat.le_of_not_gt bad
      have next : scoreSum mem base head limit (j + 1) =
          scoreSum mem base head limit j + (head + a) * (head + a) := by
        simp [add, guarded, ok, sq]
      have wf : Fits w (head + a) := room.of_le <|
        (Nat.add_le_add_left ok head).trans <|
          (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
            (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hi))
      have fit := room.of_le ((scoreSum_le mem base head limit (j + 1)).trans
        (Nat.mul_le_mul_right _ hi))
      rw [next] at fit
      have prod := fit.of_le (Nat.le_add_left ..)
      wram_exec [scanWord, hs, hh, hc, ho, hj, read, bad, wf, prod, acc, fit]
      dsimp only [P]
      wram_simp [hs, hl, hh, hc, ho, hm, hj, hv, acc, next, legal, ok]
  · wram_simp [Nat.zero_le]
  · dsimp only [P]
    wram_simp [hs₀, hl₀, hh₀, hc₀, mem, scoreSum]
    simp
  · rintro y ⟨⟨_, _, _, _, _, hm, acc, hv⟩, _⟩
    exact ⟨by wram_simp; omega, hm, acc, hv⟩

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeScore
