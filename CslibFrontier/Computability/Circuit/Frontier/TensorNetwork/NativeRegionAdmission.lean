/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshScore
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Tactic.FinIndex

/-!
# Native admission of a raw refresh region

A port refresh proposes one private width for each port and edge label of a region, and admits
the proposal when every width lies in a public rectangle and the region's energy inequality
`admitsRefresh` holds. This file gives a fixed exact word-RAM program that decides this test,
`LegalRaw`, from the old widths and the proposed widths stored in memory.

Two guarded scans read the old widths and the proposed widths. An oversized proposed word
rejects the region. Otherwise the integer energy comparison uses the two scores left in the
machine registers. Only public magnitudes enter the word-size hypotheses, so the program runs
on every candidate, including words outside the rectangle.

## Main definitions

* `code` runs both scans and then the energy comparison, leaving its answer in `verdict`.
* `initial` places the two scan inputs and the four energy coefficients in the registers.
* `arcOrder` and `tieOrder` are the memory orders of the proposed and old widths.
* `tieEnum` lists the refresh ties in the order `tieOrder`.

## Main results

* `exec` proves that the program decides `LegalRaw` within `11 * (oc + rc) + 22` steps, where
  `oc` and `rc` are the numbers of old and proposed widths, and preserves memory.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRegionAdmission

open WordRAM RotationMap

private abbrev first (i : Fin 10) : Fin 24 := ⟨i, by omega⟩
private abbrev second (i : Fin 10) : Fin 24 := ⟨10 + i, by omega⟩
private def energy : Fin 9 → Fin 24 := ![8, 18, 20, 21, 22, 23, 6, 7, 19]
/-- Register holding the admission bit: one for an admitted region, zero otherwise. -/
abbrev verdict : Fin 24 := 19

private def reject : Code .exact 24 := ram_exact[verdict ← #0]
private def finish : Code .exact 24 :=
  .branch (.eq verdict 9) (NativeEnergy.code.rename energy) reject

/-- Scan the old widths, scan the proposed widths, then compare energies if both scans pass. -/
def code : Code .exact 24 :=
  .seq (NativeScore.code.rename first) (.seq (NativeScore.code.rename second) finish)

/-- The old scan occupies registers `0`–`9`, the proposed scan `10`–`19`, and the four
energy coefficients `20`–`23`. -/
@[expose] def initial (oldBase oldCount oldLimit rawBase rawCount head limit mass neg pos
    allowance : ℕ) (mem : ℕ → ℕ) : Data 24 :=
  ⟨Fin.append (NativeScore.initial oldBase oldCount 0 oldLimit mem).regs
    (Fin.append (NativeScore.initial rawBase rawCount head limit mem).regs
      ![mass, neg, pos, allowance]), mem⟩

variable {D : Type} [Fintype D] {n : ℕ}

/-- Physical refresh payloads enumerate the port before the edge label. -/
@[expose] def arcOrder (e : D ≃ Fin (Fintype.card D)) :
    Fin n × D ≃ Fin (n * Fintype.card D) :=
  ((Equiv.refl _).prodCongr e).trans finProdFinEquiv

/-- The physical incoming and outgoing demand fields have two port coordinates each. -/
@[expose] def tieOrder (n : ℕ) : RefreshTie (Fin n) ≃ Fin (2 * (n * n)) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- All refresh ties in the order `tieOrder`, for a program that reads one value per tie. -/
@[expose] def tieEnum (n : ℕ) : List (RefreshTie (Fin n)) :=
  List.ofFn (tieOrder n).symm

/-- `tieEnum n` lists every refresh tie. -/
theorem mem_tieEnum (a : RefreshTie (Fin n)) : a ∈ tieEnum n :=
  List.mem_ofFn.mpr ⟨tieOrder n a, (tieOrder n).symm_apply_apply a⟩

/-- One guarded scan in the register bank `f`, matched to the widths read in the order `ord`. -/
private theorem scan_exec {ι : Type} [Fintype ι] {w count base head limit : ℕ}
    (f : Fin 10 → Fin 24) (hf : f.Injective) (ord : ι ≃ Fin count) (words : ι → ℕ)
    (x : Data 24) (reads : ∀ i, x.mem (base + (ord i).val) = words i)
    (h₀ : x.regs (f 0) = base) (h₁ : x.regs (f 1) = count) (h₂ : x.regs (f 2) = head)
    (h₃ : x.regs (f 3) = limit) (span : Fits w (base + count)) (unit : Fits w 1)
    (room : Fits w (count * (head + limit) ^ 2)) :
    ∃ y, ExecWithin w (NativeScore.code.rename f) x y (11 * count + 6) ∧ y.mem = x.mem ∧
      (∀ i, (∀ j, f j ≠ i) → y.regs i = x.regs i) ∧
      y.regs (f 9) = (decide (∀ i, words i ≤ limit)).toNat ∧
      ((∀ i, words i ≤ limit) → y.regs (f 8) = squareScore (fun i => head + words i) ∧
        squareScore (fun i => head + words i) ≤ count * (head + limit) ^ 2) := by
  obtain ⟨y, run, ⟨ym, score, ok⟩, keep⟩ :=
    ExecWithin.rename_post hf (NativeScore.exec (x.comap f) h₀ h₁ h₂ h₃ span unit room)
  have same (legal : ∀ i, words i ≤ limit) : NativeScore.scoreSum x.mem base head limit count =
      squareScore (fun i => head + words i) := by
    rw [NativeScore.scoreSum_eq ord _ _ _ _ (fun j => (reads j).trans_le (legal j))]
    simp only [reads]
  refine ⟨y, run, ym, keep, ?_, fun legal =>
    ⟨score.trans (same legal), same legal ▸ NativeScore.scoreSum_le ..⟩⟩
  change _ = (decide (∀ j < count, x.mem (base + j) ≤ limit)).toNat at ok
  simp only [NativeScore.stored_iff ord, reads] at ok
  exact ok

/-- The last branch, once both scans have left their scores and range bits in the registers. -/
private theorem finish_exec {w degree : ℕ} (hn : 0 < n) (hd : 0 < degree) (rate : ℚ)
    (C head limit oldMax rawMax : ℕ) (src : RefreshTie (Fin n) → ℕ) (raw : Fin n × D → ℕ)
    (b : Data 24) (old : b.regs 8 = squareScore src) (oldOne : b.regs 9 = 1)
    (score : (∀ i, raw i ≤ limit) → b.regs 18 = squareScore (fun i => head + raw i))
    (valid : b.regs verdict = (decide (∀ i, raw i ≤ limit)).toNat)
    (m : b.regs 20 = degree * rate.den) (neg : b.regs 21 = n * (-rate.num).toNat)
    (pos : b.regs 22 = n * rate.num.toNat) (c : b.regs 23 = n * rate.den * C)
    (unit : Fits w 1) (oldLe : squareScore src ≤ oldMax)
    (rawLe : (∀ i, raw i ≤ limit) → squareScore (fun i => head + raw i) ≤ rawMax)
    (left : Fits w (degree * rate.den * rawMax + n * (-rate.num).toNat * oldMax))
    (right : Fits w (n * rate.num.toNat * oldMax + n * rate.den * C)) :
    ∃ y, ExecWithin w finish b y 10 ∧ y.mem = b.mem ∧
      (y.regs verdict = 1 ↔
        (∀ i, raw i ≤ limit) ∧ admitsRefresh degree rate C src (fun i => head + raw i)) ∧
      (y.regs verdict = 0 ∨ y.regs verdict = 1) := by
  by_cases legal : ∀ i, raw i ≤ limit
  · have check := NativeEnergy.exec hn hd rate C src _ (b.comap energy) old (score legal) m neg
      pos c unit (left.of_le (Nat.add_le_add (Nat.mul_le_mul_left _ (rawLe legal))
        (Nat.mul_le_mul_left _ oldLe)))
      (right.of_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ oldLe) _))
    obtain ⟨z, run, ⟨mem', val⟩, _⟩ := ExecWithin.rename_post
      (show Function.Injective energy by decide +revert) check
    change z.regs verdict = (admitsRefresh degree rate C src _).toNat at val
    have test : (Cond.eq verdict 9).Holds b := by
      change b.regs verdict = b.regs 9
      simpa only [oldOne, decide_eq_true legal, Bool.toNat_true] using valid
    refine ⟨z, (ExecWithin.branch_pos test run).mono (by decide), mem',
      ?_, ?_⟩ <;> rw [val] <;> cases admitsRefresh degree rate C src (fun i => head + raw i) <;>
      simp [legal]
  · have test : ¬ (Cond.eq verdict 9).Holds b := by
      change b.regs verdict ≠ b.regs 9
      rw [valid, oldOne, decide_eq_false legal]
      decide
    exact ⟨_, (ExecWithin.branch_neg test (ExecWithin.const (fits_zero _))).mono (by decide),
      rfl, ⟨fun h => (Nat.zero_ne_one h).elim, fun h => (legal h.1).elim⟩, .inl rfl⟩

/-- The program decides `LegalRaw` within `11 * (oc + rc) + 22` steps and preserves memory.
Its word-size hypotheses bound only public magnitudes, so they cover every candidate, including
words outside the rectangle. -/
theorem exec {w degree : ℕ} (hn : 0 < n) (hd : 0 < degree) (e : D ≃ Fin (Fintype.card D))
    (rate : ℚ) (C u s bound oldLimit oldBase rawBase : ℕ) (mem : ℕ → ℕ)
    (src : RefreshTie (Fin n) → ℕ) (raw : Fin n × D → ℕ)
    (oldReads : ∀ i, mem (oldBase + (tieOrder n i).val) = src i)
    (rawReads : ∀ i, mem (rawBase + (arcOrder e i).val) = raw i)
    (oldSmall : ∀ i, src i ≤ oldLimit) :
    let oc := 2 * (n * n)
    let rc := n * Fintype.card D
    let head := u * s
    let limit := u * bound
    let oldMax := oc * oldLimit ^ 2
    let rawMax := rc * (head + limit) ^ 2
    let mass := degree * rate.den
    let neg := n * (-rate.num).toNat
    let pos := n * rate.num.toNat
    let allowance := n * rate.den * C
    Fits w (oldBase + oc) → Fits w (rawBase + rc) → Fits w oldMax →
    Fits w (mass * rawMax + neg * oldMax) → Fits w (pos * oldMax + allowance) →
    ∃ y, ExecWithin w code
      (initial oldBase oc oldLimit rawBase rc head limit mass neg pos allowance mem) y
      (11 * (oc + rc) + 22) ∧ y.mem = mem ∧ (y.regs verdict = 1 ↔
        LegalRaw src degree rate C u s bound raw) ∧ (y.regs verdict = 0 ∨ y.regs verdict = 1) := by
  intro oc rc head limit oldMax rawMax mass neg pos allowance oldSpan rawSpan oldRoom left right
  let x := initial oldBase oc oldLimit rawBase rc head limit mass neg pos allowance mem
  have unit : Fits w 1 := oldSpan.of_le (by have := Nat.mul_pos hn hn; omega)
  obtain ⟨a, h₁, hm, keep₁, good, os⟩ := scan_exec (head := 0) (limit := oldLimit) first
    (by fin_index) (tieOrder n) src x oldReads rfl rfl rfl rfl oldSpan unit
    (by simpa only [Nat.zero_add] using oldRoom)
  have upper (i : Fin 24) (hi : 10 ≤ i.val := by decide) : a.regs i = x.regs i :=
    keep₁ _ fun j eq => by fin_index
  obtain ⟨b, h₂, bm, keep₂, valid, rs⟩ := scan_exec (base := rawBase) (count := rc)
    (head := head) (limit := limit) second (by fin_index) (arcOrder e) raw a
    (fun i => (congrFun hm _).trans (rawReads i)) (upper 10) (upper 11) (upper 12) (upper 13)
    rawSpan unit (left.of_le ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hd rate.den_pos)).trans
      (Nat.le_add_right ..)))
  have outside (i : Fin 24) (hi : i.val < 10 ∨ 20 ≤ i.val := by decide) :
      b.regs i = a.regs i := keep₂ _ fun j eq => by fin_index
  have coeff (i : Fin 24) (hi : 20 ≤ i.val := by decide) : b.regs i = x.regs i :=
    (outside i (.inr hi)).trans (upper i (by omega))
  obtain ⟨os, oldLe⟩ := os oldSmall
  simp only [Nat.zero_add] at os oldLe
  simp only [decide_eq_true oldSmall, Bool.toNat_true] at good
  obtain ⟨y, last, ym, result⟩ := finish_exec hn hd rate C head limit oldMax rawMax src raw b
    ((outside 8).trans os) ((outside 9).trans good)
    (fun legal => (rs legal).1) valid (coeff 20) (coeff 21) (coeff 22) (coeff 23) unit oldLe
    (fun legal => (rs legal).2) left right
  exact ⟨y, (h₁.seq (h₂.seq last)).mono (by omega), ym.trans (bm.trans hm), result⟩

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRegionAdmission
